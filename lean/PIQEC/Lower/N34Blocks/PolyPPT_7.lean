import PIQEC.Lower.N34Blocks.DataWUQ

namespace PIQEC.Lower.N34
open PIQEC.Lower PIQEC.Lower.ThreeCopy

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_0_14_raw : checkPolyL3LinB 34 ⟨0, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [⟨14, by omega⟩] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨14, by omega⟩ + vecAt 0 14 uVec7 J) = true := by decide
lemma hPPT_even_0_14 : checkPolyL3LinB 34 ⟨0, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [⟨14, by omega⟩] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨14, by omega⟩ + uNum ⟨0, by omega⟩ ⟨14, by omega⟩ J) = true := by
  have h1 : uNum ⟨0, by omega⟩ ⟨14, by omega⟩ = vecAt 0 14 uVec7 := rfl
  rw [h1]; exact hPPT_even_0_14_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_0_14_raw : checkPolyL3LinB 34 ⟨0, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨14, by omega⟩ - vecAt 0 14 uVec7 J) = true := by decide
lemma hPPT_odd_0_14 : checkPolyL3LinB 34 ⟨0, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨14, by omega⟩ - uNum ⟨0, by omega⟩ ⟨14, by omega⟩ J) = true := by
  have h1 : uNum ⟨0, by omega⟩ ⟨14, by omega⟩ = vecAt 0 14 uVec7 := rfl
  rw [h1]; exact hPPT_odd_0_14_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_1_3_raw : checkPolyL3LinB 34 ⟨1, by omega⟩ ⟨3, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨3, by omega⟩ + vecAt 1 3 uVec19 J) = true := by decide
lemma hPPT_even_1_3 : checkPolyL3LinB 34 ⟨1, by omega⟩ ⟨3, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨3, by omega⟩ + uNum ⟨1, by omega⟩ ⟨3, by omega⟩ J) = true := by
  have h1 : uNum ⟨1, by omega⟩ ⟨3, by omega⟩ = vecAt 1 3 uVec19 := rfl
  rw [h1]; exact hPPT_even_1_3_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_1_3_raw : checkPolyL3LinB 34 ⟨1, by omega⟩ ⟨3, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨3, by omega⟩ - vecAt 1 3 uVec19 J) = true := by decide
lemma hPPT_odd_1_3 : checkPolyL3LinB 34 ⟨1, by omega⟩ ⟨3, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨3, by omega⟩ - uNum ⟨1, by omega⟩ ⟨3, by omega⟩ J) = true := by
  have h1 : uNum ⟨1, by omega⟩ ⟨3, by omega⟩ = vecAt 1 3 uVec19 := rfl
  rw [h1]; exact hPPT_odd_1_3_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_1_27_raw : checkPolyL3LinB 34 ⟨1, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨26, by omega⟩, ⟨28, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨27, by omega⟩ + vecAt 1 27 uVec31 J) = true := by decide
lemma hPPT_even_1_27 : checkPolyL3LinB 34 ⟨1, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨26, by omega⟩, ⟨28, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨27, by omega⟩ + uNum ⟨1, by omega⟩ ⟨27, by omega⟩ J) = true := by
  have h1 : uNum ⟨1, by omega⟩ ⟨27, by omega⟩ = vecAt 1 27 uVec31 := rfl
  rw [h1]; exact hPPT_even_1_27_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_1_27_raw : checkPolyL3LinB 34 ⟨1, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨27, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨27, by omega⟩ - vecAt 1 27 uVec31 J) = true := by decide
lemma hPPT_odd_1_27 : checkPolyL3LinB 34 ⟨1, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨27, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨27, by omega⟩ - uNum ⟨1, by omega⟩ ⟨27, by omega⟩ J) = true := by
  have h1 : uNum ⟨1, by omega⟩ ⟨27, by omega⟩ = vecAt 1 27 uVec31 := rfl
  rw [h1]; exact hPPT_odd_1_27_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_2_18_raw : checkPolyL3LinB 34 ⟨2, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨18, by omega⟩ + vecAt 2 18 uVec43 J) = true := by decide
lemma hPPT_even_2_18 : checkPolyL3LinB 34 ⟨2, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨18, by omega⟩ + uNum ⟨2, by omega⟩ ⟨18, by omega⟩ J) = true := by
  have h1 : uNum ⟨2, by omega⟩ ⟨18, by omega⟩ = vecAt 2 18 uVec43 := rfl
  rw [h1]; exact hPPT_even_2_18_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_2_18_raw : checkPolyL3LinB 34 ⟨2, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨17, by omega⟩, ⟨19, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨18, by omega⟩ - vecAt 2 18 uVec43 J) = true := by decide
lemma hPPT_odd_2_18 : checkPolyL3LinB 34 ⟨2, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨17, by omega⟩, ⟨19, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨18, by omega⟩ - uNum ⟨2, by omega⟩ ⟨18, by omega⟩ J) = true := by
  have h1 : uNum ⟨2, by omega⟩ ⟨18, by omega⟩ = vecAt 2 18 uVec43 := rfl
  rw [h1]; exact hPPT_odd_2_18_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_3_9_raw : checkPolyL3LinB 34 ⟨3, by omega⟩ ⟨9, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨9, by omega⟩ + vecAt 3 9 uVec55 J) = true := by decide
lemma hPPT_even_3_9 : checkPolyL3LinB 34 ⟨3, by omega⟩ ⟨9, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨9, by omega⟩ + uNum ⟨3, by omega⟩ ⟨9, by omega⟩ J) = true := by
  have h1 : uNum ⟨3, by omega⟩ ⟨9, by omega⟩ = vecAt 3 9 uVec55 := rfl
  rw [h1]; exact hPPT_even_3_9_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_3_9_raw : checkPolyL3LinB 34 ⟨3, by omega⟩ ⟨9, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨9, by omega⟩ - vecAt 3 9 uVec55 J) = true := by decide
lemma hPPT_odd_3_9 : checkPolyL3LinB 34 ⟨3, by omega⟩ ⟨9, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨9, by omega⟩ - uNum ⟨3, by omega⟩ ⟨9, by omega⟩ J) = true := by
  have h1 : uNum ⟨3, by omega⟩ ⟨9, by omega⟩ = vecAt 3 9 uVec55 := rfl
  rw [h1]; exact hPPT_odd_3_9_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_3_33_raw : checkPolyL3LinB 34 ⟨3, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨33, by omega⟩ + vecAt 3 33 uVec67 J) = true := by decide
lemma hPPT_even_3_33 : checkPolyL3LinB 34 ⟨3, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨33, by omega⟩ + uNum ⟨3, by omega⟩ ⟨33, by omega⟩ J) = true := by
  have h1 : uNum ⟨3, by omega⟩ ⟨33, by omega⟩ = vecAt 3 33 uVec67 := rfl
  rw [h1]; exact hPPT_even_3_33_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_3_33_raw : checkPolyL3LinB 34 ⟨3, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨33, by omega⟩ - vecAt 3 33 uVec67 J) = true := by decide
lemma hPPT_odd_3_33 : checkPolyL3LinB 34 ⟨3, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨33, by omega⟩ - uNum ⟨3, by omega⟩ ⟨33, by omega⟩ J) = true := by
  have h1 : uNum ⟨3, by omega⟩ ⟨33, by omega⟩ = vecAt 3 33 uVec67 := rfl
  rw [h1]; exact hPPT_odd_3_33_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_4_26_raw : checkPolyL3LinB 34 ⟨4, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨26, by omega⟩ + vecAt 4 26 uVec79 J) = true := by decide
lemma hPPT_even_4_26 : checkPolyL3LinB 34 ⟨4, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨26, by omega⟩ + uNum ⟨4, by omega⟩ ⟨26, by omega⟩ J) = true := by
  have h1 : uNum ⟨4, by omega⟩ ⟨26, by omega⟩ = vecAt 4 26 uVec79 := rfl
  rw [h1]; exact hPPT_even_4_26_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_4_26_raw : checkPolyL3LinB 34 ⟨4, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨26, by omega⟩ - vecAt 4 26 uVec79 J) = true := by decide
lemma hPPT_odd_4_26 : checkPolyL3LinB 34 ⟨4, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨26, by omega⟩ - uNum ⟨4, by omega⟩ ⟨26, by omega⟩ J) = true := by
  have h1 : uNum ⟨4, by omega⟩ ⟨26, by omega⟩ = vecAt 4 26 uVec79 := rfl
  rw [h1]; exact hPPT_odd_4_26_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_5_19_raw : checkPolyL3LinB 34 ⟨5, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨19, by omega⟩ + vecAt 5 19 uVec91 J) = true := by decide
lemma hPPT_even_5_19 : checkPolyL3LinB 34 ⟨5, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨19, by omega⟩ + uNum ⟨5, by omega⟩ ⟨19, by omega⟩ J) = true := by
  have h1 : uNum ⟨5, by omega⟩ ⟨19, by omega⟩ = vecAt 5 19 uVec91 := rfl
  rw [h1]; exact hPPT_even_5_19_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_5_19_raw : checkPolyL3LinB 34 ⟨5, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨19, by omega⟩ - vecAt 5 19 uVec91 J) = true := by decide
lemma hPPT_odd_5_19 : checkPolyL3LinB 34 ⟨5, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨19, by omega⟩ - uNum ⟨5, by omega⟩ ⟨19, by omega⟩ J) = true := by
  have h1 : uNum ⟨5, by omega⟩ ⟨19, by omega⟩ = vecAt 5 19 uVec91 := rfl
  rw [h1]; exact hPPT_odd_5_19_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_6_14_raw : checkPolyL3LinB 34 ⟨6, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨14, by omega⟩ + vecAt 6 14 uVec103 J) = true := by decide
lemma hPPT_even_6_14 : checkPolyL3LinB 34 ⟨6, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨14, by omega⟩ + uNum ⟨6, by omega⟩ ⟨14, by omega⟩ J) = true := by
  have h1 : uNum ⟨6, by omega⟩ ⟨14, by omega⟩ = vecAt 6 14 uVec103 := rfl
  rw [h1]; exact hPPT_even_6_14_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_6_14_raw : checkPolyL3LinB 34 ⟨6, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨14, by omega⟩ - vecAt 6 14 uVec103 J) = true := by decide
lemma hPPT_odd_6_14 : checkPolyL3LinB 34 ⟨6, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨14, by omega⟩ - uNum ⟨6, by omega⟩ ⟨14, by omega⟩ J) = true := by
  have h1 : uNum ⟨6, by omega⟩ ⟨14, by omega⟩ = vecAt 6 14 uVec103 := rfl
  rw [h1]; exact hPPT_odd_6_14_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_7_9_raw : checkPolyL3LinB 34 ⟨7, by omega⟩ ⟨9, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨9, by omega⟩ + vecAt 7 9 uVec115 J) = true := by decide
lemma hPPT_even_7_9 : checkPolyL3LinB 34 ⟨7, by omega⟩ ⟨9, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨9, by omega⟩ + uNum ⟨7, by omega⟩ ⟨9, by omega⟩ J) = true := by
  have h1 : uNum ⟨7, by omega⟩ ⟨9, by omega⟩ = vecAt 7 9 uVec115 := rfl
  rw [h1]; exact hPPT_even_7_9_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_7_9_raw : checkPolyL3LinB 34 ⟨7, by omega⟩ ⟨9, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨9, by omega⟩ - vecAt 7 9 uVec115 J) = true := by decide
lemma hPPT_odd_7_9 : checkPolyL3LinB 34 ⟨7, by omega⟩ ⟨9, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨9, by omega⟩ - uNum ⟨7, by omega⟩ ⟨9, by omega⟩ J) = true := by
  have h1 : uNum ⟨7, by omega⟩ ⟨9, by omega⟩ = vecAt 7 9 uVec115 := rfl
  rw [h1]; exact hPPT_odd_7_9_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_7_33_raw : checkPolyL3LinB 34 ⟨7, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨33, by omega⟩ + vecAt 7 33 uVec127 J) = true := by decide
lemma hPPT_even_7_33 : checkPolyL3LinB 34 ⟨7, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨33, by omega⟩ + uNum ⟨7, by omega⟩ ⟨33, by omega⟩ J) = true := by
  have h1 : uNum ⟨7, by omega⟩ ⟨33, by omega⟩ = vecAt 7 33 uVec127 := rfl
  rw [h1]; exact hPPT_even_7_33_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_7_33_raw : checkPolyL3LinB 34 ⟨7, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨33, by omega⟩ - vecAt 7 33 uVec127 J) = true := by decide
lemma hPPT_odd_7_33 : checkPolyL3LinB 34 ⟨7, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨33, by omega⟩ - uNum ⟨7, by omega⟩ ⟨33, by omega⟩ J) = true := by
  have h1 : uNum ⟨7, by omega⟩ ⟨33, by omega⟩ = vecAt 7 33 uVec127 := rfl
  rw [h1]; exact hPPT_odd_7_33_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_8_30_raw : checkPolyL3LinB 34 ⟨8, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨30, by omega⟩ + vecAt 8 30 uVec139 J) = true := by decide
lemma hPPT_even_8_30 : checkPolyL3LinB 34 ⟨8, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨30, by omega⟩ + uNum ⟨8, by omega⟩ ⟨30, by omega⟩ J) = true := by
  have h1 : uNum ⟨8, by omega⟩ ⟨30, by omega⟩ = vecAt 8 30 uVec139 := rfl
  rw [h1]; exact hPPT_even_8_30_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_8_30_raw : checkPolyL3LinB 34 ⟨8, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨30, by omega⟩ - vecAt 8 30 uVec139 J) = true := by decide
lemma hPPT_odd_8_30 : checkPolyL3LinB 34 ⟨8, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨30, by omega⟩ - uNum ⟨8, by omega⟩ ⟨30, by omega⟩ J) = true := by
  have h1 : uNum ⟨8, by omega⟩ ⟨30, by omega⟩ = vecAt 8 30 uVec139 := rfl
  rw [h1]; exact hPPT_odd_8_30_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_9_27_raw : checkPolyL3LinB 34 ⟨9, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨27, by omega⟩ + vecAt 9 27 uVec151 J) = true := by decide
lemma hPPT_even_9_27 : checkPolyL3LinB 34 ⟨9, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨27, by omega⟩ + uNum ⟨9, by omega⟩ ⟨27, by omega⟩ J) = true := by
  have h1 : uNum ⟨9, by omega⟩ ⟨27, by omega⟩ = vecAt 9 27 uVec151 := rfl
  rw [h1]; exact hPPT_even_9_27_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_9_27_raw : checkPolyL3LinB 34 ⟨9, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨27, by omega⟩ - vecAt 9 27 uVec151 J) = true := by decide
lemma hPPT_odd_9_27 : checkPolyL3LinB 34 ⟨9, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨27, by omega⟩ - uNum ⟨9, by omega⟩ ⟨27, by omega⟩ J) = true := by
  have h1 : uNum ⟨9, by omega⟩ ⟨27, by omega⟩ = vecAt 9 27 uVec151 := rfl
  rw [h1]; exact hPPT_odd_9_27_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_10_26_raw : checkPolyL3LinB 34 ⟨10, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨26, by omega⟩ + vecAt 10 26 uVec163 J) = true := by decide
lemma hPPT_even_10_26 : checkPolyL3LinB 34 ⟨10, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨26, by omega⟩ + uNum ⟨10, by omega⟩ ⟨26, by omega⟩ J) = true := by
  have h1 : uNum ⟨10, by omega⟩ ⟨26, by omega⟩ = vecAt 10 26 uVec163 := rfl
  rw [h1]; exact hPPT_even_10_26_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_10_26_raw : checkPolyL3LinB 34 ⟨10, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨26, by omega⟩ - vecAt 10 26 uVec163 J) = true := by decide
lemma hPPT_odd_10_26 : checkPolyL3LinB 34 ⟨10, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨26, by omega⟩ - uNum ⟨10, by omega⟩ ⟨26, by omega⟩ J) = true := by
  have h1 : uNum ⟨10, by omega⟩ ⟨26, by omega⟩ = vecAt 10 26 uVec163 := rfl
  rw [h1]; exact hPPT_odd_10_26_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_11_25_raw : checkPolyL3LinB 34 ⟨11, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨25, by omega⟩ + vecAt 11 25 uVec175 J) = true := by decide
lemma hPPT_even_11_25 : checkPolyL3LinB 34 ⟨11, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨25, by omega⟩ + uNum ⟨11, by omega⟩ ⟨25, by omega⟩ J) = true := by
  have h1 : uNum ⟨11, by omega⟩ ⟨25, by omega⟩ = vecAt 11 25 uVec175 := rfl
  rw [h1]; exact hPPT_even_11_25_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_11_25_raw : checkPolyL3LinB 34 ⟨11, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨25, by omega⟩ - vecAt 11 25 uVec175 J) = true := by decide
lemma hPPT_odd_11_25 : checkPolyL3LinB 34 ⟨11, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨25, by omega⟩ - uNum ⟨11, by omega⟩ ⟨25, by omega⟩ J) = true := by
  have h1 : uNum ⟨11, by omega⟩ ⟨25, by omega⟩ = vecAt 11 25 uVec175 := rfl
  rw [h1]; exact hPPT_odd_11_25_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_12_26_raw : checkPolyL3LinB 34 ⟨12, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨26, by omega⟩ + vecAt 12 26 uVec187 J) = true := by decide
lemma hPPT_even_12_26 : checkPolyL3LinB 34 ⟨12, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨26, by omega⟩ + uNum ⟨12, by omega⟩ ⟨26, by omega⟩ J) = true := by
  have h1 : uNum ⟨12, by omega⟩ ⟨26, by omega⟩ = vecAt 12 26 uVec187 := rfl
  rw [h1]; exact hPPT_even_12_26_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_12_26_raw : checkPolyL3LinB 34 ⟨12, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨26, by omega⟩ - vecAt 12 26 uVec187 J) = true := by decide
lemma hPPT_odd_12_26 : checkPolyL3LinB 34 ⟨12, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨26, by omega⟩ - uNum ⟨12, by omega⟩ ⟨26, by omega⟩ J) = true := by
  have h1 : uNum ⟨12, by omega⟩ ⟨26, by omega⟩ = vecAt 12 26 uVec187 := rfl
  rw [h1]; exact hPPT_odd_12_26_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_13_27_raw : checkPolyL3LinB 34 ⟨13, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨13, by omega⟩ ⟨27, by omega⟩ + vecAt 13 27 uVec199 J) = true := by decide
lemma hPPT_even_13_27 : checkPolyL3LinB 34 ⟨13, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨13, by omega⟩ ⟨27, by omega⟩ + uNum ⟨13, by omega⟩ ⟨27, by omega⟩ J) = true := by
  have h1 : uNum ⟨13, by omega⟩ ⟨27, by omega⟩ = vecAt 13 27 uVec199 := rfl
  rw [h1]; exact hPPT_even_13_27_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_13_27_raw : checkPolyL3LinB 34 ⟨13, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨13, by omega⟩ ⟨27, by omega⟩ - vecAt 13 27 uVec199 J) = true := by decide
lemma hPPT_odd_13_27 : checkPolyL3LinB 34 ⟨13, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨13, by omega⟩ ⟨27, by omega⟩ - uNum ⟨13, by omega⟩ ⟨27, by omega⟩ J) = true := by
  have h1 : uNum ⟨13, by omega⟩ ⟨27, by omega⟩ = vecAt 13 27 uVec199 := rfl
  rw [h1]; exact hPPT_odd_13_27_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_14_30_raw : checkPolyL3LinB 34 ⟨14, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨14, by omega⟩ ⟨30, by omega⟩ + vecAt 14 30 uVec211 J) = true := by decide
lemma hPPT_even_14_30 : checkPolyL3LinB 34 ⟨14, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨14, by omega⟩ ⟨30, by omega⟩ + uNum ⟨14, by omega⟩ ⟨30, by omega⟩ J) = true := by
  have h1 : uNum ⟨14, by omega⟩ ⟨30, by omega⟩ = vecAt 14 30 uVec211 := rfl
  rw [h1]; exact hPPT_even_14_30_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_14_30_raw : checkPolyL3LinB 34 ⟨14, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨14, by omega⟩ ⟨30, by omega⟩ - vecAt 14 30 uVec211 J) = true := by decide
lemma hPPT_odd_14_30 : checkPolyL3LinB 34 ⟨14, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨14, by omega⟩ ⟨30, by omega⟩ - uNum ⟨14, by omega⟩ ⟨30, by omega⟩ J) = true := by
  have h1 : uNum ⟨14, by omega⟩ ⟨30, by omega⟩ = vecAt 14 30 uVec211 := rfl
  rw [h1]; exact hPPT_odd_14_30_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_15_33_raw : checkPolyL3LinB 34 ⟨15, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨15, by omega⟩ ⟨33, by omega⟩ + vecAt 15 33 uVec223 J) = true := by decide
lemma hPPT_even_15_33 : checkPolyL3LinB 34 ⟨15, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨15, by omega⟩ ⟨33, by omega⟩ + uNum ⟨15, by omega⟩ ⟨33, by omega⟩ J) = true := by
  have h1 : uNum ⟨15, by omega⟩ ⟨33, by omega⟩ = vecAt 15 33 uVec223 := rfl
  rw [h1]; exact hPPT_even_15_33_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_15_33_raw : checkPolyL3LinB 34 ⟨15, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨15, by omega⟩ ⟨33, by omega⟩ - vecAt 15 33 uVec223 J) = true := by decide
lemma hPPT_odd_15_33 : checkPolyL3LinB 34 ⟨15, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨15, by omega⟩ ⟨33, by omega⟩ - uNum ⟨15, by omega⟩ ⟨33, by omega⟩ J) = true := by
  have h1 : uNum ⟨15, by omega⟩ ⟨33, by omega⟩ = vecAt 15 33 uVec223 := rfl
  rw [h1]; exact hPPT_odd_15_33_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_17_19_raw : checkPolyL3LinB 34 ⟨17, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨17, by omega⟩ ⟨19, by omega⟩ + vecAt 17 19 uVec235 J) = true := by decide
lemma hPPT_even_17_19 : checkPolyL3LinB 34 ⟨17, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨17, by omega⟩ ⟨19, by omega⟩ + uNum ⟨17, by omega⟩ ⟨19, by omega⟩ J) = true := by
  have h1 : uNum ⟨17, by omega⟩ ⟨19, by omega⟩ = vecAt 17 19 uVec235 := rfl
  rw [h1]; exact hPPT_even_17_19_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_17_19_raw : checkPolyL3LinB 34 ⟨17, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨17, by omega⟩ ⟨19, by omega⟩ - vecAt 17 19 uVec235 J) = true := by decide
lemma hPPT_odd_17_19 : checkPolyL3LinB 34 ⟨17, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨17, by omega⟩ ⟨19, by omega⟩ - uNum ⟨17, by omega⟩ ⟨19, by omega⟩ J) = true := by
  have h1 : uNum ⟨17, by omega⟩ ⟨19, by omega⟩ = vecAt 17 19 uVec235 := rfl
  rw [h1]; exact hPPT_odd_17_19_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_18_26_raw : checkPolyL3LinB 34 ⟨18, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨18, by omega⟩ ⟨26, by omega⟩ + vecAt 18 26 uVec247 J) = true := by decide
lemma hPPT_even_18_26 : checkPolyL3LinB 34 ⟨18, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨18, by omega⟩ ⟨26, by omega⟩ + uNum ⟨18, by omega⟩ ⟨26, by omega⟩ J) = true := by
  have h1 : uNum ⟨18, by omega⟩ ⟨26, by omega⟩ = vecAt 18 26 uVec247 := rfl
  rw [h1]; exact hPPT_even_18_26_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_18_26_raw : checkPolyL3LinB 34 ⟨18, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨18, by omega⟩ ⟨26, by omega⟩ - vecAt 18 26 uVec247 J) = true := by decide
lemma hPPT_odd_18_26 : checkPolyL3LinB 34 ⟨18, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨18, by omega⟩ ⟨26, by omega⟩ - uNum ⟨18, by omega⟩ ⟨26, by omega⟩ J) = true := by
  have h1 : uNum ⟨18, by omega⟩ ⟨26, by omega⟩ = vecAt 18 26 uVec247 := rfl
  rw [h1]; exact hPPT_odd_18_26_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_19_33_raw : checkPolyL3LinB 34 ⟨19, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨19, by omega⟩ ⟨33, by omega⟩ + vecAt 19 33 uVec259 J) = true := by decide
lemma hPPT_even_19_33 : checkPolyL3LinB 34 ⟨19, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨19, by omega⟩ ⟨33, by omega⟩ + uNum ⟨19, by omega⟩ ⟨33, by omega⟩ J) = true := by
  have h1 : uNum ⟨19, by omega⟩ ⟨33, by omega⟩ = vecAt 19 33 uVec259 := rfl
  rw [h1]; exact hPPT_even_19_33_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_19_33_raw : checkPolyL3LinB 34 ⟨19, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨19, by omega⟩ ⟨33, by omega⟩ - vecAt 19 33 uVec259 J) = true := by decide
lemma hPPT_odd_19_33 : checkPolyL3LinB 34 ⟨19, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨19, by omega⟩ ⟨33, by omega⟩ - uNum ⟨19, by omega⟩ ⟨33, by omega⟩ J) = true := by
  have h1 : uNum ⟨19, by omega⟩ ⟨33, by omega⟩ = vecAt 19 33 uVec259 := rfl
  rw [h1]; exact hPPT_odd_19_33_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_21_27_raw : checkPolyL3LinB 34 ⟨21, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨21, by omega⟩ ⟨27, by omega⟩ + vecAt 21 27 uVec271 J) = true := by decide
lemma hPPT_even_21_27 : checkPolyL3LinB 34 ⟨21, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨21, by omega⟩ ⟨27, by omega⟩ + uNum ⟨21, by omega⟩ ⟨27, by omega⟩ J) = true := by
  have h1 : uNum ⟨21, by omega⟩ ⟨27, by omega⟩ = vecAt 21 27 uVec271 := rfl
  rw [h1]; exact hPPT_even_21_27_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_21_27_raw : checkPolyL3LinB 34 ⟨21, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨21, by omega⟩ ⟨27, by omega⟩ - vecAt 21 27 uVec271 J) = true := by decide
lemma hPPT_odd_21_27 : checkPolyL3LinB 34 ⟨21, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨21, by omega⟩ ⟨27, by omega⟩ - uNum ⟨21, by omega⟩ ⟨27, by omega⟩ J) = true := by
  have h1 : uNum ⟨21, by omega⟩ ⟨27, by omega⟩ = vecAt 21 27 uVec271 := rfl
  rw [h1]; exact hPPT_odd_21_27_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_23_25_raw : checkPolyL3LinB 34 ⟨23, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨23, by omega⟩ ⟨25, by omega⟩ + vecAt 23 25 uVec283 J) = true := by decide
lemma hPPT_even_23_25 : checkPolyL3LinB 34 ⟨23, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨23, by omega⟩ ⟨25, by omega⟩ + uNum ⟨23, by omega⟩ ⟨25, by omega⟩ J) = true := by
  have h1 : uNum ⟨23, by omega⟩ ⟨25, by omega⟩ = vecAt 23 25 uVec283 := rfl
  rw [h1]; exact hPPT_even_23_25_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_23_25_raw : checkPolyL3LinB 34 ⟨23, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨23, by omega⟩ ⟨25, by omega⟩ - vecAt 23 25 uVec283 J) = true := by decide
lemma hPPT_odd_23_25 : checkPolyL3LinB 34 ⟨23, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨23, by omega⟩ ⟨25, by omega⟩ - uNum ⟨23, by omega⟩ ⟨25, by omega⟩ J) = true := by
  have h1 : uNum ⟨23, by omega⟩ ⟨25, by omega⟩ = vecAt 23 25 uVec283 := rfl
  rw [h1]; exact hPPT_odd_23_25_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_25_27_raw : checkPolyL3LinB 34 ⟨25, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨25, by omega⟩ ⟨27, by omega⟩ + vecAt 25 27 uVec295 J) = true := by decide
lemma hPPT_even_25_27 : checkPolyL3LinB 34 ⟨25, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨25, by omega⟩ ⟨27, by omega⟩ + uNum ⟨25, by omega⟩ ⟨27, by omega⟩ J) = true := by
  have h1 : uNum ⟨25, by omega⟩ ⟨27, by omega⟩ = vecAt 25 27 uVec295 := rfl
  rw [h1]; exact hPPT_even_25_27_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_25_27_raw : checkPolyL3LinB 34 ⟨25, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨25, by omega⟩ ⟨27, by omega⟩ - vecAt 25 27 uVec295 J) = true := by decide
lemma hPPT_odd_25_27 : checkPolyL3LinB 34 ⟨25, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨25, by omega⟩ ⟨27, by omega⟩ - uNum ⟨25, by omega⟩ ⟨27, by omega⟩ J) = true := by
  have h1 : uNum ⟨25, by omega⟩ ⟨27, by omega⟩ = vecAt 25 27 uVec295 := rfl
  rw [h1]; exact hPPT_odd_25_27_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_27_33_raw : checkPolyL3LinB 34 ⟨27, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨27, by omega⟩ ⟨33, by omega⟩ + vecAt 27 33 uVec307 J) = true := by decide
lemma hPPT_even_27_33 : checkPolyL3LinB 34 ⟨27, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨27, by omega⟩ ⟨33, by omega⟩ + uNum ⟨27, by omega⟩ ⟨33, by omega⟩ J) = true := by
  have h1 : uNum ⟨27, by omega⟩ ⟨33, by omega⟩ = vecAt 27 33 uVec307 := rfl
  rw [h1]; exact hPPT_even_27_33_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_27_33_raw : checkPolyL3LinB 34 ⟨27, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨27, by omega⟩ ⟨33, by omega⟩ - vecAt 27 33 uVec307 J) = true := by decide
lemma hPPT_odd_27_33 : checkPolyL3LinB 34 ⟨27, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨27, by omega⟩ ⟨33, by omega⟩ - uNum ⟨27, by omega⟩ ⟨33, by omega⟩ J) = true := by
  have h1 : uNum ⟨27, by omega⟩ ⟨33, by omega⟩ = vecAt 27 33 uVec307 := rfl
  rw [h1]; exact hPPT_odd_27_33_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_31_33_raw : checkPolyL3LinB 34 ⟨31, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨31, by omega⟩ ⟨33, by omega⟩ + vecAt 31 33 uVec319 J) = true := by decide
lemma hPPT_even_31_33 : checkPolyL3LinB 34 ⟨31, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨31, by omega⟩ ⟨33, by omega⟩ + uNum ⟨31, by omega⟩ ⟨33, by omega⟩ J) = true := by
  have h1 : uNum ⟨31, by omega⟩ ⟨33, by omega⟩ = vecAt 31 33 uVec319 := rfl
  rw [h1]; exact hPPT_even_31_33_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_31_33_raw : checkPolyL3LinB 34 ⟨31, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨31, by omega⟩ ⟨33, by omega⟩ - vecAt 31 33 uVec319 J) = true := by decide
lemma hPPT_odd_31_33 : checkPolyL3LinB 34 ⟨31, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨31, by omega⟩ ⟨33, by omega⟩ - uNum ⟨31, by omega⟩ ⟨33, by omega⟩ J) = true := by
  have h1 : uNum ⟨31, by omega⟩ ⟨33, by omega⟩ = vecAt 31 33 uVec319 := rfl
  rw [h1]; exact hPPT_odd_31_33_raw

end PIQEC.Lower.N34
