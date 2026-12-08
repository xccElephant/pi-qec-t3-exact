import PIQEC.Lower.N33Blocks.DataWUQ

namespace PIQEC.Lower.N33
open PIQEC.Lower PIQEC.Lower.ThreeCopy

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_0_12_raw : checkPolyL3LinB 33 ⟨0, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [⟨12, by omega⟩] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨12, by omega⟩ + vecAt 0 12 uVec6 J) = true := by decide
lemma hPPT_even_0_12 : checkPolyL3LinB 33 ⟨0, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [⟨12, by omega⟩] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨12, by omega⟩ + uNum ⟨0, by omega⟩ ⟨12, by omega⟩ J) = true := by
  have h1 : uNum ⟨0, by omega⟩ ⟨12, by omega⟩ = vecAt 0 12 uVec6 := rfl
  rw [h1]; exact hPPT_even_0_12_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_0_12_raw : checkPolyL3LinB 33 ⟨0, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨12, by omega⟩ - vecAt 0 12 uVec6 J) = true := by decide
lemma hPPT_odd_0_12 : checkPolyL3LinB 33 ⟨0, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨12, by omega⟩ - uNum ⟨0, by omega⟩ ⟨12, by omega⟩ J) = true := by
  have h1 : uNum ⟨0, by omega⟩ ⟨12, by omega⟩ = vecAt 0 12 uVec6 := rfl
  rw [h1]; exact hPPT_odd_0_12_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_1_3_raw : checkPolyL3LinB 33 ⟨1, by omega⟩ ⟨3, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨3, by omega⟩ + vecAt 1 3 uVec18 J) = true := by decide
lemma hPPT_even_1_3 : checkPolyL3LinB 33 ⟨1, by omega⟩ ⟨3, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨3, by omega⟩ + uNum ⟨1, by omega⟩ ⟨3, by omega⟩ J) = true := by
  have h1 : uNum ⟨1, by omega⟩ ⟨3, by omega⟩ = vecAt 1 3 uVec18 := rfl
  rw [h1]; exact hPPT_even_1_3_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_1_3_raw : checkPolyL3LinB 33 ⟨1, by omega⟩ ⟨3, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨3, by omega⟩ - vecAt 1 3 uVec18 J) = true := by decide
lemma hPPT_odd_1_3 : checkPolyL3LinB 33 ⟨1, by omega⟩ ⟨3, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨3, by omega⟩ - uNum ⟨1, by omega⟩ ⟨3, by omega⟩ J) = true := by
  have h1 : uNum ⟨1, by omega⟩ ⟨3, by omega⟩ = vecAt 1 3 uVec18 := rfl
  rw [h1]; exact hPPT_odd_1_3_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_1_27_raw : checkPolyL3LinB 33 ⟨1, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨26, by omega⟩, ⟨28, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨27, by omega⟩ + vecAt 1 27 uVec30 J) = true := by decide
lemma hPPT_even_1_27 : checkPolyL3LinB 33 ⟨1, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨26, by omega⟩, ⟨28, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨27, by omega⟩ + uNum ⟨1, by omega⟩ ⟨27, by omega⟩ J) = true := by
  have h1 : uNum ⟨1, by omega⟩ ⟨27, by omega⟩ = vecAt 1 27 uVec30 := rfl
  rw [h1]; exact hPPT_even_1_27_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_1_27_raw : checkPolyL3LinB 33 ⟨1, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨27, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨27, by omega⟩ - vecAt 1 27 uVec30 J) = true := by decide
lemma hPPT_odd_1_27 : checkPolyL3LinB 33 ⟨1, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨27, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨27, by omega⟩ - uNum ⟨1, by omega⟩ ⟨27, by omega⟩ J) = true := by
  have h1 : uNum ⟨1, by omega⟩ ⟨27, by omega⟩ = vecAt 1 27 uVec30 := rfl
  rw [h1]; exact hPPT_odd_1_27_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_2_18_raw : checkPolyL3LinB 33 ⟨2, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨18, by omega⟩ + vecAt 2 18 uVec42 J) = true := by decide
lemma hPPT_even_2_18 : checkPolyL3LinB 33 ⟨2, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨18, by omega⟩ + uNum ⟨2, by omega⟩ ⟨18, by omega⟩ J) = true := by
  have h1 : uNum ⟨2, by omega⟩ ⟨18, by omega⟩ = vecAt 2 18 uVec42 := rfl
  rw [h1]; exact hPPT_even_2_18_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_2_18_raw : checkPolyL3LinB 33 ⟨2, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨17, by omega⟩, ⟨19, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨18, by omega⟩ - vecAt 2 18 uVec42 J) = true := by decide
lemma hPPT_odd_2_18 : checkPolyL3LinB 33 ⟨2, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨17, by omega⟩, ⟨19, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨18, by omega⟩ - uNum ⟨2, by omega⟩ ⟨18, by omega⟩ J) = true := by
  have h1 : uNum ⟨2, by omega⟩ ⟨18, by omega⟩ = vecAt 2 18 uVec42 := rfl
  rw [h1]; exact hPPT_odd_2_18_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_3_11_raw : checkPolyL3LinB 33 ⟨3, by omega⟩ ⟨11, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨11, by omega⟩ + vecAt 3 11 uVec54 J) = true := by decide
lemma hPPT_even_3_11 : checkPolyL3LinB 33 ⟨3, by omega⟩ ⟨11, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨11, by omega⟩ + uNum ⟨3, by omega⟩ ⟨11, by omega⟩ J) = true := by
  have h1 : uNum ⟨3, by omega⟩ ⟨11, by omega⟩ = vecAt 3 11 uVec54 := rfl
  rw [h1]; exact hPPT_even_3_11_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_3_11_raw : checkPolyL3LinB 33 ⟨3, by omega⟩ ⟨11, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨11, by omega⟩ - vecAt 3 11 uVec54 J) = true := by decide
lemma hPPT_odd_3_11 : checkPolyL3LinB 33 ⟨3, by omega⟩ ⟨11, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨11, by omega⟩ - uNum ⟨3, by omega⟩ ⟨11, by omega⟩ J) = true := by
  have h1 : uNum ⟨3, by omega⟩ ⟨11, by omega⟩ = vecAt 3 11 uVec54 := rfl
  rw [h1]; exact hPPT_odd_3_11_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_4_4_raw : checkPolyL3LinB 33 ⟨4, by omega⟩ ⟨4, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨4, by omega⟩ + vecAt 4 4 uVec66 J) = true := by decide
lemma hPPT_even_4_4 : checkPolyL3LinB 33 ⟨4, by omega⟩ ⟨4, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨4, by omega⟩ + uNum ⟨4, by omega⟩ ⟨4, by omega⟩ J) = true := by
  have h1 : uNum ⟨4, by omega⟩ ⟨4, by omega⟩ = vecAt 4 4 uVec66 := rfl
  rw [h1]; exact hPPT_even_4_4_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_4_4_raw : checkPolyL3LinB 33 ⟨4, by omega⟩ ⟨4, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨4, by omega⟩ - vecAt 4 4 uVec66 J) = true := by decide
lemma hPPT_odd_4_4 : checkPolyL3LinB 33 ⟨4, by omega⟩ ⟨4, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨4, by omega⟩ - uNum ⟨4, by omega⟩ ⟨4, by omega⟩ J) = true := by
  have h1 : uNum ⟨4, by omega⟩ ⟨4, by omega⟩ = vecAt 4 4 uVec66 := rfl
  rw [h1]; exact hPPT_odd_4_4_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_4_28_raw : checkPolyL3LinB 33 ⟨4, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨28, by omega⟩ + vecAt 4 28 uVec78 J) = true := by decide
lemma hPPT_even_4_28 : checkPolyL3LinB 33 ⟨4, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨28, by omega⟩ + uNum ⟨4, by omega⟩ ⟨28, by omega⟩ J) = true := by
  have h1 : uNum ⟨4, by omega⟩ ⟨28, by omega⟩ = vecAt 4 28 uVec78 := rfl
  rw [h1]; exact hPPT_even_4_28_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_4_28_raw : checkPolyL3LinB 33 ⟨4, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨28, by omega⟩ - vecAt 4 28 uVec78 J) = true := by decide
lemma hPPT_odd_4_28 : checkPolyL3LinB 33 ⟨4, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨28, by omega⟩ - uNum ⟨4, by omega⟩ ⟨28, by omega⟩ J) = true := by
  have h1 : uNum ⟨4, by omega⟩ ⟨28, by omega⟩ = vecAt 4 28 uVec78 := rfl
  rw [h1]; exact hPPT_odd_4_28_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_5_23_raw : checkPolyL3LinB 33 ⟨5, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨23, by omega⟩ + vecAt 5 23 uVec90 J) = true := by decide
lemma hPPT_even_5_23 : checkPolyL3LinB 33 ⟨5, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨23, by omega⟩ + uNum ⟨5, by omega⟩ ⟨23, by omega⟩ J) = true := by
  have h1 : uNum ⟨5, by omega⟩ ⟨23, by omega⟩ = vecAt 5 23 uVec90 := rfl
  rw [h1]; exact hPPT_even_5_23_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_5_23_raw : checkPolyL3LinB 33 ⟨5, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨23, by omega⟩ - vecAt 5 23 uVec90 J) = true := by decide
lemma hPPT_odd_5_23 : checkPolyL3LinB 33 ⟨5, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨23, by omega⟩ - uNum ⟨5, by omega⟩ ⟨23, by omega⟩ J) = true := by
  have h1 : uNum ⟨5, by omega⟩ ⟨23, by omega⟩ = vecAt 5 23 uVec90 := rfl
  rw [h1]; exact hPPT_odd_5_23_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_6_18_raw : checkPolyL3LinB 33 ⟨6, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨18, by omega⟩ + vecAt 6 18 uVec102 J) = true := by decide
lemma hPPT_even_6_18 : checkPolyL3LinB 33 ⟨6, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨18, by omega⟩ + uNum ⟨6, by omega⟩ ⟨18, by omega⟩ J) = true := by
  have h1 : uNum ⟨6, by omega⟩ ⟨18, by omega⟩ = vecAt 6 18 uVec102 := rfl
  rw [h1]; exact hPPT_even_6_18_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_6_18_raw : checkPolyL3LinB 33 ⟨6, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨18, by omega⟩ - vecAt 6 18 uVec102 J) = true := by decide
lemma hPPT_odd_6_18 : checkPolyL3LinB 33 ⟨6, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨18, by omega⟩ - uNum ⟨6, by omega⟩ ⟨18, by omega⟩ J) = true := by
  have h1 : uNum ⟨6, by omega⟩ ⟨18, by omega⟩ = vecAt 6 18 uVec102 := rfl
  rw [h1]; exact hPPT_odd_6_18_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_7_15_raw : checkPolyL3LinB 33 ⟨7, by omega⟩ ⟨15, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨15, by omega⟩ + vecAt 7 15 uVec114 J) = true := by decide
lemma hPPT_even_7_15 : checkPolyL3LinB 33 ⟨7, by omega⟩ ⟨15, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨15, by omega⟩ + uNum ⟨7, by omega⟩ ⟨15, by omega⟩ J) = true := by
  have h1 : uNum ⟨7, by omega⟩ ⟨15, by omega⟩ = vecAt 7 15 uVec114 := rfl
  rw [h1]; exact hPPT_even_7_15_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_7_15_raw : checkPolyL3LinB 33 ⟨7, by omega⟩ ⟨15, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨15, by omega⟩ - vecAt 7 15 uVec114 J) = true := by decide
lemma hPPT_odd_7_15 : checkPolyL3LinB 33 ⟨7, by omega⟩ ⟨15, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨15, by omega⟩ - uNum ⟨7, by omega⟩ ⟨15, by omega⟩ J) = true := by
  have h1 : uNum ⟨7, by omega⟩ ⟨15, by omega⟩ = vecAt 7 15 uVec114 := rfl
  rw [h1]; exact hPPT_odd_7_15_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_8_12_raw : checkPolyL3LinB 33 ⟨8, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨12, by omega⟩ + vecAt 8 12 uVec126 J) = true := by decide
lemma hPPT_even_8_12 : checkPolyL3LinB 33 ⟨8, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨12, by omega⟩ + uNum ⟨8, by omega⟩ ⟨12, by omega⟩ J) = true := by
  have h1 : uNum ⟨8, by omega⟩ ⟨12, by omega⟩ = vecAt 8 12 uVec126 := rfl
  rw [h1]; exact hPPT_even_8_12_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_8_12_raw : checkPolyL3LinB 33 ⟨8, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨12, by omega⟩ - vecAt 8 12 uVec126 J) = true := by decide
lemma hPPT_odd_8_12 : checkPolyL3LinB 33 ⟨8, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨12, by omega⟩ - uNum ⟨8, by omega⟩ ⟨12, by omega⟩ J) = true := by
  have h1 : uNum ⟨8, by omega⟩ ⟨12, by omega⟩ = vecAt 8 12 uVec126 := rfl
  rw [h1]; exact hPPT_odd_8_12_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_9_11_raw : checkPolyL3LinB 33 ⟨9, by omega⟩ ⟨11, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨11, by omega⟩ + vecAt 9 11 uVec138 J) = true := by decide
lemma hPPT_even_9_11 : checkPolyL3LinB 33 ⟨9, by omega⟩ ⟨11, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨11, by omega⟩ + uNum ⟨9, by omega⟩ ⟨11, by omega⟩ J) = true := by
  have h1 : uNum ⟨9, by omega⟩ ⟨11, by omega⟩ = vecAt 9 11 uVec138 := rfl
  rw [h1]; exact hPPT_even_9_11_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_9_11_raw : checkPolyL3LinB 33 ⟨9, by omega⟩ ⟨11, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨11, by omega⟩ - vecAt 9 11 uVec138 J) = true := by decide
lemma hPPT_odd_9_11 : checkPolyL3LinB 33 ⟨9, by omega⟩ ⟨11, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨11, by omega⟩ - uNum ⟨9, by omega⟩ ⟨11, by omega⟩ J) = true := by
  have h1 : uNum ⟨9, by omega⟩ ⟨11, by omega⟩ = vecAt 9 11 uVec138 := rfl
  rw [h1]; exact hPPT_odd_9_11_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_10_10_raw : checkPolyL3LinB 33 ⟨10, by omega⟩ ⟨10, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨10, by omega⟩ + vecAt 10 10 uVec150 J) = true := by decide
lemma hPPT_even_10_10 : checkPolyL3LinB 33 ⟨10, by omega⟩ ⟨10, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨10, by omega⟩ + uNum ⟨10, by omega⟩ ⟨10, by omega⟩ J) = true := by
  have h1 : uNum ⟨10, by omega⟩ ⟨10, by omega⟩ = vecAt 10 10 uVec150 := rfl
  rw [h1]; exact hPPT_even_10_10_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_10_10_raw : checkPolyL3LinB 33 ⟨10, by omega⟩ ⟨10, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨10, by omega⟩ - vecAt 10 10 uVec150 J) = true := by decide
lemma hPPT_odd_10_10 : checkPolyL3LinB 33 ⟨10, by omega⟩ ⟨10, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨10, by omega⟩ - uNum ⟨10, by omega⟩ ⟨10, by omega⟩ J) = true := by
  have h1 : uNum ⟨10, by omega⟩ ⟨10, by omega⟩ = vecAt 10 10 uVec150 := rfl
  rw [h1]; exact hPPT_odd_10_10_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_11_11_raw : checkPolyL3LinB 33 ⟨11, by omega⟩ ⟨11, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨11, by omega⟩ + vecAt 11 11 uVec162 J) = true := by decide
lemma hPPT_even_11_11 : checkPolyL3LinB 33 ⟨11, by omega⟩ ⟨11, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨11, by omega⟩ + uNum ⟨11, by omega⟩ ⟨11, by omega⟩ J) = true := by
  have h1 : uNum ⟨11, by omega⟩ ⟨11, by omega⟩ = vecAt 11 11 uVec162 := rfl
  rw [h1]; exact hPPT_even_11_11_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_11_11_raw : checkPolyL3LinB 33 ⟨11, by omega⟩ ⟨11, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨11, by omega⟩ - vecAt 11 11 uVec162 J) = true := by decide
lemma hPPT_odd_11_11 : checkPolyL3LinB 33 ⟨11, by omega⟩ ⟨11, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨11, by omega⟩ - uNum ⟨11, by omega⟩ ⟨11, by omega⟩ J) = true := by
  have h1 : uNum ⟨11, by omega⟩ ⟨11, by omega⟩ = vecAt 11 11 uVec162 := rfl
  rw [h1]; exact hPPT_odd_11_11_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_12_12_raw : checkPolyL3LinB 33 ⟨12, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨12, by omega⟩ + vecAt 12 12 uVec174 J) = true := by decide
lemma hPPT_even_12_12 : checkPolyL3LinB 33 ⟨12, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨12, by omega⟩ + uNum ⟨12, by omega⟩ ⟨12, by omega⟩ J) = true := by
  have h1 : uNum ⟨12, by omega⟩ ⟨12, by omega⟩ = vecAt 12 12 uVec174 := rfl
  rw [h1]; exact hPPT_even_12_12_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_12_12_raw : checkPolyL3LinB 33 ⟨12, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨12, by omega⟩ - vecAt 12 12 uVec174 J) = true := by decide
lemma hPPT_odd_12_12 : checkPolyL3LinB 33 ⟨12, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨12, by omega⟩ - uNum ⟨12, by omega⟩ ⟨12, by omega⟩ J) = true := by
  have h1 : uNum ⟨12, by omega⟩ ⟨12, by omega⟩ = vecAt 12 12 uVec174 := rfl
  rw [h1]; exact hPPT_odd_12_12_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_13_15_raw : checkPolyL3LinB 33 ⟨13, by omega⟩ ⟨15, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩] (fun J => kQU * qNum J ⟨13, by omega⟩ ⟨15, by omega⟩ + vecAt 13 15 uVec186 J) = true := by decide
lemma hPPT_even_13_15 : checkPolyL3LinB 33 ⟨13, by omega⟩ ⟨15, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩] (fun J => kQU * qNum J ⟨13, by omega⟩ ⟨15, by omega⟩ + uNum ⟨13, by omega⟩ ⟨15, by omega⟩ J) = true := by
  have h1 : uNum ⟨13, by omega⟩ ⟨15, by omega⟩ = vecAt 13 15 uVec186 := rfl
  rw [h1]; exact hPPT_even_13_15_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_13_15_raw : checkPolyL3LinB 33 ⟨13, by omega⟩ ⟨15, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩] (fun J => kQU * qNum J ⟨13, by omega⟩ ⟨15, by omega⟩ - vecAt 13 15 uVec186 J) = true := by decide
lemma hPPT_odd_13_15 : checkPolyL3LinB 33 ⟨13, by omega⟩ ⟨15, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩] (fun J => kQU * qNum J ⟨13, by omega⟩ ⟨15, by omega⟩ - uNum ⟨13, by omega⟩ ⟨15, by omega⟩ J) = true := by
  have h1 : uNum ⟨13, by omega⟩ ⟨15, by omega⟩ = vecAt 13 15 uVec186 := rfl
  rw [h1]; exact hPPT_odd_13_15_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_14_18_raw : checkPolyL3LinB 33 ⟨14, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨14, by omega⟩ ⟨18, by omega⟩ + vecAt 14 18 uVec198 J) = true := by decide
lemma hPPT_even_14_18 : checkPolyL3LinB 33 ⟨14, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨14, by omega⟩ ⟨18, by omega⟩ + uNum ⟨14, by omega⟩ ⟨18, by omega⟩ J) = true := by
  have h1 : uNum ⟨14, by omega⟩ ⟨18, by omega⟩ = vecAt 14 18 uVec198 := rfl
  rw [h1]; exact hPPT_even_14_18_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_14_18_raw : checkPolyL3LinB 33 ⟨14, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩] (fun J => kQU * qNum J ⟨14, by omega⟩ ⟨18, by omega⟩ - vecAt 14 18 uVec198 J) = true := by decide
lemma hPPT_odd_14_18 : checkPolyL3LinB 33 ⟨14, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩] (fun J => kQU * qNum J ⟨14, by omega⟩ ⟨18, by omega⟩ - uNum ⟨14, by omega⟩ ⟨18, by omega⟩ J) = true := by
  have h1 : uNum ⟨14, by omega⟩ ⟨18, by omega⟩ = vecAt 14 18 uVec198 := rfl
  rw [h1]; exact hPPT_odd_14_18_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_15_23_raw : checkPolyL3LinB 33 ⟨15, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨15, by omega⟩ ⟨23, by omega⟩ + vecAt 15 23 uVec210 J) = true := by decide
lemma hPPT_even_15_23 : checkPolyL3LinB 33 ⟨15, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨15, by omega⟩ ⟨23, by omega⟩ + uNum ⟨15, by omega⟩ ⟨23, by omega⟩ J) = true := by
  have h1 : uNum ⟨15, by omega⟩ ⟨23, by omega⟩ = vecAt 15 23 uVec210 := rfl
  rw [h1]; exact hPPT_even_15_23_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_15_23_raw : checkPolyL3LinB 33 ⟨15, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨15, by omega⟩ ⟨23, by omega⟩ - vecAt 15 23 uVec210 J) = true := by decide
lemma hPPT_odd_15_23 : checkPolyL3LinB 33 ⟨15, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨15, by omega⟩ ⟨23, by omega⟩ - uNum ⟨15, by omega⟩ ⟨23, by omega⟩ J) = true := by
  have h1 : uNum ⟨15, by omega⟩ ⟨23, by omega⟩ = vecAt 15 23 uVec210 := rfl
  rw [h1]; exact hPPT_odd_15_23_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_16_28_raw : checkPolyL3LinB 33 ⟨16, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨16, by omega⟩ ⟨28, by omega⟩ + vecAt 16 28 uVec222 J) = true := by decide
lemma hPPT_even_16_28 : checkPolyL3LinB 33 ⟨16, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨16, by omega⟩ ⟨28, by omega⟩ + uNum ⟨16, by omega⟩ ⟨28, by omega⟩ J) = true := by
  have h1 : uNum ⟨16, by omega⟩ ⟨28, by omega⟩ = vecAt 16 28 uVec222 := rfl
  rw [h1]; exact hPPT_even_16_28_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_16_28_raw : checkPolyL3LinB 33 ⟨16, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨16, by omega⟩ ⟨28, by omega⟩ - vecAt 16 28 uVec222 J) = true := by decide
lemma hPPT_odd_16_28 : checkPolyL3LinB 33 ⟨16, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨16, by omega⟩ ⟨28, by omega⟩ - uNum ⟨16, by omega⟩ ⟨28, by omega⟩ J) = true := by
  have h1 : uNum ⟨16, by omega⟩ ⟨28, by omega⟩ = vecAt 16 28 uVec222 := rfl
  rw [h1]; exact hPPT_odd_16_28_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_18_18_raw : checkPolyL3LinB 33 ⟨18, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨18, by omega⟩ ⟨18, by omega⟩ + vecAt 18 18 uVec234 J) = true := by decide
lemma hPPT_even_18_18 : checkPolyL3LinB 33 ⟨18, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨18, by omega⟩ ⟨18, by omega⟩ + uNum ⟨18, by omega⟩ ⟨18, by omega⟩ J) = true := by
  have h1 : uNum ⟨18, by omega⟩ ⟨18, by omega⟩ = vecAt 18 18 uVec234 := rfl
  rw [h1]; exact hPPT_even_18_18_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_18_18_raw : checkPolyL3LinB 33 ⟨18, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨18, by omega⟩ ⟨18, by omega⟩ - vecAt 18 18 uVec234 J) = true := by decide
lemma hPPT_odd_18_18 : checkPolyL3LinB 33 ⟨18, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨18, by omega⟩ ⟨18, by omega⟩ - uNum ⟨18, by omega⟩ ⟨18, by omega⟩ J) = true := by
  have h1 : uNum ⟨18, by omega⟩ ⟨18, by omega⟩ = vecAt 18 18 uVec234 := rfl
  rw [h1]; exact hPPT_odd_18_18_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_19_27_raw : checkPolyL3LinB 33 ⟨19, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨19, by omega⟩ ⟨27, by omega⟩ + vecAt 19 27 uVec246 J) = true := by decide
lemma hPPT_even_19_27 : checkPolyL3LinB 33 ⟨19, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨19, by omega⟩ ⟨27, by omega⟩ + uNum ⟨19, by omega⟩ ⟨27, by omega⟩ J) = true := by
  have h1 : uNum ⟨19, by omega⟩ ⟨27, by omega⟩ = vecAt 19 27 uVec246 := rfl
  rw [h1]; exact hPPT_even_19_27_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_19_27_raw : checkPolyL3LinB 33 ⟨19, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨19, by omega⟩ ⟨27, by omega⟩ - vecAt 19 27 uVec246 J) = true := by decide
lemma hPPT_odd_19_27 : checkPolyL3LinB 33 ⟨19, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨19, by omega⟩ ⟨27, by omega⟩ - uNum ⟨19, by omega⟩ ⟨27, by omega⟩ J) = true := by
  have h1 : uNum ⟨19, by omega⟩ ⟨27, by omega⟩ = vecAt 19 27 uVec246 := rfl
  rw [h1]; exact hPPT_odd_19_27_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_21_23_raw : checkPolyL3LinB 33 ⟨21, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨21, by omega⟩ ⟨23, by omega⟩ + vecAt 21 23 uVec258 J) = true := by decide
lemma hPPT_even_21_23 : checkPolyL3LinB 33 ⟨21, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨21, by omega⟩ ⟨23, by omega⟩ + uNum ⟨21, by omega⟩ ⟨23, by omega⟩ J) = true := by
  have h1 : uNum ⟨21, by omega⟩ ⟨23, by omega⟩ = vecAt 21 23 uVec258 := rfl
  rw [h1]; exact hPPT_even_21_23_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_21_23_raw : checkPolyL3LinB 33 ⟨21, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨21, by omega⟩ ⟨23, by omega⟩ - vecAt 21 23 uVec258 J) = true := by decide
lemma hPPT_odd_21_23 : checkPolyL3LinB 33 ⟨21, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨21, by omega⟩ ⟨23, by omega⟩ - uNum ⟨21, by omega⟩ ⟨23, by omega⟩ J) = true := by
  have h1 : uNum ⟨21, by omega⟩ ⟨23, by omega⟩ = vecAt 21 23 uVec258 := rfl
  rw [h1]; exact hPPT_odd_21_23_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_23_23_raw : checkPolyL3LinB 33 ⟨23, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨23, by omega⟩ ⟨23, by omega⟩ + vecAt 23 23 uVec270 J) = true := by decide
lemma hPPT_even_23_23 : checkPolyL3LinB 33 ⟨23, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨23, by omega⟩ ⟨23, by omega⟩ + uNum ⟨23, by omega⟩ ⟨23, by omega⟩ J) = true := by
  have h1 : uNum ⟨23, by omega⟩ ⟨23, by omega⟩ = vecAt 23 23 uVec270 := rfl
  rw [h1]; exact hPPT_even_23_23_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_23_23_raw : checkPolyL3LinB 33 ⟨23, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨23, by omega⟩ ⟨23, by omega⟩ - vecAt 23 23 uVec270 J) = true := by decide
lemma hPPT_odd_23_23 : checkPolyL3LinB 33 ⟨23, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨23, by omega⟩ ⟨23, by omega⟩ - uNum ⟨23, by omega⟩ ⟨23, by omega⟩ J) = true := by
  have h1 : uNum ⟨23, by omega⟩ ⟨23, by omega⟩ = vecAt 23 23 uVec270 := rfl
  rw [h1]; exact hPPT_odd_23_23_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_25_27_raw : checkPolyL3LinB 33 ⟨25, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨25, by omega⟩ ⟨27, by omega⟩ + vecAt 25 27 uVec282 J) = true := by decide
lemma hPPT_even_25_27 : checkPolyL3LinB 33 ⟨25, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨25, by omega⟩ ⟨27, by omega⟩ + uNum ⟨25, by omega⟩ ⟨27, by omega⟩ J) = true := by
  have h1 : uNum ⟨25, by omega⟩ ⟨27, by omega⟩ = vecAt 25 27 uVec282 := rfl
  rw [h1]; exact hPPT_even_25_27_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_25_27_raw : checkPolyL3LinB 33 ⟨25, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨25, by omega⟩ ⟨27, by omega⟩ - vecAt 25 27 uVec282 J) = true := by decide
lemma hPPT_odd_25_27 : checkPolyL3LinB 33 ⟨25, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨25, by omega⟩ ⟨27, by omega⟩ - uNum ⟨25, by omega⟩ ⟨27, by omega⟩ J) = true := by
  have h1 : uNum ⟨25, by omega⟩ ⟨27, by omega⟩ = vecAt 25 27 uVec282 := rfl
  rw [h1]; exact hPPT_odd_25_27_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_28_28_raw : checkPolyL3LinB 33 ⟨28, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨28, by omega⟩ ⟨28, by omega⟩ + vecAt 28 28 uVec294 J) = true := by decide
lemma hPPT_even_28_28 : checkPolyL3LinB 33 ⟨28, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨28, by omega⟩ ⟨28, by omega⟩ + uNum ⟨28, by omega⟩ ⟨28, by omega⟩ J) = true := by
  have h1 : uNum ⟨28, by omega⟩ ⟨28, by omega⟩ = vecAt 28 28 uVec294 := rfl
  rw [h1]; exact hPPT_even_28_28_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_28_28_raw : checkPolyL3LinB 33 ⟨28, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨28, by omega⟩ ⟨28, by omega⟩ - vecAt 28 28 uVec294 J) = true := by decide
lemma hPPT_odd_28_28 : checkPolyL3LinB 33 ⟨28, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨28, by omega⟩ ⟨28, by omega⟩ - uNum ⟨28, by omega⟩ ⟨28, by omega⟩ J) = true := by
  have h1 : uNum ⟨28, by omega⟩ ⟨28, by omega⟩ = vecAt 28 28 uVec294 := rfl
  rw [h1]; exact hPPT_odd_28_28_raw

end PIQEC.Lower.N33
