import PIQEC.Lower.N33Blocks.DataWUQ

namespace PIQEC.Lower.N33
open PIQEC.Lower PIQEC.Lower.ThreeCopy

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_0_18_raw : checkPolyL3LinB 33 ⟨0, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨18, by omega⟩] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨18, by omega⟩ + vecAt 0 18 uVec9 J) = true := by decide
lemma hPPT_even_0_18 : checkPolyL3LinB 33 ⟨0, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨18, by omega⟩] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨18, by omega⟩ + uNum ⟨0, by omega⟩ ⟨18, by omega⟩ J) = true := by
  have h1 : uNum ⟨0, by omega⟩ ⟨18, by omega⟩ = vecAt 0 18 uVec9 := rfl
  rw [h1]; exact hPPT_even_0_18_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_0_18_raw : checkPolyL3LinB 33 ⟨0, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨18, by omega⟩ - vecAt 0 18 uVec9 J) = true := by decide
lemma hPPT_odd_0_18 : checkPolyL3LinB 33 ⟨0, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨18, by omega⟩ - uNum ⟨0, by omega⟩ ⟨18, by omega⟩ J) = true := by
  have h1 : uNum ⟨0, by omega⟩ ⟨18, by omega⟩ = vecAt 0 18 uVec9 := rfl
  rw [h1]; exact hPPT_odd_0_18_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_1_9_raw : checkPolyL3LinB 33 ⟨1, by omega⟩ ⟨9, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨9, by omega⟩ + vecAt 1 9 uVec21 J) = true := by decide
lemma hPPT_even_1_9 : checkPolyL3LinB 33 ⟨1, by omega⟩ ⟨9, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨9, by omega⟩ + uNum ⟨1, by omega⟩ ⟨9, by omega⟩ J) = true := by
  have h1 : uNum ⟨1, by omega⟩ ⟨9, by omega⟩ = vecAt 1 9 uVec21 := rfl
  rw [h1]; exact hPPT_even_1_9_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_1_9_raw : checkPolyL3LinB 33 ⟨1, by omega⟩ ⟨9, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨9, by omega⟩ - vecAt 1 9 uVec21 J) = true := by decide
lemma hPPT_odd_1_9 : checkPolyL3LinB 33 ⟨1, by omega⟩ ⟨9, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨9, by omega⟩ - uNum ⟨1, by omega⟩ ⟨9, by omega⟩ J) = true := by
  have h1 : uNum ⟨1, by omega⟩ ⟨9, by omega⟩ = vecAt 1 9 uVec21 := rfl
  rw [h1]; exact hPPT_odd_1_9_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_1_33_raw : checkPolyL3LinB 33 ⟨1, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨32, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨33, by omega⟩ + vecAt 1 33 uVec33 J) = true := by decide
lemma hPPT_even_1_33 : checkPolyL3LinB 33 ⟨1, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨32, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨33, by omega⟩ + uNum ⟨1, by omega⟩ ⟨33, by omega⟩ J) = true := by
  have h1 : uNum ⟨1, by omega⟩ ⟨33, by omega⟩ = vecAt 1 33 uVec33 := rfl
  rw [h1]; exact hPPT_even_1_33_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_1_33_raw : checkPolyL3LinB 33 ⟨1, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨33, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨33, by omega⟩ - vecAt 1 33 uVec33 J) = true := by decide
lemma hPPT_odd_1_33 : checkPolyL3LinB 33 ⟨1, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨33, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨33, by omega⟩ - uNum ⟨1, by omega⟩ ⟨33, by omega⟩ J) = true := by
  have h1 : uNum ⟨1, by omega⟩ ⟨33, by omega⟩ = vecAt 1 33 uVec33 := rfl
  rw [h1]; exact hPPT_odd_1_33_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_2_24_raw : checkPolyL3LinB 33 ⟨2, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨24, by omega⟩ + vecAt 2 24 uVec45 J) = true := by decide
lemma hPPT_even_2_24 : checkPolyL3LinB 33 ⟨2, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨24, by omega⟩ + uNum ⟨2, by omega⟩ ⟨24, by omega⟩ J) = true := by
  have h1 : uNum ⟨2, by omega⟩ ⟨24, by omega⟩ = vecAt 2 24 uVec45 := rfl
  rw [h1]; exact hPPT_even_2_24_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_2_24_raw : checkPolyL3LinB 33 ⟨2, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨23, by omega⟩, ⟨25, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨24, by omega⟩ - vecAt 2 24 uVec45 J) = true := by decide
lemma hPPT_odd_2_24 : checkPolyL3LinB 33 ⟨2, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨23, by omega⟩, ⟨25, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨24, by omega⟩ - uNum ⟨2, by omega⟩ ⟨24, by omega⟩ J) = true := by
  have h1 : uNum ⟨2, by omega⟩ ⟨24, by omega⟩ = vecAt 2 24 uVec45 := rfl
  rw [h1]; exact hPPT_odd_2_24_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_3_17_raw : checkPolyL3LinB 33 ⟨3, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨17, by omega⟩ + vecAt 3 17 uVec57 J) = true := by decide
lemma hPPT_even_3_17 : checkPolyL3LinB 33 ⟨3, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨17, by omega⟩ + uNum ⟨3, by omega⟩ ⟨17, by omega⟩ J) = true := by
  have h1 : uNum ⟨3, by omega⟩ ⟨17, by omega⟩ = vecAt 3 17 uVec57 := rfl
  rw [h1]; exact hPPT_even_3_17_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_3_17_raw : checkPolyL3LinB 33 ⟨3, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨17, by omega⟩ - vecAt 3 17 uVec57 J) = true := by decide
lemma hPPT_odd_3_17 : checkPolyL3LinB 33 ⟨3, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨17, by omega⟩ - uNum ⟨3, by omega⟩ ⟨17, by omega⟩ J) = true := by
  have h1 : uNum ⟨3, by omega⟩ ⟨17, by omega⟩ = vecAt 3 17 uVec57 := rfl
  rw [h1]; exact hPPT_odd_3_17_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_4_10_raw : checkPolyL3LinB 33 ⟨4, by omega⟩ ⟨10, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨10, by omega⟩ + vecAt 4 10 uVec69 J) = true := by decide
lemma hPPT_even_4_10 : checkPolyL3LinB 33 ⟨4, by omega⟩ ⟨10, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨10, by omega⟩ + uNum ⟨4, by omega⟩ ⟨10, by omega⟩ J) = true := by
  have h1 : uNum ⟨4, by omega⟩ ⟨10, by omega⟩ = vecAt 4 10 uVec69 := rfl
  rw [h1]; exact hPPT_even_4_10_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_4_10_raw : checkPolyL3LinB 33 ⟨4, by omega⟩ ⟨10, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨10, by omega⟩ - vecAt 4 10 uVec69 J) = true := by decide
lemma hPPT_odd_4_10 : checkPolyL3LinB 33 ⟨4, by omega⟩ ⟨10, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨10, by omega⟩ - uNum ⟨4, by omega⟩ ⟨10, by omega⟩ J) = true := by
  have h1 : uNum ⟨4, by omega⟩ ⟨10, by omega⟩ = vecAt 4 10 uVec69 := rfl
  rw [h1]; exact hPPT_odd_4_10_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_5_5_raw : checkPolyL3LinB 33 ⟨5, by omega⟩ ⟨5, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨5, by omega⟩ + vecAt 5 5 uVec81 J) = true := by decide
lemma hPPT_even_5_5 : checkPolyL3LinB 33 ⟨5, by omega⟩ ⟨5, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨5, by omega⟩ + uNum ⟨5, by omega⟩ ⟨5, by omega⟩ J) = true := by
  have h1 : uNum ⟨5, by omega⟩ ⟨5, by omega⟩ = vecAt 5 5 uVec81 := rfl
  rw [h1]; exact hPPT_even_5_5_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_5_5_raw : checkPolyL3LinB 33 ⟨5, by omega⟩ ⟨5, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨5, by omega⟩ - vecAt 5 5 uVec81 J) = true := by decide
lemma hPPT_odd_5_5 : checkPolyL3LinB 33 ⟨5, by omega⟩ ⟨5, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨5, by omega⟩ - uNum ⟨5, by omega⟩ ⟨5, by omega⟩ J) = true := by
  have h1 : uNum ⟨5, by omega⟩ ⟨5, by omega⟩ = vecAt 5 5 uVec81 := rfl
  rw [h1]; exact hPPT_odd_5_5_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_5_29_raw : checkPolyL3LinB 33 ⟨5, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨29, by omega⟩ + vecAt 5 29 uVec93 J) = true := by decide
lemma hPPT_even_5_29 : checkPolyL3LinB 33 ⟨5, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨29, by omega⟩ + uNum ⟨5, by omega⟩ ⟨29, by omega⟩ J) = true := by
  have h1 : uNum ⟨5, by omega⟩ ⟨29, by omega⟩ = vecAt 5 29 uVec93 := rfl
  rw [h1]; exact hPPT_even_5_29_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_5_29_raw : checkPolyL3LinB 33 ⟨5, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨29, by omega⟩ - vecAt 5 29 uVec93 J) = true := by decide
lemma hPPT_odd_5_29 : checkPolyL3LinB 33 ⟨5, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨29, by omega⟩ - uNum ⟨5, by omega⟩ ⟨29, by omega⟩ J) = true := by
  have h1 : uNum ⟨5, by omega⟩ ⟨29, by omega⟩ = vecAt 5 29 uVec93 := rfl
  rw [h1]; exact hPPT_odd_5_29_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_6_24_raw : checkPolyL3LinB 33 ⟨6, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨24, by omega⟩ + vecAt 6 24 uVec105 J) = true := by decide
lemma hPPT_even_6_24 : checkPolyL3LinB 33 ⟨6, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨24, by omega⟩ + uNum ⟨6, by omega⟩ ⟨24, by omega⟩ J) = true := by
  have h1 : uNum ⟨6, by omega⟩ ⟨24, by omega⟩ = vecAt 6 24 uVec105 := rfl
  rw [h1]; exact hPPT_even_6_24_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_6_24_raw : checkPolyL3LinB 33 ⟨6, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨24, by omega⟩ - vecAt 6 24 uVec105 J) = true := by decide
lemma hPPT_odd_6_24 : checkPolyL3LinB 33 ⟨6, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨24, by omega⟩ - uNum ⟨6, by omega⟩ ⟨24, by omega⟩ J) = true := by
  have h1 : uNum ⟨6, by omega⟩ ⟨24, by omega⟩ = vecAt 6 24 uVec105 := rfl
  rw [h1]; exact hPPT_odd_6_24_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_7_21_raw : checkPolyL3LinB 33 ⟨7, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨21, by omega⟩ + vecAt 7 21 uVec117 J) = true := by decide
lemma hPPT_even_7_21 : checkPolyL3LinB 33 ⟨7, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨21, by omega⟩ + uNum ⟨7, by omega⟩ ⟨21, by omega⟩ J) = true := by
  have h1 : uNum ⟨7, by omega⟩ ⟨21, by omega⟩ = vecAt 7 21 uVec117 := rfl
  rw [h1]; exact hPPT_even_7_21_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_7_21_raw : checkPolyL3LinB 33 ⟨7, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨21, by omega⟩ - vecAt 7 21 uVec117 J) = true := by decide
lemma hPPT_odd_7_21 : checkPolyL3LinB 33 ⟨7, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨21, by omega⟩ - uNum ⟨7, by omega⟩ ⟨21, by omega⟩ J) = true := by
  have h1 : uNum ⟨7, by omega⟩ ⟨21, by omega⟩ = vecAt 7 21 uVec117 := rfl
  rw [h1]; exact hPPT_odd_7_21_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_8_18_raw : checkPolyL3LinB 33 ⟨8, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨18, by omega⟩ + vecAt 8 18 uVec129 J) = true := by decide
lemma hPPT_even_8_18 : checkPolyL3LinB 33 ⟨8, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨18, by omega⟩ + uNum ⟨8, by omega⟩ ⟨18, by omega⟩ J) = true := by
  have h1 : uNum ⟨8, by omega⟩ ⟨18, by omega⟩ = vecAt 8 18 uVec129 := rfl
  rw [h1]; exact hPPT_even_8_18_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_8_18_raw : checkPolyL3LinB 33 ⟨8, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨18, by omega⟩ - vecAt 8 18 uVec129 J) = true := by decide
lemma hPPT_odd_8_18 : checkPolyL3LinB 33 ⟨8, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨18, by omega⟩ - uNum ⟨8, by omega⟩ ⟨18, by omega⟩ J) = true := by
  have h1 : uNum ⟨8, by omega⟩ ⟨18, by omega⟩ = vecAt 8 18 uVec129 := rfl
  rw [h1]; exact hPPT_odd_8_18_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_9_17_raw : checkPolyL3LinB 33 ⟨9, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨17, by omega⟩ + vecAt 9 17 uVec141 J) = true := by decide
lemma hPPT_even_9_17 : checkPolyL3LinB 33 ⟨9, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨17, by omega⟩ + uNum ⟨9, by omega⟩ ⟨17, by omega⟩ J) = true := by
  have h1 : uNum ⟨9, by omega⟩ ⟨17, by omega⟩ = vecAt 9 17 uVec141 := rfl
  rw [h1]; exact hPPT_even_9_17_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_9_17_raw : checkPolyL3LinB 33 ⟨9, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨17, by omega⟩ - vecAt 9 17 uVec141 J) = true := by decide
lemma hPPT_odd_9_17 : checkPolyL3LinB 33 ⟨9, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨17, by omega⟩ - uNum ⟨9, by omega⟩ ⟨17, by omega⟩ J) = true := by
  have h1 : uNum ⟨9, by omega⟩ ⟨17, by omega⟩ = vecAt 9 17 uVec141 := rfl
  rw [h1]; exact hPPT_odd_9_17_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_10_16_raw : checkPolyL3LinB 33 ⟨10, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨16, by omega⟩ + vecAt 10 16 uVec153 J) = true := by decide
lemma hPPT_even_10_16 : checkPolyL3LinB 33 ⟨10, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨16, by omega⟩ + uNum ⟨10, by omega⟩ ⟨16, by omega⟩ J) = true := by
  have h1 : uNum ⟨10, by omega⟩ ⟨16, by omega⟩ = vecAt 10 16 uVec153 := rfl
  rw [h1]; exact hPPT_even_10_16_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_10_16_raw : checkPolyL3LinB 33 ⟨10, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨16, by omega⟩ - vecAt 10 16 uVec153 J) = true := by decide
lemma hPPT_odd_10_16 : checkPolyL3LinB 33 ⟨10, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨16, by omega⟩ - uNum ⟨10, by omega⟩ ⟨16, by omega⟩ J) = true := by
  have h1 : uNum ⟨10, by omega⟩ ⟨16, by omega⟩ = vecAt 10 16 uVec153 := rfl
  rw [h1]; exact hPPT_odd_10_16_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_11_17_raw : checkPolyL3LinB 33 ⟨11, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨17, by omega⟩ + vecAt 11 17 uVec165 J) = true := by decide
lemma hPPT_even_11_17 : checkPolyL3LinB 33 ⟨11, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨17, by omega⟩ + uNum ⟨11, by omega⟩ ⟨17, by omega⟩ J) = true := by
  have h1 : uNum ⟨11, by omega⟩ ⟨17, by omega⟩ = vecAt 11 17 uVec165 := rfl
  rw [h1]; exact hPPT_even_11_17_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_11_17_raw : checkPolyL3LinB 33 ⟨11, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨17, by omega⟩ - vecAt 11 17 uVec165 J) = true := by decide
lemma hPPT_odd_11_17 : checkPolyL3LinB 33 ⟨11, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨17, by omega⟩ - uNum ⟨11, by omega⟩ ⟨17, by omega⟩ J) = true := by
  have h1 : uNum ⟨11, by omega⟩ ⟨17, by omega⟩ = vecAt 11 17 uVec165 := rfl
  rw [h1]; exact hPPT_odd_11_17_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_12_18_raw : checkPolyL3LinB 33 ⟨12, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨18, by omega⟩ + vecAt 12 18 uVec177 J) = true := by decide
lemma hPPT_even_12_18 : checkPolyL3LinB 33 ⟨12, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨18, by omega⟩ + uNum ⟨12, by omega⟩ ⟨18, by omega⟩ J) = true := by
  have h1 : uNum ⟨12, by omega⟩ ⟨18, by omega⟩ = vecAt 12 18 uVec177 := rfl
  rw [h1]; exact hPPT_even_12_18_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_12_18_raw : checkPolyL3LinB 33 ⟨12, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨18, by omega⟩ - vecAt 12 18 uVec177 J) = true := by decide
lemma hPPT_odd_12_18 : checkPolyL3LinB 33 ⟨12, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨18, by omega⟩ - uNum ⟨12, by omega⟩ ⟨18, by omega⟩ J) = true := by
  have h1 : uNum ⟨12, by omega⟩ ⟨18, by omega⟩ = vecAt 12 18 uVec177 := rfl
  rw [h1]; exact hPPT_odd_12_18_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_13_21_raw : checkPolyL3LinB 33 ⟨13, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨13, by omega⟩ ⟨21, by omega⟩ + vecAt 13 21 uVec189 J) = true := by decide
lemma hPPT_even_13_21 : checkPolyL3LinB 33 ⟨13, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨13, by omega⟩ ⟨21, by omega⟩ + uNum ⟨13, by omega⟩ ⟨21, by omega⟩ J) = true := by
  have h1 : uNum ⟨13, by omega⟩ ⟨21, by omega⟩ = vecAt 13 21 uVec189 := rfl
  rw [h1]; exact hPPT_even_13_21_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_13_21_raw : checkPolyL3LinB 33 ⟨13, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨13, by omega⟩ ⟨21, by omega⟩ - vecAt 13 21 uVec189 J) = true := by decide
lemma hPPT_odd_13_21 : checkPolyL3LinB 33 ⟨13, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨13, by omega⟩ ⟨21, by omega⟩ - uNum ⟨13, by omega⟩ ⟨21, by omega⟩ J) = true := by
  have h1 : uNum ⟨13, by omega⟩ ⟨21, by omega⟩ = vecAt 13 21 uVec189 := rfl
  rw [h1]; exact hPPT_odd_13_21_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_14_24_raw : checkPolyL3LinB 33 ⟨14, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨14, by omega⟩ ⟨24, by omega⟩ + vecAt 14 24 uVec201 J) = true := by decide
lemma hPPT_even_14_24 : checkPolyL3LinB 33 ⟨14, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨14, by omega⟩ ⟨24, by omega⟩ + uNum ⟨14, by omega⟩ ⟨24, by omega⟩ J) = true := by
  have h1 : uNum ⟨14, by omega⟩ ⟨24, by omega⟩ = vecAt 14 24 uVec201 := rfl
  rw [h1]; exact hPPT_even_14_24_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_14_24_raw : checkPolyL3LinB 33 ⟨14, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨14, by omega⟩ ⟨24, by omega⟩ - vecAt 14 24 uVec201 J) = true := by decide
lemma hPPT_odd_14_24 : checkPolyL3LinB 33 ⟨14, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨14, by omega⟩ ⟨24, by omega⟩ - uNum ⟨14, by omega⟩ ⟨24, by omega⟩ J) = true := by
  have h1 : uNum ⟨14, by omega⟩ ⟨24, by omega⟩ = vecAt 14 24 uVec201 := rfl
  rw [h1]; exact hPPT_odd_14_24_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_15_29_raw : checkPolyL3LinB 33 ⟨15, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨15, by omega⟩ ⟨29, by omega⟩ + vecAt 15 29 uVec213 J) = true := by decide
lemma hPPT_even_15_29 : checkPolyL3LinB 33 ⟨15, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨15, by omega⟩ ⟨29, by omega⟩ + uNum ⟨15, by omega⟩ ⟨29, by omega⟩ J) = true := by
  have h1 : uNum ⟨15, by omega⟩ ⟨29, by omega⟩ = vecAt 15 29 uVec213 := rfl
  rw [h1]; exact hPPT_even_15_29_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_15_29_raw : checkPolyL3LinB 33 ⟨15, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨15, by omega⟩ ⟨29, by omega⟩ - vecAt 15 29 uVec213 J) = true := by decide
lemma hPPT_odd_15_29 : checkPolyL3LinB 33 ⟨15, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨15, by omega⟩ ⟨29, by omega⟩ - uNum ⟨15, by omega⟩ ⟨29, by omega⟩ J) = true := by
  have h1 : uNum ⟨15, by omega⟩ ⟨29, by omega⟩ = vecAt 15 29 uVec213 := rfl
  rw [h1]; exact hPPT_odd_15_29_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_17_17_raw : checkPolyL3LinB 33 ⟨17, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨17, by omega⟩ ⟨17, by omega⟩ + vecAt 17 17 uVec225 J) = true := by decide
lemma hPPT_even_17_17 : checkPolyL3LinB 33 ⟨17, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨17, by omega⟩ ⟨17, by omega⟩ + uNum ⟨17, by omega⟩ ⟨17, by omega⟩ J) = true := by
  have h1 : uNum ⟨17, by omega⟩ ⟨17, by omega⟩ = vecAt 17 17 uVec225 := rfl
  rw [h1]; exact hPPT_even_17_17_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_17_17_raw : checkPolyL3LinB 33 ⟨17, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨17, by omega⟩ ⟨17, by omega⟩ - vecAt 17 17 uVec225 J) = true := by decide
lemma hPPT_odd_17_17 : checkPolyL3LinB 33 ⟨17, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨17, by omega⟩ ⟨17, by omega⟩ - uNum ⟨17, by omega⟩ ⟨17, by omega⟩ J) = true := by
  have h1 : uNum ⟨17, by omega⟩ ⟨17, by omega⟩ = vecAt 17 17 uVec225 := rfl
  rw [h1]; exact hPPT_odd_17_17_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_18_24_raw : checkPolyL3LinB 33 ⟨18, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨18, by omega⟩ ⟨24, by omega⟩ + vecAt 18 24 uVec237 J) = true := by decide
lemma hPPT_even_18_24 : checkPolyL3LinB 33 ⟨18, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨18, by omega⟩ ⟨24, by omega⟩ + uNum ⟨18, by omega⟩ ⟨24, by omega⟩ J) = true := by
  have h1 : uNum ⟨18, by omega⟩ ⟨24, by omega⟩ = vecAt 18 24 uVec237 := rfl
  rw [h1]; exact hPPT_even_18_24_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_18_24_raw : checkPolyL3LinB 33 ⟨18, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨18, by omega⟩ ⟨24, by omega⟩ - vecAt 18 24 uVec237 J) = true := by decide
lemma hPPT_odd_18_24 : checkPolyL3LinB 33 ⟨18, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨18, by omega⟩ ⟨24, by omega⟩ - uNum ⟨18, by omega⟩ ⟨24, by omega⟩ J) = true := by
  have h1 : uNum ⟨18, by omega⟩ ⟨24, by omega⟩ = vecAt 18 24 uVec237 := rfl
  rw [h1]; exact hPPT_odd_18_24_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_19_33_raw : checkPolyL3LinB 33 ⟨19, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨19, by omega⟩ ⟨33, by omega⟩ + vecAt 19 33 uVec249 J) = true := by decide
lemma hPPT_even_19_33 : checkPolyL3LinB 33 ⟨19, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨19, by omega⟩ ⟨33, by omega⟩ + uNum ⟨19, by omega⟩ ⟨33, by omega⟩ J) = true := by
  have h1 : uNum ⟨19, by omega⟩ ⟨33, by omega⟩ = vecAt 19 33 uVec249 := rfl
  rw [h1]; exact hPPT_even_19_33_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_19_33_raw : checkPolyL3LinB 33 ⟨19, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨19, by omega⟩ ⟨33, by omega⟩ - vecAt 19 33 uVec249 J) = true := by decide
lemma hPPT_odd_19_33 : checkPolyL3LinB 33 ⟨19, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨19, by omega⟩ ⟨33, by omega⟩ - uNum ⟨19, by omega⟩ ⟨33, by omega⟩ J) = true := by
  have h1 : uNum ⟨19, by omega⟩ ⟨33, by omega⟩ = vecAt 19 33 uVec249 := rfl
  rw [h1]; exact hPPT_odd_19_33_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_21_29_raw : checkPolyL3LinB 33 ⟨21, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨21, by omega⟩ ⟨29, by omega⟩ + vecAt 21 29 uVec261 J) = true := by decide
lemma hPPT_even_21_29 : checkPolyL3LinB 33 ⟨21, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨21, by omega⟩ ⟨29, by omega⟩ + uNum ⟨21, by omega⟩ ⟨29, by omega⟩ J) = true := by
  have h1 : uNum ⟨21, by omega⟩ ⟨29, by omega⟩ = vecAt 21 29 uVec261 := rfl
  rw [h1]; exact hPPT_even_21_29_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_21_29_raw : checkPolyL3LinB 33 ⟨21, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨21, by omega⟩ ⟨29, by omega⟩ - vecAt 21 29 uVec261 J) = true := by decide
lemma hPPT_odd_21_29 : checkPolyL3LinB 33 ⟨21, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨21, by omega⟩ ⟨29, by omega⟩ - uNum ⟨21, by omega⟩ ⟨29, by omega⟩ J) = true := by
  have h1 : uNum ⟨21, by omega⟩ ⟨29, by omega⟩ = vecAt 21 29 uVec261 := rfl
  rw [h1]; exact hPPT_odd_21_29_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_23_29_raw : checkPolyL3LinB 33 ⟨23, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨23, by omega⟩ ⟨29, by omega⟩ + vecAt 23 29 uVec273 J) = true := by decide
lemma hPPT_even_23_29 : checkPolyL3LinB 33 ⟨23, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨23, by omega⟩ ⟨29, by omega⟩ + uNum ⟨23, by omega⟩ ⟨29, by omega⟩ J) = true := by
  have h1 : uNum ⟨23, by omega⟩ ⟨29, by omega⟩ = vecAt 23 29 uVec273 := rfl
  rw [h1]; exact hPPT_even_23_29_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_23_29_raw : checkPolyL3LinB 33 ⟨23, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨23, by omega⟩ ⟨29, by omega⟩ - vecAt 23 29 uVec273 J) = true := by decide
lemma hPPT_odd_23_29 : checkPolyL3LinB 33 ⟨23, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨23, by omega⟩ ⟨29, by omega⟩ - uNum ⟨23, by omega⟩ ⟨29, by omega⟩ J) = true := by
  have h1 : uNum ⟨23, by omega⟩ ⟨29, by omega⟩ = vecAt 23 29 uVec273 := rfl
  rw [h1]; exact hPPT_odd_23_29_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_25_33_raw : checkPolyL3LinB 33 ⟨25, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨25, by omega⟩ ⟨33, by omega⟩ + vecAt 25 33 uVec285 J) = true := by decide
lemma hPPT_even_25_33 : checkPolyL3LinB 33 ⟨25, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨25, by omega⟩ ⟨33, by omega⟩ + uNum ⟨25, by omega⟩ ⟨33, by omega⟩ J) = true := by
  have h1 : uNum ⟨25, by omega⟩ ⟨33, by omega⟩ = vecAt 25 33 uVec285 := rfl
  rw [h1]; exact hPPT_even_25_33_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_25_33_raw : checkPolyL3LinB 33 ⟨25, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨25, by omega⟩ ⟨33, by omega⟩ - vecAt 25 33 uVec285 J) = true := by decide
lemma hPPT_odd_25_33 : checkPolyL3LinB 33 ⟨25, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨25, by omega⟩ ⟨33, by omega⟩ - uNum ⟨25, by omega⟩ ⟨33, by omega⟩ J) = true := by
  have h1 : uNum ⟨25, by omega⟩ ⟨33, by omega⟩ = vecAt 25 33 uVec285 := rfl
  rw [h1]; exact hPPT_odd_25_33_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_29_29_raw : checkPolyL3LinB 33 ⟨29, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨29, by omega⟩ ⟨29, by omega⟩ + vecAt 29 29 uVec297 J) = true := by decide
lemma hPPT_even_29_29 : checkPolyL3LinB 33 ⟨29, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨29, by omega⟩ ⟨29, by omega⟩ + uNum ⟨29, by omega⟩ ⟨29, by omega⟩ J) = true := by
  have h1 : uNum ⟨29, by omega⟩ ⟨29, by omega⟩ = vecAt 29 29 uVec297 := rfl
  rw [h1]; exact hPPT_even_29_29_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_29_29_raw : checkPolyL3LinB 33 ⟨29, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨29, by omega⟩ ⟨29, by omega⟩ - vecAt 29 29 uVec297 J) = true := by decide
lemma hPPT_odd_29_29 : checkPolyL3LinB 33 ⟨29, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨29, by omega⟩ ⟨29, by omega⟩ - uNum ⟨29, by omega⟩ ⟨29, by omega⟩ J) = true := by
  have h1 : uNum ⟨29, by omega⟩ ⟨29, by omega⟩ = vecAt 29 29 uVec297 := rfl
  rw [h1]; exact hPPT_odd_29_29_raw

end PIQEC.Lower.N33
