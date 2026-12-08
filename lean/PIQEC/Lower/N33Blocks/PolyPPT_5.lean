import PIQEC.Lower.N33Blocks.DataWUQ

namespace PIQEC.Lower.N33
open PIQEC.Lower PIQEC.Lower.ThreeCopy

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_0_10_raw : checkPolyL3LinB 33 ⟨0, by omega⟩ ⟨10, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨10, by omega⟩ + vecAt 0 10 uVec5 J) = true := by decide
lemma hPPT_even_0_10 : checkPolyL3LinB 33 ⟨0, by omega⟩ ⟨10, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨10, by omega⟩ + uNum ⟨0, by omega⟩ ⟨10, by omega⟩ J) = true := by
  have h1 : uNum ⟨0, by omega⟩ ⟨10, by omega⟩ = vecAt 0 10 uVec5 := rfl
  rw [h1]; exact hPPT_even_0_10_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_0_10_raw : checkPolyL3LinB 33 ⟨0, by omega⟩ ⟨10, by omega⟩ fL3Z gL3Z [] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨10, by omega⟩ - vecAt 0 10 uVec5 J) = true := by decide
lemma hPPT_odd_0_10 : checkPolyL3LinB 33 ⟨0, by omega⟩ ⟨10, by omega⟩ fL3Z gL3Z [] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨10, by omega⟩ - uNum ⟨0, by omega⟩ ⟨10, by omega⟩ J) = true := by
  have h1 : uNum ⟨0, by omega⟩ ⟨10, by omega⟩ = vecAt 0 10 uVec5 := rfl
  rw [h1]; exact hPPT_odd_0_10_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_1_1_raw : checkPolyL3LinB 33 ⟨1, by omega⟩ ⟨1, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨1, by omega⟩ + vecAt 1 1 uVec17 J) = true := by decide
lemma hPPT_even_1_1 : checkPolyL3LinB 33 ⟨1, by omega⟩ ⟨1, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨1, by omega⟩ + uNum ⟨1, by omega⟩ ⟨1, by omega⟩ J) = true := by
  have h1 : uNum ⟨1, by omega⟩ ⟨1, by omega⟩ = vecAt 1 1 uVec17 := rfl
  rw [h1]; exact hPPT_even_1_1_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_1_1_raw : checkPolyL3LinB 33 ⟨1, by omega⟩ ⟨1, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨1, by omega⟩ - vecAt 1 1 uVec17 J) = true := by decide
lemma hPPT_odd_1_1 : checkPolyL3LinB 33 ⟨1, by omega⟩ ⟨1, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨1, by omega⟩ - uNum ⟨1, by omega⟩ ⟨1, by omega⟩ J) = true := by
  have h1 : uNum ⟨1, by omega⟩ ⟨1, by omega⟩ = vecAt 1 1 uVec17 := rfl
  rw [h1]; exact hPPT_odd_1_1_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_1_25_raw : checkPolyL3LinB 33 ⟨1, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨24, by omega⟩, ⟨26, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨25, by omega⟩ + vecAt 1 25 uVec29 J) = true := by decide
lemma hPPT_even_1_25 : checkPolyL3LinB 33 ⟨1, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨24, by omega⟩, ⟨26, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨25, by omega⟩ + uNum ⟨1, by omega⟩ ⟨25, by omega⟩ J) = true := by
  have h1 : uNum ⟨1, by omega⟩ ⟨25, by omega⟩ = vecAt 1 25 uVec29 := rfl
  rw [h1]; exact hPPT_even_1_25_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_1_25_raw : checkPolyL3LinB 33 ⟨1, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨25, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨25, by omega⟩ - vecAt 1 25 uVec29 J) = true := by decide
lemma hPPT_odd_1_25 : checkPolyL3LinB 33 ⟨1, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨25, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨25, by omega⟩ - uNum ⟨1, by omega⟩ ⟨25, by omega⟩ J) = true := by
  have h1 : uNum ⟨1, by omega⟩ ⟨25, by omega⟩ = vecAt 1 25 uVec29 := rfl
  rw [h1]; exact hPPT_odd_1_25_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_2_16_raw : checkPolyL3LinB 33 ⟨2, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨16, by omega⟩ + vecAt 2 16 uVec41 J) = true := by decide
lemma hPPT_even_2_16 : checkPolyL3LinB 33 ⟨2, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨16, by omega⟩ + uNum ⟨2, by omega⟩ ⟨16, by omega⟩ J) = true := by
  have h1 : uNum ⟨2, by omega⟩ ⟨16, by omega⟩ = vecAt 2 16 uVec41 := rfl
  rw [h1]; exact hPPT_even_2_16_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_2_16_raw : checkPolyL3LinB 33 ⟨2, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨15, by omega⟩, ⟨17, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨16, by omega⟩ - vecAt 2 16 uVec41 J) = true := by decide
lemma hPPT_odd_2_16 : checkPolyL3LinB 33 ⟨2, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨15, by omega⟩, ⟨17, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨16, by omega⟩ - uNum ⟨2, by omega⟩ ⟨16, by omega⟩ J) = true := by
  have h1 : uNum ⟨2, by omega⟩ ⟨16, by omega⟩ = vecAt 2 16 uVec41 := rfl
  rw [h1]; exact hPPT_odd_2_16_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_3_9_raw : checkPolyL3LinB 33 ⟨3, by omega⟩ ⟨9, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨9, by omega⟩ + vecAt 3 9 uVec53 J) = true := by decide
lemma hPPT_even_3_9 : checkPolyL3LinB 33 ⟨3, by omega⟩ ⟨9, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨9, by omega⟩ + uNum ⟨3, by omega⟩ ⟨9, by omega⟩ J) = true := by
  have h1 : uNum ⟨3, by omega⟩ ⟨9, by omega⟩ = vecAt 3 9 uVec53 := rfl
  rw [h1]; exact hPPT_even_3_9_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_3_9_raw : checkPolyL3LinB 33 ⟨3, by omega⟩ ⟨9, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨9, by omega⟩ - vecAt 3 9 uVec53 J) = true := by decide
lemma hPPT_odd_3_9 : checkPolyL3LinB 33 ⟨3, by omega⟩ ⟨9, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨9, by omega⟩ - uNum ⟨3, by omega⟩ ⟨9, by omega⟩ J) = true := by
  have h1 : uNum ⟨3, by omega⟩ ⟨9, by omega⟩ = vecAt 3 9 uVec53 := rfl
  rw [h1]; exact hPPT_odd_3_9_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_3_33_raw : checkPolyL3LinB 33 ⟨3, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨33, by omega⟩ + vecAt 3 33 uVec65 J) = true := by decide
lemma hPPT_even_3_33 : checkPolyL3LinB 33 ⟨3, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨33, by omega⟩ + uNum ⟨3, by omega⟩ ⟨33, by omega⟩ J) = true := by
  have h1 : uNum ⟨3, by omega⟩ ⟨33, by omega⟩ = vecAt 3 33 uVec65 := rfl
  rw [h1]; exact hPPT_even_3_33_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_3_33_raw : checkPolyL3LinB 33 ⟨3, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨33, by omega⟩ - vecAt 3 33 uVec65 J) = true := by decide
lemma hPPT_odd_3_33 : checkPolyL3LinB 33 ⟨3, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨33, by omega⟩ - uNum ⟨3, by omega⟩ ⟨33, by omega⟩ J) = true := by
  have h1 : uNum ⟨3, by omega⟩ ⟨33, by omega⟩ = vecAt 3 33 uVec65 := rfl
  rw [h1]; exact hPPT_odd_3_33_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_4_26_raw : checkPolyL3LinB 33 ⟨4, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨26, by omega⟩ + vecAt 4 26 uVec77 J) = true := by decide
lemma hPPT_even_4_26 : checkPolyL3LinB 33 ⟨4, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨26, by omega⟩ + uNum ⟨4, by omega⟩ ⟨26, by omega⟩ J) = true := by
  have h1 : uNum ⟨4, by omega⟩ ⟨26, by omega⟩ = vecAt 4 26 uVec77 := rfl
  rw [h1]; exact hPPT_even_4_26_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_4_26_raw : checkPolyL3LinB 33 ⟨4, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨26, by omega⟩ - vecAt 4 26 uVec77 J) = true := by decide
lemma hPPT_odd_4_26 : checkPolyL3LinB 33 ⟨4, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨26, by omega⟩ - uNum ⟨4, by omega⟩ ⟨26, by omega⟩ J) = true := by
  have h1 : uNum ⟨4, by omega⟩ ⟨26, by omega⟩ = vecAt 4 26 uVec77 := rfl
  rw [h1]; exact hPPT_odd_4_26_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_5_21_raw : checkPolyL3LinB 33 ⟨5, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨21, by omega⟩ + vecAt 5 21 uVec89 J) = true := by decide
lemma hPPT_even_5_21 : checkPolyL3LinB 33 ⟨5, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨21, by omega⟩ + uNum ⟨5, by omega⟩ ⟨21, by omega⟩ J) = true := by
  have h1 : uNum ⟨5, by omega⟩ ⟨21, by omega⟩ = vecAt 5 21 uVec89 := rfl
  rw [h1]; exact hPPT_even_5_21_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_5_21_raw : checkPolyL3LinB 33 ⟨5, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨21, by omega⟩ - vecAt 5 21 uVec89 J) = true := by decide
lemma hPPT_odd_5_21 : checkPolyL3LinB 33 ⟨5, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨21, by omega⟩ - uNum ⟨5, by omega⟩ ⟨21, by omega⟩ J) = true := by
  have h1 : uNum ⟨5, by omega⟩ ⟨21, by omega⟩ = vecAt 5 21 uVec89 := rfl
  rw [h1]; exact hPPT_odd_5_21_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_6_16_raw : checkPolyL3LinB 33 ⟨6, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨16, by omega⟩ + vecAt 6 16 uVec101 J) = true := by decide
lemma hPPT_even_6_16 : checkPolyL3LinB 33 ⟨6, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨16, by omega⟩ + uNum ⟨6, by omega⟩ ⟨16, by omega⟩ J) = true := by
  have h1 : uNum ⟨6, by omega⟩ ⟨16, by omega⟩ = vecAt 6 16 uVec101 := rfl
  rw [h1]; exact hPPT_even_6_16_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_6_16_raw : checkPolyL3LinB 33 ⟨6, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨16, by omega⟩ - vecAt 6 16 uVec101 J) = true := by decide
lemma hPPT_odd_6_16 : checkPolyL3LinB 33 ⟨6, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨16, by omega⟩ - uNum ⟨6, by omega⟩ ⟨16, by omega⟩ J) = true := by
  have h1 : uNum ⟨6, by omega⟩ ⟨16, by omega⟩ = vecAt 6 16 uVec101 := rfl
  rw [h1]; exact hPPT_odd_6_16_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_7_13_raw : checkPolyL3LinB 33 ⟨7, by omega⟩ ⟨13, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨13, by omega⟩ + vecAt 7 13 uVec113 J) = true := by decide
lemma hPPT_even_7_13 : checkPolyL3LinB 33 ⟨7, by omega⟩ ⟨13, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨13, by omega⟩ + uNum ⟨7, by omega⟩ ⟨13, by omega⟩ J) = true := by
  have h1 : uNum ⟨7, by omega⟩ ⟨13, by omega⟩ = vecAt 7 13 uVec113 := rfl
  rw [h1]; exact hPPT_even_7_13_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_7_13_raw : checkPolyL3LinB 33 ⟨7, by omega⟩ ⟨13, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨13, by omega⟩ - vecAt 7 13 uVec113 J) = true := by decide
lemma hPPT_odd_7_13 : checkPolyL3LinB 33 ⟨7, by omega⟩ ⟨13, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨13, by omega⟩ - uNum ⟨7, by omega⟩ ⟨13, by omega⟩ J) = true := by
  have h1 : uNum ⟨7, by omega⟩ ⟨13, by omega⟩ = vecAt 7 13 uVec113 := rfl
  rw [h1]; exact hPPT_odd_7_13_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_8_10_raw : checkPolyL3LinB 33 ⟨8, by omega⟩ ⟨10, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨10, by omega⟩ + vecAt 8 10 uVec125 J) = true := by decide
lemma hPPT_even_8_10 : checkPolyL3LinB 33 ⟨8, by omega⟩ ⟨10, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨10, by omega⟩ + uNum ⟨8, by omega⟩ ⟨10, by omega⟩ J) = true := by
  have h1 : uNum ⟨8, by omega⟩ ⟨10, by omega⟩ = vecAt 8 10 uVec125 := rfl
  rw [h1]; exact hPPT_even_8_10_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_8_10_raw : checkPolyL3LinB 33 ⟨8, by omega⟩ ⟨10, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨10, by omega⟩ - vecAt 8 10 uVec125 J) = true := by decide
lemma hPPT_odd_8_10 : checkPolyL3LinB 33 ⟨8, by omega⟩ ⟨10, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨10, by omega⟩ - uNum ⟨8, by omega⟩ ⟨10, by omega⟩ J) = true := by
  have h1 : uNum ⟨8, by omega⟩ ⟨10, by omega⟩ = vecAt 8 10 uVec125 := rfl
  rw [h1]; exact hPPT_odd_8_10_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_9_9_raw : checkPolyL3LinB 33 ⟨9, by omega⟩ ⟨9, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨9, by omega⟩ + vecAt 9 9 uVec137 J) = true := by decide
lemma hPPT_even_9_9 : checkPolyL3LinB 33 ⟨9, by omega⟩ ⟨9, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨9, by omega⟩ + uNum ⟨9, by omega⟩ ⟨9, by omega⟩ J) = true := by
  have h1 : uNum ⟨9, by omega⟩ ⟨9, by omega⟩ = vecAt 9 9 uVec137 := rfl
  rw [h1]; exact hPPT_even_9_9_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_9_9_raw : checkPolyL3LinB 33 ⟨9, by omega⟩ ⟨9, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨9, by omega⟩ - vecAt 9 9 uVec137 J) = true := by decide
lemma hPPT_odd_9_9 : checkPolyL3LinB 33 ⟨9, by omega⟩ ⟨9, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨9, by omega⟩ - uNum ⟨9, by omega⟩ ⟨9, by omega⟩ J) = true := by
  have h1 : uNum ⟨9, by omega⟩ ⟨9, by omega⟩ = vecAt 9 9 uVec137 := rfl
  rw [h1]; exact hPPT_odd_9_9_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_9_33_raw : checkPolyL3LinB 33 ⟨9, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨33, by omega⟩ + vecAt 9 33 uVec149 J) = true := by decide
lemma hPPT_even_9_33 : checkPolyL3LinB 33 ⟨9, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨33, by omega⟩ + uNum ⟨9, by omega⟩ ⟨33, by omega⟩ J) = true := by
  have h1 : uNum ⟨9, by omega⟩ ⟨33, by omega⟩ = vecAt 9 33 uVec149 := rfl
  rw [h1]; exact hPPT_even_9_33_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_9_33_raw : checkPolyL3LinB 33 ⟨9, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨33, by omega⟩ - vecAt 9 33 uVec149 J) = true := by decide
lemma hPPT_odd_9_33 : checkPolyL3LinB 33 ⟨9, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨33, by omega⟩ - uNum ⟨9, by omega⟩ ⟨33, by omega⟩ J) = true := by
  have h1 : uNum ⟨9, by omega⟩ ⟨33, by omega⟩ = vecAt 9 33 uVec149 := rfl
  rw [h1]; exact hPPT_odd_9_33_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_10_32_raw : checkPolyL3LinB 33 ⟨10, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨32, by omega⟩ + vecAt 10 32 uVec161 J) = true := by decide
lemma hPPT_even_10_32 : checkPolyL3LinB 33 ⟨10, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨32, by omega⟩ + uNum ⟨10, by omega⟩ ⟨32, by omega⟩ J) = true := by
  have h1 : uNum ⟨10, by omega⟩ ⟨32, by omega⟩ = vecAt 10 32 uVec161 := rfl
  rw [h1]; exact hPPT_even_10_32_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_10_32_raw : checkPolyL3LinB 33 ⟨10, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨32, by omega⟩ - vecAt 10 32 uVec161 J) = true := by decide
lemma hPPT_odd_10_32 : checkPolyL3LinB 33 ⟨10, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨32, by omega⟩ - uNum ⟨10, by omega⟩ ⟨32, by omega⟩ J) = true := by
  have h1 : uNum ⟨10, by omega⟩ ⟨32, by omega⟩ = vecAt 10 32 uVec161 := rfl
  rw [h1]; exact hPPT_odd_10_32_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_11_33_raw : checkPolyL3LinB 33 ⟨11, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨33, by omega⟩ + vecAt 11 33 uVec173 J) = true := by decide
lemma hPPT_even_11_33 : checkPolyL3LinB 33 ⟨11, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨33, by omega⟩ + uNum ⟨11, by omega⟩ ⟨33, by omega⟩ J) = true := by
  have h1 : uNum ⟨11, by omega⟩ ⟨33, by omega⟩ = vecAt 11 33 uVec173 := rfl
  rw [h1]; exact hPPT_even_11_33_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_11_33_raw : checkPolyL3LinB 33 ⟨11, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨33, by omega⟩ - vecAt 11 33 uVec173 J) = true := by decide
lemma hPPT_odd_11_33 : checkPolyL3LinB 33 ⟨11, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨33, by omega⟩ - uNum ⟨11, by omega⟩ ⟨33, by omega⟩ J) = true := by
  have h1 : uNum ⟨11, by omega⟩ ⟨33, by omega⟩ = vecAt 11 33 uVec173 := rfl
  rw [h1]; exact hPPT_odd_11_33_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_13_13_raw : checkPolyL3LinB 33 ⟨13, by omega⟩ ⟨13, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩] (fun J => kQU * qNum J ⟨13, by omega⟩ ⟨13, by omega⟩ + vecAt 13 13 uVec185 J) = true := by decide
lemma hPPT_even_13_13 : checkPolyL3LinB 33 ⟨13, by omega⟩ ⟨13, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩] (fun J => kQU * qNum J ⟨13, by omega⟩ ⟨13, by omega⟩ + uNum ⟨13, by omega⟩ ⟨13, by omega⟩ J) = true := by
  have h1 : uNum ⟨13, by omega⟩ ⟨13, by omega⟩ = vecAt 13 13 uVec185 := rfl
  rw [h1]; exact hPPT_even_13_13_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_13_13_raw : checkPolyL3LinB 33 ⟨13, by omega⟩ ⟨13, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩] (fun J => kQU * qNum J ⟨13, by omega⟩ ⟨13, by omega⟩ - vecAt 13 13 uVec185 J) = true := by decide
lemma hPPT_odd_13_13 : checkPolyL3LinB 33 ⟨13, by omega⟩ ⟨13, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩] (fun J => kQU * qNum J ⟨13, by omega⟩ ⟨13, by omega⟩ - uNum ⟨13, by omega⟩ ⟨13, by omega⟩ J) = true := by
  have h1 : uNum ⟨13, by omega⟩ ⟨13, by omega⟩ = vecAt 13 13 uVec185 := rfl
  rw [h1]; exact hPPT_odd_13_13_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_14_16_raw : checkPolyL3LinB 33 ⟨14, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩] (fun J => kQU * qNum J ⟨14, by omega⟩ ⟨16, by omega⟩ + vecAt 14 16 uVec197 J) = true := by decide
lemma hPPT_even_14_16 : checkPolyL3LinB 33 ⟨14, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩] (fun J => kQU * qNum J ⟨14, by omega⟩ ⟨16, by omega⟩ + uNum ⟨14, by omega⟩ ⟨16, by omega⟩ J) = true := by
  have h1 : uNum ⟨14, by omega⟩ ⟨16, by omega⟩ = vecAt 14 16 uVec197 := rfl
  rw [h1]; exact hPPT_even_14_16_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_14_16_raw : checkPolyL3LinB 33 ⟨14, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩] (fun J => kQU * qNum J ⟨14, by omega⟩ ⟨16, by omega⟩ - vecAt 14 16 uVec197 J) = true := by decide
lemma hPPT_odd_14_16 : checkPolyL3LinB 33 ⟨14, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩] (fun J => kQU * qNum J ⟨14, by omega⟩ ⟨16, by omega⟩ - uNum ⟨14, by omega⟩ ⟨16, by omega⟩ J) = true := by
  have h1 : uNum ⟨14, by omega⟩ ⟨16, by omega⟩ = vecAt 14 16 uVec197 := rfl
  rw [h1]; exact hPPT_odd_14_16_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_15_21_raw : checkPolyL3LinB 33 ⟨15, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨15, by omega⟩ ⟨21, by omega⟩ + vecAt 15 21 uVec209 J) = true := by decide
lemma hPPT_even_15_21 : checkPolyL3LinB 33 ⟨15, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨15, by omega⟩ ⟨21, by omega⟩ + uNum ⟨15, by omega⟩ ⟨21, by omega⟩ J) = true := by
  have h1 : uNum ⟨15, by omega⟩ ⟨21, by omega⟩ = vecAt 15 21 uVec209 := rfl
  rw [h1]; exact hPPT_even_15_21_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_15_21_raw : checkPolyL3LinB 33 ⟨15, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨15, by omega⟩ ⟨21, by omega⟩ - vecAt 15 21 uVec209 J) = true := by decide
lemma hPPT_odd_15_21 : checkPolyL3LinB 33 ⟨15, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨15, by omega⟩ ⟨21, by omega⟩ - uNum ⟨15, by omega⟩ ⟨21, by omega⟩ J) = true := by
  have h1 : uNum ⟨15, by omega⟩ ⟨21, by omega⟩ = vecAt 15 21 uVec209 := rfl
  rw [h1]; exact hPPT_odd_15_21_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_16_26_raw : checkPolyL3LinB 33 ⟨16, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨16, by omega⟩ ⟨26, by omega⟩ + vecAt 16 26 uVec221 J) = true := by decide
lemma hPPT_even_16_26 : checkPolyL3LinB 33 ⟨16, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨16, by omega⟩ ⟨26, by omega⟩ + uNum ⟨16, by omega⟩ ⟨26, by omega⟩ J) = true := by
  have h1 : uNum ⟨16, by omega⟩ ⟨26, by omega⟩ = vecAt 16 26 uVec221 := rfl
  rw [h1]; exact hPPT_even_16_26_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_16_26_raw : checkPolyL3LinB 33 ⟨16, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨16, by omega⟩ ⟨26, by omega⟩ - vecAt 16 26 uVec221 J) = true := by decide
lemma hPPT_odd_16_26 : checkPolyL3LinB 33 ⟨16, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨16, by omega⟩ ⟨26, by omega⟩ - uNum ⟨16, by omega⟩ ⟨26, by omega⟩ J) = true := by
  have h1 : uNum ⟨16, by omega⟩ ⟨26, by omega⟩ = vecAt 16 26 uVec221 := rfl
  rw [h1]; exact hPPT_odd_16_26_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_17_33_raw : checkPolyL3LinB 33 ⟨17, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨17, by omega⟩ ⟨33, by omega⟩ + vecAt 17 33 uVec233 J) = true := by decide
lemma hPPT_even_17_33 : checkPolyL3LinB 33 ⟨17, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨17, by omega⟩ ⟨33, by omega⟩ + uNum ⟨17, by omega⟩ ⟨33, by omega⟩ J) = true := by
  have h1 : uNum ⟨17, by omega⟩ ⟨33, by omega⟩ = vecAt 17 33 uVec233 := rfl
  rw [h1]; exact hPPT_even_17_33_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_17_33_raw : checkPolyL3LinB 33 ⟨17, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨17, by omega⟩ ⟨33, by omega⟩ - vecAt 17 33 uVec233 J) = true := by decide
lemma hPPT_odd_17_33 : checkPolyL3LinB 33 ⟨17, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨17, by omega⟩ ⟨33, by omega⟩ - uNum ⟨17, by omega⟩ ⟨33, by omega⟩ J) = true := by
  have h1 : uNum ⟨17, by omega⟩ ⟨33, by omega⟩ = vecAt 17 33 uVec233 := rfl
  rw [h1]; exact hPPT_odd_17_33_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_19_25_raw : checkPolyL3LinB 33 ⟨19, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨19, by omega⟩ ⟨25, by omega⟩ + vecAt 19 25 uVec245 J) = true := by decide
lemma hPPT_even_19_25 : checkPolyL3LinB 33 ⟨19, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨19, by omega⟩ ⟨25, by omega⟩ + uNum ⟨19, by omega⟩ ⟨25, by omega⟩ J) = true := by
  have h1 : uNum ⟨19, by omega⟩ ⟨25, by omega⟩ = vecAt 19 25 uVec245 := rfl
  rw [h1]; exact hPPT_even_19_25_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_19_25_raw : checkPolyL3LinB 33 ⟨19, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨19, by omega⟩ ⟨25, by omega⟩ - vecAt 19 25 uVec245 J) = true := by decide
lemma hPPT_odd_19_25 : checkPolyL3LinB 33 ⟨19, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨19, by omega⟩ ⟨25, by omega⟩ - uNum ⟨19, by omega⟩ ⟨25, by omega⟩ J) = true := by
  have h1 : uNum ⟨19, by omega⟩ ⟨25, by omega⟩ = vecAt 19 25 uVec245 := rfl
  rw [h1]; exact hPPT_odd_19_25_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_21_21_raw : checkPolyL3LinB 33 ⟨21, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨21, by omega⟩ ⟨21, by omega⟩ + vecAt 21 21 uVec257 J) = true := by decide
lemma hPPT_even_21_21 : checkPolyL3LinB 33 ⟨21, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨21, by omega⟩ ⟨21, by omega⟩ + uNum ⟨21, by omega⟩ ⟨21, by omega⟩ J) = true := by
  have h1 : uNum ⟨21, by omega⟩ ⟨21, by omega⟩ = vecAt 21 21 uVec257 := rfl
  rw [h1]; exact hPPT_even_21_21_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_21_21_raw : checkPolyL3LinB 33 ⟨21, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨21, by omega⟩ ⟨21, by omega⟩ - vecAt 21 21 uVec257 J) = true := by decide
lemma hPPT_odd_21_21 : checkPolyL3LinB 33 ⟨21, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨21, by omega⟩ ⟨21, by omega⟩ - uNum ⟨21, by omega⟩ ⟨21, by omega⟩ J) = true := by
  have h1 : uNum ⟨21, by omega⟩ ⟨21, by omega⟩ = vecAt 21 21 uVec257 := rfl
  rw [h1]; exact hPPT_odd_21_21_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_22_32_raw : checkPolyL3LinB 33 ⟨22, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨22, by omega⟩ ⟨32, by omega⟩ + vecAt 22 32 uVec269 J) = true := by decide
lemma hPPT_even_22_32 : checkPolyL3LinB 33 ⟨22, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨22, by omega⟩ ⟨32, by omega⟩ + uNum ⟨22, by omega⟩ ⟨32, by omega⟩ J) = true := by
  have h1 : uNum ⟨22, by omega⟩ ⟨32, by omega⟩ = vecAt 22 32 uVec269 := rfl
  rw [h1]; exact hPPT_even_22_32_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_22_32_raw : checkPolyL3LinB 33 ⟨22, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨22, by omega⟩ ⟨32, by omega⟩ - vecAt 22 32 uVec269 J) = true := by decide
lemma hPPT_odd_22_32 : checkPolyL3LinB 33 ⟨22, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨22, by omega⟩ ⟨32, by omega⟩ - uNum ⟨22, by omega⟩ ⟨32, by omega⟩ J) = true := by
  have h1 : uNum ⟨22, by omega⟩ ⟨32, by omega⟩ = vecAt 22 32 uVec269 := rfl
  rw [h1]; exact hPPT_odd_22_32_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_25_25_raw : checkPolyL3LinB 33 ⟨25, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨25, by omega⟩ ⟨25, by omega⟩ + vecAt 25 25 uVec281 J) = true := by decide
lemma hPPT_even_25_25 : checkPolyL3LinB 33 ⟨25, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨25, by omega⟩ ⟨25, by omega⟩ + uNum ⟨25, by omega⟩ ⟨25, by omega⟩ J) = true := by
  have h1 : uNum ⟨25, by omega⟩ ⟨25, by omega⟩ = vecAt 25 25 uVec281 := rfl
  rw [h1]; exact hPPT_even_25_25_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_25_25_raw : checkPolyL3LinB 33 ⟨25, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨25, by omega⟩ ⟨25, by omega⟩ - vecAt 25 25 uVec281 J) = true := by decide
lemma hPPT_odd_25_25 : checkPolyL3LinB 33 ⟨25, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨25, by omega⟩ ⟨25, by omega⟩ - uNum ⟨25, by omega⟩ ⟨25, by omega⟩ J) = true := by
  have h1 : uNum ⟨25, by omega⟩ ⟨25, by omega⟩ = vecAt 25 25 uVec281 := rfl
  rw [h1]; exact hPPT_odd_25_25_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_27_33_raw : checkPolyL3LinB 33 ⟨27, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨27, by omega⟩ ⟨33, by omega⟩ + vecAt 27 33 uVec293 J) = true := by decide
lemma hPPT_even_27_33 : checkPolyL3LinB 33 ⟨27, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨27, by omega⟩ ⟨33, by omega⟩ + uNum ⟨27, by omega⟩ ⟨33, by omega⟩ J) = true := by
  have h1 : uNum ⟨27, by omega⟩ ⟨33, by omega⟩ = vecAt 27 33 uVec293 := rfl
  rw [h1]; exact hPPT_even_27_33_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_27_33_raw : checkPolyL3LinB 33 ⟨27, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨27, by omega⟩ ⟨33, by omega⟩ - vecAt 27 33 uVec293 J) = true := by decide
lemma hPPT_odd_27_33 : checkPolyL3LinB 33 ⟨27, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨27, by omega⟩ ⟨33, by omega⟩ - uNum ⟨27, by omega⟩ ⟨33, by omega⟩ J) = true := by
  have h1 : uNum ⟨27, by omega⟩ ⟨33, by omega⟩ = vecAt 27 33 uVec293 := rfl
  rw [h1]; exact hPPT_odd_27_33_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_33_33_raw : checkPolyL3LinB 33 ⟨33, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨33, by omega⟩ ⟨33, by omega⟩ + vecAt 33 33 uVec305 J) = true := by decide
lemma hPPT_even_33_33 : checkPolyL3LinB 33 ⟨33, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨33, by omega⟩ ⟨33, by omega⟩ + uNum ⟨33, by omega⟩ ⟨33, by omega⟩ J) = true := by
  have h1 : uNum ⟨33, by omega⟩ ⟨33, by omega⟩ = vecAt 33 33 uVec305 := rfl
  rw [h1]; exact hPPT_even_33_33_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_33_33_raw : checkPolyL3LinB 33 ⟨33, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨33, by omega⟩ ⟨33, by omega⟩ - vecAt 33 33 uVec305 J) = true := by decide
lemma hPPT_odd_33_33 : checkPolyL3LinB 33 ⟨33, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨33, by omega⟩ ⟨33, by omega⟩ - uNum ⟨33, by omega⟩ ⟨33, by omega⟩ J) = true := by
  have h1 : uNum ⟨33, by omega⟩ ⟨33, by omega⟩ = vecAt 33 33 uVec305 := rfl
  rw [h1]; exact hPPT_odd_33_33_raw

end PIQEC.Lower.N33
