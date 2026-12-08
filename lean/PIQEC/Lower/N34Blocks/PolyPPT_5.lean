import PIQEC.Lower.N34Blocks.DataWUQ

namespace PIQEC.Lower.N34
open PIQEC.Lower PIQEC.Lower.ThreeCopy

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_0_10_raw : checkPolyL3LinB 34 ⟨0, by omega⟩ ⟨10, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨10, by omega⟩ + vecAt 0 10 uVec5 J) = true := by decide
lemma hPPT_even_0_10 : checkPolyL3LinB 34 ⟨0, by omega⟩ ⟨10, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨10, by omega⟩ + uNum ⟨0, by omega⟩ ⟨10, by omega⟩ J) = true := by
  have h1 : uNum ⟨0, by omega⟩ ⟨10, by omega⟩ = vecAt 0 10 uVec5 := rfl
  rw [h1]; exact hPPT_even_0_10_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_0_10_raw : checkPolyL3LinB 34 ⟨0, by omega⟩ ⟨10, by omega⟩ fL3Z gL3Z [] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨10, by omega⟩ - vecAt 0 10 uVec5 J) = true := by decide
lemma hPPT_odd_0_10 : checkPolyL3LinB 34 ⟨0, by omega⟩ ⟨10, by omega⟩ fL3Z gL3Z [] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨10, by omega⟩ - uNum ⟨0, by omega⟩ ⟨10, by omega⟩ J) = true := by
  have h1 : uNum ⟨0, by omega⟩ ⟨10, by omega⟩ = vecAt 0 10 uVec5 := rfl
  rw [h1]; exact hPPT_odd_0_10_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_0_34_raw : checkPolyL3LinB 34 ⟨0, by omega⟩ ⟨34, by omega⟩ fL3Z gL3Z [⟨34, by omega⟩] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨34, by omega⟩ + vecAt 0 34 uVec17 J) = true := by decide
lemma hPPT_even_0_34 : checkPolyL3LinB 34 ⟨0, by omega⟩ ⟨34, by omega⟩ fL3Z gL3Z [⟨34, by omega⟩] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨34, by omega⟩ + uNum ⟨0, by omega⟩ ⟨34, by omega⟩ J) = true := by
  have h1 : uNum ⟨0, by omega⟩ ⟨34, by omega⟩ = vecAt 0 34 uVec17 := rfl
  rw [h1]; exact hPPT_even_0_34_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_0_34_raw : checkPolyL3LinB 34 ⟨0, by omega⟩ ⟨34, by omega⟩ fL3Z gL3Z [] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨34, by omega⟩ - vecAt 0 34 uVec17 J) = true := by decide
lemma hPPT_odd_0_34 : checkPolyL3LinB 34 ⟨0, by omega⟩ ⟨34, by omega⟩ fL3Z gL3Z [] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨34, by omega⟩ - uNum ⟨0, by omega⟩ ⟨34, by omega⟩ J) = true := by
  have h1 : uNum ⟨0, by omega⟩ ⟨34, by omega⟩ = vecAt 0 34 uVec17 := rfl
  rw [h1]; exact hPPT_odd_0_34_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_1_23_raw : checkPolyL3LinB 34 ⟨1, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨22, by omega⟩, ⟨24, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨23, by omega⟩ + vecAt 1 23 uVec29 J) = true := by decide
lemma hPPT_even_1_23 : checkPolyL3LinB 34 ⟨1, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨22, by omega⟩, ⟨24, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨23, by omega⟩ + uNum ⟨1, by omega⟩ ⟨23, by omega⟩ J) = true := by
  have h1 : uNum ⟨1, by omega⟩ ⟨23, by omega⟩ = vecAt 1 23 uVec29 := rfl
  rw [h1]; exact hPPT_even_1_23_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_1_23_raw : checkPolyL3LinB 34 ⟨1, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨23, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨23, by omega⟩ - vecAt 1 23 uVec29 J) = true := by decide
lemma hPPT_odd_1_23 : checkPolyL3LinB 34 ⟨1, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨23, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨23, by omega⟩ - uNum ⟨1, by omega⟩ ⟨23, by omega⟩ J) = true := by
  have h1 : uNum ⟨1, by omega⟩ ⟨23, by omega⟩ = vecAt 1 23 uVec29 := rfl
  rw [h1]; exact hPPT_odd_1_23_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_2_14_raw : checkPolyL3LinB 34 ⟨2, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨14, by omega⟩ + vecAt 2 14 uVec41 J) = true := by decide
lemma hPPT_even_2_14 : checkPolyL3LinB 34 ⟨2, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨14, by omega⟩ + uNum ⟨2, by omega⟩ ⟨14, by omega⟩ J) = true := by
  have h1 : uNum ⟨2, by omega⟩ ⟨14, by omega⟩ = vecAt 2 14 uVec41 := rfl
  rw [h1]; exact hPPT_even_2_14_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_2_14_raw : checkPolyL3LinB 34 ⟨2, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [⟨13, by omega⟩, ⟨15, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨14, by omega⟩ - vecAt 2 14 uVec41 J) = true := by decide
lemma hPPT_odd_2_14 : checkPolyL3LinB 34 ⟨2, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [⟨13, by omega⟩, ⟨15, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨14, by omega⟩ - uNum ⟨2, by omega⟩ ⟨14, by omega⟩ J) = true := by
  have h1 : uNum ⟨2, by omega⟩ ⟨14, by omega⟩ = vecAt 2 14 uVec41 := rfl
  rw [h1]; exact hPPT_odd_2_14_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_3_5_raw : checkPolyL3LinB 34 ⟨3, by omega⟩ ⟨5, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨5, by omega⟩ + vecAt 3 5 uVec53 J) = true := by decide
lemma hPPT_even_3_5 : checkPolyL3LinB 34 ⟨3, by omega⟩ ⟨5, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨5, by omega⟩ + uNum ⟨3, by omega⟩ ⟨5, by omega⟩ J) = true := by
  have h1 : uNum ⟨3, by omega⟩ ⟨5, by omega⟩ = vecAt 3 5 uVec53 := rfl
  rw [h1]; exact hPPT_even_3_5_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_3_5_raw : checkPolyL3LinB 34 ⟨3, by omega⟩ ⟨5, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨5, by omega⟩ - vecAt 3 5 uVec53 J) = true := by decide
lemma hPPT_odd_3_5 : checkPolyL3LinB 34 ⟨3, by omega⟩ ⟨5, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨5, by omega⟩ - uNum ⟨3, by omega⟩ ⟨5, by omega⟩ J) = true := by
  have h1 : uNum ⟨3, by omega⟩ ⟨5, by omega⟩ = vecAt 3 5 uVec53 := rfl
  rw [h1]; exact hPPT_odd_3_5_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_3_29_raw : checkPolyL3LinB 34 ⟨3, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨29, by omega⟩ + vecAt 3 29 uVec65 J) = true := by decide
lemma hPPT_even_3_29 : checkPolyL3LinB 34 ⟨3, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨29, by omega⟩ + uNum ⟨3, by omega⟩ ⟨29, by omega⟩ J) = true := by
  have h1 : uNum ⟨3, by omega⟩ ⟨29, by omega⟩ = vecAt 3 29 uVec65 := rfl
  rw [h1]; exact hPPT_even_3_29_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_3_29_raw : checkPolyL3LinB 34 ⟨3, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨29, by omega⟩ - vecAt 3 29 uVec65 J) = true := by decide
lemma hPPT_odd_3_29 : checkPolyL3LinB 34 ⟨3, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨29, by omega⟩ - uNum ⟨3, by omega⟩ ⟨29, by omega⟩ J) = true := by
  have h1 : uNum ⟨3, by omega⟩ ⟨29, by omega⟩ = vecAt 3 29 uVec65 := rfl
  rw [h1]; exact hPPT_odd_3_29_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_4_22_raw : checkPolyL3LinB 34 ⟨4, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨22, by omega⟩ + vecAt 4 22 uVec77 J) = true := by decide
lemma hPPT_even_4_22 : checkPolyL3LinB 34 ⟨4, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨22, by omega⟩ + uNum ⟨4, by omega⟩ ⟨22, by omega⟩ J) = true := by
  have h1 : uNum ⟨4, by omega⟩ ⟨22, by omega⟩ = vecAt 4 22 uVec77 := rfl
  rw [h1]; exact hPPT_even_4_22_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_4_22_raw : checkPolyL3LinB 34 ⟨4, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨22, by omega⟩ - vecAt 4 22 uVec77 J) = true := by decide
lemma hPPT_odd_4_22 : checkPolyL3LinB 34 ⟨4, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨22, by omega⟩ - uNum ⟨4, by omega⟩ ⟨22, by omega⟩ J) = true := by
  have h1 : uNum ⟨4, by omega⟩ ⟨22, by omega⟩ = vecAt 4 22 uVec77 := rfl
  rw [h1]; exact hPPT_odd_4_22_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_5_15_raw : checkPolyL3LinB 34 ⟨5, by omega⟩ ⟨15, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨15, by omega⟩ + vecAt 5 15 uVec89 J) = true := by decide
lemma hPPT_even_5_15 : checkPolyL3LinB 34 ⟨5, by omega⟩ ⟨15, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨15, by omega⟩ + uNum ⟨5, by omega⟩ ⟨15, by omega⟩ J) = true := by
  have h1 : uNum ⟨5, by omega⟩ ⟨15, by omega⟩ = vecAt 5 15 uVec89 := rfl
  rw [h1]; exact hPPT_even_5_15_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_5_15_raw : checkPolyL3LinB 34 ⟨5, by omega⟩ ⟨15, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨15, by omega⟩ - vecAt 5 15 uVec89 J) = true := by decide
lemma hPPT_odd_5_15 : checkPolyL3LinB 34 ⟨5, by omega⟩ ⟨15, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨15, by omega⟩ - uNum ⟨5, by omega⟩ ⟨15, by omega⟩ J) = true := by
  have h1 : uNum ⟨5, by omega⟩ ⟨15, by omega⟩ = vecAt 5 15 uVec89 := rfl
  rw [h1]; exact hPPT_odd_5_15_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_6_10_raw : checkPolyL3LinB 34 ⟨6, by omega⟩ ⟨10, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨10, by omega⟩ + vecAt 6 10 uVec101 J) = true := by decide
lemma hPPT_even_6_10 : checkPolyL3LinB 34 ⟨6, by omega⟩ ⟨10, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨10, by omega⟩ + uNum ⟨6, by omega⟩ ⟨10, by omega⟩ J) = true := by
  have h1 : uNum ⟨6, by omega⟩ ⟨10, by omega⟩ = vecAt 6 10 uVec101 := rfl
  rw [h1]; exact hPPT_even_6_10_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_6_10_raw : checkPolyL3LinB 34 ⟨6, by omega⟩ ⟨10, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨10, by omega⟩ - vecAt 6 10 uVec101 J) = true := by decide
lemma hPPT_odd_6_10 : checkPolyL3LinB 34 ⟨6, by omega⟩ ⟨10, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨10, by omega⟩ - uNum ⟨6, by omega⟩ ⟨10, by omega⟩ J) = true := by
  have h1 : uNum ⟨6, by omega⟩ ⟨10, by omega⟩ = vecAt 6 10 uVec101 := rfl
  rw [h1]; exact hPPT_odd_6_10_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_6_34_raw : checkPolyL3LinB 34 ⟨6, by omega⟩ ⟨34, by omega⟩ fL3Z gL3Z [⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨34, by omega⟩ + vecAt 6 34 uVec113 J) = true := by decide
lemma hPPT_even_6_34 : checkPolyL3LinB 34 ⟨6, by omega⟩ ⟨34, by omega⟩ fL3Z gL3Z [⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨34, by omega⟩ + uNum ⟨6, by omega⟩ ⟨34, by omega⟩ J) = true := by
  have h1 : uNum ⟨6, by omega⟩ ⟨34, by omega⟩ = vecAt 6 34 uVec113 := rfl
  rw [h1]; exact hPPT_even_6_34_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_6_34_raw : checkPolyL3LinB 34 ⟨6, by omega⟩ ⟨34, by omega⟩ fL3Z gL3Z [⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨34, by omega⟩ - vecAt 6 34 uVec113 J) = true := by decide
lemma hPPT_odd_6_34 : checkPolyL3LinB 34 ⟨6, by omega⟩ ⟨34, by omega⟩ fL3Z gL3Z [⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨34, by omega⟩ - uNum ⟨6, by omega⟩ ⟨34, by omega⟩ J) = true := by
  have h1 : uNum ⟨6, by omega⟩ ⟨34, by omega⟩ = vecAt 6 34 uVec113 := rfl
  rw [h1]; exact hPPT_odd_6_34_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_7_29_raw : checkPolyL3LinB 34 ⟨7, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨29, by omega⟩ + vecAt 7 29 uVec125 J) = true := by decide
lemma hPPT_even_7_29 : checkPolyL3LinB 34 ⟨7, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨29, by omega⟩ + uNum ⟨7, by omega⟩ ⟨29, by omega⟩ J) = true := by
  have h1 : uNum ⟨7, by omega⟩ ⟨29, by omega⟩ = vecAt 7 29 uVec125 := rfl
  rw [h1]; exact hPPT_even_7_29_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_7_29_raw : checkPolyL3LinB 34 ⟨7, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨29, by omega⟩ - vecAt 7 29 uVec125 J) = true := by decide
lemma hPPT_odd_7_29 : checkPolyL3LinB 34 ⟨7, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨29, by omega⟩ - uNum ⟨7, by omega⟩ ⟨29, by omega⟩ J) = true := by
  have h1 : uNum ⟨7, by omega⟩ ⟨29, by omega⟩ = vecAt 7 29 uVec125 := rfl
  rw [h1]; exact hPPT_odd_7_29_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_8_26_raw : checkPolyL3LinB 34 ⟨8, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨26, by omega⟩ + vecAt 8 26 uVec137 J) = true := by decide
lemma hPPT_even_8_26 : checkPolyL3LinB 34 ⟨8, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨26, by omega⟩ + uNum ⟨8, by omega⟩ ⟨26, by omega⟩ J) = true := by
  have h1 : uNum ⟨8, by omega⟩ ⟨26, by omega⟩ = vecAt 8 26 uVec137 := rfl
  rw [h1]; exact hPPT_even_8_26_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_8_26_raw : checkPolyL3LinB 34 ⟨8, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨26, by omega⟩ - vecAt 8 26 uVec137 J) = true := by decide
lemma hPPT_odd_8_26 : checkPolyL3LinB 34 ⟨8, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨26, by omega⟩ - uNum ⟨8, by omega⟩ ⟨26, by omega⟩ J) = true := by
  have h1 : uNum ⟨8, by omega⟩ ⟨26, by omega⟩ = vecAt 8 26 uVec137 := rfl
  rw [h1]; exact hPPT_odd_8_26_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_9_23_raw : checkPolyL3LinB 34 ⟨9, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨23, by omega⟩ + vecAt 9 23 uVec149 J) = true := by decide
lemma hPPT_even_9_23 : checkPolyL3LinB 34 ⟨9, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨23, by omega⟩ + uNum ⟨9, by omega⟩ ⟨23, by omega⟩ J) = true := by
  have h1 : uNum ⟨9, by omega⟩ ⟨23, by omega⟩ = vecAt 9 23 uVec149 := rfl
  rw [h1]; exact hPPT_even_9_23_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_9_23_raw : checkPolyL3LinB 34 ⟨9, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨23, by omega⟩ - vecAt 9 23 uVec149 J) = true := by decide
lemma hPPT_odd_9_23 : checkPolyL3LinB 34 ⟨9, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨23, by omega⟩ - uNum ⟨9, by omega⟩ ⟨23, by omega⟩ J) = true := by
  have h1 : uNum ⟨9, by omega⟩ ⟨23, by omega⟩ = vecAt 9 23 uVec149 := rfl
  rw [h1]; exact hPPT_odd_9_23_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_10_22_raw : checkPolyL3LinB 34 ⟨10, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨22, by omega⟩ + vecAt 10 22 uVec161 J) = true := by decide
lemma hPPT_even_10_22 : checkPolyL3LinB 34 ⟨10, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨22, by omega⟩ + uNum ⟨10, by omega⟩ ⟨22, by omega⟩ J) = true := by
  have h1 : uNum ⟨10, by omega⟩ ⟨22, by omega⟩ = vecAt 10 22 uVec161 := rfl
  rw [h1]; exact hPPT_even_10_22_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_10_22_raw : checkPolyL3LinB 34 ⟨10, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨22, by omega⟩ - vecAt 10 22 uVec161 J) = true := by decide
lemma hPPT_odd_10_22 : checkPolyL3LinB 34 ⟨10, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨22, by omega⟩ - uNum ⟨10, by omega⟩ ⟨22, by omega⟩ J) = true := by
  have h1 : uNum ⟨10, by omega⟩ ⟨22, by omega⟩ = vecAt 10 22 uVec161 := rfl
  rw [h1]; exact hPPT_odd_10_22_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_11_21_raw : checkPolyL3LinB 34 ⟨11, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨21, by omega⟩ + vecAt 11 21 uVec173 J) = true := by decide
lemma hPPT_even_11_21 : checkPolyL3LinB 34 ⟨11, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨21, by omega⟩ + uNum ⟨11, by omega⟩ ⟨21, by omega⟩ J) = true := by
  have h1 : uNum ⟨11, by omega⟩ ⟨21, by omega⟩ = vecAt 11 21 uVec173 := rfl
  rw [h1]; exact hPPT_even_11_21_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_11_21_raw : checkPolyL3LinB 34 ⟨11, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨21, by omega⟩ - vecAt 11 21 uVec173 J) = true := by decide
lemma hPPT_odd_11_21 : checkPolyL3LinB 34 ⟨11, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨21, by omega⟩ - uNum ⟨11, by omega⟩ ⟨21, by omega⟩ J) = true := by
  have h1 : uNum ⟨11, by omega⟩ ⟨21, by omega⟩ = vecAt 11 21 uVec173 := rfl
  rw [h1]; exact hPPT_odd_11_21_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_12_22_raw : checkPolyL3LinB 34 ⟨12, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨22, by omega⟩ + vecAt 12 22 uVec185 J) = true := by decide
lemma hPPT_even_12_22 : checkPolyL3LinB 34 ⟨12, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨22, by omega⟩ + uNum ⟨12, by omega⟩ ⟨22, by omega⟩ J) = true := by
  have h1 : uNum ⟨12, by omega⟩ ⟨22, by omega⟩ = vecAt 12 22 uVec185 := rfl
  rw [h1]; exact hPPT_even_12_22_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_12_22_raw : checkPolyL3LinB 34 ⟨12, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨22, by omega⟩ - vecAt 12 22 uVec185 J) = true := by decide
lemma hPPT_odd_12_22 : checkPolyL3LinB 34 ⟨12, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨22, by omega⟩ - uNum ⟨12, by omega⟩ ⟨22, by omega⟩ J) = true := by
  have h1 : uNum ⟨12, by omega⟩ ⟨22, by omega⟩ = vecAt 12 22 uVec185 := rfl
  rw [h1]; exact hPPT_odd_12_22_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_13_23_raw : checkPolyL3LinB 34 ⟨13, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨13, by omega⟩ ⟨23, by omega⟩ + vecAt 13 23 uVec197 J) = true := by decide
lemma hPPT_even_13_23 : checkPolyL3LinB 34 ⟨13, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨13, by omega⟩ ⟨23, by omega⟩ + uNum ⟨13, by omega⟩ ⟨23, by omega⟩ J) = true := by
  have h1 : uNum ⟨13, by omega⟩ ⟨23, by omega⟩ = vecAt 13 23 uVec197 := rfl
  rw [h1]; exact hPPT_even_13_23_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_13_23_raw : checkPolyL3LinB 34 ⟨13, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨13, by omega⟩ ⟨23, by omega⟩ - vecAt 13 23 uVec197 J) = true := by decide
lemma hPPT_odd_13_23 : checkPolyL3LinB 34 ⟨13, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨13, by omega⟩ ⟨23, by omega⟩ - uNum ⟨13, by omega⟩ ⟨23, by omega⟩ J) = true := by
  have h1 : uNum ⟨13, by omega⟩ ⟨23, by omega⟩ = vecAt 13 23 uVec197 := rfl
  rw [h1]; exact hPPT_odd_13_23_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_14_26_raw : checkPolyL3LinB 34 ⟨14, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨14, by omega⟩ ⟨26, by omega⟩ + vecAt 14 26 uVec209 J) = true := by decide
lemma hPPT_even_14_26 : checkPolyL3LinB 34 ⟨14, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨14, by omega⟩ ⟨26, by omega⟩ + uNum ⟨14, by omega⟩ ⟨26, by omega⟩ J) = true := by
  have h1 : uNum ⟨14, by omega⟩ ⟨26, by omega⟩ = vecAt 14 26 uVec209 := rfl
  rw [h1]; exact hPPT_even_14_26_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_14_26_raw : checkPolyL3LinB 34 ⟨14, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨14, by omega⟩ ⟨26, by omega⟩ - vecAt 14 26 uVec209 J) = true := by decide
lemma hPPT_odd_14_26 : checkPolyL3LinB 34 ⟨14, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨14, by omega⟩ ⟨26, by omega⟩ - uNum ⟨14, by omega⟩ ⟨26, by omega⟩ J) = true := by
  have h1 : uNum ⟨14, by omega⟩ ⟨26, by omega⟩ = vecAt 14 26 uVec209 := rfl
  rw [h1]; exact hPPT_odd_14_26_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_15_29_raw : checkPolyL3LinB 34 ⟨15, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨15, by omega⟩ ⟨29, by omega⟩ + vecAt 15 29 uVec221 J) = true := by decide
lemma hPPT_even_15_29 : checkPolyL3LinB 34 ⟨15, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨15, by omega⟩ ⟨29, by omega⟩ + uNum ⟨15, by omega⟩ ⟨29, by omega⟩ J) = true := by
  have h1 : uNum ⟨15, by omega⟩ ⟨29, by omega⟩ = vecAt 15 29 uVec221 := rfl
  rw [h1]; exact hPPT_even_15_29_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_15_29_raw : checkPolyL3LinB 34 ⟨15, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨15, by omega⟩ ⟨29, by omega⟩ - vecAt 15 29 uVec221 J) = true := by decide
lemma hPPT_odd_15_29 : checkPolyL3LinB 34 ⟨15, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨15, by omega⟩ ⟨29, by omega⟩ - uNum ⟨15, by omega⟩ ⟨29, by omega⟩ J) = true := by
  have h1 : uNum ⟨15, by omega⟩ ⟨29, by omega⟩ = vecAt 15 29 uVec221 := rfl
  rw [h1]; exact hPPT_odd_15_29_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_16_34_raw : checkPolyL3LinB 34 ⟨16, by omega⟩ ⟨34, by omega⟩ fL3Z gL3Z [⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨16, by omega⟩ ⟨34, by omega⟩ + vecAt 16 34 uVec233 J) = true := by decide
lemma hPPT_even_16_34 : checkPolyL3LinB 34 ⟨16, by omega⟩ ⟨34, by omega⟩ fL3Z gL3Z [⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨16, by omega⟩ ⟨34, by omega⟩ + uNum ⟨16, by omega⟩ ⟨34, by omega⟩ J) = true := by
  have h1 : uNum ⟨16, by omega⟩ ⟨34, by omega⟩ = vecAt 16 34 uVec233 := rfl
  rw [h1]; exact hPPT_even_16_34_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_16_34_raw : checkPolyL3LinB 34 ⟨16, by omega⟩ ⟨34, by omega⟩ fL3Z gL3Z [⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨16, by omega⟩ ⟨34, by omega⟩ - vecAt 16 34 uVec233 J) = true := by decide
lemma hPPT_odd_16_34 : checkPolyL3LinB 34 ⟨16, by omega⟩ ⟨34, by omega⟩ fL3Z gL3Z [⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨16, by omega⟩ ⟨34, by omega⟩ - uNum ⟨16, by omega⟩ ⟨34, by omega⟩ J) = true := by
  have h1 : uNum ⟨16, by omega⟩ ⟨34, by omega⟩ = vecAt 16 34 uVec233 := rfl
  rw [h1]; exact hPPT_odd_16_34_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_18_22_raw : checkPolyL3LinB 34 ⟨18, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨18, by omega⟩ ⟨22, by omega⟩ + vecAt 18 22 uVec245 J) = true := by decide
lemma hPPT_even_18_22 : checkPolyL3LinB 34 ⟨18, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨18, by omega⟩ ⟨22, by omega⟩ + uNum ⟨18, by omega⟩ ⟨22, by omega⟩ J) = true := by
  have h1 : uNum ⟨18, by omega⟩ ⟨22, by omega⟩ = vecAt 18 22 uVec245 := rfl
  rw [h1]; exact hPPT_even_18_22_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_18_22_raw : checkPolyL3LinB 34 ⟨18, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨18, by omega⟩ ⟨22, by omega⟩ - vecAt 18 22 uVec245 J) = true := by decide
lemma hPPT_odd_18_22 : checkPolyL3LinB 34 ⟨18, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨18, by omega⟩ ⟨22, by omega⟩ - uNum ⟨18, by omega⟩ ⟨22, by omega⟩ J) = true := by
  have h1 : uNum ⟨18, by omega⟩ ⟨22, by omega⟩ = vecAt 18 22 uVec245 := rfl
  rw [h1]; exact hPPT_odd_18_22_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_19_29_raw : checkPolyL3LinB 34 ⟨19, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨19, by omega⟩ ⟨29, by omega⟩ + vecAt 19 29 uVec257 J) = true := by decide
lemma hPPT_even_19_29 : checkPolyL3LinB 34 ⟨19, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨19, by omega⟩ ⟨29, by omega⟩ + uNum ⟨19, by omega⟩ ⟨29, by omega⟩ J) = true := by
  have h1 : uNum ⟨19, by omega⟩ ⟨29, by omega⟩ = vecAt 19 29 uVec257 := rfl
  rw [h1]; exact hPPT_even_19_29_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_19_29_raw : checkPolyL3LinB 34 ⟨19, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨19, by omega⟩ ⟨29, by omega⟩ - vecAt 19 29 uVec257 J) = true := by decide
lemma hPPT_odd_19_29 : checkPolyL3LinB 34 ⟨19, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨19, by omega⟩ ⟨29, by omega⟩ - uNum ⟨19, by omega⟩ ⟨29, by omega⟩ J) = true := by
  have h1 : uNum ⟨19, by omega⟩ ⟨29, by omega⟩ = vecAt 19 29 uVec257 := rfl
  rw [h1]; exact hPPT_odd_19_29_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_21_23_raw : checkPolyL3LinB 34 ⟨21, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨21, by omega⟩ ⟨23, by omega⟩ + vecAt 21 23 uVec269 J) = true := by decide
lemma hPPT_even_21_23 : checkPolyL3LinB 34 ⟨21, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨21, by omega⟩ ⟨23, by omega⟩ + uNum ⟨21, by omega⟩ ⟨23, by omega⟩ J) = true := by
  have h1 : uNum ⟨21, by omega⟩ ⟨23, by omega⟩ = vecAt 21 23 uVec269 := rfl
  rw [h1]; exact hPPT_even_21_23_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_21_23_raw : checkPolyL3LinB 34 ⟨21, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨21, by omega⟩ ⟨23, by omega⟩ - vecAt 21 23 uVec269 J) = true := by decide
lemma hPPT_odd_21_23 : checkPolyL3LinB 34 ⟨21, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨21, by omega⟩ ⟨23, by omega⟩ - uNum ⟨21, by omega⟩ ⟨23, by omega⟩ J) = true := by
  have h1 : uNum ⟨21, by omega⟩ ⟨23, by omega⟩ = vecAt 21 23 uVec269 := rfl
  rw [h1]; exact hPPT_odd_21_23_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_22_34_raw : checkPolyL3LinB 34 ⟨22, by omega⟩ ⟨34, by omega⟩ fL3Z gL3Z [⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨22, by omega⟩ ⟨34, by omega⟩ + vecAt 22 34 uVec281 J) = true := by decide
lemma hPPT_even_22_34 : checkPolyL3LinB 34 ⟨22, by omega⟩ ⟨34, by omega⟩ fL3Z gL3Z [⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨22, by omega⟩ ⟨34, by omega⟩ + uNum ⟨22, by omega⟩ ⟨34, by omega⟩ J) = true := by
  have h1 : uNum ⟨22, by omega⟩ ⟨34, by omega⟩ = vecAt 22 34 uVec281 := rfl
  rw [h1]; exact hPPT_even_22_34_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_22_34_raw : checkPolyL3LinB 34 ⟨22, by omega⟩ ⟨34, by omega⟩ fL3Z gL3Z [⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨22, by omega⟩ ⟨34, by omega⟩ - vecAt 22 34 uVec281 J) = true := by decide
lemma hPPT_odd_22_34 : checkPolyL3LinB 34 ⟨22, by omega⟩ ⟨34, by omega⟩ fL3Z gL3Z [⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨22, by omega⟩ ⟨34, by omega⟩ - uNum ⟨22, by omega⟩ ⟨34, by omega⟩ J) = true := by
  have h1 : uNum ⟨22, by omega⟩ ⟨34, by omega⟩ = vecAt 22 34 uVec281 := rfl
  rw [h1]; exact hPPT_odd_22_34_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_24_34_raw : checkPolyL3LinB 34 ⟨24, by omega⟩ ⟨34, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨24, by omega⟩ ⟨34, by omega⟩ + vecAt 24 34 uVec293 J) = true := by decide
lemma hPPT_even_24_34 : checkPolyL3LinB 34 ⟨24, by omega⟩ ⟨34, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨24, by omega⟩ ⟨34, by omega⟩ + uNum ⟨24, by omega⟩ ⟨34, by omega⟩ J) = true := by
  have h1 : uNum ⟨24, by omega⟩ ⟨34, by omega⟩ = vecAt 24 34 uVec293 := rfl
  rw [h1]; exact hPPT_even_24_34_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_24_34_raw : checkPolyL3LinB 34 ⟨24, by omega⟩ ⟨34, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨24, by omega⟩ ⟨34, by omega⟩ - vecAt 24 34 uVec293 J) = true := by decide
lemma hPPT_odd_24_34 : checkPolyL3LinB 34 ⟨24, by omega⟩ ⟨34, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨24, by omega⟩ ⟨34, by omega⟩ - uNum ⟨24, by omega⟩ ⟨34, by omega⟩ J) = true := by
  have h1 : uNum ⟨24, by omega⟩ ⟨34, by omega⟩ = vecAt 24 34 uVec293 := rfl
  rw [h1]; exact hPPT_odd_24_34_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_27_29_raw : checkPolyL3LinB 34 ⟨27, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨27, by omega⟩ ⟨29, by omega⟩ + vecAt 27 29 uVec305 J) = true := by decide
lemma hPPT_even_27_29 : checkPolyL3LinB 34 ⟨27, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨27, by omega⟩ ⟨29, by omega⟩ + uNum ⟨27, by omega⟩ ⟨29, by omega⟩ J) = true := by
  have h1 : uNum ⟨27, by omega⟩ ⟨29, by omega⟩ = vecAt 27 29 uVec305 := rfl
  rw [h1]; exact hPPT_even_27_29_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_27_29_raw : checkPolyL3LinB 34 ⟨27, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨27, by omega⟩ ⟨29, by omega⟩ - vecAt 27 29 uVec305 J) = true := by decide
lemma hPPT_odd_27_29 : checkPolyL3LinB 34 ⟨27, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨27, by omega⟩ ⟨29, by omega⟩ - uNum ⟨27, by omega⟩ ⟨29, by omega⟩ J) = true := by
  have h1 : uNum ⟨27, by omega⟩ ⟨29, by omega⟩ = vecAt 27 29 uVec305 := rfl
  rw [h1]; exact hPPT_odd_27_29_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_30_34_raw : checkPolyL3LinB 34 ⟨30, by omega⟩ ⟨34, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨30, by omega⟩ ⟨34, by omega⟩ + vecAt 30 34 uVec317 J) = true := by decide
lemma hPPT_even_30_34 : checkPolyL3LinB 34 ⟨30, by omega⟩ ⟨34, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨30, by omega⟩ ⟨34, by omega⟩ + uNum ⟨30, by omega⟩ ⟨34, by omega⟩ J) = true := by
  have h1 : uNum ⟨30, by omega⟩ ⟨34, by omega⟩ = vecAt 30 34 uVec317 := rfl
  rw [h1]; exact hPPT_even_30_34_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_30_34_raw : checkPolyL3LinB 34 ⟨30, by omega⟩ ⟨34, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨30, by omega⟩ ⟨34, by omega⟩ - vecAt 30 34 uVec317 J) = true := by decide
lemma hPPT_odd_30_34 : checkPolyL3LinB 34 ⟨30, by omega⟩ ⟨34, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨30, by omega⟩ ⟨34, by omega⟩ - uNum ⟨30, by omega⟩ ⟨34, by omega⟩ J) = true := by
  have h1 : uNum ⟨30, by omega⟩ ⟨34, by omega⟩ = vecAt 30 34 uVec317 := rfl
  rw [h1]; exact hPPT_odd_30_34_raw

end PIQEC.Lower.N34
