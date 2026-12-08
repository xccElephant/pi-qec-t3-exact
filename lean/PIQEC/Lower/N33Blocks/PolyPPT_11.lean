import PIQEC.Lower.N33Blocks.DataWUQ

namespace PIQEC.Lower.N33
open PIQEC.Lower PIQEC.Lower.ThreeCopy

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_0_22_raw : checkPolyL3LinB 33 ⟨0, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨22, by omega⟩] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨22, by omega⟩ + vecAt 0 22 uVec11 J) = true := by decide
lemma hPPT_even_0_22 : checkPolyL3LinB 33 ⟨0, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨22, by omega⟩] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨22, by omega⟩ + uNum ⟨0, by omega⟩ ⟨22, by omega⟩ J) = true := by
  have h1 : uNum ⟨0, by omega⟩ ⟨22, by omega⟩ = vecAt 0 22 uVec11 := rfl
  rw [h1]; exact hPPT_even_0_22_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_0_22_raw : checkPolyL3LinB 33 ⟨0, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨22, by omega⟩ - vecAt 0 22 uVec11 J) = true := by decide
lemma hPPT_odd_0_22 : checkPolyL3LinB 33 ⟨0, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨22, by omega⟩ - uNum ⟨0, by omega⟩ ⟨22, by omega⟩ J) = true := by
  have h1 : uNum ⟨0, by omega⟩ ⟨22, by omega⟩ = vecAt 0 22 uVec11 := rfl
  rw [h1]; exact hPPT_odd_0_22_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_1_13_raw : checkPolyL3LinB 33 ⟨1, by omega⟩ ⟨13, by omega⟩ fL3Z gL3Z [⟨12, by omega⟩, ⟨14, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨13, by omega⟩ + vecAt 1 13 uVec23 J) = true := by decide
lemma hPPT_even_1_13 : checkPolyL3LinB 33 ⟨1, by omega⟩ ⟨13, by omega⟩ fL3Z gL3Z [⟨12, by omega⟩, ⟨14, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨13, by omega⟩ + uNum ⟨1, by omega⟩ ⟨13, by omega⟩ J) = true := by
  have h1 : uNum ⟨1, by omega⟩ ⟨13, by omega⟩ = vecAt 1 13 uVec23 := rfl
  rw [h1]; exact hPPT_even_1_13_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_1_13_raw : checkPolyL3LinB 33 ⟨1, by omega⟩ ⟨13, by omega⟩ fL3Z gL3Z [⟨13, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨13, by omega⟩ - vecAt 1 13 uVec23 J) = true := by decide
lemma hPPT_odd_1_13 : checkPolyL3LinB 33 ⟨1, by omega⟩ ⟨13, by omega⟩ fL3Z gL3Z [⟨13, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨13, by omega⟩ - uNum ⟨1, by omega⟩ ⟨13, by omega⟩ J) = true := by
  have h1 : uNum ⟨1, by omega⟩ ⟨13, by omega⟩ = vecAt 1 13 uVec23 := rfl
  rw [h1]; exact hPPT_odd_1_13_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_2_4_raw : checkPolyL3LinB 33 ⟨2, by omega⟩ ⟨4, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨4, by omega⟩ + vecAt 2 4 uVec35 J) = true := by decide
lemma hPPT_even_2_4 : checkPolyL3LinB 33 ⟨2, by omega⟩ ⟨4, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨4, by omega⟩ + uNum ⟨2, by omega⟩ ⟨4, by omega⟩ J) = true := by
  have h1 : uNum ⟨2, by omega⟩ ⟨4, by omega⟩ = vecAt 2 4 uVec35 := rfl
  rw [h1]; exact hPPT_even_2_4_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_2_4_raw : checkPolyL3LinB 33 ⟨2, by omega⟩ ⟨4, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨4, by omega⟩ - vecAt 2 4 uVec35 J) = true := by decide
lemma hPPT_odd_2_4 : checkPolyL3LinB 33 ⟨2, by omega⟩ ⟨4, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨4, by omega⟩ - uNum ⟨2, by omega⟩ ⟨4, by omega⟩ J) = true := by
  have h1 : uNum ⟨2, by omega⟩ ⟨4, by omega⟩ = vecAt 2 4 uVec35 := rfl
  rw [h1]; exact hPPT_odd_2_4_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_2_28_raw : checkPolyL3LinB 33 ⟨2, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨28, by omega⟩ + vecAt 2 28 uVec47 J) = true := by decide
lemma hPPT_even_2_28 : checkPolyL3LinB 33 ⟨2, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨28, by omega⟩ + uNum ⟨2, by omega⟩ ⟨28, by omega⟩ J) = true := by
  have h1 : uNum ⟨2, by omega⟩ ⟨28, by omega⟩ = vecAt 2 28 uVec47 := rfl
  rw [h1]; exact hPPT_even_2_28_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_2_28_raw : checkPolyL3LinB 33 ⟨2, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨27, by omega⟩, ⟨29, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨28, by omega⟩ - vecAt 2 28 uVec47 J) = true := by decide
lemma hPPT_odd_2_28 : checkPolyL3LinB 33 ⟨2, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨27, by omega⟩, ⟨29, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨28, by omega⟩ - uNum ⟨2, by omega⟩ ⟨28, by omega⟩ J) = true := by
  have h1 : uNum ⟨2, by omega⟩ ⟨28, by omega⟩ = vecAt 2 28 uVec47 := rfl
  rw [h1]; exact hPPT_odd_2_28_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_3_21_raw : checkPolyL3LinB 33 ⟨3, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨21, by omega⟩ + vecAt 3 21 uVec59 J) = true := by decide
lemma hPPT_even_3_21 : checkPolyL3LinB 33 ⟨3, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨21, by omega⟩ + uNum ⟨3, by omega⟩ ⟨21, by omega⟩ J) = true := by
  have h1 : uNum ⟨3, by omega⟩ ⟨21, by omega⟩ = vecAt 3 21 uVec59 := rfl
  rw [h1]; exact hPPT_even_3_21_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_3_21_raw : checkPolyL3LinB 33 ⟨3, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨21, by omega⟩ - vecAt 3 21 uVec59 J) = true := by decide
lemma hPPT_odd_3_21 : checkPolyL3LinB 33 ⟨3, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨21, by omega⟩ - uNum ⟨3, by omega⟩ ⟨21, by omega⟩ J) = true := by
  have h1 : uNum ⟨3, by omega⟩ ⟨21, by omega⟩ = vecAt 3 21 uVec59 := rfl
  rw [h1]; exact hPPT_odd_3_21_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_4_14_raw : checkPolyL3LinB 33 ⟨4, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨14, by omega⟩ + vecAt 4 14 uVec71 J) = true := by decide
lemma hPPT_even_4_14 : checkPolyL3LinB 33 ⟨4, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨14, by omega⟩ + uNum ⟨4, by omega⟩ ⟨14, by omega⟩ J) = true := by
  have h1 : uNum ⟨4, by omega⟩ ⟨14, by omega⟩ = vecAt 4 14 uVec71 := rfl
  rw [h1]; exact hPPT_even_4_14_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_4_14_raw : checkPolyL3LinB 33 ⟨4, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨14, by omega⟩ - vecAt 4 14 uVec71 J) = true := by decide
lemma hPPT_odd_4_14 : checkPolyL3LinB 33 ⟨4, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨14, by omega⟩ - uNum ⟨4, by omega⟩ ⟨14, by omega⟩ J) = true := by
  have h1 : uNum ⟨4, by omega⟩ ⟨14, by omega⟩ = vecAt 4 14 uVec71 := rfl
  rw [h1]; exact hPPT_odd_4_14_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_5_9_raw : checkPolyL3LinB 33 ⟨5, by omega⟩ ⟨9, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨9, by omega⟩ + vecAt 5 9 uVec83 J) = true := by decide
lemma hPPT_even_5_9 : checkPolyL3LinB 33 ⟨5, by omega⟩ ⟨9, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨9, by omega⟩ + uNum ⟨5, by omega⟩ ⟨9, by omega⟩ J) = true := by
  have h1 : uNum ⟨5, by omega⟩ ⟨9, by omega⟩ = vecAt 5 9 uVec83 := rfl
  rw [h1]; exact hPPT_even_5_9_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_5_9_raw : checkPolyL3LinB 33 ⟨5, by omega⟩ ⟨9, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨9, by omega⟩ - vecAt 5 9 uVec83 J) = true := by decide
lemma hPPT_odd_5_9 : checkPolyL3LinB 33 ⟨5, by omega⟩ ⟨9, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨9, by omega⟩ - uNum ⟨5, by omega⟩ ⟨9, by omega⟩ J) = true := by
  have h1 : uNum ⟨5, by omega⟩ ⟨9, by omega⟩ = vecAt 5 9 uVec83 := rfl
  rw [h1]; exact hPPT_odd_5_9_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_5_33_raw : checkPolyL3LinB 33 ⟨5, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨33, by omega⟩ + vecAt 5 33 uVec95 J) = true := by decide
lemma hPPT_even_5_33 : checkPolyL3LinB 33 ⟨5, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨33, by omega⟩ + uNum ⟨5, by omega⟩ ⟨33, by omega⟩ J) = true := by
  have h1 : uNum ⟨5, by omega⟩ ⟨33, by omega⟩ = vecAt 5 33 uVec95 := rfl
  rw [h1]; exact hPPT_even_5_33_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_5_33_raw : checkPolyL3LinB 33 ⟨5, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨33, by omega⟩ - vecAt 5 33 uVec95 J) = true := by decide
lemma hPPT_odd_5_33 : checkPolyL3LinB 33 ⟨5, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨33, by omega⟩ - uNum ⟨5, by omega⟩ ⟨33, by omega⟩ J) = true := by
  have h1 : uNum ⟨5, by omega⟩ ⟨33, by omega⟩ = vecAt 5 33 uVec95 := rfl
  rw [h1]; exact hPPT_odd_5_33_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_6_28_raw : checkPolyL3LinB 33 ⟨6, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨28, by omega⟩ + vecAt 6 28 uVec107 J) = true := by decide
lemma hPPT_even_6_28 : checkPolyL3LinB 33 ⟨6, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨28, by omega⟩ + uNum ⟨6, by omega⟩ ⟨28, by omega⟩ J) = true := by
  have h1 : uNum ⟨6, by omega⟩ ⟨28, by omega⟩ = vecAt 6 28 uVec107 := rfl
  rw [h1]; exact hPPT_even_6_28_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_6_28_raw : checkPolyL3LinB 33 ⟨6, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨28, by omega⟩ - vecAt 6 28 uVec107 J) = true := by decide
lemma hPPT_odd_6_28 : checkPolyL3LinB 33 ⟨6, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨28, by omega⟩ - uNum ⟨6, by omega⟩ ⟨28, by omega⟩ J) = true := by
  have h1 : uNum ⟨6, by omega⟩ ⟨28, by omega⟩ = vecAt 6 28 uVec107 := rfl
  rw [h1]; exact hPPT_odd_6_28_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_7_25_raw : checkPolyL3LinB 33 ⟨7, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨25, by omega⟩ + vecAt 7 25 uVec119 J) = true := by decide
lemma hPPT_even_7_25 : checkPolyL3LinB 33 ⟨7, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨25, by omega⟩ + uNum ⟨7, by omega⟩ ⟨25, by omega⟩ J) = true := by
  have h1 : uNum ⟨7, by omega⟩ ⟨25, by omega⟩ = vecAt 7 25 uVec119 := rfl
  rw [h1]; exact hPPT_even_7_25_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_7_25_raw : checkPolyL3LinB 33 ⟨7, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨25, by omega⟩ - vecAt 7 25 uVec119 J) = true := by decide
lemma hPPT_odd_7_25 : checkPolyL3LinB 33 ⟨7, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨25, by omega⟩ - uNum ⟨7, by omega⟩ ⟨25, by omega⟩ J) = true := by
  have h1 : uNum ⟨7, by omega⟩ ⟨25, by omega⟩ = vecAt 7 25 uVec119 := rfl
  rw [h1]; exact hPPT_odd_7_25_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_8_22_raw : checkPolyL3LinB 33 ⟨8, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨22, by omega⟩ + vecAt 8 22 uVec131 J) = true := by decide
lemma hPPT_even_8_22 : checkPolyL3LinB 33 ⟨8, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨22, by omega⟩ + uNum ⟨8, by omega⟩ ⟨22, by omega⟩ J) = true := by
  have h1 : uNum ⟨8, by omega⟩ ⟨22, by omega⟩ = vecAt 8 22 uVec131 := rfl
  rw [h1]; exact hPPT_even_8_22_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_8_22_raw : checkPolyL3LinB 33 ⟨8, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨22, by omega⟩ - vecAt 8 22 uVec131 J) = true := by decide
lemma hPPT_odd_8_22 : checkPolyL3LinB 33 ⟨8, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨22, by omega⟩ - uNum ⟨8, by omega⟩ ⟨22, by omega⟩ J) = true := by
  have h1 : uNum ⟨8, by omega⟩ ⟨22, by omega⟩ = vecAt 8 22 uVec131 := rfl
  rw [h1]; exact hPPT_odd_8_22_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_9_21_raw : checkPolyL3LinB 33 ⟨9, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨21, by omega⟩ + vecAt 9 21 uVec143 J) = true := by decide
lemma hPPT_even_9_21 : checkPolyL3LinB 33 ⟨9, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨21, by omega⟩ + uNum ⟨9, by omega⟩ ⟨21, by omega⟩ J) = true := by
  have h1 : uNum ⟨9, by omega⟩ ⟨21, by omega⟩ = vecAt 9 21 uVec143 := rfl
  rw [h1]; exact hPPT_even_9_21_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_9_21_raw : checkPolyL3LinB 33 ⟨9, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨21, by omega⟩ - vecAt 9 21 uVec143 J) = true := by decide
lemma hPPT_odd_9_21 : checkPolyL3LinB 33 ⟨9, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨21, by omega⟩ - uNum ⟨9, by omega⟩ ⟨21, by omega⟩ J) = true := by
  have h1 : uNum ⟨9, by omega⟩ ⟨21, by omega⟩ = vecAt 9 21 uVec143 := rfl
  rw [h1]; exact hPPT_odd_9_21_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_10_20_raw : checkPolyL3LinB 33 ⟨10, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨20, by omega⟩ + vecAt 10 20 uVec155 J) = true := by decide
lemma hPPT_even_10_20 : checkPolyL3LinB 33 ⟨10, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨20, by omega⟩ + uNum ⟨10, by omega⟩ ⟨20, by omega⟩ J) = true := by
  have h1 : uNum ⟨10, by omega⟩ ⟨20, by omega⟩ = vecAt 10 20 uVec155 := rfl
  rw [h1]; exact hPPT_even_10_20_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_10_20_raw : checkPolyL3LinB 33 ⟨10, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨20, by omega⟩ - vecAt 10 20 uVec155 J) = true := by decide
lemma hPPT_odd_10_20 : checkPolyL3LinB 33 ⟨10, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨20, by omega⟩ - uNum ⟨10, by omega⟩ ⟨20, by omega⟩ J) = true := by
  have h1 : uNum ⟨10, by omega⟩ ⟨20, by omega⟩ = vecAt 10 20 uVec155 := rfl
  rw [h1]; exact hPPT_odd_10_20_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_11_21_raw : checkPolyL3LinB 33 ⟨11, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨21, by omega⟩ + vecAt 11 21 uVec167 J) = true := by decide
lemma hPPT_even_11_21 : checkPolyL3LinB 33 ⟨11, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨21, by omega⟩ + uNum ⟨11, by omega⟩ ⟨21, by omega⟩ J) = true := by
  have h1 : uNum ⟨11, by omega⟩ ⟨21, by omega⟩ = vecAt 11 21 uVec167 := rfl
  rw [h1]; exact hPPT_even_11_21_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_11_21_raw : checkPolyL3LinB 33 ⟨11, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨21, by omega⟩ - vecAt 11 21 uVec167 J) = true := by decide
lemma hPPT_odd_11_21 : checkPolyL3LinB 33 ⟨11, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨21, by omega⟩ - uNum ⟨11, by omega⟩ ⟨21, by omega⟩ J) = true := by
  have h1 : uNum ⟨11, by omega⟩ ⟨21, by omega⟩ = vecAt 11 21 uVec167 := rfl
  rw [h1]; exact hPPT_odd_11_21_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_12_22_raw : checkPolyL3LinB 33 ⟨12, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨22, by omega⟩ + vecAt 12 22 uVec179 J) = true := by decide
lemma hPPT_even_12_22 : checkPolyL3LinB 33 ⟨12, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨22, by omega⟩ + uNum ⟨12, by omega⟩ ⟨22, by omega⟩ J) = true := by
  have h1 : uNum ⟨12, by omega⟩ ⟨22, by omega⟩ = vecAt 12 22 uVec179 := rfl
  rw [h1]; exact hPPT_even_12_22_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_12_22_raw : checkPolyL3LinB 33 ⟨12, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨22, by omega⟩ - vecAt 12 22 uVec179 J) = true := by decide
lemma hPPT_odd_12_22 : checkPolyL3LinB 33 ⟨12, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨22, by omega⟩ - uNum ⟨12, by omega⟩ ⟨22, by omega⟩ J) = true := by
  have h1 : uNum ⟨12, by omega⟩ ⟨22, by omega⟩ = vecAt 12 22 uVec179 := rfl
  rw [h1]; exact hPPT_odd_12_22_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_13_25_raw : checkPolyL3LinB 33 ⟨13, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨13, by omega⟩ ⟨25, by omega⟩ + vecAt 13 25 uVec191 J) = true := by decide
lemma hPPT_even_13_25 : checkPolyL3LinB 33 ⟨13, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨13, by omega⟩ ⟨25, by omega⟩ + uNum ⟨13, by omega⟩ ⟨25, by omega⟩ J) = true := by
  have h1 : uNum ⟨13, by omega⟩ ⟨25, by omega⟩ = vecAt 13 25 uVec191 := rfl
  rw [h1]; exact hPPT_even_13_25_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_13_25_raw : checkPolyL3LinB 33 ⟨13, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨13, by omega⟩ ⟨25, by omega⟩ - vecAt 13 25 uVec191 J) = true := by decide
lemma hPPT_odd_13_25 : checkPolyL3LinB 33 ⟨13, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨13, by omega⟩ ⟨25, by omega⟩ - uNum ⟨13, by omega⟩ ⟨25, by omega⟩ J) = true := by
  have h1 : uNum ⟨13, by omega⟩ ⟨25, by omega⟩ = vecAt 13 25 uVec191 := rfl
  rw [h1]; exact hPPT_odd_13_25_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_14_28_raw : checkPolyL3LinB 33 ⟨14, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨14, by omega⟩ ⟨28, by omega⟩ + vecAt 14 28 uVec203 J) = true := by decide
lemma hPPT_even_14_28 : checkPolyL3LinB 33 ⟨14, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨14, by omega⟩ ⟨28, by omega⟩ + uNum ⟨14, by omega⟩ ⟨28, by omega⟩ J) = true := by
  have h1 : uNum ⟨14, by omega⟩ ⟨28, by omega⟩ = vecAt 14 28 uVec203 := rfl
  rw [h1]; exact hPPT_even_14_28_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_14_28_raw : checkPolyL3LinB 33 ⟨14, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨14, by omega⟩ ⟨28, by omega⟩ - vecAt 14 28 uVec203 J) = true := by decide
lemma hPPT_odd_14_28 : checkPolyL3LinB 33 ⟨14, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨14, by omega⟩ ⟨28, by omega⟩ - uNum ⟨14, by omega⟩ ⟨28, by omega⟩ J) = true := by
  have h1 : uNum ⟨14, by omega⟩ ⟨28, by omega⟩ = vecAt 14 28 uVec203 := rfl
  rw [h1]; exact hPPT_odd_14_28_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_15_33_raw : checkPolyL3LinB 33 ⟨15, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨15, by omega⟩ ⟨33, by omega⟩ + vecAt 15 33 uVec215 J) = true := by decide
lemma hPPT_even_15_33 : checkPolyL3LinB 33 ⟨15, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨15, by omega⟩ ⟨33, by omega⟩ + uNum ⟨15, by omega⟩ ⟨33, by omega⟩ J) = true := by
  have h1 : uNum ⟨15, by omega⟩ ⟨33, by omega⟩ = vecAt 15 33 uVec215 := rfl
  rw [h1]; exact hPPT_even_15_33_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_15_33_raw : checkPolyL3LinB 33 ⟨15, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨15, by omega⟩ ⟨33, by omega⟩ - vecAt 15 33 uVec215 J) = true := by decide
lemma hPPT_odd_15_33 : checkPolyL3LinB 33 ⟨15, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨15, by omega⟩ ⟨33, by omega⟩ - uNum ⟨15, by omega⟩ ⟨33, by omega⟩ J) = true := by
  have h1 : uNum ⟨15, by omega⟩ ⟨33, by omega⟩ = vecAt 15 33 uVec215 := rfl
  rw [h1]; exact hPPT_odd_15_33_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_17_21_raw : checkPolyL3LinB 33 ⟨17, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨17, by omega⟩ ⟨21, by omega⟩ + vecAt 17 21 uVec227 J) = true := by decide
lemma hPPT_even_17_21 : checkPolyL3LinB 33 ⟨17, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨17, by omega⟩ ⟨21, by omega⟩ + uNum ⟨17, by omega⟩ ⟨21, by omega⟩ J) = true := by
  have h1 : uNum ⟨17, by omega⟩ ⟨21, by omega⟩ = vecAt 17 21 uVec227 := rfl
  rw [h1]; exact hPPT_even_17_21_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_17_21_raw : checkPolyL3LinB 33 ⟨17, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨17, by omega⟩ ⟨21, by omega⟩ - vecAt 17 21 uVec227 J) = true := by decide
lemma hPPT_odd_17_21 : checkPolyL3LinB 33 ⟨17, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨17, by omega⟩ ⟨21, by omega⟩ - uNum ⟨17, by omega⟩ ⟨21, by omega⟩ J) = true := by
  have h1 : uNum ⟨17, by omega⟩ ⟨21, by omega⟩ = vecAt 17 21 uVec227 := rfl
  rw [h1]; exact hPPT_odd_17_21_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_18_28_raw : checkPolyL3LinB 33 ⟨18, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨18, by omega⟩ ⟨28, by omega⟩ + vecAt 18 28 uVec239 J) = true := by decide
lemma hPPT_even_18_28 : checkPolyL3LinB 33 ⟨18, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨18, by omega⟩ ⟨28, by omega⟩ + uNum ⟨18, by omega⟩ ⟨28, by omega⟩ J) = true := by
  have h1 : uNum ⟨18, by omega⟩ ⟨28, by omega⟩ = vecAt 18 28 uVec239 := rfl
  rw [h1]; exact hPPT_even_18_28_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_18_28_raw : checkPolyL3LinB 33 ⟨18, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨18, by omega⟩ ⟨28, by omega⟩ - vecAt 18 28 uVec239 J) = true := by decide
lemma hPPT_odd_18_28 : checkPolyL3LinB 33 ⟨18, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨18, by omega⟩ ⟨28, by omega⟩ - uNum ⟨18, by omega⟩ ⟨28, by omega⟩ J) = true := by
  have h1 : uNum ⟨18, by omega⟩ ⟨28, by omega⟩ = vecAt 18 28 uVec239 := rfl
  rw [h1]; exact hPPT_odd_18_28_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_20_22_raw : checkPolyL3LinB 33 ⟨20, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨20, by omega⟩ ⟨22, by omega⟩ + vecAt 20 22 uVec251 J) = true := by decide
lemma hPPT_even_20_22 : checkPolyL3LinB 33 ⟨20, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨20, by omega⟩ ⟨22, by omega⟩ + uNum ⟨20, by omega⟩ ⟨22, by omega⟩ J) = true := by
  have h1 : uNum ⟨20, by omega⟩ ⟨22, by omega⟩ = vecAt 20 22 uVec251 := rfl
  rw [h1]; exact hPPT_even_20_22_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_20_22_raw : checkPolyL3LinB 33 ⟨20, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨20, by omega⟩ ⟨22, by omega⟩ - vecAt 20 22 uVec251 J) = true := by decide
lemma hPPT_odd_20_22 : checkPolyL3LinB 33 ⟨20, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨20, by omega⟩ ⟨22, by omega⟩ - uNum ⟨20, by omega⟩ ⟨22, by omega⟩ J) = true := by
  have h1 : uNum ⟨20, by omega⟩ ⟨22, by omega⟩ = vecAt 20 22 uVec251 := rfl
  rw [h1]; exact hPPT_odd_20_22_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_21_33_raw : checkPolyL3LinB 33 ⟨21, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨21, by omega⟩ ⟨33, by omega⟩ + vecAt 21 33 uVec263 J) = true := by decide
lemma hPPT_even_21_33 : checkPolyL3LinB 33 ⟨21, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨21, by omega⟩ ⟨33, by omega⟩ + uNum ⟨21, by omega⟩ ⟨33, by omega⟩ J) = true := by
  have h1 : uNum ⟨21, by omega⟩ ⟨33, by omega⟩ = vecAt 21 33 uVec263 := rfl
  rw [h1]; exact hPPT_even_21_33_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_21_33_raw : checkPolyL3LinB 33 ⟨21, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨21, by omega⟩ ⟨33, by omega⟩ - vecAt 21 33 uVec263 J) = true := by decide
lemma hPPT_odd_21_33 : checkPolyL3LinB 33 ⟨21, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨21, by omega⟩ ⟨33, by omega⟩ - uNum ⟨21, by omega⟩ ⟨33, by omega⟩ J) = true := by
  have h1 : uNum ⟨21, by omega⟩ ⟨33, by omega⟩ = vecAt 21 33 uVec263 := rfl
  rw [h1]; exact hPPT_odd_21_33_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_23_33_raw : checkPolyL3LinB 33 ⟨23, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨23, by omega⟩ ⟨33, by omega⟩ + vecAt 23 33 uVec275 J) = true := by decide
lemma hPPT_even_23_33 : checkPolyL3LinB 33 ⟨23, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨23, by omega⟩ ⟨33, by omega⟩ + uNum ⟨23, by omega⟩ ⟨33, by omega⟩ J) = true := by
  have h1 : uNum ⟨23, by omega⟩ ⟨33, by omega⟩ = vecAt 23 33 uVec275 := rfl
  rw [h1]; exact hPPT_even_23_33_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_23_33_raw : checkPolyL3LinB 33 ⟨23, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨23, by omega⟩ ⟨33, by omega⟩ - vecAt 23 33 uVec275 J) = true := by decide
lemma hPPT_odd_23_33 : checkPolyL3LinB 33 ⟨23, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨23, by omega⟩ ⟨33, by omega⟩ - uNum ⟨23, by omega⟩ ⟨33, by omega⟩ J) = true := by
  have h1 : uNum ⟨23, by omega⟩ ⟨33, by omega⟩ = vecAt 23 33 uVec275 := rfl
  rw [h1]; exact hPPT_odd_23_33_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_26_28_raw : checkPolyL3LinB 33 ⟨26, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨26, by omega⟩ ⟨28, by omega⟩ + vecAt 26 28 uVec287 J) = true := by decide
lemma hPPT_even_26_28 : checkPolyL3LinB 33 ⟨26, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨26, by omega⟩ ⟨28, by omega⟩ + uNum ⟨26, by omega⟩ ⟨28, by omega⟩ J) = true := by
  have h1 : uNum ⟨26, by omega⟩ ⟨28, by omega⟩ = vecAt 26 28 uVec287 := rfl
  rw [h1]; exact hPPT_even_26_28_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_26_28_raw : checkPolyL3LinB 33 ⟨26, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨26, by omega⟩ ⟨28, by omega⟩ - vecAt 26 28 uVec287 J) = true := by decide
lemma hPPT_odd_26_28 : checkPolyL3LinB 33 ⟨26, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨26, by omega⟩ ⟨28, by omega⟩ - uNum ⟨26, by omega⟩ ⟨28, by omega⟩ J) = true := by
  have h1 : uNum ⟨26, by omega⟩ ⟨28, by omega⟩ = vecAt 26 28 uVec287 := rfl
  rw [h1]; exact hPPT_odd_26_28_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_29_33_raw : checkPolyL3LinB 33 ⟨29, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨29, by omega⟩ ⟨33, by omega⟩ + vecAt 29 33 uVec299 J) = true := by decide
lemma hPPT_even_29_33 : checkPolyL3LinB 33 ⟨29, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨29, by omega⟩ ⟨33, by omega⟩ + uNum ⟨29, by omega⟩ ⟨33, by omega⟩ J) = true := by
  have h1 : uNum ⟨29, by omega⟩ ⟨33, by omega⟩ = vecAt 29 33 uVec299 := rfl
  rw [h1]; exact hPPT_even_29_33_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_29_33_raw : checkPolyL3LinB 33 ⟨29, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨29, by omega⟩ ⟨33, by omega⟩ - vecAt 29 33 uVec299 J) = true := by decide
lemma hPPT_odd_29_33 : checkPolyL3LinB 33 ⟨29, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨29, by omega⟩ ⟨33, by omega⟩ - uNum ⟨29, by omega⟩ ⟨33, by omega⟩ J) = true := by
  have h1 : uNum ⟨29, by omega⟩ ⟨33, by omega⟩ = vecAt 29 33 uVec299 := rfl
  rw [h1]; exact hPPT_odd_29_33_raw

end PIQEC.Lower.N33
