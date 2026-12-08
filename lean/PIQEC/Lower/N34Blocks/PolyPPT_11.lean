import PIQEC.Lower.N34Blocks.DataWUQ

namespace PIQEC.Lower.N34
open PIQEC.Lower PIQEC.Lower.ThreeCopy

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_0_22_raw : checkPolyL3LinB 34 ⟨0, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨22, by omega⟩] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨22, by omega⟩ + vecAt 0 22 uVec11 J) = true := by decide
lemma hPPT_even_0_22 : checkPolyL3LinB 34 ⟨0, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨22, by omega⟩] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨22, by omega⟩ + uNum ⟨0, by omega⟩ ⟨22, by omega⟩ J) = true := by
  have h1 : uNum ⟨0, by omega⟩ ⟨22, by omega⟩ = vecAt 0 22 uVec11 := rfl
  rw [h1]; exact hPPT_even_0_22_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_0_22_raw : checkPolyL3LinB 34 ⟨0, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨22, by omega⟩ - vecAt 0 22 uVec11 J) = true := by decide
lemma hPPT_odd_0_22 : checkPolyL3LinB 34 ⟨0, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨22, by omega⟩ - uNum ⟨0, by omega⟩ ⟨22, by omega⟩ J) = true := by
  have h1 : uNum ⟨0, by omega⟩ ⟨22, by omega⟩ = vecAt 0 22 uVec11 := rfl
  rw [h1]; exact hPPT_odd_0_22_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_1_11_raw : checkPolyL3LinB 34 ⟨1, by omega⟩ ⟨11, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨11, by omega⟩ + vecAt 1 11 uVec23 J) = true := by decide
lemma hPPT_even_1_11 : checkPolyL3LinB 34 ⟨1, by omega⟩ ⟨11, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨11, by omega⟩ + uNum ⟨1, by omega⟩ ⟨11, by omega⟩ J) = true := by
  have h1 : uNum ⟨1, by omega⟩ ⟨11, by omega⟩ = vecAt 1 11 uVec23 := rfl
  rw [h1]; exact hPPT_even_1_11_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_1_11_raw : checkPolyL3LinB 34 ⟨1, by omega⟩ ⟨11, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨11, by omega⟩ - vecAt 1 11 uVec23 J) = true := by decide
lemma hPPT_odd_1_11 : checkPolyL3LinB 34 ⟨1, by omega⟩ ⟨11, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨11, by omega⟩ - uNum ⟨1, by omega⟩ ⟨11, by omega⟩ J) = true := by
  have h1 : uNum ⟨1, by omega⟩ ⟨11, by omega⟩ = vecAt 1 11 uVec23 := rfl
  rw [h1]; exact hPPT_odd_1_11_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_2_2_raw : checkPolyL3LinB 34 ⟨2, by omega⟩ ⟨2, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨2, by omega⟩ + vecAt 2 2 uVec35 J) = true := by decide
lemma hPPT_even_2_2 : checkPolyL3LinB 34 ⟨2, by omega⟩ ⟨2, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨2, by omega⟩ + uNum ⟨2, by omega⟩ ⟨2, by omega⟩ J) = true := by
  have h1 : uNum ⟨2, by omega⟩ ⟨2, by omega⟩ = vecAt 2 2 uVec35 := rfl
  rw [h1]; exact hPPT_even_2_2_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_2_2_raw : checkPolyL3LinB 34 ⟨2, by omega⟩ ⟨2, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨2, by omega⟩ - vecAt 2 2 uVec35 J) = true := by decide
lemma hPPT_odd_2_2 : checkPolyL3LinB 34 ⟨2, by omega⟩ ⟨2, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨2, by omega⟩ - uNum ⟨2, by omega⟩ ⟨2, by omega⟩ J) = true := by
  have h1 : uNum ⟨2, by omega⟩ ⟨2, by omega⟩ = vecAt 2 2 uVec35 := rfl
  rw [h1]; exact hPPT_odd_2_2_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_2_26_raw : checkPolyL3LinB 34 ⟨2, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨26, by omega⟩ + vecAt 2 26 uVec47 J) = true := by decide
lemma hPPT_even_2_26 : checkPolyL3LinB 34 ⟨2, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨26, by omega⟩ + uNum ⟨2, by omega⟩ ⟨26, by omega⟩ J) = true := by
  have h1 : uNum ⟨2, by omega⟩ ⟨26, by omega⟩ = vecAt 2 26 uVec47 := rfl
  rw [h1]; exact hPPT_even_2_26_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_2_26_raw : checkPolyL3LinB 34 ⟨2, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨25, by omega⟩, ⟨27, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨26, by omega⟩ - vecAt 2 26 uVec47 J) = true := by decide
lemma hPPT_odd_2_26 : checkPolyL3LinB 34 ⟨2, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨25, by omega⟩, ⟨27, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨26, by omega⟩ - uNum ⟨2, by omega⟩ ⟨26, by omega⟩ J) = true := by
  have h1 : uNum ⟨2, by omega⟩ ⟨26, by omega⟩ = vecAt 2 26 uVec47 := rfl
  rw [h1]; exact hPPT_odd_2_26_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_3_17_raw : checkPolyL3LinB 34 ⟨3, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨17, by omega⟩ + vecAt 3 17 uVec59 J) = true := by decide
lemma hPPT_even_3_17 : checkPolyL3LinB 34 ⟨3, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨17, by omega⟩ + uNum ⟨3, by omega⟩ ⟨17, by omega⟩ J) = true := by
  have h1 : uNum ⟨3, by omega⟩ ⟨17, by omega⟩ = vecAt 3 17 uVec59 := rfl
  rw [h1]; exact hPPT_even_3_17_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_3_17_raw : checkPolyL3LinB 34 ⟨3, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨17, by omega⟩ - vecAt 3 17 uVec59 J) = true := by decide
lemma hPPT_odd_3_17 : checkPolyL3LinB 34 ⟨3, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨17, by omega⟩ - uNum ⟨3, by omega⟩ ⟨17, by omega⟩ J) = true := by
  have h1 : uNum ⟨3, by omega⟩ ⟨17, by omega⟩ = vecAt 3 17 uVec59 := rfl
  rw [h1]; exact hPPT_odd_3_17_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_4_10_raw : checkPolyL3LinB 34 ⟨4, by omega⟩ ⟨10, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨10, by omega⟩ + vecAt 4 10 uVec71 J) = true := by decide
lemma hPPT_even_4_10 : checkPolyL3LinB 34 ⟨4, by omega⟩ ⟨10, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨10, by omega⟩ + uNum ⟨4, by omega⟩ ⟨10, by omega⟩ J) = true := by
  have h1 : uNum ⟨4, by omega⟩ ⟨10, by omega⟩ = vecAt 4 10 uVec71 := rfl
  rw [h1]; exact hPPT_even_4_10_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_4_10_raw : checkPolyL3LinB 34 ⟨4, by omega⟩ ⟨10, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨10, by omega⟩ - vecAt 4 10 uVec71 J) = true := by decide
lemma hPPT_odd_4_10 : checkPolyL3LinB 34 ⟨4, by omega⟩ ⟨10, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨10, by omega⟩ - uNum ⟨4, by omega⟩ ⟨10, by omega⟩ J) = true := by
  have h1 : uNum ⟨4, by omega⟩ ⟨10, by omega⟩ = vecAt 4 10 uVec71 := rfl
  rw [h1]; exact hPPT_odd_4_10_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_4_34_raw : checkPolyL3LinB 34 ⟨4, by omega⟩ ⟨34, by omega⟩ fL3Z gL3Z [⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨34, by omega⟩ + vecAt 4 34 uVec83 J) = true := by decide
lemma hPPT_even_4_34 : checkPolyL3LinB 34 ⟨4, by omega⟩ ⟨34, by omega⟩ fL3Z gL3Z [⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨34, by omega⟩ + uNum ⟨4, by omega⟩ ⟨34, by omega⟩ J) = true := by
  have h1 : uNum ⟨4, by omega⟩ ⟨34, by omega⟩ = vecAt 4 34 uVec83 := rfl
  rw [h1]; exact hPPT_even_4_34_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_4_34_raw : checkPolyL3LinB 34 ⟨4, by omega⟩ ⟨34, by omega⟩ fL3Z gL3Z [⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨34, by omega⟩ - vecAt 4 34 uVec83 J) = true := by decide
lemma hPPT_odd_4_34 : checkPolyL3LinB 34 ⟨4, by omega⟩ ⟨34, by omega⟩ fL3Z gL3Z [⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨34, by omega⟩ - uNum ⟨4, by omega⟩ ⟨34, by omega⟩ J) = true := by
  have h1 : uNum ⟨4, by omega⟩ ⟨34, by omega⟩ = vecAt 4 34 uVec83 := rfl
  rw [h1]; exact hPPT_odd_4_34_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_5_27_raw : checkPolyL3LinB 34 ⟨5, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨27, by omega⟩ + vecAt 5 27 uVec95 J) = true := by decide
lemma hPPT_even_5_27 : checkPolyL3LinB 34 ⟨5, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨27, by omega⟩ + uNum ⟨5, by omega⟩ ⟨27, by omega⟩ J) = true := by
  have h1 : uNum ⟨5, by omega⟩ ⟨27, by omega⟩ = vecAt 5 27 uVec95 := rfl
  rw [h1]; exact hPPT_even_5_27_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_5_27_raw : checkPolyL3LinB 34 ⟨5, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨27, by omega⟩ - vecAt 5 27 uVec95 J) = true := by decide
lemma hPPT_odd_5_27 : checkPolyL3LinB 34 ⟨5, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨27, by omega⟩ - uNum ⟨5, by omega⟩ ⟨27, by omega⟩ J) = true := by
  have h1 : uNum ⟨5, by omega⟩ ⟨27, by omega⟩ = vecAt 5 27 uVec95 := rfl
  rw [h1]; exact hPPT_odd_5_27_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_6_22_raw : checkPolyL3LinB 34 ⟨6, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨22, by omega⟩ + vecAt 6 22 uVec107 J) = true := by decide
lemma hPPT_even_6_22 : checkPolyL3LinB 34 ⟨6, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨22, by omega⟩ + uNum ⟨6, by omega⟩ ⟨22, by omega⟩ J) = true := by
  have h1 : uNum ⟨6, by omega⟩ ⟨22, by omega⟩ = vecAt 6 22 uVec107 := rfl
  rw [h1]; exact hPPT_even_6_22_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_6_22_raw : checkPolyL3LinB 34 ⟨6, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨22, by omega⟩ - vecAt 6 22 uVec107 J) = true := by decide
lemma hPPT_odd_6_22 : checkPolyL3LinB 34 ⟨6, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨22, by omega⟩ - uNum ⟨6, by omega⟩ ⟨22, by omega⟩ J) = true := by
  have h1 : uNum ⟨6, by omega⟩ ⟨22, by omega⟩ = vecAt 6 22 uVec107 := rfl
  rw [h1]; exact hPPT_odd_6_22_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_7_17_raw : checkPolyL3LinB 34 ⟨7, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨17, by omega⟩ + vecAt 7 17 uVec119 J) = true := by decide
lemma hPPT_even_7_17 : checkPolyL3LinB 34 ⟨7, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨17, by omega⟩ + uNum ⟨7, by omega⟩ ⟨17, by omega⟩ J) = true := by
  have h1 : uNum ⟨7, by omega⟩ ⟨17, by omega⟩ = vecAt 7 17 uVec119 := rfl
  rw [h1]; exact hPPT_even_7_17_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_7_17_raw : checkPolyL3LinB 34 ⟨7, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨17, by omega⟩ - vecAt 7 17 uVec119 J) = true := by decide
lemma hPPT_odd_7_17 : checkPolyL3LinB 34 ⟨7, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨17, by omega⟩ - uNum ⟨7, by omega⟩ ⟨17, by omega⟩ J) = true := by
  have h1 : uNum ⟨7, by omega⟩ ⟨17, by omega⟩ = vecAt 7 17 uVec119 := rfl
  rw [h1]; exact hPPT_odd_7_17_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_8_14_raw : checkPolyL3LinB 34 ⟨8, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨14, by omega⟩ + vecAt 8 14 uVec131 J) = true := by decide
lemma hPPT_even_8_14 : checkPolyL3LinB 34 ⟨8, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨14, by omega⟩ + uNum ⟨8, by omega⟩ ⟨14, by omega⟩ J) = true := by
  have h1 : uNum ⟨8, by omega⟩ ⟨14, by omega⟩ = vecAt 8 14 uVec131 := rfl
  rw [h1]; exact hPPT_even_8_14_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_8_14_raw : checkPolyL3LinB 34 ⟨8, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨14, by omega⟩ - vecAt 8 14 uVec131 J) = true := by decide
lemma hPPT_odd_8_14 : checkPolyL3LinB 34 ⟨8, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨14, by omega⟩ - uNum ⟨8, by omega⟩ ⟨14, by omega⟩ J) = true := by
  have h1 : uNum ⟨8, by omega⟩ ⟨14, by omega⟩ = vecAt 8 14 uVec131 := rfl
  rw [h1]; exact hPPT_odd_8_14_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_9_11_raw : checkPolyL3LinB 34 ⟨9, by omega⟩ ⟨11, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨11, by omega⟩ + vecAt 9 11 uVec143 J) = true := by decide
lemma hPPT_even_9_11 : checkPolyL3LinB 34 ⟨9, by omega⟩ ⟨11, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨11, by omega⟩ + uNum ⟨9, by omega⟩ ⟨11, by omega⟩ J) = true := by
  have h1 : uNum ⟨9, by omega⟩ ⟨11, by omega⟩ = vecAt 9 11 uVec143 := rfl
  rw [h1]; exact hPPT_even_9_11_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_9_11_raw : checkPolyL3LinB 34 ⟨9, by omega⟩ ⟨11, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨11, by omega⟩ - vecAt 9 11 uVec143 J) = true := by decide
lemma hPPT_odd_9_11 : checkPolyL3LinB 34 ⟨9, by omega⟩ ⟨11, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨11, by omega⟩ - uNum ⟨9, by omega⟩ ⟨11, by omega⟩ J) = true := by
  have h1 : uNum ⟨9, by omega⟩ ⟨11, by omega⟩ = vecAt 9 11 uVec143 := rfl
  rw [h1]; exact hPPT_odd_9_11_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_10_10_raw : checkPolyL3LinB 34 ⟨10, by omega⟩ ⟨10, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨10, by omega⟩ + vecAt 10 10 uVec155 J) = true := by decide
lemma hPPT_even_10_10 : checkPolyL3LinB 34 ⟨10, by omega⟩ ⟨10, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨10, by omega⟩ + uNum ⟨10, by omega⟩ ⟨10, by omega⟩ J) = true := by
  have h1 : uNum ⟨10, by omega⟩ ⟨10, by omega⟩ = vecAt 10 10 uVec155 := rfl
  rw [h1]; exact hPPT_even_10_10_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_10_10_raw : checkPolyL3LinB 34 ⟨10, by omega⟩ ⟨10, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨10, by omega⟩ - vecAt 10 10 uVec155 J) = true := by decide
lemma hPPT_odd_10_10 : checkPolyL3LinB 34 ⟨10, by omega⟩ ⟨10, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨10, by omega⟩ - uNum ⟨10, by omega⟩ ⟨10, by omega⟩ J) = true := by
  have h1 : uNum ⟨10, by omega⟩ ⟨10, by omega⟩ = vecAt 10 10 uVec155 := rfl
  rw [h1]; exact hPPT_odd_10_10_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_10_34_raw : checkPolyL3LinB 34 ⟨10, by omega⟩ ⟨34, by omega⟩ fL3Z gL3Z [⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨34, by omega⟩ + vecAt 10 34 uVec167 J) = true := by decide
lemma hPPT_even_10_34 : checkPolyL3LinB 34 ⟨10, by omega⟩ ⟨34, by omega⟩ fL3Z gL3Z [⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨34, by omega⟩ + uNum ⟨10, by omega⟩ ⟨34, by omega⟩ J) = true := by
  have h1 : uNum ⟨10, by omega⟩ ⟨34, by omega⟩ = vecAt 10 34 uVec167 := rfl
  rw [h1]; exact hPPT_even_10_34_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_10_34_raw : checkPolyL3LinB 34 ⟨10, by omega⟩ ⟨34, by omega⟩ fL3Z gL3Z [⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨34, by omega⟩ - vecAt 10 34 uVec167 J) = true := by decide
lemma hPPT_odd_10_34 : checkPolyL3LinB 34 ⟨10, by omega⟩ ⟨34, by omega⟩ fL3Z gL3Z [⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨34, by omega⟩ - uNum ⟨10, by omega⟩ ⟨34, by omega⟩ J) = true := by
  have h1 : uNum ⟨10, by omega⟩ ⟨34, by omega⟩ = vecAt 10 34 uVec167 := rfl
  rw [h1]; exact hPPT_odd_10_34_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_11_33_raw : checkPolyL3LinB 34 ⟨11, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨33, by omega⟩ + vecAt 11 33 uVec179 J) = true := by decide
lemma hPPT_even_11_33 : checkPolyL3LinB 34 ⟨11, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨33, by omega⟩ + uNum ⟨11, by omega⟩ ⟨33, by omega⟩ J) = true := by
  have h1 : uNum ⟨11, by omega⟩ ⟨33, by omega⟩ = vecAt 11 33 uVec179 := rfl
  rw [h1]; exact hPPT_even_11_33_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_11_33_raw : checkPolyL3LinB 34 ⟨11, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨33, by omega⟩ - vecAt 11 33 uVec179 J) = true := by decide
lemma hPPT_odd_11_33 : checkPolyL3LinB 34 ⟨11, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨33, by omega⟩ - uNum ⟨11, by omega⟩ ⟨33, by omega⟩ J) = true := by
  have h1 : uNum ⟨11, by omega⟩ ⟨33, by omega⟩ = vecAt 11 33 uVec179 := rfl
  rw [h1]; exact hPPT_odd_11_33_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_12_34_raw : checkPolyL3LinB 34 ⟨12, by omega⟩ ⟨34, by omega⟩ fL3Z gL3Z [⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨34, by omega⟩ + vecAt 12 34 uVec191 J) = true := by decide
lemma hPPT_even_12_34 : checkPolyL3LinB 34 ⟨12, by omega⟩ ⟨34, by omega⟩ fL3Z gL3Z [⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨34, by omega⟩ + uNum ⟨12, by omega⟩ ⟨34, by omega⟩ J) = true := by
  have h1 : uNum ⟨12, by omega⟩ ⟨34, by omega⟩ = vecAt 12 34 uVec191 := rfl
  rw [h1]; exact hPPT_even_12_34_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_12_34_raw : checkPolyL3LinB 34 ⟨12, by omega⟩ ⟨34, by omega⟩ fL3Z gL3Z [⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨34, by omega⟩ - vecAt 12 34 uVec191 J) = true := by decide
lemma hPPT_odd_12_34 : checkPolyL3LinB 34 ⟨12, by omega⟩ ⟨34, by omega⟩ fL3Z gL3Z [⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨34, by omega⟩ - uNum ⟨12, by omega⟩ ⟨34, by omega⟩ J) = true := by
  have h1 : uNum ⟨12, by omega⟩ ⟨34, by omega⟩ = vecAt 12 34 uVec191 := rfl
  rw [h1]; exact hPPT_odd_12_34_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_14_14_raw : checkPolyL3LinB 34 ⟨14, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩] (fun J => kQU * qNum J ⟨14, by omega⟩ ⟨14, by omega⟩ + vecAt 14 14 uVec203 J) = true := by decide
lemma hPPT_even_14_14 : checkPolyL3LinB 34 ⟨14, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩] (fun J => kQU * qNum J ⟨14, by omega⟩ ⟨14, by omega⟩ + uNum ⟨14, by omega⟩ ⟨14, by omega⟩ J) = true := by
  have h1 : uNum ⟨14, by omega⟩ ⟨14, by omega⟩ = vecAt 14 14 uVec203 := rfl
  rw [h1]; exact hPPT_even_14_14_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_14_14_raw : checkPolyL3LinB 34 ⟨14, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩] (fun J => kQU * qNum J ⟨14, by omega⟩ ⟨14, by omega⟩ - vecAt 14 14 uVec203 J) = true := by decide
lemma hPPT_odd_14_14 : checkPolyL3LinB 34 ⟨14, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩] (fun J => kQU * qNum J ⟨14, by omega⟩ ⟨14, by omega⟩ - uNum ⟨14, by omega⟩ ⟨14, by omega⟩ J) = true := by
  have h1 : uNum ⟨14, by omega⟩ ⟨14, by omega⟩ = vecAt 14 14 uVec203 := rfl
  rw [h1]; exact hPPT_odd_14_14_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_15_17_raw : checkPolyL3LinB 34 ⟨15, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨15, by omega⟩ ⟨17, by omega⟩ + vecAt 15 17 uVec215 J) = true := by decide
lemma hPPT_even_15_17 : checkPolyL3LinB 34 ⟨15, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨15, by omega⟩ ⟨17, by omega⟩ + uNum ⟨15, by omega⟩ ⟨17, by omega⟩ J) = true := by
  have h1 : uNum ⟨15, by omega⟩ ⟨17, by omega⟩ = vecAt 15 17 uVec215 := rfl
  rw [h1]; exact hPPT_even_15_17_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_15_17_raw : checkPolyL3LinB 34 ⟨15, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩] (fun J => kQU * qNum J ⟨15, by omega⟩ ⟨17, by omega⟩ - vecAt 15 17 uVec215 J) = true := by decide
lemma hPPT_odd_15_17 : checkPolyL3LinB 34 ⟨15, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩] (fun J => kQU * qNum J ⟨15, by omega⟩ ⟨17, by omega⟩ - uNum ⟨15, by omega⟩ ⟨17, by omega⟩ J) = true := by
  have h1 : uNum ⟨15, by omega⟩ ⟨17, by omega⟩ = vecAt 15 17 uVec215 := rfl
  rw [h1]; exact hPPT_odd_15_17_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_16_22_raw : checkPolyL3LinB 34 ⟨16, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨16, by omega⟩ ⟨22, by omega⟩ + vecAt 16 22 uVec227 J) = true := by decide
lemma hPPT_even_16_22 : checkPolyL3LinB 34 ⟨16, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨16, by omega⟩ ⟨22, by omega⟩ + uNum ⟨16, by omega⟩ ⟨22, by omega⟩ J) = true := by
  have h1 : uNum ⟨16, by omega⟩ ⟨22, by omega⟩ = vecAt 16 22 uVec227 := rfl
  rw [h1]; exact hPPT_even_16_22_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_16_22_raw : checkPolyL3LinB 34 ⟨16, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨16, by omega⟩ ⟨22, by omega⟩ - vecAt 16 22 uVec227 J) = true := by decide
lemma hPPT_odd_16_22 : checkPolyL3LinB 34 ⟨16, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨16, by omega⟩ ⟨22, by omega⟩ - uNum ⟨16, by omega⟩ ⟨22, by omega⟩ J) = true := by
  have h1 : uNum ⟨16, by omega⟩ ⟨22, by omega⟩ = vecAt 16 22 uVec227 := rfl
  rw [h1]; exact hPPT_odd_16_22_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_17_27_raw : checkPolyL3LinB 34 ⟨17, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨17, by omega⟩ ⟨27, by omega⟩ + vecAt 17 27 uVec239 J) = true := by decide
lemma hPPT_even_17_27 : checkPolyL3LinB 34 ⟨17, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨17, by omega⟩ ⟨27, by omega⟩ + uNum ⟨17, by omega⟩ ⟨27, by omega⟩ J) = true := by
  have h1 : uNum ⟨17, by omega⟩ ⟨27, by omega⟩ = vecAt 17 27 uVec239 := rfl
  rw [h1]; exact hPPT_even_17_27_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_17_27_raw : checkPolyL3LinB 34 ⟨17, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨17, by omega⟩ ⟨27, by omega⟩ - vecAt 17 27 uVec239 J) = true := by decide
lemma hPPT_odd_17_27 : checkPolyL3LinB 34 ⟨17, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨17, by omega⟩ ⟨27, by omega⟩ - uNum ⟨17, by omega⟩ ⟨27, by omega⟩ J) = true := by
  have h1 : uNum ⟨17, by omega⟩ ⟨27, by omega⟩ = vecAt 17 27 uVec239 := rfl
  rw [h1]; exact hPPT_odd_17_27_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_18_34_raw : checkPolyL3LinB 34 ⟨18, by omega⟩ ⟨34, by omega⟩ fL3Z gL3Z [⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨18, by omega⟩ ⟨34, by omega⟩ + vecAt 18 34 uVec251 J) = true := by decide
lemma hPPT_even_18_34 : checkPolyL3LinB 34 ⟨18, by omega⟩ ⟨34, by omega⟩ fL3Z gL3Z [⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨18, by omega⟩ ⟨34, by omega⟩ + uNum ⟨18, by omega⟩ ⟨34, by omega⟩ J) = true := by
  have h1 : uNum ⟨18, by omega⟩ ⟨34, by omega⟩ = vecAt 18 34 uVec251 := rfl
  rw [h1]; exact hPPT_even_18_34_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_18_34_raw : checkPolyL3LinB 34 ⟨18, by omega⟩ ⟨34, by omega⟩ fL3Z gL3Z [⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨18, by omega⟩ ⟨34, by omega⟩ - vecAt 18 34 uVec251 J) = true := by decide
lemma hPPT_odd_18_34 : checkPolyL3LinB 34 ⟨18, by omega⟩ ⟨34, by omega⟩ fL3Z gL3Z [⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨18, by omega⟩ ⟨34, by omega⟩ - uNum ⟨18, by omega⟩ ⟨34, by omega⟩ J) = true := by
  have h1 : uNum ⟨18, by omega⟩ ⟨34, by omega⟩ = vecAt 18 34 uVec251 := rfl
  rw [h1]; exact hPPT_odd_18_34_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_20_26_raw : checkPolyL3LinB 34 ⟨20, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨20, by omega⟩ ⟨26, by omega⟩ + vecAt 20 26 uVec263 J) = true := by decide
lemma hPPT_even_20_26 : checkPolyL3LinB 34 ⟨20, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨20, by omega⟩ ⟨26, by omega⟩ + uNum ⟨20, by omega⟩ ⟨26, by omega⟩ J) = true := by
  have h1 : uNum ⟨20, by omega⟩ ⟨26, by omega⟩ = vecAt 20 26 uVec263 := rfl
  rw [h1]; exact hPPT_even_20_26_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_20_26_raw : checkPolyL3LinB 34 ⟨20, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨20, by omega⟩ ⟨26, by omega⟩ - vecAt 20 26 uVec263 J) = true := by decide
lemma hPPT_odd_20_26 : checkPolyL3LinB 34 ⟨20, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨20, by omega⟩ ⟨26, by omega⟩ - uNum ⟨20, by omega⟩ ⟨26, by omega⟩ J) = true := by
  have h1 : uNum ⟨20, by omega⟩ ⟨26, by omega⟩ = vecAt 20 26 uVec263 := rfl
  rw [h1]; exact hPPT_odd_20_26_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_22_22_raw : checkPolyL3LinB 34 ⟨22, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨22, by omega⟩ ⟨22, by omega⟩ + vecAt 22 22 uVec275 J) = true := by decide
lemma hPPT_even_22_22 : checkPolyL3LinB 34 ⟨22, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨22, by omega⟩ ⟨22, by omega⟩ + uNum ⟨22, by omega⟩ ⟨22, by omega⟩ J) = true := by
  have h1 : uNum ⟨22, by omega⟩ ⟨22, by omega⟩ = vecAt 22 22 uVec275 := rfl
  rw [h1]; exact hPPT_even_22_22_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_22_22_raw : checkPolyL3LinB 34 ⟨22, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨22, by omega⟩ ⟨22, by omega⟩ - vecAt 22 22 uVec275 J) = true := by decide
lemma hPPT_odd_22_22 : checkPolyL3LinB 34 ⟨22, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨22, by omega⟩ ⟨22, by omega⟩ - uNum ⟨22, by omega⟩ ⟨22, by omega⟩ J) = true := by
  have h1 : uNum ⟨22, by omega⟩ ⟨22, by omega⟩ = vecAt 22 22 uVec275 := rfl
  rw [h1]; exact hPPT_odd_22_22_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_23_33_raw : checkPolyL3LinB 34 ⟨23, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨23, by omega⟩ ⟨33, by omega⟩ + vecAt 23 33 uVec287 J) = true := by decide
lemma hPPT_even_23_33 : checkPolyL3LinB 34 ⟨23, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨23, by omega⟩ ⟨33, by omega⟩ + uNum ⟨23, by omega⟩ ⟨33, by omega⟩ J) = true := by
  have h1 : uNum ⟨23, by omega⟩ ⟨33, by omega⟩ = vecAt 23 33 uVec287 := rfl
  rw [h1]; exact hPPT_even_23_33_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_23_33_raw : checkPolyL3LinB 34 ⟨23, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨23, by omega⟩ ⟨33, by omega⟩ - vecAt 23 33 uVec287 J) = true := by decide
lemma hPPT_odd_23_33 : checkPolyL3LinB 34 ⟨23, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨23, by omega⟩ ⟨33, by omega⟩ - uNum ⟨23, by omega⟩ ⟨33, by omega⟩ J) = true := by
  have h1 : uNum ⟨23, by omega⟩ ⟨33, by omega⟩ = vecAt 23 33 uVec287 := rfl
  rw [h1]; exact hPPT_odd_23_33_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_26_26_raw : checkPolyL3LinB 34 ⟨26, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨26, by omega⟩ ⟨26, by omega⟩ + vecAt 26 26 uVec299 J) = true := by decide
lemma hPPT_even_26_26 : checkPolyL3LinB 34 ⟨26, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨26, by omega⟩ ⟨26, by omega⟩ + uNum ⟨26, by omega⟩ ⟨26, by omega⟩ J) = true := by
  have h1 : uNum ⟨26, by omega⟩ ⟨26, by omega⟩ = vecAt 26 26 uVec299 := rfl
  rw [h1]; exact hPPT_even_26_26_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_26_26_raw : checkPolyL3LinB 34 ⟨26, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨26, by omega⟩ ⟨26, by omega⟩ - vecAt 26 26 uVec299 J) = true := by decide
lemma hPPT_odd_26_26 : checkPolyL3LinB 34 ⟨26, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨26, by omega⟩ ⟨26, by omega⟩ - uNum ⟨26, by omega⟩ ⟨26, by omega⟩ J) = true := by
  have h1 : uNum ⟨26, by omega⟩ ⟨26, by omega⟩ = vecAt 26 26 uVec299 := rfl
  rw [h1]; exact hPPT_odd_26_26_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_28_34_raw : checkPolyL3LinB 34 ⟨28, by omega⟩ ⟨34, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨28, by omega⟩ ⟨34, by omega⟩ + vecAt 28 34 uVec311 J) = true := by decide
lemma hPPT_even_28_34 : checkPolyL3LinB 34 ⟨28, by omega⟩ ⟨34, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨28, by omega⟩ ⟨34, by omega⟩ + uNum ⟨28, by omega⟩ ⟨34, by omega⟩ J) = true := by
  have h1 : uNum ⟨28, by omega⟩ ⟨34, by omega⟩ = vecAt 28 34 uVec311 := rfl
  rw [h1]; exact hPPT_even_28_34_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_28_34_raw : checkPolyL3LinB 34 ⟨28, by omega⟩ ⟨34, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨28, by omega⟩ ⟨34, by omega⟩ - vecAt 28 34 uVec311 J) = true := by decide
lemma hPPT_odd_28_34 : checkPolyL3LinB 34 ⟨28, by omega⟩ ⟨34, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨28, by omega⟩ ⟨34, by omega⟩ - uNum ⟨28, by omega⟩ ⟨34, by omega⟩ J) = true := by
  have h1 : uNum ⟨28, by omega⟩ ⟨34, by omega⟩ = vecAt 28 34 uVec311 := rfl
  rw [h1]; exact hPPT_odd_28_34_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_34_34_raw : checkPolyL3LinB 34 ⟨34, by omega⟩ ⟨34, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨34, by omega⟩ ⟨34, by omega⟩ + vecAt 34 34 uVec323 J) = true := by decide
lemma hPPT_even_34_34 : checkPolyL3LinB 34 ⟨34, by omega⟩ ⟨34, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨34, by omega⟩ ⟨34, by omega⟩ + uNum ⟨34, by omega⟩ ⟨34, by omega⟩ J) = true := by
  have h1 : uNum ⟨34, by omega⟩ ⟨34, by omega⟩ = vecAt 34 34 uVec323 := rfl
  rw [h1]; exact hPPT_even_34_34_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_34_34_raw : checkPolyL3LinB 34 ⟨34, by omega⟩ ⟨34, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨34, by omega⟩ ⟨34, by omega⟩ - vecAt 34 34 uVec323 J) = true := by decide
lemma hPPT_odd_34_34 : checkPolyL3LinB 34 ⟨34, by omega⟩ ⟨34, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨34, by omega⟩ ⟨34, by omega⟩ - uNum ⟨34, by omega⟩ ⟨34, by omega⟩ J) = true := by
  have h1 : uNum ⟨34, by omega⟩ ⟨34, by omega⟩ = vecAt 34 34 uVec323 := rfl
  rw [h1]; exact hPPT_odd_34_34_raw

end PIQEC.Lower.N34
