import PIQEC.Lower.N33Blocks.DataWUQ

namespace PIQEC.Lower.N33
open PIQEC.Lower PIQEC.Lower.ThreeCopy

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_0_2_raw : checkPolyL3LinB 33 ⟨0, by omega⟩ ⟨2, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨2, by omega⟩ + vecAt 0 2 uVec1 J) = true := by decide
lemma hPPT_even_0_2 : checkPolyL3LinB 33 ⟨0, by omega⟩ ⟨2, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨2, by omega⟩ + uNum ⟨0, by omega⟩ ⟨2, by omega⟩ J) = true := by
  have h1 : uNum ⟨0, by omega⟩ ⟨2, by omega⟩ = vecAt 0 2 uVec1 := rfl
  rw [h1]; exact hPPT_even_0_2_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_0_2_raw : checkPolyL3LinB 33 ⟨0, by omega⟩ ⟨2, by omega⟩ fL3Z gL3Z [] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨2, by omega⟩ - vecAt 0 2 uVec1 J) = true := by decide
lemma hPPT_odd_0_2 : checkPolyL3LinB 33 ⟨0, by omega⟩ ⟨2, by omega⟩ fL3Z gL3Z [] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨2, by omega⟩ - uNum ⟨0, by omega⟩ ⟨2, by omega⟩ J) = true := by
  have h1 : uNum ⟨0, by omega⟩ ⟨2, by omega⟩ = vecAt 0 2 uVec1 := rfl
  rw [h1]; exact hPPT_odd_0_2_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_0_26_raw : checkPolyL3LinB 33 ⟨0, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨26, by omega⟩] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨26, by omega⟩ + vecAt 0 26 uVec13 J) = true := by decide
lemma hPPT_even_0_26 : checkPolyL3LinB 33 ⟨0, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨26, by omega⟩] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨26, by omega⟩ + uNum ⟨0, by omega⟩ ⟨26, by omega⟩ J) = true := by
  have h1 : uNum ⟨0, by omega⟩ ⟨26, by omega⟩ = vecAt 0 26 uVec13 := rfl
  rw [h1]; exact hPPT_even_0_26_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_0_26_raw : checkPolyL3LinB 33 ⟨0, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨26, by omega⟩ - vecAt 0 26 uVec13 J) = true := by decide
lemma hPPT_odd_0_26 : checkPolyL3LinB 33 ⟨0, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨26, by omega⟩ - uNum ⟨0, by omega⟩ ⟨26, by omega⟩ J) = true := by
  have h1 : uNum ⟨0, by omega⟩ ⟨26, by omega⟩ = vecAt 0 26 uVec13 := rfl
  rw [h1]; exact hPPT_odd_0_26_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_1_17_raw : checkPolyL3LinB 33 ⟨1, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨16, by omega⟩, ⟨18, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨17, by omega⟩ + vecAt 1 17 uVec25 J) = true := by decide
lemma hPPT_even_1_17 : checkPolyL3LinB 33 ⟨1, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨16, by omega⟩, ⟨18, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨17, by omega⟩ + uNum ⟨1, by omega⟩ ⟨17, by omega⟩ J) = true := by
  have h1 : uNum ⟨1, by omega⟩ ⟨17, by omega⟩ = vecAt 1 17 uVec25 := rfl
  rw [h1]; exact hPPT_even_1_17_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_1_17_raw : checkPolyL3LinB 33 ⟨1, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨17, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨17, by omega⟩ - vecAt 1 17 uVec25 J) = true := by decide
lemma hPPT_odd_1_17 : checkPolyL3LinB 33 ⟨1, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨17, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨17, by omega⟩ - uNum ⟨1, by omega⟩ ⟨17, by omega⟩ J) = true := by
  have h1 : uNum ⟨1, by omega⟩ ⟨17, by omega⟩ = vecAt 1 17 uVec25 := rfl
  rw [h1]; exact hPPT_odd_1_17_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_2_8_raw : checkPolyL3LinB 33 ⟨2, by omega⟩ ⟨8, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨8, by omega⟩ + vecAt 2 8 uVec37 J) = true := by decide
lemma hPPT_even_2_8 : checkPolyL3LinB 33 ⟨2, by omega⟩ ⟨8, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨8, by omega⟩ + uNum ⟨2, by omega⟩ ⟨8, by omega⟩ J) = true := by
  have h1 : uNum ⟨2, by omega⟩ ⟨8, by omega⟩ = vecAt 2 8 uVec37 := rfl
  rw [h1]; exact hPPT_even_2_8_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_2_8_raw : checkPolyL3LinB 33 ⟨2, by omega⟩ ⟨8, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨8, by omega⟩ - vecAt 2 8 uVec37 J) = true := by decide
lemma hPPT_odd_2_8 : checkPolyL3LinB 33 ⟨2, by omega⟩ ⟨8, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨8, by omega⟩ - uNum ⟨2, by omega⟩ ⟨8, by omega⟩ J) = true := by
  have h1 : uNum ⟨2, by omega⟩ ⟨8, by omega⟩ = vecAt 2 8 uVec37 := rfl
  rw [h1]; exact hPPT_odd_2_8_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_2_32_raw : checkPolyL3LinB 33 ⟨2, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨32, by omega⟩ + vecAt 2 32 uVec49 J) = true := by decide
lemma hPPT_even_2_32 : checkPolyL3LinB 33 ⟨2, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨32, by omega⟩ + uNum ⟨2, by omega⟩ ⟨32, by omega⟩ J) = true := by
  have h1 : uNum ⟨2, by omega⟩ ⟨32, by omega⟩ = vecAt 2 32 uVec49 := rfl
  rw [h1]; exact hPPT_even_2_32_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_2_32_raw : checkPolyL3LinB 33 ⟨2, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨32, by omega⟩ - vecAt 2 32 uVec49 J) = true := by decide
lemma hPPT_odd_2_32 : checkPolyL3LinB 33 ⟨2, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨32, by omega⟩ - uNum ⟨2, by omega⟩ ⟨32, by omega⟩ J) = true := by
  have h1 : uNum ⟨2, by omega⟩ ⟨32, by omega⟩ = vecAt 2 32 uVec49 := rfl
  rw [h1]; exact hPPT_odd_2_32_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_3_25_raw : checkPolyL3LinB 33 ⟨3, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨25, by omega⟩ + vecAt 3 25 uVec61 J) = true := by decide
lemma hPPT_even_3_25 : checkPolyL3LinB 33 ⟨3, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨25, by omega⟩ + uNum ⟨3, by omega⟩ ⟨25, by omega⟩ J) = true := by
  have h1 : uNum ⟨3, by omega⟩ ⟨25, by omega⟩ = vecAt 3 25 uVec61 := rfl
  rw [h1]; exact hPPT_even_3_25_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_3_25_raw : checkPolyL3LinB 33 ⟨3, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨25, by omega⟩ - vecAt 3 25 uVec61 J) = true := by decide
lemma hPPT_odd_3_25 : checkPolyL3LinB 33 ⟨3, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨25, by omega⟩ - uNum ⟨3, by omega⟩ ⟨25, by omega⟩ J) = true := by
  have h1 : uNum ⟨3, by omega⟩ ⟨25, by omega⟩ = vecAt 3 25 uVec61 := rfl
  rw [h1]; exact hPPT_odd_3_25_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_4_18_raw : checkPolyL3LinB 33 ⟨4, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨18, by omega⟩ + vecAt 4 18 uVec73 J) = true := by decide
lemma hPPT_even_4_18 : checkPolyL3LinB 33 ⟨4, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨18, by omega⟩ + uNum ⟨4, by omega⟩ ⟨18, by omega⟩ J) = true := by
  have h1 : uNum ⟨4, by omega⟩ ⟨18, by omega⟩ = vecAt 4 18 uVec73 := rfl
  rw [h1]; exact hPPT_even_4_18_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_4_18_raw : checkPolyL3LinB 33 ⟨4, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨18, by omega⟩ - vecAt 4 18 uVec73 J) = true := by decide
lemma hPPT_odd_4_18 : checkPolyL3LinB 33 ⟨4, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨18, by omega⟩ - uNum ⟨4, by omega⟩ ⟨18, by omega⟩ J) = true := by
  have h1 : uNum ⟨4, by omega⟩ ⟨18, by omega⟩ = vecAt 4 18 uVec73 := rfl
  rw [h1]; exact hPPT_odd_4_18_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_5_13_raw : checkPolyL3LinB 33 ⟨5, by omega⟩ ⟨13, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨13, by omega⟩ + vecAt 5 13 uVec85 J) = true := by decide
lemma hPPT_even_5_13 : checkPolyL3LinB 33 ⟨5, by omega⟩ ⟨13, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨13, by omega⟩ + uNum ⟨5, by omega⟩ ⟨13, by omega⟩ J) = true := by
  have h1 : uNum ⟨5, by omega⟩ ⟨13, by omega⟩ = vecAt 5 13 uVec85 := rfl
  rw [h1]; exact hPPT_even_5_13_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_5_13_raw : checkPolyL3LinB 33 ⟨5, by omega⟩ ⟨13, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨13, by omega⟩ - vecAt 5 13 uVec85 J) = true := by decide
lemma hPPT_odd_5_13 : checkPolyL3LinB 33 ⟨5, by omega⟩ ⟨13, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨13, by omega⟩ - uNum ⟨5, by omega⟩ ⟨13, by omega⟩ J) = true := by
  have h1 : uNum ⟨5, by omega⟩ ⟨13, by omega⟩ = vecAt 5 13 uVec85 := rfl
  rw [h1]; exact hPPT_odd_5_13_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_6_8_raw : checkPolyL3LinB 33 ⟨6, by omega⟩ ⟨8, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨8, by omega⟩ + vecAt 6 8 uVec97 J) = true := by decide
lemma hPPT_even_6_8 : checkPolyL3LinB 33 ⟨6, by omega⟩ ⟨8, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨8, by omega⟩ + uNum ⟨6, by omega⟩ ⟨8, by omega⟩ J) = true := by
  have h1 : uNum ⟨6, by omega⟩ ⟨8, by omega⟩ = vecAt 6 8 uVec97 := rfl
  rw [h1]; exact hPPT_even_6_8_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_6_8_raw : checkPolyL3LinB 33 ⟨6, by omega⟩ ⟨8, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨8, by omega⟩ - vecAt 6 8 uVec97 J) = true := by decide
lemma hPPT_odd_6_8 : checkPolyL3LinB 33 ⟨6, by omega⟩ ⟨8, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨8, by omega⟩ - uNum ⟨6, by omega⟩ ⟨8, by omega⟩ J) = true := by
  have h1 : uNum ⟨6, by omega⟩ ⟨8, by omega⟩ = vecAt 6 8 uVec97 := rfl
  rw [h1]; exact hPPT_odd_6_8_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_6_32_raw : checkPolyL3LinB 33 ⟨6, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨32, by omega⟩ + vecAt 6 32 uVec109 J) = true := by decide
lemma hPPT_even_6_32 : checkPolyL3LinB 33 ⟨6, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨32, by omega⟩ + uNum ⟨6, by omega⟩ ⟨32, by omega⟩ J) = true := by
  have h1 : uNum ⟨6, by omega⟩ ⟨32, by omega⟩ = vecAt 6 32 uVec109 := rfl
  rw [h1]; exact hPPT_even_6_32_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_6_32_raw : checkPolyL3LinB 33 ⟨6, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨32, by omega⟩ - vecAt 6 32 uVec109 J) = true := by decide
lemma hPPT_odd_6_32 : checkPolyL3LinB 33 ⟨6, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨32, by omega⟩ - uNum ⟨6, by omega⟩ ⟨32, by omega⟩ J) = true := by
  have h1 : uNum ⟨6, by omega⟩ ⟨32, by omega⟩ = vecAt 6 32 uVec109 := rfl
  rw [h1]; exact hPPT_odd_6_32_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_7_29_raw : checkPolyL3LinB 33 ⟨7, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨29, by omega⟩ + vecAt 7 29 uVec121 J) = true := by decide
lemma hPPT_even_7_29 : checkPolyL3LinB 33 ⟨7, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨29, by omega⟩ + uNum ⟨7, by omega⟩ ⟨29, by omega⟩ J) = true := by
  have h1 : uNum ⟨7, by omega⟩ ⟨29, by omega⟩ = vecAt 7 29 uVec121 := rfl
  rw [h1]; exact hPPT_even_7_29_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_7_29_raw : checkPolyL3LinB 33 ⟨7, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨29, by omega⟩ - vecAt 7 29 uVec121 J) = true := by decide
lemma hPPT_odd_7_29 : checkPolyL3LinB 33 ⟨7, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨29, by omega⟩ - uNum ⟨7, by omega⟩ ⟨29, by omega⟩ J) = true := by
  have h1 : uNum ⟨7, by omega⟩ ⟨29, by omega⟩ = vecAt 7 29 uVec121 := rfl
  rw [h1]; exact hPPT_odd_7_29_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_8_26_raw : checkPolyL3LinB 33 ⟨8, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨26, by omega⟩ + vecAt 8 26 uVec133 J) = true := by decide
lemma hPPT_even_8_26 : checkPolyL3LinB 33 ⟨8, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨26, by omega⟩ + uNum ⟨8, by omega⟩ ⟨26, by omega⟩ J) = true := by
  have h1 : uNum ⟨8, by omega⟩ ⟨26, by omega⟩ = vecAt 8 26 uVec133 := rfl
  rw [h1]; exact hPPT_even_8_26_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_8_26_raw : checkPolyL3LinB 33 ⟨8, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨26, by omega⟩ - vecAt 8 26 uVec133 J) = true := by decide
lemma hPPT_odd_8_26 : checkPolyL3LinB 33 ⟨8, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨26, by omega⟩ - uNum ⟨8, by omega⟩ ⟨26, by omega⟩ J) = true := by
  have h1 : uNum ⟨8, by omega⟩ ⟨26, by omega⟩ = vecAt 8 26 uVec133 := rfl
  rw [h1]; exact hPPT_odd_8_26_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_9_25_raw : checkPolyL3LinB 33 ⟨9, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨25, by omega⟩ + vecAt 9 25 uVec145 J) = true := by decide
lemma hPPT_even_9_25 : checkPolyL3LinB 33 ⟨9, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨25, by omega⟩ + uNum ⟨9, by omega⟩ ⟨25, by omega⟩ J) = true := by
  have h1 : uNum ⟨9, by omega⟩ ⟨25, by omega⟩ = vecAt 9 25 uVec145 := rfl
  rw [h1]; exact hPPT_even_9_25_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_9_25_raw : checkPolyL3LinB 33 ⟨9, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨25, by omega⟩ - vecAt 9 25 uVec145 J) = true := by decide
lemma hPPT_odd_9_25 : checkPolyL3LinB 33 ⟨9, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨25, by omega⟩ - uNum ⟨9, by omega⟩ ⟨25, by omega⟩ J) = true := by
  have h1 : uNum ⟨9, by omega⟩ ⟨25, by omega⟩ = vecAt 9 25 uVec145 := rfl
  rw [h1]; exact hPPT_odd_9_25_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_10_24_raw : checkPolyL3LinB 33 ⟨10, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨24, by omega⟩ + vecAt 10 24 uVec157 J) = true := by decide
lemma hPPT_even_10_24 : checkPolyL3LinB 33 ⟨10, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨24, by omega⟩ + uNum ⟨10, by omega⟩ ⟨24, by omega⟩ J) = true := by
  have h1 : uNum ⟨10, by omega⟩ ⟨24, by omega⟩ = vecAt 10 24 uVec157 := rfl
  rw [h1]; exact hPPT_even_10_24_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_10_24_raw : checkPolyL3LinB 33 ⟨10, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨24, by omega⟩ - vecAt 10 24 uVec157 J) = true := by decide
lemma hPPT_odd_10_24 : checkPolyL3LinB 33 ⟨10, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨24, by omega⟩ - uNum ⟨10, by omega⟩ ⟨24, by omega⟩ J) = true := by
  have h1 : uNum ⟨10, by omega⟩ ⟨24, by omega⟩ = vecAt 10 24 uVec157 := rfl
  rw [h1]; exact hPPT_odd_10_24_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_11_25_raw : checkPolyL3LinB 33 ⟨11, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨25, by omega⟩ + vecAt 11 25 uVec169 J) = true := by decide
lemma hPPT_even_11_25 : checkPolyL3LinB 33 ⟨11, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨25, by omega⟩ + uNum ⟨11, by omega⟩ ⟨25, by omega⟩ J) = true := by
  have h1 : uNum ⟨11, by omega⟩ ⟨25, by omega⟩ = vecAt 11 25 uVec169 := rfl
  rw [h1]; exact hPPT_even_11_25_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_11_25_raw : checkPolyL3LinB 33 ⟨11, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨25, by omega⟩ - vecAt 11 25 uVec169 J) = true := by decide
lemma hPPT_odd_11_25 : checkPolyL3LinB 33 ⟨11, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨25, by omega⟩ - uNum ⟨11, by omega⟩ ⟨25, by omega⟩ J) = true := by
  have h1 : uNum ⟨11, by omega⟩ ⟨25, by omega⟩ = vecAt 11 25 uVec169 := rfl
  rw [h1]; exact hPPT_odd_11_25_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_12_26_raw : checkPolyL3LinB 33 ⟨12, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨26, by omega⟩ + vecAt 12 26 uVec181 J) = true := by decide
lemma hPPT_even_12_26 : checkPolyL3LinB 33 ⟨12, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨26, by omega⟩ + uNum ⟨12, by omega⟩ ⟨26, by omega⟩ J) = true := by
  have h1 : uNum ⟨12, by omega⟩ ⟨26, by omega⟩ = vecAt 12 26 uVec181 := rfl
  rw [h1]; exact hPPT_even_12_26_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_12_26_raw : checkPolyL3LinB 33 ⟨12, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨26, by omega⟩ - vecAt 12 26 uVec181 J) = true := by decide
lemma hPPT_odd_12_26 : checkPolyL3LinB 33 ⟨12, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨26, by omega⟩ - uNum ⟨12, by omega⟩ ⟨26, by omega⟩ J) = true := by
  have h1 : uNum ⟨12, by omega⟩ ⟨26, by omega⟩ = vecAt 12 26 uVec181 := rfl
  rw [h1]; exact hPPT_odd_12_26_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_13_29_raw : checkPolyL3LinB 33 ⟨13, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨13, by omega⟩ ⟨29, by omega⟩ + vecAt 13 29 uVec193 J) = true := by decide
lemma hPPT_even_13_29 : checkPolyL3LinB 33 ⟨13, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨13, by omega⟩ ⟨29, by omega⟩ + uNum ⟨13, by omega⟩ ⟨29, by omega⟩ J) = true := by
  have h1 : uNum ⟨13, by omega⟩ ⟨29, by omega⟩ = vecAt 13 29 uVec193 := rfl
  rw [h1]; exact hPPT_even_13_29_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_13_29_raw : checkPolyL3LinB 33 ⟨13, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨13, by omega⟩ ⟨29, by omega⟩ - vecAt 13 29 uVec193 J) = true := by decide
lemma hPPT_odd_13_29 : checkPolyL3LinB 33 ⟨13, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨13, by omega⟩ ⟨29, by omega⟩ - uNum ⟨13, by omega⟩ ⟨29, by omega⟩ J) = true := by
  have h1 : uNum ⟨13, by omega⟩ ⟨29, by omega⟩ = vecAt 13 29 uVec193 := rfl
  rw [h1]; exact hPPT_odd_13_29_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_14_32_raw : checkPolyL3LinB 33 ⟨14, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨14, by omega⟩ ⟨32, by omega⟩ + vecAt 14 32 uVec205 J) = true := by decide
lemma hPPT_even_14_32 : checkPolyL3LinB 33 ⟨14, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨14, by omega⟩ ⟨32, by omega⟩ + uNum ⟨14, by omega⟩ ⟨32, by omega⟩ J) = true := by
  have h1 : uNum ⟨14, by omega⟩ ⟨32, by omega⟩ = vecAt 14 32 uVec205 := rfl
  rw [h1]; exact hPPT_even_14_32_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_14_32_raw : checkPolyL3LinB 33 ⟨14, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨14, by omega⟩ ⟨32, by omega⟩ - vecAt 14 32 uVec205 J) = true := by decide
lemma hPPT_odd_14_32 : checkPolyL3LinB 33 ⟨14, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨14, by omega⟩ ⟨32, by omega⟩ - uNum ⟨14, by omega⟩ ⟨32, by omega⟩ J) = true := by
  have h1 : uNum ⟨14, by omega⟩ ⟨32, by omega⟩ = vecAt 14 32 uVec205 := rfl
  rw [h1]; exact hPPT_odd_14_32_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_16_18_raw : checkPolyL3LinB 33 ⟨16, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨16, by omega⟩ ⟨18, by omega⟩ + vecAt 16 18 uVec217 J) = true := by decide
lemma hPPT_even_16_18 : checkPolyL3LinB 33 ⟨16, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨16, by omega⟩ ⟨18, by omega⟩ + uNum ⟨16, by omega⟩ ⟨18, by omega⟩ J) = true := by
  have h1 : uNum ⟨16, by omega⟩ ⟨18, by omega⟩ = vecAt 16 18 uVec217 := rfl
  rw [h1]; exact hPPT_even_16_18_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_16_18_raw : checkPolyL3LinB 33 ⟨16, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨16, by omega⟩ ⟨18, by omega⟩ - vecAt 16 18 uVec217 J) = true := by decide
lemma hPPT_odd_16_18 : checkPolyL3LinB 33 ⟨16, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨16, by omega⟩ ⟨18, by omega⟩ - uNum ⟨16, by omega⟩ ⟨18, by omega⟩ J) = true := by
  have h1 : uNum ⟨16, by omega⟩ ⟨18, by omega⟩ = vecAt 16 18 uVec217 := rfl
  rw [h1]; exact hPPT_odd_16_18_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_17_25_raw : checkPolyL3LinB 33 ⟨17, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨17, by omega⟩ ⟨25, by omega⟩ + vecAt 17 25 uVec229 J) = true := by decide
lemma hPPT_even_17_25 : checkPolyL3LinB 33 ⟨17, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨17, by omega⟩ ⟨25, by omega⟩ + uNum ⟨17, by omega⟩ ⟨25, by omega⟩ J) = true := by
  have h1 : uNum ⟨17, by omega⟩ ⟨25, by omega⟩ = vecAt 17 25 uVec229 := rfl
  rw [h1]; exact hPPT_even_17_25_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_17_25_raw : checkPolyL3LinB 33 ⟨17, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨17, by omega⟩ ⟨25, by omega⟩ - vecAt 17 25 uVec229 J) = true := by decide
lemma hPPT_odd_17_25 : checkPolyL3LinB 33 ⟨17, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨17, by omega⟩ ⟨25, by omega⟩ - uNum ⟨17, by omega⟩ ⟨25, by omega⟩ J) = true := by
  have h1 : uNum ⟨17, by omega⟩ ⟨25, by omega⟩ = vecAt 17 25 uVec229 := rfl
  rw [h1]; exact hPPT_odd_17_25_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_18_32_raw : checkPolyL3LinB 33 ⟨18, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨18, by omega⟩ ⟨32, by omega⟩ + vecAt 18 32 uVec241 J) = true := by decide
lemma hPPT_even_18_32 : checkPolyL3LinB 33 ⟨18, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨18, by omega⟩ ⟨32, by omega⟩ + uNum ⟨18, by omega⟩ ⟨32, by omega⟩ J) = true := by
  have h1 : uNum ⟨18, by omega⟩ ⟨32, by omega⟩ = vecAt 18 32 uVec241 := rfl
  rw [h1]; exact hPPT_even_18_32_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_18_32_raw : checkPolyL3LinB 33 ⟨18, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨18, by omega⟩ ⟨32, by omega⟩ - vecAt 18 32 uVec241 J) = true := by decide
lemma hPPT_odd_18_32 : checkPolyL3LinB 33 ⟨18, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨18, by omega⟩ ⟨32, by omega⟩ - uNum ⟨18, by omega⟩ ⟨32, by omega⟩ J) = true := by
  have h1 : uNum ⟨18, by omega⟩ ⟨32, by omega⟩ = vecAt 18 32 uVec241 := rfl
  rw [h1]; exact hPPT_odd_18_32_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_20_26_raw : checkPolyL3LinB 33 ⟨20, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨20, by omega⟩ ⟨26, by omega⟩ + vecAt 20 26 uVec253 J) = true := by decide
lemma hPPT_even_20_26 : checkPolyL3LinB 33 ⟨20, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨20, by omega⟩ ⟨26, by omega⟩ + uNum ⟨20, by omega⟩ ⟨26, by omega⟩ J) = true := by
  have h1 : uNum ⟨20, by omega⟩ ⟨26, by omega⟩ = vecAt 20 26 uVec253 := rfl
  rw [h1]; exact hPPT_even_20_26_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_20_26_raw : checkPolyL3LinB 33 ⟨20, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨20, by omega⟩ ⟨26, by omega⟩ - vecAt 20 26 uVec253 J) = true := by decide
lemma hPPT_odd_20_26 : checkPolyL3LinB 33 ⟨20, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨20, by omega⟩ ⟨26, by omega⟩ - uNum ⟨20, by omega⟩ ⟨26, by omega⟩ J) = true := by
  have h1 : uNum ⟨20, by omega⟩ ⟨26, by omega⟩ = vecAt 20 26 uVec253 := rfl
  rw [h1]; exact hPPT_odd_20_26_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_22_24_raw : checkPolyL3LinB 33 ⟨22, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨22, by omega⟩ ⟨24, by omega⟩ + vecAt 22 24 uVec265 J) = true := by decide
lemma hPPT_even_22_24 : checkPolyL3LinB 33 ⟨22, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨22, by omega⟩ ⟨24, by omega⟩ + uNum ⟨22, by omega⟩ ⟨24, by omega⟩ J) = true := by
  have h1 : uNum ⟨22, by omega⟩ ⟨24, by omega⟩ = vecAt 22 24 uVec265 := rfl
  rw [h1]; exact hPPT_even_22_24_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_22_24_raw : checkPolyL3LinB 33 ⟨22, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨22, by omega⟩ ⟨24, by omega⟩ - vecAt 22 24 uVec265 J) = true := by decide
lemma hPPT_odd_22_24 : checkPolyL3LinB 33 ⟨22, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨22, by omega⟩ ⟨24, by omega⟩ - uNum ⟨22, by omega⟩ ⟨24, by omega⟩ J) = true := by
  have h1 : uNum ⟨22, by omega⟩ ⟨24, by omega⟩ = vecAt 22 24 uVec265 := rfl
  rw [h1]; exact hPPT_odd_22_24_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_24_26_raw : checkPolyL3LinB 33 ⟨24, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨24, by omega⟩ ⟨26, by omega⟩ + vecAt 24 26 uVec277 J) = true := by decide
lemma hPPT_even_24_26 : checkPolyL3LinB 33 ⟨24, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨24, by omega⟩ ⟨26, by omega⟩ + uNum ⟨24, by omega⟩ ⟨26, by omega⟩ J) = true := by
  have h1 : uNum ⟨24, by omega⟩ ⟨26, by omega⟩ = vecAt 24 26 uVec277 := rfl
  rw [h1]; exact hPPT_even_24_26_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_24_26_raw : checkPolyL3LinB 33 ⟨24, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨24, by omega⟩ ⟨26, by omega⟩ - vecAt 24 26 uVec277 J) = true := by decide
lemma hPPT_odd_24_26 : checkPolyL3LinB 33 ⟨24, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨24, by omega⟩ ⟨26, by omega⟩ - uNum ⟨24, by omega⟩ ⟨26, by omega⟩ J) = true := by
  have h1 : uNum ⟨24, by omega⟩ ⟨26, by omega⟩ = vecAt 24 26 uVec277 := rfl
  rw [h1]; exact hPPT_odd_24_26_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_26_32_raw : checkPolyL3LinB 33 ⟨26, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨26, by omega⟩ ⟨32, by omega⟩ + vecAt 26 32 uVec289 J) = true := by decide
lemma hPPT_even_26_32 : checkPolyL3LinB 33 ⟨26, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨26, by omega⟩ ⟨32, by omega⟩ + uNum ⟨26, by omega⟩ ⟨32, by omega⟩ J) = true := by
  have h1 : uNum ⟨26, by omega⟩ ⟨32, by omega⟩ = vecAt 26 32 uVec289 := rfl
  rw [h1]; exact hPPT_even_26_32_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_26_32_raw : checkPolyL3LinB 33 ⟨26, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨26, by omega⟩ ⟨32, by omega⟩ - vecAt 26 32 uVec289 J) = true := by decide
lemma hPPT_odd_26_32 : checkPolyL3LinB 33 ⟨26, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨26, by omega⟩ ⟨32, by omega⟩ - uNum ⟨26, by omega⟩ ⟨32, by omega⟩ J) = true := by
  have h1 : uNum ⟨26, by omega⟩ ⟨32, by omega⟩ = vecAt 26 32 uVec289 := rfl
  rw [h1]; exact hPPT_odd_26_32_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_30_32_raw : checkPolyL3LinB 33 ⟨30, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨30, by omega⟩ ⟨32, by omega⟩ + vecAt 30 32 uVec301 J) = true := by decide
lemma hPPT_even_30_32 : checkPolyL3LinB 33 ⟨30, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨30, by omega⟩ ⟨32, by omega⟩ + uNum ⟨30, by omega⟩ ⟨32, by omega⟩ J) = true := by
  have h1 : uNum ⟨30, by omega⟩ ⟨32, by omega⟩ = vecAt 30 32 uVec301 := rfl
  rw [h1]; exact hPPT_even_30_32_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_30_32_raw : checkPolyL3LinB 33 ⟨30, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨30, by omega⟩ ⟨32, by omega⟩ - vecAt 30 32 uVec301 J) = true := by decide
lemma hPPT_odd_30_32 : checkPolyL3LinB 33 ⟨30, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨30, by omega⟩ ⟨32, by omega⟩ - uNum ⟨30, by omega⟩ ⟨32, by omega⟩ J) = true := by
  have h1 : uNum ⟨30, by omega⟩ ⟨32, by omega⟩ = vecAt 30 32 uVec301 := rfl
  rw [h1]; exact hPPT_odd_30_32_raw

end PIQEC.Lower.N33
