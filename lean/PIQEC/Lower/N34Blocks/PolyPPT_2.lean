import PIQEC.Lower.N34Blocks.DataWUQ

namespace PIQEC.Lower.N34
open PIQEC.Lower PIQEC.Lower.ThreeCopy

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_0_4_raw : checkPolyL3LinB 34 ⟨0, by omega⟩ ⟨4, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨4, by omega⟩ + vecAt 0 4 uVec2 J) = true := by decide
lemma hPPT_even_0_4 : checkPolyL3LinB 34 ⟨0, by omega⟩ ⟨4, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨4, by omega⟩ + uNum ⟨0, by omega⟩ ⟨4, by omega⟩ J) = true := by
  have h1 : uNum ⟨0, by omega⟩ ⟨4, by omega⟩ = vecAt 0 4 uVec2 := rfl
  rw [h1]; exact hPPT_even_0_4_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_0_4_raw : checkPolyL3LinB 34 ⟨0, by omega⟩ ⟨4, by omega⟩ fL3Z gL3Z [] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨4, by omega⟩ - vecAt 0 4 uVec2 J) = true := by decide
lemma hPPT_odd_0_4 : checkPolyL3LinB 34 ⟨0, by omega⟩ ⟨4, by omega⟩ fL3Z gL3Z [] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨4, by omega⟩ - uNum ⟨0, by omega⟩ ⟨4, by omega⟩ J) = true := by
  have h1 : uNum ⟨0, by omega⟩ ⟨4, by omega⟩ = vecAt 0 4 uVec2 := rfl
  rw [h1]; exact hPPT_odd_0_4_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_0_28_raw : checkPolyL3LinB 34 ⟨0, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨28, by omega⟩] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨28, by omega⟩ + vecAt 0 28 uVec14 J) = true := by decide
lemma hPPT_even_0_28 : checkPolyL3LinB 34 ⟨0, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨28, by omega⟩] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨28, by omega⟩ + uNum ⟨0, by omega⟩ ⟨28, by omega⟩ J) = true := by
  have h1 : uNum ⟨0, by omega⟩ ⟨28, by omega⟩ = vecAt 0 28 uVec14 := rfl
  rw [h1]; exact hPPT_even_0_28_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_0_28_raw : checkPolyL3LinB 34 ⟨0, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨28, by omega⟩ - vecAt 0 28 uVec14 J) = true := by decide
lemma hPPT_odd_0_28 : checkPolyL3LinB 34 ⟨0, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨28, by omega⟩ - uNum ⟨0, by omega⟩ ⟨28, by omega⟩ J) = true := by
  have h1 : uNum ⟨0, by omega⟩ ⟨28, by omega⟩ = vecAt 0 28 uVec14 := rfl
  rw [h1]; exact hPPT_odd_0_28_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_1_17_raw : checkPolyL3LinB 34 ⟨1, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨16, by omega⟩, ⟨18, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨17, by omega⟩ + vecAt 1 17 uVec26 J) = true := by decide
lemma hPPT_even_1_17 : checkPolyL3LinB 34 ⟨1, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨16, by omega⟩, ⟨18, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨17, by omega⟩ + uNum ⟨1, by omega⟩ ⟨17, by omega⟩ J) = true := by
  have h1 : uNum ⟨1, by omega⟩ ⟨17, by omega⟩ = vecAt 1 17 uVec26 := rfl
  rw [h1]; exact hPPT_even_1_17_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_1_17_raw : checkPolyL3LinB 34 ⟨1, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨17, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨17, by omega⟩ - vecAt 1 17 uVec26 J) = true := by decide
lemma hPPT_odd_1_17 : checkPolyL3LinB 34 ⟨1, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨17, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨17, by omega⟩ - uNum ⟨1, by omega⟩ ⟨17, by omega⟩ J) = true := by
  have h1 : uNum ⟨1, by omega⟩ ⟨17, by omega⟩ = vecAt 1 17 uVec26 := rfl
  rw [h1]; exact hPPT_odd_1_17_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_2_8_raw : checkPolyL3LinB 34 ⟨2, by omega⟩ ⟨8, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨8, by omega⟩ + vecAt 2 8 uVec38 J) = true := by decide
lemma hPPT_even_2_8 : checkPolyL3LinB 34 ⟨2, by omega⟩ ⟨8, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨8, by omega⟩ + uNum ⟨2, by omega⟩ ⟨8, by omega⟩ J) = true := by
  have h1 : uNum ⟨2, by omega⟩ ⟨8, by omega⟩ = vecAt 2 8 uVec38 := rfl
  rw [h1]; exact hPPT_even_2_8_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_2_8_raw : checkPolyL3LinB 34 ⟨2, by omega⟩ ⟨8, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨8, by omega⟩ - vecAt 2 8 uVec38 J) = true := by decide
lemma hPPT_odd_2_8 : checkPolyL3LinB 34 ⟨2, by omega⟩ ⟨8, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨8, by omega⟩ - uNum ⟨2, by omega⟩ ⟨8, by omega⟩ J) = true := by
  have h1 : uNum ⟨2, by omega⟩ ⟨8, by omega⟩ = vecAt 2 8 uVec38 := rfl
  rw [h1]; exact hPPT_odd_2_8_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_2_32_raw : checkPolyL3LinB 34 ⟨2, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨32, by omega⟩ + vecAt 2 32 uVec50 J) = true := by decide
lemma hPPT_even_2_32 : checkPolyL3LinB 34 ⟨2, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨32, by omega⟩ + uNum ⟨2, by omega⟩ ⟨32, by omega⟩ J) = true := by
  have h1 : uNum ⟨2, by omega⟩ ⟨32, by omega⟩ = vecAt 2 32 uVec50 := rfl
  rw [h1]; exact hPPT_even_2_32_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_2_32_raw : checkPolyL3LinB 34 ⟨2, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨32, by omega⟩ - vecAt 2 32 uVec50 J) = true := by decide
lemma hPPT_odd_2_32 : checkPolyL3LinB 34 ⟨2, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨32, by omega⟩ - uNum ⟨2, by omega⟩ ⟨32, by omega⟩ J) = true := by
  have h1 : uNum ⟨2, by omega⟩ ⟨32, by omega⟩ = vecAt 2 32 uVec50 := rfl
  rw [h1]; exact hPPT_odd_2_32_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_3_23_raw : checkPolyL3LinB 34 ⟨3, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨23, by omega⟩ + vecAt 3 23 uVec62 J) = true := by decide
lemma hPPT_even_3_23 : checkPolyL3LinB 34 ⟨3, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨23, by omega⟩ + uNum ⟨3, by omega⟩ ⟨23, by omega⟩ J) = true := by
  have h1 : uNum ⟨3, by omega⟩ ⟨23, by omega⟩ = vecAt 3 23 uVec62 := rfl
  rw [h1]; exact hPPT_even_3_23_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_3_23_raw : checkPolyL3LinB 34 ⟨3, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨23, by omega⟩ - vecAt 3 23 uVec62 J) = true := by decide
lemma hPPT_odd_3_23 : checkPolyL3LinB 34 ⟨3, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨23, by omega⟩ - uNum ⟨3, by omega⟩ ⟨23, by omega⟩ J) = true := by
  have h1 : uNum ⟨3, by omega⟩ ⟨23, by omega⟩ = vecAt 3 23 uVec62 := rfl
  rw [h1]; exact hPPT_odd_3_23_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_4_16_raw : checkPolyL3LinB 34 ⟨4, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨16, by omega⟩ + vecAt 4 16 uVec74 J) = true := by decide
lemma hPPT_even_4_16 : checkPolyL3LinB 34 ⟨4, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨16, by omega⟩ + uNum ⟨4, by omega⟩ ⟨16, by omega⟩ J) = true := by
  have h1 : uNum ⟨4, by omega⟩ ⟨16, by omega⟩ = vecAt 4 16 uVec74 := rfl
  rw [h1]; exact hPPT_even_4_16_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_4_16_raw : checkPolyL3LinB 34 ⟨4, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨16, by omega⟩ - vecAt 4 16 uVec74 J) = true := by decide
lemma hPPT_odd_4_16 : checkPolyL3LinB 34 ⟨4, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨16, by omega⟩ - uNum ⟨4, by omega⟩ ⟨16, by omega⟩ J) = true := by
  have h1 : uNum ⟨4, by omega⟩ ⟨16, by omega⟩ = vecAt 4 16 uVec74 := rfl
  rw [h1]; exact hPPT_odd_4_16_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_5_9_raw : checkPolyL3LinB 34 ⟨5, by omega⟩ ⟨9, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨9, by omega⟩ + vecAt 5 9 uVec86 J) = true := by decide
lemma hPPT_even_5_9 : checkPolyL3LinB 34 ⟨5, by omega⟩ ⟨9, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨9, by omega⟩ + uNum ⟨5, by omega⟩ ⟨9, by omega⟩ J) = true := by
  have h1 : uNum ⟨5, by omega⟩ ⟨9, by omega⟩ = vecAt 5 9 uVec86 := rfl
  rw [h1]; exact hPPT_even_5_9_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_5_9_raw : checkPolyL3LinB 34 ⟨5, by omega⟩ ⟨9, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨9, by omega⟩ - vecAt 5 9 uVec86 J) = true := by decide
lemma hPPT_odd_5_9 : checkPolyL3LinB 34 ⟨5, by omega⟩ ⟨9, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨9, by omega⟩ - uNum ⟨5, by omega⟩ ⟨9, by omega⟩ J) = true := by
  have h1 : uNum ⟨5, by omega⟩ ⟨9, by omega⟩ = vecAt 5 9 uVec86 := rfl
  rw [h1]; exact hPPT_odd_5_9_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_5_33_raw : checkPolyL3LinB 34 ⟨5, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨33, by omega⟩ + vecAt 5 33 uVec98 J) = true := by decide
lemma hPPT_even_5_33 : checkPolyL3LinB 34 ⟨5, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨33, by omega⟩ + uNum ⟨5, by omega⟩ ⟨33, by omega⟩ J) = true := by
  have h1 : uNum ⟨5, by omega⟩ ⟨33, by omega⟩ = vecAt 5 33 uVec98 := rfl
  rw [h1]; exact hPPT_even_5_33_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_5_33_raw : checkPolyL3LinB 34 ⟨5, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨33, by omega⟩ - vecAt 5 33 uVec98 J) = true := by decide
lemma hPPT_odd_5_33 : checkPolyL3LinB 34 ⟨5, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨33, by omega⟩ - uNum ⟨5, by omega⟩ ⟨33, by omega⟩ J) = true := by
  have h1 : uNum ⟨5, by omega⟩ ⟨33, by omega⟩ = vecAt 5 33 uVec98 := rfl
  rw [h1]; exact hPPT_odd_5_33_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_6_28_raw : checkPolyL3LinB 34 ⟨6, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨28, by omega⟩ + vecAt 6 28 uVec110 J) = true := by decide
lemma hPPT_even_6_28 : checkPolyL3LinB 34 ⟨6, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨28, by omega⟩ + uNum ⟨6, by omega⟩ ⟨28, by omega⟩ J) = true := by
  have h1 : uNum ⟨6, by omega⟩ ⟨28, by omega⟩ = vecAt 6 28 uVec110 := rfl
  rw [h1]; exact hPPT_even_6_28_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_6_28_raw : checkPolyL3LinB 34 ⟨6, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨28, by omega⟩ - vecAt 6 28 uVec110 J) = true := by decide
lemma hPPT_odd_6_28 : checkPolyL3LinB 34 ⟨6, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨28, by omega⟩ - uNum ⟨6, by omega⟩ ⟨28, by omega⟩ J) = true := by
  have h1 : uNum ⟨6, by omega⟩ ⟨28, by omega⟩ = vecAt 6 28 uVec110 := rfl
  rw [h1]; exact hPPT_odd_6_28_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_7_23_raw : checkPolyL3LinB 34 ⟨7, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨23, by omega⟩ + vecAt 7 23 uVec122 J) = true := by decide
lemma hPPT_even_7_23 : checkPolyL3LinB 34 ⟨7, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨23, by omega⟩ + uNum ⟨7, by omega⟩ ⟨23, by omega⟩ J) = true := by
  have h1 : uNum ⟨7, by omega⟩ ⟨23, by omega⟩ = vecAt 7 23 uVec122 := rfl
  rw [h1]; exact hPPT_even_7_23_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_7_23_raw : checkPolyL3LinB 34 ⟨7, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨23, by omega⟩ - vecAt 7 23 uVec122 J) = true := by decide
lemma hPPT_odd_7_23 : checkPolyL3LinB 34 ⟨7, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨23, by omega⟩ - uNum ⟨7, by omega⟩ ⟨23, by omega⟩ J) = true := by
  have h1 : uNum ⟨7, by omega⟩ ⟨23, by omega⟩ = vecAt 7 23 uVec122 := rfl
  rw [h1]; exact hPPT_odd_7_23_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_8_20_raw : checkPolyL3LinB 34 ⟨8, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨20, by omega⟩ + vecAt 8 20 uVec134 J) = true := by decide
lemma hPPT_even_8_20 : checkPolyL3LinB 34 ⟨8, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨20, by omega⟩ + uNum ⟨8, by omega⟩ ⟨20, by omega⟩ J) = true := by
  have h1 : uNum ⟨8, by omega⟩ ⟨20, by omega⟩ = vecAt 8 20 uVec134 := rfl
  rw [h1]; exact hPPT_even_8_20_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_8_20_raw : checkPolyL3LinB 34 ⟨8, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨20, by omega⟩ - vecAt 8 20 uVec134 J) = true := by decide
lemma hPPT_odd_8_20 : checkPolyL3LinB 34 ⟨8, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨20, by omega⟩ - uNum ⟨8, by omega⟩ ⟨20, by omega⟩ J) = true := by
  have h1 : uNum ⟨8, by omega⟩ ⟨20, by omega⟩ = vecAt 8 20 uVec134 := rfl
  rw [h1]; exact hPPT_odd_8_20_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_9_17_raw : checkPolyL3LinB 34 ⟨9, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨17, by omega⟩ + vecAt 9 17 uVec146 J) = true := by decide
lemma hPPT_even_9_17 : checkPolyL3LinB 34 ⟨9, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨17, by omega⟩ + uNum ⟨9, by omega⟩ ⟨17, by omega⟩ J) = true := by
  have h1 : uNum ⟨9, by omega⟩ ⟨17, by omega⟩ = vecAt 9 17 uVec146 := rfl
  rw [h1]; exact hPPT_even_9_17_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_9_17_raw : checkPolyL3LinB 34 ⟨9, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨17, by omega⟩ - vecAt 9 17 uVec146 J) = true := by decide
lemma hPPT_odd_9_17 : checkPolyL3LinB 34 ⟨9, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨17, by omega⟩ - uNum ⟨9, by omega⟩ ⟨17, by omega⟩ J) = true := by
  have h1 : uNum ⟨9, by omega⟩ ⟨17, by omega⟩ = vecAt 9 17 uVec146 := rfl
  rw [h1]; exact hPPT_odd_9_17_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_10_16_raw : checkPolyL3LinB 34 ⟨10, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨16, by omega⟩ + vecAt 10 16 uVec158 J) = true := by decide
lemma hPPT_even_10_16 : checkPolyL3LinB 34 ⟨10, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨16, by omega⟩ + uNum ⟨10, by omega⟩ ⟨16, by omega⟩ J) = true := by
  have h1 : uNum ⟨10, by omega⟩ ⟨16, by omega⟩ = vecAt 10 16 uVec158 := rfl
  rw [h1]; exact hPPT_even_10_16_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_10_16_raw : checkPolyL3LinB 34 ⟨10, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨16, by omega⟩ - vecAt 10 16 uVec158 J) = true := by decide
lemma hPPT_odd_10_16 : checkPolyL3LinB 34 ⟨10, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨16, by omega⟩ - uNum ⟨10, by omega⟩ ⟨16, by omega⟩ J) = true := by
  have h1 : uNum ⟨10, by omega⟩ ⟨16, by omega⟩ = vecAt 10 16 uVec158 := rfl
  rw [h1]; exact hPPT_odd_10_16_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_11_15_raw : checkPolyL3LinB 34 ⟨11, by omega⟩ ⟨15, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨15, by omega⟩ + vecAt 11 15 uVec170 J) = true := by decide
lemma hPPT_even_11_15 : checkPolyL3LinB 34 ⟨11, by omega⟩ ⟨15, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨15, by omega⟩ + uNum ⟨11, by omega⟩ ⟨15, by omega⟩ J) = true := by
  have h1 : uNum ⟨11, by omega⟩ ⟨15, by omega⟩ = vecAt 11 15 uVec170 := rfl
  rw [h1]; exact hPPT_even_11_15_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_11_15_raw : checkPolyL3LinB 34 ⟨11, by omega⟩ ⟨15, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨15, by omega⟩ - vecAt 11 15 uVec170 J) = true := by decide
lemma hPPT_odd_11_15 : checkPolyL3LinB 34 ⟨11, by omega⟩ ⟨15, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨15, by omega⟩ - uNum ⟨11, by omega⟩ ⟨15, by omega⟩ J) = true := by
  have h1 : uNum ⟨11, by omega⟩ ⟨15, by omega⟩ = vecAt 11 15 uVec170 := rfl
  rw [h1]; exact hPPT_odd_11_15_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_12_16_raw : checkPolyL3LinB 34 ⟨12, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨16, by omega⟩ + vecAt 12 16 uVec182 J) = true := by decide
lemma hPPT_even_12_16 : checkPolyL3LinB 34 ⟨12, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨16, by omega⟩ + uNum ⟨12, by omega⟩ ⟨16, by omega⟩ J) = true := by
  have h1 : uNum ⟨12, by omega⟩ ⟨16, by omega⟩ = vecAt 12 16 uVec182 := rfl
  rw [h1]; exact hPPT_even_12_16_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_12_16_raw : checkPolyL3LinB 34 ⟨12, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨16, by omega⟩ - vecAt 12 16 uVec182 J) = true := by decide
lemma hPPT_odd_12_16 : checkPolyL3LinB 34 ⟨12, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨16, by omega⟩ - uNum ⟨12, by omega⟩ ⟨16, by omega⟩ J) = true := by
  have h1 : uNum ⟨12, by omega⟩ ⟨16, by omega⟩ = vecAt 12 16 uVec182 := rfl
  rw [h1]; exact hPPT_odd_12_16_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_13_17_raw : checkPolyL3LinB 34 ⟨13, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩] (fun J => kQU * qNum J ⟨13, by omega⟩ ⟨17, by omega⟩ + vecAt 13 17 uVec194 J) = true := by decide
lemma hPPT_even_13_17 : checkPolyL3LinB 34 ⟨13, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩] (fun J => kQU * qNum J ⟨13, by omega⟩ ⟨17, by omega⟩ + uNum ⟨13, by omega⟩ ⟨17, by omega⟩ J) = true := by
  have h1 : uNum ⟨13, by omega⟩ ⟨17, by omega⟩ = vecAt 13 17 uVec194 := rfl
  rw [h1]; exact hPPT_even_13_17_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_13_17_raw : checkPolyL3LinB 34 ⟨13, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩] (fun J => kQU * qNum J ⟨13, by omega⟩ ⟨17, by omega⟩ - vecAt 13 17 uVec194 J) = true := by decide
lemma hPPT_odd_13_17 : checkPolyL3LinB 34 ⟨13, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩] (fun J => kQU * qNum J ⟨13, by omega⟩ ⟨17, by omega⟩ - uNum ⟨13, by omega⟩ ⟨17, by omega⟩ J) = true := by
  have h1 : uNum ⟨13, by omega⟩ ⟨17, by omega⟩ = vecAt 13 17 uVec194 := rfl
  rw [h1]; exact hPPT_odd_13_17_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_14_20_raw : checkPolyL3LinB 34 ⟨14, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨14, by omega⟩ ⟨20, by omega⟩ + vecAt 14 20 uVec206 J) = true := by decide
lemma hPPT_even_14_20 : checkPolyL3LinB 34 ⟨14, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨14, by omega⟩ ⟨20, by omega⟩ + uNum ⟨14, by omega⟩ ⟨20, by omega⟩ J) = true := by
  have h1 : uNum ⟨14, by omega⟩ ⟨20, by omega⟩ = vecAt 14 20 uVec206 := rfl
  rw [h1]; exact hPPT_even_14_20_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_14_20_raw : checkPolyL3LinB 34 ⟨14, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨14, by omega⟩ ⟨20, by omega⟩ - vecAt 14 20 uVec206 J) = true := by decide
lemma hPPT_odd_14_20 : checkPolyL3LinB 34 ⟨14, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨14, by omega⟩ ⟨20, by omega⟩ - uNum ⟨14, by omega⟩ ⟨20, by omega⟩ J) = true := by
  have h1 : uNum ⟨14, by omega⟩ ⟨20, by omega⟩ = vecAt 14 20 uVec206 := rfl
  rw [h1]; exact hPPT_odd_14_20_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_15_23_raw : checkPolyL3LinB 34 ⟨15, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨15, by omega⟩ ⟨23, by omega⟩ + vecAt 15 23 uVec218 J) = true := by decide
lemma hPPT_even_15_23 : checkPolyL3LinB 34 ⟨15, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨15, by omega⟩ ⟨23, by omega⟩ + uNum ⟨15, by omega⟩ ⟨23, by omega⟩ J) = true := by
  have h1 : uNum ⟨15, by omega⟩ ⟨23, by omega⟩ = vecAt 15 23 uVec218 := rfl
  rw [h1]; exact hPPT_even_15_23_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_15_23_raw : checkPolyL3LinB 34 ⟨15, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨15, by omega⟩ ⟨23, by omega⟩ - vecAt 15 23 uVec218 J) = true := by decide
lemma hPPT_odd_15_23 : checkPolyL3LinB 34 ⟨15, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨15, by omega⟩ ⟨23, by omega⟩ - uNum ⟨15, by omega⟩ ⟨23, by omega⟩ J) = true := by
  have h1 : uNum ⟨15, by omega⟩ ⟨23, by omega⟩ = vecAt 15 23 uVec218 := rfl
  rw [h1]; exact hPPT_odd_15_23_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_16_28_raw : checkPolyL3LinB 34 ⟨16, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨16, by omega⟩ ⟨28, by omega⟩ + vecAt 16 28 uVec230 J) = true := by decide
lemma hPPT_even_16_28 : checkPolyL3LinB 34 ⟨16, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨16, by omega⟩ ⟨28, by omega⟩ + uNum ⟨16, by omega⟩ ⟨28, by omega⟩ J) = true := by
  have h1 : uNum ⟨16, by omega⟩ ⟨28, by omega⟩ = vecAt 16 28 uVec230 := rfl
  rw [h1]; exact hPPT_even_16_28_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_16_28_raw : checkPolyL3LinB 34 ⟨16, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨16, by omega⟩ ⟨28, by omega⟩ - vecAt 16 28 uVec230 J) = true := by decide
lemma hPPT_odd_16_28 : checkPolyL3LinB 34 ⟨16, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨16, by omega⟩ ⟨28, by omega⟩ - uNum ⟨16, by omega⟩ ⟨28, by omega⟩ J) = true := by
  have h1 : uNum ⟨16, by omega⟩ ⟨28, by omega⟩ = vecAt 16 28 uVec230 := rfl
  rw [h1]; exact hPPT_odd_16_28_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_17_33_raw : checkPolyL3LinB 34 ⟨17, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨17, by omega⟩ ⟨33, by omega⟩ + vecAt 17 33 uVec242 J) = true := by decide
lemma hPPT_even_17_33 : checkPolyL3LinB 34 ⟨17, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨17, by omega⟩ ⟨33, by omega⟩ + uNum ⟨17, by omega⟩ ⟨33, by omega⟩ J) = true := by
  have h1 : uNum ⟨17, by omega⟩ ⟨33, by omega⟩ = vecAt 17 33 uVec242 := rfl
  rw [h1]; exact hPPT_even_17_33_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_17_33_raw : checkPolyL3LinB 34 ⟨17, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨17, by omega⟩ ⟨33, by omega⟩ - vecAt 17 33 uVec242 J) = true := by decide
lemma hPPT_odd_17_33 : checkPolyL3LinB 34 ⟨17, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨17, by omega⟩ ⟨33, by omega⟩ - uNum ⟨17, by omega⟩ ⟨33, by omega⟩ J) = true := by
  have h1 : uNum ⟨17, by omega⟩ ⟨33, by omega⟩ = vecAt 17 33 uVec242 := rfl
  rw [h1]; exact hPPT_odd_17_33_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_19_23_raw : checkPolyL3LinB 34 ⟨19, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨19, by omega⟩ ⟨23, by omega⟩ + vecAt 19 23 uVec254 J) = true := by decide
lemma hPPT_even_19_23 : checkPolyL3LinB 34 ⟨19, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨19, by omega⟩ ⟨23, by omega⟩ + uNum ⟨19, by omega⟩ ⟨23, by omega⟩ J) = true := by
  have h1 : uNum ⟨19, by omega⟩ ⟨23, by omega⟩ = vecAt 19 23 uVec254 := rfl
  rw [h1]; exact hPPT_even_19_23_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_19_23_raw : checkPolyL3LinB 34 ⟨19, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨19, by omega⟩ ⟨23, by omega⟩ - vecAt 19 23 uVec254 J) = true := by decide
lemma hPPT_odd_19_23 : checkPolyL3LinB 34 ⟨19, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨19, by omega⟩ ⟨23, by omega⟩ - uNum ⟨19, by omega⟩ ⟨23, by omega⟩ J) = true := by
  have h1 : uNum ⟨19, by omega⟩ ⟨23, by omega⟩ = vecAt 19 23 uVec254 := rfl
  rw [h1]; exact hPPT_odd_19_23_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_20_32_raw : checkPolyL3LinB 34 ⟨20, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨20, by omega⟩ ⟨32, by omega⟩ + vecAt 20 32 uVec266 J) = true := by decide
lemma hPPT_even_20_32 : checkPolyL3LinB 34 ⟨20, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨20, by omega⟩ ⟨32, by omega⟩ + uNum ⟨20, by omega⟩ ⟨32, by omega⟩ J) = true := by
  have h1 : uNum ⟨20, by omega⟩ ⟨32, by omega⟩ = vecAt 20 32 uVec266 := rfl
  rw [h1]; exact hPPT_even_20_32_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_20_32_raw : checkPolyL3LinB 34 ⟨20, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨20, by omega⟩ ⟨32, by omega⟩ - vecAt 20 32 uVec266 J) = true := by decide
lemma hPPT_odd_20_32 : checkPolyL3LinB 34 ⟨20, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨20, by omega⟩ ⟨32, by omega⟩ - uNum ⟨20, by omega⟩ ⟨32, by omega⟩ J) = true := by
  have h1 : uNum ⟨20, by omega⟩ ⟨32, by omega⟩ = vecAt 20 32 uVec266 := rfl
  rw [h1]; exact hPPT_odd_20_32_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_22_28_raw : checkPolyL3LinB 34 ⟨22, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨22, by omega⟩ ⟨28, by omega⟩ + vecAt 22 28 uVec278 J) = true := by decide
lemma hPPT_even_22_28 : checkPolyL3LinB 34 ⟨22, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨22, by omega⟩ ⟨28, by omega⟩ + uNum ⟨22, by omega⟩ ⟨28, by omega⟩ J) = true := by
  have h1 : uNum ⟨22, by omega⟩ ⟨28, by omega⟩ = vecAt 22 28 uVec278 := rfl
  rw [h1]; exact hPPT_even_22_28_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_22_28_raw : checkPolyL3LinB 34 ⟨22, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨22, by omega⟩ ⟨28, by omega⟩ - vecAt 22 28 uVec278 J) = true := by decide
lemma hPPT_odd_22_28 : checkPolyL3LinB 34 ⟨22, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨22, by omega⟩ ⟨28, by omega⟩ - uNum ⟨22, by omega⟩ ⟨28, by omega⟩ J) = true := by
  have h1 : uNum ⟨22, by omega⟩ ⟨28, by omega⟩ = vecAt 22 28 uVec278 := rfl
  rw [h1]; exact hPPT_odd_22_28_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_24_28_raw : checkPolyL3LinB 34 ⟨24, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨24, by omega⟩ ⟨28, by omega⟩ + vecAt 24 28 uVec290 J) = true := by decide
lemma hPPT_even_24_28 : checkPolyL3LinB 34 ⟨24, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨24, by omega⟩ ⟨28, by omega⟩ + uNum ⟨24, by omega⟩ ⟨28, by omega⟩ J) = true := by
  have h1 : uNum ⟨24, by omega⟩ ⟨28, by omega⟩ = vecAt 24 28 uVec290 := rfl
  rw [h1]; exact hPPT_even_24_28_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_24_28_raw : checkPolyL3LinB 34 ⟨24, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨24, by omega⟩ ⟨28, by omega⟩ - vecAt 24 28 uVec290 J) = true := by decide
lemma hPPT_odd_24_28 : checkPolyL3LinB 34 ⟨24, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨24, by omega⟩ ⟨28, by omega⟩ - uNum ⟨24, by omega⟩ ⟨28, by omega⟩ J) = true := by
  have h1 : uNum ⟨24, by omega⟩ ⟨28, by omega⟩ = vecAt 24 28 uVec290 := rfl
  rw [h1]; exact hPPT_odd_24_28_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_26_32_raw : checkPolyL3LinB 34 ⟨26, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨26, by omega⟩ ⟨32, by omega⟩ + vecAt 26 32 uVec302 J) = true := by decide
lemma hPPT_even_26_32 : checkPolyL3LinB 34 ⟨26, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨26, by omega⟩ ⟨32, by omega⟩ + uNum ⟨26, by omega⟩ ⟨32, by omega⟩ J) = true := by
  have h1 : uNum ⟨26, by omega⟩ ⟨32, by omega⟩ = vecAt 26 32 uVec302 := rfl
  rw [h1]; exact hPPT_even_26_32_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_26_32_raw : checkPolyL3LinB 34 ⟨26, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨26, by omega⟩ ⟨32, by omega⟩ - vecAt 26 32 uVec302 J) = true := by decide
lemma hPPT_odd_26_32 : checkPolyL3LinB 34 ⟨26, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨26, by omega⟩ ⟨32, by omega⟩ - uNum ⟨26, by omega⟩ ⟨32, by omega⟩ J) = true := by
  have h1 : uNum ⟨26, by omega⟩ ⟨32, by omega⟩ = vecAt 26 32 uVec302 := rfl
  rw [h1]; exact hPPT_odd_26_32_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_29_33_raw : checkPolyL3LinB 34 ⟨29, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨29, by omega⟩ ⟨33, by omega⟩ + vecAt 29 33 uVec314 J) = true := by decide
lemma hPPT_even_29_33 : checkPolyL3LinB 34 ⟨29, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨29, by omega⟩ ⟨33, by omega⟩ + uNum ⟨29, by omega⟩ ⟨33, by omega⟩ J) = true := by
  have h1 : uNum ⟨29, by omega⟩ ⟨33, by omega⟩ = vecAt 29 33 uVec314 := rfl
  rw [h1]; exact hPPT_even_29_33_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_29_33_raw : checkPolyL3LinB 34 ⟨29, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨29, by omega⟩ ⟨33, by omega⟩ - vecAt 29 33 uVec314 J) = true := by decide
lemma hPPT_odd_29_33 : checkPolyL3LinB 34 ⟨29, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨29, by omega⟩ ⟨33, by omega⟩ - uNum ⟨29, by omega⟩ ⟨33, by omega⟩ J) = true := by
  have h1 : uNum ⟨29, by omega⟩ ⟨33, by omega⟩ = vecAt 29 33 uVec314 := rfl
  rw [h1]; exact hPPT_odd_29_33_raw

end PIQEC.Lower.N34
