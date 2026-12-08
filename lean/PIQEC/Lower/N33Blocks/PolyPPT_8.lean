import PIQEC.Lower.N33Blocks.DataWUQ

namespace PIQEC.Lower.N33
open PIQEC.Lower PIQEC.Lower.ThreeCopy

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_0_16_raw : checkPolyL3LinB 33 ⟨0, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨16, by omega⟩] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨16, by omega⟩ + vecAt 0 16 uVec8 J) = true := by decide
lemma hPPT_even_0_16 : checkPolyL3LinB 33 ⟨0, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨16, by omega⟩] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨16, by omega⟩ + uNum ⟨0, by omega⟩ ⟨16, by omega⟩ J) = true := by
  have h1 : uNum ⟨0, by omega⟩ ⟨16, by omega⟩ = vecAt 0 16 uVec8 := rfl
  rw [h1]; exact hPPT_even_0_16_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_0_16_raw : checkPolyL3LinB 33 ⟨0, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨16, by omega⟩ - vecAt 0 16 uVec8 J) = true := by decide
lemma hPPT_odd_0_16 : checkPolyL3LinB 33 ⟨0, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨16, by omega⟩ - uNum ⟨0, by omega⟩ ⟨16, by omega⟩ J) = true := by
  have h1 : uNum ⟨0, by omega⟩ ⟨16, by omega⟩ = vecAt 0 16 uVec8 := rfl
  rw [h1]; exact hPPT_odd_0_16_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_1_7_raw : checkPolyL3LinB 33 ⟨1, by omega⟩ ⟨7, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨7, by omega⟩ + vecAt 1 7 uVec20 J) = true := by decide
lemma hPPT_even_1_7 : checkPolyL3LinB 33 ⟨1, by omega⟩ ⟨7, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨7, by omega⟩ + uNum ⟨1, by omega⟩ ⟨7, by omega⟩ J) = true := by
  have h1 : uNum ⟨1, by omega⟩ ⟨7, by omega⟩ = vecAt 1 7 uVec20 := rfl
  rw [h1]; exact hPPT_even_1_7_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_1_7_raw : checkPolyL3LinB 33 ⟨1, by omega⟩ ⟨7, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨7, by omega⟩ - vecAt 1 7 uVec20 J) = true := by decide
lemma hPPT_odd_1_7 : checkPolyL3LinB 33 ⟨1, by omega⟩ ⟨7, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨7, by omega⟩ - uNum ⟨1, by omega⟩ ⟨7, by omega⟩ J) = true := by
  have h1 : uNum ⟨1, by omega⟩ ⟨7, by omega⟩ = vecAt 1 7 uVec20 := rfl
  rw [h1]; exact hPPT_odd_1_7_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_1_31_raw : checkPolyL3LinB 33 ⟨1, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨31, by omega⟩ + vecAt 1 31 uVec32 J) = true := by decide
lemma hPPT_even_1_31 : checkPolyL3LinB 33 ⟨1, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨31, by omega⟩ + uNum ⟨1, by omega⟩ ⟨31, by omega⟩ J) = true := by
  have h1 : uNum ⟨1, by omega⟩ ⟨31, by omega⟩ = vecAt 1 31 uVec32 := rfl
  rw [h1]; exact hPPT_even_1_31_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_1_31_raw : checkPolyL3LinB 33 ⟨1, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨31, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨31, by omega⟩ - vecAt 1 31 uVec32 J) = true := by decide
lemma hPPT_odd_1_31 : checkPolyL3LinB 33 ⟨1, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨31, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨31, by omega⟩ - uNum ⟨1, by omega⟩ ⟨31, by omega⟩ J) = true := by
  have h1 : uNum ⟨1, by omega⟩ ⟨31, by omega⟩ = vecAt 1 31 uVec32 := rfl
  rw [h1]; exact hPPT_odd_1_31_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_2_22_raw : checkPolyL3LinB 33 ⟨2, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨22, by omega⟩ + vecAt 2 22 uVec44 J) = true := by decide
lemma hPPT_even_2_22 : checkPolyL3LinB 33 ⟨2, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨22, by omega⟩ + uNum ⟨2, by omega⟩ ⟨22, by omega⟩ J) = true := by
  have h1 : uNum ⟨2, by omega⟩ ⟨22, by omega⟩ = vecAt 2 22 uVec44 := rfl
  rw [h1]; exact hPPT_even_2_22_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_2_22_raw : checkPolyL3LinB 33 ⟨2, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨21, by omega⟩, ⟨23, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨22, by omega⟩ - vecAt 2 22 uVec44 J) = true := by decide
lemma hPPT_odd_2_22 : checkPolyL3LinB 33 ⟨2, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨21, by omega⟩, ⟨23, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨22, by omega⟩ - uNum ⟨2, by omega⟩ ⟨22, by omega⟩ J) = true := by
  have h1 : uNum ⟨2, by omega⟩ ⟨22, by omega⟩ = vecAt 2 22 uVec44 := rfl
  rw [h1]; exact hPPT_odd_2_22_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_3_15_raw : checkPolyL3LinB 33 ⟨3, by omega⟩ ⟨15, by omega⟩ fL3Z gL3Z [⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨15, by omega⟩ + vecAt 3 15 uVec56 J) = true := by decide
lemma hPPT_even_3_15 : checkPolyL3LinB 33 ⟨3, by omega⟩ ⟨15, by omega⟩ fL3Z gL3Z [⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨15, by omega⟩ + uNum ⟨3, by omega⟩ ⟨15, by omega⟩ J) = true := by
  have h1 : uNum ⟨3, by omega⟩ ⟨15, by omega⟩ = vecAt 3 15 uVec56 := rfl
  rw [h1]; exact hPPT_even_3_15_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_3_15_raw : checkPolyL3LinB 33 ⟨3, by omega⟩ ⟨15, by omega⟩ fL3Z gL3Z [⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨15, by omega⟩ - vecAt 3 15 uVec56 J) = true := by decide
lemma hPPT_odd_3_15 : checkPolyL3LinB 33 ⟨3, by omega⟩ ⟨15, by omega⟩ fL3Z gL3Z [⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨15, by omega⟩ - uNum ⟨3, by omega⟩ ⟨15, by omega⟩ J) = true := by
  have h1 : uNum ⟨3, by omega⟩ ⟨15, by omega⟩ = vecAt 3 15 uVec56 := rfl
  rw [h1]; exact hPPT_odd_3_15_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_4_8_raw : checkPolyL3LinB 33 ⟨4, by omega⟩ ⟨8, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨8, by omega⟩ + vecAt 4 8 uVec68 J) = true := by decide
lemma hPPT_even_4_8 : checkPolyL3LinB 33 ⟨4, by omega⟩ ⟨8, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨8, by omega⟩ + uNum ⟨4, by omega⟩ ⟨8, by omega⟩ J) = true := by
  have h1 : uNum ⟨4, by omega⟩ ⟨8, by omega⟩ = vecAt 4 8 uVec68 := rfl
  rw [h1]; exact hPPT_even_4_8_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_4_8_raw : checkPolyL3LinB 33 ⟨4, by omega⟩ ⟨8, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨8, by omega⟩ - vecAt 4 8 uVec68 J) = true := by decide
lemma hPPT_odd_4_8 : checkPolyL3LinB 33 ⟨4, by omega⟩ ⟨8, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨8, by omega⟩ - uNum ⟨4, by omega⟩ ⟨8, by omega⟩ J) = true := by
  have h1 : uNum ⟨4, by omega⟩ ⟨8, by omega⟩ = vecAt 4 8 uVec68 := rfl
  rw [h1]; exact hPPT_odd_4_8_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_4_32_raw : checkPolyL3LinB 33 ⟨4, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨32, by omega⟩ + vecAt 4 32 uVec80 J) = true := by decide
lemma hPPT_even_4_32 : checkPolyL3LinB 33 ⟨4, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨32, by omega⟩ + uNum ⟨4, by omega⟩ ⟨32, by omega⟩ J) = true := by
  have h1 : uNum ⟨4, by omega⟩ ⟨32, by omega⟩ = vecAt 4 32 uVec80 := rfl
  rw [h1]; exact hPPT_even_4_32_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_4_32_raw : checkPolyL3LinB 33 ⟨4, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨32, by omega⟩ - vecAt 4 32 uVec80 J) = true := by decide
lemma hPPT_odd_4_32 : checkPolyL3LinB 33 ⟨4, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨32, by omega⟩ - uNum ⟨4, by omega⟩ ⟨32, by omega⟩ J) = true := by
  have h1 : uNum ⟨4, by omega⟩ ⟨32, by omega⟩ = vecAt 4 32 uVec80 := rfl
  rw [h1]; exact hPPT_odd_4_32_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_5_27_raw : checkPolyL3LinB 33 ⟨5, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨27, by omega⟩ + vecAt 5 27 uVec92 J) = true := by decide
lemma hPPT_even_5_27 : checkPolyL3LinB 33 ⟨5, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨27, by omega⟩ + uNum ⟨5, by omega⟩ ⟨27, by omega⟩ J) = true := by
  have h1 : uNum ⟨5, by omega⟩ ⟨27, by omega⟩ = vecAt 5 27 uVec92 := rfl
  rw [h1]; exact hPPT_even_5_27_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_5_27_raw : checkPolyL3LinB 33 ⟨5, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨27, by omega⟩ - vecAt 5 27 uVec92 J) = true := by decide
lemma hPPT_odd_5_27 : checkPolyL3LinB 33 ⟨5, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨27, by omega⟩ - uNum ⟨5, by omega⟩ ⟨27, by omega⟩ J) = true := by
  have h1 : uNum ⟨5, by omega⟩ ⟨27, by omega⟩ = vecAt 5 27 uVec92 := rfl
  rw [h1]; exact hPPT_odd_5_27_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_6_22_raw : checkPolyL3LinB 33 ⟨6, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨22, by omega⟩ + vecAt 6 22 uVec104 J) = true := by decide
lemma hPPT_even_6_22 : checkPolyL3LinB 33 ⟨6, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨22, by omega⟩ + uNum ⟨6, by omega⟩ ⟨22, by omega⟩ J) = true := by
  have h1 : uNum ⟨6, by omega⟩ ⟨22, by omega⟩ = vecAt 6 22 uVec104 := rfl
  rw [h1]; exact hPPT_even_6_22_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_6_22_raw : checkPolyL3LinB 33 ⟨6, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨22, by omega⟩ - vecAt 6 22 uVec104 J) = true := by decide
lemma hPPT_odd_6_22 : checkPolyL3LinB 33 ⟨6, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨22, by omega⟩ - uNum ⟨6, by omega⟩ ⟨22, by omega⟩ J) = true := by
  have h1 : uNum ⟨6, by omega⟩ ⟨22, by omega⟩ = vecAt 6 22 uVec104 := rfl
  rw [h1]; exact hPPT_odd_6_22_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_7_19_raw : checkPolyL3LinB 33 ⟨7, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨19, by omega⟩ + vecAt 7 19 uVec116 J) = true := by decide
lemma hPPT_even_7_19 : checkPolyL3LinB 33 ⟨7, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨19, by omega⟩ + uNum ⟨7, by omega⟩ ⟨19, by omega⟩ J) = true := by
  have h1 : uNum ⟨7, by omega⟩ ⟨19, by omega⟩ = vecAt 7 19 uVec116 := rfl
  rw [h1]; exact hPPT_even_7_19_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_7_19_raw : checkPolyL3LinB 33 ⟨7, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨19, by omega⟩ - vecAt 7 19 uVec116 J) = true := by decide
lemma hPPT_odd_7_19 : checkPolyL3LinB 33 ⟨7, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨19, by omega⟩ - uNum ⟨7, by omega⟩ ⟨19, by omega⟩ J) = true := by
  have h1 : uNum ⟨7, by omega⟩ ⟨19, by omega⟩ = vecAt 7 19 uVec116 := rfl
  rw [h1]; exact hPPT_odd_7_19_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_8_16_raw : checkPolyL3LinB 33 ⟨8, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨16, by omega⟩ + vecAt 8 16 uVec128 J) = true := by decide
lemma hPPT_even_8_16 : checkPolyL3LinB 33 ⟨8, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨16, by omega⟩ + uNum ⟨8, by omega⟩ ⟨16, by omega⟩ J) = true := by
  have h1 : uNum ⟨8, by omega⟩ ⟨16, by omega⟩ = vecAt 8 16 uVec128 := rfl
  rw [h1]; exact hPPT_even_8_16_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_8_16_raw : checkPolyL3LinB 33 ⟨8, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨16, by omega⟩ - vecAt 8 16 uVec128 J) = true := by decide
lemma hPPT_odd_8_16 : checkPolyL3LinB 33 ⟨8, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨16, by omega⟩ - uNum ⟨8, by omega⟩ ⟨16, by omega⟩ J) = true := by
  have h1 : uNum ⟨8, by omega⟩ ⟨16, by omega⟩ = vecAt 8 16 uVec128 := rfl
  rw [h1]; exact hPPT_odd_8_16_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_9_15_raw : checkPolyL3LinB 33 ⟨9, by omega⟩ ⟨15, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨15, by omega⟩ + vecAt 9 15 uVec140 J) = true := by decide
lemma hPPT_even_9_15 : checkPolyL3LinB 33 ⟨9, by omega⟩ ⟨15, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨15, by omega⟩ + uNum ⟨9, by omega⟩ ⟨15, by omega⟩ J) = true := by
  have h1 : uNum ⟨9, by omega⟩ ⟨15, by omega⟩ = vecAt 9 15 uVec140 := rfl
  rw [h1]; exact hPPT_even_9_15_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_9_15_raw : checkPolyL3LinB 33 ⟨9, by omega⟩ ⟨15, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨15, by omega⟩ - vecAt 9 15 uVec140 J) = true := by decide
lemma hPPT_odd_9_15 : checkPolyL3LinB 33 ⟨9, by omega⟩ ⟨15, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨15, by omega⟩ - uNum ⟨9, by omega⟩ ⟨15, by omega⟩ J) = true := by
  have h1 : uNum ⟨9, by omega⟩ ⟨15, by omega⟩ = vecAt 9 15 uVec140 := rfl
  rw [h1]; exact hPPT_odd_9_15_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_10_14_raw : checkPolyL3LinB 33 ⟨10, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨14, by omega⟩ + vecAt 10 14 uVec152 J) = true := by decide
lemma hPPT_even_10_14 : checkPolyL3LinB 33 ⟨10, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨14, by omega⟩ + uNum ⟨10, by omega⟩ ⟨14, by omega⟩ J) = true := by
  have h1 : uNum ⟨10, by omega⟩ ⟨14, by omega⟩ = vecAt 10 14 uVec152 := rfl
  rw [h1]; exact hPPT_even_10_14_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_10_14_raw : checkPolyL3LinB 33 ⟨10, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨14, by omega⟩ - vecAt 10 14 uVec152 J) = true := by decide
lemma hPPT_odd_10_14 : checkPolyL3LinB 33 ⟨10, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨14, by omega⟩ - uNum ⟨10, by omega⟩ ⟨14, by omega⟩ J) = true := by
  have h1 : uNum ⟨10, by omega⟩ ⟨14, by omega⟩ = vecAt 10 14 uVec152 := rfl
  rw [h1]; exact hPPT_odd_10_14_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_11_15_raw : checkPolyL3LinB 33 ⟨11, by omega⟩ ⟨15, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨15, by omega⟩ + vecAt 11 15 uVec164 J) = true := by decide
lemma hPPT_even_11_15 : checkPolyL3LinB 33 ⟨11, by omega⟩ ⟨15, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨15, by omega⟩ + uNum ⟨11, by omega⟩ ⟨15, by omega⟩ J) = true := by
  have h1 : uNum ⟨11, by omega⟩ ⟨15, by omega⟩ = vecAt 11 15 uVec164 := rfl
  rw [h1]; exact hPPT_even_11_15_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_11_15_raw : checkPolyL3LinB 33 ⟨11, by omega⟩ ⟨15, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨15, by omega⟩ - vecAt 11 15 uVec164 J) = true := by decide
lemma hPPT_odd_11_15 : checkPolyL3LinB 33 ⟨11, by omega⟩ ⟨15, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨15, by omega⟩ - uNum ⟨11, by omega⟩ ⟨15, by omega⟩ J) = true := by
  have h1 : uNum ⟨11, by omega⟩ ⟨15, by omega⟩ = vecAt 11 15 uVec164 := rfl
  rw [h1]; exact hPPT_odd_11_15_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_12_16_raw : checkPolyL3LinB 33 ⟨12, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨16, by omega⟩ + vecAt 12 16 uVec176 J) = true := by decide
lemma hPPT_even_12_16 : checkPolyL3LinB 33 ⟨12, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨16, by omega⟩ + uNum ⟨12, by omega⟩ ⟨16, by omega⟩ J) = true := by
  have h1 : uNum ⟨12, by omega⟩ ⟨16, by omega⟩ = vecAt 12 16 uVec176 := rfl
  rw [h1]; exact hPPT_even_12_16_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_12_16_raw : checkPolyL3LinB 33 ⟨12, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨16, by omega⟩ - vecAt 12 16 uVec176 J) = true := by decide
lemma hPPT_odd_12_16 : checkPolyL3LinB 33 ⟨12, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨16, by omega⟩ - uNum ⟨12, by omega⟩ ⟨16, by omega⟩ J) = true := by
  have h1 : uNum ⟨12, by omega⟩ ⟨16, by omega⟩ = vecAt 12 16 uVec176 := rfl
  rw [h1]; exact hPPT_odd_12_16_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_13_19_raw : checkPolyL3LinB 33 ⟨13, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨13, by omega⟩ ⟨19, by omega⟩ + vecAt 13 19 uVec188 J) = true := by decide
lemma hPPT_even_13_19 : checkPolyL3LinB 33 ⟨13, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨13, by omega⟩ ⟨19, by omega⟩ + uNum ⟨13, by omega⟩ ⟨19, by omega⟩ J) = true := by
  have h1 : uNum ⟨13, by omega⟩ ⟨19, by omega⟩ = vecAt 13 19 uVec188 := rfl
  rw [h1]; exact hPPT_even_13_19_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_13_19_raw : checkPolyL3LinB 33 ⟨13, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩] (fun J => kQU * qNum J ⟨13, by omega⟩ ⟨19, by omega⟩ - vecAt 13 19 uVec188 J) = true := by decide
lemma hPPT_odd_13_19 : checkPolyL3LinB 33 ⟨13, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩] (fun J => kQU * qNum J ⟨13, by omega⟩ ⟨19, by omega⟩ - uNum ⟨13, by omega⟩ ⟨19, by omega⟩ J) = true := by
  have h1 : uNum ⟨13, by omega⟩ ⟨19, by omega⟩ = vecAt 13 19 uVec188 := rfl
  rw [h1]; exact hPPT_odd_13_19_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_14_22_raw : checkPolyL3LinB 33 ⟨14, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨14, by omega⟩ ⟨22, by omega⟩ + vecAt 14 22 uVec200 J) = true := by decide
lemma hPPT_even_14_22 : checkPolyL3LinB 33 ⟨14, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨14, by omega⟩ ⟨22, by omega⟩ + uNum ⟨14, by omega⟩ ⟨22, by omega⟩ J) = true := by
  have h1 : uNum ⟨14, by omega⟩ ⟨22, by omega⟩ = vecAt 14 22 uVec200 := rfl
  rw [h1]; exact hPPT_even_14_22_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_14_22_raw : checkPolyL3LinB 33 ⟨14, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨14, by omega⟩ ⟨22, by omega⟩ - vecAt 14 22 uVec200 J) = true := by decide
lemma hPPT_odd_14_22 : checkPolyL3LinB 33 ⟨14, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨14, by omega⟩ ⟨22, by omega⟩ - uNum ⟨14, by omega⟩ ⟨22, by omega⟩ J) = true := by
  have h1 : uNum ⟨14, by omega⟩ ⟨22, by omega⟩ = vecAt 14 22 uVec200 := rfl
  rw [h1]; exact hPPT_odd_14_22_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_15_27_raw : checkPolyL3LinB 33 ⟨15, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨15, by omega⟩ ⟨27, by omega⟩ + vecAt 15 27 uVec212 J) = true := by decide
lemma hPPT_even_15_27 : checkPolyL3LinB 33 ⟨15, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨15, by omega⟩ ⟨27, by omega⟩ + uNum ⟨15, by omega⟩ ⟨27, by omega⟩ J) = true := by
  have h1 : uNum ⟨15, by omega⟩ ⟨27, by omega⟩ = vecAt 15 27 uVec212 := rfl
  rw [h1]; exact hPPT_even_15_27_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_15_27_raw : checkPolyL3LinB 33 ⟨15, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨15, by omega⟩ ⟨27, by omega⟩ - vecAt 15 27 uVec212 J) = true := by decide
lemma hPPT_odd_15_27 : checkPolyL3LinB 33 ⟨15, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨15, by omega⟩ ⟨27, by omega⟩ - uNum ⟨15, by omega⟩ ⟨27, by omega⟩ J) = true := by
  have h1 : uNum ⟨15, by omega⟩ ⟨27, by omega⟩ = vecAt 15 27 uVec212 := rfl
  rw [h1]; exact hPPT_odd_15_27_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_16_32_raw : checkPolyL3LinB 33 ⟨16, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨16, by omega⟩ ⟨32, by omega⟩ + vecAt 16 32 uVec224 J) = true := by decide
lemma hPPT_even_16_32 : checkPolyL3LinB 33 ⟨16, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨16, by omega⟩ ⟨32, by omega⟩ + uNum ⟨16, by omega⟩ ⟨32, by omega⟩ J) = true := by
  have h1 : uNum ⟨16, by omega⟩ ⟨32, by omega⟩ = vecAt 16 32 uVec224 := rfl
  rw [h1]; exact hPPT_even_16_32_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_16_32_raw : checkPolyL3LinB 33 ⟨16, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨16, by omega⟩ ⟨32, by omega⟩ - vecAt 16 32 uVec224 J) = true := by decide
lemma hPPT_odd_16_32 : checkPolyL3LinB 33 ⟨16, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨16, by omega⟩ ⟨32, by omega⟩ - uNum ⟨16, by omega⟩ ⟨32, by omega⟩ J) = true := by
  have h1 : uNum ⟨16, by omega⟩ ⟨32, by omega⟩ = vecAt 16 32 uVec224 := rfl
  rw [h1]; exact hPPT_odd_16_32_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_18_22_raw : checkPolyL3LinB 33 ⟨18, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨18, by omega⟩ ⟨22, by omega⟩ + vecAt 18 22 uVec236 J) = true := by decide
lemma hPPT_even_18_22 : checkPolyL3LinB 33 ⟨18, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨18, by omega⟩ ⟨22, by omega⟩ + uNum ⟨18, by omega⟩ ⟨22, by omega⟩ J) = true := by
  have h1 : uNum ⟨18, by omega⟩ ⟨22, by omega⟩ = vecAt 18 22 uVec236 := rfl
  rw [h1]; exact hPPT_even_18_22_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_18_22_raw : checkPolyL3LinB 33 ⟨18, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨18, by omega⟩ ⟨22, by omega⟩ - vecAt 18 22 uVec236 J) = true := by decide
lemma hPPT_odd_18_22 : checkPolyL3LinB 33 ⟨18, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨18, by omega⟩ ⟨22, by omega⟩ - uNum ⟨18, by omega⟩ ⟨22, by omega⟩ J) = true := by
  have h1 : uNum ⟨18, by omega⟩ ⟨22, by omega⟩ = vecAt 18 22 uVec236 := rfl
  rw [h1]; exact hPPT_odd_18_22_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_19_31_raw : checkPolyL3LinB 33 ⟨19, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨19, by omega⟩ ⟨31, by omega⟩ + vecAt 19 31 uVec248 J) = true := by decide
lemma hPPT_even_19_31 : checkPolyL3LinB 33 ⟨19, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨19, by omega⟩ ⟨31, by omega⟩ + uNum ⟨19, by omega⟩ ⟨31, by omega⟩ J) = true := by
  have h1 : uNum ⟨19, by omega⟩ ⟨31, by omega⟩ = vecAt 19 31 uVec248 := rfl
  rw [h1]; exact hPPT_even_19_31_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_19_31_raw : checkPolyL3LinB 33 ⟨19, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨19, by omega⟩ ⟨31, by omega⟩ - vecAt 19 31 uVec248 J) = true := by decide
lemma hPPT_odd_19_31 : checkPolyL3LinB 33 ⟨19, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨19, by omega⟩ ⟨31, by omega⟩ - uNum ⟨19, by omega⟩ ⟨31, by omega⟩ J) = true := by
  have h1 : uNum ⟨19, by omega⟩ ⟨31, by omega⟩ = vecAt 19 31 uVec248 := rfl
  rw [h1]; exact hPPT_odd_19_31_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_21_27_raw : checkPolyL3LinB 33 ⟨21, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨21, by omega⟩ ⟨27, by omega⟩ + vecAt 21 27 uVec260 J) = true := by decide
lemma hPPT_even_21_27 : checkPolyL3LinB 33 ⟨21, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨21, by omega⟩ ⟨27, by omega⟩ + uNum ⟨21, by omega⟩ ⟨27, by omega⟩ J) = true := by
  have h1 : uNum ⟨21, by omega⟩ ⟨27, by omega⟩ = vecAt 21 27 uVec260 := rfl
  rw [h1]; exact hPPT_even_21_27_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_21_27_raw : checkPolyL3LinB 33 ⟨21, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨21, by omega⟩ ⟨27, by omega⟩ - vecAt 21 27 uVec260 J) = true := by decide
lemma hPPT_odd_21_27 : checkPolyL3LinB 33 ⟨21, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨21, by omega⟩ ⟨27, by omega⟩ - uNum ⟨21, by omega⟩ ⟨27, by omega⟩ J) = true := by
  have h1 : uNum ⟨21, by omega⟩ ⟨27, by omega⟩ = vecAt 21 27 uVec260 := rfl
  rw [h1]; exact hPPT_odd_21_27_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_23_27_raw : checkPolyL3LinB 33 ⟨23, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨23, by omega⟩ ⟨27, by omega⟩ + vecAt 23 27 uVec272 J) = true := by decide
lemma hPPT_even_23_27 : checkPolyL3LinB 33 ⟨23, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨23, by omega⟩ ⟨27, by omega⟩ + uNum ⟨23, by omega⟩ ⟨27, by omega⟩ J) = true := by
  have h1 : uNum ⟨23, by omega⟩ ⟨27, by omega⟩ = vecAt 23 27 uVec272 := rfl
  rw [h1]; exact hPPT_even_23_27_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_23_27_raw : checkPolyL3LinB 33 ⟨23, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨23, by omega⟩ ⟨27, by omega⟩ - vecAt 23 27 uVec272 J) = true := by decide
lemma hPPT_odd_23_27 : checkPolyL3LinB 33 ⟨23, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨23, by omega⟩ ⟨27, by omega⟩ - uNum ⟨23, by omega⟩ ⟨27, by omega⟩ J) = true := by
  have h1 : uNum ⟨23, by omega⟩ ⟨27, by omega⟩ = vecAt 23 27 uVec272 := rfl
  rw [h1]; exact hPPT_odd_23_27_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_25_31_raw : checkPolyL3LinB 33 ⟨25, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨25, by omega⟩ ⟨31, by omega⟩ + vecAt 25 31 uVec284 J) = true := by decide
lemma hPPT_even_25_31 : checkPolyL3LinB 33 ⟨25, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨25, by omega⟩ ⟨31, by omega⟩ + uNum ⟨25, by omega⟩ ⟨31, by omega⟩ J) = true := by
  have h1 : uNum ⟨25, by omega⟩ ⟨31, by omega⟩ = vecAt 25 31 uVec284 := rfl
  rw [h1]; exact hPPT_even_25_31_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_25_31_raw : checkPolyL3LinB 33 ⟨25, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨25, by omega⟩ ⟨31, by omega⟩ - vecAt 25 31 uVec284 J) = true := by decide
lemma hPPT_odd_25_31 : checkPolyL3LinB 33 ⟨25, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨25, by omega⟩ ⟨31, by omega⟩ - uNum ⟨25, by omega⟩ ⟨31, by omega⟩ J) = true := by
  have h1 : uNum ⟨25, by omega⟩ ⟨31, by omega⟩ = vecAt 25 31 uVec284 := rfl
  rw [h1]; exact hPPT_odd_25_31_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_28_32_raw : checkPolyL3LinB 33 ⟨28, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨28, by omega⟩ ⟨32, by omega⟩ + vecAt 28 32 uVec296 J) = true := by decide
lemma hPPT_even_28_32 : checkPolyL3LinB 33 ⟨28, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨28, by omega⟩ ⟨32, by omega⟩ + uNum ⟨28, by omega⟩ ⟨32, by omega⟩ J) = true := by
  have h1 : uNum ⟨28, by omega⟩ ⟨32, by omega⟩ = vecAt 28 32 uVec296 := rfl
  rw [h1]; exact hPPT_even_28_32_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_28_32_raw : checkPolyL3LinB 33 ⟨28, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨28, by omega⟩ ⟨32, by omega⟩ - vecAt 28 32 uVec296 J) = true := by decide
lemma hPPT_odd_28_32 : checkPolyL3LinB 33 ⟨28, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨28, by omega⟩ ⟨32, by omega⟩ - uNum ⟨28, by omega⟩ ⟨32, by omega⟩ J) = true := by
  have h1 : uNum ⟨28, by omega⟩ ⟨32, by omega⟩ = vecAt 28 32 uVec296 := rfl
  rw [h1]; exact hPPT_odd_28_32_raw

end PIQEC.Lower.N33
