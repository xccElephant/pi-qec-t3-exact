import PIQEC.Lower.N33Blocks.DataWUQ

namespace PIQEC.Lower.N33
open PIQEC.Lower PIQEC.Lower.ThreeCopy

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_0_8_raw : checkPolyL3LinB 33 ⟨0, by omega⟩ ⟨8, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨8, by omega⟩ + vecAt 0 8 uVec4 J) = true := by decide
lemma hPPT_even_0_8 : checkPolyL3LinB 33 ⟨0, by omega⟩ ⟨8, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨8, by omega⟩ + uNum ⟨0, by omega⟩ ⟨8, by omega⟩ J) = true := by
  have h1 : uNum ⟨0, by omega⟩ ⟨8, by omega⟩ = vecAt 0 8 uVec4 := rfl
  rw [h1]; exact hPPT_even_0_8_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_0_8_raw : checkPolyL3LinB 33 ⟨0, by omega⟩ ⟨8, by omega⟩ fL3Z gL3Z [] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨8, by omega⟩ - vecAt 0 8 uVec4 J) = true := by decide
lemma hPPT_odd_0_8 : checkPolyL3LinB 33 ⟨0, by omega⟩ ⟨8, by omega⟩ fL3Z gL3Z [] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨8, by omega⟩ - uNum ⟨0, by omega⟩ ⟨8, by omega⟩ J) = true := by
  have h1 : uNum ⟨0, by omega⟩ ⟨8, by omega⟩ = vecAt 0 8 uVec4 := rfl
  rw [h1]; exact hPPT_odd_0_8_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_0_32_raw : checkPolyL3LinB 33 ⟨0, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨32, by omega⟩] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨32, by omega⟩ + vecAt 0 32 uVec16 J) = true := by decide
lemma hPPT_even_0_32 : checkPolyL3LinB 33 ⟨0, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨32, by omega⟩] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨32, by omega⟩ + uNum ⟨0, by omega⟩ ⟨32, by omega⟩ J) = true := by
  have h1 : uNum ⟨0, by omega⟩ ⟨32, by omega⟩ = vecAt 0 32 uVec16 := rfl
  rw [h1]; exact hPPT_even_0_32_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_0_32_raw : checkPolyL3LinB 33 ⟨0, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨32, by omega⟩ - vecAt 0 32 uVec16 J) = true := by decide
lemma hPPT_odd_0_32 : checkPolyL3LinB 33 ⟨0, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨32, by omega⟩ - uNum ⟨0, by omega⟩ ⟨32, by omega⟩ J) = true := by
  have h1 : uNum ⟨0, by omega⟩ ⟨32, by omega⟩ = vecAt 0 32 uVec16 := rfl
  rw [h1]; exact hPPT_odd_0_32_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_1_23_raw : checkPolyL3LinB 33 ⟨1, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨22, by omega⟩, ⟨24, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨23, by omega⟩ + vecAt 1 23 uVec28 J) = true := by decide
lemma hPPT_even_1_23 : checkPolyL3LinB 33 ⟨1, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨22, by omega⟩, ⟨24, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨23, by omega⟩ + uNum ⟨1, by omega⟩ ⟨23, by omega⟩ J) = true := by
  have h1 : uNum ⟨1, by omega⟩ ⟨23, by omega⟩ = vecAt 1 23 uVec28 := rfl
  rw [h1]; exact hPPT_even_1_23_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_1_23_raw : checkPolyL3LinB 33 ⟨1, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨23, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨23, by omega⟩ - vecAt 1 23 uVec28 J) = true := by decide
lemma hPPT_odd_1_23 : checkPolyL3LinB 33 ⟨1, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨23, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨23, by omega⟩ - uNum ⟨1, by omega⟩ ⟨23, by omega⟩ J) = true := by
  have h1 : uNum ⟨1, by omega⟩ ⟨23, by omega⟩ = vecAt 1 23 uVec28 := rfl
  rw [h1]; exact hPPT_odd_1_23_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_2_14_raw : checkPolyL3LinB 33 ⟨2, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨14, by omega⟩ + vecAt 2 14 uVec40 J) = true := by decide
lemma hPPT_even_2_14 : checkPolyL3LinB 33 ⟨2, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨14, by omega⟩ + uNum ⟨2, by omega⟩ ⟨14, by omega⟩ J) = true := by
  have h1 : uNum ⟨2, by omega⟩ ⟨14, by omega⟩ = vecAt 2 14 uVec40 := rfl
  rw [h1]; exact hPPT_even_2_14_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_2_14_raw : checkPolyL3LinB 33 ⟨2, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [⟨13, by omega⟩, ⟨15, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨14, by omega⟩ - vecAt 2 14 uVec40 J) = true := by decide
lemma hPPT_odd_2_14 : checkPolyL3LinB 33 ⟨2, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [⟨13, by omega⟩, ⟨15, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨14, by omega⟩ - uNum ⟨2, by omega⟩ ⟨14, by omega⟩ J) = true := by
  have h1 : uNum ⟨2, by omega⟩ ⟨14, by omega⟩ = vecAt 2 14 uVec40 := rfl
  rw [h1]; exact hPPT_odd_2_14_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_3_7_raw : checkPolyL3LinB 33 ⟨3, by omega⟩ ⟨7, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨7, by omega⟩ + vecAt 3 7 uVec52 J) = true := by decide
lemma hPPT_even_3_7 : checkPolyL3LinB 33 ⟨3, by omega⟩ ⟨7, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨7, by omega⟩ + uNum ⟨3, by omega⟩ ⟨7, by omega⟩ J) = true := by
  have h1 : uNum ⟨3, by omega⟩ ⟨7, by omega⟩ = vecAt 3 7 uVec52 := rfl
  rw [h1]; exact hPPT_even_3_7_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_3_7_raw : checkPolyL3LinB 33 ⟨3, by omega⟩ ⟨7, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨7, by omega⟩ - vecAt 3 7 uVec52 J) = true := by decide
lemma hPPT_odd_3_7 : checkPolyL3LinB 33 ⟨3, by omega⟩ ⟨7, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨7, by omega⟩ - uNum ⟨3, by omega⟩ ⟨7, by omega⟩ J) = true := by
  have h1 : uNum ⟨3, by omega⟩ ⟨7, by omega⟩ = vecAt 3 7 uVec52 := rfl
  rw [h1]; exact hPPT_odd_3_7_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_3_31_raw : checkPolyL3LinB 33 ⟨3, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨31, by omega⟩ + vecAt 3 31 uVec64 J) = true := by decide
lemma hPPT_even_3_31 : checkPolyL3LinB 33 ⟨3, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨31, by omega⟩ + uNum ⟨3, by omega⟩ ⟨31, by omega⟩ J) = true := by
  have h1 : uNum ⟨3, by omega⟩ ⟨31, by omega⟩ = vecAt 3 31 uVec64 := rfl
  rw [h1]; exact hPPT_even_3_31_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_3_31_raw : checkPolyL3LinB 33 ⟨3, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨31, by omega⟩ - vecAt 3 31 uVec64 J) = true := by decide
lemma hPPT_odd_3_31 : checkPolyL3LinB 33 ⟨3, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨31, by omega⟩ - uNum ⟨3, by omega⟩ ⟨31, by omega⟩ J) = true := by
  have h1 : uNum ⟨3, by omega⟩ ⟨31, by omega⟩ = vecAt 3 31 uVec64 := rfl
  rw [h1]; exact hPPT_odd_3_31_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_4_24_raw : checkPolyL3LinB 33 ⟨4, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨24, by omega⟩ + vecAt 4 24 uVec76 J) = true := by decide
lemma hPPT_even_4_24 : checkPolyL3LinB 33 ⟨4, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨24, by omega⟩ + uNum ⟨4, by omega⟩ ⟨24, by omega⟩ J) = true := by
  have h1 : uNum ⟨4, by omega⟩ ⟨24, by omega⟩ = vecAt 4 24 uVec76 := rfl
  rw [h1]; exact hPPT_even_4_24_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_4_24_raw : checkPolyL3LinB 33 ⟨4, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨24, by omega⟩ - vecAt 4 24 uVec76 J) = true := by decide
lemma hPPT_odd_4_24 : checkPolyL3LinB 33 ⟨4, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨24, by omega⟩ - uNum ⟨4, by omega⟩ ⟨24, by omega⟩ J) = true := by
  have h1 : uNum ⟨4, by omega⟩ ⟨24, by omega⟩ = vecAt 4 24 uVec76 := rfl
  rw [h1]; exact hPPT_odd_4_24_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_5_19_raw : checkPolyL3LinB 33 ⟨5, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨19, by omega⟩ + vecAt 5 19 uVec88 J) = true := by decide
lemma hPPT_even_5_19 : checkPolyL3LinB 33 ⟨5, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨19, by omega⟩ + uNum ⟨5, by omega⟩ ⟨19, by omega⟩ J) = true := by
  have h1 : uNum ⟨5, by omega⟩ ⟨19, by omega⟩ = vecAt 5 19 uVec88 := rfl
  rw [h1]; exact hPPT_even_5_19_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_5_19_raw : checkPolyL3LinB 33 ⟨5, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨19, by omega⟩ - vecAt 5 19 uVec88 J) = true := by decide
lemma hPPT_odd_5_19 : checkPolyL3LinB 33 ⟨5, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨19, by omega⟩ - uNum ⟨5, by omega⟩ ⟨19, by omega⟩ J) = true := by
  have h1 : uNum ⟨5, by omega⟩ ⟨19, by omega⟩ = vecAt 5 19 uVec88 := rfl
  rw [h1]; exact hPPT_odd_5_19_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_6_14_raw : checkPolyL3LinB 33 ⟨6, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨14, by omega⟩ + vecAt 6 14 uVec100 J) = true := by decide
lemma hPPT_even_6_14 : checkPolyL3LinB 33 ⟨6, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨14, by omega⟩ + uNum ⟨6, by omega⟩ ⟨14, by omega⟩ J) = true := by
  have h1 : uNum ⟨6, by omega⟩ ⟨14, by omega⟩ = vecAt 6 14 uVec100 := rfl
  rw [h1]; exact hPPT_even_6_14_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_6_14_raw : checkPolyL3LinB 33 ⟨6, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨14, by omega⟩ - vecAt 6 14 uVec100 J) = true := by decide
lemma hPPT_odd_6_14 : checkPolyL3LinB 33 ⟨6, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨14, by omega⟩ - uNum ⟨6, by omega⟩ ⟨14, by omega⟩ J) = true := by
  have h1 : uNum ⟨6, by omega⟩ ⟨14, by omega⟩ = vecAt 6 14 uVec100 := rfl
  rw [h1]; exact hPPT_odd_6_14_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_7_11_raw : checkPolyL3LinB 33 ⟨7, by omega⟩ ⟨11, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨11, by omega⟩ + vecAt 7 11 uVec112 J) = true := by decide
lemma hPPT_even_7_11 : checkPolyL3LinB 33 ⟨7, by omega⟩ ⟨11, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨11, by omega⟩ + uNum ⟨7, by omega⟩ ⟨11, by omega⟩ J) = true := by
  have h1 : uNum ⟨7, by omega⟩ ⟨11, by omega⟩ = vecAt 7 11 uVec112 := rfl
  rw [h1]; exact hPPT_even_7_11_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_7_11_raw : checkPolyL3LinB 33 ⟨7, by omega⟩ ⟨11, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨11, by omega⟩ - vecAt 7 11 uVec112 J) = true := by decide
lemma hPPT_odd_7_11 : checkPolyL3LinB 33 ⟨7, by omega⟩ ⟨11, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨11, by omega⟩ - uNum ⟨7, by omega⟩ ⟨11, by omega⟩ J) = true := by
  have h1 : uNum ⟨7, by omega⟩ ⟨11, by omega⟩ = vecAt 7 11 uVec112 := rfl
  rw [h1]; exact hPPT_odd_7_11_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_8_8_raw : checkPolyL3LinB 33 ⟨8, by omega⟩ ⟨8, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨8, by omega⟩ + vecAt 8 8 uVec124 J) = true := by decide
lemma hPPT_even_8_8 : checkPolyL3LinB 33 ⟨8, by omega⟩ ⟨8, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨8, by omega⟩ + uNum ⟨8, by omega⟩ ⟨8, by omega⟩ J) = true := by
  have h1 : uNum ⟨8, by omega⟩ ⟨8, by omega⟩ = vecAt 8 8 uVec124 := rfl
  rw [h1]; exact hPPT_even_8_8_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_8_8_raw : checkPolyL3LinB 33 ⟨8, by omega⟩ ⟨8, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨8, by omega⟩ - vecAt 8 8 uVec124 J) = true := by decide
lemma hPPT_odd_8_8 : checkPolyL3LinB 33 ⟨8, by omega⟩ ⟨8, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨8, by omega⟩ - uNum ⟨8, by omega⟩ ⟨8, by omega⟩ J) = true := by
  have h1 : uNum ⟨8, by omega⟩ ⟨8, by omega⟩ = vecAt 8 8 uVec124 := rfl
  rw [h1]; exact hPPT_odd_8_8_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_8_32_raw : checkPolyL3LinB 33 ⟨8, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨32, by omega⟩ + vecAt 8 32 uVec136 J) = true := by decide
lemma hPPT_even_8_32 : checkPolyL3LinB 33 ⟨8, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨32, by omega⟩ + uNum ⟨8, by omega⟩ ⟨32, by omega⟩ J) = true := by
  have h1 : uNum ⟨8, by omega⟩ ⟨32, by omega⟩ = vecAt 8 32 uVec136 := rfl
  rw [h1]; exact hPPT_even_8_32_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_8_32_raw : checkPolyL3LinB 33 ⟨8, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨32, by omega⟩ - vecAt 8 32 uVec136 J) = true := by decide
lemma hPPT_odd_8_32 : checkPolyL3LinB 33 ⟨8, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨32, by omega⟩ - uNum ⟨8, by omega⟩ ⟨32, by omega⟩ J) = true := by
  have h1 : uNum ⟨8, by omega⟩ ⟨32, by omega⟩ = vecAt 8 32 uVec136 := rfl
  rw [h1]; exact hPPT_odd_8_32_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_9_31_raw : checkPolyL3LinB 33 ⟨9, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨31, by omega⟩ + vecAt 9 31 uVec148 J) = true := by decide
lemma hPPT_even_9_31 : checkPolyL3LinB 33 ⟨9, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨31, by omega⟩ + uNum ⟨9, by omega⟩ ⟨31, by omega⟩ J) = true := by
  have h1 : uNum ⟨9, by omega⟩ ⟨31, by omega⟩ = vecAt 9 31 uVec148 := rfl
  rw [h1]; exact hPPT_even_9_31_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_9_31_raw : checkPolyL3LinB 33 ⟨9, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨31, by omega⟩ - vecAt 9 31 uVec148 J) = true := by decide
lemma hPPT_odd_9_31 : checkPolyL3LinB 33 ⟨9, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨31, by omega⟩ - uNum ⟨9, by omega⟩ ⟨31, by omega⟩ J) = true := by
  have h1 : uNum ⟨9, by omega⟩ ⟨31, by omega⟩ = vecAt 9 31 uVec148 := rfl
  rw [h1]; exact hPPT_odd_9_31_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_10_30_raw : checkPolyL3LinB 33 ⟨10, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨30, by omega⟩ + vecAt 10 30 uVec160 J) = true := by decide
lemma hPPT_even_10_30 : checkPolyL3LinB 33 ⟨10, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨30, by omega⟩ + uNum ⟨10, by omega⟩ ⟨30, by omega⟩ J) = true := by
  have h1 : uNum ⟨10, by omega⟩ ⟨30, by omega⟩ = vecAt 10 30 uVec160 := rfl
  rw [h1]; exact hPPT_even_10_30_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_10_30_raw : checkPolyL3LinB 33 ⟨10, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨30, by omega⟩ - vecAt 10 30 uVec160 J) = true := by decide
lemma hPPT_odd_10_30 : checkPolyL3LinB 33 ⟨10, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨30, by omega⟩ - uNum ⟨10, by omega⟩ ⟨30, by omega⟩ J) = true := by
  have h1 : uNum ⟨10, by omega⟩ ⟨30, by omega⟩ = vecAt 10 30 uVec160 := rfl
  rw [h1]; exact hPPT_odd_10_30_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_11_31_raw : checkPolyL3LinB 33 ⟨11, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨31, by omega⟩ + vecAt 11 31 uVec172 J) = true := by decide
lemma hPPT_even_11_31 : checkPolyL3LinB 33 ⟨11, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨31, by omega⟩ + uNum ⟨11, by omega⟩ ⟨31, by omega⟩ J) = true := by
  have h1 : uNum ⟨11, by omega⟩ ⟨31, by omega⟩ = vecAt 11 31 uVec172 := rfl
  rw [h1]; exact hPPT_even_11_31_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_11_31_raw : checkPolyL3LinB 33 ⟨11, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨31, by omega⟩ - vecAt 11 31 uVec172 J) = true := by decide
lemma hPPT_odd_11_31 : checkPolyL3LinB 33 ⟨11, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨31, by omega⟩ - uNum ⟨11, by omega⟩ ⟨31, by omega⟩ J) = true := by
  have h1 : uNum ⟨11, by omega⟩ ⟨31, by omega⟩ = vecAt 11 31 uVec172 := rfl
  rw [h1]; exact hPPT_odd_11_31_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_12_32_raw : checkPolyL3LinB 33 ⟨12, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨32, by omega⟩ + vecAt 12 32 uVec184 J) = true := by decide
lemma hPPT_even_12_32 : checkPolyL3LinB 33 ⟨12, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨32, by omega⟩ + uNum ⟨12, by omega⟩ ⟨32, by omega⟩ J) = true := by
  have h1 : uNum ⟨12, by omega⟩ ⟨32, by omega⟩ = vecAt 12 32 uVec184 := rfl
  rw [h1]; exact hPPT_even_12_32_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_12_32_raw : checkPolyL3LinB 33 ⟨12, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨32, by omega⟩ - vecAt 12 32 uVec184 J) = true := by decide
lemma hPPT_odd_12_32 : checkPolyL3LinB 33 ⟨12, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨32, by omega⟩ - uNum ⟨12, by omega⟩ ⟨32, by omega⟩ J) = true := by
  have h1 : uNum ⟨12, by omega⟩ ⟨32, by omega⟩ = vecAt 12 32 uVec184 := rfl
  rw [h1]; exact hPPT_odd_12_32_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_14_14_raw : checkPolyL3LinB 33 ⟨14, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩] (fun J => kQU * qNum J ⟨14, by omega⟩ ⟨14, by omega⟩ + vecAt 14 14 uVec196 J) = true := by decide
lemma hPPT_even_14_14 : checkPolyL3LinB 33 ⟨14, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩] (fun J => kQU * qNum J ⟨14, by omega⟩ ⟨14, by omega⟩ + uNum ⟨14, by omega⟩ ⟨14, by omega⟩ J) = true := by
  have h1 : uNum ⟨14, by omega⟩ ⟨14, by omega⟩ = vecAt 14 14 uVec196 := rfl
  rw [h1]; exact hPPT_even_14_14_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_14_14_raw : checkPolyL3LinB 33 ⟨14, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩] (fun J => kQU * qNum J ⟨14, by omega⟩ ⟨14, by omega⟩ - vecAt 14 14 uVec196 J) = true := by decide
lemma hPPT_odd_14_14 : checkPolyL3LinB 33 ⟨14, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩] (fun J => kQU * qNum J ⟨14, by omega⟩ ⟨14, by omega⟩ - uNum ⟨14, by omega⟩ ⟨14, by omega⟩ J) = true := by
  have h1 : uNum ⟨14, by omega⟩ ⟨14, by omega⟩ = vecAt 14 14 uVec196 := rfl
  rw [h1]; exact hPPT_odd_14_14_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_15_19_raw : checkPolyL3LinB 33 ⟨15, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨15, by omega⟩ ⟨19, by omega⟩ + vecAt 15 19 uVec208 J) = true := by decide
lemma hPPT_even_15_19 : checkPolyL3LinB 33 ⟨15, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨15, by omega⟩ ⟨19, by omega⟩ + uNum ⟨15, by omega⟩ ⟨19, by omega⟩ J) = true := by
  have h1 : uNum ⟨15, by omega⟩ ⟨19, by omega⟩ = vecAt 15 19 uVec208 := rfl
  rw [h1]; exact hPPT_even_15_19_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_15_19_raw : checkPolyL3LinB 33 ⟨15, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨15, by omega⟩ ⟨19, by omega⟩ - vecAt 15 19 uVec208 J) = true := by decide
lemma hPPT_odd_15_19 : checkPolyL3LinB 33 ⟨15, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨15, by omega⟩ ⟨19, by omega⟩ - uNum ⟨15, by omega⟩ ⟨19, by omega⟩ J) = true := by
  have h1 : uNum ⟨15, by omega⟩ ⟨19, by omega⟩ = vecAt 15 19 uVec208 := rfl
  rw [h1]; exact hPPT_odd_15_19_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_16_24_raw : checkPolyL3LinB 33 ⟨16, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨16, by omega⟩ ⟨24, by omega⟩ + vecAt 16 24 uVec220 J) = true := by decide
lemma hPPT_even_16_24 : checkPolyL3LinB 33 ⟨16, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨16, by omega⟩ ⟨24, by omega⟩ + uNum ⟨16, by omega⟩ ⟨24, by omega⟩ J) = true := by
  have h1 : uNum ⟨16, by omega⟩ ⟨24, by omega⟩ = vecAt 16 24 uVec220 := rfl
  rw [h1]; exact hPPT_even_16_24_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_16_24_raw : checkPolyL3LinB 33 ⟨16, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨16, by omega⟩ ⟨24, by omega⟩ - vecAt 16 24 uVec220 J) = true := by decide
lemma hPPT_odd_16_24 : checkPolyL3LinB 33 ⟨16, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨16, by omega⟩ ⟨24, by omega⟩ - uNum ⟨16, by omega⟩ ⟨24, by omega⟩ J) = true := by
  have h1 : uNum ⟨16, by omega⟩ ⟨24, by omega⟩ = vecAt 16 24 uVec220 := rfl
  rw [h1]; exact hPPT_odd_16_24_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_17_31_raw : checkPolyL3LinB 33 ⟨17, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨17, by omega⟩ ⟨31, by omega⟩ + vecAt 17 31 uVec232 J) = true := by decide
lemma hPPT_even_17_31 : checkPolyL3LinB 33 ⟨17, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨17, by omega⟩ ⟨31, by omega⟩ + uNum ⟨17, by omega⟩ ⟨31, by omega⟩ J) = true := by
  have h1 : uNum ⟨17, by omega⟩ ⟨31, by omega⟩ = vecAt 17 31 uVec232 := rfl
  rw [h1]; exact hPPT_even_17_31_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_17_31_raw : checkPolyL3LinB 33 ⟨17, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨17, by omega⟩ ⟨31, by omega⟩ - vecAt 17 31 uVec232 J) = true := by decide
lemma hPPT_odd_17_31 : checkPolyL3LinB 33 ⟨17, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨17, by omega⟩ ⟨31, by omega⟩ - uNum ⟨17, by omega⟩ ⟨31, by omega⟩ J) = true := by
  have h1 : uNum ⟨17, by omega⟩ ⟨31, by omega⟩ = vecAt 17 31 uVec232 := rfl
  rw [h1]; exact hPPT_odd_17_31_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_19_23_raw : checkPolyL3LinB 33 ⟨19, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨19, by omega⟩ ⟨23, by omega⟩ + vecAt 19 23 uVec244 J) = true := by decide
lemma hPPT_even_19_23 : checkPolyL3LinB 33 ⟨19, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨19, by omega⟩ ⟨23, by omega⟩ + uNum ⟨19, by omega⟩ ⟨23, by omega⟩ J) = true := by
  have h1 : uNum ⟨19, by omega⟩ ⟨23, by omega⟩ = vecAt 19 23 uVec244 := rfl
  rw [h1]; exact hPPT_even_19_23_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_19_23_raw : checkPolyL3LinB 33 ⟨19, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨19, by omega⟩ ⟨23, by omega⟩ - vecAt 19 23 uVec244 J) = true := by decide
lemma hPPT_odd_19_23 : checkPolyL3LinB 33 ⟨19, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨19, by omega⟩ ⟨23, by omega⟩ - uNum ⟨19, by omega⟩ ⟨23, by omega⟩ J) = true := by
  have h1 : uNum ⟨19, by omega⟩ ⟨23, by omega⟩ = vecAt 19 23 uVec244 := rfl
  rw [h1]; exact hPPT_odd_19_23_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_20_32_raw : checkPolyL3LinB 33 ⟨20, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨20, by omega⟩ ⟨32, by omega⟩ + vecAt 20 32 uVec256 J) = true := by decide
lemma hPPT_even_20_32 : checkPolyL3LinB 33 ⟨20, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨20, by omega⟩ ⟨32, by omega⟩ + uNum ⟨20, by omega⟩ ⟨32, by omega⟩ J) = true := by
  have h1 : uNum ⟨20, by omega⟩ ⟨32, by omega⟩ = vecAt 20 32 uVec256 := rfl
  rw [h1]; exact hPPT_even_20_32_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_20_32_raw : checkPolyL3LinB 33 ⟨20, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨20, by omega⟩ ⟨32, by omega⟩ - vecAt 20 32 uVec256 J) = true := by decide
lemma hPPT_odd_20_32 : checkPolyL3LinB 33 ⟨20, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨20, by omega⟩ ⟨32, by omega⟩ - uNum ⟨20, by omega⟩ ⟨32, by omega⟩ J) = true := by
  have h1 : uNum ⟨20, by omega⟩ ⟨32, by omega⟩ = vecAt 20 32 uVec256 := rfl
  rw [h1]; exact hPPT_odd_20_32_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_22_30_raw : checkPolyL3LinB 33 ⟨22, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨22, by omega⟩ ⟨30, by omega⟩ + vecAt 22 30 uVec268 J) = true := by decide
lemma hPPT_even_22_30 : checkPolyL3LinB 33 ⟨22, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨22, by omega⟩ ⟨30, by omega⟩ + uNum ⟨22, by omega⟩ ⟨30, by omega⟩ J) = true := by
  have h1 : uNum ⟨22, by omega⟩ ⟨30, by omega⟩ = vecAt 22 30 uVec268 := rfl
  rw [h1]; exact hPPT_even_22_30_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_22_30_raw : checkPolyL3LinB 33 ⟨22, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨22, by omega⟩ ⟨30, by omega⟩ - vecAt 22 30 uVec268 J) = true := by decide
lemma hPPT_odd_22_30 : checkPolyL3LinB 33 ⟨22, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨22, by omega⟩ ⟨30, by omega⟩ - uNum ⟨22, by omega⟩ ⟨30, by omega⟩ J) = true := by
  have h1 : uNum ⟨22, by omega⟩ ⟨30, by omega⟩ = vecAt 22 30 uVec268 := rfl
  rw [h1]; exact hPPT_odd_22_30_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_24_32_raw : checkPolyL3LinB 33 ⟨24, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨24, by omega⟩ ⟨32, by omega⟩ + vecAt 24 32 uVec280 J) = true := by decide
lemma hPPT_even_24_32 : checkPolyL3LinB 33 ⟨24, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨24, by omega⟩ ⟨32, by omega⟩ + uNum ⟨24, by omega⟩ ⟨32, by omega⟩ J) = true := by
  have h1 : uNum ⟨24, by omega⟩ ⟨32, by omega⟩ = vecAt 24 32 uVec280 := rfl
  rw [h1]; exact hPPT_even_24_32_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_24_32_raw : checkPolyL3LinB 33 ⟨24, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨24, by omega⟩ ⟨32, by omega⟩ - vecAt 24 32 uVec280 J) = true := by decide
lemma hPPT_odd_24_32 : checkPolyL3LinB 33 ⟨24, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨24, by omega⟩ ⟨32, by omega⟩ - uNum ⟨24, by omega⟩ ⟨32, by omega⟩ J) = true := by
  have h1 : uNum ⟨24, by omega⟩ ⟨32, by omega⟩ = vecAt 24 32 uVec280 := rfl
  rw [h1]; exact hPPT_odd_24_32_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_27_31_raw : checkPolyL3LinB 33 ⟨27, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨27, by omega⟩ ⟨31, by omega⟩ + vecAt 27 31 uVec292 J) = true := by decide
lemma hPPT_even_27_31 : checkPolyL3LinB 33 ⟨27, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨27, by omega⟩ ⟨31, by omega⟩ + uNum ⟨27, by omega⟩ ⟨31, by omega⟩ J) = true := by
  have h1 : uNum ⟨27, by omega⟩ ⟨31, by omega⟩ = vecAt 27 31 uVec292 := rfl
  rw [h1]; exact hPPT_even_27_31_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_27_31_raw : checkPolyL3LinB 33 ⟨27, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨27, by omega⟩ ⟨31, by omega⟩ - vecAt 27 31 uVec292 J) = true := by decide
lemma hPPT_odd_27_31 : checkPolyL3LinB 33 ⟨27, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨27, by omega⟩ ⟨31, by omega⟩ - uNum ⟨27, by omega⟩ ⟨31, by omega⟩ J) = true := by
  have h1 : uNum ⟨27, by omega⟩ ⟨31, by omega⟩ = vecAt 27 31 uVec292 := rfl
  rw [h1]; exact hPPT_odd_27_31_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_32_32_raw : checkPolyL3LinB 33 ⟨32, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨32, by omega⟩ ⟨32, by omega⟩ + vecAt 32 32 uVec304 J) = true := by decide
lemma hPPT_even_32_32 : checkPolyL3LinB 33 ⟨32, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨32, by omega⟩ ⟨32, by omega⟩ + uNum ⟨32, by omega⟩ ⟨32, by omega⟩ J) = true := by
  have h1 : uNum ⟨32, by omega⟩ ⟨32, by omega⟩ = vecAt 32 32 uVec304 := rfl
  rw [h1]; exact hPPT_even_32_32_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_32_32_raw : checkPolyL3LinB 33 ⟨32, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨32, by omega⟩ ⟨32, by omega⟩ - vecAt 32 32 uVec304 J) = true := by decide
lemma hPPT_odd_32_32 : checkPolyL3LinB 33 ⟨32, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨32, by omega⟩ ⟨32, by omega⟩ - uNum ⟨32, by omega⟩ ⟨32, by omega⟩ J) = true := by
  have h1 : uNum ⟨32, by omega⟩ ⟨32, by omega⟩ = vecAt 32 32 uVec304 := rfl
  rw [h1]; exact hPPT_odd_32_32_raw

end PIQEC.Lower.N33
