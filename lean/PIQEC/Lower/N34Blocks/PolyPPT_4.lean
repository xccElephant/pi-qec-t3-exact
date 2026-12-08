import PIQEC.Lower.N34Blocks.DataWUQ

namespace PIQEC.Lower.N34
open PIQEC.Lower PIQEC.Lower.ThreeCopy

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_0_8_raw : checkPolyL3LinB 34 ⟨0, by omega⟩ ⟨8, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨8, by omega⟩ + vecAt 0 8 uVec4 J) = true := by decide
lemma hPPT_even_0_8 : checkPolyL3LinB 34 ⟨0, by omega⟩ ⟨8, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨8, by omega⟩ + uNum ⟨0, by omega⟩ ⟨8, by omega⟩ J) = true := by
  have h1 : uNum ⟨0, by omega⟩ ⟨8, by omega⟩ = vecAt 0 8 uVec4 := rfl
  rw [h1]; exact hPPT_even_0_8_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_0_8_raw : checkPolyL3LinB 34 ⟨0, by omega⟩ ⟨8, by omega⟩ fL3Z gL3Z [] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨8, by omega⟩ - vecAt 0 8 uVec4 J) = true := by decide
lemma hPPT_odd_0_8 : checkPolyL3LinB 34 ⟨0, by omega⟩ ⟨8, by omega⟩ fL3Z gL3Z [] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨8, by omega⟩ - uNum ⟨0, by omega⟩ ⟨8, by omega⟩ J) = true := by
  have h1 : uNum ⟨0, by omega⟩ ⟨8, by omega⟩ = vecAt 0 8 uVec4 := rfl
  rw [h1]; exact hPPT_odd_0_8_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_0_32_raw : checkPolyL3LinB 34 ⟨0, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨32, by omega⟩] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨32, by omega⟩ + vecAt 0 32 uVec16 J) = true := by decide
lemma hPPT_even_0_32 : checkPolyL3LinB 34 ⟨0, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨32, by omega⟩] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨32, by omega⟩ + uNum ⟨0, by omega⟩ ⟨32, by omega⟩ J) = true := by
  have h1 : uNum ⟨0, by omega⟩ ⟨32, by omega⟩ = vecAt 0 32 uVec16 := rfl
  rw [h1]; exact hPPT_even_0_32_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_0_32_raw : checkPolyL3LinB 34 ⟨0, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨32, by omega⟩ - vecAt 0 32 uVec16 J) = true := by decide
lemma hPPT_odd_0_32 : checkPolyL3LinB 34 ⟨0, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨32, by omega⟩ - uNum ⟨0, by omega⟩ ⟨32, by omega⟩ J) = true := by
  have h1 : uNum ⟨0, by omega⟩ ⟨32, by omega⟩ = vecAt 0 32 uVec16 := rfl
  rw [h1]; exact hPPT_odd_0_32_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_1_21_raw : checkPolyL3LinB 34 ⟨1, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨20, by omega⟩, ⟨22, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨21, by omega⟩ + vecAt 1 21 uVec28 J) = true := by decide
lemma hPPT_even_1_21 : checkPolyL3LinB 34 ⟨1, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨20, by omega⟩, ⟨22, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨21, by omega⟩ + uNum ⟨1, by omega⟩ ⟨21, by omega⟩ J) = true := by
  have h1 : uNum ⟨1, by omega⟩ ⟨21, by omega⟩ = vecAt 1 21 uVec28 := rfl
  rw [h1]; exact hPPT_even_1_21_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_1_21_raw : checkPolyL3LinB 34 ⟨1, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨21, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨21, by omega⟩ - vecAt 1 21 uVec28 J) = true := by decide
lemma hPPT_odd_1_21 : checkPolyL3LinB 34 ⟨1, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨21, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨21, by omega⟩ - uNum ⟨1, by omega⟩ ⟨21, by omega⟩ J) = true := by
  have h1 : uNum ⟨1, by omega⟩ ⟨21, by omega⟩ = vecAt 1 21 uVec28 := rfl
  rw [h1]; exact hPPT_odd_1_21_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_2_12_raw : checkPolyL3LinB 34 ⟨2, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨12, by omega⟩ + vecAt 2 12 uVec40 J) = true := by decide
lemma hPPT_even_2_12 : checkPolyL3LinB 34 ⟨2, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨12, by omega⟩ + uNum ⟨2, by omega⟩ ⟨12, by omega⟩ J) = true := by
  have h1 : uNum ⟨2, by omega⟩ ⟨12, by omega⟩ = vecAt 2 12 uVec40 := rfl
  rw [h1]; exact hPPT_even_2_12_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_2_12_raw : checkPolyL3LinB 34 ⟨2, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩, ⟨13, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨12, by omega⟩ - vecAt 2 12 uVec40 J) = true := by decide
lemma hPPT_odd_2_12 : checkPolyL3LinB 34 ⟨2, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩, ⟨13, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨12, by omega⟩ - uNum ⟨2, by omega⟩ ⟨12, by omega⟩ J) = true := by
  have h1 : uNum ⟨2, by omega⟩ ⟨12, by omega⟩ = vecAt 2 12 uVec40 := rfl
  rw [h1]; exact hPPT_odd_2_12_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_3_3_raw : checkPolyL3LinB 34 ⟨3, by omega⟩ ⟨3, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨3, by omega⟩ + vecAt 3 3 uVec52 J) = true := by decide
lemma hPPT_even_3_3 : checkPolyL3LinB 34 ⟨3, by omega⟩ ⟨3, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨3, by omega⟩ + uNum ⟨3, by omega⟩ ⟨3, by omega⟩ J) = true := by
  have h1 : uNum ⟨3, by omega⟩ ⟨3, by omega⟩ = vecAt 3 3 uVec52 := rfl
  rw [h1]; exact hPPT_even_3_3_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_3_3_raw : checkPolyL3LinB 34 ⟨3, by omega⟩ ⟨3, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨3, by omega⟩ - vecAt 3 3 uVec52 J) = true := by decide
lemma hPPT_odd_3_3 : checkPolyL3LinB 34 ⟨3, by omega⟩ ⟨3, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨3, by omega⟩ - uNum ⟨3, by omega⟩ ⟨3, by omega⟩ J) = true := by
  have h1 : uNum ⟨3, by omega⟩ ⟨3, by omega⟩ = vecAt 3 3 uVec52 := rfl
  rw [h1]; exact hPPT_odd_3_3_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_3_27_raw : checkPolyL3LinB 34 ⟨3, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨27, by omega⟩ + vecAt 3 27 uVec64 J) = true := by decide
lemma hPPT_even_3_27 : checkPolyL3LinB 34 ⟨3, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨27, by omega⟩ + uNum ⟨3, by omega⟩ ⟨27, by omega⟩ J) = true := by
  have h1 : uNum ⟨3, by omega⟩ ⟨27, by omega⟩ = vecAt 3 27 uVec64 := rfl
  rw [h1]; exact hPPT_even_3_27_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_3_27_raw : checkPolyL3LinB 34 ⟨3, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨27, by omega⟩ - vecAt 3 27 uVec64 J) = true := by decide
lemma hPPT_odd_3_27 : checkPolyL3LinB 34 ⟨3, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨27, by omega⟩ - uNum ⟨3, by omega⟩ ⟨27, by omega⟩ J) = true := by
  have h1 : uNum ⟨3, by omega⟩ ⟨27, by omega⟩ = vecAt 3 27 uVec64 := rfl
  rw [h1]; exact hPPT_odd_3_27_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_4_20_raw : checkPolyL3LinB 34 ⟨4, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨20, by omega⟩ + vecAt 4 20 uVec76 J) = true := by decide
lemma hPPT_even_4_20 : checkPolyL3LinB 34 ⟨4, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨20, by omega⟩ + uNum ⟨4, by omega⟩ ⟨20, by omega⟩ J) = true := by
  have h1 : uNum ⟨4, by omega⟩ ⟨20, by omega⟩ = vecAt 4 20 uVec76 := rfl
  rw [h1]; exact hPPT_even_4_20_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_4_20_raw : checkPolyL3LinB 34 ⟨4, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨20, by omega⟩ - vecAt 4 20 uVec76 J) = true := by decide
lemma hPPT_odd_4_20 : checkPolyL3LinB 34 ⟨4, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨20, by omega⟩ - uNum ⟨4, by omega⟩ ⟨20, by omega⟩ J) = true := by
  have h1 : uNum ⟨4, by omega⟩ ⟨20, by omega⟩ = vecAt 4 20 uVec76 := rfl
  rw [h1]; exact hPPT_odd_4_20_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_5_13_raw : checkPolyL3LinB 34 ⟨5, by omega⟩ ⟨13, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨13, by omega⟩ + vecAt 5 13 uVec88 J) = true := by decide
lemma hPPT_even_5_13 : checkPolyL3LinB 34 ⟨5, by omega⟩ ⟨13, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨13, by omega⟩ + uNum ⟨5, by omega⟩ ⟨13, by omega⟩ J) = true := by
  have h1 : uNum ⟨5, by omega⟩ ⟨13, by omega⟩ = vecAt 5 13 uVec88 := rfl
  rw [h1]; exact hPPT_even_5_13_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_5_13_raw : checkPolyL3LinB 34 ⟨5, by omega⟩ ⟨13, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨13, by omega⟩ - vecAt 5 13 uVec88 J) = true := by decide
lemma hPPT_odd_5_13 : checkPolyL3LinB 34 ⟨5, by omega⟩ ⟨13, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨13, by omega⟩ - uNum ⟨5, by omega⟩ ⟨13, by omega⟩ J) = true := by
  have h1 : uNum ⟨5, by omega⟩ ⟨13, by omega⟩ = vecAt 5 13 uVec88 := rfl
  rw [h1]; exact hPPT_odd_5_13_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_6_8_raw : checkPolyL3LinB 34 ⟨6, by omega⟩ ⟨8, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨8, by omega⟩ + vecAt 6 8 uVec100 J) = true := by decide
lemma hPPT_even_6_8 : checkPolyL3LinB 34 ⟨6, by omega⟩ ⟨8, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨8, by omega⟩ + uNum ⟨6, by omega⟩ ⟨8, by omega⟩ J) = true := by
  have h1 : uNum ⟨6, by omega⟩ ⟨8, by omega⟩ = vecAt 6 8 uVec100 := rfl
  rw [h1]; exact hPPT_even_6_8_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_6_8_raw : checkPolyL3LinB 34 ⟨6, by omega⟩ ⟨8, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨8, by omega⟩ - vecAt 6 8 uVec100 J) = true := by decide
lemma hPPT_odd_6_8 : checkPolyL3LinB 34 ⟨6, by omega⟩ ⟨8, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨8, by omega⟩ - uNum ⟨6, by omega⟩ ⟨8, by omega⟩ J) = true := by
  have h1 : uNum ⟨6, by omega⟩ ⟨8, by omega⟩ = vecAt 6 8 uVec100 := rfl
  rw [h1]; exact hPPT_odd_6_8_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_6_32_raw : checkPolyL3LinB 34 ⟨6, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨32, by omega⟩ + vecAt 6 32 uVec112 J) = true := by decide
lemma hPPT_even_6_32 : checkPolyL3LinB 34 ⟨6, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨32, by omega⟩ + uNum ⟨6, by omega⟩ ⟨32, by omega⟩ J) = true := by
  have h1 : uNum ⟨6, by omega⟩ ⟨32, by omega⟩ = vecAt 6 32 uVec112 := rfl
  rw [h1]; exact hPPT_even_6_32_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_6_32_raw : checkPolyL3LinB 34 ⟨6, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨32, by omega⟩ - vecAt 6 32 uVec112 J) = true := by decide
lemma hPPT_odd_6_32 : checkPolyL3LinB 34 ⟨6, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨32, by omega⟩ - uNum ⟨6, by omega⟩ ⟨32, by omega⟩ J) = true := by
  have h1 : uNum ⟨6, by omega⟩ ⟨32, by omega⟩ = vecAt 6 32 uVec112 := rfl
  rw [h1]; exact hPPT_odd_6_32_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_7_27_raw : checkPolyL3LinB 34 ⟨7, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨27, by omega⟩ + vecAt 7 27 uVec124 J) = true := by decide
lemma hPPT_even_7_27 : checkPolyL3LinB 34 ⟨7, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨27, by omega⟩ + uNum ⟨7, by omega⟩ ⟨27, by omega⟩ J) = true := by
  have h1 : uNum ⟨7, by omega⟩ ⟨27, by omega⟩ = vecAt 7 27 uVec124 := rfl
  rw [h1]; exact hPPT_even_7_27_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_7_27_raw : checkPolyL3LinB 34 ⟨7, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨27, by omega⟩ - vecAt 7 27 uVec124 J) = true := by decide
lemma hPPT_odd_7_27 : checkPolyL3LinB 34 ⟨7, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨27, by omega⟩ - uNum ⟨7, by omega⟩ ⟨27, by omega⟩ J) = true := by
  have h1 : uNum ⟨7, by omega⟩ ⟨27, by omega⟩ = vecAt 7 27 uVec124 := rfl
  rw [h1]; exact hPPT_odd_7_27_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_8_24_raw : checkPolyL3LinB 34 ⟨8, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨24, by omega⟩ + vecAt 8 24 uVec136 J) = true := by decide
lemma hPPT_even_8_24 : checkPolyL3LinB 34 ⟨8, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨24, by omega⟩ + uNum ⟨8, by omega⟩ ⟨24, by omega⟩ J) = true := by
  have h1 : uNum ⟨8, by omega⟩ ⟨24, by omega⟩ = vecAt 8 24 uVec136 := rfl
  rw [h1]; exact hPPT_even_8_24_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_8_24_raw : checkPolyL3LinB 34 ⟨8, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨24, by omega⟩ - vecAt 8 24 uVec136 J) = true := by decide
lemma hPPT_odd_8_24 : checkPolyL3LinB 34 ⟨8, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨24, by omega⟩ - uNum ⟨8, by omega⟩ ⟨24, by omega⟩ J) = true := by
  have h1 : uNum ⟨8, by omega⟩ ⟨24, by omega⟩ = vecAt 8 24 uVec136 := rfl
  rw [h1]; exact hPPT_odd_8_24_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_9_21_raw : checkPolyL3LinB 34 ⟨9, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨21, by omega⟩ + vecAt 9 21 uVec148 J) = true := by decide
lemma hPPT_even_9_21 : checkPolyL3LinB 34 ⟨9, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨21, by omega⟩ + uNum ⟨9, by omega⟩ ⟨21, by omega⟩ J) = true := by
  have h1 : uNum ⟨9, by omega⟩ ⟨21, by omega⟩ = vecAt 9 21 uVec148 := rfl
  rw [h1]; exact hPPT_even_9_21_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_9_21_raw : checkPolyL3LinB 34 ⟨9, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨21, by omega⟩ - vecAt 9 21 uVec148 J) = true := by decide
lemma hPPT_odd_9_21 : checkPolyL3LinB 34 ⟨9, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨21, by omega⟩ - uNum ⟨9, by omega⟩ ⟨21, by omega⟩ J) = true := by
  have h1 : uNum ⟨9, by omega⟩ ⟨21, by omega⟩ = vecAt 9 21 uVec148 := rfl
  rw [h1]; exact hPPT_odd_9_21_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_10_20_raw : checkPolyL3LinB 34 ⟨10, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨20, by omega⟩ + vecAt 10 20 uVec160 J) = true := by decide
lemma hPPT_even_10_20 : checkPolyL3LinB 34 ⟨10, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨20, by omega⟩ + uNum ⟨10, by omega⟩ ⟨20, by omega⟩ J) = true := by
  have h1 : uNum ⟨10, by omega⟩ ⟨20, by omega⟩ = vecAt 10 20 uVec160 := rfl
  rw [h1]; exact hPPT_even_10_20_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_10_20_raw : checkPolyL3LinB 34 ⟨10, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨20, by omega⟩ - vecAt 10 20 uVec160 J) = true := by decide
lemma hPPT_odd_10_20 : checkPolyL3LinB 34 ⟨10, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨20, by omega⟩ - uNum ⟨10, by omega⟩ ⟨20, by omega⟩ J) = true := by
  have h1 : uNum ⟨10, by omega⟩ ⟨20, by omega⟩ = vecAt 10 20 uVec160 := rfl
  rw [h1]; exact hPPT_odd_10_20_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_11_19_raw : checkPolyL3LinB 34 ⟨11, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨19, by omega⟩ + vecAt 11 19 uVec172 J) = true := by decide
lemma hPPT_even_11_19 : checkPolyL3LinB 34 ⟨11, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨19, by omega⟩ + uNum ⟨11, by omega⟩ ⟨19, by omega⟩ J) = true := by
  have h1 : uNum ⟨11, by omega⟩ ⟨19, by omega⟩ = vecAt 11 19 uVec172 := rfl
  rw [h1]; exact hPPT_even_11_19_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_11_19_raw : checkPolyL3LinB 34 ⟨11, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨19, by omega⟩ - vecAt 11 19 uVec172 J) = true := by decide
lemma hPPT_odd_11_19 : checkPolyL3LinB 34 ⟨11, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨19, by omega⟩ - uNum ⟨11, by omega⟩ ⟨19, by omega⟩ J) = true := by
  have h1 : uNum ⟨11, by omega⟩ ⟨19, by omega⟩ = vecAt 11 19 uVec172 := rfl
  rw [h1]; exact hPPT_odd_11_19_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_12_20_raw : checkPolyL3LinB 34 ⟨12, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨20, by omega⟩ + vecAt 12 20 uVec184 J) = true := by decide
lemma hPPT_even_12_20 : checkPolyL3LinB 34 ⟨12, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨20, by omega⟩ + uNum ⟨12, by omega⟩ ⟨20, by omega⟩ J) = true := by
  have h1 : uNum ⟨12, by omega⟩ ⟨20, by omega⟩ = vecAt 12 20 uVec184 := rfl
  rw [h1]; exact hPPT_even_12_20_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_12_20_raw : checkPolyL3LinB 34 ⟨12, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨20, by omega⟩ - vecAt 12 20 uVec184 J) = true := by decide
lemma hPPT_odd_12_20 : checkPolyL3LinB 34 ⟨12, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨20, by omega⟩ - uNum ⟨12, by omega⟩ ⟨20, by omega⟩ J) = true := by
  have h1 : uNum ⟨12, by omega⟩ ⟨20, by omega⟩ = vecAt 12 20 uVec184 := rfl
  rw [h1]; exact hPPT_odd_12_20_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_13_21_raw : checkPolyL3LinB 34 ⟨13, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨13, by omega⟩ ⟨21, by omega⟩ + vecAt 13 21 uVec196 J) = true := by decide
lemma hPPT_even_13_21 : checkPolyL3LinB 34 ⟨13, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨13, by omega⟩ ⟨21, by omega⟩ + uNum ⟨13, by omega⟩ ⟨21, by omega⟩ J) = true := by
  have h1 : uNum ⟨13, by omega⟩ ⟨21, by omega⟩ = vecAt 13 21 uVec196 := rfl
  rw [h1]; exact hPPT_even_13_21_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_13_21_raw : checkPolyL3LinB 34 ⟨13, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨13, by omega⟩ ⟨21, by omega⟩ - vecAt 13 21 uVec196 J) = true := by decide
lemma hPPT_odd_13_21 : checkPolyL3LinB 34 ⟨13, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨13, by omega⟩ ⟨21, by omega⟩ - uNum ⟨13, by omega⟩ ⟨21, by omega⟩ J) = true := by
  have h1 : uNum ⟨13, by omega⟩ ⟨21, by omega⟩ = vecAt 13 21 uVec196 := rfl
  rw [h1]; exact hPPT_odd_13_21_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_14_24_raw : checkPolyL3LinB 34 ⟨14, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨14, by omega⟩ ⟨24, by omega⟩ + vecAt 14 24 uVec208 J) = true := by decide
lemma hPPT_even_14_24 : checkPolyL3LinB 34 ⟨14, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨14, by omega⟩ ⟨24, by omega⟩ + uNum ⟨14, by omega⟩ ⟨24, by omega⟩ J) = true := by
  have h1 : uNum ⟨14, by omega⟩ ⟨24, by omega⟩ = vecAt 14 24 uVec208 := rfl
  rw [h1]; exact hPPT_even_14_24_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_14_24_raw : checkPolyL3LinB 34 ⟨14, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨14, by omega⟩ ⟨24, by omega⟩ - vecAt 14 24 uVec208 J) = true := by decide
lemma hPPT_odd_14_24 : checkPolyL3LinB 34 ⟨14, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨14, by omega⟩ ⟨24, by omega⟩ - uNum ⟨14, by omega⟩ ⟨24, by omega⟩ J) = true := by
  have h1 : uNum ⟨14, by omega⟩ ⟨24, by omega⟩ = vecAt 14 24 uVec208 := rfl
  rw [h1]; exact hPPT_odd_14_24_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_15_27_raw : checkPolyL3LinB 34 ⟨15, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨15, by omega⟩ ⟨27, by omega⟩ + vecAt 15 27 uVec220 J) = true := by decide
lemma hPPT_even_15_27 : checkPolyL3LinB 34 ⟨15, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨15, by omega⟩ ⟨27, by omega⟩ + uNum ⟨15, by omega⟩ ⟨27, by omega⟩ J) = true := by
  have h1 : uNum ⟨15, by omega⟩ ⟨27, by omega⟩ = vecAt 15 27 uVec220 := rfl
  rw [h1]; exact hPPT_even_15_27_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_15_27_raw : checkPolyL3LinB 34 ⟨15, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨15, by omega⟩ ⟨27, by omega⟩ - vecAt 15 27 uVec220 J) = true := by decide
lemma hPPT_odd_15_27 : checkPolyL3LinB 34 ⟨15, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨15, by omega⟩ ⟨27, by omega⟩ - uNum ⟨15, by omega⟩ ⟨27, by omega⟩ J) = true := by
  have h1 : uNum ⟨15, by omega⟩ ⟨27, by omega⟩ = vecAt 15 27 uVec220 := rfl
  rw [h1]; exact hPPT_odd_15_27_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_16_32_raw : checkPolyL3LinB 34 ⟨16, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨16, by omega⟩ ⟨32, by omega⟩ + vecAt 16 32 uVec232 J) = true := by decide
lemma hPPT_even_16_32 : checkPolyL3LinB 34 ⟨16, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨16, by omega⟩ ⟨32, by omega⟩ + uNum ⟨16, by omega⟩ ⟨32, by omega⟩ J) = true := by
  have h1 : uNum ⟨16, by omega⟩ ⟨32, by omega⟩ = vecAt 16 32 uVec232 := rfl
  rw [h1]; exact hPPT_even_16_32_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_16_32_raw : checkPolyL3LinB 34 ⟨16, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨16, by omega⟩ ⟨32, by omega⟩ - vecAt 16 32 uVec232 J) = true := by decide
lemma hPPT_odd_16_32 : checkPolyL3LinB 34 ⟨16, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨16, by omega⟩ ⟨32, by omega⟩ - uNum ⟨16, by omega⟩ ⟨32, by omega⟩ J) = true := by
  have h1 : uNum ⟨16, by omega⟩ ⟨32, by omega⟩ = vecAt 16 32 uVec232 := rfl
  rw [h1]; exact hPPT_odd_16_32_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_18_20_raw : checkPolyL3LinB 34 ⟨18, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨18, by omega⟩ ⟨20, by omega⟩ + vecAt 18 20 uVec244 J) = true := by decide
lemma hPPT_even_18_20 : checkPolyL3LinB 34 ⟨18, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨18, by omega⟩ ⟨20, by omega⟩ + uNum ⟨18, by omega⟩ ⟨20, by omega⟩ J) = true := by
  have h1 : uNum ⟨18, by omega⟩ ⟨20, by omega⟩ = vecAt 18 20 uVec244 := rfl
  rw [h1]; exact hPPT_even_18_20_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_18_20_raw : checkPolyL3LinB 34 ⟨18, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨18, by omega⟩ ⟨20, by omega⟩ - vecAt 18 20 uVec244 J) = true := by decide
lemma hPPT_odd_18_20 : checkPolyL3LinB 34 ⟨18, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨18, by omega⟩ ⟨20, by omega⟩ - uNum ⟨18, by omega⟩ ⟨20, by omega⟩ J) = true := by
  have h1 : uNum ⟨18, by omega⟩ ⟨20, by omega⟩ = vecAt 18 20 uVec244 := rfl
  rw [h1]; exact hPPT_odd_18_20_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_19_27_raw : checkPolyL3LinB 34 ⟨19, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨19, by omega⟩ ⟨27, by omega⟩ + vecAt 19 27 uVec256 J) = true := by decide
lemma hPPT_even_19_27 : checkPolyL3LinB 34 ⟨19, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨19, by omega⟩ ⟨27, by omega⟩ + uNum ⟨19, by omega⟩ ⟨27, by omega⟩ J) = true := by
  have h1 : uNum ⟨19, by omega⟩ ⟨27, by omega⟩ = vecAt 19 27 uVec256 := rfl
  rw [h1]; exact hPPT_even_19_27_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_19_27_raw : checkPolyL3LinB 34 ⟨19, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨19, by omega⟩ ⟨27, by omega⟩ - vecAt 19 27 uVec256 J) = true := by decide
lemma hPPT_odd_19_27 : checkPolyL3LinB 34 ⟨19, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨19, by omega⟩ ⟨27, by omega⟩ - uNum ⟨19, by omega⟩ ⟨27, by omega⟩ J) = true := by
  have h1 : uNum ⟨19, by omega⟩ ⟨27, by omega⟩ = vecAt 19 27 uVec256 := rfl
  rw [h1]; exact hPPT_odd_19_27_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_21_21_raw : checkPolyL3LinB 34 ⟨21, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨21, by omega⟩ ⟨21, by omega⟩ + vecAt 21 21 uVec268 J) = true := by decide
lemma hPPT_even_21_21 : checkPolyL3LinB 34 ⟨21, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨21, by omega⟩ ⟨21, by omega⟩ + uNum ⟨21, by omega⟩ ⟨21, by omega⟩ J) = true := by
  have h1 : uNum ⟨21, by omega⟩ ⟨21, by omega⟩ = vecAt 21 21 uVec268 := rfl
  rw [h1]; exact hPPT_even_21_21_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_21_21_raw : checkPolyL3LinB 34 ⟨21, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨21, by omega⟩ ⟨21, by omega⟩ - vecAt 21 21 uVec268 J) = true := by decide
lemma hPPT_odd_21_21 : checkPolyL3LinB 34 ⟨21, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨21, by omega⟩ ⟨21, by omega⟩ - uNum ⟨21, by omega⟩ ⟨21, by omega⟩ J) = true := by
  have h1 : uNum ⟨21, by omega⟩ ⟨21, by omega⟩ = vecAt 21 21 uVec268 := rfl
  rw [h1]; exact hPPT_odd_21_21_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_22_32_raw : checkPolyL3LinB 34 ⟨22, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨22, by omega⟩ ⟨32, by omega⟩ + vecAt 22 32 uVec280 J) = true := by decide
lemma hPPT_even_22_32 : checkPolyL3LinB 34 ⟨22, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨22, by omega⟩ ⟨32, by omega⟩ + uNum ⟨22, by omega⟩ ⟨32, by omega⟩ J) = true := by
  have h1 : uNum ⟨22, by omega⟩ ⟨32, by omega⟩ = vecAt 22 32 uVec280 := rfl
  rw [h1]; exact hPPT_even_22_32_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_22_32_raw : checkPolyL3LinB 34 ⟨22, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨22, by omega⟩ ⟨32, by omega⟩ - vecAt 22 32 uVec280 J) = true := by decide
lemma hPPT_odd_22_32 : checkPolyL3LinB 34 ⟨22, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨22, by omega⟩ ⟨32, by omega⟩ - uNum ⟨22, by omega⟩ ⟨32, by omega⟩ J) = true := by
  have h1 : uNum ⟨22, by omega⟩ ⟨32, by omega⟩ = vecAt 22 32 uVec280 := rfl
  rw [h1]; exact hPPT_odd_22_32_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_24_32_raw : checkPolyL3LinB 34 ⟨24, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨24, by omega⟩ ⟨32, by omega⟩ + vecAt 24 32 uVec292 J) = true := by decide
lemma hPPT_even_24_32 : checkPolyL3LinB 34 ⟨24, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨24, by omega⟩ ⟨32, by omega⟩ + uNum ⟨24, by omega⟩ ⟨32, by omega⟩ J) = true := by
  have h1 : uNum ⟨24, by omega⟩ ⟨32, by omega⟩ = vecAt 24 32 uVec292 := rfl
  rw [h1]; exact hPPT_even_24_32_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_24_32_raw : checkPolyL3LinB 34 ⟨24, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨24, by omega⟩ ⟨32, by omega⟩ - vecAt 24 32 uVec292 J) = true := by decide
lemma hPPT_odd_24_32 : checkPolyL3LinB 34 ⟨24, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨24, by omega⟩ ⟨32, by omega⟩ - uNum ⟨24, by omega⟩ ⟨32, by omega⟩ J) = true := by
  have h1 : uNum ⟨24, by omega⟩ ⟨32, by omega⟩ = vecAt 24 32 uVec292 := rfl
  rw [h1]; exact hPPT_odd_24_32_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_27_27_raw : checkPolyL3LinB 34 ⟨27, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨27, by omega⟩ ⟨27, by omega⟩ + vecAt 27 27 uVec304 J) = true := by decide
lemma hPPT_even_27_27 : checkPolyL3LinB 34 ⟨27, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨27, by omega⟩ ⟨27, by omega⟩ + uNum ⟨27, by omega⟩ ⟨27, by omega⟩ J) = true := by
  have h1 : uNum ⟨27, by omega⟩ ⟨27, by omega⟩ = vecAt 27 27 uVec304 := rfl
  rw [h1]; exact hPPT_even_27_27_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_27_27_raw : checkPolyL3LinB 34 ⟨27, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨27, by omega⟩ ⟨27, by omega⟩ - vecAt 27 27 uVec304 J) = true := by decide
lemma hPPT_odd_27_27 : checkPolyL3LinB 34 ⟨27, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨27, by omega⟩ ⟨27, by omega⟩ - uNum ⟨27, by omega⟩ ⟨27, by omega⟩ J) = true := by
  have h1 : uNum ⟨27, by omega⟩ ⟨27, by omega⟩ = vecAt 27 27 uVec304 := rfl
  rw [h1]; exact hPPT_odd_27_27_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_30_32_raw : checkPolyL3LinB 34 ⟨30, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨30, by omega⟩ ⟨32, by omega⟩ + vecAt 30 32 uVec316 J) = true := by decide
lemma hPPT_even_30_32 : checkPolyL3LinB 34 ⟨30, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨30, by omega⟩ ⟨32, by omega⟩ + uNum ⟨30, by omega⟩ ⟨32, by omega⟩ J) = true := by
  have h1 : uNum ⟨30, by omega⟩ ⟨32, by omega⟩ = vecAt 30 32 uVec316 := rfl
  rw [h1]; exact hPPT_even_30_32_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_30_32_raw : checkPolyL3LinB 34 ⟨30, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨30, by omega⟩ ⟨32, by omega⟩ - vecAt 30 32 uVec316 J) = true := by decide
lemma hPPT_odd_30_32 : checkPolyL3LinB 34 ⟨30, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨30, by omega⟩ ⟨32, by omega⟩ - uNum ⟨30, by omega⟩ ⟨32, by omega⟩ J) = true := by
  have h1 : uNum ⟨30, by omega⟩ ⟨32, by omega⟩ = vecAt 30 32 uVec316 := rfl
  rw [h1]; exact hPPT_odd_30_32_raw

end PIQEC.Lower.N34
