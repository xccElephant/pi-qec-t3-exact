import PIQEC.Lower.N34Blocks.DataWUQ

namespace PIQEC.Lower.N34
open PIQEC.Lower PIQEC.Lower.ThreeCopy

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_0_16_raw : checkPolyL3LinB 34 ⟨0, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨16, by omega⟩] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨16, by omega⟩ + vecAt 0 16 uVec8 J) = true := by decide
lemma hPPT_even_0_16 : checkPolyL3LinB 34 ⟨0, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨16, by omega⟩] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨16, by omega⟩ + uNum ⟨0, by omega⟩ ⟨16, by omega⟩ J) = true := by
  have h1 : uNum ⟨0, by omega⟩ ⟨16, by omega⟩ = vecAt 0 16 uVec8 := rfl
  rw [h1]; exact hPPT_even_0_16_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_0_16_raw : checkPolyL3LinB 34 ⟨0, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨16, by omega⟩ - vecAt 0 16 uVec8 J) = true := by decide
lemma hPPT_odd_0_16 : checkPolyL3LinB 34 ⟨0, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨16, by omega⟩ - uNum ⟨0, by omega⟩ ⟨16, by omega⟩ J) = true := by
  have h1 : uNum ⟨0, by omega⟩ ⟨16, by omega⟩ = vecAt 0 16 uVec8 := rfl
  rw [h1]; exact hPPT_odd_0_16_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_1_5_raw : checkPolyL3LinB 34 ⟨1, by omega⟩ ⟨5, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨5, by omega⟩ + vecAt 1 5 uVec20 J) = true := by decide
lemma hPPT_even_1_5 : checkPolyL3LinB 34 ⟨1, by omega⟩ ⟨5, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨5, by omega⟩ + uNum ⟨1, by omega⟩ ⟨5, by omega⟩ J) = true := by
  have h1 : uNum ⟨1, by omega⟩ ⟨5, by omega⟩ = vecAt 1 5 uVec20 := rfl
  rw [h1]; exact hPPT_even_1_5_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_1_5_raw : checkPolyL3LinB 34 ⟨1, by omega⟩ ⟨5, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨5, by omega⟩ - vecAt 1 5 uVec20 J) = true := by decide
lemma hPPT_odd_1_5 : checkPolyL3LinB 34 ⟨1, by omega⟩ ⟨5, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨5, by omega⟩ - uNum ⟨1, by omega⟩ ⟨5, by omega⟩ J) = true := by
  have h1 : uNum ⟨1, by omega⟩ ⟨5, by omega⟩ = vecAt 1 5 uVec20 := rfl
  rw [h1]; exact hPPT_odd_1_5_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_1_29_raw : checkPolyL3LinB 34 ⟨1, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨28, by omega⟩, ⟨30, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨29, by omega⟩ + vecAt 1 29 uVec32 J) = true := by decide
lemma hPPT_even_1_29 : checkPolyL3LinB 34 ⟨1, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨28, by omega⟩, ⟨30, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨29, by omega⟩ + uNum ⟨1, by omega⟩ ⟨29, by omega⟩ J) = true := by
  have h1 : uNum ⟨1, by omega⟩ ⟨29, by omega⟩ = vecAt 1 29 uVec32 := rfl
  rw [h1]; exact hPPT_even_1_29_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_1_29_raw : checkPolyL3LinB 34 ⟨1, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨29, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨29, by omega⟩ - vecAt 1 29 uVec32 J) = true := by decide
lemma hPPT_odd_1_29 : checkPolyL3LinB 34 ⟨1, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨29, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨29, by omega⟩ - uNum ⟨1, by omega⟩ ⟨29, by omega⟩ J) = true := by
  have h1 : uNum ⟨1, by omega⟩ ⟨29, by omega⟩ = vecAt 1 29 uVec32 := rfl
  rw [h1]; exact hPPT_odd_1_29_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_2_20_raw : checkPolyL3LinB 34 ⟨2, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨20, by omega⟩ + vecAt 2 20 uVec44 J) = true := by decide
lemma hPPT_even_2_20 : checkPolyL3LinB 34 ⟨2, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨20, by omega⟩ + uNum ⟨2, by omega⟩ ⟨20, by omega⟩ J) = true := by
  have h1 : uNum ⟨2, by omega⟩ ⟨20, by omega⟩ = vecAt 2 20 uVec44 := rfl
  rw [h1]; exact hPPT_even_2_20_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_2_20_raw : checkPolyL3LinB 34 ⟨2, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨19, by omega⟩, ⟨21, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨20, by omega⟩ - vecAt 2 20 uVec44 J) = true := by decide
lemma hPPT_odd_2_20 : checkPolyL3LinB 34 ⟨2, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨19, by omega⟩, ⟨21, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨20, by omega⟩ - uNum ⟨2, by omega⟩ ⟨20, by omega⟩ J) = true := by
  have h1 : uNum ⟨2, by omega⟩ ⟨20, by omega⟩ = vecAt 2 20 uVec44 := rfl
  rw [h1]; exact hPPT_odd_2_20_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_3_11_raw : checkPolyL3LinB 34 ⟨3, by omega⟩ ⟨11, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨11, by omega⟩ + vecAt 3 11 uVec56 J) = true := by decide
lemma hPPT_even_3_11 : checkPolyL3LinB 34 ⟨3, by omega⟩ ⟨11, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨11, by omega⟩ + uNum ⟨3, by omega⟩ ⟨11, by omega⟩ J) = true := by
  have h1 : uNum ⟨3, by omega⟩ ⟨11, by omega⟩ = vecAt 3 11 uVec56 := rfl
  rw [h1]; exact hPPT_even_3_11_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_3_11_raw : checkPolyL3LinB 34 ⟨3, by omega⟩ ⟨11, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨11, by omega⟩ - vecAt 3 11 uVec56 J) = true := by decide
lemma hPPT_odd_3_11 : checkPolyL3LinB 34 ⟨3, by omega⟩ ⟨11, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨11, by omega⟩ - uNum ⟨3, by omega⟩ ⟨11, by omega⟩ J) = true := by
  have h1 : uNum ⟨3, by omega⟩ ⟨11, by omega⟩ = vecAt 3 11 uVec56 := rfl
  rw [h1]; exact hPPT_odd_3_11_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_4_4_raw : checkPolyL3LinB 34 ⟨4, by omega⟩ ⟨4, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨4, by omega⟩ + vecAt 4 4 uVec68 J) = true := by decide
lemma hPPT_even_4_4 : checkPolyL3LinB 34 ⟨4, by omega⟩ ⟨4, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨4, by omega⟩ + uNum ⟨4, by omega⟩ ⟨4, by omega⟩ J) = true := by
  have h1 : uNum ⟨4, by omega⟩ ⟨4, by omega⟩ = vecAt 4 4 uVec68 := rfl
  rw [h1]; exact hPPT_even_4_4_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_4_4_raw : checkPolyL3LinB 34 ⟨4, by omega⟩ ⟨4, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨4, by omega⟩ - vecAt 4 4 uVec68 J) = true := by decide
lemma hPPT_odd_4_4 : checkPolyL3LinB 34 ⟨4, by omega⟩ ⟨4, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨4, by omega⟩ - uNum ⟨4, by omega⟩ ⟨4, by omega⟩ J) = true := by
  have h1 : uNum ⟨4, by omega⟩ ⟨4, by omega⟩ = vecAt 4 4 uVec68 := rfl
  rw [h1]; exact hPPT_odd_4_4_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_4_28_raw : checkPolyL3LinB 34 ⟨4, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨28, by omega⟩ + vecAt 4 28 uVec80 J) = true := by decide
lemma hPPT_even_4_28 : checkPolyL3LinB 34 ⟨4, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨28, by omega⟩ + uNum ⟨4, by omega⟩ ⟨28, by omega⟩ J) = true := by
  have h1 : uNum ⟨4, by omega⟩ ⟨28, by omega⟩ = vecAt 4 28 uVec80 := rfl
  rw [h1]; exact hPPT_even_4_28_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_4_28_raw : checkPolyL3LinB 34 ⟨4, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨28, by omega⟩ - vecAt 4 28 uVec80 J) = true := by decide
lemma hPPT_odd_4_28 : checkPolyL3LinB 34 ⟨4, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨28, by omega⟩ - uNum ⟨4, by omega⟩ ⟨28, by omega⟩ J) = true := by
  have h1 : uNum ⟨4, by omega⟩ ⟨28, by omega⟩ = vecAt 4 28 uVec80 := rfl
  rw [h1]; exact hPPT_odd_4_28_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_5_21_raw : checkPolyL3LinB 34 ⟨5, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨21, by omega⟩ + vecAt 5 21 uVec92 J) = true := by decide
lemma hPPT_even_5_21 : checkPolyL3LinB 34 ⟨5, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨21, by omega⟩ + uNum ⟨5, by omega⟩ ⟨21, by omega⟩ J) = true := by
  have h1 : uNum ⟨5, by omega⟩ ⟨21, by omega⟩ = vecAt 5 21 uVec92 := rfl
  rw [h1]; exact hPPT_even_5_21_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_5_21_raw : checkPolyL3LinB 34 ⟨5, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨21, by omega⟩ - vecAt 5 21 uVec92 J) = true := by decide
lemma hPPT_odd_5_21 : checkPolyL3LinB 34 ⟨5, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨21, by omega⟩ - uNum ⟨5, by omega⟩ ⟨21, by omega⟩ J) = true := by
  have h1 : uNum ⟨5, by omega⟩ ⟨21, by omega⟩ = vecAt 5 21 uVec92 := rfl
  rw [h1]; exact hPPT_odd_5_21_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_6_16_raw : checkPolyL3LinB 34 ⟨6, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨16, by omega⟩ + vecAt 6 16 uVec104 J) = true := by decide
lemma hPPT_even_6_16 : checkPolyL3LinB 34 ⟨6, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨16, by omega⟩ + uNum ⟨6, by omega⟩ ⟨16, by omega⟩ J) = true := by
  have h1 : uNum ⟨6, by omega⟩ ⟨16, by omega⟩ = vecAt 6 16 uVec104 := rfl
  rw [h1]; exact hPPT_even_6_16_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_6_16_raw : checkPolyL3LinB 34 ⟨6, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨16, by omega⟩ - vecAt 6 16 uVec104 J) = true := by decide
lemma hPPT_odd_6_16 : checkPolyL3LinB 34 ⟨6, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨16, by omega⟩ - uNum ⟨6, by omega⟩ ⟨16, by omega⟩ J) = true := by
  have h1 : uNum ⟨6, by omega⟩ ⟨16, by omega⟩ = vecAt 6 16 uVec104 := rfl
  rw [h1]; exact hPPT_odd_6_16_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_7_11_raw : checkPolyL3LinB 34 ⟨7, by omega⟩ ⟨11, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨11, by omega⟩ + vecAt 7 11 uVec116 J) = true := by decide
lemma hPPT_even_7_11 : checkPolyL3LinB 34 ⟨7, by omega⟩ ⟨11, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨11, by omega⟩ + uNum ⟨7, by omega⟩ ⟨11, by omega⟩ J) = true := by
  have h1 : uNum ⟨7, by omega⟩ ⟨11, by omega⟩ = vecAt 7 11 uVec116 := rfl
  rw [h1]; exact hPPT_even_7_11_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_7_11_raw : checkPolyL3LinB 34 ⟨7, by omega⟩ ⟨11, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨11, by omega⟩ - vecAt 7 11 uVec116 J) = true := by decide
lemma hPPT_odd_7_11 : checkPolyL3LinB 34 ⟨7, by omega⟩ ⟨11, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨11, by omega⟩ - uNum ⟨7, by omega⟩ ⟨11, by omega⟩ J) = true := by
  have h1 : uNum ⟨7, by omega⟩ ⟨11, by omega⟩ = vecAt 7 11 uVec116 := rfl
  rw [h1]; exact hPPT_odd_7_11_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_8_8_raw : checkPolyL3LinB 34 ⟨8, by omega⟩ ⟨8, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨8, by omega⟩ + vecAt 8 8 uVec128 J) = true := by decide
lemma hPPT_even_8_8 : checkPolyL3LinB 34 ⟨8, by omega⟩ ⟨8, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨8, by omega⟩ + uNum ⟨8, by omega⟩ ⟨8, by omega⟩ J) = true := by
  have h1 : uNum ⟨8, by omega⟩ ⟨8, by omega⟩ = vecAt 8 8 uVec128 := rfl
  rw [h1]; exact hPPT_even_8_8_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_8_8_raw : checkPolyL3LinB 34 ⟨8, by omega⟩ ⟨8, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨8, by omega⟩ - vecAt 8 8 uVec128 J) = true := by decide
lemma hPPT_odd_8_8 : checkPolyL3LinB 34 ⟨8, by omega⟩ ⟨8, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨8, by omega⟩ - uNum ⟨8, by omega⟩ ⟨8, by omega⟩ J) = true := by
  have h1 : uNum ⟨8, by omega⟩ ⟨8, by omega⟩ = vecAt 8 8 uVec128 := rfl
  rw [h1]; exact hPPT_odd_8_8_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_8_32_raw : checkPolyL3LinB 34 ⟨8, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨32, by omega⟩ + vecAt 8 32 uVec140 J) = true := by decide
lemma hPPT_even_8_32 : checkPolyL3LinB 34 ⟨8, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨32, by omega⟩ + uNum ⟨8, by omega⟩ ⟨32, by omega⟩ J) = true := by
  have h1 : uNum ⟨8, by omega⟩ ⟨32, by omega⟩ = vecAt 8 32 uVec140 := rfl
  rw [h1]; exact hPPT_even_8_32_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_8_32_raw : checkPolyL3LinB 34 ⟨8, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨32, by omega⟩ - vecAt 8 32 uVec140 J) = true := by decide
lemma hPPT_odd_8_32 : checkPolyL3LinB 34 ⟨8, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨32, by omega⟩ - uNum ⟨8, by omega⟩ ⟨32, by omega⟩ J) = true := by
  have h1 : uNum ⟨8, by omega⟩ ⟨32, by omega⟩ = vecAt 8 32 uVec140 := rfl
  rw [h1]; exact hPPT_odd_8_32_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_9_29_raw : checkPolyL3LinB 34 ⟨9, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨29, by omega⟩ + vecAt 9 29 uVec152 J) = true := by decide
lemma hPPT_even_9_29 : checkPolyL3LinB 34 ⟨9, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨29, by omega⟩ + uNum ⟨9, by omega⟩ ⟨29, by omega⟩ J) = true := by
  have h1 : uNum ⟨9, by omega⟩ ⟨29, by omega⟩ = vecAt 9 29 uVec152 := rfl
  rw [h1]; exact hPPT_even_9_29_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_9_29_raw : checkPolyL3LinB 34 ⟨9, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨29, by omega⟩ - vecAt 9 29 uVec152 J) = true := by decide
lemma hPPT_odd_9_29 : checkPolyL3LinB 34 ⟨9, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨29, by omega⟩ - uNum ⟨9, by omega⟩ ⟨29, by omega⟩ J) = true := by
  have h1 : uNum ⟨9, by omega⟩ ⟨29, by omega⟩ = vecAt 9 29 uVec152 := rfl
  rw [h1]; exact hPPT_odd_9_29_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_10_28_raw : checkPolyL3LinB 34 ⟨10, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨28, by omega⟩ + vecAt 10 28 uVec164 J) = true := by decide
lemma hPPT_even_10_28 : checkPolyL3LinB 34 ⟨10, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨28, by omega⟩ + uNum ⟨10, by omega⟩ ⟨28, by omega⟩ J) = true := by
  have h1 : uNum ⟨10, by omega⟩ ⟨28, by omega⟩ = vecAt 10 28 uVec164 := rfl
  rw [h1]; exact hPPT_even_10_28_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_10_28_raw : checkPolyL3LinB 34 ⟨10, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨28, by omega⟩ - vecAt 10 28 uVec164 J) = true := by decide
lemma hPPT_odd_10_28 : checkPolyL3LinB 34 ⟨10, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨28, by omega⟩ - uNum ⟨10, by omega⟩ ⟨28, by omega⟩ J) = true := by
  have h1 : uNum ⟨10, by omega⟩ ⟨28, by omega⟩ = vecAt 10 28 uVec164 := rfl
  rw [h1]; exact hPPT_odd_10_28_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_11_27_raw : checkPolyL3LinB 34 ⟨11, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨27, by omega⟩ + vecAt 11 27 uVec176 J) = true := by decide
lemma hPPT_even_11_27 : checkPolyL3LinB 34 ⟨11, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨27, by omega⟩ + uNum ⟨11, by omega⟩ ⟨27, by omega⟩ J) = true := by
  have h1 : uNum ⟨11, by omega⟩ ⟨27, by omega⟩ = vecAt 11 27 uVec176 := rfl
  rw [h1]; exact hPPT_even_11_27_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_11_27_raw : checkPolyL3LinB 34 ⟨11, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨27, by omega⟩ - vecAt 11 27 uVec176 J) = true := by decide
lemma hPPT_odd_11_27 : checkPolyL3LinB 34 ⟨11, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨27, by omega⟩ - uNum ⟨11, by omega⟩ ⟨27, by omega⟩ J) = true := by
  have h1 : uNum ⟨11, by omega⟩ ⟨27, by omega⟩ = vecAt 11 27 uVec176 := rfl
  rw [h1]; exact hPPT_odd_11_27_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_12_28_raw : checkPolyL3LinB 34 ⟨12, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨28, by omega⟩ + vecAt 12 28 uVec188 J) = true := by decide
lemma hPPT_even_12_28 : checkPolyL3LinB 34 ⟨12, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨28, by omega⟩ + uNum ⟨12, by omega⟩ ⟨28, by omega⟩ J) = true := by
  have h1 : uNum ⟨12, by omega⟩ ⟨28, by omega⟩ = vecAt 12 28 uVec188 := rfl
  rw [h1]; exact hPPT_even_12_28_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_12_28_raw : checkPolyL3LinB 34 ⟨12, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨28, by omega⟩ - vecAt 12 28 uVec188 J) = true := by decide
lemma hPPT_odd_12_28 : checkPolyL3LinB 34 ⟨12, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨28, by omega⟩ - uNum ⟨12, by omega⟩ ⟨28, by omega⟩ J) = true := by
  have h1 : uNum ⟨12, by omega⟩ ⟨28, by omega⟩ = vecAt 12 28 uVec188 := rfl
  rw [h1]; exact hPPT_odd_12_28_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_13_29_raw : checkPolyL3LinB 34 ⟨13, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨13, by omega⟩ ⟨29, by omega⟩ + vecAt 13 29 uVec200 J) = true := by decide
lemma hPPT_even_13_29 : checkPolyL3LinB 34 ⟨13, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨13, by omega⟩ ⟨29, by omega⟩ + uNum ⟨13, by omega⟩ ⟨29, by omega⟩ J) = true := by
  have h1 : uNum ⟨13, by omega⟩ ⟨29, by omega⟩ = vecAt 13 29 uVec200 := rfl
  rw [h1]; exact hPPT_even_13_29_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_13_29_raw : checkPolyL3LinB 34 ⟨13, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨13, by omega⟩ ⟨29, by omega⟩ - vecAt 13 29 uVec200 J) = true := by decide
lemma hPPT_odd_13_29 : checkPolyL3LinB 34 ⟨13, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨13, by omega⟩ ⟨29, by omega⟩ - uNum ⟨13, by omega⟩ ⟨29, by omega⟩ J) = true := by
  have h1 : uNum ⟨13, by omega⟩ ⟨29, by omega⟩ = vecAt 13 29 uVec200 := rfl
  rw [h1]; exact hPPT_odd_13_29_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_14_32_raw : checkPolyL3LinB 34 ⟨14, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨14, by omega⟩ ⟨32, by omega⟩ + vecAt 14 32 uVec212 J) = true := by decide
lemma hPPT_even_14_32 : checkPolyL3LinB 34 ⟨14, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨14, by omega⟩ ⟨32, by omega⟩ + uNum ⟨14, by omega⟩ ⟨32, by omega⟩ J) = true := by
  have h1 : uNum ⟨14, by omega⟩ ⟨32, by omega⟩ = vecAt 14 32 uVec212 := rfl
  rw [h1]; exact hPPT_even_14_32_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_14_32_raw : checkPolyL3LinB 34 ⟨14, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨14, by omega⟩ ⟨32, by omega⟩ - vecAt 14 32 uVec212 J) = true := by decide
lemma hPPT_odd_14_32 : checkPolyL3LinB 34 ⟨14, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨14, by omega⟩ ⟨32, by omega⟩ - uNum ⟨14, by omega⟩ ⟨32, by omega⟩ J) = true := by
  have h1 : uNum ⟨14, by omega⟩ ⟨32, by omega⟩ = vecAt 14 32 uVec212 := rfl
  rw [h1]; exact hPPT_odd_14_32_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_16_16_raw : checkPolyL3LinB 34 ⟨16, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨16, by omega⟩ ⟨16, by omega⟩ + vecAt 16 16 uVec224 J) = true := by decide
lemma hPPT_even_16_16 : checkPolyL3LinB 34 ⟨16, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨16, by omega⟩ ⟨16, by omega⟩ + uNum ⟨16, by omega⟩ ⟨16, by omega⟩ J) = true := by
  have h1 : uNum ⟨16, by omega⟩ ⟨16, by omega⟩ = vecAt 16 16 uVec224 := rfl
  rw [h1]; exact hPPT_even_16_16_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_16_16_raw : checkPolyL3LinB 34 ⟨16, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩] (fun J => kQU * qNum J ⟨16, by omega⟩ ⟨16, by omega⟩ - vecAt 16 16 uVec224 J) = true := by decide
lemma hPPT_odd_16_16 : checkPolyL3LinB 34 ⟨16, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩] (fun J => kQU * qNum J ⟨16, by omega⟩ ⟨16, by omega⟩ - uNum ⟨16, by omega⟩ ⟨16, by omega⟩ J) = true := by
  have h1 : uNum ⟨16, by omega⟩ ⟨16, by omega⟩ = vecAt 16 16 uVec224 := rfl
  rw [h1]; exact hPPT_odd_16_16_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_17_21_raw : checkPolyL3LinB 34 ⟨17, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨17, by omega⟩ ⟨21, by omega⟩ + vecAt 17 21 uVec236 J) = true := by decide
lemma hPPT_even_17_21 : checkPolyL3LinB 34 ⟨17, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨17, by omega⟩ ⟨21, by omega⟩ + uNum ⟨17, by omega⟩ ⟨21, by omega⟩ J) = true := by
  have h1 : uNum ⟨17, by omega⟩ ⟨21, by omega⟩ = vecAt 17 21 uVec236 := rfl
  rw [h1]; exact hPPT_even_17_21_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_17_21_raw : checkPolyL3LinB 34 ⟨17, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨17, by omega⟩ ⟨21, by omega⟩ - vecAt 17 21 uVec236 J) = true := by decide
lemma hPPT_odd_17_21 : checkPolyL3LinB 34 ⟨17, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨17, by omega⟩ ⟨21, by omega⟩ - uNum ⟨17, by omega⟩ ⟨21, by omega⟩ J) = true := by
  have h1 : uNum ⟨17, by omega⟩ ⟨21, by omega⟩ = vecAt 17 21 uVec236 := rfl
  rw [h1]; exact hPPT_odd_17_21_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_18_28_raw : checkPolyL3LinB 34 ⟨18, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨18, by omega⟩ ⟨28, by omega⟩ + vecAt 18 28 uVec248 J) = true := by decide
lemma hPPT_even_18_28 : checkPolyL3LinB 34 ⟨18, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨18, by omega⟩ ⟨28, by omega⟩ + uNum ⟨18, by omega⟩ ⟨28, by omega⟩ J) = true := by
  have h1 : uNum ⟨18, by omega⟩ ⟨28, by omega⟩ = vecAt 18 28 uVec248 := rfl
  rw [h1]; exact hPPT_even_18_28_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_18_28_raw : checkPolyL3LinB 34 ⟨18, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨18, by omega⟩ ⟨28, by omega⟩ - vecAt 18 28 uVec248 J) = true := by decide
lemma hPPT_odd_18_28 : checkPolyL3LinB 34 ⟨18, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨18, by omega⟩ ⟨28, by omega⟩ - uNum ⟨18, by omega⟩ ⟨28, by omega⟩ J) = true := by
  have h1 : uNum ⟨18, by omega⟩ ⟨28, by omega⟩ = vecAt 18 28 uVec248 := rfl
  rw [h1]; exact hPPT_odd_18_28_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_20_20_raw : checkPolyL3LinB 34 ⟨20, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨20, by omega⟩ ⟨20, by omega⟩ + vecAt 20 20 uVec260 J) = true := by decide
lemma hPPT_even_20_20 : checkPolyL3LinB 34 ⟨20, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨20, by omega⟩ ⟨20, by omega⟩ + uNum ⟨20, by omega⟩ ⟨20, by omega⟩ J) = true := by
  have h1 : uNum ⟨20, by omega⟩ ⟨20, by omega⟩ = vecAt 20 20 uVec260 := rfl
  rw [h1]; exact hPPT_even_20_20_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_20_20_raw : checkPolyL3LinB 34 ⟨20, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨20, by omega⟩ ⟨20, by omega⟩ - vecAt 20 20 uVec260 J) = true := by decide
lemma hPPT_odd_20_20 : checkPolyL3LinB 34 ⟨20, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨20, by omega⟩ ⟨20, by omega⟩ - uNum ⟨20, by omega⟩ ⟨20, by omega⟩ J) = true := by
  have h1 : uNum ⟨20, by omega⟩ ⟨20, by omega⟩ = vecAt 20 20 uVec260 := rfl
  rw [h1]; exact hPPT_odd_20_20_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_21_29_raw : checkPolyL3LinB 34 ⟨21, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨21, by omega⟩ ⟨29, by omega⟩ + vecAt 21 29 uVec272 J) = true := by decide
lemma hPPT_even_21_29 : checkPolyL3LinB 34 ⟨21, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨21, by omega⟩ ⟨29, by omega⟩ + uNum ⟨21, by omega⟩ ⟨29, by omega⟩ J) = true := by
  have h1 : uNum ⟨21, by omega⟩ ⟨29, by omega⟩ = vecAt 21 29 uVec272 := rfl
  rw [h1]; exact hPPT_even_21_29_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_21_29_raw : checkPolyL3LinB 34 ⟨21, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨21, by omega⟩ ⟨29, by omega⟩ - vecAt 21 29 uVec272 J) = true := by decide
lemma hPPT_odd_21_29 : checkPolyL3LinB 34 ⟨21, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨21, by omega⟩ ⟨29, by omega⟩ - uNum ⟨21, by omega⟩ ⟨29, by omega⟩ J) = true := by
  have h1 : uNum ⟨21, by omega⟩ ⟨29, by omega⟩ = vecAt 21 29 uVec272 := rfl
  rw [h1]; exact hPPT_odd_21_29_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_23_27_raw : checkPolyL3LinB 34 ⟨23, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨23, by omega⟩ ⟨27, by omega⟩ + vecAt 23 27 uVec284 J) = true := by decide
lemma hPPT_even_23_27 : checkPolyL3LinB 34 ⟨23, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨23, by omega⟩ ⟨27, by omega⟩ + uNum ⟨23, by omega⟩ ⟨27, by omega⟩ J) = true := by
  have h1 : uNum ⟨23, by omega⟩ ⟨27, by omega⟩ = vecAt 23 27 uVec284 := rfl
  rw [h1]; exact hPPT_even_23_27_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_23_27_raw : checkPolyL3LinB 34 ⟨23, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨23, by omega⟩ ⟨27, by omega⟩ - vecAt 23 27 uVec284 J) = true := by decide
lemma hPPT_odd_23_27 : checkPolyL3LinB 34 ⟨23, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨23, by omega⟩ ⟨27, by omega⟩ - uNum ⟨23, by omega⟩ ⟨27, by omega⟩ J) = true := by
  have h1 : uNum ⟨23, by omega⟩ ⟨27, by omega⟩ = vecAt 23 27 uVec284 := rfl
  rw [h1]; exact hPPT_odd_23_27_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_25_29_raw : checkPolyL3LinB 34 ⟨25, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨25, by omega⟩ ⟨29, by omega⟩ + vecAt 25 29 uVec296 J) = true := by decide
lemma hPPT_even_25_29 : checkPolyL3LinB 34 ⟨25, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨25, by omega⟩ ⟨29, by omega⟩ + uNum ⟨25, by omega⟩ ⟨29, by omega⟩ J) = true := by
  have h1 : uNum ⟨25, by omega⟩ ⟨29, by omega⟩ = vecAt 25 29 uVec296 := rfl
  rw [h1]; exact hPPT_even_25_29_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_25_29_raw : checkPolyL3LinB 34 ⟨25, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨25, by omega⟩ ⟨29, by omega⟩ - vecAt 25 29 uVec296 J) = true := by decide
lemma hPPT_odd_25_29 : checkPolyL3LinB 34 ⟨25, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨25, by omega⟩ ⟨29, by omega⟩ - uNum ⟨25, by omega⟩ ⟨29, by omega⟩ J) = true := by
  have h1 : uNum ⟨25, by omega⟩ ⟨29, by omega⟩ = vecAt 25 29 uVec296 := rfl
  rw [h1]; exact hPPT_odd_25_29_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_28_28_raw : checkPolyL3LinB 34 ⟨28, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨28, by omega⟩ ⟨28, by omega⟩ + vecAt 28 28 uVec308 J) = true := by decide
lemma hPPT_even_28_28 : checkPolyL3LinB 34 ⟨28, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨28, by omega⟩ ⟨28, by omega⟩ + uNum ⟨28, by omega⟩ ⟨28, by omega⟩ J) = true := by
  have h1 : uNum ⟨28, by omega⟩ ⟨28, by omega⟩ = vecAt 28 28 uVec308 := rfl
  rw [h1]; exact hPPT_even_28_28_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_28_28_raw : checkPolyL3LinB 34 ⟨28, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨28, by omega⟩ ⟨28, by omega⟩ - vecAt 28 28 uVec308 J) = true := by decide
lemma hPPT_odd_28_28 : checkPolyL3LinB 34 ⟨28, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨28, by omega⟩ ⟨28, by omega⟩ - uNum ⟨28, by omega⟩ ⟨28, by omega⟩ J) = true := by
  have h1 : uNum ⟨28, by omega⟩ ⟨28, by omega⟩ = vecAt 28 28 uVec308 := rfl
  rw [h1]; exact hPPT_odd_28_28_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_32_32_raw : checkPolyL3LinB 34 ⟨32, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨32, by omega⟩ ⟨32, by omega⟩ + vecAt 32 32 uVec320 J) = true := by decide
lemma hPPT_even_32_32 : checkPolyL3LinB 34 ⟨32, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨32, by omega⟩ ⟨32, by omega⟩ + uNum ⟨32, by omega⟩ ⟨32, by omega⟩ J) = true := by
  have h1 : uNum ⟨32, by omega⟩ ⟨32, by omega⟩ = vecAt 32 32 uVec320 := rfl
  rw [h1]; exact hPPT_even_32_32_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_32_32_raw : checkPolyL3LinB 34 ⟨32, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨32, by omega⟩ ⟨32, by omega⟩ - vecAt 32 32 uVec320 J) = true := by decide
lemma hPPT_odd_32_32 : checkPolyL3LinB 34 ⟨32, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨32, by omega⟩ ⟨32, by omega⟩ - uNum ⟨32, by omega⟩ ⟨32, by omega⟩ J) = true := by
  have h1 : uNum ⟨32, by omega⟩ ⟨32, by omega⟩ = vecAt 32 32 uVec320 := rfl
  rw [h1]; exact hPPT_odd_32_32_raw

end PIQEC.Lower.N34
