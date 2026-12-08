import PIQEC.Lower.N34Blocks.DataWUQ

namespace PIQEC.Lower.N34
open PIQEC.Lower PIQEC.Lower.ThreeCopy

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_0_12_raw : checkPolyL3LinB 34 ⟨0, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [⟨12, by omega⟩] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨12, by omega⟩ + vecAt 0 12 uVec6 J) = true := by decide
lemma hPPT_even_0_12 : checkPolyL3LinB 34 ⟨0, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [⟨12, by omega⟩] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨12, by omega⟩ + uNum ⟨0, by omega⟩ ⟨12, by omega⟩ J) = true := by
  have h1 : uNum ⟨0, by omega⟩ ⟨12, by omega⟩ = vecAt 0 12 uVec6 := rfl
  rw [h1]; exact hPPT_even_0_12_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_0_12_raw : checkPolyL3LinB 34 ⟨0, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨12, by omega⟩ - vecAt 0 12 uVec6 J) = true := by decide
lemma hPPT_odd_0_12 : checkPolyL3LinB 34 ⟨0, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨12, by omega⟩ - uNum ⟨0, by omega⟩ ⟨12, by omega⟩ J) = true := by
  have h1 : uNum ⟨0, by omega⟩ ⟨12, by omega⟩ = vecAt 0 12 uVec6 := rfl
  rw [h1]; exact hPPT_odd_0_12_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_1_1_raw : checkPolyL3LinB 34 ⟨1, by omega⟩ ⟨1, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨1, by omega⟩ + vecAt 1 1 uVec18 J) = true := by decide
lemma hPPT_even_1_1 : checkPolyL3LinB 34 ⟨1, by omega⟩ ⟨1, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨1, by omega⟩ + uNum ⟨1, by omega⟩ ⟨1, by omega⟩ J) = true := by
  have h1 : uNum ⟨1, by omega⟩ ⟨1, by omega⟩ = vecAt 1 1 uVec18 := rfl
  rw [h1]; exact hPPT_even_1_1_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_1_1_raw : checkPolyL3LinB 34 ⟨1, by omega⟩ ⟨1, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨1, by omega⟩ - vecAt 1 1 uVec18 J) = true := by decide
lemma hPPT_odd_1_1 : checkPolyL3LinB 34 ⟨1, by omega⟩ ⟨1, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨1, by omega⟩ - uNum ⟨1, by omega⟩ ⟨1, by omega⟩ J) = true := by
  have h1 : uNum ⟨1, by omega⟩ ⟨1, by omega⟩ = vecAt 1 1 uVec18 := rfl
  rw [h1]; exact hPPT_odd_1_1_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_1_25_raw : checkPolyL3LinB 34 ⟨1, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨24, by omega⟩, ⟨26, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨25, by omega⟩ + vecAt 1 25 uVec30 J) = true := by decide
lemma hPPT_even_1_25 : checkPolyL3LinB 34 ⟨1, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨24, by omega⟩, ⟨26, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨25, by omega⟩ + uNum ⟨1, by omega⟩ ⟨25, by omega⟩ J) = true := by
  have h1 : uNum ⟨1, by omega⟩ ⟨25, by omega⟩ = vecAt 1 25 uVec30 := rfl
  rw [h1]; exact hPPT_even_1_25_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_1_25_raw : checkPolyL3LinB 34 ⟨1, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨25, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨25, by omega⟩ - vecAt 1 25 uVec30 J) = true := by decide
lemma hPPT_odd_1_25 : checkPolyL3LinB 34 ⟨1, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨25, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨25, by omega⟩ - uNum ⟨1, by omega⟩ ⟨25, by omega⟩ J) = true := by
  have h1 : uNum ⟨1, by omega⟩ ⟨25, by omega⟩ = vecAt 1 25 uVec30 := rfl
  rw [h1]; exact hPPT_odd_1_25_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_2_16_raw : checkPolyL3LinB 34 ⟨2, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨16, by omega⟩ + vecAt 2 16 uVec42 J) = true := by decide
lemma hPPT_even_2_16 : checkPolyL3LinB 34 ⟨2, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨16, by omega⟩ + uNum ⟨2, by omega⟩ ⟨16, by omega⟩ J) = true := by
  have h1 : uNum ⟨2, by omega⟩ ⟨16, by omega⟩ = vecAt 2 16 uVec42 := rfl
  rw [h1]; exact hPPT_even_2_16_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_2_16_raw : checkPolyL3LinB 34 ⟨2, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨15, by omega⟩, ⟨17, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨16, by omega⟩ - vecAt 2 16 uVec42 J) = true := by decide
lemma hPPT_odd_2_16 : checkPolyL3LinB 34 ⟨2, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨15, by omega⟩, ⟨17, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨16, by omega⟩ - uNum ⟨2, by omega⟩ ⟨16, by omega⟩ J) = true := by
  have h1 : uNum ⟨2, by omega⟩ ⟨16, by omega⟩ = vecAt 2 16 uVec42 := rfl
  rw [h1]; exact hPPT_odd_2_16_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_3_7_raw : checkPolyL3LinB 34 ⟨3, by omega⟩ ⟨7, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨7, by omega⟩ + vecAt 3 7 uVec54 J) = true := by decide
lemma hPPT_even_3_7 : checkPolyL3LinB 34 ⟨3, by omega⟩ ⟨7, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨7, by omega⟩ + uNum ⟨3, by omega⟩ ⟨7, by omega⟩ J) = true := by
  have h1 : uNum ⟨3, by omega⟩ ⟨7, by omega⟩ = vecAt 3 7 uVec54 := rfl
  rw [h1]; exact hPPT_even_3_7_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_3_7_raw : checkPolyL3LinB 34 ⟨3, by omega⟩ ⟨7, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨7, by omega⟩ - vecAt 3 7 uVec54 J) = true := by decide
lemma hPPT_odd_3_7 : checkPolyL3LinB 34 ⟨3, by omega⟩ ⟨7, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨7, by omega⟩ - uNum ⟨3, by omega⟩ ⟨7, by omega⟩ J) = true := by
  have h1 : uNum ⟨3, by omega⟩ ⟨7, by omega⟩ = vecAt 3 7 uVec54 := rfl
  rw [h1]; exact hPPT_odd_3_7_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_3_31_raw : checkPolyL3LinB 34 ⟨3, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨31, by omega⟩ + vecAt 3 31 uVec66 J) = true := by decide
lemma hPPT_even_3_31 : checkPolyL3LinB 34 ⟨3, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨31, by omega⟩ + uNum ⟨3, by omega⟩ ⟨31, by omega⟩ J) = true := by
  have h1 : uNum ⟨3, by omega⟩ ⟨31, by omega⟩ = vecAt 3 31 uVec66 := rfl
  rw [h1]; exact hPPT_even_3_31_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_3_31_raw : checkPolyL3LinB 34 ⟨3, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨31, by omega⟩ - vecAt 3 31 uVec66 J) = true := by decide
lemma hPPT_odd_3_31 : checkPolyL3LinB 34 ⟨3, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨31, by omega⟩ - uNum ⟨3, by omega⟩ ⟨31, by omega⟩ J) = true := by
  have h1 : uNum ⟨3, by omega⟩ ⟨31, by omega⟩ = vecAt 3 31 uVec66 := rfl
  rw [h1]; exact hPPT_odd_3_31_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_4_24_raw : checkPolyL3LinB 34 ⟨4, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨24, by omega⟩ + vecAt 4 24 uVec78 J) = true := by decide
lemma hPPT_even_4_24 : checkPolyL3LinB 34 ⟨4, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨24, by omega⟩ + uNum ⟨4, by omega⟩ ⟨24, by omega⟩ J) = true := by
  have h1 : uNum ⟨4, by omega⟩ ⟨24, by omega⟩ = vecAt 4 24 uVec78 := rfl
  rw [h1]; exact hPPT_even_4_24_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_4_24_raw : checkPolyL3LinB 34 ⟨4, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨24, by omega⟩ - vecAt 4 24 uVec78 J) = true := by decide
lemma hPPT_odd_4_24 : checkPolyL3LinB 34 ⟨4, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨24, by omega⟩ - uNum ⟨4, by omega⟩ ⟨24, by omega⟩ J) = true := by
  have h1 : uNum ⟨4, by omega⟩ ⟨24, by omega⟩ = vecAt 4 24 uVec78 := rfl
  rw [h1]; exact hPPT_odd_4_24_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_5_17_raw : checkPolyL3LinB 34 ⟨5, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨17, by omega⟩ + vecAt 5 17 uVec90 J) = true := by decide
lemma hPPT_even_5_17 : checkPolyL3LinB 34 ⟨5, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨17, by omega⟩ + uNum ⟨5, by omega⟩ ⟨17, by omega⟩ J) = true := by
  have h1 : uNum ⟨5, by omega⟩ ⟨17, by omega⟩ = vecAt 5 17 uVec90 := rfl
  rw [h1]; exact hPPT_even_5_17_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_5_17_raw : checkPolyL3LinB 34 ⟨5, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨17, by omega⟩ - vecAt 5 17 uVec90 J) = true := by decide
lemma hPPT_odd_5_17 : checkPolyL3LinB 34 ⟨5, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨17, by omega⟩ - uNum ⟨5, by omega⟩ ⟨17, by omega⟩ J) = true := by
  have h1 : uNum ⟨5, by omega⟩ ⟨17, by omega⟩ = vecAt 5 17 uVec90 := rfl
  rw [h1]; exact hPPT_odd_5_17_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_6_12_raw : checkPolyL3LinB 34 ⟨6, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨12, by omega⟩ + vecAt 6 12 uVec102 J) = true := by decide
lemma hPPT_even_6_12 : checkPolyL3LinB 34 ⟨6, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨12, by omega⟩ + uNum ⟨6, by omega⟩ ⟨12, by omega⟩ J) = true := by
  have h1 : uNum ⟨6, by omega⟩ ⟨12, by omega⟩ = vecAt 6 12 uVec102 := rfl
  rw [h1]; exact hPPT_even_6_12_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_6_12_raw : checkPolyL3LinB 34 ⟨6, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨12, by omega⟩ - vecAt 6 12 uVec102 J) = true := by decide
lemma hPPT_odd_6_12 : checkPolyL3LinB 34 ⟨6, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨12, by omega⟩ - uNum ⟨6, by omega⟩ ⟨12, by omega⟩ J) = true := by
  have h1 : uNum ⟨6, by omega⟩ ⟨12, by omega⟩ = vecAt 6 12 uVec102 := rfl
  rw [h1]; exact hPPT_odd_6_12_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_7_7_raw : checkPolyL3LinB 34 ⟨7, by omega⟩ ⟨7, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨7, by omega⟩ + vecAt 7 7 uVec114 J) = true := by decide
lemma hPPT_even_7_7 : checkPolyL3LinB 34 ⟨7, by omega⟩ ⟨7, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨7, by omega⟩ + uNum ⟨7, by omega⟩ ⟨7, by omega⟩ J) = true := by
  have h1 : uNum ⟨7, by omega⟩ ⟨7, by omega⟩ = vecAt 7 7 uVec114 := rfl
  rw [h1]; exact hPPT_even_7_7_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_7_7_raw : checkPolyL3LinB 34 ⟨7, by omega⟩ ⟨7, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨7, by omega⟩ - vecAt 7 7 uVec114 J) = true := by decide
lemma hPPT_odd_7_7 : checkPolyL3LinB 34 ⟨7, by omega⟩ ⟨7, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨7, by omega⟩ - uNum ⟨7, by omega⟩ ⟨7, by omega⟩ J) = true := by
  have h1 : uNum ⟨7, by omega⟩ ⟨7, by omega⟩ = vecAt 7 7 uVec114 := rfl
  rw [h1]; exact hPPT_odd_7_7_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_7_31_raw : checkPolyL3LinB 34 ⟨7, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨31, by omega⟩ + vecAt 7 31 uVec126 J) = true := by decide
lemma hPPT_even_7_31 : checkPolyL3LinB 34 ⟨7, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨31, by omega⟩ + uNum ⟨7, by omega⟩ ⟨31, by omega⟩ J) = true := by
  have h1 : uNum ⟨7, by omega⟩ ⟨31, by omega⟩ = vecAt 7 31 uVec126 := rfl
  rw [h1]; exact hPPT_even_7_31_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_7_31_raw : checkPolyL3LinB 34 ⟨7, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨31, by omega⟩ - vecAt 7 31 uVec126 J) = true := by decide
lemma hPPT_odd_7_31 : checkPolyL3LinB 34 ⟨7, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨31, by omega⟩ - uNum ⟨7, by omega⟩ ⟨31, by omega⟩ J) = true := by
  have h1 : uNum ⟨7, by omega⟩ ⟨31, by omega⟩ = vecAt 7 31 uVec126 := rfl
  rw [h1]; exact hPPT_odd_7_31_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_8_28_raw : checkPolyL3LinB 34 ⟨8, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨28, by omega⟩ + vecAt 8 28 uVec138 J) = true := by decide
lemma hPPT_even_8_28 : checkPolyL3LinB 34 ⟨8, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨28, by omega⟩ + uNum ⟨8, by omega⟩ ⟨28, by omega⟩ J) = true := by
  have h1 : uNum ⟨8, by omega⟩ ⟨28, by omega⟩ = vecAt 8 28 uVec138 := rfl
  rw [h1]; exact hPPT_even_8_28_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_8_28_raw : checkPolyL3LinB 34 ⟨8, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨28, by omega⟩ - vecAt 8 28 uVec138 J) = true := by decide
lemma hPPT_odd_8_28 : checkPolyL3LinB 34 ⟨8, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨28, by omega⟩ - uNum ⟨8, by omega⟩ ⟨28, by omega⟩ J) = true := by
  have h1 : uNum ⟨8, by omega⟩ ⟨28, by omega⟩ = vecAt 8 28 uVec138 := rfl
  rw [h1]; exact hPPT_odd_8_28_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_9_25_raw : checkPolyL3LinB 34 ⟨9, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨25, by omega⟩ + vecAt 9 25 uVec150 J) = true := by decide
lemma hPPT_even_9_25 : checkPolyL3LinB 34 ⟨9, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨25, by omega⟩ + uNum ⟨9, by omega⟩ ⟨25, by omega⟩ J) = true := by
  have h1 : uNum ⟨9, by omega⟩ ⟨25, by omega⟩ = vecAt 9 25 uVec150 := rfl
  rw [h1]; exact hPPT_even_9_25_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_9_25_raw : checkPolyL3LinB 34 ⟨9, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨25, by omega⟩ - vecAt 9 25 uVec150 J) = true := by decide
lemma hPPT_odd_9_25 : checkPolyL3LinB 34 ⟨9, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨25, by omega⟩ - uNum ⟨9, by omega⟩ ⟨25, by omega⟩ J) = true := by
  have h1 : uNum ⟨9, by omega⟩ ⟨25, by omega⟩ = vecAt 9 25 uVec150 := rfl
  rw [h1]; exact hPPT_odd_9_25_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_10_24_raw : checkPolyL3LinB 34 ⟨10, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨24, by omega⟩ + vecAt 10 24 uVec162 J) = true := by decide
lemma hPPT_even_10_24 : checkPolyL3LinB 34 ⟨10, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨24, by omega⟩ + uNum ⟨10, by omega⟩ ⟨24, by omega⟩ J) = true := by
  have h1 : uNum ⟨10, by omega⟩ ⟨24, by omega⟩ = vecAt 10 24 uVec162 := rfl
  rw [h1]; exact hPPT_even_10_24_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_10_24_raw : checkPolyL3LinB 34 ⟨10, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨24, by omega⟩ - vecAt 10 24 uVec162 J) = true := by decide
lemma hPPT_odd_10_24 : checkPolyL3LinB 34 ⟨10, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨24, by omega⟩ - uNum ⟨10, by omega⟩ ⟨24, by omega⟩ J) = true := by
  have h1 : uNum ⟨10, by omega⟩ ⟨24, by omega⟩ = vecAt 10 24 uVec162 := rfl
  rw [h1]; exact hPPT_odd_10_24_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_11_23_raw : checkPolyL3LinB 34 ⟨11, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨23, by omega⟩ + vecAt 11 23 uVec174 J) = true := by decide
lemma hPPT_even_11_23 : checkPolyL3LinB 34 ⟨11, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨23, by omega⟩ + uNum ⟨11, by omega⟩ ⟨23, by omega⟩ J) = true := by
  have h1 : uNum ⟨11, by omega⟩ ⟨23, by omega⟩ = vecAt 11 23 uVec174 := rfl
  rw [h1]; exact hPPT_even_11_23_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_11_23_raw : checkPolyL3LinB 34 ⟨11, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨23, by omega⟩ - vecAt 11 23 uVec174 J) = true := by decide
lemma hPPT_odd_11_23 : checkPolyL3LinB 34 ⟨11, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨23, by omega⟩ - uNum ⟨11, by omega⟩ ⟨23, by omega⟩ J) = true := by
  have h1 : uNum ⟨11, by omega⟩ ⟨23, by omega⟩ = vecAt 11 23 uVec174 := rfl
  rw [h1]; exact hPPT_odd_11_23_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_12_24_raw : checkPolyL3LinB 34 ⟨12, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨24, by omega⟩ + vecAt 12 24 uVec186 J) = true := by decide
lemma hPPT_even_12_24 : checkPolyL3LinB 34 ⟨12, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨24, by omega⟩ + uNum ⟨12, by omega⟩ ⟨24, by omega⟩ J) = true := by
  have h1 : uNum ⟨12, by omega⟩ ⟨24, by omega⟩ = vecAt 12 24 uVec186 := rfl
  rw [h1]; exact hPPT_even_12_24_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_12_24_raw : checkPolyL3LinB 34 ⟨12, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨24, by omega⟩ - vecAt 12 24 uVec186 J) = true := by decide
lemma hPPT_odd_12_24 : checkPolyL3LinB 34 ⟨12, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨24, by omega⟩ - uNum ⟨12, by omega⟩ ⟨24, by omega⟩ J) = true := by
  have h1 : uNum ⟨12, by omega⟩ ⟨24, by omega⟩ = vecAt 12 24 uVec186 := rfl
  rw [h1]; exact hPPT_odd_12_24_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_13_25_raw : checkPolyL3LinB 34 ⟨13, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨13, by omega⟩ ⟨25, by omega⟩ + vecAt 13 25 uVec198 J) = true := by decide
lemma hPPT_even_13_25 : checkPolyL3LinB 34 ⟨13, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨13, by omega⟩ ⟨25, by omega⟩ + uNum ⟨13, by omega⟩ ⟨25, by omega⟩ J) = true := by
  have h1 : uNum ⟨13, by omega⟩ ⟨25, by omega⟩ = vecAt 13 25 uVec198 := rfl
  rw [h1]; exact hPPT_even_13_25_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_13_25_raw : checkPolyL3LinB 34 ⟨13, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨13, by omega⟩ ⟨25, by omega⟩ - vecAt 13 25 uVec198 J) = true := by decide
lemma hPPT_odd_13_25 : checkPolyL3LinB 34 ⟨13, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨13, by omega⟩ ⟨25, by omega⟩ - uNum ⟨13, by omega⟩ ⟨25, by omega⟩ J) = true := by
  have h1 : uNum ⟨13, by omega⟩ ⟨25, by omega⟩ = vecAt 13 25 uVec198 := rfl
  rw [h1]; exact hPPT_odd_13_25_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_14_28_raw : checkPolyL3LinB 34 ⟨14, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨14, by omega⟩ ⟨28, by omega⟩ + vecAt 14 28 uVec210 J) = true := by decide
lemma hPPT_even_14_28 : checkPolyL3LinB 34 ⟨14, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨14, by omega⟩ ⟨28, by omega⟩ + uNum ⟨14, by omega⟩ ⟨28, by omega⟩ J) = true := by
  have h1 : uNum ⟨14, by omega⟩ ⟨28, by omega⟩ = vecAt 14 28 uVec210 := rfl
  rw [h1]; exact hPPT_even_14_28_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_14_28_raw : checkPolyL3LinB 34 ⟨14, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨14, by omega⟩ ⟨28, by omega⟩ - vecAt 14 28 uVec210 J) = true := by decide
lemma hPPT_odd_14_28 : checkPolyL3LinB 34 ⟨14, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨14, by omega⟩ ⟨28, by omega⟩ - uNum ⟨14, by omega⟩ ⟨28, by omega⟩ J) = true := by
  have h1 : uNum ⟨14, by omega⟩ ⟨28, by omega⟩ = vecAt 14 28 uVec210 := rfl
  rw [h1]; exact hPPT_odd_14_28_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_15_31_raw : checkPolyL3LinB 34 ⟨15, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨15, by omega⟩ ⟨31, by omega⟩ + vecAt 15 31 uVec222 J) = true := by decide
lemma hPPT_even_15_31 : checkPolyL3LinB 34 ⟨15, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨15, by omega⟩ ⟨31, by omega⟩ + uNum ⟨15, by omega⟩ ⟨31, by omega⟩ J) = true := by
  have h1 : uNum ⟨15, by omega⟩ ⟨31, by omega⟩ = vecAt 15 31 uVec222 := rfl
  rw [h1]; exact hPPT_even_15_31_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_15_31_raw : checkPolyL3LinB 34 ⟨15, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨15, by omega⟩ ⟨31, by omega⟩ - vecAt 15 31 uVec222 J) = true := by decide
lemma hPPT_odd_15_31 : checkPolyL3LinB 34 ⟨15, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨15, by omega⟩ ⟨31, by omega⟩ - uNum ⟨15, by omega⟩ ⟨31, by omega⟩ J) = true := by
  have h1 : uNum ⟨15, by omega⟩ ⟨31, by omega⟩ = vecAt 15 31 uVec222 := rfl
  rw [h1]; exact hPPT_odd_15_31_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_17_17_raw : checkPolyL3LinB 34 ⟨17, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨17, by omega⟩ ⟨17, by omega⟩ + vecAt 17 17 uVec234 J) = true := by decide
lemma hPPT_even_17_17 : checkPolyL3LinB 34 ⟨17, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨17, by omega⟩ ⟨17, by omega⟩ + uNum ⟨17, by omega⟩ ⟨17, by omega⟩ J) = true := by
  have h1 : uNum ⟨17, by omega⟩ ⟨17, by omega⟩ = vecAt 17 17 uVec234 := rfl
  rw [h1]; exact hPPT_even_17_17_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_17_17_raw : checkPolyL3LinB 34 ⟨17, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨17, by omega⟩ ⟨17, by omega⟩ - vecAt 17 17 uVec234 J) = true := by decide
lemma hPPT_odd_17_17 : checkPolyL3LinB 34 ⟨17, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨17, by omega⟩ ⟨17, by omega⟩ - uNum ⟨17, by omega⟩ ⟨17, by omega⟩ J) = true := by
  have h1 : uNum ⟨17, by omega⟩ ⟨17, by omega⟩ = vecAt 17 17 uVec234 := rfl
  rw [h1]; exact hPPT_odd_17_17_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_18_24_raw : checkPolyL3LinB 34 ⟨18, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨18, by omega⟩ ⟨24, by omega⟩ + vecAt 18 24 uVec246 J) = true := by decide
lemma hPPT_even_18_24 : checkPolyL3LinB 34 ⟨18, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨18, by omega⟩ ⟨24, by omega⟩ + uNum ⟨18, by omega⟩ ⟨24, by omega⟩ J) = true := by
  have h1 : uNum ⟨18, by omega⟩ ⟨24, by omega⟩ = vecAt 18 24 uVec246 := rfl
  rw [h1]; exact hPPT_even_18_24_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_18_24_raw : checkPolyL3LinB 34 ⟨18, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨18, by omega⟩ ⟨24, by omega⟩ - vecAt 18 24 uVec246 J) = true := by decide
lemma hPPT_odd_18_24 : checkPolyL3LinB 34 ⟨18, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨18, by omega⟩ ⟨24, by omega⟩ - uNum ⟨18, by omega⟩ ⟨24, by omega⟩ J) = true := by
  have h1 : uNum ⟨18, by omega⟩ ⟨24, by omega⟩ = vecAt 18 24 uVec246 := rfl
  rw [h1]; exact hPPT_odd_18_24_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_19_31_raw : checkPolyL3LinB 34 ⟨19, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨19, by omega⟩ ⟨31, by omega⟩ + vecAt 19 31 uVec258 J) = true := by decide
lemma hPPT_even_19_31 : checkPolyL3LinB 34 ⟨19, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨19, by omega⟩ ⟨31, by omega⟩ + uNum ⟨19, by omega⟩ ⟨31, by omega⟩ J) = true := by
  have h1 : uNum ⟨19, by omega⟩ ⟨31, by omega⟩ = vecAt 19 31 uVec258 := rfl
  rw [h1]; exact hPPT_even_19_31_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_19_31_raw : checkPolyL3LinB 34 ⟨19, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨19, by omega⟩ ⟨31, by omega⟩ - vecAt 19 31 uVec258 J) = true := by decide
lemma hPPT_odd_19_31 : checkPolyL3LinB 34 ⟨19, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨19, by omega⟩ ⟨31, by omega⟩ - uNum ⟨19, by omega⟩ ⟨31, by omega⟩ J) = true := by
  have h1 : uNum ⟨19, by omega⟩ ⟨31, by omega⟩ = vecAt 19 31 uVec258 := rfl
  rw [h1]; exact hPPT_odd_19_31_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_21_25_raw : checkPolyL3LinB 34 ⟨21, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨21, by omega⟩ ⟨25, by omega⟩ + vecAt 21 25 uVec270 J) = true := by decide
lemma hPPT_even_21_25 : checkPolyL3LinB 34 ⟨21, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨21, by omega⟩ ⟨25, by omega⟩ + uNum ⟨21, by omega⟩ ⟨25, by omega⟩ J) = true := by
  have h1 : uNum ⟨21, by omega⟩ ⟨25, by omega⟩ = vecAt 21 25 uVec270 := rfl
  rw [h1]; exact hPPT_even_21_25_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_21_25_raw : checkPolyL3LinB 34 ⟨21, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨21, by omega⟩ ⟨25, by omega⟩ - vecAt 21 25 uVec270 J) = true := by decide
lemma hPPT_odd_21_25 : checkPolyL3LinB 34 ⟨21, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨21, by omega⟩ ⟨25, by omega⟩ - uNum ⟨21, by omega⟩ ⟨25, by omega⟩ J) = true := by
  have h1 : uNum ⟨21, by omega⟩ ⟨25, by omega⟩ = vecAt 21 25 uVec270 := rfl
  rw [h1]; exact hPPT_odd_21_25_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_23_23_raw : checkPolyL3LinB 34 ⟨23, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨23, by omega⟩ ⟨23, by omega⟩ + vecAt 23 23 uVec282 J) = true := by decide
lemma hPPT_even_23_23 : checkPolyL3LinB 34 ⟨23, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨23, by omega⟩ ⟨23, by omega⟩ + uNum ⟨23, by omega⟩ ⟨23, by omega⟩ J) = true := by
  have h1 : uNum ⟨23, by omega⟩ ⟨23, by omega⟩ = vecAt 23 23 uVec282 := rfl
  rw [h1]; exact hPPT_even_23_23_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_23_23_raw : checkPolyL3LinB 34 ⟨23, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨23, by omega⟩ ⟨23, by omega⟩ - vecAt 23 23 uVec282 J) = true := by decide
lemma hPPT_odd_23_23 : checkPolyL3LinB 34 ⟨23, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨23, by omega⟩ ⟨23, by omega⟩ - uNum ⟨23, by omega⟩ ⟨23, by omega⟩ J) = true := by
  have h1 : uNum ⟨23, by omega⟩ ⟨23, by omega⟩ = vecAt 23 23 uVec282 := rfl
  rw [h1]; exact hPPT_odd_23_23_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_25_25_raw : checkPolyL3LinB 34 ⟨25, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨25, by omega⟩ ⟨25, by omega⟩ + vecAt 25 25 uVec294 J) = true := by decide
lemma hPPT_even_25_25 : checkPolyL3LinB 34 ⟨25, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨25, by omega⟩ ⟨25, by omega⟩ + uNum ⟨25, by omega⟩ ⟨25, by omega⟩ J) = true := by
  have h1 : uNum ⟨25, by omega⟩ ⟨25, by omega⟩ = vecAt 25 25 uVec294 := rfl
  rw [h1]; exact hPPT_even_25_25_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_25_25_raw : checkPolyL3LinB 34 ⟨25, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨25, by omega⟩ ⟨25, by omega⟩ - vecAt 25 25 uVec294 J) = true := by decide
lemma hPPT_odd_25_25 : checkPolyL3LinB 34 ⟨25, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨25, by omega⟩ ⟨25, by omega⟩ - uNum ⟨25, by omega⟩ ⟨25, by omega⟩ J) = true := by
  have h1 : uNum ⟨25, by omega⟩ ⟨25, by omega⟩ = vecAt 25 25 uVec294 := rfl
  rw [h1]; exact hPPT_odd_25_25_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_27_31_raw : checkPolyL3LinB 34 ⟨27, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨27, by omega⟩ ⟨31, by omega⟩ + vecAt 27 31 uVec306 J) = true := by decide
lemma hPPT_even_27_31 : checkPolyL3LinB 34 ⟨27, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨27, by omega⟩ ⟨31, by omega⟩ + uNum ⟨27, by omega⟩ ⟨31, by omega⟩ J) = true := by
  have h1 : uNum ⟨27, by omega⟩ ⟨31, by omega⟩ = vecAt 27 31 uVec306 := rfl
  rw [h1]; exact hPPT_even_27_31_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_27_31_raw : checkPolyL3LinB 34 ⟨27, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨27, by omega⟩ ⟨31, by omega⟩ - vecAt 27 31 uVec306 J) = true := by decide
lemma hPPT_odd_27_31 : checkPolyL3LinB 34 ⟨27, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨27, by omega⟩ ⟨31, by omega⟩ - uNum ⟨27, by omega⟩ ⟨31, by omega⟩ J) = true := by
  have h1 : uNum ⟨27, by omega⟩ ⟨31, by omega⟩ = vecAt 27 31 uVec306 := rfl
  rw [h1]; exact hPPT_odd_27_31_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_31_31_raw : checkPolyL3LinB 34 ⟨31, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨31, by omega⟩ ⟨31, by omega⟩ + vecAt 31 31 uVec318 J) = true := by decide
lemma hPPT_even_31_31 : checkPolyL3LinB 34 ⟨31, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨31, by omega⟩ ⟨31, by omega⟩ + uNum ⟨31, by omega⟩ ⟨31, by omega⟩ J) = true := by
  have h1 : uNum ⟨31, by omega⟩ ⟨31, by omega⟩ = vecAt 31 31 uVec318 := rfl
  rw [h1]; exact hPPT_even_31_31_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_31_31_raw : checkPolyL3LinB 34 ⟨31, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨31, by omega⟩ ⟨31, by omega⟩ - vecAt 31 31 uVec318 J) = true := by decide
lemma hPPT_odd_31_31 : checkPolyL3LinB 34 ⟨31, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨31, by omega⟩ ⟨31, by omega⟩ - uNum ⟨31, by omega⟩ ⟨31, by omega⟩ J) = true := by
  have h1 : uNum ⟨31, by omega⟩ ⟨31, by omega⟩ = vecAt 31 31 uVec318 := rfl
  rw [h1]; exact hPPT_odd_31_31_raw

end PIQEC.Lower.N34
