import PIQEC.Lower.N34Blocks.DataWUQ

namespace PIQEC.Lower.N34
open PIQEC.Lower PIQEC.Lower.ThreeCopy

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_0_0_raw : checkPolyL3LinB 34 ⟨0, by omega⟩ ⟨0, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨0, by omega⟩ + vecAt 0 0 uVec0 J) = true := by decide
lemma hPPT_even_0_0 : checkPolyL3LinB 34 ⟨0, by omega⟩ ⟨0, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨0, by omega⟩ + uNum ⟨0, by omega⟩ ⟨0, by omega⟩ J) = true := by
  have h1 : uNum ⟨0, by omega⟩ ⟨0, by omega⟩ = vecAt 0 0 uVec0 := rfl
  rw [h1]; exact hPPT_even_0_0_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_0_0_raw : checkPolyL3LinB 34 ⟨0, by omega⟩ ⟨0, by omega⟩ fL3Z gL3Z [] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨0, by omega⟩ - vecAt 0 0 uVec0 J) = true := by decide
lemma hPPT_odd_0_0 : checkPolyL3LinB 34 ⟨0, by omega⟩ ⟨0, by omega⟩ fL3Z gL3Z [] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨0, by omega⟩ - uNum ⟨0, by omega⟩ ⟨0, by omega⟩ J) = true := by
  have h1 : uNum ⟨0, by omega⟩ ⟨0, by omega⟩ = vecAt 0 0 uVec0 := rfl
  rw [h1]; exact hPPT_odd_0_0_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_0_24_raw : checkPolyL3LinB 34 ⟨0, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨24, by omega⟩] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨24, by omega⟩ + vecAt 0 24 uVec12 J) = true := by decide
lemma hPPT_even_0_24 : checkPolyL3LinB 34 ⟨0, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨24, by omega⟩] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨24, by omega⟩ + uNum ⟨0, by omega⟩ ⟨24, by omega⟩ J) = true := by
  have h1 : uNum ⟨0, by omega⟩ ⟨24, by omega⟩ = vecAt 0 24 uVec12 := rfl
  rw [h1]; exact hPPT_even_0_24_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_0_24_raw : checkPolyL3LinB 34 ⟨0, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨24, by omega⟩ - vecAt 0 24 uVec12 J) = true := by decide
lemma hPPT_odd_0_24 : checkPolyL3LinB 34 ⟨0, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨24, by omega⟩ - uNum ⟨0, by omega⟩ ⟨24, by omega⟩ J) = true := by
  have h1 : uNum ⟨0, by omega⟩ ⟨24, by omega⟩ = vecAt 0 24 uVec12 := rfl
  rw [h1]; exact hPPT_odd_0_24_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_1_13_raw : checkPolyL3LinB 34 ⟨1, by omega⟩ ⟨13, by omega⟩ fL3Z gL3Z [⟨12, by omega⟩, ⟨14, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨13, by omega⟩ + vecAt 1 13 uVec24 J) = true := by decide
lemma hPPT_even_1_13 : checkPolyL3LinB 34 ⟨1, by omega⟩ ⟨13, by omega⟩ fL3Z gL3Z [⟨12, by omega⟩, ⟨14, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨13, by omega⟩ + uNum ⟨1, by omega⟩ ⟨13, by omega⟩ J) = true := by
  have h1 : uNum ⟨1, by omega⟩ ⟨13, by omega⟩ = vecAt 1 13 uVec24 := rfl
  rw [h1]; exact hPPT_even_1_13_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_1_13_raw : checkPolyL3LinB 34 ⟨1, by omega⟩ ⟨13, by omega⟩ fL3Z gL3Z [⟨13, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨13, by omega⟩ - vecAt 1 13 uVec24 J) = true := by decide
lemma hPPT_odd_1_13 : checkPolyL3LinB 34 ⟨1, by omega⟩ ⟨13, by omega⟩ fL3Z gL3Z [⟨13, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨13, by omega⟩ - uNum ⟨1, by omega⟩ ⟨13, by omega⟩ J) = true := by
  have h1 : uNum ⟨1, by omega⟩ ⟨13, by omega⟩ = vecAt 1 13 uVec24 := rfl
  rw [h1]; exact hPPT_odd_1_13_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_2_4_raw : checkPolyL3LinB 34 ⟨2, by omega⟩ ⟨4, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨4, by omega⟩ + vecAt 2 4 uVec36 J) = true := by decide
lemma hPPT_even_2_4 : checkPolyL3LinB 34 ⟨2, by omega⟩ ⟨4, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨4, by omega⟩ + uNum ⟨2, by omega⟩ ⟨4, by omega⟩ J) = true := by
  have h1 : uNum ⟨2, by omega⟩ ⟨4, by omega⟩ = vecAt 2 4 uVec36 := rfl
  rw [h1]; exact hPPT_even_2_4_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_2_4_raw : checkPolyL3LinB 34 ⟨2, by omega⟩ ⟨4, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨4, by omega⟩ - vecAt 2 4 uVec36 J) = true := by decide
lemma hPPT_odd_2_4 : checkPolyL3LinB 34 ⟨2, by omega⟩ ⟨4, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨4, by omega⟩ - uNum ⟨2, by omega⟩ ⟨4, by omega⟩ J) = true := by
  have h1 : uNum ⟨2, by omega⟩ ⟨4, by omega⟩ = vecAt 2 4 uVec36 := rfl
  rw [h1]; exact hPPT_odd_2_4_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_2_28_raw : checkPolyL3LinB 34 ⟨2, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨28, by omega⟩ + vecAt 2 28 uVec48 J) = true := by decide
lemma hPPT_even_2_28 : checkPolyL3LinB 34 ⟨2, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨28, by omega⟩ + uNum ⟨2, by omega⟩ ⟨28, by omega⟩ J) = true := by
  have h1 : uNum ⟨2, by omega⟩ ⟨28, by omega⟩ = vecAt 2 28 uVec48 := rfl
  rw [h1]; exact hPPT_even_2_28_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_2_28_raw : checkPolyL3LinB 34 ⟨2, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨27, by omega⟩, ⟨29, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨28, by omega⟩ - vecAt 2 28 uVec48 J) = true := by decide
lemma hPPT_odd_2_28 : checkPolyL3LinB 34 ⟨2, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨27, by omega⟩, ⟨29, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨28, by omega⟩ - uNum ⟨2, by omega⟩ ⟨28, by omega⟩ J) = true := by
  have h1 : uNum ⟨2, by omega⟩ ⟨28, by omega⟩ = vecAt 2 28 uVec48 := rfl
  rw [h1]; exact hPPT_odd_2_28_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_3_19_raw : checkPolyL3LinB 34 ⟨3, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨19, by omega⟩ + vecAt 3 19 uVec60 J) = true := by decide
lemma hPPT_even_3_19 : checkPolyL3LinB 34 ⟨3, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨19, by omega⟩ + uNum ⟨3, by omega⟩ ⟨19, by omega⟩ J) = true := by
  have h1 : uNum ⟨3, by omega⟩ ⟨19, by omega⟩ = vecAt 3 19 uVec60 := rfl
  rw [h1]; exact hPPT_even_3_19_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_3_19_raw : checkPolyL3LinB 34 ⟨3, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨19, by omega⟩ - vecAt 3 19 uVec60 J) = true := by decide
lemma hPPT_odd_3_19 : checkPolyL3LinB 34 ⟨3, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨19, by omega⟩ - uNum ⟨3, by omega⟩ ⟨19, by omega⟩ J) = true := by
  have h1 : uNum ⟨3, by omega⟩ ⟨19, by omega⟩ = vecAt 3 19 uVec60 := rfl
  rw [h1]; exact hPPT_odd_3_19_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_4_12_raw : checkPolyL3LinB 34 ⟨4, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨12, by omega⟩ + vecAt 4 12 uVec72 J) = true := by decide
lemma hPPT_even_4_12 : checkPolyL3LinB 34 ⟨4, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨12, by omega⟩ + uNum ⟨4, by omega⟩ ⟨12, by omega⟩ J) = true := by
  have h1 : uNum ⟨4, by omega⟩ ⟨12, by omega⟩ = vecAt 4 12 uVec72 := rfl
  rw [h1]; exact hPPT_even_4_12_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_4_12_raw : checkPolyL3LinB 34 ⟨4, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨12, by omega⟩ - vecAt 4 12 uVec72 J) = true := by decide
lemma hPPT_odd_4_12 : checkPolyL3LinB 34 ⟨4, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨12, by omega⟩ - uNum ⟨4, by omega⟩ ⟨12, by omega⟩ J) = true := by
  have h1 : uNum ⟨4, by omega⟩ ⟨12, by omega⟩ = vecAt 4 12 uVec72 := rfl
  rw [h1]; exact hPPT_odd_4_12_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_5_5_raw : checkPolyL3LinB 34 ⟨5, by omega⟩ ⟨5, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨5, by omega⟩ + vecAt 5 5 uVec84 J) = true := by decide
lemma hPPT_even_5_5 : checkPolyL3LinB 34 ⟨5, by omega⟩ ⟨5, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨5, by omega⟩ + uNum ⟨5, by omega⟩ ⟨5, by omega⟩ J) = true := by
  have h1 : uNum ⟨5, by omega⟩ ⟨5, by omega⟩ = vecAt 5 5 uVec84 := rfl
  rw [h1]; exact hPPT_even_5_5_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_5_5_raw : checkPolyL3LinB 34 ⟨5, by omega⟩ ⟨5, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨5, by omega⟩ - vecAt 5 5 uVec84 J) = true := by decide
lemma hPPT_odd_5_5 : checkPolyL3LinB 34 ⟨5, by omega⟩ ⟨5, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨5, by omega⟩ - uNum ⟨5, by omega⟩ ⟨5, by omega⟩ J) = true := by
  have h1 : uNum ⟨5, by omega⟩ ⟨5, by omega⟩ = vecAt 5 5 uVec84 := rfl
  rw [h1]; exact hPPT_odd_5_5_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_5_29_raw : checkPolyL3LinB 34 ⟨5, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨29, by omega⟩ + vecAt 5 29 uVec96 J) = true := by decide
lemma hPPT_even_5_29 : checkPolyL3LinB 34 ⟨5, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨29, by omega⟩ + uNum ⟨5, by omega⟩ ⟨29, by omega⟩ J) = true := by
  have h1 : uNum ⟨5, by omega⟩ ⟨29, by omega⟩ = vecAt 5 29 uVec96 := rfl
  rw [h1]; exact hPPT_even_5_29_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_5_29_raw : checkPolyL3LinB 34 ⟨5, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨29, by omega⟩ - vecAt 5 29 uVec96 J) = true := by decide
lemma hPPT_odd_5_29 : checkPolyL3LinB 34 ⟨5, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨29, by omega⟩ - uNum ⟨5, by omega⟩ ⟨29, by omega⟩ J) = true := by
  have h1 : uNum ⟨5, by omega⟩ ⟨29, by omega⟩ = vecAt 5 29 uVec96 := rfl
  rw [h1]; exact hPPT_odd_5_29_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_6_24_raw : checkPolyL3LinB 34 ⟨6, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨24, by omega⟩ + vecAt 6 24 uVec108 J) = true := by decide
lemma hPPT_even_6_24 : checkPolyL3LinB 34 ⟨6, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨24, by omega⟩ + uNum ⟨6, by omega⟩ ⟨24, by omega⟩ J) = true := by
  have h1 : uNum ⟨6, by omega⟩ ⟨24, by omega⟩ = vecAt 6 24 uVec108 := rfl
  rw [h1]; exact hPPT_even_6_24_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_6_24_raw : checkPolyL3LinB 34 ⟨6, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨24, by omega⟩ - vecAt 6 24 uVec108 J) = true := by decide
lemma hPPT_odd_6_24 : checkPolyL3LinB 34 ⟨6, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨24, by omega⟩ - uNum ⟨6, by omega⟩ ⟨24, by omega⟩ J) = true := by
  have h1 : uNum ⟨6, by omega⟩ ⟨24, by omega⟩ = vecAt 6 24 uVec108 := rfl
  rw [h1]; exact hPPT_odd_6_24_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_7_19_raw : checkPolyL3LinB 34 ⟨7, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨19, by omega⟩ + vecAt 7 19 uVec120 J) = true := by decide
lemma hPPT_even_7_19 : checkPolyL3LinB 34 ⟨7, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨19, by omega⟩ + uNum ⟨7, by omega⟩ ⟨19, by omega⟩ J) = true := by
  have h1 : uNum ⟨7, by omega⟩ ⟨19, by omega⟩ = vecAt 7 19 uVec120 := rfl
  rw [h1]; exact hPPT_even_7_19_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_7_19_raw : checkPolyL3LinB 34 ⟨7, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨19, by omega⟩ - vecAt 7 19 uVec120 J) = true := by decide
lemma hPPT_odd_7_19 : checkPolyL3LinB 34 ⟨7, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨19, by omega⟩ - uNum ⟨7, by omega⟩ ⟨19, by omega⟩ J) = true := by
  have h1 : uNum ⟨7, by omega⟩ ⟨19, by omega⟩ = vecAt 7 19 uVec120 := rfl
  rw [h1]; exact hPPT_odd_7_19_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_8_16_raw : checkPolyL3LinB 34 ⟨8, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨16, by omega⟩ + vecAt 8 16 uVec132 J) = true := by decide
lemma hPPT_even_8_16 : checkPolyL3LinB 34 ⟨8, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨16, by omega⟩ + uNum ⟨8, by omega⟩ ⟨16, by omega⟩ J) = true := by
  have h1 : uNum ⟨8, by omega⟩ ⟨16, by omega⟩ = vecAt 8 16 uVec132 := rfl
  rw [h1]; exact hPPT_even_8_16_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_8_16_raw : checkPolyL3LinB 34 ⟨8, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨16, by omega⟩ - vecAt 8 16 uVec132 J) = true := by decide
lemma hPPT_odd_8_16 : checkPolyL3LinB 34 ⟨8, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨16, by omega⟩ - uNum ⟨8, by omega⟩ ⟨16, by omega⟩ J) = true := by
  have h1 : uNum ⟨8, by omega⟩ ⟨16, by omega⟩ = vecAt 8 16 uVec132 := rfl
  rw [h1]; exact hPPT_odd_8_16_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_9_13_raw : checkPolyL3LinB 34 ⟨9, by omega⟩ ⟨13, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨13, by omega⟩ + vecAt 9 13 uVec144 J) = true := by decide
lemma hPPT_even_9_13 : checkPolyL3LinB 34 ⟨9, by omega⟩ ⟨13, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨13, by omega⟩ + uNum ⟨9, by omega⟩ ⟨13, by omega⟩ J) = true := by
  have h1 : uNum ⟨9, by omega⟩ ⟨13, by omega⟩ = vecAt 9 13 uVec144 := rfl
  rw [h1]; exact hPPT_even_9_13_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_9_13_raw : checkPolyL3LinB 34 ⟨9, by omega⟩ ⟨13, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨13, by omega⟩ - vecAt 9 13 uVec144 J) = true := by decide
lemma hPPT_odd_9_13 : checkPolyL3LinB 34 ⟨9, by omega⟩ ⟨13, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨13, by omega⟩ - uNum ⟨9, by omega⟩ ⟨13, by omega⟩ J) = true := by
  have h1 : uNum ⟨9, by omega⟩ ⟨13, by omega⟩ = vecAt 9 13 uVec144 := rfl
  rw [h1]; exact hPPT_odd_9_13_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_10_12_raw : checkPolyL3LinB 34 ⟨10, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨12, by omega⟩ + vecAt 10 12 uVec156 J) = true := by decide
lemma hPPT_even_10_12 : checkPolyL3LinB 34 ⟨10, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨12, by omega⟩ + uNum ⟨10, by omega⟩ ⟨12, by omega⟩ J) = true := by
  have h1 : uNum ⟨10, by omega⟩ ⟨12, by omega⟩ = vecAt 10 12 uVec156 := rfl
  rw [h1]; exact hPPT_even_10_12_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_10_12_raw : checkPolyL3LinB 34 ⟨10, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨12, by omega⟩ - vecAt 10 12 uVec156 J) = true := by decide
lemma hPPT_odd_10_12 : checkPolyL3LinB 34 ⟨10, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨12, by omega⟩ - uNum ⟨10, by omega⟩ ⟨12, by omega⟩ J) = true := by
  have h1 : uNum ⟨10, by omega⟩ ⟨12, by omega⟩ = vecAt 10 12 uVec156 := rfl
  rw [h1]; exact hPPT_odd_10_12_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_11_11_raw : checkPolyL3LinB 34 ⟨11, by omega⟩ ⟨11, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨11, by omega⟩ + vecAt 11 11 uVec168 J) = true := by decide
lemma hPPT_even_11_11 : checkPolyL3LinB 34 ⟨11, by omega⟩ ⟨11, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨11, by omega⟩ + uNum ⟨11, by omega⟩ ⟨11, by omega⟩ J) = true := by
  have h1 : uNum ⟨11, by omega⟩ ⟨11, by omega⟩ = vecAt 11 11 uVec168 := rfl
  rw [h1]; exact hPPT_even_11_11_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_11_11_raw : checkPolyL3LinB 34 ⟨11, by omega⟩ ⟨11, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨11, by omega⟩ - vecAt 11 11 uVec168 J) = true := by decide
lemma hPPT_odd_11_11 : checkPolyL3LinB 34 ⟨11, by omega⟩ ⟨11, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨11, by omega⟩ - uNum ⟨11, by omega⟩ ⟨11, by omega⟩ J) = true := by
  have h1 : uNum ⟨11, by omega⟩ ⟨11, by omega⟩ = vecAt 11 11 uVec168 := rfl
  rw [h1]; exact hPPT_odd_11_11_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_12_12_raw : checkPolyL3LinB 34 ⟨12, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨12, by omega⟩ + vecAt 12 12 uVec180 J) = true := by decide
lemma hPPT_even_12_12 : checkPolyL3LinB 34 ⟨12, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨12, by omega⟩ + uNum ⟨12, by omega⟩ ⟨12, by omega⟩ J) = true := by
  have h1 : uNum ⟨12, by omega⟩ ⟨12, by omega⟩ = vecAt 12 12 uVec180 := rfl
  rw [h1]; exact hPPT_even_12_12_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_12_12_raw : checkPolyL3LinB 34 ⟨12, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨12, by omega⟩ - vecAt 12 12 uVec180 J) = true := by decide
lemma hPPT_odd_12_12 : checkPolyL3LinB 34 ⟨12, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨12, by omega⟩ - uNum ⟨12, by omega⟩ ⟨12, by omega⟩ J) = true := by
  have h1 : uNum ⟨12, by omega⟩ ⟨12, by omega⟩ = vecAt 12 12 uVec180 := rfl
  rw [h1]; exact hPPT_odd_12_12_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_13_13_raw : checkPolyL3LinB 34 ⟨13, by omega⟩ ⟨13, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩] (fun J => kQU * qNum J ⟨13, by omega⟩ ⟨13, by omega⟩ + vecAt 13 13 uVec192 J) = true := by decide
lemma hPPT_even_13_13 : checkPolyL3LinB 34 ⟨13, by omega⟩ ⟨13, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩] (fun J => kQU * qNum J ⟨13, by omega⟩ ⟨13, by omega⟩ + uNum ⟨13, by omega⟩ ⟨13, by omega⟩ J) = true := by
  have h1 : uNum ⟨13, by omega⟩ ⟨13, by omega⟩ = vecAt 13 13 uVec192 := rfl
  rw [h1]; exact hPPT_even_13_13_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_13_13_raw : checkPolyL3LinB 34 ⟨13, by omega⟩ ⟨13, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩] (fun J => kQU * qNum J ⟨13, by omega⟩ ⟨13, by omega⟩ - vecAt 13 13 uVec192 J) = true := by decide
lemma hPPT_odd_13_13 : checkPolyL3LinB 34 ⟨13, by omega⟩ ⟨13, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩] (fun J => kQU * qNum J ⟨13, by omega⟩ ⟨13, by omega⟩ - uNum ⟨13, by omega⟩ ⟨13, by omega⟩ J) = true := by
  have h1 : uNum ⟨13, by omega⟩ ⟨13, by omega⟩ = vecAt 13 13 uVec192 := rfl
  rw [h1]; exact hPPT_odd_13_13_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_14_16_raw : checkPolyL3LinB 34 ⟨14, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩] (fun J => kQU * qNum J ⟨14, by omega⟩ ⟨16, by omega⟩ + vecAt 14 16 uVec204 J) = true := by decide
lemma hPPT_even_14_16 : checkPolyL3LinB 34 ⟨14, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩] (fun J => kQU * qNum J ⟨14, by omega⟩ ⟨16, by omega⟩ + uNum ⟨14, by omega⟩ ⟨16, by omega⟩ J) = true := by
  have h1 : uNum ⟨14, by omega⟩ ⟨16, by omega⟩ = vecAt 14 16 uVec204 := rfl
  rw [h1]; exact hPPT_even_14_16_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_14_16_raw : checkPolyL3LinB 34 ⟨14, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩] (fun J => kQU * qNum J ⟨14, by omega⟩ ⟨16, by omega⟩ - vecAt 14 16 uVec204 J) = true := by decide
lemma hPPT_odd_14_16 : checkPolyL3LinB 34 ⟨14, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩] (fun J => kQU * qNum J ⟨14, by omega⟩ ⟨16, by omega⟩ - uNum ⟨14, by omega⟩ ⟨16, by omega⟩ J) = true := by
  have h1 : uNum ⟨14, by omega⟩ ⟨16, by omega⟩ = vecAt 14 16 uVec204 := rfl
  rw [h1]; exact hPPT_odd_14_16_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_15_19_raw : checkPolyL3LinB 34 ⟨15, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨15, by omega⟩ ⟨19, by omega⟩ + vecAt 15 19 uVec216 J) = true := by decide
lemma hPPT_even_15_19 : checkPolyL3LinB 34 ⟨15, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨15, by omega⟩ ⟨19, by omega⟩ + uNum ⟨15, by omega⟩ ⟨19, by omega⟩ J) = true := by
  have h1 : uNum ⟨15, by omega⟩ ⟨19, by omega⟩ = vecAt 15 19 uVec216 := rfl
  rw [h1]; exact hPPT_even_15_19_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_15_19_raw : checkPolyL3LinB 34 ⟨15, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨15, by omega⟩ ⟨19, by omega⟩ - vecAt 15 19 uVec216 J) = true := by decide
lemma hPPT_odd_15_19 : checkPolyL3LinB 34 ⟨15, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨15, by omega⟩ ⟨19, by omega⟩ - uNum ⟨15, by omega⟩ ⟨19, by omega⟩ J) = true := by
  have h1 : uNum ⟨15, by omega⟩ ⟨19, by omega⟩ = vecAt 15 19 uVec216 := rfl
  rw [h1]; exact hPPT_odd_15_19_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_16_24_raw : checkPolyL3LinB 34 ⟨16, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨16, by omega⟩ ⟨24, by omega⟩ + vecAt 16 24 uVec228 J) = true := by decide
lemma hPPT_even_16_24 : checkPolyL3LinB 34 ⟨16, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨16, by omega⟩ ⟨24, by omega⟩ + uNum ⟨16, by omega⟩ ⟨24, by omega⟩ J) = true := by
  have h1 : uNum ⟨16, by omega⟩ ⟨24, by omega⟩ = vecAt 16 24 uVec228 := rfl
  rw [h1]; exact hPPT_even_16_24_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_16_24_raw : checkPolyL3LinB 34 ⟨16, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨16, by omega⟩ ⟨24, by omega⟩ - vecAt 16 24 uVec228 J) = true := by decide
lemma hPPT_odd_16_24 : checkPolyL3LinB 34 ⟨16, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨16, by omega⟩ ⟨24, by omega⟩ - uNum ⟨16, by omega⟩ ⟨24, by omega⟩ J) = true := by
  have h1 : uNum ⟨16, by omega⟩ ⟨24, by omega⟩ = vecAt 16 24 uVec228 := rfl
  rw [h1]; exact hPPT_odd_16_24_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_17_29_raw : checkPolyL3LinB 34 ⟨17, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨17, by omega⟩ ⟨29, by omega⟩ + vecAt 17 29 uVec240 J) = true := by decide
lemma hPPT_even_17_29 : checkPolyL3LinB 34 ⟨17, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨17, by omega⟩ ⟨29, by omega⟩ + uNum ⟨17, by omega⟩ ⟨29, by omega⟩ J) = true := by
  have h1 : uNum ⟨17, by omega⟩ ⟨29, by omega⟩ = vecAt 17 29 uVec240 := rfl
  rw [h1]; exact hPPT_even_17_29_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_17_29_raw : checkPolyL3LinB 34 ⟨17, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨17, by omega⟩ ⟨29, by omega⟩ - vecAt 17 29 uVec240 J) = true := by decide
lemma hPPT_odd_17_29 : checkPolyL3LinB 34 ⟨17, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨17, by omega⟩ ⟨29, by omega⟩ - uNum ⟨17, by omega⟩ ⟨29, by omega⟩ J) = true := by
  have h1 : uNum ⟨17, by omega⟩ ⟨29, by omega⟩ = vecAt 17 29 uVec240 := rfl
  rw [h1]; exact hPPT_odd_17_29_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_19_19_raw : checkPolyL3LinB 34 ⟨19, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨19, by omega⟩ ⟨19, by omega⟩ + vecAt 19 19 uVec252 J) = true := by decide
lemma hPPT_even_19_19 : checkPolyL3LinB 34 ⟨19, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨19, by omega⟩ ⟨19, by omega⟩ + uNum ⟨19, by omega⟩ ⟨19, by omega⟩ J) = true := by
  have h1 : uNum ⟨19, by omega⟩ ⟨19, by omega⟩ = vecAt 19 19 uVec252 := rfl
  rw [h1]; exact hPPT_even_19_19_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_19_19_raw : checkPolyL3LinB 34 ⟨19, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨19, by omega⟩ ⟨19, by omega⟩ - vecAt 19 19 uVec252 J) = true := by decide
lemma hPPT_odd_19_19 : checkPolyL3LinB 34 ⟨19, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨19, by omega⟩ ⟨19, by omega⟩ - uNum ⟨19, by omega⟩ ⟨19, by omega⟩ J) = true := by
  have h1 : uNum ⟨19, by omega⟩ ⟨19, by omega⟩ = vecAt 19 19 uVec252 := rfl
  rw [h1]; exact hPPT_odd_19_19_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_20_28_raw : checkPolyL3LinB 34 ⟨20, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨20, by omega⟩ ⟨28, by omega⟩ + vecAt 20 28 uVec264 J) = true := by decide
lemma hPPT_even_20_28 : checkPolyL3LinB 34 ⟨20, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨20, by omega⟩ ⟨28, by omega⟩ + uNum ⟨20, by omega⟩ ⟨28, by omega⟩ J) = true := by
  have h1 : uNum ⟨20, by omega⟩ ⟨28, by omega⟩ = vecAt 20 28 uVec264 := rfl
  rw [h1]; exact hPPT_even_20_28_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_20_28_raw : checkPolyL3LinB 34 ⟨20, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨20, by omega⟩ ⟨28, by omega⟩ - vecAt 20 28 uVec264 J) = true := by decide
lemma hPPT_odd_20_28 : checkPolyL3LinB 34 ⟨20, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨20, by omega⟩ ⟨28, by omega⟩ - uNum ⟨20, by omega⟩ ⟨28, by omega⟩ J) = true := by
  have h1 : uNum ⟨20, by omega⟩ ⟨28, by omega⟩ = vecAt 20 28 uVec264 := rfl
  rw [h1]; exact hPPT_odd_20_28_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_22_24_raw : checkPolyL3LinB 34 ⟨22, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨22, by omega⟩ ⟨24, by omega⟩ + vecAt 22 24 uVec276 J) = true := by decide
lemma hPPT_even_22_24 : checkPolyL3LinB 34 ⟨22, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨22, by omega⟩ ⟨24, by omega⟩ + uNum ⟨22, by omega⟩ ⟨24, by omega⟩ J) = true := by
  have h1 : uNum ⟨22, by omega⟩ ⟨24, by omega⟩ = vecAt 22 24 uVec276 := rfl
  rw [h1]; exact hPPT_even_22_24_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_22_24_raw : checkPolyL3LinB 34 ⟨22, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨22, by omega⟩ ⟨24, by omega⟩ - vecAt 22 24 uVec276 J) = true := by decide
lemma hPPT_odd_22_24 : checkPolyL3LinB 34 ⟨22, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨22, by omega⟩ ⟨24, by omega⟩ - uNum ⟨22, by omega⟩ ⟨24, by omega⟩ J) = true := by
  have h1 : uNum ⟨22, by omega⟩ ⟨24, by omega⟩ = vecAt 22 24 uVec276 := rfl
  rw [h1]; exact hPPT_odd_22_24_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_24_24_raw : checkPolyL3LinB 34 ⟨24, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨24, by omega⟩ ⟨24, by omega⟩ + vecAt 24 24 uVec288 J) = true := by decide
lemma hPPT_even_24_24 : checkPolyL3LinB 34 ⟨24, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨24, by omega⟩ ⟨24, by omega⟩ + uNum ⟨24, by omega⟩ ⟨24, by omega⟩ J) = true := by
  have h1 : uNum ⟨24, by omega⟩ ⟨24, by omega⟩ = vecAt 24 24 uVec288 := rfl
  rw [h1]; exact hPPT_even_24_24_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_24_24_raw : checkPolyL3LinB 34 ⟨24, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨24, by omega⟩ ⟨24, by omega⟩ - vecAt 24 24 uVec288 J) = true := by decide
lemma hPPT_odd_24_24 : checkPolyL3LinB 34 ⟨24, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨24, by omega⟩ ⟨24, by omega⟩ - uNum ⟨24, by omega⟩ ⟨24, by omega⟩ J) = true := by
  have h1 : uNum ⟨24, by omega⟩ ⟨24, by omega⟩ = vecAt 24 24 uVec288 := rfl
  rw [h1]; exact hPPT_odd_24_24_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_26_28_raw : checkPolyL3LinB 34 ⟨26, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨26, by omega⟩ ⟨28, by omega⟩ + vecAt 26 28 uVec300 J) = true := by decide
lemma hPPT_even_26_28 : checkPolyL3LinB 34 ⟨26, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨26, by omega⟩ ⟨28, by omega⟩ + uNum ⟨26, by omega⟩ ⟨28, by omega⟩ J) = true := by
  have h1 : uNum ⟨26, by omega⟩ ⟨28, by omega⟩ = vecAt 26 28 uVec300 := rfl
  rw [h1]; exact hPPT_even_26_28_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_26_28_raw : checkPolyL3LinB 34 ⟨26, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨26, by omega⟩ ⟨28, by omega⟩ - vecAt 26 28 uVec300 J) = true := by decide
lemma hPPT_odd_26_28 : checkPolyL3LinB 34 ⟨26, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨26, by omega⟩ ⟨28, by omega⟩ - uNum ⟨26, by omega⟩ ⟨28, by omega⟩ J) = true := by
  have h1 : uNum ⟨26, by omega⟩ ⟨28, by omega⟩ = vecAt 26 28 uVec300 := rfl
  rw [h1]; exact hPPT_odd_26_28_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_29_29_raw : checkPolyL3LinB 34 ⟨29, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨29, by omega⟩ ⟨29, by omega⟩ + vecAt 29 29 uVec312 J) = true := by decide
lemma hPPT_even_29_29 : checkPolyL3LinB 34 ⟨29, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨29, by omega⟩ ⟨29, by omega⟩ + uNum ⟨29, by omega⟩ ⟨29, by omega⟩ J) = true := by
  have h1 : uNum ⟨29, by omega⟩ ⟨29, by omega⟩ = vecAt 29 29 uVec312 := rfl
  rw [h1]; exact hPPT_even_29_29_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_29_29_raw : checkPolyL3LinB 34 ⟨29, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨29, by omega⟩ ⟨29, by omega⟩ - vecAt 29 29 uVec312 J) = true := by decide
lemma hPPT_odd_29_29 : checkPolyL3LinB 34 ⟨29, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨29, by omega⟩ ⟨29, by omega⟩ - uNum ⟨29, by omega⟩ ⟨29, by omega⟩ J) = true := by
  have h1 : uNum ⟨29, by omega⟩ ⟨29, by omega⟩ = vecAt 29 29 uVec312 := rfl
  rw [h1]; exact hPPT_odd_29_29_raw

end PIQEC.Lower.N34
