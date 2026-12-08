import PIQEC.Lower.N33Blocks.DataWUQ

namespace PIQEC.Lower.N33
open PIQEC.Lower PIQEC.Lower.ThreeCopy

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_0_0_raw : checkPolyL3LinB 33 ⟨0, by omega⟩ ⟨0, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨0, by omega⟩ + vecAt 0 0 uVec0 J) = true := by decide
lemma hPPT_even_0_0 : checkPolyL3LinB 33 ⟨0, by omega⟩ ⟨0, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨0, by omega⟩ + uNum ⟨0, by omega⟩ ⟨0, by omega⟩ J) = true := by
  have h1 : uNum ⟨0, by omega⟩ ⟨0, by omega⟩ = vecAt 0 0 uVec0 := rfl
  rw [h1]; exact hPPT_even_0_0_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_0_0_raw : checkPolyL3LinB 33 ⟨0, by omega⟩ ⟨0, by omega⟩ fL3Z gL3Z [] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨0, by omega⟩ - vecAt 0 0 uVec0 J) = true := by decide
lemma hPPT_odd_0_0 : checkPolyL3LinB 33 ⟨0, by omega⟩ ⟨0, by omega⟩ fL3Z gL3Z [] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨0, by omega⟩ - uNum ⟨0, by omega⟩ ⟨0, by omega⟩ J) = true := by
  have h1 : uNum ⟨0, by omega⟩ ⟨0, by omega⟩ = vecAt 0 0 uVec0 := rfl
  rw [h1]; exact hPPT_odd_0_0_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_0_24_raw : checkPolyL3LinB 33 ⟨0, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨24, by omega⟩] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨24, by omega⟩ + vecAt 0 24 uVec12 J) = true := by decide
lemma hPPT_even_0_24 : checkPolyL3LinB 33 ⟨0, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨24, by omega⟩] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨24, by omega⟩ + uNum ⟨0, by omega⟩ ⟨24, by omega⟩ J) = true := by
  have h1 : uNum ⟨0, by omega⟩ ⟨24, by omega⟩ = vecAt 0 24 uVec12 := rfl
  rw [h1]; exact hPPT_even_0_24_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_0_24_raw : checkPolyL3LinB 33 ⟨0, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨24, by omega⟩ - vecAt 0 24 uVec12 J) = true := by decide
lemma hPPT_odd_0_24 : checkPolyL3LinB 33 ⟨0, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨24, by omega⟩ - uNum ⟨0, by omega⟩ ⟨24, by omega⟩ J) = true := by
  have h1 : uNum ⟨0, by omega⟩ ⟨24, by omega⟩ = vecAt 0 24 uVec12 := rfl
  rw [h1]; exact hPPT_odd_0_24_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_1_15_raw : checkPolyL3LinB 33 ⟨1, by omega⟩ ⟨15, by omega⟩ fL3Z gL3Z [⟨14, by omega⟩, ⟨16, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨15, by omega⟩ + vecAt 1 15 uVec24 J) = true := by decide
lemma hPPT_even_1_15 : checkPolyL3LinB 33 ⟨1, by omega⟩ ⟨15, by omega⟩ fL3Z gL3Z [⟨14, by omega⟩, ⟨16, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨15, by omega⟩ + uNum ⟨1, by omega⟩ ⟨15, by omega⟩ J) = true := by
  have h1 : uNum ⟨1, by omega⟩ ⟨15, by omega⟩ = vecAt 1 15 uVec24 := rfl
  rw [h1]; exact hPPT_even_1_15_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_1_15_raw : checkPolyL3LinB 33 ⟨1, by omega⟩ ⟨15, by omega⟩ fL3Z gL3Z [⟨15, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨15, by omega⟩ - vecAt 1 15 uVec24 J) = true := by decide
lemma hPPT_odd_1_15 : checkPolyL3LinB 33 ⟨1, by omega⟩ ⟨15, by omega⟩ fL3Z gL3Z [⟨15, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨15, by omega⟩ - uNum ⟨1, by omega⟩ ⟨15, by omega⟩ J) = true := by
  have h1 : uNum ⟨1, by omega⟩ ⟨15, by omega⟩ = vecAt 1 15 uVec24 := rfl
  rw [h1]; exact hPPT_odd_1_15_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_2_6_raw : checkPolyL3LinB 33 ⟨2, by omega⟩ ⟨6, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨6, by omega⟩ + vecAt 2 6 uVec36 J) = true := by decide
lemma hPPT_even_2_6 : checkPolyL3LinB 33 ⟨2, by omega⟩ ⟨6, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨6, by omega⟩ + uNum ⟨2, by omega⟩ ⟨6, by omega⟩ J) = true := by
  have h1 : uNum ⟨2, by omega⟩ ⟨6, by omega⟩ = vecAt 2 6 uVec36 := rfl
  rw [h1]; exact hPPT_even_2_6_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_2_6_raw : checkPolyL3LinB 33 ⟨2, by omega⟩ ⟨6, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨6, by omega⟩ - vecAt 2 6 uVec36 J) = true := by decide
lemma hPPT_odd_2_6 : checkPolyL3LinB 33 ⟨2, by omega⟩ ⟨6, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨6, by omega⟩ - uNum ⟨2, by omega⟩ ⟨6, by omega⟩ J) = true := by
  have h1 : uNum ⟨2, by omega⟩ ⟨6, by omega⟩ = vecAt 2 6 uVec36 := rfl
  rw [h1]; exact hPPT_odd_2_6_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_2_30_raw : checkPolyL3LinB 33 ⟨2, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨30, by omega⟩ + vecAt 2 30 uVec48 J) = true := by decide
lemma hPPT_even_2_30 : checkPolyL3LinB 33 ⟨2, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨30, by omega⟩ + uNum ⟨2, by omega⟩ ⟨30, by omega⟩ J) = true := by
  have h1 : uNum ⟨2, by omega⟩ ⟨30, by omega⟩ = vecAt 2 30 uVec48 := rfl
  rw [h1]; exact hPPT_even_2_30_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_2_30_raw : checkPolyL3LinB 33 ⟨2, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨29, by omega⟩, ⟨31, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨30, by omega⟩ - vecAt 2 30 uVec48 J) = true := by decide
lemma hPPT_odd_2_30 : checkPolyL3LinB 33 ⟨2, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨29, by omega⟩, ⟨31, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨30, by omega⟩ - uNum ⟨2, by omega⟩ ⟨30, by omega⟩ J) = true := by
  have h1 : uNum ⟨2, by omega⟩ ⟨30, by omega⟩ = vecAt 2 30 uVec48 := rfl
  rw [h1]; exact hPPT_odd_2_30_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_3_23_raw : checkPolyL3LinB 33 ⟨3, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨23, by omega⟩ + vecAt 3 23 uVec60 J) = true := by decide
lemma hPPT_even_3_23 : checkPolyL3LinB 33 ⟨3, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨23, by omega⟩ + uNum ⟨3, by omega⟩ ⟨23, by omega⟩ J) = true := by
  have h1 : uNum ⟨3, by omega⟩ ⟨23, by omega⟩ = vecAt 3 23 uVec60 := rfl
  rw [h1]; exact hPPT_even_3_23_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_3_23_raw : checkPolyL3LinB 33 ⟨3, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨23, by omega⟩ - vecAt 3 23 uVec60 J) = true := by decide
lemma hPPT_odd_3_23 : checkPolyL3LinB 33 ⟨3, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨23, by omega⟩ - uNum ⟨3, by omega⟩ ⟨23, by omega⟩ J) = true := by
  have h1 : uNum ⟨3, by omega⟩ ⟨23, by omega⟩ = vecAt 3 23 uVec60 := rfl
  rw [h1]; exact hPPT_odd_3_23_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_4_16_raw : checkPolyL3LinB 33 ⟨4, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨16, by omega⟩ + vecAt 4 16 uVec72 J) = true := by decide
lemma hPPT_even_4_16 : checkPolyL3LinB 33 ⟨4, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨16, by omega⟩ + uNum ⟨4, by omega⟩ ⟨16, by omega⟩ J) = true := by
  have h1 : uNum ⟨4, by omega⟩ ⟨16, by omega⟩ = vecAt 4 16 uVec72 := rfl
  rw [h1]; exact hPPT_even_4_16_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_4_16_raw : checkPolyL3LinB 33 ⟨4, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨16, by omega⟩ - vecAt 4 16 uVec72 J) = true := by decide
lemma hPPT_odd_4_16 : checkPolyL3LinB 33 ⟨4, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨16, by omega⟩ - uNum ⟨4, by omega⟩ ⟨16, by omega⟩ J) = true := by
  have h1 : uNum ⟨4, by omega⟩ ⟨16, by omega⟩ = vecAt 4 16 uVec72 := rfl
  rw [h1]; exact hPPT_odd_4_16_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_5_11_raw : checkPolyL3LinB 33 ⟨5, by omega⟩ ⟨11, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨11, by omega⟩ + vecAt 5 11 uVec84 J) = true := by decide
lemma hPPT_even_5_11 : checkPolyL3LinB 33 ⟨5, by omega⟩ ⟨11, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨11, by omega⟩ + uNum ⟨5, by omega⟩ ⟨11, by omega⟩ J) = true := by
  have h1 : uNum ⟨5, by omega⟩ ⟨11, by omega⟩ = vecAt 5 11 uVec84 := rfl
  rw [h1]; exact hPPT_even_5_11_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_5_11_raw : checkPolyL3LinB 33 ⟨5, by omega⟩ ⟨11, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨11, by omega⟩ - vecAt 5 11 uVec84 J) = true := by decide
lemma hPPT_odd_5_11 : checkPolyL3LinB 33 ⟨5, by omega⟩ ⟨11, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨11, by omega⟩ - uNum ⟨5, by omega⟩ ⟨11, by omega⟩ J) = true := by
  have h1 : uNum ⟨5, by omega⟩ ⟨11, by omega⟩ = vecAt 5 11 uVec84 := rfl
  rw [h1]; exact hPPT_odd_5_11_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_6_6_raw : checkPolyL3LinB 33 ⟨6, by omega⟩ ⟨6, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨6, by omega⟩ + vecAt 6 6 uVec96 J) = true := by decide
lemma hPPT_even_6_6 : checkPolyL3LinB 33 ⟨6, by omega⟩ ⟨6, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨6, by omega⟩ + uNum ⟨6, by omega⟩ ⟨6, by omega⟩ J) = true := by
  have h1 : uNum ⟨6, by omega⟩ ⟨6, by omega⟩ = vecAt 6 6 uVec96 := rfl
  rw [h1]; exact hPPT_even_6_6_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_6_6_raw : checkPolyL3LinB 33 ⟨6, by omega⟩ ⟨6, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨6, by omega⟩ - vecAt 6 6 uVec96 J) = true := by decide
lemma hPPT_odd_6_6 : checkPolyL3LinB 33 ⟨6, by omega⟩ ⟨6, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨6, by omega⟩ - uNum ⟨6, by omega⟩ ⟨6, by omega⟩ J) = true := by
  have h1 : uNum ⟨6, by omega⟩ ⟨6, by omega⟩ = vecAt 6 6 uVec96 := rfl
  rw [h1]; exact hPPT_odd_6_6_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_6_30_raw : checkPolyL3LinB 33 ⟨6, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨30, by omega⟩ + vecAt 6 30 uVec108 J) = true := by decide
lemma hPPT_even_6_30 : checkPolyL3LinB 33 ⟨6, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨30, by omega⟩ + uNum ⟨6, by omega⟩ ⟨30, by omega⟩ J) = true := by
  have h1 : uNum ⟨6, by omega⟩ ⟨30, by omega⟩ = vecAt 6 30 uVec108 := rfl
  rw [h1]; exact hPPT_even_6_30_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_6_30_raw : checkPolyL3LinB 33 ⟨6, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨30, by omega⟩ - vecAt 6 30 uVec108 J) = true := by decide
lemma hPPT_odd_6_30 : checkPolyL3LinB 33 ⟨6, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨30, by omega⟩ - uNum ⟨6, by omega⟩ ⟨30, by omega⟩ J) = true := by
  have h1 : uNum ⟨6, by omega⟩ ⟨30, by omega⟩ = vecAt 6 30 uVec108 := rfl
  rw [h1]; exact hPPT_odd_6_30_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_7_27_raw : checkPolyL3LinB 33 ⟨7, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨27, by omega⟩ + vecAt 7 27 uVec120 J) = true := by decide
lemma hPPT_even_7_27 : checkPolyL3LinB 33 ⟨7, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨27, by omega⟩ + uNum ⟨7, by omega⟩ ⟨27, by omega⟩ J) = true := by
  have h1 : uNum ⟨7, by omega⟩ ⟨27, by omega⟩ = vecAt 7 27 uVec120 := rfl
  rw [h1]; exact hPPT_even_7_27_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_7_27_raw : checkPolyL3LinB 33 ⟨7, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨27, by omega⟩ - vecAt 7 27 uVec120 J) = true := by decide
lemma hPPT_odd_7_27 : checkPolyL3LinB 33 ⟨7, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨27, by omega⟩ - uNum ⟨7, by omega⟩ ⟨27, by omega⟩ J) = true := by
  have h1 : uNum ⟨7, by omega⟩ ⟨27, by omega⟩ = vecAt 7 27 uVec120 := rfl
  rw [h1]; exact hPPT_odd_7_27_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_8_24_raw : checkPolyL3LinB 33 ⟨8, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨24, by omega⟩ + vecAt 8 24 uVec132 J) = true := by decide
lemma hPPT_even_8_24 : checkPolyL3LinB 33 ⟨8, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨24, by omega⟩ + uNum ⟨8, by omega⟩ ⟨24, by omega⟩ J) = true := by
  have h1 : uNum ⟨8, by omega⟩ ⟨24, by omega⟩ = vecAt 8 24 uVec132 := rfl
  rw [h1]; exact hPPT_even_8_24_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_8_24_raw : checkPolyL3LinB 33 ⟨8, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨24, by omega⟩ - vecAt 8 24 uVec132 J) = true := by decide
lemma hPPT_odd_8_24 : checkPolyL3LinB 33 ⟨8, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨24, by omega⟩ - uNum ⟨8, by omega⟩ ⟨24, by omega⟩ J) = true := by
  have h1 : uNum ⟨8, by omega⟩ ⟨24, by omega⟩ = vecAt 8 24 uVec132 := rfl
  rw [h1]; exact hPPT_odd_8_24_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_9_23_raw : checkPolyL3LinB 33 ⟨9, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨23, by omega⟩ + vecAt 9 23 uVec144 J) = true := by decide
lemma hPPT_even_9_23 : checkPolyL3LinB 33 ⟨9, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨23, by omega⟩ + uNum ⟨9, by omega⟩ ⟨23, by omega⟩ J) = true := by
  have h1 : uNum ⟨9, by omega⟩ ⟨23, by omega⟩ = vecAt 9 23 uVec144 := rfl
  rw [h1]; exact hPPT_even_9_23_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_9_23_raw : checkPolyL3LinB 33 ⟨9, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨23, by omega⟩ - vecAt 9 23 uVec144 J) = true := by decide
lemma hPPT_odd_9_23 : checkPolyL3LinB 33 ⟨9, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨23, by omega⟩ - uNum ⟨9, by omega⟩ ⟨23, by omega⟩ J) = true := by
  have h1 : uNum ⟨9, by omega⟩ ⟨23, by omega⟩ = vecAt 9 23 uVec144 := rfl
  rw [h1]; exact hPPT_odd_9_23_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_10_22_raw : checkPolyL3LinB 33 ⟨10, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨22, by omega⟩ + vecAt 10 22 uVec156 J) = true := by decide
lemma hPPT_even_10_22 : checkPolyL3LinB 33 ⟨10, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨22, by omega⟩ + uNum ⟨10, by omega⟩ ⟨22, by omega⟩ J) = true := by
  have h1 : uNum ⟨10, by omega⟩ ⟨22, by omega⟩ = vecAt 10 22 uVec156 := rfl
  rw [h1]; exact hPPT_even_10_22_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_10_22_raw : checkPolyL3LinB 33 ⟨10, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨22, by omega⟩ - vecAt 10 22 uVec156 J) = true := by decide
lemma hPPT_odd_10_22 : checkPolyL3LinB 33 ⟨10, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨22, by omega⟩ - uNum ⟨10, by omega⟩ ⟨22, by omega⟩ J) = true := by
  have h1 : uNum ⟨10, by omega⟩ ⟨22, by omega⟩ = vecAt 10 22 uVec156 := rfl
  rw [h1]; exact hPPT_odd_10_22_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_11_23_raw : checkPolyL3LinB 33 ⟨11, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨23, by omega⟩ + vecAt 11 23 uVec168 J) = true := by decide
lemma hPPT_even_11_23 : checkPolyL3LinB 33 ⟨11, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨23, by omega⟩ + uNum ⟨11, by omega⟩ ⟨23, by omega⟩ J) = true := by
  have h1 : uNum ⟨11, by omega⟩ ⟨23, by omega⟩ = vecAt 11 23 uVec168 := rfl
  rw [h1]; exact hPPT_even_11_23_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_11_23_raw : checkPolyL3LinB 33 ⟨11, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨23, by omega⟩ - vecAt 11 23 uVec168 J) = true := by decide
lemma hPPT_odd_11_23 : checkPolyL3LinB 33 ⟨11, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨23, by omega⟩ - uNum ⟨11, by omega⟩ ⟨23, by omega⟩ J) = true := by
  have h1 : uNum ⟨11, by omega⟩ ⟨23, by omega⟩ = vecAt 11 23 uVec168 := rfl
  rw [h1]; exact hPPT_odd_11_23_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_12_24_raw : checkPolyL3LinB 33 ⟨12, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨24, by omega⟩ + vecAt 12 24 uVec180 J) = true := by decide
lemma hPPT_even_12_24 : checkPolyL3LinB 33 ⟨12, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨24, by omega⟩ + uNum ⟨12, by omega⟩ ⟨24, by omega⟩ J) = true := by
  have h1 : uNum ⟨12, by omega⟩ ⟨24, by omega⟩ = vecAt 12 24 uVec180 := rfl
  rw [h1]; exact hPPT_even_12_24_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_12_24_raw : checkPolyL3LinB 33 ⟨12, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨24, by omega⟩ - vecAt 12 24 uVec180 J) = true := by decide
lemma hPPT_odd_12_24 : checkPolyL3LinB 33 ⟨12, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨24, by omega⟩ - uNum ⟨12, by omega⟩ ⟨24, by omega⟩ J) = true := by
  have h1 : uNum ⟨12, by omega⟩ ⟨24, by omega⟩ = vecAt 12 24 uVec180 := rfl
  rw [h1]; exact hPPT_odd_12_24_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_13_27_raw : checkPolyL3LinB 33 ⟨13, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨13, by omega⟩ ⟨27, by omega⟩ + vecAt 13 27 uVec192 J) = true := by decide
lemma hPPT_even_13_27 : checkPolyL3LinB 33 ⟨13, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨13, by omega⟩ ⟨27, by omega⟩ + uNum ⟨13, by omega⟩ ⟨27, by omega⟩ J) = true := by
  have h1 : uNum ⟨13, by omega⟩ ⟨27, by omega⟩ = vecAt 13 27 uVec192 := rfl
  rw [h1]; exact hPPT_even_13_27_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_13_27_raw : checkPolyL3LinB 33 ⟨13, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨13, by omega⟩ ⟨27, by omega⟩ - vecAt 13 27 uVec192 J) = true := by decide
lemma hPPT_odd_13_27 : checkPolyL3LinB 33 ⟨13, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨13, by omega⟩ ⟨27, by omega⟩ - uNum ⟨13, by omega⟩ ⟨27, by omega⟩ J) = true := by
  have h1 : uNum ⟨13, by omega⟩ ⟨27, by omega⟩ = vecAt 13 27 uVec192 := rfl
  rw [h1]; exact hPPT_odd_13_27_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_14_30_raw : checkPolyL3LinB 33 ⟨14, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨14, by omega⟩ ⟨30, by omega⟩ + vecAt 14 30 uVec204 J) = true := by decide
lemma hPPT_even_14_30 : checkPolyL3LinB 33 ⟨14, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨14, by omega⟩ ⟨30, by omega⟩ + uNum ⟨14, by omega⟩ ⟨30, by omega⟩ J) = true := by
  have h1 : uNum ⟨14, by omega⟩ ⟨30, by omega⟩ = vecAt 14 30 uVec204 := rfl
  rw [h1]; exact hPPT_even_14_30_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_14_30_raw : checkPolyL3LinB 33 ⟨14, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨14, by omega⟩ ⟨30, by omega⟩ - vecAt 14 30 uVec204 J) = true := by decide
lemma hPPT_odd_14_30 : checkPolyL3LinB 33 ⟨14, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨14, by omega⟩ ⟨30, by omega⟩ - uNum ⟨14, by omega⟩ ⟨30, by omega⟩ J) = true := by
  have h1 : uNum ⟨14, by omega⟩ ⟨30, by omega⟩ = vecAt 14 30 uVec204 := rfl
  rw [h1]; exact hPPT_odd_14_30_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_16_16_raw : checkPolyL3LinB 33 ⟨16, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨16, by omega⟩ ⟨16, by omega⟩ + vecAt 16 16 uVec216 J) = true := by decide
lemma hPPT_even_16_16 : checkPolyL3LinB 33 ⟨16, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨16, by omega⟩ ⟨16, by omega⟩ + uNum ⟨16, by omega⟩ ⟨16, by omega⟩ J) = true := by
  have h1 : uNum ⟨16, by omega⟩ ⟨16, by omega⟩ = vecAt 16 16 uVec216 := rfl
  rw [h1]; exact hPPT_even_16_16_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_16_16_raw : checkPolyL3LinB 33 ⟨16, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩] (fun J => kQU * qNum J ⟨16, by omega⟩ ⟨16, by omega⟩ - vecAt 16 16 uVec216 J) = true := by decide
lemma hPPT_odd_16_16 : checkPolyL3LinB 33 ⟨16, by omega⟩ ⟨16, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩] (fun J => kQU * qNum J ⟨16, by omega⟩ ⟨16, by omega⟩ - uNum ⟨16, by omega⟩ ⟨16, by omega⟩ J) = true := by
  have h1 : uNum ⟨16, by omega⟩ ⟨16, by omega⟩ = vecAt 16 16 uVec216 := rfl
  rw [h1]; exact hPPT_odd_16_16_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_17_23_raw : checkPolyL3LinB 33 ⟨17, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨17, by omega⟩ ⟨23, by omega⟩ + vecAt 17 23 uVec228 J) = true := by decide
lemma hPPT_even_17_23 : checkPolyL3LinB 33 ⟨17, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨17, by omega⟩ ⟨23, by omega⟩ + uNum ⟨17, by omega⟩ ⟨23, by omega⟩ J) = true := by
  have h1 : uNum ⟨17, by omega⟩ ⟨23, by omega⟩ = vecAt 17 23 uVec228 := rfl
  rw [h1]; exact hPPT_even_17_23_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_17_23_raw : checkPolyL3LinB 33 ⟨17, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨17, by omega⟩ ⟨23, by omega⟩ - vecAt 17 23 uVec228 J) = true := by decide
lemma hPPT_odd_17_23 : checkPolyL3LinB 33 ⟨17, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨17, by omega⟩ ⟨23, by omega⟩ - uNum ⟨17, by omega⟩ ⟨23, by omega⟩ J) = true := by
  have h1 : uNum ⟨17, by omega⟩ ⟨23, by omega⟩ = vecAt 17 23 uVec228 := rfl
  rw [h1]; exact hPPT_odd_17_23_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_18_30_raw : checkPolyL3LinB 33 ⟨18, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨18, by omega⟩ ⟨30, by omega⟩ + vecAt 18 30 uVec240 J) = true := by decide
lemma hPPT_even_18_30 : checkPolyL3LinB 33 ⟨18, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨18, by omega⟩ ⟨30, by omega⟩ + uNum ⟨18, by omega⟩ ⟨30, by omega⟩ J) = true := by
  have h1 : uNum ⟨18, by omega⟩ ⟨30, by omega⟩ = vecAt 18 30 uVec240 := rfl
  rw [h1]; exact hPPT_even_18_30_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_18_30_raw : checkPolyL3LinB 33 ⟨18, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨18, by omega⟩ ⟨30, by omega⟩ - vecAt 18 30 uVec240 J) = true := by decide
lemma hPPT_odd_18_30 : checkPolyL3LinB 33 ⟨18, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨18, by omega⟩ ⟨30, by omega⟩ - uNum ⟨18, by omega⟩ ⟨30, by omega⟩ J) = true := by
  have h1 : uNum ⟨18, by omega⟩ ⟨30, by omega⟩ = vecAt 18 30 uVec240 := rfl
  rw [h1]; exact hPPT_odd_18_30_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_20_24_raw : checkPolyL3LinB 33 ⟨20, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨20, by omega⟩ ⟨24, by omega⟩ + vecAt 20 24 uVec252 J) = true := by decide
lemma hPPT_even_20_24 : checkPolyL3LinB 33 ⟨20, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨20, by omega⟩ ⟨24, by omega⟩ + uNum ⟨20, by omega⟩ ⟨24, by omega⟩ J) = true := by
  have h1 : uNum ⟨20, by omega⟩ ⟨24, by omega⟩ = vecAt 20 24 uVec252 := rfl
  rw [h1]; exact hPPT_even_20_24_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_20_24_raw : checkPolyL3LinB 33 ⟨20, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨20, by omega⟩ ⟨24, by omega⟩ - vecAt 20 24 uVec252 J) = true := by decide
lemma hPPT_odd_20_24 : checkPolyL3LinB 33 ⟨20, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨20, by omega⟩ ⟨24, by omega⟩ - uNum ⟨20, by omega⟩ ⟨24, by omega⟩ J) = true := by
  have h1 : uNum ⟨20, by omega⟩ ⟨24, by omega⟩ = vecAt 20 24 uVec252 := rfl
  rw [h1]; exact hPPT_odd_20_24_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_22_22_raw : checkPolyL3LinB 33 ⟨22, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨22, by omega⟩ ⟨22, by omega⟩ + vecAt 22 22 uVec264 J) = true := by decide
lemma hPPT_even_22_22 : checkPolyL3LinB 33 ⟨22, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨22, by omega⟩ ⟨22, by omega⟩ + uNum ⟨22, by omega⟩ ⟨22, by omega⟩ J) = true := by
  have h1 : uNum ⟨22, by omega⟩ ⟨22, by omega⟩ = vecAt 22 22 uVec264 := rfl
  rw [h1]; exact hPPT_even_22_22_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_22_22_raw : checkPolyL3LinB 33 ⟨22, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨22, by omega⟩ ⟨22, by omega⟩ - vecAt 22 22 uVec264 J) = true := by decide
lemma hPPT_odd_22_22 : checkPolyL3LinB 33 ⟨22, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨22, by omega⟩ ⟨22, by omega⟩ - uNum ⟨22, by omega⟩ ⟨22, by omega⟩ J) = true := by
  have h1 : uNum ⟨22, by omega⟩ ⟨22, by omega⟩ = vecAt 22 22 uVec264 := rfl
  rw [h1]; exact hPPT_odd_22_22_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_24_24_raw : checkPolyL3LinB 33 ⟨24, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨24, by omega⟩ ⟨24, by omega⟩ + vecAt 24 24 uVec276 J) = true := by decide
lemma hPPT_even_24_24 : checkPolyL3LinB 33 ⟨24, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨24, by omega⟩ ⟨24, by omega⟩ + uNum ⟨24, by omega⟩ ⟨24, by omega⟩ J) = true := by
  have h1 : uNum ⟨24, by omega⟩ ⟨24, by omega⟩ = vecAt 24 24 uVec276 := rfl
  rw [h1]; exact hPPT_even_24_24_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_24_24_raw : checkPolyL3LinB 33 ⟨24, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨24, by omega⟩ ⟨24, by omega⟩ - vecAt 24 24 uVec276 J) = true := by decide
lemma hPPT_odd_24_24 : checkPolyL3LinB 33 ⟨24, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨24, by omega⟩ ⟨24, by omega⟩ - uNum ⟨24, by omega⟩ ⟨24, by omega⟩ J) = true := by
  have h1 : uNum ⟨24, by omega⟩ ⟨24, by omega⟩ = vecAt 24 24 uVec276 := rfl
  rw [h1]; exact hPPT_odd_24_24_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_26_30_raw : checkPolyL3LinB 33 ⟨26, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨26, by omega⟩ ⟨30, by omega⟩ + vecAt 26 30 uVec288 J) = true := by decide
lemma hPPT_even_26_30 : checkPolyL3LinB 33 ⟨26, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨26, by omega⟩ ⟨30, by omega⟩ + uNum ⟨26, by omega⟩ ⟨30, by omega⟩ J) = true := by
  have h1 : uNum ⟨26, by omega⟩ ⟨30, by omega⟩ = vecAt 26 30 uVec288 := rfl
  rw [h1]; exact hPPT_even_26_30_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_26_30_raw : checkPolyL3LinB 33 ⟨26, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨26, by omega⟩ ⟨30, by omega⟩ - vecAt 26 30 uVec288 J) = true := by decide
lemma hPPT_odd_26_30 : checkPolyL3LinB 33 ⟨26, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨26, by omega⟩ ⟨30, by omega⟩ - uNum ⟨26, by omega⟩ ⟨30, by omega⟩ J) = true := by
  have h1 : uNum ⟨26, by omega⟩ ⟨30, by omega⟩ = vecAt 26 30 uVec288 := rfl
  rw [h1]; exact hPPT_odd_26_30_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_30_30_raw : checkPolyL3LinB 33 ⟨30, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨30, by omega⟩ ⟨30, by omega⟩ + vecAt 30 30 uVec300 J) = true := by decide
lemma hPPT_even_30_30 : checkPolyL3LinB 33 ⟨30, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨30, by omega⟩ ⟨30, by omega⟩ + uNum ⟨30, by omega⟩ ⟨30, by omega⟩ J) = true := by
  have h1 : uNum ⟨30, by omega⟩ ⟨30, by omega⟩ = vecAt 30 30 uVec300 := rfl
  rw [h1]; exact hPPT_even_30_30_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_30_30_raw : checkPolyL3LinB 33 ⟨30, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨30, by omega⟩ ⟨30, by omega⟩ - vecAt 30 30 uVec300 J) = true := by decide
lemma hPPT_odd_30_30 : checkPolyL3LinB 33 ⟨30, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨30, by omega⟩ ⟨30, by omega⟩ - uNum ⟨30, by omega⟩ ⟨30, by omega⟩ J) = true := by
  have h1 : uNum ⟨30, by omega⟩ ⟨30, by omega⟩ = vecAt 30 30 uVec300 := rfl
  rw [h1]; exact hPPT_odd_30_30_raw

end PIQEC.Lower.N33
