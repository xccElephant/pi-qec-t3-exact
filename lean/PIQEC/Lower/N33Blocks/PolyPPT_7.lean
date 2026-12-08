import PIQEC.Lower.N33Blocks.DataWUQ

namespace PIQEC.Lower.N33
open PIQEC.Lower PIQEC.Lower.ThreeCopy

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_0_14_raw : checkPolyL3LinB 33 ⟨0, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [⟨14, by omega⟩] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨14, by omega⟩ + vecAt 0 14 uVec7 J) = true := by decide
lemma hPPT_even_0_14 : checkPolyL3LinB 33 ⟨0, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [⟨14, by omega⟩] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨14, by omega⟩ + uNum ⟨0, by omega⟩ ⟨14, by omega⟩ J) = true := by
  have h1 : uNum ⟨0, by omega⟩ ⟨14, by omega⟩ = vecAt 0 14 uVec7 := rfl
  rw [h1]; exact hPPT_even_0_14_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_0_14_raw : checkPolyL3LinB 33 ⟨0, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨14, by omega⟩ - vecAt 0 14 uVec7 J) = true := by decide
lemma hPPT_odd_0_14 : checkPolyL3LinB 33 ⟨0, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨14, by omega⟩ - uNum ⟨0, by omega⟩ ⟨14, by omega⟩ J) = true := by
  have h1 : uNum ⟨0, by omega⟩ ⟨14, by omega⟩ = vecAt 0 14 uVec7 := rfl
  rw [h1]; exact hPPT_odd_0_14_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_1_5_raw : checkPolyL3LinB 33 ⟨1, by omega⟩ ⟨5, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨5, by omega⟩ + vecAt 1 5 uVec19 J) = true := by decide
lemma hPPT_even_1_5 : checkPolyL3LinB 33 ⟨1, by omega⟩ ⟨5, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨5, by omega⟩ + uNum ⟨1, by omega⟩ ⟨5, by omega⟩ J) = true := by
  have h1 : uNum ⟨1, by omega⟩ ⟨5, by omega⟩ = vecAt 1 5 uVec19 := rfl
  rw [h1]; exact hPPT_even_1_5_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_1_5_raw : checkPolyL3LinB 33 ⟨1, by omega⟩ ⟨5, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨5, by omega⟩ - vecAt 1 5 uVec19 J) = true := by decide
lemma hPPT_odd_1_5 : checkPolyL3LinB 33 ⟨1, by omega⟩ ⟨5, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨5, by omega⟩ - uNum ⟨1, by omega⟩ ⟨5, by omega⟩ J) = true := by
  have h1 : uNum ⟨1, by omega⟩ ⟨5, by omega⟩ = vecAt 1 5 uVec19 := rfl
  rw [h1]; exact hPPT_odd_1_5_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_1_29_raw : checkPolyL3LinB 33 ⟨1, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨28, by omega⟩, ⟨30, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨29, by omega⟩ + vecAt 1 29 uVec31 J) = true := by decide
lemma hPPT_even_1_29 : checkPolyL3LinB 33 ⟨1, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨28, by omega⟩, ⟨30, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨29, by omega⟩ + uNum ⟨1, by omega⟩ ⟨29, by omega⟩ J) = true := by
  have h1 : uNum ⟨1, by omega⟩ ⟨29, by omega⟩ = vecAt 1 29 uVec31 := rfl
  rw [h1]; exact hPPT_even_1_29_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_1_29_raw : checkPolyL3LinB 33 ⟨1, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨29, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨29, by omega⟩ - vecAt 1 29 uVec31 J) = true := by decide
lemma hPPT_odd_1_29 : checkPolyL3LinB 33 ⟨1, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨29, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨29, by omega⟩ - uNum ⟨1, by omega⟩ ⟨29, by omega⟩ J) = true := by
  have h1 : uNum ⟨1, by omega⟩ ⟨29, by omega⟩ = vecAt 1 29 uVec31 := rfl
  rw [h1]; exact hPPT_odd_1_29_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_2_20_raw : checkPolyL3LinB 33 ⟨2, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨20, by omega⟩ + vecAt 2 20 uVec43 J) = true := by decide
lemma hPPT_even_2_20 : checkPolyL3LinB 33 ⟨2, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨20, by omega⟩ + uNum ⟨2, by omega⟩ ⟨20, by omega⟩ J) = true := by
  have h1 : uNum ⟨2, by omega⟩ ⟨20, by omega⟩ = vecAt 2 20 uVec43 := rfl
  rw [h1]; exact hPPT_even_2_20_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_2_20_raw : checkPolyL3LinB 33 ⟨2, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨19, by omega⟩, ⟨21, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨20, by omega⟩ - vecAt 2 20 uVec43 J) = true := by decide
lemma hPPT_odd_2_20 : checkPolyL3LinB 33 ⟨2, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨19, by omega⟩, ⟨21, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨20, by omega⟩ - uNum ⟨2, by omega⟩ ⟨20, by omega⟩ J) = true := by
  have h1 : uNum ⟨2, by omega⟩ ⟨20, by omega⟩ = vecAt 2 20 uVec43 := rfl
  rw [h1]; exact hPPT_odd_2_20_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_3_13_raw : checkPolyL3LinB 33 ⟨3, by omega⟩ ⟨13, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨13, by omega⟩ + vecAt 3 13 uVec55 J) = true := by decide
lemma hPPT_even_3_13 : checkPolyL3LinB 33 ⟨3, by omega⟩ ⟨13, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨13, by omega⟩ + uNum ⟨3, by omega⟩ ⟨13, by omega⟩ J) = true := by
  have h1 : uNum ⟨3, by omega⟩ ⟨13, by omega⟩ = vecAt 3 13 uVec55 := rfl
  rw [h1]; exact hPPT_even_3_13_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_3_13_raw : checkPolyL3LinB 33 ⟨3, by omega⟩ ⟨13, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨13, by omega⟩ - vecAt 3 13 uVec55 J) = true := by decide
lemma hPPT_odd_3_13 : checkPolyL3LinB 33 ⟨3, by omega⟩ ⟨13, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨13, by omega⟩ - uNum ⟨3, by omega⟩ ⟨13, by omega⟩ J) = true := by
  have h1 : uNum ⟨3, by omega⟩ ⟨13, by omega⟩ = vecAt 3 13 uVec55 := rfl
  rw [h1]; exact hPPT_odd_3_13_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_4_6_raw : checkPolyL3LinB 33 ⟨4, by omega⟩ ⟨6, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨6, by omega⟩ + vecAt 4 6 uVec67 J) = true := by decide
lemma hPPT_even_4_6 : checkPolyL3LinB 33 ⟨4, by omega⟩ ⟨6, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨6, by omega⟩ + uNum ⟨4, by omega⟩ ⟨6, by omega⟩ J) = true := by
  have h1 : uNum ⟨4, by omega⟩ ⟨6, by omega⟩ = vecAt 4 6 uVec67 := rfl
  rw [h1]; exact hPPT_even_4_6_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_4_6_raw : checkPolyL3LinB 33 ⟨4, by omega⟩ ⟨6, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨6, by omega⟩ - vecAt 4 6 uVec67 J) = true := by decide
lemma hPPT_odd_4_6 : checkPolyL3LinB 33 ⟨4, by omega⟩ ⟨6, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨6, by omega⟩ - uNum ⟨4, by omega⟩ ⟨6, by omega⟩ J) = true := by
  have h1 : uNum ⟨4, by omega⟩ ⟨6, by omega⟩ = vecAt 4 6 uVec67 := rfl
  rw [h1]; exact hPPT_odd_4_6_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_4_30_raw : checkPolyL3LinB 33 ⟨4, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨30, by omega⟩ + vecAt 4 30 uVec79 J) = true := by decide
lemma hPPT_even_4_30 : checkPolyL3LinB 33 ⟨4, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨30, by omega⟩ + uNum ⟨4, by omega⟩ ⟨30, by omega⟩ J) = true := by
  have h1 : uNum ⟨4, by omega⟩ ⟨30, by omega⟩ = vecAt 4 30 uVec79 := rfl
  rw [h1]; exact hPPT_even_4_30_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_4_30_raw : checkPolyL3LinB 33 ⟨4, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨30, by omega⟩ - vecAt 4 30 uVec79 J) = true := by decide
lemma hPPT_odd_4_30 : checkPolyL3LinB 33 ⟨4, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨30, by omega⟩ - uNum ⟨4, by omega⟩ ⟨30, by omega⟩ J) = true := by
  have h1 : uNum ⟨4, by omega⟩ ⟨30, by omega⟩ = vecAt 4 30 uVec79 := rfl
  rw [h1]; exact hPPT_odd_4_30_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_5_25_raw : checkPolyL3LinB 33 ⟨5, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨25, by omega⟩ + vecAt 5 25 uVec91 J) = true := by decide
lemma hPPT_even_5_25 : checkPolyL3LinB 33 ⟨5, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨25, by omega⟩ + uNum ⟨5, by omega⟩ ⟨25, by omega⟩ J) = true := by
  have h1 : uNum ⟨5, by omega⟩ ⟨25, by omega⟩ = vecAt 5 25 uVec91 := rfl
  rw [h1]; exact hPPT_even_5_25_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_5_25_raw : checkPolyL3LinB 33 ⟨5, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨25, by omega⟩ - vecAt 5 25 uVec91 J) = true := by decide
lemma hPPT_odd_5_25 : checkPolyL3LinB 33 ⟨5, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨25, by omega⟩ - uNum ⟨5, by omega⟩ ⟨25, by omega⟩ J) = true := by
  have h1 : uNum ⟨5, by omega⟩ ⟨25, by omega⟩ = vecAt 5 25 uVec91 := rfl
  rw [h1]; exact hPPT_odd_5_25_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_6_20_raw : checkPolyL3LinB 33 ⟨6, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨20, by omega⟩ + vecAt 6 20 uVec103 J) = true := by decide
lemma hPPT_even_6_20 : checkPolyL3LinB 33 ⟨6, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨20, by omega⟩ + uNum ⟨6, by omega⟩ ⟨20, by omega⟩ J) = true := by
  have h1 : uNum ⟨6, by omega⟩ ⟨20, by omega⟩ = vecAt 6 20 uVec103 := rfl
  rw [h1]; exact hPPT_even_6_20_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_6_20_raw : checkPolyL3LinB 33 ⟨6, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨20, by omega⟩ - vecAt 6 20 uVec103 J) = true := by decide
lemma hPPT_odd_6_20 : checkPolyL3LinB 33 ⟨6, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨20, by omega⟩ - uNum ⟨6, by omega⟩ ⟨20, by omega⟩ J) = true := by
  have h1 : uNum ⟨6, by omega⟩ ⟨20, by omega⟩ = vecAt 6 20 uVec103 := rfl
  rw [h1]; exact hPPT_odd_6_20_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_7_17_raw : checkPolyL3LinB 33 ⟨7, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨17, by omega⟩ + vecAt 7 17 uVec115 J) = true := by decide
lemma hPPT_even_7_17 : checkPolyL3LinB 33 ⟨7, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨17, by omega⟩ + uNum ⟨7, by omega⟩ ⟨17, by omega⟩ J) = true := by
  have h1 : uNum ⟨7, by omega⟩ ⟨17, by omega⟩ = vecAt 7 17 uVec115 := rfl
  rw [h1]; exact hPPT_even_7_17_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_7_17_raw : checkPolyL3LinB 33 ⟨7, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨17, by omega⟩ - vecAt 7 17 uVec115 J) = true := by decide
lemma hPPT_odd_7_17 : checkPolyL3LinB 33 ⟨7, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨17, by omega⟩ - uNum ⟨7, by omega⟩ ⟨17, by omega⟩ J) = true := by
  have h1 : uNum ⟨7, by omega⟩ ⟨17, by omega⟩ = vecAt 7 17 uVec115 := rfl
  rw [h1]; exact hPPT_odd_7_17_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_8_14_raw : checkPolyL3LinB 33 ⟨8, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨14, by omega⟩ + vecAt 8 14 uVec127 J) = true := by decide
lemma hPPT_even_8_14 : checkPolyL3LinB 33 ⟨8, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨14, by omega⟩ + uNum ⟨8, by omega⟩ ⟨14, by omega⟩ J) = true := by
  have h1 : uNum ⟨8, by omega⟩ ⟨14, by omega⟩ = vecAt 8 14 uVec127 := rfl
  rw [h1]; exact hPPT_even_8_14_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_8_14_raw : checkPolyL3LinB 33 ⟨8, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨14, by omega⟩ - vecAt 8 14 uVec127 J) = true := by decide
lemma hPPT_odd_8_14 : checkPolyL3LinB 33 ⟨8, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨14, by omega⟩ - uNum ⟨8, by omega⟩ ⟨14, by omega⟩ J) = true := by
  have h1 : uNum ⟨8, by omega⟩ ⟨14, by omega⟩ = vecAt 8 14 uVec127 := rfl
  rw [h1]; exact hPPT_odd_8_14_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_9_13_raw : checkPolyL3LinB 33 ⟨9, by omega⟩ ⟨13, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨13, by omega⟩ + vecAt 9 13 uVec139 J) = true := by decide
lemma hPPT_even_9_13 : checkPolyL3LinB 33 ⟨9, by omega⟩ ⟨13, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨13, by omega⟩ + uNum ⟨9, by omega⟩ ⟨13, by omega⟩ J) = true := by
  have h1 : uNum ⟨9, by omega⟩ ⟨13, by omega⟩ = vecAt 9 13 uVec139 := rfl
  rw [h1]; exact hPPT_even_9_13_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_9_13_raw : checkPolyL3LinB 33 ⟨9, by omega⟩ ⟨13, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨13, by omega⟩ - vecAt 9 13 uVec139 J) = true := by decide
lemma hPPT_odd_9_13 : checkPolyL3LinB 33 ⟨9, by omega⟩ ⟨13, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨13, by omega⟩ - uNum ⟨9, by omega⟩ ⟨13, by omega⟩ J) = true := by
  have h1 : uNum ⟨9, by omega⟩ ⟨13, by omega⟩ = vecAt 9 13 uVec139 := rfl
  rw [h1]; exact hPPT_odd_9_13_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_10_12_raw : checkPolyL3LinB 33 ⟨10, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨12, by omega⟩ + vecAt 10 12 uVec151 J) = true := by decide
lemma hPPT_even_10_12 : checkPolyL3LinB 33 ⟨10, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨12, by omega⟩ + uNum ⟨10, by omega⟩ ⟨12, by omega⟩ J) = true := by
  have h1 : uNum ⟨10, by omega⟩ ⟨12, by omega⟩ = vecAt 10 12 uVec151 := rfl
  rw [h1]; exact hPPT_even_10_12_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_10_12_raw : checkPolyL3LinB 33 ⟨10, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨12, by omega⟩ - vecAt 10 12 uVec151 J) = true := by decide
lemma hPPT_odd_10_12 : checkPolyL3LinB 33 ⟨10, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨12, by omega⟩ - uNum ⟨10, by omega⟩ ⟨12, by omega⟩ J) = true := by
  have h1 : uNum ⟨10, by omega⟩ ⟨12, by omega⟩ = vecAt 10 12 uVec151 := rfl
  rw [h1]; exact hPPT_odd_10_12_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_11_13_raw : checkPolyL3LinB 33 ⟨11, by omega⟩ ⟨13, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨13, by omega⟩ + vecAt 11 13 uVec163 J) = true := by decide
lemma hPPT_even_11_13 : checkPolyL3LinB 33 ⟨11, by omega⟩ ⟨13, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨13, by omega⟩ + uNum ⟨11, by omega⟩ ⟨13, by omega⟩ J) = true := by
  have h1 : uNum ⟨11, by omega⟩ ⟨13, by omega⟩ = vecAt 11 13 uVec163 := rfl
  rw [h1]; exact hPPT_even_11_13_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_11_13_raw : checkPolyL3LinB 33 ⟨11, by omega⟩ ⟨13, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨13, by omega⟩ - vecAt 11 13 uVec163 J) = true := by decide
lemma hPPT_odd_11_13 : checkPolyL3LinB 33 ⟨11, by omega⟩ ⟨13, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨13, by omega⟩ - uNum ⟨11, by omega⟩ ⟨13, by omega⟩ J) = true := by
  have h1 : uNum ⟨11, by omega⟩ ⟨13, by omega⟩ = vecAt 11 13 uVec163 := rfl
  rw [h1]; exact hPPT_odd_11_13_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_12_14_raw : checkPolyL3LinB 33 ⟨12, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨14, by omega⟩ + vecAt 12 14 uVec175 J) = true := by decide
lemma hPPT_even_12_14 : checkPolyL3LinB 33 ⟨12, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨14, by omega⟩ + uNum ⟨12, by omega⟩ ⟨14, by omega⟩ J) = true := by
  have h1 : uNum ⟨12, by omega⟩ ⟨14, by omega⟩ = vecAt 12 14 uVec175 := rfl
  rw [h1]; exact hPPT_even_12_14_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_12_14_raw : checkPolyL3LinB 33 ⟨12, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨14, by omega⟩ - vecAt 12 14 uVec175 J) = true := by decide
lemma hPPT_odd_12_14 : checkPolyL3LinB 33 ⟨12, by omega⟩ ⟨14, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨14, by omega⟩ - uNum ⟨12, by omega⟩ ⟨14, by omega⟩ J) = true := by
  have h1 : uNum ⟨12, by omega⟩ ⟨14, by omega⟩ = vecAt 12 14 uVec175 := rfl
  rw [h1]; exact hPPT_odd_12_14_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_13_17_raw : checkPolyL3LinB 33 ⟨13, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩] (fun J => kQU * qNum J ⟨13, by omega⟩ ⟨17, by omega⟩ + vecAt 13 17 uVec187 J) = true := by decide
lemma hPPT_even_13_17 : checkPolyL3LinB 33 ⟨13, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩] (fun J => kQU * qNum J ⟨13, by omega⟩ ⟨17, by omega⟩ + uNum ⟨13, by omega⟩ ⟨17, by omega⟩ J) = true := by
  have h1 : uNum ⟨13, by omega⟩ ⟨17, by omega⟩ = vecAt 13 17 uVec187 := rfl
  rw [h1]; exact hPPT_even_13_17_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_13_17_raw : checkPolyL3LinB 33 ⟨13, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩] (fun J => kQU * qNum J ⟨13, by omega⟩ ⟨17, by omega⟩ - vecAt 13 17 uVec187 J) = true := by decide
lemma hPPT_odd_13_17 : checkPolyL3LinB 33 ⟨13, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩] (fun J => kQU * qNum J ⟨13, by omega⟩ ⟨17, by omega⟩ - uNum ⟨13, by omega⟩ ⟨17, by omega⟩ J) = true := by
  have h1 : uNum ⟨13, by omega⟩ ⟨17, by omega⟩ = vecAt 13 17 uVec187 := rfl
  rw [h1]; exact hPPT_odd_13_17_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_14_20_raw : checkPolyL3LinB 33 ⟨14, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨14, by omega⟩ ⟨20, by omega⟩ + vecAt 14 20 uVec199 J) = true := by decide
lemma hPPT_even_14_20 : checkPolyL3LinB 33 ⟨14, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨14, by omega⟩ ⟨20, by omega⟩ + uNum ⟨14, by omega⟩ ⟨20, by omega⟩ J) = true := by
  have h1 : uNum ⟨14, by omega⟩ ⟨20, by omega⟩ = vecAt 14 20 uVec199 := rfl
  rw [h1]; exact hPPT_even_14_20_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_14_20_raw : checkPolyL3LinB 33 ⟨14, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨14, by omega⟩ ⟨20, by omega⟩ - vecAt 14 20 uVec199 J) = true := by decide
lemma hPPT_odd_14_20 : checkPolyL3LinB 33 ⟨14, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨14, by omega⟩ ⟨20, by omega⟩ - uNum ⟨14, by omega⟩ ⟨20, by omega⟩ J) = true := by
  have h1 : uNum ⟨14, by omega⟩ ⟨20, by omega⟩ = vecAt 14 20 uVec199 := rfl
  rw [h1]; exact hPPT_odd_14_20_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_15_25_raw : checkPolyL3LinB 33 ⟨15, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨15, by omega⟩ ⟨25, by omega⟩ + vecAt 15 25 uVec211 J) = true := by decide
lemma hPPT_even_15_25 : checkPolyL3LinB 33 ⟨15, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨15, by omega⟩ ⟨25, by omega⟩ + uNum ⟨15, by omega⟩ ⟨25, by omega⟩ J) = true := by
  have h1 : uNum ⟨15, by omega⟩ ⟨25, by omega⟩ = vecAt 15 25 uVec211 := rfl
  rw [h1]; exact hPPT_even_15_25_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_15_25_raw : checkPolyL3LinB 33 ⟨15, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨15, by omega⟩ ⟨25, by omega⟩ - vecAt 15 25 uVec211 J) = true := by decide
lemma hPPT_odd_15_25 : checkPolyL3LinB 33 ⟨15, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨15, by omega⟩ ⟨25, by omega⟩ - uNum ⟨15, by omega⟩ ⟨25, by omega⟩ J) = true := by
  have h1 : uNum ⟨15, by omega⟩ ⟨25, by omega⟩ = vecAt 15 25 uVec211 := rfl
  rw [h1]; exact hPPT_odd_15_25_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_16_30_raw : checkPolyL3LinB 33 ⟨16, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨16, by omega⟩ ⟨30, by omega⟩ + vecAt 16 30 uVec223 J) = true := by decide
lemma hPPT_even_16_30 : checkPolyL3LinB 33 ⟨16, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨16, by omega⟩ ⟨30, by omega⟩ + uNum ⟨16, by omega⟩ ⟨30, by omega⟩ J) = true := by
  have h1 : uNum ⟨16, by omega⟩ ⟨30, by omega⟩ = vecAt 16 30 uVec223 := rfl
  rw [h1]; exact hPPT_even_16_30_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_16_30_raw : checkPolyL3LinB 33 ⟨16, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨16, by omega⟩ ⟨30, by omega⟩ - vecAt 16 30 uVec223 J) = true := by decide
lemma hPPT_odd_16_30 : checkPolyL3LinB 33 ⟨16, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨16, by omega⟩ ⟨30, by omega⟩ - uNum ⟨16, by omega⟩ ⟨30, by omega⟩ J) = true := by
  have h1 : uNum ⟨16, by omega⟩ ⟨30, by omega⟩ = vecAt 16 30 uVec223 := rfl
  rw [h1]; exact hPPT_odd_16_30_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_18_20_raw : checkPolyL3LinB 33 ⟨18, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨18, by omega⟩ ⟨20, by omega⟩ + vecAt 18 20 uVec235 J) = true := by decide
lemma hPPT_even_18_20 : checkPolyL3LinB 33 ⟨18, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨18, by omega⟩ ⟨20, by omega⟩ + uNum ⟨18, by omega⟩ ⟨20, by omega⟩ J) = true := by
  have h1 : uNum ⟨18, by omega⟩ ⟨20, by omega⟩ = vecAt 18 20 uVec235 := rfl
  rw [h1]; exact hPPT_even_18_20_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_18_20_raw : checkPolyL3LinB 33 ⟨18, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨18, by omega⟩ ⟨20, by omega⟩ - vecAt 18 20 uVec235 J) = true := by decide
lemma hPPT_odd_18_20 : checkPolyL3LinB 33 ⟨18, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨18, by omega⟩ ⟨20, by omega⟩ - uNum ⟨18, by omega⟩ ⟨20, by omega⟩ J) = true := by
  have h1 : uNum ⟨18, by omega⟩ ⟨20, by omega⟩ = vecAt 18 20 uVec235 := rfl
  rw [h1]; exact hPPT_odd_18_20_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_19_29_raw : checkPolyL3LinB 33 ⟨19, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨19, by omega⟩ ⟨29, by omega⟩ + vecAt 19 29 uVec247 J) = true := by decide
lemma hPPT_even_19_29 : checkPolyL3LinB 33 ⟨19, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨19, by omega⟩ ⟨29, by omega⟩ + uNum ⟨19, by omega⟩ ⟨29, by omega⟩ J) = true := by
  have h1 : uNum ⟨19, by omega⟩ ⟨29, by omega⟩ = vecAt 19 29 uVec247 := rfl
  rw [h1]; exact hPPT_even_19_29_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_19_29_raw : checkPolyL3LinB 33 ⟨19, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨19, by omega⟩ ⟨29, by omega⟩ - vecAt 19 29 uVec247 J) = true := by decide
lemma hPPT_odd_19_29 : checkPolyL3LinB 33 ⟨19, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨19, by omega⟩ ⟨29, by omega⟩ - uNum ⟨19, by omega⟩ ⟨29, by omega⟩ J) = true := by
  have h1 : uNum ⟨19, by omega⟩ ⟨29, by omega⟩ = vecAt 19 29 uVec247 := rfl
  rw [h1]; exact hPPT_odd_19_29_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_21_25_raw : checkPolyL3LinB 33 ⟨21, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨21, by omega⟩ ⟨25, by omega⟩ + vecAt 21 25 uVec259 J) = true := by decide
lemma hPPT_even_21_25 : checkPolyL3LinB 33 ⟨21, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨21, by omega⟩ ⟨25, by omega⟩ + uNum ⟨21, by omega⟩ ⟨25, by omega⟩ J) = true := by
  have h1 : uNum ⟨21, by omega⟩ ⟨25, by omega⟩ = vecAt 21 25 uVec259 := rfl
  rw [h1]; exact hPPT_even_21_25_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_21_25_raw : checkPolyL3LinB 33 ⟨21, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨21, by omega⟩ ⟨25, by omega⟩ - vecAt 21 25 uVec259 J) = true := by decide
lemma hPPT_odd_21_25 : checkPolyL3LinB 33 ⟨21, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨21, by omega⟩ ⟨25, by omega⟩ - uNum ⟨21, by omega⟩ ⟨25, by omega⟩ J) = true := by
  have h1 : uNum ⟨21, by omega⟩ ⟨25, by omega⟩ = vecAt 21 25 uVec259 := rfl
  rw [h1]; exact hPPT_odd_21_25_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_23_25_raw : checkPolyL3LinB 33 ⟨23, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨23, by omega⟩ ⟨25, by omega⟩ + vecAt 23 25 uVec271 J) = true := by decide
lemma hPPT_even_23_25 : checkPolyL3LinB 33 ⟨23, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨23, by omega⟩ ⟨25, by omega⟩ + uNum ⟨23, by omega⟩ ⟨25, by omega⟩ J) = true := by
  have h1 : uNum ⟨23, by omega⟩ ⟨25, by omega⟩ = vecAt 23 25 uVec271 := rfl
  rw [h1]; exact hPPT_even_23_25_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_23_25_raw : checkPolyL3LinB 33 ⟨23, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨23, by omega⟩ ⟨25, by omega⟩ - vecAt 23 25 uVec271 J) = true := by decide
lemma hPPT_odd_23_25 : checkPolyL3LinB 33 ⟨23, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨23, by omega⟩ ⟨25, by omega⟩ - uNum ⟨23, by omega⟩ ⟨25, by omega⟩ J) = true := by
  have h1 : uNum ⟨23, by omega⟩ ⟨25, by omega⟩ = vecAt 23 25 uVec271 := rfl
  rw [h1]; exact hPPT_odd_23_25_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_25_29_raw : checkPolyL3LinB 33 ⟨25, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨25, by omega⟩ ⟨29, by omega⟩ + vecAt 25 29 uVec283 J) = true := by decide
lemma hPPT_even_25_29 : checkPolyL3LinB 33 ⟨25, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨25, by omega⟩ ⟨29, by omega⟩ + uNum ⟨25, by omega⟩ ⟨29, by omega⟩ J) = true := by
  have h1 : uNum ⟨25, by omega⟩ ⟨29, by omega⟩ = vecAt 25 29 uVec283 := rfl
  rw [h1]; exact hPPT_even_25_29_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_25_29_raw : checkPolyL3LinB 33 ⟨25, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨25, by omega⟩ ⟨29, by omega⟩ - vecAt 25 29 uVec283 J) = true := by decide
lemma hPPT_odd_25_29 : checkPolyL3LinB 33 ⟨25, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨25, by omega⟩ ⟨29, by omega⟩ - uNum ⟨25, by omega⟩ ⟨29, by omega⟩ J) = true := by
  have h1 : uNum ⟨25, by omega⟩ ⟨29, by omega⟩ = vecAt 25 29 uVec283 := rfl
  rw [h1]; exact hPPT_odd_25_29_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_28_30_raw : checkPolyL3LinB 33 ⟨28, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨28, by omega⟩ ⟨30, by omega⟩ + vecAt 28 30 uVec295 J) = true := by decide
lemma hPPT_even_28_30 : checkPolyL3LinB 33 ⟨28, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨28, by omega⟩ ⟨30, by omega⟩ + uNum ⟨28, by omega⟩ ⟨30, by omega⟩ J) = true := by
  have h1 : uNum ⟨28, by omega⟩ ⟨30, by omega⟩ = vecAt 28 30 uVec295 := rfl
  rw [h1]; exact hPPT_even_28_30_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_28_30_raw : checkPolyL3LinB 33 ⟨28, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨28, by omega⟩ ⟨30, by omega⟩ - vecAt 28 30 uVec295 J) = true := by decide
lemma hPPT_odd_28_30 : checkPolyL3LinB 33 ⟨28, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨28, by omega⟩ ⟨30, by omega⟩ - uNum ⟨28, by omega⟩ ⟨30, by omega⟩ J) = true := by
  have h1 : uNum ⟨28, by omega⟩ ⟨30, by omega⟩ = vecAt 28 30 uVec295 := rfl
  rw [h1]; exact hPPT_odd_28_30_raw

end PIQEC.Lower.N33
