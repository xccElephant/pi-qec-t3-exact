import PIQEC.Lower.N33Blocks.DataWUQ

namespace PIQEC.Lower.N33
open PIQEC.Lower PIQEC.Lower.ThreeCopy

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_0_20_raw : checkPolyL3LinB 33 ⟨0, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨20, by omega⟩] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨20, by omega⟩ + vecAt 0 20 uVec10 J) = true := by decide
lemma hPPT_even_0_20 : checkPolyL3LinB 33 ⟨0, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨20, by omega⟩] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨20, by omega⟩ + uNum ⟨0, by omega⟩ ⟨20, by omega⟩ J) = true := by
  have h1 : uNum ⟨0, by omega⟩ ⟨20, by omega⟩ = vecAt 0 20 uVec10 := rfl
  rw [h1]; exact hPPT_even_0_20_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_0_20_raw : checkPolyL3LinB 33 ⟨0, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨20, by omega⟩ - vecAt 0 20 uVec10 J) = true := by decide
lemma hPPT_odd_0_20 : checkPolyL3LinB 33 ⟨0, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨20, by omega⟩ - uNum ⟨0, by omega⟩ ⟨20, by omega⟩ J) = true := by
  have h1 : uNum ⟨0, by omega⟩ ⟨20, by omega⟩ = vecAt 0 20 uVec10 := rfl
  rw [h1]; exact hPPT_odd_0_20_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_1_11_raw : checkPolyL3LinB 33 ⟨1, by omega⟩ ⟨11, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨11, by omega⟩ + vecAt 1 11 uVec22 J) = true := by decide
lemma hPPT_even_1_11 : checkPolyL3LinB 33 ⟨1, by omega⟩ ⟨11, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨11, by omega⟩ + uNum ⟨1, by omega⟩ ⟨11, by omega⟩ J) = true := by
  have h1 : uNum ⟨1, by omega⟩ ⟨11, by omega⟩ = vecAt 1 11 uVec22 := rfl
  rw [h1]; exact hPPT_even_1_11_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_1_11_raw : checkPolyL3LinB 33 ⟨1, by omega⟩ ⟨11, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨11, by omega⟩ - vecAt 1 11 uVec22 J) = true := by decide
lemma hPPT_odd_1_11 : checkPolyL3LinB 33 ⟨1, by omega⟩ ⟨11, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨11, by omega⟩ - uNum ⟨1, by omega⟩ ⟨11, by omega⟩ J) = true := by
  have h1 : uNum ⟨1, by omega⟩ ⟨11, by omega⟩ = vecAt 1 11 uVec22 := rfl
  rw [h1]; exact hPPT_odd_1_11_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_2_2_raw : checkPolyL3LinB 33 ⟨2, by omega⟩ ⟨2, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨2, by omega⟩ + vecAt 2 2 uVec34 J) = true := by decide
lemma hPPT_even_2_2 : checkPolyL3LinB 33 ⟨2, by omega⟩ ⟨2, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨2, by omega⟩ + uNum ⟨2, by omega⟩ ⟨2, by omega⟩ J) = true := by
  have h1 : uNum ⟨2, by omega⟩ ⟨2, by omega⟩ = vecAt 2 2 uVec34 := rfl
  rw [h1]; exact hPPT_even_2_2_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_2_2_raw : checkPolyL3LinB 33 ⟨2, by omega⟩ ⟨2, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨2, by omega⟩ - vecAt 2 2 uVec34 J) = true := by decide
lemma hPPT_odd_2_2 : checkPolyL3LinB 33 ⟨2, by omega⟩ ⟨2, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨2, by omega⟩ - uNum ⟨2, by omega⟩ ⟨2, by omega⟩ J) = true := by
  have h1 : uNum ⟨2, by omega⟩ ⟨2, by omega⟩ = vecAt 2 2 uVec34 := rfl
  rw [h1]; exact hPPT_odd_2_2_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_2_26_raw : checkPolyL3LinB 33 ⟨2, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨26, by omega⟩ + vecAt 2 26 uVec46 J) = true := by decide
lemma hPPT_even_2_26 : checkPolyL3LinB 33 ⟨2, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨26, by omega⟩ + uNum ⟨2, by omega⟩ ⟨26, by omega⟩ J) = true := by
  have h1 : uNum ⟨2, by omega⟩ ⟨26, by omega⟩ = vecAt 2 26 uVec46 := rfl
  rw [h1]; exact hPPT_even_2_26_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_2_26_raw : checkPolyL3LinB 33 ⟨2, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨25, by omega⟩, ⟨27, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨26, by omega⟩ - vecAt 2 26 uVec46 J) = true := by decide
lemma hPPT_odd_2_26 : checkPolyL3LinB 33 ⟨2, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨25, by omega⟩, ⟨27, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨26, by omega⟩ - uNum ⟨2, by omega⟩ ⟨26, by omega⟩ J) = true := by
  have h1 : uNum ⟨2, by omega⟩ ⟨26, by omega⟩ = vecAt 2 26 uVec46 := rfl
  rw [h1]; exact hPPT_odd_2_26_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_3_19_raw : checkPolyL3LinB 33 ⟨3, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨19, by omega⟩ + vecAt 3 19 uVec58 J) = true := by decide
lemma hPPT_even_3_19 : checkPolyL3LinB 33 ⟨3, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨19, by omega⟩ + uNum ⟨3, by omega⟩ ⟨19, by omega⟩ J) = true := by
  have h1 : uNum ⟨3, by omega⟩ ⟨19, by omega⟩ = vecAt 3 19 uVec58 := rfl
  rw [h1]; exact hPPT_even_3_19_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_3_19_raw : checkPolyL3LinB 33 ⟨3, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨19, by omega⟩ - vecAt 3 19 uVec58 J) = true := by decide
lemma hPPT_odd_3_19 : checkPolyL3LinB 33 ⟨3, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨19, by omega⟩ - uNum ⟨3, by omega⟩ ⟨19, by omega⟩ J) = true := by
  have h1 : uNum ⟨3, by omega⟩ ⟨19, by omega⟩ = vecAt 3 19 uVec58 := rfl
  rw [h1]; exact hPPT_odd_3_19_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_4_12_raw : checkPolyL3LinB 33 ⟨4, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨12, by omega⟩ + vecAt 4 12 uVec70 J) = true := by decide
lemma hPPT_even_4_12 : checkPolyL3LinB 33 ⟨4, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨12, by omega⟩ + uNum ⟨4, by omega⟩ ⟨12, by omega⟩ J) = true := by
  have h1 : uNum ⟨4, by omega⟩ ⟨12, by omega⟩ = vecAt 4 12 uVec70 := rfl
  rw [h1]; exact hPPT_even_4_12_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_4_12_raw : checkPolyL3LinB 33 ⟨4, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨12, by omega⟩ - vecAt 4 12 uVec70 J) = true := by decide
lemma hPPT_odd_4_12 : checkPolyL3LinB 33 ⟨4, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨12, by omega⟩ - uNum ⟨4, by omega⟩ ⟨12, by omega⟩ J) = true := by
  have h1 : uNum ⟨4, by omega⟩ ⟨12, by omega⟩ = vecAt 4 12 uVec70 := rfl
  rw [h1]; exact hPPT_odd_4_12_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_5_7_raw : checkPolyL3LinB 33 ⟨5, by omega⟩ ⟨7, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨7, by omega⟩ + vecAt 5 7 uVec82 J) = true := by decide
lemma hPPT_even_5_7 : checkPolyL3LinB 33 ⟨5, by omega⟩ ⟨7, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨7, by omega⟩ + uNum ⟨5, by omega⟩ ⟨7, by omega⟩ J) = true := by
  have h1 : uNum ⟨5, by omega⟩ ⟨7, by omega⟩ = vecAt 5 7 uVec82 := rfl
  rw [h1]; exact hPPT_even_5_7_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_5_7_raw : checkPolyL3LinB 33 ⟨5, by omega⟩ ⟨7, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨7, by omega⟩ - vecAt 5 7 uVec82 J) = true := by decide
lemma hPPT_odd_5_7 : checkPolyL3LinB 33 ⟨5, by omega⟩ ⟨7, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨7, by omega⟩ - uNum ⟨5, by omega⟩ ⟨7, by omega⟩ J) = true := by
  have h1 : uNum ⟨5, by omega⟩ ⟨7, by omega⟩ = vecAt 5 7 uVec82 := rfl
  rw [h1]; exact hPPT_odd_5_7_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_5_31_raw : checkPolyL3LinB 33 ⟨5, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨31, by omega⟩ + vecAt 5 31 uVec94 J) = true := by decide
lemma hPPT_even_5_31 : checkPolyL3LinB 33 ⟨5, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨31, by omega⟩ + uNum ⟨5, by omega⟩ ⟨31, by omega⟩ J) = true := by
  have h1 : uNum ⟨5, by omega⟩ ⟨31, by omega⟩ = vecAt 5 31 uVec94 := rfl
  rw [h1]; exact hPPT_even_5_31_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_5_31_raw : checkPolyL3LinB 33 ⟨5, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨31, by omega⟩ - vecAt 5 31 uVec94 J) = true := by decide
lemma hPPT_odd_5_31 : checkPolyL3LinB 33 ⟨5, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨31, by omega⟩ - uNum ⟨5, by omega⟩ ⟨31, by omega⟩ J) = true := by
  have h1 : uNum ⟨5, by omega⟩ ⟨31, by omega⟩ = vecAt 5 31 uVec94 := rfl
  rw [h1]; exact hPPT_odd_5_31_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_6_26_raw : checkPolyL3LinB 33 ⟨6, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨26, by omega⟩ + vecAt 6 26 uVec106 J) = true := by decide
lemma hPPT_even_6_26 : checkPolyL3LinB 33 ⟨6, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨26, by omega⟩ + uNum ⟨6, by omega⟩ ⟨26, by omega⟩ J) = true := by
  have h1 : uNum ⟨6, by omega⟩ ⟨26, by omega⟩ = vecAt 6 26 uVec106 := rfl
  rw [h1]; exact hPPT_even_6_26_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_6_26_raw : checkPolyL3LinB 33 ⟨6, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨26, by omega⟩ - vecAt 6 26 uVec106 J) = true := by decide
lemma hPPT_odd_6_26 : checkPolyL3LinB 33 ⟨6, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨26, by omega⟩ - uNum ⟨6, by omega⟩ ⟨26, by omega⟩ J) = true := by
  have h1 : uNum ⟨6, by omega⟩ ⟨26, by omega⟩ = vecAt 6 26 uVec106 := rfl
  rw [h1]; exact hPPT_odd_6_26_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_7_23_raw : checkPolyL3LinB 33 ⟨7, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨23, by omega⟩ + vecAt 7 23 uVec118 J) = true := by decide
lemma hPPT_even_7_23 : checkPolyL3LinB 33 ⟨7, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨23, by omega⟩ + uNum ⟨7, by omega⟩ ⟨23, by omega⟩ J) = true := by
  have h1 : uNum ⟨7, by omega⟩ ⟨23, by omega⟩ = vecAt 7 23 uVec118 := rfl
  rw [h1]; exact hPPT_even_7_23_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_7_23_raw : checkPolyL3LinB 33 ⟨7, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨23, by omega⟩ - vecAt 7 23 uVec118 J) = true := by decide
lemma hPPT_odd_7_23 : checkPolyL3LinB 33 ⟨7, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨23, by omega⟩ - uNum ⟨7, by omega⟩ ⟨23, by omega⟩ J) = true := by
  have h1 : uNum ⟨7, by omega⟩ ⟨23, by omega⟩ = vecAt 7 23 uVec118 := rfl
  rw [h1]; exact hPPT_odd_7_23_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_8_20_raw : checkPolyL3LinB 33 ⟨8, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨20, by omega⟩ + vecAt 8 20 uVec130 J) = true := by decide
lemma hPPT_even_8_20 : checkPolyL3LinB 33 ⟨8, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨20, by omega⟩ + uNum ⟨8, by omega⟩ ⟨20, by omega⟩ J) = true := by
  have h1 : uNum ⟨8, by omega⟩ ⟨20, by omega⟩ = vecAt 8 20 uVec130 := rfl
  rw [h1]; exact hPPT_even_8_20_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_8_20_raw : checkPolyL3LinB 33 ⟨8, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨20, by omega⟩ - vecAt 8 20 uVec130 J) = true := by decide
lemma hPPT_odd_8_20 : checkPolyL3LinB 33 ⟨8, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨20, by omega⟩ - uNum ⟨8, by omega⟩ ⟨20, by omega⟩ J) = true := by
  have h1 : uNum ⟨8, by omega⟩ ⟨20, by omega⟩ = vecAt 8 20 uVec130 := rfl
  rw [h1]; exact hPPT_odd_8_20_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_9_19_raw : checkPolyL3LinB 33 ⟨9, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨19, by omega⟩ + vecAt 9 19 uVec142 J) = true := by decide
lemma hPPT_even_9_19 : checkPolyL3LinB 33 ⟨9, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨19, by omega⟩ + uNum ⟨9, by omega⟩ ⟨19, by omega⟩ J) = true := by
  have h1 : uNum ⟨9, by omega⟩ ⟨19, by omega⟩ = vecAt 9 19 uVec142 := rfl
  rw [h1]; exact hPPT_even_9_19_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_9_19_raw : checkPolyL3LinB 33 ⟨9, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨19, by omega⟩ - vecAt 9 19 uVec142 J) = true := by decide
lemma hPPT_odd_9_19 : checkPolyL3LinB 33 ⟨9, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨19, by omega⟩ - uNum ⟨9, by omega⟩ ⟨19, by omega⟩ J) = true := by
  have h1 : uNum ⟨9, by omega⟩ ⟨19, by omega⟩ = vecAt 9 19 uVec142 := rfl
  rw [h1]; exact hPPT_odd_9_19_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_10_18_raw : checkPolyL3LinB 33 ⟨10, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨18, by omega⟩ + vecAt 10 18 uVec154 J) = true := by decide
lemma hPPT_even_10_18 : checkPolyL3LinB 33 ⟨10, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨18, by omega⟩ + uNum ⟨10, by omega⟩ ⟨18, by omega⟩ J) = true := by
  have h1 : uNum ⟨10, by omega⟩ ⟨18, by omega⟩ = vecAt 10 18 uVec154 := rfl
  rw [h1]; exact hPPT_even_10_18_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_10_18_raw : checkPolyL3LinB 33 ⟨10, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨18, by omega⟩ - vecAt 10 18 uVec154 J) = true := by decide
lemma hPPT_odd_10_18 : checkPolyL3LinB 33 ⟨10, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨18, by omega⟩ - uNum ⟨10, by omega⟩ ⟨18, by omega⟩ J) = true := by
  have h1 : uNum ⟨10, by omega⟩ ⟨18, by omega⟩ = vecAt 10 18 uVec154 := rfl
  rw [h1]; exact hPPT_odd_10_18_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_11_19_raw : checkPolyL3LinB 33 ⟨11, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨19, by omega⟩ + vecAt 11 19 uVec166 J) = true := by decide
lemma hPPT_even_11_19 : checkPolyL3LinB 33 ⟨11, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨19, by omega⟩ + uNum ⟨11, by omega⟩ ⟨19, by omega⟩ J) = true := by
  have h1 : uNum ⟨11, by omega⟩ ⟨19, by omega⟩ = vecAt 11 19 uVec166 := rfl
  rw [h1]; exact hPPT_even_11_19_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_11_19_raw : checkPolyL3LinB 33 ⟨11, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨19, by omega⟩ - vecAt 11 19 uVec166 J) = true := by decide
lemma hPPT_odd_11_19 : checkPolyL3LinB 33 ⟨11, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨19, by omega⟩ - uNum ⟨11, by omega⟩ ⟨19, by omega⟩ J) = true := by
  have h1 : uNum ⟨11, by omega⟩ ⟨19, by omega⟩ = vecAt 11 19 uVec166 := rfl
  rw [h1]; exact hPPT_odd_11_19_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_12_20_raw : checkPolyL3LinB 33 ⟨12, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨20, by omega⟩ + vecAt 12 20 uVec178 J) = true := by decide
lemma hPPT_even_12_20 : checkPolyL3LinB 33 ⟨12, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨20, by omega⟩ + uNum ⟨12, by omega⟩ ⟨20, by omega⟩ J) = true := by
  have h1 : uNum ⟨12, by omega⟩ ⟨20, by omega⟩ = vecAt 12 20 uVec178 := rfl
  rw [h1]; exact hPPT_even_12_20_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_12_20_raw : checkPolyL3LinB 33 ⟨12, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨20, by omega⟩ - vecAt 12 20 uVec178 J) = true := by decide
lemma hPPT_odd_12_20 : checkPolyL3LinB 33 ⟨12, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨20, by omega⟩ - uNum ⟨12, by omega⟩ ⟨20, by omega⟩ J) = true := by
  have h1 : uNum ⟨12, by omega⟩ ⟨20, by omega⟩ = vecAt 12 20 uVec178 := rfl
  rw [h1]; exact hPPT_odd_12_20_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_13_23_raw : checkPolyL3LinB 33 ⟨13, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨13, by omega⟩ ⟨23, by omega⟩ + vecAt 13 23 uVec190 J) = true := by decide
lemma hPPT_even_13_23 : checkPolyL3LinB 33 ⟨13, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨13, by omega⟩ ⟨23, by omega⟩ + uNum ⟨13, by omega⟩ ⟨23, by omega⟩ J) = true := by
  have h1 : uNum ⟨13, by omega⟩ ⟨23, by omega⟩ = vecAt 13 23 uVec190 := rfl
  rw [h1]; exact hPPT_even_13_23_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_13_23_raw : checkPolyL3LinB 33 ⟨13, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨13, by omega⟩ ⟨23, by omega⟩ - vecAt 13 23 uVec190 J) = true := by decide
lemma hPPT_odd_13_23 : checkPolyL3LinB 33 ⟨13, by omega⟩ ⟨23, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨13, by omega⟩ ⟨23, by omega⟩ - uNum ⟨13, by omega⟩ ⟨23, by omega⟩ J) = true := by
  have h1 : uNum ⟨13, by omega⟩ ⟨23, by omega⟩ = vecAt 13 23 uVec190 := rfl
  rw [h1]; exact hPPT_odd_13_23_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_14_26_raw : checkPolyL3LinB 33 ⟨14, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨14, by omega⟩ ⟨26, by omega⟩ + vecAt 14 26 uVec202 J) = true := by decide
lemma hPPT_even_14_26 : checkPolyL3LinB 33 ⟨14, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨14, by omega⟩ ⟨26, by omega⟩ + uNum ⟨14, by omega⟩ ⟨26, by omega⟩ J) = true := by
  have h1 : uNum ⟨14, by omega⟩ ⟨26, by omega⟩ = vecAt 14 26 uVec202 := rfl
  rw [h1]; exact hPPT_even_14_26_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_14_26_raw : checkPolyL3LinB 33 ⟨14, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨14, by omega⟩ ⟨26, by omega⟩ - vecAt 14 26 uVec202 J) = true := by decide
lemma hPPT_odd_14_26 : checkPolyL3LinB 33 ⟨14, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨14, by omega⟩ ⟨26, by omega⟩ - uNum ⟨14, by omega⟩ ⟨26, by omega⟩ J) = true := by
  have h1 : uNum ⟨14, by omega⟩ ⟨26, by omega⟩ = vecAt 14 26 uVec202 := rfl
  rw [h1]; exact hPPT_odd_14_26_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_15_31_raw : checkPolyL3LinB 33 ⟨15, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨15, by omega⟩ ⟨31, by omega⟩ + vecAt 15 31 uVec214 J) = true := by decide
lemma hPPT_even_15_31 : checkPolyL3LinB 33 ⟨15, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨15, by omega⟩ ⟨31, by omega⟩ + uNum ⟨15, by omega⟩ ⟨31, by omega⟩ J) = true := by
  have h1 : uNum ⟨15, by omega⟩ ⟨31, by omega⟩ = vecAt 15 31 uVec214 := rfl
  rw [h1]; exact hPPT_even_15_31_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_15_31_raw : checkPolyL3LinB 33 ⟨15, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨15, by omega⟩ ⟨31, by omega⟩ - vecAt 15 31 uVec214 J) = true := by decide
lemma hPPT_odd_15_31 : checkPolyL3LinB 33 ⟨15, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨15, by omega⟩ ⟨31, by omega⟩ - uNum ⟨15, by omega⟩ ⟨31, by omega⟩ J) = true := by
  have h1 : uNum ⟨15, by omega⟩ ⟨31, by omega⟩ = vecAt 15 31 uVec214 := rfl
  rw [h1]; exact hPPT_odd_15_31_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_17_19_raw : checkPolyL3LinB 33 ⟨17, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨17, by omega⟩ ⟨19, by omega⟩ + vecAt 17 19 uVec226 J) = true := by decide
lemma hPPT_even_17_19 : checkPolyL3LinB 33 ⟨17, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨17, by omega⟩ ⟨19, by omega⟩ + uNum ⟨17, by omega⟩ ⟨19, by omega⟩ J) = true := by
  have h1 : uNum ⟨17, by omega⟩ ⟨19, by omega⟩ = vecAt 17 19 uVec226 := rfl
  rw [h1]; exact hPPT_even_17_19_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_17_19_raw : checkPolyL3LinB 33 ⟨17, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨17, by omega⟩ ⟨19, by omega⟩ - vecAt 17 19 uVec226 J) = true := by decide
lemma hPPT_odd_17_19 : checkPolyL3LinB 33 ⟨17, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨17, by omega⟩ ⟨19, by omega⟩ - uNum ⟨17, by omega⟩ ⟨19, by omega⟩ J) = true := by
  have h1 : uNum ⟨17, by omega⟩ ⟨19, by omega⟩ = vecAt 17 19 uVec226 := rfl
  rw [h1]; exact hPPT_odd_17_19_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_18_26_raw : checkPolyL3LinB 33 ⟨18, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨18, by omega⟩ ⟨26, by omega⟩ + vecAt 18 26 uVec238 J) = true := by decide
lemma hPPT_even_18_26 : checkPolyL3LinB 33 ⟨18, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨18, by omega⟩ ⟨26, by omega⟩ + uNum ⟨18, by omega⟩ ⟨26, by omega⟩ J) = true := by
  have h1 : uNum ⟨18, by omega⟩ ⟨26, by omega⟩ = vecAt 18 26 uVec238 := rfl
  rw [h1]; exact hPPT_even_18_26_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_18_26_raw : checkPolyL3LinB 33 ⟨18, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨18, by omega⟩ ⟨26, by omega⟩ - vecAt 18 26 uVec238 J) = true := by decide
lemma hPPT_odd_18_26 : checkPolyL3LinB 33 ⟨18, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨18, by omega⟩ ⟨26, by omega⟩ - uNum ⟨18, by omega⟩ ⟨26, by omega⟩ J) = true := by
  have h1 : uNum ⟨18, by omega⟩ ⟨26, by omega⟩ = vecAt 18 26 uVec238 := rfl
  rw [h1]; exact hPPT_odd_18_26_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_20_20_raw : checkPolyL3LinB 33 ⟨20, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨20, by omega⟩ ⟨20, by omega⟩ + vecAt 20 20 uVec250 J) = true := by decide
lemma hPPT_even_20_20 : checkPolyL3LinB 33 ⟨20, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨20, by omega⟩ ⟨20, by omega⟩ + uNum ⟨20, by omega⟩ ⟨20, by omega⟩ J) = true := by
  have h1 : uNum ⟨20, by omega⟩ ⟨20, by omega⟩ = vecAt 20 20 uVec250 := rfl
  rw [h1]; exact hPPT_even_20_20_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_20_20_raw : checkPolyL3LinB 33 ⟨20, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨20, by omega⟩ ⟨20, by omega⟩ - vecAt 20 20 uVec250 J) = true := by decide
lemma hPPT_odd_20_20 : checkPolyL3LinB 33 ⟨20, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨20, by omega⟩ ⟨20, by omega⟩ - uNum ⟨20, by omega⟩ ⟨20, by omega⟩ J) = true := by
  have h1 : uNum ⟨20, by omega⟩ ⟨20, by omega⟩ = vecAt 20 20 uVec250 := rfl
  rw [h1]; exact hPPT_odd_20_20_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_21_31_raw : checkPolyL3LinB 33 ⟨21, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨21, by omega⟩ ⟨31, by omega⟩ + vecAt 21 31 uVec262 J) = true := by decide
lemma hPPT_even_21_31 : checkPolyL3LinB 33 ⟨21, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨21, by omega⟩ ⟨31, by omega⟩ + uNum ⟨21, by omega⟩ ⟨31, by omega⟩ J) = true := by
  have h1 : uNum ⟨21, by omega⟩ ⟨31, by omega⟩ = vecAt 21 31 uVec262 := rfl
  rw [h1]; exact hPPT_even_21_31_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_21_31_raw : checkPolyL3LinB 33 ⟨21, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨21, by omega⟩ ⟨31, by omega⟩ - vecAt 21 31 uVec262 J) = true := by decide
lemma hPPT_odd_21_31 : checkPolyL3LinB 33 ⟨21, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨21, by omega⟩ ⟨31, by omega⟩ - uNum ⟨21, by omega⟩ ⟨31, by omega⟩ J) = true := by
  have h1 : uNum ⟨21, by omega⟩ ⟨31, by omega⟩ = vecAt 21 31 uVec262 := rfl
  rw [h1]; exact hPPT_odd_21_31_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_23_31_raw : checkPolyL3LinB 33 ⟨23, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨23, by omega⟩ ⟨31, by omega⟩ + vecAt 23 31 uVec274 J) = true := by decide
lemma hPPT_even_23_31 : checkPolyL3LinB 33 ⟨23, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨23, by omega⟩ ⟨31, by omega⟩ + uNum ⟨23, by omega⟩ ⟨31, by omega⟩ J) = true := by
  have h1 : uNum ⟨23, by omega⟩ ⟨31, by omega⟩ = vecAt 23 31 uVec274 := rfl
  rw [h1]; exact hPPT_even_23_31_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_23_31_raw : checkPolyL3LinB 33 ⟨23, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨23, by omega⟩ ⟨31, by omega⟩ - vecAt 23 31 uVec274 J) = true := by decide
lemma hPPT_odd_23_31 : checkPolyL3LinB 33 ⟨23, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨23, by omega⟩ ⟨31, by omega⟩ - uNum ⟨23, by omega⟩ ⟨31, by omega⟩ J) = true := by
  have h1 : uNum ⟨23, by omega⟩ ⟨31, by omega⟩ = vecAt 23 31 uVec274 := rfl
  rw [h1]; exact hPPT_odd_23_31_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_26_26_raw : checkPolyL3LinB 33 ⟨26, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨26, by omega⟩ ⟨26, by omega⟩ + vecAt 26 26 uVec286 J) = true := by decide
lemma hPPT_even_26_26 : checkPolyL3LinB 33 ⟨26, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨26, by omega⟩ ⟨26, by omega⟩ + uNum ⟨26, by omega⟩ ⟨26, by omega⟩ J) = true := by
  have h1 : uNum ⟨26, by omega⟩ ⟨26, by omega⟩ = vecAt 26 26 uVec286 := rfl
  rw [h1]; exact hPPT_even_26_26_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_26_26_raw : checkPolyL3LinB 33 ⟨26, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨26, by omega⟩ ⟨26, by omega⟩ - vecAt 26 26 uVec286 J) = true := by decide
lemma hPPT_odd_26_26 : checkPolyL3LinB 33 ⟨26, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨26, by omega⟩ ⟨26, by omega⟩ - uNum ⟨26, by omega⟩ ⟨26, by omega⟩ J) = true := by
  have h1 : uNum ⟨26, by omega⟩ ⟨26, by omega⟩ = vecAt 26 26 uVec286 := rfl
  rw [h1]; exact hPPT_odd_26_26_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_29_31_raw : checkPolyL3LinB 33 ⟨29, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨29, by omega⟩ ⟨31, by omega⟩ + vecAt 29 31 uVec298 J) = true := by decide
lemma hPPT_even_29_31 : checkPolyL3LinB 33 ⟨29, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨29, by omega⟩ ⟨31, by omega⟩ + uNum ⟨29, by omega⟩ ⟨31, by omega⟩ J) = true := by
  have h1 : uNum ⟨29, by omega⟩ ⟨31, by omega⟩ = vecAt 29 31 uVec298 := rfl
  rw [h1]; exact hPPT_even_29_31_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_29_31_raw : checkPolyL3LinB 33 ⟨29, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨29, by omega⟩ ⟨31, by omega⟩ - vecAt 29 31 uVec298 J) = true := by decide
lemma hPPT_odd_29_31 : checkPolyL3LinB 33 ⟨29, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨29, by omega⟩ ⟨31, by omega⟩ - uNum ⟨29, by omega⟩ ⟨31, by omega⟩ J) = true := by
  have h1 : uNum ⟨29, by omega⟩ ⟨31, by omega⟩ = vecAt 29 31 uVec298 := rfl
  rw [h1]; exact hPPT_odd_29_31_raw

end PIQEC.Lower.N33
