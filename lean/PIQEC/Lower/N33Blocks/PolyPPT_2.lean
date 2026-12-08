import PIQEC.Lower.N33Blocks.DataWUQ

namespace PIQEC.Lower.N33
open PIQEC.Lower PIQEC.Lower.ThreeCopy

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_0_4_raw : checkPolyL3LinB 33 ⟨0, by omega⟩ ⟨4, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨4, by omega⟩ + vecAt 0 4 uVec2 J) = true := by decide
lemma hPPT_even_0_4 : checkPolyL3LinB 33 ⟨0, by omega⟩ ⟨4, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨4, by omega⟩ + uNum ⟨0, by omega⟩ ⟨4, by omega⟩ J) = true := by
  have h1 : uNum ⟨0, by omega⟩ ⟨4, by omega⟩ = vecAt 0 4 uVec2 := rfl
  rw [h1]; exact hPPT_even_0_4_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_0_4_raw : checkPolyL3LinB 33 ⟨0, by omega⟩ ⟨4, by omega⟩ fL3Z gL3Z [] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨4, by omega⟩ - vecAt 0 4 uVec2 J) = true := by decide
lemma hPPT_odd_0_4 : checkPolyL3LinB 33 ⟨0, by omega⟩ ⟨4, by omega⟩ fL3Z gL3Z [] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨4, by omega⟩ - uNum ⟨0, by omega⟩ ⟨4, by omega⟩ J) = true := by
  have h1 : uNum ⟨0, by omega⟩ ⟨4, by omega⟩ = vecAt 0 4 uVec2 := rfl
  rw [h1]; exact hPPT_odd_0_4_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_0_28_raw : checkPolyL3LinB 33 ⟨0, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨28, by omega⟩] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨28, by omega⟩ + vecAt 0 28 uVec14 J) = true := by decide
lemma hPPT_even_0_28 : checkPolyL3LinB 33 ⟨0, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨28, by omega⟩] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨28, by omega⟩ + uNum ⟨0, by omega⟩ ⟨28, by omega⟩ J) = true := by
  have h1 : uNum ⟨0, by omega⟩ ⟨28, by omega⟩ = vecAt 0 28 uVec14 := rfl
  rw [h1]; exact hPPT_even_0_28_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_0_28_raw : checkPolyL3LinB 33 ⟨0, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨28, by omega⟩ - vecAt 0 28 uVec14 J) = true := by decide
lemma hPPT_odd_0_28 : checkPolyL3LinB 33 ⟨0, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨28, by omega⟩ - uNum ⟨0, by omega⟩ ⟨28, by omega⟩ J) = true := by
  have h1 : uNum ⟨0, by omega⟩ ⟨28, by omega⟩ = vecAt 0 28 uVec14 := rfl
  rw [h1]; exact hPPT_odd_0_28_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_1_19_raw : checkPolyL3LinB 33 ⟨1, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨18, by omega⟩, ⟨20, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨19, by omega⟩ + vecAt 1 19 uVec26 J) = true := by decide
lemma hPPT_even_1_19 : checkPolyL3LinB 33 ⟨1, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨18, by omega⟩, ⟨20, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨19, by omega⟩ + uNum ⟨1, by omega⟩ ⟨19, by omega⟩ J) = true := by
  have h1 : uNum ⟨1, by omega⟩ ⟨19, by omega⟩ = vecAt 1 19 uVec26 := rfl
  rw [h1]; exact hPPT_even_1_19_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_1_19_raw : checkPolyL3LinB 33 ⟨1, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨19, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨19, by omega⟩ - vecAt 1 19 uVec26 J) = true := by decide
lemma hPPT_odd_1_19 : checkPolyL3LinB 33 ⟨1, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨19, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨19, by omega⟩ - uNum ⟨1, by omega⟩ ⟨19, by omega⟩ J) = true := by
  have h1 : uNum ⟨1, by omega⟩ ⟨19, by omega⟩ = vecAt 1 19 uVec26 := rfl
  rw [h1]; exact hPPT_odd_1_19_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_2_10_raw : checkPolyL3LinB 33 ⟨2, by omega⟩ ⟨10, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨10, by omega⟩ + vecAt 2 10 uVec38 J) = true := by decide
lemma hPPT_even_2_10 : checkPolyL3LinB 33 ⟨2, by omega⟩ ⟨10, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨10, by omega⟩ + uNum ⟨2, by omega⟩ ⟨10, by omega⟩ J) = true := by
  have h1 : uNum ⟨2, by omega⟩ ⟨10, by omega⟩ = vecAt 2 10 uVec38 := rfl
  rw [h1]; exact hPPT_even_2_10_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_2_10_raw : checkPolyL3LinB 33 ⟨2, by omega⟩ ⟨10, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨10, by omega⟩ - vecAt 2 10 uVec38 J) = true := by decide
lemma hPPT_odd_2_10 : checkPolyL3LinB 33 ⟨2, by omega⟩ ⟨10, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨10, by omega⟩ - uNum ⟨2, by omega⟩ ⟨10, by omega⟩ J) = true := by
  have h1 : uNum ⟨2, by omega⟩ ⟨10, by omega⟩ = vecAt 2 10 uVec38 := rfl
  rw [h1]; exact hPPT_odd_2_10_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_3_3_raw : checkPolyL3LinB 33 ⟨3, by omega⟩ ⟨3, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨3, by omega⟩ + vecAt 3 3 uVec50 J) = true := by decide
lemma hPPT_even_3_3 : checkPolyL3LinB 33 ⟨3, by omega⟩ ⟨3, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨3, by omega⟩ + uNum ⟨3, by omega⟩ ⟨3, by omega⟩ J) = true := by
  have h1 : uNum ⟨3, by omega⟩ ⟨3, by omega⟩ = vecAt 3 3 uVec50 := rfl
  rw [h1]; exact hPPT_even_3_3_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_3_3_raw : checkPolyL3LinB 33 ⟨3, by omega⟩ ⟨3, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨3, by omega⟩ - vecAt 3 3 uVec50 J) = true := by decide
lemma hPPT_odd_3_3 : checkPolyL3LinB 33 ⟨3, by omega⟩ ⟨3, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨3, by omega⟩ - uNum ⟨3, by omega⟩ ⟨3, by omega⟩ J) = true := by
  have h1 : uNum ⟨3, by omega⟩ ⟨3, by omega⟩ = vecAt 3 3 uVec50 := rfl
  rw [h1]; exact hPPT_odd_3_3_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_3_27_raw : checkPolyL3LinB 33 ⟨3, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨27, by omega⟩ + vecAt 3 27 uVec62 J) = true := by decide
lemma hPPT_even_3_27 : checkPolyL3LinB 33 ⟨3, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨27, by omega⟩ + uNum ⟨3, by omega⟩ ⟨27, by omega⟩ J) = true := by
  have h1 : uNum ⟨3, by omega⟩ ⟨27, by omega⟩ = vecAt 3 27 uVec62 := rfl
  rw [h1]; exact hPPT_even_3_27_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_3_27_raw : checkPolyL3LinB 33 ⟨3, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨27, by omega⟩ - vecAt 3 27 uVec62 J) = true := by decide
lemma hPPT_odd_3_27 : checkPolyL3LinB 33 ⟨3, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨27, by omega⟩ - uNum ⟨3, by omega⟩ ⟨27, by omega⟩ J) = true := by
  have h1 : uNum ⟨3, by omega⟩ ⟨27, by omega⟩ = vecAt 3 27 uVec62 := rfl
  rw [h1]; exact hPPT_odd_3_27_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_4_20_raw : checkPolyL3LinB 33 ⟨4, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨20, by omega⟩ + vecAt 4 20 uVec74 J) = true := by decide
lemma hPPT_even_4_20 : checkPolyL3LinB 33 ⟨4, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨20, by omega⟩ + uNum ⟨4, by omega⟩ ⟨20, by omega⟩ J) = true := by
  have h1 : uNum ⟨4, by omega⟩ ⟨20, by omega⟩ = vecAt 4 20 uVec74 := rfl
  rw [h1]; exact hPPT_even_4_20_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_4_20_raw : checkPolyL3LinB 33 ⟨4, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨20, by omega⟩ - vecAt 4 20 uVec74 J) = true := by decide
lemma hPPT_odd_4_20 : checkPolyL3LinB 33 ⟨4, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨20, by omega⟩ - uNum ⟨4, by omega⟩ ⟨20, by omega⟩ J) = true := by
  have h1 : uNum ⟨4, by omega⟩ ⟨20, by omega⟩ = vecAt 4 20 uVec74 := rfl
  rw [h1]; exact hPPT_odd_4_20_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_5_15_raw : checkPolyL3LinB 33 ⟨5, by omega⟩ ⟨15, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨15, by omega⟩ + vecAt 5 15 uVec86 J) = true := by decide
lemma hPPT_even_5_15 : checkPolyL3LinB 33 ⟨5, by omega⟩ ⟨15, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨15, by omega⟩ + uNum ⟨5, by omega⟩ ⟨15, by omega⟩ J) = true := by
  have h1 : uNum ⟨5, by omega⟩ ⟨15, by omega⟩ = vecAt 5 15 uVec86 := rfl
  rw [h1]; exact hPPT_even_5_15_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_5_15_raw : checkPolyL3LinB 33 ⟨5, by omega⟩ ⟨15, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨15, by omega⟩ - vecAt 5 15 uVec86 J) = true := by decide
lemma hPPT_odd_5_15 : checkPolyL3LinB 33 ⟨5, by omega⟩ ⟨15, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨15, by omega⟩ - uNum ⟨5, by omega⟩ ⟨15, by omega⟩ J) = true := by
  have h1 : uNum ⟨5, by omega⟩ ⟨15, by omega⟩ = vecAt 5 15 uVec86 := rfl
  rw [h1]; exact hPPT_odd_5_15_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_6_10_raw : checkPolyL3LinB 33 ⟨6, by omega⟩ ⟨10, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨10, by omega⟩ + vecAt 6 10 uVec98 J) = true := by decide
lemma hPPT_even_6_10 : checkPolyL3LinB 33 ⟨6, by omega⟩ ⟨10, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨10, by omega⟩ + uNum ⟨6, by omega⟩ ⟨10, by omega⟩ J) = true := by
  have h1 : uNum ⟨6, by omega⟩ ⟨10, by omega⟩ = vecAt 6 10 uVec98 := rfl
  rw [h1]; exact hPPT_even_6_10_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_6_10_raw : checkPolyL3LinB 33 ⟨6, by omega⟩ ⟨10, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨10, by omega⟩ - vecAt 6 10 uVec98 J) = true := by decide
lemma hPPT_odd_6_10 : checkPolyL3LinB 33 ⟨6, by omega⟩ ⟨10, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨10, by omega⟩ - uNum ⟨6, by omega⟩ ⟨10, by omega⟩ J) = true := by
  have h1 : uNum ⟨6, by omega⟩ ⟨10, by omega⟩ = vecAt 6 10 uVec98 := rfl
  rw [h1]; exact hPPT_odd_6_10_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_7_7_raw : checkPolyL3LinB 33 ⟨7, by omega⟩ ⟨7, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨7, by omega⟩ + vecAt 7 7 uVec110 J) = true := by decide
lemma hPPT_even_7_7 : checkPolyL3LinB 33 ⟨7, by omega⟩ ⟨7, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨7, by omega⟩ + uNum ⟨7, by omega⟩ ⟨7, by omega⟩ J) = true := by
  have h1 : uNum ⟨7, by omega⟩ ⟨7, by omega⟩ = vecAt 7 7 uVec110 := rfl
  rw [h1]; exact hPPT_even_7_7_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_7_7_raw : checkPolyL3LinB 33 ⟨7, by omega⟩ ⟨7, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨7, by omega⟩ - vecAt 7 7 uVec110 J) = true := by decide
lemma hPPT_odd_7_7 : checkPolyL3LinB 33 ⟨7, by omega⟩ ⟨7, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨7, by omega⟩ - uNum ⟨7, by omega⟩ ⟨7, by omega⟩ J) = true := by
  have h1 : uNum ⟨7, by omega⟩ ⟨7, by omega⟩ = vecAt 7 7 uVec110 := rfl
  rw [h1]; exact hPPT_odd_7_7_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_7_31_raw : checkPolyL3LinB 33 ⟨7, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨31, by omega⟩ + vecAt 7 31 uVec122 J) = true := by decide
lemma hPPT_even_7_31 : checkPolyL3LinB 33 ⟨7, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨31, by omega⟩ + uNum ⟨7, by omega⟩ ⟨31, by omega⟩ J) = true := by
  have h1 : uNum ⟨7, by omega⟩ ⟨31, by omega⟩ = vecAt 7 31 uVec122 := rfl
  rw [h1]; exact hPPT_even_7_31_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_7_31_raw : checkPolyL3LinB 33 ⟨7, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨31, by omega⟩ - vecAt 7 31 uVec122 J) = true := by decide
lemma hPPT_odd_7_31 : checkPolyL3LinB 33 ⟨7, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨31, by omega⟩ - uNum ⟨7, by omega⟩ ⟨31, by omega⟩ J) = true := by
  have h1 : uNum ⟨7, by omega⟩ ⟨31, by omega⟩ = vecAt 7 31 uVec122 := rfl
  rw [h1]; exact hPPT_odd_7_31_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_8_28_raw : checkPolyL3LinB 33 ⟨8, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨28, by omega⟩ + vecAt 8 28 uVec134 J) = true := by decide
lemma hPPT_even_8_28 : checkPolyL3LinB 33 ⟨8, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨28, by omega⟩ + uNum ⟨8, by omega⟩ ⟨28, by omega⟩ J) = true := by
  have h1 : uNum ⟨8, by omega⟩ ⟨28, by omega⟩ = vecAt 8 28 uVec134 := rfl
  rw [h1]; exact hPPT_even_8_28_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_8_28_raw : checkPolyL3LinB 33 ⟨8, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨28, by omega⟩ - vecAt 8 28 uVec134 J) = true := by decide
lemma hPPT_odd_8_28 : checkPolyL3LinB 33 ⟨8, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨28, by omega⟩ - uNum ⟨8, by omega⟩ ⟨28, by omega⟩ J) = true := by
  have h1 : uNum ⟨8, by omega⟩ ⟨28, by omega⟩ = vecAt 8 28 uVec134 := rfl
  rw [h1]; exact hPPT_odd_8_28_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_9_27_raw : checkPolyL3LinB 33 ⟨9, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨27, by omega⟩ + vecAt 9 27 uVec146 J) = true := by decide
lemma hPPT_even_9_27 : checkPolyL3LinB 33 ⟨9, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨27, by omega⟩ + uNum ⟨9, by omega⟩ ⟨27, by omega⟩ J) = true := by
  have h1 : uNum ⟨9, by omega⟩ ⟨27, by omega⟩ = vecAt 9 27 uVec146 := rfl
  rw [h1]; exact hPPT_even_9_27_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_9_27_raw : checkPolyL3LinB 33 ⟨9, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨27, by omega⟩ - vecAt 9 27 uVec146 J) = true := by decide
lemma hPPT_odd_9_27 : checkPolyL3LinB 33 ⟨9, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨27, by omega⟩ - uNum ⟨9, by omega⟩ ⟨27, by omega⟩ J) = true := by
  have h1 : uNum ⟨9, by omega⟩ ⟨27, by omega⟩ = vecAt 9 27 uVec146 := rfl
  rw [h1]; exact hPPT_odd_9_27_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_10_26_raw : checkPolyL3LinB 33 ⟨10, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨26, by omega⟩ + vecAt 10 26 uVec158 J) = true := by decide
lemma hPPT_even_10_26 : checkPolyL3LinB 33 ⟨10, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨26, by omega⟩ + uNum ⟨10, by omega⟩ ⟨26, by omega⟩ J) = true := by
  have h1 : uNum ⟨10, by omega⟩ ⟨26, by omega⟩ = vecAt 10 26 uVec158 := rfl
  rw [h1]; exact hPPT_even_10_26_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_10_26_raw : checkPolyL3LinB 33 ⟨10, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨26, by omega⟩ - vecAt 10 26 uVec158 J) = true := by decide
lemma hPPT_odd_10_26 : checkPolyL3LinB 33 ⟨10, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨26, by omega⟩ - uNum ⟨10, by omega⟩ ⟨26, by omega⟩ J) = true := by
  have h1 : uNum ⟨10, by omega⟩ ⟨26, by omega⟩ = vecAt 10 26 uVec158 := rfl
  rw [h1]; exact hPPT_odd_10_26_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_11_27_raw : checkPolyL3LinB 33 ⟨11, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨27, by omega⟩ + vecAt 11 27 uVec170 J) = true := by decide
lemma hPPT_even_11_27 : checkPolyL3LinB 33 ⟨11, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨27, by omega⟩ + uNum ⟨11, by omega⟩ ⟨27, by omega⟩ J) = true := by
  have h1 : uNum ⟨11, by omega⟩ ⟨27, by omega⟩ = vecAt 11 27 uVec170 := rfl
  rw [h1]; exact hPPT_even_11_27_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_11_27_raw : checkPolyL3LinB 33 ⟨11, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨27, by omega⟩ - vecAt 11 27 uVec170 J) = true := by decide
lemma hPPT_odd_11_27 : checkPolyL3LinB 33 ⟨11, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨27, by omega⟩ - uNum ⟨11, by omega⟩ ⟨27, by omega⟩ J) = true := by
  have h1 : uNum ⟨11, by omega⟩ ⟨27, by omega⟩ = vecAt 11 27 uVec170 := rfl
  rw [h1]; exact hPPT_odd_11_27_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_12_28_raw : checkPolyL3LinB 33 ⟨12, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨28, by omega⟩ + vecAt 12 28 uVec182 J) = true := by decide
lemma hPPT_even_12_28 : checkPolyL3LinB 33 ⟨12, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨28, by omega⟩ + uNum ⟨12, by omega⟩ ⟨28, by omega⟩ J) = true := by
  have h1 : uNum ⟨12, by omega⟩ ⟨28, by omega⟩ = vecAt 12 28 uVec182 := rfl
  rw [h1]; exact hPPT_even_12_28_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_12_28_raw : checkPolyL3LinB 33 ⟨12, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨28, by omega⟩ - vecAt 12 28 uVec182 J) = true := by decide
lemma hPPT_odd_12_28 : checkPolyL3LinB 33 ⟨12, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨28, by omega⟩ - uNum ⟨12, by omega⟩ ⟨28, by omega⟩ J) = true := by
  have h1 : uNum ⟨12, by omega⟩ ⟨28, by omega⟩ = vecAt 12 28 uVec182 := rfl
  rw [h1]; exact hPPT_odd_12_28_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_13_31_raw : checkPolyL3LinB 33 ⟨13, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨13, by omega⟩ ⟨31, by omega⟩ + vecAt 13 31 uVec194 J) = true := by decide
lemma hPPT_even_13_31 : checkPolyL3LinB 33 ⟨13, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨13, by omega⟩ ⟨31, by omega⟩ + uNum ⟨13, by omega⟩ ⟨31, by omega⟩ J) = true := by
  have h1 : uNum ⟨13, by omega⟩ ⟨31, by omega⟩ = vecAt 13 31 uVec194 := rfl
  rw [h1]; exact hPPT_even_13_31_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_13_31_raw : checkPolyL3LinB 33 ⟨13, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨13, by omega⟩ ⟨31, by omega⟩ - vecAt 13 31 uVec194 J) = true := by decide
lemma hPPT_odd_13_31 : checkPolyL3LinB 33 ⟨13, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨13, by omega⟩ ⟨31, by omega⟩ - uNum ⟨13, by omega⟩ ⟨31, by omega⟩ J) = true := by
  have h1 : uNum ⟨13, by omega⟩ ⟨31, by omega⟩ = vecAt 13 31 uVec194 := rfl
  rw [h1]; exact hPPT_odd_13_31_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_15_15_raw : checkPolyL3LinB 33 ⟨15, by omega⟩ ⟨15, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩] (fun J => kQU * qNum J ⟨15, by omega⟩ ⟨15, by omega⟩ + vecAt 15 15 uVec206 J) = true := by decide
lemma hPPT_even_15_15 : checkPolyL3LinB 33 ⟨15, by omega⟩ ⟨15, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩] (fun J => kQU * qNum J ⟨15, by omega⟩ ⟨15, by omega⟩ + uNum ⟨15, by omega⟩ ⟨15, by omega⟩ J) = true := by
  have h1 : uNum ⟨15, by omega⟩ ⟨15, by omega⟩ = vecAt 15 15 uVec206 := rfl
  rw [h1]; exact hPPT_even_15_15_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_15_15_raw : checkPolyL3LinB 33 ⟨15, by omega⟩ ⟨15, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩] (fun J => kQU * qNum J ⟨15, by omega⟩ ⟨15, by omega⟩ - vecAt 15 15 uVec206 J) = true := by decide
lemma hPPT_odd_15_15 : checkPolyL3LinB 33 ⟨15, by omega⟩ ⟨15, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩] (fun J => kQU * qNum J ⟨15, by omega⟩ ⟨15, by omega⟩ - uNum ⟨15, by omega⟩ ⟨15, by omega⟩ J) = true := by
  have h1 : uNum ⟨15, by omega⟩ ⟨15, by omega⟩ = vecAt 15 15 uVec206 := rfl
  rw [h1]; exact hPPT_odd_15_15_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_16_20_raw : checkPolyL3LinB 33 ⟨16, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨16, by omega⟩ ⟨20, by omega⟩ + vecAt 16 20 uVec218 J) = true := by decide
lemma hPPT_even_16_20 : checkPolyL3LinB 33 ⟨16, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨16, by omega⟩ ⟨20, by omega⟩ + uNum ⟨16, by omega⟩ ⟨20, by omega⟩ J) = true := by
  have h1 : uNum ⟨16, by omega⟩ ⟨20, by omega⟩ = vecAt 16 20 uVec218 := rfl
  rw [h1]; exact hPPT_even_16_20_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_16_20_raw : checkPolyL3LinB 33 ⟨16, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨16, by omega⟩ ⟨20, by omega⟩ - vecAt 16 20 uVec218 J) = true := by decide
lemma hPPT_odd_16_20 : checkPolyL3LinB 33 ⟨16, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨16, by omega⟩ ⟨20, by omega⟩ - uNum ⟨16, by omega⟩ ⟨20, by omega⟩ J) = true := by
  have h1 : uNum ⟨16, by omega⟩ ⟨20, by omega⟩ = vecAt 16 20 uVec218 := rfl
  rw [h1]; exact hPPT_odd_16_20_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_17_27_raw : checkPolyL3LinB 33 ⟨17, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨17, by omega⟩ ⟨27, by omega⟩ + vecAt 17 27 uVec230 J) = true := by decide
lemma hPPT_even_17_27 : checkPolyL3LinB 33 ⟨17, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨17, by omega⟩ ⟨27, by omega⟩ + uNum ⟨17, by omega⟩ ⟨27, by omega⟩ J) = true := by
  have h1 : uNum ⟨17, by omega⟩ ⟨27, by omega⟩ = vecAt 17 27 uVec230 := rfl
  rw [h1]; exact hPPT_even_17_27_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_17_27_raw : checkPolyL3LinB 33 ⟨17, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨17, by omega⟩ ⟨27, by omega⟩ - vecAt 17 27 uVec230 J) = true := by decide
lemma hPPT_odd_17_27 : checkPolyL3LinB 33 ⟨17, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨17, by omega⟩ ⟨27, by omega⟩ - uNum ⟨17, by omega⟩ ⟨27, by omega⟩ J) = true := by
  have h1 : uNum ⟨17, by omega⟩ ⟨27, by omega⟩ = vecAt 17 27 uVec230 := rfl
  rw [h1]; exact hPPT_odd_17_27_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_19_19_raw : checkPolyL3LinB 33 ⟨19, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨19, by omega⟩ ⟨19, by omega⟩ + vecAt 19 19 uVec242 J) = true := by decide
lemma hPPT_even_19_19 : checkPolyL3LinB 33 ⟨19, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨19, by omega⟩ ⟨19, by omega⟩ + uNum ⟨19, by omega⟩ ⟨19, by omega⟩ J) = true := by
  have h1 : uNum ⟨19, by omega⟩ ⟨19, by omega⟩ = vecAt 19 19 uVec242 := rfl
  rw [h1]; exact hPPT_even_19_19_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_19_19_raw : checkPolyL3LinB 33 ⟨19, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨19, by omega⟩ ⟨19, by omega⟩ - vecAt 19 19 uVec242 J) = true := by decide
lemma hPPT_odd_19_19 : checkPolyL3LinB 33 ⟨19, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨19, by omega⟩ ⟨19, by omega⟩ - uNum ⟨19, by omega⟩ ⟨19, by omega⟩ J) = true := by
  have h1 : uNum ⟨19, by omega⟩ ⟨19, by omega⟩ = vecAt 19 19 uVec242 := rfl
  rw [h1]; exact hPPT_odd_19_19_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_20_28_raw : checkPolyL3LinB 33 ⟨20, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨20, by omega⟩ ⟨28, by omega⟩ + vecAt 20 28 uVec254 J) = true := by decide
lemma hPPT_even_20_28 : checkPolyL3LinB 33 ⟨20, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨20, by omega⟩ ⟨28, by omega⟩ + uNum ⟨20, by omega⟩ ⟨28, by omega⟩ J) = true := by
  have h1 : uNum ⟨20, by omega⟩ ⟨28, by omega⟩ = vecAt 20 28 uVec254 := rfl
  rw [h1]; exact hPPT_even_20_28_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_20_28_raw : checkPolyL3LinB 33 ⟨20, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨20, by omega⟩ ⟨28, by omega⟩ - vecAt 20 28 uVec254 J) = true := by decide
lemma hPPT_odd_20_28 : checkPolyL3LinB 33 ⟨20, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨20, by omega⟩ ⟨28, by omega⟩ - uNum ⟨20, by omega⟩ ⟨28, by omega⟩ J) = true := by
  have h1 : uNum ⟨20, by omega⟩ ⟨28, by omega⟩ = vecAt 20 28 uVec254 := rfl
  rw [h1]; exact hPPT_odd_20_28_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_22_26_raw : checkPolyL3LinB 33 ⟨22, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨22, by omega⟩ ⟨26, by omega⟩ + vecAt 22 26 uVec266 J) = true := by decide
lemma hPPT_even_22_26 : checkPolyL3LinB 33 ⟨22, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨22, by omega⟩ ⟨26, by omega⟩ + uNum ⟨22, by omega⟩ ⟨26, by omega⟩ J) = true := by
  have h1 : uNum ⟨22, by omega⟩ ⟨26, by omega⟩ = vecAt 22 26 uVec266 := rfl
  rw [h1]; exact hPPT_even_22_26_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_22_26_raw : checkPolyL3LinB 33 ⟨22, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨22, by omega⟩ ⟨26, by omega⟩ - vecAt 22 26 uVec266 J) = true := by decide
lemma hPPT_odd_22_26 : checkPolyL3LinB 33 ⟨22, by omega⟩ ⟨26, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨22, by omega⟩ ⟨26, by omega⟩ - uNum ⟨22, by omega⟩ ⟨26, by omega⟩ J) = true := by
  have h1 : uNum ⟨22, by omega⟩ ⟨26, by omega⟩ = vecAt 22 26 uVec266 := rfl
  rw [h1]; exact hPPT_odd_22_26_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_24_28_raw : checkPolyL3LinB 33 ⟨24, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨24, by omega⟩ ⟨28, by omega⟩ + vecAt 24 28 uVec278 J) = true := by decide
lemma hPPT_even_24_28 : checkPolyL3LinB 33 ⟨24, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨24, by omega⟩ ⟨28, by omega⟩ + uNum ⟨24, by omega⟩ ⟨28, by omega⟩ J) = true := by
  have h1 : uNum ⟨24, by omega⟩ ⟨28, by omega⟩ = vecAt 24 28 uVec278 := rfl
  rw [h1]; exact hPPT_even_24_28_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_24_28_raw : checkPolyL3LinB 33 ⟨24, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨24, by omega⟩ ⟨28, by omega⟩ - vecAt 24 28 uVec278 J) = true := by decide
lemma hPPT_odd_24_28 : checkPolyL3LinB 33 ⟨24, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨24, by omega⟩ ⟨28, by omega⟩ - uNum ⟨24, by omega⟩ ⟨28, by omega⟩ J) = true := by
  have h1 : uNum ⟨24, by omega⟩ ⟨28, by omega⟩ = vecAt 24 28 uVec278 := rfl
  rw [h1]; exact hPPT_odd_24_28_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_27_27_raw : checkPolyL3LinB 33 ⟨27, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨27, by omega⟩ ⟨27, by omega⟩ + vecAt 27 27 uVec290 J) = true := by decide
lemma hPPT_even_27_27 : checkPolyL3LinB 33 ⟨27, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨27, by omega⟩ ⟨27, by omega⟩ + uNum ⟨27, by omega⟩ ⟨27, by omega⟩ J) = true := by
  have h1 : uNum ⟨27, by omega⟩ ⟨27, by omega⟩ = vecAt 27 27 uVec290 := rfl
  rw [h1]; exact hPPT_even_27_27_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_27_27_raw : checkPolyL3LinB 33 ⟨27, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨27, by omega⟩ ⟨27, by omega⟩ - vecAt 27 27 uVec290 J) = true := by decide
lemma hPPT_odd_27_27 : checkPolyL3LinB 33 ⟨27, by omega⟩ ⟨27, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨27, by omega⟩ ⟨27, by omega⟩ - uNum ⟨27, by omega⟩ ⟨27, by omega⟩ J) = true := by
  have h1 : uNum ⟨27, by omega⟩ ⟨27, by omega⟩ = vecAt 27 27 uVec290 := rfl
  rw [h1]; exact hPPT_odd_27_27_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_31_31_raw : checkPolyL3LinB 33 ⟨31, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨31, by omega⟩ ⟨31, by omega⟩ + vecAt 31 31 uVec302 J) = true := by decide
lemma hPPT_even_31_31 : checkPolyL3LinB 33 ⟨31, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨31, by omega⟩ ⟨31, by omega⟩ + uNum ⟨31, by omega⟩ ⟨31, by omega⟩ J) = true := by
  have h1 : uNum ⟨31, by omega⟩ ⟨31, by omega⟩ = vecAt 31 31 uVec302 := rfl
  rw [h1]; exact hPPT_even_31_31_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_31_31_raw : checkPolyL3LinB 33 ⟨31, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨31, by omega⟩ ⟨31, by omega⟩ - vecAt 31 31 uVec302 J) = true := by decide
lemma hPPT_odd_31_31 : checkPolyL3LinB 33 ⟨31, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨31, by omega⟩ ⟨31, by omega⟩ - uNum ⟨31, by omega⟩ ⟨31, by omega⟩ J) = true := by
  have h1 : uNum ⟨31, by omega⟩ ⟨31, by omega⟩ = vecAt 31 31 uVec302 := rfl
  rw [h1]; exact hPPT_odd_31_31_raw

end PIQEC.Lower.N33
