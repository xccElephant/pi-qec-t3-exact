import PIQEC.Lower.N33Blocks.DataWUQ

namespace PIQEC.Lower.N33
open PIQEC.Lower PIQEC.Lower.ThreeCopy

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_0_6_raw : checkPolyL3LinB 33 ⟨0, by omega⟩ ⟨6, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨6, by omega⟩ + vecAt 0 6 uVec3 J) = true := by decide
lemma hPPT_even_0_6 : checkPolyL3LinB 33 ⟨0, by omega⟩ ⟨6, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨6, by omega⟩ + uNum ⟨0, by omega⟩ ⟨6, by omega⟩ J) = true := by
  have h1 : uNum ⟨0, by omega⟩ ⟨6, by omega⟩ = vecAt 0 6 uVec3 := rfl
  rw [h1]; exact hPPT_even_0_6_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_0_6_raw : checkPolyL3LinB 33 ⟨0, by omega⟩ ⟨6, by omega⟩ fL3Z gL3Z [] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨6, by omega⟩ - vecAt 0 6 uVec3 J) = true := by decide
lemma hPPT_odd_0_6 : checkPolyL3LinB 33 ⟨0, by omega⟩ ⟨6, by omega⟩ fL3Z gL3Z [] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨6, by omega⟩ - uNum ⟨0, by omega⟩ ⟨6, by omega⟩ J) = true := by
  have h1 : uNum ⟨0, by omega⟩ ⟨6, by omega⟩ = vecAt 0 6 uVec3 := rfl
  rw [h1]; exact hPPT_odd_0_6_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_0_30_raw : checkPolyL3LinB 33 ⟨0, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨30, by omega⟩] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨30, by omega⟩ + vecAt 0 30 uVec15 J) = true := by decide
lemma hPPT_even_0_30 : checkPolyL3LinB 33 ⟨0, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨30, by omega⟩] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨30, by omega⟩ + uNum ⟨0, by omega⟩ ⟨30, by omega⟩ J) = true := by
  have h1 : uNum ⟨0, by omega⟩ ⟨30, by omega⟩ = vecAt 0 30 uVec15 := rfl
  rw [h1]; exact hPPT_even_0_30_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_0_30_raw : checkPolyL3LinB 33 ⟨0, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨30, by omega⟩ - vecAt 0 30 uVec15 J) = true := by decide
lemma hPPT_odd_0_30 : checkPolyL3LinB 33 ⟨0, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨30, by omega⟩ - uNum ⟨0, by omega⟩ ⟨30, by omega⟩ J) = true := by
  have h1 : uNum ⟨0, by omega⟩ ⟨30, by omega⟩ = vecAt 0 30 uVec15 := rfl
  rw [h1]; exact hPPT_odd_0_30_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_1_21_raw : checkPolyL3LinB 33 ⟨1, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨20, by omega⟩, ⟨22, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨21, by omega⟩ + vecAt 1 21 uVec27 J) = true := by decide
lemma hPPT_even_1_21 : checkPolyL3LinB 33 ⟨1, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨20, by omega⟩, ⟨22, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨21, by omega⟩ + uNum ⟨1, by omega⟩ ⟨21, by omega⟩ J) = true := by
  have h1 : uNum ⟨1, by omega⟩ ⟨21, by omega⟩ = vecAt 1 21 uVec27 := rfl
  rw [h1]; exact hPPT_even_1_21_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_1_21_raw : checkPolyL3LinB 33 ⟨1, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨21, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨21, by omega⟩ - vecAt 1 21 uVec27 J) = true := by decide
lemma hPPT_odd_1_21 : checkPolyL3LinB 33 ⟨1, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨21, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨21, by omega⟩ - uNum ⟨1, by omega⟩ ⟨21, by omega⟩ J) = true := by
  have h1 : uNum ⟨1, by omega⟩ ⟨21, by omega⟩ = vecAt 1 21 uVec27 := rfl
  rw [h1]; exact hPPT_odd_1_21_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_2_12_raw : checkPolyL3LinB 33 ⟨2, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨12, by omega⟩ + vecAt 2 12 uVec39 J) = true := by decide
lemma hPPT_even_2_12 : checkPolyL3LinB 33 ⟨2, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨12, by omega⟩ + uNum ⟨2, by omega⟩ ⟨12, by omega⟩ J) = true := by
  have h1 : uNum ⟨2, by omega⟩ ⟨12, by omega⟩ = vecAt 2 12 uVec39 := rfl
  rw [h1]; exact hPPT_even_2_12_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_2_12_raw : checkPolyL3LinB 33 ⟨2, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩, ⟨13, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨12, by omega⟩ - vecAt 2 12 uVec39 J) = true := by decide
lemma hPPT_odd_2_12 : checkPolyL3LinB 33 ⟨2, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩, ⟨13, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨12, by omega⟩ - uNum ⟨2, by omega⟩ ⟨12, by omega⟩ J) = true := by
  have h1 : uNum ⟨2, by omega⟩ ⟨12, by omega⟩ = vecAt 2 12 uVec39 := rfl
  rw [h1]; exact hPPT_odd_2_12_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_3_5_raw : checkPolyL3LinB 33 ⟨3, by omega⟩ ⟨5, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨5, by omega⟩ + vecAt 3 5 uVec51 J) = true := by decide
lemma hPPT_even_3_5 : checkPolyL3LinB 33 ⟨3, by omega⟩ ⟨5, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨5, by omega⟩ + uNum ⟨3, by omega⟩ ⟨5, by omega⟩ J) = true := by
  have h1 : uNum ⟨3, by omega⟩ ⟨5, by omega⟩ = vecAt 3 5 uVec51 := rfl
  rw [h1]; exact hPPT_even_3_5_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_3_5_raw : checkPolyL3LinB 33 ⟨3, by omega⟩ ⟨5, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨5, by omega⟩ - vecAt 3 5 uVec51 J) = true := by decide
lemma hPPT_odd_3_5 : checkPolyL3LinB 33 ⟨3, by omega⟩ ⟨5, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨5, by omega⟩ - uNum ⟨3, by omega⟩ ⟨5, by omega⟩ J) = true := by
  have h1 : uNum ⟨3, by omega⟩ ⟨5, by omega⟩ = vecAt 3 5 uVec51 := rfl
  rw [h1]; exact hPPT_odd_3_5_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_3_29_raw : checkPolyL3LinB 33 ⟨3, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨29, by omega⟩ + vecAt 3 29 uVec63 J) = true := by decide
lemma hPPT_even_3_29 : checkPolyL3LinB 33 ⟨3, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨29, by omega⟩ + uNum ⟨3, by omega⟩ ⟨29, by omega⟩ J) = true := by
  have h1 : uNum ⟨3, by omega⟩ ⟨29, by omega⟩ = vecAt 3 29 uVec63 := rfl
  rw [h1]; exact hPPT_even_3_29_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_3_29_raw : checkPolyL3LinB 33 ⟨3, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨29, by omega⟩ - vecAt 3 29 uVec63 J) = true := by decide
lemma hPPT_odd_3_29 : checkPolyL3LinB 33 ⟨3, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨29, by omega⟩ - uNum ⟨3, by omega⟩ ⟨29, by omega⟩ J) = true := by
  have h1 : uNum ⟨3, by omega⟩ ⟨29, by omega⟩ = vecAt 3 29 uVec63 := rfl
  rw [h1]; exact hPPT_odd_3_29_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_4_22_raw : checkPolyL3LinB 33 ⟨4, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨22, by omega⟩ + vecAt 4 22 uVec75 J) = true := by decide
lemma hPPT_even_4_22 : checkPolyL3LinB 33 ⟨4, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨22, by omega⟩ + uNum ⟨4, by omega⟩ ⟨22, by omega⟩ J) = true := by
  have h1 : uNum ⟨4, by omega⟩ ⟨22, by omega⟩ = vecAt 4 22 uVec75 := rfl
  rw [h1]; exact hPPT_even_4_22_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_4_22_raw : checkPolyL3LinB 33 ⟨4, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨22, by omega⟩ - vecAt 4 22 uVec75 J) = true := by decide
lemma hPPT_odd_4_22 : checkPolyL3LinB 33 ⟨4, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨22, by omega⟩ - uNum ⟨4, by omega⟩ ⟨22, by omega⟩ J) = true := by
  have h1 : uNum ⟨4, by omega⟩ ⟨22, by omega⟩ = vecAt 4 22 uVec75 := rfl
  rw [h1]; exact hPPT_odd_4_22_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_5_17_raw : checkPolyL3LinB 33 ⟨5, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨17, by omega⟩ + vecAt 5 17 uVec87 J) = true := by decide
lemma hPPT_even_5_17 : checkPolyL3LinB 33 ⟨5, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨17, by omega⟩ + uNum ⟨5, by omega⟩ ⟨17, by omega⟩ J) = true := by
  have h1 : uNum ⟨5, by omega⟩ ⟨17, by omega⟩ = vecAt 5 17 uVec87 := rfl
  rw [h1]; exact hPPT_even_5_17_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_5_17_raw : checkPolyL3LinB 33 ⟨5, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨17, by omega⟩ - vecAt 5 17 uVec87 J) = true := by decide
lemma hPPT_odd_5_17 : checkPolyL3LinB 33 ⟨5, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨17, by omega⟩ - uNum ⟨5, by omega⟩ ⟨17, by omega⟩ J) = true := by
  have h1 : uNum ⟨5, by omega⟩ ⟨17, by omega⟩ = vecAt 5 17 uVec87 := rfl
  rw [h1]; exact hPPT_odd_5_17_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_6_12_raw : checkPolyL3LinB 33 ⟨6, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨12, by omega⟩ + vecAt 6 12 uVec99 J) = true := by decide
lemma hPPT_even_6_12 : checkPolyL3LinB 33 ⟨6, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨12, by omega⟩ + uNum ⟨6, by omega⟩ ⟨12, by omega⟩ J) = true := by
  have h1 : uNum ⟨6, by omega⟩ ⟨12, by omega⟩ = vecAt 6 12 uVec99 := rfl
  rw [h1]; exact hPPT_even_6_12_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_6_12_raw : checkPolyL3LinB 33 ⟨6, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨12, by omega⟩ - vecAt 6 12 uVec99 J) = true := by decide
lemma hPPT_odd_6_12 : checkPolyL3LinB 33 ⟨6, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨12, by omega⟩ - uNum ⟨6, by omega⟩ ⟨12, by omega⟩ J) = true := by
  have h1 : uNum ⟨6, by omega⟩ ⟨12, by omega⟩ = vecAt 6 12 uVec99 := rfl
  rw [h1]; exact hPPT_odd_6_12_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_7_9_raw : checkPolyL3LinB 33 ⟨7, by omega⟩ ⟨9, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨9, by omega⟩ + vecAt 7 9 uVec111 J) = true := by decide
lemma hPPT_even_7_9 : checkPolyL3LinB 33 ⟨7, by omega⟩ ⟨9, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨9, by omega⟩ + uNum ⟨7, by omega⟩ ⟨9, by omega⟩ J) = true := by
  have h1 : uNum ⟨7, by omega⟩ ⟨9, by omega⟩ = vecAt 7 9 uVec111 := rfl
  rw [h1]; exact hPPT_even_7_9_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_7_9_raw : checkPolyL3LinB 33 ⟨7, by omega⟩ ⟨9, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨9, by omega⟩ - vecAt 7 9 uVec111 J) = true := by decide
lemma hPPT_odd_7_9 : checkPolyL3LinB 33 ⟨7, by omega⟩ ⟨9, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨9, by omega⟩ - uNum ⟨7, by omega⟩ ⟨9, by omega⟩ J) = true := by
  have h1 : uNum ⟨7, by omega⟩ ⟨9, by omega⟩ = vecAt 7 9 uVec111 := rfl
  rw [h1]; exact hPPT_odd_7_9_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_7_33_raw : checkPolyL3LinB 33 ⟨7, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨33, by omega⟩ + vecAt 7 33 uVec123 J) = true := by decide
lemma hPPT_even_7_33 : checkPolyL3LinB 33 ⟨7, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨33, by omega⟩ + uNum ⟨7, by omega⟩ ⟨33, by omega⟩ J) = true := by
  have h1 : uNum ⟨7, by omega⟩ ⟨33, by omega⟩ = vecAt 7 33 uVec123 := rfl
  rw [h1]; exact hPPT_even_7_33_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_7_33_raw : checkPolyL3LinB 33 ⟨7, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨33, by omega⟩ - vecAt 7 33 uVec123 J) = true := by decide
lemma hPPT_odd_7_33 : checkPolyL3LinB 33 ⟨7, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨33, by omega⟩ - uNum ⟨7, by omega⟩ ⟨33, by omega⟩ J) = true := by
  have h1 : uNum ⟨7, by omega⟩ ⟨33, by omega⟩ = vecAt 7 33 uVec123 := rfl
  rw [h1]; exact hPPT_odd_7_33_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_8_30_raw : checkPolyL3LinB 33 ⟨8, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨30, by omega⟩ + vecAt 8 30 uVec135 J) = true := by decide
lemma hPPT_even_8_30 : checkPolyL3LinB 33 ⟨8, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨30, by omega⟩ + uNum ⟨8, by omega⟩ ⟨30, by omega⟩ J) = true := by
  have h1 : uNum ⟨8, by omega⟩ ⟨30, by omega⟩ = vecAt 8 30 uVec135 := rfl
  rw [h1]; exact hPPT_even_8_30_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_8_30_raw : checkPolyL3LinB 33 ⟨8, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨30, by omega⟩ - vecAt 8 30 uVec135 J) = true := by decide
lemma hPPT_odd_8_30 : checkPolyL3LinB 33 ⟨8, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨30, by omega⟩ - uNum ⟨8, by omega⟩ ⟨30, by omega⟩ J) = true := by
  have h1 : uNum ⟨8, by omega⟩ ⟨30, by omega⟩ = vecAt 8 30 uVec135 := rfl
  rw [h1]; exact hPPT_odd_8_30_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_9_29_raw : checkPolyL3LinB 33 ⟨9, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨29, by omega⟩ + vecAt 9 29 uVec147 J) = true := by decide
lemma hPPT_even_9_29 : checkPolyL3LinB 33 ⟨9, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨29, by omega⟩ + uNum ⟨9, by omega⟩ ⟨29, by omega⟩ J) = true := by
  have h1 : uNum ⟨9, by omega⟩ ⟨29, by omega⟩ = vecAt 9 29 uVec147 := rfl
  rw [h1]; exact hPPT_even_9_29_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_9_29_raw : checkPolyL3LinB 33 ⟨9, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨29, by omega⟩ - vecAt 9 29 uVec147 J) = true := by decide
lemma hPPT_odd_9_29 : checkPolyL3LinB 33 ⟨9, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨29, by omega⟩ - uNum ⟨9, by omega⟩ ⟨29, by omega⟩ J) = true := by
  have h1 : uNum ⟨9, by omega⟩ ⟨29, by omega⟩ = vecAt 9 29 uVec147 := rfl
  rw [h1]; exact hPPT_odd_9_29_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_10_28_raw : checkPolyL3LinB 33 ⟨10, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨28, by omega⟩ + vecAt 10 28 uVec159 J) = true := by decide
lemma hPPT_even_10_28 : checkPolyL3LinB 33 ⟨10, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨28, by omega⟩ + uNum ⟨10, by omega⟩ ⟨28, by omega⟩ J) = true := by
  have h1 : uNum ⟨10, by omega⟩ ⟨28, by omega⟩ = vecAt 10 28 uVec159 := rfl
  rw [h1]; exact hPPT_even_10_28_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_10_28_raw : checkPolyL3LinB 33 ⟨10, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨28, by omega⟩ - vecAt 10 28 uVec159 J) = true := by decide
lemma hPPT_odd_10_28 : checkPolyL3LinB 33 ⟨10, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨28, by omega⟩ - uNum ⟨10, by omega⟩ ⟨28, by omega⟩ J) = true := by
  have h1 : uNum ⟨10, by omega⟩ ⟨28, by omega⟩ = vecAt 10 28 uVec159 := rfl
  rw [h1]; exact hPPT_odd_10_28_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_11_29_raw : checkPolyL3LinB 33 ⟨11, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨29, by omega⟩ + vecAt 11 29 uVec171 J) = true := by decide
lemma hPPT_even_11_29 : checkPolyL3LinB 33 ⟨11, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨29, by omega⟩ + uNum ⟨11, by omega⟩ ⟨29, by omega⟩ J) = true := by
  have h1 : uNum ⟨11, by omega⟩ ⟨29, by omega⟩ = vecAt 11 29 uVec171 := rfl
  rw [h1]; exact hPPT_even_11_29_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_11_29_raw : checkPolyL3LinB 33 ⟨11, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨29, by omega⟩ - vecAt 11 29 uVec171 J) = true := by decide
lemma hPPT_odd_11_29 : checkPolyL3LinB 33 ⟨11, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨29, by omega⟩ - uNum ⟨11, by omega⟩ ⟨29, by omega⟩ J) = true := by
  have h1 : uNum ⟨11, by omega⟩ ⟨29, by omega⟩ = vecAt 11 29 uVec171 := rfl
  rw [h1]; exact hPPT_odd_11_29_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_12_30_raw : checkPolyL3LinB 33 ⟨12, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨30, by omega⟩ + vecAt 12 30 uVec183 J) = true := by decide
lemma hPPT_even_12_30 : checkPolyL3LinB 33 ⟨12, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨30, by omega⟩ + uNum ⟨12, by omega⟩ ⟨30, by omega⟩ J) = true := by
  have h1 : uNum ⟨12, by omega⟩ ⟨30, by omega⟩ = vecAt 12 30 uVec183 := rfl
  rw [h1]; exact hPPT_even_12_30_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_12_30_raw : checkPolyL3LinB 33 ⟨12, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨30, by omega⟩ - vecAt 12 30 uVec183 J) = true := by decide
lemma hPPT_odd_12_30 : checkPolyL3LinB 33 ⟨12, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨30, by omega⟩ - uNum ⟨12, by omega⟩ ⟨30, by omega⟩ J) = true := by
  have h1 : uNum ⟨12, by omega⟩ ⟨30, by omega⟩ = vecAt 12 30 uVec183 := rfl
  rw [h1]; exact hPPT_odd_12_30_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_13_33_raw : checkPolyL3LinB 33 ⟨13, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨13, by omega⟩ ⟨33, by omega⟩ + vecAt 13 33 uVec195 J) = true := by decide
lemma hPPT_even_13_33 : checkPolyL3LinB 33 ⟨13, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨13, by omega⟩ ⟨33, by omega⟩ + uNum ⟨13, by omega⟩ ⟨33, by omega⟩ J) = true := by
  have h1 : uNum ⟨13, by omega⟩ ⟨33, by omega⟩ = vecAt 13 33 uVec195 := rfl
  rw [h1]; exact hPPT_even_13_33_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_13_33_raw : checkPolyL3LinB 33 ⟨13, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨13, by omega⟩ ⟨33, by omega⟩ - vecAt 13 33 uVec195 J) = true := by decide
lemma hPPT_odd_13_33 : checkPolyL3LinB 33 ⟨13, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨13, by omega⟩ ⟨33, by omega⟩ - uNum ⟨13, by omega⟩ ⟨33, by omega⟩ J) = true := by
  have h1 : uNum ⟨13, by omega⟩ ⟨33, by omega⟩ = vecAt 13 33 uVec195 := rfl
  rw [h1]; exact hPPT_odd_13_33_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_15_17_raw : checkPolyL3LinB 33 ⟨15, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨15, by omega⟩ ⟨17, by omega⟩ + vecAt 15 17 uVec207 J) = true := by decide
lemma hPPT_even_15_17 : checkPolyL3LinB 33 ⟨15, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨15, by omega⟩ ⟨17, by omega⟩ + uNum ⟨15, by omega⟩ ⟨17, by omega⟩ J) = true := by
  have h1 : uNum ⟨15, by omega⟩ ⟨17, by omega⟩ = vecAt 15 17 uVec207 := rfl
  rw [h1]; exact hPPT_even_15_17_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_15_17_raw : checkPolyL3LinB 33 ⟨15, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩] (fun J => kQU * qNum J ⟨15, by omega⟩ ⟨17, by omega⟩ - vecAt 15 17 uVec207 J) = true := by decide
lemma hPPT_odd_15_17 : checkPolyL3LinB 33 ⟨15, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩] (fun J => kQU * qNum J ⟨15, by omega⟩ ⟨17, by omega⟩ - uNum ⟨15, by omega⟩ ⟨17, by omega⟩ J) = true := by
  have h1 : uNum ⟨15, by omega⟩ ⟨17, by omega⟩ = vecAt 15 17 uVec207 := rfl
  rw [h1]; exact hPPT_odd_15_17_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_16_22_raw : checkPolyL3LinB 33 ⟨16, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨16, by omega⟩ ⟨22, by omega⟩ + vecAt 16 22 uVec219 J) = true := by decide
lemma hPPT_even_16_22 : checkPolyL3LinB 33 ⟨16, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨16, by omega⟩ ⟨22, by omega⟩ + uNum ⟨16, by omega⟩ ⟨22, by omega⟩ J) = true := by
  have h1 : uNum ⟨16, by omega⟩ ⟨22, by omega⟩ = vecAt 16 22 uVec219 := rfl
  rw [h1]; exact hPPT_even_16_22_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_16_22_raw : checkPolyL3LinB 33 ⟨16, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨16, by omega⟩ ⟨22, by omega⟩ - vecAt 16 22 uVec219 J) = true := by decide
lemma hPPT_odd_16_22 : checkPolyL3LinB 33 ⟨16, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨16, by omega⟩ ⟨22, by omega⟩ - uNum ⟨16, by omega⟩ ⟨22, by omega⟩ J) = true := by
  have h1 : uNum ⟨16, by omega⟩ ⟨22, by omega⟩ = vecAt 16 22 uVec219 := rfl
  rw [h1]; exact hPPT_odd_16_22_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_17_29_raw : checkPolyL3LinB 33 ⟨17, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨17, by omega⟩ ⟨29, by omega⟩ + vecAt 17 29 uVec231 J) = true := by decide
lemma hPPT_even_17_29 : checkPolyL3LinB 33 ⟨17, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨17, by omega⟩ ⟨29, by omega⟩ + uNum ⟨17, by omega⟩ ⟨29, by omega⟩ J) = true := by
  have h1 : uNum ⟨17, by omega⟩ ⟨29, by omega⟩ = vecAt 17 29 uVec231 := rfl
  rw [h1]; exact hPPT_even_17_29_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_17_29_raw : checkPolyL3LinB 33 ⟨17, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨17, by omega⟩ ⟨29, by omega⟩ - vecAt 17 29 uVec231 J) = true := by decide
lemma hPPT_odd_17_29 : checkPolyL3LinB 33 ⟨17, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨17, by omega⟩ ⟨29, by omega⟩ - uNum ⟨17, by omega⟩ ⟨29, by omega⟩ J) = true := by
  have h1 : uNum ⟨17, by omega⟩ ⟨29, by omega⟩ = vecAt 17 29 uVec231 := rfl
  rw [h1]; exact hPPT_odd_17_29_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_19_21_raw : checkPolyL3LinB 33 ⟨19, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨19, by omega⟩ ⟨21, by omega⟩ + vecAt 19 21 uVec243 J) = true := by decide
lemma hPPT_even_19_21 : checkPolyL3LinB 33 ⟨19, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨19, by omega⟩ ⟨21, by omega⟩ + uNum ⟨19, by omega⟩ ⟨21, by omega⟩ J) = true := by
  have h1 : uNum ⟨19, by omega⟩ ⟨21, by omega⟩ = vecAt 19 21 uVec243 := rfl
  rw [h1]; exact hPPT_even_19_21_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_19_21_raw : checkPolyL3LinB 33 ⟨19, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨19, by omega⟩ ⟨21, by omega⟩ - vecAt 19 21 uVec243 J) = true := by decide
lemma hPPT_odd_19_21 : checkPolyL3LinB 33 ⟨19, by omega⟩ ⟨21, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨19, by omega⟩ ⟨21, by omega⟩ - uNum ⟨19, by omega⟩ ⟨21, by omega⟩ J) = true := by
  have h1 : uNum ⟨19, by omega⟩ ⟨21, by omega⟩ = vecAt 19 21 uVec243 := rfl
  rw [h1]; exact hPPT_odd_19_21_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_20_30_raw : checkPolyL3LinB 33 ⟨20, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨20, by omega⟩ ⟨30, by omega⟩ + vecAt 20 30 uVec255 J) = true := by decide
lemma hPPT_even_20_30 : checkPolyL3LinB 33 ⟨20, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨20, by omega⟩ ⟨30, by omega⟩ + uNum ⟨20, by omega⟩ ⟨30, by omega⟩ J) = true := by
  have h1 : uNum ⟨20, by omega⟩ ⟨30, by omega⟩ = vecAt 20 30 uVec255 := rfl
  rw [h1]; exact hPPT_even_20_30_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_20_30_raw : checkPolyL3LinB 33 ⟨20, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨20, by omega⟩ ⟨30, by omega⟩ - vecAt 20 30 uVec255 J) = true := by decide
lemma hPPT_odd_20_30 : checkPolyL3LinB 33 ⟨20, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨20, by omega⟩ ⟨30, by omega⟩ - uNum ⟨20, by omega⟩ ⟨30, by omega⟩ J) = true := by
  have h1 : uNum ⟨20, by omega⟩ ⟨30, by omega⟩ = vecAt 20 30 uVec255 := rfl
  rw [h1]; exact hPPT_odd_20_30_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_22_28_raw : checkPolyL3LinB 33 ⟨22, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨22, by omega⟩ ⟨28, by omega⟩ + vecAt 22 28 uVec267 J) = true := by decide
lemma hPPT_even_22_28 : checkPolyL3LinB 33 ⟨22, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨22, by omega⟩ ⟨28, by omega⟩ + uNum ⟨22, by omega⟩ ⟨28, by omega⟩ J) = true := by
  have h1 : uNum ⟨22, by omega⟩ ⟨28, by omega⟩ = vecAt 22 28 uVec267 := rfl
  rw [h1]; exact hPPT_even_22_28_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_22_28_raw : checkPolyL3LinB 33 ⟨22, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨22, by omega⟩ ⟨28, by omega⟩ - vecAt 22 28 uVec267 J) = true := by decide
lemma hPPT_odd_22_28 : checkPolyL3LinB 33 ⟨22, by omega⟩ ⟨28, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨22, by omega⟩ ⟨28, by omega⟩ - uNum ⟨22, by omega⟩ ⟨28, by omega⟩ J) = true := by
  have h1 : uNum ⟨22, by omega⟩ ⟨28, by omega⟩ = vecAt 22 28 uVec267 := rfl
  rw [h1]; exact hPPT_odd_22_28_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_24_30_raw : checkPolyL3LinB 33 ⟨24, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨24, by omega⟩ ⟨30, by omega⟩ + vecAt 24 30 uVec279 J) = true := by decide
lemma hPPT_even_24_30 : checkPolyL3LinB 33 ⟨24, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨24, by omega⟩ ⟨30, by omega⟩ + uNum ⟨24, by omega⟩ ⟨30, by omega⟩ J) = true := by
  have h1 : uNum ⟨24, by omega⟩ ⟨30, by omega⟩ = vecAt 24 30 uVec279 := rfl
  rw [h1]; exact hPPT_even_24_30_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_24_30_raw : checkPolyL3LinB 33 ⟨24, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨24, by omega⟩ ⟨30, by omega⟩ - vecAt 24 30 uVec279 J) = true := by decide
lemma hPPT_odd_24_30 : checkPolyL3LinB 33 ⟨24, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨24, by omega⟩ ⟨30, by omega⟩ - uNum ⟨24, by omega⟩ ⟨30, by omega⟩ J) = true := by
  have h1 : uNum ⟨24, by omega⟩ ⟨30, by omega⟩ = vecAt 24 30 uVec279 := rfl
  rw [h1]; exact hPPT_odd_24_30_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_27_29_raw : checkPolyL3LinB 33 ⟨27, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨27, by omega⟩ ⟨29, by omega⟩ + vecAt 27 29 uVec291 J) = true := by decide
lemma hPPT_even_27_29 : checkPolyL3LinB 33 ⟨27, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨27, by omega⟩ ⟨29, by omega⟩ + uNum ⟨27, by omega⟩ ⟨29, by omega⟩ J) = true := by
  have h1 : uNum ⟨27, by omega⟩ ⟨29, by omega⟩ = vecAt 27 29 uVec291 := rfl
  rw [h1]; exact hPPT_even_27_29_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_27_29_raw : checkPolyL3LinB 33 ⟨27, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨27, by omega⟩ ⟨29, by omega⟩ - vecAt 27 29 uVec291 J) = true := by decide
lemma hPPT_odd_27_29 : checkPolyL3LinB 33 ⟨27, by omega⟩ ⟨29, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨27, by omega⟩ ⟨29, by omega⟩ - uNum ⟨27, by omega⟩ ⟨29, by omega⟩ J) = true := by
  have h1 : uNum ⟨27, by omega⟩ ⟨29, by omega⟩ = vecAt 27 29 uVec291 := rfl
  rw [h1]; exact hPPT_odd_27_29_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_31_33_raw : checkPolyL3LinB 33 ⟨31, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨31, by omega⟩ ⟨33, by omega⟩ + vecAt 31 33 uVec303 J) = true := by decide
lemma hPPT_even_31_33 : checkPolyL3LinB 33 ⟨31, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨31, by omega⟩ ⟨33, by omega⟩ + uNum ⟨31, by omega⟩ ⟨33, by omega⟩ J) = true := by
  have h1 : uNum ⟨31, by omega⟩ ⟨33, by omega⟩ = vecAt 31 33 uVec303 := rfl
  rw [h1]; exact hPPT_even_31_33_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_31_33_raw : checkPolyL3LinB 33 ⟨31, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨31, by omega⟩ ⟨33, by omega⟩ - vecAt 31 33 uVec303 J) = true := by decide
lemma hPPT_odd_31_33 : checkPolyL3LinB 33 ⟨31, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨31, by omega⟩ ⟨33, by omega⟩ - uNum ⟨31, by omega⟩ ⟨33, by omega⟩ J) = true := by
  have h1 : uNum ⟨31, by omega⟩ ⟨33, by omega⟩ = vecAt 31 33 uVec303 := rfl
  rw [h1]; exact hPPT_odd_31_33_raw

end PIQEC.Lower.N33
