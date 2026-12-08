import PIQEC.Lower.N34Blocks.DataWUQ

namespace PIQEC.Lower.N34
open PIQEC.Lower PIQEC.Lower.ThreeCopy

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_0_6_raw : checkPolyL3LinB 34 ⟨0, by omega⟩ ⟨6, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨6, by omega⟩ + vecAt 0 6 uVec3 J) = true := by decide
lemma hPPT_even_0_6 : checkPolyL3LinB 34 ⟨0, by omega⟩ ⟨6, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨6, by omega⟩ + uNum ⟨0, by omega⟩ ⟨6, by omega⟩ J) = true := by
  have h1 : uNum ⟨0, by omega⟩ ⟨6, by omega⟩ = vecAt 0 6 uVec3 := rfl
  rw [h1]; exact hPPT_even_0_6_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_0_6_raw : checkPolyL3LinB 34 ⟨0, by omega⟩ ⟨6, by omega⟩ fL3Z gL3Z [] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨6, by omega⟩ - vecAt 0 6 uVec3 J) = true := by decide
lemma hPPT_odd_0_6 : checkPolyL3LinB 34 ⟨0, by omega⟩ ⟨6, by omega⟩ fL3Z gL3Z [] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨6, by omega⟩ - uNum ⟨0, by omega⟩ ⟨6, by omega⟩ J) = true := by
  have h1 : uNum ⟨0, by omega⟩ ⟨6, by omega⟩ = vecAt 0 6 uVec3 := rfl
  rw [h1]; exact hPPT_odd_0_6_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_0_30_raw : checkPolyL3LinB 34 ⟨0, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨30, by omega⟩] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨30, by omega⟩ + vecAt 0 30 uVec15 J) = true := by decide
lemma hPPT_even_0_30 : checkPolyL3LinB 34 ⟨0, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨30, by omega⟩] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨30, by omega⟩ + uNum ⟨0, by omega⟩ ⟨30, by omega⟩ J) = true := by
  have h1 : uNum ⟨0, by omega⟩ ⟨30, by omega⟩ = vecAt 0 30 uVec15 := rfl
  rw [h1]; exact hPPT_even_0_30_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_0_30_raw : checkPolyL3LinB 34 ⟨0, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨30, by omega⟩ - vecAt 0 30 uVec15 J) = true := by decide
lemma hPPT_odd_0_30 : checkPolyL3LinB 34 ⟨0, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨30, by omega⟩ - uNum ⟨0, by omega⟩ ⟨30, by omega⟩ J) = true := by
  have h1 : uNum ⟨0, by omega⟩ ⟨30, by omega⟩ = vecAt 0 30 uVec15 := rfl
  rw [h1]; exact hPPT_odd_0_30_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_1_19_raw : checkPolyL3LinB 34 ⟨1, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨18, by omega⟩, ⟨20, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨19, by omega⟩ + vecAt 1 19 uVec27 J) = true := by decide
lemma hPPT_even_1_19 : checkPolyL3LinB 34 ⟨1, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨18, by omega⟩, ⟨20, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨19, by omega⟩ + uNum ⟨1, by omega⟩ ⟨19, by omega⟩ J) = true := by
  have h1 : uNum ⟨1, by omega⟩ ⟨19, by omega⟩ = vecAt 1 19 uVec27 := rfl
  rw [h1]; exact hPPT_even_1_19_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_1_19_raw : checkPolyL3LinB 34 ⟨1, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨19, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨19, by omega⟩ - vecAt 1 19 uVec27 J) = true := by decide
lemma hPPT_odd_1_19 : checkPolyL3LinB 34 ⟨1, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨19, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨19, by omega⟩ - uNum ⟨1, by omega⟩ ⟨19, by omega⟩ J) = true := by
  have h1 : uNum ⟨1, by omega⟩ ⟨19, by omega⟩ = vecAt 1 19 uVec27 := rfl
  rw [h1]; exact hPPT_odd_1_19_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_2_10_raw : checkPolyL3LinB 34 ⟨2, by omega⟩ ⟨10, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨10, by omega⟩ + vecAt 2 10 uVec39 J) = true := by decide
lemma hPPT_even_2_10 : checkPolyL3LinB 34 ⟨2, by omega⟩ ⟨10, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨10, by omega⟩ + uNum ⟨2, by omega⟩ ⟨10, by omega⟩ J) = true := by
  have h1 : uNum ⟨2, by omega⟩ ⟨10, by omega⟩ = vecAt 2 10 uVec39 := rfl
  rw [h1]; exact hPPT_even_2_10_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_2_10_raw : checkPolyL3LinB 34 ⟨2, by omega⟩ ⟨10, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨10, by omega⟩ - vecAt 2 10 uVec39 J) = true := by decide
lemma hPPT_odd_2_10 : checkPolyL3LinB 34 ⟨2, by omega⟩ ⟨10, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨10, by omega⟩ - uNum ⟨2, by omega⟩ ⟨10, by omega⟩ J) = true := by
  have h1 : uNum ⟨2, by omega⟩ ⟨10, by omega⟩ = vecAt 2 10 uVec39 := rfl
  rw [h1]; exact hPPT_odd_2_10_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_2_34_raw : checkPolyL3LinB 34 ⟨2, by omega⟩ ⟨34, by omega⟩ fL3Z gL3Z [⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨34, by omega⟩ + vecAt 2 34 uVec51 J) = true := by decide
lemma hPPT_even_2_34 : checkPolyL3LinB 34 ⟨2, by omega⟩ ⟨34, by omega⟩ fL3Z gL3Z [⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨34, by omega⟩ + uNum ⟨2, by omega⟩ ⟨34, by omega⟩ J) = true := by
  have h1 : uNum ⟨2, by omega⟩ ⟨34, by omega⟩ = vecAt 2 34 uVec51 := rfl
  rw [h1]; exact hPPT_even_2_34_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_2_34_raw : checkPolyL3LinB 34 ⟨2, by omega⟩ ⟨34, by omega⟩ fL3Z gL3Z [⟨33, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨34, by omega⟩ - vecAt 2 34 uVec51 J) = true := by decide
lemma hPPT_odd_2_34 : checkPolyL3LinB 34 ⟨2, by omega⟩ ⟨34, by omega⟩ fL3Z gL3Z [⟨33, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨34, by omega⟩ - uNum ⟨2, by omega⟩ ⟨34, by omega⟩ J) = true := by
  have h1 : uNum ⟨2, by omega⟩ ⟨34, by omega⟩ = vecAt 2 34 uVec51 := rfl
  rw [h1]; exact hPPT_odd_2_34_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_3_25_raw : checkPolyL3LinB 34 ⟨3, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨25, by omega⟩ + vecAt 3 25 uVec63 J) = true := by decide
lemma hPPT_even_3_25 : checkPolyL3LinB 34 ⟨3, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨25, by omega⟩ + uNum ⟨3, by omega⟩ ⟨25, by omega⟩ J) = true := by
  have h1 : uNum ⟨3, by omega⟩ ⟨25, by omega⟩ = vecAt 3 25 uVec63 := rfl
  rw [h1]; exact hPPT_even_3_25_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_3_25_raw : checkPolyL3LinB 34 ⟨3, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨25, by omega⟩ - vecAt 3 25 uVec63 J) = true := by decide
lemma hPPT_odd_3_25 : checkPolyL3LinB 34 ⟨3, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨25, by omega⟩ - uNum ⟨3, by omega⟩ ⟨25, by omega⟩ J) = true := by
  have h1 : uNum ⟨3, by omega⟩ ⟨25, by omega⟩ = vecAt 3 25 uVec63 := rfl
  rw [h1]; exact hPPT_odd_3_25_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_4_18_raw : checkPolyL3LinB 34 ⟨4, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨18, by omega⟩ + vecAt 4 18 uVec75 J) = true := by decide
lemma hPPT_even_4_18 : checkPolyL3LinB 34 ⟨4, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨18, by omega⟩ + uNum ⟨4, by omega⟩ ⟨18, by omega⟩ J) = true := by
  have h1 : uNum ⟨4, by omega⟩ ⟨18, by omega⟩ = vecAt 4 18 uVec75 := rfl
  rw [h1]; exact hPPT_even_4_18_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_4_18_raw : checkPolyL3LinB 34 ⟨4, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨18, by omega⟩ - vecAt 4 18 uVec75 J) = true := by decide
lemma hPPT_odd_4_18 : checkPolyL3LinB 34 ⟨4, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨18, by omega⟩ - uNum ⟨4, by omega⟩ ⟨18, by omega⟩ J) = true := by
  have h1 : uNum ⟨4, by omega⟩ ⟨18, by omega⟩ = vecAt 4 18 uVec75 := rfl
  rw [h1]; exact hPPT_odd_4_18_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_5_11_raw : checkPolyL3LinB 34 ⟨5, by omega⟩ ⟨11, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨11, by omega⟩ + vecAt 5 11 uVec87 J) = true := by decide
lemma hPPT_even_5_11 : checkPolyL3LinB 34 ⟨5, by omega⟩ ⟨11, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨11, by omega⟩ + uNum ⟨5, by omega⟩ ⟨11, by omega⟩ J) = true := by
  have h1 : uNum ⟨5, by omega⟩ ⟨11, by omega⟩ = vecAt 5 11 uVec87 := rfl
  rw [h1]; exact hPPT_even_5_11_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_5_11_raw : checkPolyL3LinB 34 ⟨5, by omega⟩ ⟨11, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨11, by omega⟩ - vecAt 5 11 uVec87 J) = true := by decide
lemma hPPT_odd_5_11 : checkPolyL3LinB 34 ⟨5, by omega⟩ ⟨11, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨11, by omega⟩ - uNum ⟨5, by omega⟩ ⟨11, by omega⟩ J) = true := by
  have h1 : uNum ⟨5, by omega⟩ ⟨11, by omega⟩ = vecAt 5 11 uVec87 := rfl
  rw [h1]; exact hPPT_odd_5_11_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_6_6_raw : checkPolyL3LinB 34 ⟨6, by omega⟩ ⟨6, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨6, by omega⟩ + vecAt 6 6 uVec99 J) = true := by decide
lemma hPPT_even_6_6 : checkPolyL3LinB 34 ⟨6, by omega⟩ ⟨6, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨6, by omega⟩ + uNum ⟨6, by omega⟩ ⟨6, by omega⟩ J) = true := by
  have h1 : uNum ⟨6, by omega⟩ ⟨6, by omega⟩ = vecAt 6 6 uVec99 := rfl
  rw [h1]; exact hPPT_even_6_6_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_6_6_raw : checkPolyL3LinB 34 ⟨6, by omega⟩ ⟨6, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨6, by omega⟩ - vecAt 6 6 uVec99 J) = true := by decide
lemma hPPT_odd_6_6 : checkPolyL3LinB 34 ⟨6, by omega⟩ ⟨6, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨6, by omega⟩ - uNum ⟨6, by omega⟩ ⟨6, by omega⟩ J) = true := by
  have h1 : uNum ⟨6, by omega⟩ ⟨6, by omega⟩ = vecAt 6 6 uVec99 := rfl
  rw [h1]; exact hPPT_odd_6_6_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_6_30_raw : checkPolyL3LinB 34 ⟨6, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨30, by omega⟩ + vecAt 6 30 uVec111 J) = true := by decide
lemma hPPT_even_6_30 : checkPolyL3LinB 34 ⟨6, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨30, by omega⟩ + uNum ⟨6, by omega⟩ ⟨30, by omega⟩ J) = true := by
  have h1 : uNum ⟨6, by omega⟩ ⟨30, by omega⟩ = vecAt 6 30 uVec111 := rfl
  rw [h1]; exact hPPT_even_6_30_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_6_30_raw : checkPolyL3LinB 34 ⟨6, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨30, by omega⟩ - vecAt 6 30 uVec111 J) = true := by decide
lemma hPPT_odd_6_30 : checkPolyL3LinB 34 ⟨6, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨30, by omega⟩ - uNum ⟨6, by omega⟩ ⟨30, by omega⟩ J) = true := by
  have h1 : uNum ⟨6, by omega⟩ ⟨30, by omega⟩ = vecAt 6 30 uVec111 := rfl
  rw [h1]; exact hPPT_odd_6_30_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_7_25_raw : checkPolyL3LinB 34 ⟨7, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨25, by omega⟩ + vecAt 7 25 uVec123 J) = true := by decide
lemma hPPT_even_7_25 : checkPolyL3LinB 34 ⟨7, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨25, by omega⟩ + uNum ⟨7, by omega⟩ ⟨25, by omega⟩ J) = true := by
  have h1 : uNum ⟨7, by omega⟩ ⟨25, by omega⟩ = vecAt 7 25 uVec123 := rfl
  rw [h1]; exact hPPT_even_7_25_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_7_25_raw : checkPolyL3LinB 34 ⟨7, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨25, by omega⟩ - vecAt 7 25 uVec123 J) = true := by decide
lemma hPPT_odd_7_25 : checkPolyL3LinB 34 ⟨7, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨25, by omega⟩ - uNum ⟨7, by omega⟩ ⟨25, by omega⟩ J) = true := by
  have h1 : uNum ⟨7, by omega⟩ ⟨25, by omega⟩ = vecAt 7 25 uVec123 := rfl
  rw [h1]; exact hPPT_odd_7_25_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_8_22_raw : checkPolyL3LinB 34 ⟨8, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨22, by omega⟩ + vecAt 8 22 uVec135 J) = true := by decide
lemma hPPT_even_8_22 : checkPolyL3LinB 34 ⟨8, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨22, by omega⟩ + uNum ⟨8, by omega⟩ ⟨22, by omega⟩ J) = true := by
  have h1 : uNum ⟨8, by omega⟩ ⟨22, by omega⟩ = vecAt 8 22 uVec135 := rfl
  rw [h1]; exact hPPT_even_8_22_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_8_22_raw : checkPolyL3LinB 34 ⟨8, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨22, by omega⟩ - vecAt 8 22 uVec135 J) = true := by decide
lemma hPPT_odd_8_22 : checkPolyL3LinB 34 ⟨8, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨22, by omega⟩ - uNum ⟨8, by omega⟩ ⟨22, by omega⟩ J) = true := by
  have h1 : uNum ⟨8, by omega⟩ ⟨22, by omega⟩ = vecAt 8 22 uVec135 := rfl
  rw [h1]; exact hPPT_odd_8_22_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_9_19_raw : checkPolyL3LinB 34 ⟨9, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨19, by omega⟩ + vecAt 9 19 uVec147 J) = true := by decide
lemma hPPT_even_9_19 : checkPolyL3LinB 34 ⟨9, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨19, by omega⟩ + uNum ⟨9, by omega⟩ ⟨19, by omega⟩ J) = true := by
  have h1 : uNum ⟨9, by omega⟩ ⟨19, by omega⟩ = vecAt 9 19 uVec147 := rfl
  rw [h1]; exact hPPT_even_9_19_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_9_19_raw : checkPolyL3LinB 34 ⟨9, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨19, by omega⟩ - vecAt 9 19 uVec147 J) = true := by decide
lemma hPPT_odd_9_19 : checkPolyL3LinB 34 ⟨9, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨19, by omega⟩ - uNum ⟨9, by omega⟩ ⟨19, by omega⟩ J) = true := by
  have h1 : uNum ⟨9, by omega⟩ ⟨19, by omega⟩ = vecAt 9 19 uVec147 := rfl
  rw [h1]; exact hPPT_odd_9_19_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_10_18_raw : checkPolyL3LinB 34 ⟨10, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨18, by omega⟩ + vecAt 10 18 uVec159 J) = true := by decide
lemma hPPT_even_10_18 : checkPolyL3LinB 34 ⟨10, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨18, by omega⟩ + uNum ⟨10, by omega⟩ ⟨18, by omega⟩ J) = true := by
  have h1 : uNum ⟨10, by omega⟩ ⟨18, by omega⟩ = vecAt 10 18 uVec159 := rfl
  rw [h1]; exact hPPT_even_10_18_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_10_18_raw : checkPolyL3LinB 34 ⟨10, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨18, by omega⟩ - vecAt 10 18 uVec159 J) = true := by decide
lemma hPPT_odd_10_18 : checkPolyL3LinB 34 ⟨10, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨18, by omega⟩ - uNum ⟨10, by omega⟩ ⟨18, by omega⟩ J) = true := by
  have h1 : uNum ⟨10, by omega⟩ ⟨18, by omega⟩ = vecAt 10 18 uVec159 := rfl
  rw [h1]; exact hPPT_odd_10_18_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_11_17_raw : checkPolyL3LinB 34 ⟨11, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨17, by omega⟩ + vecAt 11 17 uVec171 J) = true := by decide
lemma hPPT_even_11_17 : checkPolyL3LinB 34 ⟨11, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨17, by omega⟩ + uNum ⟨11, by omega⟩ ⟨17, by omega⟩ J) = true := by
  have h1 : uNum ⟨11, by omega⟩ ⟨17, by omega⟩ = vecAt 11 17 uVec171 := rfl
  rw [h1]; exact hPPT_even_11_17_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_11_17_raw : checkPolyL3LinB 34 ⟨11, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨17, by omega⟩ - vecAt 11 17 uVec171 J) = true := by decide
lemma hPPT_odd_11_17 : checkPolyL3LinB 34 ⟨11, by omega⟩ ⟨17, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨17, by omega⟩ - uNum ⟨11, by omega⟩ ⟨17, by omega⟩ J) = true := by
  have h1 : uNum ⟨11, by omega⟩ ⟨17, by omega⟩ = vecAt 11 17 uVec171 := rfl
  rw [h1]; exact hPPT_odd_11_17_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_12_18_raw : checkPolyL3LinB 34 ⟨12, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨18, by omega⟩ + vecAt 12 18 uVec183 J) = true := by decide
lemma hPPT_even_12_18 : checkPolyL3LinB 34 ⟨12, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨18, by omega⟩ + uNum ⟨12, by omega⟩ ⟨18, by omega⟩ J) = true := by
  have h1 : uNum ⟨12, by omega⟩ ⟨18, by omega⟩ = vecAt 12 18 uVec183 := rfl
  rw [h1]; exact hPPT_even_12_18_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_12_18_raw : checkPolyL3LinB 34 ⟨12, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨18, by omega⟩ - vecAt 12 18 uVec183 J) = true := by decide
lemma hPPT_odd_12_18 : checkPolyL3LinB 34 ⟨12, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨18, by omega⟩ - uNum ⟨12, by omega⟩ ⟨18, by omega⟩ J) = true := by
  have h1 : uNum ⟨12, by omega⟩ ⟨18, by omega⟩ = vecAt 12 18 uVec183 := rfl
  rw [h1]; exact hPPT_odd_12_18_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_13_19_raw : checkPolyL3LinB 34 ⟨13, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨13, by omega⟩ ⟨19, by omega⟩ + vecAt 13 19 uVec195 J) = true := by decide
lemma hPPT_even_13_19 : checkPolyL3LinB 34 ⟨13, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩] (fun J => kQU * qNum J ⟨13, by omega⟩ ⟨19, by omega⟩ + uNum ⟨13, by omega⟩ ⟨19, by omega⟩ J) = true := by
  have h1 : uNum ⟨13, by omega⟩ ⟨19, by omega⟩ = vecAt 13 19 uVec195 := rfl
  rw [h1]; exact hPPT_even_13_19_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_13_19_raw : checkPolyL3LinB 34 ⟨13, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩] (fun J => kQU * qNum J ⟨13, by omega⟩ ⟨19, by omega⟩ - vecAt 13 19 uVec195 J) = true := by decide
lemma hPPT_odd_13_19 : checkPolyL3LinB 34 ⟨13, by omega⟩ ⟨19, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩] (fun J => kQU * qNum J ⟨13, by omega⟩ ⟨19, by omega⟩ - uNum ⟨13, by omega⟩ ⟨19, by omega⟩ J) = true := by
  have h1 : uNum ⟨13, by omega⟩ ⟨19, by omega⟩ = vecAt 13 19 uVec195 := rfl
  rw [h1]; exact hPPT_odd_13_19_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_14_22_raw : checkPolyL3LinB 34 ⟨14, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨14, by omega⟩ ⟨22, by omega⟩ + vecAt 14 22 uVec207 J) = true := by decide
lemma hPPT_even_14_22 : checkPolyL3LinB 34 ⟨14, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨14, by omega⟩ ⟨22, by omega⟩ + uNum ⟨14, by omega⟩ ⟨22, by omega⟩ J) = true := by
  have h1 : uNum ⟨14, by omega⟩ ⟨22, by omega⟩ = vecAt 14 22 uVec207 := rfl
  rw [h1]; exact hPPT_even_14_22_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_14_22_raw : checkPolyL3LinB 34 ⟨14, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨14, by omega⟩ ⟨22, by omega⟩ - vecAt 14 22 uVec207 J) = true := by decide
lemma hPPT_odd_14_22 : checkPolyL3LinB 34 ⟨14, by omega⟩ ⟨22, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨14, by omega⟩ ⟨22, by omega⟩ - uNum ⟨14, by omega⟩ ⟨22, by omega⟩ J) = true := by
  have h1 : uNum ⟨14, by omega⟩ ⟨22, by omega⟩ = vecAt 14 22 uVec207 := rfl
  rw [h1]; exact hPPT_odd_14_22_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_15_25_raw : checkPolyL3LinB 34 ⟨15, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨15, by omega⟩ ⟨25, by omega⟩ + vecAt 15 25 uVec219 J) = true := by decide
lemma hPPT_even_15_25 : checkPolyL3LinB 34 ⟨15, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨15, by omega⟩ ⟨25, by omega⟩ + uNum ⟨15, by omega⟩ ⟨25, by omega⟩ J) = true := by
  have h1 : uNum ⟨15, by omega⟩ ⟨25, by omega⟩ = vecAt 15 25 uVec219 := rfl
  rw [h1]; exact hPPT_even_15_25_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_15_25_raw : checkPolyL3LinB 34 ⟨15, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨15, by omega⟩ ⟨25, by omega⟩ - vecAt 15 25 uVec219 J) = true := by decide
lemma hPPT_odd_15_25 : checkPolyL3LinB 34 ⟨15, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨15, by omega⟩ ⟨25, by omega⟩ - uNum ⟨15, by omega⟩ ⟨25, by omega⟩ J) = true := by
  have h1 : uNum ⟨15, by omega⟩ ⟨25, by omega⟩ = vecAt 15 25 uVec219 := rfl
  rw [h1]; exact hPPT_odd_15_25_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_16_30_raw : checkPolyL3LinB 34 ⟨16, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨16, by omega⟩ ⟨30, by omega⟩ + vecAt 16 30 uVec231 J) = true := by decide
lemma hPPT_even_16_30 : checkPolyL3LinB 34 ⟨16, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨16, by omega⟩ ⟨30, by omega⟩ + uNum ⟨16, by omega⟩ ⟨30, by omega⟩ J) = true := by
  have h1 : uNum ⟨16, by omega⟩ ⟨30, by omega⟩ = vecAt 16 30 uVec231 := rfl
  rw [h1]; exact hPPT_even_16_30_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_16_30_raw : checkPolyL3LinB 34 ⟨16, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨16, by omega⟩ ⟨30, by omega⟩ - vecAt 16 30 uVec231 J) = true := by decide
lemma hPPT_odd_16_30 : checkPolyL3LinB 34 ⟨16, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨16, by omega⟩ ⟨30, by omega⟩ - uNum ⟨16, by omega⟩ ⟨30, by omega⟩ J) = true := by
  have h1 : uNum ⟨16, by omega⟩ ⟨30, by omega⟩ = vecAt 16 30 uVec231 := rfl
  rw [h1]; exact hPPT_odd_16_30_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_18_18_raw : checkPolyL3LinB 34 ⟨18, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨18, by omega⟩ ⟨18, by omega⟩ + vecAt 18 18 uVec243 J) = true := by decide
lemma hPPT_even_18_18 : checkPolyL3LinB 34 ⟨18, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨18, by omega⟩ ⟨18, by omega⟩ + uNum ⟨18, by omega⟩ ⟨18, by omega⟩ J) = true := by
  have h1 : uNum ⟨18, by omega⟩ ⟨18, by omega⟩ = vecAt 18 18 uVec243 := rfl
  rw [h1]; exact hPPT_even_18_18_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_18_18_raw : checkPolyL3LinB 34 ⟨18, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨18, by omega⟩ ⟨18, by omega⟩ - vecAt 18 18 uVec243 J) = true := by decide
lemma hPPT_odd_18_18 : checkPolyL3LinB 34 ⟨18, by omega⟩ ⟨18, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨18, by omega⟩ ⟨18, by omega⟩ - uNum ⟨18, by omega⟩ ⟨18, by omega⟩ J) = true := by
  have h1 : uNum ⟨18, by omega⟩ ⟨18, by omega⟩ = vecAt 18 18 uVec243 := rfl
  rw [h1]; exact hPPT_odd_18_18_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_19_25_raw : checkPolyL3LinB 34 ⟨19, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨19, by omega⟩ ⟨25, by omega⟩ + vecAt 19 25 uVec255 J) = true := by decide
lemma hPPT_even_19_25 : checkPolyL3LinB 34 ⟨19, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨19, by omega⟩ ⟨25, by omega⟩ + uNum ⟨19, by omega⟩ ⟨25, by omega⟩ J) = true := by
  have h1 : uNum ⟨19, by omega⟩ ⟨25, by omega⟩ = vecAt 19 25 uVec255 := rfl
  rw [h1]; exact hPPT_even_19_25_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_19_25_raw : checkPolyL3LinB 34 ⟨19, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨19, by omega⟩ ⟨25, by omega⟩ - vecAt 19 25 uVec255 J) = true := by decide
lemma hPPT_odd_19_25 : checkPolyL3LinB 34 ⟨19, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨19, by omega⟩ ⟨25, by omega⟩ - uNum ⟨19, by omega⟩ ⟨25, by omega⟩ J) = true := by
  have h1 : uNum ⟨19, by omega⟩ ⟨25, by omega⟩ = vecAt 19 25 uVec255 := rfl
  rw [h1]; exact hPPT_odd_19_25_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_20_34_raw : checkPolyL3LinB 34 ⟨20, by omega⟩ ⟨34, by omega⟩ fL3Z gL3Z [⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨20, by omega⟩ ⟨34, by omega⟩ + vecAt 20 34 uVec267 J) = true := by decide
lemma hPPT_even_20_34 : checkPolyL3LinB 34 ⟨20, by omega⟩ ⟨34, by omega⟩ fL3Z gL3Z [⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨20, by omega⟩ ⟨34, by omega⟩ + uNum ⟨20, by omega⟩ ⟨34, by omega⟩ J) = true := by
  have h1 : uNum ⟨20, by omega⟩ ⟨34, by omega⟩ = vecAt 20 34 uVec267 := rfl
  rw [h1]; exact hPPT_even_20_34_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_20_34_raw : checkPolyL3LinB 34 ⟨20, by omega⟩ ⟨34, by omega⟩ fL3Z gL3Z [⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨20, by omega⟩ ⟨34, by omega⟩ - vecAt 20 34 uVec267 J) = true := by decide
lemma hPPT_odd_20_34 : checkPolyL3LinB 34 ⟨20, by omega⟩ ⟨34, by omega⟩ fL3Z gL3Z [⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨20, by omega⟩ ⟨34, by omega⟩ - uNum ⟨20, by omega⟩ ⟨34, by omega⟩ J) = true := by
  have h1 : uNum ⟨20, by omega⟩ ⟨34, by omega⟩ = vecAt 20 34 uVec267 := rfl
  rw [h1]; exact hPPT_odd_20_34_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_22_30_raw : checkPolyL3LinB 34 ⟨22, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨22, by omega⟩ ⟨30, by omega⟩ + vecAt 22 30 uVec279 J) = true := by decide
lemma hPPT_even_22_30 : checkPolyL3LinB 34 ⟨22, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨22, by omega⟩ ⟨30, by omega⟩ + uNum ⟨22, by omega⟩ ⟨30, by omega⟩ J) = true := by
  have h1 : uNum ⟨22, by omega⟩ ⟨30, by omega⟩ = vecAt 22 30 uVec279 := rfl
  rw [h1]; exact hPPT_even_22_30_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_22_30_raw : checkPolyL3LinB 34 ⟨22, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨22, by omega⟩ ⟨30, by omega⟩ - vecAt 22 30 uVec279 J) = true := by decide
lemma hPPT_odd_22_30 : checkPolyL3LinB 34 ⟨22, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨22, by omega⟩ ⟨30, by omega⟩ - uNum ⟨22, by omega⟩ ⟨30, by omega⟩ J) = true := by
  have h1 : uNum ⟨22, by omega⟩ ⟨30, by omega⟩ = vecAt 22 30 uVec279 := rfl
  rw [h1]; exact hPPT_odd_22_30_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_24_30_raw : checkPolyL3LinB 34 ⟨24, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨24, by omega⟩ ⟨30, by omega⟩ + vecAt 24 30 uVec291 J) = true := by decide
lemma hPPT_even_24_30 : checkPolyL3LinB 34 ⟨24, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨24, by omega⟩ ⟨30, by omega⟩ + uNum ⟨24, by omega⟩ ⟨30, by omega⟩ J) = true := by
  have h1 : uNum ⟨24, by omega⟩ ⟨30, by omega⟩ = vecAt 24 30 uVec291 := rfl
  rw [h1]; exact hPPT_even_24_30_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_24_30_raw : checkPolyL3LinB 34 ⟨24, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨24, by omega⟩ ⟨30, by omega⟩ - vecAt 24 30 uVec291 J) = true := by decide
lemma hPPT_odd_24_30 : checkPolyL3LinB 34 ⟨24, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨24, by omega⟩ ⟨30, by omega⟩ - uNum ⟨24, by omega⟩ ⟨30, by omega⟩ J) = true := by
  have h1 : uNum ⟨24, by omega⟩ ⟨30, by omega⟩ = vecAt 24 30 uVec291 := rfl
  rw [h1]; exact hPPT_odd_24_30_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_26_34_raw : checkPolyL3LinB 34 ⟨26, by omega⟩ ⟨34, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨26, by omega⟩ ⟨34, by omega⟩ + vecAt 26 34 uVec303 J) = true := by decide
lemma hPPT_even_26_34 : checkPolyL3LinB 34 ⟨26, by omega⟩ ⟨34, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨26, by omega⟩ ⟨34, by omega⟩ + uNum ⟨26, by omega⟩ ⟨34, by omega⟩ J) = true := by
  have h1 : uNum ⟨26, by omega⟩ ⟨34, by omega⟩ = vecAt 26 34 uVec303 := rfl
  rw [h1]; exact hPPT_even_26_34_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_26_34_raw : checkPolyL3LinB 34 ⟨26, by omega⟩ ⟨34, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨26, by omega⟩ ⟨34, by omega⟩ - vecAt 26 34 uVec303 J) = true := by decide
lemma hPPT_odd_26_34 : checkPolyL3LinB 34 ⟨26, by omega⟩ ⟨34, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨26, by omega⟩ ⟨34, by omega⟩ - uNum ⟨26, by omega⟩ ⟨34, by omega⟩ J) = true := by
  have h1 : uNum ⟨26, by omega⟩ ⟨34, by omega⟩ = vecAt 26 34 uVec303 := rfl
  rw [h1]; exact hPPT_odd_26_34_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_30_30_raw : checkPolyL3LinB 34 ⟨30, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨30, by omega⟩ ⟨30, by omega⟩ + vecAt 30 30 uVec315 J) = true := by decide
lemma hPPT_even_30_30 : checkPolyL3LinB 34 ⟨30, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨30, by omega⟩ ⟨30, by omega⟩ + uNum ⟨30, by omega⟩ ⟨30, by omega⟩ J) = true := by
  have h1 : uNum ⟨30, by omega⟩ ⟨30, by omega⟩ = vecAt 30 30 uVec315 := rfl
  rw [h1]; exact hPPT_even_30_30_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_30_30_raw : checkPolyL3LinB 34 ⟨30, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨30, by omega⟩ ⟨30, by omega⟩ - vecAt 30 30 uVec315 J) = true := by decide
lemma hPPT_odd_30_30 : checkPolyL3LinB 34 ⟨30, by omega⟩ ⟨30, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨30, by omega⟩ ⟨30, by omega⟩ - uNum ⟨30, by omega⟩ ⟨30, by omega⟩ J) = true := by
  have h1 : uNum ⟨30, by omega⟩ ⟨30, by omega⟩ = vecAt 30 30 uVec315 := rfl
  rw [h1]; exact hPPT_odd_30_30_raw

end PIQEC.Lower.N34
