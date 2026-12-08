import PIQEC.Lower.N34Blocks.DataWUQ

namespace PIQEC.Lower.N34
open PIQEC.Lower PIQEC.Lower.ThreeCopy

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_0_20_raw : checkPolyL3LinB 34 ⟨0, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨20, by omega⟩] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨20, by omega⟩ + vecAt 0 20 uVec10 J) = true := by decide
lemma hPPT_even_0_20 : checkPolyL3LinB 34 ⟨0, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨20, by omega⟩] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨20, by omega⟩ + uNum ⟨0, by omega⟩ ⟨20, by omega⟩ J) = true := by
  have h1 : uNum ⟨0, by omega⟩ ⟨20, by omega⟩ = vecAt 0 20 uVec10 := rfl
  rw [h1]; exact hPPT_even_0_20_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_0_20_raw : checkPolyL3LinB 34 ⟨0, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨20, by omega⟩ - vecAt 0 20 uVec10 J) = true := by decide
lemma hPPT_odd_0_20 : checkPolyL3LinB 34 ⟨0, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [] (fun J => kQU * qNum J ⟨0, by omega⟩ ⟨20, by omega⟩ - uNum ⟨0, by omega⟩ ⟨20, by omega⟩ J) = true := by
  have h1 : uNum ⟨0, by omega⟩ ⟨20, by omega⟩ = vecAt 0 20 uVec10 := rfl
  rw [h1]; exact hPPT_odd_0_20_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_1_9_raw : checkPolyL3LinB 34 ⟨1, by omega⟩ ⟨9, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨9, by omega⟩ + vecAt 1 9 uVec22 J) = true := by decide
lemma hPPT_even_1_9 : checkPolyL3LinB 34 ⟨1, by omega⟩ ⟨9, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨9, by omega⟩ + uNum ⟨1, by omega⟩ ⟨9, by omega⟩ J) = true := by
  have h1 : uNum ⟨1, by omega⟩ ⟨9, by omega⟩ = vecAt 1 9 uVec22 := rfl
  rw [h1]; exact hPPT_even_1_9_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_1_9_raw : checkPolyL3LinB 34 ⟨1, by omega⟩ ⟨9, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨9, by omega⟩ - vecAt 1 9 uVec22 J) = true := by decide
lemma hPPT_odd_1_9 : checkPolyL3LinB 34 ⟨1, by omega⟩ ⟨9, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨9, by omega⟩ - uNum ⟨1, by omega⟩ ⟨9, by omega⟩ J) = true := by
  have h1 : uNum ⟨1, by omega⟩ ⟨9, by omega⟩ = vecAt 1 9 uVec22 := rfl
  rw [h1]; exact hPPT_odd_1_9_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_1_33_raw : checkPolyL3LinB 34 ⟨1, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨33, by omega⟩ + vecAt 1 33 uVec34 J) = true := by decide
lemma hPPT_even_1_33 : checkPolyL3LinB 34 ⟨1, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨33, by omega⟩ + uNum ⟨1, by omega⟩ ⟨33, by omega⟩ J) = true := by
  have h1 : uNum ⟨1, by omega⟩ ⟨33, by omega⟩ = vecAt 1 33 uVec34 := rfl
  rw [h1]; exact hPPT_even_1_33_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_1_33_raw : checkPolyL3LinB 34 ⟨1, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨33, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨33, by omega⟩ - vecAt 1 33 uVec34 J) = true := by decide
lemma hPPT_odd_1_33 : checkPolyL3LinB 34 ⟨1, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨33, by omega⟩] (fun J => kQU * qNum J ⟨1, by omega⟩ ⟨33, by omega⟩ - uNum ⟨1, by omega⟩ ⟨33, by omega⟩ J) = true := by
  have h1 : uNum ⟨1, by omega⟩ ⟨33, by omega⟩ = vecAt 1 33 uVec34 := rfl
  rw [h1]; exact hPPT_odd_1_33_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_2_24_raw : checkPolyL3LinB 34 ⟨2, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨24, by omega⟩ + vecAt 2 24 uVec46 J) = true := by decide
lemma hPPT_even_2_24 : checkPolyL3LinB 34 ⟨2, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨24, by omega⟩ + uNum ⟨2, by omega⟩ ⟨24, by omega⟩ J) = true := by
  have h1 : uNum ⟨2, by omega⟩ ⟨24, by omega⟩ = vecAt 2 24 uVec46 := rfl
  rw [h1]; exact hPPT_even_2_24_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_2_24_raw : checkPolyL3LinB 34 ⟨2, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨23, by omega⟩, ⟨25, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨24, by omega⟩ - vecAt 2 24 uVec46 J) = true := by decide
lemma hPPT_odd_2_24 : checkPolyL3LinB 34 ⟨2, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨23, by omega⟩, ⟨25, by omega⟩] (fun J => kQU * qNum J ⟨2, by omega⟩ ⟨24, by omega⟩ - uNum ⟨2, by omega⟩ ⟨24, by omega⟩ J) = true := by
  have h1 : uNum ⟨2, by omega⟩ ⟨24, by omega⟩ = vecAt 2 24 uVec46 := rfl
  rw [h1]; exact hPPT_odd_2_24_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_3_15_raw : checkPolyL3LinB 34 ⟨3, by omega⟩ ⟨15, by omega⟩ fL3Z gL3Z [⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨15, by omega⟩ + vecAt 3 15 uVec58 J) = true := by decide
lemma hPPT_even_3_15 : checkPolyL3LinB 34 ⟨3, by omega⟩ ⟨15, by omega⟩ fL3Z gL3Z [⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨15, by omega⟩ + uNum ⟨3, by omega⟩ ⟨15, by omega⟩ J) = true := by
  have h1 : uNum ⟨3, by omega⟩ ⟨15, by omega⟩ = vecAt 3 15 uVec58 := rfl
  rw [h1]; exact hPPT_even_3_15_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_3_15_raw : checkPolyL3LinB 34 ⟨3, by omega⟩ ⟨15, by omega⟩ fL3Z gL3Z [⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨15, by omega⟩ - vecAt 3 15 uVec58 J) = true := by decide
lemma hPPT_odd_3_15 : checkPolyL3LinB 34 ⟨3, by omega⟩ ⟨15, by omega⟩ fL3Z gL3Z [⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩] (fun J => kQU * qNum J ⟨3, by omega⟩ ⟨15, by omega⟩ - uNum ⟨3, by omega⟩ ⟨15, by omega⟩ J) = true := by
  have h1 : uNum ⟨3, by omega⟩ ⟨15, by omega⟩ = vecAt 3 15 uVec58 := rfl
  rw [h1]; exact hPPT_odd_3_15_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_4_8_raw : checkPolyL3LinB 34 ⟨4, by omega⟩ ⟨8, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨8, by omega⟩ + vecAt 4 8 uVec70 J) = true := by decide
lemma hPPT_even_4_8 : checkPolyL3LinB 34 ⟨4, by omega⟩ ⟨8, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨8, by omega⟩ + uNum ⟨4, by omega⟩ ⟨8, by omega⟩ J) = true := by
  have h1 : uNum ⟨4, by omega⟩ ⟨8, by omega⟩ = vecAt 4 8 uVec70 := rfl
  rw [h1]; exact hPPT_even_4_8_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_4_8_raw : checkPolyL3LinB 34 ⟨4, by omega⟩ ⟨8, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨8, by omega⟩ - vecAt 4 8 uVec70 J) = true := by decide
lemma hPPT_odd_4_8 : checkPolyL3LinB 34 ⟨4, by omega⟩ ⟨8, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨8, by omega⟩ - uNum ⟨4, by omega⟩ ⟨8, by omega⟩ J) = true := by
  have h1 : uNum ⟨4, by omega⟩ ⟨8, by omega⟩ = vecAt 4 8 uVec70 := rfl
  rw [h1]; exact hPPT_odd_4_8_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_4_32_raw : checkPolyL3LinB 34 ⟨4, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨32, by omega⟩ + vecAt 4 32 uVec82 J) = true := by decide
lemma hPPT_even_4_32 : checkPolyL3LinB 34 ⟨4, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨32, by omega⟩ + uNum ⟨4, by omega⟩ ⟨32, by omega⟩ J) = true := by
  have h1 : uNum ⟨4, by omega⟩ ⟨32, by omega⟩ = vecAt 4 32 uVec82 := rfl
  rw [h1]; exact hPPT_even_4_32_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_4_32_raw : checkPolyL3LinB 34 ⟨4, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨32, by omega⟩ - vecAt 4 32 uVec82 J) = true := by decide
lemma hPPT_odd_4_32 : checkPolyL3LinB 34 ⟨4, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨4, by omega⟩ ⟨32, by omega⟩ - uNum ⟨4, by omega⟩ ⟨32, by omega⟩ J) = true := by
  have h1 : uNum ⟨4, by omega⟩ ⟨32, by omega⟩ = vecAt 4 32 uVec82 := rfl
  rw [h1]; exact hPPT_odd_4_32_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_5_25_raw : checkPolyL3LinB 34 ⟨5, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨25, by omega⟩ + vecAt 5 25 uVec94 J) = true := by decide
lemma hPPT_even_5_25 : checkPolyL3LinB 34 ⟨5, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨25, by omega⟩ + uNum ⟨5, by omega⟩ ⟨25, by omega⟩ J) = true := by
  have h1 : uNum ⟨5, by omega⟩ ⟨25, by omega⟩ = vecAt 5 25 uVec94 := rfl
  rw [h1]; exact hPPT_even_5_25_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_5_25_raw : checkPolyL3LinB 34 ⟨5, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨25, by omega⟩ - vecAt 5 25 uVec94 J) = true := by decide
lemma hPPT_odd_5_25 : checkPolyL3LinB 34 ⟨5, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩] (fun J => kQU * qNum J ⟨5, by omega⟩ ⟨25, by omega⟩ - uNum ⟨5, by omega⟩ ⟨25, by omega⟩ J) = true := by
  have h1 : uNum ⟨5, by omega⟩ ⟨25, by omega⟩ = vecAt 5 25 uVec94 := rfl
  rw [h1]; exact hPPT_odd_5_25_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_6_20_raw : checkPolyL3LinB 34 ⟨6, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨20, by omega⟩ + vecAt 6 20 uVec106 J) = true := by decide
lemma hPPT_even_6_20 : checkPolyL3LinB 34 ⟨6, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨20, by omega⟩ + uNum ⟨6, by omega⟩ ⟨20, by omega⟩ J) = true := by
  have h1 : uNum ⟨6, by omega⟩ ⟨20, by omega⟩ = vecAt 6 20 uVec106 := rfl
  rw [h1]; exact hPPT_even_6_20_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_6_20_raw : checkPolyL3LinB 34 ⟨6, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨20, by omega⟩ - vecAt 6 20 uVec106 J) = true := by decide
lemma hPPT_odd_6_20 : checkPolyL3LinB 34 ⟨6, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩] (fun J => kQU * qNum J ⟨6, by omega⟩ ⟨20, by omega⟩ - uNum ⟨6, by omega⟩ ⟨20, by omega⟩ J) = true := by
  have h1 : uNum ⟨6, by omega⟩ ⟨20, by omega⟩ = vecAt 6 20 uVec106 := rfl
  rw [h1]; exact hPPT_odd_6_20_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_7_15_raw : checkPolyL3LinB 34 ⟨7, by omega⟩ ⟨15, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨15, by omega⟩ + vecAt 7 15 uVec118 J) = true := by decide
lemma hPPT_even_7_15 : checkPolyL3LinB 34 ⟨7, by omega⟩ ⟨15, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨15, by omega⟩ + uNum ⟨7, by omega⟩ ⟨15, by omega⟩ J) = true := by
  have h1 : uNum ⟨7, by omega⟩ ⟨15, by omega⟩ = vecAt 7 15 uVec118 := rfl
  rw [h1]; exact hPPT_even_7_15_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_7_15_raw : checkPolyL3LinB 34 ⟨7, by omega⟩ ⟨15, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨15, by omega⟩ - vecAt 7 15 uVec118 J) = true := by decide
lemma hPPT_odd_7_15 : checkPolyL3LinB 34 ⟨7, by omega⟩ ⟨15, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩] (fun J => kQU * qNum J ⟨7, by omega⟩ ⟨15, by omega⟩ - uNum ⟨7, by omega⟩ ⟨15, by omega⟩ J) = true := by
  have h1 : uNum ⟨7, by omega⟩ ⟨15, by omega⟩ = vecAt 7 15 uVec118 := rfl
  rw [h1]; exact hPPT_odd_7_15_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_8_12_raw : checkPolyL3LinB 34 ⟨8, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨12, by omega⟩ + vecAt 8 12 uVec130 J) = true := by decide
lemma hPPT_even_8_12 : checkPolyL3LinB 34 ⟨8, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨12, by omega⟩ + uNum ⟨8, by omega⟩ ⟨12, by omega⟩ J) = true := by
  have h1 : uNum ⟨8, by omega⟩ ⟨12, by omega⟩ = vecAt 8 12 uVec130 := rfl
  rw [h1]; exact hPPT_even_8_12_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_8_12_raw : checkPolyL3LinB 34 ⟨8, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨12, by omega⟩ - vecAt 8 12 uVec130 J) = true := by decide
lemma hPPT_odd_8_12 : checkPolyL3LinB 34 ⟨8, by omega⟩ ⟨12, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩] (fun J => kQU * qNum J ⟨8, by omega⟩ ⟨12, by omega⟩ - uNum ⟨8, by omega⟩ ⟨12, by omega⟩ J) = true := by
  have h1 : uNum ⟨8, by omega⟩ ⟨12, by omega⟩ = vecAt 8 12 uVec130 := rfl
  rw [h1]; exact hPPT_odd_8_12_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_9_9_raw : checkPolyL3LinB 34 ⟨9, by omega⟩ ⟨9, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨9, by omega⟩ + vecAt 9 9 uVec142 J) = true := by decide
lemma hPPT_even_9_9 : checkPolyL3LinB 34 ⟨9, by omega⟩ ⟨9, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨9, by omega⟩ + uNum ⟨9, by omega⟩ ⟨9, by omega⟩ J) = true := by
  have h1 : uNum ⟨9, by omega⟩ ⟨9, by omega⟩ = vecAt 9 9 uVec142 := rfl
  rw [h1]; exact hPPT_even_9_9_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_9_9_raw : checkPolyL3LinB 34 ⟨9, by omega⟩ ⟨9, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨9, by omega⟩ - vecAt 9 9 uVec142 J) = true := by decide
lemma hPPT_odd_9_9 : checkPolyL3LinB 34 ⟨9, by omega⟩ ⟨9, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨9, by omega⟩ - uNum ⟨9, by omega⟩ ⟨9, by omega⟩ J) = true := by
  have h1 : uNum ⟨9, by omega⟩ ⟨9, by omega⟩ = vecAt 9 9 uVec142 := rfl
  rw [h1]; exact hPPT_odd_9_9_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_9_33_raw : checkPolyL3LinB 34 ⟨9, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨33, by omega⟩ + vecAt 9 33 uVec154 J) = true := by decide
lemma hPPT_even_9_33 : checkPolyL3LinB 34 ⟨9, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨33, by omega⟩ + uNum ⟨9, by omega⟩ ⟨33, by omega⟩ J) = true := by
  have h1 : uNum ⟨9, by omega⟩ ⟨33, by omega⟩ = vecAt 9 33 uVec154 := rfl
  rw [h1]; exact hPPT_even_9_33_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_9_33_raw : checkPolyL3LinB 34 ⟨9, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨33, by omega⟩ - vecAt 9 33 uVec154 J) = true := by decide
lemma hPPT_odd_9_33 : checkPolyL3LinB 34 ⟨9, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨9, by omega⟩ ⟨33, by omega⟩ - uNum ⟨9, by omega⟩ ⟨33, by omega⟩ J) = true := by
  have h1 : uNum ⟨9, by omega⟩ ⟨33, by omega⟩ = vecAt 9 33 uVec154 := rfl
  rw [h1]; exact hPPT_odd_9_33_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_10_32_raw : checkPolyL3LinB 34 ⟨10, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨32, by omega⟩ + vecAt 10 32 uVec166 J) = true := by decide
lemma hPPT_even_10_32 : checkPolyL3LinB 34 ⟨10, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨32, by omega⟩ + uNum ⟨10, by omega⟩ ⟨32, by omega⟩ J) = true := by
  have h1 : uNum ⟨10, by omega⟩ ⟨32, by omega⟩ = vecAt 10 32 uVec166 := rfl
  rw [h1]; exact hPPT_even_10_32_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_10_32_raw : checkPolyL3LinB 34 ⟨10, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨32, by omega⟩ - vecAt 10 32 uVec166 J) = true := by decide
lemma hPPT_odd_10_32 : checkPolyL3LinB 34 ⟨10, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨10, by omega⟩ ⟨32, by omega⟩ - uNum ⟨10, by omega⟩ ⟨32, by omega⟩ J) = true := by
  have h1 : uNum ⟨10, by omega⟩ ⟨32, by omega⟩ = vecAt 10 32 uVec166 := rfl
  rw [h1]; exact hPPT_odd_10_32_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_11_31_raw : checkPolyL3LinB 34 ⟨11, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨31, by omega⟩ + vecAt 11 31 uVec178 J) = true := by decide
lemma hPPT_even_11_31 : checkPolyL3LinB 34 ⟨11, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨31, by omega⟩ + uNum ⟨11, by omega⟩ ⟨31, by omega⟩ J) = true := by
  have h1 : uNum ⟨11, by omega⟩ ⟨31, by omega⟩ = vecAt 11 31 uVec178 := rfl
  rw [h1]; exact hPPT_even_11_31_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_11_31_raw : checkPolyL3LinB 34 ⟨11, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨31, by omega⟩ - vecAt 11 31 uVec178 J) = true := by decide
lemma hPPT_odd_11_31 : checkPolyL3LinB 34 ⟨11, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨11, by omega⟩ ⟨31, by omega⟩ - uNum ⟨11, by omega⟩ ⟨31, by omega⟩ J) = true := by
  have h1 : uNum ⟨11, by omega⟩ ⟨31, by omega⟩ = vecAt 11 31 uVec178 := rfl
  rw [h1]; exact hPPT_odd_11_31_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_12_32_raw : checkPolyL3LinB 34 ⟨12, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨32, by omega⟩ + vecAt 12 32 uVec190 J) = true := by decide
lemma hPPT_even_12_32 : checkPolyL3LinB 34 ⟨12, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨32, by omega⟩ + uNum ⟨12, by omega⟩ ⟨32, by omega⟩ J) = true := by
  have h1 : uNum ⟨12, by omega⟩ ⟨32, by omega⟩ = vecAt 12 32 uVec190 := rfl
  rw [h1]; exact hPPT_even_12_32_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_12_32_raw : checkPolyL3LinB 34 ⟨12, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨32, by omega⟩ - vecAt 12 32 uVec190 J) = true := by decide
lemma hPPT_odd_12_32 : checkPolyL3LinB 34 ⟨12, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨12, by omega⟩ ⟨32, by omega⟩ - uNum ⟨12, by omega⟩ ⟨32, by omega⟩ J) = true := by
  have h1 : uNum ⟨12, by omega⟩ ⟨32, by omega⟩ = vecAt 12 32 uVec190 := rfl
  rw [h1]; exact hPPT_odd_12_32_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_13_33_raw : checkPolyL3LinB 34 ⟨13, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨13, by omega⟩ ⟨33, by omega⟩ + vecAt 13 33 uVec202 J) = true := by decide
lemma hPPT_even_13_33 : checkPolyL3LinB 34 ⟨13, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨13, by omega⟩ ⟨33, by omega⟩ + uNum ⟨13, by omega⟩ ⟨33, by omega⟩ J) = true := by
  have h1 : uNum ⟨13, by omega⟩ ⟨33, by omega⟩ = vecAt 13 33 uVec202 := rfl
  rw [h1]; exact hPPT_even_13_33_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_13_33_raw : checkPolyL3LinB 34 ⟨13, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨13, by omega⟩ ⟨33, by omega⟩ - vecAt 13 33 uVec202 J) = true := by decide
lemma hPPT_odd_13_33 : checkPolyL3LinB 34 ⟨13, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨13, by omega⟩ ⟨33, by omega⟩ - uNum ⟨13, by omega⟩ ⟨33, by omega⟩ J) = true := by
  have h1 : uNum ⟨13, by omega⟩ ⟨33, by omega⟩ = vecAt 13 33 uVec202 := rfl
  rw [h1]; exact hPPT_odd_13_33_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_15_15_raw : checkPolyL3LinB 34 ⟨15, by omega⟩ ⟨15, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩] (fun J => kQU * qNum J ⟨15, by omega⟩ ⟨15, by omega⟩ + vecAt 15 15 uVec214 J) = true := by decide
lemma hPPT_even_15_15 : checkPolyL3LinB 34 ⟨15, by omega⟩ ⟨15, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩] (fun J => kQU * qNum J ⟨15, by omega⟩ ⟨15, by omega⟩ + uNum ⟨15, by omega⟩ ⟨15, by omega⟩ J) = true := by
  have h1 : uNum ⟨15, by omega⟩ ⟨15, by omega⟩ = vecAt 15 15 uVec214 := rfl
  rw [h1]; exact hPPT_even_15_15_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_15_15_raw : checkPolyL3LinB 34 ⟨15, by omega⟩ ⟨15, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩] (fun J => kQU * qNum J ⟨15, by omega⟩ ⟨15, by omega⟩ - vecAt 15 15 uVec214 J) = true := by decide
lemma hPPT_odd_15_15 : checkPolyL3LinB 34 ⟨15, by omega⟩ ⟨15, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩] (fun J => kQU * qNum J ⟨15, by omega⟩ ⟨15, by omega⟩ - uNum ⟨15, by omega⟩ ⟨15, by omega⟩ J) = true := by
  have h1 : uNum ⟨15, by omega⟩ ⟨15, by omega⟩ = vecAt 15 15 uVec214 := rfl
  rw [h1]; exact hPPT_odd_15_15_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_16_20_raw : checkPolyL3LinB 34 ⟨16, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨16, by omega⟩ ⟨20, by omega⟩ + vecAt 16 20 uVec226 J) = true := by decide
lemma hPPT_even_16_20 : checkPolyL3LinB 34 ⟨16, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨16, by omega⟩ ⟨20, by omega⟩ + uNum ⟨16, by omega⟩ ⟨20, by omega⟩ J) = true := by
  have h1 : uNum ⟨16, by omega⟩ ⟨20, by omega⟩ = vecAt 16 20 uVec226 := rfl
  rw [h1]; exact hPPT_even_16_20_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_16_20_raw : checkPolyL3LinB 34 ⟨16, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨16, by omega⟩ ⟨20, by omega⟩ - vecAt 16 20 uVec226 J) = true := by decide
lemma hPPT_odd_16_20 : checkPolyL3LinB 34 ⟨16, by omega⟩ ⟨20, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨16, by omega⟩ ⟨20, by omega⟩ - uNum ⟨16, by omega⟩ ⟨20, by omega⟩ J) = true := by
  have h1 : uNum ⟨16, by omega⟩ ⟨20, by omega⟩ = vecAt 16 20 uVec226 := rfl
  rw [h1]; exact hPPT_odd_16_20_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_17_25_raw : checkPolyL3LinB 34 ⟨17, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨17, by omega⟩ ⟨25, by omega⟩ + vecAt 17 25 uVec238 J) = true := by decide
lemma hPPT_even_17_25 : checkPolyL3LinB 34 ⟨17, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨17, by omega⟩ ⟨25, by omega⟩ + uNum ⟨17, by omega⟩ ⟨25, by omega⟩ J) = true := by
  have h1 : uNum ⟨17, by omega⟩ ⟨25, by omega⟩ = vecAt 17 25 uVec238 := rfl
  rw [h1]; exact hPPT_even_17_25_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_17_25_raw : checkPolyL3LinB 34 ⟨17, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨17, by omega⟩ ⟨25, by omega⟩ - vecAt 17 25 uVec238 J) = true := by decide
lemma hPPT_odd_17_25 : checkPolyL3LinB 34 ⟨17, by omega⟩ ⟨25, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨17, by omega⟩ ⟨25, by omega⟩ - uNum ⟨17, by omega⟩ ⟨25, by omega⟩ J) = true := by
  have h1 : uNum ⟨17, by omega⟩ ⟨25, by omega⟩ = vecAt 17 25 uVec238 := rfl
  rw [h1]; exact hPPT_odd_17_25_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_18_32_raw : checkPolyL3LinB 34 ⟨18, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨18, by omega⟩ ⟨32, by omega⟩ + vecAt 18 32 uVec250 J) = true := by decide
lemma hPPT_even_18_32 : checkPolyL3LinB 34 ⟨18, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨18, by omega⟩ ⟨32, by omega⟩ + uNum ⟨18, by omega⟩ ⟨32, by omega⟩ J) = true := by
  have h1 : uNum ⟨18, by omega⟩ ⟨32, by omega⟩ = vecAt 18 32 uVec250 := rfl
  rw [h1]; exact hPPT_even_18_32_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_18_32_raw : checkPolyL3LinB 34 ⟨18, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨18, by omega⟩ ⟨32, by omega⟩ - vecAt 18 32 uVec250 J) = true := by decide
lemma hPPT_odd_18_32 : checkPolyL3LinB 34 ⟨18, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨18, by omega⟩ ⟨32, by omega⟩ - uNum ⟨18, by omega⟩ ⟨32, by omega⟩ J) = true := by
  have h1 : uNum ⟨18, by omega⟩ ⟨32, by omega⟩ = vecAt 18 32 uVec250 := rfl
  rw [h1]; exact hPPT_odd_18_32_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_20_24_raw : checkPolyL3LinB 34 ⟨20, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨20, by omega⟩ ⟨24, by omega⟩ + vecAt 20 24 uVec262 J) = true := by decide
lemma hPPT_even_20_24 : checkPolyL3LinB 34 ⟨20, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨20, by omega⟩ ⟨24, by omega⟩ + uNum ⟨20, by omega⟩ ⟨24, by omega⟩ J) = true := by
  have h1 : uNum ⟨20, by omega⟩ ⟨24, by omega⟩ = vecAt 20 24 uVec262 := rfl
  rw [h1]; exact hPPT_even_20_24_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_20_24_raw : checkPolyL3LinB 34 ⟨20, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨20, by omega⟩ ⟨24, by omega⟩ - vecAt 20 24 uVec262 J) = true := by decide
lemma hPPT_odd_20_24 : checkPolyL3LinB 34 ⟨20, by omega⟩ ⟨24, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨20, by omega⟩ ⟨24, by omega⟩ - uNum ⟨20, by omega⟩ ⟨24, by omega⟩ J) = true := by
  have h1 : uNum ⟨20, by omega⟩ ⟨24, by omega⟩ = vecAt 20 24 uVec262 := rfl
  rw [h1]; exact hPPT_odd_20_24_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_21_33_raw : checkPolyL3LinB 34 ⟨21, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨21, by omega⟩ ⟨33, by omega⟩ + vecAt 21 33 uVec274 J) = true := by decide
lemma hPPT_even_21_33 : checkPolyL3LinB 34 ⟨21, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨21, by omega⟩ ⟨33, by omega⟩ + uNum ⟨21, by omega⟩ ⟨33, by omega⟩ J) = true := by
  have h1 : uNum ⟨21, by omega⟩ ⟨33, by omega⟩ = vecAt 21 33 uVec274 := rfl
  rw [h1]; exact hPPT_even_21_33_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_21_33_raw : checkPolyL3LinB 34 ⟨21, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨21, by omega⟩ ⟨33, by omega⟩ - vecAt 21 33 uVec274 J) = true := by decide
lemma hPPT_odd_21_33 : checkPolyL3LinB 34 ⟨21, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨21, by omega⟩ ⟨33, by omega⟩ - uNum ⟨21, by omega⟩ ⟨33, by omega⟩ J) = true := by
  have h1 : uNum ⟨21, by omega⟩ ⟨33, by omega⟩ = vecAt 21 33 uVec274 := rfl
  rw [h1]; exact hPPT_odd_21_33_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_23_31_raw : checkPolyL3LinB 34 ⟨23, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨23, by omega⟩ ⟨31, by omega⟩ + vecAt 23 31 uVec286 J) = true := by decide
lemma hPPT_even_23_31 : checkPolyL3LinB 34 ⟨23, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨23, by omega⟩ ⟨31, by omega⟩ + uNum ⟨23, by omega⟩ ⟨31, by omega⟩ J) = true := by
  have h1 : uNum ⟨23, by omega⟩ ⟨31, by omega⟩ = vecAt 23 31 uVec286 := rfl
  rw [h1]; exact hPPT_even_23_31_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_23_31_raw : checkPolyL3LinB 34 ⟨23, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨23, by omega⟩ ⟨31, by omega⟩ - vecAt 23 31 uVec286 J) = true := by decide
lemma hPPT_odd_23_31 : checkPolyL3LinB 34 ⟨23, by omega⟩ ⟨31, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨23, by omega⟩ ⟨31, by omega⟩ - uNum ⟨23, by omega⟩ ⟨31, by omega⟩ J) = true := by
  have h1 : uNum ⟨23, by omega⟩ ⟨31, by omega⟩ = vecAt 23 31 uVec286 := rfl
  rw [h1]; exact hPPT_odd_23_31_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_25_33_raw : checkPolyL3LinB 34 ⟨25, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨25, by omega⟩ ⟨33, by omega⟩ + vecAt 25 33 uVec298 J) = true := by decide
lemma hPPT_even_25_33 : checkPolyL3LinB 34 ⟨25, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨25, by omega⟩ ⟨33, by omega⟩ + uNum ⟨25, by omega⟩ ⟨33, by omega⟩ J) = true := by
  have h1 : uNum ⟨25, by omega⟩ ⟨33, by omega⟩ = vecAt 25 33 uVec298 := rfl
  rw [h1]; exact hPPT_even_25_33_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_25_33_raw : checkPolyL3LinB 34 ⟨25, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨25, by omega⟩ ⟨33, by omega⟩ - vecAt 25 33 uVec298 J) = true := by decide
lemma hPPT_odd_25_33 : checkPolyL3LinB 34 ⟨25, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨25, by omega⟩ ⟨33, by omega⟩ - uNum ⟨25, by omega⟩ ⟨33, by omega⟩ J) = true := by
  have h1 : uNum ⟨25, by omega⟩ ⟨33, by omega⟩ = vecAt 25 33 uVec298 := rfl
  rw [h1]; exact hPPT_odd_25_33_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_28_32_raw : checkPolyL3LinB 34 ⟨28, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨28, by omega⟩ ⟨32, by omega⟩ + vecAt 28 32 uVec310 J) = true := by decide
lemma hPPT_even_28_32 : checkPolyL3LinB 34 ⟨28, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨28, by omega⟩ ⟨32, by omega⟩ + uNum ⟨28, by omega⟩ ⟨32, by omega⟩ J) = true := by
  have h1 : uNum ⟨28, by omega⟩ ⟨32, by omega⟩ = vecAt 28 32 uVec310 := rfl
  rw [h1]; exact hPPT_even_28_32_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_28_32_raw : checkPolyL3LinB 34 ⟨28, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨28, by omega⟩ ⟨32, by omega⟩ - vecAt 28 32 uVec310 J) = true := by decide
lemma hPPT_odd_28_32 : checkPolyL3LinB 34 ⟨28, by omega⟩ ⟨32, by omega⟩ fL3Z gL3Z [⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨28, by omega⟩ ⟨32, by omega⟩ - uNum ⟨28, by omega⟩ ⟨32, by omega⟩ J) = true := by
  have h1 : uNum ⟨28, by omega⟩ ⟨32, by omega⟩ = vecAt 28 32 uVec310 := rfl
  rw [h1]; exact hPPT_odd_28_32_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_even_33_33_raw : checkPolyL3LinB 34 ⟨33, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨33, by omega⟩ ⟨33, by omega⟩ + vecAt 33 33 uVec322 J) = true := by decide
lemma hPPT_even_33_33 : checkPolyL3LinB 34 ⟨33, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨0, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩, ⟨6, by omega⟩, ⟨8, by omega⟩, ⟨10, by omega⟩, ⟨12, by omega⟩, ⟨14, by omega⟩, ⟨16, by omega⟩, ⟨18, by omega⟩, ⟨20, by omega⟩, ⟨22, by omega⟩, ⟨24, by omega⟩, ⟨26, by omega⟩, ⟨28, by omega⟩, ⟨30, by omega⟩, ⟨32, by omega⟩, ⟨34, by omega⟩] (fun J => kQU * qNum J ⟨33, by omega⟩ ⟨33, by omega⟩ + uNum ⟨33, by omega⟩ ⟨33, by omega⟩ J) = true := by
  have h1 : uNum ⟨33, by omega⟩ ⟨33, by omega⟩ = vecAt 33 33 uVec322 := rfl
  rw [h1]; exact hPPT_even_33_33_raw
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
private lemma hPPT_odd_33_33_raw : checkPolyL3LinB 34 ⟨33, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨33, by omega⟩ ⟨33, by omega⟩ - vecAt 33 33 uVec322 J) = true := by decide
lemma hPPT_odd_33_33 : checkPolyL3LinB 34 ⟨33, by omega⟩ ⟨33, by omega⟩ fL3Z gL3Z [⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩, ⟨9, by omega⟩, ⟨11, by omega⟩, ⟨13, by omega⟩, ⟨15, by omega⟩, ⟨17, by omega⟩, ⟨19, by omega⟩, ⟨21, by omega⟩, ⟨23, by omega⟩, ⟨25, by omega⟩, ⟨27, by omega⟩, ⟨29, by omega⟩, ⟨31, by omega⟩, ⟨33, by omega⟩] (fun J => kQU * qNum J ⟨33, by omega⟩ ⟨33, by omega⟩ - uNum ⟨33, by omega⟩ ⟨33, by omega⟩ J) = true := by
  have h1 : uNum ⟨33, by omega⟩ ⟨33, by omega⟩ = vecAt 33 33 uVec322 := rfl
  rw [h1]; exact hPPT_odd_33_33_raw

end PIQEC.Lower.N34
