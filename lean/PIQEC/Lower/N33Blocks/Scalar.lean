import PIQEC.Lower.N33Blocks.DataS23Rp
import PIQEC.Lower.N33Blocks.DataWUQ

namespace PIQEC.Lower.N33
open PIQEC.Lower PIQEC.Lower.ThreeCopy

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
lemma hScalarFM_chk : checkScalarFMB 33 DF FInt = true := by decide

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3200000 in
lemma hMza_chk : checkMzaB 33 DF roundDen mzaDen FInt lamNum mzaNum = true := by decide

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
lemma hL3Fac_chk : checkL3FacB 33 dDen dNum fL3Z gL3Z = true := by decide

lemma hConst_pos : 0 < roundDen ∧ y0Num < 0 ∧ 0 < DW ∧ 0 < DU ∧ kQU * roundDen = DU := by decide

lemma hlam_nnZ : allFin (fun i : Fin 102 => decide (0 ≤ lamNum i)) = true := by decide

lemma hW_suppZ (a b : Fin 34) (J2 : Fin 100)
    (hnv : ¬ (IsValidPair3 33 J2.1 a.1 ∧ IsValidPair3 33 J2.1 b.1)) : wNum a b J2 = 0 := by
  have hf : (isValidPair3B 33 J2.1 a.1 && isValidPair3B 33 J2.1 b.1) = false := by
    cases ha : isValidPair3B 33 J2.1 a.1 <;> cases hb : isValidPair3B 33 J2.1 b.1 <;> simp
    exact hnv ⟨(isValidPair3B_eq_true_iff _ _ _).mp ha, (isValidPair3B_eq_true_iff _ _ _).mp hb⟩
  unfold wNum; split_ifs
  · unfold vecAt; simp [hf]
  · rfl

lemma hU_suppZ (a b : Fin 34) (J2 : Fin 100)
    (hnv : ¬ (IsValidPair3 33 J2.1 a.1 ∧ IsValidPair3 33 J2.1 b.1)) : uNum a b J2 = 0 := by
  have hf : (isValidPair3B 33 J2.1 a.1 && isValidPair3B 33 J2.1 b.1) = false := by
    cases ha : isValidPair3B 33 J2.1 a.1 <;> cases hb : isValidPair3B 33 J2.1 b.1 <;> simp
    exact hnv ⟨(isValidPair3B_eq_true_iff _ _ _).mp ha, (isValidPair3B_eq_true_iff _ _ _).mp hb⟩
  unfold uNum; split_ifs
  · unfold vecAt; simp [hf]
  · rfl

lemma hQ_suppZ (J2 : Fin 100) (a b : Fin 34)
    (hnv : ¬ (IsValidPair3 33 J2.1 a.1 ∧ IsValidPair3 33 J2.1 b.1)) : qNum J2 a b = 0 := by
  have hf : (isValidPair3B 33 J2.1 a.1 && isValidPair3B 33 J2.1 b.1) = false := by
    cases ha : isValidPair3B 33 J2.1 a.1 <;> cases hb : isValidPair3B 33 J2.1 b.1 <;> simp
    exact hnv ⟨(isValidPair3B_eq_true_iff _ _ _).mp ha, (isValidPair3B_eq_true_iff _ _ _).mp hb⟩
  unfold qNum; split_ifs
  · unfold matAt; simp [hf]
  · rfl

end PIQEC.Lower.N33
