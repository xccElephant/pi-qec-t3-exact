import PIQEC.Lower.N34Blocks.Scalar
import PIQEC.Lower.N34Blocks.S23Rp0
import PIQEC.Lower.N34Blocks.S23Rp1
import PIQEC.Lower.N34Blocks.S23Rp2
import PIQEC.Lower.N34Blocks.S23Rp3
import PIQEC.Lower.N34Blocks.S23Rp4
import PIQEC.Lower.N34Blocks.PolyEq13_0
import PIQEC.Lower.N34Blocks.PolyEq13_1
import PIQEC.Lower.N34Blocks.PolyEq13_2
import PIQEC.Lower.N34Blocks.PolyEq13_3
import PIQEC.Lower.N34Blocks.PolyPPT_0
import PIQEC.Lower.N34Blocks.PolyPPT_1
import PIQEC.Lower.N34Blocks.PolyPPT_2
import PIQEC.Lower.N34Blocks.PolyPPT_3
import PIQEC.Lower.N34Blocks.PolyPPT_4
import PIQEC.Lower.N34Blocks.PolyPPT_5
import PIQEC.Lower.N34Blocks.PolyPPT_6
import PIQEC.Lower.N34Blocks.PolyPPT_7
import PIQEC.Lower.N34Blocks.PolyPPT_8
import PIQEC.Lower.N34Blocks.PolyPPT_9
import PIQEC.Lower.N34Blocks.PolyPPT_10
import PIQEC.Lower.N34Blocks.PolyPPT_11
import PIQEC.Lower.N34Blocks.Stat0
import PIQEC.Lower.N34Blocks.Stat1
import PIQEC.Lower.N34Blocks.Stat2
import PIQEC.Lower.N34Blocks.Stat3
import PIQEC.Lower.N34Blocks.Stat4
import PIQEC.Lower.N34Blocks.Stat5
import PIQEC.Lower.N34Blocks.Stat6
import PIQEC.Lower.N34Blocks.Stat7
import PIQEC.Lower.N34Blocks.Stat8
import PIQEC.Lower.N34Blocks.Stat9
import PIQEC.Lower.N34Blocks.PsdQ0
import PIQEC.Lower.N34Blocks.PsdQ1
import PIQEC.Lower.N34Blocks.PsdQ2
import PIQEC.Lower.N34Blocks.PsdQ3
import PIQEC.Lower.N34Blocks.PsdQ4
import PIQEC.Lower.N34Blocks.PsdS0
import PIQEC.Lower.N34Blocks.PsdS1
import PIQEC.Lower.N34Blocks.PsdS2
import PIQEC.Lower.N34Blocks.PsdS3
import PIQEC.Lower.N34Blocks.PsdS4

/-! Exact 3-copy `SU(2)` + PPT dual infeasibility certificate for `n = 34, t = 3`. -/

namespace PIQEC.Lower.N34
open PIQEC.Lower PIQEC.Lower.ThreeCopy

private lemma mem_valid_J2 : ∀ J2 : Fin 103, J2.1 % 2 = 0 → J2.1 ∈ [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62, 64, 66, 68, 70, 72, 74, 76, 78, 80, 82, 84, 86, 88, 90, 92, 94, 96, 98, 100, 102] := by decide

private lemma hS23Rp_all (J2 : Fin 103) (hpar : J2.1 % 2 = 0) :
    checkS23RpBlockB 34 J2 (dDen J2) (dNum J2) (s23Den J2) (s23Num J2) (rpDen J2) (rpNum J2) = true := by
  have hmem := mem_valid_J2 J2 hpar
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ
  · have hEq : J2 = ⟨0, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_0
  · have hEq : J2 = ⟨2, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_2
  · have hEq : J2 = ⟨4, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_4
  · have hEq : J2 = ⟨6, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_6
  · have hEq : J2 = ⟨8, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_8
  · have hEq : J2 = ⟨10, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_10
  · have hEq : J2 = ⟨12, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_12
  · have hEq : J2 = ⟨14, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_14
  · have hEq : J2 = ⟨16, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_16
  · have hEq : J2 = ⟨18, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_18
  · have hEq : J2 = ⟨20, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_20
  · have hEq : J2 = ⟨22, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_22
  · have hEq : J2 = ⟨24, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_24
  · have hEq : J2 = ⟨26, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_26
  · have hEq : J2 = ⟨28, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_28
  · have hEq : J2 = ⟨30, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_30
  · have hEq : J2 = ⟨32, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_32
  · have hEq : J2 = ⟨34, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_34
  · have hEq : J2 = ⟨36, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_36
  · have hEq : J2 = ⟨38, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_38
  · have hEq : J2 = ⟨40, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_40
  · have hEq : J2 = ⟨42, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_42
  · have hEq : J2 = ⟨44, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_44
  · have hEq : J2 = ⟨46, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_46
  · have hEq : J2 = ⟨48, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_48
  · have hEq : J2 = ⟨50, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_50
  · have hEq : J2 = ⟨52, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_52
  · have hEq : J2 = ⟨54, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_54
  · have hEq : J2 = ⟨56, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_56
  · have hEq : J2 = ⟨58, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_58
  · have hEq : J2 = ⟨60, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_60
  · have hEq : J2 = ⟨62, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_62
  · have hEq : J2 = ⟨64, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_64
  · have hEq : J2 = ⟨66, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_66
  · have hEq : J2 = ⟨68, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_68
  · have hEq : J2 = ⟨70, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_70
  · have hEq : J2 = ⟨72, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_72
  · have hEq : J2 = ⟨74, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_74
  · have hEq : J2 = ⟨76, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_76
  · have hEq : J2 = ⟨78, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_78
  · have hEq : J2 = ⟨80, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_80
  · have hEq : J2 = ⟨82, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_82
  · have hEq : J2 = ⟨84, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_84
  · have hEq : J2 = ⟨86, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_86
  · have hEq : J2 = ⟨88, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_88
  · have hEq : J2 = ⟨90, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_90
  · have hEq : J2 = ⟨92, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_92
  · have hEq : J2 = ⟨94, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_94
  · have hEq : J2 = ⟨96, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_96
  · have hEq : J2 = ⟨98, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_98
  · have hEq : J2 = ⟨100, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_100
  · have hEq : J2 = ⟨102, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_102

private lemma hQ_symm_par_all (J2 : Fin 103) (hpar : J2.1 % 2 = 0) :
    allFin (fun a : Fin 35 => allFin (fun b : Fin 35 =>
      (qNum J2 a b == qNum J2 b a) && (if a.1 % 2 != b.1 % 2 then qNum J2 a b == 0 else true))) = true := by
  have hmem := mem_valid_J2 J2 hpar
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ
  · have hEq : J2 = ⟨0, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_0
  · have hEq : J2 = ⟨2, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_2
  · have hEq : J2 = ⟨4, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_4
  · have hEq : J2 = ⟨6, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_6
  · have hEq : J2 = ⟨8, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_8
  · have hEq : J2 = ⟨10, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_10
  · have hEq : J2 = ⟨12, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_12
  · have hEq : J2 = ⟨14, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_14
  · have hEq : J2 = ⟨16, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_16
  · have hEq : J2 = ⟨18, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_18
  · have hEq : J2 = ⟨20, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_20
  · have hEq : J2 = ⟨22, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_22
  · have hEq : J2 = ⟨24, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_24
  · have hEq : J2 = ⟨26, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_26
  · have hEq : J2 = ⟨28, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_28
  · have hEq : J2 = ⟨30, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_30
  · have hEq : J2 = ⟨32, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_32
  · have hEq : J2 = ⟨34, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_34
  · have hEq : J2 = ⟨36, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_36
  · have hEq : J2 = ⟨38, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_38
  · have hEq : J2 = ⟨40, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_40
  · have hEq : J2 = ⟨42, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_42
  · have hEq : J2 = ⟨44, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_44
  · have hEq : J2 = ⟨46, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_46
  · have hEq : J2 = ⟨48, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_48
  · have hEq : J2 = ⟨50, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_50
  · have hEq : J2 = ⟨52, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_52
  · have hEq : J2 = ⟨54, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_54
  · have hEq : J2 = ⟨56, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_56
  · have hEq : J2 = ⟨58, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_58
  · have hEq : J2 = ⟨60, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_60
  · have hEq : J2 = ⟨62, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_62
  · have hEq : J2 = ⟨64, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_64
  · have hEq : J2 = ⟨66, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_66
  · have hEq : J2 = ⟨68, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_68
  · have hEq : J2 = ⟨70, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_70
  · have hEq : J2 = ⟨72, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_72
  · have hEq : J2 = ⟨74, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_74
  · have hEq : J2 = ⟨76, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_76
  · have hEq : J2 = ⟨78, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_78
  · have hEq : J2 = ⟨80, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_80
  · have hEq : J2 = ⟨82, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_82
  · have hEq : J2 = ⟨84, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_84
  · have hEq : J2 = ⟨86, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_86
  · have hEq : J2 = ⟨88, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_88
  · have hEq : J2 = ⟨90, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_90
  · have hEq : J2 = ⟨92, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_92
  · have hEq : J2 = ⟨94, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_94
  · have hEq : J2 = ⟨96, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_96
  · have hEq : J2 = ⟨98, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_98
  · have hEq : J2 = ⟨100, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_100
  · have hEq : J2 = ⟨102, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_102

private lemma hQ_symm_all (J2 : Fin 103) (a b : Fin 35) : qNum J2 a b = qNum J2 b a := by
  by_cases hpar : J2.1 % 2 = 0
  · have h1 := allFin_true (allFin_true (hQ_symm_par_all J2 hpar) a) b
    simp only [Bool.and_eq_true, beq_iff_eq] at h1; exact h1.1
  · unfold qNum; simp [hpar]

private lemma hQ_par_all (J2 : Fin 103) (a b : Fin 35) (hne : a.1 % 2 ≠ b.1 % 2) : qNum J2 a b = 0 := by
  by_cases hpar : J2.1 % 2 = 0
  · have h1 := allFin_true (allFin_true (hQ_symm_par_all J2 hpar) a) b
    simp only [Bool.and_eq_true] at h1
    have hb : (a.1 % 2 != b.1 % 2) = true := by simp [hne]
    have h2 := h1.2; simp only [hb, ↓reduceIte, beq_iff_eq] at h2; exact h2
  · unfold qNum; simp [hpar]

private lemma mem_finN : ∀ x : Fin 35, x.1 ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34] := by decide

private def lsEq13 (a b : Fin 35) : List (Fin 35) :=
  if 0 ≤ (wIdxArr.getD a.1 []).getD b.1 (-1) then
    (List.finRange 35).filter (fun l => decide (a.1 ≤ b.1 + l.1 ∧ b.1 ≤ a.1 + l.1 ∧ l.1 ≤ a.1 + b.1 ∧ l.1 ≤ 6))
  else []

private lemma hlsEq13_le (a b l : Fin 35) (hl : l ∈ lsEq13 a b) : l.1 ≤ 6 := by
  unfold lsEq13 at hl; split_ifs at hl
  · simp only [List.mem_filter, decide_eq_true_eq] at hl; exact hl.2.2.2.2
  · simp at hl

private lemma hW_chk_a0 (b : Fin 35) (hact : 0 ≤ (wIdxArr.getD 0 []).getD b.1 (-1)) : checkPolyL3LinB 34 b ⟨0, by decide⟩ fL3Z gL3Z (lsEq13 ⟨0, by decide⟩ b) (wNum ⟨0, by decide⟩ b) = true := by
  have hmemB : ∀ y : Fin 35, 0 ≤ (wIdxArr.getD 0 []).getD y.1 (-1) → y.1 ∈ [0, 2, 5, 6] := by decide
  have hmem := hmemB b hact; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb
  · have hbe : b = ⟨0, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨0, by decide⟩ ⟨0, by decide⟩ = [⟨0, by decide⟩] from by decide]; exact hEq13_0_0
  · have hbe : b = ⟨2, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨0, by decide⟩ ⟨2, by decide⟩ = [⟨2, by decide⟩] from by decide]; exact hEq13_0_2
  · have hbe : b = ⟨5, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨0, by decide⟩ ⟨5, by decide⟩ = [⟨5, by decide⟩] from by decide]; exact hEq13_0_5
  · have hbe : b = ⟨6, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨0, by decide⟩ ⟨6, by decide⟩ = [⟨6, by decide⟩] from by decide]; exact hEq13_0_6
private lemma hW_chk_a1 (b : Fin 35) (hact : 0 ≤ (wIdxArr.getD 1 []).getD b.1 (-1)) : checkPolyL3LinB 34 b ⟨1, by decide⟩ fL3Z gL3Z (lsEq13 ⟨1, by decide⟩ b) (wNum ⟨1, by decide⟩ b) = true := by
  have hmemB : ∀ y : Fin 35, 0 ≤ (wIdxArr.getD 1 []).getD y.1 (-1) → y.1 ∈ [0, 2, 4, 6] := by decide
  have hmem := hmemB b hact; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb
  · have hbe : b = ⟨0, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨1, by decide⟩ ⟨0, by decide⟩ = [⟨1, by decide⟩] from by decide]; exact hEq13_1_0
  · have hbe : b = ⟨2, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨1, by decide⟩ ⟨2, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩] from by decide]; exact hEq13_1_2
  · have hbe : b = ⟨4, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨1, by decide⟩ ⟨4, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩] from by decide]; exact hEq13_1_4
  · have hbe : b = ⟨6, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨1, by decide⟩ ⟨6, by decide⟩ = [⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_1_6
private lemma hW_chk_a2 (b : Fin 35) (hact : 0 ≤ (wIdxArr.getD 2 []).getD b.1 (-1)) : checkPolyL3LinB 34 b ⟨2, by decide⟩ fL3Z gL3Z (lsEq13 ⟨2, by decide⟩ b) (wNum ⟨2, by decide⟩ b) = true := by
  have hmemB : ∀ y : Fin 35, 0 ≤ (wIdxArr.getD 2 []).getD y.1 (-1) → y.1 ∈ [1, 2, 3, 4, 5, 6, 7, 8] := by decide
  have hmem := hmemB b hact; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨1, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨2, by decide⟩ ⟨1, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩] from by decide]; exact hEq13_2_1
  · have hbe : b = ⟨2, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨2, by decide⟩ ⟨2, by decide⟩ = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩] from by decide]; exact hEq13_2_2
  · have hbe : b = ⟨3, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨2, by decide⟩ ⟨3, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩] from by decide]; exact hEq13_2_3
  · have hbe : b = ⟨4, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨2, by decide⟩ ⟨4, by decide⟩ = [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_2_4
  · have hbe : b = ⟨5, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨2, by decide⟩ ⟨5, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_2_5
  · have hbe : b = ⟨6, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨2, by decide⟩ ⟨6, by decide⟩ = [⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_2_6
  · have hbe : b = ⟨7, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨2, by decide⟩ ⟨7, by decide⟩ = [⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_2_7
  · have hbe : b = ⟨8, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨2, by decide⟩ ⟨8, by decide⟩ = [⟨6, by decide⟩] from by decide]; exact hEq13_2_8
private lemma hW_chk_a3 (b : Fin 35) (hact : 0 ≤ (wIdxArr.getD 3 []).getD b.1 (-1)) : checkPolyL3LinB 34 b ⟨3, by decide⟩ fL3Z gL3Z (lsEq13 ⟨3, by decide⟩ b) (wNum ⟨3, by decide⟩ b) = true := by
  have hmemB : ∀ y : Fin 35, 0 ≤ (wIdxArr.getD 3 []).getD y.1 (-1) → y.1 ∈ [0, 2, 4, 6] := by decide
  have hmem := hmemB b hact; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb
  · have hbe : b = ⟨0, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨3, by decide⟩ ⟨0, by decide⟩ = [⟨3, by decide⟩] from by decide]; exact hEq13_3_0
  · have hbe : b = ⟨2, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨3, by decide⟩ ⟨2, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩] from by decide]; exact hEq13_3_2
  · have hbe : b = ⟨4, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨3, by decide⟩ ⟨4, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_3_4
  · have hbe : b = ⟨6, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨3, by decide⟩ ⟨6, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_3_6
private lemma hW_chk_a4 (b : Fin 35) (hact : 0 ≤ (wIdxArr.getD 4 []).getD b.1 (-1)) : checkPolyL3LinB 34 b ⟨4, by decide⟩ fL3Z gL3Z (lsEq13 ⟨4, by decide⟩ b) (wNum ⟨4, by decide⟩ b) = true := by
  have hmemB : ∀ y : Fin 35, 0 ≤ (wIdxArr.getD 4 []).getD y.1 (-1) → y.1 ∈ [0, 1, 2, 4, 5, 6, 7, 8, 9, 10] := by decide
  have hmem := hmemB b hact; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨0, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨4, by decide⟩ ⟨0, by decide⟩ = [⟨4, by decide⟩] from by decide]; exact hEq13_4_0
  · have hbe : b = ⟨1, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨4, by decide⟩ ⟨1, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩] from by decide]; exact hEq13_4_1
  · have hbe : b = ⟨2, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨4, by decide⟩ ⟨2, by decide⟩ = [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_4_2
  · have hbe : b = ⟨4, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨4, by decide⟩ ⟨4, by decide⟩ = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_4_4
  · have hbe : b = ⟨5, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨4, by decide⟩ ⟨5, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_4_5
  · have hbe : b = ⟨6, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨4, by decide⟩ ⟨6, by decide⟩ = [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_4_6
  · have hbe : b = ⟨7, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨4, by decide⟩ ⟨7, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_4_7
  · have hbe : b = ⟨8, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨4, by decide⟩ ⟨8, by decide⟩ = [⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_4_8
  · have hbe : b = ⟨9, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨4, by decide⟩ ⟨9, by decide⟩ = [⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_4_9
  · have hbe : b = ⟨10, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨4, by decide⟩ ⟨10, by decide⟩ = [⟨6, by decide⟩] from by decide]; exact hEq13_4_10
private lemma hW_chk_a5 (b : Fin 35) (hact : 0 ≤ (wIdxArr.getD 5 []).getD b.1 (-1)) : checkPolyL3LinB 34 b ⟨5, by decide⟩ fL3Z gL3Z (lsEq13 ⟨5, by decide⟩ b) (wNum ⟨5, by decide⟩ b) = true := by
  have hmemB : ∀ y : Fin 35, 0 ≤ (wIdxArr.getD 5 []).getD y.1 (-1) → y.1 ∈ [2, 4, 6, 8] := by decide
  have hmem := hmemB b hact; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb
  · have hbe : b = ⟨2, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨5, by decide⟩ ⟨2, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_5_2
  · have hbe : b = ⟨4, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨5, by decide⟩ ⟨4, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_5_4
  · have hbe : b = ⟨6, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨5, by decide⟩ ⟨6, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_5_6
  · have hbe : b = ⟨8, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨5, by decide⟩ ⟨8, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_5_8
private lemma hW_chk_a6 (b : Fin 35) (hact : 0 ≤ (wIdxArr.getD 6 []).getD b.1 (-1)) : checkPolyL3LinB 34 b ⟨6, by decide⟩ fL3Z gL3Z (lsEq13 ⟨6, by decide⟩ b) (wNum ⟨6, by decide⟩ b) = true := by
  have hmemB : ∀ y : Fin 35, 0 ≤ (wIdxArr.getD 6 []).getD y.1 (-1) → y.1 ∈ [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] := by decide
  have hmem := hmemB b hact; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨1, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨6, by decide⟩ ⟨1, by decide⟩ = [⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_6_1
  · have hbe : b = ⟨2, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨6, by decide⟩ ⟨2, by decide⟩ = [⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_6_2
  · have hbe : b = ⟨3, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨6, by decide⟩ ⟨3, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_6_3
  · have hbe : b = ⟨4, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨6, by decide⟩ ⟨4, by decide⟩ = [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_6_4
  · have hbe : b = ⟨5, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨6, by decide⟩ ⟨5, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_6_5
  · have hbe : b = ⟨6, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨6, by decide⟩ ⟨6, by decide⟩ = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_6_6
  · have hbe : b = ⟨7, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨6, by decide⟩ ⟨7, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_6_7
  · have hbe : b = ⟨8, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨6, by decide⟩ ⟨8, by decide⟩ = [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_6_8
  · have hbe : b = ⟨9, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨6, by decide⟩ ⟨9, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_6_9
  · have hbe : b = ⟨10, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨6, by decide⟩ ⟨10, by decide⟩ = [⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_6_10
  · have hbe : b = ⟨11, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨6, by decide⟩ ⟨11, by decide⟩ = [⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_6_11
private lemma hW_chk_a7 (b : Fin 35) (hact : 0 ≤ (wIdxArr.getD 7 []).getD b.1 (-1)) : checkPolyL3LinB 34 b ⟨7, by decide⟩ fL3Z gL3Z (lsEq13 ⟨7, by decide⟩ b) (wNum ⟨7, by decide⟩ b) = true := by
  have hmemB : ∀ y : Fin 35, 0 ≤ (wIdxArr.getD 7 []).getD y.1 (-1) → y.1 ∈ [2, 4, 6, 8, 10, 12] := by decide
  have hmem := hmemB b hact; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨2, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨7, by decide⟩ ⟨2, by decide⟩ = [⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_7_2
  · have hbe : b = ⟨4, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨7, by decide⟩ ⟨4, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_7_4
  · have hbe : b = ⟨6, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨7, by decide⟩ ⟨6, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_7_6
  · have hbe : b = ⟨8, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨7, by decide⟩ ⟨8, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_7_8
  · have hbe : b = ⟨10, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨7, by decide⟩ ⟨10, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_7_10
  · have hbe : b = ⟨12, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨7, by decide⟩ ⟨12, by decide⟩ = [⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_7_12
private lemma hW_chk_a8 (b : Fin 35) (hact : 0 ≤ (wIdxArr.getD 8 []).getD b.1 (-1)) : checkPolyL3LinB 34 b ⟨8, by decide⟩ fL3Z gL3Z (lsEq13 ⟨8, by decide⟩ b) (wNum ⟨8, by decide⟩ b) = true := by
  have hmemB : ∀ y : Fin 35, 0 ≤ (wIdxArr.getD 8 []).getD y.1 (-1) → y.1 ∈ [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] := by decide
  have hmem := hmemB b hact; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨3, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨8, by decide⟩ ⟨3, by decide⟩ = [⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_8_3
  · have hbe : b = ⟨4, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨8, by decide⟩ ⟨4, by decide⟩ = [⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_8_4
  · have hbe : b = ⟨5, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨8, by decide⟩ ⟨5, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_8_5
  · have hbe : b = ⟨6, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨8, by decide⟩ ⟨6, by decide⟩ = [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_8_6
  · have hbe : b = ⟨7, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨8, by decide⟩ ⟨7, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_8_7
  · have hbe : b = ⟨8, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨8, by decide⟩ ⟨8, by decide⟩ = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_8_8
  · have hbe : b = ⟨9, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨8, by decide⟩ ⟨9, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_8_9
  · have hbe : b = ⟨10, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨8, by decide⟩ ⟨10, by decide⟩ = [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_8_10
  · have hbe : b = ⟨11, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨8, by decide⟩ ⟨11, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_8_11
  · have hbe : b = ⟨12, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨8, by decide⟩ ⟨12, by decide⟩ = [⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_8_12
  · have hbe : b = ⟨13, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨8, by decide⟩ ⟨13, by decide⟩ = [⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_8_13
private lemma hW_chk_a9 (b : Fin 35) (hact : 0 ≤ (wIdxArr.getD 9 []).getD b.1 (-1)) : checkPolyL3LinB 34 b ⟨9, by decide⟩ fL3Z gL3Z (lsEq13 ⟨9, by decide⟩ b) (wNum ⟨9, by decide⟩ b) = true := by
  have hmemB : ∀ y : Fin 35, 0 ≤ (wIdxArr.getD 9 []).getD y.1 (-1) → y.1 ∈ [4, 6, 8, 10, 12, 14] := by decide
  have hmem := hmemB b hact; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨4, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨9, by decide⟩ ⟨4, by decide⟩ = [⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_9_4
  · have hbe : b = ⟨6, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨9, by decide⟩ ⟨6, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_9_6
  · have hbe : b = ⟨8, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨9, by decide⟩ ⟨8, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_9_8
  · have hbe : b = ⟨10, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨9, by decide⟩ ⟨10, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_9_10
  · have hbe : b = ⟨12, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨9, by decide⟩ ⟨12, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_9_12
  · have hbe : b = ⟨14, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨9, by decide⟩ ⟨14, by decide⟩ = [⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_9_14
private lemma hW_chk_a10 (b : Fin 35) (hact : 0 ≤ (wIdxArr.getD 10 []).getD b.1 (-1)) : checkPolyL3LinB 34 b ⟨10, by decide⟩ fL3Z gL3Z (lsEq13 ⟨10, by decide⟩ b) (wNum ⟨10, by decide⟩ b) = true := by
  have hmemB : ∀ y : Fin 35, 0 ≤ (wIdxArr.getD 10 []).getD y.1 (-1) → y.1 ∈ [5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16] := by decide
  have hmem := hmemB b hact; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨5, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨10, by decide⟩ ⟨5, by decide⟩ = [⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_10_5
  · have hbe : b = ⟨6, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨10, by decide⟩ ⟨6, by decide⟩ = [⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_10_6
  · have hbe : b = ⟨7, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨10, by decide⟩ ⟨7, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_10_7
  · have hbe : b = ⟨8, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨10, by decide⟩ ⟨8, by decide⟩ = [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_10_8
  · have hbe : b = ⟨9, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨10, by decide⟩ ⟨9, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_10_9
  · have hbe : b = ⟨10, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨10, by decide⟩ ⟨10, by decide⟩ = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_10_10
  · have hbe : b = ⟨11, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨10, by decide⟩ ⟨11, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_10_11
  · have hbe : b = ⟨12, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨10, by decide⟩ ⟨12, by decide⟩ = [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_10_12
  · have hbe : b = ⟨13, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨10, by decide⟩ ⟨13, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_10_13
  · have hbe : b = ⟨15, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨10, by decide⟩ ⟨15, by decide⟩ = [⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_10_15
  · have hbe : b = ⟨16, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨10, by decide⟩ ⟨16, by decide⟩ = [⟨6, by decide⟩] from by decide]; exact hEq13_10_16
private lemma hW_chk_a11 (b : Fin 35) (hact : 0 ≤ (wIdxArr.getD 11 []).getD b.1 (-1)) : checkPolyL3LinB 34 b ⟨11, by decide⟩ fL3Z gL3Z (lsEq13 ⟨11, by decide⟩ b) (wNum ⟨11, by decide⟩ b) = true := by
  have hmemB : ∀ y : Fin 35, 0 ≤ (wIdxArr.getD 11 []).getD y.1 (-1) → y.1 ∈ [6, 8, 10, 12, 14, 16] := by decide
  have hmem := hmemB b hact; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨6, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨11, by decide⟩ ⟨6, by decide⟩ = [⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_11_6
  · have hbe : b = ⟨8, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨11, by decide⟩ ⟨8, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_11_8
  · have hbe : b = ⟨10, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨11, by decide⟩ ⟨10, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_11_10
  · have hbe : b = ⟨12, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨11, by decide⟩ ⟨12, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_11_12
  · have hbe : b = ⟨14, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨11, by decide⟩ ⟨14, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_11_14
  · have hbe : b = ⟨16, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨11, by decide⟩ ⟨16, by decide⟩ = [⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_11_16
private lemma hW_chk_a12 (b : Fin 35) (hact : 0 ≤ (wIdxArr.getD 12 []).getD b.1 (-1)) : checkPolyL3LinB 34 b ⟨12, by decide⟩ fL3Z gL3Z (lsEq13 ⟨12, by decide⟩ b) (wNum ⟨12, by decide⟩ b) = true := by
  have hmemB : ∀ y : Fin 35, 0 ≤ (wIdxArr.getD 12 []).getD y.1 (-1) → y.1 ∈ [6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18] := by decide
  have hmem := hmemB b hact; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨6, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨12, by decide⟩ ⟨6, by decide⟩ = [⟨6, by decide⟩] from by decide]; exact hEq13_12_6
  · have hbe : b = ⟨7, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨12, by decide⟩ ⟨7, by decide⟩ = [⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_12_7
  · have hbe : b = ⟨8, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨12, by decide⟩ ⟨8, by decide⟩ = [⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_12_8
  · have hbe : b = ⟨9, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨12, by decide⟩ ⟨9, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_12_9
  · have hbe : b = ⟨10, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨12, by decide⟩ ⟨10, by decide⟩ = [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_12_10
  · have hbe : b = ⟨11, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨12, by decide⟩ ⟨11, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_12_11
  · have hbe : b = ⟨12, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨12, by decide⟩ ⟨12, by decide⟩ = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_12_12
  · have hbe : b = ⟨13, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨12, by decide⟩ ⟨13, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_12_13
  · have hbe : b = ⟨14, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨12, by decide⟩ ⟨14, by decide⟩ = [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_12_14
  · have hbe : b = ⟨15, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨12, by decide⟩ ⟨15, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_12_15
  · have hbe : b = ⟨16, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨12, by decide⟩ ⟨16, by decide⟩ = [⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_12_16
  · have hbe : b = ⟨17, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨12, by decide⟩ ⟨17, by decide⟩ = [⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_12_17
  · have hbe : b = ⟨18, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨12, by decide⟩ ⟨18, by decide⟩ = [⟨6, by decide⟩] from by decide]; exact hEq13_12_18
private lemma hW_chk_a13 (b : Fin 35) (hact : 0 ≤ (wIdxArr.getD 13 []).getD b.1 (-1)) : checkPolyL3LinB 34 b ⟨13, by decide⟩ fL3Z gL3Z (lsEq13 ⟨13, by decide⟩ b) (wNum ⟨13, by decide⟩ b) = true := by
  have hmemB : ∀ y : Fin 35, 0 ≤ (wIdxArr.getD 13 []).getD y.1 (-1) → y.1 ∈ [8, 10, 12, 14, 16, 18] := by decide
  have hmem := hmemB b hact; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨8, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨13, by decide⟩ ⟨8, by decide⟩ = [⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_13_8
  · have hbe : b = ⟨10, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨13, by decide⟩ ⟨10, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_13_10
  · have hbe : b = ⟨12, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨13, by decide⟩ ⟨12, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_13_12
  · have hbe : b = ⟨14, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨13, by decide⟩ ⟨14, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_13_14
  · have hbe : b = ⟨16, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨13, by decide⟩ ⟨16, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_13_16
  · have hbe : b = ⟨18, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨13, by decide⟩ ⟨18, by decide⟩ = [⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_13_18
private lemma hW_chk_a14 (b : Fin 35) (hact : 0 ≤ (wIdxArr.getD 14 []).getD b.1 (-1)) : checkPolyL3LinB 34 b ⟨14, by decide⟩ fL3Z gL3Z (lsEq13 ⟨14, by decide⟩ b) (wNum ⟨14, by decide⟩ b) = true := by
  have hmemB : ∀ y : Fin 35, 0 ≤ (wIdxArr.getD 14 []).getD y.1 (-1) → y.1 ∈ [8, 10, 11, 12, 13, 14, 15, 16, 17, 19, 20] := by decide
  have hmem := hmemB b hact; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨8, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨14, by decide⟩ ⟨8, by decide⟩ = [⟨6, by decide⟩] from by decide]; exact hEq13_14_8
  · have hbe : b = ⟨10, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨14, by decide⟩ ⟨10, by decide⟩ = [⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_14_10
  · have hbe : b = ⟨11, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨14, by decide⟩ ⟨11, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_14_11
  · have hbe : b = ⟨12, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨14, by decide⟩ ⟨12, by decide⟩ = [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_14_12
  · have hbe : b = ⟨13, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨14, by decide⟩ ⟨13, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_14_13
  · have hbe : b = ⟨14, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨14, by decide⟩ ⟨14, by decide⟩ = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_14_14
  · have hbe : b = ⟨15, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨14, by decide⟩ ⟨15, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_14_15
  · have hbe : b = ⟨16, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨14, by decide⟩ ⟨16, by decide⟩ = [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_14_16
  · have hbe : b = ⟨17, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨14, by decide⟩ ⟨17, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_14_17
  · have hbe : b = ⟨19, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨14, by decide⟩ ⟨19, by decide⟩ = [⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_14_19
  · have hbe : b = ⟨20, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨14, by decide⟩ ⟨20, by decide⟩ = [⟨6, by decide⟩] from by decide]; exact hEq13_14_20
private lemma hW_chk_a15 (b : Fin 35) (hact : 0 ≤ (wIdxArr.getD 15 []).getD b.1 (-1)) : checkPolyL3LinB 34 b ⟨15, by decide⟩ fL3Z gL3Z (lsEq13 ⟨15, by decide⟩ b) (wNum ⟨15, by decide⟩ b) = true := by
  have hmemB : ∀ y : Fin 35, 0 ≤ (wIdxArr.getD 15 []).getD y.1 (-1) → y.1 ∈ [10, 12, 14, 16, 18] := by decide
  have hmem := hmemB b hact; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb
  · have hbe : b = ⟨10, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨15, by decide⟩ ⟨10, by decide⟩ = [⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_15_10
  · have hbe : b = ⟨12, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨15, by decide⟩ ⟨12, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_15_12
  · have hbe : b = ⟨14, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨15, by decide⟩ ⟨14, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_15_14
  · have hbe : b = ⟨16, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨15, by decide⟩ ⟨16, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_15_16
  · have hbe : b = ⟨18, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨15, by decide⟩ ⟨18, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_15_18
private lemma hW_chk_a16 (b : Fin 35) (hact : 0 ≤ (wIdxArr.getD 16 []).getD b.1 (-1)) : checkPolyL3LinB 34 b ⟨16, by decide⟩ fL3Z gL3Z (lsEq13 ⟨16, by decide⟩ b) (wNum ⟨16, by decide⟩ b) = true := by
  have hmemB : ∀ y : Fin 35, 0 ≤ (wIdxArr.getD 16 []).getD y.1 (-1) → y.1 ∈ [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21] := by decide
  have hmem := hmemB b hact; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨11, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨16, by decide⟩ ⟨11, by decide⟩ = [⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_16_11
  · have hbe : b = ⟨12, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨16, by decide⟩ ⟨12, by decide⟩ = [⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_16_12
  · have hbe : b = ⟨13, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨16, by decide⟩ ⟨13, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_16_13
  · have hbe : b = ⟨14, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨16, by decide⟩ ⟨14, by decide⟩ = [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_16_14
  · have hbe : b = ⟨15, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨16, by decide⟩ ⟨15, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_16_15
  · have hbe : b = ⟨16, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨16, by decide⟩ ⟨16, by decide⟩ = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_16_16
  · have hbe : b = ⟨17, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨16, by decide⟩ ⟨17, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_16_17
  · have hbe : b = ⟨18, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨16, by decide⟩ ⟨18, by decide⟩ = [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_16_18
  · have hbe : b = ⟨19, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨16, by decide⟩ ⟨19, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_16_19
  · have hbe : b = ⟨20, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨16, by decide⟩ ⟨20, by decide⟩ = [⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_16_20
  · have hbe : b = ⟨21, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨16, by decide⟩ ⟨21, by decide⟩ = [⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_16_21
private lemma hW_chk_a17 (b : Fin 35) (hact : 0 ≤ (wIdxArr.getD 17 []).getD b.1 (-1)) : checkPolyL3LinB 34 b ⟨17, by decide⟩ fL3Z gL3Z (lsEq13 ⟨17, by decide⟩ b) (wNum ⟨17, by decide⟩ b) = true := by
  have hmemB : ∀ y : Fin 35, 0 ≤ (wIdxArr.getD 17 []).getD y.1 (-1) → y.1 ∈ [12, 14, 16, 18, 20] := by decide
  have hmem := hmemB b hact; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb
  · have hbe : b = ⟨12, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨17, by decide⟩ ⟨12, by decide⟩ = [⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_17_12
  · have hbe : b = ⟨14, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨17, by decide⟩ ⟨14, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_17_14
  · have hbe : b = ⟨16, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨17, by decide⟩ ⟨16, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_17_16
  · have hbe : b = ⟨18, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨17, by decide⟩ ⟨18, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_17_18
  · have hbe : b = ⟨20, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨17, by decide⟩ ⟨20, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_17_20
private lemma hW_chk_a18 (b : Fin 35) (hact : 0 ≤ (wIdxArr.getD 18 []).getD b.1 (-1)) : checkPolyL3LinB 34 b ⟨18, by decide⟩ fL3Z gL3Z (lsEq13 ⟨18, by decide⟩ b) (wNum ⟨18, by decide⟩ b) = true := by
  have hmemB : ∀ y : Fin 35, 0 ≤ (wIdxArr.getD 18 []).getD y.1 (-1) → y.1 ∈ [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24] := by decide
  have hmem := hmemB b hact; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨13, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨18, by decide⟩ ⟨13, by decide⟩ = [⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_18_13
  · have hbe : b = ⟨14, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨18, by decide⟩ ⟨14, by decide⟩ = [⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_18_14
  · have hbe : b = ⟨15, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨18, by decide⟩ ⟨15, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_18_15
  · have hbe : b = ⟨16, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨18, by decide⟩ ⟨16, by decide⟩ = [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_18_16
  · have hbe : b = ⟨17, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨18, by decide⟩ ⟨17, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_18_17
  · have hbe : b = ⟨18, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨18, by decide⟩ ⟨18, by decide⟩ = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_18_18
  · have hbe : b = ⟨19, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨18, by decide⟩ ⟨19, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_18_19
  · have hbe : b = ⟨20, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨18, by decide⟩ ⟨20, by decide⟩ = [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_18_20
  · have hbe : b = ⟨21, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨18, by decide⟩ ⟨21, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_18_21
  · have hbe : b = ⟨22, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨18, by decide⟩ ⟨22, by decide⟩ = [⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_18_22
  · have hbe : b = ⟨23, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨18, by decide⟩ ⟨23, by decide⟩ = [⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_18_23
  · have hbe : b = ⟨24, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨18, by decide⟩ ⟨24, by decide⟩ = [⟨6, by decide⟩] from by decide]; exact hEq13_18_24
private lemma hW_chk_a19 (b : Fin 35) (hact : 0 ≤ (wIdxArr.getD 19 []).getD b.1 (-1)) : checkPolyL3LinB 34 b ⟨19, by decide⟩ fL3Z gL3Z (lsEq13 ⟨19, by decide⟩ b) (wNum ⟨19, by decide⟩ b) = true := by
  have hmemB : ∀ y : Fin 35, 0 ≤ (wIdxArr.getD 19 []).getD y.1 (-1) → y.1 ∈ [16, 18, 20, 22, 24] := by decide
  have hmem := hmemB b hact; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb
  · have hbe : b = ⟨16, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨19, by decide⟩ ⟨16, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_19_16
  · have hbe : b = ⟨18, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨19, by decide⟩ ⟨18, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_19_18
  · have hbe : b = ⟨20, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨19, by decide⟩ ⟨20, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_19_20
  · have hbe : b = ⟨22, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨19, by decide⟩ ⟨22, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_19_22
  · have hbe : b = ⟨24, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨19, by decide⟩ ⟨24, by decide⟩ = [⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_19_24
private lemma hW_chk_a20 (b : Fin 35) (hact : 0 ≤ (wIdxArr.getD 20 []).getD b.1 (-1)) : checkPolyL3LinB 34 b ⟨20, by decide⟩ fL3Z gL3Z (lsEq13 ⟨20, by decide⟩ b) (wNum ⟨20, by decide⟩ b) = true := by
  have hmemB : ∀ y : Fin 35, 0 ≤ (wIdxArr.getD 20 []).getD y.1 (-1) → y.1 ∈ [15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25] := by decide
  have hmem := hmemB b hact; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨15, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨20, by decide⟩ ⟨15, by decide⟩ = [⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_20_15
  · have hbe : b = ⟨16, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨20, by decide⟩ ⟨16, by decide⟩ = [⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_20_16
  · have hbe : b = ⟨17, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨20, by decide⟩ ⟨17, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_20_17
  · have hbe : b = ⟨18, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨20, by decide⟩ ⟨18, by decide⟩ = [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_20_18
  · have hbe : b = ⟨19, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨20, by decide⟩ ⟨19, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_20_19
  · have hbe : b = ⟨20, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨20, by decide⟩ ⟨20, by decide⟩ = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_20_20
  · have hbe : b = ⟨21, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨20, by decide⟩ ⟨21, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_20_21
  · have hbe : b = ⟨22, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨20, by decide⟩ ⟨22, by decide⟩ = [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_20_22
  · have hbe : b = ⟨23, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨20, by decide⟩ ⟨23, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_20_23
  · have hbe : b = ⟨24, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨20, by decide⟩ ⟨24, by decide⟩ = [⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_20_24
  · have hbe : b = ⟨25, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨20, by decide⟩ ⟨25, by decide⟩ = [⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_20_25
private lemma hW_chk_a21 (b : Fin 35) (hact : 0 ≤ (wIdxArr.getD 21 []).getD b.1 (-1)) : checkPolyL3LinB 34 b ⟨21, by decide⟩ fL3Z gL3Z (lsEq13 ⟨21, by decide⟩ b) (wNum ⟨21, by decide⟩ b) = true := by
  have hmemB : ∀ y : Fin 35, 0 ≤ (wIdxArr.getD 21 []).getD y.1 (-1) → y.1 ∈ [18, 20, 22, 24, 26] := by decide
  have hmem := hmemB b hact; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb
  · have hbe : b = ⟨18, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨21, by decide⟩ ⟨18, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_21_18
  · have hbe : b = ⟨20, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨21, by decide⟩ ⟨20, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_21_20
  · have hbe : b = ⟨22, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨21, by decide⟩ ⟨22, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_21_22
  · have hbe : b = ⟨24, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨21, by decide⟩ ⟨24, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_21_24
  · have hbe : b = ⟨26, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨21, by decide⟩ ⟨26, by decide⟩ = [⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_21_26
private lemma hW_chk_a22 (b : Fin 35) (hact : 0 ≤ (wIdxArr.getD 22 []).getD b.1 (-1)) : checkPolyL3LinB 34 b ⟨22, by decide⟩ fL3Z gL3Z (lsEq13 ⟨22, by decide⟩ b) (wNum ⟨22, by decide⟩ b) = true := by
  have hmemB : ∀ y : Fin 35, 0 ≤ (wIdxArr.getD 22 []).getD y.1 (-1) → y.1 ∈ [16, 17, 18, 19, 20, 21, 22, 24, 25, 26, 28] := by decide
  have hmem := hmemB b hact; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨16, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨22, by decide⟩ ⟨16, by decide⟩ = [⟨6, by decide⟩] from by decide]; exact hEq13_22_16
  · have hbe : b = ⟨17, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨22, by decide⟩ ⟨17, by decide⟩ = [⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_22_17
  · have hbe : b = ⟨18, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨22, by decide⟩ ⟨18, by decide⟩ = [⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_22_18
  · have hbe : b = ⟨19, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨22, by decide⟩ ⟨19, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_22_19
  · have hbe : b = ⟨20, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨22, by decide⟩ ⟨20, by decide⟩ = [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_22_20
  · have hbe : b = ⟨21, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨22, by decide⟩ ⟨21, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_22_21
  · have hbe : b = ⟨22, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨22, by decide⟩ ⟨22, by decide⟩ = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_22_22
  · have hbe : b = ⟨24, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨22, by decide⟩ ⟨24, by decide⟩ = [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_22_24
  · have hbe : b = ⟨25, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨22, by decide⟩ ⟨25, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_22_25
  · have hbe : b = ⟨26, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨22, by decide⟩ ⟨26, by decide⟩ = [⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_22_26
  · have hbe : b = ⟨28, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨22, by decide⟩ ⟨28, by decide⟩ = [⟨6, by decide⟩] from by decide]; exact hEq13_22_28
private lemma hW_chk_a23 (b : Fin 35) (hact : 0 ≤ (wIdxArr.getD 23 []).getD b.1 (-1)) : checkPolyL3LinB 34 b ⟨23, by decide⟩ fL3Z gL3Z (lsEq13 ⟨23, by decide⟩ b) (wNum ⟨23, by decide⟩ b) = true := by
  have hmemB : ∀ y : Fin 35, 0 ≤ (wIdxArr.getD 23 []).getD y.1 (-1) → y.1 ∈ [18, 20, 22, 24, 26] := by decide
  have hmem := hmemB b hact; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb
  · have hbe : b = ⟨18, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨23, by decide⟩ ⟨18, by decide⟩ = [⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_23_18
  · have hbe : b = ⟨20, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨23, by decide⟩ ⟨20, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_23_20
  · have hbe : b = ⟨22, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨23, by decide⟩ ⟨22, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_23_22
  · have hbe : b = ⟨24, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨23, by decide⟩ ⟨24, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_23_24
  · have hbe : b = ⟨26, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨23, by decide⟩ ⟨26, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_23_26
private lemma hW_chk_a24 (b : Fin 35) (hact : 0 ≤ (wIdxArr.getD 24 []).getD b.1 (-1)) : checkPolyL3LinB 34 b ⟨24, by decide⟩ fL3Z gL3Z (lsEq13 ⟨24, by decide⟩ b) (wNum ⟨24, by decide⟩ b) = true := by
  have hmemB : ∀ y : Fin 35, 0 ≤ (wIdxArr.getD 24 []).getD y.1 (-1) → y.1 ∈ [21, 22, 23, 24, 25, 26, 27, 28, 29] := by decide
  have hmem := hmemB b hact; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨21, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨24, by decide⟩ ⟨21, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_24_21
  · have hbe : b = ⟨22, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨24, by decide⟩ ⟨22, by decide⟩ = [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_24_22
  · have hbe : b = ⟨23, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨24, by decide⟩ ⟨23, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_24_23
  · have hbe : b = ⟨24, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨24, by decide⟩ ⟨24, by decide⟩ = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_24_24
  · have hbe : b = ⟨25, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨24, by decide⟩ ⟨25, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_24_25
  · have hbe : b = ⟨26, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨24, by decide⟩ ⟨26, by decide⟩ = [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_24_26
  · have hbe : b = ⟨27, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨24, by decide⟩ ⟨27, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_24_27
  · have hbe : b = ⟨28, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨24, by decide⟩ ⟨28, by decide⟩ = [⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_24_28
  · have hbe : b = ⟨29, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨24, by decide⟩ ⟨29, by decide⟩ = [⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_24_29
private lemma hW_chk_a25 (b : Fin 35) (hact : 0 ≤ (wIdxArr.getD 25 []).getD b.1 (-1)) : checkPolyL3LinB 34 b ⟨25, by decide⟩ fL3Z gL3Z (lsEq13 ⟨25, by decide⟩ b) (wNum ⟨25, by decide⟩ b) = true := by
  have hmemB : ∀ y : Fin 35, 0 ≤ (wIdxArr.getD 25 []).getD y.1 (-1) → y.1 ∈ [22, 24, 26, 28, 30] := by decide
  have hmem := hmemB b hact; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb
  · have hbe : b = ⟨22, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨25, by decide⟩ ⟨22, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_25_22
  · have hbe : b = ⟨24, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨25, by decide⟩ ⟨24, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_25_24
  · have hbe : b = ⟨26, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨25, by decide⟩ ⟨26, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_25_26
  · have hbe : b = ⟨28, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨25, by decide⟩ ⟨28, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_25_28
  · have hbe : b = ⟨30, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨25, by decide⟩ ⟨30, by decide⟩ = [⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_25_30
private lemma hW_chk_a26 (b : Fin 35) (hact : 0 ≤ (wIdxArr.getD 26 []).getD b.1 (-1)) : checkPolyL3LinB 34 b ⟨26, by decide⟩ fL3Z gL3Z (lsEq13 ⟨26, by decide⟩ b) (wNum ⟨26, by decide⟩ b) = true := by
  have hmemB : ∀ y : Fin 35, 0 ≤ (wIdxArr.getD 26 []).getD y.1 (-1) → y.1 ∈ [20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 31, 32] := by decide
  have hmem := hmemB b hact; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨20, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨26, by decide⟩ ⟨20, by decide⟩ = [⟨6, by decide⟩] from by decide]; exact hEq13_26_20
  · have hbe : b = ⟨21, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨26, by decide⟩ ⟨21, by decide⟩ = [⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_26_21
  · have hbe : b = ⟨22, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨26, by decide⟩ ⟨22, by decide⟩ = [⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_26_22
  · have hbe : b = ⟨23, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨26, by decide⟩ ⟨23, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_26_23
  · have hbe : b = ⟨24, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨26, by decide⟩ ⟨24, by decide⟩ = [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_26_24
  · have hbe : b = ⟨25, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨26, by decide⟩ ⟨25, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_26_25
  · have hbe : b = ⟨26, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨26, by decide⟩ ⟨26, by decide⟩ = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_26_26
  · have hbe : b = ⟨27, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨26, by decide⟩ ⟨27, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_26_27
  · have hbe : b = ⟨28, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨26, by decide⟩ ⟨28, by decide⟩ = [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_26_28
  · have hbe : b = ⟨29, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨26, by decide⟩ ⟨29, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_26_29
  · have hbe : b = ⟨31, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨26, by decide⟩ ⟨31, by decide⟩ = [⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_26_31
  · have hbe : b = ⟨32, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨26, by decide⟩ ⟨32, by decide⟩ = [⟨6, by decide⟩] from by decide]; exact hEq13_26_32
private lemma hW_chk_a27 (b : Fin 35) (hact : 0 ≤ (wIdxArr.getD 27 []).getD b.1 (-1)) : checkPolyL3LinB 34 b ⟨27, by decide⟩ fL3Z gL3Z (lsEq13 ⟨27, by decide⟩ b) (wNum ⟨27, by decide⟩ b) = true := by
  have hmemB : ∀ y : Fin 35, 0 ≤ (wIdxArr.getD 27 []).getD y.1 (-1) → y.1 ∈ [22, 24, 26, 28, 30] := by decide
  have hmem := hmemB b hact; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb
  · have hbe : b = ⟨22, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨27, by decide⟩ ⟨22, by decide⟩ = [⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_27_22
  · have hbe : b = ⟨24, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨27, by decide⟩ ⟨24, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_27_24
  · have hbe : b = ⟨26, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨27, by decide⟩ ⟨26, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_27_26
  · have hbe : b = ⟨28, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨27, by decide⟩ ⟨28, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_27_28
  · have hbe : b = ⟨30, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨27, by decide⟩ ⟨30, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_27_30
private lemma hW_chk_a28 (b : Fin 35) (hact : 0 ≤ (wIdxArr.getD 28 []).getD b.1 (-1)) : checkPolyL3LinB 34 b ⟨28, by decide⟩ fL3Z gL3Z (lsEq13 ⟨28, by decide⟩ b) (wNum ⟨28, by decide⟩ b) = true := by
  have hmemB : ∀ y : Fin 35, 0 ≤ (wIdxArr.getD 28 []).getD y.1 (-1) → y.1 ∈ [23, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34] := by decide
  have hmem := hmemB b hact; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨23, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨28, by decide⟩ ⟨23, by decide⟩ = [⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_28_23
  · have hbe : b = ⟨25, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨28, by decide⟩ ⟨25, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_28_25
  · have hbe : b = ⟨26, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨28, by decide⟩ ⟨26, by decide⟩ = [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_28_26
  · have hbe : b = ⟨27, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨28, by decide⟩ ⟨27, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_28_27
  · have hbe : b = ⟨28, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨28, by decide⟩ ⟨28, by decide⟩ = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_28_28
  · have hbe : b = ⟨29, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨28, by decide⟩ ⟨29, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_28_29
  · have hbe : b = ⟨30, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨28, by decide⟩ ⟨30, by decide⟩ = [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_28_30
  · have hbe : b = ⟨31, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨28, by decide⟩ ⟨31, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_28_31
  · have hbe : b = ⟨32, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨28, by decide⟩ ⟨32, by decide⟩ = [⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_28_32
  · have hbe : b = ⟨33, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨28, by decide⟩ ⟨33, by decide⟩ = [⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_28_33
  · have hbe : b = ⟨34, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨28, by decide⟩ ⟨34, by decide⟩ = [⟨6, by decide⟩] from by decide]; exact hEq13_28_34
private lemma hW_chk_a29 (b : Fin 35) (hact : 0 ≤ (wIdxArr.getD 29 []).getD b.1 (-1)) : checkPolyL3LinB 34 b ⟨29, by decide⟩ fL3Z gL3Z (lsEq13 ⟨29, by decide⟩ b) (wNum ⟨29, by decide⟩ b) = true := by
  have hmemB : ∀ y : Fin 35, 0 ≤ (wIdxArr.getD 29 []).getD y.1 (-1) → y.1 ∈ [24, 26, 28, 30, 32] := by decide
  have hmem := hmemB b hact; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb
  · have hbe : b = ⟨24, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨29, by decide⟩ ⟨24, by decide⟩ = [⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_29_24
  · have hbe : b = ⟨26, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨29, by decide⟩ ⟨26, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_29_26
  · have hbe : b = ⟨28, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨29, by decide⟩ ⟨28, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_29_28
  · have hbe : b = ⟨30, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨29, by decide⟩ ⟨30, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_29_30
  · have hbe : b = ⟨32, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨29, by decide⟩ ⟨32, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_29_32
private lemma hW_chk_a30 (b : Fin 35) (hact : 0 ≤ (wIdxArr.getD 30 []).getD b.1 (-1)) : checkPolyL3LinB 34 b ⟨30, by decide⟩ fL3Z gL3Z (lsEq13 ⟨30, by decide⟩ b) (wNum ⟨30, by decide⟩ b) = true := by
  have hmemB : ∀ y : Fin 35, 0 ≤ (wIdxArr.getD 30 []).getD y.1 (-1) → y.1 ∈ [24, 26, 28, 29, 30, 32] := by decide
  have hmem := hmemB b hact; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨24, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨30, by decide⟩ ⟨24, by decide⟩ = [⟨6, by decide⟩] from by decide]; exact hEq13_30_24
  · have hbe : b = ⟨26, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨30, by decide⟩ ⟨26, by decide⟩ = [⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_30_26
  · have hbe : b = ⟨28, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨30, by decide⟩ ⟨28, by decide⟩ = [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_30_28
  · have hbe : b = ⟨29, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨30, by decide⟩ ⟨29, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_30_29
  · have hbe : b = ⟨30, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨30, by decide⟩ ⟨30, by decide⟩ = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_30_30
  · have hbe : b = ⟨32, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨30, by decide⟩ ⟨32, by decide⟩ = [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_30_32
private lemma hW_chk_a31 (b : Fin 35) (hact : 0 ≤ (wIdxArr.getD 31 []).getD b.1 (-1)) : checkPolyL3LinB 34 b ⟨31, by decide⟩ fL3Z gL3Z (lsEq13 ⟨31, by decide⟩ b) (wNum ⟨31, by decide⟩ b) = true := by
  have hmemB : ∀ y : Fin 35, 0 ≤ (wIdxArr.getD 31 []).getD y.1 (-1) → y.1 ∈ [30, 32, 34] := by decide
  have hmem := hmemB b hact; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb
  · have hbe : b = ⟨30, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨31, by decide⟩ ⟨30, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_31_30
  · have hbe : b = ⟨32, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨31, by decide⟩ ⟨32, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_31_32
  · have hbe : b = ⟨34, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨31, by decide⟩ ⟨34, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_31_34
private lemma hW_chk_a32 (b : Fin 35) (hact : 0 ≤ (wIdxArr.getD 32 []).getD b.1 (-1)) : checkPolyL3LinB 34 b ⟨32, by decide⟩ fL3Z gL3Z (lsEq13 ⟨32, by decide⟩ b) (wNum ⟨32, by decide⟩ b) = true := by
  have hmemB : ∀ y : Fin 35, 0 ≤ (wIdxArr.getD 32 []).getD y.1 (-1) → y.1 ∈ [27, 28, 30, 31, 32, 34] := by decide
  have hmem := hmemB b hact; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨27, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨32, by decide⟩ ⟨27, by decide⟩ = [⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_32_27
  · have hbe : b = ⟨28, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨32, by decide⟩ ⟨28, by decide⟩ = [⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_32_28
  · have hbe : b = ⟨30, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨32, by decide⟩ ⟨30, by decide⟩ = [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_32_30
  · have hbe : b = ⟨31, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨32, by decide⟩ ⟨31, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_32_31
  · have hbe : b = ⟨32, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨32, by decide⟩ ⟨32, by decide⟩ = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_32_32
  · have hbe : b = ⟨34, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨32, by decide⟩ ⟨34, by decide⟩ = [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_32_34
private lemma hW_chk_a33 (b : Fin 35) (hact : 0 ≤ (wIdxArr.getD 33 []).getD b.1 (-1)) : checkPolyL3LinB 34 b ⟨33, by decide⟩ fL3Z gL3Z (lsEq13 ⟨33, by decide⟩ b) (wNum ⟨33, by decide⟩ b) = true := by
  have hmemB : ∀ y : Fin 35, 0 ≤ (wIdxArr.getD 33 []).getD y.1 (-1) → y.1 ∈ [30, 34] := by decide
  have hmem := hmemB b hact; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb
  · have hbe : b = ⟨30, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨33, by decide⟩ ⟨30, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_33_30
  · have hbe : b = ⟨34, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨33, by decide⟩ ⟨34, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_33_34
private lemma hW_chk_a34 (b : Fin 35) (hact : 0 ≤ (wIdxArr.getD 34 []).getD b.1 (-1)) : checkPolyL3LinB 34 b ⟨34, by decide⟩ fL3Z gL3Z (lsEq13 ⟨34, by decide⟩ b) (wNum ⟨34, by decide⟩ b) = true := by
  have hmemB : ∀ y : Fin 35, 0 ≤ (wIdxArr.getD 34 []).getD y.1 (-1) → y.1 ∈ [29, 30, 34] := by decide
  have hmem := hmemB b hact; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb
  · have hbe : b = ⟨29, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨34, by decide⟩ ⟨29, by decide⟩ = [⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_34_29
  · have hbe : b = ⟨30, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨34, by decide⟩ ⟨30, by decide⟩ = [⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_34_30
  · have hbe : b = ⟨34, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨34, by decide⟩ ⟨34, by decide⟩ = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_34_34

private lemma hW_poly_all (a b : Fin 35) :
    ∀ J2 : Fin 103, polyL3Rat 34 b.1 a.1 (L3_up_fac fL3Z b a) (L3_dn_fac gL3Z b a) (lsEq13 a b)
      (fun J => (wNum a b J : ℚ) / (DW : ℚ)) J2 = 0 := by
  have hDWne : (DW : ℚ) ≠ 0 := (show (0 : ℚ) < (DW : ℚ) by exact_mod_cast hConst_pos.2.2.1).ne'
  by_cases hact : 0 ≤ (wIdxArr.getD a.1 []).getD b.1 (-1)
  · have hchk : checkPolyL3LinB 34 b a fL3Z gL3Z (lsEq13 a b) (wNum a b) = true := by
      have hmem := mem_finN a; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha
      · have hae : a = ⟨0, by decide⟩ := Fin.ext ha; rw [hae] at hact ⊢; exact hW_chk_a0 b hact
      · have hae : a = ⟨1, by decide⟩ := Fin.ext ha; rw [hae] at hact ⊢; exact hW_chk_a1 b hact
      · have hae : a = ⟨2, by decide⟩ := Fin.ext ha; rw [hae] at hact ⊢; exact hW_chk_a2 b hact
      · have hae : a = ⟨3, by decide⟩ := Fin.ext ha; rw [hae] at hact ⊢; exact hW_chk_a3 b hact
      · have hae : a = ⟨4, by decide⟩ := Fin.ext ha; rw [hae] at hact ⊢; exact hW_chk_a4 b hact
      · have hae : a = ⟨5, by decide⟩ := Fin.ext ha; rw [hae] at hact ⊢; exact hW_chk_a5 b hact
      · have hae : a = ⟨6, by decide⟩ := Fin.ext ha; rw [hae] at hact ⊢; exact hW_chk_a6 b hact
      · have hae : a = ⟨7, by decide⟩ := Fin.ext ha; rw [hae] at hact ⊢; exact hW_chk_a7 b hact
      · have hae : a = ⟨8, by decide⟩ := Fin.ext ha; rw [hae] at hact ⊢; exact hW_chk_a8 b hact
      · have hae : a = ⟨9, by decide⟩ := Fin.ext ha; rw [hae] at hact ⊢; exact hW_chk_a9 b hact
      · have hae : a = ⟨10, by decide⟩ := Fin.ext ha; rw [hae] at hact ⊢; exact hW_chk_a10 b hact
      · have hae : a = ⟨11, by decide⟩ := Fin.ext ha; rw [hae] at hact ⊢; exact hW_chk_a11 b hact
      · have hae : a = ⟨12, by decide⟩ := Fin.ext ha; rw [hae] at hact ⊢; exact hW_chk_a12 b hact
      · have hae : a = ⟨13, by decide⟩ := Fin.ext ha; rw [hae] at hact ⊢; exact hW_chk_a13 b hact
      · have hae : a = ⟨14, by decide⟩ := Fin.ext ha; rw [hae] at hact ⊢; exact hW_chk_a14 b hact
      · have hae : a = ⟨15, by decide⟩ := Fin.ext ha; rw [hae] at hact ⊢; exact hW_chk_a15 b hact
      · have hae : a = ⟨16, by decide⟩ := Fin.ext ha; rw [hae] at hact ⊢; exact hW_chk_a16 b hact
      · have hae : a = ⟨17, by decide⟩ := Fin.ext ha; rw [hae] at hact ⊢; exact hW_chk_a17 b hact
      · have hae : a = ⟨18, by decide⟩ := Fin.ext ha; rw [hae] at hact ⊢; exact hW_chk_a18 b hact
      · have hae : a = ⟨19, by decide⟩ := Fin.ext ha; rw [hae] at hact ⊢; exact hW_chk_a19 b hact
      · have hae : a = ⟨20, by decide⟩ := Fin.ext ha; rw [hae] at hact ⊢; exact hW_chk_a20 b hact
      · have hae : a = ⟨21, by decide⟩ := Fin.ext ha; rw [hae] at hact ⊢; exact hW_chk_a21 b hact
      · have hae : a = ⟨22, by decide⟩ := Fin.ext ha; rw [hae] at hact ⊢; exact hW_chk_a22 b hact
      · have hae : a = ⟨23, by decide⟩ := Fin.ext ha; rw [hae] at hact ⊢; exact hW_chk_a23 b hact
      · have hae : a = ⟨24, by decide⟩ := Fin.ext ha; rw [hae] at hact ⊢; exact hW_chk_a24 b hact
      · have hae : a = ⟨25, by decide⟩ := Fin.ext ha; rw [hae] at hact ⊢; exact hW_chk_a25 b hact
      · have hae : a = ⟨26, by decide⟩ := Fin.ext ha; rw [hae] at hact ⊢; exact hW_chk_a26 b hact
      · have hae : a = ⟨27, by decide⟩ := Fin.ext ha; rw [hae] at hact ⊢; exact hW_chk_a27 b hact
      · have hae : a = ⟨28, by decide⟩ := Fin.ext ha; rw [hae] at hact ⊢; exact hW_chk_a28 b hact
      · have hae : a = ⟨29, by decide⟩ := Fin.ext ha; rw [hae] at hact ⊢; exact hW_chk_a29 b hact
      · have hae : a = ⟨30, by decide⟩ := Fin.ext ha; rw [hae] at hact ⊢; exact hW_chk_a30 b hact
      · have hae : a = ⟨31, by decide⟩ := Fin.ext ha; rw [hae] at hact ⊢; exact hW_chk_a31 b hact
      · have hae : a = ⟨32, by decide⟩ := Fin.ext ha; rw [hae] at hact ⊢; exact hW_chk_a32 b hact
      · have hae : a = ⟨33, by decide⟩ := Fin.ext ha; rw [hae] at hact ⊢; exact hW_chk_a33 b hact
      · have hae : a = ⟨34, by decide⟩ := Fin.ext ha; rw [hae] at hact ⊢; exact hW_chk_a34 b hact
    exact polyL3Rat_eq_zero_of_linB b a fL3Z gL3Z (lsEq13 a b) (DW : ℚ) hDWne (wNum a b) (fun J hnv => hW_suppZ a b J (fun h => hnv ⟨h.2, h.1⟩)) hchk
  · intro J2
    have hls : lsEq13 a b = [] := by unfold lsEq13; rw [if_neg hact]
    have h0 : wNum a b J2 = 0 := by unfold wNum; rw [if_neg hact]
    rw [hls]; simp [polyL3Rat, h0]

private def lsEven (a b : Fin 35) : List (Fin 35) :=
  if a.1 ≤ b.1 ∧ (b.1 - a.1) % 2 = 0 then
    (List.finRange 35).filter (fun l => decide (b.1 - a.1 ≤ l.1 ∧ l.1 ≤ a.1 + b.1 ∧ l.1 % 2 = 0))
  else []

private def lsOdd (a b : Fin 35) : List (Fin 35) :=
  if a.1 ≤ b.1 ∧ (b.1 - a.1) % 2 = 0 then
    (List.finRange 35).filter (fun l => decide (b.1 - a.1 ≤ l.1 ∧ l.1 ≤ a.1 + b.1 ∧ l.1 % 2 = 1))
  else []

private lemma hlsEven_par (a b l : Fin 35) (hl : l ∈ lsEven a b) : l.1 % 2 = 0 := by
  unfold lsEven at hl; split_ifs at hl
  · simp only [List.mem_filter, decide_eq_true_eq] at hl; exact hl.2.2.2
  · simp at hl

private lemma hlsOdd_par (a b l : Fin 35) (hl : l ∈ lsOdd a b) : l.1 % 2 = 1 := by
  unfold lsOdd at hl; split_ifs at hl
  · simp only [List.mem_filter, decide_eq_true_eq] at hl; exact hl.2.2.2
  · simp at hl

private lemma hU_even_a0 (b : Fin 35) (hab : 0 ≤ b.1) (hpar : (b.1 - 0) % 2 = 0) : checkPolyL3LinB 34 ⟨0, by decide⟩ b fL3Z gL3Z (lsEven ⟨0, by decide⟩ b) (fun J => kQU * qNum J ⟨0, by decide⟩ b + uNum ⟨0, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 35, 0 ≤ y.1 → (y.1 - 0) % 2 = 0 → y.1 ∈ [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨0, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨0, by decide⟩ ⟨0, by decide⟩ = [⟨0, by decide⟩] from by decide]; exact hPPT_even_0_0
  · have hbe : b = ⟨2, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨0, by decide⟩ ⟨2, by decide⟩ = [⟨2, by decide⟩] from by decide]; exact hPPT_even_0_2
  · have hbe : b = ⟨4, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨0, by decide⟩ ⟨4, by decide⟩ = [⟨4, by decide⟩] from by decide]; exact hPPT_even_0_4
  · have hbe : b = ⟨6, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨0, by decide⟩ ⟨6, by decide⟩ = [⟨6, by decide⟩] from by decide]; exact hPPT_even_0_6
  · have hbe : b = ⟨8, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨0, by decide⟩ ⟨8, by decide⟩ = [⟨8, by decide⟩] from by decide]; exact hPPT_even_0_8
  · have hbe : b = ⟨10, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨0, by decide⟩ ⟨10, by decide⟩ = [⟨10, by decide⟩] from by decide]; exact hPPT_even_0_10
  · have hbe : b = ⟨12, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨0, by decide⟩ ⟨12, by decide⟩ = [⟨12, by decide⟩] from by decide]; exact hPPT_even_0_12
  · have hbe : b = ⟨14, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨0, by decide⟩ ⟨14, by decide⟩ = [⟨14, by decide⟩] from by decide]; exact hPPT_even_0_14
  · have hbe : b = ⟨16, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨0, by decide⟩ ⟨16, by decide⟩ = [⟨16, by decide⟩] from by decide]; exact hPPT_even_0_16
  · have hbe : b = ⟨18, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨0, by decide⟩ ⟨18, by decide⟩ = [⟨18, by decide⟩] from by decide]; exact hPPT_even_0_18
  · have hbe : b = ⟨20, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨0, by decide⟩ ⟨20, by decide⟩ = [⟨20, by decide⟩] from by decide]; exact hPPT_even_0_20
  · have hbe : b = ⟨22, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨0, by decide⟩ ⟨22, by decide⟩ = [⟨22, by decide⟩] from by decide]; exact hPPT_even_0_22
  · have hbe : b = ⟨24, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨0, by decide⟩ ⟨24, by decide⟩ = [⟨24, by decide⟩] from by decide]; exact hPPT_even_0_24
  · have hbe : b = ⟨26, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨0, by decide⟩ ⟨26, by decide⟩ = [⟨26, by decide⟩] from by decide]; exact hPPT_even_0_26
  · have hbe : b = ⟨28, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨0, by decide⟩ ⟨28, by decide⟩ = [⟨28, by decide⟩] from by decide]; exact hPPT_even_0_28
  · have hbe : b = ⟨30, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨0, by decide⟩ ⟨30, by decide⟩ = [⟨30, by decide⟩] from by decide]; exact hPPT_even_0_30
  · have hbe : b = ⟨32, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨0, by decide⟩ ⟨32, by decide⟩ = [⟨32, by decide⟩] from by decide]; exact hPPT_even_0_32
  · have hbe : b = ⟨34, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨0, by decide⟩ ⟨34, by decide⟩ = [⟨34, by decide⟩] from by decide]; exact hPPT_even_0_34
private lemma hU_even_a1 (b : Fin 35) (hab : 1 ≤ b.1) (hpar : (b.1 - 1) % 2 = 0) : checkPolyL3LinB 34 ⟨1, by decide⟩ b fL3Z gL3Z (lsEven ⟨1, by decide⟩ b) (fun J => kQU * qNum J ⟨1, by decide⟩ b + uNum ⟨1, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 35, 1 ≤ y.1 → (y.1 - 1) % 2 = 0 → y.1 ∈ [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨1, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨1, by decide⟩ ⟨1, by decide⟩ = [⟨0, by decide⟩, ⟨2, by decide⟩] from by decide]; exact hPPT_even_1_1
  · have hbe : b = ⟨3, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨1, by decide⟩ ⟨3, by decide⟩ = [⟨2, by decide⟩, ⟨4, by decide⟩] from by decide]; exact hPPT_even_1_3
  · have hbe : b = ⟨5, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨1, by decide⟩ ⟨5, by decide⟩ = [⟨4, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hPPT_even_1_5
  · have hbe : b = ⟨7, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨1, by decide⟩ ⟨7, by decide⟩ = [⟨6, by decide⟩, ⟨8, by decide⟩] from by decide]; exact hPPT_even_1_7
  · have hbe : b = ⟨9, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨1, by decide⟩ ⟨9, by decide⟩ = [⟨8, by decide⟩, ⟨10, by decide⟩] from by decide]; exact hPPT_even_1_9
  · have hbe : b = ⟨11, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨1, by decide⟩ ⟨11, by decide⟩ = [⟨10, by decide⟩, ⟨12, by decide⟩] from by decide]; exact hPPT_even_1_11
  · have hbe : b = ⟨13, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨1, by decide⟩ ⟨13, by decide⟩ = [⟨12, by decide⟩, ⟨14, by decide⟩] from by decide]; exact hPPT_even_1_13
  · have hbe : b = ⟨15, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨1, by decide⟩ ⟨15, by decide⟩ = [⟨14, by decide⟩, ⟨16, by decide⟩] from by decide]; exact hPPT_even_1_15
  · have hbe : b = ⟨17, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨1, by decide⟩ ⟨17, by decide⟩ = [⟨16, by decide⟩, ⟨18, by decide⟩] from by decide]; exact hPPT_even_1_17
  · have hbe : b = ⟨19, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨1, by decide⟩ ⟨19, by decide⟩ = [⟨18, by decide⟩, ⟨20, by decide⟩] from by decide]; exact hPPT_even_1_19
  · have hbe : b = ⟨21, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨1, by decide⟩ ⟨21, by decide⟩ = [⟨20, by decide⟩, ⟨22, by decide⟩] from by decide]; exact hPPT_even_1_21
  · have hbe : b = ⟨23, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨1, by decide⟩ ⟨23, by decide⟩ = [⟨22, by decide⟩, ⟨24, by decide⟩] from by decide]; exact hPPT_even_1_23
  · have hbe : b = ⟨25, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨1, by decide⟩ ⟨25, by decide⟩ = [⟨24, by decide⟩, ⟨26, by decide⟩] from by decide]; exact hPPT_even_1_25
  · have hbe : b = ⟨27, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨1, by decide⟩ ⟨27, by decide⟩ = [⟨26, by decide⟩, ⟨28, by decide⟩] from by decide]; exact hPPT_even_1_27
  · have hbe : b = ⟨29, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨1, by decide⟩ ⟨29, by decide⟩ = [⟨28, by decide⟩, ⟨30, by decide⟩] from by decide]; exact hPPT_even_1_29
  · have hbe : b = ⟨31, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨1, by decide⟩ ⟨31, by decide⟩ = [⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_1_31
  · have hbe : b = ⟨33, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨1, by decide⟩ ⟨33, by decide⟩ = [⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_1_33
private lemma hU_even_a2 (b : Fin 35) (hab : 2 ≤ b.1) (hpar : (b.1 - 2) % 2 = 0) : checkPolyL3LinB 34 ⟨2, by decide⟩ b fL3Z gL3Z (lsEven ⟨2, by decide⟩ b) (fun J => kQU * qNum J ⟨2, by decide⟩ b + uNum ⟨2, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 35, 2 ≤ y.1 → (y.1 - 2) % 2 = 0 → y.1 ∈ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨2, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨2, by decide⟩ ⟨2, by decide⟩ = [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩] from by decide]; exact hPPT_even_2_2
  · have hbe : b = ⟨4, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨2, by decide⟩ ⟨4, by decide⟩ = [⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hPPT_even_2_4
  · have hbe : b = ⟨6, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨2, by decide⟩ ⟨6, by decide⟩ = [⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩] from by decide]; exact hPPT_even_2_6
  · have hbe : b = ⟨8, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨2, by decide⟩ ⟨8, by decide⟩ = [⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩] from by decide]; exact hPPT_even_2_8
  · have hbe : b = ⟨10, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨2, by decide⟩ ⟨10, by decide⟩ = [⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩] from by decide]; exact hPPT_even_2_10
  · have hbe : b = ⟨12, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨2, by decide⟩ ⟨12, by decide⟩ = [⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩] from by decide]; exact hPPT_even_2_12
  · have hbe : b = ⟨14, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨2, by decide⟩ ⟨14, by decide⟩ = [⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩] from by decide]; exact hPPT_even_2_14
  · have hbe : b = ⟨16, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨2, by decide⟩ ⟨16, by decide⟩ = [⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩] from by decide]; exact hPPT_even_2_16
  · have hbe : b = ⟨18, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨2, by decide⟩ ⟨18, by decide⟩ = [⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩] from by decide]; exact hPPT_even_2_18
  · have hbe : b = ⟨20, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨2, by decide⟩ ⟨20, by decide⟩ = [⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩] from by decide]; exact hPPT_even_2_20
  · have hbe : b = ⟨22, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨2, by decide⟩ ⟨22, by decide⟩ = [⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩] from by decide]; exact hPPT_even_2_22
  · have hbe : b = ⟨24, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨2, by decide⟩ ⟨24, by decide⟩ = [⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩] from by decide]; exact hPPT_even_2_24
  · have hbe : b = ⟨26, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨2, by decide⟩ ⟨26, by decide⟩ = [⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩] from by decide]; exact hPPT_even_2_26
  · have hbe : b = ⟨28, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨2, by decide⟩ ⟨28, by decide⟩ = [⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩] from by decide]; exact hPPT_even_2_28
  · have hbe : b = ⟨30, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨2, by decide⟩ ⟨30, by decide⟩ = [⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_2_30
  · have hbe : b = ⟨32, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨2, by decide⟩ ⟨32, by decide⟩ = [⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_2_32
  · have hbe : b = ⟨34, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨2, by decide⟩ ⟨34, by decide⟩ = [⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_2_34
private lemma hU_even_a3 (b : Fin 35) (hab : 3 ≤ b.1) (hpar : (b.1 - 3) % 2 = 0) : checkPolyL3LinB 34 ⟨3, by decide⟩ b fL3Z gL3Z (lsEven ⟨3, by decide⟩ b) (fun J => kQU * qNum J ⟨3, by decide⟩ b + uNum ⟨3, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 35, 3 ≤ y.1 → (y.1 - 3) % 2 = 0 → y.1 ∈ [3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨3, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨3, by decide⟩ ⟨3, by decide⟩ = [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hPPT_even_3_3
  · have hbe : b = ⟨5, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨3, by decide⟩ ⟨5, by decide⟩ = [⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩] from by decide]; exact hPPT_even_3_5
  · have hbe : b = ⟨7, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨3, by decide⟩ ⟨7, by decide⟩ = [⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩] from by decide]; exact hPPT_even_3_7
  · have hbe : b = ⟨9, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨3, by decide⟩ ⟨9, by decide⟩ = [⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩] from by decide]; exact hPPT_even_3_9
  · have hbe : b = ⟨11, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨3, by decide⟩ ⟨11, by decide⟩ = [⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩] from by decide]; exact hPPT_even_3_11
  · have hbe : b = ⟨13, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨3, by decide⟩ ⟨13, by decide⟩ = [⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩] from by decide]; exact hPPT_even_3_13
  · have hbe : b = ⟨15, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨3, by decide⟩ ⟨15, by decide⟩ = [⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩] from by decide]; exact hPPT_even_3_15
  · have hbe : b = ⟨17, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨3, by decide⟩ ⟨17, by decide⟩ = [⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩] from by decide]; exact hPPT_even_3_17
  · have hbe : b = ⟨19, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨3, by decide⟩ ⟨19, by decide⟩ = [⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩] from by decide]; exact hPPT_even_3_19
  · have hbe : b = ⟨21, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨3, by decide⟩ ⟨21, by decide⟩ = [⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩] from by decide]; exact hPPT_even_3_21
  · have hbe : b = ⟨23, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨3, by decide⟩ ⟨23, by decide⟩ = [⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩] from by decide]; exact hPPT_even_3_23
  · have hbe : b = ⟨25, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨3, by decide⟩ ⟨25, by decide⟩ = [⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩] from by decide]; exact hPPT_even_3_25
  · have hbe : b = ⟨27, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨3, by decide⟩ ⟨27, by decide⟩ = [⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩] from by decide]; exact hPPT_even_3_27
  · have hbe : b = ⟨29, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨3, by decide⟩ ⟨29, by decide⟩ = [⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_3_29
  · have hbe : b = ⟨31, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨3, by decide⟩ ⟨31, by decide⟩ = [⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_3_31
  · have hbe : b = ⟨33, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨3, by decide⟩ ⟨33, by decide⟩ = [⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_3_33
private lemma hU_even_a4 (b : Fin 35) (hab : 4 ≤ b.1) (hpar : (b.1 - 4) % 2 = 0) : checkPolyL3LinB 34 ⟨4, by decide⟩ b fL3Z gL3Z (lsEven ⟨4, by decide⟩ b) (fun J => kQU * qNum J ⟨4, by decide⟩ b + uNum ⟨4, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 35, 4 ≤ y.1 → (y.1 - 4) % 2 = 0 → y.1 ∈ [4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨4, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨4, by decide⟩ ⟨4, by decide⟩ = [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩] from by decide]; exact hPPT_even_4_4
  · have hbe : b = ⟨6, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨4, by decide⟩ ⟨6, by decide⟩ = [⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩] from by decide]; exact hPPT_even_4_6
  · have hbe : b = ⟨8, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨4, by decide⟩ ⟨8, by decide⟩ = [⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩] from by decide]; exact hPPT_even_4_8
  · have hbe : b = ⟨10, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨4, by decide⟩ ⟨10, by decide⟩ = [⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩] from by decide]; exact hPPT_even_4_10
  · have hbe : b = ⟨12, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨4, by decide⟩ ⟨12, by decide⟩ = [⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩] from by decide]; exact hPPT_even_4_12
  · have hbe : b = ⟨14, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨4, by decide⟩ ⟨14, by decide⟩ = [⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩] from by decide]; exact hPPT_even_4_14
  · have hbe : b = ⟨16, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨4, by decide⟩ ⟨16, by decide⟩ = [⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩] from by decide]; exact hPPT_even_4_16
  · have hbe : b = ⟨18, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨4, by decide⟩ ⟨18, by decide⟩ = [⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩] from by decide]; exact hPPT_even_4_18
  · have hbe : b = ⟨20, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨4, by decide⟩ ⟨20, by decide⟩ = [⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩] from by decide]; exact hPPT_even_4_20
  · have hbe : b = ⟨22, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨4, by decide⟩ ⟨22, by decide⟩ = [⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩] from by decide]; exact hPPT_even_4_22
  · have hbe : b = ⟨24, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨4, by decide⟩ ⟨24, by decide⟩ = [⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩] from by decide]; exact hPPT_even_4_24
  · have hbe : b = ⟨26, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨4, by decide⟩ ⟨26, by decide⟩ = [⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩] from by decide]; exact hPPT_even_4_26
  · have hbe : b = ⟨28, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨4, by decide⟩ ⟨28, by decide⟩ = [⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_4_28
  · have hbe : b = ⟨30, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨4, by decide⟩ ⟨30, by decide⟩ = [⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_4_30
  · have hbe : b = ⟨32, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨4, by decide⟩ ⟨32, by decide⟩ = [⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_4_32
  · have hbe : b = ⟨34, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨4, by decide⟩ ⟨34, by decide⟩ = [⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_4_34
private lemma hU_even_a5 (b : Fin 35) (hab : 5 ≤ b.1) (hpar : (b.1 - 5) % 2 = 0) : checkPolyL3LinB 34 ⟨5, by decide⟩ b fL3Z gL3Z (lsEven ⟨5, by decide⟩ b) (fun J => kQU * qNum J ⟨5, by decide⟩ b + uNum ⟨5, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 35, 5 ≤ y.1 → (y.1 - 5) % 2 = 0 → y.1 ∈ [5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨5, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨5, by decide⟩ ⟨5, by decide⟩ = [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩] from by decide]; exact hPPT_even_5_5
  · have hbe : b = ⟨7, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨5, by decide⟩ ⟨7, by decide⟩ = [⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩] from by decide]; exact hPPT_even_5_7
  · have hbe : b = ⟨9, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨5, by decide⟩ ⟨9, by decide⟩ = [⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩] from by decide]; exact hPPT_even_5_9
  · have hbe : b = ⟨11, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨5, by decide⟩ ⟨11, by decide⟩ = [⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩] from by decide]; exact hPPT_even_5_11
  · have hbe : b = ⟨13, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨5, by decide⟩ ⟨13, by decide⟩ = [⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩] from by decide]; exact hPPT_even_5_13
  · have hbe : b = ⟨15, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨5, by decide⟩ ⟨15, by decide⟩ = [⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩] from by decide]; exact hPPT_even_5_15
  · have hbe : b = ⟨17, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨5, by decide⟩ ⟨17, by decide⟩ = [⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩] from by decide]; exact hPPT_even_5_17
  · have hbe : b = ⟨19, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨5, by decide⟩ ⟨19, by decide⟩ = [⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩] from by decide]; exact hPPT_even_5_19
  · have hbe : b = ⟨21, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨5, by decide⟩ ⟨21, by decide⟩ = [⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩] from by decide]; exact hPPT_even_5_21
  · have hbe : b = ⟨23, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨5, by decide⟩ ⟨23, by decide⟩ = [⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩] from by decide]; exact hPPT_even_5_23
  · have hbe : b = ⟨25, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨5, by decide⟩ ⟨25, by decide⟩ = [⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩] from by decide]; exact hPPT_even_5_25
  · have hbe : b = ⟨27, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨5, by decide⟩ ⟨27, by decide⟩ = [⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_5_27
  · have hbe : b = ⟨29, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨5, by decide⟩ ⟨29, by decide⟩ = [⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_5_29
  · have hbe : b = ⟨31, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨5, by decide⟩ ⟨31, by decide⟩ = [⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_5_31
  · have hbe : b = ⟨33, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨5, by decide⟩ ⟨33, by decide⟩ = [⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_5_33
private lemma hU_even_a6 (b : Fin 35) (hab : 6 ≤ b.1) (hpar : (b.1 - 6) % 2 = 0) : checkPolyL3LinB 34 ⟨6, by decide⟩ b fL3Z gL3Z (lsEven ⟨6, by decide⟩ b) (fun J => kQU * qNum J ⟨6, by decide⟩ b + uNum ⟨6, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 35, 6 ≤ y.1 → (y.1 - 6) % 2 = 0 → y.1 ∈ [6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨6, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨6, by decide⟩ ⟨6, by decide⟩ = [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩] from by decide]; exact hPPT_even_6_6
  · have hbe : b = ⟨8, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨6, by decide⟩ ⟨8, by decide⟩ = [⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩] from by decide]; exact hPPT_even_6_8
  · have hbe : b = ⟨10, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨6, by decide⟩ ⟨10, by decide⟩ = [⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩] from by decide]; exact hPPT_even_6_10
  · have hbe : b = ⟨12, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨6, by decide⟩ ⟨12, by decide⟩ = [⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩] from by decide]; exact hPPT_even_6_12
  · have hbe : b = ⟨14, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨6, by decide⟩ ⟨14, by decide⟩ = [⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩] from by decide]; exact hPPT_even_6_14
  · have hbe : b = ⟨16, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨6, by decide⟩ ⟨16, by decide⟩ = [⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩] from by decide]; exact hPPT_even_6_16
  · have hbe : b = ⟨18, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨6, by decide⟩ ⟨18, by decide⟩ = [⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩] from by decide]; exact hPPT_even_6_18
  · have hbe : b = ⟨20, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨6, by decide⟩ ⟨20, by decide⟩ = [⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩] from by decide]; exact hPPT_even_6_20
  · have hbe : b = ⟨22, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨6, by decide⟩ ⟨22, by decide⟩ = [⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩] from by decide]; exact hPPT_even_6_22
  · have hbe : b = ⟨24, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨6, by decide⟩ ⟨24, by decide⟩ = [⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩] from by decide]; exact hPPT_even_6_24
  · have hbe : b = ⟨26, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨6, by decide⟩ ⟨26, by decide⟩ = [⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_6_26
  · have hbe : b = ⟨28, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨6, by decide⟩ ⟨28, by decide⟩ = [⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_6_28
  · have hbe : b = ⟨30, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨6, by decide⟩ ⟨30, by decide⟩ = [⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_6_30
  · have hbe : b = ⟨32, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨6, by decide⟩ ⟨32, by decide⟩ = [⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_6_32
  · have hbe : b = ⟨34, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨6, by decide⟩ ⟨34, by decide⟩ = [⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_6_34
private lemma hU_even_a7 (b : Fin 35) (hab : 7 ≤ b.1) (hpar : (b.1 - 7) % 2 = 0) : checkPolyL3LinB 34 ⟨7, by decide⟩ b fL3Z gL3Z (lsEven ⟨7, by decide⟩ b) (fun J => kQU * qNum J ⟨7, by decide⟩ b + uNum ⟨7, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 35, 7 ≤ y.1 → (y.1 - 7) % 2 = 0 → y.1 ∈ [7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨7, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨7, by decide⟩ ⟨7, by decide⟩ = [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩] from by decide]; exact hPPT_even_7_7
  · have hbe : b = ⟨9, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨7, by decide⟩ ⟨9, by decide⟩ = [⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩] from by decide]; exact hPPT_even_7_9
  · have hbe : b = ⟨11, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨7, by decide⟩ ⟨11, by decide⟩ = [⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩] from by decide]; exact hPPT_even_7_11
  · have hbe : b = ⟨13, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨7, by decide⟩ ⟨13, by decide⟩ = [⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩] from by decide]; exact hPPT_even_7_13
  · have hbe : b = ⟨15, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨7, by decide⟩ ⟨15, by decide⟩ = [⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩] from by decide]; exact hPPT_even_7_15
  · have hbe : b = ⟨17, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨7, by decide⟩ ⟨17, by decide⟩ = [⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩] from by decide]; exact hPPT_even_7_17
  · have hbe : b = ⟨19, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨7, by decide⟩ ⟨19, by decide⟩ = [⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩] from by decide]; exact hPPT_even_7_19
  · have hbe : b = ⟨21, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨7, by decide⟩ ⟨21, by decide⟩ = [⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩] from by decide]; exact hPPT_even_7_21
  · have hbe : b = ⟨23, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨7, by decide⟩ ⟨23, by decide⟩ = [⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩] from by decide]; exact hPPT_even_7_23
  · have hbe : b = ⟨25, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨7, by decide⟩ ⟨25, by decide⟩ = [⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_7_25
  · have hbe : b = ⟨27, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨7, by decide⟩ ⟨27, by decide⟩ = [⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_7_27
  · have hbe : b = ⟨29, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨7, by decide⟩ ⟨29, by decide⟩ = [⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_7_29
  · have hbe : b = ⟨31, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨7, by decide⟩ ⟨31, by decide⟩ = [⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_7_31
  · have hbe : b = ⟨33, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨7, by decide⟩ ⟨33, by decide⟩ = [⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_7_33
private lemma hU_even_a8 (b : Fin 35) (hab : 8 ≤ b.1) (hpar : (b.1 - 8) % 2 = 0) : checkPolyL3LinB 34 ⟨8, by decide⟩ b fL3Z gL3Z (lsEven ⟨8, by decide⟩ b) (fun J => kQU * qNum J ⟨8, by decide⟩ b + uNum ⟨8, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 35, 8 ≤ y.1 → (y.1 - 8) % 2 = 0 → y.1 ∈ [8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨8, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨8, by decide⟩ ⟨8, by decide⟩ = [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩] from by decide]; exact hPPT_even_8_8
  · have hbe : b = ⟨10, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨8, by decide⟩ ⟨10, by decide⟩ = [⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩] from by decide]; exact hPPT_even_8_10
  · have hbe : b = ⟨12, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨8, by decide⟩ ⟨12, by decide⟩ = [⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩] from by decide]; exact hPPT_even_8_12
  · have hbe : b = ⟨14, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨8, by decide⟩ ⟨14, by decide⟩ = [⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩] from by decide]; exact hPPT_even_8_14
  · have hbe : b = ⟨16, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨8, by decide⟩ ⟨16, by decide⟩ = [⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩] from by decide]; exact hPPT_even_8_16
  · have hbe : b = ⟨18, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨8, by decide⟩ ⟨18, by decide⟩ = [⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩] from by decide]; exact hPPT_even_8_18
  · have hbe : b = ⟨20, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨8, by decide⟩ ⟨20, by decide⟩ = [⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩] from by decide]; exact hPPT_even_8_20
  · have hbe : b = ⟨22, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨8, by decide⟩ ⟨22, by decide⟩ = [⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩] from by decide]; exact hPPT_even_8_22
  · have hbe : b = ⟨24, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨8, by decide⟩ ⟨24, by decide⟩ = [⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_8_24
  · have hbe : b = ⟨26, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨8, by decide⟩ ⟨26, by decide⟩ = [⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_8_26
  · have hbe : b = ⟨28, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨8, by decide⟩ ⟨28, by decide⟩ = [⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_8_28
  · have hbe : b = ⟨30, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨8, by decide⟩ ⟨30, by decide⟩ = [⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_8_30
  · have hbe : b = ⟨32, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨8, by decide⟩ ⟨32, by decide⟩ = [⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_8_32
  · have hbe : b = ⟨34, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨8, by decide⟩ ⟨34, by decide⟩ = [⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_8_34
private lemma hU_even_a9 (b : Fin 35) (hab : 9 ≤ b.1) (hpar : (b.1 - 9) % 2 = 0) : checkPolyL3LinB 34 ⟨9, by decide⟩ b fL3Z gL3Z (lsEven ⟨9, by decide⟩ b) (fun J => kQU * qNum J ⟨9, by decide⟩ b + uNum ⟨9, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 35, 9 ≤ y.1 → (y.1 - 9) % 2 = 0 → y.1 ∈ [9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨9, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨9, by decide⟩ ⟨9, by decide⟩ = [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩] from by decide]; exact hPPT_even_9_9
  · have hbe : b = ⟨11, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨9, by decide⟩ ⟨11, by decide⟩ = [⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩] from by decide]; exact hPPT_even_9_11
  · have hbe : b = ⟨13, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨9, by decide⟩ ⟨13, by decide⟩ = [⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩] from by decide]; exact hPPT_even_9_13
  · have hbe : b = ⟨15, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨9, by decide⟩ ⟨15, by decide⟩ = [⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩] from by decide]; exact hPPT_even_9_15
  · have hbe : b = ⟨17, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨9, by decide⟩ ⟨17, by decide⟩ = [⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩] from by decide]; exact hPPT_even_9_17
  · have hbe : b = ⟨19, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨9, by decide⟩ ⟨19, by decide⟩ = [⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩] from by decide]; exact hPPT_even_9_19
  · have hbe : b = ⟨21, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨9, by decide⟩ ⟨21, by decide⟩ = [⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩] from by decide]; exact hPPT_even_9_21
  · have hbe : b = ⟨23, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨9, by decide⟩ ⟨23, by decide⟩ = [⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_9_23
  · have hbe : b = ⟨25, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨9, by decide⟩ ⟨25, by decide⟩ = [⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_9_25
  · have hbe : b = ⟨27, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨9, by decide⟩ ⟨27, by decide⟩ = [⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_9_27
  · have hbe : b = ⟨29, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨9, by decide⟩ ⟨29, by decide⟩ = [⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_9_29
  · have hbe : b = ⟨31, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨9, by decide⟩ ⟨31, by decide⟩ = [⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_9_31
  · have hbe : b = ⟨33, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨9, by decide⟩ ⟨33, by decide⟩ = [⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_9_33
private lemma hU_even_a10 (b : Fin 35) (hab : 10 ≤ b.1) (hpar : (b.1 - 10) % 2 = 0) : checkPolyL3LinB 34 ⟨10, by decide⟩ b fL3Z gL3Z (lsEven ⟨10, by decide⟩ b) (fun J => kQU * qNum J ⟨10, by decide⟩ b + uNum ⟨10, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 35, 10 ≤ y.1 → (y.1 - 10) % 2 = 0 → y.1 ∈ [10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨10, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨10, by decide⟩ ⟨10, by decide⟩ = [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩] from by decide]; exact hPPT_even_10_10
  · have hbe : b = ⟨12, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨10, by decide⟩ ⟨12, by decide⟩ = [⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩] from by decide]; exact hPPT_even_10_12
  · have hbe : b = ⟨14, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨10, by decide⟩ ⟨14, by decide⟩ = [⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩] from by decide]; exact hPPT_even_10_14
  · have hbe : b = ⟨16, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨10, by decide⟩ ⟨16, by decide⟩ = [⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩] from by decide]; exact hPPT_even_10_16
  · have hbe : b = ⟨18, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨10, by decide⟩ ⟨18, by decide⟩ = [⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩] from by decide]; exact hPPT_even_10_18
  · have hbe : b = ⟨20, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨10, by decide⟩ ⟨20, by decide⟩ = [⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩] from by decide]; exact hPPT_even_10_20
  · have hbe : b = ⟨22, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨10, by decide⟩ ⟨22, by decide⟩ = [⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_10_22
  · have hbe : b = ⟨24, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨10, by decide⟩ ⟨24, by decide⟩ = [⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_10_24
  · have hbe : b = ⟨26, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨10, by decide⟩ ⟨26, by decide⟩ = [⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_10_26
  · have hbe : b = ⟨28, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨10, by decide⟩ ⟨28, by decide⟩ = [⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_10_28
  · have hbe : b = ⟨30, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨10, by decide⟩ ⟨30, by decide⟩ = [⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_10_30
  · have hbe : b = ⟨32, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨10, by decide⟩ ⟨32, by decide⟩ = [⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_10_32
  · have hbe : b = ⟨34, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨10, by decide⟩ ⟨34, by decide⟩ = [⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_10_34
private lemma hU_even_a11 (b : Fin 35) (hab : 11 ≤ b.1) (hpar : (b.1 - 11) % 2 = 0) : checkPolyL3LinB 34 ⟨11, by decide⟩ b fL3Z gL3Z (lsEven ⟨11, by decide⟩ b) (fun J => kQU * qNum J ⟨11, by decide⟩ b + uNum ⟨11, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 35, 11 ≤ y.1 → (y.1 - 11) % 2 = 0 → y.1 ∈ [11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨11, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨11, by decide⟩ ⟨11, by decide⟩ = [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩] from by decide]; exact hPPT_even_11_11
  · have hbe : b = ⟨13, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨11, by decide⟩ ⟨13, by decide⟩ = [⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩] from by decide]; exact hPPT_even_11_13
  · have hbe : b = ⟨15, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨11, by decide⟩ ⟨15, by decide⟩ = [⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩] from by decide]; exact hPPT_even_11_15
  · have hbe : b = ⟨17, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨11, by decide⟩ ⟨17, by decide⟩ = [⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩] from by decide]; exact hPPT_even_11_17
  · have hbe : b = ⟨19, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨11, by decide⟩ ⟨19, by decide⟩ = [⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩] from by decide]; exact hPPT_even_11_19
  · have hbe : b = ⟨21, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨11, by decide⟩ ⟨21, by decide⟩ = [⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_11_21
  · have hbe : b = ⟨23, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨11, by decide⟩ ⟨23, by decide⟩ = [⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_11_23
  · have hbe : b = ⟨25, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨11, by decide⟩ ⟨25, by decide⟩ = [⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_11_25
  · have hbe : b = ⟨27, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨11, by decide⟩ ⟨27, by decide⟩ = [⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_11_27
  · have hbe : b = ⟨29, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨11, by decide⟩ ⟨29, by decide⟩ = [⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_11_29
  · have hbe : b = ⟨31, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨11, by decide⟩ ⟨31, by decide⟩ = [⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_11_31
  · have hbe : b = ⟨33, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨11, by decide⟩ ⟨33, by decide⟩ = [⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_11_33
private lemma hU_even_a12 (b : Fin 35) (hab : 12 ≤ b.1) (hpar : (b.1 - 12) % 2 = 0) : checkPolyL3LinB 34 ⟨12, by decide⟩ b fL3Z gL3Z (lsEven ⟨12, by decide⟩ b) (fun J => kQU * qNum J ⟨12, by decide⟩ b + uNum ⟨12, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 35, 12 ≤ y.1 → (y.1 - 12) % 2 = 0 → y.1 ∈ [12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨12, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨12, by decide⟩ ⟨12, by decide⟩ = [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩] from by decide]; exact hPPT_even_12_12
  · have hbe : b = ⟨14, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨12, by decide⟩ ⟨14, by decide⟩ = [⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩] from by decide]; exact hPPT_even_12_14
  · have hbe : b = ⟨16, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨12, by decide⟩ ⟨16, by decide⟩ = [⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩] from by decide]; exact hPPT_even_12_16
  · have hbe : b = ⟨18, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨12, by decide⟩ ⟨18, by decide⟩ = [⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩] from by decide]; exact hPPT_even_12_18
  · have hbe : b = ⟨20, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨12, by decide⟩ ⟨20, by decide⟩ = [⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_12_20
  · have hbe : b = ⟨22, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨12, by decide⟩ ⟨22, by decide⟩ = [⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_12_22
  · have hbe : b = ⟨24, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨12, by decide⟩ ⟨24, by decide⟩ = [⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_12_24
  · have hbe : b = ⟨26, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨12, by decide⟩ ⟨26, by decide⟩ = [⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_12_26
  · have hbe : b = ⟨28, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨12, by decide⟩ ⟨28, by decide⟩ = [⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_12_28
  · have hbe : b = ⟨30, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨12, by decide⟩ ⟨30, by decide⟩ = [⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_12_30
  · have hbe : b = ⟨32, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨12, by decide⟩ ⟨32, by decide⟩ = [⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_12_32
  · have hbe : b = ⟨34, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨12, by decide⟩ ⟨34, by decide⟩ = [⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_12_34
private lemma hU_even_a13 (b : Fin 35) (hab : 13 ≤ b.1) (hpar : (b.1 - 13) % 2 = 0) : checkPolyL3LinB 34 ⟨13, by decide⟩ b fL3Z gL3Z (lsEven ⟨13, by decide⟩ b) (fun J => kQU * qNum J ⟨13, by decide⟩ b + uNum ⟨13, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 35, 13 ≤ y.1 → (y.1 - 13) % 2 = 0 → y.1 ∈ [13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨13, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨13, by decide⟩ ⟨13, by decide⟩ = [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩] from by decide]; exact hPPT_even_13_13
  · have hbe : b = ⟨15, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨13, by decide⟩ ⟨15, by decide⟩ = [⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩] from by decide]; exact hPPT_even_13_15
  · have hbe : b = ⟨17, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨13, by decide⟩ ⟨17, by decide⟩ = [⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩] from by decide]; exact hPPT_even_13_17
  · have hbe : b = ⟨19, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨13, by decide⟩ ⟨19, by decide⟩ = [⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_13_19
  · have hbe : b = ⟨21, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨13, by decide⟩ ⟨21, by decide⟩ = [⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_13_21
  · have hbe : b = ⟨23, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨13, by decide⟩ ⟨23, by decide⟩ = [⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_13_23
  · have hbe : b = ⟨25, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨13, by decide⟩ ⟨25, by decide⟩ = [⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_13_25
  · have hbe : b = ⟨27, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨13, by decide⟩ ⟨27, by decide⟩ = [⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_13_27
  · have hbe : b = ⟨29, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨13, by decide⟩ ⟨29, by decide⟩ = [⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_13_29
  · have hbe : b = ⟨31, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨13, by decide⟩ ⟨31, by decide⟩ = [⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_13_31
  · have hbe : b = ⟨33, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨13, by decide⟩ ⟨33, by decide⟩ = [⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_13_33
private lemma hU_even_a14 (b : Fin 35) (hab : 14 ≤ b.1) (hpar : (b.1 - 14) % 2 = 0) : checkPolyL3LinB 34 ⟨14, by decide⟩ b fL3Z gL3Z (lsEven ⟨14, by decide⟩ b) (fun J => kQU * qNum J ⟨14, by decide⟩ b + uNum ⟨14, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 35, 14 ≤ y.1 → (y.1 - 14) % 2 = 0 → y.1 ∈ [14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨14, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨14, by decide⟩ ⟨14, by decide⟩ = [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩] from by decide]; exact hPPT_even_14_14
  · have hbe : b = ⟨16, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨14, by decide⟩ ⟨16, by decide⟩ = [⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩] from by decide]; exact hPPT_even_14_16
  · have hbe : b = ⟨18, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨14, by decide⟩ ⟨18, by decide⟩ = [⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_14_18
  · have hbe : b = ⟨20, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨14, by decide⟩ ⟨20, by decide⟩ = [⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_14_20
  · have hbe : b = ⟨22, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨14, by decide⟩ ⟨22, by decide⟩ = [⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_14_22
  · have hbe : b = ⟨24, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨14, by decide⟩ ⟨24, by decide⟩ = [⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_14_24
  · have hbe : b = ⟨26, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨14, by decide⟩ ⟨26, by decide⟩ = [⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_14_26
  · have hbe : b = ⟨28, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨14, by decide⟩ ⟨28, by decide⟩ = [⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_14_28
  · have hbe : b = ⟨30, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨14, by decide⟩ ⟨30, by decide⟩ = [⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_14_30
  · have hbe : b = ⟨32, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨14, by decide⟩ ⟨32, by decide⟩ = [⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_14_32
  · have hbe : b = ⟨34, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨14, by decide⟩ ⟨34, by decide⟩ = [⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_14_34
private lemma hU_even_a15 (b : Fin 35) (hab : 15 ≤ b.1) (hpar : (b.1 - 15) % 2 = 0) : checkPolyL3LinB 34 ⟨15, by decide⟩ b fL3Z gL3Z (lsEven ⟨15, by decide⟩ b) (fun J => kQU * qNum J ⟨15, by decide⟩ b + uNum ⟨15, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 35, 15 ≤ y.1 → (y.1 - 15) % 2 = 0 → y.1 ∈ [15, 17, 19, 21, 23, 25, 27, 29, 31, 33] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨15, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨15, by decide⟩ ⟨15, by decide⟩ = [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩] from by decide]; exact hPPT_even_15_15
  · have hbe : b = ⟨17, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨15, by decide⟩ ⟨17, by decide⟩ = [⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_15_17
  · have hbe : b = ⟨19, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨15, by decide⟩ ⟨19, by decide⟩ = [⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_15_19
  · have hbe : b = ⟨21, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨15, by decide⟩ ⟨21, by decide⟩ = [⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_15_21
  · have hbe : b = ⟨23, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨15, by decide⟩ ⟨23, by decide⟩ = [⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_15_23
  · have hbe : b = ⟨25, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨15, by decide⟩ ⟨25, by decide⟩ = [⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_15_25
  · have hbe : b = ⟨27, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨15, by decide⟩ ⟨27, by decide⟩ = [⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_15_27
  · have hbe : b = ⟨29, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨15, by decide⟩ ⟨29, by decide⟩ = [⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_15_29
  · have hbe : b = ⟨31, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨15, by decide⟩ ⟨31, by decide⟩ = [⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_15_31
  · have hbe : b = ⟨33, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨15, by decide⟩ ⟨33, by decide⟩ = [⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_15_33
private lemma hU_even_a16 (b : Fin 35) (hab : 16 ≤ b.1) (hpar : (b.1 - 16) % 2 = 0) : checkPolyL3LinB 34 ⟨16, by decide⟩ b fL3Z gL3Z (lsEven ⟨16, by decide⟩ b) (fun J => kQU * qNum J ⟨16, by decide⟩ b + uNum ⟨16, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 35, 16 ≤ y.1 → (y.1 - 16) % 2 = 0 → y.1 ∈ [16, 18, 20, 22, 24, 26, 28, 30, 32, 34] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨16, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨16, by decide⟩ ⟨16, by decide⟩ = [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_16_16
  · have hbe : b = ⟨18, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨16, by decide⟩ ⟨18, by decide⟩ = [⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_16_18
  · have hbe : b = ⟨20, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨16, by decide⟩ ⟨20, by decide⟩ = [⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_16_20
  · have hbe : b = ⟨22, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨16, by decide⟩ ⟨22, by decide⟩ = [⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_16_22
  · have hbe : b = ⟨24, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨16, by decide⟩ ⟨24, by decide⟩ = [⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_16_24
  · have hbe : b = ⟨26, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨16, by decide⟩ ⟨26, by decide⟩ = [⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_16_26
  · have hbe : b = ⟨28, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨16, by decide⟩ ⟨28, by decide⟩ = [⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_16_28
  · have hbe : b = ⟨30, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨16, by decide⟩ ⟨30, by decide⟩ = [⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_16_30
  · have hbe : b = ⟨32, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨16, by decide⟩ ⟨32, by decide⟩ = [⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_16_32
  · have hbe : b = ⟨34, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨16, by decide⟩ ⟨34, by decide⟩ = [⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_16_34
private lemma hU_even_a17 (b : Fin 35) (hab : 17 ≤ b.1) (hpar : (b.1 - 17) % 2 = 0) : checkPolyL3LinB 34 ⟨17, by decide⟩ b fL3Z gL3Z (lsEven ⟨17, by decide⟩ b) (fun J => kQU * qNum J ⟨17, by decide⟩ b + uNum ⟨17, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 35, 17 ≤ y.1 → (y.1 - 17) % 2 = 0 → y.1 ∈ [17, 19, 21, 23, 25, 27, 29, 31, 33] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨17, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨17, by decide⟩ ⟨17, by decide⟩ = [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_17_17
  · have hbe : b = ⟨19, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨17, by decide⟩ ⟨19, by decide⟩ = [⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_17_19
  · have hbe : b = ⟨21, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨17, by decide⟩ ⟨21, by decide⟩ = [⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_17_21
  · have hbe : b = ⟨23, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨17, by decide⟩ ⟨23, by decide⟩ = [⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_17_23
  · have hbe : b = ⟨25, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨17, by decide⟩ ⟨25, by decide⟩ = [⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_17_25
  · have hbe : b = ⟨27, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨17, by decide⟩ ⟨27, by decide⟩ = [⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_17_27
  · have hbe : b = ⟨29, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨17, by decide⟩ ⟨29, by decide⟩ = [⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_17_29
  · have hbe : b = ⟨31, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨17, by decide⟩ ⟨31, by decide⟩ = [⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_17_31
  · have hbe : b = ⟨33, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨17, by decide⟩ ⟨33, by decide⟩ = [⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_17_33
private lemma hU_even_a18 (b : Fin 35) (hab : 18 ≤ b.1) (hpar : (b.1 - 18) % 2 = 0) : checkPolyL3LinB 34 ⟨18, by decide⟩ b fL3Z gL3Z (lsEven ⟨18, by decide⟩ b) (fun J => kQU * qNum J ⟨18, by decide⟩ b + uNum ⟨18, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 35, 18 ≤ y.1 → (y.1 - 18) % 2 = 0 → y.1 ∈ [18, 20, 22, 24, 26, 28, 30, 32, 34] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨18, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨18, by decide⟩ ⟨18, by decide⟩ = [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_18_18
  · have hbe : b = ⟨20, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨18, by decide⟩ ⟨20, by decide⟩ = [⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_18_20
  · have hbe : b = ⟨22, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨18, by decide⟩ ⟨22, by decide⟩ = [⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_18_22
  · have hbe : b = ⟨24, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨18, by decide⟩ ⟨24, by decide⟩ = [⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_18_24
  · have hbe : b = ⟨26, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨18, by decide⟩ ⟨26, by decide⟩ = [⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_18_26
  · have hbe : b = ⟨28, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨18, by decide⟩ ⟨28, by decide⟩ = [⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_18_28
  · have hbe : b = ⟨30, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨18, by decide⟩ ⟨30, by decide⟩ = [⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_18_30
  · have hbe : b = ⟨32, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨18, by decide⟩ ⟨32, by decide⟩ = [⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_18_32
  · have hbe : b = ⟨34, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨18, by decide⟩ ⟨34, by decide⟩ = [⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_18_34
private lemma hU_even_a19 (b : Fin 35) (hab : 19 ≤ b.1) (hpar : (b.1 - 19) % 2 = 0) : checkPolyL3LinB 34 ⟨19, by decide⟩ b fL3Z gL3Z (lsEven ⟨19, by decide⟩ b) (fun J => kQU * qNum J ⟨19, by decide⟩ b + uNum ⟨19, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 35, 19 ≤ y.1 → (y.1 - 19) % 2 = 0 → y.1 ∈ [19, 21, 23, 25, 27, 29, 31, 33] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨19, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨19, by decide⟩ ⟨19, by decide⟩ = [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_19_19
  · have hbe : b = ⟨21, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨19, by decide⟩ ⟨21, by decide⟩ = [⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_19_21
  · have hbe : b = ⟨23, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨19, by decide⟩ ⟨23, by decide⟩ = [⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_19_23
  · have hbe : b = ⟨25, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨19, by decide⟩ ⟨25, by decide⟩ = [⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_19_25
  · have hbe : b = ⟨27, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨19, by decide⟩ ⟨27, by decide⟩ = [⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_19_27
  · have hbe : b = ⟨29, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨19, by decide⟩ ⟨29, by decide⟩ = [⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_19_29
  · have hbe : b = ⟨31, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨19, by decide⟩ ⟨31, by decide⟩ = [⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_19_31
  · have hbe : b = ⟨33, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨19, by decide⟩ ⟨33, by decide⟩ = [⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_19_33
private lemma hU_even_a20 (b : Fin 35) (hab : 20 ≤ b.1) (hpar : (b.1 - 20) % 2 = 0) : checkPolyL3LinB 34 ⟨20, by decide⟩ b fL3Z gL3Z (lsEven ⟨20, by decide⟩ b) (fun J => kQU * qNum J ⟨20, by decide⟩ b + uNum ⟨20, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 35, 20 ≤ y.1 → (y.1 - 20) % 2 = 0 → y.1 ∈ [20, 22, 24, 26, 28, 30, 32, 34] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨20, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨20, by decide⟩ ⟨20, by decide⟩ = [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_20_20
  · have hbe : b = ⟨22, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨20, by decide⟩ ⟨22, by decide⟩ = [⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_20_22
  · have hbe : b = ⟨24, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨20, by decide⟩ ⟨24, by decide⟩ = [⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_20_24
  · have hbe : b = ⟨26, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨20, by decide⟩ ⟨26, by decide⟩ = [⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_20_26
  · have hbe : b = ⟨28, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨20, by decide⟩ ⟨28, by decide⟩ = [⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_20_28
  · have hbe : b = ⟨30, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨20, by decide⟩ ⟨30, by decide⟩ = [⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_20_30
  · have hbe : b = ⟨32, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨20, by decide⟩ ⟨32, by decide⟩ = [⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_20_32
  · have hbe : b = ⟨34, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨20, by decide⟩ ⟨34, by decide⟩ = [⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_20_34
private lemma hU_even_a21 (b : Fin 35) (hab : 21 ≤ b.1) (hpar : (b.1 - 21) % 2 = 0) : checkPolyL3LinB 34 ⟨21, by decide⟩ b fL3Z gL3Z (lsEven ⟨21, by decide⟩ b) (fun J => kQU * qNum J ⟨21, by decide⟩ b + uNum ⟨21, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 35, 21 ≤ y.1 → (y.1 - 21) % 2 = 0 → y.1 ∈ [21, 23, 25, 27, 29, 31, 33] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨21, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨21, by decide⟩ ⟨21, by decide⟩ = [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_21_21
  · have hbe : b = ⟨23, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨21, by decide⟩ ⟨23, by decide⟩ = [⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_21_23
  · have hbe : b = ⟨25, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨21, by decide⟩ ⟨25, by decide⟩ = [⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_21_25
  · have hbe : b = ⟨27, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨21, by decide⟩ ⟨27, by decide⟩ = [⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_21_27
  · have hbe : b = ⟨29, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨21, by decide⟩ ⟨29, by decide⟩ = [⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_21_29
  · have hbe : b = ⟨31, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨21, by decide⟩ ⟨31, by decide⟩ = [⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_21_31
  · have hbe : b = ⟨33, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨21, by decide⟩ ⟨33, by decide⟩ = [⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_21_33
private lemma hU_even_a22 (b : Fin 35) (hab : 22 ≤ b.1) (hpar : (b.1 - 22) % 2 = 0) : checkPolyL3LinB 34 ⟨22, by decide⟩ b fL3Z gL3Z (lsEven ⟨22, by decide⟩ b) (fun J => kQU * qNum J ⟨22, by decide⟩ b + uNum ⟨22, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 35, 22 ≤ y.1 → (y.1 - 22) % 2 = 0 → y.1 ∈ [22, 24, 26, 28, 30, 32, 34] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨22, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨22, by decide⟩ ⟨22, by decide⟩ = [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_22_22
  · have hbe : b = ⟨24, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨22, by decide⟩ ⟨24, by decide⟩ = [⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_22_24
  · have hbe : b = ⟨26, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨22, by decide⟩ ⟨26, by decide⟩ = [⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_22_26
  · have hbe : b = ⟨28, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨22, by decide⟩ ⟨28, by decide⟩ = [⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_22_28
  · have hbe : b = ⟨30, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨22, by decide⟩ ⟨30, by decide⟩ = [⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_22_30
  · have hbe : b = ⟨32, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨22, by decide⟩ ⟨32, by decide⟩ = [⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_22_32
  · have hbe : b = ⟨34, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨22, by decide⟩ ⟨34, by decide⟩ = [⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_22_34
private lemma hU_even_a23 (b : Fin 35) (hab : 23 ≤ b.1) (hpar : (b.1 - 23) % 2 = 0) : checkPolyL3LinB 34 ⟨23, by decide⟩ b fL3Z gL3Z (lsEven ⟨23, by decide⟩ b) (fun J => kQU * qNum J ⟨23, by decide⟩ b + uNum ⟨23, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 35, 23 ≤ y.1 → (y.1 - 23) % 2 = 0 → y.1 ∈ [23, 25, 27, 29, 31, 33] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨23, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨23, by decide⟩ ⟨23, by decide⟩ = [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_23_23
  · have hbe : b = ⟨25, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨23, by decide⟩ ⟨25, by decide⟩ = [⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_23_25
  · have hbe : b = ⟨27, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨23, by decide⟩ ⟨27, by decide⟩ = [⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_23_27
  · have hbe : b = ⟨29, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨23, by decide⟩ ⟨29, by decide⟩ = [⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_23_29
  · have hbe : b = ⟨31, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨23, by decide⟩ ⟨31, by decide⟩ = [⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_23_31
  · have hbe : b = ⟨33, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨23, by decide⟩ ⟨33, by decide⟩ = [⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_23_33
private lemma hU_even_a24 (b : Fin 35) (hab : 24 ≤ b.1) (hpar : (b.1 - 24) % 2 = 0) : checkPolyL3LinB 34 ⟨24, by decide⟩ b fL3Z gL3Z (lsEven ⟨24, by decide⟩ b) (fun J => kQU * qNum J ⟨24, by decide⟩ b + uNum ⟨24, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 35, 24 ≤ y.1 → (y.1 - 24) % 2 = 0 → y.1 ∈ [24, 26, 28, 30, 32, 34] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨24, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨24, by decide⟩ ⟨24, by decide⟩ = [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_24_24
  · have hbe : b = ⟨26, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨24, by decide⟩ ⟨26, by decide⟩ = [⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_24_26
  · have hbe : b = ⟨28, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨24, by decide⟩ ⟨28, by decide⟩ = [⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_24_28
  · have hbe : b = ⟨30, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨24, by decide⟩ ⟨30, by decide⟩ = [⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_24_30
  · have hbe : b = ⟨32, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨24, by decide⟩ ⟨32, by decide⟩ = [⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_24_32
  · have hbe : b = ⟨34, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨24, by decide⟩ ⟨34, by decide⟩ = [⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_24_34
private lemma hU_even_a25 (b : Fin 35) (hab : 25 ≤ b.1) (hpar : (b.1 - 25) % 2 = 0) : checkPolyL3LinB 34 ⟨25, by decide⟩ b fL3Z gL3Z (lsEven ⟨25, by decide⟩ b) (fun J => kQU * qNum J ⟨25, by decide⟩ b + uNum ⟨25, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 35, 25 ≤ y.1 → (y.1 - 25) % 2 = 0 → y.1 ∈ [25, 27, 29, 31, 33] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb
  · have hbe : b = ⟨25, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨25, by decide⟩ ⟨25, by decide⟩ = [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_25_25
  · have hbe : b = ⟨27, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨25, by decide⟩ ⟨27, by decide⟩ = [⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_25_27
  · have hbe : b = ⟨29, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨25, by decide⟩ ⟨29, by decide⟩ = [⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_25_29
  · have hbe : b = ⟨31, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨25, by decide⟩ ⟨31, by decide⟩ = [⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_25_31
  · have hbe : b = ⟨33, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨25, by decide⟩ ⟨33, by decide⟩ = [⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_25_33
private lemma hU_even_a26 (b : Fin 35) (hab : 26 ≤ b.1) (hpar : (b.1 - 26) % 2 = 0) : checkPolyL3LinB 34 ⟨26, by decide⟩ b fL3Z gL3Z (lsEven ⟨26, by decide⟩ b) (fun J => kQU * qNum J ⟨26, by decide⟩ b + uNum ⟨26, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 35, 26 ≤ y.1 → (y.1 - 26) % 2 = 0 → y.1 ∈ [26, 28, 30, 32, 34] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb
  · have hbe : b = ⟨26, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨26, by decide⟩ ⟨26, by decide⟩ = [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_26_26
  · have hbe : b = ⟨28, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨26, by decide⟩ ⟨28, by decide⟩ = [⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_26_28
  · have hbe : b = ⟨30, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨26, by decide⟩ ⟨30, by decide⟩ = [⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_26_30
  · have hbe : b = ⟨32, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨26, by decide⟩ ⟨32, by decide⟩ = [⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_26_32
  · have hbe : b = ⟨34, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨26, by decide⟩ ⟨34, by decide⟩ = [⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_26_34
private lemma hU_even_a27 (b : Fin 35) (hab : 27 ≤ b.1) (hpar : (b.1 - 27) % 2 = 0) : checkPolyL3LinB 34 ⟨27, by decide⟩ b fL3Z gL3Z (lsEven ⟨27, by decide⟩ b) (fun J => kQU * qNum J ⟨27, by decide⟩ b + uNum ⟨27, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 35, 27 ≤ y.1 → (y.1 - 27) % 2 = 0 → y.1 ∈ [27, 29, 31, 33] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb
  · have hbe : b = ⟨27, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨27, by decide⟩ ⟨27, by decide⟩ = [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_27_27
  · have hbe : b = ⟨29, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨27, by decide⟩ ⟨29, by decide⟩ = [⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_27_29
  · have hbe : b = ⟨31, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨27, by decide⟩ ⟨31, by decide⟩ = [⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_27_31
  · have hbe : b = ⟨33, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨27, by decide⟩ ⟨33, by decide⟩ = [⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_27_33
private lemma hU_even_a28 (b : Fin 35) (hab : 28 ≤ b.1) (hpar : (b.1 - 28) % 2 = 0) : checkPolyL3LinB 34 ⟨28, by decide⟩ b fL3Z gL3Z (lsEven ⟨28, by decide⟩ b) (fun J => kQU * qNum J ⟨28, by decide⟩ b + uNum ⟨28, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 35, 28 ≤ y.1 → (y.1 - 28) % 2 = 0 → y.1 ∈ [28, 30, 32, 34] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb
  · have hbe : b = ⟨28, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨28, by decide⟩ ⟨28, by decide⟩ = [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_28_28
  · have hbe : b = ⟨30, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨28, by decide⟩ ⟨30, by decide⟩ = [⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_28_30
  · have hbe : b = ⟨32, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨28, by decide⟩ ⟨32, by decide⟩ = [⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_28_32
  · have hbe : b = ⟨34, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨28, by decide⟩ ⟨34, by decide⟩ = [⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_28_34
private lemma hU_even_a29 (b : Fin 35) (hab : 29 ≤ b.1) (hpar : (b.1 - 29) % 2 = 0) : checkPolyL3LinB 34 ⟨29, by decide⟩ b fL3Z gL3Z (lsEven ⟨29, by decide⟩ b) (fun J => kQU * qNum J ⟨29, by decide⟩ b + uNum ⟨29, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 35, 29 ≤ y.1 → (y.1 - 29) % 2 = 0 → y.1 ∈ [29, 31, 33] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb
  · have hbe : b = ⟨29, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨29, by decide⟩ ⟨29, by decide⟩ = [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_29_29
  · have hbe : b = ⟨31, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨29, by decide⟩ ⟨31, by decide⟩ = [⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_29_31
  · have hbe : b = ⟨33, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨29, by decide⟩ ⟨33, by decide⟩ = [⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_29_33
private lemma hU_even_a30 (b : Fin 35) (hab : 30 ≤ b.1) (hpar : (b.1 - 30) % 2 = 0) : checkPolyL3LinB 34 ⟨30, by decide⟩ b fL3Z gL3Z (lsEven ⟨30, by decide⟩ b) (fun J => kQU * qNum J ⟨30, by decide⟩ b + uNum ⟨30, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 35, 30 ≤ y.1 → (y.1 - 30) % 2 = 0 → y.1 ∈ [30, 32, 34] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb
  · have hbe : b = ⟨30, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨30, by decide⟩ ⟨30, by decide⟩ = [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_30_30
  · have hbe : b = ⟨32, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨30, by decide⟩ ⟨32, by decide⟩ = [⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_30_32
  · have hbe : b = ⟨34, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨30, by decide⟩ ⟨34, by decide⟩ = [⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_30_34
private lemma hU_even_a31 (b : Fin 35) (hab : 31 ≤ b.1) (hpar : (b.1 - 31) % 2 = 0) : checkPolyL3LinB 34 ⟨31, by decide⟩ b fL3Z gL3Z (lsEven ⟨31, by decide⟩ b) (fun J => kQU * qNum J ⟨31, by decide⟩ b + uNum ⟨31, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 35, 31 ≤ y.1 → (y.1 - 31) % 2 = 0 → y.1 ∈ [31, 33] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb
  · have hbe : b = ⟨31, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨31, by decide⟩ ⟨31, by decide⟩ = [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_31_31
  · have hbe : b = ⟨33, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨31, by decide⟩ ⟨33, by decide⟩ = [⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_31_33
private lemma hU_even_a32 (b : Fin 35) (hab : 32 ≤ b.1) (hpar : (b.1 - 32) % 2 = 0) : checkPolyL3LinB 34 ⟨32, by decide⟩ b fL3Z gL3Z (lsEven ⟨32, by decide⟩ b) (fun J => kQU * qNum J ⟨32, by decide⟩ b + uNum ⟨32, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 35, 32 ≤ y.1 → (y.1 - 32) % 2 = 0 → y.1 ∈ [32, 34] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb
  · have hbe : b = ⟨32, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨32, by decide⟩ ⟨32, by decide⟩ = [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_32_32
  · have hbe : b = ⟨34, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨32, by decide⟩ ⟨34, by decide⟩ = [⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_32_34
private lemma hU_even_a33 (b : Fin 35) (hab : 33 ≤ b.1) (hpar : (b.1 - 33) % 2 = 0) : checkPolyL3LinB 34 ⟨33, by decide⟩ b fL3Z gL3Z (lsEven ⟨33, by decide⟩ b) (fun J => kQU * qNum J ⟨33, by decide⟩ b + uNum ⟨33, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 35, 33 ≤ y.1 → (y.1 - 33) % 2 = 0 → y.1 ∈ [33] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  have hbe : b = ⟨33, by decide⟩ := Fin.ext hmem
  rw [hbe, show lsEven ⟨33, by decide⟩ ⟨33, by decide⟩ = [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_33_33
private lemma hU_even_a34 (b : Fin 35) (hab : 34 ≤ b.1) (hpar : (b.1 - 34) % 2 = 0) : checkPolyL3LinB 34 ⟨34, by decide⟩ b fL3Z gL3Z (lsEven ⟨34, by decide⟩ b) (fun J => kQU * qNum J ⟨34, by decide⟩ b + uNum ⟨34, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 35, 34 ≤ y.1 → (y.1 - 34) % 2 = 0 → y.1 ∈ [34] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  have hbe : b = ⟨34, by decide⟩ := Fin.ext hmem
  rw [hbe, show lsEven ⟨34, by decide⟩ ⟨34, by decide⟩ = [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩, ⟨34, by decide⟩] from by decide]; exact hPPT_even_34_34

private lemma hU_even_all (a b : Fin 35) (hab : a.1 ≤ b.1) :
    ∀ J2 : Fin 103, polyL3Rat 34 a.1 b.1 (L3_up_fac fL3Z a b) (L3_dn_fac gL3Z a b) (lsEven a b)
      (fun J => ((qNum J a b : ℚ) / (roundDen : ℚ)) + ((uNum a b J : ℚ) / (DU : ℚ))) J2 = 0 := by
  have hRDne : (roundDen : ℚ) ≠ 0 := (show (0 : ℚ) < (roundDen : ℚ) by exact_mod_cast hConst_pos.1).ne'
  have hDUne : (DU : ℚ) ≠ 0 := (show (0 : ℚ) < (DU : ℚ) by exact_mod_cast hConst_pos.2.2.2.1).ne'
  have hkQ : (kQU : ℚ) * (roundDen : ℚ) = (DU : ℚ) := by exact_mod_cast hConst_pos.2.2.2.2
  have hfun : (fun J : Fin 103 => ((qNum J a b : ℚ) / (roundDen : ℚ)) + ((uNum a b J : ℚ) / (DU : ℚ))) =
      (fun J : Fin 103 => ((kQU * qNum J a b + uNum a b J : ℤ) : ℚ) / (DU : ℚ)) := by
    have hKne : (kQU : ℚ) ≠ 0 := fun h => hDUne (by rw [← hkQ, h, zero_mul])
    funext J; rw [← hkQ]; push_cast; field_simp [hRDne, hKne]
  rw [hfun]
  by_cases hpar : (b.1 - a.1) % 2 = 0
  · have hchk : checkPolyL3LinB 34 a b fL3Z gL3Z (lsEven a b)
        (fun J => kQU * qNum J a b + uNum a b J) = true := by
      have hmem := mem_finN a; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha
      · have hae : a = ⟨0, by decide⟩ := Fin.ext ha; rw [hae] at hab hpar ⊢; exact hU_even_a0 b hab hpar
      · have hae : a = ⟨1, by decide⟩ := Fin.ext ha; rw [hae] at hab hpar ⊢; exact hU_even_a1 b hab hpar
      · have hae : a = ⟨2, by decide⟩ := Fin.ext ha; rw [hae] at hab hpar ⊢; exact hU_even_a2 b hab hpar
      · have hae : a = ⟨3, by decide⟩ := Fin.ext ha; rw [hae] at hab hpar ⊢; exact hU_even_a3 b hab hpar
      · have hae : a = ⟨4, by decide⟩ := Fin.ext ha; rw [hae] at hab hpar ⊢; exact hU_even_a4 b hab hpar
      · have hae : a = ⟨5, by decide⟩ := Fin.ext ha; rw [hae] at hab hpar ⊢; exact hU_even_a5 b hab hpar
      · have hae : a = ⟨6, by decide⟩ := Fin.ext ha; rw [hae] at hab hpar ⊢; exact hU_even_a6 b hab hpar
      · have hae : a = ⟨7, by decide⟩ := Fin.ext ha; rw [hae] at hab hpar ⊢; exact hU_even_a7 b hab hpar
      · have hae : a = ⟨8, by decide⟩ := Fin.ext ha; rw [hae] at hab hpar ⊢; exact hU_even_a8 b hab hpar
      · have hae : a = ⟨9, by decide⟩ := Fin.ext ha; rw [hae] at hab hpar ⊢; exact hU_even_a9 b hab hpar
      · have hae : a = ⟨10, by decide⟩ := Fin.ext ha; rw [hae] at hab hpar ⊢; exact hU_even_a10 b hab hpar
      · have hae : a = ⟨11, by decide⟩ := Fin.ext ha; rw [hae] at hab hpar ⊢; exact hU_even_a11 b hab hpar
      · have hae : a = ⟨12, by decide⟩ := Fin.ext ha; rw [hae] at hab hpar ⊢; exact hU_even_a12 b hab hpar
      · have hae : a = ⟨13, by decide⟩ := Fin.ext ha; rw [hae] at hab hpar ⊢; exact hU_even_a13 b hab hpar
      · have hae : a = ⟨14, by decide⟩ := Fin.ext ha; rw [hae] at hab hpar ⊢; exact hU_even_a14 b hab hpar
      · have hae : a = ⟨15, by decide⟩ := Fin.ext ha; rw [hae] at hab hpar ⊢; exact hU_even_a15 b hab hpar
      · have hae : a = ⟨16, by decide⟩ := Fin.ext ha; rw [hae] at hab hpar ⊢; exact hU_even_a16 b hab hpar
      · have hae : a = ⟨17, by decide⟩ := Fin.ext ha; rw [hae] at hab hpar ⊢; exact hU_even_a17 b hab hpar
      · have hae : a = ⟨18, by decide⟩ := Fin.ext ha; rw [hae] at hab hpar ⊢; exact hU_even_a18 b hab hpar
      · have hae : a = ⟨19, by decide⟩ := Fin.ext ha; rw [hae] at hab hpar ⊢; exact hU_even_a19 b hab hpar
      · have hae : a = ⟨20, by decide⟩ := Fin.ext ha; rw [hae] at hab hpar ⊢; exact hU_even_a20 b hab hpar
      · have hae : a = ⟨21, by decide⟩ := Fin.ext ha; rw [hae] at hab hpar ⊢; exact hU_even_a21 b hab hpar
      · have hae : a = ⟨22, by decide⟩ := Fin.ext ha; rw [hae] at hab hpar ⊢; exact hU_even_a22 b hab hpar
      · have hae : a = ⟨23, by decide⟩ := Fin.ext ha; rw [hae] at hab hpar ⊢; exact hU_even_a23 b hab hpar
      · have hae : a = ⟨24, by decide⟩ := Fin.ext ha; rw [hae] at hab hpar ⊢; exact hU_even_a24 b hab hpar
      · have hae : a = ⟨25, by decide⟩ := Fin.ext ha; rw [hae] at hab hpar ⊢; exact hU_even_a25 b hab hpar
      · have hae : a = ⟨26, by decide⟩ := Fin.ext ha; rw [hae] at hab hpar ⊢; exact hU_even_a26 b hab hpar
      · have hae : a = ⟨27, by decide⟩ := Fin.ext ha; rw [hae] at hab hpar ⊢; exact hU_even_a27 b hab hpar
      · have hae : a = ⟨28, by decide⟩ := Fin.ext ha; rw [hae] at hab hpar ⊢; exact hU_even_a28 b hab hpar
      · have hae : a = ⟨29, by decide⟩ := Fin.ext ha; rw [hae] at hab hpar ⊢; exact hU_even_a29 b hab hpar
      · have hae : a = ⟨30, by decide⟩ := Fin.ext ha; rw [hae] at hab hpar ⊢; exact hU_even_a30 b hab hpar
      · have hae : a = ⟨31, by decide⟩ := Fin.ext ha; rw [hae] at hab hpar ⊢; exact hU_even_a31 b hab hpar
      · have hae : a = ⟨32, by decide⟩ := Fin.ext ha; rw [hae] at hab hpar ⊢; exact hU_even_a32 b hab hpar
      · have hae : a = ⟨33, by decide⟩ := Fin.ext ha; rw [hae] at hab hpar ⊢; exact hU_even_a33 b hab hpar
      · have hae : a = ⟨34, by decide⟩ := Fin.ext ha; rw [hae] at hab hpar ⊢; exact hU_even_a34 b hab hpar
    exact polyL3Rat_eq_zero_of_linB a b fL3Z gL3Z (lsEven a b) (DU : ℚ) hDUne _ (fun J hnv => by rw [hQ_suppZ J a b hnv, hU_suppZ a b J hnv]; simp) hchk
  · intro J2
    have hls : lsEven a b = [] := by unfold lsEven; rw [if_neg (fun h => hpar h.2)]
    have hq0 : qNum J2 a b = 0 := hQ_par_all J2 a b (by omega)
    have hu0 : uNum a b J2 = 0 := by
      have hidx : allFin (fun x : Fin 35 => allFin (fun y : Fin 35 =>
        if decide (x.1 ≤ y.1 ∧ (y.1 - x.1) % 2 ≠ 0) then !decide (0 ≤ (uIdxArr.getD x.1 []).getD y.1 (-1)) else true)) = true := by decide
      have h1 := allFin_true (allFin_true hidx a) b
      rw [if_pos (by simp [hab, hpar])] at h1; simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h1
      unfold uNum; rw [if_neg h1]
    rw [hls]; simp [polyL3Rat, hq0, hu0]

private lemma hU_odd_a0 (b : Fin 35) (hab : 0 ≤ b.1) (hpar : (b.1 - 0) % 2 = 0) : checkPolyL3LinB 34 ⟨0, by decide⟩ b fL3Z gL3Z (lsOdd ⟨0, by decide⟩ b) (fun J => kQU * qNum J ⟨0, by decide⟩ b - uNum ⟨0, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 35, 0 ≤ y.1 → (y.1 - 0) % 2 = 0 → y.1 ∈ [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨0, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨0, by decide⟩ ⟨0, by decide⟩ = [] from by decide]; exact hPPT_odd_0_0
  · have hbe : b = ⟨2, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨0, by decide⟩ ⟨2, by decide⟩ = [] from by decide]; exact hPPT_odd_0_2
  · have hbe : b = ⟨4, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨0, by decide⟩ ⟨4, by decide⟩ = [] from by decide]; exact hPPT_odd_0_4
  · have hbe : b = ⟨6, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨0, by decide⟩ ⟨6, by decide⟩ = [] from by decide]; exact hPPT_odd_0_6
  · have hbe : b = ⟨8, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨0, by decide⟩ ⟨8, by decide⟩ = [] from by decide]; exact hPPT_odd_0_8
  · have hbe : b = ⟨10, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨0, by decide⟩ ⟨10, by decide⟩ = [] from by decide]; exact hPPT_odd_0_10
  · have hbe : b = ⟨12, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨0, by decide⟩ ⟨12, by decide⟩ = [] from by decide]; exact hPPT_odd_0_12
  · have hbe : b = ⟨14, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨0, by decide⟩ ⟨14, by decide⟩ = [] from by decide]; exact hPPT_odd_0_14
  · have hbe : b = ⟨16, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨0, by decide⟩ ⟨16, by decide⟩ = [] from by decide]; exact hPPT_odd_0_16
  · have hbe : b = ⟨18, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨0, by decide⟩ ⟨18, by decide⟩ = [] from by decide]; exact hPPT_odd_0_18
  · have hbe : b = ⟨20, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨0, by decide⟩ ⟨20, by decide⟩ = [] from by decide]; exact hPPT_odd_0_20
  · have hbe : b = ⟨22, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨0, by decide⟩ ⟨22, by decide⟩ = [] from by decide]; exact hPPT_odd_0_22
  · have hbe : b = ⟨24, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨0, by decide⟩ ⟨24, by decide⟩ = [] from by decide]; exact hPPT_odd_0_24
  · have hbe : b = ⟨26, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨0, by decide⟩ ⟨26, by decide⟩ = [] from by decide]; exact hPPT_odd_0_26
  · have hbe : b = ⟨28, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨0, by decide⟩ ⟨28, by decide⟩ = [] from by decide]; exact hPPT_odd_0_28
  · have hbe : b = ⟨30, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨0, by decide⟩ ⟨30, by decide⟩ = [] from by decide]; exact hPPT_odd_0_30
  · have hbe : b = ⟨32, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨0, by decide⟩ ⟨32, by decide⟩ = [] from by decide]; exact hPPT_odd_0_32
  · have hbe : b = ⟨34, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨0, by decide⟩ ⟨34, by decide⟩ = [] from by decide]; exact hPPT_odd_0_34
private lemma hU_odd_a1 (b : Fin 35) (hab : 1 ≤ b.1) (hpar : (b.1 - 1) % 2 = 0) : checkPolyL3LinB 34 ⟨1, by decide⟩ b fL3Z gL3Z (lsOdd ⟨1, by decide⟩ b) (fun J => kQU * qNum J ⟨1, by decide⟩ b - uNum ⟨1, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 35, 1 ≤ y.1 → (y.1 - 1) % 2 = 0 → y.1 ∈ [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨1, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨1, by decide⟩ ⟨1, by decide⟩ = [⟨1, by decide⟩] from by decide]; exact hPPT_odd_1_1
  · have hbe : b = ⟨3, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨1, by decide⟩ ⟨3, by decide⟩ = [⟨3, by decide⟩] from by decide]; exact hPPT_odd_1_3
  · have hbe : b = ⟨5, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨1, by decide⟩ ⟨5, by decide⟩ = [⟨5, by decide⟩] from by decide]; exact hPPT_odd_1_5
  · have hbe : b = ⟨7, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨1, by decide⟩ ⟨7, by decide⟩ = [⟨7, by decide⟩] from by decide]; exact hPPT_odd_1_7
  · have hbe : b = ⟨9, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨1, by decide⟩ ⟨9, by decide⟩ = [⟨9, by decide⟩] from by decide]; exact hPPT_odd_1_9
  · have hbe : b = ⟨11, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨1, by decide⟩ ⟨11, by decide⟩ = [⟨11, by decide⟩] from by decide]; exact hPPT_odd_1_11
  · have hbe : b = ⟨13, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨1, by decide⟩ ⟨13, by decide⟩ = [⟨13, by decide⟩] from by decide]; exact hPPT_odd_1_13
  · have hbe : b = ⟨15, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨1, by decide⟩ ⟨15, by decide⟩ = [⟨15, by decide⟩] from by decide]; exact hPPT_odd_1_15
  · have hbe : b = ⟨17, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨1, by decide⟩ ⟨17, by decide⟩ = [⟨17, by decide⟩] from by decide]; exact hPPT_odd_1_17
  · have hbe : b = ⟨19, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨1, by decide⟩ ⟨19, by decide⟩ = [⟨19, by decide⟩] from by decide]; exact hPPT_odd_1_19
  · have hbe : b = ⟨21, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨1, by decide⟩ ⟨21, by decide⟩ = [⟨21, by decide⟩] from by decide]; exact hPPT_odd_1_21
  · have hbe : b = ⟨23, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨1, by decide⟩ ⟨23, by decide⟩ = [⟨23, by decide⟩] from by decide]; exact hPPT_odd_1_23
  · have hbe : b = ⟨25, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨1, by decide⟩ ⟨25, by decide⟩ = [⟨25, by decide⟩] from by decide]; exact hPPT_odd_1_25
  · have hbe : b = ⟨27, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨1, by decide⟩ ⟨27, by decide⟩ = [⟨27, by decide⟩] from by decide]; exact hPPT_odd_1_27
  · have hbe : b = ⟨29, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨1, by decide⟩ ⟨29, by decide⟩ = [⟨29, by decide⟩] from by decide]; exact hPPT_odd_1_29
  · have hbe : b = ⟨31, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨1, by decide⟩ ⟨31, by decide⟩ = [⟨31, by decide⟩] from by decide]; exact hPPT_odd_1_31
  · have hbe : b = ⟨33, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨1, by decide⟩ ⟨33, by decide⟩ = [⟨33, by decide⟩] from by decide]; exact hPPT_odd_1_33
private lemma hU_odd_a2 (b : Fin 35) (hab : 2 ≤ b.1) (hpar : (b.1 - 2) % 2 = 0) : checkPolyL3LinB 34 ⟨2, by decide⟩ b fL3Z gL3Z (lsOdd ⟨2, by decide⟩ b) (fun J => kQU * qNum J ⟨2, by decide⟩ b - uNum ⟨2, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 35, 2 ≤ y.1 → (y.1 - 2) % 2 = 0 → y.1 ∈ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨2, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨2, by decide⟩ ⟨2, by decide⟩ = [⟨1, by decide⟩, ⟨3, by decide⟩] from by decide]; exact hPPT_odd_2_2
  · have hbe : b = ⟨4, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨2, by decide⟩ ⟨4, by decide⟩ = [⟨3, by decide⟩, ⟨5, by decide⟩] from by decide]; exact hPPT_odd_2_4
  · have hbe : b = ⟨6, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨2, by decide⟩ ⟨6, by decide⟩ = [⟨5, by decide⟩, ⟨7, by decide⟩] from by decide]; exact hPPT_odd_2_6
  · have hbe : b = ⟨8, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨2, by decide⟩ ⟨8, by decide⟩ = [⟨7, by decide⟩, ⟨9, by decide⟩] from by decide]; exact hPPT_odd_2_8
  · have hbe : b = ⟨10, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨2, by decide⟩ ⟨10, by decide⟩ = [⟨9, by decide⟩, ⟨11, by decide⟩] from by decide]; exact hPPT_odd_2_10
  · have hbe : b = ⟨12, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨2, by decide⟩ ⟨12, by decide⟩ = [⟨11, by decide⟩, ⟨13, by decide⟩] from by decide]; exact hPPT_odd_2_12
  · have hbe : b = ⟨14, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨2, by decide⟩ ⟨14, by decide⟩ = [⟨13, by decide⟩, ⟨15, by decide⟩] from by decide]; exact hPPT_odd_2_14
  · have hbe : b = ⟨16, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨2, by decide⟩ ⟨16, by decide⟩ = [⟨15, by decide⟩, ⟨17, by decide⟩] from by decide]; exact hPPT_odd_2_16
  · have hbe : b = ⟨18, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨2, by decide⟩ ⟨18, by decide⟩ = [⟨17, by decide⟩, ⟨19, by decide⟩] from by decide]; exact hPPT_odd_2_18
  · have hbe : b = ⟨20, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨2, by decide⟩ ⟨20, by decide⟩ = [⟨19, by decide⟩, ⟨21, by decide⟩] from by decide]; exact hPPT_odd_2_20
  · have hbe : b = ⟨22, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨2, by decide⟩ ⟨22, by decide⟩ = [⟨21, by decide⟩, ⟨23, by decide⟩] from by decide]; exact hPPT_odd_2_22
  · have hbe : b = ⟨24, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨2, by decide⟩ ⟨24, by decide⟩ = [⟨23, by decide⟩, ⟨25, by decide⟩] from by decide]; exact hPPT_odd_2_24
  · have hbe : b = ⟨26, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨2, by decide⟩ ⟨26, by decide⟩ = [⟨25, by decide⟩, ⟨27, by decide⟩] from by decide]; exact hPPT_odd_2_26
  · have hbe : b = ⟨28, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨2, by decide⟩ ⟨28, by decide⟩ = [⟨27, by decide⟩, ⟨29, by decide⟩] from by decide]; exact hPPT_odd_2_28
  · have hbe : b = ⟨30, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨2, by decide⟩ ⟨30, by decide⟩ = [⟨29, by decide⟩, ⟨31, by decide⟩] from by decide]; exact hPPT_odd_2_30
  · have hbe : b = ⟨32, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨2, by decide⟩ ⟨32, by decide⟩ = [⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_2_32
  · have hbe : b = ⟨34, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨2, by decide⟩ ⟨34, by decide⟩ = [⟨33, by decide⟩] from by decide]; exact hPPT_odd_2_34
private lemma hU_odd_a3 (b : Fin 35) (hab : 3 ≤ b.1) (hpar : (b.1 - 3) % 2 = 0) : checkPolyL3LinB 34 ⟨3, by decide⟩ b fL3Z gL3Z (lsOdd ⟨3, by decide⟩ b) (fun J => kQU * qNum J ⟨3, by decide⟩ b - uNum ⟨3, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 35, 3 ≤ y.1 → (y.1 - 3) % 2 = 0 → y.1 ∈ [3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨3, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨3, by decide⟩ ⟨3, by decide⟩ = [⟨1, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩] from by decide]; exact hPPT_odd_3_3
  · have hbe : b = ⟨5, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨3, by decide⟩ ⟨5, by decide⟩ = [⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩] from by decide]; exact hPPT_odd_3_5
  · have hbe : b = ⟨7, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨3, by decide⟩ ⟨7, by decide⟩ = [⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩] from by decide]; exact hPPT_odd_3_7
  · have hbe : b = ⟨9, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨3, by decide⟩ ⟨9, by decide⟩ = [⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩] from by decide]; exact hPPT_odd_3_9
  · have hbe : b = ⟨11, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨3, by decide⟩ ⟨11, by decide⟩ = [⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩] from by decide]; exact hPPT_odd_3_11
  · have hbe : b = ⟨13, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨3, by decide⟩ ⟨13, by decide⟩ = [⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩] from by decide]; exact hPPT_odd_3_13
  · have hbe : b = ⟨15, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨3, by decide⟩ ⟨15, by decide⟩ = [⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩] from by decide]; exact hPPT_odd_3_15
  · have hbe : b = ⟨17, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨3, by decide⟩ ⟨17, by decide⟩ = [⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩] from by decide]; exact hPPT_odd_3_17
  · have hbe : b = ⟨19, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨3, by decide⟩ ⟨19, by decide⟩ = [⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩] from by decide]; exact hPPT_odd_3_19
  · have hbe : b = ⟨21, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨3, by decide⟩ ⟨21, by decide⟩ = [⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩] from by decide]; exact hPPT_odd_3_21
  · have hbe : b = ⟨23, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨3, by decide⟩ ⟨23, by decide⟩ = [⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩] from by decide]; exact hPPT_odd_3_23
  · have hbe : b = ⟨25, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨3, by decide⟩ ⟨25, by decide⟩ = [⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩] from by decide]; exact hPPT_odd_3_25
  · have hbe : b = ⟨27, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨3, by decide⟩ ⟨27, by decide⟩ = [⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩] from by decide]; exact hPPT_odd_3_27
  · have hbe : b = ⟨29, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨3, by decide⟩ ⟨29, by decide⟩ = [⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩] from by decide]; exact hPPT_odd_3_29
  · have hbe : b = ⟨31, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨3, by decide⟩ ⟨31, by decide⟩ = [⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_3_31
  · have hbe : b = ⟨33, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨3, by decide⟩ ⟨33, by decide⟩ = [⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_3_33
private lemma hU_odd_a4 (b : Fin 35) (hab : 4 ≤ b.1) (hpar : (b.1 - 4) % 2 = 0) : checkPolyL3LinB 34 ⟨4, by decide⟩ b fL3Z gL3Z (lsOdd ⟨4, by decide⟩ b) (fun J => kQU * qNum J ⟨4, by decide⟩ b - uNum ⟨4, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 35, 4 ≤ y.1 → (y.1 - 4) % 2 = 0 → y.1 ∈ [4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨4, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨4, by decide⟩ ⟨4, by decide⟩ = [⟨1, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩] from by decide]; exact hPPT_odd_4_4
  · have hbe : b = ⟨6, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨4, by decide⟩ ⟨6, by decide⟩ = [⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩] from by decide]; exact hPPT_odd_4_6
  · have hbe : b = ⟨8, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨4, by decide⟩ ⟨8, by decide⟩ = [⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩] from by decide]; exact hPPT_odd_4_8
  · have hbe : b = ⟨10, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨4, by decide⟩ ⟨10, by decide⟩ = [⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩] from by decide]; exact hPPT_odd_4_10
  · have hbe : b = ⟨12, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨4, by decide⟩ ⟨12, by decide⟩ = [⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩] from by decide]; exact hPPT_odd_4_12
  · have hbe : b = ⟨14, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨4, by decide⟩ ⟨14, by decide⟩ = [⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩] from by decide]; exact hPPT_odd_4_14
  · have hbe : b = ⟨16, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨4, by decide⟩ ⟨16, by decide⟩ = [⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩] from by decide]; exact hPPT_odd_4_16
  · have hbe : b = ⟨18, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨4, by decide⟩ ⟨18, by decide⟩ = [⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩] from by decide]; exact hPPT_odd_4_18
  · have hbe : b = ⟨20, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨4, by decide⟩ ⟨20, by decide⟩ = [⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩] from by decide]; exact hPPT_odd_4_20
  · have hbe : b = ⟨22, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨4, by decide⟩ ⟨22, by decide⟩ = [⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩] from by decide]; exact hPPT_odd_4_22
  · have hbe : b = ⟨24, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨4, by decide⟩ ⟨24, by decide⟩ = [⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩] from by decide]; exact hPPT_odd_4_24
  · have hbe : b = ⟨26, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨4, by decide⟩ ⟨26, by decide⟩ = [⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩] from by decide]; exact hPPT_odd_4_26
  · have hbe : b = ⟨28, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨4, by decide⟩ ⟨28, by decide⟩ = [⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩] from by decide]; exact hPPT_odd_4_28
  · have hbe : b = ⟨30, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨4, by decide⟩ ⟨30, by decide⟩ = [⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_4_30
  · have hbe : b = ⟨32, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨4, by decide⟩ ⟨32, by decide⟩ = [⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_4_32
  · have hbe : b = ⟨34, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨4, by decide⟩ ⟨34, by decide⟩ = [⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_4_34
private lemma hU_odd_a5 (b : Fin 35) (hab : 5 ≤ b.1) (hpar : (b.1 - 5) % 2 = 0) : checkPolyL3LinB 34 ⟨5, by decide⟩ b fL3Z gL3Z (lsOdd ⟨5, by decide⟩ b) (fun J => kQU * qNum J ⟨5, by decide⟩ b - uNum ⟨5, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 35, 5 ≤ y.1 → (y.1 - 5) % 2 = 0 → y.1 ∈ [5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨5, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨5, by decide⟩ ⟨5, by decide⟩ = [⟨1, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩] from by decide]; exact hPPT_odd_5_5
  · have hbe : b = ⟨7, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨5, by decide⟩ ⟨7, by decide⟩ = [⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩] from by decide]; exact hPPT_odd_5_7
  · have hbe : b = ⟨9, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨5, by decide⟩ ⟨9, by decide⟩ = [⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩] from by decide]; exact hPPT_odd_5_9
  · have hbe : b = ⟨11, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨5, by decide⟩ ⟨11, by decide⟩ = [⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩] from by decide]; exact hPPT_odd_5_11
  · have hbe : b = ⟨13, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨5, by decide⟩ ⟨13, by decide⟩ = [⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩] from by decide]; exact hPPT_odd_5_13
  · have hbe : b = ⟨15, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨5, by decide⟩ ⟨15, by decide⟩ = [⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩] from by decide]; exact hPPT_odd_5_15
  · have hbe : b = ⟨17, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨5, by decide⟩ ⟨17, by decide⟩ = [⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩] from by decide]; exact hPPT_odd_5_17
  · have hbe : b = ⟨19, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨5, by decide⟩ ⟨19, by decide⟩ = [⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩] from by decide]; exact hPPT_odd_5_19
  · have hbe : b = ⟨21, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨5, by decide⟩ ⟨21, by decide⟩ = [⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩] from by decide]; exact hPPT_odd_5_21
  · have hbe : b = ⟨23, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨5, by decide⟩ ⟨23, by decide⟩ = [⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩] from by decide]; exact hPPT_odd_5_23
  · have hbe : b = ⟨25, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨5, by decide⟩ ⟨25, by decide⟩ = [⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩] from by decide]; exact hPPT_odd_5_25
  · have hbe : b = ⟨27, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨5, by decide⟩ ⟨27, by decide⟩ = [⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩] from by decide]; exact hPPT_odd_5_27
  · have hbe : b = ⟨29, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨5, by decide⟩ ⟨29, by decide⟩ = [⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_5_29
  · have hbe : b = ⟨31, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨5, by decide⟩ ⟨31, by decide⟩ = [⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_5_31
  · have hbe : b = ⟨33, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨5, by decide⟩ ⟨33, by decide⟩ = [⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_5_33
private lemma hU_odd_a6 (b : Fin 35) (hab : 6 ≤ b.1) (hpar : (b.1 - 6) % 2 = 0) : checkPolyL3LinB 34 ⟨6, by decide⟩ b fL3Z gL3Z (lsOdd ⟨6, by decide⟩ b) (fun J => kQU * qNum J ⟨6, by decide⟩ b - uNum ⟨6, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 35, 6 ≤ y.1 → (y.1 - 6) % 2 = 0 → y.1 ∈ [6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨6, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨6, by decide⟩ ⟨6, by decide⟩ = [⟨1, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩] from by decide]; exact hPPT_odd_6_6
  · have hbe : b = ⟨8, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨6, by decide⟩ ⟨8, by decide⟩ = [⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩] from by decide]; exact hPPT_odd_6_8
  · have hbe : b = ⟨10, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨6, by decide⟩ ⟨10, by decide⟩ = [⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩] from by decide]; exact hPPT_odd_6_10
  · have hbe : b = ⟨12, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨6, by decide⟩ ⟨12, by decide⟩ = [⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩] from by decide]; exact hPPT_odd_6_12
  · have hbe : b = ⟨14, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨6, by decide⟩ ⟨14, by decide⟩ = [⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩] from by decide]; exact hPPT_odd_6_14
  · have hbe : b = ⟨16, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨6, by decide⟩ ⟨16, by decide⟩ = [⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩] from by decide]; exact hPPT_odd_6_16
  · have hbe : b = ⟨18, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨6, by decide⟩ ⟨18, by decide⟩ = [⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩] from by decide]; exact hPPT_odd_6_18
  · have hbe : b = ⟨20, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨6, by decide⟩ ⟨20, by decide⟩ = [⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩] from by decide]; exact hPPT_odd_6_20
  · have hbe : b = ⟨22, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨6, by decide⟩ ⟨22, by decide⟩ = [⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩] from by decide]; exact hPPT_odd_6_22
  · have hbe : b = ⟨24, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨6, by decide⟩ ⟨24, by decide⟩ = [⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩] from by decide]; exact hPPT_odd_6_24
  · have hbe : b = ⟨26, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨6, by decide⟩ ⟨26, by decide⟩ = [⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩] from by decide]; exact hPPT_odd_6_26
  · have hbe : b = ⟨28, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨6, by decide⟩ ⟨28, by decide⟩ = [⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_6_28
  · have hbe : b = ⟨30, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨6, by decide⟩ ⟨30, by decide⟩ = [⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_6_30
  · have hbe : b = ⟨32, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨6, by decide⟩ ⟨32, by decide⟩ = [⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_6_32
  · have hbe : b = ⟨34, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨6, by decide⟩ ⟨34, by decide⟩ = [⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_6_34
private lemma hU_odd_a7 (b : Fin 35) (hab : 7 ≤ b.1) (hpar : (b.1 - 7) % 2 = 0) : checkPolyL3LinB 34 ⟨7, by decide⟩ b fL3Z gL3Z (lsOdd ⟨7, by decide⟩ b) (fun J => kQU * qNum J ⟨7, by decide⟩ b - uNum ⟨7, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 35, 7 ≤ y.1 → (y.1 - 7) % 2 = 0 → y.1 ∈ [7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨7, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨7, by decide⟩ ⟨7, by decide⟩ = [⟨1, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩] from by decide]; exact hPPT_odd_7_7
  · have hbe : b = ⟨9, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨7, by decide⟩ ⟨9, by decide⟩ = [⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩] from by decide]; exact hPPT_odd_7_9
  · have hbe : b = ⟨11, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨7, by decide⟩ ⟨11, by decide⟩ = [⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩] from by decide]; exact hPPT_odd_7_11
  · have hbe : b = ⟨13, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨7, by decide⟩ ⟨13, by decide⟩ = [⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩] from by decide]; exact hPPT_odd_7_13
  · have hbe : b = ⟨15, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨7, by decide⟩ ⟨15, by decide⟩ = [⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩] from by decide]; exact hPPT_odd_7_15
  · have hbe : b = ⟨17, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨7, by decide⟩ ⟨17, by decide⟩ = [⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩] from by decide]; exact hPPT_odd_7_17
  · have hbe : b = ⟨19, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨7, by decide⟩ ⟨19, by decide⟩ = [⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩] from by decide]; exact hPPT_odd_7_19
  · have hbe : b = ⟨21, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨7, by decide⟩ ⟨21, by decide⟩ = [⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩] from by decide]; exact hPPT_odd_7_21
  · have hbe : b = ⟨23, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨7, by decide⟩ ⟨23, by decide⟩ = [⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩] from by decide]; exact hPPT_odd_7_23
  · have hbe : b = ⟨25, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨7, by decide⟩ ⟨25, by decide⟩ = [⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩] from by decide]; exact hPPT_odd_7_25
  · have hbe : b = ⟨27, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨7, by decide⟩ ⟨27, by decide⟩ = [⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_7_27
  · have hbe : b = ⟨29, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨7, by decide⟩ ⟨29, by decide⟩ = [⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_7_29
  · have hbe : b = ⟨31, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨7, by decide⟩ ⟨31, by decide⟩ = [⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_7_31
  · have hbe : b = ⟨33, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨7, by decide⟩ ⟨33, by decide⟩ = [⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_7_33
private lemma hU_odd_a8 (b : Fin 35) (hab : 8 ≤ b.1) (hpar : (b.1 - 8) % 2 = 0) : checkPolyL3LinB 34 ⟨8, by decide⟩ b fL3Z gL3Z (lsOdd ⟨8, by decide⟩ b) (fun J => kQU * qNum J ⟨8, by decide⟩ b - uNum ⟨8, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 35, 8 ≤ y.1 → (y.1 - 8) % 2 = 0 → y.1 ∈ [8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨8, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨8, by decide⟩ ⟨8, by decide⟩ = [⟨1, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩] from by decide]; exact hPPT_odd_8_8
  · have hbe : b = ⟨10, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨8, by decide⟩ ⟨10, by decide⟩ = [⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩] from by decide]; exact hPPT_odd_8_10
  · have hbe : b = ⟨12, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨8, by decide⟩ ⟨12, by decide⟩ = [⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩] from by decide]; exact hPPT_odd_8_12
  · have hbe : b = ⟨14, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨8, by decide⟩ ⟨14, by decide⟩ = [⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩] from by decide]; exact hPPT_odd_8_14
  · have hbe : b = ⟨16, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨8, by decide⟩ ⟨16, by decide⟩ = [⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩] from by decide]; exact hPPT_odd_8_16
  · have hbe : b = ⟨18, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨8, by decide⟩ ⟨18, by decide⟩ = [⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩] from by decide]; exact hPPT_odd_8_18
  · have hbe : b = ⟨20, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨8, by decide⟩ ⟨20, by decide⟩ = [⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩] from by decide]; exact hPPT_odd_8_20
  · have hbe : b = ⟨22, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨8, by decide⟩ ⟨22, by decide⟩ = [⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩] from by decide]; exact hPPT_odd_8_22
  · have hbe : b = ⟨24, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨8, by decide⟩ ⟨24, by decide⟩ = [⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩] from by decide]; exact hPPT_odd_8_24
  · have hbe : b = ⟨26, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨8, by decide⟩ ⟨26, by decide⟩ = [⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_8_26
  · have hbe : b = ⟨28, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨8, by decide⟩ ⟨28, by decide⟩ = [⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_8_28
  · have hbe : b = ⟨30, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨8, by decide⟩ ⟨30, by decide⟩ = [⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_8_30
  · have hbe : b = ⟨32, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨8, by decide⟩ ⟨32, by decide⟩ = [⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_8_32
  · have hbe : b = ⟨34, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨8, by decide⟩ ⟨34, by decide⟩ = [⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_8_34
private lemma hU_odd_a9 (b : Fin 35) (hab : 9 ≤ b.1) (hpar : (b.1 - 9) % 2 = 0) : checkPolyL3LinB 34 ⟨9, by decide⟩ b fL3Z gL3Z (lsOdd ⟨9, by decide⟩ b) (fun J => kQU * qNum J ⟨9, by decide⟩ b - uNum ⟨9, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 35, 9 ≤ y.1 → (y.1 - 9) % 2 = 0 → y.1 ∈ [9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨9, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨9, by decide⟩ ⟨9, by decide⟩ = [⟨1, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩] from by decide]; exact hPPT_odd_9_9
  · have hbe : b = ⟨11, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨9, by decide⟩ ⟨11, by decide⟩ = [⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩] from by decide]; exact hPPT_odd_9_11
  · have hbe : b = ⟨13, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨9, by decide⟩ ⟨13, by decide⟩ = [⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩] from by decide]; exact hPPT_odd_9_13
  · have hbe : b = ⟨15, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨9, by decide⟩ ⟨15, by decide⟩ = [⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩] from by decide]; exact hPPT_odd_9_15
  · have hbe : b = ⟨17, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨9, by decide⟩ ⟨17, by decide⟩ = [⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩] from by decide]; exact hPPT_odd_9_17
  · have hbe : b = ⟨19, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨9, by decide⟩ ⟨19, by decide⟩ = [⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩] from by decide]; exact hPPT_odd_9_19
  · have hbe : b = ⟨21, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨9, by decide⟩ ⟨21, by decide⟩ = [⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩] from by decide]; exact hPPT_odd_9_21
  · have hbe : b = ⟨23, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨9, by decide⟩ ⟨23, by decide⟩ = [⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩] from by decide]; exact hPPT_odd_9_23
  · have hbe : b = ⟨25, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨9, by decide⟩ ⟨25, by decide⟩ = [⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_9_25
  · have hbe : b = ⟨27, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨9, by decide⟩ ⟨27, by decide⟩ = [⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_9_27
  · have hbe : b = ⟨29, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨9, by decide⟩ ⟨29, by decide⟩ = [⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_9_29
  · have hbe : b = ⟨31, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨9, by decide⟩ ⟨31, by decide⟩ = [⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_9_31
  · have hbe : b = ⟨33, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨9, by decide⟩ ⟨33, by decide⟩ = [⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_9_33
private lemma hU_odd_a10 (b : Fin 35) (hab : 10 ≤ b.1) (hpar : (b.1 - 10) % 2 = 0) : checkPolyL3LinB 34 ⟨10, by decide⟩ b fL3Z gL3Z (lsOdd ⟨10, by decide⟩ b) (fun J => kQU * qNum J ⟨10, by decide⟩ b - uNum ⟨10, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 35, 10 ≤ y.1 → (y.1 - 10) % 2 = 0 → y.1 ∈ [10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨10, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨10, by decide⟩ ⟨10, by decide⟩ = [⟨1, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩] from by decide]; exact hPPT_odd_10_10
  · have hbe : b = ⟨12, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨10, by decide⟩ ⟨12, by decide⟩ = [⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩] from by decide]; exact hPPT_odd_10_12
  · have hbe : b = ⟨14, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨10, by decide⟩ ⟨14, by decide⟩ = [⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩] from by decide]; exact hPPT_odd_10_14
  · have hbe : b = ⟨16, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨10, by decide⟩ ⟨16, by decide⟩ = [⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩] from by decide]; exact hPPT_odd_10_16
  · have hbe : b = ⟨18, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨10, by decide⟩ ⟨18, by decide⟩ = [⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩] from by decide]; exact hPPT_odd_10_18
  · have hbe : b = ⟨20, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨10, by decide⟩ ⟨20, by decide⟩ = [⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩] from by decide]; exact hPPT_odd_10_20
  · have hbe : b = ⟨22, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨10, by decide⟩ ⟨22, by decide⟩ = [⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩] from by decide]; exact hPPT_odd_10_22
  · have hbe : b = ⟨24, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨10, by decide⟩ ⟨24, by decide⟩ = [⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_10_24
  · have hbe : b = ⟨26, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨10, by decide⟩ ⟨26, by decide⟩ = [⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_10_26
  · have hbe : b = ⟨28, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨10, by decide⟩ ⟨28, by decide⟩ = [⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_10_28
  · have hbe : b = ⟨30, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨10, by decide⟩ ⟨30, by decide⟩ = [⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_10_30
  · have hbe : b = ⟨32, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨10, by decide⟩ ⟨32, by decide⟩ = [⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_10_32
  · have hbe : b = ⟨34, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨10, by decide⟩ ⟨34, by decide⟩ = [⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_10_34
private lemma hU_odd_a11 (b : Fin 35) (hab : 11 ≤ b.1) (hpar : (b.1 - 11) % 2 = 0) : checkPolyL3LinB 34 ⟨11, by decide⟩ b fL3Z gL3Z (lsOdd ⟨11, by decide⟩ b) (fun J => kQU * qNum J ⟨11, by decide⟩ b - uNum ⟨11, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 35, 11 ≤ y.1 → (y.1 - 11) % 2 = 0 → y.1 ∈ [11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨11, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨11, by decide⟩ ⟨11, by decide⟩ = [⟨1, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩] from by decide]; exact hPPT_odd_11_11
  · have hbe : b = ⟨13, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨11, by decide⟩ ⟨13, by decide⟩ = [⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩] from by decide]; exact hPPT_odd_11_13
  · have hbe : b = ⟨15, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨11, by decide⟩ ⟨15, by decide⟩ = [⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩] from by decide]; exact hPPT_odd_11_15
  · have hbe : b = ⟨17, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨11, by decide⟩ ⟨17, by decide⟩ = [⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩] from by decide]; exact hPPT_odd_11_17
  · have hbe : b = ⟨19, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨11, by decide⟩ ⟨19, by decide⟩ = [⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩] from by decide]; exact hPPT_odd_11_19
  · have hbe : b = ⟨21, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨11, by decide⟩ ⟨21, by decide⟩ = [⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩] from by decide]; exact hPPT_odd_11_21
  · have hbe : b = ⟨23, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨11, by decide⟩ ⟨23, by decide⟩ = [⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_11_23
  · have hbe : b = ⟨25, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨11, by decide⟩ ⟨25, by decide⟩ = [⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_11_25
  · have hbe : b = ⟨27, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨11, by decide⟩ ⟨27, by decide⟩ = [⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_11_27
  · have hbe : b = ⟨29, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨11, by decide⟩ ⟨29, by decide⟩ = [⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_11_29
  · have hbe : b = ⟨31, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨11, by decide⟩ ⟨31, by decide⟩ = [⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_11_31
  · have hbe : b = ⟨33, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨11, by decide⟩ ⟨33, by decide⟩ = [⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_11_33
private lemma hU_odd_a12 (b : Fin 35) (hab : 12 ≤ b.1) (hpar : (b.1 - 12) % 2 = 0) : checkPolyL3LinB 34 ⟨12, by decide⟩ b fL3Z gL3Z (lsOdd ⟨12, by decide⟩ b) (fun J => kQU * qNum J ⟨12, by decide⟩ b - uNum ⟨12, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 35, 12 ≤ y.1 → (y.1 - 12) % 2 = 0 → y.1 ∈ [12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨12, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨12, by decide⟩ ⟨12, by decide⟩ = [⟨1, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩] from by decide]; exact hPPT_odd_12_12
  · have hbe : b = ⟨14, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨12, by decide⟩ ⟨14, by decide⟩ = [⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩] from by decide]; exact hPPT_odd_12_14
  · have hbe : b = ⟨16, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨12, by decide⟩ ⟨16, by decide⟩ = [⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩] from by decide]; exact hPPT_odd_12_16
  · have hbe : b = ⟨18, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨12, by decide⟩ ⟨18, by decide⟩ = [⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩] from by decide]; exact hPPT_odd_12_18
  · have hbe : b = ⟨20, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨12, by decide⟩ ⟨20, by decide⟩ = [⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩] from by decide]; exact hPPT_odd_12_20
  · have hbe : b = ⟨22, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨12, by decide⟩ ⟨22, by decide⟩ = [⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_12_22
  · have hbe : b = ⟨24, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨12, by decide⟩ ⟨24, by decide⟩ = [⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_12_24
  · have hbe : b = ⟨26, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨12, by decide⟩ ⟨26, by decide⟩ = [⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_12_26
  · have hbe : b = ⟨28, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨12, by decide⟩ ⟨28, by decide⟩ = [⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_12_28
  · have hbe : b = ⟨30, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨12, by decide⟩ ⟨30, by decide⟩ = [⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_12_30
  · have hbe : b = ⟨32, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨12, by decide⟩ ⟨32, by decide⟩ = [⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_12_32
  · have hbe : b = ⟨34, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨12, by decide⟩ ⟨34, by decide⟩ = [⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_12_34
private lemma hU_odd_a13 (b : Fin 35) (hab : 13 ≤ b.1) (hpar : (b.1 - 13) % 2 = 0) : checkPolyL3LinB 34 ⟨13, by decide⟩ b fL3Z gL3Z (lsOdd ⟨13, by decide⟩ b) (fun J => kQU * qNum J ⟨13, by decide⟩ b - uNum ⟨13, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 35, 13 ≤ y.1 → (y.1 - 13) % 2 = 0 → y.1 ∈ [13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨13, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨13, by decide⟩ ⟨13, by decide⟩ = [⟨1, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩] from by decide]; exact hPPT_odd_13_13
  · have hbe : b = ⟨15, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨13, by decide⟩ ⟨15, by decide⟩ = [⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩] from by decide]; exact hPPT_odd_13_15
  · have hbe : b = ⟨17, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨13, by decide⟩ ⟨17, by decide⟩ = [⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩] from by decide]; exact hPPT_odd_13_17
  · have hbe : b = ⟨19, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨13, by decide⟩ ⟨19, by decide⟩ = [⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩] from by decide]; exact hPPT_odd_13_19
  · have hbe : b = ⟨21, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨13, by decide⟩ ⟨21, by decide⟩ = [⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_13_21
  · have hbe : b = ⟨23, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨13, by decide⟩ ⟨23, by decide⟩ = [⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_13_23
  · have hbe : b = ⟨25, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨13, by decide⟩ ⟨25, by decide⟩ = [⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_13_25
  · have hbe : b = ⟨27, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨13, by decide⟩ ⟨27, by decide⟩ = [⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_13_27
  · have hbe : b = ⟨29, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨13, by decide⟩ ⟨29, by decide⟩ = [⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_13_29
  · have hbe : b = ⟨31, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨13, by decide⟩ ⟨31, by decide⟩ = [⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_13_31
  · have hbe : b = ⟨33, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨13, by decide⟩ ⟨33, by decide⟩ = [⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_13_33
private lemma hU_odd_a14 (b : Fin 35) (hab : 14 ≤ b.1) (hpar : (b.1 - 14) % 2 = 0) : checkPolyL3LinB 34 ⟨14, by decide⟩ b fL3Z gL3Z (lsOdd ⟨14, by decide⟩ b) (fun J => kQU * qNum J ⟨14, by decide⟩ b - uNum ⟨14, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 35, 14 ≤ y.1 → (y.1 - 14) % 2 = 0 → y.1 ∈ [14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 34] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨14, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨14, by decide⟩ ⟨14, by decide⟩ = [⟨1, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩] from by decide]; exact hPPT_odd_14_14
  · have hbe : b = ⟨16, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨14, by decide⟩ ⟨16, by decide⟩ = [⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩] from by decide]; exact hPPT_odd_14_16
  · have hbe : b = ⟨18, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨14, by decide⟩ ⟨18, by decide⟩ = [⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩] from by decide]; exact hPPT_odd_14_18
  · have hbe : b = ⟨20, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨14, by decide⟩ ⟨20, by decide⟩ = [⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_14_20
  · have hbe : b = ⟨22, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨14, by decide⟩ ⟨22, by decide⟩ = [⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_14_22
  · have hbe : b = ⟨24, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨14, by decide⟩ ⟨24, by decide⟩ = [⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_14_24
  · have hbe : b = ⟨26, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨14, by decide⟩ ⟨26, by decide⟩ = [⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_14_26
  · have hbe : b = ⟨28, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨14, by decide⟩ ⟨28, by decide⟩ = [⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_14_28
  · have hbe : b = ⟨30, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨14, by decide⟩ ⟨30, by decide⟩ = [⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_14_30
  · have hbe : b = ⟨32, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨14, by decide⟩ ⟨32, by decide⟩ = [⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_14_32
  · have hbe : b = ⟨34, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨14, by decide⟩ ⟨34, by decide⟩ = [⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_14_34
private lemma hU_odd_a15 (b : Fin 35) (hab : 15 ≤ b.1) (hpar : (b.1 - 15) % 2 = 0) : checkPolyL3LinB 34 ⟨15, by decide⟩ b fL3Z gL3Z (lsOdd ⟨15, by decide⟩ b) (fun J => kQU * qNum J ⟨15, by decide⟩ b - uNum ⟨15, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 35, 15 ≤ y.1 → (y.1 - 15) % 2 = 0 → y.1 ∈ [15, 17, 19, 21, 23, 25, 27, 29, 31, 33] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨15, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨15, by decide⟩ ⟨15, by decide⟩ = [⟨1, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩] from by decide]; exact hPPT_odd_15_15
  · have hbe : b = ⟨17, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨15, by decide⟩ ⟨17, by decide⟩ = [⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩] from by decide]; exact hPPT_odd_15_17
  · have hbe : b = ⟨19, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨15, by decide⟩ ⟨19, by decide⟩ = [⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_15_19
  · have hbe : b = ⟨21, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨15, by decide⟩ ⟨21, by decide⟩ = [⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_15_21
  · have hbe : b = ⟨23, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨15, by decide⟩ ⟨23, by decide⟩ = [⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_15_23
  · have hbe : b = ⟨25, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨15, by decide⟩ ⟨25, by decide⟩ = [⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_15_25
  · have hbe : b = ⟨27, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨15, by decide⟩ ⟨27, by decide⟩ = [⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_15_27
  · have hbe : b = ⟨29, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨15, by decide⟩ ⟨29, by decide⟩ = [⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_15_29
  · have hbe : b = ⟨31, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨15, by decide⟩ ⟨31, by decide⟩ = [⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_15_31
  · have hbe : b = ⟨33, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨15, by decide⟩ ⟨33, by decide⟩ = [⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_15_33
private lemma hU_odd_a16 (b : Fin 35) (hab : 16 ≤ b.1) (hpar : (b.1 - 16) % 2 = 0) : checkPolyL3LinB 34 ⟨16, by decide⟩ b fL3Z gL3Z (lsOdd ⟨16, by decide⟩ b) (fun J => kQU * qNum J ⟨16, by decide⟩ b - uNum ⟨16, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 35, 16 ≤ y.1 → (y.1 - 16) % 2 = 0 → y.1 ∈ [16, 18, 20, 22, 24, 26, 28, 30, 32, 34] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨16, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨16, by decide⟩ ⟨16, by decide⟩ = [⟨1, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩] from by decide]; exact hPPT_odd_16_16
  · have hbe : b = ⟨18, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨16, by decide⟩ ⟨18, by decide⟩ = [⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_16_18
  · have hbe : b = ⟨20, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨16, by decide⟩ ⟨20, by decide⟩ = [⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_16_20
  · have hbe : b = ⟨22, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨16, by decide⟩ ⟨22, by decide⟩ = [⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_16_22
  · have hbe : b = ⟨24, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨16, by decide⟩ ⟨24, by decide⟩ = [⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_16_24
  · have hbe : b = ⟨26, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨16, by decide⟩ ⟨26, by decide⟩ = [⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_16_26
  · have hbe : b = ⟨28, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨16, by decide⟩ ⟨28, by decide⟩ = [⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_16_28
  · have hbe : b = ⟨30, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨16, by decide⟩ ⟨30, by decide⟩ = [⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_16_30
  · have hbe : b = ⟨32, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨16, by decide⟩ ⟨32, by decide⟩ = [⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_16_32
  · have hbe : b = ⟨34, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨16, by decide⟩ ⟨34, by decide⟩ = [⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_16_34
private lemma hU_odd_a17 (b : Fin 35) (hab : 17 ≤ b.1) (hpar : (b.1 - 17) % 2 = 0) : checkPolyL3LinB 34 ⟨17, by decide⟩ b fL3Z gL3Z (lsOdd ⟨17, by decide⟩ b) (fun J => kQU * qNum J ⟨17, by decide⟩ b - uNum ⟨17, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 35, 17 ≤ y.1 → (y.1 - 17) % 2 = 0 → y.1 ∈ [17, 19, 21, 23, 25, 27, 29, 31, 33] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨17, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨17, by decide⟩ ⟨17, by decide⟩ = [⟨1, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_17_17
  · have hbe : b = ⟨19, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨17, by decide⟩ ⟨19, by decide⟩ = [⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_17_19
  · have hbe : b = ⟨21, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨17, by decide⟩ ⟨21, by decide⟩ = [⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_17_21
  · have hbe : b = ⟨23, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨17, by decide⟩ ⟨23, by decide⟩ = [⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_17_23
  · have hbe : b = ⟨25, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨17, by decide⟩ ⟨25, by decide⟩ = [⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_17_25
  · have hbe : b = ⟨27, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨17, by decide⟩ ⟨27, by decide⟩ = [⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_17_27
  · have hbe : b = ⟨29, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨17, by decide⟩ ⟨29, by decide⟩ = [⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_17_29
  · have hbe : b = ⟨31, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨17, by decide⟩ ⟨31, by decide⟩ = [⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_17_31
  · have hbe : b = ⟨33, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨17, by decide⟩ ⟨33, by decide⟩ = [⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_17_33
private lemma hU_odd_a18 (b : Fin 35) (hab : 18 ≤ b.1) (hpar : (b.1 - 18) % 2 = 0) : checkPolyL3LinB 34 ⟨18, by decide⟩ b fL3Z gL3Z (lsOdd ⟨18, by decide⟩ b) (fun J => kQU * qNum J ⟨18, by decide⟩ b - uNum ⟨18, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 35, 18 ≤ y.1 → (y.1 - 18) % 2 = 0 → y.1 ∈ [18, 20, 22, 24, 26, 28, 30, 32, 34] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨18, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨18, by decide⟩ ⟨18, by decide⟩ = [⟨1, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_18_18
  · have hbe : b = ⟨20, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨18, by decide⟩ ⟨20, by decide⟩ = [⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_18_20
  · have hbe : b = ⟨22, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨18, by decide⟩ ⟨22, by decide⟩ = [⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_18_22
  · have hbe : b = ⟨24, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨18, by decide⟩ ⟨24, by decide⟩ = [⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_18_24
  · have hbe : b = ⟨26, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨18, by decide⟩ ⟨26, by decide⟩ = [⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_18_26
  · have hbe : b = ⟨28, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨18, by decide⟩ ⟨28, by decide⟩ = [⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_18_28
  · have hbe : b = ⟨30, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨18, by decide⟩ ⟨30, by decide⟩ = [⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_18_30
  · have hbe : b = ⟨32, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨18, by decide⟩ ⟨32, by decide⟩ = [⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_18_32
  · have hbe : b = ⟨34, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨18, by decide⟩ ⟨34, by decide⟩ = [⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_18_34
private lemma hU_odd_a19 (b : Fin 35) (hab : 19 ≤ b.1) (hpar : (b.1 - 19) % 2 = 0) : checkPolyL3LinB 34 ⟨19, by decide⟩ b fL3Z gL3Z (lsOdd ⟨19, by decide⟩ b) (fun J => kQU * qNum J ⟨19, by decide⟩ b - uNum ⟨19, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 35, 19 ≤ y.1 → (y.1 - 19) % 2 = 0 → y.1 ∈ [19, 21, 23, 25, 27, 29, 31, 33] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨19, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨19, by decide⟩ ⟨19, by decide⟩ = [⟨1, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_19_19
  · have hbe : b = ⟨21, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨19, by decide⟩ ⟨21, by decide⟩ = [⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_19_21
  · have hbe : b = ⟨23, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨19, by decide⟩ ⟨23, by decide⟩ = [⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_19_23
  · have hbe : b = ⟨25, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨19, by decide⟩ ⟨25, by decide⟩ = [⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_19_25
  · have hbe : b = ⟨27, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨19, by decide⟩ ⟨27, by decide⟩ = [⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_19_27
  · have hbe : b = ⟨29, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨19, by decide⟩ ⟨29, by decide⟩ = [⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_19_29
  · have hbe : b = ⟨31, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨19, by decide⟩ ⟨31, by decide⟩ = [⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_19_31
  · have hbe : b = ⟨33, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨19, by decide⟩ ⟨33, by decide⟩ = [⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_19_33
private lemma hU_odd_a20 (b : Fin 35) (hab : 20 ≤ b.1) (hpar : (b.1 - 20) % 2 = 0) : checkPolyL3LinB 34 ⟨20, by decide⟩ b fL3Z gL3Z (lsOdd ⟨20, by decide⟩ b) (fun J => kQU * qNum J ⟨20, by decide⟩ b - uNum ⟨20, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 35, 20 ≤ y.1 → (y.1 - 20) % 2 = 0 → y.1 ∈ [20, 22, 24, 26, 28, 30, 32, 34] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨20, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨20, by decide⟩ ⟨20, by decide⟩ = [⟨1, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_20_20
  · have hbe : b = ⟨22, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨20, by decide⟩ ⟨22, by decide⟩ = [⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_20_22
  · have hbe : b = ⟨24, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨20, by decide⟩ ⟨24, by decide⟩ = [⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_20_24
  · have hbe : b = ⟨26, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨20, by decide⟩ ⟨26, by decide⟩ = [⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_20_26
  · have hbe : b = ⟨28, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨20, by decide⟩ ⟨28, by decide⟩ = [⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_20_28
  · have hbe : b = ⟨30, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨20, by decide⟩ ⟨30, by decide⟩ = [⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_20_30
  · have hbe : b = ⟨32, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨20, by decide⟩ ⟨32, by decide⟩ = [⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_20_32
  · have hbe : b = ⟨34, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨20, by decide⟩ ⟨34, by decide⟩ = [⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_20_34
private lemma hU_odd_a21 (b : Fin 35) (hab : 21 ≤ b.1) (hpar : (b.1 - 21) % 2 = 0) : checkPolyL3LinB 34 ⟨21, by decide⟩ b fL3Z gL3Z (lsOdd ⟨21, by decide⟩ b) (fun J => kQU * qNum J ⟨21, by decide⟩ b - uNum ⟨21, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 35, 21 ≤ y.1 → (y.1 - 21) % 2 = 0 → y.1 ∈ [21, 23, 25, 27, 29, 31, 33] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨21, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨21, by decide⟩ ⟨21, by decide⟩ = [⟨1, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_21_21
  · have hbe : b = ⟨23, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨21, by decide⟩ ⟨23, by decide⟩ = [⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_21_23
  · have hbe : b = ⟨25, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨21, by decide⟩ ⟨25, by decide⟩ = [⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_21_25
  · have hbe : b = ⟨27, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨21, by decide⟩ ⟨27, by decide⟩ = [⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_21_27
  · have hbe : b = ⟨29, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨21, by decide⟩ ⟨29, by decide⟩ = [⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_21_29
  · have hbe : b = ⟨31, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨21, by decide⟩ ⟨31, by decide⟩ = [⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_21_31
  · have hbe : b = ⟨33, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨21, by decide⟩ ⟨33, by decide⟩ = [⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_21_33
private lemma hU_odd_a22 (b : Fin 35) (hab : 22 ≤ b.1) (hpar : (b.1 - 22) % 2 = 0) : checkPolyL3LinB 34 ⟨22, by decide⟩ b fL3Z gL3Z (lsOdd ⟨22, by decide⟩ b) (fun J => kQU * qNum J ⟨22, by decide⟩ b - uNum ⟨22, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 35, 22 ≤ y.1 → (y.1 - 22) % 2 = 0 → y.1 ∈ [22, 24, 26, 28, 30, 32, 34] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨22, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨22, by decide⟩ ⟨22, by decide⟩ = [⟨1, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_22_22
  · have hbe : b = ⟨24, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨22, by decide⟩ ⟨24, by decide⟩ = [⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_22_24
  · have hbe : b = ⟨26, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨22, by decide⟩ ⟨26, by decide⟩ = [⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_22_26
  · have hbe : b = ⟨28, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨22, by decide⟩ ⟨28, by decide⟩ = [⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_22_28
  · have hbe : b = ⟨30, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨22, by decide⟩ ⟨30, by decide⟩ = [⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_22_30
  · have hbe : b = ⟨32, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨22, by decide⟩ ⟨32, by decide⟩ = [⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_22_32
  · have hbe : b = ⟨34, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨22, by decide⟩ ⟨34, by decide⟩ = [⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_22_34
private lemma hU_odd_a23 (b : Fin 35) (hab : 23 ≤ b.1) (hpar : (b.1 - 23) % 2 = 0) : checkPolyL3LinB 34 ⟨23, by decide⟩ b fL3Z gL3Z (lsOdd ⟨23, by decide⟩ b) (fun J => kQU * qNum J ⟨23, by decide⟩ b - uNum ⟨23, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 35, 23 ≤ y.1 → (y.1 - 23) % 2 = 0 → y.1 ∈ [23, 25, 27, 29, 31, 33] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨23, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨23, by decide⟩ ⟨23, by decide⟩ = [⟨1, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_23_23
  · have hbe : b = ⟨25, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨23, by decide⟩ ⟨25, by decide⟩ = [⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_23_25
  · have hbe : b = ⟨27, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨23, by decide⟩ ⟨27, by decide⟩ = [⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_23_27
  · have hbe : b = ⟨29, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨23, by decide⟩ ⟨29, by decide⟩ = [⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_23_29
  · have hbe : b = ⟨31, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨23, by decide⟩ ⟨31, by decide⟩ = [⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_23_31
  · have hbe : b = ⟨33, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨23, by decide⟩ ⟨33, by decide⟩ = [⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_23_33
private lemma hU_odd_a24 (b : Fin 35) (hab : 24 ≤ b.1) (hpar : (b.1 - 24) % 2 = 0) : checkPolyL3LinB 34 ⟨24, by decide⟩ b fL3Z gL3Z (lsOdd ⟨24, by decide⟩ b) (fun J => kQU * qNum J ⟨24, by decide⟩ b - uNum ⟨24, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 35, 24 ≤ y.1 → (y.1 - 24) % 2 = 0 → y.1 ∈ [24, 26, 28, 30, 32, 34] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨24, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨24, by decide⟩ ⟨24, by decide⟩ = [⟨1, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_24_24
  · have hbe : b = ⟨26, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨24, by decide⟩ ⟨26, by decide⟩ = [⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_24_26
  · have hbe : b = ⟨28, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨24, by decide⟩ ⟨28, by decide⟩ = [⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_24_28
  · have hbe : b = ⟨30, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨24, by decide⟩ ⟨30, by decide⟩ = [⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_24_30
  · have hbe : b = ⟨32, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨24, by decide⟩ ⟨32, by decide⟩ = [⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_24_32
  · have hbe : b = ⟨34, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨24, by decide⟩ ⟨34, by decide⟩ = [⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_24_34
private lemma hU_odd_a25 (b : Fin 35) (hab : 25 ≤ b.1) (hpar : (b.1 - 25) % 2 = 0) : checkPolyL3LinB 34 ⟨25, by decide⟩ b fL3Z gL3Z (lsOdd ⟨25, by decide⟩ b) (fun J => kQU * qNum J ⟨25, by decide⟩ b - uNum ⟨25, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 35, 25 ≤ y.1 → (y.1 - 25) % 2 = 0 → y.1 ∈ [25, 27, 29, 31, 33] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb
  · have hbe : b = ⟨25, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨25, by decide⟩ ⟨25, by decide⟩ = [⟨1, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_25_25
  · have hbe : b = ⟨27, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨25, by decide⟩ ⟨27, by decide⟩ = [⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_25_27
  · have hbe : b = ⟨29, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨25, by decide⟩ ⟨29, by decide⟩ = [⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_25_29
  · have hbe : b = ⟨31, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨25, by decide⟩ ⟨31, by decide⟩ = [⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_25_31
  · have hbe : b = ⟨33, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨25, by decide⟩ ⟨33, by decide⟩ = [⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_25_33
private lemma hU_odd_a26 (b : Fin 35) (hab : 26 ≤ b.1) (hpar : (b.1 - 26) % 2 = 0) : checkPolyL3LinB 34 ⟨26, by decide⟩ b fL3Z gL3Z (lsOdd ⟨26, by decide⟩ b) (fun J => kQU * qNum J ⟨26, by decide⟩ b - uNum ⟨26, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 35, 26 ≤ y.1 → (y.1 - 26) % 2 = 0 → y.1 ∈ [26, 28, 30, 32, 34] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb
  · have hbe : b = ⟨26, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨26, by decide⟩ ⟨26, by decide⟩ = [⟨1, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_26_26
  · have hbe : b = ⟨28, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨26, by decide⟩ ⟨28, by decide⟩ = [⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_26_28
  · have hbe : b = ⟨30, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨26, by decide⟩ ⟨30, by decide⟩ = [⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_26_30
  · have hbe : b = ⟨32, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨26, by decide⟩ ⟨32, by decide⟩ = [⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_26_32
  · have hbe : b = ⟨34, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨26, by decide⟩ ⟨34, by decide⟩ = [⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_26_34
private lemma hU_odd_a27 (b : Fin 35) (hab : 27 ≤ b.1) (hpar : (b.1 - 27) % 2 = 0) : checkPolyL3LinB 34 ⟨27, by decide⟩ b fL3Z gL3Z (lsOdd ⟨27, by decide⟩ b) (fun J => kQU * qNum J ⟨27, by decide⟩ b - uNum ⟨27, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 35, 27 ≤ y.1 → (y.1 - 27) % 2 = 0 → y.1 ∈ [27, 29, 31, 33] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb
  · have hbe : b = ⟨27, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨27, by decide⟩ ⟨27, by decide⟩ = [⟨1, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_27_27
  · have hbe : b = ⟨29, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨27, by decide⟩ ⟨29, by decide⟩ = [⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_27_29
  · have hbe : b = ⟨31, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨27, by decide⟩ ⟨31, by decide⟩ = [⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_27_31
  · have hbe : b = ⟨33, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨27, by decide⟩ ⟨33, by decide⟩ = [⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_27_33
private lemma hU_odd_a28 (b : Fin 35) (hab : 28 ≤ b.1) (hpar : (b.1 - 28) % 2 = 0) : checkPolyL3LinB 34 ⟨28, by decide⟩ b fL3Z gL3Z (lsOdd ⟨28, by decide⟩ b) (fun J => kQU * qNum J ⟨28, by decide⟩ b - uNum ⟨28, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 35, 28 ≤ y.1 → (y.1 - 28) % 2 = 0 → y.1 ∈ [28, 30, 32, 34] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb
  · have hbe : b = ⟨28, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨28, by decide⟩ ⟨28, by decide⟩ = [⟨1, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_28_28
  · have hbe : b = ⟨30, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨28, by decide⟩ ⟨30, by decide⟩ = [⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_28_30
  · have hbe : b = ⟨32, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨28, by decide⟩ ⟨32, by decide⟩ = [⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_28_32
  · have hbe : b = ⟨34, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨28, by decide⟩ ⟨34, by decide⟩ = [⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_28_34
private lemma hU_odd_a29 (b : Fin 35) (hab : 29 ≤ b.1) (hpar : (b.1 - 29) % 2 = 0) : checkPolyL3LinB 34 ⟨29, by decide⟩ b fL3Z gL3Z (lsOdd ⟨29, by decide⟩ b) (fun J => kQU * qNum J ⟨29, by decide⟩ b - uNum ⟨29, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 35, 29 ≤ y.1 → (y.1 - 29) % 2 = 0 → y.1 ∈ [29, 31, 33] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb
  · have hbe : b = ⟨29, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨29, by decide⟩ ⟨29, by decide⟩ = [⟨1, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_29_29
  · have hbe : b = ⟨31, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨29, by decide⟩ ⟨31, by decide⟩ = [⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_29_31
  · have hbe : b = ⟨33, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨29, by decide⟩ ⟨33, by decide⟩ = [⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_29_33
private lemma hU_odd_a30 (b : Fin 35) (hab : 30 ≤ b.1) (hpar : (b.1 - 30) % 2 = 0) : checkPolyL3LinB 34 ⟨30, by decide⟩ b fL3Z gL3Z (lsOdd ⟨30, by decide⟩ b) (fun J => kQU * qNum J ⟨30, by decide⟩ b - uNum ⟨30, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 35, 30 ≤ y.1 → (y.1 - 30) % 2 = 0 → y.1 ∈ [30, 32, 34] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb
  · have hbe : b = ⟨30, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨30, by decide⟩ ⟨30, by decide⟩ = [⟨1, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_30_30
  · have hbe : b = ⟨32, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨30, by decide⟩ ⟨32, by decide⟩ = [⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_30_32
  · have hbe : b = ⟨34, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨30, by decide⟩ ⟨34, by decide⟩ = [⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_30_34
private lemma hU_odd_a31 (b : Fin 35) (hab : 31 ≤ b.1) (hpar : (b.1 - 31) % 2 = 0) : checkPolyL3LinB 34 ⟨31, by decide⟩ b fL3Z gL3Z (lsOdd ⟨31, by decide⟩ b) (fun J => kQU * qNum J ⟨31, by decide⟩ b - uNum ⟨31, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 35, 31 ≤ y.1 → (y.1 - 31) % 2 = 0 → y.1 ∈ [31, 33] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb
  · have hbe : b = ⟨31, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨31, by decide⟩ ⟨31, by decide⟩ = [⟨1, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_31_31
  · have hbe : b = ⟨33, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨31, by decide⟩ ⟨33, by decide⟩ = [⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_31_33
private lemma hU_odd_a32 (b : Fin 35) (hab : 32 ≤ b.1) (hpar : (b.1 - 32) % 2 = 0) : checkPolyL3LinB 34 ⟨32, by decide⟩ b fL3Z gL3Z (lsOdd ⟨32, by decide⟩ b) (fun J => kQU * qNum J ⟨32, by decide⟩ b - uNum ⟨32, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 35, 32 ≤ y.1 → (y.1 - 32) % 2 = 0 → y.1 ∈ [32, 34] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb
  · have hbe : b = ⟨32, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨32, by decide⟩ ⟨32, by decide⟩ = [⟨1, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_32_32
  · have hbe : b = ⟨34, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨32, by decide⟩ ⟨34, by decide⟩ = [⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_32_34
private lemma hU_odd_a33 (b : Fin 35) (hab : 33 ≤ b.1) (hpar : (b.1 - 33) % 2 = 0) : checkPolyL3LinB 34 ⟨33, by decide⟩ b fL3Z gL3Z (lsOdd ⟨33, by decide⟩ b) (fun J => kQU * qNum J ⟨33, by decide⟩ b - uNum ⟨33, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 35, 33 ≤ y.1 → (y.1 - 33) % 2 = 0 → y.1 ∈ [33] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  have hbe : b = ⟨33, by decide⟩ := Fin.ext hmem
  rw [hbe, show lsOdd ⟨33, by decide⟩ ⟨33, by decide⟩ = [⟨1, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_33_33
private lemma hU_odd_a34 (b : Fin 35) (hab : 34 ≤ b.1) (hpar : (b.1 - 34) % 2 = 0) : checkPolyL3LinB 34 ⟨34, by decide⟩ b fL3Z gL3Z (lsOdd ⟨34, by decide⟩ b) (fun J => kQU * qNum J ⟨34, by decide⟩ b - uNum ⟨34, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 35, 34 ≤ y.1 → (y.1 - 34) % 2 = 0 → y.1 ∈ [34] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  have hbe : b = ⟨34, by decide⟩ := Fin.ext hmem
  rw [hbe, show lsOdd ⟨34, by decide⟩ ⟨34, by decide⟩ = [⟨1, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_34_34

private lemma hU_odd_all (a b : Fin 35) (hab : a.1 ≤ b.1) :
    ∀ J2 : Fin 103, polyL3Rat 34 a.1 b.1 (L3_up_fac fL3Z a b) (L3_dn_fac gL3Z a b) (lsOdd a b)
      (fun J => ((qNum J a b : ℚ) / (roundDen : ℚ)) - ((uNum a b J : ℚ) / (DU : ℚ))) J2 = 0 := by
  have hRDne : (roundDen : ℚ) ≠ 0 := (show (0 : ℚ) < (roundDen : ℚ) by exact_mod_cast hConst_pos.1).ne'
  have hDUne : (DU : ℚ) ≠ 0 := (show (0 : ℚ) < (DU : ℚ) by exact_mod_cast hConst_pos.2.2.2.1).ne'
  have hkQ : (kQU : ℚ) * (roundDen : ℚ) = (DU : ℚ) := by exact_mod_cast hConst_pos.2.2.2.2
  have hfun : (fun J : Fin 103 => ((qNum J a b : ℚ) / (roundDen : ℚ)) - ((uNum a b J : ℚ) / (DU : ℚ))) =
      (fun J : Fin 103 => ((kQU * qNum J a b - uNum a b J : ℤ) : ℚ) / (DU : ℚ)) := by
    have hKne : (kQU : ℚ) ≠ 0 := fun h => hDUne (by rw [← hkQ, h, zero_mul])
    funext J; rw [← hkQ]; push_cast; field_simp [hRDne, hKne]
  rw [hfun]
  by_cases hpar : (b.1 - a.1) % 2 = 0
  · have hchk : checkPolyL3LinB 34 a b fL3Z gL3Z (lsOdd a b)
        (fun J => kQU * qNum J a b - uNum a b J) = true := by
      have hmem := mem_finN a; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha
      · have hae : a = ⟨0, by decide⟩ := Fin.ext ha; rw [hae] at hab hpar ⊢; exact hU_odd_a0 b hab hpar
      · have hae : a = ⟨1, by decide⟩ := Fin.ext ha; rw [hae] at hab hpar ⊢; exact hU_odd_a1 b hab hpar
      · have hae : a = ⟨2, by decide⟩ := Fin.ext ha; rw [hae] at hab hpar ⊢; exact hU_odd_a2 b hab hpar
      · have hae : a = ⟨3, by decide⟩ := Fin.ext ha; rw [hae] at hab hpar ⊢; exact hU_odd_a3 b hab hpar
      · have hae : a = ⟨4, by decide⟩ := Fin.ext ha; rw [hae] at hab hpar ⊢; exact hU_odd_a4 b hab hpar
      · have hae : a = ⟨5, by decide⟩ := Fin.ext ha; rw [hae] at hab hpar ⊢; exact hU_odd_a5 b hab hpar
      · have hae : a = ⟨6, by decide⟩ := Fin.ext ha; rw [hae] at hab hpar ⊢; exact hU_odd_a6 b hab hpar
      · have hae : a = ⟨7, by decide⟩ := Fin.ext ha; rw [hae] at hab hpar ⊢; exact hU_odd_a7 b hab hpar
      · have hae : a = ⟨8, by decide⟩ := Fin.ext ha; rw [hae] at hab hpar ⊢; exact hU_odd_a8 b hab hpar
      · have hae : a = ⟨9, by decide⟩ := Fin.ext ha; rw [hae] at hab hpar ⊢; exact hU_odd_a9 b hab hpar
      · have hae : a = ⟨10, by decide⟩ := Fin.ext ha; rw [hae] at hab hpar ⊢; exact hU_odd_a10 b hab hpar
      · have hae : a = ⟨11, by decide⟩ := Fin.ext ha; rw [hae] at hab hpar ⊢; exact hU_odd_a11 b hab hpar
      · have hae : a = ⟨12, by decide⟩ := Fin.ext ha; rw [hae] at hab hpar ⊢; exact hU_odd_a12 b hab hpar
      · have hae : a = ⟨13, by decide⟩ := Fin.ext ha; rw [hae] at hab hpar ⊢; exact hU_odd_a13 b hab hpar
      · have hae : a = ⟨14, by decide⟩ := Fin.ext ha; rw [hae] at hab hpar ⊢; exact hU_odd_a14 b hab hpar
      · have hae : a = ⟨15, by decide⟩ := Fin.ext ha; rw [hae] at hab hpar ⊢; exact hU_odd_a15 b hab hpar
      · have hae : a = ⟨16, by decide⟩ := Fin.ext ha; rw [hae] at hab hpar ⊢; exact hU_odd_a16 b hab hpar
      · have hae : a = ⟨17, by decide⟩ := Fin.ext ha; rw [hae] at hab hpar ⊢; exact hU_odd_a17 b hab hpar
      · have hae : a = ⟨18, by decide⟩ := Fin.ext ha; rw [hae] at hab hpar ⊢; exact hU_odd_a18 b hab hpar
      · have hae : a = ⟨19, by decide⟩ := Fin.ext ha; rw [hae] at hab hpar ⊢; exact hU_odd_a19 b hab hpar
      · have hae : a = ⟨20, by decide⟩ := Fin.ext ha; rw [hae] at hab hpar ⊢; exact hU_odd_a20 b hab hpar
      · have hae : a = ⟨21, by decide⟩ := Fin.ext ha; rw [hae] at hab hpar ⊢; exact hU_odd_a21 b hab hpar
      · have hae : a = ⟨22, by decide⟩ := Fin.ext ha; rw [hae] at hab hpar ⊢; exact hU_odd_a22 b hab hpar
      · have hae : a = ⟨23, by decide⟩ := Fin.ext ha; rw [hae] at hab hpar ⊢; exact hU_odd_a23 b hab hpar
      · have hae : a = ⟨24, by decide⟩ := Fin.ext ha; rw [hae] at hab hpar ⊢; exact hU_odd_a24 b hab hpar
      · have hae : a = ⟨25, by decide⟩ := Fin.ext ha; rw [hae] at hab hpar ⊢; exact hU_odd_a25 b hab hpar
      · have hae : a = ⟨26, by decide⟩ := Fin.ext ha; rw [hae] at hab hpar ⊢; exact hU_odd_a26 b hab hpar
      · have hae : a = ⟨27, by decide⟩ := Fin.ext ha; rw [hae] at hab hpar ⊢; exact hU_odd_a27 b hab hpar
      · have hae : a = ⟨28, by decide⟩ := Fin.ext ha; rw [hae] at hab hpar ⊢; exact hU_odd_a28 b hab hpar
      · have hae : a = ⟨29, by decide⟩ := Fin.ext ha; rw [hae] at hab hpar ⊢; exact hU_odd_a29 b hab hpar
      · have hae : a = ⟨30, by decide⟩ := Fin.ext ha; rw [hae] at hab hpar ⊢; exact hU_odd_a30 b hab hpar
      · have hae : a = ⟨31, by decide⟩ := Fin.ext ha; rw [hae] at hab hpar ⊢; exact hU_odd_a31 b hab hpar
      · have hae : a = ⟨32, by decide⟩ := Fin.ext ha; rw [hae] at hab hpar ⊢; exact hU_odd_a32 b hab hpar
      · have hae : a = ⟨33, by decide⟩ := Fin.ext ha; rw [hae] at hab hpar ⊢; exact hU_odd_a33 b hab hpar
      · have hae : a = ⟨34, by decide⟩ := Fin.ext ha; rw [hae] at hab hpar ⊢; exact hU_odd_a34 b hab hpar
    exact polyL3Rat_eq_zero_of_linB a b fL3Z gL3Z (lsOdd a b) (DU : ℚ) hDUne _ (fun J hnv => by rw [hQ_suppZ J a b hnv, hU_suppZ a b J hnv]; simp) hchk
  · intro J2
    have hls : lsOdd a b = [] := by unfold lsOdd; rw [if_neg (fun h => hpar h.2)]
    have hq0 : qNum J2 a b = 0 := hQ_par_all J2 a b (by omega)
    have hu0 : uNum a b J2 = 0 := by
      have hidx : allFin (fun x : Fin 35 => allFin (fun y : Fin 35 =>
        if decide (x.1 ≤ y.1 ∧ (y.1 - x.1) % 2 ≠ 0) then !decide (0 ≤ (uIdxArr.getD x.1 []).getD y.1 (-1)) else true)) = true := by decide
      have h1 := allFin_true (allFin_true hidx a) b
      rw [if_pos (by simp [hab, hpar])] at h1; simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h1
      unfold uNum; rw [if_neg h1]
    rw [hls]; simp [polyL3Rat, hq0, hu0]

private lemma hQ_psd_all (J2 : Fin 103) (hpar : J2.1 % 2 = 0) :
    ∀ x : Fin 35 → ℝ, 0 ≤ ∑ a : Fin 35, ∑ b : Fin 35, x a * (((qNum J2 a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) * x b := by
  apply quadForm_nonneg_of_parity_split
  · intro r c hne; rw [hQ_par_all J2 r c hne]; simp
  ·
    have hmem := mem_valid_J2 J2 hpar
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ
    · have hEq : J2 = ⟨0, by decide⟩ := Fin.ext hJ
      rw [hEq]
      have h0_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 => if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) then matAt 0 qMat0 r c == 0 else true)) = true := by decide
      have h0 : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 => if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) then qNum ⟨0, by decide⟩ r c == 0 else true)) = true := by have hq : qNum ⟨0, by decide⟩ = matAt 0 qMat0 := rfl; rw [hq]; exact h0_raw
      intro x; refine Finset.sum_nonneg (fun r _ => Finset.sum_nonneg (fun c _ => ?_))
      by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
      · have h1 := allFin_true (allFin_true h0 r) c; rw [if_pos (by simp [hp])] at h1; rw [if_pos hp, beq_iff_eq.mp h1]; simp
      · simp [hp]
    · have hEq : J2 = ⟨2, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_2_even
    · have hEq : J2 = ⟨4, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_4_even
    · have hEq : J2 = ⟨6, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_6_even
    · have hEq : J2 = ⟨8, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_8_even
    · have hEq : J2 = ⟨10, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_10_even
    · have hEq : J2 = ⟨12, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_12_even
    · have hEq : J2 = ⟨14, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_14_even
    · have hEq : J2 = ⟨16, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_16_even
    · have hEq : J2 = ⟨18, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_18_even
    · have hEq : J2 = ⟨20, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_20_even
    · have hEq : J2 = ⟨22, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_22_even
    · have hEq : J2 = ⟨24, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_24_even
    · have hEq : J2 = ⟨26, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_26_even
    · have hEq : J2 = ⟨28, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_28_even
    · have hEq : J2 = ⟨30, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_30_even
    · have hEq : J2 = ⟨32, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_32_even
    · have hEq : J2 = ⟨34, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_34_even
    · have hEq : J2 = ⟨36, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_36_even
    · have hEq : J2 = ⟨38, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_38_even
    · have hEq : J2 = ⟨40, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_40_even
    · have hEq : J2 = ⟨42, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_42_even
    · have hEq : J2 = ⟨44, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_44_even
    · have hEq : J2 = ⟨46, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_46_even
    · have hEq : J2 = ⟨48, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_48_even
    · have hEq : J2 = ⟨50, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_50_even
    · have hEq : J2 = ⟨52, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_52_even
    · have hEq : J2 = ⟨54, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_54_even
    · have hEq : J2 = ⟨56, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_56_even
    · have hEq : J2 = ⟨58, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_58_even
    · have hEq : J2 = ⟨60, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_60_even
    · have hEq : J2 = ⟨62, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_62_even
    · have hEq : J2 = ⟨64, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_64_even
    · have hEq : J2 = ⟨66, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_66_even
    · have hEq : J2 = ⟨68, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_68_even
    · have hEq : J2 = ⟨70, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_70_even
    · have hEq : J2 = ⟨72, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_72_even
    · have hEq : J2 = ⟨74, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_74_even
    · have hEq : J2 = ⟨76, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_76_even
    · have hEq : J2 = ⟨78, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_78_even
    · have hEq : J2 = ⟨80, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_80_even
    · have hEq : J2 = ⟨82, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_82_even
    · have hEq : J2 = ⟨84, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_84_even
    · have hEq : J2 = ⟨86, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_86_even
    · have hEq : J2 = ⟨88, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_88_even
    · have hEq : J2 = ⟨90, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_90_even
    · have hEq : J2 = ⟨92, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_92_even
    · have hEq : J2 = ⟨94, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_94_even
    · have hEq : J2 = ⟨96, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_96_even
    · have hEq : J2 = ⟨98, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_98_even
    · have hEq : J2 = ⟨100, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_100_even
    · have hEq : J2 = ⟨102, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_102_even
  ·
    have hmem := mem_valid_J2 J2 hpar
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ
    · have hEq : J2 = ⟨0, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_0_odd
    · have hEq : J2 = ⟨2, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_2_odd
    · have hEq : J2 = ⟨4, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_4_odd
    · have hEq : J2 = ⟨6, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_6_odd
    · have hEq : J2 = ⟨8, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_8_odd
    · have hEq : J2 = ⟨10, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_10_odd
    · have hEq : J2 = ⟨12, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_12_odd
    · have hEq : J2 = ⟨14, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_14_odd
    · have hEq : J2 = ⟨16, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_16_odd
    · have hEq : J2 = ⟨18, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_18_odd
    · have hEq : J2 = ⟨20, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_20_odd
    · have hEq : J2 = ⟨22, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_22_odd
    · have hEq : J2 = ⟨24, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_24_odd
    · have hEq : J2 = ⟨26, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_26_odd
    · have hEq : J2 = ⟨28, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_28_odd
    · have hEq : J2 = ⟨30, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_30_odd
    · have hEq : J2 = ⟨32, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_32_odd
    · have hEq : J2 = ⟨34, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_34_odd
    · have hEq : J2 = ⟨36, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_36_odd
    · have hEq : J2 = ⟨38, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_38_odd
    · have hEq : J2 = ⟨40, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_40_odd
    · have hEq : J2 = ⟨42, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_42_odd
    · have hEq : J2 = ⟨44, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_44_odd
    · have hEq : J2 = ⟨46, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_46_odd
    · have hEq : J2 = ⟨48, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_48_odd
    · have hEq : J2 = ⟨50, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_50_odd
    · have hEq : J2 = ⟨52, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_52_odd
    · have hEq : J2 = ⟨54, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_54_odd
    · have hEq : J2 = ⟨56, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_56_odd
    · have hEq : J2 = ⟨58, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_58_odd
    · have hEq : J2 = ⟨60, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_60_odd
    · have hEq : J2 = ⟨62, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_62_odd
    · have hEq : J2 = ⟨64, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_64_odd
    · have hEq : J2 = ⟨66, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_66_odd
    · have hEq : J2 = ⟨68, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_68_odd
    · have hEq : J2 = ⟨70, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_70_odd
    · have hEq : J2 = ⟨72, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_72_odd
    · have hEq : J2 = ⟨74, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_74_odd
    · have hEq : J2 = ⟨76, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_76_odd
    · have hEq : J2 = ⟨78, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_78_odd
    · have hEq : J2 = ⟨80, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_80_odd
    · have hEq : J2 = ⟨82, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_82_odd
    · have hEq : J2 = ⟨84, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_84_odd
    · have hEq : J2 = ⟨86, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_86_odd
    · have hEq : J2 = ⟨88, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_88_odd
    · have hEq : J2 = ⟨90, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_90_odd
    · have hEq : J2 = ⟨92, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_92_odd
    · have hEq : J2 = ⟨94, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_94_odd
    · have hEq : J2 = ⟨96, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_96_odd
    · have hEq : J2 = ⟨98, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_98_odd
    · have hEq : J2 = ⟨100, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_100_odd
    · have hEq : J2 = ⟨102, by decide⟩ := Fin.ext hJ
      rw [hEq]
      have h0_raw : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 => if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) then matAt 102 qMat51 r c == 0 else true)) = true := by decide
      have h0 : allFin (fun r : Fin 35 => allFin (fun c : Fin 35 => if decide (r.1 % 2 = 1 ∧ c.1 % 2 = 1) then qNum ⟨102, by decide⟩ r c == 0 else true)) = true := by have hq : qNum ⟨102, by decide⟩ = matAt 102 qMat51 := rfl; rw [hq]; exact h0_raw
      intro x; refine Finset.sum_nonneg (fun r _ => Finset.sum_nonneg (fun c _ => ?_))
      by_cases hp : r.1 % 2 = 1 ∧ c.1 % 2 = 1
      · have h1 := allFin_true (allFin_true h0 r) c; rw [if_pos (by simp [hp])] at h1; rw [if_pos hp, beq_iff_eq.mp h1]; simp
      · simp [hp]

private lemma hSJ_psd_all (J2 : Fin 103) (hpar : J2.1 % 2 = 0) :
    ∀ x : Fin 35 → ℝ, 0 ≤ ∑ r : Fin 35, ∑ c : Fin 35, x r * (((sjNum J2 r c : ℚ) / (sjDen J2 : ℚ) : ℚ) : ℝ) * x c := by
  have hmem := mem_valid_J2 J2 hpar
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ
  · have hEq : J2 = ⟨0, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_0
  · have hEq : J2 = ⟨2, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_2
  · have hEq : J2 = ⟨4, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_4
  · have hEq : J2 = ⟨6, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_6
  · have hEq : J2 = ⟨8, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_8
  · have hEq : J2 = ⟨10, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_10
  · have hEq : J2 = ⟨12, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_12
  · have hEq : J2 = ⟨14, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_14
  · have hEq : J2 = ⟨16, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_16
  · have hEq : J2 = ⟨18, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_18
  · have hEq : J2 = ⟨20, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_20
  · have hEq : J2 = ⟨22, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_22
  · have hEq : J2 = ⟨24, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_24
  · have hEq : J2 = ⟨26, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_26
  · have hEq : J2 = ⟨28, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_28
  · have hEq : J2 = ⟨30, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_30
  · have hEq : J2 = ⟨32, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_32
  · have hEq : J2 = ⟨34, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_34
  · have hEq : J2 = ⟨36, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_36
  · have hEq : J2 = ⟨38, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_38
  · have hEq : J2 = ⟨40, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_40
  · have hEq : J2 = ⟨42, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_42
  · have hEq : J2 = ⟨44, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_44
  · have hEq : J2 = ⟨46, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_46
  · have hEq : J2 = ⟨48, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_48
  · have hEq : J2 = ⟨50, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_50
  · have hEq : J2 = ⟨52, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_52
  · have hEq : J2 = ⟨54, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_54
  · have hEq : J2 = ⟨56, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_56
  · have hEq : J2 = ⟨58, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_58
  · have hEq : J2 = ⟨60, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_60
  · have hEq : J2 = ⟨62, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_62
  · have hEq : J2 = ⟨64, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_64
  · have hEq : J2 = ⟨66, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_66
  · have hEq : J2 = ⟨68, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_68
  · have hEq : J2 = ⟨70, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_70
  · have hEq : J2 = ⟨72, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_72
  · have hEq : J2 = ⟨74, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_74
  · have hEq : J2 = ⟨76, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_76
  · have hEq : J2 = ⟨78, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_78
  · have hEq : J2 = ⟨80, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_80
  · have hEq : J2 = ⟨82, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_82
  · have hEq : J2 = ⟨84, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_84
  · have hEq : J2 = ⟨86, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_86
  · have hEq : J2 = ⟨88, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_88
  · have hEq : J2 = ⟨90, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_90
  · have hEq : J2 = ⟨92, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_92
  · have hEq : J2 = ⟨94, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_94
  · have hEq : J2 = ⟨96, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_96
  · have hEq : J2 = ⟨98, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_98
  · have hEq : J2 = ⟨100, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_100
  · have hEq : J2 = ⟨102, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_102

/-- **Certified Milestone 3 Theorem**: No 3-error-correcting PI qubit code exists on `n = 34` qubits. -/
theorem no_pi_code_34 : ¬ piCodeExists 34 3 := by
  obtain ⟨hDF, hFsum, hFeig, hMdef, hMsq, hMF⟩ := scalarFM_of_checkB (n := 34) DF FInt hScalarFM_chk
  obtain ⟨hRD, hy0neg, hDW, hDU, _⟩ := hConst_pos
  obtain ⟨hmzaPos, hmza_eq⟩ := mza_eq_of_checkB (n := 34) DF roundDen mzaDen hDF hRD FInt lamNum mzaNum hMza_chk
  have hdDen_pos : ∀ J2 : Fin 103, J2.1 % 2 = 0 → 0 < dDen J2 := by
    intro J2 hpar; rcases s23Rp_of_checkB (n := 34) J2 (dDen J2) (dNum J2) (s23Den J2) (s23Num J2) (rpDen J2) (rpNum J2) (hS23Rp_all J2 hpar) with ⟨⟨h, _, _⟩, _⟩; exact h
  obtain ⟨hL3_up, hL3_dn⟩ := hL3_of_checkL3FacB (n := 34) dDen dNum hdDen_pos fL3Z gL3Z hL3Fac_chk
  have hRp_supp_all : ∀ (J2 : Fin 103) (a b : Fin 35), ¬ (IsValidPair3 34 J2.1 a.1 ∧ IsValidPair3 34 J2.1 b.1) →
      (rpNum J2 a b : ℚ) / (rpDen J2 : ℚ) = 0 := by
    intro J2 a b hnv
    by_cases hpar : J2.1 % 2 = 0
    · rcases s23Rp_of_checkB (n := 34) J2 (dDen J2) (dNum J2) (s23Den J2) (s23Num J2) (rpDen J2) (rpNum J2) (hS23Rp_all J2 hpar) with ⟨_, _, _, _, _, _, _, h, _⟩; exact h a b hnv
    · have h0 : rpNum J2 a b = 0 := by unfold rpNum; simp [hpar]
      rw [h0]; simp
  have hRp_zero_all : ∀ (J2 : Fin 103) (a b : Fin 35), J2.1 % 2 = 0 →
      ¬ (IsValidPair3 34 J2.1 a.1 ∧ IsValidPair3 34 J2.1 b.1) → rpNum J2 a b = 0 := by
    intro J2 a b hpar hnv
    have h1 := hRp_supp_all J2 a b hnv
    have hrpPos : (0 : ℚ) < (rpDen J2 : ℚ) := by rcases s23Rp_of_checkB (n := 34) J2 (dDen J2) (dNum J2) (s23Den J2) (s23Num J2) (rpDen J2) (rpNum J2) (hS23Rp_all J2 hpar) with ⟨⟨_, _, h⟩, _⟩; exact_mod_cast h
    have h0 : (rpNum J2 a b : ℚ) = 0 := (div_eq_zero_iff.mp h1).resolve_right hrpPos.ne'
    exact_mod_cast h0
  have hStat_all : ∀ (J2 : Fin 103), J2.1 % 2 = 0 →
      ∀ (r c : Fin 35), IsValidPair3 34 J2.1 r.1 → IsValidPair3 34 J2.1 c.1 →
        (34 - r.1) % 2 = 0 → (34 - c.1) % 2 = 0 →
        (sjNum J2 r c : ℚ) / (sjDen J2 : ℚ) =
          dualStatRHS 34 (fun J a b => (rpNum J a b : ℚ) / (rpDen J : ℚ))
            (dualCZ 34 ((y0Num : ℚ) / (roundDen : ℚ))
              (fun J a => (dNum J a : ℚ) / (dDen J : ℚ))
              (fun J a b => (rpNum J a b : ℚ) / (rpDen J : ℚ))
              (fun a b J => (wNum a b J : ℚ) / (DW : ℚ))
              (fun l a => (FInt l a : ℚ) / (DF : ℚ))
              (fun l a => (MIntOfF FInt l a : ℚ) / (DF : ℚ))
              (fun i => (lamNum i : ℚ) / (roundDen : ℚ))
              (fun a b J => (uNum a b J : ℚ) / (DU : ℚ))) J2 r c := by
    intro J2 hpar
    rcases s23Rp_of_checkB (n := 34) J2 (dDen J2) (dNum J2) (s23Den J2) (s23Num J2) (rpDen J2) (rpNum J2) (hS23Rp_all J2 hpar) with ⟨⟨hDD, _, hRpD⟩, _⟩
    let dQ : Fin 103 → Fin 35 → ℚ := fun J a => (dNum J a : ℚ) / (dDen J : ℚ)
    let RpQ : Fin 103 → Fin 35 → Fin 35 → ℚ := fun J a b => (rpNum J a b : ℚ) / (rpDen J : ℚ)
    let WQ : Fin 35 → Fin 35 → Fin 103 → ℚ := fun a b J => (wNum a b J : ℚ) / (DW : ℚ)
    let UQ : Fin 35 → Fin 35 → Fin 103 → ℚ := fun a b J => (uNum a b J : ℚ) / (DU : ℚ)
    let FQ : Fin 35 → Fin 35 → ℚ := fun l a => (FInt l a : ℚ) / (DF : ℚ)
    let MQ : Fin 35 → Fin 35 → ℚ := fun l a => (MIntOfF FInt l a : ℚ) / (DF : ℚ)
    let lamQ : Fin 105 → ℚ := fun i => (lamNum i : ℚ) / (roundDen : ℚ)
    have hmem := mem_valid_J2 J2 hpar
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ
    · have hEq : J2 = ⟨0, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 34) ⟨0, by decide⟩ y0Num roundDen (dDen ⟨0, by decide⟩) mzaDen DW DU (rpDen ⟨0, by decide⟩) (sjDen ⟨0, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_0.1 czMult_0.2.1 czMult_0.2.2.1 czMult_0.2.2.2.1 czMult_0.2.2.2.2.1 czMult_0.2.2.2.2.2 (dNum ⟨0, by decide⟩) mzaNum (rpNum ⟨0, by decide⟩) (fun a b => wNum a b ⟨0, by decide⟩) (fun a b => uNum a b ⟨0, by decide⟩) (sjNum ⟨0, by decide⟩) (fun a b => hRp_zero_all ⟨0, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_0
    · have hEq : J2 = ⟨2, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 34) ⟨2, by decide⟩ y0Num roundDen (dDen ⟨2, by decide⟩) mzaDen DW DU (rpDen ⟨2, by decide⟩) (sjDen ⟨2, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_2.1 czMult_2.2.1 czMult_2.2.2.1 czMult_2.2.2.2.1 czMult_2.2.2.2.2.1 czMult_2.2.2.2.2.2 (dNum ⟨2, by decide⟩) mzaNum (rpNum ⟨2, by decide⟩) (fun a b => wNum a b ⟨2, by decide⟩) (fun a b => uNum a b ⟨2, by decide⟩) (sjNum ⟨2, by decide⟩) (fun a b => hRp_zero_all ⟨2, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_2
    · have hEq : J2 = ⟨4, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 34) ⟨4, by decide⟩ y0Num roundDen (dDen ⟨4, by decide⟩) mzaDen DW DU (rpDen ⟨4, by decide⟩) (sjDen ⟨4, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_4.1 czMult_4.2.1 czMult_4.2.2.1 czMult_4.2.2.2.1 czMult_4.2.2.2.2.1 czMult_4.2.2.2.2.2 (dNum ⟨4, by decide⟩) mzaNum (rpNum ⟨4, by decide⟩) (fun a b => wNum a b ⟨4, by decide⟩) (fun a b => uNum a b ⟨4, by decide⟩) (sjNum ⟨4, by decide⟩) (fun a b => hRp_zero_all ⟨4, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_4
    · have hEq : J2 = ⟨6, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 34) ⟨6, by decide⟩ y0Num roundDen (dDen ⟨6, by decide⟩) mzaDen DW DU (rpDen ⟨6, by decide⟩) (sjDen ⟨6, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_6.1 czMult_6.2.1 czMult_6.2.2.1 czMult_6.2.2.2.1 czMult_6.2.2.2.2.1 czMult_6.2.2.2.2.2 (dNum ⟨6, by decide⟩) mzaNum (rpNum ⟨6, by decide⟩) (fun a b => wNum a b ⟨6, by decide⟩) (fun a b => uNum a b ⟨6, by decide⟩) (sjNum ⟨6, by decide⟩) (fun a b => hRp_zero_all ⟨6, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_6
    · have hEq : J2 = ⟨8, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 34) ⟨8, by decide⟩ y0Num roundDen (dDen ⟨8, by decide⟩) mzaDen DW DU (rpDen ⟨8, by decide⟩) (sjDen ⟨8, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_8.1 czMult_8.2.1 czMult_8.2.2.1 czMult_8.2.2.2.1 czMult_8.2.2.2.2.1 czMult_8.2.2.2.2.2 (dNum ⟨8, by decide⟩) mzaNum (rpNum ⟨8, by decide⟩) (fun a b => wNum a b ⟨8, by decide⟩) (fun a b => uNum a b ⟨8, by decide⟩) (sjNum ⟨8, by decide⟩) (fun a b => hRp_zero_all ⟨8, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_8
    · have hEq : J2 = ⟨10, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 34) ⟨10, by decide⟩ y0Num roundDen (dDen ⟨10, by decide⟩) mzaDen DW DU (rpDen ⟨10, by decide⟩) (sjDen ⟨10, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_10.1 czMult_10.2.1 czMult_10.2.2.1 czMult_10.2.2.2.1 czMult_10.2.2.2.2.1 czMult_10.2.2.2.2.2 (dNum ⟨10, by decide⟩) mzaNum (rpNum ⟨10, by decide⟩) (fun a b => wNum a b ⟨10, by decide⟩) (fun a b => uNum a b ⟨10, by decide⟩) (sjNum ⟨10, by decide⟩) (fun a b => hRp_zero_all ⟨10, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_10
    · have hEq : J2 = ⟨12, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 34) ⟨12, by decide⟩ y0Num roundDen (dDen ⟨12, by decide⟩) mzaDen DW DU (rpDen ⟨12, by decide⟩) (sjDen ⟨12, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_12.1 czMult_12.2.1 czMult_12.2.2.1 czMult_12.2.2.2.1 czMult_12.2.2.2.2.1 czMult_12.2.2.2.2.2 (dNum ⟨12, by decide⟩) mzaNum (rpNum ⟨12, by decide⟩) (fun a b => wNum a b ⟨12, by decide⟩) (fun a b => uNum a b ⟨12, by decide⟩) (sjNum ⟨12, by decide⟩) (fun a b => hRp_zero_all ⟨12, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_12
    · have hEq : J2 = ⟨14, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 34) ⟨14, by decide⟩ y0Num roundDen (dDen ⟨14, by decide⟩) mzaDen DW DU (rpDen ⟨14, by decide⟩) (sjDen ⟨14, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_14.1 czMult_14.2.1 czMult_14.2.2.1 czMult_14.2.2.2.1 czMult_14.2.2.2.2.1 czMult_14.2.2.2.2.2 (dNum ⟨14, by decide⟩) mzaNum (rpNum ⟨14, by decide⟩) (fun a b => wNum a b ⟨14, by decide⟩) (fun a b => uNum a b ⟨14, by decide⟩) (sjNum ⟨14, by decide⟩) (fun a b => hRp_zero_all ⟨14, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_14
    · have hEq : J2 = ⟨16, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 34) ⟨16, by decide⟩ y0Num roundDen (dDen ⟨16, by decide⟩) mzaDen DW DU (rpDen ⟨16, by decide⟩) (sjDen ⟨16, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_16.1 czMult_16.2.1 czMult_16.2.2.1 czMult_16.2.2.2.1 czMult_16.2.2.2.2.1 czMult_16.2.2.2.2.2 (dNum ⟨16, by decide⟩) mzaNum (rpNum ⟨16, by decide⟩) (fun a b => wNum a b ⟨16, by decide⟩) (fun a b => uNum a b ⟨16, by decide⟩) (sjNum ⟨16, by decide⟩) (fun a b => hRp_zero_all ⟨16, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_16
    · have hEq : J2 = ⟨18, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 34) ⟨18, by decide⟩ y0Num roundDen (dDen ⟨18, by decide⟩) mzaDen DW DU (rpDen ⟨18, by decide⟩) (sjDen ⟨18, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_18.1 czMult_18.2.1 czMult_18.2.2.1 czMult_18.2.2.2.1 czMult_18.2.2.2.2.1 czMult_18.2.2.2.2.2 (dNum ⟨18, by decide⟩) mzaNum (rpNum ⟨18, by decide⟩) (fun a b => wNum a b ⟨18, by decide⟩) (fun a b => uNum a b ⟨18, by decide⟩) (sjNum ⟨18, by decide⟩) (fun a b => hRp_zero_all ⟨18, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_18
    · have hEq : J2 = ⟨20, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 34) ⟨20, by decide⟩ y0Num roundDen (dDen ⟨20, by decide⟩) mzaDen DW DU (rpDen ⟨20, by decide⟩) (sjDen ⟨20, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_20.1 czMult_20.2.1 czMult_20.2.2.1 czMult_20.2.2.2.1 czMult_20.2.2.2.2.1 czMult_20.2.2.2.2.2 (dNum ⟨20, by decide⟩) mzaNum (rpNum ⟨20, by decide⟩) (fun a b => wNum a b ⟨20, by decide⟩) (fun a b => uNum a b ⟨20, by decide⟩) (sjNum ⟨20, by decide⟩) (fun a b => hRp_zero_all ⟨20, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_20
    · have hEq : J2 = ⟨22, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 34) ⟨22, by decide⟩ y0Num roundDen (dDen ⟨22, by decide⟩) mzaDen DW DU (rpDen ⟨22, by decide⟩) (sjDen ⟨22, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_22.1 czMult_22.2.1 czMult_22.2.2.1 czMult_22.2.2.2.1 czMult_22.2.2.2.2.1 czMult_22.2.2.2.2.2 (dNum ⟨22, by decide⟩) mzaNum (rpNum ⟨22, by decide⟩) (fun a b => wNum a b ⟨22, by decide⟩) (fun a b => uNum a b ⟨22, by decide⟩) (sjNum ⟨22, by decide⟩) (fun a b => hRp_zero_all ⟨22, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_22
    · have hEq : J2 = ⟨24, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 34) ⟨24, by decide⟩ y0Num roundDen (dDen ⟨24, by decide⟩) mzaDen DW DU (rpDen ⟨24, by decide⟩) (sjDen ⟨24, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_24.1 czMult_24.2.1 czMult_24.2.2.1 czMult_24.2.2.2.1 czMult_24.2.2.2.2.1 czMult_24.2.2.2.2.2 (dNum ⟨24, by decide⟩) mzaNum (rpNum ⟨24, by decide⟩) (fun a b => wNum a b ⟨24, by decide⟩) (fun a b => uNum a b ⟨24, by decide⟩) (sjNum ⟨24, by decide⟩) (fun a b => hRp_zero_all ⟨24, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_24
    · have hEq : J2 = ⟨26, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 34) ⟨26, by decide⟩ y0Num roundDen (dDen ⟨26, by decide⟩) mzaDen DW DU (rpDen ⟨26, by decide⟩) (sjDen ⟨26, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_26.1 czMult_26.2.1 czMult_26.2.2.1 czMult_26.2.2.2.1 czMult_26.2.2.2.2.1 czMult_26.2.2.2.2.2 (dNum ⟨26, by decide⟩) mzaNum (rpNum ⟨26, by decide⟩) (fun a b => wNum a b ⟨26, by decide⟩) (fun a b => uNum a b ⟨26, by decide⟩) (sjNum ⟨26, by decide⟩) (fun a b => hRp_zero_all ⟨26, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_26
    · have hEq : J2 = ⟨28, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 34) ⟨28, by decide⟩ y0Num roundDen (dDen ⟨28, by decide⟩) mzaDen DW DU (rpDen ⟨28, by decide⟩) (sjDen ⟨28, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_28.1 czMult_28.2.1 czMult_28.2.2.1 czMult_28.2.2.2.1 czMult_28.2.2.2.2.1 czMult_28.2.2.2.2.2 (dNum ⟨28, by decide⟩) mzaNum (rpNum ⟨28, by decide⟩) (fun a b => wNum a b ⟨28, by decide⟩) (fun a b => uNum a b ⟨28, by decide⟩) (sjNum ⟨28, by decide⟩) (fun a b => hRp_zero_all ⟨28, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_28
    · have hEq : J2 = ⟨30, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 34) ⟨30, by decide⟩ y0Num roundDen (dDen ⟨30, by decide⟩) mzaDen DW DU (rpDen ⟨30, by decide⟩) (sjDen ⟨30, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_30.1 czMult_30.2.1 czMult_30.2.2.1 czMult_30.2.2.2.1 czMult_30.2.2.2.2.1 czMult_30.2.2.2.2.2 (dNum ⟨30, by decide⟩) mzaNum (rpNum ⟨30, by decide⟩) (fun a b => wNum a b ⟨30, by decide⟩) (fun a b => uNum a b ⟨30, by decide⟩) (sjNum ⟨30, by decide⟩) (fun a b => hRp_zero_all ⟨30, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_30
    · have hEq : J2 = ⟨32, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 34) ⟨32, by decide⟩ y0Num roundDen (dDen ⟨32, by decide⟩) mzaDen DW DU (rpDen ⟨32, by decide⟩) (sjDen ⟨32, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_32.1 czMult_32.2.1 czMult_32.2.2.1 czMult_32.2.2.2.1 czMult_32.2.2.2.2.1 czMult_32.2.2.2.2.2 (dNum ⟨32, by decide⟩) mzaNum (rpNum ⟨32, by decide⟩) (fun a b => wNum a b ⟨32, by decide⟩) (fun a b => uNum a b ⟨32, by decide⟩) (sjNum ⟨32, by decide⟩) (fun a b => hRp_zero_all ⟨32, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_32
    · have hEq : J2 = ⟨34, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 34) ⟨34, by decide⟩ y0Num roundDen (dDen ⟨34, by decide⟩) mzaDen DW DU (rpDen ⟨34, by decide⟩) (sjDen ⟨34, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_34.1 czMult_34.2.1 czMult_34.2.2.1 czMult_34.2.2.2.1 czMult_34.2.2.2.2.1 czMult_34.2.2.2.2.2 (dNum ⟨34, by decide⟩) mzaNum (rpNum ⟨34, by decide⟩) (fun a b => wNum a b ⟨34, by decide⟩) (fun a b => uNum a b ⟨34, by decide⟩) (sjNum ⟨34, by decide⟩) (fun a b => hRp_zero_all ⟨34, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_34
    · have hEq : J2 = ⟨36, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 34) ⟨36, by decide⟩ y0Num roundDen (dDen ⟨36, by decide⟩) mzaDen DW DU (rpDen ⟨36, by decide⟩) (sjDen ⟨36, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_36.1 czMult_36.2.1 czMult_36.2.2.1 czMult_36.2.2.2.1 czMult_36.2.2.2.2.1 czMult_36.2.2.2.2.2 (dNum ⟨36, by decide⟩) mzaNum (rpNum ⟨36, by decide⟩) (fun a b => wNum a b ⟨36, by decide⟩) (fun a b => uNum a b ⟨36, by decide⟩) (sjNum ⟨36, by decide⟩) (fun a b => hRp_zero_all ⟨36, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_36
    · have hEq : J2 = ⟨38, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 34) ⟨38, by decide⟩ y0Num roundDen (dDen ⟨38, by decide⟩) mzaDen DW DU (rpDen ⟨38, by decide⟩) (sjDen ⟨38, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_38.1 czMult_38.2.1 czMult_38.2.2.1 czMult_38.2.2.2.1 czMult_38.2.2.2.2.1 czMult_38.2.2.2.2.2 (dNum ⟨38, by decide⟩) mzaNum (rpNum ⟨38, by decide⟩) (fun a b => wNum a b ⟨38, by decide⟩) (fun a b => uNum a b ⟨38, by decide⟩) (sjNum ⟨38, by decide⟩) (fun a b => hRp_zero_all ⟨38, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_38
    · have hEq : J2 = ⟨40, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 34) ⟨40, by decide⟩ y0Num roundDen (dDen ⟨40, by decide⟩) mzaDen DW DU (rpDen ⟨40, by decide⟩) (sjDen ⟨40, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_40.1 czMult_40.2.1 czMult_40.2.2.1 czMult_40.2.2.2.1 czMult_40.2.2.2.2.1 czMult_40.2.2.2.2.2 (dNum ⟨40, by decide⟩) mzaNum (rpNum ⟨40, by decide⟩) (fun a b => wNum a b ⟨40, by decide⟩) (fun a b => uNum a b ⟨40, by decide⟩) (sjNum ⟨40, by decide⟩) (fun a b => hRp_zero_all ⟨40, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_40
    · have hEq : J2 = ⟨42, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 34) ⟨42, by decide⟩ y0Num roundDen (dDen ⟨42, by decide⟩) mzaDen DW DU (rpDen ⟨42, by decide⟩) (sjDen ⟨42, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_42.1 czMult_42.2.1 czMult_42.2.2.1 czMult_42.2.2.2.1 czMult_42.2.2.2.2.1 czMult_42.2.2.2.2.2 (dNum ⟨42, by decide⟩) mzaNum (rpNum ⟨42, by decide⟩) (fun a b => wNum a b ⟨42, by decide⟩) (fun a b => uNum a b ⟨42, by decide⟩) (sjNum ⟨42, by decide⟩) (fun a b => hRp_zero_all ⟨42, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_42
    · have hEq : J2 = ⟨44, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 34) ⟨44, by decide⟩ y0Num roundDen (dDen ⟨44, by decide⟩) mzaDen DW DU (rpDen ⟨44, by decide⟩) (sjDen ⟨44, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_44.1 czMult_44.2.1 czMult_44.2.2.1 czMult_44.2.2.2.1 czMult_44.2.2.2.2.1 czMult_44.2.2.2.2.2 (dNum ⟨44, by decide⟩) mzaNum (rpNum ⟨44, by decide⟩) (fun a b => wNum a b ⟨44, by decide⟩) (fun a b => uNum a b ⟨44, by decide⟩) (sjNum ⟨44, by decide⟩) (fun a b => hRp_zero_all ⟨44, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_44
    · have hEq : J2 = ⟨46, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 34) ⟨46, by decide⟩ y0Num roundDen (dDen ⟨46, by decide⟩) mzaDen DW DU (rpDen ⟨46, by decide⟩) (sjDen ⟨46, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_46.1 czMult_46.2.1 czMult_46.2.2.1 czMult_46.2.2.2.1 czMult_46.2.2.2.2.1 czMult_46.2.2.2.2.2 (dNum ⟨46, by decide⟩) mzaNum (rpNum ⟨46, by decide⟩) (fun a b => wNum a b ⟨46, by decide⟩) (fun a b => uNum a b ⟨46, by decide⟩) (sjNum ⟨46, by decide⟩) (fun a b => hRp_zero_all ⟨46, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_46
    · have hEq : J2 = ⟨48, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 34) ⟨48, by decide⟩ y0Num roundDen (dDen ⟨48, by decide⟩) mzaDen DW DU (rpDen ⟨48, by decide⟩) (sjDen ⟨48, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_48.1 czMult_48.2.1 czMult_48.2.2.1 czMult_48.2.2.2.1 czMult_48.2.2.2.2.1 czMult_48.2.2.2.2.2 (dNum ⟨48, by decide⟩) mzaNum (rpNum ⟨48, by decide⟩) (fun a b => wNum a b ⟨48, by decide⟩) (fun a b => uNum a b ⟨48, by decide⟩) (sjNum ⟨48, by decide⟩) (fun a b => hRp_zero_all ⟨48, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_48
    · have hEq : J2 = ⟨50, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 34) ⟨50, by decide⟩ y0Num roundDen (dDen ⟨50, by decide⟩) mzaDen DW DU (rpDen ⟨50, by decide⟩) (sjDen ⟨50, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_50.1 czMult_50.2.1 czMult_50.2.2.1 czMult_50.2.2.2.1 czMult_50.2.2.2.2.1 czMult_50.2.2.2.2.2 (dNum ⟨50, by decide⟩) mzaNum (rpNum ⟨50, by decide⟩) (fun a b => wNum a b ⟨50, by decide⟩) (fun a b => uNum a b ⟨50, by decide⟩) (sjNum ⟨50, by decide⟩) (fun a b => hRp_zero_all ⟨50, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_50
    · have hEq : J2 = ⟨52, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 34) ⟨52, by decide⟩ y0Num roundDen (dDen ⟨52, by decide⟩) mzaDen DW DU (rpDen ⟨52, by decide⟩) (sjDen ⟨52, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_52.1 czMult_52.2.1 czMult_52.2.2.1 czMult_52.2.2.2.1 czMult_52.2.2.2.2.1 czMult_52.2.2.2.2.2 (dNum ⟨52, by decide⟩) mzaNum (rpNum ⟨52, by decide⟩) (fun a b => wNum a b ⟨52, by decide⟩) (fun a b => uNum a b ⟨52, by decide⟩) (sjNum ⟨52, by decide⟩) (fun a b => hRp_zero_all ⟨52, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_52
    · have hEq : J2 = ⟨54, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 34) ⟨54, by decide⟩ y0Num roundDen (dDen ⟨54, by decide⟩) mzaDen DW DU (rpDen ⟨54, by decide⟩) (sjDen ⟨54, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_54.1 czMult_54.2.1 czMult_54.2.2.1 czMult_54.2.2.2.1 czMult_54.2.2.2.2.1 czMult_54.2.2.2.2.2 (dNum ⟨54, by decide⟩) mzaNum (rpNum ⟨54, by decide⟩) (fun a b => wNum a b ⟨54, by decide⟩) (fun a b => uNum a b ⟨54, by decide⟩) (sjNum ⟨54, by decide⟩) (fun a b => hRp_zero_all ⟨54, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_54
    · have hEq : J2 = ⟨56, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 34) ⟨56, by decide⟩ y0Num roundDen (dDen ⟨56, by decide⟩) mzaDen DW DU (rpDen ⟨56, by decide⟩) (sjDen ⟨56, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_56.1 czMult_56.2.1 czMult_56.2.2.1 czMult_56.2.2.2.1 czMult_56.2.2.2.2.1 czMult_56.2.2.2.2.2 (dNum ⟨56, by decide⟩) mzaNum (rpNum ⟨56, by decide⟩) (fun a b => wNum a b ⟨56, by decide⟩) (fun a b => uNum a b ⟨56, by decide⟩) (sjNum ⟨56, by decide⟩) (fun a b => hRp_zero_all ⟨56, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_56
    · have hEq : J2 = ⟨58, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 34) ⟨58, by decide⟩ y0Num roundDen (dDen ⟨58, by decide⟩) mzaDen DW DU (rpDen ⟨58, by decide⟩) (sjDen ⟨58, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_58.1 czMult_58.2.1 czMult_58.2.2.1 czMult_58.2.2.2.1 czMult_58.2.2.2.2.1 czMult_58.2.2.2.2.2 (dNum ⟨58, by decide⟩) mzaNum (rpNum ⟨58, by decide⟩) (fun a b => wNum a b ⟨58, by decide⟩) (fun a b => uNum a b ⟨58, by decide⟩) (sjNum ⟨58, by decide⟩) (fun a b => hRp_zero_all ⟨58, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_58
    · have hEq : J2 = ⟨60, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 34) ⟨60, by decide⟩ y0Num roundDen (dDen ⟨60, by decide⟩) mzaDen DW DU (rpDen ⟨60, by decide⟩) (sjDen ⟨60, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_60.1 czMult_60.2.1 czMult_60.2.2.1 czMult_60.2.2.2.1 czMult_60.2.2.2.2.1 czMult_60.2.2.2.2.2 (dNum ⟨60, by decide⟩) mzaNum (rpNum ⟨60, by decide⟩) (fun a b => wNum a b ⟨60, by decide⟩) (fun a b => uNum a b ⟨60, by decide⟩) (sjNum ⟨60, by decide⟩) (fun a b => hRp_zero_all ⟨60, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_60
    · have hEq : J2 = ⟨62, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 34) ⟨62, by decide⟩ y0Num roundDen (dDen ⟨62, by decide⟩) mzaDen DW DU (rpDen ⟨62, by decide⟩) (sjDen ⟨62, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_62.1 czMult_62.2.1 czMult_62.2.2.1 czMult_62.2.2.2.1 czMult_62.2.2.2.2.1 czMult_62.2.2.2.2.2 (dNum ⟨62, by decide⟩) mzaNum (rpNum ⟨62, by decide⟩) (fun a b => wNum a b ⟨62, by decide⟩) (fun a b => uNum a b ⟨62, by decide⟩) (sjNum ⟨62, by decide⟩) (fun a b => hRp_zero_all ⟨62, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_62
    · have hEq : J2 = ⟨64, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 34) ⟨64, by decide⟩ y0Num roundDen (dDen ⟨64, by decide⟩) mzaDen DW DU (rpDen ⟨64, by decide⟩) (sjDen ⟨64, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_64.1 czMult_64.2.1 czMult_64.2.2.1 czMult_64.2.2.2.1 czMult_64.2.2.2.2.1 czMult_64.2.2.2.2.2 (dNum ⟨64, by decide⟩) mzaNum (rpNum ⟨64, by decide⟩) (fun a b => wNum a b ⟨64, by decide⟩) (fun a b => uNum a b ⟨64, by decide⟩) (sjNum ⟨64, by decide⟩) (fun a b => hRp_zero_all ⟨64, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_64
    · have hEq : J2 = ⟨66, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 34) ⟨66, by decide⟩ y0Num roundDen (dDen ⟨66, by decide⟩) mzaDen DW DU (rpDen ⟨66, by decide⟩) (sjDen ⟨66, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_66.1 czMult_66.2.1 czMult_66.2.2.1 czMult_66.2.2.2.1 czMult_66.2.2.2.2.1 czMult_66.2.2.2.2.2 (dNum ⟨66, by decide⟩) mzaNum (rpNum ⟨66, by decide⟩) (fun a b => wNum a b ⟨66, by decide⟩) (fun a b => uNum a b ⟨66, by decide⟩) (sjNum ⟨66, by decide⟩) (fun a b => hRp_zero_all ⟨66, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_66
    · have hEq : J2 = ⟨68, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 34) ⟨68, by decide⟩ y0Num roundDen (dDen ⟨68, by decide⟩) mzaDen DW DU (rpDen ⟨68, by decide⟩) (sjDen ⟨68, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_68.1 czMult_68.2.1 czMult_68.2.2.1 czMult_68.2.2.2.1 czMult_68.2.2.2.2.1 czMult_68.2.2.2.2.2 (dNum ⟨68, by decide⟩) mzaNum (rpNum ⟨68, by decide⟩) (fun a b => wNum a b ⟨68, by decide⟩) (fun a b => uNum a b ⟨68, by decide⟩) (sjNum ⟨68, by decide⟩) (fun a b => hRp_zero_all ⟨68, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_68
    · have hEq : J2 = ⟨70, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 34) ⟨70, by decide⟩ y0Num roundDen (dDen ⟨70, by decide⟩) mzaDen DW DU (rpDen ⟨70, by decide⟩) (sjDen ⟨70, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_70.1 czMult_70.2.1 czMult_70.2.2.1 czMult_70.2.2.2.1 czMult_70.2.2.2.2.1 czMult_70.2.2.2.2.2 (dNum ⟨70, by decide⟩) mzaNum (rpNum ⟨70, by decide⟩) (fun a b => wNum a b ⟨70, by decide⟩) (fun a b => uNum a b ⟨70, by decide⟩) (sjNum ⟨70, by decide⟩) (fun a b => hRp_zero_all ⟨70, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_70
    · have hEq : J2 = ⟨72, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 34) ⟨72, by decide⟩ y0Num roundDen (dDen ⟨72, by decide⟩) mzaDen DW DU (rpDen ⟨72, by decide⟩) (sjDen ⟨72, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_72.1 czMult_72.2.1 czMult_72.2.2.1 czMult_72.2.2.2.1 czMult_72.2.2.2.2.1 czMult_72.2.2.2.2.2 (dNum ⟨72, by decide⟩) mzaNum (rpNum ⟨72, by decide⟩) (fun a b => wNum a b ⟨72, by decide⟩) (fun a b => uNum a b ⟨72, by decide⟩) (sjNum ⟨72, by decide⟩) (fun a b => hRp_zero_all ⟨72, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_72
    · have hEq : J2 = ⟨74, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 34) ⟨74, by decide⟩ y0Num roundDen (dDen ⟨74, by decide⟩) mzaDen DW DU (rpDen ⟨74, by decide⟩) (sjDen ⟨74, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_74.1 czMult_74.2.1 czMult_74.2.2.1 czMult_74.2.2.2.1 czMult_74.2.2.2.2.1 czMult_74.2.2.2.2.2 (dNum ⟨74, by decide⟩) mzaNum (rpNum ⟨74, by decide⟩) (fun a b => wNum a b ⟨74, by decide⟩) (fun a b => uNum a b ⟨74, by decide⟩) (sjNum ⟨74, by decide⟩) (fun a b => hRp_zero_all ⟨74, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_74
    · have hEq : J2 = ⟨76, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 34) ⟨76, by decide⟩ y0Num roundDen (dDen ⟨76, by decide⟩) mzaDen DW DU (rpDen ⟨76, by decide⟩) (sjDen ⟨76, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_76.1 czMult_76.2.1 czMult_76.2.2.1 czMult_76.2.2.2.1 czMult_76.2.2.2.2.1 czMult_76.2.2.2.2.2 (dNum ⟨76, by decide⟩) mzaNum (rpNum ⟨76, by decide⟩) (fun a b => wNum a b ⟨76, by decide⟩) (fun a b => uNum a b ⟨76, by decide⟩) (sjNum ⟨76, by decide⟩) (fun a b => hRp_zero_all ⟨76, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_76
    · have hEq : J2 = ⟨78, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 34) ⟨78, by decide⟩ y0Num roundDen (dDen ⟨78, by decide⟩) mzaDen DW DU (rpDen ⟨78, by decide⟩) (sjDen ⟨78, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_78.1 czMult_78.2.1 czMult_78.2.2.1 czMult_78.2.2.2.1 czMult_78.2.2.2.2.1 czMult_78.2.2.2.2.2 (dNum ⟨78, by decide⟩) mzaNum (rpNum ⟨78, by decide⟩) (fun a b => wNum a b ⟨78, by decide⟩) (fun a b => uNum a b ⟨78, by decide⟩) (sjNum ⟨78, by decide⟩) (fun a b => hRp_zero_all ⟨78, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_78
    · have hEq : J2 = ⟨80, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 34) ⟨80, by decide⟩ y0Num roundDen (dDen ⟨80, by decide⟩) mzaDen DW DU (rpDen ⟨80, by decide⟩) (sjDen ⟨80, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_80.1 czMult_80.2.1 czMult_80.2.2.1 czMult_80.2.2.2.1 czMult_80.2.2.2.2.1 czMult_80.2.2.2.2.2 (dNum ⟨80, by decide⟩) mzaNum (rpNum ⟨80, by decide⟩) (fun a b => wNum a b ⟨80, by decide⟩) (fun a b => uNum a b ⟨80, by decide⟩) (sjNum ⟨80, by decide⟩) (fun a b => hRp_zero_all ⟨80, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_80
    · have hEq : J2 = ⟨82, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 34) ⟨82, by decide⟩ y0Num roundDen (dDen ⟨82, by decide⟩) mzaDen DW DU (rpDen ⟨82, by decide⟩) (sjDen ⟨82, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_82.1 czMult_82.2.1 czMult_82.2.2.1 czMult_82.2.2.2.1 czMult_82.2.2.2.2.1 czMult_82.2.2.2.2.2 (dNum ⟨82, by decide⟩) mzaNum (rpNum ⟨82, by decide⟩) (fun a b => wNum a b ⟨82, by decide⟩) (fun a b => uNum a b ⟨82, by decide⟩) (sjNum ⟨82, by decide⟩) (fun a b => hRp_zero_all ⟨82, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_82
    · have hEq : J2 = ⟨84, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 34) ⟨84, by decide⟩ y0Num roundDen (dDen ⟨84, by decide⟩) mzaDen DW DU (rpDen ⟨84, by decide⟩) (sjDen ⟨84, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_84.1 czMult_84.2.1 czMult_84.2.2.1 czMult_84.2.2.2.1 czMult_84.2.2.2.2.1 czMult_84.2.2.2.2.2 (dNum ⟨84, by decide⟩) mzaNum (rpNum ⟨84, by decide⟩) (fun a b => wNum a b ⟨84, by decide⟩) (fun a b => uNum a b ⟨84, by decide⟩) (sjNum ⟨84, by decide⟩) (fun a b => hRp_zero_all ⟨84, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_84
    · have hEq : J2 = ⟨86, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 34) ⟨86, by decide⟩ y0Num roundDen (dDen ⟨86, by decide⟩) mzaDen DW DU (rpDen ⟨86, by decide⟩) (sjDen ⟨86, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_86.1 czMult_86.2.1 czMult_86.2.2.1 czMult_86.2.2.2.1 czMult_86.2.2.2.2.1 czMult_86.2.2.2.2.2 (dNum ⟨86, by decide⟩) mzaNum (rpNum ⟨86, by decide⟩) (fun a b => wNum a b ⟨86, by decide⟩) (fun a b => uNum a b ⟨86, by decide⟩) (sjNum ⟨86, by decide⟩) (fun a b => hRp_zero_all ⟨86, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_86
    · have hEq : J2 = ⟨88, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 34) ⟨88, by decide⟩ y0Num roundDen (dDen ⟨88, by decide⟩) mzaDen DW DU (rpDen ⟨88, by decide⟩) (sjDen ⟨88, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_88.1 czMult_88.2.1 czMult_88.2.2.1 czMult_88.2.2.2.1 czMult_88.2.2.2.2.1 czMult_88.2.2.2.2.2 (dNum ⟨88, by decide⟩) mzaNum (rpNum ⟨88, by decide⟩) (fun a b => wNum a b ⟨88, by decide⟩) (fun a b => uNum a b ⟨88, by decide⟩) (sjNum ⟨88, by decide⟩) (fun a b => hRp_zero_all ⟨88, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_88
    · have hEq : J2 = ⟨90, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 34) ⟨90, by decide⟩ y0Num roundDen (dDen ⟨90, by decide⟩) mzaDen DW DU (rpDen ⟨90, by decide⟩) (sjDen ⟨90, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_90.1 czMult_90.2.1 czMult_90.2.2.1 czMult_90.2.2.2.1 czMult_90.2.2.2.2.1 czMult_90.2.2.2.2.2 (dNum ⟨90, by decide⟩) mzaNum (rpNum ⟨90, by decide⟩) (fun a b => wNum a b ⟨90, by decide⟩) (fun a b => uNum a b ⟨90, by decide⟩) (sjNum ⟨90, by decide⟩) (fun a b => hRp_zero_all ⟨90, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_90
    · have hEq : J2 = ⟨92, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 34) ⟨92, by decide⟩ y0Num roundDen (dDen ⟨92, by decide⟩) mzaDen DW DU (rpDen ⟨92, by decide⟩) (sjDen ⟨92, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_92.1 czMult_92.2.1 czMult_92.2.2.1 czMult_92.2.2.2.1 czMult_92.2.2.2.2.1 czMult_92.2.2.2.2.2 (dNum ⟨92, by decide⟩) mzaNum (rpNum ⟨92, by decide⟩) (fun a b => wNum a b ⟨92, by decide⟩) (fun a b => uNum a b ⟨92, by decide⟩) (sjNum ⟨92, by decide⟩) (fun a b => hRp_zero_all ⟨92, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_92
    · have hEq : J2 = ⟨94, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 34) ⟨94, by decide⟩ y0Num roundDen (dDen ⟨94, by decide⟩) mzaDen DW DU (rpDen ⟨94, by decide⟩) (sjDen ⟨94, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_94.1 czMult_94.2.1 czMult_94.2.2.1 czMult_94.2.2.2.1 czMult_94.2.2.2.2.1 czMult_94.2.2.2.2.2 (dNum ⟨94, by decide⟩) mzaNum (rpNum ⟨94, by decide⟩) (fun a b => wNum a b ⟨94, by decide⟩) (fun a b => uNum a b ⟨94, by decide⟩) (sjNum ⟨94, by decide⟩) (fun a b => hRp_zero_all ⟨94, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_94
    · have hEq : J2 = ⟨96, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 34) ⟨96, by decide⟩ y0Num roundDen (dDen ⟨96, by decide⟩) mzaDen DW DU (rpDen ⟨96, by decide⟩) (sjDen ⟨96, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_96.1 czMult_96.2.1 czMult_96.2.2.1 czMult_96.2.2.2.1 czMult_96.2.2.2.2.1 czMult_96.2.2.2.2.2 (dNum ⟨96, by decide⟩) mzaNum (rpNum ⟨96, by decide⟩) (fun a b => wNum a b ⟨96, by decide⟩) (fun a b => uNum a b ⟨96, by decide⟩) (sjNum ⟨96, by decide⟩) (fun a b => hRp_zero_all ⟨96, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_96
    · have hEq : J2 = ⟨98, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 34) ⟨98, by decide⟩ y0Num roundDen (dDen ⟨98, by decide⟩) mzaDen DW DU (rpDen ⟨98, by decide⟩) (sjDen ⟨98, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_98.1 czMult_98.2.1 czMult_98.2.2.1 czMult_98.2.2.2.1 czMult_98.2.2.2.2.1 czMult_98.2.2.2.2.2 (dNum ⟨98, by decide⟩) mzaNum (rpNum ⟨98, by decide⟩) (fun a b => wNum a b ⟨98, by decide⟩) (fun a b => uNum a b ⟨98, by decide⟩) (sjNum ⟨98, by decide⟩) (fun a b => hRp_zero_all ⟨98, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_98
    · have hEq : J2 = ⟨100, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 34) ⟨100, by decide⟩ y0Num roundDen (dDen ⟨100, by decide⟩) mzaDen DW DU (rpDen ⟨100, by decide⟩) (sjDen ⟨100, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_100.1 czMult_100.2.1 czMult_100.2.2.1 czMult_100.2.2.2.1 czMult_100.2.2.2.2.1 czMult_100.2.2.2.2.2 (dNum ⟨100, by decide⟩) mzaNum (rpNum ⟨100, by decide⟩) (fun a b => wNum a b ⟨100, by decide⟩) (fun a b => uNum a b ⟨100, by decide⟩) (sjNum ⟨100, by decide⟩) (fun a b => hRp_zero_all ⟨100, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_100
    · have hEq : J2 = ⟨102, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 34) ⟨102, by decide⟩ y0Num roundDen (dDen ⟨102, by decide⟩) mzaDen DW DU (rpDen ⟨102, by decide⟩) (sjDen ⟨102, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_102.1 czMult_102.2.1 czMult_102.2.2.1 czMult_102.2.2.2.1 czMult_102.2.2.2.2.1 czMult_102.2.2.2.2.2 (dNum ⟨102, by decide⟩) mzaNum (rpNum ⟨102, by decide⟩) (fun a b => wNum a b ⟨102, by decide⟩) (fun a b => uNum a b ⟨102, by decide⟩) (sjNum ⟨102, by decide⟩) (fun a b => hRp_zero_all ⟨102, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_102
  exact no_pi_code_of_three_copy_cert (n := 34) (t := 3)
    ((y0Num : ℚ) / (roundDen : ℚ)) (div_neg_of_neg_of_pos (by exact_mod_cast hy0neg) (by exact_mod_cast hRD))
    (fun J a => (dNum J a : ℚ) / (dDen J : ℚ))
    (fun J a ha => by rcases s23Rp_of_checkB (n := 34) J (dDen J) (dNum J) (s23Den J) (s23Num J) (rpDen J) (rpNum J) (hS23Rp_all J ha.2.1) with ⟨_, h, _⟩; exact h a ha)
    (fun J a b => (s23Num J a b : ℚ) / (s23Den J : ℚ))
    (fun J a b => (rpNum J a b : ℚ) / (rpDen J : ℚ))
    (fun J a hpar => by rcases s23Rp_of_checkB (n := 34) J (dDen J) (dNum J) (s23Den J) (s23Num J) (rpDen J) (rpNum J) (hS23Rp_all J hpar) with ⟨_, _, h, _⟩; exact h a)
    (fun J a b hpar => by rcases s23Rp_of_checkB (n := 34) J (dDen J) (dNum J) (s23Den J) (s23Num J) (rpDen J) (rpNum J) (hS23Rp_all J hpar) with ⟨_, _, _, h, _⟩; exact h a b)
    (fun J a b hpar => by rcases s23Rp_of_checkB (n := 34) J (dDen J) (dNum J) (s23Den J) (s23Num J) (rpDen J) (rpNum J) (hS23Rp_all J hpar) with ⟨_, _, _, _, h, _⟩; exact h a b)
    (fun J a b hpar => by rcases s23Rp_of_checkB (n := 34) J (dDen J) (dNum J) (s23Den J) (s23Num J) (rpDen J) (rpNum J) (hS23Rp_all J hpar) with ⟨_, _, _, _, _, h, _⟩; exact h a b)
    (fun J a b hpar => by rcases s23Rp_of_checkB (n := 34) J (dDen J) (dNum J) (s23Den J) (s23Num J) (rpDen J) (rpNum J) (hS23Rp_all J hpar) with ⟨_, _, _, _, _, _, h, _⟩; exact h a b)
    hRp_supp_all
    (fun J a b hpar => by rcases s23Rp_of_checkB (n := 34) J (dDen J) (dNum J) (s23Den J) (s23Num J) (rpDen J) (rpNum J) (hS23Rp_all J hpar) with ⟨_, _, _, _, _, _, _, _, h, _⟩; exact h a b)
    (fun J a b hpar => by rcases s23Rp_of_checkB (n := 34) J (dDen J) (dNum J) (s23Den J) (s23Num J) (rpDen J) (rpNum J) (hS23Rp_all J hpar) with ⟨_, _, _, _, _, _, _, _, _, h, _⟩; exact h a b)
    (fun J hpar => by rcases s23Rp_of_checkB (n := 34) J (dDen J) (dNum J) (s23Den J) (s23Num J) (rpDen J) (rpNum J) (hS23Rp_all J hpar) with ⟨_, _, _, _, _, _, _, _, _, _, h⟩; exact h)
    (L3_up_fac fL3Z) (L3_dn_fac gL3Z) hL3_up hL3_dn
    (fun a b J => (wNum a b J : ℚ) / (DW : ℚ)) lsEq13 hlsEq13_le
    (fun a b J hnv => by rw [hW_suppZ a b J hnv]; simp)
    hW_poly_all
    (fun l a => (FInt l a : ℚ) / (DF : ℚ)) (fun l a => (MIntOfF FInt l a : ℚ) / (DF : ℚ))
    hFsum hFeig hMdef hMsq hMF
    (fun i => (lamNum i : ℚ) / (roundDen : ℚ))
    (fun i => div_nonneg (by exact_mod_cast decide_eq_true_eq.mp (allFin_true hlam_nnZ i)) (by exact_mod_cast hRD.le))
    (fun J a b => (qNum J a b : ℚ) / (roundDen : ℚ))
    (fun a b J => (uNum a b J : ℚ) / (DU : ℚ))
    lsEven lsOdd hlsEven_par hlsOdd_par
    (fun J a b => by rw [hQ_symm_all J a b])
    (fun J a b hnv => by rw [hQ_suppZ J a b hnv]; simp)
    hQ_psd_all
    (fun a b J hnv => by rw [hU_suppZ a b J hnv]; simp)
    hU_even_all hU_odd_all
    (fun J r c => (sjNum J r c : ℚ) / (sjDen J : ℚ))
    hSJ_psd_all hStat_all

end PIQEC.Lower.N34

namespace PIQEC.Lower
abbrev no_pi_code_34 : ¬ piCodeExists 34 3 := N34.no_pi_code_34
end PIQEC.Lower
