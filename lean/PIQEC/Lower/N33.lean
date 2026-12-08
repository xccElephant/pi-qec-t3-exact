import PIQEC.Lower.N33Blocks.Scalar
import PIQEC.Lower.N33Blocks.S23Rp0
import PIQEC.Lower.N33Blocks.S23Rp1
import PIQEC.Lower.N33Blocks.S23Rp2
import PIQEC.Lower.N33Blocks.S23Rp3
import PIQEC.Lower.N33Blocks.S23Rp4
import PIQEC.Lower.N33Blocks.PolyEq13_0
import PIQEC.Lower.N33Blocks.PolyEq13_1
import PIQEC.Lower.N33Blocks.PolyEq13_2
import PIQEC.Lower.N33Blocks.PolyEq13_3
import PIQEC.Lower.N33Blocks.PolyPPT_0
import PIQEC.Lower.N33Blocks.PolyPPT_1
import PIQEC.Lower.N33Blocks.PolyPPT_2
import PIQEC.Lower.N33Blocks.PolyPPT_3
import PIQEC.Lower.N33Blocks.PolyPPT_4
import PIQEC.Lower.N33Blocks.PolyPPT_5
import PIQEC.Lower.N33Blocks.PolyPPT_6
import PIQEC.Lower.N33Blocks.PolyPPT_7
import PIQEC.Lower.N33Blocks.PolyPPT_8
import PIQEC.Lower.N33Blocks.PolyPPT_9
import PIQEC.Lower.N33Blocks.PolyPPT_10
import PIQEC.Lower.N33Blocks.PolyPPT_11
import PIQEC.Lower.N33Blocks.Stat0
import PIQEC.Lower.N33Blocks.Stat1
import PIQEC.Lower.N33Blocks.Stat2
import PIQEC.Lower.N33Blocks.Stat3
import PIQEC.Lower.N33Blocks.Stat4
import PIQEC.Lower.N33Blocks.Stat5
import PIQEC.Lower.N33Blocks.Stat6
import PIQEC.Lower.N33Blocks.Stat7
import PIQEC.Lower.N33Blocks.Stat8
import PIQEC.Lower.N33Blocks.Stat9
import PIQEC.Lower.N33Blocks.PsdQ0
import PIQEC.Lower.N33Blocks.PsdQ1
import PIQEC.Lower.N33Blocks.PsdQ2
import PIQEC.Lower.N33Blocks.PsdQ3
import PIQEC.Lower.N33Blocks.PsdQ4
import PIQEC.Lower.N33Blocks.PsdS0
import PIQEC.Lower.N33Blocks.PsdS1
import PIQEC.Lower.N33Blocks.PsdS2
import PIQEC.Lower.N33Blocks.PsdS3
import PIQEC.Lower.N33Blocks.PsdS4

/-! Exact 3-copy `SU(2)` + PPT dual infeasibility certificate for `n = 33, t = 3`. -/

namespace PIQEC.Lower.N33
open PIQEC.Lower PIQEC.Lower.ThreeCopy

private lemma mem_valid_J2 : ∀ J2 : Fin 100, J2.1 % 2 = 1 → J2.1 ∈ [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61, 63, 65, 67, 69, 71, 73, 75, 77, 79, 81, 83, 85, 87, 89, 91, 93, 95, 97, 99] := by decide

private lemma hS23Rp_all (J2 : Fin 100) (hpar : J2.1 % 2 = 1) :
    checkS23RpBlockB 33 J2 (dDen J2) (dNum J2) (s23Den J2) (s23Num J2) (rpDen J2) (rpNum J2) = true := by
  have hmem := mem_valid_J2 J2 hpar
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ
  · have hEq : J2 = ⟨1, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_1
  · have hEq : J2 = ⟨3, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_3
  · have hEq : J2 = ⟨5, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_5
  · have hEq : J2 = ⟨7, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_7
  · have hEq : J2 = ⟨9, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_9
  · have hEq : J2 = ⟨11, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_11
  · have hEq : J2 = ⟨13, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_13
  · have hEq : J2 = ⟨15, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_15
  · have hEq : J2 = ⟨17, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_17
  · have hEq : J2 = ⟨19, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_19
  · have hEq : J2 = ⟨21, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_21
  · have hEq : J2 = ⟨23, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_23
  · have hEq : J2 = ⟨25, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_25
  · have hEq : J2 = ⟨27, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_27
  · have hEq : J2 = ⟨29, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_29
  · have hEq : J2 = ⟨31, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_31
  · have hEq : J2 = ⟨33, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_33
  · have hEq : J2 = ⟨35, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_35
  · have hEq : J2 = ⟨37, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_37
  · have hEq : J2 = ⟨39, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_39
  · have hEq : J2 = ⟨41, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_41
  · have hEq : J2 = ⟨43, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_43
  · have hEq : J2 = ⟨45, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_45
  · have hEq : J2 = ⟨47, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_47
  · have hEq : J2 = ⟨49, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_49
  · have hEq : J2 = ⟨51, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_51
  · have hEq : J2 = ⟨53, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_53
  · have hEq : J2 = ⟨55, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_55
  · have hEq : J2 = ⟨57, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_57
  · have hEq : J2 = ⟨59, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_59
  · have hEq : J2 = ⟨61, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_61
  · have hEq : J2 = ⟨63, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_63
  · have hEq : J2 = ⟨65, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_65
  · have hEq : J2 = ⟨67, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_67
  · have hEq : J2 = ⟨69, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_69
  · have hEq : J2 = ⟨71, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_71
  · have hEq : J2 = ⟨73, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_73
  · have hEq : J2 = ⟨75, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_75
  · have hEq : J2 = ⟨77, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_77
  · have hEq : J2 = ⟨79, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_79
  · have hEq : J2 = ⟨81, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_81
  · have hEq : J2 = ⟨83, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_83
  · have hEq : J2 = ⟨85, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_85
  · have hEq : J2 = ⟨87, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_87
  · have hEq : J2 = ⟨89, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_89
  · have hEq : J2 = ⟨91, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_91
  · have hEq : J2 = ⟨93, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_93
  · have hEq : J2 = ⟨95, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_95
  · have hEq : J2 = ⟨97, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_97
  · have hEq : J2 = ⟨99, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS23Rp_99

private lemma hQ_symm_par_all (J2 : Fin 100) (hpar : J2.1 % 2 = 1) :
    allFin (fun a : Fin 34 => allFin (fun b : Fin 34 =>
      (qNum J2 a b == qNum J2 b a) && (if a.1 % 2 != b.1 % 2 then qNum J2 a b == 0 else true))) = true := by
  have hmem := mem_valid_J2 J2 hpar
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ
  · have hEq : J2 = ⟨1, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_1
  · have hEq : J2 = ⟨3, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_3
  · have hEq : J2 = ⟨5, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_5
  · have hEq : J2 = ⟨7, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_7
  · have hEq : J2 = ⟨9, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_9
  · have hEq : J2 = ⟨11, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_11
  · have hEq : J2 = ⟨13, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_13
  · have hEq : J2 = ⟨15, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_15
  · have hEq : J2 = ⟨17, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_17
  · have hEq : J2 = ⟨19, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_19
  · have hEq : J2 = ⟨21, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_21
  · have hEq : J2 = ⟨23, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_23
  · have hEq : J2 = ⟨25, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_25
  · have hEq : J2 = ⟨27, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_27
  · have hEq : J2 = ⟨29, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_29
  · have hEq : J2 = ⟨31, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_31
  · have hEq : J2 = ⟨33, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_33
  · have hEq : J2 = ⟨35, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_35
  · have hEq : J2 = ⟨37, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_37
  · have hEq : J2 = ⟨39, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_39
  · have hEq : J2 = ⟨41, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_41
  · have hEq : J2 = ⟨43, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_43
  · have hEq : J2 = ⟨45, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_45
  · have hEq : J2 = ⟨47, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_47
  · have hEq : J2 = ⟨49, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_49
  · have hEq : J2 = ⟨51, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_51
  · have hEq : J2 = ⟨53, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_53
  · have hEq : J2 = ⟨55, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_55
  · have hEq : J2 = ⟨57, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_57
  · have hEq : J2 = ⟨59, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_59
  · have hEq : J2 = ⟨61, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_61
  · have hEq : J2 = ⟨63, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_63
  · have hEq : J2 = ⟨65, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_65
  · have hEq : J2 = ⟨67, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_67
  · have hEq : J2 = ⟨69, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_69
  · have hEq : J2 = ⟨71, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_71
  · have hEq : J2 = ⟨73, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_73
  · have hEq : J2 = ⟨75, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_75
  · have hEq : J2 = ⟨77, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_77
  · have hEq : J2 = ⟨79, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_79
  · have hEq : J2 = ⟨81, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_81
  · have hEq : J2 = ⟨83, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_83
  · have hEq : J2 = ⟨85, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_85
  · have hEq : J2 = ⟨87, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_87
  · have hEq : J2 = ⟨89, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_89
  · have hEq : J2 = ⟨91, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_91
  · have hEq : J2 = ⟨93, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_93
  · have hEq : J2 = ⟨95, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_95
  · have hEq : J2 = ⟨97, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_97
  · have hEq : J2 = ⟨99, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hQ_symm_par_99

private lemma hQ_symm_all (J2 : Fin 100) (a b : Fin 34) : qNum J2 a b = qNum J2 b a := by
  by_cases hpar : J2.1 % 2 = 1
  · have h1 := allFin_true (allFin_true (hQ_symm_par_all J2 hpar) a) b
    simp only [Bool.and_eq_true, beq_iff_eq] at h1; exact h1.1
  · unfold qNum; simp [hpar]

private lemma hQ_par_all (J2 : Fin 100) (a b : Fin 34) (hne : a.1 % 2 ≠ b.1 % 2) : qNum J2 a b = 0 := by
  by_cases hpar : J2.1 % 2 = 1
  · have h1 := allFin_true (allFin_true (hQ_symm_par_all J2 hpar) a) b
    simp only [Bool.and_eq_true] at h1
    have hb : (a.1 % 2 != b.1 % 2) = true := by simp [hne]
    have h2 := h1.2; simp only [hb, ↓reduceIte, beq_iff_eq] at h2; exact h2
  · unfold qNum; simp [hpar]

private lemma mem_finN : ∀ x : Fin 34, x.1 ∈ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33] := by decide

private def lsEq13 (a b : Fin 34) : List (Fin 34) :=
  if 0 ≤ (wIdxArr.getD a.1 []).getD b.1 (-1) then
    (List.finRange 34).filter (fun l => decide (a.1 ≤ b.1 + l.1 ∧ b.1 ≤ a.1 + l.1 ∧ l.1 ≤ a.1 + b.1 ∧ l.1 ≤ 6))
  else []

private lemma hlsEq13_le (a b l : Fin 34) (hl : l ∈ lsEq13 a b) : l.1 ≤ 6 := by
  unfold lsEq13 at hl; split_ifs at hl
  · simp only [List.mem_filter, decide_eq_true_eq] at hl; exact hl.2.2.2.2
  · simp at hl

private lemma hW_chk_a0 (b : Fin 34) (hact : 0 ≤ (wIdxArr.getD 0 []).getD b.1 (-1)) : checkPolyL3LinB 33 b ⟨0, by decide⟩ fL3Z gL3Z (lsEq13 ⟨0, by decide⟩ b) (wNum ⟨0, by decide⟩ b) = true := by
  have hmemB : ∀ y : Fin 34, 0 ≤ (wIdxArr.getD 0 []).getD y.1 (-1) → y.1 ∈ [1, 5] := by decide
  have hmem := hmemB b hact; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb
  · have hbe : b = ⟨1, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨0, by decide⟩ ⟨1, by decide⟩ = [⟨1, by decide⟩] from by decide]; exact hEq13_0_1
  · have hbe : b = ⟨5, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨0, by decide⟩ ⟨5, by decide⟩ = [⟨5, by decide⟩] from by decide]; exact hEq13_0_5
private lemma hW_chk_a1 (b : Fin 34) (hact : 0 ≤ (wIdxArr.getD 1 []).getD b.1 (-1)) : checkPolyL3LinB 33 b ⟨1, by decide⟩ fL3Z gL3Z (lsEq13 ⟨1, by decide⟩ b) (wNum ⟨1, by decide⟩ b) = true := by
  have hmemB : ∀ y : Fin 34, 0 ≤ (wIdxArr.getD 1 []).getD y.1 (-1) → y.1 ∈ [1, 2, 3, 4, 5, 6, 7] := by decide
  have hmem := hmemB b hact; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨1, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨1, by decide⟩ ⟨1, by decide⟩ = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] from by decide]; exact hEq13_1_1
  · have hbe : b = ⟨2, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨1, by decide⟩ ⟨2, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩] from by decide]; exact hEq13_1_2
  · have hbe : b = ⟨3, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨1, by decide⟩ ⟨3, by decide⟩ = [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩] from by decide]; exact hEq13_1_3
  · have hbe : b = ⟨4, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨1, by decide⟩ ⟨4, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩] from by decide]; exact hEq13_1_4
  · have hbe : b = ⟨5, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨1, by decide⟩ ⟨5, by decide⟩ = [⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_1_5
  · have hbe : b = ⟨6, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨1, by decide⟩ ⟨6, by decide⟩ = [⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_1_6
  · have hbe : b = ⟨7, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨1, by decide⟩ ⟨7, by decide⟩ = [⟨6, by decide⟩] from by decide]; exact hEq13_1_7
private lemma hW_chk_a2 (b : Fin 34) (hact : 0 ≤ (wIdxArr.getD 2 []).getD b.1 (-1)) : checkPolyL3LinB 33 b ⟨2, by decide⟩ fL3Z gL3Z (lsEq13 ⟨2, by decide⟩ b) (wNum ⟨2, by decide⟩ b) = true := by
  have hmemB : ∀ y : Fin 34, 0 ≤ (wIdxArr.getD 2 []).getD y.1 (-1) → y.1 ∈ [1, 3, 5, 7] := by decide
  have hmem := hmemB b hact; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb
  · have hbe : b = ⟨1, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨2, by decide⟩ ⟨1, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩] from by decide]; exact hEq13_2_1
  · have hbe : b = ⟨3, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨2, by decide⟩ ⟨3, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩] from by decide]; exact hEq13_2_3
  · have hbe : b = ⟨5, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨2, by decide⟩ ⟨5, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_2_5
  · have hbe : b = ⟨7, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨2, by decide⟩ ⟨7, by decide⟩ = [⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_2_7
private lemma hW_chk_a3 (b : Fin 34) (hact : 0 ≤ (wIdxArr.getD 3 []).getD b.1 (-1)) : checkPolyL3LinB 33 b ⟨3, by decide⟩ fL3Z gL3Z (lsEq13 ⟨3, by decide⟩ b) (wNum ⟨3, by decide⟩ b) = true := by
  have hmemB : ∀ y : Fin 34, 0 ≤ (wIdxArr.getD 3 []).getD y.1 (-1) → y.1 ∈ [0, 1, 2, 3, 4, 5, 6, 7] := by decide
  have hmem := hmemB b hact; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨0, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨3, by decide⟩ ⟨0, by decide⟩ = [⟨3, by decide⟩] from by decide]; exact hEq13_3_0
  · have hbe : b = ⟨1, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨3, by decide⟩ ⟨1, by decide⟩ = [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩] from by decide]; exact hEq13_3_1
  · have hbe : b = ⟨2, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨3, by decide⟩ ⟨2, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩] from by decide]; exact hEq13_3_2
  · have hbe : b = ⟨3, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨3, by decide⟩ ⟨3, by decide⟩ = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_3_3
  · have hbe : b = ⟨4, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨3, by decide⟩ ⟨4, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_3_4
  · have hbe : b = ⟨5, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨3, by decide⟩ ⟨5, by decide⟩ = [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_3_5
  · have hbe : b = ⟨6, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨3, by decide⟩ ⟨6, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_3_6
  · have hbe : b = ⟨7, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨3, by decide⟩ ⟨7, by decide⟩ = [⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_3_7
private lemma hW_chk_a4 (b : Fin 34) (hact : 0 ≤ (wIdxArr.getD 4 []).getD b.1 (-1)) : checkPolyL3LinB 33 b ⟨4, by decide⟩ fL3Z gL3Z (lsEq13 ⟨4, by decide⟩ b) (wNum ⟨4, by decide⟩ b) = true := by
  have hmemB : ∀ y : Fin 34, 0 ≤ (wIdxArr.getD 4 []).getD y.1 (-1) → y.1 ∈ [3, 5, 7, 9] := by decide
  have hmem := hmemB b hact; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb
  · have hbe : b = ⟨3, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨4, by decide⟩ ⟨3, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_4_3
  · have hbe : b = ⟨5, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨4, by decide⟩ ⟨5, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_4_5
  · have hbe : b = ⟨7, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨4, by decide⟩ ⟨7, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_4_7
  · have hbe : b = ⟨9, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨4, by decide⟩ ⟨9, by decide⟩ = [⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_4_9
private lemma hW_chk_a5 (b : Fin 34) (hact : 0 ≤ (wIdxArr.getD 5 []).getD b.1 (-1)) : checkPolyL3LinB 33 b ⟨5, by decide⟩ fL3Z gL3Z (lsEq13 ⟨5, by decide⟩ b) (wNum ⟨5, by decide⟩ b) = true := by
  have hmemB : ∀ y : Fin 34, 0 ≤ (wIdxArr.getD 5 []).getD y.1 (-1) → y.1 ∈ [2, 3, 4, 5, 6, 7, 8, 9, 10] := by decide
  have hmem := hmemB b hact; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨2, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨5, by decide⟩ ⟨2, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_5_2
  · have hbe : b = ⟨3, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨5, by decide⟩ ⟨3, by decide⟩ = [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_5_3
  · have hbe : b = ⟨4, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨5, by decide⟩ ⟨4, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_5_4
  · have hbe : b = ⟨5, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨5, by decide⟩ ⟨5, by decide⟩ = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_5_5
  · have hbe : b = ⟨6, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨5, by decide⟩ ⟨6, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_5_6
  · have hbe : b = ⟨7, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨5, by decide⟩ ⟨7, by decide⟩ = [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_5_7
  · have hbe : b = ⟨8, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨5, by decide⟩ ⟨8, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_5_8
  · have hbe : b = ⟨9, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨5, by decide⟩ ⟨9, by decide⟩ = [⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_5_9
  · have hbe : b = ⟨10, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨5, by decide⟩ ⟨10, by decide⟩ = [⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_5_10
private lemma hW_chk_a6 (b : Fin 34) (hact : 0 ≤ (wIdxArr.getD 6 []).getD b.1 (-1)) : checkPolyL3LinB 33 b ⟨6, by decide⟩ fL3Z gL3Z (lsEq13 ⟨6, by decide⟩ b) (wNum ⟨6, by decide⟩ b) = true := by
  have hmemB : ∀ y : Fin 34, 0 ≤ (wIdxArr.getD 6 []).getD y.1 (-1) → y.1 ∈ [1, 3, 5, 7, 9, 11] := by decide
  have hmem := hmemB b hact; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨1, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨6, by decide⟩ ⟨1, by decide⟩ = [⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_6_1
  · have hbe : b = ⟨3, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨6, by decide⟩ ⟨3, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_6_3
  · have hbe : b = ⟨5, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨6, by decide⟩ ⟨5, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_6_5
  · have hbe : b = ⟨7, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨6, by decide⟩ ⟨7, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_6_7
  · have hbe : b = ⟨9, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨6, by decide⟩ ⟨9, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_6_9
  · have hbe : b = ⟨11, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨6, by decide⟩ ⟨11, by decide⟩ = [⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_6_11
private lemma hW_chk_a7 (b : Fin 34) (hact : 0 ≤ (wIdxArr.getD 7 []).getD b.1 (-1)) : checkPolyL3LinB 33 b ⟨7, by decide⟩ fL3Z gL3Z (lsEq13 ⟨7, by decide⟩ b) (wNum ⟨7, by decide⟩ b) = true := by
  have hmemB : ∀ y : Fin 34, 0 ≤ (wIdxArr.getD 7 []).getD y.1 (-1) → y.1 ∈ [4, 5, 6, 7, 8, 9, 10, 11, 13] := by decide
  have hmem := hmemB b hact; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨4, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨7, by decide⟩ ⟨4, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_7_4
  · have hbe : b = ⟨5, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨7, by decide⟩ ⟨5, by decide⟩ = [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_7_5
  · have hbe : b = ⟨6, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨7, by decide⟩ ⟨6, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_7_6
  · have hbe : b = ⟨7, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨7, by decide⟩ ⟨7, by decide⟩ = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_7_7
  · have hbe : b = ⟨8, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨7, by decide⟩ ⟨8, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_7_8
  · have hbe : b = ⟨9, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨7, by decide⟩ ⟨9, by decide⟩ = [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_7_9
  · have hbe : b = ⟨10, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨7, by decide⟩ ⟨10, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_7_10
  · have hbe : b = ⟨11, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨7, by decide⟩ ⟨11, by decide⟩ = [⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_7_11
  · have hbe : b = ⟨13, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨7, by decide⟩ ⟨13, by decide⟩ = [⟨6, by decide⟩] from by decide]; exact hEq13_7_13
private lemma hW_chk_a8 (b : Fin 34) (hact : 0 ≤ (wIdxArr.getD 8 []).getD b.1 (-1)) : checkPolyL3LinB 33 b ⟨8, by decide⟩ fL3Z gL3Z (lsEq13 ⟨8, by decide⟩ b) (wNum ⟨8, by decide⟩ b) = true := by
  have hmemB : ∀ y : Fin 34, 0 ≤ (wIdxArr.getD 8 []).getD y.1 (-1) → y.1 ∈ [3, 5, 7, 9, 11] := by decide
  have hmem := hmemB b hact; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb
  · have hbe : b = ⟨3, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨8, by decide⟩ ⟨3, by decide⟩ = [⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_8_3
  · have hbe : b = ⟨5, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨8, by decide⟩ ⟨5, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_8_5
  · have hbe : b = ⟨7, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨8, by decide⟩ ⟨7, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_8_7
  · have hbe : b = ⟨9, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨8, by decide⟩ ⟨9, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_8_9
  · have hbe : b = ⟨11, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨8, by decide⟩ ⟨11, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_8_11
private lemma hW_chk_a9 (b : Fin 34) (hact : 0 ≤ (wIdxArr.getD 9 []).getD b.1 (-1)) : checkPolyL3LinB 33 b ⟨9, by decide⟩ fL3Z gL3Z (lsEq13 ⟨9, by decide⟩ b) (wNum ⟨9, by decide⟩ b) = true := by
  have hmemB : ∀ y : Fin 34, 0 ≤ (wIdxArr.getD 9 []).getD y.1 (-1) → y.1 ∈ [3, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15] := by decide
  have hmem := hmemB b hact; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨3, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨9, by decide⟩ ⟨3, by decide⟩ = [⟨6, by decide⟩] from by decide]; exact hEq13_9_3
  · have hbe : b = ⟨5, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨9, by decide⟩ ⟨5, by decide⟩ = [⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_9_5
  · have hbe : b = ⟨6, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨9, by decide⟩ ⟨6, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_9_6
  · have hbe : b = ⟨7, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨9, by decide⟩ ⟨7, by decide⟩ = [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_9_7
  · have hbe : b = ⟨8, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨9, by decide⟩ ⟨8, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_9_8
  · have hbe : b = ⟨9, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨9, by decide⟩ ⟨9, by decide⟩ = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_9_9
  · have hbe : b = ⟨10, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨9, by decide⟩ ⟨10, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_9_10
  · have hbe : b = ⟨11, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨9, by decide⟩ ⟨11, by decide⟩ = [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_9_11
  · have hbe : b = ⟨12, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨9, by decide⟩ ⟨12, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_9_12
  · have hbe : b = ⟨14, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨9, by decide⟩ ⟨14, by decide⟩ = [⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_9_14
  · have hbe : b = ⟨15, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨9, by decide⟩ ⟨15, by decide⟩ = [⟨6, by decide⟩] from by decide]; exact hEq13_9_15
private lemma hW_chk_a10 (b : Fin 34) (hact : 0 ≤ (wIdxArr.getD 10 []).getD b.1 (-1)) : checkPolyL3LinB 33 b ⟨10, by decide⟩ fL3Z gL3Z (lsEq13 ⟨10, by decide⟩ b) (wNum ⟨10, by decide⟩ b) = true := by
  have hmemB : ∀ y : Fin 34, 0 ≤ (wIdxArr.getD 10 []).getD y.1 (-1) → y.1 ∈ [5, 9, 11, 13] := by decide
  have hmem := hmemB b hact; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb
  · have hbe : b = ⟨5, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨10, by decide⟩ ⟨5, by decide⟩ = [⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_10_5
  · have hbe : b = ⟨9, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨10, by decide⟩ ⟨9, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_10_9
  · have hbe : b = ⟨11, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨10, by decide⟩ ⟨11, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_10_11
  · have hbe : b = ⟨13, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨10, by decide⟩ ⟨13, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_10_13
private lemma hW_chk_a11 (b : Fin 34) (hact : 0 ≤ (wIdxArr.getD 11 []).getD b.1 (-1)) : checkPolyL3LinB 33 b ⟨11, by decide⟩ fL3Z gL3Z (lsEq13 ⟨11, by decide⟩ b) (wNum ⟨11, by decide⟩ b) = true := by
  have hmemB : ∀ y : Fin 34, 0 ≤ (wIdxArr.getD 11 []).getD y.1 (-1) → y.1 ∈ [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 17] := by decide
  have hmem := hmemB b hact; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨5, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨11, by decide⟩ ⟨5, by decide⟩ = [⟨6, by decide⟩] from by decide]; exact hEq13_11_5
  · have hbe : b = ⟨6, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨11, by decide⟩ ⟨6, by decide⟩ = [⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_11_6
  · have hbe : b = ⟨7, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨11, by decide⟩ ⟨7, by decide⟩ = [⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_11_7
  · have hbe : b = ⟨8, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨11, by decide⟩ ⟨8, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_11_8
  · have hbe : b = ⟨9, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨11, by decide⟩ ⟨9, by decide⟩ = [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_11_9
  · have hbe : b = ⟨10, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨11, by decide⟩ ⟨10, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_11_10
  · have hbe : b = ⟨11, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨11, by decide⟩ ⟨11, by decide⟩ = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_11_11
  · have hbe : b = ⟨12, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨11, by decide⟩ ⟨12, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_11_12
  · have hbe : b = ⟨13, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨11, by decide⟩ ⟨13, by decide⟩ = [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_11_13
  · have hbe : b = ⟨14, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨11, by decide⟩ ⟨14, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_11_14
  · have hbe : b = ⟨15, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨11, by decide⟩ ⟨15, by decide⟩ = [⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_11_15
  · have hbe : b = ⟨17, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨11, by decide⟩ ⟨17, by decide⟩ = [⟨6, by decide⟩] from by decide]; exact hEq13_11_17
private lemma hW_chk_a12 (b : Fin 34) (hact : 0 ≤ (wIdxArr.getD 12 []).getD b.1 (-1)) : checkPolyL3LinB 33 b ⟨12, by decide⟩ fL3Z gL3Z (lsEq13 ⟨12, by decide⟩ b) (wNum ⟨12, by decide⟩ b) = true := by
  have hmemB : ∀ y : Fin 34, 0 ≤ (wIdxArr.getD 12 []).getD y.1 (-1) → y.1 ∈ [7, 11, 13, 15, 17] := by decide
  have hmem := hmemB b hact; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb
  · have hbe : b = ⟨7, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨12, by decide⟩ ⟨7, by decide⟩ = [⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_12_7
  · have hbe : b = ⟨11, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨12, by decide⟩ ⟨11, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_12_11
  · have hbe : b = ⟨13, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨12, by decide⟩ ⟨13, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_12_13
  · have hbe : b = ⟨15, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨12, by decide⟩ ⟨15, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_12_15
  · have hbe : b = ⟨17, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨12, by decide⟩ ⟨17, by decide⟩ = [⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_12_17
private lemma hW_chk_a13 (b : Fin 34) (hact : 0 ≤ (wIdxArr.getD 13 []).getD b.1 (-1)) : checkPolyL3LinB 33 b ⟨13, by decide⟩ fL3Z gL3Z (lsEq13 ⟨13, by decide⟩ b) (wNum ⟨13, by decide⟩ b) = true := by
  have hmemB : ∀ y : Fin 34, 0 ≤ (wIdxArr.getD 13 []).getD y.1 (-1) → y.1 ∈ [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 19] := by decide
  have hmem := hmemB b hact; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨8, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨13, by decide⟩ ⟨8, by decide⟩ = [⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_13_8
  · have hbe : b = ⟨9, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨13, by decide⟩ ⟨9, by decide⟩ = [⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_13_9
  · have hbe : b = ⟨10, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨13, by decide⟩ ⟨10, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_13_10
  · have hbe : b = ⟨11, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨13, by decide⟩ ⟨11, by decide⟩ = [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_13_11
  · have hbe : b = ⟨12, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨13, by decide⟩ ⟨12, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_13_12
  · have hbe : b = ⟨13, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨13, by decide⟩ ⟨13, by decide⟩ = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_13_13
  · have hbe : b = ⟨14, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨13, by decide⟩ ⟨14, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_13_14
  · have hbe : b = ⟨15, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨13, by decide⟩ ⟨15, by decide⟩ = [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_13_15
  · have hbe : b = ⟨16, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨13, by decide⟩ ⟨16, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_13_16
  · have hbe : b = ⟨17, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨13, by decide⟩ ⟨17, by decide⟩ = [⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_13_17
  · have hbe : b = ⟨19, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨13, by decide⟩ ⟨19, by decide⟩ = [⟨6, by decide⟩] from by decide]; exact hEq13_13_19
private lemma hW_chk_a14 (b : Fin 34) (hact : 0 ≤ (wIdxArr.getD 14 []).getD b.1 (-1)) : checkPolyL3LinB 33 b ⟨14, by decide⟩ fL3Z gL3Z (lsEq13 ⟨14, by decide⟩ b) (wNum ⟨14, by decide⟩ b) = true := by
  have hmemB : ∀ y : Fin 34, 0 ≤ (wIdxArr.getD 14 []).getD y.1 (-1) → y.1 ∈ [9, 13, 15, 17] := by decide
  have hmem := hmemB b hact; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb
  · have hbe : b = ⟨9, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨14, by decide⟩ ⟨9, by decide⟩ = [⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_14_9
  · have hbe : b = ⟨13, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨14, by decide⟩ ⟨13, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_14_13
  · have hbe : b = ⟨15, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨14, by decide⟩ ⟨15, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_14_15
  · have hbe : b = ⟨17, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨14, by decide⟩ ⟨17, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_14_17
private lemma hW_chk_a15 (b : Fin 34) (hact : 0 ≤ (wIdxArr.getD 15 []).getD b.1 (-1)) : checkPolyL3LinB 33 b ⟨15, by decide⟩ fL3Z gL3Z (lsEq13 ⟨15, by decide⟩ b) (wNum ⟨15, by decide⟩ b) = true := by
  have hmemB : ∀ y : Fin 34, 0 ≤ (wIdxArr.getD 15 []).getD y.1 (-1) → y.1 ∈ [10, 11, 13, 14, 15, 16, 17, 20] := by decide
  have hmem := hmemB b hact; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨10, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨15, by decide⟩ ⟨10, by decide⟩ = [⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_15_10
  · have hbe : b = ⟨11, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨15, by decide⟩ ⟨11, by decide⟩ = [⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_15_11
  · have hbe : b = ⟨13, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨15, by decide⟩ ⟨13, by decide⟩ = [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_15_13
  · have hbe : b = ⟨14, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨15, by decide⟩ ⟨14, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_15_14
  · have hbe : b = ⟨15, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨15, by decide⟩ ⟨15, by decide⟩ = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_15_15
  · have hbe : b = ⟨16, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨15, by decide⟩ ⟨16, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_15_16
  · have hbe : b = ⟨17, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨15, by decide⟩ ⟨17, by decide⟩ = [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_15_17
  · have hbe : b = ⟨20, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨15, by decide⟩ ⟨20, by decide⟩ = [⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_15_20
private lemma hW_chk_a16 (b : Fin 34) (hact : 0 ≤ (wIdxArr.getD 16 []).getD b.1 (-1)) : checkPolyL3LinB 33 b ⟨16, by decide⟩ fL3Z gL3Z (lsEq13 ⟨16, by decide⟩ b) (wNum ⟨16, by decide⟩ b) = true := by
  have hmemB : ∀ y : Fin 34, 0 ≤ (wIdxArr.getD 16 []).getD y.1 (-1) → y.1 ∈ [11, 13, 15, 17, 19] := by decide
  have hmem := hmemB b hact; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb
  · have hbe : b = ⟨11, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨16, by decide⟩ ⟨11, by decide⟩ = [⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_16_11
  · have hbe : b = ⟨13, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨16, by decide⟩ ⟨13, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_16_13
  · have hbe : b = ⟨15, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨16, by decide⟩ ⟨15, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_16_15
  · have hbe : b = ⟨17, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨16, by decide⟩ ⟨17, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_16_17
  · have hbe : b = ⟨19, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨16, by decide⟩ ⟨19, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_16_19
private lemma hW_chk_a17 (b : Fin 34) (hact : 0 ≤ (wIdxArr.getD 17 []).getD b.1 (-1)) : checkPolyL3LinB 33 b ⟨17, by decide⟩ fL3Z gL3Z (lsEq13 ⟨17, by decide⟩ b) (wNum ⟨17, by decide⟩ b) = true := by
  have hmemB : ∀ y : Fin 34, 0 ≤ (wIdxArr.getD 17 []).getD y.1 (-1) → y.1 ∈ [12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23] := by decide
  have hmem := hmemB b hact; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨12, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨17, by decide⟩ ⟨12, by decide⟩ = [⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_17_12
  · have hbe : b = ⟨13, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨17, by decide⟩ ⟨13, by decide⟩ = [⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_17_13
  · have hbe : b = ⟨14, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨17, by decide⟩ ⟨14, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_17_14
  · have hbe : b = ⟨15, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨17, by decide⟩ ⟨15, by decide⟩ = [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_17_15
  · have hbe : b = ⟨16, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨17, by decide⟩ ⟨16, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_17_16
  · have hbe : b = ⟨17, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨17, by decide⟩ ⟨17, by decide⟩ = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_17_17
  · have hbe : b = ⟨18, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨17, by decide⟩ ⟨18, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_17_18
  · have hbe : b = ⟨19, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨17, by decide⟩ ⟨19, by decide⟩ = [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_17_19
  · have hbe : b = ⟨21, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨17, by decide⟩ ⟨21, by decide⟩ = [⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_17_21
  · have hbe : b = ⟨22, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨17, by decide⟩ ⟨22, by decide⟩ = [⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_17_22
  · have hbe : b = ⟨23, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨17, by decide⟩ ⟨23, by decide⟩ = [⟨6, by decide⟩] from by decide]; exact hEq13_17_23
private lemma hW_chk_a18 (b : Fin 34) (hact : 0 ≤ (wIdxArr.getD 18 []).getD b.1 (-1)) : checkPolyL3LinB 33 b ⟨18, by decide⟩ fL3Z gL3Z (lsEq13 ⟨18, by decide⟩ b) (wNum ⟨18, by decide⟩ b) = true := by
  have hmemB : ∀ y : Fin 34, 0 ≤ (wIdxArr.getD 18 []).getD y.1 (-1) → y.1 ∈ [13, 15, 17, 19, 21, 23] := by decide
  have hmem := hmemB b hact; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨13, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨18, by decide⟩ ⟨13, by decide⟩ = [⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_18_13
  · have hbe : b = ⟨15, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨18, by decide⟩ ⟨15, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_18_15
  · have hbe : b = ⟨17, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨18, by decide⟩ ⟨17, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_18_17
  · have hbe : b = ⟨19, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨18, by decide⟩ ⟨19, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_18_19
  · have hbe : b = ⟨21, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨18, by decide⟩ ⟨21, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_18_21
  · have hbe : b = ⟨23, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨18, by decide⟩ ⟨23, by decide⟩ = [⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_18_23
private lemma hW_chk_a19 (b : Fin 34) (hact : 0 ≤ (wIdxArr.getD 19 []).getD b.1 (-1)) : checkPolyL3LinB 33 b ⟨19, by decide⟩ fL3Z gL3Z (lsEq13 ⟨19, by decide⟩ b) (wNum ⟨19, by decide⟩ b) = true := by
  have hmemB : ∀ y : Fin 34, 0 ≤ (wIdxArr.getD 19 []).getD y.1 (-1) → y.1 ∈ [14, 15, 17, 18, 19, 20, 22, 23, 24, 25] := by decide
  have hmem := hmemB b hact; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨14, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨19, by decide⟩ ⟨14, by decide⟩ = [⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_19_14
  · have hbe : b = ⟨15, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨19, by decide⟩ ⟨15, by decide⟩ = [⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_19_15
  · have hbe : b = ⟨17, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨19, by decide⟩ ⟨17, by decide⟩ = [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_19_17
  · have hbe : b = ⟨18, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨19, by decide⟩ ⟨18, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_19_18
  · have hbe : b = ⟨19, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨19, by decide⟩ ⟨19, by decide⟩ = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_19_19
  · have hbe : b = ⟨20, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨19, by decide⟩ ⟨20, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_19_20
  · have hbe : b = ⟨22, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨19, by decide⟩ ⟨22, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_19_22
  · have hbe : b = ⟨23, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨19, by decide⟩ ⟨23, by decide⟩ = [⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_19_23
  · have hbe : b = ⟨24, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨19, by decide⟩ ⟨24, by decide⟩ = [⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_19_24
  · have hbe : b = ⟨25, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨19, by decide⟩ ⟨25, by decide⟩ = [⟨6, by decide⟩] from by decide]; exact hEq13_19_25
private lemma hW_chk_a20 (b : Fin 34) (hact : 0 ≤ (wIdxArr.getD 20 []).getD b.1 (-1)) : checkPolyL3LinB 33 b ⟨20, by decide⟩ fL3Z gL3Z (lsEq13 ⟨20, by decide⟩ b) (wNum ⟨20, by decide⟩ b) = true := by
  have hmemB : ∀ y : Fin 34, 0 ≤ (wIdxArr.getD 20 []).getD y.1 (-1) → y.1 ∈ [15, 17, 19, 21, 23] := by decide
  have hmem := hmemB b hact; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb
  · have hbe : b = ⟨15, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨20, by decide⟩ ⟨15, by decide⟩ = [⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_20_15
  · have hbe : b = ⟨17, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨20, by decide⟩ ⟨17, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_20_17
  · have hbe : b = ⟨19, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨20, by decide⟩ ⟨19, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_20_19
  · have hbe : b = ⟨21, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨20, by decide⟩ ⟨21, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_20_21
  · have hbe : b = ⟨23, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨20, by decide⟩ ⟨23, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_20_23
private lemma hW_chk_a21 (b : Fin 34) (hact : 0 ≤ (wIdxArr.getD 21 []).getD b.1 (-1)) : checkPolyL3LinB 33 b ⟨21, by decide⟩ fL3Z gL3Z (lsEq13 ⟨21, by decide⟩ b) (wNum ⟨21, by decide⟩ b) = true := by
  have hmemB : ∀ y : Fin 34, 0 ≤ (wIdxArr.getD 21 []).getD y.1 (-1) → y.1 ∈ [15, 16, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] := by decide
  have hmem := hmemB b hact; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨15, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨21, by decide⟩ ⟨15, by decide⟩ = [⟨6, by decide⟩] from by decide]; exact hEq13_21_15
  · have hbe : b = ⟨16, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨21, by decide⟩ ⟨16, by decide⟩ = [⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_21_16
  · have hbe : b = ⟨18, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨21, by decide⟩ ⟨18, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_21_18
  · have hbe : b = ⟨19, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨21, by decide⟩ ⟨19, by decide⟩ = [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_21_19
  · have hbe : b = ⟨20, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨21, by decide⟩ ⟨20, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_21_20
  · have hbe : b = ⟨21, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨21, by decide⟩ ⟨21, by decide⟩ = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_21_21
  · have hbe : b = ⟨22, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨21, by decide⟩ ⟨22, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_21_22
  · have hbe : b = ⟨23, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨21, by decide⟩ ⟨23, by decide⟩ = [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_21_23
  · have hbe : b = ⟨24, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨21, by decide⟩ ⟨24, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_21_24
  · have hbe : b = ⟨25, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨21, by decide⟩ ⟨25, by decide⟩ = [⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_21_25
  · have hbe : b = ⟨26, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨21, by decide⟩ ⟨26, by decide⟩ = [⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_21_26
  · have hbe : b = ⟨27, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨21, by decide⟩ ⟨27, by decide⟩ = [⟨6, by decide⟩] from by decide]; exact hEq13_21_27
private lemma hW_chk_a22 (b : Fin 34) (hact : 0 ≤ (wIdxArr.getD 22 []).getD b.1 (-1)) : checkPolyL3LinB 33 b ⟨22, by decide⟩ fL3Z gL3Z (lsEq13 ⟨22, by decide⟩ b) (wNum ⟨22, by decide⟩ b) = true := by
  have hmemB : ∀ y : Fin 34, 0 ≤ (wIdxArr.getD 22 []).getD y.1 (-1) → y.1 ∈ [19, 21, 23, 25, 27] := by decide
  have hmem := hmemB b hact; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb
  · have hbe : b = ⟨19, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨22, by decide⟩ ⟨19, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_22_19
  · have hbe : b = ⟨21, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨22, by decide⟩ ⟨21, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_22_21
  · have hbe : b = ⟨23, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨22, by decide⟩ ⟨23, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_22_23
  · have hbe : b = ⟨25, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨22, by decide⟩ ⟨25, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_22_25
  · have hbe : b = ⟨27, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨22, by decide⟩ ⟨27, by decide⟩ = [⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_22_27
private lemma hW_chk_a23 (b : Fin 34) (hact : 0 ≤ (wIdxArr.getD 23 []).getD b.1 (-1)) : checkPolyL3LinB 33 b ⟨23, by decide⟩ fL3Z gL3Z (lsEq13 ⟨23, by decide⟩ b) (wNum ⟨23, by decide⟩ b) = true := by
  have hmemB : ∀ y : Fin 34, 0 ≤ (wIdxArr.getD 23 []).getD y.1 (-1) → y.1 ∈ [19, 20, 21, 22, 23, 24, 25, 26, 27] := by decide
  have hmem := hmemB b hact; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨19, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨23, by decide⟩ ⟨19, by decide⟩ = [⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_23_19
  · have hbe : b = ⟨20, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨23, by decide⟩ ⟨20, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_23_20
  · have hbe : b = ⟨21, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨23, by decide⟩ ⟨21, by decide⟩ = [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_23_21
  · have hbe : b = ⟨22, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨23, by decide⟩ ⟨22, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_23_22
  · have hbe : b = ⟨23, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨23, by decide⟩ ⟨23, by decide⟩ = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_23_23
  · have hbe : b = ⟨24, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨23, by decide⟩ ⟨24, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_23_24
  · have hbe : b = ⟨25, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨23, by decide⟩ ⟨25, by decide⟩ = [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_23_25
  · have hbe : b = ⟨26, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨23, by decide⟩ ⟨26, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_23_26
  · have hbe : b = ⟨27, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨23, by decide⟩ ⟨27, by decide⟩ = [⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_23_27
private lemma hW_chk_a24 (b : Fin 34) (hact : 0 ≤ (wIdxArr.getD 24 []).getD b.1 (-1)) : checkPolyL3LinB 33 b ⟨24, by decide⟩ fL3Z gL3Z (lsEq13 ⟨24, by decide⟩ b) (wNum ⟨24, by decide⟩ b) = true := by
  have hmemB : ∀ y : Fin 34, 0 ≤ (wIdxArr.getD 24 []).getD y.1 (-1) → y.1 ∈ [21, 23, 29] := by decide
  have hmem := hmemB b hact; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb
  · have hbe : b = ⟨21, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨24, by decide⟩ ⟨21, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_24_21
  · have hbe : b = ⟨23, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨24, by decide⟩ ⟨23, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_24_23
  · have hbe : b = ⟨29, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨24, by decide⟩ ⟨29, by decide⟩ = [⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_24_29
private lemma hW_chk_a25 (b : Fin 34) (hact : 0 ≤ (wIdxArr.getD 25 []).getD b.1 (-1)) : checkPolyL3LinB 33 b ⟨25, by decide⟩ fL3Z gL3Z (lsEq13 ⟨25, by decide⟩ b) (wNum ⟨25, by decide⟩ b) = true := by
  have hmemB : ∀ y : Fin 34, 0 ≤ (wIdxArr.getD 25 []).getD y.1 (-1) → y.1 ∈ [20, 21, 23, 24, 25, 26, 27, 28, 29, 30, 31] := by decide
  have hmem := hmemB b hact; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨20, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨25, by decide⟩ ⟨20, by decide⟩ = [⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_25_20
  · have hbe : b = ⟨21, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨25, by decide⟩ ⟨21, by decide⟩ = [⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_25_21
  · have hbe : b = ⟨23, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨25, by decide⟩ ⟨23, by decide⟩ = [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_25_23
  · have hbe : b = ⟨24, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨25, by decide⟩ ⟨24, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_25_24
  · have hbe : b = ⟨25, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨25, by decide⟩ ⟨25, by decide⟩ = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_25_25
  · have hbe : b = ⟨26, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨25, by decide⟩ ⟨26, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_25_26
  · have hbe : b = ⟨27, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨25, by decide⟩ ⟨27, by decide⟩ = [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_25_27
  · have hbe : b = ⟨28, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨25, by decide⟩ ⟨28, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_25_28
  · have hbe : b = ⟨29, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨25, by decide⟩ ⟨29, by decide⟩ = [⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_25_29
  · have hbe : b = ⟨30, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨25, by decide⟩ ⟨30, by decide⟩ = [⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_25_30
  · have hbe : b = ⟨31, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨25, by decide⟩ ⟨31, by decide⟩ = [⟨6, by decide⟩] from by decide]; exact hEq13_25_31
private lemma hW_chk_a26 (b : Fin 34) (hact : 0 ≤ (wIdxArr.getD 26 []).getD b.1 (-1)) : checkPolyL3LinB 33 b ⟨26, by decide⟩ fL3Z gL3Z (lsEq13 ⟨26, by decide⟩ b) (wNum ⟨26, by decide⟩ b) = true := by
  have hmemB : ∀ y : Fin 34, 0 ≤ (wIdxArr.getD 26 []).getD y.1 (-1) → y.1 ∈ [21, 23, 25, 27, 29, 31] := by decide
  have hmem := hmemB b hact; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨21, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨26, by decide⟩ ⟨21, by decide⟩ = [⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_26_21
  · have hbe : b = ⟨23, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨26, by decide⟩ ⟨23, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_26_23
  · have hbe : b = ⟨25, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨26, by decide⟩ ⟨25, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_26_25
  · have hbe : b = ⟨27, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨26, by decide⟩ ⟨27, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_26_27
  · have hbe : b = ⟨29, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨26, by decide⟩ ⟨29, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_26_29
  · have hbe : b = ⟨31, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨26, by decide⟩ ⟨31, by decide⟩ = [⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_26_31
private lemma hW_chk_a27 (b : Fin 34) (hact : 0 ≤ (wIdxArr.getD 27 []).getD b.1 (-1)) : checkPolyL3LinB 33 b ⟨27, by decide⟩ fL3Z gL3Z (lsEq13 ⟨27, by decide⟩ b) (wNum ⟨27, by decide⟩ b) = true := by
  have hmemB : ∀ y : Fin 34, 0 ≤ (wIdxArr.getD 27 []).getD y.1 (-1) → y.1 ∈ [22, 23, 24, 25, 26, 27, 28, 29, 31, 32, 33] := by decide
  have hmem := hmemB b hact; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨22, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨27, by decide⟩ ⟨22, by decide⟩ = [⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_27_22
  · have hbe : b = ⟨23, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨27, by decide⟩ ⟨23, by decide⟩ = [⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_27_23
  · have hbe : b = ⟨24, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨27, by decide⟩ ⟨24, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_27_24
  · have hbe : b = ⟨25, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨27, by decide⟩ ⟨25, by decide⟩ = [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_27_25
  · have hbe : b = ⟨26, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨27, by decide⟩ ⟨26, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_27_26
  · have hbe : b = ⟨27, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨27, by decide⟩ ⟨27, by decide⟩ = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_27_27
  · have hbe : b = ⟨28, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨27, by decide⟩ ⟨28, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_27_28
  · have hbe : b = ⟨29, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨27, by decide⟩ ⟨29, by decide⟩ = [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_27_29
  · have hbe : b = ⟨31, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨27, by decide⟩ ⟨31, by decide⟩ = [⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_27_31
  · have hbe : b = ⟨32, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨27, by decide⟩ ⟨32, by decide⟩ = [⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_27_32
  · have hbe : b = ⟨33, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨27, by decide⟩ ⟨33, by decide⟩ = [⟨6, by decide⟩] from by decide]; exact hEq13_27_33
private lemma hW_chk_a28 (b : Fin 34) (hact : 0 ≤ (wIdxArr.getD 28 []).getD b.1 (-1)) : checkPolyL3LinB 33 b ⟨28, by decide⟩ fL3Z gL3Z (lsEq13 ⟨28, by decide⟩ b) (wNum ⟨28, by decide⟩ b) = true := by
  have hmemB : ∀ y : Fin 34, 0 ≤ (wIdxArr.getD 28 []).getD y.1 (-1) → y.1 ∈ [23, 25, 27, 29, 31, 33] := by decide
  have hmem := hmemB b hact; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨23, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨28, by decide⟩ ⟨23, by decide⟩ = [⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_28_23
  · have hbe : b = ⟨25, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨28, by decide⟩ ⟨25, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_28_25
  · have hbe : b = ⟨27, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨28, by decide⟩ ⟨27, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_28_27
  · have hbe : b = ⟨29, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨28, by decide⟩ ⟨29, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_28_29
  · have hbe : b = ⟨31, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨28, by decide⟩ ⟨31, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_28_31
  · have hbe : b = ⟨33, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨28, by decide⟩ ⟨33, by decide⟩ = [⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_28_33
private lemma hW_chk_a29 (b : Fin 34) (hact : 0 ≤ (wIdxArr.getD 29 []).getD b.1 (-1)) : checkPolyL3LinB 33 b ⟨29, by decide⟩ fL3Z gL3Z (lsEq13 ⟨29, by decide⟩ b) (wNum ⟨29, by decide⟩ b) = true := by
  have hmemB : ∀ y : Fin 34, 0 ≤ (wIdxArr.getD 29 []).getD y.1 (-1) → y.1 ∈ [23, 25, 26, 27, 28, 29, 31, 33] := by decide
  have hmem := hmemB b hact; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨23, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨29, by decide⟩ ⟨23, by decide⟩ = [⟨6, by decide⟩] from by decide]; exact hEq13_29_23
  · have hbe : b = ⟨25, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨29, by decide⟩ ⟨25, by decide⟩ = [⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_29_25
  · have hbe : b = ⟨26, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨29, by decide⟩ ⟨26, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_29_26
  · have hbe : b = ⟨27, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨29, by decide⟩ ⟨27, by decide⟩ = [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_29_27
  · have hbe : b = ⟨28, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨29, by decide⟩ ⟨28, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_29_28
  · have hbe : b = ⟨29, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨29, by decide⟩ ⟨29, by decide⟩ = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_29_29
  · have hbe : b = ⟨31, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨29, by decide⟩ ⟨31, by decide⟩ = [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_29_31
  · have hbe : b = ⟨33, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨29, by decide⟩ ⟨33, by decide⟩ = [⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_29_33
private lemma hW_chk_a30 (b : Fin 34) (hact : 0 ≤ (wIdxArr.getD 30 []).getD b.1 (-1)) : checkPolyL3LinB 33 b ⟨30, by decide⟩ fL3Z gL3Z (lsEq13 ⟨30, by decide⟩ b) (wNum ⟨30, by decide⟩ b) = true := by
  have hmemB : ∀ y : Fin 34, 0 ≤ (wIdxArr.getD 30 []).getD y.1 (-1) → y.1 ∈ [25, 27, 29, 33] := by decide
  have hmem := hmemB b hact; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb
  · have hbe : b = ⟨25, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨30, by decide⟩ ⟨25, by decide⟩ = [⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_30_25
  · have hbe : b = ⟨27, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨30, by decide⟩ ⟨27, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_30_27
  · have hbe : b = ⟨29, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨30, by decide⟩ ⟨29, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_30_29
  · have hbe : b = ⟨33, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨30, by decide⟩ ⟨33, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_30_33
private lemma hW_chk_a31 (b : Fin 34) (hact : 0 ≤ (wIdxArr.getD 31 []).getD b.1 (-1)) : checkPolyL3LinB 33 b ⟨31, by decide⟩ fL3Z gL3Z (lsEq13 ⟨31, by decide⟩ b) (wNum ⟨31, by decide⟩ b) = true := by
  have hmemB : ∀ y : Fin 34, 0 ≤ (wIdxArr.getD 31 []).getD y.1 (-1) → y.1 ∈ [29, 31, 32] := by decide
  have hmem := hmemB b hact; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb
  · have hbe : b = ⟨29, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨31, by decide⟩ ⟨29, by decide⟩ = [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_31_29
  · have hbe : b = ⟨31, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨31, by decide⟩ ⟨31, by decide⟩ = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_31_31
  · have hbe : b = ⟨32, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨31, by decide⟩ ⟨32, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_31_32
private lemma hW_chk_a32 (b : Fin 34) (hact : 0 ≤ (wIdxArr.getD 32 []).getD b.1 (-1)) : checkPolyL3LinB 33 b ⟨32, by decide⟩ fL3Z gL3Z (lsEq13 ⟨32, by decide⟩ b) (wNum ⟨32, by decide⟩ b) = true := by
  have hmemB : ∀ y : Fin 34, 0 ≤ (wIdxArr.getD 32 []).getD y.1 (-1) → y.1 ∈ [29, 33] := by decide
  have hmem := hmemB b hact; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb
  · have hbe : b = ⟨29, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨32, by decide⟩ ⟨29, by decide⟩ = [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_32_29
  · have hbe : b = ⟨33, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨32, by decide⟩ ⟨33, by decide⟩ = [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_32_33
private lemma hW_chk_a33 (b : Fin 34) (hact : 0 ≤ (wIdxArr.getD 33 []).getD b.1 (-1)) : checkPolyL3LinB 33 b ⟨33, by decide⟩ fL3Z gL3Z (lsEq13 ⟨33, by decide⟩ b) (wNum ⟨33, by decide⟩ b) = true := by
  have hmemB : ∀ y : Fin 34, 0 ≤ (wIdxArr.getD 33 []).getD y.1 (-1) → y.1 ∈ [28, 31, 33] := by decide
  have hmem := hmemB b hact; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb
  · have hbe : b = ⟨28, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨33, by decide⟩ ⟨28, by decide⟩ = [⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_33_28
  · have hbe : b = ⟨31, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨33, by decide⟩ ⟨31, by decide⟩ = [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_33_31
  · have hbe : b = ⟨33, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEq13 ⟨33, by decide⟩ ⟨33, by decide⟩ = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩] from by decide]; exact hEq13_33_33

private lemma hW_poly_all (a b : Fin 34) :
    ∀ J2 : Fin 100, polyL3Rat 33 b.1 a.1 (L3_up_fac fL3Z b a) (L3_dn_fac gL3Z b a) (lsEq13 a b)
      (fun J => (wNum a b J : ℚ) / (DW : ℚ)) J2 = 0 := by
  have hDWne : (DW : ℚ) ≠ 0 := (show (0 : ℚ) < (DW : ℚ) by exact_mod_cast hConst_pos.2.2.1).ne'
  by_cases hact : 0 ≤ (wIdxArr.getD a.1 []).getD b.1 (-1)
  · have hchk : checkPolyL3LinB 33 b a fL3Z gL3Z (lsEq13 a b) (wNum a b) = true := by
      have hmem := mem_finN a; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha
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
    exact polyL3Rat_eq_zero_of_linB b a fL3Z gL3Z (lsEq13 a b) (DW : ℚ) hDWne (wNum a b) (fun J hnv => hW_suppZ a b J (fun h => hnv ⟨h.2, h.1⟩)) hchk
  · intro J2
    have hls : lsEq13 a b = [] := by unfold lsEq13; rw [if_neg hact]
    have h0 : wNum a b J2 = 0 := by unfold wNum; rw [if_neg hact]
    rw [hls]; simp [polyL3Rat, h0]

private def lsEven (a b : Fin 34) : List (Fin 34) :=
  if a.1 ≤ b.1 ∧ (b.1 - a.1) % 2 = 0 then
    (List.finRange 34).filter (fun l => decide (b.1 - a.1 ≤ l.1 ∧ l.1 ≤ a.1 + b.1 ∧ l.1 % 2 = 0))
  else []

private def lsOdd (a b : Fin 34) : List (Fin 34) :=
  if a.1 ≤ b.1 ∧ (b.1 - a.1) % 2 = 0 then
    (List.finRange 34).filter (fun l => decide (b.1 - a.1 ≤ l.1 ∧ l.1 ≤ a.1 + b.1 ∧ l.1 % 2 = 1))
  else []

private lemma hlsEven_par (a b l : Fin 34) (hl : l ∈ lsEven a b) : l.1 % 2 = 0 := by
  unfold lsEven at hl; split_ifs at hl
  · simp only [List.mem_filter, decide_eq_true_eq] at hl; exact hl.2.2.2
  · simp at hl

private lemma hlsOdd_par (a b l : Fin 34) (hl : l ∈ lsOdd a b) : l.1 % 2 = 1 := by
  unfold lsOdd at hl; split_ifs at hl
  · simp only [List.mem_filter, decide_eq_true_eq] at hl; exact hl.2.2.2
  · simp at hl

private lemma hU_even_a0 (b : Fin 34) (hab : 0 ≤ b.1) (hpar : (b.1 - 0) % 2 = 0) : checkPolyL3LinB 33 ⟨0, by decide⟩ b fL3Z gL3Z (lsEven ⟨0, by decide⟩ b) (fun J => kQU * qNum J ⟨0, by decide⟩ b + uNum ⟨0, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 34, 0 ≤ y.1 → (y.1 - 0) % 2 = 0 → y.1 ∈ [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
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
private lemma hU_even_a1 (b : Fin 34) (hab : 1 ≤ b.1) (hpar : (b.1 - 1) % 2 = 0) : checkPolyL3LinB 33 ⟨1, by decide⟩ b fL3Z gL3Z (lsEven ⟨1, by decide⟩ b) (fun J => kQU * qNum J ⟨1, by decide⟩ b + uNum ⟨1, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 34, 1 ≤ y.1 → (y.1 - 1) % 2 = 0 → y.1 ∈ [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33] := by decide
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
    rw [hbe, show lsEven ⟨1, by decide⟩ ⟨33, by decide⟩ = [⟨32, by decide⟩] from by decide]; exact hPPT_even_1_33
private lemma hU_even_a2 (b : Fin 34) (hab : 2 ≤ b.1) (hpar : (b.1 - 2) % 2 = 0) : checkPolyL3LinB 33 ⟨2, by decide⟩ b fL3Z gL3Z (lsEven ⟨2, by decide⟩ b) (fun J => kQU * qNum J ⟨2, by decide⟩ b + uNum ⟨2, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 34, 2 ≤ y.1 → (y.1 - 2) % 2 = 0 → y.1 ∈ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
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
    rw [hbe, show lsEven ⟨2, by decide⟩ ⟨32, by decide⟩ = [⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_2_32
private lemma hU_even_a3 (b : Fin 34) (hab : 3 ≤ b.1) (hpar : (b.1 - 3) % 2 = 0) : checkPolyL3LinB 33 ⟨3, by decide⟩ b fL3Z gL3Z (lsEven ⟨3, by decide⟩ b) (fun J => kQU * qNum J ⟨3, by decide⟩ b + uNum ⟨3, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 34, 3 ≤ y.1 → (y.1 - 3) % 2 = 0 → y.1 ∈ [3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33] := by decide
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
    rw [hbe, show lsEven ⟨3, by decide⟩ ⟨31, by decide⟩ = [⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_3_31
  · have hbe : b = ⟨33, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨3, by decide⟩ ⟨33, by decide⟩ = [⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_3_33
private lemma hU_even_a4 (b : Fin 34) (hab : 4 ≤ b.1) (hpar : (b.1 - 4) % 2 = 0) : checkPolyL3LinB 33 ⟨4, by decide⟩ b fL3Z gL3Z (lsEven ⟨4, by decide⟩ b) (fun J => kQU * qNum J ⟨4, by decide⟩ b + uNum ⟨4, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 34, 4 ≤ y.1 → (y.1 - 4) % 2 = 0 → y.1 ∈ [4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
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
    rw [hbe, show lsEven ⟨4, by decide⟩ ⟨30, by decide⟩ = [⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_4_30
  · have hbe : b = ⟨32, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨4, by decide⟩ ⟨32, by decide⟩ = [⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_4_32
private lemma hU_even_a5 (b : Fin 34) (hab : 5 ≤ b.1) (hpar : (b.1 - 5) % 2 = 0) : checkPolyL3LinB 33 ⟨5, by decide⟩ b fL3Z gL3Z (lsEven ⟨5, by decide⟩ b) (fun J => kQU * qNum J ⟨5, by decide⟩ b + uNum ⟨5, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 34, 5 ≤ y.1 → (y.1 - 5) % 2 = 0 → y.1 ∈ [5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33] := by decide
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
    rw [hbe, show lsEven ⟨5, by decide⟩ ⟨29, by decide⟩ = [⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_5_29
  · have hbe : b = ⟨31, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨5, by decide⟩ ⟨31, by decide⟩ = [⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_5_31
  · have hbe : b = ⟨33, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨5, by decide⟩ ⟨33, by decide⟩ = [⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_5_33
private lemma hU_even_a6 (b : Fin 34) (hab : 6 ≤ b.1) (hpar : (b.1 - 6) % 2 = 0) : checkPolyL3LinB 33 ⟨6, by decide⟩ b fL3Z gL3Z (lsEven ⟨6, by decide⟩ b) (fun J => kQU * qNum J ⟨6, by decide⟩ b + uNum ⟨6, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 34, 6 ≤ y.1 → (y.1 - 6) % 2 = 0 → y.1 ∈ [6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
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
    rw [hbe, show lsEven ⟨6, by decide⟩ ⟨28, by decide⟩ = [⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_6_28
  · have hbe : b = ⟨30, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨6, by decide⟩ ⟨30, by decide⟩ = [⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_6_30
  · have hbe : b = ⟨32, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨6, by decide⟩ ⟨32, by decide⟩ = [⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_6_32
private lemma hU_even_a7 (b : Fin 34) (hab : 7 ≤ b.1) (hpar : (b.1 - 7) % 2 = 0) : checkPolyL3LinB 33 ⟨7, by decide⟩ b fL3Z gL3Z (lsEven ⟨7, by decide⟩ b) (fun J => kQU * qNum J ⟨7, by decide⟩ b + uNum ⟨7, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 34, 7 ≤ y.1 → (y.1 - 7) % 2 = 0 → y.1 ∈ [7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33] := by decide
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
    rw [hbe, show lsEven ⟨7, by decide⟩ ⟨27, by decide⟩ = [⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_7_27
  · have hbe : b = ⟨29, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨7, by decide⟩ ⟨29, by decide⟩ = [⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_7_29
  · have hbe : b = ⟨31, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨7, by decide⟩ ⟨31, by decide⟩ = [⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_7_31
  · have hbe : b = ⟨33, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨7, by decide⟩ ⟨33, by decide⟩ = [⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_7_33
private lemma hU_even_a8 (b : Fin 34) (hab : 8 ≤ b.1) (hpar : (b.1 - 8) % 2 = 0) : checkPolyL3LinB 33 ⟨8, by decide⟩ b fL3Z gL3Z (lsEven ⟨8, by decide⟩ b) (fun J => kQU * qNum J ⟨8, by decide⟩ b + uNum ⟨8, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 34, 8 ≤ y.1 → (y.1 - 8) % 2 = 0 → y.1 ∈ [8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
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
    rw [hbe, show lsEven ⟨8, by decide⟩ ⟨26, by decide⟩ = [⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_8_26
  · have hbe : b = ⟨28, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨8, by decide⟩ ⟨28, by decide⟩ = [⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_8_28
  · have hbe : b = ⟨30, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨8, by decide⟩ ⟨30, by decide⟩ = [⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_8_30
  · have hbe : b = ⟨32, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨8, by decide⟩ ⟨32, by decide⟩ = [⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_8_32
private lemma hU_even_a9 (b : Fin 34) (hab : 9 ≤ b.1) (hpar : (b.1 - 9) % 2 = 0) : checkPolyL3LinB 33 ⟨9, by decide⟩ b fL3Z gL3Z (lsEven ⟨9, by decide⟩ b) (fun J => kQU * qNum J ⟨9, by decide⟩ b + uNum ⟨9, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 34, 9 ≤ y.1 → (y.1 - 9) % 2 = 0 → y.1 ∈ [9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33] := by decide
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
    rw [hbe, show lsEven ⟨9, by decide⟩ ⟨25, by decide⟩ = [⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_9_25
  · have hbe : b = ⟨27, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨9, by decide⟩ ⟨27, by decide⟩ = [⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_9_27
  · have hbe : b = ⟨29, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨9, by decide⟩ ⟨29, by decide⟩ = [⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_9_29
  · have hbe : b = ⟨31, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨9, by decide⟩ ⟨31, by decide⟩ = [⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_9_31
  · have hbe : b = ⟨33, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨9, by decide⟩ ⟨33, by decide⟩ = [⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_9_33
private lemma hU_even_a10 (b : Fin 34) (hab : 10 ≤ b.1) (hpar : (b.1 - 10) % 2 = 0) : checkPolyL3LinB 33 ⟨10, by decide⟩ b fL3Z gL3Z (lsEven ⟨10, by decide⟩ b) (fun J => kQU * qNum J ⟨10, by decide⟩ b + uNum ⟨10, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 34, 10 ≤ y.1 → (y.1 - 10) % 2 = 0 → y.1 ∈ [10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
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
    rw [hbe, show lsEven ⟨10, by decide⟩ ⟨24, by decide⟩ = [⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_10_24
  · have hbe : b = ⟨26, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨10, by decide⟩ ⟨26, by decide⟩ = [⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_10_26
  · have hbe : b = ⟨28, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨10, by decide⟩ ⟨28, by decide⟩ = [⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_10_28
  · have hbe : b = ⟨30, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨10, by decide⟩ ⟨30, by decide⟩ = [⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_10_30
  · have hbe : b = ⟨32, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨10, by decide⟩ ⟨32, by decide⟩ = [⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_10_32
private lemma hU_even_a11 (b : Fin 34) (hab : 11 ≤ b.1) (hpar : (b.1 - 11) % 2 = 0) : checkPolyL3LinB 33 ⟨11, by decide⟩ b fL3Z gL3Z (lsEven ⟨11, by decide⟩ b) (fun J => kQU * qNum J ⟨11, by decide⟩ b + uNum ⟨11, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 34, 11 ≤ y.1 → (y.1 - 11) % 2 = 0 → y.1 ∈ [11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33] := by decide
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
    rw [hbe, show lsEven ⟨11, by decide⟩ ⟨23, by decide⟩ = [⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_11_23
  · have hbe : b = ⟨25, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨11, by decide⟩ ⟨25, by decide⟩ = [⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_11_25
  · have hbe : b = ⟨27, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨11, by decide⟩ ⟨27, by decide⟩ = [⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_11_27
  · have hbe : b = ⟨29, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨11, by decide⟩ ⟨29, by decide⟩ = [⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_11_29
  · have hbe : b = ⟨31, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨11, by decide⟩ ⟨31, by decide⟩ = [⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_11_31
  · have hbe : b = ⟨33, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨11, by decide⟩ ⟨33, by decide⟩ = [⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_11_33
private lemma hU_even_a12 (b : Fin 34) (hab : 12 ≤ b.1) (hpar : (b.1 - 12) % 2 = 0) : checkPolyL3LinB 33 ⟨12, by decide⟩ b fL3Z gL3Z (lsEven ⟨12, by decide⟩ b) (fun J => kQU * qNum J ⟨12, by decide⟩ b + uNum ⟨12, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 34, 12 ≤ y.1 → (y.1 - 12) % 2 = 0 → y.1 ∈ [12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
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
    rw [hbe, show lsEven ⟨12, by decide⟩ ⟨22, by decide⟩ = [⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_12_22
  · have hbe : b = ⟨24, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨12, by decide⟩ ⟨24, by decide⟩ = [⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_12_24
  · have hbe : b = ⟨26, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨12, by decide⟩ ⟨26, by decide⟩ = [⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_12_26
  · have hbe : b = ⟨28, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨12, by decide⟩ ⟨28, by decide⟩ = [⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_12_28
  · have hbe : b = ⟨30, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨12, by decide⟩ ⟨30, by decide⟩ = [⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_12_30
  · have hbe : b = ⟨32, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨12, by decide⟩ ⟨32, by decide⟩ = [⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_12_32
private lemma hU_even_a13 (b : Fin 34) (hab : 13 ≤ b.1) (hpar : (b.1 - 13) % 2 = 0) : checkPolyL3LinB 33 ⟨13, by decide⟩ b fL3Z gL3Z (lsEven ⟨13, by decide⟩ b) (fun J => kQU * qNum J ⟨13, by decide⟩ b + uNum ⟨13, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 34, 13 ≤ y.1 → (y.1 - 13) % 2 = 0 → y.1 ∈ [13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33] := by decide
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
    rw [hbe, show lsEven ⟨13, by decide⟩ ⟨21, by decide⟩ = [⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_13_21
  · have hbe : b = ⟨23, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨13, by decide⟩ ⟨23, by decide⟩ = [⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_13_23
  · have hbe : b = ⟨25, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨13, by decide⟩ ⟨25, by decide⟩ = [⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_13_25
  · have hbe : b = ⟨27, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨13, by decide⟩ ⟨27, by decide⟩ = [⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_13_27
  · have hbe : b = ⟨29, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨13, by decide⟩ ⟨29, by decide⟩ = [⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_13_29
  · have hbe : b = ⟨31, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨13, by decide⟩ ⟨31, by decide⟩ = [⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_13_31
  · have hbe : b = ⟨33, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨13, by decide⟩ ⟨33, by decide⟩ = [⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_13_33
private lemma hU_even_a14 (b : Fin 34) (hab : 14 ≤ b.1) (hpar : (b.1 - 14) % 2 = 0) : checkPolyL3LinB 33 ⟨14, by decide⟩ b fL3Z gL3Z (lsEven ⟨14, by decide⟩ b) (fun J => kQU * qNum J ⟨14, by decide⟩ b + uNum ⟨14, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 34, 14 ≤ y.1 → (y.1 - 14) % 2 = 0 → y.1 ∈ [14, 16, 18, 20, 22, 24, 26, 28, 30, 32] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨14, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨14, by decide⟩ ⟨14, by decide⟩ = [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩] from by decide]; exact hPPT_even_14_14
  · have hbe : b = ⟨16, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨14, by decide⟩ ⟨16, by decide⟩ = [⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩] from by decide]; exact hPPT_even_14_16
  · have hbe : b = ⟨18, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨14, by decide⟩ ⟨18, by decide⟩ = [⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_14_18
  · have hbe : b = ⟨20, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨14, by decide⟩ ⟨20, by decide⟩ = [⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_14_20
  · have hbe : b = ⟨22, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨14, by decide⟩ ⟨22, by decide⟩ = [⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_14_22
  · have hbe : b = ⟨24, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨14, by decide⟩ ⟨24, by decide⟩ = [⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_14_24
  · have hbe : b = ⟨26, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨14, by decide⟩ ⟨26, by decide⟩ = [⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_14_26
  · have hbe : b = ⟨28, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨14, by decide⟩ ⟨28, by decide⟩ = [⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_14_28
  · have hbe : b = ⟨30, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨14, by decide⟩ ⟨30, by decide⟩ = [⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_14_30
  · have hbe : b = ⟨32, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨14, by decide⟩ ⟨32, by decide⟩ = [⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_14_32
private lemma hU_even_a15 (b : Fin 34) (hab : 15 ≤ b.1) (hpar : (b.1 - 15) % 2 = 0) : checkPolyL3LinB 33 ⟨15, by decide⟩ b fL3Z gL3Z (lsEven ⟨15, by decide⟩ b) (fun J => kQU * qNum J ⟨15, by decide⟩ b + uNum ⟨15, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 34, 15 ≤ y.1 → (y.1 - 15) % 2 = 0 → y.1 ∈ [15, 17, 19, 21, 23, 25, 27, 29, 31, 33] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨15, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨15, by decide⟩ ⟨15, by decide⟩ = [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩] from by decide]; exact hPPT_even_15_15
  · have hbe : b = ⟨17, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨15, by decide⟩ ⟨17, by decide⟩ = [⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_15_17
  · have hbe : b = ⟨19, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨15, by decide⟩ ⟨19, by decide⟩ = [⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_15_19
  · have hbe : b = ⟨21, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨15, by decide⟩ ⟨21, by decide⟩ = [⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_15_21
  · have hbe : b = ⟨23, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨15, by decide⟩ ⟨23, by decide⟩ = [⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_15_23
  · have hbe : b = ⟨25, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨15, by decide⟩ ⟨25, by decide⟩ = [⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_15_25
  · have hbe : b = ⟨27, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨15, by decide⟩ ⟨27, by decide⟩ = [⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_15_27
  · have hbe : b = ⟨29, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨15, by decide⟩ ⟨29, by decide⟩ = [⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_15_29
  · have hbe : b = ⟨31, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨15, by decide⟩ ⟨31, by decide⟩ = [⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_15_31
  · have hbe : b = ⟨33, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨15, by decide⟩ ⟨33, by decide⟩ = [⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_15_33
private lemma hU_even_a16 (b : Fin 34) (hab : 16 ≤ b.1) (hpar : (b.1 - 16) % 2 = 0) : checkPolyL3LinB 33 ⟨16, by decide⟩ b fL3Z gL3Z (lsEven ⟨16, by decide⟩ b) (fun J => kQU * qNum J ⟨16, by decide⟩ b + uNum ⟨16, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 34, 16 ≤ y.1 → (y.1 - 16) % 2 = 0 → y.1 ∈ [16, 18, 20, 22, 24, 26, 28, 30, 32] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨16, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨16, by decide⟩ ⟨16, by decide⟩ = [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_16_16
  · have hbe : b = ⟨18, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨16, by decide⟩ ⟨18, by decide⟩ = [⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_16_18
  · have hbe : b = ⟨20, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨16, by decide⟩ ⟨20, by decide⟩ = [⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_16_20
  · have hbe : b = ⟨22, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨16, by decide⟩ ⟨22, by decide⟩ = [⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_16_22
  · have hbe : b = ⟨24, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨16, by decide⟩ ⟨24, by decide⟩ = [⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_16_24
  · have hbe : b = ⟨26, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨16, by decide⟩ ⟨26, by decide⟩ = [⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_16_26
  · have hbe : b = ⟨28, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨16, by decide⟩ ⟨28, by decide⟩ = [⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_16_28
  · have hbe : b = ⟨30, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨16, by decide⟩ ⟨30, by decide⟩ = [⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_16_30
  · have hbe : b = ⟨32, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨16, by decide⟩ ⟨32, by decide⟩ = [⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_16_32
private lemma hU_even_a17 (b : Fin 34) (hab : 17 ≤ b.1) (hpar : (b.1 - 17) % 2 = 0) : checkPolyL3LinB 33 ⟨17, by decide⟩ b fL3Z gL3Z (lsEven ⟨17, by decide⟩ b) (fun J => kQU * qNum J ⟨17, by decide⟩ b + uNum ⟨17, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 34, 17 ≤ y.1 → (y.1 - 17) % 2 = 0 → y.1 ∈ [17, 19, 21, 23, 25, 27, 29, 31, 33] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨17, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨17, by decide⟩ ⟨17, by decide⟩ = [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_17_17
  · have hbe : b = ⟨19, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨17, by decide⟩ ⟨19, by decide⟩ = [⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_17_19
  · have hbe : b = ⟨21, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨17, by decide⟩ ⟨21, by decide⟩ = [⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_17_21
  · have hbe : b = ⟨23, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨17, by decide⟩ ⟨23, by decide⟩ = [⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_17_23
  · have hbe : b = ⟨25, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨17, by decide⟩ ⟨25, by decide⟩ = [⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_17_25
  · have hbe : b = ⟨27, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨17, by decide⟩ ⟨27, by decide⟩ = [⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_17_27
  · have hbe : b = ⟨29, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨17, by decide⟩ ⟨29, by decide⟩ = [⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_17_29
  · have hbe : b = ⟨31, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨17, by decide⟩ ⟨31, by decide⟩ = [⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_17_31
  · have hbe : b = ⟨33, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨17, by decide⟩ ⟨33, by decide⟩ = [⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_17_33
private lemma hU_even_a18 (b : Fin 34) (hab : 18 ≤ b.1) (hpar : (b.1 - 18) % 2 = 0) : checkPolyL3LinB 33 ⟨18, by decide⟩ b fL3Z gL3Z (lsEven ⟨18, by decide⟩ b) (fun J => kQU * qNum J ⟨18, by decide⟩ b + uNum ⟨18, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 34, 18 ≤ y.1 → (y.1 - 18) % 2 = 0 → y.1 ∈ [18, 20, 22, 24, 26, 28, 30, 32] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨18, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨18, by decide⟩ ⟨18, by decide⟩ = [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_18_18
  · have hbe : b = ⟨20, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨18, by decide⟩ ⟨20, by decide⟩ = [⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_18_20
  · have hbe : b = ⟨22, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨18, by decide⟩ ⟨22, by decide⟩ = [⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_18_22
  · have hbe : b = ⟨24, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨18, by decide⟩ ⟨24, by decide⟩ = [⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_18_24
  · have hbe : b = ⟨26, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨18, by decide⟩ ⟨26, by decide⟩ = [⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_18_26
  · have hbe : b = ⟨28, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨18, by decide⟩ ⟨28, by decide⟩ = [⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_18_28
  · have hbe : b = ⟨30, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨18, by decide⟩ ⟨30, by decide⟩ = [⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_18_30
  · have hbe : b = ⟨32, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨18, by decide⟩ ⟨32, by decide⟩ = [⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_18_32
private lemma hU_even_a19 (b : Fin 34) (hab : 19 ≤ b.1) (hpar : (b.1 - 19) % 2 = 0) : checkPolyL3LinB 33 ⟨19, by decide⟩ b fL3Z gL3Z (lsEven ⟨19, by decide⟩ b) (fun J => kQU * qNum J ⟨19, by decide⟩ b + uNum ⟨19, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 34, 19 ≤ y.1 → (y.1 - 19) % 2 = 0 → y.1 ∈ [19, 21, 23, 25, 27, 29, 31, 33] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨19, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨19, by decide⟩ ⟨19, by decide⟩ = [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_19_19
  · have hbe : b = ⟨21, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨19, by decide⟩ ⟨21, by decide⟩ = [⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_19_21
  · have hbe : b = ⟨23, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨19, by decide⟩ ⟨23, by decide⟩ = [⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_19_23
  · have hbe : b = ⟨25, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨19, by decide⟩ ⟨25, by decide⟩ = [⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_19_25
  · have hbe : b = ⟨27, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨19, by decide⟩ ⟨27, by decide⟩ = [⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_19_27
  · have hbe : b = ⟨29, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨19, by decide⟩ ⟨29, by decide⟩ = [⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_19_29
  · have hbe : b = ⟨31, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨19, by decide⟩ ⟨31, by decide⟩ = [⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_19_31
  · have hbe : b = ⟨33, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨19, by decide⟩ ⟨33, by decide⟩ = [⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_19_33
private lemma hU_even_a20 (b : Fin 34) (hab : 20 ≤ b.1) (hpar : (b.1 - 20) % 2 = 0) : checkPolyL3LinB 33 ⟨20, by decide⟩ b fL3Z gL3Z (lsEven ⟨20, by decide⟩ b) (fun J => kQU * qNum J ⟨20, by decide⟩ b + uNum ⟨20, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 34, 20 ≤ y.1 → (y.1 - 20) % 2 = 0 → y.1 ∈ [20, 22, 24, 26, 28, 30, 32] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨20, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨20, by decide⟩ ⟨20, by decide⟩ = [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_20_20
  · have hbe : b = ⟨22, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨20, by decide⟩ ⟨22, by decide⟩ = [⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_20_22
  · have hbe : b = ⟨24, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨20, by decide⟩ ⟨24, by decide⟩ = [⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_20_24
  · have hbe : b = ⟨26, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨20, by decide⟩ ⟨26, by decide⟩ = [⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_20_26
  · have hbe : b = ⟨28, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨20, by decide⟩ ⟨28, by decide⟩ = [⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_20_28
  · have hbe : b = ⟨30, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨20, by decide⟩ ⟨30, by decide⟩ = [⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_20_30
  · have hbe : b = ⟨32, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨20, by decide⟩ ⟨32, by decide⟩ = [⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_20_32
private lemma hU_even_a21 (b : Fin 34) (hab : 21 ≤ b.1) (hpar : (b.1 - 21) % 2 = 0) : checkPolyL3LinB 33 ⟨21, by decide⟩ b fL3Z gL3Z (lsEven ⟨21, by decide⟩ b) (fun J => kQU * qNum J ⟨21, by decide⟩ b + uNum ⟨21, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 34, 21 ≤ y.1 → (y.1 - 21) % 2 = 0 → y.1 ∈ [21, 23, 25, 27, 29, 31, 33] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨21, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨21, by decide⟩ ⟨21, by decide⟩ = [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_21_21
  · have hbe : b = ⟨23, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨21, by decide⟩ ⟨23, by decide⟩ = [⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_21_23
  · have hbe : b = ⟨25, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨21, by decide⟩ ⟨25, by decide⟩ = [⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_21_25
  · have hbe : b = ⟨27, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨21, by decide⟩ ⟨27, by decide⟩ = [⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_21_27
  · have hbe : b = ⟨29, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨21, by decide⟩ ⟨29, by decide⟩ = [⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_21_29
  · have hbe : b = ⟨31, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨21, by decide⟩ ⟨31, by decide⟩ = [⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_21_31
  · have hbe : b = ⟨33, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨21, by decide⟩ ⟨33, by decide⟩ = [⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_21_33
private lemma hU_even_a22 (b : Fin 34) (hab : 22 ≤ b.1) (hpar : (b.1 - 22) % 2 = 0) : checkPolyL3LinB 33 ⟨22, by decide⟩ b fL3Z gL3Z (lsEven ⟨22, by decide⟩ b) (fun J => kQU * qNum J ⟨22, by decide⟩ b + uNum ⟨22, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 34, 22 ≤ y.1 → (y.1 - 22) % 2 = 0 → y.1 ∈ [22, 24, 26, 28, 30, 32] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨22, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨22, by decide⟩ ⟨22, by decide⟩ = [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_22_22
  · have hbe : b = ⟨24, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨22, by decide⟩ ⟨24, by decide⟩ = [⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_22_24
  · have hbe : b = ⟨26, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨22, by decide⟩ ⟨26, by decide⟩ = [⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_22_26
  · have hbe : b = ⟨28, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨22, by decide⟩ ⟨28, by decide⟩ = [⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_22_28
  · have hbe : b = ⟨30, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨22, by decide⟩ ⟨30, by decide⟩ = [⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_22_30
  · have hbe : b = ⟨32, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨22, by decide⟩ ⟨32, by decide⟩ = [⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_22_32
private lemma hU_even_a23 (b : Fin 34) (hab : 23 ≤ b.1) (hpar : (b.1 - 23) % 2 = 0) : checkPolyL3LinB 33 ⟨23, by decide⟩ b fL3Z gL3Z (lsEven ⟨23, by decide⟩ b) (fun J => kQU * qNum J ⟨23, by decide⟩ b + uNum ⟨23, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 34, 23 ≤ y.1 → (y.1 - 23) % 2 = 0 → y.1 ∈ [23, 25, 27, 29, 31, 33] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb
  · have hbe : b = ⟨23, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨23, by decide⟩ ⟨23, by decide⟩ = [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_23_23
  · have hbe : b = ⟨25, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨23, by decide⟩ ⟨25, by decide⟩ = [⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_23_25
  · have hbe : b = ⟨27, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨23, by decide⟩ ⟨27, by decide⟩ = [⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_23_27
  · have hbe : b = ⟨29, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨23, by decide⟩ ⟨29, by decide⟩ = [⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_23_29
  · have hbe : b = ⟨31, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨23, by decide⟩ ⟨31, by decide⟩ = [⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_23_31
  · have hbe : b = ⟨33, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨23, by decide⟩ ⟨33, by decide⟩ = [⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_23_33
private lemma hU_even_a24 (b : Fin 34) (hab : 24 ≤ b.1) (hpar : (b.1 - 24) % 2 = 0) : checkPolyL3LinB 33 ⟨24, by decide⟩ b fL3Z gL3Z (lsEven ⟨24, by decide⟩ b) (fun J => kQU * qNum J ⟨24, by decide⟩ b + uNum ⟨24, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 34, 24 ≤ y.1 → (y.1 - 24) % 2 = 0 → y.1 ∈ [24, 26, 28, 30, 32] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb
  · have hbe : b = ⟨24, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨24, by decide⟩ ⟨24, by decide⟩ = [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_24_24
  · have hbe : b = ⟨26, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨24, by decide⟩ ⟨26, by decide⟩ = [⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_24_26
  · have hbe : b = ⟨28, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨24, by decide⟩ ⟨28, by decide⟩ = [⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_24_28
  · have hbe : b = ⟨30, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨24, by decide⟩ ⟨30, by decide⟩ = [⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_24_30
  · have hbe : b = ⟨32, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨24, by decide⟩ ⟨32, by decide⟩ = [⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_24_32
private lemma hU_even_a25 (b : Fin 34) (hab : 25 ≤ b.1) (hpar : (b.1 - 25) % 2 = 0) : checkPolyL3LinB 33 ⟨25, by decide⟩ b fL3Z gL3Z (lsEven ⟨25, by decide⟩ b) (fun J => kQU * qNum J ⟨25, by decide⟩ b + uNum ⟨25, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 34, 25 ≤ y.1 → (y.1 - 25) % 2 = 0 → y.1 ∈ [25, 27, 29, 31, 33] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb
  · have hbe : b = ⟨25, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨25, by decide⟩ ⟨25, by decide⟩ = [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_25_25
  · have hbe : b = ⟨27, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨25, by decide⟩ ⟨27, by decide⟩ = [⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_25_27
  · have hbe : b = ⟨29, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨25, by decide⟩ ⟨29, by decide⟩ = [⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_25_29
  · have hbe : b = ⟨31, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨25, by decide⟩ ⟨31, by decide⟩ = [⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_25_31
  · have hbe : b = ⟨33, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨25, by decide⟩ ⟨33, by decide⟩ = [⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_25_33
private lemma hU_even_a26 (b : Fin 34) (hab : 26 ≤ b.1) (hpar : (b.1 - 26) % 2 = 0) : checkPolyL3LinB 33 ⟨26, by decide⟩ b fL3Z gL3Z (lsEven ⟨26, by decide⟩ b) (fun J => kQU * qNum J ⟨26, by decide⟩ b + uNum ⟨26, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 34, 26 ≤ y.1 → (y.1 - 26) % 2 = 0 → y.1 ∈ [26, 28, 30, 32] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb
  · have hbe : b = ⟨26, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨26, by decide⟩ ⟨26, by decide⟩ = [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_26_26
  · have hbe : b = ⟨28, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨26, by decide⟩ ⟨28, by decide⟩ = [⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_26_28
  · have hbe : b = ⟨30, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨26, by decide⟩ ⟨30, by decide⟩ = [⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_26_30
  · have hbe : b = ⟨32, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨26, by decide⟩ ⟨32, by decide⟩ = [⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_26_32
private lemma hU_even_a27 (b : Fin 34) (hab : 27 ≤ b.1) (hpar : (b.1 - 27) % 2 = 0) : checkPolyL3LinB 33 ⟨27, by decide⟩ b fL3Z gL3Z (lsEven ⟨27, by decide⟩ b) (fun J => kQU * qNum J ⟨27, by decide⟩ b + uNum ⟨27, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 34, 27 ≤ y.1 → (y.1 - 27) % 2 = 0 → y.1 ∈ [27, 29, 31, 33] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb
  · have hbe : b = ⟨27, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨27, by decide⟩ ⟨27, by decide⟩ = [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_27_27
  · have hbe : b = ⟨29, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨27, by decide⟩ ⟨29, by decide⟩ = [⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_27_29
  · have hbe : b = ⟨31, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨27, by decide⟩ ⟨31, by decide⟩ = [⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_27_31
  · have hbe : b = ⟨33, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨27, by decide⟩ ⟨33, by decide⟩ = [⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_27_33
private lemma hU_even_a28 (b : Fin 34) (hab : 28 ≤ b.1) (hpar : (b.1 - 28) % 2 = 0) : checkPolyL3LinB 33 ⟨28, by decide⟩ b fL3Z gL3Z (lsEven ⟨28, by decide⟩ b) (fun J => kQU * qNum J ⟨28, by decide⟩ b + uNum ⟨28, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 34, 28 ≤ y.1 → (y.1 - 28) % 2 = 0 → y.1 ∈ [28, 30, 32] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb
  · have hbe : b = ⟨28, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨28, by decide⟩ ⟨28, by decide⟩ = [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_28_28
  · have hbe : b = ⟨30, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨28, by decide⟩ ⟨30, by decide⟩ = [⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_28_30
  · have hbe : b = ⟨32, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨28, by decide⟩ ⟨32, by decide⟩ = [⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_28_32
private lemma hU_even_a29 (b : Fin 34) (hab : 29 ≤ b.1) (hpar : (b.1 - 29) % 2 = 0) : checkPolyL3LinB 33 ⟨29, by decide⟩ b fL3Z gL3Z (lsEven ⟨29, by decide⟩ b) (fun J => kQU * qNum J ⟨29, by decide⟩ b + uNum ⟨29, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 34, 29 ≤ y.1 → (y.1 - 29) % 2 = 0 → y.1 ∈ [29, 31, 33] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb
  · have hbe : b = ⟨29, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨29, by decide⟩ ⟨29, by decide⟩ = [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_29_29
  · have hbe : b = ⟨31, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨29, by decide⟩ ⟨31, by decide⟩ = [⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_29_31
  · have hbe : b = ⟨33, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨29, by decide⟩ ⟨33, by decide⟩ = [⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_29_33
private lemma hU_even_a30 (b : Fin 34) (hab : 30 ≤ b.1) (hpar : (b.1 - 30) % 2 = 0) : checkPolyL3LinB 33 ⟨30, by decide⟩ b fL3Z gL3Z (lsEven ⟨30, by decide⟩ b) (fun J => kQU * qNum J ⟨30, by decide⟩ b + uNum ⟨30, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 34, 30 ≤ y.1 → (y.1 - 30) % 2 = 0 → y.1 ∈ [30, 32] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb
  · have hbe : b = ⟨30, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨30, by decide⟩ ⟨30, by decide⟩ = [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_30_30
  · have hbe : b = ⟨32, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨30, by decide⟩ ⟨32, by decide⟩ = [⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_30_32
private lemma hU_even_a31 (b : Fin 34) (hab : 31 ≤ b.1) (hpar : (b.1 - 31) % 2 = 0) : checkPolyL3LinB 33 ⟨31, by decide⟩ b fL3Z gL3Z (lsEven ⟨31, by decide⟩ b) (fun J => kQU * qNum J ⟨31, by decide⟩ b + uNum ⟨31, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 34, 31 ≤ y.1 → (y.1 - 31) % 2 = 0 → y.1 ∈ [31, 33] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb
  · have hbe : b = ⟨31, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨31, by decide⟩ ⟨31, by decide⟩ = [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_31_31
  · have hbe : b = ⟨33, by decide⟩ := Fin.ext hb
    rw [hbe, show lsEven ⟨31, by decide⟩ ⟨33, by decide⟩ = [⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_31_33
private lemma hU_even_a32 (b : Fin 34) (hab : 32 ≤ b.1) (hpar : (b.1 - 32) % 2 = 0) : checkPolyL3LinB 33 ⟨32, by decide⟩ b fL3Z gL3Z (lsEven ⟨32, by decide⟩ b) (fun J => kQU * qNum J ⟨32, by decide⟩ b + uNum ⟨32, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 34, 32 ≤ y.1 → (y.1 - 32) % 2 = 0 → y.1 ∈ [32] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  have hbe : b = ⟨32, by decide⟩ := Fin.ext hmem
  rw [hbe, show lsEven ⟨32, by decide⟩ ⟨32, by decide⟩ = [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_32_32
private lemma hU_even_a33 (b : Fin 34) (hab : 33 ≤ b.1) (hpar : (b.1 - 33) % 2 = 0) : checkPolyL3LinB 33 ⟨33, by decide⟩ b fL3Z gL3Z (lsEven ⟨33, by decide⟩ b) (fun J => kQU * qNum J ⟨33, by decide⟩ b + uNum ⟨33, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 34, 33 ≤ y.1 → (y.1 - 33) % 2 = 0 → y.1 ∈ [33] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  have hbe : b = ⟨33, by decide⟩ := Fin.ext hmem
  rw [hbe, show lsEven ⟨33, by decide⟩ ⟨33, by decide⟩ = [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩, ⟨16, by decide⟩, ⟨18, by decide⟩, ⟨20, by decide⟩, ⟨22, by decide⟩, ⟨24, by decide⟩, ⟨26, by decide⟩, ⟨28, by decide⟩, ⟨30, by decide⟩, ⟨32, by decide⟩] from by decide]; exact hPPT_even_33_33

private lemma hU_even_all (a b : Fin 34) (hab : a.1 ≤ b.1) :
    ∀ J2 : Fin 100, polyL3Rat 33 a.1 b.1 (L3_up_fac fL3Z a b) (L3_dn_fac gL3Z a b) (lsEven a b)
      (fun J => ((qNum J a b : ℚ) / (roundDen : ℚ)) + ((uNum a b J : ℚ) / (DU : ℚ))) J2 = 0 := by
  have hRDne : (roundDen : ℚ) ≠ 0 := (show (0 : ℚ) < (roundDen : ℚ) by exact_mod_cast hConst_pos.1).ne'
  have hDUne : (DU : ℚ) ≠ 0 := (show (0 : ℚ) < (DU : ℚ) by exact_mod_cast hConst_pos.2.2.2.1).ne'
  have hkQ : (kQU : ℚ) * (roundDen : ℚ) = (DU : ℚ) := by exact_mod_cast hConst_pos.2.2.2.2
  have hfun : (fun J : Fin 100 => ((qNum J a b : ℚ) / (roundDen : ℚ)) + ((uNum a b J : ℚ) / (DU : ℚ))) =
      (fun J : Fin 100 => ((kQU * qNum J a b + uNum a b J : ℤ) : ℚ) / (DU : ℚ)) := by
    have hKne : (kQU : ℚ) ≠ 0 := fun h => hDUne (by rw [← hkQ, h, zero_mul])
    funext J; rw [← hkQ]; push_cast; field_simp [hRDne, hKne]
  rw [hfun]
  by_cases hpar : (b.1 - a.1) % 2 = 0
  · have hchk : checkPolyL3LinB 33 a b fL3Z gL3Z (lsEven a b)
        (fun J => kQU * qNum J a b + uNum a b J) = true := by
      have hmem := mem_finN a; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha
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
    exact polyL3Rat_eq_zero_of_linB a b fL3Z gL3Z (lsEven a b) (DU : ℚ) hDUne _ (fun J hnv => by rw [hQ_suppZ J a b hnv, hU_suppZ a b J hnv]; simp) hchk
  · intro J2
    have hls : lsEven a b = [] := by unfold lsEven; rw [if_neg (fun h => hpar h.2)]
    have hq0 : qNum J2 a b = 0 := hQ_par_all J2 a b (by omega)
    have hu0 : uNum a b J2 = 0 := by
      have hidx : allFin (fun x : Fin 34 => allFin (fun y : Fin 34 =>
        if decide (x.1 ≤ y.1 ∧ (y.1 - x.1) % 2 ≠ 0) then !decide (0 ≤ (uIdxArr.getD x.1 []).getD y.1 (-1)) else true)) = true := by decide
      have h1 := allFin_true (allFin_true hidx a) b
      rw [if_pos (by simp [hab, hpar])] at h1; simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h1
      unfold uNum; rw [if_neg h1]
    rw [hls]; simp [polyL3Rat, hq0, hu0]

private lemma hU_odd_a0 (b : Fin 34) (hab : 0 ≤ b.1) (hpar : (b.1 - 0) % 2 = 0) : checkPolyL3LinB 33 ⟨0, by decide⟩ b fL3Z gL3Z (lsOdd ⟨0, by decide⟩ b) (fun J => kQU * qNum J ⟨0, by decide⟩ b - uNum ⟨0, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 34, 0 ≤ y.1 → (y.1 - 0) % 2 = 0 → y.1 ∈ [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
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
private lemma hU_odd_a1 (b : Fin 34) (hab : 1 ≤ b.1) (hpar : (b.1 - 1) % 2 = 0) : checkPolyL3LinB 33 ⟨1, by decide⟩ b fL3Z gL3Z (lsOdd ⟨1, by decide⟩ b) (fun J => kQU * qNum J ⟨1, by decide⟩ b - uNum ⟨1, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 34, 1 ≤ y.1 → (y.1 - 1) % 2 = 0 → y.1 ∈ [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33] := by decide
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
private lemma hU_odd_a2 (b : Fin 34) (hab : 2 ≤ b.1) (hpar : (b.1 - 2) % 2 = 0) : checkPolyL3LinB 33 ⟨2, by decide⟩ b fL3Z gL3Z (lsOdd ⟨2, by decide⟩ b) (fun J => kQU * qNum J ⟨2, by decide⟩ b - uNum ⟨2, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 34, 2 ≤ y.1 → (y.1 - 2) % 2 = 0 → y.1 ∈ [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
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
private lemma hU_odd_a3 (b : Fin 34) (hab : 3 ≤ b.1) (hpar : (b.1 - 3) % 2 = 0) : checkPolyL3LinB 33 ⟨3, by decide⟩ b fL3Z gL3Z (lsOdd ⟨3, by decide⟩ b) (fun J => kQU * qNum J ⟨3, by decide⟩ b - uNum ⟨3, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 34, 3 ≤ y.1 → (y.1 - 3) % 2 = 0 → y.1 ∈ [3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33] := by decide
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
private lemma hU_odd_a4 (b : Fin 34) (hab : 4 ≤ b.1) (hpar : (b.1 - 4) % 2 = 0) : checkPolyL3LinB 33 ⟨4, by decide⟩ b fL3Z gL3Z (lsOdd ⟨4, by decide⟩ b) (fun J => kQU * qNum J ⟨4, by decide⟩ b - uNum ⟨4, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 34, 4 ≤ y.1 → (y.1 - 4) % 2 = 0 → y.1 ∈ [4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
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
private lemma hU_odd_a5 (b : Fin 34) (hab : 5 ≤ b.1) (hpar : (b.1 - 5) % 2 = 0) : checkPolyL3LinB 33 ⟨5, by decide⟩ b fL3Z gL3Z (lsOdd ⟨5, by decide⟩ b) (fun J => kQU * qNum J ⟨5, by decide⟩ b - uNum ⟨5, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 34, 5 ≤ y.1 → (y.1 - 5) % 2 = 0 → y.1 ∈ [5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33] := by decide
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
private lemma hU_odd_a6 (b : Fin 34) (hab : 6 ≤ b.1) (hpar : (b.1 - 6) % 2 = 0) : checkPolyL3LinB 33 ⟨6, by decide⟩ b fL3Z gL3Z (lsOdd ⟨6, by decide⟩ b) (fun J => kQU * qNum J ⟨6, by decide⟩ b - uNum ⟨6, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 34, 6 ≤ y.1 → (y.1 - 6) % 2 = 0 → y.1 ∈ [6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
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
private lemma hU_odd_a7 (b : Fin 34) (hab : 7 ≤ b.1) (hpar : (b.1 - 7) % 2 = 0) : checkPolyL3LinB 33 ⟨7, by decide⟩ b fL3Z gL3Z (lsOdd ⟨7, by decide⟩ b) (fun J => kQU * qNum J ⟨7, by decide⟩ b - uNum ⟨7, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 34, 7 ≤ y.1 → (y.1 - 7) % 2 = 0 → y.1 ∈ [7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33] := by decide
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
private lemma hU_odd_a8 (b : Fin 34) (hab : 8 ≤ b.1) (hpar : (b.1 - 8) % 2 = 0) : checkPolyL3LinB 33 ⟨8, by decide⟩ b fL3Z gL3Z (lsOdd ⟨8, by decide⟩ b) (fun J => kQU * qNum J ⟨8, by decide⟩ b - uNum ⟨8, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 34, 8 ≤ y.1 → (y.1 - 8) % 2 = 0 → y.1 ∈ [8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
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
private lemma hU_odd_a9 (b : Fin 34) (hab : 9 ≤ b.1) (hpar : (b.1 - 9) % 2 = 0) : checkPolyL3LinB 33 ⟨9, by decide⟩ b fL3Z gL3Z (lsOdd ⟨9, by decide⟩ b) (fun J => kQU * qNum J ⟨9, by decide⟩ b - uNum ⟨9, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 34, 9 ≤ y.1 → (y.1 - 9) % 2 = 0 → y.1 ∈ [9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33] := by decide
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
private lemma hU_odd_a10 (b : Fin 34) (hab : 10 ≤ b.1) (hpar : (b.1 - 10) % 2 = 0) : checkPolyL3LinB 33 ⟨10, by decide⟩ b fL3Z gL3Z (lsOdd ⟨10, by decide⟩ b) (fun J => kQU * qNum J ⟨10, by decide⟩ b - uNum ⟨10, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 34, 10 ≤ y.1 → (y.1 - 10) % 2 = 0 → y.1 ∈ [10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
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
private lemma hU_odd_a11 (b : Fin 34) (hab : 11 ≤ b.1) (hpar : (b.1 - 11) % 2 = 0) : checkPolyL3LinB 33 ⟨11, by decide⟩ b fL3Z gL3Z (lsOdd ⟨11, by decide⟩ b) (fun J => kQU * qNum J ⟨11, by decide⟩ b - uNum ⟨11, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 34, 11 ≤ y.1 → (y.1 - 11) % 2 = 0 → y.1 ∈ [11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33] := by decide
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
private lemma hU_odd_a12 (b : Fin 34) (hab : 12 ≤ b.1) (hpar : (b.1 - 12) % 2 = 0) : checkPolyL3LinB 33 ⟨12, by decide⟩ b fL3Z gL3Z (lsOdd ⟨12, by decide⟩ b) (fun J => kQU * qNum J ⟨12, by decide⟩ b - uNum ⟨12, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 34, 12 ≤ y.1 → (y.1 - 12) % 2 = 0 → y.1 ∈ [12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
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
private lemma hU_odd_a13 (b : Fin 34) (hab : 13 ≤ b.1) (hpar : (b.1 - 13) % 2 = 0) : checkPolyL3LinB 33 ⟨13, by decide⟩ b fL3Z gL3Z (lsOdd ⟨13, by decide⟩ b) (fun J => kQU * qNum J ⟨13, by decide⟩ b - uNum ⟨13, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 34, 13 ≤ y.1 → (y.1 - 13) % 2 = 0 → y.1 ∈ [13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33] := by decide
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
private lemma hU_odd_a14 (b : Fin 34) (hab : 14 ≤ b.1) (hpar : (b.1 - 14) % 2 = 0) : checkPolyL3LinB 33 ⟨14, by decide⟩ b fL3Z gL3Z (lsOdd ⟨14, by decide⟩ b) (fun J => kQU * qNum J ⟨14, by decide⟩ b - uNum ⟨14, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 34, 14 ≤ y.1 → (y.1 - 14) % 2 = 0 → y.1 ∈ [14, 16, 18, 20, 22, 24, 26, 28, 30, 32] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb | hb | hb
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
private lemma hU_odd_a15 (b : Fin 34) (hab : 15 ≤ b.1) (hpar : (b.1 - 15) % 2 = 0) : checkPolyL3LinB 33 ⟨15, by decide⟩ b fL3Z gL3Z (lsOdd ⟨15, by decide⟩ b) (fun J => kQU * qNum J ⟨15, by decide⟩ b - uNum ⟨15, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 34, 15 ≤ y.1 → (y.1 - 15) % 2 = 0 → y.1 ∈ [15, 17, 19, 21, 23, 25, 27, 29, 31, 33] := by decide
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
private lemma hU_odd_a16 (b : Fin 34) (hab : 16 ≤ b.1) (hpar : (b.1 - 16) % 2 = 0) : checkPolyL3LinB 33 ⟨16, by decide⟩ b fL3Z gL3Z (lsOdd ⟨16, by decide⟩ b) (fun J => kQU * qNum J ⟨16, by decide⟩ b - uNum ⟨16, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 34, 16 ≤ y.1 → (y.1 - 16) % 2 = 0 → y.1 ∈ [16, 18, 20, 22, 24, 26, 28, 30, 32] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb | hb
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
private lemma hU_odd_a17 (b : Fin 34) (hab : 17 ≤ b.1) (hpar : (b.1 - 17) % 2 = 0) : checkPolyL3LinB 33 ⟨17, by decide⟩ b fL3Z gL3Z (lsOdd ⟨17, by decide⟩ b) (fun J => kQU * qNum J ⟨17, by decide⟩ b - uNum ⟨17, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 34, 17 ≤ y.1 → (y.1 - 17) % 2 = 0 → y.1 ∈ [17, 19, 21, 23, 25, 27, 29, 31, 33] := by decide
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
private lemma hU_odd_a18 (b : Fin 34) (hab : 18 ≤ b.1) (hpar : (b.1 - 18) % 2 = 0) : checkPolyL3LinB 33 ⟨18, by decide⟩ b fL3Z gL3Z (lsOdd ⟨18, by decide⟩ b) (fun J => kQU * qNum J ⟨18, by decide⟩ b - uNum ⟨18, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 34, 18 ≤ y.1 → (y.1 - 18) % 2 = 0 → y.1 ∈ [18, 20, 22, 24, 26, 28, 30, 32] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb | hb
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
private lemma hU_odd_a19 (b : Fin 34) (hab : 19 ≤ b.1) (hpar : (b.1 - 19) % 2 = 0) : checkPolyL3LinB 33 ⟨19, by decide⟩ b fL3Z gL3Z (lsOdd ⟨19, by decide⟩ b) (fun J => kQU * qNum J ⟨19, by decide⟩ b - uNum ⟨19, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 34, 19 ≤ y.1 → (y.1 - 19) % 2 = 0 → y.1 ∈ [19, 21, 23, 25, 27, 29, 31, 33] := by decide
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
private lemma hU_odd_a20 (b : Fin 34) (hab : 20 ≤ b.1) (hpar : (b.1 - 20) % 2 = 0) : checkPolyL3LinB 33 ⟨20, by decide⟩ b fL3Z gL3Z (lsOdd ⟨20, by decide⟩ b) (fun J => kQU * qNum J ⟨20, by decide⟩ b - uNum ⟨20, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 34, 20 ≤ y.1 → (y.1 - 20) % 2 = 0 → y.1 ∈ [20, 22, 24, 26, 28, 30, 32] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb | hb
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
private lemma hU_odd_a21 (b : Fin 34) (hab : 21 ≤ b.1) (hpar : (b.1 - 21) % 2 = 0) : checkPolyL3LinB 33 ⟨21, by decide⟩ b fL3Z gL3Z (lsOdd ⟨21, by decide⟩ b) (fun J => kQU * qNum J ⟨21, by decide⟩ b - uNum ⟨21, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 34, 21 ≤ y.1 → (y.1 - 21) % 2 = 0 → y.1 ∈ [21, 23, 25, 27, 29, 31, 33] := by decide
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
private lemma hU_odd_a22 (b : Fin 34) (hab : 22 ≤ b.1) (hpar : (b.1 - 22) % 2 = 0) : checkPolyL3LinB 33 ⟨22, by decide⟩ b fL3Z gL3Z (lsOdd ⟨22, by decide⟩ b) (fun J => kQU * qNum J ⟨22, by decide⟩ b - uNum ⟨22, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 34, 22 ≤ y.1 → (y.1 - 22) % 2 = 0 → y.1 ∈ [22, 24, 26, 28, 30, 32] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb | hb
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
private lemma hU_odd_a23 (b : Fin 34) (hab : 23 ≤ b.1) (hpar : (b.1 - 23) % 2 = 0) : checkPolyL3LinB 33 ⟨23, by decide⟩ b fL3Z gL3Z (lsOdd ⟨23, by decide⟩ b) (fun J => kQU * qNum J ⟨23, by decide⟩ b - uNum ⟨23, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 34, 23 ≤ y.1 → (y.1 - 23) % 2 = 0 → y.1 ∈ [23, 25, 27, 29, 31, 33] := by decide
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
private lemma hU_odd_a24 (b : Fin 34) (hab : 24 ≤ b.1) (hpar : (b.1 - 24) % 2 = 0) : checkPolyL3LinB 33 ⟨24, by decide⟩ b fL3Z gL3Z (lsOdd ⟨24, by decide⟩ b) (fun J => kQU * qNum J ⟨24, by decide⟩ b - uNum ⟨24, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 34, 24 ≤ y.1 → (y.1 - 24) % 2 = 0 → y.1 ∈ [24, 26, 28, 30, 32] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb | hb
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
private lemma hU_odd_a25 (b : Fin 34) (hab : 25 ≤ b.1) (hpar : (b.1 - 25) % 2 = 0) : checkPolyL3LinB 33 ⟨25, by decide⟩ b fL3Z gL3Z (lsOdd ⟨25, by decide⟩ b) (fun J => kQU * qNum J ⟨25, by decide⟩ b - uNum ⟨25, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 34, 25 ≤ y.1 → (y.1 - 25) % 2 = 0 → y.1 ∈ [25, 27, 29, 31, 33] := by decide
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
private lemma hU_odd_a26 (b : Fin 34) (hab : 26 ≤ b.1) (hpar : (b.1 - 26) % 2 = 0) : checkPolyL3LinB 33 ⟨26, by decide⟩ b fL3Z gL3Z (lsOdd ⟨26, by decide⟩ b) (fun J => kQU * qNum J ⟨26, by decide⟩ b - uNum ⟨26, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 34, 26 ≤ y.1 → (y.1 - 26) % 2 = 0 → y.1 ∈ [26, 28, 30, 32] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb | hb
  · have hbe : b = ⟨26, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨26, by decide⟩ ⟨26, by decide⟩ = [⟨1, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_26_26
  · have hbe : b = ⟨28, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨26, by decide⟩ ⟨28, by decide⟩ = [⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_26_28
  · have hbe : b = ⟨30, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨26, by decide⟩ ⟨30, by decide⟩ = [⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_26_30
  · have hbe : b = ⟨32, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨26, by decide⟩ ⟨32, by decide⟩ = [⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_26_32
private lemma hU_odd_a27 (b : Fin 34) (hab : 27 ≤ b.1) (hpar : (b.1 - 27) % 2 = 0) : checkPolyL3LinB 33 ⟨27, by decide⟩ b fL3Z gL3Z (lsOdd ⟨27, by decide⟩ b) (fun J => kQU * qNum J ⟨27, by decide⟩ b - uNum ⟨27, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 34, 27 ≤ y.1 → (y.1 - 27) % 2 = 0 → y.1 ∈ [27, 29, 31, 33] := by decide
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
private lemma hU_odd_a28 (b : Fin 34) (hab : 28 ≤ b.1) (hpar : (b.1 - 28) % 2 = 0) : checkPolyL3LinB 33 ⟨28, by decide⟩ b fL3Z gL3Z (lsOdd ⟨28, by decide⟩ b) (fun J => kQU * qNum J ⟨28, by decide⟩ b - uNum ⟨28, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 34, 28 ≤ y.1 → (y.1 - 28) % 2 = 0 → y.1 ∈ [28, 30, 32] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb
  · have hbe : b = ⟨28, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨28, by decide⟩ ⟨28, by decide⟩ = [⟨1, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_28_28
  · have hbe : b = ⟨30, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨28, by decide⟩ ⟨30, by decide⟩ = [⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_28_30
  · have hbe : b = ⟨32, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨28, by decide⟩ ⟨32, by decide⟩ = [⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_28_32
private lemma hU_odd_a29 (b : Fin 34) (hab : 29 ≤ b.1) (hpar : (b.1 - 29) % 2 = 0) : checkPolyL3LinB 33 ⟨29, by decide⟩ b fL3Z gL3Z (lsOdd ⟨29, by decide⟩ b) (fun J => kQU * qNum J ⟨29, by decide⟩ b - uNum ⟨29, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 34, 29 ≤ y.1 → (y.1 - 29) % 2 = 0 → y.1 ∈ [29, 31, 33] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb | hb
  · have hbe : b = ⟨29, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨29, by decide⟩ ⟨29, by decide⟩ = [⟨1, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_29_29
  · have hbe : b = ⟨31, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨29, by decide⟩ ⟨31, by decide⟩ = [⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_29_31
  · have hbe : b = ⟨33, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨29, by decide⟩ ⟨33, by decide⟩ = [⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_29_33
private lemma hU_odd_a30 (b : Fin 34) (hab : 30 ≤ b.1) (hpar : (b.1 - 30) % 2 = 0) : checkPolyL3LinB 33 ⟨30, by decide⟩ b fL3Z gL3Z (lsOdd ⟨30, by decide⟩ b) (fun J => kQU * qNum J ⟨30, by decide⟩ b - uNum ⟨30, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 34, 30 ≤ y.1 → (y.1 - 30) % 2 = 0 → y.1 ∈ [30, 32] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb
  · have hbe : b = ⟨30, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨30, by decide⟩ ⟨30, by decide⟩ = [⟨1, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_30_30
  · have hbe : b = ⟨32, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨30, by decide⟩ ⟨32, by decide⟩ = [⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_30_32
private lemma hU_odd_a31 (b : Fin 34) (hab : 31 ≤ b.1) (hpar : (b.1 - 31) % 2 = 0) : checkPolyL3LinB 33 ⟨31, by decide⟩ b fL3Z gL3Z (lsOdd ⟨31, by decide⟩ b) (fun J => kQU * qNum J ⟨31, by decide⟩ b - uNum ⟨31, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 34, 31 ≤ y.1 → (y.1 - 31) % 2 = 0 → y.1 ∈ [31, 33] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hb | hb
  · have hbe : b = ⟨31, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨31, by decide⟩ ⟨31, by decide⟩ = [⟨1, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_31_31
  · have hbe : b = ⟨33, by decide⟩ := Fin.ext hb
    rw [hbe, show lsOdd ⟨31, by decide⟩ ⟨33, by decide⟩ = [⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_31_33
private lemma hU_odd_a32 (b : Fin 34) (hab : 32 ≤ b.1) (hpar : (b.1 - 32) % 2 = 0) : checkPolyL3LinB 33 ⟨32, by decide⟩ b fL3Z gL3Z (lsOdd ⟨32, by decide⟩ b) (fun J => kQU * qNum J ⟨32, by decide⟩ b - uNum ⟨32, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 34, 32 ≤ y.1 → (y.1 - 32) % 2 = 0 → y.1 ∈ [32] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  have hbe : b = ⟨32, by decide⟩ := Fin.ext hmem
  rw [hbe, show lsOdd ⟨32, by decide⟩ ⟨32, by decide⟩ = [⟨1, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_32_32
private lemma hU_odd_a33 (b : Fin 34) (hab : 33 ≤ b.1) (hpar : (b.1 - 33) % 2 = 0) : checkPolyL3LinB 33 ⟨33, by decide⟩ b fL3Z gL3Z (lsOdd ⟨33, by decide⟩ b) (fun J => kQU * qNum J ⟨33, by decide⟩ b - uNum ⟨33, by decide⟩ b J) = true := by
  have hmemB : ∀ y : Fin 34, 33 ≤ y.1 → (y.1 - 33) % 2 = 0 → y.1 ∈ [33] := by decide
  have hmem := hmemB b hab hpar; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  have hbe : b = ⟨33, by decide⟩ := Fin.ext hmem
  rw [hbe, show lsOdd ⟨33, by decide⟩ ⟨33, by decide⟩ = [⟨1, by decide⟩, ⟨3, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩, ⟨13, by decide⟩, ⟨15, by decide⟩, ⟨17, by decide⟩, ⟨19, by decide⟩, ⟨21, by decide⟩, ⟨23, by decide⟩, ⟨25, by decide⟩, ⟨27, by decide⟩, ⟨29, by decide⟩, ⟨31, by decide⟩, ⟨33, by decide⟩] from by decide]; exact hPPT_odd_33_33

private lemma hU_odd_all (a b : Fin 34) (hab : a.1 ≤ b.1) :
    ∀ J2 : Fin 100, polyL3Rat 33 a.1 b.1 (L3_up_fac fL3Z a b) (L3_dn_fac gL3Z a b) (lsOdd a b)
      (fun J => ((qNum J a b : ℚ) / (roundDen : ℚ)) - ((uNum a b J : ℚ) / (DU : ℚ))) J2 = 0 := by
  have hRDne : (roundDen : ℚ) ≠ 0 := (show (0 : ℚ) < (roundDen : ℚ) by exact_mod_cast hConst_pos.1).ne'
  have hDUne : (DU : ℚ) ≠ 0 := (show (0 : ℚ) < (DU : ℚ) by exact_mod_cast hConst_pos.2.2.2.1).ne'
  have hkQ : (kQU : ℚ) * (roundDen : ℚ) = (DU : ℚ) := by exact_mod_cast hConst_pos.2.2.2.2
  have hfun : (fun J : Fin 100 => ((qNum J a b : ℚ) / (roundDen : ℚ)) - ((uNum a b J : ℚ) / (DU : ℚ))) =
      (fun J : Fin 100 => ((kQU * qNum J a b - uNum a b J : ℤ) : ℚ) / (DU : ℚ)) := by
    have hKne : (kQU : ℚ) ≠ 0 := fun h => hDUne (by rw [← hkQ, h, zero_mul])
    funext J; rw [← hkQ]; push_cast; field_simp [hRDne, hKne]
  rw [hfun]
  by_cases hpar : (b.1 - a.1) % 2 = 0
  · have hchk : checkPolyL3LinB 33 a b fL3Z gL3Z (lsOdd a b)
        (fun J => kQU * qNum J a b - uNum a b J) = true := by
      have hmem := mem_finN a; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha | ha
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
    exact polyL3Rat_eq_zero_of_linB a b fL3Z gL3Z (lsOdd a b) (DU : ℚ) hDUne _ (fun J hnv => by rw [hQ_suppZ J a b hnv, hU_suppZ a b J hnv]; simp) hchk
  · intro J2
    have hls : lsOdd a b = [] := by unfold lsOdd; rw [if_neg (fun h => hpar h.2)]
    have hq0 : qNum J2 a b = 0 := hQ_par_all J2 a b (by omega)
    have hu0 : uNum a b J2 = 0 := by
      have hidx : allFin (fun x : Fin 34 => allFin (fun y : Fin 34 =>
        if decide (x.1 ≤ y.1 ∧ (y.1 - x.1) % 2 ≠ 0) then !decide (0 ≤ (uIdxArr.getD x.1 []).getD y.1 (-1)) else true)) = true := by decide
      have h1 := allFin_true (allFin_true hidx a) b
      rw [if_pos (by simp [hab, hpar])] at h1; simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h1
      unfold uNum; rw [if_neg h1]
    rw [hls]; simp [polyL3Rat, hq0, hu0]

private lemma hQ_psd_all (J2 : Fin 100) (hpar : J2.1 % 2 = 1) :
    ∀ x : Fin 34 → ℝ, 0 ≤ ∑ a : Fin 34, ∑ b : Fin 34, x a * (((qNum J2 a b : ℚ) / (roundDen : ℚ) : ℚ) : ℝ) * x b := by
  apply quadForm_nonneg_of_parity_split
  · intro r c hne; rw [hQ_par_all J2 r c hne]; simp
  ·
    have hmem := mem_valid_J2 J2 hpar
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ
    · have hEq : J2 = ⟨1, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_1_even
    · have hEq : J2 = ⟨3, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_3_even
    · have hEq : J2 = ⟨5, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_5_even
    · have hEq : J2 = ⟨7, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_7_even
    · have hEq : J2 = ⟨9, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_9_even
    · have hEq : J2 = ⟨11, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_11_even
    · have hEq : J2 = ⟨13, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_13_even
    · have hEq : J2 = ⟨15, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_15_even
    · have hEq : J2 = ⟨17, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_17_even
    · have hEq : J2 = ⟨19, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_19_even
    · have hEq : J2 = ⟨21, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_21_even
    · have hEq : J2 = ⟨23, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_23_even
    · have hEq : J2 = ⟨25, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_25_even
    · have hEq : J2 = ⟨27, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_27_even
    · have hEq : J2 = ⟨29, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_29_even
    · have hEq : J2 = ⟨31, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_31_even
    · have hEq : J2 = ⟨33, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_33_even
    · have hEq : J2 = ⟨35, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_35_even
    · have hEq : J2 = ⟨37, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_37_even
    · have hEq : J2 = ⟨39, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_39_even
    · have hEq : J2 = ⟨41, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_41_even
    · have hEq : J2 = ⟨43, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_43_even
    · have hEq : J2 = ⟨45, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_45_even
    · have hEq : J2 = ⟨47, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_47_even
    · have hEq : J2 = ⟨49, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_49_even
    · have hEq : J2 = ⟨51, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_51_even
    · have hEq : J2 = ⟨53, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_53_even
    · have hEq : J2 = ⟨55, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_55_even
    · have hEq : J2 = ⟨57, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_57_even
    · have hEq : J2 = ⟨59, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_59_even
    · have hEq : J2 = ⟨61, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_61_even
    · have hEq : J2 = ⟨63, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_63_even
    · have hEq : J2 = ⟨65, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_65_even
    · have hEq : J2 = ⟨67, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_67_even
    · have hEq : J2 = ⟨69, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_69_even
    · have hEq : J2 = ⟨71, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_71_even
    · have hEq : J2 = ⟨73, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_73_even
    · have hEq : J2 = ⟨75, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_75_even
    · have hEq : J2 = ⟨77, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_77_even
    · have hEq : J2 = ⟨79, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_79_even
    · have hEq : J2 = ⟨81, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_81_even
    · have hEq : J2 = ⟨83, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_83_even
    · have hEq : J2 = ⟨85, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_85_even
    · have hEq : J2 = ⟨87, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_87_even
    · have hEq : J2 = ⟨89, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_89_even
    · have hEq : J2 = ⟨91, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_91_even
    · have hEq : J2 = ⟨93, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_93_even
    · have hEq : J2 = ⟨95, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_95_even
    · have hEq : J2 = ⟨97, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_97_even
    · have hEq : J2 = ⟨99, by decide⟩ := Fin.ext hJ
      rw [hEq]
      have h0_raw : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 => if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) then matAt 99 qMat49 r c == 0 else true)) = true := by decide
      have h0 : allFin (fun r : Fin 34 => allFin (fun c : Fin 34 => if decide (r.1 % 2 = 0 ∧ c.1 % 2 = 0) then qNum ⟨99, by decide⟩ r c == 0 else true)) = true := by have hq : qNum ⟨99, by decide⟩ = matAt 99 qMat49 := rfl; rw [hq]; exact h0_raw
      intro x; refine Finset.sum_nonneg (fun r _ => Finset.sum_nonneg (fun c _ => ?_))
      by_cases hp : r.1 % 2 = 0 ∧ c.1 % 2 = 0
      · have h1 := allFin_true (allFin_true h0 r) c; rw [if_pos (by simp [hp])] at h1; rw [if_pos hp, beq_iff_eq.mp h1]; simp
      · simp [hp]
  ·
    have hmem := mem_valid_J2 J2 hpar
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ
    · have hEq : J2 = ⟨1, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_1_odd
    · have hEq : J2 = ⟨3, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_3_odd
    · have hEq : J2 = ⟨5, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_5_odd
    · have hEq : J2 = ⟨7, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_7_odd
    · have hEq : J2 = ⟨9, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_9_odd
    · have hEq : J2 = ⟨11, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_11_odd
    · have hEq : J2 = ⟨13, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_13_odd
    · have hEq : J2 = ⟨15, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_15_odd
    · have hEq : J2 = ⟨17, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_17_odd
    · have hEq : J2 = ⟨19, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_19_odd
    · have hEq : J2 = ⟨21, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_21_odd
    · have hEq : J2 = ⟨23, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_23_odd
    · have hEq : J2 = ⟨25, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_25_odd
    · have hEq : J2 = ⟨27, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_27_odd
    · have hEq : J2 = ⟨29, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_29_odd
    · have hEq : J2 = ⟨31, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_31_odd
    · have hEq : J2 = ⟨33, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_33_odd
    · have hEq : J2 = ⟨35, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_35_odd
    · have hEq : J2 = ⟨37, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_37_odd
    · have hEq : J2 = ⟨39, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_39_odd
    · have hEq : J2 = ⟨41, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_41_odd
    · have hEq : J2 = ⟨43, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_43_odd
    · have hEq : J2 = ⟨45, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_45_odd
    · have hEq : J2 = ⟨47, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_47_odd
    · have hEq : J2 = ⟨49, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_49_odd
    · have hEq : J2 = ⟨51, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_51_odd
    · have hEq : J2 = ⟨53, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_53_odd
    · have hEq : J2 = ⟨55, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_55_odd
    · have hEq : J2 = ⟨57, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_57_odd
    · have hEq : J2 = ⟨59, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_59_odd
    · have hEq : J2 = ⟨61, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_61_odd
    · have hEq : J2 = ⟨63, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_63_odd
    · have hEq : J2 = ⟨65, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_65_odd
    · have hEq : J2 = ⟨67, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_67_odd
    · have hEq : J2 = ⟨69, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_69_odd
    · have hEq : J2 = ⟨71, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_71_odd
    · have hEq : J2 = ⟨73, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_73_odd
    · have hEq : J2 = ⟨75, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_75_odd
    · have hEq : J2 = ⟨77, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_77_odd
    · have hEq : J2 = ⟨79, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_79_odd
    · have hEq : J2 = ⟨81, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_81_odd
    · have hEq : J2 = ⟨83, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_83_odd
    · have hEq : J2 = ⟨85, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_85_odd
    · have hEq : J2 = ⟨87, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_87_odd
    · have hEq : J2 = ⟨89, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_89_odd
    · have hEq : J2 = ⟨91, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_91_odd
    · have hEq : J2 = ⟨93, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_93_odd
    · have hEq : J2 = ⟨95, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_95_odd
    · have hEq : J2 = ⟨97, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_97_odd
    · have hEq : J2 = ⟨99, by decide⟩ := Fin.ext hJ
      rw [hEq]
      exact hQ_psd_99_odd

private lemma hSJ_psd_all (J2 : Fin 100) (hpar : J2.1 % 2 = 1) :
    ∀ x : Fin 34 → ℝ, 0 ≤ ∑ r : Fin 34, ∑ c : Fin 34, x r * (((sjNum J2 r c : ℚ) / (sjDen J2 : ℚ) : ℚ) : ℝ) * x c := by
  have hmem := mem_valid_J2 J2 hpar
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ
  · have hEq : J2 = ⟨1, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_1
  · have hEq : J2 = ⟨3, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_3
  · have hEq : J2 = ⟨5, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_5
  · have hEq : J2 = ⟨7, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_7
  · have hEq : J2 = ⟨9, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_9
  · have hEq : J2 = ⟨11, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_11
  · have hEq : J2 = ⟨13, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_13
  · have hEq : J2 = ⟨15, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_15
  · have hEq : J2 = ⟨17, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_17
  · have hEq : J2 = ⟨19, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_19
  · have hEq : J2 = ⟨21, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_21
  · have hEq : J2 = ⟨23, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_23
  · have hEq : J2 = ⟨25, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_25
  · have hEq : J2 = ⟨27, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_27
  · have hEq : J2 = ⟨29, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_29
  · have hEq : J2 = ⟨31, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_31
  · have hEq : J2 = ⟨33, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_33
  · have hEq : J2 = ⟨35, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_35
  · have hEq : J2 = ⟨37, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_37
  · have hEq : J2 = ⟨39, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_39
  · have hEq : J2 = ⟨41, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_41
  · have hEq : J2 = ⟨43, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_43
  · have hEq : J2 = ⟨45, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_45
  · have hEq : J2 = ⟨47, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_47
  · have hEq : J2 = ⟨49, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_49
  · have hEq : J2 = ⟨51, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_51
  · have hEq : J2 = ⟨53, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_53
  · have hEq : J2 = ⟨55, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_55
  · have hEq : J2 = ⟨57, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_57
  · have hEq : J2 = ⟨59, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_59
  · have hEq : J2 = ⟨61, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_61
  · have hEq : J2 = ⟨63, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_63
  · have hEq : J2 = ⟨65, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_65
  · have hEq : J2 = ⟨67, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_67
  · have hEq : J2 = ⟨69, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_69
  · have hEq : J2 = ⟨71, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_71
  · have hEq : J2 = ⟨73, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_73
  · have hEq : J2 = ⟨75, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_75
  · have hEq : J2 = ⟨77, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_77
  · have hEq : J2 = ⟨79, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_79
  · have hEq : J2 = ⟨81, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_81
  · have hEq : J2 = ⟨83, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_83
  · have hEq : J2 = ⟨85, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_85
  · have hEq : J2 = ⟨87, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_87
  · have hEq : J2 = ⟨89, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_89
  · have hEq : J2 = ⟨91, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_91
  · have hEq : J2 = ⟨93, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_93
  · have hEq : J2 = ⟨95, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_95
  · have hEq : J2 = ⟨97, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_97
  · have hEq : J2 = ⟨99, by decide⟩ := Fin.ext hJ
    rw [hEq]
    exact hS_psd_99

/-- **Certified Milestone 3 Theorem**: No 3-error-correcting PI qubit code exists on `n = 33` qubits. -/
theorem no_pi_code_33 : ¬ piCodeExists 33 3 := by
  obtain ⟨hDF, hFsum, hFeig, hMdef, hMsq, hMF⟩ := scalarFM_of_checkB (n := 33) DF FInt hScalarFM_chk
  obtain ⟨hRD, hy0neg, hDW, hDU, _⟩ := hConst_pos
  obtain ⟨hmzaPos, hmza_eq⟩ := mza_eq_of_checkB (n := 33) DF roundDen mzaDen hDF hRD FInt lamNum mzaNum hMza_chk
  have hdDen_pos : ∀ J2 : Fin 100, J2.1 % 2 = 1 → 0 < dDen J2 := by
    intro J2 hpar; rcases s23Rp_of_checkB (n := 33) J2 (dDen J2) (dNum J2) (s23Den J2) (s23Num J2) (rpDen J2) (rpNum J2) (hS23Rp_all J2 hpar) with ⟨⟨h, _, _⟩, _⟩; exact h
  obtain ⟨hL3_up, hL3_dn⟩ := hL3_of_checkL3FacB (n := 33) dDen dNum hdDen_pos fL3Z gL3Z hL3Fac_chk
  have hRp_supp_all : ∀ (J2 : Fin 100) (a b : Fin 34), ¬ (IsValidPair3 33 J2.1 a.1 ∧ IsValidPair3 33 J2.1 b.1) →
      (rpNum J2 a b : ℚ) / (rpDen J2 : ℚ) = 0 := by
    intro J2 a b hnv
    by_cases hpar : J2.1 % 2 = 1
    · rcases s23Rp_of_checkB (n := 33) J2 (dDen J2) (dNum J2) (s23Den J2) (s23Num J2) (rpDen J2) (rpNum J2) (hS23Rp_all J2 hpar) with ⟨_, _, _, _, _, _, _, h, _⟩; exact h a b hnv
    · have h0 : rpNum J2 a b = 0 := by unfold rpNum; simp [hpar]
      rw [h0]; simp
  have hRp_zero_all : ∀ (J2 : Fin 100) (a b : Fin 34), J2.1 % 2 = 1 →
      ¬ (IsValidPair3 33 J2.1 a.1 ∧ IsValidPair3 33 J2.1 b.1) → rpNum J2 a b = 0 := by
    intro J2 a b hpar hnv
    have h1 := hRp_supp_all J2 a b hnv
    have hrpPos : (0 : ℚ) < (rpDen J2 : ℚ) := by rcases s23Rp_of_checkB (n := 33) J2 (dDen J2) (dNum J2) (s23Den J2) (s23Num J2) (rpDen J2) (rpNum J2) (hS23Rp_all J2 hpar) with ⟨⟨_, _, h⟩, _⟩; exact_mod_cast h
    have h0 : (rpNum J2 a b : ℚ) = 0 := (div_eq_zero_iff.mp h1).resolve_right hrpPos.ne'
    exact_mod_cast h0
  have hStat_all : ∀ (J2 : Fin 100), J2.1 % 2 = 1 →
      ∀ (r c : Fin 34), IsValidPair3 33 J2.1 r.1 → IsValidPair3 33 J2.1 c.1 →
        (33 - r.1) % 2 = 0 → (33 - c.1) % 2 = 0 →
        (sjNum J2 r c : ℚ) / (sjDen J2 : ℚ) =
          dualStatRHS 33 (fun J a b => (rpNum J a b : ℚ) / (rpDen J : ℚ))
            (dualCZ 33 ((y0Num : ℚ) / (roundDen : ℚ))
              (fun J a => (dNum J a : ℚ) / (dDen J : ℚ))
              (fun J a b => (rpNum J a b : ℚ) / (rpDen J : ℚ))
              (fun a b J => (wNum a b J : ℚ) / (DW : ℚ))
              (fun l a => (FInt l a : ℚ) / (DF : ℚ))
              (fun l a => (MIntOfF FInt l a : ℚ) / (DF : ℚ))
              (fun i => (lamNum i : ℚ) / (roundDen : ℚ))
              (fun a b J => (uNum a b J : ℚ) / (DU : ℚ))) J2 r c := by
    intro J2 hpar
    rcases s23Rp_of_checkB (n := 33) J2 (dDen J2) (dNum J2) (s23Den J2) (s23Num J2) (rpDen J2) (rpNum J2) (hS23Rp_all J2 hpar) with ⟨⟨hDD, _, hRpD⟩, _⟩
    let dQ : Fin 100 → Fin 34 → ℚ := fun J a => (dNum J a : ℚ) / (dDen J : ℚ)
    let RpQ : Fin 100 → Fin 34 → Fin 34 → ℚ := fun J a b => (rpNum J a b : ℚ) / (rpDen J : ℚ)
    let WQ : Fin 34 → Fin 34 → Fin 100 → ℚ := fun a b J => (wNum a b J : ℚ) / (DW : ℚ)
    let UQ : Fin 34 → Fin 34 → Fin 100 → ℚ := fun a b J => (uNum a b J : ℚ) / (DU : ℚ)
    let FQ : Fin 34 → Fin 34 → ℚ := fun l a => (FInt l a : ℚ) / (DF : ℚ)
    let MQ : Fin 34 → Fin 34 → ℚ := fun l a => (MIntOfF FInt l a : ℚ) / (DF : ℚ)
    let lamQ : Fin 102 → ℚ := fun i => (lamNum i : ℚ) / (roundDen : ℚ)
    have hmem := mem_valid_J2 J2 hpar
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ | hJ
    · have hEq : J2 = ⟨1, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 33) ⟨1, by decide⟩ y0Num roundDen (dDen ⟨1, by decide⟩) mzaDen DW DU (rpDen ⟨1, by decide⟩) (sjDen ⟨1, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_1.1 czMult_1.2.1 czMult_1.2.2.1 czMult_1.2.2.2.1 czMult_1.2.2.2.2.1 czMult_1.2.2.2.2.2 (dNum ⟨1, by decide⟩) mzaNum (rpNum ⟨1, by decide⟩) (fun a b => wNum a b ⟨1, by decide⟩) (fun a b => uNum a b ⟨1, by decide⟩) (sjNum ⟨1, by decide⟩) (fun a b => hRp_zero_all ⟨1, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_1
    · have hEq : J2 = ⟨3, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 33) ⟨3, by decide⟩ y0Num roundDen (dDen ⟨3, by decide⟩) mzaDen DW DU (rpDen ⟨3, by decide⟩) (sjDen ⟨3, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_3.1 czMult_3.2.1 czMult_3.2.2.1 czMult_3.2.2.2.1 czMult_3.2.2.2.2.1 czMult_3.2.2.2.2.2 (dNum ⟨3, by decide⟩) mzaNum (rpNum ⟨3, by decide⟩) (fun a b => wNum a b ⟨3, by decide⟩) (fun a b => uNum a b ⟨3, by decide⟩) (sjNum ⟨3, by decide⟩) (fun a b => hRp_zero_all ⟨3, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_3
    · have hEq : J2 = ⟨5, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 33) ⟨5, by decide⟩ y0Num roundDen (dDen ⟨5, by decide⟩) mzaDen DW DU (rpDen ⟨5, by decide⟩) (sjDen ⟨5, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_5.1 czMult_5.2.1 czMult_5.2.2.1 czMult_5.2.2.2.1 czMult_5.2.2.2.2.1 czMult_5.2.2.2.2.2 (dNum ⟨5, by decide⟩) mzaNum (rpNum ⟨5, by decide⟩) (fun a b => wNum a b ⟨5, by decide⟩) (fun a b => uNum a b ⟨5, by decide⟩) (sjNum ⟨5, by decide⟩) (fun a b => hRp_zero_all ⟨5, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_5
    · have hEq : J2 = ⟨7, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 33) ⟨7, by decide⟩ y0Num roundDen (dDen ⟨7, by decide⟩) mzaDen DW DU (rpDen ⟨7, by decide⟩) (sjDen ⟨7, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_7.1 czMult_7.2.1 czMult_7.2.2.1 czMult_7.2.2.2.1 czMult_7.2.2.2.2.1 czMult_7.2.2.2.2.2 (dNum ⟨7, by decide⟩) mzaNum (rpNum ⟨7, by decide⟩) (fun a b => wNum a b ⟨7, by decide⟩) (fun a b => uNum a b ⟨7, by decide⟩) (sjNum ⟨7, by decide⟩) (fun a b => hRp_zero_all ⟨7, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_7
    · have hEq : J2 = ⟨9, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 33) ⟨9, by decide⟩ y0Num roundDen (dDen ⟨9, by decide⟩) mzaDen DW DU (rpDen ⟨9, by decide⟩) (sjDen ⟨9, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_9.1 czMult_9.2.1 czMult_9.2.2.1 czMult_9.2.2.2.1 czMult_9.2.2.2.2.1 czMult_9.2.2.2.2.2 (dNum ⟨9, by decide⟩) mzaNum (rpNum ⟨9, by decide⟩) (fun a b => wNum a b ⟨9, by decide⟩) (fun a b => uNum a b ⟨9, by decide⟩) (sjNum ⟨9, by decide⟩) (fun a b => hRp_zero_all ⟨9, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_9
    · have hEq : J2 = ⟨11, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 33) ⟨11, by decide⟩ y0Num roundDen (dDen ⟨11, by decide⟩) mzaDen DW DU (rpDen ⟨11, by decide⟩) (sjDen ⟨11, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_11.1 czMult_11.2.1 czMult_11.2.2.1 czMult_11.2.2.2.1 czMult_11.2.2.2.2.1 czMult_11.2.2.2.2.2 (dNum ⟨11, by decide⟩) mzaNum (rpNum ⟨11, by decide⟩) (fun a b => wNum a b ⟨11, by decide⟩) (fun a b => uNum a b ⟨11, by decide⟩) (sjNum ⟨11, by decide⟩) (fun a b => hRp_zero_all ⟨11, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_11
    · have hEq : J2 = ⟨13, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 33) ⟨13, by decide⟩ y0Num roundDen (dDen ⟨13, by decide⟩) mzaDen DW DU (rpDen ⟨13, by decide⟩) (sjDen ⟨13, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_13.1 czMult_13.2.1 czMult_13.2.2.1 czMult_13.2.2.2.1 czMult_13.2.2.2.2.1 czMult_13.2.2.2.2.2 (dNum ⟨13, by decide⟩) mzaNum (rpNum ⟨13, by decide⟩) (fun a b => wNum a b ⟨13, by decide⟩) (fun a b => uNum a b ⟨13, by decide⟩) (sjNum ⟨13, by decide⟩) (fun a b => hRp_zero_all ⟨13, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_13
    · have hEq : J2 = ⟨15, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 33) ⟨15, by decide⟩ y0Num roundDen (dDen ⟨15, by decide⟩) mzaDen DW DU (rpDen ⟨15, by decide⟩) (sjDen ⟨15, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_15.1 czMult_15.2.1 czMult_15.2.2.1 czMult_15.2.2.2.1 czMult_15.2.2.2.2.1 czMult_15.2.2.2.2.2 (dNum ⟨15, by decide⟩) mzaNum (rpNum ⟨15, by decide⟩) (fun a b => wNum a b ⟨15, by decide⟩) (fun a b => uNum a b ⟨15, by decide⟩) (sjNum ⟨15, by decide⟩) (fun a b => hRp_zero_all ⟨15, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_15
    · have hEq : J2 = ⟨17, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 33) ⟨17, by decide⟩ y0Num roundDen (dDen ⟨17, by decide⟩) mzaDen DW DU (rpDen ⟨17, by decide⟩) (sjDen ⟨17, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_17.1 czMult_17.2.1 czMult_17.2.2.1 czMult_17.2.2.2.1 czMult_17.2.2.2.2.1 czMult_17.2.2.2.2.2 (dNum ⟨17, by decide⟩) mzaNum (rpNum ⟨17, by decide⟩) (fun a b => wNum a b ⟨17, by decide⟩) (fun a b => uNum a b ⟨17, by decide⟩) (sjNum ⟨17, by decide⟩) (fun a b => hRp_zero_all ⟨17, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_17
    · have hEq : J2 = ⟨19, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 33) ⟨19, by decide⟩ y0Num roundDen (dDen ⟨19, by decide⟩) mzaDen DW DU (rpDen ⟨19, by decide⟩) (sjDen ⟨19, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_19.1 czMult_19.2.1 czMult_19.2.2.1 czMult_19.2.2.2.1 czMult_19.2.2.2.2.1 czMult_19.2.2.2.2.2 (dNum ⟨19, by decide⟩) mzaNum (rpNum ⟨19, by decide⟩) (fun a b => wNum a b ⟨19, by decide⟩) (fun a b => uNum a b ⟨19, by decide⟩) (sjNum ⟨19, by decide⟩) (fun a b => hRp_zero_all ⟨19, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_19
    · have hEq : J2 = ⟨21, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 33) ⟨21, by decide⟩ y0Num roundDen (dDen ⟨21, by decide⟩) mzaDen DW DU (rpDen ⟨21, by decide⟩) (sjDen ⟨21, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_21.1 czMult_21.2.1 czMult_21.2.2.1 czMult_21.2.2.2.1 czMult_21.2.2.2.2.1 czMult_21.2.2.2.2.2 (dNum ⟨21, by decide⟩) mzaNum (rpNum ⟨21, by decide⟩) (fun a b => wNum a b ⟨21, by decide⟩) (fun a b => uNum a b ⟨21, by decide⟩) (sjNum ⟨21, by decide⟩) (fun a b => hRp_zero_all ⟨21, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_21
    · have hEq : J2 = ⟨23, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 33) ⟨23, by decide⟩ y0Num roundDen (dDen ⟨23, by decide⟩) mzaDen DW DU (rpDen ⟨23, by decide⟩) (sjDen ⟨23, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_23.1 czMult_23.2.1 czMult_23.2.2.1 czMult_23.2.2.2.1 czMult_23.2.2.2.2.1 czMult_23.2.2.2.2.2 (dNum ⟨23, by decide⟩) mzaNum (rpNum ⟨23, by decide⟩) (fun a b => wNum a b ⟨23, by decide⟩) (fun a b => uNum a b ⟨23, by decide⟩) (sjNum ⟨23, by decide⟩) (fun a b => hRp_zero_all ⟨23, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_23
    · have hEq : J2 = ⟨25, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 33) ⟨25, by decide⟩ y0Num roundDen (dDen ⟨25, by decide⟩) mzaDen DW DU (rpDen ⟨25, by decide⟩) (sjDen ⟨25, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_25.1 czMult_25.2.1 czMult_25.2.2.1 czMult_25.2.2.2.1 czMult_25.2.2.2.2.1 czMult_25.2.2.2.2.2 (dNum ⟨25, by decide⟩) mzaNum (rpNum ⟨25, by decide⟩) (fun a b => wNum a b ⟨25, by decide⟩) (fun a b => uNum a b ⟨25, by decide⟩) (sjNum ⟨25, by decide⟩) (fun a b => hRp_zero_all ⟨25, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_25
    · have hEq : J2 = ⟨27, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 33) ⟨27, by decide⟩ y0Num roundDen (dDen ⟨27, by decide⟩) mzaDen DW DU (rpDen ⟨27, by decide⟩) (sjDen ⟨27, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_27.1 czMult_27.2.1 czMult_27.2.2.1 czMult_27.2.2.2.1 czMult_27.2.2.2.2.1 czMult_27.2.2.2.2.2 (dNum ⟨27, by decide⟩) mzaNum (rpNum ⟨27, by decide⟩) (fun a b => wNum a b ⟨27, by decide⟩) (fun a b => uNum a b ⟨27, by decide⟩) (sjNum ⟨27, by decide⟩) (fun a b => hRp_zero_all ⟨27, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_27
    · have hEq : J2 = ⟨29, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 33) ⟨29, by decide⟩ y0Num roundDen (dDen ⟨29, by decide⟩) mzaDen DW DU (rpDen ⟨29, by decide⟩) (sjDen ⟨29, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_29.1 czMult_29.2.1 czMult_29.2.2.1 czMult_29.2.2.2.1 czMult_29.2.2.2.2.1 czMult_29.2.2.2.2.2 (dNum ⟨29, by decide⟩) mzaNum (rpNum ⟨29, by decide⟩) (fun a b => wNum a b ⟨29, by decide⟩) (fun a b => uNum a b ⟨29, by decide⟩) (sjNum ⟨29, by decide⟩) (fun a b => hRp_zero_all ⟨29, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_29
    · have hEq : J2 = ⟨31, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 33) ⟨31, by decide⟩ y0Num roundDen (dDen ⟨31, by decide⟩) mzaDen DW DU (rpDen ⟨31, by decide⟩) (sjDen ⟨31, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_31.1 czMult_31.2.1 czMult_31.2.2.1 czMult_31.2.2.2.1 czMult_31.2.2.2.2.1 czMult_31.2.2.2.2.2 (dNum ⟨31, by decide⟩) mzaNum (rpNum ⟨31, by decide⟩) (fun a b => wNum a b ⟨31, by decide⟩) (fun a b => uNum a b ⟨31, by decide⟩) (sjNum ⟨31, by decide⟩) (fun a b => hRp_zero_all ⟨31, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_31
    · have hEq : J2 = ⟨33, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 33) ⟨33, by decide⟩ y0Num roundDen (dDen ⟨33, by decide⟩) mzaDen DW DU (rpDen ⟨33, by decide⟩) (sjDen ⟨33, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_33.1 czMult_33.2.1 czMult_33.2.2.1 czMult_33.2.2.2.1 czMult_33.2.2.2.2.1 czMult_33.2.2.2.2.2 (dNum ⟨33, by decide⟩) mzaNum (rpNum ⟨33, by decide⟩) (fun a b => wNum a b ⟨33, by decide⟩) (fun a b => uNum a b ⟨33, by decide⟩) (sjNum ⟨33, by decide⟩) (fun a b => hRp_zero_all ⟨33, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_33
    · have hEq : J2 = ⟨35, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 33) ⟨35, by decide⟩ y0Num roundDen (dDen ⟨35, by decide⟩) mzaDen DW DU (rpDen ⟨35, by decide⟩) (sjDen ⟨35, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_35.1 czMult_35.2.1 czMult_35.2.2.1 czMult_35.2.2.2.1 czMult_35.2.2.2.2.1 czMult_35.2.2.2.2.2 (dNum ⟨35, by decide⟩) mzaNum (rpNum ⟨35, by decide⟩) (fun a b => wNum a b ⟨35, by decide⟩) (fun a b => uNum a b ⟨35, by decide⟩) (sjNum ⟨35, by decide⟩) (fun a b => hRp_zero_all ⟨35, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_35
    · have hEq : J2 = ⟨37, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 33) ⟨37, by decide⟩ y0Num roundDen (dDen ⟨37, by decide⟩) mzaDen DW DU (rpDen ⟨37, by decide⟩) (sjDen ⟨37, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_37.1 czMult_37.2.1 czMult_37.2.2.1 czMult_37.2.2.2.1 czMult_37.2.2.2.2.1 czMult_37.2.2.2.2.2 (dNum ⟨37, by decide⟩) mzaNum (rpNum ⟨37, by decide⟩) (fun a b => wNum a b ⟨37, by decide⟩) (fun a b => uNum a b ⟨37, by decide⟩) (sjNum ⟨37, by decide⟩) (fun a b => hRp_zero_all ⟨37, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_37
    · have hEq : J2 = ⟨39, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 33) ⟨39, by decide⟩ y0Num roundDen (dDen ⟨39, by decide⟩) mzaDen DW DU (rpDen ⟨39, by decide⟩) (sjDen ⟨39, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_39.1 czMult_39.2.1 czMult_39.2.2.1 czMult_39.2.2.2.1 czMult_39.2.2.2.2.1 czMult_39.2.2.2.2.2 (dNum ⟨39, by decide⟩) mzaNum (rpNum ⟨39, by decide⟩) (fun a b => wNum a b ⟨39, by decide⟩) (fun a b => uNum a b ⟨39, by decide⟩) (sjNum ⟨39, by decide⟩) (fun a b => hRp_zero_all ⟨39, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_39
    · have hEq : J2 = ⟨41, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 33) ⟨41, by decide⟩ y0Num roundDen (dDen ⟨41, by decide⟩) mzaDen DW DU (rpDen ⟨41, by decide⟩) (sjDen ⟨41, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_41.1 czMult_41.2.1 czMult_41.2.2.1 czMult_41.2.2.2.1 czMult_41.2.2.2.2.1 czMult_41.2.2.2.2.2 (dNum ⟨41, by decide⟩) mzaNum (rpNum ⟨41, by decide⟩) (fun a b => wNum a b ⟨41, by decide⟩) (fun a b => uNum a b ⟨41, by decide⟩) (sjNum ⟨41, by decide⟩) (fun a b => hRp_zero_all ⟨41, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_41
    · have hEq : J2 = ⟨43, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 33) ⟨43, by decide⟩ y0Num roundDen (dDen ⟨43, by decide⟩) mzaDen DW DU (rpDen ⟨43, by decide⟩) (sjDen ⟨43, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_43.1 czMult_43.2.1 czMult_43.2.2.1 czMult_43.2.2.2.1 czMult_43.2.2.2.2.1 czMult_43.2.2.2.2.2 (dNum ⟨43, by decide⟩) mzaNum (rpNum ⟨43, by decide⟩) (fun a b => wNum a b ⟨43, by decide⟩) (fun a b => uNum a b ⟨43, by decide⟩) (sjNum ⟨43, by decide⟩) (fun a b => hRp_zero_all ⟨43, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_43
    · have hEq : J2 = ⟨45, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 33) ⟨45, by decide⟩ y0Num roundDen (dDen ⟨45, by decide⟩) mzaDen DW DU (rpDen ⟨45, by decide⟩) (sjDen ⟨45, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_45.1 czMult_45.2.1 czMult_45.2.2.1 czMult_45.2.2.2.1 czMult_45.2.2.2.2.1 czMult_45.2.2.2.2.2 (dNum ⟨45, by decide⟩) mzaNum (rpNum ⟨45, by decide⟩) (fun a b => wNum a b ⟨45, by decide⟩) (fun a b => uNum a b ⟨45, by decide⟩) (sjNum ⟨45, by decide⟩) (fun a b => hRp_zero_all ⟨45, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_45
    · have hEq : J2 = ⟨47, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 33) ⟨47, by decide⟩ y0Num roundDen (dDen ⟨47, by decide⟩) mzaDen DW DU (rpDen ⟨47, by decide⟩) (sjDen ⟨47, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_47.1 czMult_47.2.1 czMult_47.2.2.1 czMult_47.2.2.2.1 czMult_47.2.2.2.2.1 czMult_47.2.2.2.2.2 (dNum ⟨47, by decide⟩) mzaNum (rpNum ⟨47, by decide⟩) (fun a b => wNum a b ⟨47, by decide⟩) (fun a b => uNum a b ⟨47, by decide⟩) (sjNum ⟨47, by decide⟩) (fun a b => hRp_zero_all ⟨47, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_47
    · have hEq : J2 = ⟨49, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 33) ⟨49, by decide⟩ y0Num roundDen (dDen ⟨49, by decide⟩) mzaDen DW DU (rpDen ⟨49, by decide⟩) (sjDen ⟨49, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_49.1 czMult_49.2.1 czMult_49.2.2.1 czMult_49.2.2.2.1 czMult_49.2.2.2.2.1 czMult_49.2.2.2.2.2 (dNum ⟨49, by decide⟩) mzaNum (rpNum ⟨49, by decide⟩) (fun a b => wNum a b ⟨49, by decide⟩) (fun a b => uNum a b ⟨49, by decide⟩) (sjNum ⟨49, by decide⟩) (fun a b => hRp_zero_all ⟨49, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_49
    · have hEq : J2 = ⟨51, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 33) ⟨51, by decide⟩ y0Num roundDen (dDen ⟨51, by decide⟩) mzaDen DW DU (rpDen ⟨51, by decide⟩) (sjDen ⟨51, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_51.1 czMult_51.2.1 czMult_51.2.2.1 czMult_51.2.2.2.1 czMult_51.2.2.2.2.1 czMult_51.2.2.2.2.2 (dNum ⟨51, by decide⟩) mzaNum (rpNum ⟨51, by decide⟩) (fun a b => wNum a b ⟨51, by decide⟩) (fun a b => uNum a b ⟨51, by decide⟩) (sjNum ⟨51, by decide⟩) (fun a b => hRp_zero_all ⟨51, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_51
    · have hEq : J2 = ⟨53, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 33) ⟨53, by decide⟩ y0Num roundDen (dDen ⟨53, by decide⟩) mzaDen DW DU (rpDen ⟨53, by decide⟩) (sjDen ⟨53, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_53.1 czMult_53.2.1 czMult_53.2.2.1 czMult_53.2.2.2.1 czMult_53.2.2.2.2.1 czMult_53.2.2.2.2.2 (dNum ⟨53, by decide⟩) mzaNum (rpNum ⟨53, by decide⟩) (fun a b => wNum a b ⟨53, by decide⟩) (fun a b => uNum a b ⟨53, by decide⟩) (sjNum ⟨53, by decide⟩) (fun a b => hRp_zero_all ⟨53, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_53
    · have hEq : J2 = ⟨55, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 33) ⟨55, by decide⟩ y0Num roundDen (dDen ⟨55, by decide⟩) mzaDen DW DU (rpDen ⟨55, by decide⟩) (sjDen ⟨55, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_55.1 czMult_55.2.1 czMult_55.2.2.1 czMult_55.2.2.2.1 czMult_55.2.2.2.2.1 czMult_55.2.2.2.2.2 (dNum ⟨55, by decide⟩) mzaNum (rpNum ⟨55, by decide⟩) (fun a b => wNum a b ⟨55, by decide⟩) (fun a b => uNum a b ⟨55, by decide⟩) (sjNum ⟨55, by decide⟩) (fun a b => hRp_zero_all ⟨55, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_55
    · have hEq : J2 = ⟨57, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 33) ⟨57, by decide⟩ y0Num roundDen (dDen ⟨57, by decide⟩) mzaDen DW DU (rpDen ⟨57, by decide⟩) (sjDen ⟨57, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_57.1 czMult_57.2.1 czMult_57.2.2.1 czMult_57.2.2.2.1 czMult_57.2.2.2.2.1 czMult_57.2.2.2.2.2 (dNum ⟨57, by decide⟩) mzaNum (rpNum ⟨57, by decide⟩) (fun a b => wNum a b ⟨57, by decide⟩) (fun a b => uNum a b ⟨57, by decide⟩) (sjNum ⟨57, by decide⟩) (fun a b => hRp_zero_all ⟨57, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_57
    · have hEq : J2 = ⟨59, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 33) ⟨59, by decide⟩ y0Num roundDen (dDen ⟨59, by decide⟩) mzaDen DW DU (rpDen ⟨59, by decide⟩) (sjDen ⟨59, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_59.1 czMult_59.2.1 czMult_59.2.2.1 czMult_59.2.2.2.1 czMult_59.2.2.2.2.1 czMult_59.2.2.2.2.2 (dNum ⟨59, by decide⟩) mzaNum (rpNum ⟨59, by decide⟩) (fun a b => wNum a b ⟨59, by decide⟩) (fun a b => uNum a b ⟨59, by decide⟩) (sjNum ⟨59, by decide⟩) (fun a b => hRp_zero_all ⟨59, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_59
    · have hEq : J2 = ⟨61, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 33) ⟨61, by decide⟩ y0Num roundDen (dDen ⟨61, by decide⟩) mzaDen DW DU (rpDen ⟨61, by decide⟩) (sjDen ⟨61, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_61.1 czMult_61.2.1 czMult_61.2.2.1 czMult_61.2.2.2.1 czMult_61.2.2.2.2.1 czMult_61.2.2.2.2.2 (dNum ⟨61, by decide⟩) mzaNum (rpNum ⟨61, by decide⟩) (fun a b => wNum a b ⟨61, by decide⟩) (fun a b => uNum a b ⟨61, by decide⟩) (sjNum ⟨61, by decide⟩) (fun a b => hRp_zero_all ⟨61, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_61
    · have hEq : J2 = ⟨63, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 33) ⟨63, by decide⟩ y0Num roundDen (dDen ⟨63, by decide⟩) mzaDen DW DU (rpDen ⟨63, by decide⟩) (sjDen ⟨63, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_63.1 czMult_63.2.1 czMult_63.2.2.1 czMult_63.2.2.2.1 czMult_63.2.2.2.2.1 czMult_63.2.2.2.2.2 (dNum ⟨63, by decide⟩) mzaNum (rpNum ⟨63, by decide⟩) (fun a b => wNum a b ⟨63, by decide⟩) (fun a b => uNum a b ⟨63, by decide⟩) (sjNum ⟨63, by decide⟩) (fun a b => hRp_zero_all ⟨63, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_63
    · have hEq : J2 = ⟨65, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 33) ⟨65, by decide⟩ y0Num roundDen (dDen ⟨65, by decide⟩) mzaDen DW DU (rpDen ⟨65, by decide⟩) (sjDen ⟨65, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_65.1 czMult_65.2.1 czMult_65.2.2.1 czMult_65.2.2.2.1 czMult_65.2.2.2.2.1 czMult_65.2.2.2.2.2 (dNum ⟨65, by decide⟩) mzaNum (rpNum ⟨65, by decide⟩) (fun a b => wNum a b ⟨65, by decide⟩) (fun a b => uNum a b ⟨65, by decide⟩) (sjNum ⟨65, by decide⟩) (fun a b => hRp_zero_all ⟨65, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_65
    · have hEq : J2 = ⟨67, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 33) ⟨67, by decide⟩ y0Num roundDen (dDen ⟨67, by decide⟩) mzaDen DW DU (rpDen ⟨67, by decide⟩) (sjDen ⟨67, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_67.1 czMult_67.2.1 czMult_67.2.2.1 czMult_67.2.2.2.1 czMult_67.2.2.2.2.1 czMult_67.2.2.2.2.2 (dNum ⟨67, by decide⟩) mzaNum (rpNum ⟨67, by decide⟩) (fun a b => wNum a b ⟨67, by decide⟩) (fun a b => uNum a b ⟨67, by decide⟩) (sjNum ⟨67, by decide⟩) (fun a b => hRp_zero_all ⟨67, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_67
    · have hEq : J2 = ⟨69, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 33) ⟨69, by decide⟩ y0Num roundDen (dDen ⟨69, by decide⟩) mzaDen DW DU (rpDen ⟨69, by decide⟩) (sjDen ⟨69, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_69.1 czMult_69.2.1 czMult_69.2.2.1 czMult_69.2.2.2.1 czMult_69.2.2.2.2.1 czMult_69.2.2.2.2.2 (dNum ⟨69, by decide⟩) mzaNum (rpNum ⟨69, by decide⟩) (fun a b => wNum a b ⟨69, by decide⟩) (fun a b => uNum a b ⟨69, by decide⟩) (sjNum ⟨69, by decide⟩) (fun a b => hRp_zero_all ⟨69, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_69
    · have hEq : J2 = ⟨71, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 33) ⟨71, by decide⟩ y0Num roundDen (dDen ⟨71, by decide⟩) mzaDen DW DU (rpDen ⟨71, by decide⟩) (sjDen ⟨71, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_71.1 czMult_71.2.1 czMult_71.2.2.1 czMult_71.2.2.2.1 czMult_71.2.2.2.2.1 czMult_71.2.2.2.2.2 (dNum ⟨71, by decide⟩) mzaNum (rpNum ⟨71, by decide⟩) (fun a b => wNum a b ⟨71, by decide⟩) (fun a b => uNum a b ⟨71, by decide⟩) (sjNum ⟨71, by decide⟩) (fun a b => hRp_zero_all ⟨71, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_71
    · have hEq : J2 = ⟨73, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 33) ⟨73, by decide⟩ y0Num roundDen (dDen ⟨73, by decide⟩) mzaDen DW DU (rpDen ⟨73, by decide⟩) (sjDen ⟨73, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_73.1 czMult_73.2.1 czMult_73.2.2.1 czMult_73.2.2.2.1 czMult_73.2.2.2.2.1 czMult_73.2.2.2.2.2 (dNum ⟨73, by decide⟩) mzaNum (rpNum ⟨73, by decide⟩) (fun a b => wNum a b ⟨73, by decide⟩) (fun a b => uNum a b ⟨73, by decide⟩) (sjNum ⟨73, by decide⟩) (fun a b => hRp_zero_all ⟨73, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_73
    · have hEq : J2 = ⟨75, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 33) ⟨75, by decide⟩ y0Num roundDen (dDen ⟨75, by decide⟩) mzaDen DW DU (rpDen ⟨75, by decide⟩) (sjDen ⟨75, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_75.1 czMult_75.2.1 czMult_75.2.2.1 czMult_75.2.2.2.1 czMult_75.2.2.2.2.1 czMult_75.2.2.2.2.2 (dNum ⟨75, by decide⟩) mzaNum (rpNum ⟨75, by decide⟩) (fun a b => wNum a b ⟨75, by decide⟩) (fun a b => uNum a b ⟨75, by decide⟩) (sjNum ⟨75, by decide⟩) (fun a b => hRp_zero_all ⟨75, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_75
    · have hEq : J2 = ⟨77, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 33) ⟨77, by decide⟩ y0Num roundDen (dDen ⟨77, by decide⟩) mzaDen DW DU (rpDen ⟨77, by decide⟩) (sjDen ⟨77, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_77.1 czMult_77.2.1 czMult_77.2.2.1 czMult_77.2.2.2.1 czMult_77.2.2.2.2.1 czMult_77.2.2.2.2.2 (dNum ⟨77, by decide⟩) mzaNum (rpNum ⟨77, by decide⟩) (fun a b => wNum a b ⟨77, by decide⟩) (fun a b => uNum a b ⟨77, by decide⟩) (sjNum ⟨77, by decide⟩) (fun a b => hRp_zero_all ⟨77, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_77
    · have hEq : J2 = ⟨79, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 33) ⟨79, by decide⟩ y0Num roundDen (dDen ⟨79, by decide⟩) mzaDen DW DU (rpDen ⟨79, by decide⟩) (sjDen ⟨79, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_79.1 czMult_79.2.1 czMult_79.2.2.1 czMult_79.2.2.2.1 czMult_79.2.2.2.2.1 czMult_79.2.2.2.2.2 (dNum ⟨79, by decide⟩) mzaNum (rpNum ⟨79, by decide⟩) (fun a b => wNum a b ⟨79, by decide⟩) (fun a b => uNum a b ⟨79, by decide⟩) (sjNum ⟨79, by decide⟩) (fun a b => hRp_zero_all ⟨79, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_79
    · have hEq : J2 = ⟨81, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 33) ⟨81, by decide⟩ y0Num roundDen (dDen ⟨81, by decide⟩) mzaDen DW DU (rpDen ⟨81, by decide⟩) (sjDen ⟨81, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_81.1 czMult_81.2.1 czMult_81.2.2.1 czMult_81.2.2.2.1 czMult_81.2.2.2.2.1 czMult_81.2.2.2.2.2 (dNum ⟨81, by decide⟩) mzaNum (rpNum ⟨81, by decide⟩) (fun a b => wNum a b ⟨81, by decide⟩) (fun a b => uNum a b ⟨81, by decide⟩) (sjNum ⟨81, by decide⟩) (fun a b => hRp_zero_all ⟨81, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_81
    · have hEq : J2 = ⟨83, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 33) ⟨83, by decide⟩ y0Num roundDen (dDen ⟨83, by decide⟩) mzaDen DW DU (rpDen ⟨83, by decide⟩) (sjDen ⟨83, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_83.1 czMult_83.2.1 czMult_83.2.2.1 czMult_83.2.2.2.1 czMult_83.2.2.2.2.1 czMult_83.2.2.2.2.2 (dNum ⟨83, by decide⟩) mzaNum (rpNum ⟨83, by decide⟩) (fun a b => wNum a b ⟨83, by decide⟩) (fun a b => uNum a b ⟨83, by decide⟩) (sjNum ⟨83, by decide⟩) (fun a b => hRp_zero_all ⟨83, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_83
    · have hEq : J2 = ⟨85, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 33) ⟨85, by decide⟩ y0Num roundDen (dDen ⟨85, by decide⟩) mzaDen DW DU (rpDen ⟨85, by decide⟩) (sjDen ⟨85, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_85.1 czMult_85.2.1 czMult_85.2.2.1 czMult_85.2.2.2.1 czMult_85.2.2.2.2.1 czMult_85.2.2.2.2.2 (dNum ⟨85, by decide⟩) mzaNum (rpNum ⟨85, by decide⟩) (fun a b => wNum a b ⟨85, by decide⟩) (fun a b => uNum a b ⟨85, by decide⟩) (sjNum ⟨85, by decide⟩) (fun a b => hRp_zero_all ⟨85, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_85
    · have hEq : J2 = ⟨87, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 33) ⟨87, by decide⟩ y0Num roundDen (dDen ⟨87, by decide⟩) mzaDen DW DU (rpDen ⟨87, by decide⟩) (sjDen ⟨87, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_87.1 czMult_87.2.1 czMult_87.2.2.1 czMult_87.2.2.2.1 czMult_87.2.2.2.2.1 czMult_87.2.2.2.2.2 (dNum ⟨87, by decide⟩) mzaNum (rpNum ⟨87, by decide⟩) (fun a b => wNum a b ⟨87, by decide⟩) (fun a b => uNum a b ⟨87, by decide⟩) (sjNum ⟨87, by decide⟩) (fun a b => hRp_zero_all ⟨87, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_87
    · have hEq : J2 = ⟨89, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 33) ⟨89, by decide⟩ y0Num roundDen (dDen ⟨89, by decide⟩) mzaDen DW DU (rpDen ⟨89, by decide⟩) (sjDen ⟨89, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_89.1 czMult_89.2.1 czMult_89.2.2.1 czMult_89.2.2.2.1 czMult_89.2.2.2.2.1 czMult_89.2.2.2.2.2 (dNum ⟨89, by decide⟩) mzaNum (rpNum ⟨89, by decide⟩) (fun a b => wNum a b ⟨89, by decide⟩) (fun a b => uNum a b ⟨89, by decide⟩) (sjNum ⟨89, by decide⟩) (fun a b => hRp_zero_all ⟨89, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_89
    · have hEq : J2 = ⟨91, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 33) ⟨91, by decide⟩ y0Num roundDen (dDen ⟨91, by decide⟩) mzaDen DW DU (rpDen ⟨91, by decide⟩) (sjDen ⟨91, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_91.1 czMult_91.2.1 czMult_91.2.2.1 czMult_91.2.2.2.1 czMult_91.2.2.2.2.1 czMult_91.2.2.2.2.2 (dNum ⟨91, by decide⟩) mzaNum (rpNum ⟨91, by decide⟩) (fun a b => wNum a b ⟨91, by decide⟩) (fun a b => uNum a b ⟨91, by decide⟩) (sjNum ⟨91, by decide⟩) (fun a b => hRp_zero_all ⟨91, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_91
    · have hEq : J2 = ⟨93, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 33) ⟨93, by decide⟩ y0Num roundDen (dDen ⟨93, by decide⟩) mzaDen DW DU (rpDen ⟨93, by decide⟩) (sjDen ⟨93, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_93.1 czMult_93.2.1 czMult_93.2.2.1 czMult_93.2.2.2.1 czMult_93.2.2.2.2.1 czMult_93.2.2.2.2.2 (dNum ⟨93, by decide⟩) mzaNum (rpNum ⟨93, by decide⟩) (fun a b => wNum a b ⟨93, by decide⟩) (fun a b => uNum a b ⟨93, by decide⟩) (sjNum ⟨93, by decide⟩) (fun a b => hRp_zero_all ⟨93, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_93
    · have hEq : J2 = ⟨95, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 33) ⟨95, by decide⟩ y0Num roundDen (dDen ⟨95, by decide⟩) mzaDen DW DU (rpDen ⟨95, by decide⟩) (sjDen ⟨95, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_95.1 czMult_95.2.1 czMult_95.2.2.1 czMult_95.2.2.2.1 czMult_95.2.2.2.2.1 czMult_95.2.2.2.2.2 (dNum ⟨95, by decide⟩) mzaNum (rpNum ⟨95, by decide⟩) (fun a b => wNum a b ⟨95, by decide⟩) (fun a b => uNum a b ⟨95, by decide⟩) (sjNum ⟨95, by decide⟩) (fun a b => hRp_zero_all ⟨95, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_95
    · have hEq : J2 = ⟨97, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 33) ⟨97, by decide⟩ y0Num roundDen (dDen ⟨97, by decide⟩) mzaDen DW DU (rpDen ⟨97, by decide⟩) (sjDen ⟨97, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_97.1 czMult_97.2.1 czMult_97.2.2.1 czMult_97.2.2.2.1 czMult_97.2.2.2.2.1 czMult_97.2.2.2.2.2 (dNum ⟨97, by decide⟩) mzaNum (rpNum ⟨97, by decide⟩) (fun a b => wNum a b ⟨97, by decide⟩) (fun a b => uNum a b ⟨97, by decide⟩) (sjNum ⟨97, by decide⟩) (fun a b => hRp_zero_all ⟨97, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_97
    · have hEq : J2 = ⟨99, by decide⟩ := Fin.ext hJ
      rw [hEq] at hDD hRpD hpar ⊢
      exact statBlock_of_checkB (n := 33) ⟨99, by decide⟩ y0Num roundDen (dDen ⟨99, by decide⟩) mzaDen DW DU (rpDen ⟨99, by decide⟩) (sjDen ⟨99, by decide⟩) hRD hDD hmzaPos hDW hDU hRpD czMult_99.1 czMult_99.2.1 czMult_99.2.2.1 czMult_99.2.2.2.1 czMult_99.2.2.2.2.1 czMult_99.2.2.2.2.2 (dNum ⟨99, by decide⟩) mzaNum (rpNum ⟨99, by decide⟩) (fun a b => wNum a b ⟨99, by decide⟩) (fun a b => uNum a b ⟨99, by decide⟩) (sjNum ⟨99, by decide⟩) (fun a b => hRp_zero_all ⟨99, by decide⟩ a b hpar) dQ RpQ WQ UQ FQ MQ lamQ (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hmza_eq hStat_99
  exact no_pi_code_of_three_copy_cert (n := 33) (t := 3)
    ((y0Num : ℚ) / (roundDen : ℚ)) (div_neg_of_neg_of_pos (by exact_mod_cast hy0neg) (by exact_mod_cast hRD))
    (fun J a => (dNum J a : ℚ) / (dDen J : ℚ))
    (fun J a ha => by rcases s23Rp_of_checkB (n := 33) J (dDen J) (dNum J) (s23Den J) (s23Num J) (rpDen J) (rpNum J) (hS23Rp_all J ha.2.1) with ⟨_, h, _⟩; exact h a ha)
    (fun J a b => (s23Num J a b : ℚ) / (s23Den J : ℚ))
    (fun J a b => (rpNum J a b : ℚ) / (rpDen J : ℚ))
    (fun J a hpar => by rcases s23Rp_of_checkB (n := 33) J (dDen J) (dNum J) (s23Den J) (s23Num J) (rpDen J) (rpNum J) (hS23Rp_all J hpar) with ⟨_, _, h, _⟩; exact h a)
    (fun J a b hpar => by rcases s23Rp_of_checkB (n := 33) J (dDen J) (dNum J) (s23Den J) (s23Num J) (rpDen J) (rpNum J) (hS23Rp_all J hpar) with ⟨_, _, _, h, _⟩; exact h a b)
    (fun J a b hpar => by rcases s23Rp_of_checkB (n := 33) J (dDen J) (dNum J) (s23Den J) (s23Num J) (rpDen J) (rpNum J) (hS23Rp_all J hpar) with ⟨_, _, _, _, h, _⟩; exact h a b)
    (fun J a b hpar => by rcases s23Rp_of_checkB (n := 33) J (dDen J) (dNum J) (s23Den J) (s23Num J) (rpDen J) (rpNum J) (hS23Rp_all J hpar) with ⟨_, _, _, _, _, h, _⟩; exact h a b)
    (fun J a b hpar => by rcases s23Rp_of_checkB (n := 33) J (dDen J) (dNum J) (s23Den J) (s23Num J) (rpDen J) (rpNum J) (hS23Rp_all J hpar) with ⟨_, _, _, _, _, _, h, _⟩; exact h a b)
    hRp_supp_all
    (fun J a b hpar => by rcases s23Rp_of_checkB (n := 33) J (dDen J) (dNum J) (s23Den J) (s23Num J) (rpDen J) (rpNum J) (hS23Rp_all J hpar) with ⟨_, _, _, _, _, _, _, _, h, _⟩; exact h a b)
    (fun J a b hpar => by rcases s23Rp_of_checkB (n := 33) J (dDen J) (dNum J) (s23Den J) (s23Num J) (rpDen J) (rpNum J) (hS23Rp_all J hpar) with ⟨_, _, _, _, _, _, _, _, _, h, _⟩; exact h a b)
    (fun J hpar => by rcases s23Rp_of_checkB (n := 33) J (dDen J) (dNum J) (s23Den J) (s23Num J) (rpDen J) (rpNum J) (hS23Rp_all J hpar) with ⟨_, _, _, _, _, _, _, _, _, _, h⟩; exact h)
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

end PIQEC.Lower.N33

namespace PIQEC.Lower
abbrev no_pi_code_33 : ¬ piCodeExists 33 3 := N33.no_pi_code_33
end PIQEC.Lower
