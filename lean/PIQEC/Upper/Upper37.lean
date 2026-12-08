import PIQEC.Upper.BanachQuad
import PIQEC.Upper.PR37Data
import PIQEC.Upper.PR37Bridge

/-!
# Certified Upper Bound: `n_min^PI(3) ≤ 37`

Combines:
1. `exists_root_of_banach_cert` (`BanachQuad.lean`) on the compact 24/16-bit exact rational
   certificate (`PR37Data.lean`), producing an exact real root `z : Fin 19 → ℝ` of `quadF A_pr rhs_pr`.
2. `admissiblePICode_of_pr37_solution` (`PR37Bridge.lean`), turning `y k = z k / 2^(pShift k)`
   into an `IsAdmissiblePICode 37 3`.

Main theorem: `theorem exists_pi_code_37 : piCodeExists 37 3`.
-/

namespace PIQEC.Upper

open PIQEC.Upper.PR37Data

private lemma sum_div_q {α : Type*} (s : Finset α) (f : α → ℚ) (d : ℚ) :
    (∑ a ∈ s, f a) / d = ∑ a ∈ s, f a / d := by
  simp only [div_eq_mul_inv, Finset.sum_mul]

private lemma quadFRat_eq_FInt (j : Fin 19) :
    quadFRat A_pr rhs_pr z0_pr j = (FInt j : ℚ) / (2 ^ 82 : ℚ) := by
  have hF := FInt_check j
  rw [foldl_byEq_quad (fun a b => z0Int a * z0Int b) j] at hF
  rw [hF]
  unfold quadFRat A_pr rhs_pr z0_pr
  push_cast
  have hsum :
      (∑ a : Fin 19, ∑ b : Fin 19,
        ((AInt j a b : ℚ) / (2 : ℚ) ^ 34) * ((z0Int a : ℚ) / (2 : ℚ) ^ 24) * ((z0Int b : ℚ) / (2 : ℚ) ^ 24)) =
      (∑ a : Fin 19, ∑ b : Fin 19, (AInt j a b : ℚ) * ((z0Int a : ℚ) * (z0Int b : ℚ))) / (2 : ℚ) ^ 82 := by
    rw [sum_div_q]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [sum_div_q]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    ring
  rw [hsum, sub_div]
  congr 1
  norm_num

private lemma quadJ0Rat_eq_J0Int (j k : Fin 19) :
    quadJ0Rat A_pr z0_pr j k = (J0Int j k : ℚ) / (2 ^ 58 : ℚ) := by
  have hJ := J0Int_check j k
  rw [foldl_byEq_quad (fun a b => if a = k then z0Int b else 0) j] at hJ
  have hfilt : (∑ a : Fin 19, ∑ b : Fin 19, AInt j a b * (if a = k then z0Int b else 0)) =
      ∑ b : Fin 19, AInt j k b * z0Int b := by
    have h1 : ∀ a : Fin 19,
        (∑ b : Fin 19, AInt j a b * (if a = k then z0Int b else 0)) =
          if a = k then ∑ b : Fin 19, AInt j k b * z0Int b else 0 := by
      intro a
      by_cases ha : a = k
      · subst ha; simp
      · simp [ha]
    simp_rw [h1]
    simp
  rw [hfilt] at hJ
  rw [hJ]
  unfold quadJ0Rat A_pr z0_pr
  push_cast
  rw [mul_div_assoc, sum_div_q, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  ring

private lemma quadCF0Rat_eq_CF0Int (i : Fin 19) :
    quadCF0Rat A_pr rhs_pr z0_pr C_pr i = (CF0Int i : ℚ) / (2 ^ 98 : ℚ) := by
  unfold quadCF0Rat CF0Int C_pr
  rw [sumFin19_eq]
  simp_rw [quadFRat_eq_FInt]
  push_cast
  rw [sum_div_q]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  ring

private lemma quadERat_eq_EInt (i k : Fin 19) :
    quadERat A_pr z0_pr C_pr i k = (EInt i k : ℚ) / (2 ^ 74 : ℚ) := by
  unfold quadERat EInt C_pr
  rw [sumFin19_eq]
  simp_rw [quadJ0Rat_eq_J0Int]
  push_cast
  rw [sub_div, sum_div_q]
  congr 1
  · by_cases hik : i = k
    · simp only [hik, ↓reduceIte]; norm_num
    · simp only [hik, ↓reduceIte, zero_div]
  · refine Finset.sum_congr rfl (fun j _ => ?_)
    ring

private lemma quadMRat_eq_MInt (i a b : Fin 19) :
    quadMRat A_pr C_pr i a b = (MInt i a b : ℚ) / (2 ^ 50 : ℚ) := by
  unfold quadMRat MInt C_pr A_pr
  rw [foldl_sparse_eq_sum (CInt i) a b]
  push_cast
  rw [sum_div_q]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  ring

private lemma abs_int_cast_rat_eq (x : ℤ) : |(x : ℚ)| = ((x.natAbs : ℕ) : ℚ) := by
  rcases Int.natAbs_eq x with h | h
  · conv_lhs => rw [h]
    simp
  · conv_lhs => rw [h]
    simp

/-- Existence of an exact real root of the 19-variable `n = 37, t = 3` PR quadratic system. -/
theorem exists_pr37_root :
    ∃ z : Fin 19 → ℝ, ∀ j : Fin 19, quadF A_pr rhs_pr z j = 0 := by
  have hCF0 : ∀ i : Fin 19, |quadCF0Rat A_pr rhs_pr z0_pr C_pr i| ≤ (1 / 1000000 : ℚ) := by
    intro i
    rw [quadCF0Rat_eq_CF0Int, abs_div, abs_of_pos (by norm_num : (0 : ℚ) < (2 : ℚ) ^ 98),
      abs_int_cast_rat_eq]
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
    have h := check_CF0_bound i
    have hq : ((1000000 * (CF0Int i).natAbs : ℕ) : ℚ) ≤ ((2 ^ 98 : ℕ) : ℚ) := by exact_mod_cast h
    push_cast at hq
    linarith
  have hE : ∀ i : Fin 19, (∑ k : Fin 19, |quadERat A_pr z0_pr C_pr i k|) ≤ (1 / 1000 : ℚ) := by
    intro i
    simp_rw [quadERat_eq_EInt, abs_div, abs_of_pos (by norm_num : (0 : ℚ) < (2 : ℚ) ^ 74),
      abs_int_cast_rat_eq]
    rw [← sum_div_q, div_le_div_iff₀ (by norm_num) (by norm_num)]
    have h := check_E_bound i
    rw [sumFin19Nat_eq] at h
    have hq : ((1000 * ∑ k : Fin 19, (EInt i k).natAbs : ℕ) : ℚ) ≤ ((2 ^ 74 : ℕ) : ℚ) := by
      exact_mod_cast h
    push_cast at hq
    linarith
  have hM : ∀ i : Fin 19,
      (∑ a : Fin 19, ∑ b : Fin 19, |quadMRat A_pr C_pr i a b|) ≤ (75 : ℚ) := by
    intro i
    simp_rw [quadMRat_eq_MInt, abs_div, abs_of_pos (by norm_num : (0 : ℚ) < (2 : ℚ) ^ 50),
      abs_int_cast_rat_eq]
    simp_rw [← sum_div_q]
    rw [div_le_iff₀ (by norm_num : (0 : ℚ) < (2 : ℚ) ^ 50)]
    have h := check_M_bound i
    simp_rw [sumFin19Nat_eq] at h
    have hq : ((∑ a : Fin 19, ∑ b : Fin 19, (MInt i a b).natAbs : ℕ) : ℚ) ≤
        ((75 * 2 ^ 50 : ℕ) : ℚ) := by exact_mod_cast h
    push_cast at hq
    linarith
  obtain ⟨z, _, hzero⟩ := exists_root_of_banach_cert A_pr rhs_pr z0_pr C_pr
    (r := 1 / 100000) (eta := 1 / 1000000) (delta := 1 / 1000) (K2 := 75)
    A_pr_symm (by norm_num) hCF0 hE hM (by norm_num) (by norm_num)
  exact ⟨z, hzero⟩

private lemma scaled_quadF_eq (z : Fin 19 → ℝ) (j : Fin 19) :
    quadF A_pr rhs_pr z j =
      (∑ a : Fin 19, ∑ b : Fin 19,
        (prRawInt j a b : ℝ) * (z a / (2 : ℝ) ^ (pShift a)) * (z b / (2 : ℝ) ^ (pShift b))) -
      (rhsInt j : ℝ) := by
  unfold quadF A_pr AInt rhs_pr
  congr 1
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  have hle : pShift a + pShift b ≤ 34 := pShift_sum_le a b
  push_cast
  have h2a : (2 : ℝ) ^ (pShift a) ≠ 0 := by positivity
  have h2b : (2 : ℝ) ^ (pShift b) ≠ 0 := by positivity
  have h234 : (2 : ℝ) ^ 34 ≠ 0 := by positivity
  have hexp : (2 : ℝ) ^ (34 - (pShift a + pShift b)) * ((2 : ℝ) ^ (pShift a) * (2 : ℝ) ^ (pShift b)) =
      (2 : ℝ) ^ 34 := by
    rw [← pow_add, ← pow_add, Nat.sub_add_cancel hle]
  field_simp [h2a, h2b, h234]
  calc (prRawInt j a b : ℝ) * (2 : ℝ) ^ (34 - (pShift a + pShift b)) * z a * z b *
        (2 : ℝ) ^ pShift a * (2 : ℝ) ^ pShift b
      = (prRawInt j a b : ℝ) * z a * z b *
        ((2 : ℝ) ^ (34 - (pShift a + pShift b)) * ((2 : ℝ) ^ pShift a * (2 : ℝ) ^ pShift b)) := by ring
    _ = (prRawInt j a b : ℝ) * z a * z b * (2 : ℝ) ^ 34 := by rw [hexp]
    _ = (prRawInt j a b : ℝ) * (2 : ℝ) ^ 34 * z a * z b := by ring

/-- **Milestone 1 Main Theorem**: There exists an admissible 3-error-correcting
permutation-invariant quantum code on `n = 37` physical qubits (`n_min^PI(3) ≤ 37`). -/
theorem exists_pi_code_37 : piCodeExists 37 3 := by
  obtain ⟨z, hz⟩ := exists_pr37_root
  let y : Fin 19 → ℝ := fun k => z k / (2 : ℝ) ^ (pShift k)
  have hraw : ∀ j : Fin 19,
      (∑ a : Fin 19, ∑ b : Fin 19, (prRawInt j a b : ℝ) * y a * y b) = (rhsInt j : ℝ) := by
    intro j
    have h0 := hz j
    rw [scaled_quadF_eq] at h0
    linarith
  have hnorm : (∑ k : Fin 19, (Nat.choose 37 (2 * k.1) : ℝ) * (y k) ^ 2) = 1 := by
    have h0 := hraw ⟨0, by omega⟩
    have hlhs : (∑ a : Fin 19, ∑ b : Fin 19, (prRawInt ⟨0, by omega⟩ a b : ℝ) * y a * y b) =
        2 * ∑ k : Fin 19, (Nat.choose 37 (2 * k.1) : ℝ) * (y k) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      have hrow : (∑ b : Fin 19, (prRawInt ⟨0, by omega⟩ a b : ℝ) * y a * y b) =
          ∑ b : Fin 19, if a = b then 2 * (Nat.choose 37 (2 * a.1) : ℝ) * (y a) ^ 2 else 0 := by
        refine Finset.sum_congr rfl (fun b _ => ?_)
        unfold prRawInt
        simp only [↓reduceIte]
        by_cases hab : a = b
        · subst hab
          simp only [↓reduceIte, choose37List_getD]
          push_cast
          ring
        · simp [hab]
      rw [hrow, Finset.sum_ite_eq]
      simp [mul_assoc]
    rw [hlhs] at h0
    have hrhs : (rhsInt ⟨0, by omega⟩ : ℝ) = 2 := by simp [rhsInt]
    linarith
  have hc3 : ∀ p ∈ c3Pairs.toList, prC3Real y p.1 p.2 = 0 := by
    have hc3_idx : ∀ idx : Fin 6, prC3Real y (c3Pairs.getD idx.1 (0, 0)).1 (c3Pairs.getD idx.1 (0, 0)).2 = 0 := by
      intro idx
      let j : Fin 19 := ⟨idx.1 + 1, by omega⟩
      have hj := hraw j
      have hrhs : (rhsInt j : ℝ) = 0 := by simp [rhsInt, j]
      rw [hrhs] at hj
      let p := c3Pairs.getD idx.1 (0, 0)
      let sh := (p.2 - p.1) / 2
      have hdecomp :
          (∑ a : Fin 19, ∑ b : Fin 19, (prRawInt j a b : ℝ) * y a * y b) =
            2 * prC3Real y p.1 p.2 := by
        have hstep : ∀ a b : Fin 19, (prRawInt j a b : ℝ) * y a * y b =
            ((if b.1 = a.1 + sh then
                ((comb31Int (2 * (a.1 : ℤ) - p.1) - comb31Int (2 * (a.1 : ℤ) - (6 - p.2)) : ℤ) : ℝ) * y a * y b
              else 0) +
             (if a.1 = b.1 + sh then
                ((comb31Int (2 * (b.1 : ℤ) - p.1) - comb31Int (2 * (b.1 : ℤ) - (6 - p.2)) : ℤ) : ℝ) * y b * y a
              else 0)) := by
          intro a b
          have h1 : j.1 ≠ 0 := by dsimp [j]; omega
          have h2 : j.1 ≤ 6 := by dsimp [j]; omega
          have h3 : j.1 - 1 = idx.1 := rfl
          unfold prRawInt
          simp only [h1, h2, h3, ↓reduceIte]
          change (((if b.1 = a.1 + sh then comb31Int (2 * (a.1 : ℤ) - p.1) - comb31Int (2 * (a.1 : ℤ) - (6 - p.2)) else 0) +
                   (if a.1 = b.1 + sh then comb31Int (2 * (b.1 : ℤ) - p.1) - comb31Int (2 * (b.1 : ℤ) - (6 - p.2)) else 0) : ℤ) : ℝ) *
                  y a * y b = _
          push_cast
          split_ifs <;> ring
        simp_rw [hstep, Finset.sum_add_distrib]
        have hsym :
            (∑ a : Fin 19, ∑ b : Fin 19,
              if a.1 = b.1 + sh then
                ((comb31Int (2 * (b.1 : ℤ) - p.1) - comb31Int (2 * (b.1 : ℤ) - (6 - p.2)) : ℤ) : ℝ) * y b * y a
              else 0) =
            ∑ a : Fin 19, ∑ b : Fin 19,
              if b.1 = a.1 + sh then
                ((comb31Int (2 * (a.1 : ℤ) - p.1) - comb31Int (2 * (a.1 : ℤ) - (6 - p.2)) : ℤ) : ℝ) * y a * y b
              else 0 := by
          rw [Finset.sum_comm]
        rw [hsym, ← two_mul]
        unfold prC3Real
        apply congrArg (2 * ·)
        refine Finset.sum_congr rfl (fun a _ => ?_)
        by_cases hlt : a.1 + sh < 19
        · simp only [sh] at hlt ⊢
          simp only [hlt, ↓reduceDIte]
          let b₀ : Fin 19 := ⟨a.1 + (p.2 - p.1) / 2, hlt⟩
          have hiff : ∀ b : Fin 19, b.1 = a.1 + (p.2 - p.1) / 2 ↔ b = b₀ := by
            intro b; constructor
            · intro h; ext; exact h
            · intro h; subst h; rfl
          simp_rw [hiff]
          rw [Finset.sum_ite_eq' Finset.univ b₀]
          simp [b₀]
        · simp only [sh] at hlt ⊢
          simp only [hlt, ↓reduceDIte]
          refine Finset.sum_eq_zero (fun b _ => ?_)
          have hne : b.1 ≠ a.1 + (p.2 - p.1) / 2 := by omega
          simp [hne]
      rw [hdecomp] at hj
      linarith
    intro p hp
    obtain ⟨i, hi, hp_eq⟩ := List.mem_iff_getElem.mp hp
    have hlen : c3Pairs.size = 6 := rfl
    have hi6 : i < 6 := by simpa [Array.length_toList, hlen] using hi
    have hget : p = c3Pairs.getD i (0, 0) := by
      rw [← hp_eq]
      simp [Array.getD, hi6, hlen]
    rw [hget]
    exact hc3_idx ⟨i, hi6⟩
  have hc2 : ∀ p ∈ c2Pairs.toList, prC2Real y p.1 p.2 = 0 := by
    have hc2_idx : ∀ idx : Fin 12, prC2Real y (c2Pairs.getD idx.1 (0, 0)).1 (c2Pairs.getD idx.1 (0, 0)).2 = 0 := by
      intro idx
      let j : Fin 19 := ⟨idx.1 + 7, by omega⟩
      have hj := hraw j
      have hrhs : (rhsInt j : ℝ) = 0 := by simp [rhsInt, j]
      rw [hrhs] at hj
      let p := c2Pairs.getD idx.1 (0, 0)
      have hp_odd : (p.1 + p.2) % 2 = 1 := by
        fin_cases idx <;> decide
      have hdecomp :
          (∑ a : Fin 19, ∑ b : Fin 19, (prRawInt j a b : ℝ) * y a * y b) =
            2 * prC2Real y p.1 p.2 := by
        have hstep : ∀ a b : Fin 19, (prRawInt j a b : ℝ) * y a * y b =
            ((if 2 * (a.1 : ℤ) + 2 * (b.1 : ℤ) = 37 + (p.1 : ℤ) - (p.2 : ℤ) then
                ((comb31Int (2 * (a.1 : ℤ) - p.1) : ℤ) : ℝ) * y a * y b
              else 0) +
             (if 2 * (b.1 : ℤ) + 2 * (a.1 : ℤ) = 37 + (p.1 : ℤ) - (p.2 : ℤ) then
                ((comb31Int (2 * (b.1 : ℤ) - p.1) : ℤ) : ℝ) * y b * y a
              else 0)) := by
          intro a b
          have h1 : j.1 ≠ 0 := by dsimp [j]; omega
          have h2 : ¬ (j.1 ≤ 6) := by dsimp [j]; omega
          have h3 : j.1 - 7 = idx.1 := rfl
          unfold prRawInt
          simp only [h1, h2, h3, ↓reduceIte]
          change (((if 2 * (a.1 : ℤ) + 2 * (b.1 : ℤ) = 37 + (p.1 : ℤ) - (p.2 : ℤ) then comb31Int (2 * (a.1 : ℤ) - p.1) else 0) +
                   (if 2 * (b.1 : ℤ) + 2 * (a.1 : ℤ) = 37 + (p.1 : ℤ) - (p.2 : ℤ) then comb31Int (2 * (b.1 : ℤ) - p.1) else 0) : ℤ) : ℝ) *
                  y a * y b = _
          push_cast
          split_ifs <;> ring
        simp_rw [hstep, Finset.sum_add_distrib]
        have hsym :
            (∑ a : Fin 19, ∑ b : Fin 19,
              if 2 * (b.1 : ℤ) + 2 * (a.1 : ℤ) = 37 + (p.1 : ℤ) - (p.2 : ℤ) then
                ((comb31Int (2 * (b.1 : ℤ) - p.1) : ℤ) : ℝ) * y b * y a
              else 0) =
            ∑ a : Fin 19, ∑ b : Fin 19,
              if 2 * (a.1 : ℤ) + 2 * (b.1 : ℤ) = 37 + (p.1 : ℤ) - (p.2 : ℤ) then
                ((comb31Int (2 * (a.1 : ℤ) - p.1) : ℤ) : ℝ) * y a * y b
              else 0 := by
          rw [Finset.sum_comm]
        rw [hsym, ← two_mul]
        unfold prC2Real
        apply congrArg (2 * ·)
        refine Finset.sum_congr rfl (fun a _ => ?_)
        by_cases hcond : 2 * a.1 + p.2 ≤ 37 + p.1 ∧ (37 + p.1 - (2 * a.1 + p.2)) / 2 < 19
        · simp only [hcond, ↓reduceDIte]
          let b₀ : Fin 19 := ⟨(37 + p.1 - (2 * a.1 + p.2)) / 2, hcond.2⟩
          have hiff : ∀ b : Fin 19,
              2 * (a.1 : ℤ) + 2 * (b.1 : ℤ) = 37 + (p.1 : ℤ) - (p.2 : ℤ) ↔ b = b₀ := by
            intro b; constructor
            · intro h; ext; dsimp [b₀]; omega
            · intro h; subst h; dsimp [b₀]; omega
          simp_rw [hiff]
          rw [Finset.sum_ite_eq' Finset.univ b₀]
          simp [b₀]
        · simp only [hcond, ↓reduceDIte]
          refine Finset.sum_eq_zero (fun b _ => ?_)
          have hne : 2 * (a.1 : ℤ) + 2 * (b.1 : ℤ) ≠ 37 + (p.1 : ℤ) - (p.2 : ℤ) := by omega
          simp [hne]
      rw [hdecomp] at hj
      linarith
    intro p hp
    obtain ⟨i, hi, hp_eq⟩ := List.mem_iff_getElem.mp hp
    have hlen : c2Pairs.size = 12 := rfl
    have hi12 : i < 12 := by simpa [Array.length_toList, hlen] using hi
    have hget : p = c2Pairs.getD i (0, 0) := by
      rw [← hp_eq]
      simp [Array.getD, hi12, hlen]
    rw [hget]
    exact hc2_idx ⟨i, hi12⟩
  exact ⟨admissiblePICode_of_pr37_solution y hnorm hc3 hc2⟩

end PIQEC.Upper
