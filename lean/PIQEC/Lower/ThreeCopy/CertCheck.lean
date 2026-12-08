import PIQEC.Lower.ThreeCopy.DualSoundness
import PIQEC.Lower.ThreeCopy.LDLT

/-!
# Fast Pure-`ℤ` Kernel Certificate Checker for 3-Copy `SU(2)` + PPT Certificates

Clears all denominators into pure `ℤ` so that every finite rational condition of
`no_pi_code_of_three_copy_cert` is verified directly in the Lean 4 kernel via `decide` with
ZERO `Rat.gcd` overhead, ZERO `sorry`, and ZERO `native_decide`:
1. `scalarFM_of_checkB`: checks `F_mat`, `M_mat` (`hFsum`, `hFeig`, `hMdef`, `hMsq`, `hMF`).
2. `s23Rp_of_checkB`: per-`J2` check of `d`, `S23p`, `Rp` (all 9 rational identities).
3. `hL3_of_checkL3FacB`: 1D factorization `fL3Z`, `gL3Z` certifying `hL3_up` and `hL3_dn` for all `(a, b, J2)`.
4. `polyL3Rat_eq_zero_of_checkB`: linear-time `O(|ls| * (3n+1))` zero-`gcd` `Array ℤ` evaluator for `polyL3Rat`.
5. `mza_eq_of_checkB` + `statBlock_of_checkB`: `O(dim³)` pure-`ℤ` verification of `S_J = dualStatRHS`.
6. `quadForm_nonneg_of_ldlt_sddB` + submatrix / parity-split wrappers for `Q_k` and `S_J` PSD blocks.
-/

namespace PIQEC.Lower.ThreeCopy

open PIQEC.Lower

/-! ### Part 1: Fast Kernel `allFin` and `isValidPair3B` Helpers -/

/-- Fast `List.all` universal quantifier over `Fin m` for kernel `decide`. -/
def allFin {m : ℕ} (p : Fin m → Bool) : Bool :=
  (List.finRange m).all p

lemma allFin_true {m : ℕ} {p : Fin m → Bool} (h : allFin p = true) (i : Fin m) : p i = true :=
  List.all_eq_true.mp h i (List.mem_finRange i)

/-- Boolean decision for `IsValidPair3 n J2 a`. -/
def isValidPair3B (n J2 a : ℕ) : Bool :=
  decide (IsValidPair3 n J2 a)

lemma isValidPair3B_eq_true_iff (n J2 a : ℕ) :
    isValidPair3B n J2 a = true ↔ IsValidPair3 n J2 a :=
  decide_eq_true_iff

lemma sumFinZ_cast_rat (m : ℕ) (f : Fin m → ℤ) :
    ((sumFinZ m f : ℤ) : ℚ) = ∑ i : Fin m, (f i : ℚ) := by
  rw [sumFinZ_eq, Int.cast_sum]

/-! ### Part 2: Pure-`ℤ` Scalar Enumerator `F_mat, M_mat` Checker -/

/-- Pure-`ℤ` boolean check for `hFsum, hFeig, hMsq, hMF` on `FInt / DF`. -/
def checkScalarFMB (n : ℕ) (DF : ℤ) (FInt : Fin (n + 1) → Fin (n + 1) → ℤ) : Bool :=
  decide (0 < DF) &&
  allFin (fun a : Fin (n + 1) =>
    sumFinZ (n + 1) (fun l => FInt l a) == if (n - a.1) % 2 = 0 then DF else -DF) &&
  allFin (fun l : Fin (n + 1) => allFin (fun b : Fin (n + 1) =>
    (2 * (b.1 : ℤ) + 1) * (((n * (n + 2) : ℤ) - (b.1 * (b.1 + 1) : ℤ)) * FInt l b) -
    (if h : 0 < b.1 then (b.1 : ℤ) * (((n + 1 : ℤ) ^ 2) - (b.1 : ℤ) ^ 2) * FInt l ⟨b.1 - 1, by omega⟩ else 0) -
    (if h : b.1 < n then ((b.1 : ℤ) + 1) * (((n + 1 : ℤ) ^ 2) - ((b.1 : ℤ) + 1) ^ 2) * FInt l ⟨b.1 + 1, by omega⟩ else 0) ==
    2 * (2 * (b.1 : ℤ) + 1) * ((l.1 * (l.1 + 1) : ℤ)) * FInt l b)) &&
  allFin (fun l : Fin (n + 1) => allFin (fun a : Fin (n + 1) =>
    sumFinZ (n + 1) (fun k => MIntOfF FInt l k * MIntOfF FInt k a) == if l = a then DF * DF else 0)) &&
  allFin (fun l : Fin (n + 1) => allFin (fun a : Fin (n + 1) =>
    sumFinZ (n + 1) (fun k => MIntOfF FInt l k * FInt k a) ==
      FInt l a * (if (n - a.1) % 2 = 0 then DF else -DF)))

/-- Soundness of `checkScalarFMB`: certifies all 5 rational `F_mat, M_mat` hypotheses. -/
lemma scalarFM_of_checkB {n : ℕ} (DF : ℤ) (FInt : Fin (n + 1) → Fin (n + 1) → ℤ)
    (hchk : checkScalarFMB n DF FInt = true) :
    let F : Fin (n + 1) → Fin (n + 1) → ℚ := fun l a => (FInt l a : ℚ) / (DF : ℚ)
    let M : Fin (n + 1) → Fin (n + 1) → ℚ := fun l a => (MIntOfF FInt l a : ℚ) / (DF : ℚ)
    0 < DF ∧
    (∀ a : Fin (n + 1), (∑ l : Fin (n + 1), F l a) = if (n - a.1) % 2 = 0 then 1 else -1) ∧
    (∀ l b : Fin (n + 1), (∑ a : Fin (n + 1), F l a * tridiagL n b a) = ((l.1 * (l.1 + 1) : ℕ) : ℚ) * F l b) ∧
    (∀ l a : Fin (n + 1), M l a = (if l.1 % 2 = 0 then 1 else -1) * F l a) ∧
    (∀ l a : Fin (n + 1), (∑ k : Fin (n + 1), M l k * M k a) = if l = a then 1 else 0) ∧
    (∀ l a : Fin (n + 1), (∑ k : Fin (n + 1), M l k * F k a) = F l a * (if (n - a.1) % 2 = 0 then 1 else -1)) := by
  intro F M
  simp only [checkScalarFMB, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨hDF, hFsumB⟩, hFeigB⟩, hMsqB⟩, hMFB⟩
  have hDFq : (0 : ℚ) < (DF : ℚ) := by exact_mod_cast hDF
  have hDFne : (DF : ℚ) ≠ 0 := hDFq.ne'
  refine ⟨hDF, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    have hz : sumFinZ (n + 1) (fun l => FInt l a) = if (n - a.1) % 2 = 0 then DF else -DF :=
      beq_iff_eq.mp (allFin_true hFsumB a)
    have hq : ((∑ l : Fin (n + 1), FInt l a : ℤ) : ℚ) =
        ((if (n - a.1) % 2 = 0 then DF else -DF : ℤ) : ℚ) := by
      rw [← sumFinZ_eq]; exact_mod_cast hz
    have hsum : (∑ l : Fin (n + 1), F l a) = ((∑ l : Fin (n + 1), FInt l a : ℤ) : ℚ) / (DF : ℚ) := by
      dsimp only [F]; simp only [div_eq_mul_inv, ← Finset.sum_mul, Int.cast_sum]
    rw [hsum, hq]; split_ifs <;> simp [div_self hDFne, neg_div]
  · intro l b
    have hz := beq_iff_eq.mp (allFin_true (allFin_true hFeigB l) b)
    have hsum_collapse :
        (∑ a : Fin (n + 1), F l a * tridiagL n b a) =
        F l b * tridiagL n b b +
        (if h : 0 < b.1 then F l ⟨b.1 - 1, by omega⟩ * tridiagL n b ⟨b.1 - 1, by omega⟩ else 0) +
        (if h : b.1 < n then F l ⟨b.1 + 1, by omega⟩ * tridiagL n b ⟨b.1 + 1, by omega⟩ else 0) := by
      have hterm : ∀ a : Fin (n + 1),
          F l a * tridiagL n b a =
            (if a = b then F l a * tridiagL n b a else 0) +
            (if a.1 + 1 = b.1 then F l a * tridiagL n b a else 0) +
            (if a.1 = b.1 + 1 then F l a * tridiagL n b a else 0) := by
        intro a
        by_cases h0 : a = b
        · subst h0
          have h1 : a.1 + 1 ≠ a.1 := by omega
          have h2 : a.1 ≠ a.1 + 1 := by omega
          rw [if_pos rfl, if_neg h1, if_neg h2, add_zero, add_zero]
        · by_cases h1 : a.1 + 1 = b.1
          · have h2 : a.1 ≠ b.1 + 1 := by omega
            rw [if_neg h0, if_pos h1, if_neg h2, zero_add, add_zero]
          · by_cases h2 : a.1 = b.1 + 1
            · rw [if_neg h0, if_neg h1, if_pos h2, zero_add, zero_add]
            · rw [if_neg h0, if_neg h1, if_neg h2, add_zero, add_zero]
              unfold tridiagL
              have h0' : a.1 ≠ b.1 := fun he => h0 (Fin.ext he)
              rw [if_neg h0', if_neg h1, if_neg h2, mul_zero]
      rw [Finset.sum_congr rfl (fun a _ => hterm a), Finset.sum_add_distrib, Finset.sum_add_distrib]
      congr 1
      · congr 1
        · simp
        · by_cases hb0 : 0 < b.1
          · rw [dif_pos hb0]
            let a₀ : Fin (n + 1) := ⟨b.1 - 1, by omega⟩
            have hcongr : ∀ a : Fin (n + 1),
                (if a.1 + 1 = b.1 then F l a * tridiagL n b a else 0) =
                if a = a₀ then F l a * tridiagL n b a else 0 := by
              intro a; refine if_congr ⟨fun h => Fin.ext (by dsimp [a₀]; omega), fun h => by subst h; dsimp [a₀]; omega⟩ rfl rfl
            rw [Finset.sum_congr rfl (fun a _ => hcongr a), Finset.sum_ite_eq', if_pos (Finset.mem_univ a₀)]
          · rw [dif_neg hb0]; refine Finset.sum_eq_zero (fun a _ => by rw [if_neg (by omega)])
      · by_cases hbn : b.1 < n
        · rw [dif_pos hbn]
          let a₀ : Fin (n + 1) := ⟨b.1 + 1, by omega⟩
          have hcongr : ∀ a : Fin (n + 1),
              (if a.1 = b.1 + 1 then F l a * tridiagL n b a else 0) =
              if a = a₀ then F l a * tridiagL n b a else 0 := by
            intro a; refine if_congr ⟨fun h => Fin.ext (by dsimp [a₀]; omega), fun h => by subst h; rfl⟩ rfl rfl
          rw [Finset.sum_congr rfl (fun a _ => hcongr a), Finset.sum_ite_eq', if_pos (Finset.mem_univ a₀)]
        · rw [dif_neg hbn]; refine Finset.sum_eq_zero (fun a _ => by rw [if_neg (by omega)])
    rw [hsum_collapse]
    have hdiag : tridiagL n b b = (((n * (n + 2) : ℤ) - (b.1 * (b.1 + 1) : ℤ)) : ℚ) / 2 := by
      unfold tridiagL; rw [if_pos rfl]; push_cast; ring
    have hsub : ∀ hb0 : 0 < b.1,
        tridiagL n b ⟨b.1 - 1, by omega⟩ =
        -((b.1 : ℚ) * (((n + 1 : ℚ) ^ 2) - (b.1 : ℚ) ^ 2)) / (2 * (2 * (b.1 : ℚ) + 1)) := by
      intro hb0; unfold tridiagL
      have hne : b.1 - 1 ≠ b.1 := by omega
      have hpred : (b.1 - 1) + 1 = b.1 := by omega
      rw [if_neg hne, if_pos hpred]
    have hsup : ∀ hbn : b.1 < n,
        tridiagL n b ⟨b.1 + 1, by omega⟩ =
        -(((b.1 : ℚ) + 1) * (((n + 1 : ℚ) ^ 2) - ((b.1 : ℚ) + 1) ^ 2)) / (2 * (2 * (b.1 : ℚ) + 1)) := by
      intro hbn; unfold tridiagL
      have hne1 : b.1 + 1 ≠ b.1 := by omega
      have hne2 : (b.1 + 1) + 1 ≠ b.1 := by omega
      rw [if_neg hne1, if_neg hne2, if_pos rfl]
    have hden_ne : (2 * (2 * (b.1 : ℚ) + 1)) * (DF : ℚ) ≠ 0 := mul_ne_zero (by positivity) hDFne
    have hmul : (F l b * tridiagL n b b +
        (if h : 0 < b.1 then F l ⟨b.1 - 1, by omega⟩ * tridiagL n b ⟨b.1 - 1, by omega⟩ else 0) +
        (if h : b.1 < n then F l ⟨b.1 + 1, by omega⟩ * tridiagL n b ⟨b.1 + 1, by omega⟩ else 0)) *
        ((2 * (2 * (b.1 : ℚ) + 1)) * (DF : ℚ)) =
        (((l.1 * (l.1 + 1) : ℕ) : ℚ) * F l b) * ((2 * (2 * (b.1 : ℚ) + 1)) * (DF : ℚ)) := by
      have hq := congrArg (Int.cast (R := ℚ)) hz
      have h1 : F l b * tridiagL n b b * ((2 * (2 * (b.1 : ℚ) + 1)) * (DF : ℚ)) =
          (2 * (b.1 : ℚ) + 1) * (((n * (n + 2) : ℤ) - (b.1 * (b.1 + 1) : ℤ)) : ℚ) * (FInt l b : ℚ) := by
        dsimp only [F]; rw [hdiag]; field_simp [hDFne]
      have h2 : (if h : 0 < b.1 then F l ⟨b.1 - 1, by omega⟩ * tridiagL n b ⟨b.1 - 1, by omega⟩ else 0) *
          ((2 * (2 * (b.1 : ℚ) + 1)) * (DF : ℚ)) =
          -(if h : 0 < b.1 then (b.1 : ℚ) * (((n + 1 : ℚ) ^ 2) - (b.1 : ℚ) ^ 2) * (FInt l ⟨b.1 - 1, by omega⟩ : ℚ) else 0) := by
        by_cases hb0 : 0 < b.1
        · rw [dif_pos hb0, dif_pos hb0, hsub hb0]; dsimp only [F]
          have h2b : 2 * (2 * (b.1 : ℚ) + 1) ≠ 0 := by positivity
          field_simp [hDFne, h2b]
        · rw [dif_neg hb0, dif_neg hb0]; ring
      have h3 : (if h : b.1 < n then F l ⟨b.1 + 1, by omega⟩ * tridiagL n b ⟨b.1 + 1, by omega⟩ else 0) *
          ((2 * (2 * (b.1 : ℚ) + 1)) * (DF : ℚ)) =
          -(if h : b.1 < n then ((b.1 : ℚ) + 1) * (((n + 1 : ℚ) ^ 2) - ((b.1 : ℚ) + 1) ^ 2) * (FInt l ⟨b.1 + 1, by omega⟩ : ℚ) else 0) := by
        by_cases hbn : b.1 < n
        · rw [dif_pos hbn, dif_pos hbn, hsup hbn]; dsimp only [F]
          have h2b : 2 * (2 * (b.1 : ℚ) + 1) ≠ 0 := by positivity
          field_simp [hDFne, h2b]
        · rw [dif_neg hbn, dif_neg hbn]; ring
      have hR : (((l.1 * (l.1 + 1) : ℕ) : ℚ) * F l b) * ((2 * (2 * (b.1 : ℚ) + 1)) * (DF : ℚ)) =
          2 * (2 * (b.1 : ℚ) + 1) * ((l.1 * (l.1 + 1) : ℤ) : ℚ) * (FInt l b : ℚ) := by
        dsimp only [F]; push_cast; field_simp [hDFne]
      rw [add_mul, add_mul, h1, h2, h3, hR]
      by_cases hb0 : 0 < b.1 <;> by_cases hbn : b.1 < n <;>
        simp only [hb0, hbn, ↓reduceDIte, Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_pow,
          Int.cast_natCast, Int.cast_ofNat, Int.cast_one, Int.cast_zero] at hq ⊢ <;> linarith
    exact mul_right_cancel₀ hden_ne hmul
  · intro l a; dsimp only [M, F, MIntOfF]; split_ifs <;> simp [neg_div]
  · intro l a
    have hz := beq_iff_eq.mp (allFin_true (allFin_true hMsqB l) a)
    have hq : ((∑ k : Fin (n + 1), MIntOfF FInt l k * MIntOfF FInt k a : ℤ) : ℚ) =
        ((if l = a then DF * DF else 0 : ℤ) : ℚ) := by rw [← sumFinZ_eq]; exact_mod_cast hz
    have hsum : (∑ k : Fin (n + 1), M l k * M k a) =
        ((∑ k : Fin (n + 1), MIntOfF FInt l k * MIntOfF FInt k a : ℤ) : ℚ) / ((DF : ℚ) * (DF : ℚ)) := by
      dsimp only [M]
      have ht : ∀ k, ((MIntOfF FInt l k : ℚ) / (DF : ℚ)) * ((MIntOfF FInt k a : ℚ) / (DF : ℚ)) =
          ((MIntOfF FInt l k * MIntOfF FInt k a : ℤ) : ℚ) * ((DF : ℚ) * (DF : ℚ))⁻¹ := by
        intro k; push_cast; field_simp [hDFne]
      simp_rw [ht, ← Finset.sum_mul, div_eq_mul_inv, Int.cast_sum]
    rw [hsum, hq]; split_ifs <;> simp [div_self (mul_ne_zero hDFne hDFne)]
  · intro l a
    have hz := beq_iff_eq.mp (allFin_true (allFin_true hMFB l) a)
    have hq : ((∑ k : Fin (n + 1), MIntOfF FInt l k * FInt k a : ℤ) : ℚ) =
        ((FInt l a * (if (n - a.1) % 2 = 0 then DF else -DF) : ℤ) : ℚ) := by
      rw [← sumFinZ_eq]; exact_mod_cast hz
    have hsum : (∑ k : Fin (n + 1), M l k * F k a) =
        ((∑ k : Fin (n + 1), MIntOfF FInt l k * FInt k a : ℤ) : ℚ) / ((DF : ℚ) * (DF : ℚ)) := by
      dsimp only [M, F]
      have ht : ∀ k, ((MIntOfF FInt l k : ℚ) / (DF : ℚ)) * ((FInt k a : ℚ) / (DF : ℚ)) =
          ((MIntOfF FInt l k * FInt k a : ℤ) : ℚ) * ((DF : ℚ) * (DF : ℚ))⁻¹ := by
        intro k; push_cast; field_simp [hDFne]
      simp_rw [ht, ← Finset.sum_mul, div_eq_mul_inv, Int.cast_sum]
    rw [hsum, hq]; dsimp only [F]
    split_ifs <;> push_cast <;> field_simp [hDFne]

/-! ### Part 3: Pure-`ℤ` Per-`J2` Check for `d, S23p, Rp` -/

/-- Integer numerator of `betaSqQ n J2 a` (over denominator `64 * (2a+1) * (2a+3)`). -/
def betaSqNumZ (n J2 a : ℕ) : ℤ :=
  (((n + 1 : ℤ) ^ 2 - (a + 1 : ℤ) ^ 2) *
   ((J2 + n + 2 : ℤ) ^ 2 - 4 * (a + 1 : ℤ) ^ 2) *
   (4 * (a + 1 : ℤ) ^ 2 - ((J2 : ℤ) - (n : ℤ)) ^ 2))

/-- Pure-`ℤ` boolean check for all 9 `d, S23p, Rp` identities at a single valid `J2`,
using the 3-term tridiagonal expansion of `S23p` for 10× faster kernel `decide`. -/
def checkS23RpBlockB (n : ℕ) (J2 : Fin (3 * n + 1))
    (dDen : ℤ) (dNum : Fin (n + 1) → ℤ)
    (s23Den : ℤ) (s23Num : Fin (n + 1) → Fin (n + 1) → ℤ)
    (rpDen : ℤ) (rpNum : Fin (n + 1) → Fin (n + 1) → ℤ) : Bool :=
  let cJ : ℤ := (J2.1 * (J2.1 + 2) + 3 * n * (n + 2) : ℤ)
  let triRS (a b : Fin (n + 1)) : ℤ :=
    (if h : 0 < b.1 then rpNum a ⟨b.1 - 1, by omega⟩ * s23Num ⟨b.1 - 1, by omega⟩ b else 0) +
    rpNum a b * s23Num b b +
    (if h : b.1 + 1 < n + 1 then rpNum a ⟨b.1 + 1, by omega⟩ * s23Num ⟨b.1 + 1, by omega⟩ b else 0)
  let triSR (a b : Fin (n + 1)) : ℤ :=
    (if h : 0 < a.1 then s23Num a ⟨a.1 - 1, by omega⟩ * rpNum ⟨a.1 - 1, by omega⟩ b else 0) +
    s23Num a a * rpNum a b +
    (if h : a.1 + 1 < n + 1 then s23Num a ⟨a.1 + 1, by omega⟩ * rpNum ⟨a.1 + 1, by omega⟩ b else 0)
  decide (0 < dDen ∧ 0 < s23Den ∧ 0 < rpDen) &&
  allFin (fun a : Fin (n + 1) =>
    if isValidPair3B n J2.1 a.1 then
      decide (0 < dNum a) &&
      (8 * s23Num a a == (cJ - 4 * (a.1 * (a.1 + 1) : ℤ)) * s23Den)
    else true) &&
  allFin (fun a : Fin (n + 1) => allFin (fun b : Fin (n + 1) =>
    let va := isValidPair3B n J2.1 a.1
    let vb := isValidPair3B n J2.1 b.1
    (if va && vb && decide (b.1 = a.1 + 1) then
      decide (s23Num a b < 0) &&
      (64 * (2 * (a.1 : ℤ) + 1) * (2 * (a.1 : ℤ) + 3) * s23Num a b * s23Num a b * dNum a ==
        betaSqNumZ n J2.1 a.1 * s23Den * s23Den * dNum b)
    else true) &&
    (if va && vb && decide (a.1 = b.1 + 1) then
      dNum a * s23Num a b == dNum b * s23Num b a
    else true) &&
    (if decide (a.1 + 2 ≤ b.1 ∨ b.1 + 2 ≤ a.1) then s23Num a b == 0 else true) &&
    (if !(va && vb) then (s23Num a b == 0) && (rpNum a b == 0) else true) &&
    (if va && vb then
      (triRS a b == triSR a b) &&
      (4 * s23Den * rpNum a b * (b.1 * (b.1 + 1) : ℤ) ==
        s23Den * (cJ - 4 * (a.1 * (a.1 + 1) : ℤ)) * rpNum a b - 4 * triSR a b)
    else true))) &&
  (sumFinZ (n + 1) (fun a =>
    if isValidPair3B n J2.1 a.1 then
      triSR a a + s23Den * rpNum a a
    else 0) ==
   s23Den * rpDen * sumFinZ (n + 1) (fun a =>
    if isValidPair3B n J2.1 a.1 then
      (if (n - a.1) % 2 = 0 then (1 : ℤ) else -1) * (a.1 * (a.1 + 1) + 1 : ℤ)
    else 0))

/-- Soundness of `checkS23RpBlockB`: proves all 9 rational `d, S23p, Rp` hypotheses at `J2`. -/
lemma s23Rp_of_checkB {n : ℕ} (J2 : Fin (3 * n + 1))
    (dDen : ℤ) (dNum : Fin (n + 1) → ℤ)
    (s23Den : ℤ) (s23Num : Fin (n + 1) → Fin (n + 1) → ℤ)
    (rpDen : ℤ) (rpNum : Fin (n + 1) → Fin (n + 1) → ℤ)
    (hchk : checkS23RpBlockB n J2 dDen dNum s23Den s23Num rpDen rpNum = true) :
    let d : Fin (n + 1) → ℚ := fun a => (dNum a : ℚ) / (dDen : ℚ)
    let S23p : Fin (n + 1) → Fin (n + 1) → ℚ := fun a b => (s23Num a b : ℚ) / (s23Den : ℚ)
    let Rp : Fin (n + 1) → Fin (n + 1) → ℚ := fun a b => (rpNum a b : ℚ) / (rpDen : ℚ)
    (0 < dDen ∧ 0 < s23Den ∧ 0 < rpDen) ∧
    (∀ a : Fin (n + 1), IsValidPair3 n J2.1 a.1 → 0 < d a) ∧
    (∀ a : Fin (n + 1), IsValidPair3 n J2.1 a.1 → S23p a a = diagS23Q n J2.1 a.1) ∧
    (∀ a b : Fin (n + 1), IsValidPair3 n J2.1 a.1 → IsValidPair3 n J2.1 b.1 → b.1 = a.1 + 1 →
      S23p a b < 0 ∧ S23p a b * S23p a b * d a = betaSqQ n J2.1 a.1 * d b) ∧
    (∀ a b : Fin (n + 1), IsValidPair3 n J2.1 a.1 → IsValidPair3 n J2.1 b.1 → a.1 = b.1 + 1 →
      d a * S23p a b = d b * S23p b a) ∧
    (∀ a b : Fin (n + 1), (a.1 + 2 ≤ b.1 ∨ b.1 + 2 ≤ a.1) → S23p a b = 0) ∧
    (∀ a b : Fin (n + 1), ¬ (IsValidPair3 n J2.1 a.1 ∧ IsValidPair3 n J2.1 b.1) → S23p a b = 0) ∧
    (∀ a b : Fin (n + 1), ¬ (IsValidPair3 n J2.1 a.1 ∧ IsValidPair3 n J2.1 b.1) → Rp a b = 0) ∧
    (∀ a b : Fin (n + 1), IsValidPair3 n J2.1 a.1 → IsValidPair3 n J2.1 b.1 →
      (∑ c : Fin (n + 1), Rp a c * S23p c b) = ∑ c : Fin (n + 1), S23p a c * Rp c b) ∧
    (∀ a b : Fin (n + 1), IsValidPair3 n J2.1 a.1 → IsValidPair3 n J2.1 b.1 →
      Rp a b * ((b.1 * (b.1 + 1) : ℕ) : ℚ) =
      ((((J2.1 * (J2.1 + 2) + 3 * n * (n + 2) : ℕ) : ℚ) / 4) - ((a.1 * (a.1 + 1) : ℕ) : ℚ)) * Rp a b -
      ∑ c : Fin (n + 1), S23p a c * Rp c b) ∧
    ((∑ a : Fin (n + 1), if IsValidPair3 n J2.1 a.1 then
        ∑ c : Fin (n + 1), (S23p a c + if a = c then (1 : ℚ) else 0) * Rp c a else 0) =
      ∑ a : Fin (n + 1), if IsValidPair3 n J2.1 a.1 then
        (if (n - a.1) % 2 = 0 then (1 : ℚ) else -1) * (((a.1 * (a.1 + 1) + 1 : ℕ) : ℚ)) else 0) := by
  intro d S23p Rp
  simp only [checkS23RpBlockB, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨hdPos, hsPos, hrPos⟩, hDiagB⟩, hPairB⟩, hTrB⟩
  have hdQ : (0 : ℚ) < (dDen : ℚ) := by exact_mod_cast hdPos
  have hsQ : (0 : ℚ) < (s23Den : ℚ) := by exact_mod_cast hsPos
  have hrQ : (0 : ℚ) < (rpDen : ℚ) := by exact_mod_cast hrPos
  have hdNe : (dDen : ℚ) ≠ 0 := hdQ.ne'
  have hsNe : (s23Den : ℚ) ≠ 0 := hsQ.ne'
  have hrNe : (rpDen : ℚ) ≠ 0 := hrQ.ne'
  have hPair : ∀ a b : Fin (n + 1), _ := fun a b => allFin_true (allFin_true hPairB a) b
  have hFarZ : ∀ a b : Fin (n + 1), (a.1 + 2 ≤ b.1 ∨ b.1 + 2 ≤ a.1) → s23Num a b = 0 := by
    intro a b hfar
    have h := hPair a b; simp only [Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨_, h1⟩, _⟩, _⟩
    simp only [hfar, decide_true, ↓reduceIte, beq_iff_eq] at h1; exact h1
  have hTriRS : ∀ a b : Fin (n + 1),
      ((if h : 0 < b.1 then rpNum a ⟨b.1 - 1, by omega⟩ * s23Num ⟨b.1 - 1, by omega⟩ b else 0) +
        rpNum a b * s23Num b b +
        (if h : b.1 + 1 < n + 1 then rpNum a ⟨b.1 + 1, by omega⟩ * s23Num ⟨b.1 + 1, by omega⟩ b else 0)) =
      ∑ c : Fin (n + 1), rpNum a c * s23Num c b := by
    intro a b
    have hsplit : ∀ c : Fin (n + 1), rpNum a c * s23Num c b =
        (if c.1 + 1 = b.1 then rpNum a c * s23Num c b else 0) +
        (if c = b then rpNum a c * s23Num c b else 0) +
        (if c.1 = b.1 + 1 then rpNum a c * s23Num c b else 0) := by
      intro c
      by_cases h0 : c = b
      · subst h0; simp [show ¬ c.1 + 1 = c.1 by omega, show ¬ c.1 = c.1 + 1 by omega]
      · by_cases h1 : c.1 + 1 = b.1
        · simp [h0, h1, show ¬ c.1 = b.1 + 1 by omega]
        · by_cases h2 : c.1 = b.1 + 1
          · rw [if_neg h0, if_neg h1, if_pos h2, zero_add, zero_add]
          · have hfar : c.1 + 2 ≤ b.1 ∨ b.1 + 2 ≤ c.1 := by
              have hne : c.1 ≠ b.1 := fun h => h0 (Fin.ext h); omega
            simp [h0, h1, h2, hFarZ c b hfar]
    rw [Finset.sum_congr rfl (fun c _ => hsplit c), Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hL1 : (∑ c : Fin (n + 1), if c.1 + 1 = b.1 then rpNum a c * s23Num c b else 0) =
        if h : 0 < b.1 then rpNum a ⟨b.1 - 1, by omega⟩ * s23Num ⟨b.1 - 1, by omega⟩ b else 0 := by
      by_cases hb : 0 < b.1
      · rw [dif_pos hb]; let c0 : Fin (n + 1) := ⟨b.1 - 1, by omega⟩
        rw [Finset.sum_eq_single c0]
        · have hc0 : c0.1 + 1 = b.1 := by dsimp [c0]; omega
          rw [if_pos hc0]
        · intro c _ hne; rw [if_neg]; intro h; exact hne (Fin.ext (by dsimp [c0]; omega))
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · rw [dif_neg hb]; exact Finset.sum_eq_zero (fun c _ => by rw [if_neg (by omega)])
    have hL2 : (∑ c : Fin (n + 1), if c = b then rpNum a c * s23Num c b else 0) = rpNum a b * s23Num b b := by simp
    have hL3 : (∑ c : Fin (n + 1), if c.1 = b.1 + 1 then rpNum a c * s23Num c b else 0) =
        if h : b.1 + 1 < n + 1 then rpNum a ⟨b.1 + 1, by omega⟩ * s23Num ⟨b.1 + 1, by omega⟩ b else 0 := by
      by_cases hb : b.1 + 1 < n + 1
      · rw [dif_pos hb]; let c0 : Fin (n + 1) := ⟨b.1 + 1, hb⟩
        rw [Finset.sum_eq_single c0]
        · simp [c0]
        · intro c _ hne; rw [if_neg]; intro h; exact hne (Fin.ext (by dsimp [c0]; omega))
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · rw [dif_neg hb]; exact Finset.sum_eq_zero (fun c _ => by rw [if_neg (by have := c.2; omega)])
    rw [hL1, hL2, hL3]
  have hTriSR : ∀ a b : Fin (n + 1),
      ((if h : 0 < a.1 then s23Num a ⟨a.1 - 1, by omega⟩ * rpNum ⟨a.1 - 1, by omega⟩ b else 0) +
        s23Num a a * rpNum a b +
        (if h : a.1 + 1 < n + 1 then s23Num a ⟨a.1 + 1, by omega⟩ * rpNum ⟨a.1 + 1, by omega⟩ b else 0)) =
      ∑ c : Fin (n + 1), s23Num a c * rpNum c b := by
    intro a b
    have hsplit : ∀ c : Fin (n + 1), s23Num a c * rpNum c b =
        (if c.1 + 1 = a.1 then s23Num a c * rpNum c b else 0) +
        (if c = a then s23Num a c * rpNum c b else 0) +
        (if c.1 = a.1 + 1 then s23Num a c * rpNum c b else 0) := by
      intro c
      by_cases h0 : c = a
      · subst h0; simp [show ¬ c.1 + 1 = c.1 by omega, show ¬ c.1 = c.1 + 1 by omega]
      · by_cases h1 : c.1 + 1 = a.1
        · simp [h0, h1, show ¬ c.1 = a.1 + 1 by omega]
        · by_cases h2 : c.1 = a.1 + 1
          · rw [if_neg h0, if_neg h1, if_pos h2, zero_add, zero_add]
          · have hfar : a.1 + 2 ≤ c.1 ∨ c.1 + 2 ≤ a.1 := by
              have hne : c.1 ≠ a.1 := fun h => h0 (Fin.ext h); omega
            simp [h0, h1, h2, hFarZ a c hfar]
    rw [Finset.sum_congr rfl (fun c _ => hsplit c), Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hL1 : (∑ c : Fin (n + 1), if c.1 + 1 = a.1 then s23Num a c * rpNum c b else 0) =
        if h : 0 < a.1 then s23Num a ⟨a.1 - 1, by omega⟩ * rpNum ⟨a.1 - 1, by omega⟩ b else 0 := by
      by_cases ha : 0 < a.1
      · rw [dif_pos ha]; let c0 : Fin (n + 1) := ⟨a.1 - 1, by omega⟩
        rw [Finset.sum_eq_single c0]
        · have hc0 : c0.1 + 1 = a.1 := by dsimp [c0]; omega
          rw [if_pos hc0]
        · intro c _ hne; rw [if_neg]; intro h; exact hne (Fin.ext (by dsimp [c0]; omega))
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · rw [dif_neg ha]; exact Finset.sum_eq_zero (fun c _ => by rw [if_neg (by omega)])
    have hL2 : (∑ c : Fin (n + 1), if c = a then s23Num a c * rpNum c b else 0) = s23Num a a * rpNum a b := by simp
    have hL3 : (∑ c : Fin (n + 1), if c.1 = a.1 + 1 then s23Num a c * rpNum c b else 0) =
        if h : a.1 + 1 < n + 1 then s23Num a ⟨a.1 + 1, by omega⟩ * rpNum ⟨a.1 + 1, by omega⟩ b else 0 := by
      by_cases ha : a.1 + 1 < n + 1
      · rw [dif_pos ha]; let c0 : Fin (n + 1) := ⟨a.1 + 1, ha⟩
        rw [Finset.sum_eq_single c0]
        · simp [c0]
        · intro c _ hne; rw [if_neg]; intro h; exact hne (Fin.ext (by dsimp [c0]; omega))
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · rw [dif_neg ha]; exact Finset.sum_eq_zero (fun c _ => by rw [if_neg (by have := c.2; omega)])
    rw [hL1, hL2, hL3]
  refine ⟨⟨hdPos, hsPos, hrPos⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    have h := allFin_true hDiagB a
    have hva : isValidPair3B n J2.1 a.1 = true := (isValidPair3B_eq_true_iff _ _ _).mpr ha
    simp only [hva, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
    exact div_pos (by exact_mod_cast h.1) hdQ
  · intro a ha
    have h := allFin_true hDiagB a
    have hva : isValidPair3B n J2.1 a.1 = true := (isValidPair3B_eq_true_iff _ _ _).mpr ha
    simp only [hva, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h
    have hq := congrArg (Int.cast (R := ℚ)) h.2
    dsimp only [S23p, diagS23Q]
    push_cast at hq ⊢; field_simp [hsNe]; linarith
  · intro a b ha hb hba
    have h := hPair a b
    have hva : isValidPair3B n J2.1 a.1 = true := (isValidPair3B_eq_true_iff _ _ _).mpr ha
    have hvb : isValidPair3B n J2.1 b.1 = true := (isValidPair3B_eq_true_iff _ _ _).mpr hb
    simp only [Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨⟨h1, _⟩, _⟩, _⟩, _⟩
    rw [if_pos ⟨⟨hva, hvb⟩, hba⟩] at h1
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
    refine ⟨div_neg_of_neg_of_pos (by exact_mod_cast h1.1) hsQ, ?_⟩
    have hq := congrArg (Int.cast (R := ℚ)) h1.2
    dsimp only [S23p, d, betaSqQ, betaSqNumZ] at hq ⊢
    have hden_ne : (64 * (2 * (a.1 : ℚ) + 1) * (2 * (a.1 : ℚ) + 3)) ≠ 0 := by positivity
    push_cast at hq ⊢
    field_simp [hsNe, hdNe, hden_ne]
    linarith
  · intro a b ha hb hab
    have h := hPair a b
    have hva : isValidPair3B n J2.1 a.1 = true := (isValidPair3B_eq_true_iff _ _ _).mpr ha
    have hvb : isValidPair3B n J2.1 b.1 = true := (isValidPair3B_eq_true_iff _ _ _).mpr hb
    simp only [Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨⟨_, h1⟩, _⟩, _⟩, _⟩
    rw [if_pos ⟨⟨hva, hvb⟩, hab⟩] at h1
    simp only [beq_iff_eq] at h1
    have hq := congrArg (Int.cast (R := ℚ)) h1
    dsimp only [d, S23p]; push_cast at hq ⊢; field_simp [hdNe, hsNe]; linarith
  · intro a b hfar
    have h := hPair a b
    simp only [Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨_, h1⟩, _⟩, _⟩
    simp only [hfar, decide_true, ↓reduceIte, beq_iff_eq] at h1
    dsimp only [S23p]; rw [h1]; simp
  · intro a b hnv
    have h := hPair a b
    simp only [Bool.and_eq_true] at h
    rcases h with ⟨⟨_, h1⟩, _⟩
    have hfalse : (isValidPair3B n J2.1 a.1 && isValidPair3B n J2.1 b.1) = false := by
      cases ha : isValidPair3B n J2.1 a.1 <;> cases hb : isValidPair3B n J2.1 b.1 <;> simp
      exact hnv ⟨(isValidPair3B_eq_true_iff _ _ _).mp ha, (isValidPair3B_eq_true_iff _ _ _).mp hb⟩
    simp only [hfalse, Bool.not_false, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h1
    dsimp only [S23p]; rw [h1.1]; simp
  · intro a b hnv
    have h := hPair a b
    simp only [Bool.and_eq_true] at h
    rcases h with ⟨⟨_, h1⟩, _⟩
    have hfalse : (isValidPair3B n J2.1 a.1 && isValidPair3B n J2.1 b.1) = false := by
      cases ha : isValidPair3B n J2.1 a.1 <;> cases hb : isValidPair3B n J2.1 b.1 <;> simp
      exact hnv ⟨(isValidPair3B_eq_true_iff _ _ _).mp ha, (isValidPair3B_eq_true_iff _ _ _).mp hb⟩
    simp only [hfalse, Bool.not_false, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h1
    dsimp only [Rp]; rw [h1.2]; simp
  · intro a b ha hb
    have h := hPair a b
    have hva : isValidPair3B n J2.1 a.1 = true := (isValidPair3B_eq_true_iff _ _ _).mpr ha
    have hvb : isValidPair3B n J2.1 b.1 = true := (isValidPair3B_eq_true_iff _ _ _).mpr hb
    simp only [Bool.and_eq_true] at h
    rcases h with ⟨_, h1⟩
    simp only [hva, hvb, and_self, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h1
    have h1' := h1.1; rw [hTriRS a b, hTriSR a b] at h1'
    have hq := congrArg (Int.cast (R := ℚ)) h1'
    rw [Int.cast_sum, Int.cast_sum] at hq
    have hL : (∑ c : Fin (n + 1), Rp a c * S23p c b) =
        (∑ c : Fin (n + 1), ((rpNum a c * s23Num c b : ℤ) : ℚ)) / ((rpDen : ℚ) * (s23Den : ℚ)) := by
      dsimp only [Rp, S23p]
      have ht : ∀ c, ((rpNum a c : ℚ) / (rpDen : ℚ)) * ((s23Num c b : ℚ) / (s23Den : ℚ)) =
          ((rpNum a c * s23Num c b : ℤ) : ℚ) * ((rpDen : ℚ) * (s23Den : ℚ))⁻¹ := by
        intro c; push_cast; field_simp [hrNe, hsNe]
      simp_rw [ht, ← Finset.sum_mul, div_eq_mul_inv]
    have hR : (∑ c : Fin (n + 1), S23p a c * Rp c b) =
        (∑ c : Fin (n + 1), ((s23Num a c * rpNum c b : ℤ) : ℚ)) / ((rpDen : ℚ) * (s23Den : ℚ)) := by
      dsimp only [Rp, S23p]
      have ht : ∀ c, ((s23Num a c : ℚ) / (s23Den : ℚ)) * ((rpNum c b : ℚ) / (rpDen : ℚ)) =
          ((s23Num a c * rpNum c b : ℤ) : ℚ) * ((rpDen : ℚ) * (s23Den : ℚ))⁻¹ := by
        intro c; push_cast; field_simp [hrNe, hsNe]
      simp_rw [ht, ← Finset.sum_mul, div_eq_mul_inv]
    rw [hL, hR, hq]
  · intro a b ha hb
    have h := hPair a b
    have hva : isValidPair3B n J2.1 a.1 = true := (isValidPair3B_eq_true_iff _ _ _).mpr ha
    have hvb : isValidPair3B n J2.1 b.1 = true := (isValidPair3B_eq_true_iff _ _ _).mpr hb
    simp only [Bool.and_eq_true] at h
    rcases h with ⟨_, h1⟩
    simp only [hva, hvb, and_self, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h1
    have h2' := h1.2; rw [hTriSR a b] at h2'
    have hq := congrArg (Int.cast (R := ℚ)) h2'
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_sum, Int.cast_add, Int.cast_natCast, Int.cast_ofNat] at hq
    have hsum : (∑ c : Fin (n + 1), S23p a c * Rp c b) =
        (∑ c : Fin (n + 1), ((s23Num a c * rpNum c b : ℤ) : ℚ)) / ((s23Den : ℚ) * (rpDen : ℚ)) := by
      dsimp only [Rp, S23p]
      have ht : ∀ c, ((s23Num a c : ℚ) / (s23Den : ℚ)) * ((rpNum c b : ℚ) / (rpDen : ℚ)) =
          ((s23Num a c * rpNum c b : ℤ) : ℚ) * ((s23Den : ℚ) * (rpDen : ℚ))⁻¹ := by
        intro c; push_cast; field_simp [hrNe, hsNe]
      simp_rw [ht, ← Finset.sum_mul, div_eq_mul_inv]
    rw [hsum]; dsimp only [Rp]
    field_simp [hsNe, hrNe]; push_cast at hq ⊢; linarith
  · have hz := beq_iff_eq.mp hTrB
    have hq := congrArg (Int.cast (R := ℚ)) hz
    simp only [Int.cast_mul, sumFinZ_cast_rat] at hq
    have hL : (∑ a : Fin (n + 1), if IsValidPair3 n J2.1 a.1 then
          ∑ c : Fin (n + 1), (S23p a c + if a = c then (1 : ℚ) else 0) * Rp c a else 0) =
        (∑ a : Fin (n + 1), ((if isValidPair3B n J2.1 a.1 then
          ((if h : 0 < a.1 then s23Num a ⟨a.1 - 1, by omega⟩ * rpNum ⟨a.1 - 1, by omega⟩ a else 0) +
            s23Num a a * rpNum a a +
            (if h : a.1 + 1 < n + 1 then s23Num a ⟨a.1 + 1, by omega⟩ * rpNum ⟨a.1 + 1, by omega⟩ a else 0)) +
          s23Den * rpNum a a else 0 : ℤ) : ℚ)) / ((s23Den : ℚ) * (rpDen : ℚ)) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      by_cases ha : IsValidPair3 n J2.1 a.1
      · have hva : isValidPair3B n J2.1 a.1 = true := (isValidPair3B_eq_true_iff _ _ _).mpr ha
        rw [if_pos ha, if_pos hva, hTriSR a a, Int.cast_add, Int.cast_sum, Int.cast_mul]
        have hs : (∑ c : Fin (n + 1), (S23p a c + if a = c then (1 : ℚ) else 0) * Rp c a) =
            (∑ c : Fin (n + 1), S23p a c * Rp c a) + Rp a a := by
          simp_rw [add_mul, Finset.sum_add_distrib]
          congr 1; rw [Finset.sum_eq_single a]
          · simp
          · intro c _ hne; simp [Ne.symm hne]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        rw [hs, add_div, Finset.sum_div]
        congr 1
        · refine Finset.sum_congr rfl (fun c _ => by dsimp only [S23p, Rp]; push_cast; field_simp [hsNe, hrNe])
        · dsimp only [Rp]; field_simp [hsNe, hrNe]
      · have hva : isValidPair3B n J2.1 a.1 = false := by
          cases h : isValidPair3B n J2.1 a.1
          · rfl
          · exact (ha ((isValidPair3B_eq_true_iff _ _ _).mp h)).elim
        rw [if_neg ha, if_neg (by simp [hva])]; simp
    have hR : (∑ a : Fin (n + 1), if IsValidPair3 n J2.1 a.1 then
          (if (n - a.1) % 2 = 0 then (1 : ℚ) else -1) * (((a.1 * (a.1 + 1) + 1 : ℕ) : ℚ)) else 0) =
        ∑ a : Fin (n + 1), ((if isValidPair3B n J2.1 a.1 then
          (if (n - a.1) % 2 = 0 then (1 : ℤ) else -1) * (a.1 * (a.1 + 1) + 1 : ℤ) else 0 : ℤ) : ℚ) := by
      refine Finset.sum_congr rfl (fun a _ => ?_)
      by_cases ha : IsValidPair3 n J2.1 a.1
      · have hva : isValidPair3B n J2.1 a.1 = true := (isValidPair3B_eq_true_iff _ _ _).mpr ha
        rw [if_pos ha, if_pos hva]; split_ifs <;> push_cast <;> ring
      · have hva : isValidPair3B n J2.1 a.1 = false := by
          cases h : isValidPair3B n J2.1 a.1
          · rfl
          · exact (ha ((isValidPair3B_eq_true_iff _ _ _).mp h)).elim
        rw [if_neg ha, if_neg (by simp [hva])]; simp
    rw [hL, hR, hq, mul_div_cancel_left₀ _ (mul_ne_zero hsNe hrNe)]

/-! ### Part 4: 1D Factorization of `L3_up` and `L3_dn` -/

/-- Closed-form factored `L3_up` from 1D integer table `fL3Z` (scaled by `4`). -/
def L3_up_fac {n : ℕ} (fL3Z : Fin (3 * n + 1) → Fin (n + 1) → ℤ)
    (a b : Fin (n + 1)) (J2 : Fin (3 * n + 1)) : ℚ :=
  -((fL3Z J2 a * fL3Z J2 b : ℤ) : ℚ) / (256 * ((J2.1 + 2 : ℕ) : ℚ) * ((J2.1 + 3 : ℕ) : ℚ))

/-- Closed-form factored `L3_dn` from 1D integer table `gL3Z` (scaled by `4`). -/
def L3_dn_fac {n : ℕ} (gL3Z : Fin (3 * n + 1) → Fin (n + 1) → ℤ)
    (a b : Fin (n + 1)) (J2 : Fin (3 * n + 1)) : ℚ :=
  -((gL3Z J2 a * gL3Z J2 b : ℤ) : ℚ) / (256 * ((J2.1 + 1 : ℕ) : ℚ) * ((J2.1 + 2 : ℕ) : ℚ))

/-- Pure-`ℤ` 1D check certifying `hL3_up` and `hL3_dn` for ALL `(a, b, J2)`. -/
def checkL3FacB (n : ℕ)
    (dDen : Fin (3 * n + 1) → ℤ) (dNum : Fin (3 * n + 1) → Fin (n + 1) → ℤ)
    (fL3Z gL3Z : Fin (3 * n + 1) → Fin (n + 1) → ℤ) : Bool :=
  allFin (fun J2 : Fin (3 * n + 1) =>
    if h2 : J2.1 + 2 < 3 * n + 1 then
      allFin (fun a : Fin (n + 1) =>
        if isValidPair3B n J2.1 a.1 && isValidPair3B n (J2.1 + 2) a.1 then
          decide (0 < fL3Z J2 a) &&
          (fL3Z J2 a * gL3Z J2 a ==
            16 * ((((J2.1 + 2 : ℤ) ^ 2 - (2 * (a.1 : ℤ) - (n : ℤ)) ^ 2) *
                  ((2 * (a.1 : ℤ) + (n : ℤ) + 2) ^ 2 - (J2.1 + 2 : ℤ) ^ 2)))) &&
          (gL3Z J2 a * dNum J2 a * dDen ⟨J2.1 + 2, h2⟩ ==
            fL3Z J2 a * dNum ⟨J2.1 + 2, h2⟩ a * dDen J2)
        else true)
    else true)

/-- Soundness of `checkL3FacB`: proves `hL3_up` and `hL3_dn` for ALL `(a, b, J2)`. -/
lemma hL3_of_checkL3FacB {n : ℕ}
    (dDen : Fin (3 * n + 1) → ℤ) (dNum : Fin (3 * n + 1) → Fin (n + 1) → ℤ)
    (hdDen : ∀ J2 : Fin (3 * n + 1), J2.1 % 2 = n % 2 → 0 < dDen J2)
    (fL3Z gL3Z : Fin (3 * n + 1) → Fin (n + 1) → ℤ)
    (hchk : checkL3FacB n dDen dNum fL3Z gL3Z = true) :
    let d : Fin (3 * n + 1) → Fin (n + 1) → ℚ := fun J2 a => (dNum J2 a : ℚ) / (dDen J2 : ℚ)
    (∀ (a b : Fin (n + 1)) (J2 : Fin (3 * n + 1)) (h2 : J2.1 + 2 < 3 * n + 1),
      IsValidPair3 n J2.1 a.1 → IsValidPair3 n J2.1 b.1 →
      IsValidPair3 n (J2.1 + 2) a.1 → IsValidPair3 n (J2.1 + 2) b.1 →
      L3_up_fac fL3Z a b J2 < 0 ∧
      L3_up_fac fL3Z a b J2 * L3_up_fac fL3Z a b J2 * (d ⟨J2.1 + 2, h2⟩ a * d ⟨J2.1 + 2, h2⟩ b) =
        4 * gammaUpQ n J2.1 a.1 * gammaUpQ n J2.1 b.1 * (d J2 a * d J2 b)) ∧
    (∀ (a b : Fin (n + 1)) (J2 : Fin (3 * n + 1)) (h2 : J2.1 + 2 < 3 * n + 1),
      IsValidPair3 n J2.1 a.1 → IsValidPair3 n J2.1 b.1 →
      IsValidPair3 n (J2.1 + 2) a.1 → IsValidPair3 n (J2.1 + 2) b.1 →
      L3_dn_fac gL3Z a b J2 * (((J2.1 + 1 : ℕ) : ℚ) * d J2 a * d J2 b) =
        L3_up_fac fL3Z a b J2 * (((J2.1 + 3 : ℕ) : ℚ) * d ⟨J2.1 + 2, h2⟩ a * d ⟨J2.1 + 2, h2⟩ b)) := by
  intro d
  have h1D : ∀ (J2 : Fin (3 * n + 1)) (h2 : J2.1 + 2 < 3 * n + 1) (c : Fin (n + 1)),
      IsValidPair3 n J2.1 c.1 → IsValidPair3 n (J2.1 + 2) c.1 →
      (0 : ℚ) < (fL3Z J2 c : ℚ) ∧
      (fL3Z J2 c : ℚ) * (gL3Z J2 c : ℚ) =
        512 * ((J2.1 + 2 : ℕ) : ℚ) * ((J2.1 + 3 : ℕ) : ℚ) * gammaUpQ n J2.1 c.1 ∧
      (gL3Z J2 c : ℚ) * d J2 c = (fL3Z J2 c : ℚ) * d ⟨J2.1 + 2, h2⟩ c := by
    intro J2 h2 c hc hc2
    have hJ := allFin_true hchk J2
    rw [dif_pos h2] at hJ
    have ha := allFin_true hJ c
    have hvc : isValidPair3B n J2.1 c.1 = true := (isValidPair3B_eq_true_iff _ _ _).mpr hc
    have hvc2 : isValidPair3B n (J2.1 + 2) c.1 = true := (isValidPair3B_eq_true_iff _ _ _).mpr hc2
    simp only [hvc, hvc2, Bool.and_self, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ha
    have hd0 : (dDen J2 : ℚ) ≠ 0 := by
      have : (0 : ℚ) < (dDen J2 : ℚ) := by exact_mod_cast hdDen J2 hc.2.1
      exact this.ne'
    have hd2 : (dDen ⟨J2.1 + 2, h2⟩ : ℚ) ≠ 0 := by
      have : (0 : ℚ) < (dDen ⟨J2.1 + 2, h2⟩ : ℚ) := by exact_mod_cast hdDen ⟨J2.1 + 2, h2⟩ hc2.2.1
      exact this.ne'
    refine ⟨by exact_mod_cast ha.1.1, ?_, ?_⟩
    · have hq := congrArg (Int.cast (R := ℚ)) ha.1.2
      unfold gammaUpQ
      have hne : (32 * ((J2.1 : ℚ) + 2) * ((J2.1 : ℚ) + 3)) ≠ 0 := by positivity
      push_cast at hq ⊢; field_simp [hne]; linarith
    · have hq := congrArg (Int.cast (R := ℚ)) ha.2
      dsimp only [d]; push_cast at hq ⊢; field_simp [hd0, hd2]; linarith
  refine ⟨?_, ?_⟩
  · intro a b J2 h2 ha hb ha2 hb2
    obtain ⟨hfa, hfg_a, hgd_a⟩ := h1D J2 h2 a ha ha2
    obtain ⟨hfb, hfg_b, hgd_b⟩ := h1D J2 h2 b hb hb2
    have hden_pos : (0 : ℚ) < 256 * ((J2.1 + 2 : ℕ) : ℚ) * ((J2.1 + 3 : ℕ) : ℚ) := by positivity
    refine ⟨?_, ?_⟩
    · dsimp only [L3_up_fac]
      apply div_neg_of_neg_of_pos _ hden_pos
      push_cast; nlinarith
    · have hsq_c : ∀ c : Fin (n + 1), IsValidPair3 n J2.1 c.1 → IsValidPair3 n (J2.1 + 2) c.1 →
          (fL3Z J2 c : ℚ) * (fL3Z J2 c : ℚ) * d ⟨J2.1 + 2, h2⟩ c =
          512 * ((J2.1 + 2 : ℕ) : ℚ) * ((J2.1 + 3 : ℕ) : ℚ) * gammaUpQ n J2.1 c.1 * d J2 c := by
        intro c hc hc2
        obtain ⟨_, hfg, hgd⟩ := h1D J2 h2 c hc hc2
        calc (fL3Z J2 c : ℚ) * (fL3Z J2 c : ℚ) * d ⟨J2.1 + 2, h2⟩ c
            = (fL3Z J2 c : ℚ) * ((fL3Z J2 c : ℚ) * d ⟨J2.1 + 2, h2⟩ c) := by ring
          _ = (fL3Z J2 c : ℚ) * ((gL3Z J2 c : ℚ) * d J2 c) := by rw [← hgd]
          _ = ((fL3Z J2 c : ℚ) * (gL3Z J2 c : ℚ)) * d J2 c := by ring
          _ = _ := by rw [hfg]
      have hsq_a := hsq_c a ha ha2
      have hsq_b := hsq_c b hb hb2
      dsimp only [L3_up_fac]; push_cast
      have hne := hden_pos.ne'
      rw [neg_div, neg_mul_neg]
      field_simp [hne]
      calc (fL3Z J2 a : ℚ) ^ 2 * (fL3Z J2 b : ℚ) ^ 2 * d ⟨J2.1 + 2, h2⟩ a * d ⟨J2.1 + 2, h2⟩ b
          = ((fL3Z J2 a : ℚ) * (fL3Z J2 a : ℚ) * d ⟨J2.1 + 2, h2⟩ a) *
            ((fL3Z J2 b : ℚ) * (fL3Z J2 b : ℚ) * d ⟨J2.1 + 2, h2⟩ b) := by ring
        _ = (512 * ((J2.1 + 2 : ℕ) : ℚ) * ((J2.1 + 3 : ℕ) : ℚ) * gammaUpQ n J2.1 a.1 * d J2 a) *
            (512 * ((J2.1 + 2 : ℕ) : ℚ) * ((J2.1 + 3 : ℕ) : ℚ) * gammaUpQ n J2.1 b.1 * d J2 b) := by
              rw [hsq_a, hsq_b]
        _ = _ := by push_cast; ring
  · intro a b J2 h2 ha hb ha2 hb2
    obtain ⟨_, _, hgd_a⟩ := h1D J2 h2 a ha ha2
    obtain ⟨_, _, hgd_b⟩ := h1D J2 h2 b hb hb2
    dsimp only [L3_dn_fac, L3_up_fac]; push_cast
    have h1 : ((J2.1 + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have h2' : ((J2.1 + 2 : ℕ) : ℚ) ≠ 0 := by positivity
    have h3 : ((J2.1 + 3 : ℕ) : ℚ) ≠ 0 := by positivity
    field_simp [h1, h2', h3]
    calc -((gL3Z J2 a : ℚ) * (gL3Z J2 b : ℚ) * d J2 a * d J2 b)
        = -(((gL3Z J2 a : ℚ) * d J2 a) * ((gL3Z J2 b : ℚ) * d J2 b)) := by ring
      _ = -(((fL3Z J2 a : ℚ) * d ⟨J2.1 + 2, h2⟩ a) * ((fL3Z J2 b : ℚ) * d ⟨J2.1 + 2, h2⟩ b)) := by
            rw [hgd_a, hgd_b]
      _ = _ := by ring

/-! ### Part 5: Linear-Time Zero-`gcd` `Array ℤ` Evaluator for `polyL3Rat` -/

private lemma list_getD_eq_getElem {α : Type*} (l : List α) (i : ℕ) (d : α) (h : i < l.length) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

private lemma list_map_finRange_getD_gen {α : Type*} {m : ℕ} (f : Fin m → α) (d : α) (i : Fin m) :
    ((List.finRange m).map f).getD i.1 d = f i := by
  rw [list_getD_eq_getElem _ _ _ (by simp [i.2]), List.getElem_map, List.getElem_finRange]
  exact congrArg f (Fin.ext rfl)

private lemma list_map_finRange_getD {m : ℕ} (f : Fin m → ℤ) (i : Fin m) :
    ((List.finRange m).map f).getD i.1 0 = f i :=
  list_map_finRange_getD_gen f 0 i

private lemma list_map_finRange_getD2 {m : ℕ} (f : Fin m → Fin m → ℤ) (i j : Fin m) :
    (((List.finRange m).map (fun r => (List.finRange m).map (fun c => f r c))).getD i.1 []).getD j.1 0 = f i j := by
  rw [list_map_finRange_getD_gen (fun r => (List.finRange m).map (fun c => f r c)) [] i]
  exact list_map_finRange_getD (f i) j

/-- One exact integer entry of `(L3'_{a,b} - l(l+1) I) w` using precomputed `upCList`/`dnCList`
and exact divisibility by the 35-bit closed-form denominator at `J2` (ZERO `Nat.gcd`, ZERO `Array.ofFn`!). -/
def stepL3EntryZ (n : ℕ) (a b : Fin (n + 1))
    (upCList dnCList : List ℤ)
    (l : Fin (n + 1)) (w : List ℤ) (J2 : Fin (3 * n + 1)) : Option ℤ :=
  if isValidPair3B n J2.1 a.1 && isValidPair3B n J2.1 b.1 then
    let w0 : ℤ := w.getD J2.1 0
    let wUp : ℤ :=
      if h2 : J2.1 + 2 < 3 * n + 1 then
        if isValidPair3B n (J2.1 + 2) a.1 && isValidPair3B n (J2.1 + 2) b.1 then
          w.getD (J2.1 + 2) 0
        else 0
      else 0
    let wDn : ℤ :=
      if h0 : 2 ≤ J2.1 then
        if isValidPair3B n (J2.1 - 2) a.1 && isValidPair3B n (J2.1 - 2) b.1 then
          w.getD (J2.1 - 2) 0
        else 0
      else 0
    let upC : ℤ := upCList.getD J2.1 0
    let dnC : ℤ := dnCList.getD J2.1 0
    let lam : ℤ := (l.1 * (l.1 + 1) : ℤ)
    let j : ℤ := (J2.1 : ℤ)
    let nn : ℤ := (n * (n + 2) : ℤ)
    let aa : ℤ := (a.1 * (a.1 + 1) : ℤ)
    let bb : ℤ := (b.1 * (b.1 + 1) : ℤ)
    let (num, den) : ℤ × ℤ :=
      if J2.1 = 0 then
        (768 * (nn - 2 * lam) * w0 - upC * wUp, 1536)
      else if J2.1 = 1 then
        let dgNum : ℤ := 12 * nn - (3 + nn - 4 * aa) * (3 + nn - 4 * bb) - 24 * lam
        (128 * dgNum * w0 - upC * wUp, 3072)
      else
        let jj2 : ℤ := j * (j + 2)
        let dgNum : ℤ := 4 * jj2 * nn - (jj2 + nn - 4 * aa) * (jj2 + nn - 4 * bb) - 8 * jj2 * lam
        (32 * (j - 1) * (j + 3) * dgNum * w0 - (j - 1) * j * upC * wUp - (j + 2) * (j + 3) * dnC * wDn,
          256 * (j - 1) * j * (j + 2) * (j + 3))
    if num % den == 0 then some (num / den) else none
  else some 0

/-- Linear-time `List ℤ` step `(L3'_{a,b} - l(l+1) I) w`. -/
def stepL3ArrZ (n : ℕ) (a b : Fin (n + 1))
    (upCList dnCList : List ℤ)
    (l : Fin (n + 1)) (w : List ℤ) : Option (List ℤ) :=
  let opts := (List.finRange (3 * n + 1)).map (stepL3EntryZ n a b upCList dnCList l w)
  if opts.all Option.isSome then
    some (opts.map (fun o => o.getD 0))
  else none

/-- Recursive worker for `stepL3LinZ` (top-level for clean induction). -/
def stepL3LinZ_go (n a b : ℕ) (lam : ℤ) (j2 : ℕ) (wPrev : ℤ) :
    List ℤ → List ℤ → List ℤ → Option (List ℤ)
  | [], [], [] => some []
  | up :: us, dn :: ds, w0 :: ws =>
    let nn : ℤ := (n * (n + 2) : ℤ)
    let aa : ℤ := (a * (a + 1) : ℤ)
    let bb : ℤ := (b * (b + 1) : ℤ)
    let wNext := ws.headD 0
    let j : ℤ := (j2 : ℤ)
    let (num, den) : ℤ × ℤ :=
      if j2 = 0 then (768 * (nn - 2 * lam) * w0 - up * wNext, 1536)
      else if j2 = 1 then
        let dgNum := 12 * nn - (3 + nn - 4 * aa) * (3 + nn - 4 * bb) - 24 * lam
        (128 * dgNum * w0 - up * wNext, 3072)
      else
        let jj2 := j * (j + 2)
        let dgNum := 4 * jj2 * nn - (jj2 + nn - 4 * aa) * (jj2 + nn - 4 * bb) - 8 * jj2 * lam
        (32 * (j - 1) * (j + 3) * dgNum * w0 - (j - 1) * j * up * wNext - (j + 2) * (j + 3) * dn * wPrev,
          256 * (j - 1) * j * (j + 2) * (j + 3))
    if num % den == 0 then
      match stepL3LinZ_go n a b lam (j2 + 2) w0 us ds ws with
      | none => none
      | some rest => some ((num / den) :: rest)
    else none
  | _, _, _ => none

/-- Zero-`getD` linear-walk tridiagonal step on the compact `m`-element list of valid `J2`s
`j2Start, j2Start + 2, ..., j2Start + 2*(m-1)` (10× faster in kernel `decide`!). -/
def stepL3LinZ (n a b : ℕ) (lam : ℤ) (j2Start : ℕ) (upC dnC w : List ℤ) : Option (List ℤ) :=
  stepL3LinZ_go n a b lam j2Start 0 upC dnC w

/-- Zero-`getD` linear-walk polynomial annihilation checker on the `m` valid `J2`s for `(a, b)`. -/
def checkPolyL3LinB (n : ℕ) (a b : Fin (n + 1))
    (fL3Z gL3Z : Fin (3 * n + 1) → Fin (n + 1) → ℤ)
    (ls : List (Fin (n + 1))) (vInit : Fin (3 * n + 1) → ℤ) : Bool :=
  let j2Lo : ℕ := max (if 2 * a.1 ≥ n then 2 * a.1 - n else n - 2 * a.1)
                      (if 2 * b.1 ≥ n then 2 * b.1 - n else n - 2 * b.1)
  let j2Hi : ℕ := min (2 * a.1 + n) (2 * b.1 + n)
  let m : ℕ := if j2Lo ≤ j2Hi then (j2Hi - j2Lo) / 2 + 1 else 0
  let upC : List ℤ := (List.finRange m).map (fun i =>
    if h : j2Lo + 2 * i.1 < 3 * n + 1 then fL3Z ⟨j2Lo + 2 * i.1, h⟩ a * fL3Z ⟨j2Lo + 2 * i.1, h⟩ b else 0)
  let dnC : List ℤ := (List.finRange m).map (fun i =>
    if h0 : 2 ≤ j2Lo + 2 * i.1 then
      if h1 : j2Lo + 2 * i.1 - 2 < 3 * n + 1 then
        gL3Z ⟨j2Lo + 2 * i.1 - 2, h1⟩ a * gL3Z ⟨j2Lo + 2 * i.1 - 2, h1⟩ b
      else 0
    else 0)
  let w0 : List ℤ := (List.finRange m).map (fun i =>
    if h : j2Lo + 2 * i.1 < 3 * n + 1 then vInit ⟨j2Lo + 2 * i.1, h⟩ else 0)
  match ls.foldr (fun l opt => opt.bind (stepL3LinZ n a.1 b.1 ((l.1 * (l.1 + 1) : ℕ) : ℤ) j2Lo upC dnC)) (some w0) with
  | none => false
  | some w => w.all (fun x => x == 0)

private lemma stepL3LinZ_go_spec {n : ℕ} (a b : Fin (n + 1)) (l : Fin (n + 1))
    (fL3Z gL3Z : Fin (3 * n + 1) → Fin (n + 1) → ℤ) (vDen : ℚ) (hvDen : vDen ≠ 0) :
    ∀ (upC dnC w w' : List ℤ) (j2 : ℕ) (wPrev : ℤ) (v : Fin (3 * n + 1) → ℚ),
      upC.length = w.length → dnC.length = w.length →
      stepL3LinZ_go n a.1 b.1 ((l.1 * (l.1 + 1) : ℕ) : ℤ) j2 wPrev upC dnC w = some w' →
      (∀ (k : ℕ), k < w.length →
        ∃ hlt : j2 + 2 * k < 3 * n + 1,
          IsValidPair3 n (j2 + 2 * k) a.1 ∧ IsValidPair3 n (j2 + 2 * k) b.1 ∧
          upC.getD k 0 = fL3Z ⟨j2 + 2 * k, hlt⟩ a * fL3Z ⟨j2 + 2 * k, hlt⟩ b ∧
          dnC.getD k 0 = (if h0 : 2 ≤ j2 + 2 * k then gL3Z ⟨j2 + 2 * k - 2, by omega⟩ a * gL3Z ⟨j2 + 2 * k - 2, by omega⟩ b else 0) ∧
          v ⟨j2 + 2 * k, hlt⟩ = (w.getD k 0 : ℚ) / vDen) →
      (∀ h0 : 2 ≤ j2, (IsValidPair3 n (j2 - 2) a.1 ∧ IsValidPair3 n (j2 - 2) b.1) →
        ∃ hlt : j2 - 2 < 3 * n + 1, v ⟨j2 - 2, hlt⟩ = (wPrev : ℚ) / vDen) →
      (∀ h0 : 2 ≤ j2, ¬ (IsValidPair3 n (j2 - 2) a.1 ∧ IsValidPair3 n (j2 - 2) b.1) → wPrev = 0) →
      (∀ hlt : j2 + 2 * w.length < 3 * n + 1, ¬ (IsValidPair3 n (j2 + 2 * w.length) a.1 ∧ IsValidPair3 n (j2 + 2 * w.length) b.1)) →
      w'.length = w.length ∧
      ∀ (k : ℕ), k < w.length → ∀ (hlt : j2 + 2 * k < 3 * n + 1),
        stepL3Rat n a.1 b.1 (L3_up_fac fL3Z a b) (L3_dn_fac gL3Z a b) l v ⟨j2 + 2 * k, hlt⟩ =
          (w'.getD k 0 : ℚ) / vDen := by
  intro upC
  induction upC with
  | nil =>
    intro dnC w w' j2 wPrev v hlu hld hgo _ _ _ _
    cases w with
    | cons _ _ => simp at hlu
    | nil =>
      cases dnC with
      | cons _ _ => simp at hld
      | nil =>
        simp only [stepL3LinZ_go, Option.some.injEq] at hgo; subst hgo
        exact ⟨rfl, fun k hk => by simp at hk⟩
  | cons up us ih =>
    intro dnC w w' j2 wPrev v hlu hld hgo hspec hprev hprev0 htop
    cases w with
    | nil => simp at hlu
    | cons w0 ws =>
      cases dnC with
      | nil => simp at hld
      | cons dn ds =>
        simp only [List.length_cons, Nat.succ.injEq] at hlu hld
        unfold stepL3LinZ_go at hgo; dsimp only at hgo
        set nn : ℤ := (n * (n + 2) : ℤ)
        set aa : ℤ := (a.1 * (a.1 + 1) : ℤ)
        set bb : ℤ := (b.1 * (b.1 + 1) : ℤ)
        set lam : ℤ := ((l.1 * (l.1 + 1) : ℕ) : ℤ)
        set j : ℤ := (j2 : ℤ)
        set wNext : ℤ := ws.headD 0
        set p : ℤ × ℤ := if j2 = 0 then (768 * (nn - 2 * lam) * w0 - up * wNext, (1536 : ℤ))
          else if j2 = 1 then
            let dgNum := 12 * nn - (3 + nn - 4 * aa) * (3 + nn - 4 * bb) - 24 * lam
            (128 * dgNum * w0 - up * wNext, (3072 : ℤ))
          else
            let jj2 := j * (j + 2)
            let dgNum := 4 * jj2 * nn - (jj2 + nn - 4 * aa) * (jj2 + nn - 4 * bb) - 8 * jj2 * lam
            (32 * (j - 1) * (j + 3) * dgNum * w0 - (j - 1) * j * up * wNext - (j + 2) * (j + 3) * dn * wPrev,
              256 * (j - 1) * j * (j + 2) * (j + 3))
        have hgo' : (if (p.1 % p.2 == 0) = true then
            match stepL3LinZ_go n a.1 b.1 lam (j2 + 2) w0 us ds ws with
            | none => none
            | some rest => some ((p.1 / p.2) :: rest)
            else none) = some w' := hgo
        by_cases hmod : (p.1 % p.2 == 0) = true
        · rw [if_pos hmod] at hgo'
          cases hrec : stepL3LinZ_go n a.1 b.1 lam (j2 + 2) w0 us ds ws with
          | none => rw [hrec] at hgo'; cases hgo'
          | some rest =>
            rw [hrec] at hgo'
            have hw'_eq : w' = (p.1 / p.2) :: rest := (Option.some.inj hgo').symm
            have hih := ih ds ws rest (j2 + 2) w0 v hlu hld hrec
              (fun k hk => by
                obtain ⟨hlt, hva, hvb, hup, hdn, hv⟩ := hspec (k + 1) (Nat.succ_lt_succ hk)
                have hjeq : j2 + 2 + 2 * k = j2 + 2 * (k + 1) := by omega
                refine ⟨by omega, by rwa [hjeq], by rwa [hjeq], ?_, ?_, ?_⟩
                · simpa [hjeq] using hup
                · simpa [hjeq] using hdn
                · simpa [hjeq] using hv)
              (fun _ _ => by
                obtain ⟨hlt, _, _, _, _, hv⟩ := hspec 0 (Nat.zero_lt_succ _)
                have hlt' : j2 < 3 * n + 1 := by simpa using hlt
                exact ⟨by omega, by simpa using hv⟩)
              (fun _ hnv => by
                obtain ⟨_, hva, hvb, _, _, _⟩ := hspec 0 (Nat.zero_lt_succ _)
                exact (hnv ⟨by simpa using hva, by simpa using hvb⟩).elim)
              (fun hlt => by
                have hjeq : j2 + 2 + 2 * ws.length = j2 + 2 * (w0 :: ws).length := by simp; omega
                rw [hjeq]; exact htop (by simp; omega))
            refine ⟨by rw [hw'_eq]; simp [hih.1], fun k hk hlt => ?_⟩
            cases k with
            | zero =>
              rw [hw'_eq, List.getD_cons_zero]
              obtain ⟨hlt0, hva0, hvb0, hup0, hdn0, hv0⟩ := hspec 0 (Nat.zero_lt_succ _)
              have hjeq0 : (⟨j2 + 2 * 0, hlt⟩ : Fin (3 * n + 1)) = ⟨j2, hlt0⟩ := Fin.ext (by simp)
              rw [hjeq0]
              simp only [List.getD_cons_zero] at hup0 hdn0 hv0
              have hdiv_eq : ∀ (num den : ℤ), den ≠ 0 → (num % den == 0) = true →
                  ((num / den : ℤ) : ℚ) = (num : ℚ) / (den : ℚ) := fun num den hd hm => by
                have hdvd : den ∣ num := Int.dvd_of_emod_eq_zero (beq_iff_eq.mp hm)
                have hmul : (num / den) * den = num := Int.ediv_mul_cancel hdvd
                have hq : ((num / den : ℤ) : ℚ) * (den : ℚ) = (num : ℚ) := by exact_mod_cast hmul
                exact (eq_div_iff (by exact_mod_cast hd)).mpr hq
              unfold stepL3Rat
              rw [if_pos ⟨by simpa using hva0, by simpa using hvb0⟩]
              rw [show v ⟨j2, hlt0⟩ = (w0 : ℚ) / vDen by simpa using hv0]
              have hup_term :
                  (if h2 : j2 + 2 < 3 * n + 1 then
                    if IsValidPair3 n (j2 + 2) a.1 ∧ IsValidPair3 n (j2 + 2) b.1 then
                      L3_up_fac fL3Z a b ⟨j2, hlt0⟩ * v ⟨j2 + 2, h2⟩ else 0 else 0) =
                  L3_up_fac fL3Z a b ⟨j2, hlt0⟩ * ((wNext : ℚ) / vDen) := by
                cases ws with
                | nil =>
                  have hwN : wNext = 0 := rfl
                  rw [hwN]; simp only [Int.cast_zero, zero_div, mul_zero]
                  by_cases h2 : j2 + 2 < 3 * n + 1
                  · rw [dif_pos h2, if_neg (by simpa using htop (by simpa using h2))]
                  · rw [dif_neg h2]
                | cons w1 ws' =>
                  obtain ⟨hlt1, hva1, hvb1, _, _, hv1⟩ := hspec 1 (by simp)
                  have h2 : j2 + 2 < 3 * n + 1 := by simpa using hlt1
                  rw [dif_pos h2, if_pos ⟨by simpa using hva1, by simpa using hvb1⟩]
                  have hwN : wNext = w1 := rfl
                  have hv1' : v ⟨j2 + 2, h2⟩ = (w1 : ℚ) / vDen := by simpa using hv1
                  rw [hwN, hv1']
              have hdn_term :
                  (if h0 : 2 ≤ j2 then
                    if IsValidPair3 n (j2 - 2) a.1 ∧ IsValidPair3 n (j2 - 2) b.1 then
                      L3_dn_fac gL3Z a b ⟨j2 - 2, by omega⟩ * v ⟨j2 - 2, by omega⟩ else 0 else 0) =
                  (if h0 : 2 ≤ j2 then L3_dn_fac gL3Z a b ⟨j2 - 2, by omega⟩ * ((wPrev : ℚ) / vDen) else 0) := by
                by_cases h0 : 2 ≤ j2
                · rw [dif_pos h0, dif_pos h0]
                  by_cases hvm : IsValidPair3 n (j2 - 2) a.1 ∧ IsValidPair3 n (j2 - 2) b.1
                  · rw [if_pos hvm]; obtain ⟨_, hvprev⟩ := hprev h0 hvm; rw [hvprev]
                  · rw [if_neg hvm, hprev0 h0 hvm]; simp
                · rw [dif_neg h0, dif_neg h0]
              rw [hup_term, hdn_term]
              by_cases hJ0 : j2 = 0
              · have hp_eq : p = (768 * (nn - 2 * lam) * w0 - up * wNext, 1536) := by
                  dsimp only [p]; simp only [hJ0, ↓reduceIte]
                rw [hp_eq] at hmod ⊢; dsimp only at hmod ⊢
                rw [hdiv_eq _ 1536 (by norm_num) hmod]
                rw [dif_neg (by omega : ¬ 2 ≤ j2), add_zero]
                have hup0' : up = fL3Z ⟨j2, hlt0⟩ a * fL3Z ⟨j2, hlt0⟩ b := by simpa using hup0
                rw [hup0']
                dsimp only [L3DiagQ, L3_up_fac, nn, lam]
                simp only [hJ0, ↓reduceIte]; push_cast; field_simp [hvDen]; ring
              · by_cases hJ1 : j2 = 1
                · have hp_eq : p = (128 * (12 * nn - (3 + nn - 4 * aa) * (3 + nn - 4 * bb) - 24 * lam) * w0 - up * wNext, 3072) := by
                    dsimp only [p]; rw [if_neg hJ0, if_pos hJ1]
                  rw [hp_eq] at hmod ⊢; dsimp only at hmod ⊢
                  rw [hdiv_eq _ 3072 (by norm_num) hmod]
                  rw [dif_neg (by omega : ¬ 2 ≤ j2), add_zero]
                  have hup0' : up = fL3Z ⟨j2, hlt0⟩ a * fL3Z ⟨j2, hlt0⟩ b := by simpa using hup0
                  rw [hup0']
                  dsimp only [L3DiagQ, L3_up_fac, nn, aa, bb, lam]
                  simp only [hJ0, hJ1, ↓reduceIte]; push_cast; field_simp [hvDen]; ring
                · have hJ2ge : 2 ≤ j2 := by omega
                  have hp_eq : p = (32 * (j - 1) * (j + 3) *
                      (4 * (j * (j + 2)) * nn - (j * (j + 2) + nn - 4 * aa) * (j * (j + 2) + nn - 4 * bb) - 8 * (j * (j + 2)) * lam) * w0 -
                      (j - 1) * j * up * wNext - (j + 2) * (j + 3) * dn * wPrev,
                      256 * (j - 1) * j * (j + 2) * (j + 3)) := by
                    dsimp only [p]; rw [if_neg hJ0, if_neg hJ1]
                  rw [hp_eq] at hmod ⊢; dsimp only at hmod ⊢
                  have hden_pos : (0 : ℤ) < 256 * (j - 1) * j * (j + 2) * (j + 3) := by
                    have : (2 : ℤ) ≤ j := by dsimp only [j]; exact_mod_cast hJ2ge
                    nlinarith [mul_pos (show (0 : ℤ) < j - 1 by omega) (show (0 : ℤ) < j by omega),
                      mul_pos (show (0 : ℤ) < j + 2 by omega) (show (0 : ℤ) < j + 3 by omega)]
                  rw [hdiv_eq _ _ hden_pos.ne' hmod, dif_pos hJ2ge]
                  unfold L3DiagQ L3_up_fac L3_dn_fac; simp only [hJ0, ↓reduceIte]
                  have hup0' : up = fL3Z ⟨j2, hlt0⟩ a * fL3Z ⟨j2, hlt0⟩ b := by simpa using hup0
                  have hdn0' : dn = gL3Z ⟨j2 - 2, by omega⟩ a * gL3Z ⟨j2 - 2, by omega⟩ b := by
                    simpa [hJ2ge] using hdn0
                  rw [hup0', hdn0']
                  have hsub1 : ((j2 - 2 + 1 : ℕ) : ℚ) = (j2 : ℚ) - 1 := by
                    have : j2 - 2 + 1 = j2 - 1 := by omega
                    rw [this, Nat.cast_sub (by omega : 1 ≤ j2)]; simp
                  have hsub2 : ((j2 - 2 + 2 : ℕ) : ℚ) = (j2 : ℚ) := by
                    have : j2 - 2 + 2 = j2 := by omega
                    rw [this]
                  rw [hsub1, hsub2]
                  have hj0 : (j2 : ℚ) ≠ 0 := by positivity
                  have hjm1 : (j2 : ℚ) - 1 ≠ 0 := by
                    have h2q : (2 : ℚ) ≤ (j2 : ℚ) := by exact_mod_cast hJ2ge
                    linarith
                  have hjp2 : (j2 : ℚ) + 2 ≠ 0 := by positivity
                  have hjp3 : (j2 : ℚ) + 3 ≠ 0 := by positivity
                  dsimp only [nn, aa, bb, lam, j]; push_cast; field_simp [hvDen, hj0, hjm1, hjp2, hjp3]; ring
            | succ k' =>
              rw [hw'_eq, List.getD_cons_succ]
              have hjeq : (⟨j2 + 2 * (k' + 1), hlt⟩ : Fin (3 * n + 1)) = ⟨j2 + 2 + 2 * k', by omega⟩ :=
                Fin.ext (by dsimp; omega)
              rw [hjeq]; exact hih.2 k' (Nat.lt_of_succ_lt_succ hk) (by omega)
        · rw [if_neg hmod] at hgo'; cases hgo'

/-- Soundness of `checkPolyL3LinB`: proves `polyL3Rat ... = 0` for every `J2`. -/
lemma polyL3Rat_eq_zero_of_linB {n : ℕ} (a b : Fin (n + 1))
    (fL3Z gL3Z : Fin (3 * n + 1) → Fin (n + 1) → ℤ)
    (ls : List (Fin (n + 1))) (vDen : ℚ) (hvDen : vDen ≠ 0)
    (vInit : Fin (3 * n + 1) → ℤ)
    (hsupp : ∀ J2 : Fin (3 * n + 1), ¬ (IsValidPair3 n J2.1 a.1 ∧ IsValidPair3 n J2.1 b.1) → vInit J2 = 0)
    (hchk : checkPolyL3LinB n a b fL3Z gL3Z ls vInit = true) :
    ∀ J2 : Fin (3 * n + 1),
      polyL3Rat n a.1 b.1 (L3_up_fac fL3Z a b) (L3_dn_fac gL3Z a b) ls
        (fun J => (vInit J : ℚ) / vDen) J2 = 0 := by
  let j2Lo : ℕ := max (if 2 * a.1 ≥ n then 2 * a.1 - n else n - 2 * a.1)
                      (if 2 * b.1 ≥ n then 2 * b.1 - n else n - 2 * b.1)
  let j2Hi : ℕ := min (2 * a.1 + n) (2 * b.1 + n)
  let m : ℕ := if j2Lo ≤ j2Hi then (j2Hi - j2Lo) / 2 + 1 else 0
  have hvalid_iff : ∀ J2 : Fin (3 * n + 1),
      (IsValidPair3 n J2.1 a.1 ∧ IsValidPair3 n J2.1 b.1) ↔
      ∃ k : ℕ, k < m ∧ J2.1 = j2Lo + 2 * k := by
    intro J2; unfold IsValidPair3
    have ha := a.2; have hb := b.2
    dsimp only [j2Lo, j2Hi, m]
    constructor
    · rintro ⟨⟨_, hp, h1, h2, h3⟩, ⟨_, _, h4, h5, h6⟩⟩
      have hlo : j2Lo ≤ J2.1 := by dsimp only [j2Lo]; split_ifs <;> omega
      have hhi : J2.1 ≤ j2Hi := by dsimp only [j2Hi]; omega
      have hpar_lo : j2Lo % 2 = n % 2 := by dsimp only [j2Lo]; split_ifs <;> omega
      have hm_le : j2Lo ≤ j2Hi := le_trans hlo hhi
      refine ⟨(J2.1 - j2Lo) / 2, ?_, ?_⟩
      · rw [if_pos hm_le]; omega
      · omega
    · rintro ⟨k, hk, hEq⟩
      by_cases hle : j2Lo ≤ j2Hi
      · rw [if_pos hle] at hk
        have hpar_lo : j2Lo % 2 = n % 2 := by dsimp only [j2Lo]; split_ifs <;> omega
        have hpar_hi : j2Hi % 2 = n % 2 := by dsimp only [j2Hi]; omega
        have h1 : j2Lo + 2 * k ≤ j2Hi := by omega
        dsimp only [j2Lo, j2Hi] at hEq h1 hle
        split_ifs at hEq h1 hle <;> refine ⟨⟨by omega, by omega, by omega, by omega, by omega⟩,
          ⟨by omega, by omega, by omega, by omega, by omega⟩⟩
      · rw [if_neg hle] at hk; omega
  let upC : List ℤ := (List.finRange m).map (fun i =>
    if h : j2Lo + 2 * i.1 < 3 * n + 1 then fL3Z ⟨j2Lo + 2 * i.1, h⟩ a * fL3Z ⟨j2Lo + 2 * i.1, h⟩ b else 0)
  let dnC : List ℤ := (List.finRange m).map (fun i =>
    if h0 : 2 ≤ j2Lo + 2 * i.1 then
      if h1 : j2Lo + 2 * i.1 - 2 < 3 * n + 1 then
        gL3Z ⟨j2Lo + 2 * i.1 - 2, h1⟩ a * gL3Z ⟨j2Lo + 2 * i.1 - 2, h1⟩ b
      else 0
    else 0)
  let w0 : List ℤ := (List.finRange m).map (fun i =>
    if h : j2Lo + 2 * i.1 < 3 * n + 1 then vInit ⟨j2Lo + 2 * i.1, h⟩ else 0)
  have hpoly_supp : ∀ (ks : List (Fin (n + 1))) (J2 : Fin (3 * n + 1)),
      ¬ (IsValidPair3 n J2.1 a.1 ∧ IsValidPair3 n J2.1 b.1) →
      polyL3Rat n a.1 b.1 (L3_up_fac fL3Z a b) (L3_dn_fac gL3Z a b) ks (fun J => (vInit J : ℚ) / vDen) J2 = 0 := by
    intro ks
    induction ks with
    | nil => intro J2 hnv; simp [polyL3Rat, hsupp J2 hnv]
    | cons l ks _ => intro J2 hnv; simp [polyL3Rat, stepL3Rat, hnv]
  have hfold : ∀ (ks : List (Fin (n + 1))) (w : List ℤ),
      ks.foldr (fun l opt => opt.bind (stepL3LinZ n a.1 b.1 ((l.1 * (l.1 + 1) : ℕ) : ℤ) j2Lo upC dnC)) (some w0) = some w →
      w.length = m ∧
      ∀ (k : ℕ), k < m → ∀ (hlt : j2Lo + 2 * k < 3 * n + 1),
        polyL3Rat n a.1 b.1 (L3_up_fac fL3Z a b) (L3_dn_fac gL3Z a b) ks
          (fun J => (vInit J : ℚ) / vDen) ⟨j2Lo + 2 * k, hlt⟩ = (w.getD k 0 : ℚ) / vDen := by
    intro ks
    induction ks with
    | nil =>
      intro w hw
      simp only [List.foldr_nil, Option.some.injEq] at hw; subst hw
      refine ⟨by simp [w0], fun k hk hlt => ?_⟩
      have hget := list_map_finRange_getD (fun i : Fin m =>
        if h : j2Lo + 2 * i.1 < 3 * n + 1 then vInit ⟨j2Lo + 2 * i.1, h⟩ else 0) ⟨k, hk⟩
      rw [polyL3Rat, List.foldr_nil, show w0.getD k 0 = _ from hget, dif_pos hlt]
    | cons l ks ih =>
      intro w hw
      simp only [List.foldr_cons] at hw
      cases hprev : ks.foldr (fun l opt => opt.bind (stepL3LinZ n a.1 b.1 ((l.1 * (l.1 + 1) : ℕ) : ℤ) j2Lo upC dnC)) (some w0) with
      | none => rw [hprev] at hw; cases hw
      | some w_prev =>
        rw [hprev, Option.bind_some] at hw
        unfold stepL3LinZ at hw
        obtain ⟨hlen, hval⟩ := ih w_prev hprev
        have hgo := stepL3LinZ_go_spec a b l fL3Z gL3Z vDen hvDen upC dnC w_prev w j2Lo 0 _
          (by simp [upC, hlen]) (by simp [dnC, hlen]) hw
          (fun k hk => by
            have hkm : k < m := by omega
            have hlt : j2Lo + 2 * k < 3 * n + 1 := by
              have hle : j2Lo ≤ j2Hi := by by_contra h; dsimp only [m] at hkm; rw [if_neg h] at hkm; omega
              have h1 : j2Lo + 2 * k ≤ j2Hi := by dsimp only [m] at hkm; rw [if_pos hle] at hkm; omega
              have ha := a.2; have hb := b.2; dsimp only [j2Hi] at h1; omega
            have hv := (hvalid_iff ⟨j2Lo + 2 * k, hlt⟩).mpr ⟨k, hkm, rfl⟩
            refine ⟨hlt, hv.1, hv.2, ?_, ?_, hval k hkm hlt⟩
            · have h1 := list_map_finRange_getD (fun i : Fin m =>
                if h : j2Lo + 2 * i.1 < 3 * n + 1 then fL3Z ⟨j2Lo + 2 * i.1, h⟩ a * fL3Z ⟨j2Lo + 2 * i.1, h⟩ b else 0) ⟨k, hkm⟩
              dsimp only at h1; rw [show upC.getD k 0 = _ from h1, dif_pos hlt]
            · have h1 := list_map_finRange_getD (fun i : Fin m =>
                if h0 : 2 ≤ j2Lo + 2 * i.1 then
                  if h1 : j2Lo + 2 * i.1 - 2 < 3 * n + 1 then
                    gL3Z ⟨j2Lo + 2 * i.1 - 2, h1⟩ a * gL3Z ⟨j2Lo + 2 * i.1 - 2, h1⟩ b
                  else 0 else 0) ⟨k, hkm⟩
              dsimp only at h1; rw [show dnC.getD k 0 = _ from h1]
              by_cases h0 : 2 ≤ j2Lo + 2 * k
              · rw [dif_pos h0, dif_pos h0, dif_pos (by omega)]
              · rw [dif_neg h0, dif_neg h0])
          (fun h0 hvm => by
            exfalso
            have hlt : j2Lo - 2 < 3 * n + 1 := by
              have ha := a.2; have hb := b.2; dsimp only [j2Lo]; split_ifs <;> omega
            obtain ⟨k, _, hk⟩ := (hvalid_iff ⟨j2Lo - 2, hlt⟩).mp hvm
            dsimp only at hk; omega)
          (fun _ _ => rfl)
          (fun hlt hvm => by
            obtain ⟨k, hk, hEq⟩ := (hvalid_iff ⟨j2Lo + 2 * w_prev.length, hlt⟩).mp hvm
            dsimp only at hEq; omega)
        exact ⟨by rw [hgo.1, hlen], fun k hk hlt => hgo.2 k (by omega) hlt⟩
  unfold checkPolyL3LinB at hchk; dsimp only at hchk
  cases hres : ls.foldr (fun l opt => opt.bind (stepL3LinZ n a.1 b.1 ((l.1 * (l.1 + 1) : ℕ) : ℤ) j2Lo upC dnC)) (some w0) with
  | none => rw [hres] at hchk; cases hchk
  | some w =>
    rw [hres] at hchk
    obtain ⟨hlen, hval⟩ := hfold ls w hres
    intro J2
    by_cases hv : IsValidPair3 n J2.1 a.1 ∧ IsValidPair3 n J2.1 b.1
    · obtain ⟨k, hk, hEq⟩ := (hvalid_iff J2).mp hv
      have hJ : J2 = ⟨j2Lo + 2 * k, by omega⟩ := Fin.ext hEq
      rw [hJ, hval k hk (by omega)]
      have hltw : k < w.length := by omega
      have h0 : w.getD k 0 = 0 := by
        rw [list_getD_eq_getElem _ _ _ hltw]
        exact beq_iff_eq.mp (List.all_eq_true.mp hchk _ (List.getElem_mem hltw))
      rw [h0]; simp
    · exact hpoly_supp ls J2 hv

/-! ### Part 6: Pure-`ℤ` Global `mza` and `O(dim³)` Per-`J2` Stationarity Check -/

/-- Integer-scaled `mu_A` numerator: `muAZ k = 2 * DF * roundDen * mu_A k`. -/
def muAZ (n : ℕ) (DF : ℤ) (FInt : Fin (n + 1) → Fin (n + 1) → ℤ)
    (lamNum : Fin (3 * (n + 1)) → ℤ) (k : Fin (n + 1)) : ℤ :=
  -2 * DF * lamNum ⟨k.1, by omega⟩ +
  DF * lamNum ⟨(n + 1) + k.1, by omega⟩ -
  2 * sumFinZ (n + 1) (fun l => lamNum ⟨(n + 1) + l.1, by omega⟩ * MIntOfF FInt l k) -
  2 * sumFinZ (n + 1) (fun l =>
    lamNum ⟨2 * (n + 1) + l.1, by omega⟩ * MIntOfF FInt l k * (if k.1 % 2 = 0 then 1 else -1))

/-- Pure-`ℤ` check certifying `mzaNum a / mzaDen = (∑ l, mu_A l * F_mat l a) / 2`. -/
def checkMzaB (n : ℕ) (DF roundDen mzaDen : ℤ)
    (FInt : Fin (n + 1) → Fin (n + 1) → ℤ)
    (lamNum : Fin (3 * (n + 1)) → ℤ)
    (mzaNum : Fin (n + 1) → ℤ) : Bool :=
  let muList : List ℤ := (List.finRange (n + 1)).map (muAZ n DF FInt lamNum)
  decide (0 < mzaDen) &&
  allFin (fun a : Fin (n + 1) =>
    mzaNum a * (4 * DF * DF * roundDen) ==
      mzaDen * sumFinZ (n + 1) (fun l => muList.getD l.1 0 * FInt l a))

lemma mza_eq_of_checkB {n : ℕ} (DF roundDen mzaDen : ℤ)
    (hDF : 0 < DF) (hRD : 0 < roundDen)
    (FInt : Fin (n + 1) → Fin (n + 1) → ℤ)
    (lamNum : Fin (3 * (n + 1)) → ℤ)
    (mzaNum : Fin (n + 1) → ℤ)
    (hchk : checkMzaB n DF roundDen mzaDen FInt lamNum mzaNum = true) :
    let F : Fin (n + 1) → Fin (n + 1) → ℚ := fun l a => (FInt l a : ℚ) / (DF : ℚ)
    let M : Fin (n + 1) → Fin (n + 1) → ℚ := fun l a => (MIntOfF FInt l a : ℚ) / (DF : ℚ)
    let lam : Fin (3 * (n + 1)) → ℚ := fun i => (lamNum i : ℚ) / (roundDen : ℚ)
    let mu_A : Fin (n + 1) → ℚ := fun k =>
      -lam ⟨k.1, by omega⟩ +
      lam ⟨(n + 1) + k.1, by omega⟩ / 2 -
      ∑ l : Fin (n + 1), lam ⟨(n + 1) + l.1, by omega⟩ * M l k -
      ∑ l : Fin (n + 1), lam ⟨2 * (n + 1) + l.1, by omega⟩ * M l k *
        (if k.1 % 2 = 0 then 1 else -1)
    0 < mzaDen ∧ ∀ a : Fin (n + 1),
      ((∑ l : Fin (n + 1), mu_A l * F l a) / 2) = (mzaNum a : ℚ) / (mzaDen : ℚ) := by
  intro F M lam mu_A
  simp only [checkMzaB, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨hmzaPos, hAll⟩
  have hDFne : (DF : ℚ) ≠ 0 := (show (0 : ℚ) < (DF : ℚ) by exact_mod_cast hDF).ne'
  have hRDne : (roundDen : ℚ) ≠ 0 := (show (0 : ℚ) < (roundDen : ℚ) by exact_mod_cast hRD).ne'
  have hMne : (mzaDen : ℚ) ≠ 0 := (show (0 : ℚ) < (mzaDen : ℚ) by exact_mod_cast hmzaPos).ne'
  have hmu : ∀ k : Fin (n + 1), mu_A k = (muAZ n DF FInt lamNum k : ℚ) / (2 * (DF : ℚ) * (roundDen : ℚ)) := by
    intro k
    dsimp only [mu_A, muAZ, lam, M]
    have hs1 : (∑ l : Fin (n + 1), ((lamNum ⟨(n + 1) + l.1, by omega⟩ : ℚ) / (roundDen : ℚ)) *
          ((MIntOfF FInt l k : ℚ) / (DF : ℚ))) =
        ((sumFinZ (n + 1) (fun l => lamNum ⟨(n + 1) + l.1, by omega⟩ * MIntOfF FInt l k) : ℤ) : ℚ) /
          ((roundDen : ℚ) * (DF : ℚ)) := by
      rw [sumFinZ_cast_rat, Finset.sum_div]
      refine Finset.sum_congr rfl (fun l _ => by push_cast; field_simp [hRDne, hDFne])
    have hs2 : (∑ l : Fin (n + 1), ((lamNum ⟨2 * (n + 1) + l.1, by omega⟩ : ℚ) / (roundDen : ℚ)) *
          ((MIntOfF FInt l k : ℚ) / (DF : ℚ)) * (if k.1 % 2 = 0 then (1 : ℚ) else -1)) =
        ((sumFinZ (n + 1) (fun l => lamNum ⟨2 * (n + 1) + l.1, by omega⟩ * MIntOfF FInt l k *
          (if k.1 % 2 = 0 then (1 : ℤ) else -1)) : ℤ) : ℚ) / ((roundDen : ℚ) * (DF : ℚ)) := by
      rw [sumFinZ_cast_rat, Finset.sum_div]
      refine Finset.sum_congr rfl (fun l _ => by
        by_cases hk : k.1 % 2 = 0 <;> simp only [hk, ↓reduceIte] <;> push_cast <;> field_simp [hRDne, hDFne])
    rw [hs1, hs2]; push_cast; field_simp [hDFne, hRDne]
  refine ⟨hmzaPos, fun a => ?_⟩
  have hz := beq_iff_eq.mp (allFin_true hAll a)
  have hmuArr : ∀ l : Fin (n + 1), ((List.finRange (n + 1)).map (muAZ n DF FInt lamNum)).getD l.1 0 = muAZ n DF FInt lamNum l :=
    list_map_finRange_getD _
  simp_rw [hmuArr] at hz
  have hq := congrArg (Int.cast (R := ℚ)) hz
  simp only [Int.cast_mul, sumFinZ_cast_rat, Int.cast_ofNat] at hq
  have hsum : (∑ l : Fin (n + 1), mu_A l * F l a) / 2 =
      (∑ l : Fin (n + 1), ((muAZ n DF FInt lamNum l * FInt l a : ℤ) : ℚ)) /
        (4 * (DF : ℚ) * (DF : ℚ) * (roundDen : ℚ)) := by
    simp_rw [hmu]; dsimp only [F]
    rw [Finset.sum_div, Finset.sum_div]
    refine Finset.sum_congr rfl (fun l _ => by push_cast; field_simp [hDFne, hRDne]; ring)
  rw [hsum]
  have hden_ne : (4 * (DF : ℚ) * (DF : ℚ) * (roundDen : ℚ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hDFne) hDFne) hRDne
  rw [div_eq_div_iff hden_ne hMne]; push_cast at hq ⊢; linarith

/-- Algebraic 6× simplification of `dualStatRHS` on positive-parity `(r, c)`. -/
private lemma dualStatRHS_pos_eq {n : ℕ}
    (Rp CZ : Fin (3 * n + 1) → Fin (n + 1) → Fin (n + 1) → ℚ)
    (J2 : Fin (3 * n + 1)) (r c : Fin (n + 1))
    (hr : IsValidPair3 n J2.1 r.1) (hc : IsValidPair3 n J2.1 c.1)
    (hpr : (n - r.1) % 2 = 0) (hpc : (n - c.1) % 2 = 0) :
    let CZ_sym : Fin (n + 1) → Fin (n + 1) → ℚ := fun a b => (CZ J2 a b + CZ J2 b a) / 2
    dualStatRHS n Rp CZ J2 r c =
    (CZ_sym r c +
      2 * (∑ a : Fin (n + 1), Rp J2 a r *
        (∑ b : Fin (n + 1), if (n - b.1) % 2 = (n - a.1) % 2 then CZ_sym a b * Rp J2 b c else 0))) / 3 := by
  intro CZ_sym
  dsimp only [dualStatRHS]
  have hq0 : (∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
      (if a = r ∧ IsValidPair3 n J2.1 a.1 then (1 : ℚ) else 0) * CZ_sym a b *
      (if b = c ∧ IsValidPair3 n J2.1 b.1 then (1 : ℚ) else 0)) = CZ_sym r c := by
    rw [Finset.sum_eq_single r]
    · rw [Finset.sum_eq_single c]
      · simp [hr, hc]
      · intro b _ hne; simp [hne]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro a _ hne; exact Finset.sum_eq_zero (fun b _ => by simp [hne])
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hq1 : (∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
      (if a = r ∧ IsValidPair3 n J2.1 a.1 then (if (n - a.1) % 2 = 0 then (1 : ℚ) else -1) else 0) *
      CZ_sym a b *
      (if b = c ∧ IsValidPair3 n J2.1 b.1 then (if (n - b.1) % 2 = 0 then (1 : ℚ) else -1) else 0)) = CZ_sym r c := by
    rw [Finset.sum_eq_single r]
    · rw [Finset.sum_eq_single c]
      · simp [hr, hc, hpr, hpc]
      · intro b _ hne; simp [hne]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro a _ hne; exact Finset.sum_eq_zero (fun b _ => by simp [hne])
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hq4 : (∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
      (Rp J2 a r * (if (n - r.1) % 2 = 0 then (1 : ℚ) else -1)) * CZ_sym a b *
      (Rp J2 b c * (if (n - c.1) % 2 = 0 then (1 : ℚ) else -1))) =
      ∑ a : Fin (n + 1), ∑ b : Fin (n + 1), Rp J2 a r * CZ_sym a b * Rp J2 b c := by
    simp only [hpr, hpc, ↓reduceIte, mul_one]
  have hq5 : (∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
      ((if (n - a.1) % 2 = 0 then (1 : ℚ) else -1) * Rp J2 a r * (if (n - r.1) % 2 = 0 then (1 : ℚ) else -1)) *
      CZ_sym a b *
      ((if (n - b.1) % 2 = 0 then (1 : ℚ) else -1) * Rp J2 b c * (if (n - c.1) % 2 = 0 then (1 : ℚ) else -1))) =
      ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
        ((if (n - a.1) % 2 = 0 then (1 : ℚ) else -1) * Rp J2 a r) * CZ_sym a b *
        ((if (n - b.1) % 2 = 0 then (1 : ℚ) else -1) * Rp J2 b c) := by
    simp only [hpr, hpc, ↓reduceIte, mul_one]
  have hcomb : (∑ a : Fin (n + 1), ∑ b : Fin (n + 1), Rp J2 a r * CZ_sym a b * Rp J2 b c) +
      (∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
        ((if (n - a.1) % 2 = 0 then (1 : ℚ) else -1) * Rp J2 a r) * CZ_sym a b *
        ((if (n - b.1) % 2 = 0 then (1 : ℚ) else -1) * Rp J2 b c)) =
      2 * (∑ a : Fin (n + 1), Rp J2 a r *
        (∑ b : Fin (n + 1), if (n - b.1) % 2 = (n - a.1) % 2 then CZ_sym a b * Rp J2 b c else 0)) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    have ha2 : (n - a.1) % 2 = 0 ∨ (n - a.1) % 2 = 1 := Nat.mod_two_eq_zero_or_one _
    have hb2 : (n - b.1) % 2 = 0 ∨ (n - b.1) % 2 = 1 := Nat.mod_two_eq_zero_or_one _
    rcases ha2 with ha0 | ha1 <;> rcases hb2 with hb0 | hb1
    · simp [ha0, hb0]; ring
    · simp [ha0, hb1]
    · simp [ha1, hb0]
    · simp [ha1, hb1]; ring
  rw [hq0, hq1, hq4, hq5]
  linarith [hcomb]

private def statCzList (n : ℕ) (J2 : Fin (3 * n + 1))
    (y0Num kY0 kMza kWR kW2 kU : ℤ)
    (dNum mzaNum : Fin (n + 1) → ℤ)
    (rpNum wNum uNum : Fin (n + 1) → Fin (n + 1) → ℤ) : List (List ℤ) :=
  let wList : List (List ℤ) :=
    (List.finRange (n + 1)).map (fun c => (List.finRange (n + 1)).map (fun a =>
      if isValidPair3B n J2.1 c.1 && isValidPair3B n J2.1 a.1 then wNum c a else 0))
  (List.finRange (n + 1)).map (fun a => (List.finRange (n + 1)).map (fun b =>
    if isValidPair3B n J2.1 a.1 && isValidPair3B n J2.1 b.1 then
      (if a = b ∧ IsValidPair3 n J2.1 a.1 then
        (kY0 * y0Num + kMza * mzaNum a) * ((J2.1 + 1 : ℕ) : ℤ) * dNum a else 0) +
      kWR * sumFinZ (n + 1) (fun c =>
        if isValidPair3B n J2.1 c.1 then
          let wca := (wList.getD c.1 []).getD a.1 0
          if wca == 0 then 0 else wca * rpNum c b
        else 0) -
      kW2 * ((wList.getD b.1 []).getD a.1 0) -
      kU * (if a.1 ≤ b.1 then uNum a b else uNum b a)
    else 0))

private def statTmpList (n : ℕ) (J2 : Fin (3 * n + 1))
    (czList : List (List ℤ)) (rpNum : Fin (n + 1) → Fin (n + 1) → ℤ) : List (List ℤ) :=
  (List.finRange (n + 1)).map (fun a => (List.finRange (n + 1)).map (fun c =>
    if isValidPair3B n J2.1 a.1 && isValidPair3B n J2.1 c.1 && decide ((n - c.1) % 2 = 0) then
      sumFinZ (n + 1) (fun b =>
        if isValidPair3B n J2.1 b.1 && decide ((n - b.1) % 2 = (n - a.1) % 2) then
          ((czList.getD a.1 []).getD b.1 0 + (czList.getD b.1 []).getD a.1 0) * rpNum b c
        else 0)
    else 0))

/-- Fast `O(dim³)` pure-`ℤ` stationarity checker for a single valid `J2` (`J2.1 % 2 = n % 2`). -/
def checkStatBlockB (n : ℕ) (J2 : Fin (3 * n + 1))
    (y0Num roundDen dDen mzaDen DW DU rpDen sjDen : ℤ)
    (czDen kY0 kMza kWR kW2 kU : ℤ)
    (dNum mzaNum : Fin (n + 1) → ℤ)
    (rpNum : Fin (n + 1) → Fin (n + 1) → ℤ)
    (wNum : Fin (n + 1) → Fin (n + 1) → ℤ)
    (uNum : Fin (n + 1) → Fin (n + 1) → ℤ)
    (sjNum : Fin (n + 1) → Fin (n + 1) → ℤ) : Bool :=
  let okMult : Bool :=
    decide (0 < czDen ∧ 0 < sjDen) &&
    (kY0 * (roundDen * dDen) == czDen) &&
    (kMza * (mzaDen * dDen) == czDen) &&
    (kWR * (DW * rpDen) == czDen) &&
    (kW2 * (2 * DW) == czDen) &&
    (kU * DU == czDen)
  if !okMult then false else
  let czList := statCzList n J2 y0Num kY0 kMza kWR kW2 kU dNum mzaNum rpNum wNum uNum
  let tmpList := statTmpList n J2 czList rpNum
  allFin (fun r : Fin (n + 1) => allFin (fun c : Fin (n + 1) =>
    if isValidPair3B n J2.1 r.1 && isValidPair3B n J2.1 c.1 &&
        decide ((n - r.1) % 2 = 0) && decide ((n - c.1) % 2 = 0) then
      let quadZ : ℤ :=
        rpDen * rpDen * ((czList.getD r.1 []).getD c.1 0 + (czList.getD c.1 []).getD r.1 0) +
        2 * sumFinZ (n + 1) (fun a =>
          if isValidPair3B n J2.1 a.1 then rpNum a r * ((tmpList.getD a.1 []).getD c.1 0) else 0)
      6 * czDen * rpDen * rpDen * sjNum r c == sjDen * quadZ
    else true))

/-- Soundness of `checkStatBlockB`: proves `hStat` for a single valid `J2`. -/
lemma statBlock_of_checkB {n : ℕ} (J2 : Fin (3 * n + 1))
    (y0Num roundDen dDen mzaDen DW DU rpDen sjDen : ℤ)
    (hRD : 0 < roundDen) (hDD : 0 < dDen) (hMD : 0 < mzaDen)
    (hDW : 0 < DW) (hDU : 0 < DU) (hRpD : 0 < rpDen)
    (czDen kY0 kMza kWR kW2 kU : ℤ)
    (dNum mzaNum : Fin (n + 1) → ℤ)
    (rpNum wNum uNum sjNum : Fin (n + 1) → Fin (n + 1) → ℤ)
    (hRp_zero : ∀ a b : Fin (n + 1), ¬ (IsValidPair3 n J2.1 a.1 ∧ IsValidPair3 n J2.1 b.1) → rpNum a b = 0)
    (d : Fin (3 * n + 1) → Fin (n + 1) → ℚ)
    (Rp : Fin (3 * n + 1) → Fin (n + 1) → Fin (n + 1) → ℚ)
    (W_eq13 U_ppt : Fin (n + 1) → Fin (n + 1) → Fin (3 * n + 1) → ℚ)
    (F_mat M_mat : Fin (n + 1) → Fin (n + 1) → ℚ)
    (lam : Fin (3 * (n + 1)) → ℚ)
    (hd_eq : ∀ a : Fin (n + 1), d J2 a = (dNum a : ℚ) / (dDen : ℚ))
    (hRp_eq : ∀ a b : Fin (n + 1), Rp J2 a b = (rpNum a b : ℚ) / (rpDen : ℚ))
    (hW_eq : ∀ a b : Fin (n + 1), W_eq13 a b J2 = (wNum a b : ℚ) / (DW : ℚ))
    (hU_eq : ∀ a b : Fin (n + 1), U_ppt a b J2 = (uNum a b : ℚ) / (DU : ℚ))
    (hmza_eq : ∀ a : Fin (n + 1),
      let mu_A : Fin (n + 1) → ℚ := fun k =>
        -lam ⟨k.1, by omega⟩ +
        lam ⟨(n + 1) + k.1, by omega⟩ / 2 -
        ∑ l : Fin (n + 1), lam ⟨(n + 1) + l.1, by omega⟩ * M_mat l k -
        ∑ l : Fin (n + 1), lam ⟨2 * (n + 1) + l.1, by omega⟩ * M_mat l k *
          (if k.1 % 2 = 0 then 1 else -1)
      ((∑ l : Fin (n + 1), mu_A l * F_mat l a) / 2) = (mzaNum a : ℚ) / (mzaDen : ℚ))
    (hchk : checkStatBlockB n J2 y0Num roundDen dDen mzaDen DW DU rpDen sjDen
      czDen kY0 kMza kWR kW2 kU dNum mzaNum rpNum wNum uNum sjNum = true) :
    ∀ r c : Fin (n + 1), IsValidPair3 n J2.1 r.1 → IsValidPair3 n J2.1 c.1 →
      (n - r.1) % 2 = 0 → (n - c.1) % 2 = 0 →
      (sjNum r c : ℚ) / (sjDen : ℚ) =
        dualStatRHS n Rp (dualCZ n ((y0Num : ℚ) / (roundDen : ℚ)) d Rp W_eq13 F_mat M_mat lam U_ppt) J2 r c := by
  unfold checkStatBlockB at hchk
  dsimp only at hchk
  set okMult : Bool :=
    decide (0 < czDen ∧ 0 < sjDen) &&
    (kY0 * (roundDen * dDen) == czDen) &&
    (kMza * (mzaDen * dDen) == czDen) &&
    (kWR * (DW * rpDen) == czDen) &&
    (kW2 * (2 * DW) == czDen) &&
    (kU * DU == czDen)
  have hok : okMult = true := by
    cases h : okMult
    · rw [h] at hchk; simp at hchk
    · rfl
  rw [hok] at hchk; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
  simp only [okMult, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨hczPos, hsjPos⟩, hkY0⟩, hkMza⟩, hkWR⟩, hkW2⟩, hkU⟩
  have hczNe : (czDen : ℚ) ≠ 0 := (show (0 : ℚ) < (czDen : ℚ) by exact_mod_cast hczPos).ne'
  have hsjNe : (sjDen : ℚ) ≠ 0 := (show (0 : ℚ) < (sjDen : ℚ) by exact_mod_cast hsjPos).ne'
  have hRDne : (roundDen : ℚ) ≠ 0 := (show (0 : ℚ) < (roundDen : ℚ) by exact_mod_cast hRD).ne'
  have hDDne : (dDen : ℚ) ≠ 0 := (show (0 : ℚ) < (dDen : ℚ) by exact_mod_cast hDD).ne'
  have hMDne : (mzaDen : ℚ) ≠ 0 := (show (0 : ℚ) < (mzaDen : ℚ) by exact_mod_cast hMD).ne'
  have hDWne : (DW : ℚ) ≠ 0 := (show (0 : ℚ) < (DW : ℚ) by exact_mod_cast hDW).ne'
  have hDUne : (DU : ℚ) ≠ 0 := (show (0 : ℚ) < (DU : ℚ) by exact_mod_cast hDU).ne'
  have hRpNe : (rpDen : ℚ) ≠ 0 := (show (0 : ℚ) < (rpDen : ℚ) by exact_mod_cast hRpD).ne'
  let CZ := dualCZ n ((y0Num : ℚ) / (roundDen : ℚ)) d Rp W_eq13 F_mat M_mat lam U_ppt
  let wList : List (List ℤ) :=
    (List.finRange (n + 1)).map (fun c => (List.finRange (n + 1)).map (fun a =>
      if isValidPair3B n J2.1 c.1 && isValidPair3B n J2.1 a.1 then wNum c a else 0))
  have hwArr : ∀ c a : Fin (n + 1), IsValidPair3 n J2.1 c.1 → IsValidPair3 n J2.1 a.1 →
      (wList.getD c.1 []).getD a.1 0 = wNum c a := fun c a hc ha => by
    rw [list_map_finRange_getD2]
    simp [(isValidPair3B_eq_true_iff _ _ _).mpr hc, (isValidPair3B_eq_true_iff _ _ _).mpr ha]
  let czZ (a b : Fin (n + 1)) : ℤ :=
    (if a = b ∧ IsValidPair3 n J2.1 a.1 then
      (kY0 * y0Num + kMza * mzaNum a) * ((J2.1 + 1 : ℕ) : ℤ) * dNum a else 0) +
    kWR * sumFinZ (n + 1) (fun c =>
      if isValidPair3B n J2.1 c.1 then
        let wca := (wList.getD c.1 []).getD a.1 0
        if wca == 0 then 0 else wca * rpNum c b
      else 0) -
    kW2 * ((wList.getD b.1 []).getD a.1 0) -
    kU * (if a.1 ≤ b.1 then uNum a b else uNum b a)
  have hcz_eq : ∀ a b : Fin (n + 1), IsValidPair3 n J2.1 a.1 → IsValidPair3 n J2.1 b.1 →
      CZ J2 a b = (czZ a b : ℚ) / (czDen : ℚ) := by
    intro a b ha hb
    have hk1 : (kY0 : ℚ) / (czDen : ℚ) = ((roundDen : ℚ) * (dDen : ℚ))⁻¹ := by
      have hq : (kY0 : ℚ) * ((roundDen : ℚ) * (dDen : ℚ)) = (czDen : ℚ) := by exact_mod_cast hkY0
      field_simp [hczNe, hRDne, hDDne]; linarith
    have hk2 : (kMza : ℚ) / (czDen : ℚ) = ((mzaDen : ℚ) * (dDen : ℚ))⁻¹ := by
      have hq : (kMza : ℚ) * ((mzaDen : ℚ) * (dDen : ℚ)) = (czDen : ℚ) := by exact_mod_cast hkMza
      field_simp [hczNe, hMDne, hDDne]; linarith
    have hk3 : (kWR : ℚ) / (czDen : ℚ) = ((DW : ℚ) * (rpDen : ℚ))⁻¹ := by
      have hq : (kWR : ℚ) * ((DW : ℚ) * (rpDen : ℚ)) = (czDen : ℚ) := by exact_mod_cast hkWR
      field_simp [hczNe, hDWne, hRpNe]; linarith
    have hk4 : (kW2 : ℚ) / (czDen : ℚ) = (2 * (DW : ℚ))⁻¹ := by
      have hq : (kW2 : ℚ) * (2 * (DW : ℚ)) = (czDen : ℚ) := by exact_mod_cast hkW2
      field_simp [hczNe, hDWne]; linarith
    have hk5 : (kU : ℚ) / (czDen : ℚ) = (DU : ℚ)⁻¹ := by
      have hq : (kU : ℚ) * (DU : ℚ) = (czDen : ℚ) := by exact_mod_cast hkU
      field_simp [hczNe, hDUne]; linarith
    dsimp only [CZ, dualCZ, czZ]
    rw [hmza_eq a, hd_eq a, hW_eq b a, hwArr b a hb ha]
    simp_rw [hW_eq, hRp_eq, hU_eq]
    have hsumWR : (∑ c : Fin (n + 1), ((wNum c a : ℚ) / (DW : ℚ)) * ((rpNum c b : ℚ) / (rpDen : ℚ))) =
        ((kWR * sumFinZ (n + 1) (fun c =>
          if isValidPair3B n J2.1 c.1 then
            let wca := (wList.getD c.1 []).getD a.1 0
            if wca == 0 then 0 else wca * rpNum c b
          else 0) : ℤ) : ℚ) / (czDen : ℚ) := by
      rw [Int.cast_mul, sumFinZ_cast_rat, mul_div_right_comm, hk3, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      by_cases hc : IsValidPair3 n J2.1 c.1
      · have hvc := (isValidPair3B_eq_true_iff _ _ _).mpr hc
        simp only [hvc, ↓reduceIte, hwArr c a hc ha]
        by_cases hw0 : wNum c a = 0
        · simp [hw0]
        · have hbf : (wNum c a == 0) = false := beq_false_of_ne hw0
          simp only [hbf, Bool.false_eq_true, ↓reduceIte]; push_cast; field_simp [hDWne, hRpNe]
      · have hvc : isValidPair3B n J2.1 c.1 = false := by
          cases h : isValidPair3B n J2.1 c.1
          · rfl
          · exact (hc ((isValidPair3B_eq_true_iff _ _ _).mp h)).elim
        have hr0 : rpNum c b = 0 := hRp_zero c b (fun h => hc h.1)
        simp [hvc, hr0]
    have hdiag : (if a = b ∧ IsValidPair3 n J2.1 a.1 then
          ((y0Num : ℚ) / (roundDen : ℚ) + (mzaNum a : ℚ) / (mzaDen : ℚ)) *
            ((J2.1 + 1 : ℕ) : ℚ) * ((dNum a : ℚ) / (dDen : ℚ)) else 0) =
        ((if a = b ∧ IsValidPair3 n J2.1 a.1 then
          (kY0 * y0Num + kMza * mzaNum a) * ((J2.1 + 1 : ℕ) : ℤ) * dNum a else 0 : ℤ) : ℚ) / (czDen : ℚ) := by
      split_ifs with h
      · have h1 : (y0Num : ℚ) / (roundDen : ℚ) * ((dNum a : ℚ) / (dDen : ℚ)) =
            (kY0 : ℚ) * (y0Num : ℚ) * (dNum a : ℚ) / (czDen : ℚ) := by
          have : (kY0 : ℚ) * (y0Num : ℚ) * (dNum a : ℚ) / (czDen : ℚ) =
              ((kY0 : ℚ) / (czDen : ℚ)) * ((y0Num : ℚ) * (dNum a : ℚ)) := by ring
          rw [this, hk1]; field_simp [hRDne, hDDne]
        have h2 : (mzaNum a : ℚ) / (mzaDen : ℚ) * ((dNum a : ℚ) / (dDen : ℚ)) =
            (kMza : ℚ) * (mzaNum a : ℚ) * (dNum a : ℚ) / (czDen : ℚ) := by
          have : (kMza : ℚ) * (mzaNum a : ℚ) * (dNum a : ℚ) / (czDen : ℚ) =
              ((kMza : ℚ) / (czDen : ℚ)) * ((mzaNum a : ℚ) * (dNum a : ℚ)) := by ring
          rw [this, hk2]; field_simp [hMDne, hDDne]
        push_cast
        calc ((y0Num : ℚ) / (roundDen : ℚ) + (mzaNum a : ℚ) / (mzaDen : ℚ)) *
                ((J2.1 : ℚ) + 1) * ((dNum a : ℚ) / (dDen : ℚ))
            = (((y0Num : ℚ) / (roundDen : ℚ) * ((dNum a : ℚ) / (dDen : ℚ))) +
                ((mzaNum a : ℚ) / (mzaDen : ℚ) * ((dNum a : ℚ) / (dDen : ℚ)))) * ((J2.1 : ℚ) + 1) := by ring
          _ = (((kY0 : ℚ) * (y0Num : ℚ) * (dNum a : ℚ) / (czDen : ℚ)) +
                ((kMza : ℚ) * (mzaNum a : ℚ) * (dNum a : ℚ) / (czDen : ℚ))) * ((J2.1 : ℚ) + 1) := by rw [h1, h2]
          _ = _ := by ring
      · simp
    have hW2 : ((wNum b a : ℚ) / (DW : ℚ)) / 2 = ((kW2 * wNum b a : ℤ) : ℚ) / (czDen : ℚ) := by
      rw [Int.cast_mul, mul_div_right_comm, hk4]; field_simp [hDWne]
    have hU : (if a.1 ≤ b.1 then (uNum a b : ℚ) / (DU : ℚ) else (uNum b a : ℚ) / (DU : ℚ)) =
        ((kU * (if a.1 ≤ b.1 then uNum a b else uNum b a) : ℤ) : ℚ) / (czDen : ℚ) := by
      split_ifs <;> (rw [Int.cast_mul, mul_div_right_comm, hk5]; field_simp [hDUne])
    rw [hdiag, hsumWR, hW2, hU]
    simp only [Int.cast_sub, Int.cast_add, sub_div, add_div]
  intro r c hr hc hpr hpc
  rw [dualStatRHS_pos_eq Rp CZ J2 r c hr hc hpr hpc]
  have hrc := allFin_true (allFin_true hchk r) c
  have hvr : isValidPair3B n J2.1 r.1 = true := (isValidPair3B_eq_true_iff _ _ _).mpr hr
  have hvc : isValidPair3B n J2.1 c.1 = true := (isValidPair3B_eq_true_iff _ _ _).mpr hc
  simp only [hvr, hvc, hpr, hpc, decide_true, Bool.and_self, ↓reduceIte, beq_iff_eq] at hrc
  -- Evaluate the array lookups cleanly!
  let czList : List (List ℤ) := statCzList n J2 y0Num kY0 kMza kWR kW2 kU dNum mzaNum rpNum wNum uNum
  have hczArr : ∀ a b : Fin (n + 1), IsValidPair3 n J2.1 a.1 → IsValidPair3 n J2.1 b.1 →
      (czList.getD a.1 []).getD b.1 0 = czZ a b := by
    intro a b ha hb
    dsimp only [czList, statCzList]
    rw [list_map_finRange_getD2]
    simp [(isValidPair3B_eq_true_iff _ _ _).mpr ha, (isValidPair3B_eq_true_iff _ _ _).mpr hb, czZ, wList]
  have hczSym2 : ∀ a b : Fin (n + 1), IsValidPair3 n J2.1 a.1 → IsValidPair3 n J2.1 b.1 →
      (((czList.getD a.1 []).getD b.1 0 + (czList.getD b.1 []).getD a.1 0 : ℤ) : ℚ) =
      2 * (czDen : ℚ) * ((CZ J2 a b + CZ J2 b a) / 2) := by
    intro a b ha hb
    rw [hczArr a b ha hb, hczArr b a hb ha, hcz_eq a b ha hb, hcz_eq b a hb ha]
    push_cast; field_simp [hczNe]
  let tmpList : List (List ℤ) := statTmpList n J2 czList rpNum
  have htmp_eq : ∀ a : Fin (n + 1), IsValidPair3 n J2.1 a.1 →
      (((tmpList.getD a.1 []).getD c.1 0 : ℤ) : ℚ) =
      2 * (czDen : ℚ) * (rpDen : ℚ) *
        (∑ b : Fin (n + 1), if (n - b.1) % 2 = (n - a.1) % 2 then
          ((CZ J2 a b + CZ J2 b a) / 2) * Rp J2 b c else 0) := by
    intro a ha
    have hva := (isValidPair3B_eq_true_iff _ _ _).mpr ha
    have hget : (tmpList.getD a.1 []).getD c.1 0 =
        sumFinZ (n + 1) (fun b =>
          if isValidPair3B n J2.1 b.1 && decide ((n - b.1) % 2 = (n - a.1) % 2) then
            ((czList.getD a.1 []).getD b.1 0 + (czList.getD b.1 []).getD a.1 0) * rpNum b c
          else 0) := by
      dsimp only [tmpList, statTmpList]
      rw [list_map_finRange_getD2]
      simp [hva, hvc, hpc]
    rw [hget, sumFinZ_cast_rat, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    by_cases hb : IsValidPair3 n J2.1 b.1
    · have hvb := (isValidPair3B_eq_true_iff _ _ _).mpr hb
      by_cases hpar : (n - b.1) % 2 = (n - a.1) % 2
      · simp only [hvb, hpar, decide_true, Bool.and_self, ↓reduceIte, Int.cast_mul, hczSym2 a b ha hb, hRp_eq b c]
        field_simp [hRpNe]
      · simp [hvb, hpar]
    · have hvb : isValidPair3B n J2.1 b.1 = false := by
        cases h : isValidPair3B n J2.1 b.1
        · rfl
        · exact (hb ((isValidPair3B_eq_true_iff _ _ _).mp h)).elim
      have hrp0 : Rp J2 b c = 0 := by rw [hRp_eq b c, hRp_zero b c (fun h => hb h.1)]; simp
      simp [hvb, hrp0]
  have hsum_outer :
      ((sumFinZ (n + 1) (fun a => if isValidPair3B n J2.1 a.1 then
          rpNum a r * ((tmpList.getD a.1 []).getD c.1 0) else 0) : ℤ) : ℚ) =
      2 * (czDen : ℚ) * ((rpDen : ℚ) * (rpDen : ℚ)) *
        (∑ a : Fin (n + 1), Rp J2 a r *
          (∑ b : Fin (n + 1), if (n - b.1) % 2 = (n - a.1) % 2 then
            ((CZ J2 a b + CZ J2 b a) / 2) * Rp J2 b c else 0)) := by
    rw [sumFinZ_cast_rat, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    by_cases ha : IsValidPair3 n J2.1 a.1
    · have hva := (isValidPair3B_eq_true_iff _ _ _).mpr ha
      simp only [hva, ↓reduceIte, Int.cast_mul, htmp_eq a ha, hRp_eq a r]
      field_simp [hRpNe]
    · have hva : isValidPair3B n J2.1 a.1 = false := by
        cases h : isValidPair3B n J2.1 a.1
        · rfl
        · exact (ha ((isValidPair3B_eq_true_iff _ _ _).mp h)).elim
      have hrp0 : Rp J2 a r = 0 := by rw [hRp_eq a r, hRp_zero a r (fun h => ha h.1)]; simp
      simp [hva, hrp0]
  have hq := congrArg (Int.cast (R := ℚ)) hrc
  have hczSym2_add : ((czList.getD r.1 []).getD c.1 0 : ℚ) + ((czList.getD c.1 []).getD r.1 0 : ℚ) =
      2 * (czDen : ℚ) * ((CZ J2 r c + CZ J2 c r) / 2) := by
    rw [← Int.cast_add]; exact hczSym2 r c hr hc
  have hq' : 6 * (czDen : ℚ) * (rpDen : ℚ) * (rpDen : ℚ) * (sjNum r c : ℚ) =
      (sjDen : ℚ) * ((rpDen : ℚ) * (rpDen : ℚ) *
        (((czList.getD r.1 []).getD c.1 0 : ℚ) + ((czList.getD c.1 []).getD r.1 0 : ℚ)) +
        2 * ((sumFinZ (n + 1) (fun a => if isValidPair3B n J2.1 a.1 then
          rpNum a r * ((tmpList.getD a.1 []).getD c.1 0) else 0) : ℤ) : ℚ)) := by
    simpa only [Int.cast_mul, Int.cast_add, Int.cast_ofNat] using hq
  rw [hczSym2_add, hsum_outer] at hq'
  have hdiv : (2 * (czDen : ℚ) * (rpDen : ℚ) * (rpDen : ℚ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hczNe) hRpNe) hRpNe
  have h3 : 3 * (sjNum r c : ℚ) = (sjDen : ℚ) *
      ((CZ J2 r c + CZ J2 c r) / 2 + 2 * ∑ a : Fin (n + 1), Rp J2 a r *
        ∑ b : Fin (n + 1), if (n - b.1) % 2 = (n - a.1) % 2 then
          ((CZ J2 a b + CZ J2 b a) / 2) * Rp J2 b c else 0) := by
    apply mul_left_cancel₀ hdiv; linear_combination hq'
  rw [div_eq_div_iff hsjNe (by norm_num)]; linear_combination h3

/-! ### Part 7: Pure-`ℤ` `LDL^T + SDD` PSD Verifier and Submatrix / Parity-Split Wrappers -/

/-- Pure-`ℤ` boolean check for `M = (MZ / DM) = L D L^T + R` where `L = LZ / DL`, `D = DZ / DD ≥ 0`,
and exact remainder `R` is symmetric diagonally dominant (`R i i ≥ ∑_{j ≠ i} |R i j|`). -/
def checkLdltSddB {m : ℕ} (DM DL DD : ℤ)
    (MZ LZ : Fin m → Fin m → ℤ) (DZ : Fin m → ℤ) : Bool :=
  let scale : ℤ := DL * DL * DD
  let RZ (i j : Fin m) : ℤ := MZ i j * scale - DM * sumFinZ m (fun k => LZ i k * DZ k * LZ j k)
  decide (0 < DM ∧ 0 < DL ∧ 0 < DD) &&
  allFin (fun k : Fin m => decide (0 ≤ DZ k)) &&
  allFin (fun i : Fin m => allFin (fun j : Fin m => MZ i j == MZ j i)) &&
  allFin (fun i : Fin m =>
    decide (sumFinZ m (fun j => if j = i then (0 : ℤ) else (Int.natAbs (RZ i j) : ℤ)) ≤ RZ i i))

/-- Soundness of `checkLdltSddB`: proves real quadratic-form PSD on `Fin m → ℝ`. -/
lemma quadForm_nonneg_of_ldlt_sddB {m : ℕ} (DM DL DD : ℤ)
    (MZ LZ : Fin m → Fin m → ℤ) (DZ : Fin m → ℤ)
    (hchk : checkLdltSddB DM DL DD MZ LZ DZ = true) :
    ∀ x : Fin m → ℝ, 0 ≤ ∑ i : Fin m, ∑ j : Fin m, x i * (((MZ i j : ℚ) / (DM : ℚ) : ℚ) : ℝ) * x j := by
  simp only [checkLdltSddB, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨hDM, hDL, hDD⟩, hDZB⟩, hSymB⟩, hDomB⟩
  have hDMq : (0 : ℚ) < (DM : ℚ) := by exact_mod_cast hDM
  have hDLq : (0 : ℚ) < (DL : ℚ) := by exact_mod_cast hDL
  have hDDq : (0 : ℚ) < (DD : ℚ) := by exact_mod_cast hDD
  have hDMne : (DM : ℚ) ≠ 0 := hDMq.ne'
  have hDLne : (DL : ℚ) ≠ 0 := hDLq.ne'
  have hDDne : (DD : ℚ) ≠ 0 := hDDq.ne'
  let M : Matrix (Fin m) (Fin m) ℚ := Matrix.of fun i j => (MZ i j : ℚ) / (DM : ℚ)
  let L : Matrix (Fin m) (Fin m) ℚ := Matrix.of fun i j => (LZ i j : ℚ) / (DL : ℚ)
  let D : Fin m → ℚ := fun k => (DZ k : ℚ) / (DD : ℚ)
  let M0 : Matrix (Fin m) (Fin m) ℚ := Matrix.of fun i j => ∑ k : Fin m, L i k * D k * L j k
  let R : Matrix (Fin m) (Fin m) ℚ := Matrix.of fun i j => M i j - M0 i j
  have hDnn : ∀ k : Fin m, 0 ≤ D k := fun k =>
    div_nonneg (by exact_mod_cast decide_eq_true_eq.mp (allFin_true hDZB k)) hDDq.le
  have hR_eq : ∀ i j : Fin m, R i j =
      ((MZ i j * (DL * DL * DD) - DM * sumFinZ m (fun k => LZ i k * DZ k * LZ j k) : ℤ) : ℚ) /
        ((DM : ℚ) * ((DL : ℚ) * (DL : ℚ) * (DD : ℚ))) := by
    intro i j
    dsimp only [R, M, M0, L, D, Matrix.of_apply]
    have hsum : (∑ k : Fin m, ((LZ i k : ℚ) / (DL : ℚ)) * ((DZ k : ℚ) / (DD : ℚ)) * ((LZ j k : ℚ) / (DL : ℚ))) =
        ((sumFinZ m (fun k => LZ i k * DZ k * LZ j k) : ℤ) : ℚ) / ((DL : ℚ) * (DL : ℚ) * (DD : ℚ)) := by
      rw [sumFinZ_cast_rat, Finset.sum_div]
      refine Finset.sum_congr rfl (fun k _ => by push_cast; field_simp [hDLne, hDDne])
    rw [hsum]; push_cast; field_simp [hDMne, hDLne, hDDne]
  have hRsym : ∀ i j : Fin m, R i j = R j i := by
    intro i j; rw [hR_eq i j, hR_eq j i]
    congr 1; congr 1
    have hs : MZ i j = MZ j i := beq_iff_eq.mp (allFin_true (allFin_true hSymB i) j)
    have hsum_sym : sumFinZ m (fun k => LZ i k * DZ k * LZ j k) = sumFinZ m (fun k => LZ j k * DZ k * LZ i k) := by
      rw [sumFinZ_eq, sumFinZ_eq]; exact Finset.sum_congr rfl (fun k _ => by ring)
    rw [hs, hsum_sym]
  have hRdom : ∀ i : Fin m, (∑ j : Fin m, if j = i then (0 : ℚ) else |R i j|) ≤ R i i := by
    intro i
    have hdomZ := decide_eq_true_eq.mp (allFin_true hDomB i)
    have hden_pos : (0 : ℚ) < (DM : ℚ) * ((DL : ℚ) * (DL : ℚ) * (DD : ℚ)) :=
      mul_pos hDMq (mul_pos (mul_pos hDLq hDLq) hDDq)
    rw [hR_eq i i]
    have hL : (∑ j : Fin m, if j = i then (0 : ℚ) else |R i j|) =
        ((sumFinZ m (fun j => if j = i then (0 : ℤ) else
          (Int.natAbs (MZ i j * (DL * DL * DD) - DM * sumFinZ m (fun k => LZ i k * DZ k * LZ j k)) : ℤ)) : ℤ) : ℚ) /
          ((DM : ℚ) * ((DL : ℚ) * (DL : ℚ) * (DD : ℚ))) := by
      rw [sumFinZ_cast_rat, Finset.sum_div]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      by_cases hji : j = i
      · simp [hji]
      · simp only [hji, ↓reduceIte, hR_eq i j, abs_div, abs_of_pos hden_pos]
        congr 1; rw [← Int.cast_abs, Int.abs_eq_natAbs]
    rw [hL]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hdomZ) hden_pos.le
  intro x
  let xc : Fin m → ℂ := fun i => (x i : ℂ)
  have h1 := (quadForm_nonneg_of_ldlt M0 L D hDnn (fun i j => rfl) xc).1
  have h2 := (quadForm_nonneg_of_diagDom R hRsym hRdom xc).1
  have hreal : ∀ A : Matrix (Fin m) (Fin m) ℚ,
      (∑ i : Fin m, ∑ j : Fin m, star (xc i) * ((A i j : ℚ) : ℂ) * xc j).re =
      ∑ i : Fin m, ∑ j : Fin m, x i * ((A i j : ℚ) : ℝ) * x j := by
    intro A
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    dsimp only [xc]
    have hstar : star (x i : ℂ) = (x i : ℂ) := by simp
    have hq : ((A i j : ℚ) : ℂ) = (((A i j : ℚ) : ℝ) : ℂ) := by simp
    rw [hstar, hq, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hreal M0] at h1
  rw [hreal R] at h2
  have hsplit : (∑ i : Fin m, ∑ j : Fin m, x i * (((MZ i j : ℚ) / (DM : ℚ) : ℚ) : ℝ) * x j) =
      (∑ i : Fin m, ∑ j : Fin m, x i * ((M0 i j : ℚ) : ℝ) * x j) +
      (∑ i : Fin m, ∑ j : Fin m, x i * ((R i j : ℚ) : ℝ) * x j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hMij : M i j = M0 i j + R i j := by dsimp only [R, Matrix.of_apply]; ring
    have hRij : ((M i j : ℚ) : ℝ) = ((M0 i j : ℚ) : ℝ) + ((R i j : ℚ) : ℝ) := by exact_mod_cast hMij
    dsimp only [M, Matrix.of_apply] at hRij; rw [hRij]; ring
  rw [hsplit]; linarith

/-- Lift a PSD quadratic form on an embedded index subset `idx : Fin m → Fin N` (`Function.Injective idx`)
to a matrix `A : Fin N → Fin N → ℝ` supported on `range idx`. -/
lemma quadForm_nonneg_of_submatrix {N m : ℕ}
    (idx : Fin m → Fin N) (hinj : Function.Injective idx)
    (A : Fin N → Fin N → ℝ)
    (hsupp : ∀ r c : Fin N, (r ∉ Set.range idx ∨ c ∉ Set.range idx) → A r c = 0)
    (hpsd : ∀ y : Fin m → ℝ, 0 ≤ ∑ i : Fin m, ∑ j : Fin m, y i * A (idx i) (idx j) * y j) :
    ∀ x : Fin N → ℝ, 0 ≤ ∑ r : Fin N, ∑ c : Fin N, x r * A r c * x c := by
  intro x
  have hsum : (∑ r : Fin N, ∑ c : Fin N, x r * A r c * x c) =
      ∑ i : Fin m, ∑ j : Fin m, x (idx i) * A (idx i) (idx j) * x (idx j) := by
    have h1 : ∀ f : Fin N → ℝ, (∀ r, r ∉ Set.range idx → f r = 0) →
        (∑ r : Fin N, f r) = ∑ i : Fin m, f (idx i) := by
      intro f hf
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.image idx Finset.univ))]
      · rw [Finset.sum_image (fun a _ b _ h => hinj h)]
      · intro r _ hnr
        apply hf r; rintro ⟨i, rfl⟩
        exact hnr (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    rw [h1 (fun r => ∑ c : Fin N, x r * A r c * x c) (fun r hr =>
      Finset.sum_eq_zero (fun c _ => by rw [hsupp r c (Or.inl hr)]; ring))]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    exact h1 (fun c => x (idx i) * A (idx i) c * x c) (fun c hc => by rw [hsupp _ c (Or.inr hc)]; ring)
  rw [hsum]; exact hpsd (fun i => x (idx i))

/-- Lift a parity-block-diagonal PSD matrix `A` on `Fin N` (split into even and odd submatrices)
to `∀ x : Fin N → ℝ, 0 ≤ ∑ r, ∑ c, x r * A r c * x c`. -/
lemma quadForm_nonneg_of_parity_split {N : ℕ} (A : Fin N → Fin N → ℝ)
    (hpar : ∀ r c : Fin N, r.1 % 2 ≠ c.1 % 2 → A r c = 0)
    (heven : ∀ x : Fin N → ℝ,
      0 ≤ ∑ r : Fin N, ∑ c : Fin N, x r * (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then A r c else 0) * x c)
    (hodd : ∀ x : Fin N → ℝ,
      0 ≤ ∑ r : Fin N, ∑ c : Fin N, x r * (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then A r c else 0) * x c) :
    ∀ x : Fin N → ℝ, 0 ≤ ∑ r : Fin N, ∑ c : Fin N, x r * A r c * x c := by
  intro x
  have hsplit : (∑ r : Fin N, ∑ c : Fin N, x r * A r c * x c) =
      (∑ r : Fin N, ∑ c : Fin N, x r * (if r.1 % 2 = 0 ∧ c.1 % 2 = 0 then A r c else 0) * x c) +
      (∑ r : Fin N, ∑ c : Fin N, x r * (if r.1 % 2 = 1 ∧ c.1 % 2 = 1 then A r c else 0) * x c) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rcases Nat.mod_two_eq_zero_or_one r.1 with hr | hr <;> rcases Nat.mod_two_eq_zero_or_one c.1 with hc | hc
    · simp [hr, hc]
    · have h0 := hpar r c (by omega); simp [hr, hc, h0]
    · have h0 := hpar r c (by omega); simp [hr, hc, h0]
    · simp [hr, hc]
  rw [hsplit]; exact add_nonneg (heven x) (hodd x)

end PIQEC.Lower.ThreeCopy
