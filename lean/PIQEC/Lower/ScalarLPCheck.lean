import PIQEC.Lower.SU2Enumerators

/-!
# Fast Pure-`ℤ` Certificate Checker for `SU(2)` Scalar LP Infeasibility (`t = 3`)

Clears all denominators into pure `ℤ` so that every identity required by
`su2_scalar_lp_soundness` and `scalar_lp_infeasible` is verified directly in the Lean 4
kernel via `decide` with ZERO `Rat.gcd` overhead and ZERO `native_decide`.
-/

namespace PIQEC.Lower

/-- Fast `List.foldl` sum over `Fin m → ℤ` for kernel evaluation. -/
def sumFinZ (m : ℕ) (f : Fin m → ℤ) : ℤ :=
  (List.finRange m).foldl (fun acc x => acc + f x) 0

lemma sumFinZ_eq (m : ℕ) (f : Fin m → ℤ) : sumFinZ m f = ∑ x : Fin m, f x := by
  unfold sumFinZ
  have hfold : ∀ (l : List (Fin m)) (init : ℤ),
      l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons x xs ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      ring
  rw [hfold, zero_add]
  change ((List.finRange m : Multiset (Fin m)).map f).sum = _
  rfl

/-- Integer-scaled `MInt l a = (-1)^l * FInt l a`. -/
def MIntOfF {n : ℕ} (FInt : Fin (n + 1) → Fin (n + 1) → ℤ) (l a : Fin (n + 1)) : ℤ :=
  if l.1 % 2 = 0 then FInt l a else -FInt l a

/-- Integer-scaled Farkas dual coefficient (multiplied by `2 * DF * Dy`). -/
def farkasCoeffZ {n : ℕ} (DF Dy : ℤ)
    (FInt : Fin (n + 1) → Fin (n + 1) → ℤ)
    (y0Z y1Z : ℤ) (yDetZ lamBZ lamShZ : Fin (n + 1) → ℤ)
    (a : Fin (n + 1)) : ℤ :=
  let MInt := MIntOfF FInt
  2 * DF * ((if a.1 = 0 then y0Z else 0) + y1Z) +
    sumFinZ (n + 1) (fun l =>
      if 1 ≤ l.1 ∧ l.1 ≤ 6 then yDetZ l * (2 * MInt l a - if l = a then DF else 0) else 0) -
    sumFinZ (n + 1) (fun l =>
      if 6 < l.1 then lamBZ l * (2 * MInt l a - if l = a then DF else 0) else 0) -
    2 * sumFinZ (n + 1) (fun l =>
      lamShZ l * MInt l a * (if a.1 % 2 = 0 then 1 else -1))

/-- **Master Pure-`ℤ` Soundness Theorem for `t = 3` Scalar LP Exclusion**.
Given `n ≥ 6` and integer certificate data passing the 9 pure-`ℤ` kernel checks,
proves `¬ piCodeExists n 3`. -/
theorem no_pi_code_of_scalar_lp_certZ {n : ℕ} (hn6 : 6 ≤ n)
    (DF DP Dy : ℤ)
    (FInt : Fin (n + 1) → Fin (n + 1) → ℤ)
    (PInt : Fin 7 → Fin 7 → ℤ)
    (y0Z y1Z : ℤ) (yDetZ lamBZ lamShZ : Fin (n + 1) → ℤ)
    (hDF : 0 < DF) (hDP : 0 < DP) (hDy : 0 < Dy)
    (hF0Z : ∀ a : Fin (n + 1), FInt ⟨0, Nat.zero_lt_succ n⟩ a * (n + 1 : ℤ) = DF)
    (hFsumZ : ∀ a : Fin (n + 1), sumFinZ (n + 1) (fun l => FInt l a) = if (n - a.1) % 2 = 0 then DF else -DF)
    (hFeigZ : ∀ l b : Fin (n + 1),
      (2 * (b.1 : ℤ) + 1) * (((n * (n + 2) : ℤ) - (b.1 * (b.1 + 1) : ℤ)) * FInt l b) -
      (if h : 0 < b.1 then (b.1 : ℤ) * (((n + 1 : ℤ) ^ 2) - (b.1 : ℤ) ^ 2) * FInt l ⟨b.1 - 1, by omega⟩ else 0) -
      (if h : b.1 < n then ((b.1 : ℤ) + 1) * (((n + 1 : ℤ) ^ 2) - ((b.1 : ℤ) + 1) ^ 2) * FInt l ⟨b.1 + 1, by omega⟩ else 0) =
      2 * (2 * (b.1 : ℤ) + 1) * ((l.1 * (l.1 + 1) : ℤ)) * FInt l b)
    (hMsqZ : ∀ l a : Fin (n + 1),
      sumFinZ (n + 1) (fun k => MIntOfF FInt l k * MIntOfF FInt k a) = if l = a then DF * DF else 0)
    (hMFZ : ∀ l a : Fin (n + 1),
      sumFinZ (n + 1) (fun k => MIntOfF FInt l k * FInt k a) =
        FInt l a * (if (n - a.1) % 2 = 0 then DF else -DF))
    (hpolyZ : ∀ (l : Fin 7) (a : Fin (n + 1)),
      FInt ⟨l.1, by omega⟩ a * DP =
        DF * sumFinZ 7 (fun k => PInt l k * (((a.1 * (a.1 + 1) : ℕ) : ℤ) ^ k.1)))
    (hlamBZ : ∀ l : Fin (n + 1), 0 ≤ lamBZ l)
    (hlamShZ : ∀ l : Fin (n + 1), 0 ≤ lamShZ l)
    (hrhsZ : 4 * y0Z + 2 * (n + 1 : ℤ) * y1Z < 0)
    (hcoeffZ : ∀ a : Fin (n + 1), 0 ≤ farkasCoeffZ DF Dy FInt y0Z y1Z yDetZ lamBZ lamShZ a) :
    ¬ piCodeExists n 3 := by
  rintro ⟨code⟩
  have hDFq : (0 : ℚ) < (DF : ℚ) := by exact_mod_cast hDF
  have hDPq : (0 : ℚ) < (DP : ℚ) := by exact_mod_cast hDP
  have hDyq : (0 : ℚ) < (Dy : ℚ) := by exact_mod_cast hDy
  have hDFne : (DF : ℚ) ≠ 0 := hDFq.ne'
  have hDPne : (DP : ℚ) ≠ 0 := hDPq.ne'
  have hDyne : (Dy : ℚ) ≠ 0 := hDyq.ne'
  have hn1ne : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  let F : Fin (n + 1) → Fin (n + 1) → ℚ := fun l a => (FInt l a : ℚ) / (DF : ℚ)
  let M : Fin (n + 1) → Fin (n + 1) → ℚ := fun l a => (MIntOfF FInt l a : ℚ) / (DF : ℚ)
  let polyC : Fin (n + 1) → Fin 7 → ℚ := fun l k =>
    if h : l.1 < 7 then (PInt ⟨l.1, h⟩ k : ℚ) / (DP : ℚ) else 0
  have hF0 : ∀ a : Fin (n + 1), F ⟨0, Nat.zero_lt_succ n⟩ a = 1 / ((n + 1 : ℕ) : ℚ) := by
    intro a
    dsimp only [F]
    rw [div_eq_div_iff hDFne hn1ne, one_mul]
    have hq : ((FInt ⟨0, Nat.zero_lt_succ n⟩ a * (n + 1 : ℤ) : ℤ) : ℚ) = (DF : ℚ) := by
      exact_mod_cast hF0Z a
    simpa using hq
  have hFsum : ∀ a : Fin (n + 1), (∑ l : Fin (n + 1), F l a) = if (n - a.1) % 2 = 0 then 1 else -1 := by
    intro a
    dsimp only [F]
    have hsum_div : (∑ l : Fin (n + 1), (FInt l a : ℚ) / (DF : ℚ)) =
        ((∑ l : Fin (n + 1), FInt l a : ℤ) : ℚ) / (DF : ℚ) := by
      simp only [div_eq_mul_inv, ← Finset.sum_mul, Int.cast_sum]
    rw [hsum_div]
    have hz := hFsumZ a
    rw [sumFinZ_eq] at hz
    have hq : ((∑ l : Fin (n + 1), FInt l a : ℤ) : ℚ) =
        ((if (n - a.1) % 2 = 0 then DF else -DF : ℤ) : ℚ) := by exact_mod_cast hz
    rw [hq]
    split_ifs <;> simp [div_self hDFne, neg_div]
  have hFeig : ∀ l b : Fin (n + 1),
      (∑ a : Fin (n + 1), F l a * tridiagL n b a) = ((l.1 * (l.1 + 1) : ℕ) : ℚ) * F l b := by
    intro l b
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
          · rw [dif_neg hb0]
            refine Finset.sum_eq_zero (fun a _ => ?_)
            have hne : a.1 + 1 ≠ b.1 := by omega
            rw [if_neg hne]
      · by_cases hbn : b.1 < n
        · rw [dif_pos hbn]
          let a₀ : Fin (n + 1) := ⟨b.1 + 1, by omega⟩
          have hcongr : ∀ a : Fin (n + 1),
              (if a.1 = b.1 + 1 then F l a * tridiagL n b a else 0) =
              if a = a₀ then F l a * tridiagL n b a else 0 := by
            intro a; refine if_congr ⟨fun h => Fin.ext h, fun h => by subst h; rfl⟩ rfl rfl
          rw [Finset.sum_congr rfl (fun a _ => hcongr a), Finset.sum_ite_eq', if_pos (Finset.mem_univ a₀)]
        · rw [dif_neg hbn]
          refine Finset.sum_eq_zero (fun a _ => ?_)
          have hne : a.1 ≠ b.1 + 1 := by omega
          rw [if_neg hne]
    rw [hsum_collapse]
    have h2b1ne : (2 * (b.1 : ℚ) + 1) ≠ 0 := by positivity
    have hLdiag : tridiagL n b b = ((n * (n + 2) : ℚ) - (b.1 * (b.1 + 1) : ℚ)) / 2 := by
      unfold tridiagL; simp
    have hLprev : ∀ hb0 : 0 < b.1, tridiagL n b ⟨b.1 - 1, by omega⟩ =
        -((b.1 : ℚ) * (((n + 1 : ℚ) ^ 2) - (b.1 : ℚ) ^ 2)) / (2 * (2 * (b.1 : ℚ) + 1)) := by
      intro hb0; unfold tridiagL
      have h0 : b.1 - 1 ≠ b.1 := by omega
      have h1 : b.1 - 1 + 1 = b.1 := by omega
      simp [h0, h1]
    have hLnext : ∀ hbn : b.1 < n, tridiagL n b ⟨b.1 + 1, by omega⟩ =
        -(((b.1 + 1 : ℚ)) * (((n + 1 : ℚ) ^ 2) - ((b.1 + 1 : ℚ)) ^ 2)) / (2 * (2 * (b.1 : ℚ) + 1)) := by
      intro hbn; unfold tridiagL
      have h0 : b.1 + 1 ≠ b.1 := by omega
      have h1 : b.1 + 1 + 1 ≠ b.1 := by omega
      simp [h0, h1]
    have hzq : ((
        (2 * (b.1 : ℤ) + 1) * (((n * (n + 2) : ℤ) - (b.1 * (b.1 + 1) : ℤ)) * FInt l b) -
        (if h : 0 < b.1 then (b.1 : ℤ) * (((n + 1 : ℤ) ^ 2) - (b.1 : ℤ) ^ 2) * FInt l ⟨b.1 - 1, by omega⟩ else 0) -
        (if h : b.1 < n then ((b.1 : ℤ) + 1) * (((n + 1 : ℤ) ^ 2) - ((b.1 : ℤ) + 1) ^ 2) * FInt l ⟨b.1 + 1, by omega⟩ else 0) : ℤ) : ℚ) =
        ((2 * (2 * (b.1 : ℤ) + 1) * ((l.1 * (l.1 + 1) : ℤ)) * FInt l b : ℤ) : ℚ) := by
      exact_mod_cast hFeigZ l b
    dsimp only [F]
    rw [hLdiag]
    have hprev_rw : (if h : 0 < b.1 then (FInt l ⟨b.1 - 1, by omega⟩ : ℚ) / (DF : ℚ) * tridiagL n b ⟨b.1 - 1, by omega⟩ else 0) =
        -(((if h : 0 < b.1 then (b.1 : ℤ) * (((n + 1 : ℤ) ^ 2) - (b.1 : ℤ) ^ 2) * FInt l ⟨b.1 - 1, by omega⟩ else 0 : ℤ) : ℚ)) /
          (2 * (2 * (b.1 : ℚ) + 1) * (DF : ℚ)) := by
      by_cases hb0 : 0 < b.1
      · rw [dif_pos hb0, dif_pos hb0, hLprev hb0]; push_cast; field_simp [hDFne, h2b1ne]
      · rw [dif_neg hb0, dif_neg hb0]; simp
    have hnext_rw : (if h : b.1 < n then (FInt l ⟨b.1 + 1, by omega⟩ : ℚ) / (DF : ℚ) * tridiagL n b ⟨b.1 + 1, by omega⟩ else 0) =
        -(((if h : b.1 < n then ((b.1 : ℤ) + 1) * (((n + 1 : ℤ) ^ 2) - ((b.1 : ℤ) + 1) ^ 2) * FInt l ⟨b.1 + 1, by omega⟩ else 0 : ℤ) : ℚ)) /
          (2 * (2 * (b.1 : ℚ) + 1) * (DF : ℚ)) := by
      by_cases hbn : b.1 < n
      · rw [dif_pos hbn, dif_pos hbn, hLnext hbn]; push_cast; field_simp [hDFne, h2b1ne]
      · rw [dif_neg hbn, dif_neg hbn]; simp
    rw [hprev_rw, hnext_rw]
    push_cast at hzq ⊢
    field_simp [hDFne, h2b1ne]
    linear_combination hzq
  have hMdef : ∀ l a : Fin (n + 1), M l a = (if l.1 % 2 = 0 then 1 else -1) * F l a := by
    intro l a
    dsimp only [M, F, MIntOfF]
    split_ifs <;> simp [neg_div]
  have hMsq : ∀ l a : Fin (n + 1), (∑ k : Fin (n + 1), M l k * M k a) = if l = a then 1 else 0 := by
    intro l a
    dsimp only [M]
    have hsum_div : (∑ k : Fin (n + 1), ((MIntOfF FInt l k : ℚ) / (DF : ℚ)) * ((MIntOfF FInt k a : ℚ) / (DF : ℚ))) =
        ((∑ k : Fin (n + 1), MIntOfF FInt l k * MIntOfF FInt k a : ℤ) : ℚ) / ((DF : ℚ) * (DF : ℚ)) := by
      have hterm : ∀ k : Fin (n + 1),
          ((MIntOfF FInt l k : ℚ) / (DF : ℚ)) * ((MIntOfF FInt k a : ℚ) / (DF : ℚ)) =
          ((MIntOfF FInt l k * MIntOfF FInt k a : ℤ) : ℚ) * ((DF : ℚ) * (DF : ℚ))⁻¹ := by
        intro k; push_cast; ring
      simp_rw [hterm, ← Finset.sum_mul, div_eq_mul_inv, Int.cast_sum]
    rw [hsum_div]
    have hz := hMsqZ l a
    rw [sumFinZ_eq] at hz
    have hq : ((∑ k : Fin (n + 1), MIntOfF FInt l k * MIntOfF FInt k a : ℤ) : ℚ) =
        ((if l = a then DF * DF else 0 : ℤ) : ℚ) := by exact_mod_cast hz
    rw [hq]
    by_cases hla : l = a
    · simp [hla, mul_ne_zero hDFne hDFne]
    · simp [hla]
  have hMF : ∀ l a : Fin (n + 1),
      (∑ k : Fin (n + 1), M l k * F k a) = F l a * (if (n - a.1) % 2 = 0 then 1 else -1) := by
    intro l a
    dsimp only [M, F]
    have hsum_div : (∑ k : Fin (n + 1), ((MIntOfF FInt l k : ℚ) / (DF : ℚ)) * ((FInt k a : ℚ) / (DF : ℚ))) =
        ((∑ k : Fin (n + 1), MIntOfF FInt l k * FInt k a : ℤ) : ℚ) / ((DF : ℚ) * (DF : ℚ)) := by
      have hterm : ∀ k : Fin (n + 1),
          ((MIntOfF FInt l k : ℚ) / (DF : ℚ)) * ((FInt k a : ℚ) / (DF : ℚ)) =
          ((MIntOfF FInt l k * FInt k a : ℤ) : ℚ) * ((DF : ℚ) * (DF : ℚ))⁻¹ := by
        intro k; push_cast; ring
      simp_rw [hterm, ← Finset.sum_mul, div_eq_mul_inv, Int.cast_sum]
    rw [hsum_div]
    have hz := hMFZ l a
    rw [sumFinZ_eq] at hz
    have hq : ((∑ k : Fin (n + 1), MIntOfF FInt l k * FInt k a : ℤ) : ℚ) =
        ((FInt l a * (if (n - a.1) % 2 = 0 then DF else -DF) : ℤ) : ℚ) := by exact_mod_cast hz
    rw [hq]
    split_ifs <;> push_cast <;> field_simp [hDFne]
  have hpoly : ∀ l : Fin (n + 1), l.1 ≤ 6 → ∀ a : Fin (n + 1),
      F l a = ∑ k : Fin 7, polyC l k * (((a.1 * (a.1 + 1) : ℕ) : ℚ) ^ k.1) := by
    intro l hl a
    have hl7 : l.1 < 7 := by omega
    dsimp only [F, polyC]
    simp_rw [dif_pos hl7]
    have hsum_div : (∑ k : Fin 7, ((PInt ⟨l.1, hl7⟩ k : ℚ) / (DP : ℚ)) * (((a.1 * (a.1 + 1) : ℕ) : ℚ) ^ k.1)) =
        ((∑ k : Fin 7, PInt ⟨l.1, hl7⟩ k * (((a.1 * (a.1 + 1) : ℕ) : ℤ) ^ k.1) : ℤ) : ℚ) / (DP : ℚ) := by
      have hterm : ∀ k : Fin 7,
          ((PInt ⟨l.1, hl7⟩ k : ℚ) / (DP : ℚ)) * (((a.1 * (a.1 + 1) : ℕ) : ℚ) ^ k.1) =
          ((PInt ⟨l.1, hl7⟩ k * (((a.1 * (a.1 + 1) : ℕ) : ℤ) ^ k.1) : ℤ) : ℚ) * (DP : ℚ)⁻¹ := by
        intro k; push_cast; ring
      simp_rw [hterm, ← Finset.sum_mul, div_eq_mul_inv, Int.cast_sum]
    rw [hsum_div, div_eq_div_iff hDFne hDPne]
    have hz := hpolyZ ⟨l.1, hl7⟩ a
    rw [sumFinZ_eq] at hz
    have hfin : (⟨(⟨l.1, hl7⟩ : Fin 7).1, by omega⟩ : Fin (n + 1)) = l := Fin.ext rfl
    rw [hfin] at hz
    have hq : ((FInt l a * DP : ℤ) : ℚ) =
        ((DF * ∑ k : Fin 7, PInt ⟨l.1, hl7⟩ k * (((a.1 * (a.1 + 1) : ℕ) : ℤ) ^ k.1) : ℤ) : ℚ) := by
      exact_mod_cast hz
    simpa [mul_comm] using hq
  obtain ⟨A, hAnn, hA0, hAsum, hdet, hB, hsh⟩ :=
    su2_scalar_lp_soundness code F M polyC hF0 hFsum hFeig hMdef hMsq hMF hpoly
  let y0 : ℚ := (y0Z : ℚ) / (Dy : ℚ)
  let y1 : ℚ := (y1Z : ℚ) / (Dy : ℚ)
  let y_det : Fin (n + 1) → ℚ := fun l => (yDetZ l : ℚ) / (Dy : ℚ)
  let lam_B : Fin (n + 1) → ℚ := fun l => (lamBZ l : ℚ) / (Dy : ℚ)
  let lam_sh : Fin (n + 1) → ℚ := fun l => (lamShZ l : ℚ) / (Dy : ℚ)
  have hlamB : ∀ l, 0 ≤ lam_B l := fun l => div_nonneg (by exact_mod_cast hlamBZ l) (le_of_lt hDyq)
  have hlamsh : ∀ l, 0 ≤ lam_sh l := fun l => div_nonneg (by exact_mod_cast hlamShZ l) (le_of_lt hDyq)
  have hrhs : y0 * (4 / ((n + 1 : ℕ) : ℚ)) + y1 * 2 < 0 := by
    dsimp only [y0, y1]
    have hq : ((4 * y0Z + 2 * (n + 1 : ℤ) * y1Z : ℤ) : ℚ) < 0 := by exact_mod_cast hrhsZ
    have heq : (y0Z : ℚ) / (Dy : ℚ) * (4 / ((n + 1 : ℕ) : ℚ)) + (y1Z : ℚ) / (Dy : ℚ) * 2 =
        ((4 * y0Z + 2 * (n + 1 : ℤ) * y1Z : ℤ) : ℚ) / ((Dy : ℚ) * ((n + 1 : ℕ) : ℚ)) := by
      push_cast; field_simp [hDyne, hn1ne]
    rw [heq]
    exact div_neg_of_neg_of_pos hq (mul_pos hDyq (by positivity))
  have hcoeff : ∀ a : Fin (n + 1), 0 ≤ farkasCoeff 3 M y0 y1 y_det lam_B lam_sh a := by
    intro a
    have heq : farkasCoeff 3 M y0 y1 y_det lam_B lam_sh a =
        (farkasCoeffZ DF Dy FInt y0Z y1Z yDetZ lamBZ lamShZ a : ℚ) / (2 * (DF : ℚ) * (Dy : ℚ)) := by
      unfold farkasCoeff farkasCoeffZ
      simp only [sumFinZ_eq]
      dsimp only [M, y0, y1, y_det, lam_B, lam_sh]
      have h1 : (∑ l : Fin (n + 1), if 1 ≤ l.1 ∧ l.1 ≤ 2 * 3 then
            ((yDetZ l : ℚ) / (Dy : ℚ)) * ((MIntOfF FInt l a : ℚ) / (DF : ℚ) - if l = a then 1 / 2 else 0) else 0) =
          ((∑ l : Fin (n + 1), if 1 ≤ l.1 ∧ l.1 ≤ 6 then
            yDetZ l * (2 * MIntOfF FInt l a - if l = a then DF else 0) else 0 : ℤ) : ℚ) / (2 * (DF : ℚ) * (Dy : ℚ)) := by
        conv_rhs => rw [Int.cast_sum, div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun l _ => ?_)
        by_cases hl : 1 ≤ l.1 ∧ l.1 ≤ 6
        · rw [if_pos hl, if_pos hl]
          by_cases hla : l = a
          · rw [if_pos hla, if_pos hla]; push_cast; field_simp [hDFne, hDyne]
          · rw [if_neg hla, if_neg hla]; push_cast; field_simp [hDFne, hDyne]; ring
        · rw [if_neg hl, if_neg hl]; simp
      have h2 : (∑ l : Fin (n + 1), if 2 * 3 < l.1 then
            ((lamBZ l : ℚ) / (Dy : ℚ)) * ((MIntOfF FInt l a : ℚ) / (DF : ℚ) - if l = a then 1 / 2 else 0) else 0) =
          ((∑ l : Fin (n + 1), if 6 < l.1 then
            lamBZ l * (2 * MIntOfF FInt l a - if l = a then DF else 0) else 0 : ℤ) : ℚ) / (2 * (DF : ℚ) * (Dy : ℚ)) := by
        conv_rhs => rw [Int.cast_sum, div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun l _ => ?_)
        by_cases hl : 6 < l.1
        · rw [if_pos hl, if_pos hl]
          by_cases hla : l = a
          · rw [if_pos hla, if_pos hla]; push_cast; field_simp [hDFne, hDyne]
          · rw [if_neg hla, if_neg hla]; push_cast; field_simp [hDFne, hDyne]; ring
        · rw [if_neg hl, if_neg hl]; simp
      have h3 : (∑ l : Fin (n + 1), ((lamShZ l : ℚ) / (Dy : ℚ)) * ((MIntOfF FInt l a : ℚ) / (DF : ℚ)) *
            (if a.1 % 2 = 0 then 1 else -1)) =
          (2 * ((∑ l : Fin (n + 1), lamShZ l * MIntOfF FInt l a * (if a.1 % 2 = 0 then 1 else -1) : ℤ) : ℚ)) /
            (2 * (DF : ℚ) * (Dy : ℚ)) := by
        conv_rhs => rw [Int.cast_sum, Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun l _ => ?_)
        by_cases ha : a.1 % 2 = 0
        · rw [if_pos ha, if_pos ha]; push_cast; field_simp [hDFne, hDyne]
        · rw [if_neg ha, if_neg ha]; push_cast; field_simp [hDFne, hDyne]
      rw [h1, h2, h3]
      by_cases ha0 : a.1 = 0
      · simp only [ha0, ↓reduceIte]; push_cast; field_simp [hDFne, hDyne]
      · simp only [ha0, ↓reduceIte, zero_add]; push_cast; field_simp [hDFne, hDyne]
        congr 2
        exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [heq]
    exact div_nonneg (by exact_mod_cast hcoeffZ a) (by positivity)
  exact scalar_lp_infeasible M A hAnn hA0 hAsum hdet hB hsh y0 y1 y_det lam_B lam_sh hlamB hlamsh hrhs hcoeff

end PIQEC.Lower
