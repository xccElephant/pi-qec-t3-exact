import PIQEC.PauliDicke
import PIQEC.Upper.PR37Data

/-!
# Algebraic Bridge from the 19 Pollatsek–Ruskai Equations to `IsAdmissiblePICode 37 3`

Proves that any real solution `y : Fin 19 → ℝ` of the 19 exact quadratic PR equations
(`norm`, 6 `C3` equations, 12 `C2` equations) defines two orthonormal permutation-invariant
codewords `c₀, c₁ : (Fin 37 → Bool) → ℂ` satisfying the Knill–Laflamme condition for EVERY
Pauli string `P : Fin 37 → Pauli` of weight at most 6.
-/

namespace PIQEC.Upper

open PIQEC.Upper.PR37Data

private lemma ofReal_sum_c {α : Type*} (s : Finset α) (f : α → ℝ) :
    ((∑ a ∈ s, f a : ℝ) : ℂ) = ∑ a ∈ s, ((f a : ℝ) : ℂ) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => simp [Finset.sum_cons, ih]

private lemma mem_c3Pairs_of_le (u v : ℕ) (huv : u ≤ v) (hv : v ≤ 6)
    (hp : (v - u) % 2 = 0) (hlt : u + v < 6) :
    (u, v) ∈ c3Pairs.toList := by
  have h : ∀ a b : Fin 7, a.1 ≤ b.1 → (b.1 - a.1) % 2 = 0 → a.1 + b.1 < 6 →
      (a.1, b.1) ∈ c3Pairs.toList := by decide
  exact h ⟨u, by omega⟩ ⟨v, by omega⟩ huv hp hlt

private lemma mem_c2Pairs_of_le (u v : ℕ) (hu : u ≤ 6) (hv : v ≤ 6)
    (hp : (u + v) % 2 = 1) (hord : u < 6 - v ∨ (u = 6 - v ∧ v ≤ 6 - u)) :
    (u, v) ∈ c2Pairs.toList := by
  have h : ∀ a b : Fin 7, (a.1 + b.1) % 2 = 1 →
      (a.1 < 6 - b.1 ∨ (a.1 = 6 - b.1 ∧ b.1 ≤ 6 - a.1)) → (a.1, b.1) ∈ c2Pairs.toList := by decide
  exact h ⟨u, by omega⟩ ⟨v, by omega⟩ hp hord

private lemma sum_range_reflect_c (N : ℕ) (f : ℕ → ℂ) :
    (∑ j ∈ Finset.range (N + 1), f (N - j)) = ∑ j ∈ Finset.range (N + 1), f j := by
  refine Finset.sum_bij (fun j _ => N - j) ?_ ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)
  · intro j₁ hj₁ j₂ hj₂ h
    have := Finset.mem_range.mp hj₁
    have := Finset.mem_range.mp hj₂
    omega
  · intro j hj
    have hjN := Finset.mem_range.mp hj
    exact ⟨N - j, Finset.mem_range.mpr (by omega), by omega⟩
  · intro _ _; rfl

/-- Real-valued PR Dicke amplitude profile for `|c₀⟩` (supported on even Hamming weights `2k`). -/
noncomputable def prU0 (y : Fin 19 → ℝ) (w : ℕ) : ℂ :=
  if h : w % 2 = 0 ∧ w / 2 < 19 then ((y ⟨w / 2, h.2⟩ : ℝ) : ℂ) else 0

/-- Real-valued PR Dicke amplitude profile for `|c₁⟩ = X^{⊗ 37}|c₀⟩` (supported on odd weights `37 - 2k`). -/
noncomputable def prU1 (y : Fin 19 → ℝ) (w : ℕ) : ℂ :=
  if h : w ≤ 37 ∧ (37 - w) % 2 = 0 ∧ (37 - w) / 2 < 19 then
    ((y ⟨(37 - w) / 2, h.2.2⟩ : ℝ) : ℂ)
  else 0

lemma star_prU0 (y : Fin 19 → ℝ) (w : ℕ) : star (prU0 y w) = prU0 y w := by
  unfold prU0
  split_ifs <;> simp

lemma star_prU1 (y : Fin 19 → ℝ) (w : ℕ) : star (prU1 y w) = prU1 y w := by
  unfold prU1
  split_ifs <;> simp

lemma prU1_eq_prU0_rev (y : Fin 19 → ℝ) {w : ℕ} (hw : w ≤ 37) :
    prU1 y (37 - w) = prU0 y w := by
  unfold prU1 prU0
  have hsub : 37 - (37 - w) = w := Nat.sub_sub_self hw
  have hle : 37 - w ≤ 37 := Nat.sub_le 37 w
  simp only [hsub, hle, true_and]

lemma prU0_eq_prU1_rev (y : Fin 19 → ℝ) {w : ℕ} (hw : w ≤ 37) :
    prU0 y (37 - w) = prU1 y w := by
  rw [← prU1_eq_prU0_rev y (Nat.sub_le 37 w), Nat.sub_sub_self hw]

/-- `C3` reduced quadratic sum in `ℝ` for `(a, b)` with `0 ≤ a ≤ b ≤ 6`. -/
def prC3Real (y : Fin 19 → ℝ) (a b : ℕ) : ℝ :=
  ∑ k : Fin 19,
    if h : k.1 + (b - a) / 2 < 19 then
      ((comb31Int (2 * (k.1 : ℤ) - a) - comb31Int (2 * (k.1 : ℤ) - (6 - b)) : ℤ) : ℝ) *
        y k * y ⟨k.1 + (b - a) / 2, h⟩
    else 0

/-- `C2` reduced quadratic sum in `ℝ` for `(a, b)` with `0 ≤ a, b ≤ 6`. -/
def prC2Real (y : Fin 19 → ℝ) (a b : ℕ) : ℝ :=
  ∑ k : Fin 19,
    if h : 2 * k.1 + b ≤ 37 + a ∧ (37 + a - (2 * k.1 + b)) / 2 < 19 then
      ((comb31Int (2 * (k.1 : ℤ) - a) : ℤ) : ℝ) *
        y k * y ⟨(37 + a - (2 * k.1 + b)) / 2, h.2⟩
    else 0

lemma reducedForm_prU0_comm (y : Fin 19 → ℝ) (a b : ℕ) :
    reducedForm 37 6 (prU0 y) (prU0 y) b a = reducedForm 37 6 (prU0 y) (prU0 y) a b := by
  unfold reducedForm
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [star_prU0, star_prU0]
  ring

lemma reducedForm_prU1_comm (y : Fin 19 → ℝ) (a b : ℕ) :
    reducedForm 37 6 (prU1 y) (prU1 y) b a = reducedForm 37 6 (prU1 y) (prU1 y) a b := by
  unfold reducedForm
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [star_prU1, star_prU1]
  ring

lemma reducedForm_prU1_eq_prU0_dual (y : Fin 19 → ℝ) {a b : ℕ} (ha : a ≤ 6) (hb : b ≤ 6) :
    reducedForm 37 6 (prU1 y) (prU1 y) a b =
      reducedForm 37 6 (prU0 y) (prU0 y) (6 - b) (6 - a) := by
  unfold reducedForm
  change (∑ j ∈ Finset.range (31 + 1), ((Nat.choose 31 j : ℕ) : ℂ) * (star (prU1 y (j + a)) * prU1 y (j + b))) =
    ∑ j ∈ Finset.range (31 + 1), ((Nat.choose 31 j : ℕ) : ℂ) * (star (prU0 y (j + (6 - b))) * prU0 y (j + (6 - a)))
  rw [← sum_range_reflect_c 31]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hj31 : j ≤ 31 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Nat.choose_symm hj31, star_prU1, star_prU0]
  have h1 : 31 - j + a = 37 - (j + (6 - a)) := by omega
  have h2 : 31 - j + b = 37 - (j + (6 - b)) := by omega
  rw [h1, h2, prU1_eq_prU0_rev y (by omega), prU1_eq_prU0_rev y (by omega)]
  ring

lemma reducedForm_prU01_dual (y : Fin 19 → ℝ) {a b : ℕ} (ha : a ≤ 6) (hb : b ≤ 6) :
    reducedForm 37 6 (prU0 y) (prU1 y) (6 - b) (6 - a) =
      reducedForm 37 6 (prU0 y) (prU1 y) a b := by
  unfold reducedForm
  change (∑ j ∈ Finset.range (31 + 1), ((Nat.choose 31 j : ℕ) : ℂ) * (star (prU0 y (j + (6 - b))) * prU1 y (j + (6 - a)))) =
    ∑ j ∈ Finset.range (31 + 1), ((Nat.choose 31 j : ℕ) : ℂ) * (star (prU0 y (j + a)) * prU1 y (j + b))
  rw [← sum_range_reflect_c 31]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hj31 : j ≤ 31 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Nat.choose_symm hj31, star_prU0, star_prU0]
  have h1 : 31 - j + (6 - b) = 37 - (j + b) := by omega
  have h2 : 31 - j + (6 - a) = 37 - (j + a) := by omega
  rw [h1, h2, prU0_eq_prU1_rev y (by omega), prU1_eq_prU0_rev y (by omega)]
  ring

/-- Helper: extract a single matching `j ∈ range 32` satisfying `j + a = 2 * k`. -/
private lemma sum_range32_ite_choose (a k : ℕ) (c : ℂ) :
    (∑ j ∈ Finset.range 32, if j + a = 2 * k then ((Nat.choose 31 j : ℕ) : ℂ) * c else 0) =
      ((comb31Int (2 * (k : ℤ) - a) : ℤ) : ℂ) * c := by
  by_cases ha_le : a ≤ 2 * k
  · by_cases h31_le : 2 * k - a ≤ 31
    · have hmem : 2 * k - a ∈ Finset.range 32 := Finset.mem_range.mpr (by omega)
      have hcongr : (∑ j ∈ Finset.range 32, if j + a = 2 * k then ((Nat.choose 31 j : ℕ) : ℂ) * c else 0) =
          ∑ j ∈ Finset.range 32, if j = 2 * k - a then ((Nat.choose 31 j : ℕ) : ℂ) * c else 0 :=
        Finset.sum_congr rfl (fun j _ => by
          by_cases h : j + a = 2 * k
          · have h' : j = 2 * k - a := by omega
            rw [if_pos h, if_pos h']
          · have h' : j ≠ 2 * k - a := by omega
            rw [if_neg h, if_neg h'])
      rw [hcongr, Finset.sum_ite_eq' (Finset.range 32) (2 * k - a), if_pos hmem]
      rw [comb31Int_eq]
      have hnn : (0 : ℤ) ≤ 2 * (k : ℤ) - a := by omega
      have htoNat : (2 * (k : ℤ) - a).toNat = 2 * k - a := by omega
      rw [if_pos hnn, htoNat, Int.cast_natCast]
    · have hzero : ∀ j ∈ Finset.range 32, j + a ≠ 2 * k := by
        intro j hj; have := Finset.mem_range.mp hj; omega
      rw [Finset.sum_eq_zero (fun j hj => if_neg (hzero j hj))]
      rw [comb31Int_eq]
      have hnn : (0 : ℤ) ≤ 2 * (k : ℤ) - a := by omega
      have hgt : 31 < (2 * (k : ℤ) - a).toNat := by omega
      rw [if_pos hnn, Nat.choose_eq_zero_of_lt hgt]
      simp only [Nat.cast_zero, Int.cast_zero, zero_mul]
  · have hzero : ∀ j ∈ Finset.range 32, j + a ≠ 2 * k := by intro j _; omega
    rw [Finset.sum_eq_zero (fun j hj => if_neg (hzero j hj))]
    rw [comb31Int_eq]
    have hneg : ¬ ((0 : ℤ) ≤ 2 * (k : ℤ) - a) := by omega
    rw [if_neg hneg]
    simp only [Int.cast_zero, zero_mul]

lemma reducedForm_prU0_eq_sum_fin19 (y : Fin 19 → ℝ) {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ 6) (hpar : (b - a) % 2 = 0) :
    reducedForm 37 6 (prU0 y) (prU0 y) a b =
      (((∑ k : Fin 19,
        if h : k.1 + (b - a) / 2 < 19 then
          ((comb31Int (2 * (k.1 : ℤ) - a) : ℤ) : ℝ) * y k * y ⟨k.1 + (b - a) / 2, h⟩
        else 0) : ℝ) : ℂ) := by
  unfold reducedForm
  change (∑ j ∈ Finset.range 32, ((Nat.choose 31 j : ℕ) : ℂ) * (star (prU0 y (j + a)) * prU0 y (j + b))) = _
  rw [ofReal_sum_c]
  have hterm : ∀ j ∈ Finset.range 32,
      ((Nat.choose 31 j : ℕ) : ℂ) * (star (prU0 y (j + a)) * prU0 y (j + b)) =
        ∑ k : Fin 19,
          if j + a = 2 * k.1 then
            if h : k.1 + (b - a) / 2 < 19 then
              ((Nat.choose 31 j : ℕ) : ℂ) * ((y k : ℂ) * (y ⟨k.1 + (b - a) / 2, h⟩ : ℂ))
            else 0
          else 0 := by
    intro j hj
    have hj31 : j ≤ 31 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [star_prU0]
    by_cases hev : (j + a) % 2 = 0
    · have hk_lt : (j + a) / 2 < 19 := by omega
      let k₀ : Fin 19 := ⟨(j + a) / 2, hk_lt⟩
      have hcongr :
          (∑ k : Fin 19,
            if j + a = 2 * k.1 then
              if h : k.1 + (b - a) / 2 < 19 then
                ((Nat.choose 31 j : ℕ) : ℂ) * ((y k : ℂ) * (y ⟨k.1 + (b - a) / 2, h⟩ : ℂ))
              else 0
            else 0) =
          ∑ k : Fin 19,
            if k = k₀ then
              if h : k.1 + (b - a) / 2 < 19 then
                ((Nat.choose 31 j : ℕ) : ℂ) * ((y k : ℂ) * (y ⟨k.1 + (b - a) / 2, h⟩ : ℂ))
              else 0
            else 0 :=
        Finset.sum_congr rfl (fun k _ => by
          by_cases h : j + a = 2 * k.1
          · have h' : k = k₀ := by ext; dsimp [k₀]; omega
            simp only [h, h', ↓reduceIte]
          · have h' : k ≠ k₀ := by intro he; subst he; dsimp [k₀] at h; omega
            simp only [h, h', ↓reduceIte])
      rw [hcongr, Finset.sum_ite_eq' Finset.univ k₀, if_pos (Finset.mem_univ k₀)]
      have hjb_ev : (j + b) % 2 = 0 := by omega
      have hjb_div : (j + b) / 2 = k₀.1 + (b - a) / 2 := by dsimp [k₀]; omega
      have hjb_lt : k₀.1 + (b - a) / 2 < 19 := by dsimp [k₀]; omega
      rw [dif_pos hjb_lt]
      unfold prU0
      rw [dif_pos ⟨hev, hk_lt⟩, dif_pos ⟨hjb_ev, by omega⟩]
      have hfin : (⟨(j + b) / 2, by omega⟩ : Fin 19) = ⟨k₀.1 + (b - a) / 2, hjb_lt⟩ := by
        ext; exact hjb_div
      rw [hfin]
    · have hno : ∀ k : Fin 19, j + a ≠ 2 * k.1 := by intro k; omega
      unfold prU0
      rw [dif_neg (fun h => hev h.1), zero_mul, mul_zero]
      symm
      exact Finset.sum_eq_zero (fun k _ => if_neg (hno k))
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  by_cases hlt : k.1 + (b - a) / 2 < 19
  · simp_rw [dif_pos hlt]
    rw [sum_range32_ite_choose a k.1 ((y k : ℂ) * (y ⟨k.1 + (b - a) / 2, hlt⟩ : ℂ))]
    push_cast
    ring
  · simp_rw [dif_neg hlt]
    rw [Complex.ofReal_zero]
    exact Finset.sum_eq_zero (fun j _ => by split_ifs <;> rfl)

lemma reducedForm_diag_diff_eq_prC3 (y : Fin 19 → ℝ) {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ 6) (hpar : (b - a) % 2 = 0) :
    reducedForm 37 6 (prU0 y) (prU0 y) a b - reducedForm 37 6 (prU1 y) (prU1 y) a b =
      ((prC3Real y a b : ℝ) : ℂ) := by
  rw [reducedForm_prU1_eq_prU0_dual y (le_trans hab hb) hb]
  rw [reducedForm_prU0_eq_sum_fin19 y hab hb hpar]
  have hab' : 6 - b ≤ 6 - a := by omega
  have hb' : 6 - a ≤ 6 := by omega
  have hpar' : (6 - a - (6 - b)) % 2 = 0 := by omega
  rw [reducedForm_prU0_eq_sum_fin19 y hab' hb' hpar']
  have hsh : (6 - a - (6 - b)) / 2 = (b - a) / 2 := by omega
  unfold prC3Real
  rw [← Complex.ofReal_sub]
  congr 1
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp only [hsh]
  by_cases h : k.1 + (b - a) / 2 < 19
  · rw [dif_pos h, dif_pos h, dif_pos h]
    have h6b : ((6 - b : ℕ) : ℤ) = 6 - (b : ℤ) := by omega
    rw [h6b]
    push_cast
    ring
  · rw [dif_neg h, dif_neg h, dif_neg h, sub_self]

lemma reducedForm_off_eq_prC2 (y : Fin 19 → ℝ) {a b : ℕ}
    (ha : a ≤ 6) (hb : b ≤ 6) (hpar : (a + b) % 2 = 1) :
    reducedForm 37 6 (prU0 y) (prU1 y) a b = ((prC2Real y a b : ℝ) : ℂ) := by
  unfold reducedForm prC2Real
  change (∑ j ∈ Finset.range 32, ((Nat.choose 31 j : ℕ) : ℂ) * (star (prU0 y (j + a)) * prU1 y (j + b))) = _
  rw [ofReal_sum_c]
  have hterm : ∀ j ∈ Finset.range 32,
      ((Nat.choose 31 j : ℕ) : ℂ) * (star (prU0 y (j + a)) * prU1 y (j + b)) =
        ∑ k : Fin 19,
          if j + a = 2 * k.1 then
            if h : 2 * k.1 + b ≤ 37 + a ∧ (37 + a - (2 * k.1 + b)) / 2 < 19 then
              ((Nat.choose 31 j : ℕ) : ℂ) *
                ((y k : ℂ) * (y ⟨(37 + a - (2 * k.1 + b)) / 2, h.2⟩ : ℂ))
            else 0
          else 0 := by
    intro j hj
    have hj31 : j ≤ 31 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [star_prU0]
    by_cases hev : (j + a) % 2 = 0
    · have hk_lt : (j + a) / 2 < 19 := by omega
      let k₀ : Fin 19 := ⟨(j + a) / 2, hk_lt⟩
      have hcongr :
          (∑ k : Fin 19,
            if j + a = 2 * k.1 then
              if h : 2 * k.1 + b ≤ 37 + a ∧ (37 + a - (2 * k.1 + b)) / 2 < 19 then
                ((Nat.choose 31 j : ℕ) : ℂ) *
                  ((y k : ℂ) * (y ⟨(37 + a - (2 * k.1 + b)) / 2, h.2⟩ : ℂ))
              else 0
            else 0) =
          ∑ k : Fin 19,
            if k = k₀ then
              if h : 2 * k.1 + b ≤ 37 + a ∧ (37 + a - (2 * k.1 + b)) / 2 < 19 then
                ((Nat.choose 31 j : ℕ) : ℂ) *
                  ((y k : ℂ) * (y ⟨(37 + a - (2 * k.1 + b)) / 2, h.2⟩ : ℂ))
              else 0
            else 0 :=
        Finset.sum_congr rfl (fun k _ => by
          by_cases h : j + a = 2 * k.1
          · have h' : k = k₀ := by ext; dsimp [k₀]; omega
            simp only [h, h', ↓reduceIte]
          · have h' : k ≠ k₀ := by intro he; subst he; dsimp [k₀] at h; omega
            simp only [h, h', ↓reduceIte])
      rw [hcongr, Finset.sum_ite_eq' Finset.univ k₀, if_pos (Finset.mem_univ k₀)]
      have hjb_le : j + b ≤ 37 := by omega
      have hjb_ev : (37 - (j + b)) % 2 = 0 := by omega
      have hjb_lt : (37 - (j + b)) / 2 < 19 := by omega
      have hcond1 : 2 * k₀.1 + b ≤ 37 + a := by dsimp [k₀]; omega
      have hsub_eq : 37 - (j + b) = 37 + a - (2 * k₀.1 + b) := by dsimp [k₀]; omega
      have hcond2 : (37 + a - (2 * k₀.1 + b)) / 2 < 19 := by rw [← hsub_eq]; exact hjb_lt
      rw [dif_pos ⟨hcond1, hcond2⟩]
      unfold prU0 prU1
      rw [dif_pos ⟨hev, hk_lt⟩, dif_pos ⟨hjb_le, hjb_ev, hjb_lt⟩]
      have hfin : (⟨(37 - (j + b)) / 2, hjb_lt⟩ : Fin 19) =
          ⟨(37 + a - (2 * k₀.1 + b)) / 2, hcond2⟩ := by
        ext; exact congrArg (· / 2) hsub_eq
      rw [hfin]
    · have hno : ∀ k : Fin 19, j + a ≠ 2 * k.1 := by intro k; omega
      unfold prU0
      rw [dif_neg (fun h => hev h.1), zero_mul, mul_zero]
      symm
      exact Finset.sum_eq_zero (fun k _ => if_neg (hno k))
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  by_cases hcond : 2 * k.1 + b ≤ 37 + a ∧ (37 + a - (2 * k.1 + b)) / 2 < 19
  · simp_rw [dif_pos hcond]
    rw [sum_range32_ite_choose a k.1 ((y k : ℂ) * (y ⟨(37 + a - (2 * k.1 + b)) / 2, hcond.2⟩ : ℂ))]
    push_cast
    ring
  · simp_rw [dif_neg hcond]
    rw [Complex.ofReal_zero]
    exact Finset.sum_eq_zero (fun j _ => by split_ifs <;> rfl)

/-- If `y : Fin 19 → ℝ` solves the normalization equation, the 6 `C3` equations, and the 12 `C2`
equations, then `(prU0 y, prU1 y)` yields an `IsAdmissiblePICode 37 3`. -/
noncomputable def admissiblePICode_of_pr37_solution (y : Fin 19 → ℝ)
    (hnorm : (∑ k : Fin 19, (Nat.choose 37 (2 * k.1) : ℝ) * (y k) ^ 2) = 1)
    (hc3 : ∀ p ∈ c3Pairs.toList, prC3Real y p.1 p.2 = 0)
    (hc2 : ∀ p ∈ c2Pairs.toList, prC2Real y p.1 p.2 = 0) :
    IsAdmissiblePICode 37 3 := by
  let c₀ : (Fin 37 → Bool) → ℂ := fun x => prU0 y (hammingWeight x)
  let c₁ : (Fin 37 → Bool) → ℂ := fun x => prU1 y (hammingWeight x)
  have hnorm0 : innerProd c₀ c₀ = 1 := by
    dsimp only [c₀]
    rw [innerProd_hammingWeight]
    have hsum : (∑ w ∈ Finset.range 38, (Nat.choose 37 w : ℂ) * (star (prU0 y w) * prU0 y w)) =
        ((∑ k : Fin 19, (Nat.choose 37 (2 * k.1) : ℝ) * (y k) ^ 2 : ℝ) : ℂ) := by
      rw [ofReal_sum_c]
      have hstep : ∀ w ∈ Finset.range 38,
          (Nat.choose 37 w : ℂ) * (star (prU0 y w) * prU0 y w) =
            ∑ k : Fin 19, if w = 2 * k.1 then (Nat.choose 37 (2 * k.1) : ℂ) * (y k : ℂ) ^ 2 else 0 := by
        intro w hw
        have hw37 : w ≤ 37 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hw)
        rw [star_prU0]
        by_cases hev : w % 2 = 0
        · have hk_lt : w / 2 < 19 := by omega
          let k₀ : Fin 19 := ⟨w / 2, hk_lt⟩
          have hcongr :
              (∑ k : Fin 19, if w = 2 * k.1 then (Nat.choose 37 (2 * k.1) : ℂ) * (y k : ℂ) ^ 2 else 0) =
              ∑ k : Fin 19, if k = k₀ then (Nat.choose 37 (2 * k.1) : ℂ) * (y k : ℂ) ^ 2 else 0 :=
            Finset.sum_congr rfl (fun k _ => by
              by_cases h : w = 2 * k.1
              · have h' : k = k₀ := by ext; dsimp [k₀]; omega
                simp only [h, h', ↓reduceIte]
              · have h' : k ≠ k₀ := by intro he; subst he; dsimp [k₀] at h; omega
                simp only [h, h', ↓reduceIte])
          rw [hcongr, Finset.sum_ite_eq' Finset.univ k₀, if_pos (Finset.mem_univ k₀)]
          have hw2 : 2 * k₀.1 = w := by dsimp [k₀]; omega
          unfold prU0
          rw [dif_pos ⟨hev, hk_lt⟩, hw2]
          ring
        · have hno : ∀ k : Fin 19, w ≠ 2 * k.1 := by intro k; omega
          unfold prU0
          rw [dif_neg (fun h => hev h.1), mul_zero, mul_zero]
          symm
          exact Finset.sum_eq_zero (fun k _ => if_neg (hno k))
      rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Finset.sum_ite_eq' (Finset.range 38) (2 * k.1), if_pos (Finset.mem_range.mpr (by omega))]
      push_cast; rfl
    rw [hsum, hnorm, Complex.ofReal_one]
  have hnorm1 : innerProd c₁ c₁ = 1 := by
    dsimp only [c₁]
    rw [innerProd_hammingWeight]
    rw [← sum_range_reflect_c 37]
    have heq : (∑ w ∈ Finset.range (37 + 1),
        (Nat.choose 37 (37 - w) : ℂ) * (star (prU1 y (37 - w)) * prU1 y (37 - w))) =
        ∑ w ∈ Finset.range (37 + 1), (Nat.choose 37 w : ℂ) * (star (prU0 y w) * prU0 y w) := by
      refine Finset.sum_congr rfl (fun w hw => ?_)
      have hw37 : w ≤ 37 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hw)
      rw [Nat.choose_symm hw37, prU1_eq_prU0_rev y hw37]
    rw [heq, ← innerProd_hammingWeight]
    exact hnorm0
  have horth01 : innerProd c₀ c₁ = 0 := by
    dsimp only [c₀, c₁]
    rw [innerProd_hammingWeight]
    refine Finset.sum_eq_zero (fun w _ => ?_)
    unfold prU0 prU1
    by_cases h0 : w % 2 = 0 ∧ w / 2 < 19
    · have hodd : ¬ (w ≤ 37 ∧ (37 - w) % 2 = 0 ∧ (37 - w) / 2 < 19) := by omega
      rw [dif_pos h0, dif_neg hodd, mul_zero, mul_zero]
    · rw [dif_neg h0, star_zero, zero_mul, mul_zero]
  have hdiag_all : ∀ a b : ℕ, a ≤ 6 → b ≤ 6 →
      reducedForm 37 6 (prU0 y) (prU0 y) a b = reducedForm 37 6 (prU1 y) (prU1 y) a b := by
    intro a b ha hb
    by_cases hpar : (a + b) % 2 = 1
    · have hz0 : reducedForm 37 6 (prU0 y) (prU0 y) a b = 0 := by
        unfold reducedForm
        refine Finset.sum_eq_zero (fun j _ => ?_)
        unfold prU0
        by_cases h1 : (j + a) % 2 = 0 ∧ (j + a) / 2 < 19
        · have h2 : ¬ ((j + b) % 2 = 0 ∧ (j + b) / 2 < 19) := by omega
          rw [dif_pos h1, dif_neg h2, mul_zero, mul_zero]
        · rw [dif_neg h1, star_zero, zero_mul, mul_zero]
      have hz1 : reducedForm 37 6 (prU1 y) (prU1 y) a b = 0 := by
        unfold reducedForm
        refine Finset.sum_eq_zero (fun j _ => ?_)
        unfold prU1
        by_cases h1 : j + a ≤ 37 ∧ (37 - (j + a)) % 2 = 0 ∧ (37 - (j + a)) / 2 < 19
        · have h2 : ¬ (j + b ≤ 37 ∧ (37 - (j + b)) % 2 = 0 ∧ (37 - (j + b)) / 2 < 19) := by omega
          rw [dif_pos h1, dif_neg h2, mul_zero, mul_zero]
        · rw [dif_neg h1, star_zero, zero_mul, mul_zero]
      rw [hz0, hz1]
    · have hbase : ∀ u v : ℕ, u ≤ v → v ≤ 6 → (v - u) % 2 = 0 → u + v < 6 →
          reducedForm 37 6 (prU0 y) (prU0 y) u v - reducedForm 37 6 (prU1 y) (prU1 y) u v = 0 := by
        intro u v huv hv hp hlt
        rw [reducedForm_diag_diff_eq_prC3 y huv hv hp]
        rw [hc3 (u, v) (mem_c3Pairs_of_le u v huv hv hp hlt), Complex.ofReal_zero]
      have hsym : ∀ u v : ℕ, u ≤ v → v ≤ 6 → (v - u) % 2 = 0 →
          reducedForm 37 6 (prU0 y) (prU0 y) u v = reducedForm 37 6 (prU1 y) (prU1 y) u v := by
        intro u v huv hv hp
        by_cases hsum : u + v < 6
        · exact sub_eq_zero.mp (hbase u v huv hv hp hsum)
        · by_cases heq6 : u + v = 6
          · rw [reducedForm_prU1_eq_prU0_dual y (le_trans huv hv) hv]
            have h1 : 6 - v = u := by omega
            have h2 : 6 - u = v := by omega
            rw [h1, h2]
          · have hlt' : (6 - v) + (6 - u) < 6 := by omega
            have h0 := hbase (6 - v) (6 - u) (by omega) (by omega) (by omega) hlt'
            have hd1 := reducedForm_prU1_eq_prU0_dual y (le_trans huv hv) hv
            have hd2 := reducedForm_prU1_eq_prU0_dual y (a := 6 - v) (b := 6 - u) (by omega) (by omega)
            have h6a : 6 - (6 - u) = u := by omega
            have h6b : 6 - (6 - v) = v := by omega
            rw [h6a, h6b] at hd2
            rw [hd1, ← hd2]
            exact (sub_eq_zero.mp h0).symm
      by_cases hab : a ≤ b
      · exact hsym a b hab hb (by omega)
      · rw [← reducedForm_prU0_comm y a b, ← reducedForm_prU1_comm y a b]
        exact hsym b a (by omega) ha (by omega)
  have hoff_all : ∀ a b : ℕ, a ≤ 6 → b ≤ 6 →
      reducedForm 37 6 (prU0 y) (prU1 y) a b = 0 := by
    intro a b ha hb
    by_cases hpar : (a + b) % 2 = 0
    · unfold reducedForm
      refine Finset.sum_eq_zero (fun j _ => ?_)
      unfold prU0 prU1
      by_cases h1 : (j + a) % 2 = 0 ∧ (j + a) / 2 < 19
      · have h2 : ¬ (j + b ≤ 37 ∧ (37 - (j + b)) % 2 = 0 ∧ (37 - (j + b)) / 2 < 19) := by omega
        rw [dif_pos h1, dif_neg h2, mul_zero, mul_zero]
      · rw [dif_neg h1, star_zero, zero_mul, mul_zero]
    · have hodd : (a + b) % 2 = 1 := by omega
      have hbase : ∀ u v : ℕ, u ≤ 6 → v ≤ 6 → (u + v) % 2 = 1 →
          (u < 6 - v ∨ (u = 6 - v ∧ v ≤ 6 - u)) →
          reducedForm 37 6 (prU0 y) (prU1 y) u v = 0 := by
        intro u v hu hv hp hord
        rw [reducedForm_off_eq_prC2 y hu hv hp]
        rw [hc2 (u, v) (mem_c2Pairs_of_le u v hu hv hp hord), Complex.ofReal_zero]
      by_cases hord : a < 6 - b ∨ (a = 6 - b ∧ b ≤ 6 - a)
      · exact hbase a b ha hb hodd hord
      · rw [← reducedForm_prU01_dual y ha hb]
        exact hbase (6 - b) (6 - a) (by omega) (by omega) (by omega) (by omega)
  exact
    { c := fun a x => if a = 0 then c₀ x else c₁ x
      sym := fun a => by
        fin_cases a
        · simpa only [Fin.zero_eta, ↓reduceIte] using isSymmetric_of_hammingWeight (n := 37) (prU0 y)
        · simpa only [Fin.mk_one, Fin.reduceEq, ↓reduceIte] using isSymmetric_of_hammingWeight (n := 37) (prU1 y)
      orthonormal := fun a b => by
        fin_cases a <;> fin_cases b
        · simp only [Fin.zero_eta, ↓reduceIte]; exact hnorm0
        · simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ↓reduceIte]; exact horth01
        · simp only [Fin.mk_one, Fin.zero_eta, Fin.reduceEq, ↓reduceIte]
          rw [← innerProd_conj_symm, horth01, star_zero]
        · simp only [Fin.mk_one, Fin.reduceEq, ↓reduceIte]; exact hnorm1
      kl := fun P hw => by
        obtain ⟨T, hTcard, hsupp⟩ := exists_superset_support_card P hw (by omega)
        refine kl_of_diag_off ?_ ?_
        · dsimp only [c₀, c₁]
          rw [innerProd_applyPauli_hammingWeight_of_subset (prU0 y) (prU0 y) P T hTcard hsupp]
          rw [innerProd_applyPauli_hammingWeight_of_subset (prU1 y) (prU1 y) P T hTcard hsupp]
          refine Finset.sum_congr rfl (fun x₁ _ => ?_)
          have hle1 : (Finset.univ.filter (fun i : {i : Fin 37 // i ∈ T} => pauliFlip (P i.1) (x₁ i) = true)).card ≤ 6 := by
            calc _ ≤ (Finset.univ : Finset {i : Fin 37 // i ∈ T}).card := Finset.card_filter_le _ _
              _ = T.card := by simp
              _ = 6 := hTcard
          have hle2 : (Finset.univ.filter (fun i : {i : Fin 37 // i ∈ T} => x₁ i = true)).card ≤ 6 := by
            calc _ ≤ (Finset.univ : Finset {i : Fin 37 // i ∈ T}).card := Finset.card_filter_le _ _
              _ = T.card := by simp
              _ = 6 := hTcard
          rw [hdiag_all _ _ hle1 hle2]
        · dsimp only [c₀, c₁]
          rw [innerProd_applyPauli_hammingWeight_of_subset (prU0 y) (prU1 y) P T hTcard hsupp]
          refine Finset.sum_eq_zero (fun x₁ _ => ?_)
          have hle1 : (Finset.univ.filter (fun i : {i : Fin 37 // i ∈ T} => pauliFlip (P i.1) (x₁ i) = true)).card ≤ 6 := by
            calc _ ≤ (Finset.univ : Finset {i : Fin 37 // i ∈ T}).card := Finset.card_filter_le _ _
              _ = T.card := by simp
              _ = 6 := hTcard
          have hle2 : (Finset.univ.filter (fun i : {i : Fin 37 // i ∈ T} => x₁ i = true)).card ≤ 6 := by
            calc _ ≤ (Finset.univ : Finset {i : Fin 37 // i ∈ T}).card := Finset.card_filter_le _ _
              _ = T.card := by simp
              _ = 6 := hTcard
          rw [hoff_all _ _ hle1 hle2, mul_zero] }

end PIQEC.Upper
