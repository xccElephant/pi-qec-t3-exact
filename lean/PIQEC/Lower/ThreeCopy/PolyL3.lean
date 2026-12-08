import PIQEC.Lower.ThreeCopy.Copy3OffDiag

/-!
# Tridiagonal Polynomial Annihilation Bridge for `L3Op n`

Connects finite rational tridiagonal polynomial evaluation on vectors `v : Fin (3 * n + 1) → ℚ`
to the operator `L3Op n` on `span { E3 n J2 a b }`, proving:
1. `partialTimeRev3_of_poly_even`: `L3Op_poly_eval ls Ω = 0` with all `l ∈ ls` even `⇒ Θ₃(Ω) = Ω`.
2. `partialTimeRev3_of_poly_odd`: `L3Op_poly_eval ls Ω = 0` with all `l ∈ ls` odd `⇒ Θ₃(Ω) = -Ω`.
3. `eq13_of_poly_le`: `L3Op_poly_eval ls Ω = 0` with all `l ∈ ls` satisfying `l ≤ 2*t`
   `⇒ Tr(P^{⊗ 3} (Ω SWAP₂₃ - (1/2) Ω)) = 0`.
4. `L3Op_poly_eval_scaledOp`: if a rational vector `v` satisfies `polyL3Rat ... ls v = 0`, then
   `L3Op_poly_eval ls (scaledOp n d a b v) = 0`.
-/

namespace PIQEC.Lower.ThreeCopy

open Matrix PIQEC.Lower

/-! ### Part 1: Spectral Decomposition of 3-Copy Matrices under `L3Op n` -/

/-- Apply the polynomial `∏_{l ∈ ls} (L3Op n - l(l+1) I)` to a 3-copy matrix `Ω`. -/
noncomputable def L3Op_poly_eval {n : ℕ} (ls : List (Fin (n + 1)))
    (Ω : Matrix (Idx3 n) (Idx3 n) ℂ) : Matrix (Idx3 n) (Idx3 n) ℂ :=
  ls.foldr (fun l X => L3Op n X - ((l.1 * (l.1 + 1) : ℕ) : ℂ) • X) Ω

lemma L3Op_poly_eval_add {n : ℕ} (ls : List (Fin (n + 1)))
    (X Y : Matrix (Idx3 n) (Idx3 n) ℂ) :
    L3Op_poly_eval ls (X + Y) = L3Op_poly_eval ls X + L3Op_poly_eval ls Y := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    simp only [L3Op_poly_eval, List.foldr_cons] at ih ⊢
    rw [ih, L3Op_add, smul_add]; abel

lemma L3Op_poly_eval_smul {n : ℕ} (ls : List (Fin (n + 1))) (c : ℂ)
    (X : Matrix (Idx3 n) (Idx3 n) ℂ) :
    L3Op_poly_eval ls (c • X) = c • L3Op_poly_eval ls X := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    simp only [L3Op_poly_eval, List.foldr_cons] at ih ⊢
    rw [ih, L3Op_smul, smul_comm (((l.1 * (l.1 + 1) : ℕ) : ℂ)) c, smul_sub]

lemma L3Op_poly_eval_sum {n : ℕ} {ι : Type*} (ls : List (Fin (n + 1)))
    (s : Finset ι) (f : ι → Matrix (Idx3 n) (Idx3 n) ℂ) :
    L3Op_poly_eval ls (∑ i ∈ s, f i) = ∑ i ∈ s, L3Op_poly_eval ls (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    induction ls with
    | nil => rfl
    | cons l ls ih =>
      simp only [L3Op_poly_eval, List.foldr_cons] at ih ⊢
      rw [ih]; unfold L3Op T3Sand; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, L3Op_poly_eval_add, ih, Finset.sum_insert ha]

lemma L3Op_poly_eval_of_eig {n : ℕ} (ls : List (Fin (n + 1))) {k : Fin (n + 1)}
    {X : Matrix (Idx3 n) (Idx3 n) ℂ}
    (heig : L3Op n X = ((k.1 * (k.1 + 1) : ℕ) : ℂ) • X) :
    L3Op_poly_eval ls X =
    (ls.map (fun l => (((k.1 * (k.1 + 1) : ℕ) : ℂ) - ((l.1 * (l.1 + 1) : ℕ) : ℂ)))).prod • X := by
  induction ls with
  | nil => simp [L3Op_poly_eval]
  | cons l ls ih =>
    simp only [L3Op_poly_eval, List.foldr_cons, List.map_cons, List.prod_cons] at ih ⊢
    rw [ih, L3Op_smul, heig, smul_smul, smul_smul, ← sub_smul]
    congr 1; ring

/-- Every 3-copy matrix `Ω` decomposes as `∑ k : Fin (n + 1), Ω_k` with
`L3Op n (Ω_k) = k(k+1) • Ω_k`. -/
lemma exists_L3Op_spectral_decomp {n : ℕ} (Ω : Matrix (Idx3 n) (Idx3 n) ℂ) :
    ∃ comp : Fin (n + 1) → Matrix (Idx3 n) (Idx3 n) ℂ,
      (∀ k : Fin (n + 1), L3Op n (comp k) = ((k.1 * (k.1 + 1) : ℕ) : ℂ) • comp k) ∧
      Ω = ∑ k : Fin (n + 1), comp k := by
  have hcard : Fintype.card (LadderIdx n) = Module.finrank ℂ (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := by
    rw [card_ladderIdx, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one]
  let b := basisOfLinearIndependentOfCardEqFinrank (tBasis_linearIndependent n) hcard
  let comp : Fin (n + 1) → Matrix (Idx3 n) (Idx3 n) ℂ := fun k =>
    Matrix.of fun p q =>
      (∑ r : Fin (2 * k.1 + 1), b.repr (block3 Ω p.1 q.1) ⟨k, r⟩ • tBasis n k r.1) p.2 q.2
  refine ⟨comp, ?_, ?_⟩
  · intro k
    ext ⟨u1, w1⟩ ⟨u2, w2⟩
    have hblk : block3 (comp k) u1 u2 =
        ∑ r : Fin (2 * k.1 + 1), b.repr (block3 Ω u1 u2) ⟨k, r⟩ • tBasis n k r.1 := by
      ext a c; rfl
    have heig_blk : adjCasimir n (block3 (comp k) u1 u2) =
        ((k.1 * (k.1 + 1) : ℕ) : ℂ) • block3 (comp k) u1 u2 := by
      have hlin : ∀ (s : Finset (Fin (2 * k.1 + 1))),
          adjCasimir n (∑ r ∈ s, b.repr (block3 Ω u1 u2) ⟨k, r⟩ • tBasis n k r.1) =
          ∑ r ∈ s, b.repr (block3 Ω u1 u2) ⟨k, r⟩ • adjCasimir n (tBasis n k r.1) := by
        intro s; classical
        induction s using Finset.induction_on with
        | empty => unfold adjCasimir; simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          have hadd : ∀ A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
              adjCasimir n (A + B) = adjCasimir n A + adjCasimir n B := by
            intro A B; unfold adjCasimir; simp only [Matrix.mul_add, Matrix.add_mul, smul_add]; abel
          have hsm : ∀ (c : ℂ) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ),
              adjCasimir n (c • A) = c • adjCasimir n A := by
            intro c A; unfold adjCasimir
            simp only [mul_smul_comm, smul_mul_assoc, ← smul_add, smul_sub, smul_comm c]
          rw [hadd, hsm, ih]
      rw [hblk, hlin, Finset.smul_sum]
      exact Finset.sum_congr rfl (fun r _ => by
        rw [adjCasimir_tBasis]
        exact smul_comm (b.repr (block3 Ω u1 u2) ⟨k, r⟩) (((k.1 * (k.1 + 1) : ℕ) : ℂ)) (tBasis n k r.1))
    have hL3 := congrFun (congrFun (block3_L3Op n (comp k) u1 u2) w1) w2
    rw [heig_blk] at hL3
    simpa [block3] using hL3
  · ext ⟨u1, w1⟩ ⟨u2, w2⟩
    have hrep : block3 Ω u1 u2 = ∑ idx : LadderIdx n, b.repr (block3 Ω u1 u2) idx • tBasis n idx.1 idx.2.1 := by
      simpa [b] using (b.sum_repr (block3 Ω u1 u2)).symm
    have hsig : block3 Ω u1 u2 =
        ∑ k : Fin (n + 1), ∑ r : Fin (2 * k.1 + 1), b.repr (block3 Ω u1 u2) ⟨k, r⟩ • tBasis n k r.1 := by
      conv_lhs => rw [hrep, Fintype.sum_sigma]
    have hpt := congrFun (congrFun hsig w1) w2
    simpa [comp, block3, Matrix.sum_apply, Finset.sum_apply] using hpt

/-- If `L3Op_poly_eval ls Ω = 0`, then `Ω` is a sum of `L3Op n`-eigenvectors with eigenvalues
`k(k+1)` exclusively from `k ∈ ls`! -/
lemma spectral_decomp_of_poly_eq_zero {n : ℕ} {ls : List (Fin (n + 1))}
    {Ω : Matrix (Idx3 n) (Idx3 n) ℂ} (h0 : L3Op_poly_eval ls Ω = 0) :
    ∃ comp : Fin (n + 1) → Matrix (Idx3 n) (Idx3 n) ℂ,
      (∀ k : Fin (n + 1), L3Op n (comp k) = ((k.1 * (k.1 + 1) : ℕ) : ℂ) • comp k) ∧
      (∀ k : Fin (n + 1), k ∉ ls → comp k = 0) ∧
      Ω = ∑ k : Fin (n + 1), comp k := by
  obtain ⟨comp, heig, hsum⟩ := exists_L3Op_spectral_decomp Ω
  refine ⟨comp, heig, ?_, hsum⟩
  intro k hk_not
  have hpoly0 : ∑ j : Fin (n + 1),
      (ls.map (fun l => (((j.1 * (j.1 + 1) : ℕ) : ℂ) - ((l.1 * (l.1 + 1) : ℕ) : ℂ)))).prod • comp j = 0 := by
    rw [hsum, L3Op_poly_eval_sum] at h0
    simpa [L3Op_poly_eval_of_eig ls (heig _)] using h0
  -- Project onto eigenspace `k` via `hsInner` on each `(u1, u2)` block!
  ext ⟨u1, w1⟩ ⟨u2, w2⟩
  have hblk_eig : ∀ j : Fin (n + 1),
      adjCasimir n (block3 (comp j) u1 u2) = ((j.1 * (j.1 + 1) : ℕ) : ℂ) • block3 (comp j) u1 u2 := by
    intro j; rw [← block3_L3Op, heig j]; ext a c; rfl
  have hblk_orth : ∀ j : Fin (n + 1), j ≠ k →
      hsInner (block3 (comp k) u1 u2) (block3 (comp j) u1 u2) = 0 := by
    intro j hne
    have h1 := hsInner_adjCasimir_symm (block3 (comp k) u1 u2) (block3 (comp j) u1 u2)
    rw [hblk_eig k, hblk_eig j] at h1
    have hL : hsInner (block3 (comp k) u1 u2) (((j.1 * (j.1 + 1) : ℕ) : ℂ) • block3 (comp j) u1 u2) =
        ((j.1 * (j.1 + 1) : ℕ) : ℂ) * hsInner (block3 (comp k) u1 u2) (block3 (comp j) u1 u2) := by
      unfold hsInner; rw [mul_smul_comm, Matrix.trace_smul, smul_eq_mul]
    have hR : hsInner (((k.1 * (k.1 + 1) : ℕ) : ℂ) • block3 (comp k) u1 u2) (block3 (comp j) u1 u2) =
        ((k.1 * (k.1 + 1) : ℕ) : ℂ) * hsInner (block3 (comp k) u1 u2) (block3 (comp j) u1 u2) := by
      unfold hsInner; rw [Matrix.conjTranspose_smul, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]; simp
    rw [hL, hR] at h1
    have hdiff : ((j.1 * (j.1 + 1) : ℕ) : ℂ) - ((k.1 * (k.1 + 1) : ℕ) : ℂ) ≠ 0 := by
      intro hc
      have : j.1 * (j.1 + 1) = k.1 * (k.1 + 1) := Nat.cast_injective (sub_eq_zero.mp hc)
      exact hne (Fin.ext (by nlinarith))
    exact (mul_eq_zero.mp (by linear_combination h1)).resolve_left hdiff
  have hblk_sum0 : (∑ j : Fin (n + 1),
      (ls.map (fun l => (((j.1 * (j.1 + 1) : ℕ) : ℂ) - ((l.1 * (l.1 + 1) : ℕ) : ℂ)))).prod •
        block3 (comp j) u1 u2) = 0 := by
    ext a c
    have hpt := congrFun (congrFun hpoly0 (u1, a)) (u2, c)
    simpa [block3, Matrix.sum_apply, Finset.sum_apply] using hpt
  have hhs0 : hsInner (block3 (comp k) u1 u2) (∑ j : Fin (n + 1),
      (ls.map (fun l => (((j.1 * (j.1 + 1) : ℕ) : ℂ) - ((l.1 * (l.1 + 1) : ℕ) : ℂ)))).prod •
        block3 (comp j) u1 u2) = 0 := by
    rw [hblk_sum0]; unfold hsInner; simp
  have hexp : hsInner (block3 (comp k) u1 u2) (∑ j : Fin (n + 1),
      (ls.map (fun l => (((j.1 * (j.1 + 1) : ℕ) : ℂ) - ((l.1 * (l.1 + 1) : ℕ) : ℂ)))).prod •
        block3 (comp j) u1 u2) =
      (ls.map (fun l => (((k.1 * (k.1 + 1) : ℕ) : ℂ) - ((l.1 * (l.1 + 1) : ℕ) : ℂ)))).prod *
        hsInner (block3 (comp k) u1 u2) (block3 (comp k) u1 u2) := by
    unfold hsInner
    rw [Matrix.mul_sum, Matrix.trace_sum, Finset.sum_eq_single k]
    · rw [mul_smul_comm, Matrix.trace_smul, smul_eq_mul]
    · intro j _ hne
      rw [mul_smul_comm, Matrix.trace_smul, smul_eq_mul]
      change _ * hsInner (block3 (comp k) u1 u2) (block3 (comp j) u1 u2) = 0
      rw [hblk_orth j hne, mul_zero]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  rw [hexp] at hhs0
  have hprod_ne : (ls.map (fun l => (((k.1 * (k.1 + 1) : ℕ) : ℂ) - ((l.1 * (l.1 + 1) : ℕ) : ℂ)))).prod ≠ 0 := by
    have haux : ∀ (ys : List (Fin (n + 1))), k ∉ ys →
        (ys.map (fun l => (((k.1 * (k.1 + 1) : ℕ) : ℂ) - ((l.1 * (l.1 + 1) : ℕ) : ℂ)))).prod ≠ 0 := by
      intro ys
      induction ys with
      | nil => intro _; simp
      | cons l ys ih =>
        intro hnot
        simp only [List.map_cons, List.prod_cons]
        have hkl : k ≠ l := fun h => hnot (by simp [h])
        have hdiff : (((k.1 * (k.1 + 1) : ℕ) : ℂ) - ((l.1 * (l.1 + 1) : ℕ) : ℂ)) ≠ 0 := by
          intro hc
          have : k.1 * (k.1 + 1) = l.1 * (l.1 + 1) := Nat.cast_injective (sub_eq_zero.mp hc)
          exact hkl (Fin.ext (by nlinarith))
        exact mul_ne_zero hdiff (ih (fun hm => hnot (List.mem_cons_of_mem _ hm)))
    exact haux ls hk_not
  have hself0 : hsInner (block3 (comp k) u1 u2) (block3 (comp k) u1 u2) = 0 :=
    (mul_eq_zero.mp hhs0).resolve_left hprod_ne
  have hblk0 : block3 (comp k) u1 u2 = 0 := hsInner_self_eq_zero hself0
  have hpt := congrFun (congrFun hblk0 w1) w2
  simpa [block3] using hpt

/-- **Corollary 1 (`partialTimeRev3_of_poly_even`)**: If `L3Op_poly_eval ls Ω = 0` with every
`l ∈ ls` even, then `partialTimeRev3 n Ω = Ω`. -/
theorem partialTimeRev3_of_poly_even {n : ℕ} {ls : List (Fin (n + 1))}
    {Ω : Matrix (Idx3 n) (Idx3 n) ℂ}
    (heven : ∀ l ∈ ls, l.1 % 2 = 0)
    (h0 : L3Op_poly_eval ls Ω = 0) :
    partialTimeRev3 n Ω = Ω := by
  obtain ⟨comp, heig, hzero, rfl⟩ := spectral_decomp_of_poly_eq_zero h0
  rw [partialTimeRev3_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  by_cases hk : k ∈ ls
  · rw [partialTimeRev3_eq_of_L3Op_eig (heig k)]
    have hpar : (-1 : ℂ) ^ k.1 = 1 := by
      have hm := heven k hk
      obtain ⟨m, hm'⟩ : ∃ m, k.1 = 2 * m := ⟨k.1 / 2, by omega⟩
      rw [hm', pow_mul]; norm_num
    rw [hpar, one_smul]
  · rw [hzero k hk]
    ext ⟨u1, w1⟩ ⟨u2, w2⟩
    have hb : block3 (0 : Matrix (Idx3 n) (Idx3 n) ℂ) u1 u2 = 0 := by ext a c; rfl
    simp [partialTimeRev3, hb, timeRevOp]

/-- **Corollary 2 (`partialTimeRev3_of_poly_odd`)**: If `L3Op_poly_eval ls Ω = 0` with every
`l ∈ ls` odd, then `partialTimeRev3 n Ω = -Ω`. -/
theorem partialTimeRev3_of_poly_odd {n : ℕ} {ls : List (Fin (n + 1))}
    {Ω : Matrix (Idx3 n) (Idx3 n) ℂ}
    (hodd : ∀ l ∈ ls, l.1 % 2 = 1)
    (h0 : L3Op_poly_eval ls Ω = 0) :
    partialTimeRev3 n Ω = -Ω := by
  obtain ⟨comp, heig, hzero, rfl⟩ := spectral_decomp_of_poly_eq_zero h0
  rw [partialTimeRev3_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  by_cases hk : k ∈ ls
  · rw [partialTimeRev3_eq_of_L3Op_eig (heig k)]
    have hpar : (-1 : ℂ) ^ k.1 = -1 := by
      have hm := hodd k hk
      obtain ⟨m, hm'⟩ : ∃ m, k.1 = 2 * m + 1 := ⟨k.1 / 2, by omega⟩
      rw [hm', pow_add, pow_mul]; norm_num
    rw [hpar, neg_one_smul]
  · rw [hzero k hk, neg_zero]
    ext ⟨u1, w1⟩ ⟨u2, w2⟩
    have hb : block3 (0 : Matrix (Idx3 n) (Idx3 n) ℂ) u1 u2 = 0 := by ext a c; rfl
    simp [partialTimeRev3, hb, timeRevOp]

/-- **Corollary 3 (`eq13_of_poly_le`)**: If `L3Op_poly_eval ls Ω = 0` with every `l ∈ ls`
satisfying `l ≤ 2 * t`, then Eq. (13) holds: `Tr(P^{⊗ 3} (Ω SWAP₂₃ - (1/2) Ω)) = 0`. -/
theorem eq13_of_poly_le {n t : ℕ} (code : IsAdmissiblePICode n t)
    (v : Fin 2 → Fin (n + 1) → ℂ) (hv : ∀ a : Fin 2, dickeEmbed (v a) = code.c a)
    {ls : List (Fin (n + 1))} (hle : ∀ l ∈ ls, l.1 ≤ 2 * t)
    {Ω : Matrix (Idx3 n) (Idx3 n) ℂ} (h0 : L3Op_poly_eval ls Ω = 0) :
    let P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
      Matrix.of fun i j => v 0 i * star (v 0 j) + v 1 i * star (v 1 j)
    (kron2 (kron P P) P * (Ω * swap23 n - ((1 : ℂ) / 2) • Ω)).trace = 0 := by
  intro P
  obtain ⟨comp, heig, hzero, rfl⟩ := spectral_decomp_of_poly_eq_zero h0
  have hrew : (∑ k : Fin (n + 1), comp k) * swap23 n - ((1 : ℂ) / 2) • ∑ k : Fin (n + 1), comp k =
      ∑ k : Fin (n + 1), (comp k * swap23 n - ((1 : ℂ) / 2) • comp k) := by
    rw [Matrix.sum_mul, Finset.smul_sum, Finset.sum_sub_distrib]
  rw [hrew, Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_eq_zero (fun k _ => ?_)
  by_cases hk : k ∈ ls
  · exact eq13_of_L3Op_eig code v hv (hle k hk) (heig k)
  · rw [hzero k hk]; simp

/-! ### Part 2: Rational Tridiagonal Evaluation on Scaled `E3` Basis -/

/-- Exact rational diagonal entry of `L3_{a, b}` at `J2`. -/
def L3DiagQ (n J2 a b : ℕ) : ℚ :=
  if J2 = 0 then ((n * (n + 2) : ℕ) : ℚ) / 2
  else
    ((n * (n + 2) : ℕ) : ℚ) / 2 -
    ((((J2 * (J2 + 2) : ℕ) : ℚ) + ((n * (n + 2) : ℕ) : ℚ) - 4 * ((a * (a + 1) : ℕ) : ℚ)) *
     (((J2 * (J2 + 2) : ℕ) : ℚ) + ((n * (n + 2) : ℕ) : ℚ) - 4 * ((b * (b + 1) : ℕ) : ℚ))) /
    (8 * ((J2 * (J2 + 2) : ℕ) : ℚ))

/-- Exact rational `gammaUpQ n J2 a` matching `gammaUpR n J2 a`. -/
def gammaUpQ (n J2 a : ℕ) : ℚ :=
  ((((J2 + 2 : ℚ) ^ 2 - (2 * (a : ℚ) - (n : ℚ)) ^ 2) *
    ((2 * (a : ℚ) + (n : ℚ) + 2) ^ 2 - (J2 + 2 : ℚ) ^ 2))) /
  (32 * ((J2 : ℚ) + 2) * ((J2 : ℚ) + 3))

lemma L3DiagQ_cast (n J2 a b : ℕ) :
    ((L3DiagQ n J2 a b : ℚ) : ℂ) = (((n * (n + 2) : ℕ) : ℂ) / 2) - 2 * gammaDiag n J2 a b := by
  unfold L3DiagQ gammaDiag
  by_cases hJ0 : J2 = 0
  · subst hJ0; simp
  · rw [if_neg hJ0, if_neg hJ0]
    push_cast
    have hJne : ((J2 * (J2 + 2) : ℕ) : ℂ) ≠ 0 := by
      have hpos : 0 < J2 * (J2 + 2) := Nat.mul_pos (Nat.pos_of_ne_zero hJ0) (by omega)
      exact_mod_cast hpos.ne'
    field_simp [hJne]; ring

lemma gammaUpQ_cast (n J2 a : ℕ) : ((gammaUpQ n J2 a : ℚ) : ℝ) = gammaUpR n J2 a := by
  unfold gammaUpQ gammaUpR; push_cast; rfl

/-- One step `(L3'_{a, b} - l(l+1) I) v` on a rational vector `v : Fin (3 * n + 1) → ℚ` supported on
valid `J2` for `(a, b)`, using rational off-diagonals `L3_up` (`J2 → J2+2` in matrix `(J2, J2+2)`)
and `L3_dn` (`(J2+2, J2)`). -/
def stepL3Rat (n a b : ℕ) (L3_up L3_dn : Fin (3 * n + 1) → ℚ) (l : Fin (n + 1))
    (v : Fin (3 * n + 1) → ℚ) : Fin (3 * n + 1) → ℚ := fun J2 =>
  if IsValidPair3 n J2.1 a ∧ IsValidPair3 n J2.1 b then
    (L3DiagQ n J2.1 a b - ((l.1 * (l.1 + 1) : ℕ) : ℚ)) * v J2 +
    (if h2 : J2.1 + 2 < 3 * n + 1 then
      if IsValidPair3 n (J2.1 + 2) a ∧ IsValidPair3 n (J2.1 + 2) b then
        L3_up J2 * v ⟨J2.1 + 2, h2⟩
      else 0
    else 0) +
    (if h0 : 2 ≤ J2.1 then
      if IsValidPair3 n (J2.1 - 2) a ∧ IsValidPair3 n (J2.1 - 2) b then
        L3_dn ⟨J2.1 - 2, by omega⟩ * v ⟨J2.1 - 2, by omega⟩
      else 0
    else 0)
  else 0

/-- Polynomial evaluation `∏_{l ∈ ls} (L3'_{a, b} - l(l+1) I) v` on `Fin (3 * n + 1) → ℚ`. -/
def polyL3Rat (n a b : ℕ) (L3_up L3_dn : Fin (3 * n + 1) → ℚ)
    (ls : List (Fin (n + 1))) (v : Fin (3 * n + 1) → ℚ) : Fin (3 * n + 1) → ℚ :=
  ls.foldr (fun l w => stepL3Rat n a b L3_up L3_dn l w) v

/-- Scaled operator `Ω_v := ∑_{J2 valid} (v J2 / ((J2+1) √(d J2 a * d J2 b))) • E3 n J2 a b`. -/
noncomputable def scaledE3Op (n : ℕ) (d : Fin (3 * n + 1) → Fin (n + 1) → ℚ)
    (a b : Fin (n + 1)) (v : Fin (3 * n + 1) → ℚ) : Matrix (Idx3 n) (Idx3 n) ℂ :=
  ∑ J2 : Fin (3 * n + 1),
    if IsValidPair3 n J2.1 a.1 ∧ IsValidPair3 n J2.1 b.1 then
      (((v J2 : ℚ) : ℂ) / ((((J2.1 + 1 : ℕ) : ℂ)) *
        ((Real.sqrt ((d J2 a : ℝ) * (d J2 b : ℝ)) : ℝ) : ℂ))) • E3 n J2.1 a.1 b.1
    else 0

/-- **Key Bridge Lemma (`L3Op_scaledE3Op_step`)**: Applying `(L3Op n - l(l+1) I)` to
`scaledE3Op n d a b v` equals `scaledE3Op n d a b (stepL3Rat ... l v)`! -/
lemma L3Op_scaledE3Op_step {n : ℕ} (d : Fin (3 * n + 1) → Fin (n + 1) → ℚ)
    (hd_pos : ∀ J2 c, IsValidPair3 n J2.1 c.1 → 0 < d J2 c)
    (a b : Fin (n + 1)) (L3_up L3_dn : Fin (3 * n + 1) → ℚ)
    (hUp : ∀ (J2 : Fin (3 * n + 1)) (h2 : J2.1 + 2 < 3 * n + 1),
      IsValidPair3 n J2.1 a.1 → IsValidPair3 n J2.1 b.1 →
      IsValidPair3 n (J2.1 + 2) a.1 → IsValidPair3 n (J2.1 + 2) b.1 →
      L3_up J2 < 0 ∧
      L3_up J2 * L3_up J2 * (d ⟨J2.1 + 2, h2⟩ a * d ⟨J2.1 + 2, h2⟩ b) =
        4 * gammaUpQ n J2.1 a.1 * gammaUpQ n J2.1 b.1 * (d J2 a * d J2 b))
    (hDn : ∀ (J2 : Fin (3 * n + 1)) (h2 : J2.1 + 2 < 3 * n + 1),
      IsValidPair3 n J2.1 a.1 → IsValidPair3 n J2.1 b.1 →
      IsValidPair3 n (J2.1 + 2) a.1 → IsValidPair3 n (J2.1 + 2) b.1 →
      L3_dn J2 * (((J2.1 + 1 : ℕ) : ℚ) * d J2 a * d J2 b) =
        L3_up J2 * (((J2.1 + 3 : ℕ) : ℚ) * d ⟨J2.1 + 2, h2⟩ a * d ⟨J2.1 + 2, h2⟩ b))
    (l : Fin (n + 1)) (v : Fin (3 * n + 1) → ℚ) :
    L3Op n (scaledE3Op n d a b v) - ((l.1 * (l.1 + 1) : ℕ) : ℂ) • scaledE3Op n d a b v =
    scaledE3Op n d a b (stepL3Rat n a.1 b.1 L3_up L3_dn l v) := by
  -- Helper: relate `L3_up` and `L3_dn` in `ℝ` to `-2 √(gammaUpR a * gammaUpR b)` and `-2 √(gammaDnR a * gammaDnR b)`!
  let s : Fin (3 * n + 1) → ℝ := fun J2 => ((J2.1 + 1 : ℕ) : ℝ) * Real.sqrt ((d J2 a : ℝ) * (d J2 b : ℝ))
  have hs_pos : ∀ J2 : Fin (3 * n + 1), IsValidPair3 n J2.1 a.1 → IsValidPair3 n J2.1 b.1 → 0 < s J2 := by
    intro J2 ha hb
    dsimp only [s]
    have hda : (0 : ℝ) < (d J2 a : ℝ) := by exact_mod_cast hd_pos J2 a ha
    have hdb : (0 : ℝ) < (d J2 b : ℝ) := by exact_mod_cast hd_pos J2 b hb
    exact mul_pos (by positivity) (Real.sqrt_pos.mpr (mul_pos hda hdb))
  have hL3up_real : ∀ (J2 : Fin (3 * n + 1)) (h2 : J2.1 + 2 < 3 * n + 1),
      IsValidPair3 n J2.1 a.1 → IsValidPair3 n J2.1 b.1 →
      IsValidPair3 n (J2.1 + 2) a.1 → IsValidPair3 n (J2.1 + 2) b.1 →
      ((L3_up J2 : ℚ) : ℝ) / s J2 =
        -(2 * Real.sqrt (gammaDnR n J2.1 a.1 * gammaDnR n J2.1 b.1)) / s ⟨J2.1 + 2, h2⟩ := by
    intro J2 h2 ha hb ha2 hb2
    obtain ⟨hneg, hsq⟩ := hUp J2 h2 ha hb ha2 hb2
    have hda0 : (0 : ℝ) < (d J2 a : ℝ) := by exact_mod_cast hd_pos J2 a ha
    have hdb0 : (0 : ℝ) < (d J2 b : ℝ) := by exact_mod_cast hd_pos J2 b hb
    have hda2 : (0 : ℝ) < (d ⟨J2.1 + 2, h2⟩ a : ℝ) := by exact_mod_cast hd_pos ⟨J2.1 + 2, h2⟩ a ha2
    have hdb2 : (0 : ℝ) < (d ⟨J2.1 + 2, h2⟩ b : ℝ) := by exact_mod_cast hd_pos ⟨J2.1 + 2, h2⟩ b hb2
    have hsqR : ((L3_up J2 : ℚ) : ℝ) * ((L3_up J2 : ℚ) : ℝ) * ((d ⟨J2.1 + 2, h2⟩ a : ℝ) * (d ⟨J2.1 + 2, h2⟩ b : ℝ)) =
        4 * gammaUpR n J2.1 a.1 * gammaUpR n J2.1 b.1 * ((d J2 a : ℝ) * (d J2 b : ℝ)) := by
      have hc := congrArg (Rat.cast (K := ℝ)) hsq
      simpa [gammaUpQ_cast] using hc
    have hrel_dn : ∀ c : Fin (n + 1),
        gammaDnR n J2.1 c.1 = gammaUpR n J2.1 c.1 * ((((J2.1 + 3 : ℕ) : ℝ)) / (((J2.1 + 1 : ℕ) : ℝ))) := by
      intro c; unfold gammaDnR gammaUpR
      have h1' : (J2.1 : ℝ) + 1 ≠ 0 := by positivity
      have h2' : (J2.1 : ℝ) + 2 ≠ 0 := by positivity
      have h3' : (J2.1 : ℝ) + 3 ≠ 0 := by positivity
      push_cast; field_simp [h1', h2', h3']
    have hs0_ne : s J2 ≠ 0 := (hs_pos J2 ha hb).ne'
    have hs2_ne : s ⟨J2.1 + 2, h2⟩ ≠ 0 := (hs_pos ⟨J2.1 + 2, h2⟩ ha2 hb2).ne'
    have hLHS_neg : ((L3_up J2 : ℚ) : ℝ) / s J2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hneg.le) (hs_pos J2 ha hb).le
    have hRHS_neg : -(2 * Real.sqrt (gammaDnR n J2.1 a.1 * gammaDnR n J2.1 b.1)) / s ⟨J2.1 + 2, h2⟩ ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith [Real.sqrt_nonneg (gammaDnR n J2.1 a.1 * gammaDnR n J2.1 b.1)])
        (hs_pos ⟨J2.1 + 2, h2⟩ ha2 hb2).le
    have hsq_both : (((L3_up J2 : ℚ) : ℝ) / s J2) * (((L3_up J2 : ℚ) : ℝ) / s J2) =
        (-(2 * Real.sqrt (gammaDnR n J2.1 a.1 * gammaDnR n J2.1 b.1)) / s ⟨J2.1 + 2, h2⟩) *
        (-(2 * Real.sqrt (gammaDnR n J2.1 a.1 * gammaDnR n J2.1 b.1)) / s ⟨J2.1 + 2, h2⟩) := by
      rw [div_mul_div_comm, div_mul_div_comm, div_eq_div_iff (mul_ne_zero hs0_ne hs0_ne) (mul_ne_zero hs2_ne hs2_ne)]
      have hs0_sq : s J2 * s J2 = (((J2.1 + 1 : ℕ) : ℝ) ^ 2) * ((d J2 a : ℝ) * (d J2 b : ℝ)) := by
        dsimp only [s]; calc _ = (((J2.1 + 1 : ℕ) : ℝ) ^ 2) *
              (Real.sqrt ((d J2 a : ℝ) * (d J2 b : ℝ)) * Real.sqrt ((d J2 a : ℝ) * (d J2 b : ℝ))) := by ring
          _ = _ := by rw [Real.mul_self_sqrt (mul_pos hda0 hdb0).le]
      have hs2_sq : s ⟨J2.1 + 2, h2⟩ * s ⟨J2.1 + 2, h2⟩ =
          (((J2.1 + 3 : ℕ) : ℝ) ^ 2) * ((d ⟨J2.1 + 2, h2⟩ a : ℝ) * (d ⟨J2.1 + 2, h2⟩ b : ℝ)) := by
        dsimp only [s]; calc _ = (((J2.1 + 2 + 1 : ℕ) : ℝ) ^ 2) *
              (Real.sqrt ((d ⟨J2.1 + 2, h2⟩ a : ℝ) * (d ⟨J2.1 + 2, h2⟩ b : ℝ)) *
                Real.sqrt ((d ⟨J2.1 + 2, h2⟩ a : ℝ) * (d ⟨J2.1 + 2, h2⟩ b : ℝ))) := by ring
          _ = _ := by rw [Real.mul_self_sqrt (mul_pos hda2 hdb2).le]
      have hdn_nn : 0 ≤ gammaDnR n J2.1 a.1 * gammaDnR n J2.1 b.1 :=
        mul_nonneg (gammaDnR_pos ha ha2).le (gammaDnR_pos hb hb2).le
      have hsqrt_sq : (-(2 * Real.sqrt (gammaDnR n J2.1 a.1 * gammaDnR n J2.1 b.1))) *
          (-(2 * Real.sqrt (gammaDnR n J2.1 a.1 * gammaDnR n J2.1 b.1))) =
          4 * (gammaDnR n J2.1 a.1 * gammaDnR n J2.1 b.1) := by
        calc _ = 4 * (Real.sqrt (gammaDnR n J2.1 a.1 * gammaDnR n J2.1 b.1) *
              Real.sqrt (gammaDnR n J2.1 a.1 * gammaDnR n J2.1 b.1)) := by ring
          _ = _ := by rw [Real.mul_self_sqrt hdn_nn]
      rw [hs0_sq, hs2_sq, hsqrt_sq, hrel_dn a, hrel_dn b]
      have h1ne : ((J2.1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      calc ((L3_up J2 : ℚ) : ℝ) * ((L3_up J2 : ℚ) : ℝ) *
            ((((J2.1 + 3 : ℕ) : ℝ) ^ 2) * ((d ⟨J2.1 + 2, h2⟩ a : ℝ) * (d ⟨J2.1 + 2, h2⟩ b : ℝ)))
          = (((J2.1 + 3 : ℕ) : ℝ) ^ 2) *
              (((L3_up J2 : ℚ) : ℝ) * ((L3_up J2 : ℚ) : ℝ) * ((d ⟨J2.1 + 2, h2⟩ a : ℝ) * (d ⟨J2.1 + 2, h2⟩ b : ℝ))) := by ring
        _ = (((J2.1 + 3 : ℕ) : ℝ) ^ 2) *
              (4 * gammaUpR n J2.1 a.1 * gammaUpR n J2.1 b.1 * ((d J2 a : ℝ) * (d J2 b : ℝ))) := by rw [hsqR]
        _ = 4 * (gammaUpR n J2.1 a.1 * (((J2.1 + 3 : ℕ) : ℝ) / ((J2.1 + 1 : ℕ) : ℝ)) *
              (gammaUpR n J2.1 b.1 * (((J2.1 + 3 : ℕ) : ℝ) / ((J2.1 + 1 : ℕ) : ℝ)))) *
              ((((J2.1 + 1 : ℕ) : ℝ) ^ 2) * ((d J2 a : ℝ) * (d J2 b : ℝ))) := by field_simp [h1ne]
    nlinarith
  have hL3dn_real : ∀ (J2 : Fin (3 * n + 1)) (h2 : J2.1 + 2 < 3 * n + 1),
      IsValidPair3 n J2.1 a.1 → IsValidPair3 n J2.1 b.1 →
      IsValidPair3 n (J2.1 + 2) a.1 → IsValidPair3 n (J2.1 + 2) b.1 →
      ((L3_dn J2 : ℚ) : ℝ) / s ⟨J2.1 + 2, h2⟩ =
        -(2 * Real.sqrt (gammaUpR n J2.1 a.1 * gammaUpR n J2.1 b.1)) / s J2 := by
    intro J2 h2 ha hb ha2 hb2
    have hupR := hL3up_real J2 h2 ha hb ha2 hb2
    have hdnR : ((L3_dn J2 : ℚ) : ℝ) * (((J2.1 + 1 : ℕ) : ℝ) * (d J2 a : ℝ) * (d J2 b : ℝ)) =
        ((L3_up J2 : ℚ) : ℝ) * (((J2.1 + 3 : ℕ) : ℝ) * (d ⟨J2.1 + 2, h2⟩ a : ℝ) * (d ⟨J2.1 + 2, h2⟩ b : ℝ)) := by
      have hc := congrArg (Rat.cast (K := ℝ)) (hDn J2 h2 ha hb ha2 hb2)
      simpa using hc
    have hda0 : (0 : ℝ) < (d J2 a : ℝ) := by exact_mod_cast hd_pos J2 a ha
    have hdb0 : (0 : ℝ) < (d J2 b : ℝ) := by exact_mod_cast hd_pos J2 b hb
    have hda2 : (0 : ℝ) < (d ⟨J2.1 + 2, h2⟩ a : ℝ) := by exact_mod_cast hd_pos ⟨J2.1 + 2, h2⟩ a ha2
    have hdb2 : (0 : ℝ) < (d ⟨J2.1 + 2, h2⟩ b : ℝ) := by exact_mod_cast hd_pos ⟨J2.1 + 2, h2⟩ b hb2
    have hs0_ne : s J2 ≠ 0 := (hs_pos J2 ha hb).ne'
    have hs2_ne : s ⟨J2.1 + 2, h2⟩ ≠ 0 := (hs_pos ⟨J2.1 + 2, h2⟩ ha2 hb2).ne'
    have hrel_dn : Real.sqrt (gammaDnR n J2.1 a.1 * gammaDnR n J2.1 b.1) =
        Real.sqrt (gammaUpR n J2.1 a.1 * gammaUpR n J2.1 b.1) * ((((J2.1 + 3 : ℕ) : ℝ)) / (((J2.1 + 1 : ℕ) : ℝ))) := by
      have h1 : ∀ c : Fin (n + 1),
          gammaDnR n J2.1 c.1 = gammaUpR n J2.1 c.1 * ((((J2.1 + 3 : ℕ) : ℝ)) / (((J2.1 + 1 : ℕ) : ℝ))) := by
        intro c; unfold gammaDnR gammaUpR
        have h1' : (J2.1 : ℝ) + 1 ≠ 0 := by positivity
        have h2' : (J2.1 : ℝ) + 2 ≠ 0 := by positivity
        have h3' : (J2.1 : ℝ) + 3 ≠ 0 := by positivity
        push_cast; field_simp [h1', h2', h3']
      rw [h1 a, h1 b]
      have hrat : 0 ≤ (((J2.1 + 3 : ℕ) : ℝ) / ((J2.1 + 1 : ℕ) : ℝ)) := by positivity
      calc Real.sqrt (gammaUpR n J2.1 a.1 * (((J2.1 + 3 : ℕ) : ℝ) / ((J2.1 + 1 : ℕ) : ℝ)) *
            (gammaUpR n J2.1 b.1 * (((J2.1 + 3 : ℕ) : ℝ) / ((J2.1 + 1 : ℕ) : ℝ))))
          = Real.sqrt ((gammaUpR n J2.1 a.1 * gammaUpR n J2.1 b.1) *
            ((((J2.1 + 3 : ℕ) : ℝ) / ((J2.1 + 1 : ℕ) : ℝ)) * (((J2.1 + 3 : ℕ) : ℝ) / ((J2.1 + 1 : ℕ) : ℝ)))) := by
              congr 1; ring
        _ = Real.sqrt (gammaUpR n J2.1 a.1 * gammaUpR n J2.1 b.1) *
            Real.sqrt ((((J2.1 + 3 : ℕ) : ℝ) / ((J2.1 + 1 : ℕ) : ℝ)) * (((J2.1 + 3 : ℕ) : ℝ) / ((J2.1 + 1 : ℕ) : ℝ))) :=
              Real.sqrt_mul (mul_nonneg (gammaUpR_pos ha ha2).le (gammaUpR_pos hb hb2).le) _
        _ = _ := by rw [Real.sqrt_mul_self hrat]
    -- Use `hupR` and `hdnR` to conclude directly!
    have hs0_sq : s J2 * s J2 = (((J2.1 + 1 : ℕ) : ℝ) ^ 2) * ((d J2 a : ℝ) * (d J2 b : ℝ)) := by
      dsimp only [s]; calc _ = (((J2.1 + 1 : ℕ) : ℝ) ^ 2) *
            (Real.sqrt ((d J2 a : ℝ) * (d J2 b : ℝ)) * Real.sqrt ((d J2 a : ℝ) * (d J2 b : ℝ))) := by ring
        _ = _ := by rw [Real.mul_self_sqrt (mul_pos hda0 hdb0).le]
    have hs2_sq : s ⟨J2.1 + 2, h2⟩ * s ⟨J2.1 + 2, h2⟩ =
        (((J2.1 + 3 : ℕ) : ℝ) ^ 2) * ((d ⟨J2.1 + 2, h2⟩ a : ℝ) * (d ⟨J2.1 + 2, h2⟩ b : ℝ)) := by
      dsimp only [s]; calc _ = (((J2.1 + 2 + 1 : ℕ) : ℝ) ^ 2) *
            (Real.sqrt ((d ⟨J2.1 + 2, h2⟩ a : ℝ) * (d ⟨J2.1 + 2, h2⟩ b : ℝ)) *
              Real.sqrt ((d ⟨J2.1 + 2, h2⟩ a : ℝ) * (d ⟨J2.1 + 2, h2⟩ b : ℝ))) := by ring
        _ = _ := by rw [Real.mul_self_sqrt (mul_pos hda2 hdb2).le]
    have h1ne : ((J2.1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have h3ne : ((J2.1 + 3 : ℕ) : ℝ) ≠ 0 := by positivity
    have hdn_s : ((L3_dn J2 : ℚ) : ℝ) * (s J2 * s J2) * ((J2.1 + 3 : ℕ) : ℝ) =
        ((L3_up J2 : ℚ) : ℝ) * (s ⟨J2.1 + 2, h2⟩ * s ⟨J2.1 + 2, h2⟩) * ((J2.1 + 1 : ℕ) : ℝ) := by
      rw [hs0_sq, hs2_sq]
      linear_combination ((J2.1 + 1 : ℕ) : ℝ) * ((J2.1 + 3 : ℕ) : ℝ) * hdnR
    have hup_mul : ((L3_up J2 : ℚ) : ℝ) * s ⟨J2.1 + 2, h2⟩ =
        -(2 * Real.sqrt (gammaUpR n J2.1 a.1 * gammaUpR n J2.1 b.1)) *
          ((((J2.1 + 3 : ℕ) : ℝ)) / (((J2.1 + 1 : ℕ) : ℝ))) * s J2 := by
      rw [hrel_dn] at hupR
      have := (div_eq_div_iff hs0_ne hs2_ne).mp hupR
      linarith
    rw [div_eq_div_iff hs2_ne hs0_ne]
    have hcancel : (((L3_dn J2 : ℚ) : ℝ) * s J2) * (s J2 * ((J2.1 + 3 : ℕ) : ℝ)) =
        (-(2 * Real.sqrt (gammaUpR n J2.1 a.1 * gammaUpR n J2.1 b.1)) * s ⟨J2.1 + 2, h2⟩) *
          (s J2 * ((J2.1 + 3 : ℕ) : ℝ)) := by
      calc (((L3_dn J2 : ℚ) : ℝ) * s J2) * (s J2 * ((J2.1 + 3 : ℕ) : ℝ))
          = ((L3_dn J2 : ℚ) : ℝ) * (s J2 * s J2) * ((J2.1 + 3 : ℕ) : ℝ) := by ring
        _ = ((L3_up J2 : ℚ) : ℝ) * (s ⟨J2.1 + 2, h2⟩ * s ⟨J2.1 + 2, h2⟩) * ((J2.1 + 1 : ℕ) : ℝ) := hdn_s
        _ = (((L3_up J2 : ℚ) : ℝ) * s ⟨J2.1 + 2, h2⟩) * s ⟨J2.1 + 2, h2⟩ * ((J2.1 + 1 : ℕ) : ℝ) := by ring
        _ = (-(2 * Real.sqrt (gammaUpR n J2.1 a.1 * gammaUpR n J2.1 b.1)) *
              ((((J2.1 + 3 : ℕ) : ℝ)) / (((J2.1 + 1 : ℕ) : ℝ))) * s J2) *
            s ⟨J2.1 + 2, h2⟩ * ((J2.1 + 1 : ℕ) : ℝ) := by rw [hup_mul]
        _ = (-(2 * Real.sqrt (gammaUpR n J2.1 a.1 * gammaUpR n J2.1 b.1)) * s ⟨J2.1 + 2, h2⟩) *
            (s J2 * ((J2.1 + 3 : ℕ) : ℝ)) := by field_simp [h1ne]
    exact mul_right_cancel₀ (mul_ne_zero hs0_ne h3ne) hcancel
  -- Now expand LHS via `L3Op_E3` and reindex the `+2` and `-2` sums to match RHS!
  unfold scaledE3Op stepL3Rat
  rw [L3Op_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  have hLHS_term : ∀ J2 : Fin (3 * n + 1),
      L3Op n (if IsValidPair3 n J2.1 a.1 ∧ IsValidPair3 n J2.1 b.1 then
        (((v J2 : ℚ) : ℂ) / (s J2 : ℂ)) • E3 n J2.1 a.1 b.1 else 0) -
      ((l.1 * (l.1 + 1) : ℕ) : ℂ) • (if IsValidPair3 n J2.1 a.1 ∧ IsValidPair3 n J2.1 b.1 then
        (((v J2 : ℚ) : ℂ) / (s J2 : ℂ)) • E3 n J2.1 a.1 b.1 else 0) =
      (if IsValidPair3 n J2.1 a.1 ∧ IsValidPair3 n J2.1 b.1 then
        ((((v J2 : ℚ) : ℂ) * (((L3DiagQ n J2.1 a.1 b.1 : ℚ) : ℂ) - ((l.1 * (l.1 + 1) : ℕ) : ℂ))) / (s J2 : ℂ)) •
          E3 n J2.1 a.1 b.1 else 0) +
      (if h2 : J2.1 + 2 < 3 * n + 1 then
        if IsValidPair3 n J2.1 a.1 ∧ IsValidPair3 n J2.1 b.1 ∧
           IsValidPair3 n (J2.1 + 2) a.1 ∧ IsValidPair3 n (J2.1 + 2) b.1 then
          ((((v J2 : ℚ) : ℂ) * ((L3_dn J2 : ℚ) : ℂ)) / (s ⟨J2.1 + 2, h2⟩ : ℂ)) • E3 n (J2.1 + 2) a.1 b.1
        else 0 else 0) +
      (if h0 : 2 ≤ J2.1 then
        if IsValidPair3 n J2.1 a.1 ∧ IsValidPair3 n J2.1 b.1 ∧
           IsValidPair3 n (J2.1 - 2) a.1 ∧ IsValidPair3 n (J2.1 - 2) b.1 then
          ((((v J2 : ℚ) : ℂ) * ((L3_up ⟨J2.1 - 2, by omega⟩ : ℚ) : ℂ)) / (s ⟨J2.1 - 2, by omega⟩ : ℂ)) •
            E3 n (J2.1 - 2) a.1 b.1
        else 0 else 0) := by
    intro J2
    by_cases hv : IsValidPair3 n J2.1 a.1 ∧ IsValidPair3 n J2.1 b.1
    · rw [if_pos hv, if_pos hv, L3Op_smul, L3Op_E3 hv.1 hv.2]
      have hterm1 : (((v J2 : ℚ) : ℂ) / (s J2 : ℂ)) •
          (((((n * (n + 2) : ℕ) : ℂ) / 2) - 2 * gammaDiag n J2.1 a.1 b.1) • E3 n J2.1 a.1 b.1) -
          ((l.1 * (l.1 + 1) : ℕ) : ℂ) • ((((v J2 : ℚ) : ℂ) / (s J2 : ℂ)) • E3 n J2.1 a.1 b.1) =
          ((((v J2 : ℚ) : ℂ) * (((L3DiagQ n J2.1 a.1 b.1 : ℚ) : ℂ) - ((l.1 * (l.1 + 1) : ℕ) : ℂ))) / (s J2 : ℂ)) •
            E3 n J2.1 a.1 b.1 := by
        rw [smul_smul, smul_smul, ← sub_smul, L3DiagQ_cast]
        congr 1; ring
      have hterm2 : (-(((v J2 : ℚ) : ℂ) / (s J2 : ℂ))) •
          (if IsValidPair3 n (J2.1 + 2) a.1 ∧ IsValidPair3 n (J2.1 + 2) b.1 then
            ((2 * Real.sqrt (gammaUpR n J2.1 a.1 * gammaUpR n J2.1 b.1) : ℝ) : ℂ) • E3 n (J2.1 + 2) a.1 b.1
          else 0) =
          if h2 : J2.1 + 2 < 3 * n + 1 then
            if IsValidPair3 n J2.1 a.1 ∧ IsValidPair3 n J2.1 b.1 ∧
               IsValidPair3 n (J2.1 + 2) a.1 ∧ IsValidPair3 n (J2.1 + 2) b.1 then
              ((((v J2 : ℚ) : ℂ) * ((L3_dn J2 : ℚ) : ℂ)) / (s ⟨J2.1 + 2, h2⟩ : ℂ)) • E3 n (J2.1 + 2) a.1 b.1
            else 0 else 0 := by
        by_cases hv2 : IsValidPair3 n (J2.1 + 2) a.1 ∧ IsValidPair3 n (J2.1 + 2) b.1
        · have h2 : J2.1 + 2 < 3 * n + 1 := (validPair3_bounds hv2.1).1
          rw [if_pos hv2, dif_pos h2, if_pos ⟨hv.1, hv.2, hv2.1, hv2.2⟩, smul_smul]
          congr 1
          have hdnC := congrArg (Complex.ofReal) (hL3dn_real J2 h2 hv.1 hv.2 hv2.1 hv2.2)
          simp only [Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_ratCast] at hdnC
          calc -(((v J2 : ℚ) : ℂ) / (s J2 : ℂ)) * ((2 * Real.sqrt (gammaUpR n J2.1 a.1 * gammaUpR n J2.1 b.1) : ℝ) : ℂ)
              = ((v J2 : ℚ) : ℂ) * (-((2 * Real.sqrt (gammaUpR n J2.1 a.1 * gammaUpR n J2.1 b.1) : ℝ) : ℂ) / (s J2 : ℂ)) := by ring
            _ = ((v J2 : ℚ) : ℂ) * (((L3_dn J2 : ℚ) : ℂ) / (s ⟨J2.1 + 2, h2⟩ : ℂ)) := by rw [← hdnC]
            _ = _ := by ring
        · rw [if_neg hv2, smul_zero]
          split_ifs with h2 hall
          · exact (hv2 ⟨hall.2.2.1, hall.2.2.2⟩).elim
          · rfl
          · rfl
      have hterm3 : (-(((v J2 : ℚ) : ℂ) / (s J2 : ℂ))) •
          (if 2 ≤ J2.1 ∧ IsValidPair3 n (J2.1 - 2) a.1 ∧ IsValidPair3 n (J2.1 - 2) b.1 then
            ((2 * Real.sqrt (gammaDnR n (J2.1 - 2) a.1 * gammaDnR n (J2.1 - 2) b.1) : ℝ) : ℂ) • E3 n (J2.1 - 2) a.1 b.1
          else 0) =
          if h0 : 2 ≤ J2.1 then
            if IsValidPair3 n J2.1 a.1 ∧ IsValidPair3 n J2.1 b.1 ∧
               IsValidPair3 n (J2.1 - 2) a.1 ∧ IsValidPair3 n (J2.1 - 2) b.1 then
              ((((v J2 : ℚ) : ℂ) * ((L3_up ⟨J2.1 - 2, by omega⟩ : ℚ) : ℂ)) / (s ⟨J2.1 - 2, by omega⟩ : ℂ)) •
                E3 n (J2.1 - 2) a.1 b.1
            else 0 else 0 := by
        by_cases hv3 : 2 ≤ J2.1 ∧ IsValidPair3 n (J2.1 - 2) a.1 ∧ IsValidPair3 n (J2.1 - 2) b.1
        · rcases hv3 with ⟨h0, ham, hbm⟩
          rw [if_pos ⟨h0, ham, hbm⟩, dif_pos h0, if_pos ⟨hv.1, hv.2, ham, hbm⟩, smul_smul]
          congr 1
          let Jm : Fin (3 * n + 1) := ⟨J2.1 - 2, by omega⟩
          have hJm2 : Jm.1 + 2 < 3 * n + 1 := by dsimp [Jm]; omega
          have hJval : Jm.1 + 2 = J2.1 := by dsimp [Jm]; omega
          have hJeq : (⟨Jm.1 + 2, hJm2⟩ : Fin (3 * n + 1)) = J2 := Fin.ext hJval
          have hupC := congrArg Complex.ofReal
            (hL3up_real Jm hJm2 ham hbm (by rw [hJval]; exact hv.1) (by rw [hJval]; exact hv.2))
          simp only [Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_ratCast, hJeq] at hupC
          calc -(((v J2 : ℚ) : ℂ) / (s J2 : ℂ)) *
                ((2 * Real.sqrt (gammaDnR n (J2.1 - 2) a.1 * gammaDnR n (J2.1 - 2) b.1) : ℝ) : ℂ)
              = ((v J2 : ℚ) : ℂ) * (-((2 * Real.sqrt (gammaDnR n Jm.1 a.1 * gammaDnR n Jm.1 b.1) : ℝ) : ℂ) / (s J2 : ℂ)) := by ring
            _ = ((v J2 : ℚ) : ℂ) * (((L3_up Jm : ℚ) : ℂ) / (s Jm : ℂ)) := by rw [← hupC]
            _ = _ := by ring
        · rw [if_neg hv3, smul_zero]
          split_ifs with h0 hall
          · exact (hv3 ⟨h0, hall.2.2.1, hall.2.2.2⟩).elim
          · rfl
          · rfl
      rw [smul_sub, smul_sub]
      calc (((v J2 : ℚ) : ℂ) / (s J2 : ℂ)) •
              (((((n * (n + 2) : ℕ) : ℂ) / 2) - 2 * gammaDiag n J2.1 a.1 b.1) • E3 n J2.1 a.1 b.1) -
            (((v J2 : ℚ) : ℂ) / (s J2 : ℂ)) •
              (if IsValidPair3 n (J2.1 + 2) a.1 ∧ IsValidPair3 n (J2.1 + 2) b.1 then
                ((2 * Real.sqrt (gammaUpR n J2.1 a.1 * gammaUpR n J2.1 b.1) : ℝ) : ℂ) • E3 n (J2.1 + 2) a.1 b.1 else 0) -
            (((v J2 : ℚ) : ℂ) / (s J2 : ℂ)) •
              (if 2 ≤ J2.1 ∧ IsValidPair3 n (J2.1 - 2) a.1 ∧ IsValidPair3 n (J2.1 - 2) b.1 then
                ((2 * Real.sqrt (gammaDnR n (J2.1 - 2) a.1 * gammaDnR n (J2.1 - 2) b.1) : ℝ) : ℂ) • E3 n (J2.1 - 2) a.1 b.1 else 0) -
            ((l.1 * (l.1 + 1) : ℕ) : ℂ) • ((((v J2 : ℚ) : ℂ) / (s J2 : ℂ)) • E3 n J2.1 a.1 b.1)
          = ((((v J2 : ℚ) : ℂ) / (s J2 : ℂ)) •
              (((((n * (n + 2) : ℕ) : ℂ) / 2) - 2 * gammaDiag n J2.1 a.1 b.1) • E3 n J2.1 a.1 b.1) -
            ((l.1 * (l.1 + 1) : ℕ) : ℂ) • ((((v J2 : ℚ) : ℂ) / (s J2 : ℂ)) • E3 n J2.1 a.1 b.1)) +
            (-(((v J2 : ℚ) : ℂ) / (s J2 : ℂ))) •
              (if IsValidPair3 n (J2.1 + 2) a.1 ∧ IsValidPair3 n (J2.1 + 2) b.1 then
                ((2 * Real.sqrt (gammaUpR n J2.1 a.1 * gammaUpR n J2.1 b.1) : ℝ) : ℂ) • E3 n (J2.1 + 2) a.1 b.1 else 0) +
            (-(((v J2 : ℚ) : ℂ) / (s J2 : ℂ))) •
              (if 2 ≤ J2.1 ∧ IsValidPair3 n (J2.1 - 2) a.1 ∧ IsValidPair3 n (J2.1 - 2) b.1 then
                ((2 * Real.sqrt (gammaDnR n (J2.1 - 2) a.1 * gammaDnR n (J2.1 - 2) b.1) : ℝ) : ℂ) • E3 n (J2.1 - 2) a.1 b.1 else 0) := by
              rw [neg_smul, neg_smul]; abel
        _ = _ := by rw [hterm1, hterm2, hterm3]
    · rw [if_neg hv, if_neg hv, smul_zero, sub_zero]
      have hL0 : L3Op n (0 : Matrix (Idx3 n) (Idx3 n) ℂ) = 0 := by unfold L3Op T3Sand; simp
      rw [hL0, zero_add]
      have h1 : (if h2 : J2.1 + 2 < 3 * n + 1 then
          if IsValidPair3 n J2.1 a.1 ∧ IsValidPair3 n J2.1 b.1 ∧
             IsValidPair3 n (J2.1 + 2) a.1 ∧ IsValidPair3 n (J2.1 + 2) b.1 then
            ((((v J2 : ℚ) : ℂ) * ((L3_dn J2 : ℚ) : ℂ)) / (s ⟨J2.1 + 2, h2⟩ : ℂ)) • E3 n (J2.1 + 2) a.1 b.1
          else 0 else 0) = 0 := by
        split_ifs with h2 hall
        · exact (hv ⟨hall.1, hall.2.1⟩).elim
        · rfl
        · rfl
      have h2' : (if h0 : 2 ≤ J2.1 then
          if IsValidPair3 n J2.1 a.1 ∧ IsValidPair3 n J2.1 b.1 ∧
             IsValidPair3 n (J2.1 - 2) a.1 ∧ IsValidPair3 n (J2.1 - 2) b.1 then
            ((((v J2 : ℚ) : ℂ) * ((L3_up ⟨J2.1 - 2, by omega⟩ : ℚ) : ℂ)) / (s ⟨J2.1 - 2, by omega⟩ : ℂ)) •
              E3 n (J2.1 - 2) a.1 b.1
          else 0 else 0) = 0 := by
        split_ifs with h0 hall
        · exact (hv ⟨hall.1, hall.2.1⟩).elim
        · rfl
        · rfl
      rw [h1, h2', add_zero]
  have hs_cast : ∀ J2 : Fin (3 * n + 1),
      ((s J2 : ℝ) : ℂ) = (((J2.1 + 1 : ℕ) : ℂ)) * ((Real.sqrt ((d J2 a : ℝ) * (d J2 b : ℝ)) : ℝ) : ℂ) := by
    intro J2; dsimp only [s]; push_cast; rfl
  simp_rw [← hs_cast]
  rw [Finset.sum_congr rfl (fun J2 _ => hLHS_term J2), Finset.sum_add_distrib, Finset.sum_add_distrib]
  -- Reindex the `J2 + 2` sum (`J2 ↦ J2' - 2`) and `J2 - 2` sum (`J2 ↦ J2' + 2`)!
  have hshift_up : (∑ J2 : Fin (3 * n + 1),
      if h2 : J2.1 + 2 < 3 * n + 1 then
        if IsValidPair3 n J2.1 a.1 ∧ IsValidPair3 n J2.1 b.1 ∧
           IsValidPair3 n (J2.1 + 2) a.1 ∧ IsValidPair3 n (J2.1 + 2) b.1 then
          ((((v J2 : ℚ) : ℂ) * ((L3_dn J2 : ℚ) : ℂ)) / (s ⟨J2.1 + 2, h2⟩ : ℂ)) • E3 n (J2.1 + 2) a.1 b.1
        else 0 else 0) =
      ∑ J2 : Fin (3 * n + 1),
        if IsValidPair3 n J2.1 a.1 ∧ IsValidPair3 n J2.1 b.1 then
          if h0 : 2 ≤ J2.1 then
            if IsValidPair3 n (J2.1 - 2) a.1 ∧ IsValidPair3 n (J2.1 - 2) b.1 then
              ((((L3_dn ⟨J2.1 - 2, by omega⟩ : ℚ) : ℂ) * ((v ⟨J2.1 - 2, by omega⟩ : ℚ) : ℂ)) / (s J2 : ℂ)) •
                E3 n J2.1 a.1 b.1
            else 0 else 0
        else 0 := by
    have hbij : ∀ (f : Fin (3 * n + 1) → Matrix (Idx3 n) (Idx3 n) ℂ),
        (∑ J2 : Fin (3 * n + 1), if h2 : J2.1 + 2 < 3 * n + 1 then f ⟨J2.1 + 2, h2⟩ else 0) =
        ∑ J2 : Fin (3 * n + 1), if 2 ≤ J2.1 then f J2 else 0 := by
      intro f
      have hL' : (∑ J2 : Fin (3 * n + 1), if h2 : J2.1 + 2 < 3 * n + 1 then f ⟨J2.1 + 2, h2⟩ else 0) =
          ∑ J2 ∈ Finset.univ.filter (fun J2 : Fin (3 * n + 1) => J2.1 + 2 < 3 * n + 1),
            if h2 : J2.1 + 2 < 3 * n + 1 then f ⟨J2.1 + 2, h2⟩ else 0 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun J2 _ => ?_)
        by_cases h2 : J2.1 + 2 < 3 * n + 1 <;> simp [h2]
      rw [hL', ← Finset.sum_filter (p := fun J2 : Fin (3 * n + 1) => 2 ≤ J2.1)]
      refine Finset.sum_bij (fun J2 hJ2 => ⟨J2.1 + 2, (Finset.mem_filter.mp hJ2).2⟩)
        (fun J2 hJ2 => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩)
        (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        (fun y hy => ⟨⟨y.1 - 2, by have := y.2; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have := (Finset.mem_filter.mp hy).2; have := y.2; dsimp only; omega⟩,
          Fin.ext (by have := (Finset.mem_filter.mp hy).2; dsimp only; omega)⟩)
        (fun J2 hJ2 => by rw [dif_pos (Finset.mem_filter.mp hJ2).2])
    let f : Fin (3 * n + 1) → Matrix (Idx3 n) (Idx3 n) ℂ := fun J2 =>
      if h0 : 2 ≤ J2.1 then
        if IsValidPair3 n J2.1 a.1 ∧ IsValidPair3 n J2.1 b.1 ∧
           IsValidPair3 n (J2.1 - 2) a.1 ∧ IsValidPair3 n (J2.1 - 2) b.1 then
          ((((L3_dn ⟨J2.1 - 2, by omega⟩ : ℚ) : ℂ) * ((v ⟨J2.1 - 2, by omega⟩ : ℚ) : ℂ)) / (s J2 : ℂ)) •
            E3 n J2.1 a.1 b.1
        else 0
      else 0
    have hL : (∑ J2 : Fin (3 * n + 1),
        if h2 : J2.1 + 2 < 3 * n + 1 then
          if IsValidPair3 n J2.1 a.1 ∧ IsValidPair3 n J2.1 b.1 ∧
             IsValidPair3 n (J2.1 + 2) a.1 ∧ IsValidPair3 n (J2.1 + 2) b.1 then
            ((((v J2 : ℚ) : ℂ) * ((L3_dn J2 : ℚ) : ℂ)) / (s ⟨J2.1 + 2, h2⟩ : ℂ)) • E3 n (J2.1 + 2) a.1 b.1
          else 0 else 0) =
        ∑ J2 : Fin (3 * n + 1), if h2 : J2.1 + 2 < 3 * n + 1 then f ⟨J2.1 + 2, h2⟩ else 0 := by
      refine Finset.sum_congr rfl (fun J2 _ => ?_)
      by_cases h2 : J2.1 + 2 < 3 * n + 1
      · rw [dif_pos h2, dif_pos h2]; dsimp only [f]
        rw [dif_pos (by omega : 2 ≤ J2.1 + 2)]
        have heqJ : (⟨J2.1 + 2 - 2, by have := J2.2; omega⟩ : Fin (3 * n + 1)) = J2 :=
          Fin.ext (by dsimp only; omega)
        simp only [Nat.add_sub_cancel, heqJ, mul_comm ((L3_dn J2 : ℚ) : ℂ)]
        by_cases hcond : IsValidPair3 n J2.1 a.1 ∧ IsValidPair3 n J2.1 b.1 ∧
            IsValidPair3 n (J2.1 + 2) a.1 ∧ IsValidPair3 n (J2.1 + 2) b.1
        · rw [if_pos hcond, if_pos ⟨hcond.2.2.1, hcond.2.2.2, hcond.1, hcond.2.1⟩]
        · rw [if_neg hcond, if_neg (fun hc => hcond ⟨hc.2.2.1, hc.2.2.2, hc.1, hc.2.1⟩)]
      · rw [dif_neg h2, dif_neg h2]
    rw [hL, hbij f]
    refine Finset.sum_congr rfl (fun J2 _ => ?_)
    dsimp only [f]
    by_cases hv : IsValidPair3 n J2.1 a.1 ∧ IsValidPair3 n J2.1 b.1
    · rw [if_pos hv]
      by_cases h0 : 2 ≤ J2.1
      · rw [if_pos h0, dif_pos h0, dif_pos h0]
        by_cases hvm : IsValidPair3 n (J2.1 - 2) a.1 ∧ IsValidPair3 n (J2.1 - 2) b.1
        · rw [if_pos ⟨hv.1, hv.2, hvm.1, hvm.2⟩, if_pos hvm]
        · rw [if_neg (fun hc => hvm ⟨hc.2.2.1, hc.2.2.2⟩), if_neg hvm]
      · rw [if_neg h0, dif_neg h0]
    · rw [if_neg hv]
      by_cases h0 : 2 ≤ J2.1
      · rw [if_pos h0, dif_pos h0, if_neg (fun hc => hv ⟨hc.1, hc.2.1⟩)]
      · rw [if_neg h0]
  have hshift_dn : (∑ J2 : Fin (3 * n + 1),
      if h0 : 2 ≤ J2.1 then
        if IsValidPair3 n J2.1 a.1 ∧ IsValidPair3 n J2.1 b.1 ∧
           IsValidPair3 n (J2.1 - 2) a.1 ∧ IsValidPair3 n (J2.1 - 2) b.1 then
          ((((v J2 : ℚ) : ℂ) * ((L3_up ⟨J2.1 - 2, by omega⟩ : ℚ) : ℂ)) / (s ⟨J2.1 - 2, by omega⟩ : ℂ)) •
            E3 n (J2.1 - 2) a.1 b.1
        else 0 else 0) =
      ∑ J2 : Fin (3 * n + 1),
        if IsValidPair3 n J2.1 a.1 ∧ IsValidPair3 n J2.1 b.1 then
          if h2 : J2.1 + 2 < 3 * n + 1 then
            if IsValidPair3 n (J2.1 + 2) a.1 ∧ IsValidPair3 n (J2.1 + 2) b.1 then
              ((((L3_up J2 : ℚ) : ℂ) * ((v ⟨J2.1 + 2, h2⟩ : ℚ) : ℂ)) / (s J2 : ℂ)) •
                E3 n J2.1 a.1 b.1
            else 0 else 0
        else 0 := by
    have hbij : ∀ (f : Fin (3 * n + 1) → Matrix (Idx3 n) (Idx3 n) ℂ),
        (∑ J2 : Fin (3 * n + 1), if h0 : 2 ≤ J2.1 then f ⟨J2.1 - 2, by omega⟩ else 0) =
        ∑ J2 : Fin (3 * n + 1), if J2.1 + 2 < 3 * n + 1 then f J2 else 0 := by
      intro f
      have hL' : (∑ J2 : Fin (3 * n + 1), if h0 : 2 ≤ J2.1 then f ⟨J2.1 - 2, by omega⟩ else 0) =
          ∑ J2 ∈ Finset.univ.filter (fun J2 : Fin (3 * n + 1) => 2 ≤ J2.1),
            if h0 : 2 ≤ J2.1 then f ⟨J2.1 - 2, by omega⟩ else 0 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun J2 _ => ?_)
        by_cases h0 : 2 ≤ J2.1 <;> simp [h0]
      rw [hL', ← Finset.sum_filter (p := fun J2 : Fin (3 * n + 1) => J2.1 + 2 < 3 * n + 1)]
      refine Finset.sum_bij (fun J2 hJ2 => ⟨J2.1 - 2, by have := J2.2; omega⟩)
        (fun J2 hJ2 => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have := (Finset.mem_filter.mp hJ2).2; have := J2.2; dsimp only; omega⟩)
        (fun a ha b hb h => Fin.ext (by
          have ha' := (Finset.mem_filter.mp ha).2
          have hb' := (Finset.mem_filter.mp hb).2
          have := congrArg Fin.val h; dsimp at this; omega))
        (fun y hy => ⟨⟨y.1 + 2, (Finset.mem_filter.mp hy).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
          Fin.ext (by dsimp only; omega)⟩)
        (fun J2 hJ2 => by rw [dif_pos (Finset.mem_filter.mp hJ2).2])
    let f : Fin (3 * n + 1) → Matrix (Idx3 n) (Idx3 n) ℂ := fun J2 =>
      if h2 : J2.1 + 2 < 3 * n + 1 then
        if IsValidPair3 n J2.1 a.1 ∧ IsValidPair3 n J2.1 b.1 ∧
           IsValidPair3 n (J2.1 + 2) a.1 ∧ IsValidPair3 n (J2.1 + 2) b.1 then
          ((((L3_up J2 : ℚ) : ℂ) * ((v ⟨J2.1 + 2, h2⟩ : ℚ) : ℂ)) / (s J2 : ℂ)) •
            E3 n J2.1 a.1 b.1
        else 0
      else 0
    have hL : (∑ J2 : Fin (3 * n + 1),
        if h0 : 2 ≤ J2.1 then
          if IsValidPair3 n J2.1 a.1 ∧ IsValidPair3 n J2.1 b.1 ∧
             IsValidPair3 n (J2.1 - 2) a.1 ∧ IsValidPair3 n (J2.1 - 2) b.1 then
            ((((v J2 : ℚ) : ℂ) * ((L3_up ⟨J2.1 - 2, by omega⟩ : ℚ) : ℂ)) / (s ⟨J2.1 - 2, by omega⟩ : ℂ)) •
              E3 n (J2.1 - 2) a.1 b.1
          else 0 else 0) =
        ∑ J2 : Fin (3 * n + 1), if h0 : 2 ≤ J2.1 then f ⟨J2.1 - 2, by omega⟩ else 0 := by
      refine Finset.sum_congr rfl (fun J2 _ => ?_)
      by_cases h0 : 2 ≤ J2.1
      · rw [dif_pos h0, dif_pos h0]; dsimp only [f]
        have h2 : J2.1 - 2 + 2 < 3 * n + 1 := by have := J2.2; omega
        rw [dif_pos h2]
        have heqJ : (⟨J2.1 - 2 + 2, h2⟩ : Fin (3 * n + 1)) = J2 := Fin.ext (by dsimp only; omega)
        have hsub : J2.1 - 2 + 2 = J2.1 := by omega
        simp only [heqJ, hsub, mul_comm ((L3_up ⟨J2.1 - 2, by omega⟩ : ℚ) : ℂ)]
        by_cases hcond : IsValidPair3 n J2.1 a.1 ∧ IsValidPair3 n J2.1 b.1 ∧
            IsValidPair3 n (J2.1 - 2) a.1 ∧ IsValidPair3 n (J2.1 - 2) b.1
        · rw [if_pos hcond, if_pos ⟨hcond.2.2.1, hcond.2.2.2, hcond.1, hcond.2.1⟩]
        · rw [if_neg hcond, if_neg (fun hc => hcond ⟨hc.2.2.1, hc.2.2.2, hc.1, hc.2.1⟩)]
      · rw [dif_neg h0, dif_neg h0]
    rw [hL, hbij f]
    refine Finset.sum_congr rfl (fun J2 _ => ?_)
    dsimp only [f]
    by_cases hv : IsValidPair3 n J2.1 a.1 ∧ IsValidPair3 n J2.1 b.1
    · rw [if_pos hv]
      by_cases h2 : J2.1 + 2 < 3 * n + 1
      · rw [if_pos h2, dif_pos h2, dif_pos h2]
        by_cases hv2 : IsValidPair3 n (J2.1 + 2) a.1 ∧ IsValidPair3 n (J2.1 + 2) b.1
        · rw [if_pos ⟨hv.1, hv.2, hv2.1, hv2.2⟩, if_pos hv2]
        · rw [if_neg (fun hc => hv2 ⟨hc.2.2.1, hc.2.2.2⟩), if_neg hv2]
      · rw [if_neg h2, dif_neg h2]
    · rw [if_neg hv]
      by_cases h2 : J2.1 + 2 < 3 * n + 1
      · rw [if_pos h2, dif_pos h2, if_neg (fun hc => hv ⟨hc.1, hc.2.1⟩)]
      · rw [if_neg h2]
  rw [hshift_up, hshift_dn, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun J2 _ => ?_)
  by_cases hv : IsValidPair3 n J2.1 a.1 ∧ IsValidPair3 n J2.1 b.1
  · rw [if_pos hv, if_pos hv, if_pos hv, if_pos hv, if_pos hv]
    -- Match the three summands cleanly!
    have h1 : (if h2 : J2.1 + 2 < 3 * n + 1 then
        if IsValidPair3 n (J2.1 + 2) a.1 ∧ IsValidPair3 n (J2.1 + 2) b.1 then
          ((((L3_up J2 : ℚ) : ℂ) * ((v ⟨J2.1 + 2, h2⟩ : ℚ) : ℂ)) / (s J2 : ℂ)) • E3 n J2.1 a.1 b.1
        else 0 else 0) =
        ((((if h2 : J2.1 + 2 < 3 * n + 1 then
          if IsValidPair3 n (J2.1 + 2) a.1 ∧ IsValidPair3 n (J2.1 + 2) b.1 then
            L3_up J2 * v ⟨J2.1 + 2, h2⟩ else 0 else 0 : ℚ) : ℂ)) / (s J2 : ℂ)) • E3 n J2.1 a.1 b.1 := by
      split_ifs <;> simp
    have h2' : (if h0 : 2 ≤ J2.1 then
        if IsValidPair3 n (J2.1 - 2) a.1 ∧ IsValidPair3 n (J2.1 - 2) b.1 then
          ((((L3_dn ⟨J2.1 - 2, by omega⟩ : ℚ) : ℂ) * ((v ⟨J2.1 - 2, by omega⟩ : ℚ) : ℂ)) / (s J2 : ℂ)) •
            E3 n J2.1 a.1 b.1
        else 0 else 0) =
        ((((if h0 : 2 ≤ J2.1 then
          if IsValidPair3 n (J2.1 - 2) a.1 ∧ IsValidPair3 n (J2.1 - 2) b.1 then
            L3_dn ⟨J2.1 - 2, by omega⟩ * v ⟨J2.1 - 2, by omega⟩ else 0 else 0 : ℚ) : ℂ)) / (s J2 : ℂ)) •
          E3 n J2.1 a.1 b.1 := by
      split_ifs <;> simp
    rw [h1, h2', ← add_smul, ← add_smul]
    congr 1; push_cast; ring
  · rw [if_neg hv, if_neg hv, if_neg hv, if_neg hv, add_zero, add_zero]

/-- **Multi-step Polynomial Bridge (`L3Op_poly_eval_scaledE3Op`)**:
Applying `L3Op_poly_eval ls` to `scaledE3Op n d a b v` equals
`scaledE3Op n d a b (polyL3Rat n a.1 b.1 L3_up L3_dn ls v)`! -/
theorem L3Op_poly_eval_scaledE3Op {n : ℕ} (d : Fin (3 * n + 1) → Fin (n + 1) → ℚ)
    (hd_pos : ∀ J2 c, IsValidPair3 n J2.1 c.1 → 0 < d J2 c)
    (a b : Fin (n + 1)) (L3_up L3_dn : Fin (3 * n + 1) → ℚ)
    (hUp : ∀ (J2 : Fin (3 * n + 1)) (h2 : J2.1 + 2 < 3 * n + 1),
      IsValidPair3 n J2.1 a.1 → IsValidPair3 n J2.1 b.1 →
      IsValidPair3 n (J2.1 + 2) a.1 → IsValidPair3 n (J2.1 + 2) b.1 →
      L3_up J2 < 0 ∧
      L3_up J2 * L3_up J2 * (d ⟨J2.1 + 2, h2⟩ a * d ⟨J2.1 + 2, h2⟩ b) =
        4 * gammaUpQ n J2.1 a.1 * gammaUpQ n J2.1 b.1 * (d J2 a * d J2 b))
    (hDn : ∀ (J2 : Fin (3 * n + 1)) (h2 : J2.1 + 2 < 3 * n + 1),
      IsValidPair3 n J2.1 a.1 → IsValidPair3 n J2.1 b.1 →
      IsValidPair3 n (J2.1 + 2) a.1 → IsValidPair3 n (J2.1 + 2) b.1 →
      L3_dn J2 * (((J2.1 + 1 : ℕ) : ℚ) * d J2 a * d J2 b) =
        L3_up J2 * (((J2.1 + 3 : ℕ) : ℚ) * d ⟨J2.1 + 2, h2⟩ a * d ⟨J2.1 + 2, h2⟩ b))
    (ls : List (Fin (n + 1))) (v : Fin (3 * n + 1) → ℚ) :
    L3Op_poly_eval ls (scaledE3Op n d a b v) =
    scaledE3Op n d a b (polyL3Rat n a.1 b.1 L3_up L3_dn ls v) := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    simp only [L3Op_poly_eval, polyL3Rat, List.foldr_cons] at ih ⊢
    rw [ih]
    exact L3Op_scaledE3Op_step d hd_pos a b L3_up L3_dn hUp hDn l _

end PIQEC.Lower.ThreeCopy
