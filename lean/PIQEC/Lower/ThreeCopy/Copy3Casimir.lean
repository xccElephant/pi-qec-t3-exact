import PIQEC.Lower.ThreeCopy.TensorId
import PIQEC.Lower.ThreeCopy.MatrixUnits

/-!
# Copy-3 Adjoint Casimir `L3Op`, Partial Time Reversal `Θ3`, and Eq. (13)

Proves:
1. Entrywise lifting of `TensorId.lean` (`timeRev_eq_of_adjCasimir_eig`, `kl_of_adjCasimir_eig`)
   to the 3-copy space `Idx3 n`:
   - `partialTimeRev3_eq_of_L3Op_eig`: `L3Op n Ω = l(l+1) • Ω → partialTimeRev3 n Ω = (-1)^l • Ω`.
   - `eq13_of_L3Op_eig`: `L3Op n Ω = l(l+1) • Ω ∧ l ≤ 2*t → Tr(P^{⊗ 3} (Ω SWAP₂₃ - (1/2) Ω)) = 0`.
2. Exact tridiagonal action of `L3Op n` on the `S₂₃²`-aligned matrix units `E3 n J2 a b`:
   - Selection rule `|J2' - J2| > 2 → 0` and exact diagonal `gammaDiag n J2 a b` from
     `su2_two_vector_double_comm_{x,y,z}`.
   - Exact `a = b` off-diagonals `gammaUpR` and `gammaDnR` from the `2 × 2` linear system.
   - Exact `b = a + 1` off-diagonal from `sum_sandwich_casimir_add` (`Theorem A3`) downward induction.
   - Exact general `(a, b)` off-diagonal `√(gammaUpR a * gammaUpR b)` via highest-weight telescoping.
-/

namespace PIQEC.Lower.ThreeCopy

open Matrix PIQEC.Lower

/-! ### Part 1: Copy-3 Adjoint Casimir `L3Op`, Partial Time Reversal `partialTimeRev3`, and Eq. (13) -/

/-- Extract the `(u1, u2)` copy-3 block `Fin (n+1) × Fin (n+1)` of a 3-copy matrix `X`. -/
def block3 {n : ℕ} (X : Matrix (Idx3 n) (Idx3 n) ℂ) (u1 u2 : TwoCopyIdx n) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun w1 w2 => X (u1, w1) (u2, w2)

/-- Copy-3 sandwich `∑_α T3_α X T3_α`. -/
noncomputable def T3Sand (n : ℕ) (X : Matrix (Idx3 n) (Idx3 n) ℂ) : Matrix (Idx3 n) (Idx3 n) ℂ :=
  (T3 n).x * X * (T3 n).x + (T3 n).y * X * (T3 n).y + (T3 n).z * X * (T3 n).z

/-- Copy-3 adjoint Casimir `L3Op n X = (n(n+2)/2) X - 2 ∑_α T3_α X T3_α = (id₁₂ ⊗ adjCasimir n) X`. -/
noncomputable def L3Op (n : ℕ) (X : Matrix (Idx3 n) (Idx3 n) ℂ) : Matrix (Idx3 n) (Idx3 n) ℂ :=
  (((n * (n + 2) : ℕ) : ℂ) / 2) • X - (2 : ℂ) • T3Sand n X

/-- Partial time reversal on copy 3: `Θ₃(X) = (id₁₂ ⊗ timeRevOp n)(X)`. -/
def partialTimeRev3 (n : ℕ) (X : Matrix (Idx3 n) (Idx3 n) ℂ) : Matrix (Idx3 n) (Idx3 n) ℂ :=
  Matrix.of fun p q =>
    timeRevOp n (block3 X p.1 q.1) p.2 q.2

lemma block3_kron2_mul {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (X : Matrix (Idx3 n) (Idx3 n) ℂ) (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (u1 u2 : TwoCopyIdx n) :
    block3 (kron2 1 A * X * kron2 1 B) u1 u2 = A * block3 X u1 u2 * B := by
  ext w1 w2
  simp only [block3, Matrix.of_apply, Matrix.mul_apply, kron2, Matrix.one_apply]
  rw [Fintype.sum_prod_type]
  have hL : ∀ x : TwoCopyIdx n, ∀ y : Fin (n + 1),
      (∑ k : Idx3 n, (if u1 = k.1 then 1 else 0) * A w1 k.2 * X k (x, y)) =
      ∑ w : Fin (n + 1), A w1 w * X (u1, w) (x, y) := by
    intro x y
    rw [Fintype.sum_prod_type, Finset.sum_eq_single u1]
    · simp
    · intro u _ hne; refine Finset.sum_eq_zero (fun w _ => by simp [Ne.symm hne])
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  simp_rw [hL]
  rw [Finset.sum_eq_single u2]
  · simp [Finset.sum_mul]
  · intro x _ hne; refine Finset.sum_eq_zero (fun y _ => by simp [hne])
  · intro hm; exact (hm (Finset.mem_univ _)).elim

lemma block3_L3Op (n : ℕ) (X : Matrix (Idx3 n) (Idx3 n) ℂ) (u1 u2 : TwoCopyIdx n) :
    block3 (L3Op n X) u1 u2 = adjCasimir n (block3 X u1 u2) := by
  unfold L3Op T3Sand adjCasimir T3
  ext w1 w2
  have hx := congrFun (congrFun (block3_kron2_mul (dickeJx n) X (dickeJx n) u1 u2) w1) w2
  have hy := congrFun (congrFun (block3_kron2_mul (dickeJy n) X (dickeJy n) u1 u2) w1) w2
  have hz := congrFun (congrFun (block3_kron2_mul (dickeJz n) X (dickeJz n) u1 u2) w1) w2
  simp only [block3, Matrix.of_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul] at hx hy hz ⊢
  rw [hx, hy, hz]

lemma block3_partialTimeRev3 (n : ℕ) (X : Matrix (Idx3 n) (Idx3 n) ℂ) (u1 u2 : TwoCopyIdx n) :
    block3 (partialTimeRev3 n X) u1 u2 = timeRevOp n (block3 X u1 u2) := by
  ext w1 w2; rfl

lemma L3Op_add (n : ℕ) (X Y : Matrix (Idx3 n) (Idx3 n) ℂ) :
    L3Op n (X + Y) = L3Op n X + L3Op n Y := by
  unfold L3Op T3Sand
  simp only [Matrix.mul_add, Matrix.add_mul, smul_add]
  abel

lemma L3Op_smul (n : ℕ) (c : ℂ) (X : Matrix (Idx3 n) (Idx3 n) ℂ) :
    L3Op n (c • X) = c • L3Op n X := by
  unfold L3Op T3Sand
  simp only [mul_smul_comm, smul_mul_assoc, ← smul_add, smul_sub, smul_comm c]

lemma L3Op_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Matrix (Idx3 n) (Idx3 n) ℂ) :
    L3Op n (∑ i ∈ s, f i) = ∑ i ∈ s, L3Op n (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => unfold L3Op T3Sand; simp
  | insert a s ha ih => rw [Finset.sum_insert ha, L3Op_add, ih, Finset.sum_insert ha]

lemma partialTimeRev3_add (n : ℕ) (X Y : Matrix (Idx3 n) (Idx3 n) ℂ) :
    partialTimeRev3 n (X + Y) = partialTimeRev3 n X + partialTimeRev3 n Y := by
  ext ⟨u1, w1⟩ ⟨u2, w2⟩
  have hb : block3 (X + Y) u1 u2 = block3 X u1 u2 + block3 Y u1 u2 := by ext a b; rfl
  simp only [partialTimeRev3, Matrix.of_apply, Matrix.add_apply, hb, timeRevOp_add]

lemma partialTimeRev3_smul (n : ℕ) (c : ℂ) (X : Matrix (Idx3 n) (Idx3 n) ℂ) :
    partialTimeRev3 n (c • X) = c • partialTimeRev3 n X := by
  ext ⟨u1, w1⟩ ⟨u2, w2⟩
  have hb : block3 (c • X) u1 u2 = c • block3 X u1 u2 := by ext a b; rfl
  simp only [partialTimeRev3, Matrix.of_apply, Matrix.smul_apply, hb, timeRevOp_smul]

lemma partialTimeRev3_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Matrix (Idx3 n) (Idx3 n) ℂ) :
    partialTimeRev3 n (∑ i ∈ s, f i) = ∑ i ∈ s, partialTimeRev3 n (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext ⟨u1, w1⟩ ⟨u2, w2⟩
    have hb : block3 (0 : Matrix (Idx3 n) (Idx3 n) ℂ) u1 u2 = 0 := by ext a b; rfl
    simp [partialTimeRev3, hb, timeRevOp]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, partialTimeRev3_add, ih, Finset.sum_insert ha]

lemma partialTimeRev3_kron2 (n : ℕ) (A : Matrix (TwoCopyIdx n) (TwoCopyIdx n) ℂ)
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    partialTimeRev3 n (kron2 A B) = kron2 A (timeRevOp n B) := by
  ext ⟨u1, w1⟩ ⟨u2, w2⟩
  have hb : block3 (kron2 A B) u1 u2 = (A u1 u2) • B := by
    ext a b; simp [block3, kron2]
  simp only [partialTimeRev3, Matrix.of_apply]
  rw [hb, timeRevOp_smul]
  simp [kron2]

private lemma trace_timeRevOp_symm_aux {n : ℕ} (Y A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (s : ℂ) (hs2 : s * s = 1) (hYH : Yᴴ = s • Y) (hYT : Yᵀ = s • Y) :
    (Y * Aᵀ * Yᴴ * B).trace = (A * (Y * Bᵀ * Yᴴ)).trace := by
  have htr_T : ∀ M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ, Mᵀ.trace = M.trace := fun M => by
    simp [Matrix.trace, Matrix.diag]
  rw [hYH]
  calc (Y * Aᵀ * (s • Y) * B).trace
      = (Aᵀ * ((s • Y) * B * Y)).trace := by
          rw [Matrix.mul_assoc Y, Matrix.mul_assoc Y, Matrix.trace_mul_comm Y]
          simp only [Matrix.mul_assoc]
    _ = ((Aᵀ * ((s • Y) * B * Y))ᵀ).trace := (htr_T _).symm
    _ = (((s • Y) * B * Y)ᵀ * A).trace := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    _ = (Yᵀ * Bᵀ * (s • Yᵀ) * A).trace := by
          rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_smul]
          simp only [Matrix.mul_assoc]
    _ = ((s • Y) * Bᵀ * (s • (s • Y)) * A).trace := by rw [hYT]
    _ = (Y * Bᵀ * (s • Y) * A).trace := by
          simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
          congr 1; congr 1
          rw [hs2, one_mul]
    _ = (A * (Y * Bᵀ * (s • Y))).trace := Matrix.trace_mul_comm _ _

private lemma trace_mul_blocks {n : ℕ} (U V : Matrix (Idx3 n) (Idx3 n) ℂ) :
    (U * V).trace = ∑ u1 : TwoCopyIdx n, ∑ u2 : TwoCopyIdx n, (block3 U u1 u2 * block3 V u2 u1).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, block3, Matrix.of_apply]
  have h1 : (∑ p : TwoCopyIdx n × Fin (n + 1), ∑ q : TwoCopyIdx n × Fin (n + 1), U p q * V q p) =
      ∑ u1 : TwoCopyIdx n, ∑ w1 : Fin (n + 1), ∑ q : TwoCopyIdx n × Fin (n + 1),
        U (u1, w1) q * V q (u1, w1) :=
    Fintype.sum_prod_type (fun p : TwoCopyIdx n × Fin (n + 1) =>
      ∑ q : TwoCopyIdx n × Fin (n + 1), U p q * V q p)
  rw [h1]
  refine Finset.sum_congr rfl (fun u1 _ => ?_)
  have hq : ∀ w1 : Fin (n + 1),
      (∑ q : TwoCopyIdx n × Fin (n + 1), U (u1, w1) q * V q (u1, w1)) =
      ∑ u2 : TwoCopyIdx n, ∑ w2 : Fin (n + 1), U (u1, w1) (u2, w2) * V (u2, w2) (u1, w1) :=
    fun w1 => Fintype.sum_prod_type (fun q : TwoCopyIdx n × Fin (n + 1) => U (u1, w1) q * V q (u1, w1))
  simp_rw [hq]
  exact Finset.sum_comm

private lemma trace_timeRevOp_symm (n : ℕ) (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    (timeRevOp n A * B).trace = (A * timeRevOp n B).trace := by
  unfold timeRevOp
  have hYT : (timeRevMat n)ᵀ = ((-1 : ℂ) ^ n) • timeRevMat n := by
    ext u v
    simp only [Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, timeRevMat, Matrix.of_apply]
    by_cases h : v.1 + u.1 = n
    · have h' : u.1 + v.1 = n := by omega
      rw [if_pos h, if_pos h', ← pow_add]
      have : n + u.1 = v.1 + 2 * u.1 := by omega
      rw [this, pow_add, pow_mul]; norm_num
    · have h' : ¬ u.1 + v.1 = n := by omega
      rw [if_neg h, if_neg h', mul_zero]
  have hYH : (timeRevMat n)ᴴ = ((-1 : ℂ) ^ n) • timeRevMat n := by
    have hreal : (timeRevMat n)ᴴ = (timeRevMat n)ᵀ := by
      ext u v; simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply, timeRevMat, Matrix.of_apply]
      split_ifs <;> simp
    rw [hreal, hYT]
  have hs2 : ((-1 : ℂ) ^ n) * ((-1 : ℂ) ^ n) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  exact trace_timeRevOp_symm_aux (timeRevMat n) A B ((-1 : ℂ) ^ n) hs2 hYH hYT

lemma trace_partialTimeRev3_symm (n : ℕ) (X Y : Matrix (Idx3 n) (Idx3 n) ℂ) :
    (partialTimeRev3 n X * Y).trace = (X * partialTimeRev3 n Y).trace := by
  calc (partialTimeRev3 n X * Y).trace
      = ∑ u1 : TwoCopyIdx n, ∑ u2 : TwoCopyIdx n,
          (block3 (partialTimeRev3 n X) u1 u2 * block3 Y u2 u1).trace := trace_mul_blocks _ _
    _ = ∑ u1 : TwoCopyIdx n, ∑ u2 : TwoCopyIdx n,
          (block3 X u1 u2 * block3 (partialTimeRev3 n Y) u2 u1).trace := by
          refine Finset.sum_congr rfl (fun u1 _ => Finset.sum_congr rfl (fun u2 _ => ?_))
          rw [block3_partialTimeRev3, block3_partialTimeRev3]
          exact trace_timeRevOp_symm n (block3 X u1 u2) (block3 Y u2 u1)
    _ = (X * partialTimeRev3 n Y).trace := (trace_mul_blocks _ _).symm

/-- **Theorem C1 (`partialTimeRev3_eq_of_L3Op_eig`)**: Every 3-copy matrix `Ω` in the `l(l+1)`-eigenspace
of `L3Op n` has exact copy-3 time-reversal parity `(-1)^l`. -/
theorem partialTimeRev3_eq_of_L3Op_eig {n : ℕ} {l : Fin (n + 1)}
    {Ω : Matrix (Idx3 n) (Idx3 n) ℂ}
    (heig : L3Op n Ω = ((l.1 * (l.1 + 1) : ℕ) : ℂ) • Ω) :
    partialTimeRev3 n Ω = ((-1 : ℂ) ^ l.1) • Ω := by
  ext ⟨u1, w1⟩ ⟨u2, w2⟩
  have hblk : adjCasimir n (block3 Ω u1 u2) = ((l.1 * (l.1 + 1) : ℕ) : ℂ) • block3 Ω u1 u2 := by
    rw [← block3_L3Op, heig]; ext a b; rfl
  have ht := congrFun (congrFun (timeRev_eq_of_adjCasimir_eig hblk) w1) w2
  simpa [partialTimeRev3, block3] using ht

/-- **Theorem C2 (`eq13_of_L3Op_eig`)**: For any admissible PI code `code : IsAdmissiblePICode n t`
with code projector `P = |v₀⟩⟨v₀| + |v₁⟩⟨v₁|`, and ANY 3-copy operator `Ω` in the `l(l+1)`-eigenspace
of `L3Op n` with `l ≤ 2 * t`, the lifted detection identity Eq. (13) holds:
`Tr((P ⊗ P ⊗ P) (Ω * SWAP₂₃ - (1/2) Ω)) = 0`. -/
theorem eq13_of_L3Op_eig {n t : ℕ} (code : IsAdmissiblePICode n t)
    (v : Fin 2 → Fin (n + 1) → ℂ) (hv : ∀ a : Fin 2, dickeEmbed (v a) = code.c a)
    {l : Fin (n + 1)} (hl : l.1 ≤ 2 * t)
    {Ω : Matrix (Idx3 n) (Idx3 n) ℂ}
    (heig : L3Op n Ω = ((l.1 * (l.1 + 1) : ℕ) : ℂ) • Ω) :
    let P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
      Matrix.of fun i j => v 0 i * star (v 0 j) + v 1 i * star (v 1 j)
    (kron2 (kron P P) P * (Ω * swap23 n - ((1 : ℂ) / 2) • Ω)).trace = 0 := by
  intro P
  -- By `kl_of_adjCasimir_eig`, every copy-3 block `block3 Ω u1 u2` satisfies KL on `{v 0, v 1}`:
  have hkl : ∀ u1 u2 : TwoCopyIdx n, ∃ lam : ℂ, ∀ a b : Fin 2,
      vecInner (v a) ((block3 Ω u1 u2).mulVec (v b)) = if a = b then lam else 0 := by
    intro u1 u2
    have hblk : adjCasimir n (block3 Ω u1 u2) = ((l.1 * (l.1 + 1) : ℕ) : ℂ) • block3 Ω u1 u2 := by
      rw [← block3_L3Op, heig]; ext a b; rfl
    exact kl_of_adjCasimir_eig code v hv hl hblk
  choose lam hlam using hkl
  -- Express `P` as `∑ a : Fin 2, |v a⟩⟨v a|`:
  have hP_entry : ∀ i j : Fin (n + 1), P i j = ∑ a : Fin 2, v a i * star (v a j) := by
    intro i j; simp [P, Fin.sum_univ_two]
  -- Compute `Tr((P ⊗ P ⊗ P) * Ω)` directly in terms of `lam`:
  let S : ℂ := ∑ a : Fin 2, ∑ b : Fin 2, ∑ u1 : TwoCopyIdx n, ∑ u2 : TwoCopyIdx n,
    (v a u2.1 * star (v a u1.1)) * (v b u2.2 * star (v b u1.2)) * lam u1 u2
  have hTr1 : (kron2 (kron P P) P * Ω).trace = (2 : ℂ) * S := by
    have hstep : (kron2 (kron P P) P * Ω).trace =
        ∑ u2 : TwoCopyIdx n, ∑ w2 : Fin (n + 1), ∑ u1 : TwoCopyIdx n, ∑ w1 : Fin (n + 1),
          (∑ a : Fin 2, v a u2.1 * star (v a u1.1)) *
          (∑ b : Fin 2, v b u2.2 * star (v b u1.2)) *
          (∑ c : Fin 2, v c w2 * star (v c w1)) * Ω (u1, w1) (u2, w2) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, kron2, kron, Matrix.of_apply]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun u2 _ => Finset.sum_congr rfl (fun w2 _ => ?_))
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun u1 _ => Finset.sum_congr rfl (fun w1 _ => ?_))
      rw [hP_entry u2.1 u1.1, hP_entry u2.2 u1.2, hP_entry w2 w1]
    have hinner : ∀ u1 u2 : TwoCopyIdx n,
        (∑ w2 : Fin (n + 1), ∑ w1 : Fin (n + 1),
          (∑ c : Fin 2, v c w2 * star (v c w1)) * Ω (u1, w1) (u2, w2)) = (2 : ℂ) * lam u1 u2 := by
      intro u1 u2
      calc ∑ w2 : Fin (n + 1), ∑ w1 : Fin (n + 1),
              (∑ c : Fin 2, v c w2 * star (v c w1)) * Ω (u1, w1) (u2, w2)
          = ∑ c : Fin 2, ∑ w1 : Fin (n + 1), ∑ w2 : Fin (n + 1),
              star (v c w1) * (block3 Ω u1 u2 w1 w2 * v c w2) := by
              simp_rw [Finset.sum_mul]
              rw [Finset.sum_comm]
              trans (∑ w1 : Fin (n + 1), ∑ c : Fin 2, ∑ w2 : Fin (n + 1),
                  v c w2 * star (v c w1) * Ω (u1, w1) (u2, w2))
              · refine Finset.sum_congr rfl (fun w1 _ => Finset.sum_comm)
              · rw [Finset.sum_comm]
                refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun w1 _ =>
                  Finset.sum_congr rfl (fun w2 _ => by simp only [block3, Matrix.of_apply]; ring)))
        _ = ∑ c : Fin 2, vecInner (v c) ((block3 Ω u1 u2).mulVec (v c)) := by
              refine Finset.sum_congr rfl (fun c _ => ?_)
              unfold vecInner Matrix.mulVec dotProduct
              refine Finset.sum_congr rfl (fun w1 _ => ?_)
              rw [Finset.mul_sum]
        _ = (2 : ℂ) * lam u1 u2 := by
              simp only [hlam u1 u2, ↓reduceIte]; rw [Fin.sum_univ_two]; ring
    rw [hstep]
    calc ∑ u2 : TwoCopyIdx n, ∑ w2 : Fin (n + 1), ∑ u1 : TwoCopyIdx n, ∑ w1 : Fin (n + 1),
            (∑ a : Fin 2, v a u2.1 * star (v a u1.1)) *
            (∑ b : Fin 2, v b u2.2 * star (v b u1.2)) *
            (∑ c : Fin 2, v c w2 * star (v c w1)) * Ω (u1, w1) (u2, w2)
        = ∑ u2 : TwoCopyIdx n, ∑ u1 : TwoCopyIdx n,
            (∑ a : Fin 2, v a u2.1 * star (v a u1.1)) *
            (∑ b : Fin 2, v b u2.2 * star (v b u1.2)) *
            (∑ w2 : Fin (n + 1), ∑ w1 : Fin (n + 1),
              (∑ c : Fin 2, v c w2 * star (v c w1)) * Ω (u1, w1) (u2, w2)) := by
            refine Finset.sum_congr rfl (fun u2 _ => ?_)
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun u1 _ => ?_)
            symm; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun w2 _ => ?_)
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl (fun w1 _ => by ring)
      _ = ∑ u2 : TwoCopyIdx n, ∑ u1 : TwoCopyIdx n,
            (∑ a : Fin 2, v a u2.1 * star (v a u1.1)) *
            (∑ b : Fin 2, v b u2.2 * star (v b u1.2)) * ((2 : ℂ) * lam u1 u2) := by
            simp_rw [hinner]
      _ = (2 : ℂ) * S := by
            dsimp only [S]
            have h1 : ∀ f : TwoCopyIdx n → TwoCopyIdx n → Fin 2 → Fin 2 → ℂ,
                (∑ u2, ∑ u1, ∑ a, ∑ b, f u2 u1 a b) = ∑ a, ∑ b, ∑ u1, ∑ u2, f u2 u1 a b := by
              intro f
              conv_lhs => arg 2; ext u2; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl (fun a _ => ?_)
              conv_lhs => arg 2; ext u2; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl (fun b _ => Finset.sum_comm)
            have hexp : ∀ u2 u1 : TwoCopyIdx n,
                (∑ a : Fin 2, v a u2.1 * star (v a u1.1)) *
                (∑ b : Fin 2, v b u2.2 * star (v b u1.2)) * ((2 : ℂ) * lam u1 u2) =
                ∑ a : Fin 2, ∑ b : Fin 2,
                  (2 : ℂ) * ((v a u2.1 * star (v a u1.1)) * (v b u2.2 * star (v b u1.2)) * lam u1 u2) := by
              intro u2 u1
              rw [Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl (fun a _ => ?_)
              rw [Finset.mul_sum, Finset.sum_mul]
              exact Finset.sum_congr rfl (fun b _ => by ring)
            simp_rw [hexp]
            rw [h1]
            simp_rw [← Finset.mul_sum]
  -- Now compute `Tr((P ⊗ P ⊗ P) * (Ω * SWAP₂₃)) = S`:
  have hΩsw : ∀ (p q : Idx3 n), (Ω * swap23 n) p q = Ω p ((q.1.1, q.2), q.1.2) := by
    intro p ⟨⟨u2, v2⟩, w2⟩
    rw [Matrix.mul_apply]
    let k₀ : Idx3 n := ((u2, w2), v2)
    rw [Finset.sum_eq_single k₀]
    · simp [swap23, k₀]
    · intro ⟨⟨a, b⟩, c⟩ _ hne
      have : ¬ (a = u2 ∧ b = w2 ∧ c = v2) := fun ⟨h1, h2, h3⟩ => hne (by simp [k₀, h1, h2, h3])
      simp [swap23, this]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hTr2 : (kron2 (kron P P) P * (Ω * swap23 n)).trace = S := by
    have hstep : (kron2 (kron P P) P * (Ω * swap23 n)).trace =
        ∑ u2a : Fin (n + 1), ∑ u2b : Fin (n + 1), ∑ w2 : Fin (n + 1),
          ∑ u1 : TwoCopyIdx n, ∑ w1 : Fin (n + 1),
            (∑ a : Fin 2, v a u2a * star (v a u1.1)) *
            (∑ b : Fin 2, v b u2b * star (v b u1.2)) *
            (∑ c : Fin 2, v c w2 * star (v c w1)) * Ω (u1, w1) ((u2a, w2), u2b) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, kron2, kron, Matrix.of_apply, hΩsw]
      rw [Fintype.sum_prod_type]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun u2a _ => Finset.sum_congr rfl (fun u2b _ =>
        Finset.sum_congr rfl (fun w2 _ => ?_)))
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun u1 _ => Finset.sum_congr rfl (fun w1 _ => ?_))
      rw [hP_entry u2a u1.1, hP_entry u2b u1.2, hP_entry w2 w1]
    rw [hstep]
    -- Swap dummy indices `u2b ↔ w2` so `Ω (u1, w1) ((u2a, u2b), w2)` appears!
    have hswap_idx : (∑ u2a : Fin (n + 1), ∑ u2b : Fin (n + 1), ∑ w2 : Fin (n + 1),
          ∑ u1 : TwoCopyIdx n, ∑ w1 : Fin (n + 1),
            (∑ a : Fin 2, v a u2a * star (v a u1.1)) *
            (∑ b : Fin 2, v b u2b * star (v b u1.2)) *
            (∑ c : Fin 2, v c w2 * star (v c w1)) * Ω (u1, w1) ((u2a, w2), u2b)) =
        ∑ u2 : TwoCopyIdx n, ∑ w2 : Fin (n + 1), ∑ u1 : TwoCopyIdx n, ∑ w1 : Fin (n + 1),
          (∑ a : Fin 2, v a u2.1 * star (v a u1.1)) *
          (∑ b : Fin 2, v b w2 * star (v b u1.2)) *
          (∑ c : Fin 2, v c u2.2 * star (v c w1)) * Ω (u1, w1) (u2, w2) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun u2a _ => ?_)
      rw [Finset.sum_comm]
    rw [hswap_idx]
    -- Pull sums over `a, b, c` outside and evaluate `w1, w2` via `hlam`!
    have hinner2 : ∀ (b c : Fin 2) (u1 u2 : TwoCopyIdx n),
        (∑ w2 : Fin (n + 1), ∑ w1 : Fin (n + 1),
          v b w2 * star (v c w1) * Ω (u1, w1) (u2, w2)) =
        if c = b then lam u1 u2 else 0 := by
      intro b c u1 u2
      rw [Finset.sum_comm]
      have : (∑ w1 : Fin (n + 1), ∑ w2 : Fin (n + 1), v b w2 * star (v c w1) * Ω (u1, w1) (u2, w2)) =
          vecInner (v c) ((block3 Ω u1 u2).mulVec (v b)) := by
        unfold vecInner Matrix.mulVec dotProduct block3
        refine Finset.sum_congr rfl (fun w1 _ => ?_)
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun w2 _ => by simp only [Matrix.of_apply]; ring)
      rw [this, hlam u1 u2]
    have hre : (∑ u2 : TwoCopyIdx n, ∑ w2 : Fin (n + 1), ∑ u1 : TwoCopyIdx n, ∑ w1 : Fin (n + 1),
          (∑ a : Fin 2, v a u2.1 * star (v a u1.1)) *
          (∑ b : Fin 2, v b w2 * star (v b u1.2)) *
          (∑ c : Fin 2, v c u2.2 * star (v c w1)) * Ω (u1, w1) (u2, w2)) =
        ∑ a : Fin 2, ∑ b : Fin 2, ∑ u1 : TwoCopyIdx n, ∑ u2 : TwoCopyIdx n,
          ∑ c : Fin 2,
            (v a u2.1 * star (v a u1.1)) * (v c u2.2 * star (v b u1.2)) *
            (∑ w2 : Fin (n + 1), ∑ w1 : Fin (n + 1), v b w2 * star (v c w1) * Ω (u1, w1) (u2, w2)) := by
      -- Distribute `(∑ a) * (∑ b) * (∑ c)` inside the `(u2, w2, u1, w1)` sum and commute finite sums:
      have hterm : ∀ u2 w2 u1 w1,
          (∑ a : Fin 2, v a u2.1 * star (v a u1.1)) *
          (∑ b : Fin 2, v b w2 * star (v b u1.2)) *
          (∑ c : Fin 2, v c u2.2 * star (v c w1)) * Ω (u1, w1) (u2, w2) =
          ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2,
            (v a u2.1 * star (v a u1.1)) * (v c u2.2 * star (v b u1.2)) *
            (v b w2 * star (v c w1) * Ω (u1, w1) (u2, w2)) := by
        intro u2 w2 u1 w1
        simp only [Fin.sum_univ_two]; ring
      simp_rw [hterm]
      -- Pull `a, b, c` out, then move `u1, u2` outside `c`, then pull `c` outside `w2, w1`:
      calc ∑ u2, ∑ w2, ∑ u1, ∑ w1, ∑ a, ∑ b, ∑ c,
              (v a u2.1 * star (v a u1.1)) * (v c u2.2 * star (v b u1.2)) *
              (v b w2 * star (v c w1) * Ω (u1, w1) (u2, w2))
          = ∑ a, ∑ b, ∑ u1, ∑ u2, ∑ c, ∑ w2, ∑ w1,
              (v a u2.1 * star (v a u1.1)) * (v c u2.2 * star (v b u1.2)) *
              (v b w2 * star (v c w1) * Ω (u1, w1) (u2, w2)) := by
              -- Use `Fintype.sum_prod_type`? Even simpler: stepwise `Finset.sum_comm`!
              trans (∑ u2, ∑ u1, ∑ w2, ∑ w1, ∑ a, ∑ b, ∑ c,
                (v a u2.1 * star (v a u1.1)) * (v c u2.2 * star (v b u1.2)) *
                (v b w2 * star (v c w1) * Ω (u1, w1) (u2, w2)))
              · refine Finset.sum_congr rfl (fun u2 _ => Finset.sum_comm)
              trans (∑ u2, ∑ u1, ∑ a, ∑ b, ∑ c, ∑ w2, ∑ w1,
                (v a u2.1 * star (v a u1.1)) * (v c u2.2 * star (v b u1.2)) *
                (v b w2 * star (v c w1) * Ω (u1, w1) (u2, w2)))
              · refine Finset.sum_congr rfl (fun u2 _ => Finset.sum_congr rfl (fun u1 _ => ?_))
                have h1 : ∀ f : Fin (n + 1) → Fin (n + 1) → Fin 2 → Fin 2 → Fin 2 → ℂ,
                    (∑ w2, ∑ w1, ∑ a, ∑ b, ∑ c, f w2 w1 a b c) =
                    ∑ a, ∑ b, ∑ c, ∑ w2, ∑ w1, f w2 w1 a b c := by
                  intro f
                  conv_lhs => arg 2; ext w2; rw [Finset.sum_comm]
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl (fun a _ => ?_)
                  conv_lhs => arg 2; ext w2; rw [Finset.sum_comm]
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl (fun b _ => ?_)
                  conv_lhs => arg 2; ext w2; rw [Finset.sum_comm]
                  rw [Finset.sum_comm]
                exact h1 _
              trans (∑ a, ∑ b, ∑ u2, ∑ u1, ∑ c, ∑ w2, ∑ w1,
                (v a u2.1 * star (v a u1.1)) * (v c u2.2 * star (v b u1.2)) *
                (v b w2 * star (v c w1) * Ω (u1, w1) (u2, w2)))
              · have h2 : ∀ f : TwoCopyIdx n → TwoCopyIdx n → Fin 2 → Fin 2 → ℂ,
                    (∑ u2, ∑ u1, ∑ a, ∑ b, f u2 u1 a b) = ∑ a, ∑ b, ∑ u2, ∑ u1, f u2 u1 a b := by
                  intro f
                  conv_lhs => arg 2; ext u2; rw [Finset.sum_comm]
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl (fun a _ => ?_)
                  conv_lhs => arg 2; ext u2; rw [Finset.sum_comm]
                  rw [Finset.sum_comm]
                exact h2 _
              refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => Finset.sum_comm))
        _ = _ := by
              refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ =>
                Finset.sum_congr rfl (fun u1 _ => Finset.sum_congr rfl (fun u2 _ =>
                  Finset.sum_congr rfl (fun c _ => ?_)))))
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun w2 _ => (Finset.mul_sum _ _ _).symm)
    rw [hre]
    simp_rw [hinner2]
    dsimp only [S]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ =>
      Finset.sum_congr rfl (fun u1 _ => Finset.sum_congr rfl (fun u2 _ => ?_))))
    rw [Finset.sum_eq_single b]
    · simp
    · intro c _ hne; simp [hne]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  rw [Matrix.mul_sub, mul_smul_comm, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, hTr1, hTr2]
  ring

/-! ### Part 2: Copy-3 Adjoint Casimir Action on `proj3Opt` (`a = b`) and Selection Rule -/

/-- Diagonal scalar `γ_diag(n, J2, a, b)` of `∑_α Π_{J2,a} T3_α Π_{J2,a} E3(J2,a,b) Π_{J2,b} T3_α Π_{J2,b}`. -/
noncomputable def gammaDiag (n J2 a b : ℕ) : ℂ :=
  if J2 = 0 then 0
  else
    ((((J2 * (J2 + 2) : ℕ) : ℂ) + ((n * (n + 2) : ℕ) : ℂ) - 4 * ((a * (a + 1) : ℕ) : ℂ)) *
     (((J2 * (J2 + 2) : ℕ) : ℂ) + ((n * (n + 2) : ℕ) : ℂ) - 4 * ((b * (b + 1) : ℕ) : ℂ))) /
    (16 * ((J2 * (J2 + 2) : ℕ) : ℂ))

/-- Real upward `J2 → J2 + 2` coefficient `γ_up(n, J2, a)` of `∑_α Π_{J2+2,a} T3_α Π_{J2,a} T3_α Π_{J2+2,a}`. -/
noncomputable def gammaUpR (n J2 a : ℕ) : ℝ :=
  ((((J2 + 2 : ℝ) ^ 2 - (2 * (a : ℝ) - (n : ℝ)) ^ 2) *
    ((2 * (a : ℝ) + (n : ℝ) + 2) ^ 2 - (J2 + 2 : ℝ) ^ 2))) /
  (32 * ((J2 : ℝ) + 2) * ((J2 : ℝ) + 3))

/-- Real downward `J2 + 2 → J2` coefficient `γ_dn(n, J2, a)` of `∑_α Π_{J2,a} T3_α Π_{J2+2,a} T3_α Π_{J2,a}`. -/
noncomputable def gammaDnR (n J2 a : ℕ) : ℝ :=
  ((((J2 + 2 : ℝ) ^ 2 - (2 * (a : ℝ) - (n : ℝ)) ^ 2) *
    ((2 * (a : ℝ) + (n : ℝ) + 2) ^ 2 - (J2 + 2 : ℝ) ^ 2))) /
  (32 * ((J2 : ℝ) + 1) * ((J2 : ℝ) + 2))

lemma gammaUpR_pos {n J2 a : ℕ} (h1 : IsValidPair3 n J2 a) (h2 : IsValidPair3 n (J2 + 2) a) :
    0 < gammaUpR n J2 a := by
  rcases h1 with ⟨ha1, hpar1, h11, h12, h13⟩
  rcases h2 with ⟨_, _, _, _, h23⟩
  unfold gammaUpR
  have hf1 : 0 < (J2 + 2 : ℝ) ^ 2 - (2 * (a : ℝ) - (n : ℝ)) ^ 2 := by
    have hlt1 : 2 * (a : ℝ) - (n : ℝ) < (J2 + 2 : ℝ) := by
      have : 2 * (a : ℤ) - (n : ℤ) < (J2 : ℤ) + 2 := by omega
      exact_mod_cast this
    have hlt2 : -(J2 + 2 : ℝ) < 2 * (a : ℝ) - (n : ℝ) := by
      have : -((J2 : ℤ) + 2) < 2 * (a : ℤ) - (n : ℤ) := by omega
      exact_mod_cast this
    nlinarith
  have hf2 : 0 < (2 * (a : ℝ) + (n : ℝ) + 2) ^ 2 - (J2 + 2 : ℝ) ^ 2 := by
    have : (J2 + 2 : ℝ) < 2 * (a : ℝ) + (n : ℝ) + 2 := by
      exact_mod_cast (show J2 + 2 < 2 * a + n + 2 by omega)
    nlinarith
  have hden : 0 < 32 * ((J2 : ℝ) + 2) * ((J2 : ℝ) + 3) := by positivity
  exact div_pos (mul_pos hf1 hf2) hden

lemma gammaDnR_pos {n J2 a : ℕ} (h1 : IsValidPair3 n J2 a) (h2 : IsValidPair3 n (J2 + 2) a) :
    0 < gammaDnR n J2 a := by
  have hup := gammaUpR_pos h1 h2
  have hrel : gammaDnR n J2 a = gammaUpR n J2 a * (((J2 : ℝ) + 3) / ((J2 : ℝ) + 1)) := by
    unfold gammaDnR gammaUpR
    have h1' : (J2 : ℝ) + 1 ≠ 0 := by positivity
    have h2' : (J2 : ℝ) + 2 ≠ 0 := by positivity
    have h3' : (J2 : ℝ) + 3 ≠ 0 := by positivity
    field_simp [h1', h2', h3']
  rw [hrel]
  exact mul_pos hup (div_pos (by positivity) (by positivity))

lemma comm_T3_S12_casimir (n : ℕ) :
    (T3 n).x * (S12 n).casimir = (S12 n).casimir * (T3 n).x ∧
    (T3 n).y * (S12 n).casimir = (S12 n).casimir * (T3 n).y ∧
    (T3 n).z * (S12 n).casimir = (S12 n).casimir * (T3 n).z := by
  rw [S12_casimir_eq]
  refine ⟨?_, ?_, ?_⟩ <;> simp [T3, kron2_mul]

/-- `(T3 n).{x, y, z}` vanishes between sectors of different `a` (`S12²`-eigenvalue). -/
lemma proj3Opt_T3_proj3Opt_eq_zero_of_a_ne (n J2' b J2 a : ℕ) (hne : b ≠ a) :
    proj3Opt n J2' b * (T3 n).x * proj3Opt n J2 a = 0 ∧
    proj3Opt n J2' b * (T3 n).y * proj3Opt n J2 a = 0 ∧
    proj3Opt n J2' b * (T3 n).z * proj3Opt n J2 a = 0 := by
  obtain ⟨hx, hy, hz⟩ := comm_T3_S12_casimir n
  have hgen : ∀ M : Matrix (Idx3 n) (Idx3 n) ℂ, M * (S12 n).casimir = (S12 n).casimir * M →
      proj3Opt n J2' b * M * proj3Opt n J2 a = 0 := by
    intro M hM
    have h1 : ((b * (b + 1) : ℕ) : ℂ) • (proj3Opt n J2' b * M * proj3Opt n J2 a) =
        ((a * (a + 1) : ℕ) : ℂ) • (proj3Opt n J2' b * M * proj3Opt n J2 a) := by
      calc ((b * (b + 1) : ℕ) : ℂ) • (proj3Opt n J2' b * M * proj3Opt n J2 a)
          = (proj3Opt n J2' b * (S12 n).casimir) * M * proj3Opt n J2 a := by
              rw [proj3Opt_mul_S12_casimir, smul_mul_assoc, smul_mul_assoc]
        _ = proj3Opt n J2' b * (M * (S12 n).casimir) * proj3Opt n J2 a := by simp only [Matrix.mul_assoc, hM]
        _ = proj3Opt n J2' b * M * ((S12 n).casimir * proj3Opt n J2 a) := by simp only [Matrix.mul_assoc]
        _ = ((a * (a + 1) : ℕ) : ℂ) • (proj3Opt n J2' b * M * proj3Opt n J2 a) := by
              rw [S12_casimir_mul_proj3Opt, mul_smul_comm]
    have hdiff : ((b * (b + 1) : ℕ) : ℂ) - ((a * (a + 1) : ℕ) : ℂ) ≠ 0 := by
      intro hc
      have hnat : b * (b + 1) = a * (a + 1) := Nat.cast_injective (sub_eq_zero.mp hc)
      exact hne (by nlinarith)
    exact (smul_eq_zero.mp (by rw [sub_smul, h1, sub_self])).resolve_left hdiff
  exact ⟨hgen _ hx, hgen _ hy, hgen _ hz⟩

/-- Selection rule for `T3.{x, y, z}`: if `J2' ≠ J2 ∧ J2' ≠ J2 + 2 ∧ J2 ≠ J2' + 2`,
then `proj3Opt n J2' a * (T3 n).α * proj3Opt n J2 a = 0`. -/
lemma proj3Opt_T3_proj3Opt_eq_zero_of_J2_far (n J2' J2 a : ℕ)
    (h1 : J2' ≠ J2) (h2 : J2' ≠ J2 + 2) (h3 : J2 ≠ J2' + 2) :
    proj3Opt n J2' a * (T3 n).x * proj3Opt n J2 a = 0 ∧
    proj3Opt n J2' a * (T3 n).y * proj3Opt n J2 a = 0 ∧
    proj3Opt n J2' a * (T3 n).z * proj3Opt n J2 a = 0 := by
  have hS12_T3 := (comm_T1_T2 n).add_left (comm_T1_T3 n) (comm_T2_T3 n)
  have hgen : ∀ (B Sx : Matrix (Idx3 n) (Idx3 n) ℂ),
      Sx * proj3Opt n J2 a = proj3Opt n J2 a * Sx →
      (S123 n).casimir * ((S123 n).casimir * B - B * (S123 n).casimir) -
      ((S123 n).casimir * B - B * (S123 n).casimir) * (S123 n).casimir =
      (2 : ℂ) • ((S123 n).casimir * B + B * (S123 n).casimir) -
      (4 : ℂ) • (((S12 n).dot (T3 n) + (T3 n).casimir) * Sx) →
      proj3Opt n J2' a * B * proj3Opt n J2 a = 0 := by
    intro B Sx hSx hid
    have hs := congrArg (fun M => proj3Opt n J2' a * M * proj3Opt n J2 a) hid
    set l1 : ℂ := ((J2' * (J2' + 2) : ℕ) : ℂ) / 4
    set l2 : ℂ := ((J2 * (J2 + 2) : ℕ) : ℂ) / 4
    set X := proj3Opt n J2' a * B * proj3Opt n J2 a
    have hP0 : proj3Opt n J2' a * proj3Opt n J2 a = 0 := by rw [proj3Opt_mul_proj3Opt]; simp [h1]
    have hdot_S : (S12 n).dot (T3 n) + (T3 n).casimir =
        ((1 : ℂ) / 2) • ((S123 n).casimir + (T3 n).casimir - (S12 n).casimir) := by
      have hc : (S123 n).casimir = (S12 n).casimir + (T3 n).casimir + (2 : ℂ) • (S12 n).dot (T3 n) :=
        hS12_T3.casimir_add
      rw [hc]; module
    have hRHS2 : proj3Opt n J2' a * (((S12 n).dot (T3 n) + (T3 n).casimir) * Sx) * proj3Opt n J2 a = 0 := by
      rw [hdot_S, T3_casimir, smul_mul_assoc, mul_smul_comm, smul_mul_assoc]
      have hlin : proj3Opt n J2' a * (((S123 n).casimir + (((n * (n + 2) : ℕ) : ℂ) / 4) • 1 - (S12 n).casimir) * Sx) *
          proj3Opt n J2 a =
          (l1 + (((n * (n + 2) : ℕ) : ℂ) / 4) - ((a * (a + 1) : ℕ) : ℂ)) •
            (proj3Opt n J2' a * Sx * proj3Opt n J2 a) := by
        have h1' : proj3Opt n J2' a * ((S123 n).casimir * Sx) * proj3Opt n J2 a =
            l1 • (proj3Opt n J2' a * Sx * proj3Opt n J2 a) := by
          rw [← Matrix.mul_assoc, proj3Opt_mul_S123_casimir, smul_mul_assoc, smul_mul_assoc]
        have h2' : proj3Opt n J2' a * ((((n * (n + 2) : ℕ) : ℂ) / 4) • (1 : Matrix (Idx3 n) (Idx3 n) ℂ) * Sx) *
            proj3Opt n J2 a =
            (((n * (n + 2) : ℕ) : ℂ) / 4) • (proj3Opt n J2' a * Sx * proj3Opt n J2 a) := by
          rw [smul_mul_assoc, Matrix.one_mul, mul_smul_comm, smul_mul_assoc]
        have h3' : proj3Opt n J2' a * ((S12 n).casimir * Sx) * proj3Opt n J2 a =
            ((a * (a + 1) : ℕ) : ℂ) • (proj3Opt n J2' a * Sx * proj3Opt n J2 a) := by
          rw [← Matrix.mul_assoc, proj3Opt_mul_S12_casimir, smul_mul_assoc, smul_mul_assoc]
        simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, h1', h2', h3']
        module
      rw [hlin, Matrix.mul_assoc, hSx, ← Matrix.mul_assoc, hP0, Matrix.zero_mul, smul_zero, smul_zero]
    have hLHS : proj3Opt n J2' a *
        ((S123 n).casimir * ((S123 n).casimir * B - B * (S123 n).casimir) -
         ((S123 n).casimir * B - B * (S123 n).casimir) * (S123 n).casimir) * proj3Opt n J2 a =
        ((l1 - l2) ^ 2) • X := by
      have hexp : (S123 n).casimir * ((S123 n).casimir * B - B * (S123 n).casimir) -
          ((S123 n).casimir * B - B * (S123 n).casimir) * (S123 n).casimir =
          (S123 n).casimir * (S123 n).casimir * B - (2 : ℂ) • ((S123 n).casimir * B * (S123 n).casimir) +
          B * (S123 n).casimir * (S123 n).casimir := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, two_smul]; abel
      have h1' : proj3Opt n J2' a * ((S123 n).casimir * (S123 n).casimir * B) * proj3Opt n J2 a = (l1 * l1) • X := by
        calc proj3Opt n J2' a * ((S123 n).casimir * (S123 n).casimir * B) * proj3Opt n J2 a
            = ((proj3Opt n J2' a * (S123 n).casimir) * (S123 n).casimir) * B * proj3Opt n J2 a := by
                simp only [Matrix.mul_assoc]
          _ = (l1 * l1) • X := by
                rw [proj3Opt_mul_S123_casimir, smul_mul_assoc, proj3Opt_mul_S123_casimir]
                simp only [smul_mul_assoc, smul_smul]; rfl
      have h2' : proj3Opt n J2' a * ((S123 n).casimir * B * (S123 n).casimir) * proj3Opt n J2 a = (l1 * l2) • X := by
        calc proj3Opt n J2' a * ((S123 n).casimir * B * (S123 n).casimir) * proj3Opt n J2 a
            = (proj3Opt n J2' a * (S123 n).casimir) * B * ((S123 n).casimir * proj3Opt n J2 a) := by
                simp only [Matrix.mul_assoc]
          _ = (l1 * l2) • X := by
                rw [proj3Opt_mul_S123_casimir, S123_casimir_mul_proj3Opt]
                simp only [smul_mul_assoc, mul_smul_comm, smul_smul]; rw [mul_comm]
      have h3' : proj3Opt n J2' a * (B * (S123 n).casimir * (S123 n).casimir) * proj3Opt n J2 a = (l2 * l2) • X := by
        calc proj3Opt n J2' a * (B * (S123 n).casimir * (S123 n).casimir) * proj3Opt n J2 a
            = proj3Opt n J2' a * B * ((S123 n).casimir * ((S123 n).casimir * proj3Opt n J2 a)) := by
                simp only [Matrix.mul_assoc]
          _ = (l2 * l2) • X := by
                rw [S123_casimir_mul_proj3Opt, mul_smul_comm, S123_casimir_mul_proj3Opt]
                simp only [mul_smul_comm, smul_smul]; rfl
      rw [hexp]; simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
        mul_smul_comm, smul_mul_assoc, h1', h2', h3']
      module
    have hRHS1 : proj3Opt n J2' a * ((S123 n).casimir * B + B * (S123 n).casimir) * proj3Opt n J2 a =
        (l1 + l2) • X := by
      have hm1 : proj3Opt n J2' a * ((S123 n).casimir * B) * proj3Opt n J2 a = l1 • X := by
        rw [← Matrix.mul_assoc, proj3Opt_mul_S123_casimir, smul_mul_assoc, smul_mul_assoc]
      have hm2 : proj3Opt n J2' a * (B * (S123 n).casimir) * proj3Opt n J2 a = l2 • X := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, S123_casimir_mul_proj3Opt, mul_smul_comm,
          mul_smul_comm, ← Matrix.mul_assoc]
      simp only [Matrix.mul_add, Matrix.add_mul, hm1, hm2, add_smul]
    rw [hLHS] at hs
    simp only [Matrix.mul_sub, Matrix.sub_mul, mul_smul_comm, smul_mul_assoc, hRHS1, hRHS2,
      smul_zero, sub_zero] at hs
    have hfac : ((l1 - l2) ^ 2 - 2 * (l1 + l2)) • X = 0 := by
      calc ((l1 - l2) ^ 2 - 2 * (l1 + l2)) • X = ((l1 - l2) ^ 2) • X - (2 : ℂ) • ((l1 + l2) • X) := by module
        _ = 0 := by rw [hs, sub_self]
    have hne : (l1 - l2) ^ 2 - 2 * (l1 + l2) ≠ 0 := by
      have hident : (l1 - l2) ^ 2 - 2 * (l1 + l2) =
          ((J2' : ℂ) - (J2 : ℂ) - 2) * ((J2' : ℂ) - (J2 : ℂ) + 2) *
          ((J2' : ℂ) + (J2 : ℂ)) * ((J2' : ℂ) + (J2 : ℂ) + 4) / 16 := by
        dsimp only [l1, l2]; push_cast; ring
      rw [hident]
      have hf1 : (J2' : ℂ) - (J2 : ℂ) - 2 ≠ 0 := by
        intro hc
        have : (J2' : ℂ) = ((J2 + 2 : ℕ) : ℂ) := by push_cast; linear_combination hc
        exact h2 (Nat.cast_injective this)
      have hf2 : (J2' : ℂ) - (J2 : ℂ) + 2 ≠ 0 := by
        intro hc
        have : (J2 : ℂ) = ((J2' + 2 : ℕ) : ℂ) := by push_cast; linear_combination -hc
        exact h3 (Nat.cast_injective this)
      have hf3 : (J2' : ℂ) + (J2 : ℂ) ≠ 0 := by
        have : 0 < J2' + J2 := by omega
        exact_mod_cast this.ne'
      have hf4 : (J2' : ℂ) + (J2 : ℂ) + 4 ≠ 0 := by
        have : 0 < J2' + J2 + 4 := by omega
        exact_mod_cast this.ne'
      exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hf1 hf2) hf3) hf4) (by norm_num)
    exact (smul_eq_zero.mp hfac).resolve_left hne
  obtain ⟨hx, hy, hz⟩ := comm_S123_xyz_proj3Opt n J2 a
  exact ⟨hgen _ _ hx (Su2Triple.su2_two_vector_double_comm_x hS12_T3),
    hgen _ _ hy (Su2Triple.su2_two_vector_double_comm_y hS12_T3),
    hgen _ _ hz (Su2Triple.su2_two_vector_double_comm_z hS12_T3)⟩

/-- Diagonal projection of `T3.{x, y, z}` onto `proj3Opt n J2 a`:
for `J2 > 0`, `Π_{J2,a} T3_α Π_{J2,a} = μ(J2, a) • S123_α Π_{J2,a}`;
for `J2 = 0`, `Π_{0,a} T3_α Π_{0,a} = 0`. -/
lemma proj3Opt_T3_proj3Opt_diag (n J2 a : ℕ) :
    let mu : ℂ := if J2 = 0 then 0 else
      (((J2 * (J2 + 2) : ℕ) : ℂ) + ((n * (n + 2) : ℕ) : ℂ) - 4 * ((a * (a + 1) : ℕ) : ℂ)) /
      (2 * ((J2 * (J2 + 2) : ℕ) : ℂ))
    proj3Opt n J2 a * (T3 n).x * proj3Opt n J2 a = mu • ((S123 n).x * proj3Opt n J2 a) ∧
    proj3Opt n J2 a * (T3 n).y * proj3Opt n J2 a = mu • ((S123 n).y * proj3Opt n J2 a) ∧
    proj3Opt n J2 a * (T3 n).z * proj3Opt n J2 a = mu • ((S123 n).z * proj3Opt n J2 a) := by
  intro mu
  by_cases hJ0 : J2 = 0
  · subst hJ0
    have hmu0 : mu = 0 := if_pos rfl
    rw [hmu0, zero_smul, zero_smul, zero_smul]
    -- When `J2 = 0`, `S123.{x,y,z} * proj3Opt n 0 a = 0` (since `S123² = 0` on `proj3Opt n 0 a`, and
    -- `S123z = 0`, `S123p = 0`, `S123m = 0` on the single vector `hwVec3 n 0 a`).
    -- From `[S123z, T3_x] = i T3_y`, `[S123z, T3_y] = -i T3_x`, `[S123x, T3_y] = i T3_z`:
    have hS0 : (S123 n).x * proj3Opt n 0 a = 0 ∧ (S123 n).y * proj3Opt n 0 a = 0 ∧
        (S123 n).z * proj3Opt n 0 a = 0 := by
      have hSq : ((S123 n).x * proj3Opt n 0 a)ᴴ * ((S123 n).x * proj3Opt n 0 a) +
          ((S123 n).y * proj3Opt n 0 a)ᴴ * ((S123 n).y * proj3Opt n 0 a) +
          ((S123 n).z * proj3Opt n 0 a)ᴴ * ((S123 n).z * proj3Opt n 0 a) = 0 := by
        obtain ⟨hx, hy, hz⟩ := comm_S123_xyz_proj3Opt n 0 a
        have h1 : ∀ M : Matrix (Idx3 n) (Idx3 n) ℂ, Mᴴ = M → M * proj3Opt n 0 a = proj3Opt n 0 a * M →
            (M * proj3Opt n 0 a)ᴴ * (M * proj3Opt n 0 a) = M * M * proj3Opt n 0 a := by
          intro M hMH hMc
          calc (M * proj3Opt n 0 a)ᴴ * (M * proj3Opt n 0 a)
              = proj3Opt n 0 a * M * (M * proj3Opt n 0 a) := by
                  rw [Matrix.conjTranspose_mul, proj3Opt_conjTranspose, hMH]
            _ = (M * proj3Opt n 0 a) * (M * proj3Opt n 0 a) := by rw [← hMc]
            _ = M * (proj3Opt n 0 a * M) * proj3Opt n 0 a := by simp only [Matrix.mul_assoc]
            _ = M * (M * proj3Opt n 0 a) * proj3Opt n 0 a := by rw [← hMc]
            _ = M * M * (proj3Opt n 0 a * proj3Opt n 0 a) := by simp only [Matrix.mul_assoc]
            _ = M * M * proj3Opt n 0 a := by rw [proj3Opt_mul_self]
        rw [h1 _ (S123_x_conjTranspose n) hx, h1 _ (S123_y_conjTranspose n) hy,
          h1 _ (S123_z_conjTranspose n) hz, ← Matrix.add_mul, ← Matrix.add_mul]
        change (S123 n).casimir * proj3Opt n 0 a = 0
        rw [S123_casimir_mul_proj3Opt]; simp
      have htr0 : (((S123 n).x * proj3Opt n 0 a)ᴴ * ((S123 n).x * proj3Opt n 0 a)).trace.re +
          (((S123 n).y * proj3Opt n 0 a)ᴴ * ((S123 n).y * proj3Opt n 0 a)).trace.re +
          (((S123 n).z * proj3Opt n 0 a)ᴴ * ((S123 n).z * proj3Opt n 0 a)).trace.re = 0 := by
        have h := congrArg (fun M => M.trace.re) hSq
        simpa [Matrix.trace_add] using h
      have hnn : ∀ A : Matrix (Idx3 n) (Idx3 n) ℂ, 0 ≤ (Aᴴ * A).trace.re ∧ ((Aᴴ * A).trace.re = 0 → A = 0) := by
        intro A
        have heq : (Aᴴ * A).trace.re = ∑ i : Idx3 n, ∑ j : Idx3 n, Complex.normSq (A j i) := by
          have hc : (Aᴴ * A).trace = ∑ i : Idx3 n, ∑ j : Idx3 n, ((Complex.normSq (A j i) : ℝ) : ℂ) := by
            simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
            refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
            rw [mul_comm, Complex.star_def, Complex.mul_conj]
          rw [hc]; simp [map_sum]
        rw [heq]
        refine ⟨Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => Complex.normSq_nonneg _)), fun hz => ?_⟩
        ext j i
        have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
          Finset.sum_nonneg (fun l _ => Complex.normSq_nonneg _))).mp hz i (Finset.mem_univ _)
        have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => Complex.normSq_nonneg _)).mp hi j (Finset.mem_univ _)
        exact Complex.normSq_eq_zero.mp hj
      have hx0 := (hnn ((S123 n).x * proj3Opt n 0 a))
      have hy0 := (hnn ((S123 n).y * proj3Opt n 0 a))
      have hz0 := (hnn ((S123 n).z * proj3Opt n 0 a))
      exact ⟨hx0.2 (by linarith), hy0.2 (by linarith), hz0.2 (by linarith)⟩
    obtain ⟨hSx0, hSy0, hSz0⟩ := hS0
    obtain ⟨hcx, hcy, hcz⟩ := comm_S123_xyz_proj3Opt n 0 a
    have hP_Sx0 : proj3Opt n 0 a * (S123 n).x = 0 := by rw [← hcx, hSx0]
    have hP_Sy0 : proj3Opt n 0 a * (S123 n).y = 0 := by rw [← hcy, hSy0]
    have hP_Sz0 : proj3Opt n 0 a * (S123 n).z = 0 := by rw [← hcz, hSz0]
    have hS12_T3 : (S12 n).Commutes (T3 n) := (comm_T1_T2 n).add_left (comm_T1_T3 n) (comm_T2_T3 n)
    have hcomm_add_aux : ∀ (A B C : Matrix (Idx3 n) (Idx3 n) ℂ),
        A * C = C * A → (A + B) * C - C * (A + B) = B * C - C * B := by
      intro A B C hAC
      calc (A + B) * C - C * (A + B)
          = (A * C - C * A) + (B * C - C * B) := by simp only [Matrix.add_mul, Matrix.mul_add]; abel
        _ = B * C - C * B := by rw [hAC, sub_self, zero_add]
    have hcomm_zx : (S123 n).z * (T3 n).x - (T3 n).x * (S123 n).z = Complex.I • (T3 n).y := by
      rw [show (S123 n).z = (S12 n).z + (T3 n).z from rfl,
        hcomm_add_aux _ _ _ hS12_T3.zx, (T3 n).comm_zx]
    have hcomm_yz : (S123 n).y * (T3 n).z - (T3 n).z * (S123 n).y = Complex.I • (T3 n).x := by
      rw [show (S123 n).y = (S12 n).y + (T3 n).y from rfl,
        hcomm_add_aux _ _ _ hS12_T3.yz, (T3 n).comm_yz]
    have hcomm_xy : (S123 n).x * (T3 n).y - (T3 n).y * (S123 n).x = Complex.I • (T3 n).z := by
      rw [show (S123 n).x = (S12 n).x + (T3 n).x from rfl,
        hcomm_add_aux _ _ _ hS12_T3.xy, (T3 n).comm_xy]
    have hkill : ∀ (S B C : Matrix (Idx3 n) (Idx3 n) ℂ),
        proj3Opt n 0 a * S = 0 → S * proj3Opt n 0 a = 0 → S * B - B * S = Complex.I • C →
        proj3Opt n 0 a * C * proj3Opt n 0 a = 0 := by
      intro S B C h1 h2 hc
      have h0 : proj3Opt n 0 a * (Complex.I • C) * proj3Opt n 0 a = 0 := by
        rw [← hc, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, h1, Matrix.zero_mul,
          Matrix.zero_mul, Matrix.mul_assoc, Matrix.mul_assoc, h2, Matrix.mul_zero, Matrix.mul_zero,
          sub_self]
      rw [mul_smul_comm, smul_mul_assoc] at h0
      exact (smul_eq_zero.mp h0).resolve_left Complex.I_ne_zero
    exact ⟨hkill _ _ _ hP_Sy0 hSy0 hcomm_yz, hkill _ _ _ hP_Sz0 hSz0 hcomm_zx,
      hkill _ _ _ hP_Sx0 hSx0 hcomm_xy⟩
  · -- `J2 > 0`: directly from `su2_two_vector_double_comm_{x,y,z}` divided by `4 λ_J ≠ 0`!
    have hS12_T3 := (comm_T1_T2 n).add_left (comm_T1_T3 n) (comm_T2_T3 n)
    have hgen : ∀ (B Sx : Matrix (Idx3 n) (Idx3 n) ℂ),
        (S123 n).casimir * ((S123 n).casimir * B - B * (S123 n).casimir) -
        ((S123 n).casimir * B - B * (S123 n).casimir) * (S123 n).casimir =
        (2 : ℂ) • ((S123 n).casimir * B + B * (S123 n).casimir) -
        (4 : ℂ) • (((S12 n).dot (T3 n) + (T3 n).casimir) * Sx) →
        Sx * proj3Opt n J2 a = proj3Opt n J2 a * Sx →
        proj3Opt n J2 a * B * proj3Opt n J2 a = mu • (Sx * proj3Opt n J2 a) := by
      intro B Sx hid hSx
      have hs := congrArg (fun M => proj3Opt n J2 a * M * proj3Opt n J2 a) hid
      set l : ℂ := ((J2 * (J2 + 2) : ℕ) : ℂ) / 4
      set X := proj3Opt n J2 a * B * proj3Opt n J2 a
      have hLHS : proj3Opt n J2 a *
          ((S123 n).casimir * ((S123 n).casimir * B - B * (S123 n).casimir) -
           ((S123 n).casimir * B - B * (S123 n).casimir) * (S123 n).casimir) * proj3Opt n J2 a = 0 := by
        have hexp : (S123 n).casimir * ((S123 n).casimir * B - B * (S123 n).casimir) -
            ((S123 n).casimir * B - B * (S123 n).casimir) * (S123 n).casimir =
            (S123 n).casimir * (S123 n).casimir * B - (2 : ℂ) • ((S123 n).casimir * B * (S123 n).casimir) +
            B * (S123 n).casimir * (S123 n).casimir := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, two_smul]; abel
        have h1' : proj3Opt n J2 a * ((S123 n).casimir * (S123 n).casimir * B) * proj3Opt n J2 a = (l * l) • X := by
          calc proj3Opt n J2 a * ((S123 n).casimir * (S123 n).casimir * B) * proj3Opt n J2 a
              = ((proj3Opt n J2 a * (S123 n).casimir) * (S123 n).casimir) * B * proj3Opt n J2 a := by
                  simp only [Matrix.mul_assoc]
            _ = (l * l) • X := by
                  rw [proj3Opt_mul_S123_casimir, smul_mul_assoc, proj3Opt_mul_S123_casimir]
                  simp only [smul_mul_assoc, smul_smul]; rfl
        have h2' : proj3Opt n J2 a * ((S123 n).casimir * B * (S123 n).casimir) * proj3Opt n J2 a = (l * l) • X := by
          calc proj3Opt n J2 a * ((S123 n).casimir * B * (S123 n).casimir) * proj3Opt n J2 a
              = (proj3Opt n J2 a * (S123 n).casimir) * B * ((S123 n).casimir * proj3Opt n J2 a) := by
                  simp only [Matrix.mul_assoc]
            _ = (l * l) • X := by
                  rw [proj3Opt_mul_S123_casimir, S123_casimir_mul_proj3Opt]
                  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]; rfl
        have h3' : proj3Opt n J2 a * (B * (S123 n).casimir * (S123 n).casimir) * proj3Opt n J2 a = (l * l) • X := by
          calc proj3Opt n J2 a * (B * (S123 n).casimir * (S123 n).casimir) * proj3Opt n J2 a
              = proj3Opt n J2 a * B * ((S123 n).casimir * ((S123 n).casimir * proj3Opt n J2 a)) := by
                  simp only [Matrix.mul_assoc]
            _ = (l * l) • X := by
                  rw [S123_casimir_mul_proj3Opt, mul_smul_comm, S123_casimir_mul_proj3Opt]
                  simp only [mul_smul_comm, smul_smul]; rfl
        rw [hexp]; simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
          mul_smul_comm, smul_mul_assoc, h1', h2', h3']; module
      have hRHS1 : proj3Opt n J2 a * ((S123 n).casimir * B + B * (S123 n).casimir) * proj3Opt n J2 a =
          (2 * l) • X := by
        have hm1 : proj3Opt n J2 a * ((S123 n).casimir * B) * proj3Opt n J2 a = l • X := by
          rw [← Matrix.mul_assoc, proj3Opt_mul_S123_casimir, smul_mul_assoc, smul_mul_assoc]
        have hm2 : proj3Opt n J2 a * (B * (S123 n).casimir) * proj3Opt n J2 a = l • X := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, S123_casimir_mul_proj3Opt, mul_smul_comm,
            mul_smul_comm, ← Matrix.mul_assoc]
        simp only [Matrix.mul_add, Matrix.add_mul, hm1, hm2]; module
      have hdot_S : (S12 n).dot (T3 n) + (T3 n).casimir =
          ((1 : ℂ) / 2) • ((S123 n).casimir + (T3 n).casimir - (S12 n).casimir) := by
        have hc : (S123 n).casimir = (S12 n).casimir + (T3 n).casimir + (2 : ℂ) • (S12 n).dot (T3 n) :=
          hS12_T3.casimir_add
        rw [hc]; module
      have hRHS2 : proj3Opt n J2 a * (((S12 n).dot (T3 n) + (T3 n).casimir) * Sx) * proj3Opt n J2 a =
          (((l + (((n * (n + 2) : ℕ) : ℂ) / 4) - ((a * (a + 1) : ℕ) : ℂ)) / 2)) • (Sx * proj3Opt n J2 a) := by
        rw [hdot_S, T3_casimir, smul_mul_assoc, mul_smul_comm, smul_mul_assoc]
        have hP : proj3Opt n J2 a * Sx * proj3Opt n J2 a = Sx * proj3Opt n J2 a := by
          rw [← hSx, Matrix.mul_assoc, proj3Opt_mul_self]
        have h1' : proj3Opt n J2 a * ((S123 n).casimir * Sx) * proj3Opt n J2 a =
            l • (Sx * proj3Opt n J2 a) := by
          rw [← Matrix.mul_assoc, proj3Opt_mul_S123_casimir, smul_mul_assoc, smul_mul_assoc, hP]
        have h2' : proj3Opt n J2 a * ((((n * (n + 2) : ℕ) : ℂ) / 4) • (1 : Matrix (Idx3 n) (Idx3 n) ℂ) * Sx) *
            proj3Opt n J2 a =
            (((n * (n + 2) : ℕ) : ℂ) / 4) • (Sx * proj3Opt n J2 a) := by
          rw [smul_mul_assoc, Matrix.one_mul, mul_smul_comm, smul_mul_assoc, hP]
        have h3' : proj3Opt n J2 a * ((S12 n).casimir * Sx) * proj3Opt n J2 a =
            ((a * (a + 1) : ℕ) : ℂ) • (Sx * proj3Opt n J2 a) := by
          rw [← Matrix.mul_assoc, proj3Opt_mul_S12_casimir, smul_mul_assoc, smul_mul_assoc, hP]
        simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, h1', h2', h3']
        module
      rw [hLHS] at hs
      simp only [Matrix.mul_sub, Matrix.sub_mul, mul_smul_comm, smul_mul_assoc, hRHS1, hRHS2] at hs
      have h4l_ne : (4 * l) ≠ 0 := by
        have hpos : 0 < J2 * (J2 + 2) := Nat.mul_pos (Nat.pos_of_ne_zero hJ0) (by omega)
        have : (4 * l) = ((J2 * (J2 + 2) : ℕ) : ℂ) := by dsimp only [l]; ring
        rw [this]; exact_mod_cast hpos.ne'
      have heq : (4 * l) • X = (4 * l * mu) • (Sx * proj3Opt n J2 a) := by
        have h1 : (4 * l) • X - (4 * l * mu) • (Sx * proj3Opt n J2 a) =
            (2 : ℂ) • ((2 * l) • X) -
            (4 : ℂ) • (((l + (((n * (n + 2) : ℕ) : ℂ) / 4) - ((a * (a + 1) : ℕ) : ℂ)) / 2) •
              (Sx * proj3Opt n J2 a)) := by
          have hmu_eq : 4 * l * mu = 2 * (l + (((n * (n + 2) : ℕ) : ℂ) / 4) - ((a * (a + 1) : ℕ) : ℂ)) := by
            dsimp only [mu, l]; rw [if_neg hJ0]
            have hJne : ((J2 * (J2 + 2) : ℕ) : ℂ) ≠ 0 := by
              have hpos : 0 < J2 * (J2 + 2) := Nat.mul_pos (Nat.pos_of_ne_zero hJ0) (by omega)
              exact_mod_cast hpos.ne'
            field_simp [hJne]; ring
          rw [hmu_eq]; module
        exact sub_eq_zero.mp (by rw [h1, ← hs])
      calc X = (4 * l)⁻¹ • ((4 * l) • X) := by rw [smul_smul, inv_mul_cancel₀ h4l_ne, one_smul]
        _ = (4 * l)⁻¹ • ((4 * l * mu) • (Sx * proj3Opt n J2 a)) := by rw [heq]
        _ = mu • (Sx * proj3Opt n J2 a) := by rw [smul_smul, inv_mul_cancel_left₀ h4l_ne]
    obtain ⟨hx, hy, hz⟩ := comm_S123_xyz_proj3Opt n J2 a
    exact ⟨hgen _ _ (Su2Triple.su2_two_vector_double_comm_x hS12_T3) hx,
      hgen _ _ (Su2Triple.su2_two_vector_double_comm_y hS12_T3) hy,
      hgen _ _ (Su2Triple.su2_two_vector_double_comm_z hS12_T3) hz⟩

/-- Exact diagonal of `T3Sand n (E3 n J2 a b)` on `proj3Opt n J2 a · proj3Opt n J2 b` for ALL `(a, b)`:
`Π_{J2,a} T3Sand(E3(J2,a,b)) Π_{J2,b} = gammaDiag n J2 a b • E3(J2,a,b)`! -/
lemma proj3Opt_T3Sand_E3_diag (n J2 a b : ℕ) :
    proj3Opt n J2 a * T3Sand n (E3 n J2 a b) * proj3Opt n J2 b =
    gammaDiag n J2 a b • E3 n J2 a b := by
  have h1 := proj3Opt_T3_proj3Opt_diag n J2 a
  have h2 := proj3Opt_T3_proj3Opt_diag n J2 b
  obtain ⟨hax, hay, haz⟩ := h1
  obtain ⟨hbx, hby, hbz⟩ := h2
  obtain ⟨hEx, hEy, hEz⟩ := E3_comm_S123 n J2 a b
  have hterm : ∀ (T Sx : Matrix (Idx3 n) (Idx3 n) ℂ) (muA muB : ℂ),
      proj3Opt n J2 a * T * proj3Opt n J2 a = muA • (Sx * proj3Opt n J2 a) →
      proj3Opt n J2 b * T * proj3Opt n J2 b = muB • (Sx * proj3Opt n J2 b) →
      E3 n J2 a b * Sx = Sx * E3 n J2 a b →
      proj3Opt n J2 a * (T * E3 n J2 a b * T) * proj3Opt n J2 b =
      (muA * muB) • (Sx * Sx * E3 n J2 a b) := by
    intro T Sx muA muB hA hB hE
    calc proj3Opt n J2 a * (T * E3 n J2 a b * T) * proj3Opt n J2 b
        = proj3Opt n J2 a * (T * (proj3Opt n J2 a * E3 n J2 a b * proj3Opt n J2 b) * T) * proj3Opt n J2 b := by
            rw [E3_left_proj, E3_right_proj]
      _ = (proj3Opt n J2 a * T * proj3Opt n J2 a) * E3 n J2 a b *
          (proj3Opt n J2 b * T * proj3Opt n J2 b) := by simp only [Matrix.mul_assoc]
      _ = (muA • (Sx * proj3Opt n J2 a)) * E3 n J2 a b * (muB • (Sx * proj3Opt n J2 b)) := by
            rw [hA, hB]
      _ = (muA * muB) • (Sx * (proj3Opt n J2 a * E3 n J2 a b) * (Sx * proj3Opt n J2 b)) := by
            simp only [smul_mul_assoc, mul_smul_comm, smul_smul, Matrix.mul_assoc]; rw [mul_comm]
      _ = (muA * muB) • (Sx * (E3 n J2 a b * Sx) * proj3Opt n J2 b) := by
            rw [E3_left_proj]; simp only [Matrix.mul_assoc]
      _ = (muA * muB) • (Sx * Sx * E3 n J2 a b) := by
            rw [hE]; simp only [Matrix.mul_assoc, E3_right_proj]
  unfold T3Sand
  simp only [Matrix.mul_add, Matrix.add_mul]
  rw [hterm _ _ _ _ hax hbx hEx, hterm _ _ _ _ hay hby hEy, hterm _ _ _ _ haz hbz hEz]
  simp only [← smul_add, ← Matrix.add_mul]
  change _ • ((S123 n).casimir * E3 n J2 a b) = _
  rw [← E3_left_proj n J2 a b, ← Matrix.mul_assoc, S123_casimir_mul_proj3Opt, smul_mul_assoc,
    E3_left_proj, smul_smul]
  congr 1
  unfold gammaDiag
  by_cases hJ0 : J2 = 0
  · subst hJ0; simp
  · rw [if_neg hJ0, if_neg hJ0, if_neg hJ0]
    have hJne : ((J2 * (J2 + 2) : ℕ) : ℂ) ≠ 0 := by
      have hpos : 0 < J2 * (J2 + 2) := Nat.mul_pos (Nat.pos_of_ne_zero hJ0) (by omega)
      exact_mod_cast hpos.ne'
    field_simp [hJne]; ring

private lemma sand_proj_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P Q Tx Ty Tz : Matrix ι ι ℂ)
    (hx : P * Tx * Q = 0) (hy : P * Ty * Q = 0) (hz : P * Tz * Q = 0) :
    P * (Tx * Q * Tx + Ty * Q * Ty + Tz * Q * Tz) * P = 0 := by
  have h1 : ∀ T : Matrix ι ι ℂ, P * T * Q = 0 → P * (T * Q * T) * P = 0 := by
    intro T hT
    calc P * (T * Q * T) * P = (P * T * Q) * T * P := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hT, Matrix.zero_mul, Matrix.zero_mul]
  simp only [Matrix.mul_add, Matrix.add_mul, h1 _ hx, h1 _ hy, h1 _ hz, add_zero]

private lemma proj3Opt_T3Sand_proj3Opt_eq_zero (n J1 a1 J2 a2 : ℕ)
    (hx : proj3Opt n J1 a1 * (T3 n).x * proj3Opt n J2 a2 = 0)
    (hy : proj3Opt n J1 a1 * (T3 n).y * proj3Opt n J2 a2 = 0)
    (hz : proj3Opt n J1 a1 * (T3 n).z * proj3Opt n J2 a2 = 0) :
    proj3Opt n J1 a1 * T3Sand n (proj3Opt n J2 a2) * proj3Opt n J1 a1 = 0 :=
  sand_proj_eq_zero (proj3Opt n J1 a1) (proj3Opt n J2 a2) (T3 n).x (T3 n).y (T3 n).z hx hy hz

/-- Exact `a = b` off-diagonal coefficients of `T3Sand n (proj3Opt n J2 a)`:
`Π_{J2,a} T3Sand(Π_{J2+2,a}) Π_{J2,a} = gammaDnR n J2 a • Π_{J2,a}` and
`Π_{J2+2,a} T3Sand(Π_{J2,a}) Π_{J2+2,a} = gammaUpR n J2 a • Π_{J2+2,a}`! -/
theorem proj3Opt_T3Sand_proj3Opt_step (n J2 a : ℕ) :
    proj3Opt n J2 a * T3Sand n (proj3Opt n (J2 + 2) a) * proj3Opt n J2 a =
      (gammaDnR n J2 a : ℂ) • proj3Opt n J2 a ∧
    proj3Opt n (J2 + 2) a * T3Sand n (proj3Opt n J2 a) * proj3Opt n (J2 + 2) a =
      (gammaUpR n J2 a : ℂ) • proj3Opt n (J2 + 2) a := by
  have hS12_T3 := (comm_T1_T2 n).add_left (comm_T1_T3 n) (comm_T2_T3 n)
  -- Helper: expand `∑_α Π_{J,a} T3_α D T3_α Π_{J,a}` for any `D` diagonal in `J2` (i.e. `D = 1` or `D = S123²`)!
  have hdecomp : ∀ (J : ℕ) (hv : IsValidPair3 n J a) (f : ℕ → ℂ) (D : Matrix (Idx3 n) (Idx3 n) ℂ),
      (∀ J' b, D * proj3Opt n J' b = f J' • proj3Opt n J' b) →
      proj3Opt n J a * ((T3 n).x * D * (T3 n).x + (T3 n).y * D * (T3 n).y + (T3 n).z * D * (T3 n).z) *
        proj3Opt n J a =
      (f J * gammaDiag n J a a) • proj3Opt n J a +
      f (J + 2) • (proj3Opt n J a * T3Sand n (proj3Opt n (J + 2) a) * proj3Opt n J a) +
      (if J < 2 then 0 else
        f (J - 2) • (proj3Opt n J a * T3Sand n (proj3Opt n (J - 2) a) * proj3Opt n J a)) := by
    intro J hv f D hD
    have hsum : (T3 n).x * D * (T3 n).x + (T3 n).y * D * (T3 n).y + (T3 n).z * D * (T3 n).z =
        ∑ J' : Fin (3 * n + 1), ∑ b : Fin (n + 1), f J'.1 • T3Sand n (proj3Opt n J'.1 b.1) := by
      have h1 : D = ∑ J' : Fin (3 * n + 1), ∑ b : Fin (n + 1), f J'.1 • proj3Opt n J'.1 b.1 := by
        calc D = D * 1 := (Matrix.mul_one D).symm
          _ = D * ∑ J' : Fin (3 * n + 1), ∑ b : Fin (n + 1), proj3Opt n J'.1 b.1 := by rw [sum_proj3Opt]
          _ = _ := by
                simp only [Matrix.mul_sum]
                exact Finset.sum_congr rfl (fun J' _ => Finset.sum_congr rfl (fun b _ => hD J'.1 b.1))
      conv_lhs => rw [h1]
      unfold T3Sand
      simp only [Matrix.mul_sum, Matrix.sum_mul, mul_smul_comm, smul_mul_assoc, smul_add,
        ← Finset.sum_add_distrib]
    rw [hsum]
    simp only [Matrix.mul_sum, Matrix.sum_mul, mul_smul_comm, smul_mul_assoc]
    have ha_lt : a < n + 1 := (validPair3_bounds hv).2
    have hdrop_b : ∀ J' : Fin (3 * n + 1),
        (∑ b : Fin (n + 1), f J'.1 • (proj3Opt n J a * T3Sand n (proj3Opt n J'.1 b.1) * proj3Opt n J a)) =
        f J'.1 • (proj3Opt n J a * T3Sand n (proj3Opt n J'.1 a) * proj3Opt n J a) := by
      intro J'
      have hterm_b : ∀ b : Fin (n + 1),
          f J'.1 • (proj3Opt n J a * T3Sand n (proj3Opt n J'.1 b.1) * proj3Opt n J a) =
          if b = ⟨a, ha_lt⟩ then f J'.1 • (proj3Opt n J a * T3Sand n (proj3Opt n J'.1 a) * proj3Opt n J a)
          else 0 := by
        intro b
        by_cases hb : b = ⟨a, ha_lt⟩
        · subst hb; simp
        · rw [if_neg hb]
          have hba : b.1 ≠ a := fun h => hb (Fin.ext h)
          obtain ⟨hx, hy, hz⟩ := proj3Opt_T3_proj3Opt_eq_zero_of_a_ne n J a J'.1 b.1 hba.symm
          rw [proj3Opt_T3Sand_proj3Opt_eq_zero n J a J'.1 b.1 hx hy hz, smul_zero]
      simp_rw [hterm_b]
      simp [Finset.sum_ite_eq']
    simp_rw [hdrop_b]
    let g : ℕ → Matrix (Idx3 n) (Idx3 n) ℂ := fun J' =>
      f J' • (proj3Opt n J a * T3Sand n (proj3Opt n J' a) * proj3Opt n J a)
    have hg_zero : ∀ J' : ℕ, J' ≠ J → J' ≠ J + 2 → (J < 2 ∨ J' ≠ J - 2) → g J' = 0 := by
      intro J' h1' h2' h3'
      dsimp only [g]
      have hfar : J ≠ J' + 2 := by omega
      obtain ⟨hx, hy, hz⟩ := proj3Opt_T3_proj3Opt_eq_zero_of_J2_far n J J' a h1'.symm hfar h2'
      rw [proj3Opt_T3Sand_proj3Opt_eq_zero n J a J' a hx hy hz, smul_zero]
    have hJ_lt : J < 3 * n + 1 := (validPair3_bounds hv).1
    have hterm : ∀ J' : Fin (3 * n + 1), g J'.1 =
        (if J'.1 = J then g J else 0) +
        (if J'.1 = J + 2 then g (J + 2) else 0) +
        (if ¬ J < 2 ∧ J'.1 = J - 2 then g (J - 2) else 0) := by
      intro J'
      by_cases hJ1 : J'.1 = J
      · have h2' : J'.1 ≠ J + 2 := by omega
        have h3' : ¬ (¬ J < 2 ∧ J'.1 = J - 2) := by omega
        rw [if_pos hJ1, if_neg h2', if_neg h3', hJ1, add_zero, add_zero]
      · by_cases hJ2 : J'.1 = J + 2
        · have h3' : ¬ (¬ J < 2 ∧ J'.1 = J - 2) := by omega
          rw [if_neg hJ1, if_pos hJ2, if_neg h3', hJ2, zero_add, add_zero]
        · by_cases hJ3 : ¬ J < 2 ∧ J'.1 = J - 2
          · rw [if_neg hJ1, if_neg hJ2, if_pos hJ3, hJ3.2, zero_add, zero_add]
          · have h3' : J < 2 ∨ J'.1 ≠ J - 2 := by tauto
            rw [if_neg hJ1, if_neg hJ2, if_neg hJ3, add_zero, add_zero, hg_zero J'.1 hJ1 hJ2 h3']
    change (∑ J' : Fin (3 * n + 1), g J'.1) = _
    simp_rw [hterm, Finset.sum_add_distrib]
    have hs1 : (∑ J' : Fin (3 * n + 1), if J'.1 = J then g J else 0) = g J := by
      rw [Finset.sum_eq_single ⟨J, hJ_lt⟩]
      · simp
      · intro J' _ hne; have : J'.1 ≠ J := fun h => hne (Fin.ext h); simp [this]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hs2 : (∑ J' : Fin (3 * n + 1), if J'.1 = J + 2 then g (J + 2) else 0) = g (J + 2) := by
      by_cases hJ2lt : J + 2 < 3 * n + 1
      · rw [Finset.sum_eq_single ⟨J + 2, hJ2lt⟩]
        · simp
        · intro J' _ hne; have : J'.1 ≠ J + 2 := fun h => hne (Fin.ext h); simp [this]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · have hinv : ¬ IsValidPair3 n (J + 2) a := by unfold IsValidPair3; omega
        have hg0 : g (J + 2) = 0 := by
          dsimp only [g]; rw [proj3Opt_eq_zero_of_not_valid hinv]; unfold T3Sand; simp
        rw [hg0]
        exact Finset.sum_eq_zero (fun J' _ => by
          have : J'.1 ≠ J + 2 := by omega
          simp [this])
    have hs3 : (∑ J' : Fin (3 * n + 1), if ¬ J < 2 ∧ J'.1 = J - 2 then g (J - 2) else 0) =
        if J < 2 then 0 else g (J - 2) := by
      by_cases hlt2 : J < 2
      · simp [hlt2]
      · rw [if_neg hlt2, Finset.sum_eq_single ⟨J - 2, by omega⟩]
        · simp [hlt2]
        · intro J' _ hne; have : J'.1 ≠ J - 2 := fun h => hne (Fin.ext h); simp [this]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [hs1, hs2, hs3]
    dsimp only [g]
    have hdiag : proj3Opt n J a * T3Sand n (proj3Opt n J a) * proj3Opt n J a =
        gammaDiag n J a a • proj3Opt n J a := by
      simpa [E3_diag] using proj3Opt_T3Sand_E3_diag n J a a
    rw [hdiag, smul_smul]
  -- Solve the `2 × 2` linear system for `(X_up, X_dn)` on `proj3Opt n J a` for any `J`!
  have hsys : ∀ J : ℕ,
      proj3Opt n J a * T3Sand n (proj3Opt n (J + 2) a) * proj3Opt n J a =
        (gammaDnR n J a : ℂ) • proj3Opt n J a ∧
      (2 ≤ J → proj3Opt n J a * T3Sand n (proj3Opt n (J - 2) a) * proj3Opt n J a =
        (gammaUpR n (J - 2) a : ℂ) • proj3Opt n J a) := by
    intro J
    by_cases hv : IsValidPair3 n J a
    · have h1 := hdecomp J hv (fun _ => 1) 1 (fun _ _ => by simp)
      have hS := hdecomp J hv (fun J' => ((J' * (J' + 2) : ℕ) : ℂ) / 4) (S123 n).casimir
        (fun J' b => S123_casimir_mul_proj3Opt n J' b)
      have hLHS1 : proj3Opt n J a * ((T3 n).x * 1 * (T3 n).x + (T3 n).y * 1 * (T3 n).y +
          (T3 n).z * 1 * (T3 n).z) * proj3Opt n J a =
          (((n * (n + 2) : ℕ) : ℂ) / 4) • proj3Opt n J a := by
        simp only [Matrix.mul_one]
        change proj3Opt n J a * (T3 n).casimir * proj3Opt n J a = _
        rw [T3_casimir, mul_smul_comm, smul_mul_assoc, Matrix.mul_one, proj3Opt_mul_self]
      have hLHSS : proj3Opt n J a * ((T3 n).x * (S123 n).casimir * (T3 n).x +
          (T3 n).y * (S123 n).casimir * (T3 n).y + (T3 n).z * (S123 n).casimir * (T3 n).z) * proj3Opt n J a =
          ((((J * (J + 2) : ℕ) : ℂ) / 4) * (((n * (n + 2) : ℕ) : ℂ) / 4) -
            ((((J * (J + 2) : ℕ) : ℂ) / 4) - ((a * (a + 1) : ℕ) : ℂ) - (((n * (n + 2) : ℕ) : ℂ) / 4))) •
            proj3Opt n J a := by
        have hcomm_sum := Su2Triple.sum_B_comm_casimir_add hS12_T3
        dsimp only at hcomm_sum
        change (T3 n).x * ((S123 n).casimir * (T3 n).x - (T3 n).x * (S123 n).casimir) +
            (T3 n).y * ((S123 n).casimir * (T3 n).y - (T3 n).y * (S123 n).casimir) +
            (T3 n).z * ((S123 n).casimir * (T3 n).z - (T3 n).z * (S123 n).casimir) =
            (-2 : ℂ) • (S12 n).dot (T3 n) at hcomm_sum
        have heq_op : (T3 n).x * (S123 n).casimir * (T3 n).x +
            (T3 n).y * (S123 n).casimir * (T3 n).y + (T3 n).z * (S123 n).casimir * (T3 n).z =
            (T3 n).casimir * (S123 n).casimir + (-2 : ℂ) • (S12 n).dot (T3 n) := by
          rw [← hcomm_sum]; unfold Su2Triple.casimir
          simp only [Matrix.mul_sub, Matrix.add_mul, Matrix.mul_assoc]; abel
        have h2dot : (-2 : ℂ) • (S12 n).dot (T3 n) =
            (S12 n).casimir + (T3 n).casimir - (S123 n).casimir := by
          have hc : (S123 n).casimir = (S12 n).casimir + (T3 n).casimir + (2 : ℂ) • (S12 n).dot (T3 n) :=
            hS12_T3.casimir_add
          rw [hc]; module
        rw [heq_op, h2dot, T3_casimir]
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
          mul_smul_comm, smul_mul_assoc, Matrix.one_mul, Matrix.mul_one,
          proj3Opt_mul_S123_casimir, proj3Opt_mul_S12_casimir, proj3Opt_mul_self]
        module
      rw [hLHS1] at h1
      rw [hLHSS] at hS
      simp only [one_mul, one_smul] at h1
      set Xup := proj3Opt n J a * T3Sand n (proj3Opt n (J + 2) a) * proj3Opt n J a
      set Xdn := proj3Opt n J a * T3Sand n (proj3Opt n (J - 2) a) * proj3Opt n J a
      set c0 : ℂ := ((n * (n + 2) : ℕ) : ℂ) / 4
      set la : ℂ := ((a * (a + 1) : ℕ) : ℂ)
      set lJ : ℂ := ((J * (J + 2) : ℕ) : ℂ) / 4
      set lUp : ℂ := (((J + 2) * (J + 4) : ℕ) : ℂ) / 4
      by_cases hlt2 : J < 2
      · -- `J = 0` or `J = 1`: `if J < 2` vanishes, so `h1` alone immediately gives `Xup`!
        rw [if_pos hlt2, add_zero] at h1
        have hXup : Xup = (c0 - gammaDiag n J a a) • proj3Opt n J a := by
          have : Xup = c0 • proj3Opt n J a - gammaDiag n J a a • proj3Opt n J a := by
            rw [h1]; abel
          rw [this, sub_smul]
        have halg : c0 - gammaDiag n J a a = (gammaDnR n J a : ℂ) := by
          have hJ_cases : J = 0 ∨ J = 1 := by omega
          rcases hJ_cases with rfl | rfl
          · have h2an : 2 * a = n := by rcases hv with ⟨_, _, h1', h2', _⟩; omega
            unfold c0 gammaDiag gammaDnR
            have h2anc : (n : ℂ) = 2 * (a : ℂ) := by exact_mod_cast h2an.symm
            simp only [↓reduceIte, sub_zero]
            push_cast; rw [h2anc]; ring
          · have hcases : 2 * a = n + 1 ∨ 2 * a + 1 = n := by rcases hv with ⟨_, _, h1', h2', _⟩; omega
            rcases hcases with h2a | h2a
            · unfold c0 gammaDiag gammaDnR
              simp only [one_ne_zero, ↓reduceIte]
              have hcast : (n : ℂ) = 2 * (a : ℂ) - 1 := by
                have : (2 * a : ℂ) = (n : ℂ) + 1 := by exact_mod_cast h2a
                linear_combination -this
              push_cast; rw [hcast]; ring
            · unfold c0 gammaDiag gammaDnR
              simp only [one_ne_zero, ↓reduceIte]
              have hcast : (n : ℂ) = 2 * (a : ℂ) + 1 := by exact_mod_cast h2a.symm
              push_cast; rw [hcast]; ring
        refine ⟨by rw [hXup, halg], fun hge => (by omega)⟩
      · rw [if_neg hlt2] at h1 hS
        have hsub2 : J - 2 + 2 = J := by omega
        rw [hsub2] at hS
        set lDn : ℂ := (((J - 2) * J : ℕ) : ℂ) / 4
        have hJsub : ((J - 2 : ℕ) : ℂ) = (J : ℂ) - 2 := by exact_mod_cast Nat.cast_sub (by omega : 2 ≤ J)
        have hdet_ne : lUp - lDn ≠ 0 := by
          have : lUp - lDn = ((2 * (J + 1) : ℕ) : ℂ) := by
            dsimp only [lUp, lDn]; push_cast; rw [hJsub]; ring
          rw [this]; exact_mod_cast (show 2 * (J + 1) ≠ 0 by omega)
        have hXup_eq : (lUp - lDn) • Xup =
            ((lJ * c0 - (lJ - la - c0)) - lDn * c0 - (lJ - lDn) * gammaDiag n J a a) • proj3Opt n J a := by
          have hcomb : (lUp - lDn) • Xup =
              ((lJ * gammaDiag n J a a) • proj3Opt n J a + lUp • Xup + lDn • Xdn) -
              lDn • (gammaDiag n J a a • proj3Opt n J a + Xup + Xdn) -
              ((lJ - lDn) * gammaDiag n J a a) • proj3Opt n J a := by module
          rw [hcomb, ← h1, ← hS]; module
        have hXdn_eq : (lUp - lDn) • Xdn =
            (lUp * c0 - (lJ * c0 - (lJ - la - c0)) - (lUp - lJ) * gammaDiag n J a a) • proj3Opt n J a := by
          have hcomb : (lUp - lDn) • Xdn =
              lUp • (gammaDiag n J a a • proj3Opt n J a + Xup + Xdn) -
              ((lJ * gammaDiag n J a a) • proj3Opt n J a + lUp • Xup + lDn • Xdn) -
              ((lUp - lJ) * gammaDiag n J a a) • proj3Opt n J a := by module
          rw [hcomb, ← h1, ← hS]; module
        have hJne0 : J ≠ 0 := by omega
        have hJne : ((J * (J + 2) : ℕ) : ℂ) ≠ 0 := by
          have hpos : 0 < J * (J + 2) := Nat.mul_pos (by omega) (by omega)
          exact_mod_cast hpos.ne'
        have hJ1ne : ((J : ℂ) + 1) ≠ 0 := by
          have : (J : ℂ) + 1 = ((J + 1 : ℕ) : ℂ) := by push_cast; rfl
          rw [this]; exact_mod_cast (Nat.succ_ne_zero J)
        have hJ2ne : ((J : ℂ) + 2) ≠ 0 := by
          have : (J : ℂ) + 2 = ((J + 2 : ℕ) : ℂ) := by push_cast; rfl
          rw [this]; exact_mod_cast (by omega : J + 2 ≠ 0)
        have hJne_c : (J : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hJne0
        have halg_up : (lJ * c0 - (lJ - la - c0)) - lDn * c0 - (lJ - lDn) * gammaDiag n J a a =
            (lUp - lDn) * (gammaDnR n J a : ℂ) := by
          unfold lJ lUp lDn c0 la gammaDiag gammaDnR
          rw [if_neg hJne0]
          push_cast; rw [hJsub]
          field_simp [hJne, hJ1ne, hJ2ne, hJne_c]
          ring
        have halg_dn : lUp * c0 - (lJ * c0 - (lJ - la - c0)) - (lUp - lJ) * gammaDiag n J a a =
            (lUp - lDn) * (gammaUpR n (J - 2) a : ℂ) := by
          unfold lJ lUp lDn c0 la gammaDiag gammaUpR
          rw [if_neg hJne0]
          push_cast; rw [hJsub]
          have hJ_2_2 : (J : ℂ) - 2 + 2 = (J : ℂ) := by ring
          have hJ_2_3 : (J : ℂ) - 2 + 3 = (J : ℂ) + 1 := by ring
          rw [hJ_2_2, hJ_2_3]
          field_simp [hJne, hJ1ne, hJ2ne, hJne_c]
          ring
        rw [halg_up] at hXup_eq
        rw [halg_dn] at hXdn_eq
        refine ⟨?_, fun _ => ?_⟩
        · calc Xup = (lUp - lDn)⁻¹ • ((lUp - lDn) • Xup) := by rw [smul_smul, inv_mul_cancel₀ hdet_ne, one_smul]
            _ = (lUp - lDn)⁻¹ • (((lUp - lDn) * (gammaDnR n J a : ℂ)) • proj3Opt n J a) := by rw [hXup_eq]
            _ = (gammaDnR n J a : ℂ) • proj3Opt n J a := by rw [smul_smul, inv_mul_cancel_left₀ hdet_ne]
        · calc Xdn = (lUp - lDn)⁻¹ • ((lUp - lDn) • Xdn) := by rw [smul_smul, inv_mul_cancel₀ hdet_ne, one_smul]
            _ = (lUp - lDn)⁻¹ • (((lUp - lDn) * (gammaUpR n (J - 2) a : ℂ)) • proj3Opt n J a) := by rw [hXdn_eq]
            _ = (gammaUpR n (J - 2) a : ℂ) • proj3Opt n J a := by rw [smul_smul, inv_mul_cancel_left₀ hdet_ne]
    · rw [proj3Opt_eq_zero_of_not_valid hv]; simp
  refine ⟨(hsys J2).1, ?_⟩
  have h := (hsys (J2 + 2)).2 (by omega)
  simpa only [Nat.add_sub_cancel] using h

end PIQEC.Lower.ThreeCopy

