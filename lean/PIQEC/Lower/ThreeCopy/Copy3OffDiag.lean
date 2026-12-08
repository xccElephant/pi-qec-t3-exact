import PIQEC.Lower.ThreeCopy.Copy3Casimir

/-!
# Off-Diagonal Copy-3 Adjoint Casimir Action `L3Op_E3`

Completes the exact tridiagonal action of `L3Op n` on the `S₂₃²`-aligned matrix units `E3 n J2 a b`
for all `(a, b)`:
1. `T3Sand_comm_S123`: `T3Sand n X` commutes with `S123.{x,y,z}` whenever `X` does.
2. `T3_intertwine_E3`: Highest-weight ladder intertwining gives a multiplicative scalar `ρ_{a,b}(J2)`
   with `X_α(a) * E3(J2, a, b) = ρ_{a,b}(J2) • E3(J2+2, a, b) * X_α(b)`.
3. `gammaUpAB_step`: Downward induction from `J2 = 2*a + n` via `sum_sandwich_casimir_add` (`Theorem A3`)
   fixes both magnitude and positive sign for `b = a + 1`:
   `gammaUpAB n J2 a (a+1) = √(gammaUpR n J2 a * gammaUpR n J2 (a+1))`.
4. `L3Op_E3`: Telescoping `ρ_{a,b}` extends the exact tridiagonal formula to all `(a, b)`.
-/

namespace PIQEC.Lower.ThreeCopy

open Matrix PIQEC.Lower

/-! ### Step 1: `T3Sand n X` Commutes with `S123.{x,y,z}` -/

private lemma comm_T3Sand_aux {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S Tx Ty Tz X : Matrix ι ι ℂ)
    (hSX : S * X = X * S)
    (h1 : S * Tx - Tx * S = Complex.I • Ty)
    (h2 : S * Ty - Ty * S = -(Complex.I • Tx))
    (h3 : S * Tz = Tz * S) :
    (Tx * X * Tx + Ty * X * Ty + Tz * X * Tz) * S =
    S * (Tx * X * Tx + Ty * X * Ty + Tz * X * Tz) := by
  have hcomm_term : ∀ (A B : Matrix ι ι ℂ), S * A - A * S = B →
      S * (A * X * A) - (A * X * A) * S = B * X * A + A * X * B := by
    intro A B hAB
    have hL : S * (A * X * A) - A * S * X * A = B * X * A := by
      rw [← hAB]; simp only [Matrix.sub_mul, Matrix.mul_assoc]
    have hR : A * X * (S * A) - (A * X * A) * S = A * X * B := by
      rw [← hAB]; simp only [Matrix.mul_sub, Matrix.mul_assoc]
    have hmid : A * S * X * A = A * X * (S * A) := by
      calc A * S * X * A = A * (S * X) * A := by simp only [Matrix.mul_assoc]
        _ = A * (X * S) * A := by rw [hSX]
        _ = A * X * (S * A) := by simp only [Matrix.mul_assoc]
    calc S * (A * X * A) - (A * X * A) * S
        = (S * (A * X * A) - A * S * X * A) + (A * X * (S * A) - (A * X * A) * S) := by
            rw [hmid]; abel
      _ = B * X * A + A * X * B := by rw [hL, hR]
  have hz : S * (Tz * X * Tz) - (Tz * X * Tz) * S = 0 := by
    calc S * (Tz * X * Tz) - (Tz * X * Tz) * S
        = (S * Tz) * X * Tz - Tz * X * (Tz * S) := by simp only [Matrix.mul_assoc]
      _ = (Tz * S) * X * Tz - Tz * X * (S * Tz) := by rw [h3]
      _ = Tz * (S * X) * Tz - Tz * (X * S) * Tz := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hSX, sub_self]
  symm; apply sub_eq_zero.mp
  calc S * (Tx * X * Tx + Ty * X * Ty + Tz * X * Tz) -
        (Tx * X * Tx + Ty * X * Ty + Tz * X * Tz) * S
      = (S * (Tx * X * Tx) - (Tx * X * Tx) * S) +
        (S * (Ty * X * Ty) - (Ty * X * Ty) * S) +
        (S * (Tz * X * Tz) - (Tz * X * Tz) * S) := by
          simp only [Matrix.mul_add, Matrix.add_mul]; abel
    _ = ((Complex.I • Ty) * X * Tx + Tx * X * (Complex.I • Ty)) +
        ((-(Complex.I • Tx)) * X * Ty + Ty * X * (-(Complex.I • Tx))) + 0 := by
          rw [hcomm_term _ _ h1, hcomm_term _ _ h2, hz]
    _ = 0 := by
          simp only [smul_mul_assoc, mul_smul_comm, Matrix.neg_mul, Matrix.mul_neg, add_zero]
          abel

lemma T3Sand_comm_S123 {n : ℕ} {X : Matrix (Idx3 n) (Idx3 n) ℂ}
    (hXx : X * (S123 n).x = (S123 n).x * X)
    (hXy : X * (S123 n).y = (S123 n).y * X)
    (hXz : X * (S123 n).z = (S123 n).z * X) :
    T3Sand n X * (S123 n).x = (S123 n).x * T3Sand n X ∧
    T3Sand n X * (S123 n).y = (S123 n).y * T3Sand n X ∧
    T3Sand n X * (S123 n).z = (S123 n).z * T3Sand n X := by
  have hS12_T3 : (S12 n).Commutes (T3 n) := (comm_T1_T2 n).add_left (comm_T1_T3 n) (comm_T2_T3 n)
  have hadd : ∀ (A B C : Matrix (Idx3 n) (Idx3 n) ℂ),
      A * C = C * A → (A + B) * C - C * (A + B) = B * C - C * B := by
    intro A B C hAC
    calc (A + B) * C - C * (A + B) = (A * C - C * A) + (B * C - C * B) := by
            simp only [Matrix.add_mul, Matrix.mul_add]; abel
      _ = B * C - C * B := by rw [hAC, sub_self, zero_add]
  have hzx : (S123 n).z * (T3 n).x - (T3 n).x * (S123 n).z = Complex.I • (T3 n).y := by
    rw [show (S123 n).z = (S12 n).z + (T3 n).z from rfl, hadd _ _ _ hS12_T3.zx, (T3 n).comm_zx]
  have hzy : (S123 n).z * (T3 n).y - (T3 n).y * (S123 n).z = -(Complex.I • (T3 n).x) := by
    rw [show (S123 n).z = (S12 n).z + (T3 n).z from rfl, hadd _ _ _ hS12_T3.zy]
    calc (T3 n).z * (T3 n).y - (T3 n).y * (T3 n).z = -((T3 n).y * (T3 n).z - (T3 n).z * (T3 n).y) := by abel
      _ = -(Complex.I • (T3 n).x) := by rw [(T3 n).comm_yz]
  have hzz : (S123 n).z * (T3 n).z = (T3 n).z * (S123 n).z := by
    rw [show (S123 n).z = (S12 n).z + (T3 n).z from rfl, Matrix.add_mul, Matrix.mul_add, hS12_T3.zz]
  have hxy : (S123 n).x * (T3 n).y - (T3 n).y * (S123 n).x = Complex.I • (T3 n).z := by
    rw [show (S123 n).x = (S12 n).x + (T3 n).x from rfl, hadd _ _ _ hS12_T3.xy, (T3 n).comm_xy]
  have hxz : (S123 n).x * (T3 n).z - (T3 n).z * (S123 n).x = -(Complex.I • (T3 n).y) := by
    rw [show (S123 n).x = (S12 n).x + (T3 n).x from rfl, hadd _ _ _ hS12_T3.xz]
    calc (T3 n).x * (T3 n).z - (T3 n).z * (T3 n).x = -((T3 n).z * (T3 n).x - (T3 n).x * (T3 n).z) := by abel
      _ = -(Complex.I • (T3 n).y) := by rw [(T3 n).comm_zx]
  have hxx : (S123 n).x * (T3 n).x = (T3 n).x * (S123 n).x := by
    rw [show (S123 n).x = (S12 n).x + (T3 n).x from rfl, Matrix.add_mul, Matrix.mul_add, hS12_T3.xx]
  have hyz : (S123 n).y * (T3 n).z - (T3 n).z * (S123 n).y = Complex.I • (T3 n).x := by
    rw [show (S123 n).y = (S12 n).y + (T3 n).y from rfl, hadd _ _ _ hS12_T3.yz, (T3 n).comm_yz]
  have hyx : (S123 n).y * (T3 n).x - (T3 n).x * (S123 n).y = -(Complex.I • (T3 n).z) := by
    rw [show (S123 n).y = (S12 n).y + (T3 n).y from rfl, hadd _ _ _ hS12_T3.yx]
    calc (T3 n).y * (T3 n).x - (T3 n).x * (T3 n).y = -((T3 n).x * (T3 n).y - (T3 n).y * (T3 n).x) := by abel
      _ = -(Complex.I • (T3 n).z) := by rw [(T3 n).comm_xy]
  have hyy : (S123 n).y * (T3 n).y = (T3 n).y * (S123 n).y := by
    rw [show (S123 n).y = (S12 n).y + (T3 n).y from rfl, Matrix.add_mul, Matrix.mul_add, hS12_T3.yy]
  refine ⟨?_, ?_, ?_⟩
  · have h := comm_T3Sand_aux (S123 n).x (T3 n).y (T3 n).z (T3 n).x X hXx.symm hxy hxz hxx
    have hre : T3Sand n X = (T3 n).y * X * (T3 n).y + (T3 n).z * X * (T3 n).z + (T3 n).x * X * (T3 n).x := by
      unfold T3Sand; abel
    rw [hre]; exact h
  · have h := comm_T3Sand_aux (S123 n).y (T3 n).z (T3 n).x (T3 n).y X hXy.symm hyz hyx hyy
    have hre : T3Sand n X = (T3 n).z * X * (T3 n).z + (T3 n).x * X * (T3 n).x + (T3 n).y * X * (T3 n).y := by
      unfold T3Sand; abel
    rw [hre]; exact h
  · exact comm_T3Sand_aux (S123 n).z (T3 n).x (T3 n).y (T3 n).z X hXz.symm hzx hzy hzz

/-! ### Step 2: Highest-Weight Ladder Intertwining for `T3.{x,y,z}` and `E3` -/

/-- Copy-3 raising and lowering operators `T3p`, `T3m`. -/
noncomputable def T3p (n : ℕ) : Matrix (Idx3 n) (Idx3 n) ℂ := kron2 1 (dickeJp n)
noncomputable def T3m (n : ℕ) : Matrix (Idx3 n) (Idx3 n) ℂ := kron2 1 (dickeJm n)

lemma T3_x_eq (n : ℕ) : (T3 n).x = ((1 : ℂ) / 2) • (T3p n + T3m n) := by
  change kron2 1 (dickeJx n) = _; unfold dickeJx T3p T3m
  rw [kron2_smul_right, kron2_add_right]

lemma T3_y_eq (n : ℕ) : (T3 n).y = (-Complex.I / 2) • (T3p n - T3m n) := by
  change kron2 1 (dickeJy n) = _; unfold dickeJy T3p T3m
  rw [kron2_smul_right, kron2_sub_right]

lemma comm_S123z_T3p (n : ℕ) : (S123 n).z * T3p n - T3p n * (S123 n).z = T3p n := by
  rw [S123_z_eq]; unfold T3p
  simp only [Matrix.add_mul, Matrix.mul_add, kron2_mul, Matrix.mul_one, Matrix.one_mul]
  calc kron2 (Sz n) (dickeJp n) + kron2 1 (dickeJz n * dickeJp n) -
        (kron2 (Sz n) (dickeJp n) + kron2 1 (dickeJp n * dickeJz n))
      = kron2 1 (dickeJz n * dickeJp n - dickeJp n * dickeJz n) := by rw [kron2_sub_right]; abel
    _ = kron2 1 (dickeJp n) := by rw [comm_dickeJz_dickeJp]

lemma comm_S123z_T3m (n : ℕ) : (S123 n).z * T3m n - T3m n * (S123 n).z = -T3m n := by
  rw [S123_z_eq]; unfold T3m
  simp only [Matrix.add_mul, Matrix.mul_add, kron2_mul, Matrix.mul_one, Matrix.one_mul]
  calc kron2 (Sz n) (dickeJm n) + kron2 1 (dickeJz n * dickeJm n) -
        (kron2 (Sz n) (dickeJm n) + kron2 1 (dickeJm n * dickeJz n))
      = kron2 1 (dickeJz n * dickeJm n - dickeJm n * dickeJz n) := by rw [kron2_sub_right]; abel
    _ = -kron2 1 (dickeJm n) := by rw [comm_dickeJz_dickeJm, ← neg_one_smul ℂ (dickeJm n),
          kron2_smul_right, neg_one_smul]

lemma comm_S123z_T3z (n : ℕ) : (S123 n).z * (T3 n).z = (T3 n).z * (S123 n).z := by
  rw [S123_z_eq]
  change (kron2 (Sz n) 1 + kron2 1 (dickeJz n)) * kron2 1 (dickeJz n) =
    kron2 1 (dickeJz n) * (kron2 (Sz n) 1 + kron2 1 (dickeJz n))
  simp only [Matrix.add_mul, Matrix.mul_add, kron2_mul, Matrix.mul_one, Matrix.one_mul]

lemma comm_S123m_T3p (n : ℕ) : S123m n * T3p n - T3p n * S123m n = (-2 : ℂ) • (T3 n).z := by
  unfold S123m T3p
  simp only [Matrix.add_mul, Matrix.mul_add, kron2_mul, Matrix.mul_one, Matrix.one_mul]
  have h1 : dickeJm n * dickeJp n - dickeJp n * dickeJm n = (-2 : ℂ) • dickeJz n := by
    calc dickeJm n * dickeJp n - dickeJp n * dickeJm n
        = -(dickeJp n * dickeJm n - dickeJm n * dickeJp n) := by abel
      _ = (-2 : ℂ) • dickeJz n := by rw [comm_dickeJp_dickeJm, neg_smul]
  calc kron2 (Sm n) (dickeJp n) + kron2 1 (dickeJm n * dickeJp n) -
        (kron2 (Sm n) (dickeJp n) + kron2 1 (dickeJp n * dickeJm n))
      = kron2 1 (dickeJm n * dickeJp n - dickeJp n * dickeJm n) := by rw [kron2_sub_right]; abel
    _ = (-2 : ℂ) • kron2 1 (dickeJz n) := by rw [h1, kron2_smul_right]

lemma comm_S123m_T3z (n : ℕ) : S123m n * (T3 n).z - (T3 n).z * S123m n = T3m n := by
  unfold S123m T3m
  change (kron2 (Sm n) 1 + kron2 1 (dickeJm n)) * kron2 1 (dickeJz n) -
    kron2 1 (dickeJz n) * (kron2 (Sm n) 1 + kron2 1 (dickeJm n)) = _
  simp only [Matrix.add_mul, Matrix.mul_add, kron2_mul, Matrix.mul_one, Matrix.one_mul]
  have h1 : dickeJm n * dickeJz n - dickeJz n * dickeJm n = dickeJm n := by
    calc dickeJm n * dickeJz n - dickeJz n * dickeJm n
        = -(dickeJz n * dickeJm n - dickeJm n * dickeJz n) := by abel
      _ = dickeJm n := by rw [comm_dickeJz_dickeJm, neg_neg]
  calc kron2 (Sm n) (dickeJz n) + kron2 1 (dickeJm n * dickeJz n) -
        (kron2 (Sm n) (dickeJz n) + kron2 1 (dickeJz n * dickeJm n))
      = kron2 1 (dickeJm n * dickeJz n - dickeJz n * dickeJm n) := by rw [kron2_sub_right]; abel
    _ = kron2 1 (dickeJm n) := by rw [h1]

lemma comm_S123m_T3m (n : ℕ) : S123m n * T3m n = T3m n * S123m n := by
  unfold S123m T3m
  simp only [Matrix.add_mul, Matrix.mul_add, kron2_mul, Matrix.mul_one, Matrix.one_mul]

lemma comm_S123p_T3z (n : ℕ) : S123p n * (T3 n).z - (T3 n).z * S123p n = -T3p n := by
  unfold S123p T3p
  change (kron2 (Sp n) 1 + kron2 1 (dickeJp n)) * kron2 1 (dickeJz n) -
    kron2 1 (dickeJz n) * (kron2 (Sp n) 1 + kron2 1 (dickeJp n)) = _
  simp only [Matrix.add_mul, Matrix.mul_add, kron2_mul, Matrix.mul_one, Matrix.one_mul]
  have h1 : dickeJp n * dickeJz n - dickeJz n * dickeJp n = -dickeJp n := by
    calc dickeJp n * dickeJz n - dickeJz n * dickeJp n
        = -(dickeJz n * dickeJp n - dickeJp n * dickeJz n) := by abel
      _ = -dickeJp n := by rw [comm_dickeJz_dickeJp]
  calc kron2 (Sp n) (dickeJz n) + kron2 1 (dickeJp n * dickeJz n) -
        (kron2 (Sp n) (dickeJz n) + kron2 1 (dickeJz n * dickeJp n))
      = kron2 1 (dickeJp n * dickeJz n - dickeJz n * dickeJp n) := by rw [kron2_sub_right]; abel
    _ = -kron2 1 (dickeJp n) := by rw [h1, ← neg_one_smul ℂ (dickeJp n), kron2_smul_right, neg_one_smul]

lemma comm_S123p_T3m (n : ℕ) : S123p n * T3m n - T3m n * S123p n = (2 : ℂ) • (T3 n).z := by
  unfold S123p T3m
  simp only [Matrix.add_mul, Matrix.mul_add, kron2_mul, Matrix.mul_one, Matrix.one_mul]
  calc kron2 (Sp n) (dickeJm n) + kron2 1 (dickeJp n * dickeJm n) -
        (kron2 (Sp n) (dickeJm n) + kron2 1 (dickeJm n * dickeJp n))
      = kron2 1 (dickeJp n * dickeJm n - dickeJm n * dickeJp n) := by rw [kron2_sub_right]; abel
    _ = (2 : ℂ) • kron2 1 (dickeJz n) := by rw [comm_dickeJp_dickeJm, kron2_smul_right]

/-- Any vector in `range(proj3Opt n J2 a)` with `S123.z`-eigenvalue `(J2/2 - k)` is a scalar multiple
of `ladderVec3 n J2 a k`. -/
lemma eq_smul_ladderVec3_of_proj3Opt_z {n J2 a : ℕ} (h : IsValidPair3 n J2 a)
    (k : Fin (J2 + 1)) (v : Idx3 n → ℂ)
    (hP : (proj3Opt n J2 a).mulVec v = v)
    (hz : ((S123 n).z).mulVec v = ((J2 : ℂ) / 2 - (k.1 : ℂ)) • v) :
    ∃ c : ℂ, v = c • ladderVec3 n J2 ⟨a, (validPair3_bounds h).2⟩ k.1 := by
  let s : Sector3 n := ⟨(⟨J2, (validPair3_bounds h).1⟩, ⟨a, (validPair3_bounds h).2⟩), h⟩
  have hP' : (proj3 n s).mulVec v = v := by
    have : proj3Opt n J2 a = proj3 n s := by unfold proj3Opt; rw [dif_pos h]
    rwa [← this]
  have hrep := ((ladderBasis3 n).sum_repr v).symm
  refine ⟨(ladderBasis3 n).repr v ⟨s, k⟩, ?_⟩
  have hcoeff0 : ∀ j : LadderIdx3 n, j ≠ ⟨s, k⟩ → (ladderBasis3 n).repr v j = 0 := by
    intro j hne
    have horth : vecInner (ladderVec3 n j.1.1.1.1 j.1.1.2 j.2.1) v = 0 := by
      by_cases hjs : j.1 ≠ s
      · rw [← hP', vecInner_mulVec, proj3_conjTranspose, proj3_mulVec_ladderVec3, if_neg (Ne.symm hjs)]
        unfold vecInner; simp
      · push Not at hjs
        have hjk : j.2.1 ≠ k.1 := by
          intro heq
          rcases j with ⟨sj, rj⟩; dsimp only at hjs heq; subst hjs
          exact hne (by congr 1; exact Fin.ext heq)
        have hsym := vecInner_mulVec ((S123 n).z) (ladderVec3 n j.1.1.1.1 j.1.1.2 j.2.1) v
        rw [S123_z_conjTranspose, S123z_mulVec_ladderVec3 j.1.2, hz] at hsym
        have hL : vecInner ((((j.1.1.1.1 : ℂ) / 2 - (j.2.1 : ℂ))) •
              ladderVec3 n j.1.1.1.1 j.1.1.2 j.2.1) v =
            ((j.1.1.1.1 : ℂ) / 2 - (j.2.1 : ℂ)) * vecInner (ladderVec3 n j.1.1.1.1 j.1.1.2 j.2.1) v := by
          unfold vecInner; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by simp [mul_assoc])
        have hR : vecInner (ladderVec3 n j.1.1.1.1 j.1.1.2 j.2.1) ((((J2 : ℂ) / 2 - (k.1 : ℂ))) • v) =
            ((J2 : ℂ) / 2 - (k.1 : ℂ)) * vecInner (ladderVec3 n j.1.1.1.1 j.1.1.2 j.2.1) v := by
          unfold vecInner; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by simp; ring)
        rw [hL, hR] at hsym
        have hJeq : (j.1.1.1.1 : ℂ) = (J2 : ℂ) := by rw [hjs]
        have hdiff : ((j.1.1.1.1 : ℂ) / 2 - (j.2.1 : ℂ)) - ((J2 : ℂ) / 2 - (k.1 : ℂ)) ≠ 0 := by
          rw [hJeq]; intro hc
          have : (j.2.1 : ℂ) = (k.1 : ℂ) := by linear_combination -hc
          exact hjk (Nat.cast_injective this)
        exact (mul_eq_zero.mp (by linear_combination -hsym)).resolve_left hdiff
    conv_lhs at horth => rw [hrep]
    have hexp : vecInner (ladderVec3 n j.1.1.1.1 j.1.1.2 j.2.1)
        (∑ m : LadderIdx3 n, (ladderBasis3 n).repr v m • ladderBasis3 n m) =
        (ladderBasis3 n).repr v j *
          vecInner (ladderVec3 n j.1.1.1.1 j.1.1.2 j.2.1) (ladderVec3 n j.1.1.1.1 j.1.1.2 j.2.1) := by
      unfold vecInner
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ladderBasis3_apply]
      rw [Finset.sum_comm, Finset.sum_eq_single j]
      · exact Finset.sum_congr rfl (fun _ _ => by ring)
      · intro m _ hnem
        have : ∑ x : Idx3 n, star (ladderVec3 n j.1.1.1.1 j.1.1.2 j.2.1 x) *
            ((ladderBasis3 n).repr v m * ladderVec3 n m.1.1.1.1 m.1.1.2 m.2.1 x) =
            (ladderBasis3 n).repr v m *
              vecInner (ladderVec3 n j.1.1.1.1 j.1.1.2 j.2.1) (ladderVec3 n m.1.1.1.1 m.1.1.2 m.2.1) := by
          unfold vecInner; rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
        rw [this, ladderVec3_orthogonal n j m (Ne.symm hnem), mul_zero]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [hexp] at horth
    exact (mul_eq_zero.mp horth).resolve_right
      (ladderVec3_norm_sq_ne_zero j.1.2 j.2.1 (Nat.lt_succ_iff.mp j.2.2))
  conv_lhs => rw [hrep]
  rw [Finset.sum_eq_single ⟨s, k⟩]
  · simp [ladderBasis3_apply, s]
  · intro j _ hne; rw [hcoeff0 j hne, zero_smul]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- Core 1D `Hom_{su(2)}(V_J, V_{J+1} ⊗ V_1)` vanishing lemma:
if `(Dp, Dz, Dm)` are spin-1 components mapping `proj3Opt n J2 b` into `proj3Opt n (J2+2) a`
and `Dp *ᵥ hwVec3 n J2 b = 0`, then `Dp = Dz = Dm = 0`! -/
lemma spin1_vanish_of_hw {n J2 a b : ℕ}
    (ha : IsValidPair3 n (J2 + 2) a) (hb : IsValidPair3 n J2 b)
    (Dp Dz Dm : Matrix (Idx3 n) (Idx3 n) ℂ)
    (hDp_P : proj3Opt n (J2 + 2) a * Dp * proj3Opt n J2 b = Dp)
    (hDz_P : proj3Opt n (J2 + 2) a * Dz * proj3Opt n J2 b = Dz)
    (hDm_P : proj3Opt n (J2 + 2) a * Dm * proj3Opt n J2 b = Dm)
    (hzm_z : (S123 n).z * Dz - Dz * (S123 n).z = 0)
    (hzm_m : (S123 n).z * Dm - Dm * (S123 n).z = -Dm)
    (hm_p : S123m n * Dp - Dp * S123m n = (-2 : ℂ) • Dz)
    (hm_z : S123m n * Dz - Dz * S123m n = Dm)
    (hm_m : S123m n * Dm = Dm * S123m n)
    (hp_z : S123p n * Dz - Dz * S123p n = -Dp)
    (hp_m : S123p n * Dm - Dm * S123p n = (2 : ℂ) • Dz)
    (hhw : Dp.mulVec (hwVec3 n J2 ⟨b, (validPair3_bounds hb).2⟩) = 0) :
    Dp = 0 ∧ Dz = 0 ∧ Dm = 0 := by
  let bF : Fin (n + 1) := ⟨b, (validPair3_bounds hb).2⟩
  let aF : Fin (n + 1) := ⟨a, (validPair3_bounds ha).2⟩
  -- First prove `Dz *ᵥ hwVec3 = 0`:
  have hDz_hw : Dz.mulVec (hwVec3 n J2 bF) = 0 := by
    have hP : (proj3Opt n (J2 + 2) a).mulVec (Dz.mulVec (hwVec3 n J2 bF)) = Dz.mulVec (hwVec3 n J2 bF) := by
      rw [Matrix.mulVec_mulVec]; conv_lhs => rw [← hDz_P]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, proj3Opt_mul_self, hDz_P]
    have hz : ((S123 n).z).mulVec (Dz.mulVec (hwVec3 n J2 bF)) =
        (((J2 + 2 : ℕ) : ℂ) / 2 - ((1 : ℕ) : ℂ)) • Dz.mulVec (hwVec3 n J2 bF) := by
      have hc : (S123 n).z * Dz = Dz * (S123 n).z := sub_eq_zero.mp hzm_z
      rw [Matrix.mulVec_mulVec, hc, ← Matrix.mulVec_mulVec, S123z_mulVec_hwVec3 hb, Matrix.mulVec_smul]
      congr 1; push_cast; ring
    obtain ⟨c, hc⟩ := eq_smul_ladderVec3_of_proj3Opt_z ha ⟨1, by omega⟩ _ hP hz
    have hSp0 : (S123p n).mulVec (Dz.mulVec (hwVec3 n J2 bF)) = 0 := by
      have hcomm : S123p n * Dz = Dz * S123p n - Dp := by
        calc S123p n * Dz = Dz * S123p n + (S123p n * Dz - Dz * S123p n) := by abel
          _ = Dz * S123p n - Dp := by rw [hp_z]; abel
      rw [Matrix.mulVec_mulVec, hcomm, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
        S123p_mulVec_hwVec3 hb, Matrix.mulVec_zero, hhw, sub_self]
    rw [hc, Matrix.mulVec_smul, S123p_mulVec_ladderVec3_succ ha 0, smul_smul] at hSp0
    have hne : (c * (((0 + 1 : ℕ) : ℂ) * (((J2 + 2 : ℕ) : ℂ) - ((0 : ℕ) : ℂ)))) = 0 :=
      (smul_eq_zero.mp hSp0).resolve_right (ladderVec3_ne_zero ha 0 (Nat.zero_le _))
    have hc0 : c = 0 := (mul_eq_zero.mp hne).resolve_right (by
      have h1 : (((0 + 1 : ℕ) : ℂ) * (((J2 + 2 : ℕ) : ℂ) - ((0 : ℕ) : ℂ))) = ((J2 + 2 : ℕ) : ℂ) := by
        push_cast; ring
      rw [h1]; exact_mod_cast (by omega : J2 + 2 ≠ 0))
    rw [hc, hc0, zero_smul]
  -- Next prove `Dm *ᵥ hwVec3 = 0`:
  have hDm_hw : Dm.mulVec (hwVec3 n J2 bF) = 0 := by
    have hP : (proj3Opt n (J2 + 2) a).mulVec (Dm.mulVec (hwVec3 n J2 bF)) = Dm.mulVec (hwVec3 n J2 bF) := by
      rw [Matrix.mulVec_mulVec]; conv_lhs => rw [← hDm_P]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, proj3Opt_mul_self, hDm_P]
    have hz : ((S123 n).z).mulVec (Dm.mulVec (hwVec3 n J2 bF)) =
        (((J2 + 2 : ℕ) : ℂ) / 2 - ((2 : ℕ) : ℂ)) • Dm.mulVec (hwVec3 n J2 bF) := by
      have hc : (S123 n).z * Dm = Dm * (S123 n).z - Dm := by
        calc (S123 n).z * Dm = Dm * (S123 n).z + ((S123 n).z * Dm - Dm * (S123 n).z) := by abel
          _ = Dm * (S123 n).z - Dm := by rw [hzm_m]; abel
      rw [Matrix.mulVec_mulVec, hc, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
        S123z_mulVec_hwVec3 hb, Matrix.mulVec_smul]
      funext p; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_ofNat]; ring
    obtain ⟨c, hc⟩ := eq_smul_ladderVec3_of_proj3Opt_z ha ⟨2, by omega⟩ _ hP hz
    have hSp0 : (S123p n).mulVec (Dm.mulVec (hwVec3 n J2 bF)) = 0 := by
      have hcomm : S123p n * Dm = Dm * S123p n + (2 : ℂ) • Dz := by
        calc S123p n * Dm = Dm * S123p n + (S123p n * Dm - Dm * S123p n) := by abel
          _ = _ := by rw [hp_m]
      rw [Matrix.mulVec_mulVec, hcomm, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
        S123p_mulVec_hwVec3 hb, Matrix.mulVec_zero, zero_add, Matrix.smul_mulVec, hDz_hw, smul_zero]
    rw [hc, Matrix.mulVec_smul, S123p_mulVec_ladderVec3_succ ha 1, smul_smul] at hSp0
    have hne : (c * (((1 + 1 : ℕ) : ℂ) * (((J2 + 2 : ℕ) : ℂ) - ((1 : ℕ) : ℂ)))) = 0 :=
      (smul_eq_zero.mp hSp0).resolve_right (ladderVec3_ne_zero ha 1 (by omega))
    have hc0 : c = 0 := (mul_eq_zero.mp hne).resolve_right (by
      have h1 : (((1 + 1 : ℕ) : ℂ) * (((J2 + 2 : ℕ) : ℂ) - ((1 : ℕ) : ℂ))) = ((2 * (J2 + 1) : ℕ) : ℂ) := by
        push_cast; ring
      rw [h1]; exact_mod_cast (by omega : 2 * (J2 + 1) ≠ 0))
    rw [hc, hc0, zero_smul]
  -- Now induct on `r` to kill `Dm`, `Dz`, `Dp` on EVERY `ladderVec3 n J2 bF r`:
  have hall_r : ∀ r : ℕ,
      Dp.mulVec (ladderVec3 n J2 bF r) = 0 ∧
      Dz.mulVec (ladderVec3 n J2 bF r) = 0 ∧
      Dm.mulVec (ladderVec3 n J2 bF r) = 0 := by
    intro r
    induction r with
    | zero => simpa [ladderVec3] using ⟨hhw, hDz_hw, hDm_hw⟩
    | succ r ih =>
      obtain ⟨ihp, ihz, ihm⟩ := ih
      have hstep : ladderVec3 n J2 bF (r + 1) = (S123m n).mulVec (ladderVec3 n J2 bF r) := by
        unfold ladderVec3; rw [pow_succ', ← Matrix.mulVec_mulVec]
      rw [hstep]
      refine ⟨?_, ?_, ?_⟩
      · have hc : Dp * S123m n = S123m n * Dp + (2 : ℂ) • Dz := by
          calc Dp * S123m n = S123m n * Dp - (S123m n * Dp - Dp * S123m n) := by abel
            _ = S123m n * Dp + (2 : ℂ) • Dz := by rw [hm_p]; module
        rw [Matrix.mulVec_mulVec, hc, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ihp,
          Matrix.mulVec_zero, zero_add, Matrix.smul_mulVec, ihz, smul_zero]
      · have hc : Dz * S123m n = S123m n * Dz - Dm := by
          calc Dz * S123m n = S123m n * Dz - (S123m n * Dz - Dz * S123m n) := by abel
            _ = S123m n * Dz - Dm := by rw [hm_z]
        rw [Matrix.mulVec_mulVec, hc, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ihz,
          Matrix.mulVec_zero, ihm, sub_self]
      · rw [Matrix.mulVec_mulVec, ← hm_m, ← Matrix.mulVec_mulVec, ihm, Matrix.mulVec_zero]
  -- Finish by `eq_of_mulVec_ladderVec3`: every sector ≠ `(J2, b)` is killed by `proj3Opt n J2 b`!
  have hfin : ∀ M : Matrix (Idx3 n) (Idx3 n) ℂ,
      proj3Opt n (J2 + 2) a * M * proj3Opt n J2 b = M →
      (∀ r : ℕ, M.mulVec (ladderVec3 n J2 bF r) = 0) → M = 0 := by
    intro M hMP hMr
    apply eq_of_mulVec_ladderVec3
    intro ⟨u, r⟩
    rw [Matrix.zero_mulVec]
    let sb : Sector3 n := ⟨(⟨J2, (validPair3_bounds hb).1⟩, bF), hb⟩
    by_cases hu : u = sb
    · subst hu; exact hMr r.1
    · rw [← hMP, ← Matrix.mulVec_mulVec]
      have hP0 : (proj3Opt n J2 b).mulVec (ladderVec3 n u.1.1.1 u.1.2 r.1) = 0 := by
        have : proj3Opt n J2 b = proj3 n sb := by unfold proj3Opt; rw [dif_pos hb]
        rw [this, proj3_mulVec_ladderVec3, if_neg (Ne.symm hu)]
      rw [hP0, Matrix.mulVec_zero]
  exact ⟨hfin Dp hDp_P (fun r => (hall_r r).1),
    hfin Dz hDz_P (fun r => (hall_r r).2.1),
    hfin Dm hDm_P (fun r => (hall_r r).2.2)⟩

/-- Scalar matrix element `gammaUpAB n J2 a b` of `T3Sand n (E3 n J2 a b)` in sector `(J2+2, a, b)`. -/
noncomputable def gammaUpAB (n J2 a b : ℕ) : ℂ :=
  (E3 n (J2 + 2) b a * T3Sand n (E3 n J2 a b)).trace / (((J2 + 3 : ℕ) : ℂ))

lemma proj3Opt_T3Sand_E3_up {n J2 a b : ℕ}
    (ha2 : IsValidPair3 n (J2 + 2) a) (hb2 : IsValidPair3 n (J2 + 2) b) :
    proj3Opt n (J2 + 2) a * T3Sand n (E3 n J2 a b) * proj3Opt n (J2 + 2) b =
    gammaUpAB n J2 a b • E3 n (J2 + 2) a b := by
  obtain ⟨hx, hy, hz⟩ := E3_comm_S123 n J2 a b
  obtain ⟨hsx, hsy, hsz⟩ := T3Sand_comm_S123 hx hy hz
  exact schur_E3 ha2 hb2 hsx hsy hsz

lemma proj3Opt_T3Sand_E3_dn {n J2 a b : ℕ}
    (ha : IsValidPair3 n J2 a) (hb : IsValidPair3 n J2 b) :
    proj3Opt n J2 a * T3Sand n (E3 n (J2 + 2) a b) * proj3Opt n J2 b =
    ((((J2 + 3 : ℕ) : ℂ) / ((J2 + 1 : ℕ) : ℂ)) * gammaUpAB n J2 b a) • E3 n J2 a b := by
  obtain ⟨hx, hy, hz⟩ := E3_comm_S123 n (J2 + 2) a b
  obtain ⟨hsx, hsy, hsz⟩ := T3Sand_comm_S123 hx hy hz
  rw [schur_E3 ha hb hsx hsy hsz]
  congr 1
  have htr : (E3 n J2 b a * T3Sand n (E3 n (J2 + 2) a b)).trace =
      (E3 n (J2 + 2) a b * T3Sand n (E3 n J2 b a)).trace := by
    unfold T3Sand
    simp only [Matrix.mul_add, Matrix.trace_add]
    have h1 : ∀ T : Matrix (Idx3 n) (Idx3 n) ℂ,
        (E3 n J2 b a * (T * E3 n (J2 + 2) a b * T)).trace =
        (E3 n (J2 + 2) a b * (T * E3 n J2 b a * T)).trace := by
      intro T
      calc (E3 n J2 b a * (T * E3 n (J2 + 2) a b * T)).trace
          = ((E3 n J2 b a * T) * (E3 n (J2 + 2) a b * T)).trace := by simp only [Matrix.mul_assoc]
        _ = ((E3 n (J2 + 2) a b * T) * (E3 n J2 b a * T)).trace := Matrix.trace_mul_comm _ _
        _ = (E3 n (J2 + 2) a b * (T * E3 n J2 b a * T)).trace := by simp only [Matrix.mul_assoc]
    rw [h1, h1, h1]
  rw [htr]; unfold gammaUpAB
  have h3ne : ((J2 + 3 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [h3ne]

lemma T3_xyz_conjTranspose (n : ℕ) :
    ((T3 n).x)ᴴ = (T3 n).x ∧ ((T3 n).y)ᴴ = (T3 n).y ∧ ((T3 n).z)ᴴ = (T3 n).z := by
  refine ⟨?_, ?_, ?_⟩
  · change (kron2 1 (dickeJx n))ᴴ = kron2 1 (dickeJx n)
    rw [kron2_conjTranspose, Matrix.conjTranspose_one, dickeJx_conjTranspose]
  · change (kron2 1 (dickeJy n))ᴴ = kron2 1 (dickeJy n)
    rw [kron2_conjTranspose, Matrix.conjTranspose_one, dickeJy_conjTranspose]
  · change (kron2 1 (dickeJz n))ᴴ = kron2 1 (dickeJz n)
    rw [kron2_conjTranspose, Matrix.conjTranspose_one, dickeJz_conjTranspose]

lemma gammaUpAB_swap (n J2 a b : ℕ) :
    gammaUpAB n J2 b a = star (gammaUpAB n J2 a b) := by
  unfold gammaUpAB
  have hT3H : ∀ X : Matrix (Idx3 n) (Idx3 n) ℂ, (T3Sand n X)ᴴ = T3Sand n Xᴴ := by
    intro X
    obtain ⟨hx, hy, hz⟩ := T3_xyz_conjTranspose n
    unfold T3Sand
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, hx, hy, hz, Matrix.mul_assoc]
  have htr_conj : ∀ M : Matrix (Idx3 n) (Idx3 n) ℂ, Mᴴ.trace = star M.trace := by
    intro M; simp [Matrix.trace, Matrix.diag, star_sum]
  have h1 : (E3 n (J2 + 2) a b * T3Sand n (E3 n J2 b a)).trace =
      star (E3 n (J2 + 2) b a * T3Sand n (E3 n J2 a b)).trace := by
    rw [← htr_conj, Matrix.conjTranspose_mul, hT3H, E3_conjTranspose, E3_conjTranspose,
      Matrix.trace_mul_comm]
  rw [h1, star_div₀]; simp

/-- Multiplicative ratio `rho` intertwining `X_α(a) * E3(J2, a, b) = rho • E3(J2+2, a, b) * X_α(b)`. -/
lemma T3_intertwine_E3 {n J2 a b : ℕ}
    (ha : IsValidPair3 n J2 a) (hb : IsValidPair3 n J2 b)
    (ha2 : IsValidPair3 n (J2 + 2) a) (hb2 : IsValidPair3 n (J2 + 2) b) :
    ∃ rho : ℂ,
      (proj3Opt n (J2 + 2) a * (T3 n).x * proj3Opt n J2 a) * E3 n J2 a b =
        rho • (E3 n (J2 + 2) a b * (proj3Opt n (J2 + 2) b * (T3 n).x * proj3Opt n J2 b)) ∧
      (proj3Opt n (J2 + 2) a * (T3 n).y * proj3Opt n J2 a) * E3 n J2 a b =
        rho • (E3 n (J2 + 2) a b * (proj3Opt n (J2 + 2) b * (T3 n).y * proj3Opt n J2 b)) ∧
      (proj3Opt n (J2 + 2) a * (T3 n).z * proj3Opt n J2 a) * E3 n J2 a b =
        rho • (E3 n (J2 + 2) a b * (proj3Opt n (J2 + 2) b * (T3 n).z * proj3Opt n J2 b)) ∧
      gammaUpAB n J2 a b = rho * (gammaUpR n J2 b : ℂ) := by
  let aF : Fin (n + 1) := ⟨a, (validPair3_bounds ha).2⟩
  let bF : Fin (n + 1) := ⟨b, (validPair3_bounds hb).2⟩
  let Xp (c : ℕ) := proj3Opt n (J2 + 2) c * T3p n * proj3Opt n J2 c
  let Xz (c : ℕ) := proj3Opt n (J2 + 2) c * (T3 n).z * proj3Opt n J2 c
  let Xm (c : ℕ) := proj3Opt n (J2 + 2) c * T3m n * proj3Opt n J2 c
  -- Step A: `Xp b *ᵥ hwVec3 n J2 bF = lam_b • hwVec3 n (J2+2) bF` with `lam_b ≠ 0`, and similarly for `a`!
  have hXp_hw : ∀ (c : ℕ) (hc : IsValidPair3 n J2 c) (hc2 : IsValidPair3 n (J2 + 2) c),
      ∃ lam : ℂ, lam ≠ 0 ∧
        (Xp c).mulVec (hwVec3 n J2 ⟨c, (validPair3_bounds hc).2⟩) =
        lam • hwVec3 n (J2 + 2) ⟨c, (validPair3_bounds hc2).2⟩ := by
    intro c hc hc2
    let cF : Fin (n + 1) := ⟨c, (validPair3_bounds hc).2⟩
    have hP : (proj3Opt n (J2 + 2) c).mulVec ((Xp c).mulVec (hwVec3 n J2 cF)) =
        (Xp c).mulVec (hwVec3 n J2 cF) := by
      dsimp only [Xp]; rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, proj3Opt_mul_self]
    have hz : ((S123 n).z).mulVec ((Xp c).mulVec (hwVec3 n J2 cF)) =
        (((J2 + 2 : ℕ) : ℂ) / 2 - ((0 : ℕ) : ℂ)) • (Xp c).mulVec (hwVec3 n J2 cF) := by
      have hcz1 := (comm_S123_xyz_proj3Opt n (J2 + 2) c).2.2
      have hcz2 := (comm_S123_xyz_proj3Opt n J2 c).2.2
      have hcomm : (S123 n).z * Xp c = Xp c * (S123 n).z + Xp c := by
        dsimp only [Xp]
        have hp : (S123 n).z * T3p n = T3p n * (S123 n).z + T3p n := by
          calc (S123 n).z * T3p n = T3p n * (S123 n).z + ((S123 n).z * T3p n - T3p n * (S123 n).z) := by abel
            _ = _ := by rw [comm_S123z_T3p]
        calc (S123 n).z * (proj3Opt n (J2 + 2) c * T3p n * proj3Opt n J2 c)
            = proj3Opt n (J2 + 2) c * ((S123 n).z * T3p n) * proj3Opt n J2 c := by
                rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hcz1]; simp only [Matrix.mul_assoc]
          _ = proj3Opt n (J2 + 2) c * (T3p n * (S123 n).z + T3p n) * proj3Opt n J2 c := by rw [hp]
          _ = proj3Opt n (J2 + 2) c * T3p n * ((S123 n).z * proj3Opt n J2 c) +
              proj3Opt n (J2 + 2) c * T3p n * proj3Opt n J2 c := by
                simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
          _ = _ := by rw [hcz2]; simp only [Matrix.mul_assoc]
      rw [Matrix.mulVec_mulVec, hcomm, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
        S123z_mulVec_hwVec3 hc, Matrix.mulVec_smul]
      funext p; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_ofNat,
        Nat.cast_zero, sub_zero]; ring
    obtain ⟨lam, hlam⟩ := eq_smul_ladderVec3_of_proj3Opt_z hc2 ⟨0, Nat.succ_pos _⟩ _ hP hz
    refine ⟨lam, ?_, by simpa [ladderVec3] using hlam⟩
    intro hlam0
    rw [hlam0, zero_smul] at hlam
    -- If `lam = 0`, `spin1_vanish_of_hw` forces `Xp c = Xz c = Xm c = 0`, contradicting `gammaUpR > 0`!
    have hvan : Xp c = 0 ∧ Xz c = 0 ∧ Xm c = 0 := by
      have hcomm_proj : ∀ (S B C : Matrix (Idx3 n) (Idx3 n) ℂ),
          S * proj3Opt n (J2 + 2) c = proj3Opt n (J2 + 2) c * S →
          S * proj3Opt n J2 c = proj3Opt n J2 c * S →
          S * B - B * S = C →
          S * (proj3Opt n (J2 + 2) c * B * proj3Opt n J2 c) -
          (proj3Opt n (J2 + 2) c * B * proj3Opt n J2 c) * S =
          proj3Opt n (J2 + 2) c * C * proj3Opt n J2 c := by
        intro S B C h1 h2 hBC
        calc S * (proj3Opt n (J2 + 2) c * B * proj3Opt n J2 c) -
              (proj3Opt n (J2 + 2) c * B * proj3Opt n J2 c) * S
            = proj3Opt n (J2 + 2) c * (S * B) * proj3Opt n J2 c -
              proj3Opt n (J2 + 2) c * (B * S) * proj3Opt n J2 c := by
                rw [← Matrix.mul_assoc S, ← Matrix.mul_assoc S, h1,
                  Matrix.mul_assoc (proj3Opt n (J2 + 2) c * B), ← h2]
                simp only [Matrix.mul_assoc]
          _ = proj3Opt n (J2 + 2) c * (S * B - B * S) * proj3Opt n J2 c := by
                simp only [Matrix.mul_sub, Matrix.sub_mul]
          _ = _ := by rw [hBC]
      have hS123m_p1 : S123m n * proj3Opt n (J2 + 2) c = proj3Opt n (J2 + 2) c * S123m n := by
        unfold proj3Opt; rw [dif_pos hc2]; exact comm_S123m_proj3 n _
      have hS123m_p2 : S123m n * proj3Opt n J2 c = proj3Opt n J2 c * S123m n := by
        unfold proj3Opt; rw [dif_pos hc]; exact comm_S123m_proj3 n _
      have hS123p_p1 : S123p n * proj3Opt n (J2 + 2) c = proj3Opt n (J2 + 2) c * S123p n := by
        unfold proj3Opt; rw [dif_pos hc2]; exact comm_S123p_proj3 n _
      have hS123p_p2 : S123p n * proj3Opt n J2 c = proj3Opt n J2 c * S123p n := by
        unfold proj3Opt; rw [dif_pos hc]; exact comm_S123p_proj3 n _
      have hS123z_p1 := (comm_S123_xyz_proj3Opt n (J2 + 2) c).2.2
      have hS123z_p2 := (comm_S123_xyz_proj3Opt n J2 c).2.2
      apply spin1_vanish_of_hw hc2 hc (Xp c) (Xz c) (Xm c)
      · dsimp only [Xp]; simp only [← Matrix.mul_assoc, proj3Opt_mul_self]; simp only [Matrix.mul_assoc, proj3Opt_mul_self]
      · dsimp only [Xz]; simp only [← Matrix.mul_assoc, proj3Opt_mul_self]; simp only [Matrix.mul_assoc, proj3Opt_mul_self]
      · dsimp only [Xm]; simp only [← Matrix.mul_assoc, proj3Opt_mul_self]; simp only [Matrix.mul_assoc, proj3Opt_mul_self]
      · rw [hcomm_proj _ _ _ hS123z_p1 hS123z_p2 (sub_eq_zero.mpr (comm_S123z_T3z n))]; simp
      · rw [hcomm_proj _ _ _ hS123z_p1 hS123z_p2 (comm_S123z_T3m n)]; simp [Xm]
      · rw [hcomm_proj _ _ _ hS123m_p1 hS123m_p2 (comm_S123m_T3p n)]; simp [Xz, mul_smul_comm, smul_mul_assoc]
      · rw [hcomm_proj _ _ _ hS123m_p1 hS123m_p2 (comm_S123m_T3z n)]
      · exact sub_eq_zero.mp (by rw [hcomm_proj _ _ _ hS123m_p1 hS123m_p2 (sub_eq_zero.mpr (comm_S123m_T3m n))]; simp)
      · rw [hcomm_proj _ _ _ hS123p_p1 hS123p_p2 (comm_S123p_T3z n)]; simp [Xp]
      · rw [hcomm_proj _ _ _ hS123p_p1 hS123p_p2 (comm_S123p_T3m n)]; simp [Xz, mul_smul_comm, smul_mul_assoc]
      · exact hlam
    obtain ⟨hXp0, hXz0, hXm0⟩ := hvan
    have hXx0 : proj3Opt n (J2 + 2) c * (T3 n).x * proj3Opt n J2 c = 0 := by
      rw [T3_x_eq]; simp only [mul_smul_comm, smul_mul_assoc, Matrix.mul_add, Matrix.add_mul]
      change ((1 : ℂ) / 2) • (Xp c + Xm c) = 0; rw [hXp0, hXm0]; simp
    have hXy0 : proj3Opt n (J2 + 2) c * (T3 n).y * proj3Opt n J2 c = 0 := by
      rw [T3_y_eq]; simp only [mul_smul_comm, smul_mul_assoc, Matrix.mul_sub, Matrix.sub_mul]
      change (-Complex.I / 2) • (Xp c - Xm c) = 0; rw [hXp0, hXm0]; simp
    have hstep := (proj3Opt_T3Sand_proj3Opt_step n J2 c).2
    have h0 : proj3Opt n (J2 + 2) c * T3Sand n (proj3Opt n J2 c) * proj3Opt n (J2 + 2) c = 0 := by
      have h1 : ∀ T : Matrix (Idx3 n) (Idx3 n) ℂ, proj3Opt n (J2 + 2) c * T * proj3Opt n J2 c = 0 →
          proj3Opt n (J2 + 2) c * (T * proj3Opt n J2 c * T) * proj3Opt n (J2 + 2) c = 0 := by
        intro T hT
        calc proj3Opt n (J2 + 2) c * (T * proj3Opt n J2 c * T) * proj3Opt n (J2 + 2) c
            = (proj3Opt n (J2 + 2) c * T * proj3Opt n J2 c) * T * proj3Opt n (J2 + 2) c := by
                simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hT, Matrix.zero_mul, Matrix.zero_mul]
      unfold T3Sand; simp only [Matrix.mul_add, Matrix.add_mul, h1 _ hXx0, h1 _ hXy0, h1 _ hXz0, add_zero]
    rw [h0] at hstep
    have htr := congrArg Matrix.trace hstep
    rw [Matrix.trace_zero, Matrix.trace_smul, proj3Opt_trace hc2, smul_eq_mul] at htr
    have hpos : (gammaUpR n J2 c : ℂ) ≠ 0 := by exact_mod_cast (gammaUpR_pos hc hc2).ne'
    have hJne : ((J2 + 2 + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact mul_ne_zero hpos hJne htr.symm
  -- Step B: Action of `E3 n J2 a b` and `E3 n (J2+2) a b` on highest-weight vectors `hwVec3`:
  have hE3_hw : ∀ (J : ℕ) (hJa : IsValidPair3 n J a) (hJb : IsValidPair3 n J b),
      ∃ u : ℂ, u ≠ 0 ∧
        (E3 n J a b).mulVec (hwVec3 n J ⟨b, (validPair3_bounds hJb).2⟩) =
        u • hwVec3 n J ⟨a, (validPair3_bounds hJa).2⟩ := by
    intro J hJa hJb
    let sa : Sector3 n := ⟨(⟨J, (validPair3_bounds hJa).1⟩, ⟨a, (validPair3_bounds hJa).2⟩), hJa⟩
    let sb : Sector3 n := ⟨(⟨J, (validPair3_bounds hJb).1⟩, ⟨b, (validPair3_bounds hJb).2⟩), hJb⟩
    obtain ⟨hx, hy, hz⟩ := E3_comm_S123 n J a b
    obtain ⟨u, hu⟩ := schur_proj3_intertwine hx hy hz sa sb rfl
    have hP : proj3 n sa * E3 n J a b * proj3 n sb = E3 n J a b := by
      have h1 : proj3 n sa = proj3Opt n J a := by unfold proj3Opt; rw [dif_pos hJa]
      have h2 : proj3 n sb = proj3Opt n J b := by unfold proj3Opt; rw [dif_pos hJb]
      rw [h1, h2, E3_left_proj, E3_right_proj]
    have hu0 : (E3 n J a b).mulVec (hwVec3 n J ⟨b, (validPair3_bounds hJb).2⟩) =
        u • hwVec3 n J ⟨a, (validPair3_bounds hJa).2⟩ := by
      have := hu ⟨0, Nat.succ_pos _⟩
      simpa [hP, ladderVec3, sa, sb] using this
    refine ⟨u, ?_, hu0⟩
    intro hu_zero
    rw [hu_zero, zero_smul] at hu0
    have h1 := congrArg (E3 n J b a).mulVec hu0
    rw [Matrix.mulVec_mulVec, E3_mul_E3 hJb hJa hJa hJb, if_pos rfl, E3_diag, Matrix.mulVec_zero] at h1
    have hPb : (proj3Opt n J b).mulVec (hwVec3 n J ⟨b, (validPair3_bounds hJb).2⟩) =
        hwVec3 n J ⟨b, (validPair3_bounds hJb).2⟩ := by
      have h2 : proj3Opt n J b = proj3 n sb := by unfold proj3Opt; rw [dif_pos hJb]
      rw [h2]
      simpa [ladderVec3, sb] using proj3_mulVec_ladderVec3 n sb sb ⟨0, Nat.succ_pos _⟩
    rw [hPb] at h1
    exact hwVec3_ne_zero hJb h1
  obtain ⟨lamA, hlamA_ne, hlamA⟩ := hXp_hw a ha ha2
  obtain ⟨lamB, hlamB_ne, hlamB⟩ := hXp_hw b hb hb2
  obtain ⟨u1, hu1_ne, hu1⟩ := hE3_hw J2 ha hb
  obtain ⟨u2, hu2_ne, hu2⟩ := hE3_hw (J2 + 2) ha2 hb2
  -- Set `rho = (u1 / u2) * (lamA / lamB)` and apply `spin1_vanish_of_hw` to `Δ = X(a) E3(J2) - rho • E3(J2+2) X(b)`!
  let rho : ℂ := (u1 * lamA) / (u2 * lamB)
  let Dp := Xp a * E3 n J2 a b - rho • (E3 n (J2 + 2) a b * Xp b)
  let Dz := Xz a * E3 n J2 a b - rho • (E3 n (J2 + 2) a b * Xz b)
  let Dm := Xm a * E3 n J2 a b - rho • (E3 n (J2 + 2) a b * Xm b)
  have hcomm_E3 : ∀ (J : ℕ) (S : Matrix (Idx3 n) (Idx3 n) ℂ),
      (S = S123m n ∨ S = S123p n ∨ S = (S123 n).z) →
      E3 n J a b * S = S * E3 n J a b := by
    intro J S hS
    obtain ⟨hx, hy, hz⟩ := E3_comm_S123 n J a b
    rcases hS with rfl | rfl | rfl
    · have hSm : S123m n = (S123 n).x - Complex.I • (S123 n).y := by
        rw [S123_x_eq, S123_y_eq]
        have hI : Complex.I * (-Complex.I / 2) = 1 / 2 := by
          have := Complex.I_mul_I; linear_combination -(1 / 2 : ℂ) * this
        rw [smul_smul, hI]; module
      rw [hSm, Matrix.mul_sub, Matrix.sub_mul, mul_smul_comm, smul_mul_assoc, hx, hy]
    · have hSp : S123p n = (S123 n).x + Complex.I • (S123 n).y := by
        rw [S123_x_eq, S123_y_eq]
        have hI : Complex.I * (-Complex.I / 2) = 1 / 2 := by
          have := Complex.I_mul_I; linear_combination -(1 / 2 : ℂ) * this
        rw [smul_smul, hI]; module
      rw [hSp, Matrix.mul_add, Matrix.add_mul, mul_smul_comm, smul_mul_assoc, hx, hy]
    · exact hz
  have hcomm_D : ∀ (S B C : Matrix (Idx3 n) (Idx3 n) ℂ),
      (S = S123m n ∨ S = S123p n ∨ S = (S123 n).z) →
      S * B - B * S = C →
      let Xa := proj3Opt n (J2 + 2) a * B * proj3Opt n J2 a
      let Xb := proj3Opt n (J2 + 2) b * B * proj3Opt n J2 b
      let Ca := proj3Opt n (J2 + 2) a * C * proj3Opt n J2 a
      let Cb := proj3Opt n (J2 + 2) b * C * proj3Opt n J2 b
      S * (Xa * E3 n J2 a b - rho • (E3 n (J2 + 2) a b * Xb)) -
      (Xa * E3 n J2 a b - rho • (E3 n (J2 + 2) a b * Xb)) * S =
      Ca * E3 n J2 a b - rho • (E3 n (J2 + 2) a b * Cb) := by
    intro S B C hS hBC Xa Xb Ca Cb
    have hSp : ∀ (J c : ℕ), S * proj3Opt n J c = proj3Opt n J c * S := by
      intro J c
      rcases hS with rfl | rfl | rfl
      · unfold proj3Opt; split_ifs with h
        · exact comm_S123m_proj3 n _
        · simp
      · unfold proj3Opt; split_ifs with h
        · exact comm_S123p_proj3 n _
        · simp
      · exact (comm_S123_xyz_proj3Opt n J c).2.2
    have hSX : ∀ c : ℕ,
        S * (proj3Opt n (J2 + 2) c * B * proj3Opt n J2 c) -
        (proj3Opt n (J2 + 2) c * B * proj3Opt n J2 c) * S =
        proj3Opt n (J2 + 2) c * C * proj3Opt n J2 c := by
      intro c
      calc S * (proj3Opt n (J2 + 2) c * B * proj3Opt n J2 c) -
            (proj3Opt n (J2 + 2) c * B * proj3Opt n J2 c) * S
          = proj3Opt n (J2 + 2) c * (S * B) * proj3Opt n J2 c -
            proj3Opt n (J2 + 2) c * (B * S) * proj3Opt n J2 c := by
              rw [← Matrix.mul_assoc S, ← Matrix.mul_assoc S, hSp (J2 + 2) c,
                Matrix.mul_assoc (proj3Opt n (J2 + 2) c * B), ← hSp J2 c]
              simp only [Matrix.mul_assoc]
        _ = proj3Opt n (J2 + 2) c * (S * B - B * S) * proj3Opt n J2 c := by
              simp only [Matrix.mul_sub, Matrix.sub_mul]
        _ = _ := by rw [hBC]
    have hE1 := hcomm_E3 J2 S hS
    have hE2 := hcomm_E3 (J2 + 2) S hS
    have hL1 : S * (Xa * E3 n J2 a b) - (Xa * E3 n J2 a b) * S = Ca * E3 n J2 a b := by
      calc S * (Xa * E3 n J2 a b) - (Xa * E3 n J2 a b) * S
          = (S * Xa - Xa * S) * E3 n J2 a b := by
              rw [Matrix.mul_assoc Xa, hE1, ← Matrix.mul_assoc Xa, ← Matrix.mul_assoc S, ← Matrix.sub_mul]
        _ = Ca * E3 n J2 a b := by rw [hSX a]
    have hL2 : S * (E3 n (J2 + 2) a b * Xb) - (E3 n (J2 + 2) a b * Xb) * S = E3 n (J2 + 2) a b * Cb := by
      calc S * (E3 n (J2 + 2) a b * Xb) - (E3 n (J2 + 2) a b * Xb) * S
          = E3 n (J2 + 2) a b * (S * Xb - Xb * S) := by
              rw [← Matrix.mul_assoc S, ← hE2, Matrix.mul_assoc (E3 n (J2 + 2) a b),
                Matrix.mul_assoc (E3 n (J2 + 2) a b), ← Matrix.mul_sub]
        _ = E3 n (J2 + 2) a b * Cb := by rw [hSX b]
    simp only [Matrix.mul_sub, Matrix.sub_mul, mul_smul_comm, smul_mul_assoc]
    calc S * (Xa * E3 n J2 a b) - rho • (S * (E3 n (J2 + 2) a b * Xb)) -
          (Xa * E3 n J2 a b * S - rho • (E3 n (J2 + 2) a b * Xb * S))
        = (S * (Xa * E3 n J2 a b) - (Xa * E3 n J2 a b) * S) -
          rho • (S * (E3 n (J2 + 2) a b * Xb) - (E3 n (J2 + 2) a b * Xb) * S) := by
            rw [smul_sub]; abel
      _ = _ := by rw [hL1, hL2]
  have hD_proj : ∀ B : Matrix (Idx3 n) (Idx3 n) ℂ,
      let Xa := proj3Opt n (J2 + 2) a * B * proj3Opt n J2 a
      let Xb := proj3Opt n (J2 + 2) b * B * proj3Opt n J2 b
      proj3Opt n (J2 + 2) a * (Xa * E3 n J2 a b - rho • (E3 n (J2 + 2) a b * Xb)) * proj3Opt n J2 b =
      Xa * E3 n J2 a b - rho • (E3 n (J2 + 2) a b * Xb) := by
    intro B Xa Xb
    have h1 : proj3Opt n (J2 + 2) a * (Xa * E3 n J2 a b) * proj3Opt n J2 b = Xa * E3 n J2 a b := by
      dsimp only [Xa]
      calc proj3Opt n (J2 + 2) a * (proj3Opt n (J2 + 2) a * B * proj3Opt n J2 a * E3 n J2 a b) * proj3Opt n J2 b
          = (proj3Opt n (J2 + 2) a * proj3Opt n (J2 + 2) a) * B * proj3Opt n J2 a * (E3 n J2 a b * proj3Opt n J2 b) := by
              simp only [Matrix.mul_assoc]
        _ = _ := by rw [proj3Opt_mul_self, E3_right_proj]
    have h2 : proj3Opt n (J2 + 2) a * (E3 n (J2 + 2) a b * Xb) * proj3Opt n J2 b = E3 n (J2 + 2) a b * Xb := by
      dsimp only [Xb]
      calc proj3Opt n (J2 + 2) a * (E3 n (J2 + 2) a b * (proj3Opt n (J2 + 2) b * B * proj3Opt n J2 b)) * proj3Opt n J2 b
          = (proj3Opt n (J2 + 2) a * E3 n (J2 + 2) a b) * proj3Opt n (J2 + 2) b * B * (proj3Opt n J2 b * proj3Opt n J2 b) := by
              simp only [Matrix.mul_assoc]
        _ = _ := by rw [E3_left_proj, proj3Opt_mul_self]; simp only [Matrix.mul_assoc]
    simp only [Matrix.mul_sub, Matrix.sub_mul, mul_smul_comm, smul_mul_assoc, h1, h2]
  have hDp_hw : Dp.mulVec (hwVec3 n J2 bF) = 0 := by
    dsimp only [Dp]
    rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hu1, Matrix.mulVec_smul, hlamA, smul_smul,
      Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hlamB, Matrix.mulVec_smul, hu2, smul_smul, smul_smul]
    have hsc : u1 * lamA - rho * (lamB * u2) = 0 := by
      dsimp only [rho]; field_simp [hu2_ne, hlamB_ne]; ring
    have hsc' : u1 * lamA - rho * lamB * u2 = 0 := by linear_combination hsc
    rw [← sub_smul, hsc', zero_smul]
  have hvan : Dp = 0 ∧ Dz = 0 ∧ Dm = 0 := by
    apply spin1_vanish_of_hw ha2 hb Dp Dz Dm (hD_proj _) (hD_proj _) (hD_proj _)
    · rw [hcomm_D _ _ _ (Or.inr (Or.inr rfl)) (sub_eq_zero.mpr (comm_S123z_T3z n))]; simp
    · rw [hcomm_D _ _ _ (Or.inr (Or.inr rfl)) (comm_S123z_T3m n)]; simp [Dm, Xm]; abel
    · rw [hcomm_D _ _ _ (Or.inl rfl) (comm_S123m_T3p n)]
      simp only [Dz, Xz, mul_smul_comm, smul_mul_assoc, smul_sub, smul_comm rho]
    · exact hcomm_D _ _ _ (Or.inl rfl) (comm_S123m_T3z n)
    · exact sub_eq_zero.mp (by rw [hcomm_D _ _ _ (Or.inl rfl) (sub_eq_zero.mpr (comm_S123m_T3m n))]; simp)
    · rw [hcomm_D _ _ _ (Or.inr (Or.inl rfl)) (comm_S123p_T3z n)]; simp [Dp, Xp]; abel
    · rw [hcomm_D _ _ _ (Or.inr (Or.inl rfl)) (comm_S123p_T3m n)]
      simp only [Dz, Xz, mul_smul_comm, smul_mul_assoc, smul_sub, smul_comm rho]
    · exact hDp_hw
  obtain ⟨hDp0, hDz0, hDm0⟩ := hvan
  have hEp : Xp a * E3 n J2 a b = rho • (E3 n (J2 + 2) a b * Xp b) := sub_eq_zero.mp hDp0
  have hEz : Xz a * E3 n J2 a b = rho • (E3 n (J2 + 2) a b * Xz b) := sub_eq_zero.mp hDz0
  have hEm : Xm a * E3 n J2 a b = rho • (E3 n (J2 + 2) a b * Xm b) := sub_eq_zero.mp hDm0
  have hEx : (proj3Opt n (J2 + 2) a * (T3 n).x * proj3Opt n J2 a) * E3 n J2 a b =
      rho • (E3 n (J2 + 2) a b * (proj3Opt n (J2 + 2) b * (T3 n).x * proj3Opt n J2 b)) := by
    rw [T3_x_eq]
    simp only [mul_smul_comm, smul_mul_assoc, Matrix.mul_add, Matrix.add_mul]
    change ((1 : ℂ) / 2) • (Xp a * E3 n J2 a b + Xm a * E3 n J2 a b) =
      rho • ((1 : ℂ) / 2) • (E3 n (J2 + 2) a b * Xp b + E3 n (J2 + 2) a b * Xm b)
    rw [hEp, hEm, ← smul_add, smul_comm]
  have hEy : (proj3Opt n (J2 + 2) a * (T3 n).y * proj3Opt n J2 a) * E3 n J2 a b =
      rho • (E3 n (J2 + 2) a b * (proj3Opt n (J2 + 2) b * (T3 n).y * proj3Opt n J2 b)) := by
    rw [T3_y_eq]
    simp only [mul_smul_comm, smul_mul_assoc, Matrix.mul_sub, Matrix.sub_mul]
    change (-Complex.I / 2) • (Xp a * E3 n J2 a b - Xm a * E3 n J2 a b) =
      rho • (-Complex.I / 2) • (E3 n (J2 + 2) a b * Xp b - E3 n (J2 + 2) a b * Xm b)
    rw [hEp, hEm, ← smul_sub, smul_comm]
  refine ⟨rho, hEx, hEy, hEz, ?_⟩
  -- Multiply by `X_α(b)ᴴ` on the right and sum over `α ∈ {x, y, z}` to get `gammaUpAB n J2 a b = rho * gammaUpR n J2 b`:
  have h1_aux : ∀ (Pa2 Pa1 Pb2 Pb1 E1 E2 T : Matrix (Idx3 n) (Idx3 n) ℂ),
      Pa1 * E1 = E1 → E1 * Pb1 = E1 → Pb1 * Pb1 = Pb1 →
      (Pa2 * T * Pa1) * E1 = rho • (E2 * (Pb2 * T * Pb1)) →
      Pa2 * (T * E1 * T) * Pb2 = rho • (E2 * (Pb2 * (T * Pb1 * T) * Pb2)) := by
    intro Pa2 Pa1 Pb2 Pb1 E1 E2 T hL hR hP1 hT
    calc Pa2 * (T * E1 * T) * Pb2
        = Pa2 * (T * (Pa1 * E1 * Pb1) * T) * Pb2 := by rw [hL, hR]
      _ = ((Pa2 * T * Pa1) * E1) * (Pb1 * T * Pb2) := by simp only [Matrix.mul_assoc]
      _ = rho • (E2 * (Pb2 * T * Pb1)) * (Pb1 * T * Pb2) := by rw [hT]
      _ = rho • ((E2 * (Pb2 * T * Pb1)) * (Pb1 * T * Pb2)) := smul_mul_assoc _ _ _
      _ = rho • (E2 * (Pb2 * (T * Pb1 * T) * Pb2)) := by
            refine congrArg (rho • ·) ?_
            calc (E2 * (Pb2 * T * Pb1)) * (Pb1 * T * Pb2)
                = E2 * (Pb2 * T * (Pb1 * Pb1) * T * Pb2) := by simp only [Matrix.mul_assoc]
              _ = E2 * (Pb2 * (T * Pb1 * T) * Pb2) := by rw [hP1]; simp only [Matrix.mul_assoc]
  have hsand : proj3Opt n (J2 + 2) a * T3Sand n (E3 n J2 a b) * proj3Opt n (J2 + 2) b =
      (rho * (gammaUpR n J2 b : ℂ)) • E3 n (J2 + 2) a b := by
    have hx' := h1_aux _ _ _ _ _ _ (T3 n).x (E3_left_proj n J2 a b) (E3_right_proj n J2 a b)
      (proj3Opt_mul_self n J2 b) hEx
    have hy' := h1_aux _ _ _ _ _ _ (T3 n).y (E3_left_proj n J2 a b) (E3_right_proj n J2 a b)
      (proj3Opt_mul_self n J2 b) hEy
    have hz' := h1_aux _ _ _ _ _ _ (T3 n).z (E3_left_proj n J2 a b) (E3_right_proj n J2 a b)
      (proj3Opt_mul_self n J2 b) hEz
    have hadd_eq : proj3Opt n (J2 + 2) a * T3Sand n (E3 n J2 a b) * proj3Opt n (J2 + 2) b =
        rho • (E3 n (J2 + 2) a b * (proj3Opt n (J2 + 2) b * T3Sand n (proj3Opt n J2 b) * proj3Opt n (J2 + 2) b)) := by
      unfold T3Sand
      simp only [Matrix.mul_add, Matrix.add_mul]
      rw [hx', hy', hz', ← smul_add, ← smul_add, ← Matrix.mul_add, ← Matrix.mul_add]
    rw [hadd_eq, (proj3Opt_T3Sand_proj3Opt_step n J2 b).2, mul_smul_comm, E3_right_proj, smul_smul]
  have hsch := proj3Opt_T3Sand_E3_up (n := n) (J2 := J2) (a := a) (b := b) ha2 hb2
  rw [hsch] at hsand
  have htr := congrArg (fun M => (E3 n (J2 + 2) b a * M).trace) hsand
  simp only [mul_smul_comm, Matrix.trace_smul, E3_mul_E3 hb2 ha2 ha2 hb2, ↓reduceIte, E3_diag,
    proj3Opt_trace hb2, smul_eq_mul] at htr
  have hJne : ((J2 + 2 + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact mul_right_cancel₀ hJne htr

private lemma sq_term_aux {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Pa2 Pa1 Pb2 Pb1 E1 E2 T : Matrix ι ι ℂ) (rho : ℂ)
    (hPa2H : Pa2ᴴ = Pa2) (hPa1H : Pa1ᴴ = Pa1) (hPb2H : Pb2ᴴ = Pb2) (hPb1H : Pb1ᴴ = Pb1)
    (hTH : Tᴴ = T) (hPa1_sq : Pa1 * Pa1 = Pa1) (hPb1_sq : Pb1 * Pb1 = Pb1)
    (hE1_sq : E1 * E1ᴴ = Pa1)
    (hT : (Pa2 * T * Pa1) * E1 = rho • (E2 * (Pb2 * T * Pb1))) :
    Pa2 * (T * Pa1 * T) * Pa2 = (rho * star rho) • (E2 * (Pb2 * (T * Pb1 * T) * Pb2) * E2ᴴ) := by
  have hL : ((Pa2 * T * Pa1) * E1) * ((Pa2 * T * Pa1) * E1)ᴴ = Pa2 * (T * Pa1 * T) * Pa2 := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      hPa2H, hPa1H, hTH]
    calc Pa2 * T * Pa1 * E1 * (E1ᴴ * (Pa1 * (T * Pa2)))
        = Pa2 * T * Pa1 * (E1 * E1ᴴ) * Pa1 * T * Pa2 := by simp only [Matrix.mul_assoc]
      _ = Pa2 * T * (Pa1 * Pa1 * Pa1) * T * Pa2 := by rw [hE1_sq]; simp only [Matrix.mul_assoc]
      _ = Pa2 * (T * Pa1 * T) * Pa2 := by rw [hPa1_sq, hPa1_sq]; simp only [Matrix.mul_assoc]
  have hR : (rho • (E2 * (Pb2 * T * Pb1))) * (rho • (E2 * (Pb2 * T * Pb1)))ᴴ =
      (rho * star rho) • (E2 * (Pb2 * (T * Pb1 * T) * Pb2) * E2ᴴ) := by
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, hPb2H, hPb1H, hTH]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [mul_comm (star rho) rho]
    refine congrArg (fun M : Matrix ι ι ℂ => (rho * star rho) • M) ?_
    calc E2 * (Pb2 * T * Pb1) * (Pb1 * (T * Pb2) * E2ᴴ)
        = E2 * (Pb2 * T * (Pb1 * Pb1) * T * Pb2) * E2ᴴ := by simp only [Matrix.mul_assoc]
      _ = E2 * (Pb2 * (T * Pb1 * T) * Pb2) * E2ᴴ := by rw [hPb1_sq]; simp only [Matrix.mul_assoc]
  rw [← hL, hT, hR]

private lemma sum_proj3Opt_mul_mid_sum (n : ℕ) (M : Matrix (Idx3 n) (Idx3 n) ℂ) :
    M = ∑ J1 : Fin (3 * n + 1), ∑ c : Fin (n + 1), ∑ J2' : Fin (3 * n + 1), ∑ d : Fin (n + 1),
      proj3Opt n J1.1 c.1 * M * proj3Opt n J2'.1 d.1 := by
  calc M = 1 * M * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
    _ = (∑ J1 : Fin (3 * n + 1), ∑ c : Fin (n + 1), proj3Opt n J1.1 c.1) * M *
          (∑ J2' : Fin (3 * n + 1), ∑ d : Fin (n + 1), proj3Opt n J2'.1 d.1) := by rw [sum_proj3Opt]
    _ = ∑ J1 : Fin (3 * n + 1), ∑ c : Fin (n + 1), ∑ J2' : Fin (3 * n + 1), ∑ d : Fin (n + 1),
          proj3Opt n J1.1 c.1 * M * proj3Opt n J2'.1 d.1 := by
          rw [Matrix.sum_mul, Matrix.sum_mul]
          refine Finset.sum_congr rfl (fun J1 _ => ?_)
          rw [Matrix.sum_mul, Matrix.sum_mul]
          refine Finset.sum_congr rfl (fun c _ => ?_)
          rw [Matrix.mul_sum]
          refine Finset.sum_congr rfl (fun J2' _ => ?_)
          rw [Matrix.mul_sum]

/-- Exact modulus of `gammaUpAB n J2 a b` for all valid `(J2, a, b)`:
`Complex.normSq (gammaUpAB n J2 a b) = gammaUpR n J2 a * gammaUpR n J2 b`! -/
lemma gammaUpAB_normSq {n J2 a b : ℕ}
    (ha : IsValidPair3 n J2 a) (hb : IsValidPair3 n J2 b)
    (ha2 : IsValidPair3 n (J2 + 2) a) (hb2 : IsValidPair3 n (J2 + 2) b) :
    Complex.normSq (gammaUpAB n J2 a b) = gammaUpR n J2 a * gammaUpR n J2 b := by
  obtain ⟨rho, hEx, hEy, hEz, hgam⟩ := T3_intertwine_E3 ha hb ha2 hb2
  obtain ⟨hxH, hyH, hzH⟩ := T3_xyz_conjTranspose n
  have hE1_sq : E3 n J2 a b * (E3 n J2 a b)ᴴ = proj3Opt n J2 a := by
    rw [E3_conjTranspose, E3_mul_E3 ha hb hb ha, if_pos rfl, E3_diag]
  have hx' := sq_term_aux _ _ _ _ _ _ (T3 n).x rho (proj3Opt_conjTranspose _ _ _)
    (proj3Opt_conjTranspose _ _ _) (proj3Opt_conjTranspose _ _ _) (proj3Opt_conjTranspose _ _ _)
    hxH (proj3Opt_mul_self _ _ _) (proj3Opt_mul_self _ _ _) hE1_sq hEx
  have hy' := sq_term_aux _ _ _ _ _ _ (T3 n).y rho (proj3Opt_conjTranspose _ _ _)
    (proj3Opt_conjTranspose _ _ _) (proj3Opt_conjTranspose _ _ _) (proj3Opt_conjTranspose _ _ _)
    hyH (proj3Opt_mul_self _ _ _) (proj3Opt_mul_self _ _ _) hE1_sq hEy
  have hz' := sq_term_aux _ _ _ _ _ _ (T3 n).z rho (proj3Opt_conjTranspose _ _ _)
    (proj3Opt_conjTranspose _ _ _) (proj3Opt_conjTranspose _ _ _) (proj3Opt_conjTranspose _ _ _)
    hzH (proj3Opt_mul_self _ _ _) (proj3Opt_mul_self _ _ _) hE1_sq hEz
  have hsum : proj3Opt n (J2 + 2) a * T3Sand n (proj3Opt n J2 a) * proj3Opt n (J2 + 2) a =
      (rho * star rho) • (E3 n (J2 + 2) a b *
        (proj3Opt n (J2 + 2) b * T3Sand n (proj3Opt n J2 b) * proj3Opt n (J2 + 2) b) *
        (E3 n (J2 + 2) a b)ᴴ) := by
    unfold T3Sand
    simp only [Matrix.mul_add, Matrix.add_mul, hx', hy', hz', ← smul_add]
  rw [E3_conjTranspose, (proj3Opt_T3Sand_proj3Opt_step n J2 a).2, (proj3Opt_T3Sand_proj3Opt_step n J2 b).2,
    mul_smul_comm, smul_mul_assoc, E3_right_proj, E3_mul_E3 ha2 hb2 hb2 ha2, if_pos rfl, E3_diag,
    smul_smul] at hsum
  have htr := congrArg Matrix.trace hsum
  simp only [Matrix.trace_smul, proj3Opt_trace ha2, smul_eq_mul] at htr
  have hJne : ((J2 + 2 + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrho_sq : (gammaUpR n J2 a : ℂ) = rho * star rho * (gammaUpR n J2 b : ℂ) :=
    mul_right_cancel₀ hJne htr
  have hrho_norm : Complex.normSq rho * gammaUpR n J2 b = gammaUpR n J2 a := by
    have h1 : rho * star rho = ((Complex.normSq rho : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj]
    rw [h1] at hrho_sq
    exact_mod_cast hrho_sq.symm
  rw [hgam, map_mul, Complex.normSq_ofReal]
  calc Complex.normSq rho * (gammaUpR n J2 b * gammaUpR n J2 b)
      = (Complex.normSq rho * gammaUpR n J2 b) * gammaUpR n J2 b := by ring
    _ = gammaUpR n J2 a * gammaUpR n J2 b := by rw [hrho_norm]

/-- If `z₁, z₂ : ℂ` satisfy `normSq z₁ = r₁²`, `normSq z₂ = r₂²`, `0 ≤ r₁`, `0 ≤ r₂`,
and `z₁ + z₂ = (r₁ + r₂ : ℂ)`, then `z₁ = r₁` and `z₂ = r₂`! -/
private lemma eq_of_add_eq_sum_norm {z1 z2 : ℂ} {r1 r2 : ℝ}
    (hr1 : 0 ≤ r1) (hr2 : 0 ≤ r2)
    (h1 : Complex.normSq z1 = r1 * r1) (h2 : Complex.normSq z2 = r2 * r2)
    (hsum : z1 + z2 = ((r1 + r2 : ℝ) : ℂ)) :
    z1 = (r1 : ℂ) ∧ z2 = (r2 : ℂ) := by
  have hre : z1.re + z2.re = r1 + r2 := by
    have := congrArg Complex.re hsum; simpa using this
  have hle1 : z1.re ≤ r1 := by
    have : z1.re * z1.re ≤ r1 * r1 := by rw [← h1, Complex.normSq_apply]; nlinarith [sq_nonneg z1.im]
    nlinarith
  have hle2 : z2.re ≤ r2 := by
    have : z2.re * z2.re ≤ r2 * r2 := by rw [← h2, Complex.normSq_apply]; nlinarith [sq_nonneg z2.im]
    nlinarith
  have hre1 : z1.re = r1 := by linarith
  have hre2 : z2.re = r2 := by linarith
  have him1 : z1.im = 0 := by
    have : z1.re * z1.re + z1.im * z1.im = r1 * r1 := by rwa [← Complex.normSq_apply]
    nlinarith
  have him2 : z2.im = 0 := by
    have : z2.re * z2.re + z2.im * z2.im = r2 * r2 := by rwa [← Complex.normSq_apply]
    nlinarith
  exact ⟨Complex.ext hre1 him1, Complex.ext hre2 him2⟩

lemma T3Sand_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Matrix (Idx3 n) (Idx3 n) ℂ) :
    T3Sand n (∑ i ∈ s, f i) = ∑ i ∈ s, T3Sand n (f i) := by
  unfold T3Sand; simp only [Matrix.mul_sum, Matrix.sum_mul, Finset.sum_add_distrib]

private lemma eq_of_sq_eq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x * x = y * y) : x = y := by
  nlinarith

/-- **Step 3 (`gammaUpAB_step`)**: Exact value AND positive sign of `gammaUpAB n J2 a (a + 1)`
for all valid `(J2, a), (J2, a + 1), (J2 + 2, a), (J2 + 2, a + 1)` — proved in one shot with
ZERO induction from `sum_sandwich_casimir_add` (`Theorem A3`) + `eq_of_add_eq_sum_norm`! -/
lemma gammaUpAB_step {n J2 a : ℕ}
    (ha : IsValidPair3 n J2 a) (hb : IsValidPair3 n J2 (a + 1))
    (ha2 : IsValidPair3 n (J2 + 2) a) (hb2 : IsValidPair3 n (J2 + 2) (a + 1)) :
    gammaUpAB n J2 a (a + 1) = (Real.sqrt (gammaUpR n J2 a * gammaUpR n J2 (a + 1)) : ℂ) := by
  -- Apply `Theorem A3` (`sum_sandwich_casimir_add`) sandwiched between `proj3Opt n J2 a` and `proj3Opt n J2 (a+1)`:
  have hA3 := Su2Triple.sum_sandwich_casimir_add (comm_T2_T3 n) (T2_casimir n) (T3_casimir n)
  change T3Sand n (S23 n).casimir =
      ((((n * (n + 2) : ℕ) : ℂ) / 4) - 1) • (S23 n).casimir +
      (2 * (((n * (n + 2) : ℕ) : ℂ) / 4)) • (1 : Matrix (Idx3 n) (Idx3 n) ℂ) at hA3
  have hs := congrArg (fun M => proj3Opt n J2 a * M * proj3Opt n J2 (a + 1)) hA3
  have hP0 : proj3Opt n J2 a * proj3Opt n J2 (a + 1) = 0 := by
    rw [proj3Opt_mul_proj3Opt]; simp
  have hRHS : proj3Opt n J2 a *
      (((((n * (n + 2) : ℕ) : ℂ) / 4) - 1) • (S23 n).casimir +
       (2 * (((n * (n + 2) : ℕ) : ℂ) / 4)) • (1 : Matrix (Idx3 n) (Idx3 n) ℂ)) *
      proj3Opt n J2 (a + 1) =
      (((((n * (n + 2) : ℕ) : ℂ) / 4) - 1) * (-(Real.sqrt (betaSqR n J2 a)) : ℂ)) •
        E3 n J2 a (a + 1) := by
    simp only [Matrix.mul_add, Matrix.add_mul, mul_smul_comm, smul_mul_assoc, Matrix.mul_one,
      hP0, smul_zero, add_zero, proj3Opt_S23_proj3Opt_eq_E3 ha hb, smul_smul]
    unfold S23OrthEntry
    have hne : a ≠ a + 1 := by omega
    rw [if_neg hne, if_pos rfl]
  -- Expand `(S23 n).casimir = ∑_{J', c, d} proj3Opt J' c * S23 * proj3Opt J' d` on the LHS:
  -- Only `c = a`, `d = a + 1`, and `J' ∈ {J2 - 2, J2, J2 + 2}` survive!
  have hS23_exp : (S23 n).casimir =
      ∑ J' : Fin (3 * n + 1), ∑ c : Fin (n + 1), ∑ d : Fin (n + 1),
        proj3Opt n J'.1 c.1 * (S23 n).casimir * proj3Opt n J'.1 d.1 := by
    obtain ⟨hS23x, hS23y, hS23z⟩ := comm_S23_casimir_S123_xyz n
    calc (S23 n).casimir
        = ∑ J1 : Fin (3 * n + 1), ∑ c : Fin (n + 1), ∑ J2' : Fin (3 * n + 1), ∑ d : Fin (n + 1),
            proj3Opt n J1.1 c.1 * (S23 n).casimir * proj3Opt n J2'.1 d.1 :=
            sum_proj3Opt_mul_mid_sum n (S23 n).casimir
      _ = ∑ J1 : Fin (3 * n + 1), ∑ c : Fin (n + 1), ∑ d : Fin (n + 1),
            proj3Opt n J1.1 c.1 * (S23 n).casimir * proj3Opt n J1.1 d.1 := by
            refine Finset.sum_congr rfl (fun J1 _ => Finset.sum_congr rfl (fun c _ => ?_))
            have hterm : ∀ J2' : Fin (3 * n + 1),
                (∑ d : Fin (n + 1), proj3Opt n J1.1 c.1 * (S23 n).casimir * proj3Opt n J2'.1 d.1) =
                if J2' = J1 then ∑ d : Fin (n + 1), proj3Opt n J1.1 c.1 * (S23 n).casimir * proj3Opt n J1.1 d.1 else 0 := by
              intro J2'
              by_cases hJ : J2' = J1
              · subst hJ; rw [if_pos rfl]
              · rw [if_neg hJ]
                exact Finset.sum_eq_zero (fun d _ =>
                  proj3Opt_mul_comm_S123_mul_proj3Opt_eq_zero hS23x hS23y hS23z (fun h => hJ (Fin.ext h.symm)))
            rw [Finset.sum_congr rfl (fun J2' _ => hterm J2'),
              Finset.sum_ite_eq', if_pos (Finset.mem_univ J1)]
  have hLHS : proj3Opt n J2 a * T3Sand n (S23 n).casimir * proj3Opt n J2 (a + 1) =
      ((-(Real.sqrt (betaSqR n J2 a)) : ℂ) * gammaDiag n J2 a (a + 1) +
       (-(Real.sqrt (betaSqR n (J2 + 2) a)) : ℂ) *
         ((((J2 + 3 : ℕ) : ℂ) / ((J2 + 1 : ℕ) : ℂ)) * gammaUpAB n J2 (a + 1) a) +
       (if hlt : 2 ≤ J2 ∧ IsValidPair3 n (J2 - 2) a ∧ IsValidPair3 n (J2 - 2) (a + 1) then
         (-(Real.sqrt (betaSqR n (J2 - 2) a)) : ℂ) * gammaUpAB n (J2 - 2) a (a + 1)
       else 0)) • E3 n J2 a (a + 1) := by
    have hexp_lhs : proj3Opt n J2 a * T3Sand n (S23 n).casimir * proj3Opt n J2 (a + 1) =
        ∑ J' : Fin (3 * n + 1), ∑ c : Fin (n + 1), ∑ d : Fin (n + 1),
          proj3Opt n J2 a * T3Sand n (proj3Opt n J'.1 c.1 * (S23 n).casimir * proj3Opt n J'.1 d.1) *
            proj3Opt n J2 (a + 1) := by
      conv_lhs => rw [hS23_exp]
      rw [T3Sand_sum, Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl (fun J' _ => ?_)
      rw [T3Sand_sum, Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      rw [T3Sand_sum, Matrix.mul_sum, Matrix.sum_mul]
    rw [hexp_lhs]
    have hkill_cd : ∀ (J' : Fin (3 * n + 1)) (c d : Fin (n + 1)),
        (c.1 ≠ a ∨ d.1 ≠ a + 1) →
        proj3Opt n J2 a * T3Sand n (proj3Opt n J'.1 c.1 * (S23 n).casimir * proj3Opt n J'.1 d.1) *
          proj3Opt n J2 (a + 1) = 0 := by
      intro J' c d hne
      have h1 : ∀ (T : Matrix (Idx3 n) (Idx3 n) ℂ),
          (proj3Opt n J2 a * T * proj3Opt n J'.1 c.1 = 0 ∨ proj3Opt n J'.1 d.1 * T * proj3Opt n J2 (a + 1) = 0) →
          proj3Opt n J2 a * (T * (proj3Opt n J'.1 c.1 * (S23 n).casimir * proj3Opt n J'.1 d.1) * T) *
            proj3Opt n J2 (a + 1) = 0 := by
        intro T hT
        rcases hT with hL | hR
        · calc proj3Opt n J2 a * (T * (proj3Opt n J'.1 c.1 * (S23 n).casimir * proj3Opt n J'.1 d.1) * T) *
                proj3Opt n J2 (a + 1)
              = (proj3Opt n J2 a * T * proj3Opt n J'.1 c.1) * (S23 n).casimir * proj3Opt n J'.1 d.1 * T *
                  proj3Opt n J2 (a + 1) := by simp only [Matrix.mul_assoc]
            _ = 0 := by rw [hL]; simp only [Matrix.zero_mul]
        · calc proj3Opt n J2 a * (T * (proj3Opt n J'.1 c.1 * (S23 n).casimir * proj3Opt n J'.1 d.1) * T) *
                proj3Opt n J2 (a + 1)
              = proj3Opt n J2 a * T * proj3Opt n J'.1 c.1 * (S23 n).casimir *
                  (proj3Opt n J'.1 d.1 * T * proj3Opt n J2 (a + 1)) := by simp only [Matrix.mul_assoc]
            _ = 0 := by rw [hR]; simp only [Matrix.mul_zero]
      rcases hne with hca | hdb
      · obtain ⟨hx, hy, hz⟩ := proj3Opt_T3_proj3Opt_eq_zero_of_a_ne n J2 a J'.1 c.1 hca.symm
        unfold T3Sand; simp only [Matrix.mul_add, Matrix.add_mul, h1 _ (Or.inl hx), h1 _ (Or.inl hy),
          h1 _ (Or.inl hz), add_zero]
      · obtain ⟨hx, hy, hz⟩ := proj3Opt_T3_proj3Opt_eq_zero_of_a_ne n J'.1 d.1 J2 (a + 1) hdb
        unfold T3Sand; simp only [Matrix.mul_add, Matrix.add_mul, h1 _ (Or.inr hx), h1 _ (Or.inr hy),
          h1 _ (Or.inr hz), add_zero]
    have ha_lt : a < n + 1 := (validPair3_bounds ha).2
    have hb_lt : a + 1 < n + 1 := (validPair3_bounds hb).2
    have hdrop_cd : ∀ J' : Fin (3 * n + 1),
        (∑ c : Fin (n + 1), ∑ d : Fin (n + 1),
          proj3Opt n J2 a * T3Sand n (proj3Opt n J'.1 c.1 * (S23 n).casimir * proj3Opt n J'.1 d.1) *
            proj3Opt n J2 (a + 1)) =
        proj3Opt n J2 a * T3Sand n (proj3Opt n J'.1 a * (S23 n).casimir * proj3Opt n J'.1 (a + 1)) *
          proj3Opt n J2 (a + 1) := by
      intro J'
      have hterm_c : ∀ c : Fin (n + 1),
          (∑ d : Fin (n + 1), proj3Opt n J2 a *
            T3Sand n (proj3Opt n J'.1 c.1 * (S23 n).casimir * proj3Opt n J'.1 d.1) * proj3Opt n J2 (a + 1)) =
          if c = ⟨a, ha_lt⟩ then
            proj3Opt n J2 a * T3Sand n (proj3Opt n J'.1 a * (S23 n).casimir * proj3Opt n J'.1 (a + 1)) *
              proj3Opt n J2 (a + 1)
          else 0 := by
        intro c
        by_cases hc : c = ⟨a, ha_lt⟩
        · subst hc; rw [if_pos rfl]
          have hterm_d : ∀ d : Fin (n + 1),
              proj3Opt n J2 a * T3Sand n (proj3Opt n J'.1 a * (S23 n).casimir * proj3Opt n J'.1 d.1) *
                proj3Opt n J2 (a + 1) =
              if d = ⟨a + 1, hb_lt⟩ then
                proj3Opt n J2 a * T3Sand n (proj3Opt n J'.1 a * (S23 n).casimir * proj3Opt n J'.1 (a + 1)) *
                  proj3Opt n J2 (a + 1)
              else 0 := by
            intro d
            by_cases hd : d = ⟨a + 1, hb_lt⟩
            · subst hd; simp
            · rw [if_neg hd]; exact hkill_cd J' ⟨a, ha_lt⟩ d (Or.inr (fun h => hd (Fin.ext h)))
          simp_rw [hterm_d]; simp [Finset.sum_ite_eq']
        · rw [if_neg hc]
          exact Finset.sum_eq_zero (fun d _ => hkill_cd J' c d (Or.inl (fun h => hc (Fin.ext h))))
      simp_rw [hterm_c]; simp [Finset.sum_ite_eq']
    simp_rw [hdrop_cd]
    -- Now drop all `J' ∉ {J2, J2 + 2, J2 - 2}`!
    let g : ℕ → Matrix (Idx3 n) (Idx3 n) ℂ := fun J' =>
      proj3Opt n J2 a * T3Sand n (proj3Opt n J' a * (S23 n).casimir * proj3Opt n J' (a + 1)) *
        proj3Opt n J2 (a + 1)
    have hg_zero : ∀ J' : ℕ, J' ≠ J2 → J' ≠ J2 + 2 → (J2 < 2 ∨ J' ≠ J2 - 2) → g J' = 0 := by
      intro J' h1' h2' h3'
      dsimp only [g]
      have hfar : J2 ≠ J' + 2 := by omega
      obtain ⟨hx, hy, hz⟩ := proj3Opt_T3_proj3Opt_eq_zero_of_J2_far n J2 J' a h1'.symm hfar h2'
      have h1 : ∀ T : Matrix (Idx3 n) (Idx3 n) ℂ, proj3Opt n J2 a * T * proj3Opt n J' a = 0 →
          proj3Opt n J2 a * (T * (proj3Opt n J' a * (S23 n).casimir * proj3Opt n J' (a + 1)) * T) *
            proj3Opt n J2 (a + 1) = 0 := by
        intro T hT
        calc proj3Opt n J2 a * (T * (proj3Opt n J' a * (S23 n).casimir * proj3Opt n J' (a + 1)) * T) *
              proj3Opt n J2 (a + 1)
            = (proj3Opt n J2 a * T * proj3Opt n J' a) * (S23 n).casimir * proj3Opt n J' (a + 1) * T *
                proj3Opt n J2 (a + 1) := by simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hT]; simp
      unfold T3Sand; simp only [Matrix.mul_add, Matrix.add_mul, h1 _ hx, h1 _ hy, h1 _ hz, add_zero]
    have hterm_J : ∀ J' : Fin (3 * n + 1), g J'.1 =
        (if J'.1 = J2 then g J2 else 0) +
        (if J'.1 = J2 + 2 then g (J2 + 2) else 0) +
        (if ¬ J2 < 2 ∧ J'.1 = J2 - 2 then g (J2 - 2) else 0) := by
      intro J'
      by_cases hJ1 : J'.1 = J2
      · have h2' : J'.1 ≠ J2 + 2 := by omega
        have h3' : ¬ (¬ J2 < 2 ∧ J'.1 = J2 - 2) := by omega
        rw [if_pos hJ1, if_neg h2', if_neg h3', hJ1, add_zero, add_zero]
      · by_cases hJ2 : J'.1 = J2 + 2
        · have h3' : ¬ (¬ J2 < 2 ∧ J'.1 = J2 - 2) := by omega
          rw [if_neg hJ1, if_pos hJ2, if_neg h3', hJ2, zero_add, add_zero]
        · by_cases hJ3 : ¬ J2 < 2 ∧ J'.1 = J2 - 2
          · rw [if_neg hJ1, if_neg hJ2, if_pos hJ3, hJ3.2, zero_add, zero_add]
          · have h3' : J2 < 2 ∨ J'.1 ≠ J2 - 2 := by tauto
            rw [if_neg hJ1, if_neg hJ2, if_neg hJ3, add_zero, add_zero, hg_zero J'.1 hJ1 hJ2 h3']
    change (∑ J' : Fin (3 * n + 1), g J'.1) = _
    simp_rw [hterm_J, Finset.sum_add_distrib]
    have hs1 : (∑ J' : Fin (3 * n + 1), if J'.1 = J2 then g J2 else 0) = g J2 := by
      rw [Finset.sum_eq_single ⟨J2, (validPair3_bounds ha).1⟩]
      · simp
      · intro J' _ hne; have : J'.1 ≠ J2 := fun h => hne (Fin.ext h); simp [this]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hs2 : (∑ J' : Fin (3 * n + 1), if J'.1 = J2 + 2 then g (J2 + 2) else 0) = g (J2 + 2) := by
      rw [Finset.sum_eq_single ⟨J2 + 2, (validPair3_bounds ha2).1⟩]
      · simp
      · intro J' _ hne; have : J'.1 ≠ J2 + 2 := fun h => hne (Fin.ext h); simp [this]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hs3 : (∑ J' : Fin (3 * n + 1), if ¬ J2 < 2 ∧ J'.1 = J2 - 2 then g (J2 - 2) else 0) =
        if J2 < 2 then 0 else g (J2 - 2) := by
      by_cases hlt2 : J2 < 2
      · simp [hlt2]
      · rw [if_neg hlt2, Finset.sum_eq_single ⟨J2 - 2, by have := (validPair3_bounds ha).1; omega⟩]
        · simp [hlt2]
        · intro J' _ hne; have : J'.1 ≠ J2 - 2 := fun h => hne (Fin.ext h); simp [this]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [hs1, hs2, hs3]
    -- Evaluate `g J2`, `g (J2 + 2)`, and `g (J2 - 2)`:
    have hT3_smul : ∀ (c : ℂ) (X : Matrix (Idx3 n) (Idx3 n) ℂ), T3Sand n (c • X) = c • T3Sand n X := by
      intro c X; unfold T3Sand; simp only [mul_smul_comm, smul_mul_assoc, ← smul_add]
    have hg0 : g J2 = ((-(Real.sqrt (betaSqR n J2 a)) : ℂ) * gammaDiag n J2 a (a + 1)) • E3 n J2 a (a + 1) := by
      dsimp only [g]
      rw [proj3Opt_S23_proj3Opt_eq_E3 ha hb, hT3_smul, mul_smul_comm, smul_mul_assoc,
        proj3Opt_T3Sand_E3_diag, smul_smul]
      unfold S23OrthEntry; rw [if_neg (by omega : a ≠ a + 1), if_pos rfl]
    have hg_up : g (J2 + 2) =
        ((-(Real.sqrt (betaSqR n (J2 + 2) a)) : ℂ) *
          ((((J2 + 3 : ℕ) : ℂ) / ((J2 + 1 : ℕ) : ℂ)) * gammaUpAB n J2 (a + 1) a)) • E3 n J2 a (a + 1) := by
      dsimp only [g]
      rw [proj3Opt_S23_proj3Opt_eq_E3 ha2 hb2, hT3_smul, mul_smul_comm, smul_mul_assoc,
        proj3Opt_T3Sand_E3_dn ha hb, smul_smul]
      unfold S23OrthEntry; rw [if_neg (by omega : a ≠ a + 1), if_pos rfl]
    have hg_dn : (if J2 < 2 then 0 else g (J2 - 2)) =
        (if hlt : 2 ≤ J2 ∧ IsValidPair3 n (J2 - 2) a ∧ IsValidPair3 n (J2 - 2) (a + 1) then
          (-(Real.sqrt (betaSqR n (J2 - 2) a)) : ℂ) * gammaUpAB n (J2 - 2) a (a + 1)
        else 0) • E3 n J2 a (a + 1) := by
      by_cases hlt : 2 ≤ J2 ∧ IsValidPair3 n (J2 - 2) a ∧ IsValidPair3 n (J2 - 2) (a + 1)
      · rcases hlt with ⟨hge2, ha_m, hb_m⟩
        rw [if_neg (by omega : ¬ J2 < 2), dif_pos ⟨hge2, ha_m, hb_m⟩]
        dsimp only [g]
        rw [proj3Opt_S23_proj3Opt_eq_E3 ha_m hb_m, hT3_smul, mul_smul_comm, smul_mul_assoc]
        have hJeq : J2 - 2 + 2 = J2 := by omega
        have hup := proj3Opt_T3Sand_E3_up (n := n) (J2 := J2 - 2) (a := a) (b := a + 1)
          (by rwa [hJeq]) (by rwa [hJeq])
        rw [hJeq] at hup
        rw [hup, smul_smul]
        unfold S23OrthEntry; rw [if_neg (by omega : a ≠ a + 1), if_pos rfl]
      · rw [dif_neg hlt, zero_smul]
        by_cases hlt2 : J2 < 2
        · rw [if_pos hlt2]
        · rw [if_neg hlt2]
          have hnot : ¬ IsValidPair3 n (J2 - 2) a ∨ ¬ IsValidPair3 n (J2 - 2) (a + 1) := by
            by_contra hc; push Not at hc; exact hlt ⟨by omega, hc.1, hc.2⟩
          dsimp only [g]
          rcases hnot with hna | hnb
          · rw [proj3Opt_eq_zero_of_not_valid hna]; unfold T3Sand; simp
          · rw [proj3Opt_eq_zero_of_not_valid hnb]; unfold T3Sand; simp
    rw [hg0, hg_up, hg_dn, ← add_smul, ← add_smul]
  -- Extract the scalar equality by multiplying by `E3 n J2 (a+1) a` and taking trace!
  rw [hLHS, hRHS] at hs
  have htr := congrArg (fun M => (E3 n J2 (a + 1) a * M).trace) hs
  simp only [mul_smul_comm, Matrix.trace_smul, E3_mul_E3 hb ha ha hb, ↓reduceIte, E3_diag,
    proj3Opt_trace hb, smul_eq_mul] at htr
  have hJne : ((J2 + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero J2)
  have hsc : (-(Real.sqrt (betaSqR n J2 a)) : ℂ) * gammaDiag n J2 a (a + 1) +
      (-(Real.sqrt (betaSqR n (J2 + 2) a)) : ℂ) *
        ((((J2 + 3 : ℕ) : ℂ) / ((J2 + 1 : ℕ) : ℂ)) * gammaUpAB n J2 (a + 1) a) +
      (if hlt : 2 ≤ J2 ∧ IsValidPair3 n (J2 - 2) a ∧ IsValidPair3 n (J2 - 2) (a + 1) then
        (-(Real.sqrt (betaSqR n (J2 - 2) a)) : ℂ) * gammaUpAB n (J2 - 2) a (a + 1)
      else 0) =
      ((((n * (n + 2) : ℕ) : ℂ) / 4) - 1) * (-(Real.sqrt (betaSqR n J2 a)) : ℂ) :=
    mul_right_cancel₀ hJne htr
  -- Divide by `-(Real.sqrt (betaSqR n J2 a)) ≠ 0` and apply `eq_of_add_eq_sum_norm`!
  have hb0_pos : 0 < betaSqR n J2 a := betaSqR_pos ha hb
  have hb0_ne : Real.sqrt (betaSqR n J2 a) ≠ 0 := (Real.sqrt_pos.mpr hb0_pos).ne'
  have hb0_cne : (-(Real.sqrt (betaSqR n J2 a)) : ℂ) ≠ 0 := by exact_mod_cast (neg_ne_zero.mpr hb0_ne)
  let rPlus : ℝ := (Real.sqrt (betaSqR n (J2 + 2) a) / Real.sqrt (betaSqR n J2 a)) *
      (((J2 + 3 : ℝ) / (J2 + 1 : ℝ)) * Real.sqrt (gammaUpR n J2 (a + 1) * gammaUpR n J2 a))
  let rMinus : ℝ := if 2 ≤ J2 ∧ IsValidPair3 n (J2 - 2) a ∧ IsValidPair3 n (J2 - 2) (a + 1) then
      (Real.sqrt (betaSqR n (J2 - 2) a) / Real.sqrt (betaSqR n J2 a)) *
        Real.sqrt (gammaUpR n (J2 - 2) a * gammaUpR n (J2 - 2) (a + 1))
    else 0
  let zPlus : ℂ := ((Real.sqrt (betaSqR n (J2 + 2) a) / Real.sqrt (betaSqR n J2 a) : ℝ) : ℂ) *
      ((((J2 + 3 : ℕ) : ℂ) / ((J2 + 1 : ℕ) : ℂ)) * gammaUpAB n J2 (a + 1) a)
  let zMinus : ℂ := if hlt : 2 ≤ J2 ∧ IsValidPair3 n (J2 - 2) a ∧ IsValidPair3 n (J2 - 2) (a + 1) then
      ((Real.sqrt (betaSqR n (J2 - 2) a) / Real.sqrt (betaSqR n J2 a) : ℝ) : ℂ) *
        gammaUpAB n (J2 - 2) a (a + 1)
    else 0
  have hz_sum : zPlus + zMinus = ((((n * (n + 2) : ℕ) : ℂ) / 4) - 1) - gammaDiag n J2 a (a + 1) := by
    have hmul : (-(Real.sqrt (betaSqR n J2 a)) : ℂ) * (zPlus + zMinus) =
        (-(Real.sqrt (betaSqR n J2 a)) : ℂ) * (((((n * (n + 2) : ℕ) : ℂ) / 4) - 1) - gammaDiag n J2 a (a + 1)) := by
      have hP : (-(Real.sqrt (betaSqR n J2 a)) : ℂ) * zPlus =
          (-(Real.sqrt (betaSqR n (J2 + 2) a)) : ℂ) *
            ((((J2 + 3 : ℕ) : ℂ) / ((J2 + 1 : ℕ) : ℂ)) * gammaUpAB n J2 (a + 1) a) := by
        dsimp only [zPlus]; push_cast
        have hneC : (Real.sqrt (betaSqR n J2 a) : ℂ) ≠ 0 := by exact_mod_cast hb0_ne
        field_simp [hneC]
      have hM : (-(Real.sqrt (betaSqR n J2 a)) : ℂ) * zMinus =
          if hlt : 2 ≤ J2 ∧ IsValidPair3 n (J2 - 2) a ∧ IsValidPair3 n (J2 - 2) (a + 1) then
            (-(Real.sqrt (betaSqR n (J2 - 2) a)) : ℂ) * gammaUpAB n (J2 - 2) a (a + 1)
          else 0 := by
        dsimp only [zMinus]; split_ifs with hlt
        · push_cast
          have hneC : (Real.sqrt (betaSqR n J2 a) : ℂ) ≠ 0 := by exact_mod_cast hb0_ne
          field_simp [hneC]
        · ring
      rw [mul_add, hP, hM]; linear_combination hsc
    exact mul_left_cancel₀ hb0_cne hmul
  -- Algebraic identity: `rPlus + rMinus = (n(n+2)/4 - 1) - gammaDiag n J2 a (a+1)`!
  have hJ1_ge : 1 ≤ J2 := by
    rcases ha with ⟨_, _, h1a, h2a, _⟩
    rcases hb with ⟨_, _, h1b, h2b, _⟩
    omega
  have hrPlus_pos : 0 ≤ rPlus := by
    dsimp only [rPlus]
    have h1 : 0 ≤ Real.sqrt (betaSqR n (J2 + 2) a) / Real.sqrt (betaSqR n J2 a) :=
      div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have h2 : 0 ≤ ((J2 + 3 : ℝ) / (J2 + 1 : ℝ)) := div_nonneg (by positivity) (by positivity)
    exact mul_nonneg h1 (mul_nonneg h2 (Real.sqrt_nonneg _))
  have hrMinus_pos : 0 ≤ rMinus := by
    dsimp only [rMinus]; split_ifs
    · exact mul_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    · exact le_refl 0
  let rpRat : ℝ := (((J2 + n + 4 : ℝ) ^ 2 - 4 * (a + 1 : ℝ) ^ 2) *
      (4 * (a + 1 : ℝ) ^ 2 - ((J2 + 2 : ℝ) - (n : ℝ)) ^ 2)) /
      (32 * ((J2 : ℝ) + 1) * ((J2 : ℝ) + 2))
  have hrpRat_nonneg : 0 ≤ rpRat := by
    rcases ha2 with ⟨_, _, _, _, h3a2⟩
    rcases hb2 with ⟨_, _, h1b2, h2b2, _⟩
    rcases ha with ⟨_, _, _, _, h3a⟩
    dsimp only [rpRat]
    have hf1 : 0 ≤ (J2 + n + 4 : ℝ) ^ 2 - 4 * (a + 1 : ℝ) ^ 2 := by
      have : 2 * (a + 1 : ℝ) ≤ (J2 + n + 4 : ℝ) := by exact_mod_cast (show 2 * (a + 1) ≤ J2 + n + 4 by omega)
      nlinarith
    have hf2 : 0 ≤ 4 * (a + 1 : ℝ) ^ 2 - ((J2 + 2 : ℝ) - (n : ℝ)) ^ 2 := by
      have hle1 : (J2 + 2 : ℝ) - (n : ℝ) ≤ 2 * (a + 1 : ℝ) := by
        have : (J2 : ℤ) + 2 - (n : ℤ) ≤ 2 * ((a : ℤ) + 1) := by omega
        exact_mod_cast this
      have hle2 : -(2 * (a + 1 : ℝ)) ≤ (J2 + 2 : ℝ) - (n : ℝ) := by
        have : -(2 * ((a : ℤ) + 1)) ≤ (J2 : ℤ) + 2 - (n : ℤ) := by omega
        exact_mod_cast this
      nlinarith
    exact div_nonneg (mul_nonneg hf1 hf2) (by positivity)
  have hrPlus_eq : rPlus = rpRat := by
    have hsq_eq : rPlus * rPlus = rpRat * rpRat := by
      dsimp only [rPlus, rpRat]
      have hb2_pos : 0 < betaSqR n (J2 + 2) a := betaSqR_pos ha2 hb2
      have hg1_pos : 0 < gammaUpR n J2 a := gammaUpR_pos ha ha2
      have hg2_pos : 0 < gammaUpR n J2 (a + 1) := gammaUpR_pos hb hb2
      have h1 : (Real.sqrt (betaSqR n (J2 + 2) a) / Real.sqrt (betaSqR n J2 a)) *
          (Real.sqrt (betaSqR n (J2 + 2) a) / Real.sqrt (betaSqR n J2 a)) =
          betaSqR n (J2 + 2) a / betaSqR n J2 a := by
        rw [div_mul_div_comm, Real.mul_self_sqrt hb2_pos.le, Real.mul_self_sqrt hb0_pos.le]
      have h2 : Real.sqrt (gammaUpR n J2 (a + 1) * gammaUpR n J2 a) *
          Real.sqrt (gammaUpR n J2 (a + 1) * gammaUpR n J2 a) =
          gammaUpR n J2 (a + 1) * gammaUpR n J2 a :=
        Real.mul_self_sqrt (mul_nonneg hg2_pos.le hg1_pos.le)
      have hL : (Real.sqrt (betaSqR n (J2 + 2) a) / Real.sqrt (betaSqR n J2 a) *
            ((J2 + 3 : ℝ) / (J2 + 1 : ℝ) * Real.sqrt (gammaUpR n J2 (a + 1) * gammaUpR n J2 a))) *
          (Real.sqrt (betaSqR n (J2 + 2) a) / Real.sqrt (betaSqR n J2 a) *
            ((J2 + 3 : ℝ) / (J2 + 1 : ℝ) * Real.sqrt (gammaUpR n J2 (a + 1) * gammaUpR n J2 a))) =
          (betaSqR n (J2 + 2) a / betaSqR n J2 a) * (((J2 + 3 : ℝ) / (J2 + 1 : ℝ)) ^ 2) *
            (gammaUpR n J2 (a + 1) * gammaUpR n J2 a) := by
        calc _ = ((Real.sqrt (betaSqR n (J2 + 2) a) / Real.sqrt (betaSqR n J2 a)) *
                  (Real.sqrt (betaSqR n (J2 + 2) a) / Real.sqrt (betaSqR n J2 a))) *
                (((J2 + 3 : ℝ) / (J2 + 1 : ℝ)) ^ 2) *
                (Real.sqrt (gammaUpR n J2 (a + 1) * gammaUpR n J2 a) *
                  Real.sqrt (gammaUpR n J2 (a + 1) * gammaUpR n J2 a)) := by ring
          _ = _ := by rw [h1, h2]
      rw [hL]
      unfold betaSqR gammaUpR
      have hd1 : (64 * (2 * (a : ℝ) + 1) * (2 * (a : ℝ) + 3)) ≠ 0 := by positivity
      have hd2 : (32 * ((J2 : ℝ) + 2) * ((J2 : ℝ) + 3)) ≠ 0 := by positivity
      have hd3 : ((J2 : ℝ) + 1) ≠ 0 := by positivity
      have hd4 : (32 * ((J2 : ℝ) + 1) * ((J2 : ℝ) + 2)) ≠ 0 := by positivity
      have hb0_num : ((n + 1 : ℝ) ^ 2 - (a + 1 : ℝ) ^ 2) *
          ((J2 + n + 2 : ℝ) ^ 2 - 4 * (a + 1 : ℝ) ^ 2) *
          (4 * (a + 1 : ℝ) ^ 2 - ((J2 : ℝ) - (n : ℝ)) ^ 2) ≠ 0 := by
        have hpos : 0 < ((n + 1 : ℝ) ^ 2 - (a + 1 : ℝ) ^ 2) *
            ((J2 + n + 2 : ℝ) ^ 2 - 4 * (a + 1 : ℝ) ^ 2) *
            (4 * (a + 1 : ℝ) ^ 2 - ((J2 : ℝ) - (n : ℝ)) ^ 2) := by
          have := betaSqR_pos ha hb; unfold betaSqR at this
          have hden : (0 : ℝ) < 64 * (2 * (a : ℝ) + 1) * (2 * (a : ℝ) + 3) := by positivity
          exact (div_pos_iff_of_pos_right hden).mp this
        exact hpos.ne'
      have hrat_eq :
          (((n + 1 : ℝ) ^ 2 - (a + 1 : ℝ) ^ 2) *
            (((J2 + 2 : ℝ) + n + 2) ^ 2 - 4 * (a + 1 : ℝ) ^ 2) *
            (4 * (a + 1 : ℝ) ^ 2 - ((J2 + 2 : ℝ) - n) ^ 2) /
            (64 * (2 * (a : ℝ) + 1) * (2 * (a : ℝ) + 3)) /
          (((n + 1 : ℝ) ^ 2 - (a + 1 : ℝ) ^ 2) *
            ((J2 + n + 2 : ℝ) ^ 2 - 4 * (a + 1 : ℝ) ^ 2) *
            (4 * (a + 1 : ℝ) ^ 2 - ((J2 : ℝ) - n) ^ 2) /
            (64 * (2 * (a : ℝ) + 1) * (2 * (a : ℝ) + 3)))) *
          (((J2 + 3 : ℝ) / (J2 + 1 : ℝ)) ^ 2) *
          ((((J2 + 2 : ℝ) ^ 2 - (2 * ((a : ℝ) + 1) - n) ^ 2) *
            ((2 * ((a : ℝ) + 1) + n + 2) ^ 2 - (J2 + 2 : ℝ) ^ 2) /
            (32 * ((J2 : ℝ) + 2) * ((J2 : ℝ) + 3))) *
          (((J2 + 2 : ℝ) ^ 2 - (2 * (a : ℝ) - n) ^ 2) *
            ((2 * (a : ℝ) + n + 2) ^ 2 - (J2 + 2 : ℝ) ^ 2) /
            (32 * ((J2 : ℝ) + 2) * ((J2 : ℝ) + 3)))) =
          ((((J2 + n + 4 : ℝ) ^ 2 - 4 * (a + 1 : ℝ) ^ 2) *
            (4 * (a + 1 : ℝ) ^ 2 - ((J2 + 2 : ℝ) - n) ^ 2)) /
            (32 * ((J2 : ℝ) + 1) * ((J2 : ℝ) + 2))) *
          ((((J2 + n + 4 : ℝ) ^ 2 - 4 * (a + 1 : ℝ) ^ 2) *
            (4 * (a + 1 : ℝ) ^ 2 - ((J2 + 2 : ℝ) - n) ^ 2)) /
            (32 * ((J2 : ℝ) + 1) * ((J2 : ℝ) + 2))) := by
        rw [div_div_div_cancel_right₀ hd1]
        have hmul_div : ∀ (p1 q1 p2 q2 p3 q3 p4 q4 r1 s1 : ℝ),
            q1 ≠ 0 → q2 ≠ 0 → q3 ≠ 0 → q4 ≠ 0 → s1 ≠ 0 →
            p1 * p2 * p3 * p4 * s1 = r1 * (q1 * q2 * q3 * q4) →
            (p1 / q1) * (p2 / q2) * ((p3 / q3) * (p4 / q4)) = r1 / s1 := by
          intro p1 q1 p2 q2 p3 q3 p4 q4 r1 s1 hq1 hq2 hq3 hq4 hs1 hmul
          rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm, div_eq_div_iff (mul_ne_zero (mul_ne_zero hq1 hq2) (mul_ne_zero hq3 hq4)) hs1]
          linarith [hmul, show p1 * p2 * (p3 * p4) * s1 = p1 * p2 * p3 * p4 * s1 by ring,
            show r1 * (q1 * q2 * (q3 * q4)) = r1 * (q1 * q2 * q3 * q4) by ring]
        rw [div_pow]
        conv_rhs => rw [div_mul_div_comm]
        refine hmul_div _ _ _ _ _ _ _ _ _ _ hb0_num (pow_ne_zero 2 hd3) hd2 hd2 (mul_ne_zero hd4 hd4) ?_
        have hfac1 : ((J2 + 2 : ℝ) ^ 2 - (2 * ((a : ℝ) + 1) - n) ^ 2) *
            ((2 * (a : ℝ) + n + 2) ^ 2 - (J2 + 2 : ℝ) ^ 2) =
            ((J2 + n + 2 : ℝ) ^ 2 - 4 * (a + 1 : ℝ) ^ 2) *
            (4 * (a + 1 : ℝ) ^ 2 - ((J2 + 2 : ℝ) - n) ^ 2) := by ring
        have hfac2 : ((2 * ((a : ℝ) + 1) + n + 2) ^ 2 - (J2 + 2 : ℝ) ^ 2) *
            ((J2 + 2 : ℝ) ^ 2 - (2 * (a : ℝ) - n) ^ 2) =
            (4 * (a + 1 : ℝ) ^ 2 - ((J2 : ℝ) - n) ^ 2) *
            ((J2 + n + 4 : ℝ) ^ 2 - 4 * (a + 1 : ℝ) ^ 2) := by ring
        have hfac3 : (((J2 + 2 : ℝ) + n + 2) ^ 2 - 4 * (a + 1 : ℝ) ^ 2) =
            ((J2 + n + 4 : ℝ) ^ 2 - 4 * (a + 1 : ℝ) ^ 2) := by ring
        have hfac4 : ((J2 + 3 : ℝ) ^ 2 * ((32 * ((J2 : ℝ) + 1) * ((J2 : ℝ) + 2)) *
            (32 * ((J2 : ℝ) + 1) * ((J2 : ℝ) + 2)))) =
            ((J2 + 1 : ℝ) ^ 2 * (32 * ((J2 : ℝ) + 2) * ((J2 : ℝ) + 3)) *
            (32 * ((J2 : ℝ) + 2) * ((J2 : ℝ) + 3))) := by ring
        rw [hfac3]
        have hring : ∀ (F0 F1 F2 F3 F4 G1 G2 G3 G4 D1 D2 J1 J3 : ℝ),
            G1 * G2 = F3 * F2 → G3 * G4 = F4 * F1 → J3 ^ 2 * (D1 * D1) = J1 ^ 2 * D2 * D2 →
            F0 * F1 * F2 * J3 ^ 2 * (G1 * G3) * (G4 * G2) * (D1 * D1) =
            (F1 * F2 * (F1 * F2)) * (F0 * F3 * F4 * J1 ^ 2 * D2 * D2) := by
          intro F0 F1 F2 F3 F4 G1 G2 G3 G4 D1 D2 J1 J3 h1 h2 h4
          calc F0 * F1 * F2 * J3 ^ 2 * (G1 * G3) * (G4 * G2) * (D1 * D1)
              = F0 * F1 * F2 * (G1 * G2) * (G3 * G4) * (J3 ^ 2 * (D1 * D1)) := by ring
            _ = F0 * F1 * F2 * (F3 * F2) * (F4 * F1) * (J1 ^ 2 * D2 * D2) := by rw [h1, h2, h4]
            _ = (F1 * F2 * (F1 * F2)) * (F0 * F3 * F4 * J1 ^ 2 * D2 * D2) := by ring
        exact hring _ _ _ _ _ _ _ _ _ _ _ _ _ hfac1 hfac2 hfac4
      simpa only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] using hrat_eq
    exact eq_of_sq_eq hrPlus_pos hrpRat_nonneg hsq_eq
  have hrMinus_eq : rMinus =
      if 2 ≤ J2 then
        (((J2 + n : ℝ) ^ 2 - 4 * (a + 1 : ℝ) ^ 2) *
         (4 * (a + 1 : ℝ) ^ 2 - ((J2 - 2 : ℝ) - (n : ℝ)) ^ 2)) /
        (32 * (J2 : ℝ) * ((J2 : ℝ) + 1))
      else 0 := by
    by_cases hge2 : 2 ≤ J2
    · rw [if_pos hge2]
      have hJsubR : ((J2 - 2 : ℕ) : ℝ) = (J2 : ℝ) - 2 := Nat.cast_sub hge2
      let rmRat : ℝ := (((J2 + n : ℝ) ^ 2 - 4 * (a + 1 : ℝ) ^ 2) *
          (4 * (a + 1 : ℝ) ^ 2 - ((J2 - 2 : ℝ) - (n : ℝ)) ^ 2)) /
          (32 * (J2 : ℝ) * ((J2 : ℝ) + 1))
      by_cases hval : IsValidPair3 n (J2 - 2) a ∧ IsValidPair3 n (J2 - 2) (a + 1)
      · dsimp only [rMinus]
        rw [if_pos ⟨hge2, hval.1, hval.2⟩]
        have hrm_nonneg : 0 ≤ rmRat := by
          rcases hval.1 with ⟨_, _, _, h2am, _⟩
          rcases hval.2 with ⟨_, _, h1bm, _, _⟩
          rcases ha with ⟨_, _, _, _, h3a⟩
          dsimp only [rmRat]
          have hf1 : 0 ≤ (J2 + n : ℝ) ^ 2 - 4 * (a + 1 : ℝ) ^ 2 := by
            have : 2 * (a + 1 : ℝ) ≤ (J2 + n : ℝ) := by exact_mod_cast (show 2 * (a + 1) ≤ J2 + n by omega)
            nlinarith
          have hf2 : 0 ≤ 4 * (a + 1 : ℝ) ^ 2 - ((J2 - 2 : ℝ) - (n : ℝ)) ^ 2 := by
            have hle1 : (J2 - 2 : ℝ) - (n : ℝ) ≤ 2 * (a + 1 : ℝ) := by
              have : (J2 : ℤ) - 2 - (n : ℤ) ≤ 2 * ((a : ℤ) + 1) := by omega
              exact_mod_cast this
            have hle2 : -(2 * (a + 1 : ℝ)) ≤ (J2 - 2 : ℝ) - (n : ℝ) := by
              have : -(2 * ((a : ℤ) + 1)) ≤ (J2 : ℤ) - 2 - (n : ℤ) := by omega
              exact_mod_cast this
            nlinarith
          exact div_nonneg (mul_nonneg hf1 hf2) (by positivity)
        have hsq_eq :
            ((Real.sqrt (betaSqR n (J2 - 2) a) / Real.sqrt (betaSqR n J2 a)) *
              Real.sqrt (gammaUpR n (J2 - 2) a * gammaUpR n (J2 - 2) (a + 1))) *
            ((Real.sqrt (betaSqR n (J2 - 2) a) / Real.sqrt (betaSqR n J2 a)) *
              Real.sqrt (gammaUpR n (J2 - 2) a * gammaUpR n (J2 - 2) (a + 1))) = rmRat * rmRat := by
          have hbm_pos : 0 < betaSqR n (J2 - 2) a := betaSqR_pos hval.1 hval.2
          have hJeq : J2 - 2 + 2 = J2 := by omega
          have hgm1_pos : 0 < gammaUpR n (J2 - 2) a := gammaUpR_pos hval.1 (by rwa [hJeq])
          have hgm2_pos : 0 < gammaUpR n (J2 - 2) (a + 1) := gammaUpR_pos hval.2 (by rwa [hJeq])
          have h1 : (Real.sqrt (betaSqR n (J2 - 2) a) / Real.sqrt (betaSqR n J2 a)) *
              (Real.sqrt (betaSqR n (J2 - 2) a) / Real.sqrt (betaSqR n J2 a)) =
              betaSqR n (J2 - 2) a / betaSqR n J2 a := by
            rw [div_mul_div_comm, Real.mul_self_sqrt hbm_pos.le, Real.mul_self_sqrt hb0_pos.le]
          have h2 : Real.sqrt (gammaUpR n (J2 - 2) a * gammaUpR n (J2 - 2) (a + 1)) *
              Real.sqrt (gammaUpR n (J2 - 2) a * gammaUpR n (J2 - 2) (a + 1)) =
              gammaUpR n (J2 - 2) a * gammaUpR n (J2 - 2) (a + 1) :=
            Real.mul_self_sqrt (mul_nonneg hgm1_pos.le hgm2_pos.le)
          have hL : ((Real.sqrt (betaSqR n (J2 - 2) a) / Real.sqrt (betaSqR n J2 a)) *
                Real.sqrt (gammaUpR n (J2 - 2) a * gammaUpR n (J2 - 2) (a + 1))) *
              ((Real.sqrt (betaSqR n (J2 - 2) a) / Real.sqrt (betaSqR n J2 a)) *
                Real.sqrt (gammaUpR n (J2 - 2) a * gammaUpR n (J2 - 2) (a + 1))) =
              (betaSqR n (J2 - 2) a / betaSqR n J2 a) *
                (gammaUpR n (J2 - 2) a * gammaUpR n (J2 - 2) (a + 1)) := by
            calc _ = ((Real.sqrt (betaSqR n (J2 - 2) a) / Real.sqrt (betaSqR n J2 a)) *
                      (Real.sqrt (betaSqR n (J2 - 2) a) / Real.sqrt (betaSqR n J2 a))) *
                    (Real.sqrt (gammaUpR n (J2 - 2) a * gammaUpR n (J2 - 2) (a + 1)) *
                      Real.sqrt (gammaUpR n (J2 - 2) a * gammaUpR n (J2 - 2) (a + 1))) := by ring
              _ = _ := by rw [h1, h2]
          rw [hL]
          dsimp only [rmRat]; unfold betaSqR gammaUpR
          have hd1 : (64 * (2 * (a : ℝ) + 1) * (2 * (a : ℝ) + 3)) ≠ 0 := by positivity
          have hdJ : (J2 : ℝ) ≠ 0 := by positivity
          have hdJ1 : ((J2 : ℝ) + 1) ≠ 0 := by positivity
          have hd2 : (32 * (J2 : ℝ) * ((J2 : ℝ) + 1)) ≠ 0 := by positivity
          have hb0_num : ((n + 1 : ℝ) ^ 2 - (a + 1 : ℝ) ^ 2) *
              ((J2 + n + 2 : ℝ) ^ 2 - 4 * (a + 1 : ℝ) ^ 2) *
              (4 * (a + 1 : ℝ) ^ 2 - ((J2 : ℝ) - (n : ℝ)) ^ 2) ≠ 0 := by
            have hpos : 0 < ((n + 1 : ℝ) ^ 2 - (a + 1 : ℝ) ^ 2) *
                ((J2 + n + 2 : ℝ) ^ 2 - 4 * (a + 1 : ℝ) ^ 2) *
                (4 * (a + 1 : ℝ) ^ 2 - ((J2 : ℝ) - (n : ℝ)) ^ 2) := by
              have := betaSqR_pos ha hb; unfold betaSqR at this
              have hden : (0 : ℝ) < 64 * (2 * (a : ℝ) + 1) * (2 * (a : ℝ) + 3) := by positivity
              exact (div_pos_iff_of_pos_right hden).mp this
            exact hpos.ne'
          simp only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, hJsubR]
          rw [div_div_div_cancel_right₀ hd1]
          have hJ_simp1 : (J2 : ℝ) - 2 + 2 = (J2 : ℝ) := by ring
          have hJ_simp2 : (J2 : ℝ) - 2 + 3 = (J2 : ℝ) + 1 := by ring
          rw [hJ_simp1, hJ_simp2]
          have hmul_div3 : ∀ (p1 q1 p2 q2 p3 q3 r1 s1 : ℝ),
              q1 ≠ 0 → q2 ≠ 0 → q3 ≠ 0 → s1 ≠ 0 →
              p1 * p2 * p3 * s1 = r1 * (q1 * q2 * q3) →
              (p1 / q1) * ((p2 / q2) * (p3 / q3)) = r1 / s1 := by
            intro p1 q1 p2 q2 p3 q3 r1 s1 hq1 hq2 hq3 hs1 hmul
            rw [div_mul_div_comm, div_mul_div_comm, div_eq_div_iff (mul_ne_zero hq1 (mul_ne_zero hq2 hq3)) hs1]
            linarith [hmul, show p1 * (p2 * p3) * s1 = p1 * p2 * p3 * s1 by ring,
              show r1 * (q1 * (q2 * q3)) = r1 * (q1 * q2 * q3) by ring]
          conv_rhs => rw [div_mul_div_comm]
          refine hmul_div3 _ _ _ _ _ _ _ _ hb0_num hd2 hd2 (mul_ne_zero hd2 hd2) ?_
          have hfac1 : ((J2 : ℝ) ^ 2 - (2 * ((a : ℝ) + 1) - n) ^ 2) *
              ((2 * (a : ℝ) + n + 2) ^ 2 - (J2 : ℝ) ^ 2) =
              ((J2 + n : ℝ) ^ 2 - 4 * (a + 1 : ℝ) ^ 2) *
              (4 * (a + 1 : ℝ) ^ 2 - ((J2 : ℝ) - n) ^ 2) := by ring
          have hfac2 : ((2 * ((a : ℝ) + 1) + n + 2) ^ 2 - (J2 : ℝ) ^ 2) *
              ((J2 : ℝ) ^ 2 - (2 * (a : ℝ) - n) ^ 2) =
              (4 * (a + 1 : ℝ) ^ 2 - ((J2 - 2 : ℝ) - n) ^ 2) *
              ((J2 + n + 2 : ℝ) ^ 2 - 4 * (a + 1 : ℝ) ^ 2) := by ring
          have hfac3 : (((J2 : ℝ) - 2 + n + 2) ^ 2 - 4 * (a + 1 : ℝ) ^ 2) =
              ((J2 + n : ℝ) ^ 2 - 4 * (a + 1 : ℝ) ^ 2) := by ring
          rw [hfac3]
          have hring : ∀ (F0 F1 F2 F3 F4 G1 G2 G3 G4 D2 : ℝ),
              G1 * G2 = F1 * F4 → G3 * G4 = F2 * F3 →
              F0 * F1 * F2 * (G4 * G2) * (G1 * G3) * (D2 * D2) =
              (F1 * F2 * (F1 * F2)) * (F0 * F3 * F4 * D2 * D2) := by
            intro F0 F1 F2 F3 F4 G1 G2 G3 G4 D2 h1 h2
            calc F0 * F1 * F2 * (G4 * G2) * (G1 * G3) * (D2 * D2)
                = F0 * F1 * F2 * (G1 * G2) * (G3 * G4) * (D2 * D2) := by ring
              _ = F0 * F1 * F2 * (F1 * F4) * (F2 * F3) * (D2 * D2) := by rw [h1, h2]
              _ = (F1 * F2 * (F1 * F2)) * (F0 * F3 * F4 * D2 * D2) := by ring
          exact hring _ _ _ _ _ _ _ _ _ _ hfac1 hfac2
        have hpos_lhs : 0 ≤ (Real.sqrt (betaSqR n (J2 - 2) a) / Real.sqrt (betaSqR n J2 a)) *
            Real.sqrt (gammaUpR n (J2 - 2) a * gammaUpR n (J2 - 2) (a + 1)) :=
          mul_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
        exact eq_of_sq_eq hpos_lhs hrm_nonneg hsq_eq
      · -- At lower boundary, `rMinus = 0 = rmRat`!
        dsimp only [rMinus]
        rw [if_neg (fun hc => hval ⟨hc.2.1, hc.2.2⟩)]
        rcases ha with ⟨ha0, hpar, h1a, h2a, h3a⟩
        rcases hb with ⟨hb0, _, h1b, h2b, h3b⟩
        have hbdry : 2 * (a + 1) = J2 + n ∨ n = J2 + 2 * a := by
          by_contra hc; push Not at hc
          apply hval
          constructor <;> unfold IsValidPair3 <;> omega
        rcases hbdry with h1' | h2'
        · have : (J2 + n : ℝ) = 2 * (a + 1 : ℝ) := by exact_mod_cast h1'.symm
          rw [this]; ring
        · have : (J2 - 2 : ℝ) - (n : ℝ) = -(2 * (a + 1 : ℝ)) := by
            have : (J2 : ℤ) - 2 - (n : ℤ) = -(2 * ((a : ℤ) + 1)) := by omega
            exact_mod_cast this
          rw [this]; ring
    · dsimp only [rMinus]; rw [if_neg hge2, if_neg (fun hc => hge2 hc.1)]
  have hr_sum_real : ((rPlus + rMinus : ℝ) : ℂ) =
      ((((n * (n + 2) : ℕ) : ℂ) / 4) - 1) - gammaDiag n J2 a (a + 1) := by
    rw [hrPlus_eq, hrMinus_eq]
    unfold gammaDiag
    have hJne0 : J2 ≠ 0 := by omega
    rw [if_neg hJne0]
    by_cases hge2 : 2 ≤ J2
    · rw [if_pos hge2]
      dsimp only [rpRat]
      have hdJ : (J2 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hJne0
      have hdJ1 : ((J2 : ℂ) + 1) ≠ 0 := by
        have : (J2 : ℂ) + 1 = ((J2 + 1 : ℕ) : ℂ) := by push_cast; rfl
        rw [this]; exact_mod_cast (Nat.succ_ne_zero J2)
      have hdJ2 : ((J2 : ℂ) + 2) ≠ 0 := by
        have : (J2 : ℂ) + 2 = ((J2 + 2 : ℕ) : ℂ) := by push_cast; rfl
        rw [this]; exact_mod_cast (by omega : J2 + 2 ≠ 0)
      push_cast
      field_simp [hdJ, hdJ1, hdJ2]
      ring
    · -- `J2 = 1`: `2 * a + 1 = n`!
      have hJ1 : J2 = 1 := by omega
      subst hJ1
      have h2an : 2 * a + 1 = n := by
        rcases ha with ⟨_, _, h1a, h2a, _⟩
        rcases hb with ⟨_, _, h1b, h2b, _⟩
        omega
      rw [if_neg (by omega : ¬ 2 ≤ 1), add_zero]
      dsimp only [rpRat]
      have hnc : (n : ℂ) = 2 * (a : ℂ) + 1 := by exact_mod_cast h2an.symm
      push_cast; rw [hnc]; ring
  -- Verify `Complex.normSq zPlus = rPlus * rPlus` and `Complex.normSq zMinus = rMinus * rMinus`:
  have hnormPlus : Complex.normSq zPlus = rPlus * rPlus := by
    dsimp only [zPlus, rPlus]
    have h1 : Complex.normSq (gammaUpAB n J2 (a + 1) a) = gammaUpR n J2 (a + 1) * gammaUpR n J2 a :=
      gammaUpAB_normSq hb ha hb2 ha2
    have h2 : (((J2 + 3 : ℕ) : ℂ) / ((J2 + 1 : ℕ) : ℂ)) = (((J2 + 3 : ℝ) / (J2 + 1 : ℝ) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [h2, map_mul, map_mul, Complex.normSq_ofReal, Complex.normSq_ofReal, h1]
    have hge0 : 0 ≤ gammaUpR n J2 (a + 1) * gammaUpR n J2 a :=
      mul_nonneg (gammaUpR_pos hb hb2).le (gammaUpR_pos ha ha2).le
    have hsq := Real.mul_self_sqrt hge0
    calc _ = (Real.sqrt (betaSqR n (J2 + 2) a) / Real.sqrt (betaSqR n J2 a)) ^ 2 *
            ((J2 + 3 : ℝ) / (J2 + 1 : ℝ)) ^ 2 *
            (Real.sqrt (gammaUpR n J2 (a + 1) * gammaUpR n J2 a) *
              Real.sqrt (gammaUpR n J2 (a + 1) * gammaUpR n J2 a)) := by rw [hsq]; ring
      _ = _ := by ring
  have hnormMinus : Complex.normSq zMinus = rMinus * rMinus := by
    dsimp only [zMinus, rMinus]
    split_ifs with hlt
    · rcases hlt with ⟨hge2, ha_m, hb_m⟩
      have hJeq : J2 - 2 + 2 = J2 := by omega
      have h1 : Complex.normSq (gammaUpAB n (J2 - 2) a (a + 1)) =
          gammaUpR n (J2 - 2) a * gammaUpR n (J2 - 2) (a + 1) :=
        gammaUpAB_normSq ha_m hb_m (by rwa [hJeq]) (by rwa [hJeq])
      rw [map_mul, Complex.normSq_ofReal, h1]
      have hge0 : 0 ≤ gammaUpR n (J2 - 2) a * gammaUpR n (J2 - 2) (a + 1) :=
        mul_nonneg (gammaUpR_pos ha_m (by rwa [hJeq])).le (gammaUpR_pos hb_m (by rwa [hJeq])).le
      have hsq := Real.mul_self_sqrt hge0
      calc _ = (Real.sqrt (betaSqR n (J2 - 2) a) / Real.sqrt (betaSqR n J2 a)) ^ 2 *
              (Real.sqrt (gammaUpR n (J2 - 2) a * gammaUpR n (J2 - 2) (a + 1)) *
                Real.sqrt (gammaUpR n (J2 - 2) a * gammaUpR n (J2 - 2) (a + 1))) := by rw [hsq]; ring
        _ = _ := by ring
    · simp
  -- Conclude `zPlus = (rPlus : ℂ)` via `eq_of_add_eq_sum_norm`!
  have hzPlus_eq : zPlus = (rPlus : ℂ) :=
    (eq_of_add_eq_sum_norm hrPlus_pos hrMinus_pos hnormPlus hnormMinus (hz_sum.trans hr_sum_real.symm)).1
  have hgam_rev : gammaUpAB n J2 (a + 1) a = (Real.sqrt (gammaUpR n J2 (a + 1) * gammaUpR n J2 a) : ℂ) := by
    dsimp only [zPlus, rPlus] at hzPlus_eq
    have hfac_ne : (((Real.sqrt (betaSqR n (J2 + 2) a) / Real.sqrt (betaSqR n J2 a) : ℝ) : ℂ) *
        (((J2 + 3 : ℕ) : ℂ) / ((J2 + 1 : ℕ) : ℂ))) ≠ 0 := by
      have h1 : Real.sqrt (betaSqR n (J2 + 2) a) / Real.sqrt (betaSqR n J2 a) ≠ 0 :=
        div_ne_zero (Real.sqrt_pos.mpr (betaSqR_pos ha2 hb2)).ne' hb0_ne
      have h2 : (((J2 + 3 : ℕ) : ℂ) / ((J2 + 1 : ℕ) : ℂ)) ≠ 0 :=
        div_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))
      exact mul_ne_zero (by exact_mod_cast h1) h2
    have hrew : (((Real.sqrt (betaSqR n (J2 + 2) a) / Real.sqrt (betaSqR n J2 a) : ℝ) : ℂ) *
          (((J2 + 3 : ℕ) : ℂ) / ((J2 + 1 : ℕ) : ℂ))) * gammaUpAB n J2 (a + 1) a =
        (((Real.sqrt (betaSqR n (J2 + 2) a) / Real.sqrt (betaSqR n J2 a) : ℝ) : ℂ) *
          (((J2 + 3 : ℕ) : ℂ) / ((J2 + 1 : ℕ) : ℂ))) *
          (Real.sqrt (gammaUpR n J2 (a + 1) * gammaUpR n J2 a) : ℂ) := by
      calc _ = ((Real.sqrt (betaSqR n (J2 + 2) a) / Real.sqrt (betaSqR n J2 a) : ℝ) : ℂ) *
              ((((J2 + 3 : ℕ) : ℂ) / ((J2 + 1 : ℕ) : ℂ)) * gammaUpAB n J2 (a + 1) a) := by ring
        _ = ((Real.sqrt (betaSqR n (J2 + 2) a) / Real.sqrt (betaSqR n J2 a) *
              ((J2 + 3 : ℝ) / (J2 + 1 : ℝ) * Real.sqrt (gammaUpR n J2 (a + 1) * gammaUpR n J2 a)) : ℝ) : ℂ) :=
              hzPlus_eq
        _ = _ := by push_cast; ring
    exact mul_left_cancel₀ hfac_ne hrew
  rw [gammaUpAB_swap n J2 (a + 1) a, hgam_rev, mul_comm (gammaUpR n J2 (a + 1))]
  simp [Complex.conj_ofReal]

/-- **Step 4 (`gammaUpAB_eq`)**: Telescoping from `b = a + 1` to ALL valid `(J2, a, b)`:
`gammaUpAB n J2 a b = √(gammaUpR n J2 a * gammaUpR n J2 b)`! -/
theorem gammaUpAB_eq {n J2 a b : ℕ}
    (ha : IsValidPair3 n J2 a) (hb : IsValidPair3 n J2 b)
    (ha2 : IsValidPair3 n (J2 + 2) a) (hb2 : IsValidPair3 n (J2 + 2) b) :
    gammaUpAB n J2 a b = (Real.sqrt (gammaUpR n J2 a * gammaUpR n J2 b) : ℂ) := by
  have hle : ∀ (c k : ℕ), IsValidPair3 n J2 c → IsValidPair3 n J2 (c + k) →
      IsValidPair3 n (J2 + 2) c → IsValidPair3 n (J2 + 2) (c + k) →
      gammaUpAB n J2 c (c + k) = (Real.sqrt (gammaUpR n J2 c * gammaUpR n J2 (c + k)) : ℂ) := by
    intro c k
    induction k with
    | zero =>
      intro hc _ hc2 _
      simp only [Nat.add_zero]
      unfold gammaUpAB
      rw [E3_diag, E3_diag]
      have htr : (proj3Opt n (J2 + 2) c * T3Sand n (proj3Opt n J2 c)).trace =
          (proj3Opt n (J2 + 2) c * T3Sand n (proj3Opt n J2 c) * proj3Opt n (J2 + 2) c).trace := by
        rw [Matrix.trace_mul_comm (proj3Opt n (J2 + 2) c * T3Sand n (proj3Opt n J2 c)),
          ← Matrix.mul_assoc, proj3Opt_mul_self]
      rw [htr, (proj3Opt_T3Sand_proj3Opt_step n J2 c).2, Matrix.trace_smul, proj3Opt_trace hc2,
        smul_eq_mul]
      have hJne : ((J2 + 2 + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [show (J2 + 3 : ℕ) = J2 + 2 + 1 from rfl, mul_div_cancel_right₀ _ hJne,
        Real.sqrt_mul_self (gammaUpR_pos hc hc2).le]
    | succ k ih =>
      intro hc hck1 hc2 hck1_2
      have hk1_eq : c + (k + 1) = c + k + 1 := (Nat.add_assoc c k 1).symm
      rw [hk1_eq] at hck1 hck1_2 ⊢
      have hmid : IsValidPair3 n J2 (c + k) := validPair3_between hc hck1 (by omega) (by omega)
      have hmid2 : IsValidPair3 n (J2 + 2) (c + k) := validPair3_between hc2 hck1_2 (by omega) (by omega)
      have h1 := ih hc hmid hc2 hmid2
      have h2 := gammaUpAB_step hmid hck1 hmid2 hck1_2
      obtain ⟨rho1, h1x, _, _, h1g⟩ := T3_intertwine_E3 hc hmid hc2 hmid2
      obtain ⟨rho2, h2x, _, _, h2g⟩ := T3_intertwine_E3 hmid hck1 hmid2 hck1_2
      obtain ⟨rho3, h3x, _, _, h3g⟩ := T3_intertwine_E3 hc hck1 hc2 hck1_2
      -- Multiplicativity `rho3 = rho1 * rho2` from `E3 c (c+k+1) = E3 c (c+k) * E3 (c+k) (c+k+1)`:
      have hmul : (rho3 - rho1 * rho2) •
          (E3 n (J2 + 2) c (c + k + 1) * (proj3Opt n (J2 + 2) (c + k + 1) * (T3 n).x * proj3Opt n J2 (c + k + 1))) = 0 := by
        have hcomp : (proj3Opt n (J2 + 2) c * (T3 n).x * proj3Opt n J2 c) * E3 n J2 c (c + k + 1) =
            (rho1 * rho2) • (E3 n (J2 + 2) c (c + k + 1) *
              (proj3Opt n (J2 + 2) (c + k + 1) * (T3 n).x * proj3Opt n J2 (c + k + 1))) := by
          have hE1 : E3 n J2 c (c + k + 1) = E3 n J2 c (c + k) * E3 n J2 (c + k) (c + k + 1) := by
            rw [E3_mul_E3 hc hmid hmid hck1, if_pos rfl]
          have hE2 : E3 n (J2 + 2) c (c + k + 1) = E3 n (J2 + 2) c (c + k) * E3 n (J2 + 2) (c + k) (c + k + 1) := by
            rw [E3_mul_E3 hc2 hmid2 hmid2 hck1_2, if_pos rfl]
          rw [hE1, ← Matrix.mul_assoc, h1x, smul_mul_assoc, Matrix.mul_assoc, h2x,
            mul_smul_comm, smul_smul, ← Matrix.mul_assoc, ← hE2]
        rw [sub_smul, ← h3x, ← hcomp, sub_self]
      -- If `X_x(c+k+1) = 0`, repeat with `y` and `z`; at least one of `{x, y, z}` is nonzero since `gammaUpR > 0`!
      have hrho_eq : rho3 = rho1 * rho2 := by
        by_contra hne
        have hsub_ne : rho3 - rho1 * rho2 ≠ 0 := sub_ne_zero.mpr hne
        -- Same for `y` and `z`!
        obtain ⟨rho1', h1x', h1y', h1z', h1g'⟩ := T3_intertwine_E3 hc hmid hc2 hmid2
        obtain ⟨rho2', h2x', h2y', h2z', h2g'⟩ := T3_intertwine_E3 hmid hck1 hmid2 hck1_2
        obtain ⟨rho3', h3x', h3y', h3z', h3g'⟩ := T3_intertwine_E3 hc hck1 hc2 hck1_2
        have hg_ne1 : (gammaUpR n J2 (c + k) : ℂ) ≠ 0 := by exact_mod_cast (gammaUpR_pos hmid hmid2).ne'
        have hg_ne2 : (gammaUpR n J2 (c + k + 1) : ℂ) ≠ 0 := by exact_mod_cast (gammaUpR_pos hck1 hck1_2).ne'
        have hr1 : rho1' = rho1 := mul_right_cancel₀ hg_ne1 (by rw [← h1g', h1g])
        have hr2 : rho2' = rho2 := mul_right_cancel₀ hg_ne2 (by rw [← h2g', h2g])
        have hr3 : rho3' = rho3 := mul_right_cancel₀ hg_ne2 (by rw [← h3g', h3g])
        subst hr1; subst hr2; subst hr3
        have hkillT : ∀ (T : Matrix (Idx3 n) (Idx3 n) ℂ),
            (proj3Opt n (J2 + 2) c * T * proj3Opt n J2 c) * E3 n J2 c (c + k) =
              rho1' • (E3 n (J2 + 2) c (c + k) * (proj3Opt n (J2 + 2) (c + k) * T * proj3Opt n J2 (c + k))) →
            (proj3Opt n (J2 + 2) (c + k) * T * proj3Opt n J2 (c + k)) * E3 n J2 (c + k) (c + k + 1) =
              rho2' • (E3 n (J2 + 2) (c + k) (c + k + 1) * (proj3Opt n (J2 + 2) (c + k + 1) * T * proj3Opt n J2 (c + k + 1))) →
            (proj3Opt n (J2 + 2) c * T * proj3Opt n J2 c) * E3 n J2 c (c + k + 1) =
              rho3' • (E3 n (J2 + 2) c (c + k + 1) * (proj3Opt n (J2 + 2) (c + k + 1) * T * proj3Opt n J2 (c + k + 1))) →
            proj3Opt n (J2 + 2) (c + k + 1) * T * proj3Opt n J2 (c + k + 1) = 0 := by
          intro T hT1 hT2 hT3
          have hE1 : E3 n J2 c (c + k + 1) = E3 n J2 c (c + k) * E3 n J2 (c + k) (c + k + 1) := by
            rw [E3_mul_E3 hc hmid hmid hck1, if_pos rfl]
          have hE2 : E3 n (J2 + 2) c (c + k + 1) = E3 n (J2 + 2) c (c + k) * E3 n (J2 + 2) (c + k) (c + k + 1) := by
            rw [E3_mul_E3 hc2 hmid2 hmid2 hck1_2, if_pos rfl]
          have hcomp : (proj3Opt n (J2 + 2) c * T * proj3Opt n J2 c) * E3 n J2 c (c + k + 1) =
              (rho1' * rho2') • (E3 n (J2 + 2) c (c + k + 1) *
                (proj3Opt n (J2 + 2) (c + k + 1) * T * proj3Opt n J2 (c + k + 1))) := by
            rw [hE1, ← Matrix.mul_assoc, hT1, smul_mul_assoc, Matrix.mul_assoc, hT2,
              mul_smul_comm, smul_smul, ← Matrix.mul_assoc, ← hE2]
          have h0 : E3 n (J2 + 2) c (c + k + 1) * (proj3Opt n (J2 + 2) (c + k + 1) * T * proj3Opt n J2 (c + k + 1)) = 0 :=
            (smul_eq_zero.mp (by rw [sub_smul, ← hT3, ← hcomp, sub_self])).resolve_left hsub_ne
          have h1 := congrArg (fun M => E3 n (J2 + 2) (c + k + 1) c * M) h0
          rw [Matrix.mul_zero, ← Matrix.mul_assoc, E3_mul_E3 hck1_2 hc2 hc2 hck1_2, if_pos rfl,
            E3_diag, ← Matrix.mul_assoc, ← Matrix.mul_assoc, proj3Opt_mul_self] at h1
          exact h1
        have hXx0 := hkillT (T3 n).x h1x' h2x' h3x'
        have hXy0 := hkillT (T3 n).y h1y' h2y' h3y'
        have hXz0 := hkillT (T3 n).z h1z' h2z' h3z'
        have hstep := (proj3Opt_T3Sand_proj3Opt_step n J2 (c + k + 1)).2
        have h0 : proj3Opt n (J2 + 2) (c + k + 1) * T3Sand n (proj3Opt n J2 (c + k + 1)) *
            proj3Opt n (J2 + 2) (c + k + 1) = 0 := by
          have h1' : ∀ T : Matrix (Idx3 n) (Idx3 n) ℂ, proj3Opt n (J2 + 2) (c + k + 1) * T * proj3Opt n J2 (c + k + 1) = 0 →
              proj3Opt n (J2 + 2) (c + k + 1) * (T * proj3Opt n J2 (c + k + 1) * T) * proj3Opt n (J2 + 2) (c + k + 1) = 0 := by
            intro T hT
            calc _ = (proj3Opt n (J2 + 2) (c + k + 1) * T * proj3Opt n J2 (c + k + 1)) * T *
                    proj3Opt n (J2 + 2) (c + k + 1) := by simp only [Matrix.mul_assoc]
              _ = 0 := by rw [hT]; simp
          unfold T3Sand; simp only [Matrix.mul_add, Matrix.add_mul, h1' _ hXx0, h1' _ hXy0, h1' _ hXz0, add_zero]
        rw [h0] at hstep
        have htr := congrArg Matrix.trace hstep
        rw [Matrix.trace_zero, Matrix.trace_smul, proj3Opt_trace hck1_2, smul_eq_mul] at htr
        have hJne : ((J2 + 2 + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        exact mul_ne_zero hg_ne2 hJne htr.symm
      rw [h3g, hrho_eq, mul_assoc, ← h2g, h2]
      have hgm_pos : 0 < gammaUpR n J2 (c + k) := gammaUpR_pos hmid hmid2
      have hgc_pos : 0 < gammaUpR n J2 c := gammaUpR_pos hc hc2
      have hgk1_pos : 0 < gammaUpR n J2 (c + k + 1) := gammaUpR_pos hck1 hck1_2
      have hrho1_eq : rho1 = ((Real.sqrt (gammaUpR n J2 c) / Real.sqrt (gammaUpR n J2 (c + k)) : ℝ) : ℂ) := by
        have hgm_ne : (gammaUpR n J2 (c + k) : ℂ) ≠ 0 := by exact_mod_cast hgm_pos.ne'
        apply mul_right_cancel₀ hgm_ne
        rw [← h1g, h1]
        have hreal : (Real.sqrt (gammaUpR n J2 c) / Real.sqrt (gammaUpR n J2 (c + k))) * gammaUpR n J2 (c + k) =
            Real.sqrt (gammaUpR n J2 c * gammaUpR n J2 (c + k)) := by
          rw [Real.sqrt_mul hgc_pos.le]
          have hne : Real.sqrt (gammaUpR n J2 (c + k)) ≠ 0 := (Real.sqrt_pos.mpr hgm_pos).ne'
          calc (Real.sqrt (gammaUpR n J2 c) / Real.sqrt (gammaUpR n J2 (c + k))) * gammaUpR n J2 (c + k)
              = (Real.sqrt (gammaUpR n J2 c) / Real.sqrt (gammaUpR n J2 (c + k))) *
                  (Real.sqrt (gammaUpR n J2 (c + k)) * Real.sqrt (gammaUpR n J2 (c + k))) := by
                    rw [Real.mul_self_sqrt hgm_pos.le]
            _ = Real.sqrt (gammaUpR n J2 c) * Real.sqrt (gammaUpR n J2 (c + k)) := by field_simp [hne]
        exact_mod_cast hreal.symm
      rw [hrho1_eq]
      have hreal : (Real.sqrt (gammaUpR n J2 c) / Real.sqrt (gammaUpR n J2 (c + k))) *
          Real.sqrt (gammaUpR n J2 (c + k) * gammaUpR n J2 (c + k + 1)) =
          Real.sqrt (gammaUpR n J2 c * gammaUpR n J2 (c + k + 1)) := by
        rw [Real.sqrt_mul hgm_pos.le, Real.sqrt_mul hgc_pos.le]
        have hne : Real.sqrt (gammaUpR n J2 (c + k)) ≠ 0 := (Real.sqrt_pos.mpr hgm_pos).ne'
        field_simp [hne]
      exact_mod_cast hreal
  by_cases hab : a ≤ b
  · have h := hle a (b - a) ha (by rwa [Nat.add_sub_of_le hab]) ha2 (by rwa [Nat.add_sub_of_le hab])
    rwa [Nat.add_sub_of_le hab] at h
  · have hba : b ≤ a := by omega
    have h := hle b (a - b) hb (by rwa [Nat.add_sub_of_le hba]) hb2 (by rwa [Nat.add_sub_of_le hba])
    rw [Nat.add_sub_of_le hba] at h
    rw [gammaUpAB_swap n J2 b a, h, mul_comm]
    simp [Complex.star_def, Complex.conj_ofReal]

/-- **Main Export (`L3Op_E3`)**: Exact tridiagonal action of the copy-3 adjoint Casimir `L3Op n`
on `E3 n J2 a b` for ALL valid `(J2, a), (J2, b)`. -/
theorem L3Op_E3 {n J2 a b : ℕ} (ha : IsValidPair3 n J2 a) (hb : IsValidPair3 n J2 b) :
    L3Op n (E3 n J2 a b) =
    ((((n * (n + 2) : ℕ) : ℂ) / 2) - 2 * gammaDiag n J2 a b) • E3 n J2 a b -
    (if IsValidPair3 n (J2 + 2) a ∧ IsValidPair3 n (J2 + 2) b then
      ((2 * Real.sqrt (gammaUpR n J2 a * gammaUpR n J2 b) : ℝ) : ℂ) • E3 n (J2 + 2) a b
    else 0) -
    (if 2 ≤ J2 ∧ IsValidPair3 n (J2 - 2) a ∧ IsValidPair3 n (J2 - 2) b then
      ((2 * Real.sqrt (gammaDnR n (J2 - 2) a * gammaDnR n (J2 - 2) b) : ℝ) : ℂ) • E3 n (J2 - 2) a b
    else 0) := by
  -- Expand `T3Sand n (E3 n J2 a b) = 1 * T3Sand n (E3 n J2 a b) * 1` via `sum_proj3Opt`!
  obtain ⟨hEx, hEy, hEz⟩ := E3_comm_S123 n J2 a b
  obtain ⟨hsx, hsy, hsz⟩ := T3Sand_comm_S123 hEx hEy hEz
  have hT3_exp : T3Sand n (E3 n J2 a b) =
      gammaDiag n J2 a b • E3 n J2 a b +
      (if IsValidPair3 n (J2 + 2) a ∧ IsValidPair3 n (J2 + 2) b then
        (Real.sqrt (gammaUpR n J2 a * gammaUpR n J2 b) : ℂ) • E3 n (J2 + 2) a b
      else 0) +
      (if 2 ≤ J2 ∧ IsValidPair3 n (J2 - 2) a ∧ IsValidPair3 n (J2 - 2) b then
        (Real.sqrt (gammaDnR n (J2 - 2) a * gammaDnR n (J2 - 2) b) : ℂ) • E3 n (J2 - 2) a b
      else 0) := by
    have h1 : T3Sand n (E3 n J2 a b) =
        ∑ J' : Fin (3 * n + 1), proj3Opt n J'.1 a * T3Sand n (E3 n J2 a b) * proj3Opt n J'.1 b := by
      have ha_lt : a < n + 1 := (validPair3_bounds ha).2
      have hb_lt : b < n + 1 := (validPair3_bounds hb).2
      have hkill : ∀ (J1 J2' : Fin (3 * n + 1)) (c d : Fin (n + 1)),
          (J1 ≠ J2' ∨ c.1 ≠ a ∨ d.1 ≠ b) →
          proj3Opt n J1.1 c.1 * T3Sand n (E3 n J2 a b) * proj3Opt n J2'.1 d.1 = 0 := by
        intro J1 J2' c d hne
        rcases hne with hJ | hca | hdb
        · exact proj3Opt_mul_comm_S123_mul_proj3Opt_eq_zero hsx hsy hsz (fun h => hJ (Fin.ext h))
        · obtain ⟨hx, hy, hz⟩ := proj3Opt_T3_proj3Opt_eq_zero_of_a_ne n J1.1 c.1 J2 a hca
          have h1' : ∀ T : Matrix (Idx3 n) (Idx3 n) ℂ, proj3Opt n J1.1 c.1 * T * proj3Opt n J2 a = 0 →
              proj3Opt n J1.1 c.1 * (T * E3 n J2 a b * T) * proj3Opt n J2'.1 d.1 = 0 := by
            intro T hT
            calc proj3Opt n J1.1 c.1 * (T * E3 n J2 a b * T) * proj3Opt n J2'.1 d.1
                = proj3Opt n J1.1 c.1 * (T * (proj3Opt n J2 a * E3 n J2 a b) * T) * proj3Opt n J2'.1 d.1 := by
                    rw [E3_left_proj]
              _ = (proj3Opt n J1.1 c.1 * T * proj3Opt n J2 a) * E3 n J2 a b * T * proj3Opt n J2'.1 d.1 := by
                    simp only [Matrix.mul_assoc]
              _ = 0 := by rw [hT]; simp only [Matrix.zero_mul]
          unfold T3Sand; simp only [Matrix.mul_add, Matrix.add_mul, h1' _ hx, h1' _ hy, h1' _ hz, add_zero]
        · obtain ⟨hx, hy, hz⟩ := proj3Opt_T3_proj3Opt_eq_zero_of_a_ne n J2 b J2'.1 d.1 hdb.symm
          have h1' : ∀ T : Matrix (Idx3 n) (Idx3 n) ℂ, proj3Opt n J2 b * T * proj3Opt n J2'.1 d.1 = 0 →
              proj3Opt n J1.1 c.1 * (T * E3 n J2 a b * T) * proj3Opt n J2'.1 d.1 = 0 := by
            intro T hT
            calc proj3Opt n J1.1 c.1 * (T * E3 n J2 a b * T) * proj3Opt n J2'.1 d.1
                = proj3Opt n J1.1 c.1 * (T * (E3 n J2 a b * proj3Opt n J2 b) * T) * proj3Opt n J2'.1 d.1 := by
                    rw [E3_right_proj]
              _ = proj3Opt n J1.1 c.1 * T * E3 n J2 a b * (proj3Opt n J2 b * T * proj3Opt n J2'.1 d.1) := by
                    simp only [Matrix.mul_assoc]
              _ = 0 := by rw [hT]; simp only [Matrix.mul_zero]
          unfold T3Sand; simp only [Matrix.mul_add, Matrix.add_mul, h1' _ hx, h1' _ hy, h1' _ hz, add_zero]
      calc T3Sand n (E3 n J2 a b)
          = ∑ J1 : Fin (3 * n + 1), ∑ c : Fin (n + 1), ∑ J2' : Fin (3 * n + 1), ∑ d : Fin (n + 1),
              proj3Opt n J1.1 c.1 * T3Sand n (E3 n J2 a b) * proj3Opt n J2'.1 d.1 :=
              sum_proj3Opt_mul_mid_sum n (T3Sand n (E3 n J2 a b))
        _ = ∑ J1 : Fin (3 * n + 1), proj3Opt n J1.1 a * T3Sand n (E3 n J2 a b) * proj3Opt n J1.1 b := by
              refine Finset.sum_congr rfl (fun J1 _ => ?_)
              have hc : ∀ c : Fin (n + 1),
                  (∑ J2' : Fin (3 * n + 1), ∑ d : Fin (n + 1),
                    proj3Opt n J1.1 c.1 * T3Sand n (E3 n J2 a b) * proj3Opt n J2'.1 d.1) =
                  if c = ⟨a, ha_lt⟩ then proj3Opt n J1.1 a * T3Sand n (E3 n J2 a b) * proj3Opt n J1.1 b else 0 := by
                intro c
                by_cases hca : c = ⟨a, ha_lt⟩
                · subst hca; rw [if_pos rfl]
                  have hJ : ∀ J2' : Fin (3 * n + 1),
                      (∑ d : Fin (n + 1), proj3Opt n J1.1 a * T3Sand n (E3 n J2 a b) * proj3Opt n J2'.1 d.1) =
                      if J2' = J1 then proj3Opt n J1.1 a * T3Sand n (E3 n J2 a b) * proj3Opt n J1.1 b else 0 := by
                    intro J2'
                    by_cases hJJ : J2' = J1
                    · rw [hJJ, if_pos rfl]
                      have hd : ∀ d : Fin (n + 1),
                          proj3Opt n J1.1 a * T3Sand n (E3 n J2 a b) * proj3Opt n J1.1 d.1 =
                          if d = ⟨b, hb_lt⟩ then proj3Opt n J1.1 a * T3Sand n (E3 n J2 a b) * proj3Opt n J1.1 b else 0 := by
                        intro d
                        by_cases hdb : d = ⟨b, hb_lt⟩
                        · rw [hdb, if_pos rfl]
                        · rw [if_neg hdb]; exact hkill J1 J1 ⟨a, ha_lt⟩ d (Or.inr (Or.inr (fun h => hdb (Fin.ext h))))
                      simp_rw [hd]; rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
                    · rw [if_neg hJJ]
                      exact Finset.sum_eq_zero (fun d _ => hkill J1 J2' ⟨a, ha_lt⟩ d (Or.inl (Ne.symm hJJ)))
                  simp_rw [hJ]; rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
                · rw [if_neg hca]
                  exact Finset.sum_eq_zero (fun J2' _ => Finset.sum_eq_zero (fun d _ =>
                    hkill J1 J2' c d (Or.inr (Or.inl (fun h => hca (Fin.ext h))))))
              simp_rw [hc]; rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
    rw [h1]
    let g : ℕ → Matrix (Idx3 n) (Idx3 n) ℂ := fun J' =>
      proj3Opt n J' a * T3Sand n (E3 n J2 a b) * proj3Opt n J' b
    have hg_zero : ∀ J' : ℕ, J' ≠ J2 → J' ≠ J2 + 2 → (J2 < 2 ∨ J' ≠ J2 - 2) → g J' = 0 := by
      intro J' h1' h2' h3'
      dsimp only [g]
      have hfar : J2 ≠ J' + 2 := by omega
      obtain ⟨hx, hy, hz⟩ := proj3Opt_T3_proj3Opt_eq_zero_of_J2_far n J' J2 a h1' h2' hfar
      have h1'' : ∀ T : Matrix (Idx3 n) (Idx3 n) ℂ, proj3Opt n J' a * T * proj3Opt n J2 a = 0 →
          proj3Opt n J' a * (T * E3 n J2 a b * T) * proj3Opt n J' b = 0 := by
        intro T hT
        calc proj3Opt n J' a * (T * E3 n J2 a b * T) * proj3Opt n J' b
            = proj3Opt n J' a * (T * (proj3Opt n J2 a * E3 n J2 a b) * T) * proj3Opt n J' b := by
                rw [E3_left_proj]
          _ = (proj3Opt n J' a * T * proj3Opt n J2 a) * E3 n J2 a b * T * proj3Opt n J' b := by
                simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hT]; simp only [Matrix.zero_mul]
      unfold T3Sand; simp only [Matrix.mul_add, Matrix.add_mul, h1'' _ hx, h1'' _ hy, h1'' _ hz, add_zero]
    have hterm_J : ∀ J' : Fin (3 * n + 1), g J'.1 =
        (if J'.1 = J2 then g J2 else 0) +
        (if J'.1 = J2 + 2 then g (J2 + 2) else 0) +
        (if ¬ J2 < 2 ∧ J'.1 = J2 - 2 then g (J2 - 2) else 0) := by
      intro J'
      by_cases hJ1 : J'.1 = J2
      · have h2' : J'.1 ≠ J2 + 2 := by omega
        have h3' : ¬ (¬ J2 < 2 ∧ J'.1 = J2 - 2) := by omega
        rw [if_pos hJ1, if_neg h2', if_neg h3', hJ1, add_zero, add_zero]
      · by_cases hJ2 : J'.1 = J2 + 2
        · have h3' : ¬ (¬ J2 < 2 ∧ J'.1 = J2 - 2) := by omega
          rw [if_neg hJ1, if_pos hJ2, if_neg h3', hJ2, zero_add, add_zero]
        · by_cases hJ3 : ¬ J2 < 2 ∧ J'.1 = J2 - 2
          · rw [if_neg hJ1, if_neg hJ2, if_pos hJ3, hJ3.2, zero_add, zero_add]
          · have h3' : J2 < 2 ∨ J'.1 ≠ J2 - 2 := by tauto
            rw [if_neg hJ1, if_neg hJ2, if_neg hJ3, add_zero, add_zero, hg_zero J'.1 hJ1 hJ2 h3']
    change (∑ J' : Fin (3 * n + 1), g J'.1) = _
    simp_rw [hterm_J, Finset.sum_add_distrib]
    have hs1 : (∑ J' : Fin (3 * n + 1), if J'.1 = J2 then g J2 else 0) = g J2 := by
      rw [Finset.sum_eq_single ⟨J2, (validPair3_bounds ha).1⟩]
      · simp
      · intro J' _ hne; have : J'.1 ≠ J2 := fun h => hne (Fin.ext h); simp [this]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hs2 : (∑ J' : Fin (3 * n + 1), if J'.1 = J2 + 2 then g (J2 + 2) else 0) =
        if IsValidPair3 n (J2 + 2) a ∧ IsValidPair3 n (J2 + 2) b then g (J2 + 2) else 0 := by
      by_cases hv2 : IsValidPair3 n (J2 + 2) a ∧ IsValidPair3 n (J2 + 2) b
      · rw [if_pos hv2, Finset.sum_eq_single ⟨J2 + 2, (validPair3_bounds hv2.1).1⟩]
        · simp
        · intro J' _ hne; have : J'.1 ≠ J2 + 2 := fun h => hne (Fin.ext h); simp [this]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · rw [if_neg hv2]
        have hg0 : g (J2 + 2) = 0 := by
          dsimp only [g]
          have hnot : ¬ IsValidPair3 n (J2 + 2) a ∨ ¬ IsValidPair3 n (J2 + 2) b := by tauto
          rcases hnot with hna | hnb
          · rw [proj3Opt_eq_zero_of_not_valid hna]; simp
          · rw [proj3Opt_eq_zero_of_not_valid hnb]; simp
        simp [hg0]
    have hs3 : (∑ J' : Fin (3 * n + 1), if ¬ J2 < 2 ∧ J'.1 = J2 - 2 then g (J2 - 2) else 0) =
        if 2 ≤ J2 ∧ IsValidPair3 n (J2 - 2) a ∧ IsValidPair3 n (J2 - 2) b then g (J2 - 2) else 0 := by
      by_cases hv3 : 2 ≤ J2 ∧ IsValidPair3 n (J2 - 2) a ∧ IsValidPair3 n (J2 - 2) b
      · rw [if_pos hv3, Finset.sum_eq_single ⟨J2 - 2, (validPair3_bounds hv3.2.1).1⟩]
        · have : ¬ J2 < 2 := by omega
          simp [this]
        · intro J' _ hne; have : J'.1 ≠ J2 - 2 := fun h => hne (Fin.ext h); simp [this]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · rw [if_neg hv3]
        by_cases hlt2 : J2 < 2
        · simp [hlt2]
        · have hg0 : g (J2 - 2) = 0 := by
            dsimp only [g]
            have hnot : ¬ IsValidPair3 n (J2 - 2) a ∨ ¬ IsValidPair3 n (J2 - 2) b := by
              by_contra hc; push Not at hc; exact hv3 ⟨by omega, hc.1, hc.2⟩
            rcases hnot with hna | hnb
            · rw [proj3Opt_eq_zero_of_not_valid hna]; simp
            · rw [proj3Opt_eq_zero_of_not_valid hnb]; simp
          simp [hg0]
    rw [hs1, hs2, hs3]
    have hg0 : g J2 = gammaDiag n J2 a b • E3 n J2 a b := proj3Opt_T3Sand_E3_diag n J2 a b
    have hg2 : (if IsValidPair3 n (J2 + 2) a ∧ IsValidPair3 n (J2 + 2) b then g (J2 + 2) else 0) =
        if IsValidPair3 n (J2 + 2) a ∧ IsValidPair3 n (J2 + 2) b then
          (Real.sqrt (gammaUpR n J2 a * gammaUpR n J2 b) : ℂ) • E3 n (J2 + 2) a b
        else 0 := by
      split_ifs with hv2
      · dsimp only [g]
        rw [proj3Opt_T3Sand_E3_up hv2.1 hv2.2, gammaUpAB_eq ha hb hv2.1 hv2.2]
      · rfl
    have hg3 : (if 2 ≤ J2 ∧ IsValidPair3 n (J2 - 2) a ∧ IsValidPair3 n (J2 - 2) b then g (J2 - 2) else 0) =
        if 2 ≤ J2 ∧ IsValidPair3 n (J2 - 2) a ∧ IsValidPair3 n (J2 - 2) b then
          (Real.sqrt (gammaDnR n (J2 - 2) a * gammaDnR n (J2 - 2) b) : ℂ) • E3 n (J2 - 2) a b
        else 0 := by
      split_ifs with hv3
      · rcases hv3 with ⟨hge2, ha_m, hb_m⟩
        have hJeq : J2 - 2 + 2 = J2 := by omega
        dsimp only [g]
        have hdn := proj3Opt_T3Sand_E3_dn (n := n) (J2 := J2 - 2) (a := a) (b := b) ha_m hb_m
        rw [hJeq] at hdn
        rw [hdn, gammaUpAB_eq hb_m ha_m (by rwa [hJeq]) (by rwa [hJeq])]
        congr 1
        have hreal : (((J2 - 2 + 3 : ℕ) : ℝ) / ((J2 - 2 + 1 : ℕ) : ℝ)) *
            Real.sqrt (gammaUpR n (J2 - 2) b * gammaUpR n (J2 - 2) a) =
            Real.sqrt (gammaDnR n (J2 - 2) a * gammaDnR n (J2 - 2) b) := by
          have hrel : ∀ c, gammaDnR n (J2 - 2) c =
              gammaUpR n (J2 - 2) c * ((((J2 - 2 + 3 : ℕ) : ℝ)) / (((J2 - 2 + 1 : ℕ) : ℝ))) := by
            intro c; unfold gammaDnR gammaUpR
            have h1' : ((J2 - 2 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
            have h2' : ((J2 - 2 : ℕ) : ℝ) + 2 ≠ 0 := by positivity
            have h3' : ((J2 - 2 : ℕ) : ℝ) + 3 ≠ 0 := by positivity
            push_cast; field_simp [h1', h2', h3']
          rw [hrel a, hrel b]
          have hratio : 0 ≤ (((J2 - 2 + 3 : ℕ) : ℝ) / ((J2 - 2 + 1 : ℕ) : ℝ)) := by positivity
          calc (((J2 - 2 + 3 : ℕ) : ℝ) / ((J2 - 2 + 1 : ℕ) : ℝ)) *
                Real.sqrt (gammaUpR n (J2 - 2) b * gammaUpR n (J2 - 2) a)
              = Real.sqrt ((((J2 - 2 + 3 : ℕ) : ℝ) / ((J2 - 2 + 1 : ℕ) : ℝ)) *
                  (((J2 - 2 + 3 : ℕ) : ℝ) / ((J2 - 2 + 1 : ℕ) : ℝ))) *
                Real.sqrt (gammaUpR n (J2 - 2) b * gammaUpR n (J2 - 2) a) := by
                  rw [Real.sqrt_mul_self hratio]
            _ = Real.sqrt ((((J2 - 2 + 3 : ℕ) : ℝ) / ((J2 - 2 + 1 : ℕ) : ℝ)) *
                  (((J2 - 2 + 3 : ℕ) : ℝ) / ((J2 - 2 + 1 : ℕ) : ℝ)) *
                  (gammaUpR n (J2 - 2) b * gammaUpR n (J2 - 2) a)) := by
                  rw [← Real.sqrt_mul (mul_nonneg hratio hratio)]
            _ = _ := by congr 1; ring
        have hcast : ((((J2 - 2 + 3 : ℕ) : ℂ) / ((J2 - 2 + 1 : ℕ) : ℂ)) *
            (Real.sqrt (gammaUpR n (J2 - 2) b * gammaUpR n (J2 - 2) a) : ℂ)) =
            (((((J2 - 2 + 3 : ℕ) : ℝ) / ((J2 - 2 + 1 : ℕ) : ℝ)) *
              Real.sqrt (gammaUpR n (J2 - 2) b * gammaUpR n (J2 - 2) a) : ℝ) : ℂ) := by
          push_cast; rfl
        rw [hcast, hreal]
      · rfl
    rw [hg0, hg2, hg3]
  unfold L3Op
  rw [hT3_exp]
  simp only [smul_add, smul_ite, smul_zero, smul_smul, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [sub_smul]
  abel

end PIQEC.Lower.ThreeCopy


