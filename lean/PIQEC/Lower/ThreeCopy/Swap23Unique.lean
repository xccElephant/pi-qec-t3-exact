import PIQEC.Lower.ThreeCopy.PolyL3

/-!
# `S₃` Group-Algebra Seed Identity, `SWAP₂₃` Uniqueness, and Direct PSD Moment Inequality

Parts 1–3 of the 3-copy `SU(2)` + PPT soundness bridge:
1. `s3_seed_identity`: 6-element `S₃` group-algebra seed reconstruction `(1/6) ∑ g H g⁻¹ = 1 - P_sign`.
2. `sum_proj3Opt_J2`: `∑ J2, proj3Opt n J2 a = kron2 (spinProj n a) 1`.
3. `swap23_mat_eq_of_cert`: specializes `mat_unique_of_comm_tridiag` to certify `Rp = diag(1/√d) R_orth diag(√d)`.
4. `trace_psd_mul_moment_nonneg`: proves `0 ≤ ∑ a b, Q a b * Z_M a b` directly via `Re(star u * v) = u.re * v.re + u.im * v.im`.
-/

namespace PIQEC.Lower.ThreeCopy

open Matrix PIQEC.Lower

/-! ### Part 1: Exact `S₃` Group Algebra -/

lemma swap12_mul_swap23_mul_swap12 (n : ℕ) : swap12 n * swap23 n * swap12 n = swap13 n := by
  ext ⟨⟨u1, v1⟩, w1⟩ ⟨⟨u2, v2⟩, w2⟩
  rw [Matrix.mul_apply]
  let k2 : Idx3 n := ((v2, u2), w2)
  rw [Finset.sum_eq_single k2]
  · rw [Matrix.mul_apply]
    let k1 : Idx3 n := ((v1, u1), w1)
    rw [Finset.sum_eq_single k1]
    · simp only [swap12, swap23, swap13, kron2, swapMat, Matrix.of_apply, Matrix.one_apply, k1, k2,
        and_self, ↓reduceIte, mul_one, one_mul]
      by_cases h1 : u1 = w2 <;> by_cases h2 : v1 = v2 <;> by_cases h3 : w1 = u2 <;> simp [h1, h2, h3]
    · intro ⟨⟨a, b⟩, c⟩ _ hne
      have : ¬ ((u1 = b ∧ v1 = a) ∧ w1 = c) := fun ⟨⟨h1, h2⟩, h3⟩ => hne (by simp [k1, h1, h2, h3])
      simp only [swap12, kron2, swapMat, Matrix.of_apply, Matrix.one_apply]
      split_ifs with h1 h2
      · exact (this ⟨h1, h2⟩).elim
      · simp
      · simp
      · simp
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · intro ⟨⟨a, b⟩, c⟩ _ hne
    have : ¬ ((a = v2 ∧ b = u2) ∧ c = w2) := fun ⟨⟨h1, h2⟩, h3⟩ => hne (by simp [k2, h1, h2, h3])
    simp only [swap12, kron2, swapMat, Matrix.of_apply, Matrix.one_apply]
    split_ifs with h1 h2
    · exact (this ⟨h1, h2⟩).elim
    · simp
    · simp
    · simp
  · intro hm; exact (hm (Finset.mem_univ _)).elim

lemma swap23_mul_swap12_mul_swap23 (n : ℕ) : swap23 n * swap12 n * swap23 n = swap13 n := by
  ext ⟨⟨u1, v1⟩, w1⟩ ⟨⟨u2, v2⟩, w2⟩
  rw [Matrix.mul_apply]
  let k2 : Idx3 n := ((u2, w2), v2)
  rw [Finset.sum_eq_single k2]
  · rw [Matrix.mul_apply]
    let k1 : Idx3 n := ((u1, w1), v1)
    rw [Finset.sum_eq_single k1]
    · simp only [swap12, swap23, swap13, kron2, swapMat, Matrix.of_apply, Matrix.one_apply, k1, k2,
        and_self, ↓reduceIte, mul_one, one_mul]
      by_cases h1 : u1 = w2 <;> by_cases h2 : v1 = v2 <;> by_cases h3 : w1 = u2 <;> simp [h1, h2, h3]
    · intro ⟨⟨a, b⟩, c⟩ _ hne
      have : ¬ (u1 = a ∧ v1 = c ∧ w1 = b) := fun ⟨h1, h2, h3⟩ => hne (by simp [k1, h1, h2, h3])
      simp [swap23, this]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · intro ⟨⟨a, b⟩, c⟩ _ hne
    have : ¬ (a = u2 ∧ b = w2 ∧ c = v2) := fun ⟨h1, h2, h3⟩ => hne (by simp [k2, h1, h2, h3])
    simp [swap23, this]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- Abstract `S₃` group-algebra seed reconstruction identity in any `ℂ`-algebra `R`. -/
lemma s3_seed_identity {R : Type*} [Ring R] [Algebra ℂ R] (d r : R)
    (hd2 : d * d = 1) (hr2 : r * r = 1) (hbraid : d * r * d = r * d * r) :
    let dr := d * r
    let rd := r * d
    let drd := d * r * d
    let P_triv : R := ((1 : ℂ) / 6) • (1 + d + r + drd + dr + rd)
    let P_sign : R := ((1 : ℂ) / 6) • (1 - d - r - drd + dr + rd)
    let P_std : R := 1 - P_triv - P_sign
    let P12p : R := ((1 : ℂ) / 2) • (1 + d)
    let H := P12p * (P_triv + (2 : ℂ) • P_std) * P12p
    P_triv * P_triv = P_triv ∧
    P_std * P_std = P_std ∧
    P_sign * (1 + d) = 0 ∧
    P_sign * (1 + r) = 0 ∧
    P_sign * (1 + drd) = 0 ∧
    P_triv * P12p = P12p * P_triv ∧
    P_std * P12p = P12p * P_std ∧
    ((1 : ℂ) / 6) • (1 * H * 1 + d * H * d + r * H * r + dr * H * rd + rd * H * dr + drd * H * drd) =
      1 - P_sign := by
  intro dr rd drd P_triv P_sign P_std P12p H
  -- Confluent normal-form rewrite rules for `S₃` words (right-associated normal forms `1, d, r, d*r, r*d, d*r*d`):
  have hddx : ∀ x : R, d * (d * x) = x := fun x => by rw [← mul_assoc, hd2, one_mul]
  have hrrx : ∀ x : R, r * (r * x) = x := fun x => by rw [← mul_assoc, hr2, one_mul]
  have hrdr : r * (d * r) = d * (r * d) := by rw [← mul_assoc, ← mul_assoc, ← hbraid]
  have hrdrx : ∀ x : R, r * (d * (r * x)) = d * (r * (d * x)) := fun x => by
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← hbraid]
  have hdrdr : d * (r * (d * r)) = r * d := by rw [hrdr, hddx]
  have hdrdrx : ∀ x : R, d * (r * (d * (r * x))) = r * (d * x) := fun x => by rw [hrdrx, hddx]
  have hdrd_r : d * (r * (d * r)) = r * d := hdrdr
  -- Helper: reduce any `S₃` algebra expression to normal form in `{1, d, r, d*r, r*d, d*(r*d)}`!
  have hPstd_eq : P_std = ((1 : ℂ) / 3) • ((2 : ℂ) • (1 : R) - d * r - r * d) := by
    dsimp only [P_std, P_triv, P_sign, dr, rd, drd]; module
  have hH_eq : H = ((5 : ℂ) / 6) • (1 + d) - ((1 : ℂ) / 6) • (r + d * (r * d) + d * r + r * d) := by
    have h1 : P_triv + (2 : ℂ) • P_std =
        ((1 : ℂ) / 6) • ((9 : ℂ) • (1 : R) + d + r + d * (r * d) - (3 : ℂ) • (d * r) - (3 : ℂ) • (r * d)) := by
      rw [hPstd_eq]; dsimp only [P_triv, dr, rd, drd]; rw [mul_assoc d r d]; module
    dsimp only [H, P12p]; rw [h1]
    simp only [mul_smul_comm, smul_mul_assoc, add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one,
      mul_assoc, hd2, hr2, hddx, hrrx, hrdr, hrdrx, hdrdr, hdrdrx]
    module
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [P_triv, dr, rd, drd]
    simp only [mul_smul_comm, smul_mul_assoc, add_mul, mul_add, one_mul, mul_one,
      mul_assoc, hd2, hr2, hddx, hrrx, hrdr, hrdrx, hdrdr, hdrdrx]
    module
  · rw [hPstd_eq]
    simp only [mul_smul_comm, smul_mul_assoc, sub_mul, mul_sub, one_mul, mul_one,
      mul_assoc, hd2, hr2, hddx, hrrx, hrdr, hrdrx, hdrdr, hdrdrx]
    module
  · dsimp only [P_sign, dr, rd, drd]
    simp only [smul_mul_assoc, add_mul, sub_mul, mul_add, one_mul, mul_one,
      mul_assoc, hd2, hr2, hddx, hrrx, hrdr, hrdrx, hdrdr, hdrdrx]
    module
  · dsimp only [P_sign, dr, rd, drd]
    simp only [smul_mul_assoc, add_mul, sub_mul, mul_add, one_mul, mul_one,
      mul_assoc, hd2, hr2, hddx, hrrx, hrdr, hrdrx, hdrdr, hdrdrx]
    module
  · dsimp only [P_sign, dr, rd, drd]
    simp only [smul_mul_assoc, add_mul, sub_mul, mul_add, one_mul, mul_one,
      mul_assoc, hd2, hr2, hddx, hrrx, hrdr, hrdrx, hdrdr, hdrdrx]
    module
  · dsimp only [P_triv, P12p, dr, rd, drd]
    simp only [mul_smul_comm, smul_mul_assoc, add_mul, mul_add, one_mul, mul_one,
      mul_assoc, hd2, hr2, hddx, hrrx, hrdr, hrdrx, hdrdr, hdrdrx]
    module
  · rw [hPstd_eq]; dsimp only [P12p]
    simp only [mul_smul_comm, smul_mul_assoc, add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one,
      mul_assoc, hd2, hr2, hddx, hrrx, hrdr, hrdrx, hdrdr, hdrdrx]
    module
  · rw [hH_eq]; dsimp only [P_sign, dr, rd, drd]
    simp only [mul_smul_comm, smul_mul_assoc, add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one,
      mul_assoc, hd2, hr2, hddx, hrrx, hrdr, hrdrx, hdrdr, hdrdrx]
    module

/-! ### Part 2: `sum_proj3Opt_J2` and `SWAP₂₃` Uniqueness -/

/-- Summing `proj3Opt n J2 a` over all `J2` recovers `spinProj n a ⊗ 1`. -/
lemma sum_proj3Opt_J2 (n : ℕ) (a : Fin (n + 1)) :
    (∑ J2 : Fin (3 * n + 1), proj3Opt n J2.1 a.1) = kron2 (spinProj n a) 1 := by
  apply eq_of_mulVec_ladderVec3
  intro ⟨u, r⟩
  have hL : (∑ J2 : Fin (3 * n + 1), proj3Opt n J2.1 a.1).mulVec (ladderVec3 n u.1.1.1 u.1.2 r.1) =
      if u.1.2 = a then ladderVec3 n u.1.1.1 u.1.2 r.1 else 0 := by
    have hsum : (∑ J2 : Fin (3 * n + 1), proj3Opt n J2.1 a.1).mulVec (ladderVec3 n u.1.1.1 u.1.2 r.1) =
        ∑ J2 : Fin (3 * n + 1), (proj3Opt n J2.1 a.1).mulVec (ladderVec3 n u.1.1.1 u.1.2 r.1) := by
      funext p
      simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_apply, Finset.sum_mul]
      exact Finset.sum_comm
    rw [hsum]
    by_cases hua : u.1.2 = a
    · rw [if_pos hua, Finset.sum_eq_single u.1.1]
      · unfold proj3Opt
        have hv : IsValidPair3 n u.1.1.1 a.1 := by rw [← hua]; exact u.2
        rw [dif_pos hv]
        have hsec : (⟨(⟨u.1.1.1, (validPair3_bounds hv).1⟩, ⟨a.1, (validPair3_bounds hv).2⟩), hv⟩ : Sector3 n) = u := by
          apply Subtype.ext; apply Prod.ext
          · exact Fin.ext rfl
          · exact Fin.ext (by simp [hua])
        rw [hsec, proj3_mulVec_ladderVec3, if_pos rfl]
      · intro J2 _ hne
        unfold proj3Opt; split_ifs with hv
        · rw [proj3_mulVec_ladderVec3]
          have hsec : (⟨(⟨J2.1, (validPair3_bounds hv).1⟩, ⟨a.1, (validPair3_bounds hv).2⟩), hv⟩ : Sector3 n) ≠ u := by
            intro hc; exact hne (Fin.ext (congrArg (fun x : Sector3 n => x.1.1.1) hc))
          rw [if_neg hsec]
        · exact Matrix.zero_mulVec _
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · rw [if_neg hua]
      refine Finset.sum_eq_zero (fun J2 _ => ?_)
      unfold proj3Opt; split_ifs with hv
      · rw [proj3_mulVec_ladderVec3]
        have hsec : (⟨(⟨J2.1, (validPair3_bounds hv).1⟩, ⟨a.1, (validPair3_bounds hv).2⟩), hv⟩ : Sector3 n) ≠ u := by
          intro hc; exact hua (Fin.ext (congrArg (fun x : Sector3 n => x.1.2.1) hc).symm)
        rw [if_neg hsec]
      · exact Matrix.zero_mulVec _
  have hcomm_Sm : kron2 (spinProj n a) 1 * S123m n = S123m n * kron2 (spinProj n a) 1 := by
    have hSm_sp : spinProj n a * Sm n = Sm n * spinProj n a := by
      apply eq_of_mulVec_ladderVec
      intro c k
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have hstep : (Sm n).mulVec (ladderVec n c k.1) = ladderVec n c (k.1 + 1) := by
        unfold ladderVec; rw [pow_succ', ← Matrix.mulVec_mulVec]
      rw [spinProj_mulVec_ladderVec, hstep]
      by_cases hlt : k.1 + 1 < 2 * c.1 + 1
      · let k' : Fin (2 * c.1 + 1) := ⟨k.1 + 1, hlt⟩
        have hk' : k'.1 = k.1 + 1 := rfl
        rw [← hk', spinProj_mulVec_ladderVec]
        split_ifs with hca
        · rw [hstep, hk']
        · exact (Matrix.mulVec_zero _).symm
      · have hkeq : k.1 = 2 * c.1 := by omega
        have h0 : ladderVec n c (2 * c.1 + 1) = 0 := by
          have horth : ∀ j : LadderIdx n, vecInner (ladderVec n j.1 j.2.1) (ladderVec n c (2 * c.1 + 1)) = 0 := by
            intro j
            by_cases hjc : j.1 ≠ c
            · have hsym := vecInner_mulVec (casimirS2 n) (ladderVec n j.1 j.2.1) (ladderVec n c (2 * c.1 + 1))
              rw [casimirS2_conjTranspose, casimirS2_mulVec_ladderVec, casimirS2_mulVec_ladderVec] at hsym
              have hL' : vecInner (((j.1.1 * (j.1.1 + 1) : ℕ) : ℂ) • ladderVec n j.1 j.2.1)
                  (ladderVec n c (2 * c.1 + 1)) =
                  ((j.1.1 * (j.1.1 + 1) : ℕ) : ℂ) * vecInner (ladderVec n j.1 j.2.1) (ladderVec n c (2 * c.1 + 1)) := by
                unfold vecInner; rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by simp [mul_assoc])
              have hR' : vecInner (ladderVec n j.1 j.2.1) (((c.1 * (c.1 + 1) : ℕ) : ℂ) • ladderVec n c (2 * c.1 + 1)) =
                  ((c.1 * (c.1 + 1) : ℕ) : ℂ) * vecInner (ladderVec n j.1 j.2.1) (ladderVec n c (2 * c.1 + 1)) := by
                unfold vecInner; rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by simp; ring)
              rw [hL', hR'] at hsym
              have hdiff : ((j.1.1 * (j.1.1 + 1) : ℕ) : ℂ) - ((c.1 * (c.1 + 1) : ℕ) : ℂ) ≠ 0 := by
                intro hc; exact hjc (Fin.ext (by nlinarith [Nat.cast_injective (sub_eq_zero.mp hc)]))
              exact (mul_eq_zero.mp (by linear_combination -hsym)).resolve_left hdiff
            · push Not at hjc; subst hjc
              have hsym := vecInner_mulVec (Sz n) (ladderVec n j.1 j.2.1) (ladderVec n j.1 (2 * j.1.1 + 1))
              rw [Sz_conjTranspose, Sz_mulVec_ladderVec, Sz_mulVec_ladderVec] at hsym
              have hL' : vecInner (((j.1.1 : ℂ) - (j.2.1 : ℂ)) • ladderVec n j.1 j.2.1)
                  (ladderVec n j.1 (2 * j.1.1 + 1)) =
                  ((j.1.1 : ℂ) - (j.2.1 : ℂ)) * vecInner (ladderVec n j.1 j.2.1) (ladderVec n j.1 (2 * j.1.1 + 1)) := by
                unfold vecInner; rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by simp [mul_assoc])
              have hR' : vecInner (ladderVec n j.1 j.2.1)
                  (((j.1.1 : ℂ) - ((2 * j.1.1 + 1 : ℕ) : ℂ)) • ladderVec n j.1 (2 * j.1.1 + 1)) =
                  ((j.1.1 : ℂ) - ((2 * j.1.1 + 1 : ℕ) : ℂ)) *
                    vecInner (ladderVec n j.1 j.2.1) (ladderVec n j.1 (2 * j.1.1 + 1)) := by
                unfold vecInner; rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by simp; ring)
              rw [hL', hR'] at hsym
              have hdiff : ((j.1.1 : ℂ) - (j.2.1 : ℂ)) - ((j.1.1 : ℂ) - ((2 * j.1.1 + 1 : ℕ) : ℂ)) ≠ 0 := by
                intro hc
                have : j.2.1 = 2 * j.1.1 + 1 := Nat.cast_injective (by linear_combination -hc)
                have := j.2.2; omega
              exact (mul_eq_zero.mp (by linear_combination -hsym)).resolve_left hdiff
          have hrep := ((ladderBasis n).sum_repr (ladderVec n c (2 * c.1 + 1))).symm
          rw [hrep]
          refine Finset.sum_eq_zero (fun j _ => ?_)
          have hv := horth j
          conv_lhs at hv => rw [hrep]
          have hexp : vecInner (ladderVec n j.1 j.2.1)
              (∑ m : LadderIdx n, (ladderBasis n).repr (ladderVec n c (2 * c.1 + 1)) m • ladderBasis n m) =
              (ladderBasis n).repr (ladderVec n c (2 * c.1 + 1)) j *
                vecInner (ladderVec n j.1 j.2.1) (ladderVec n j.1 j.2.1) := by
            unfold vecInner
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ladderBasis_apply]
            rw [Finset.sum_comm, Finset.sum_eq_single j]
            · exact Finset.sum_congr rfl (fun _ _ => by ring)
            · intro m _ hne
              have : ∑ x : TwoCopyIdx n, star (ladderVec n j.1 j.2.1 x) *
                  ((ladderBasis n).repr (ladderVec n c (2 * c.1 + 1)) m * ladderVec n m.1 m.2.1 x) =
                  (ladderBasis n).repr (ladderVec n c (2 * c.1 + 1)) m *
                    vecInner (ladderVec n j.1 j.2.1) (ladderVec n m.1 m.2.1) := by
                unfold vecInner; rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
              rw [this, ladderVec_orthogonal n j m (Ne.symm hne), mul_zero]
            · intro hm; exact (hm (Finset.mem_univ _)).elim
          rw [hexp] at hv
          have hne0 : vecInner (ladderVec n j.1 j.2.1) (ladderVec n j.1 j.2.1) ≠ 0 :=
            fun hz => ladderVec_ne_zero n j.1 j.2.1 (Nat.lt_succ_iff.mp j.2.2) (vecInner_self_eq_zero hz)
          rw [(mul_eq_zero.mp hv).resolve_right hne0, zero_smul]
        rw [hkeq, h0, Matrix.mulVec_zero]
        split_ifs
        · symm; unfold ladderVec; rw [Matrix.mulVec_mulVec, ← pow_succ']; exact h0
        · exact (Matrix.mulVec_zero _).symm
    unfold S123m
    simp only [Matrix.mul_add, Matrix.add_mul, kron2_mul, Matrix.mul_one, Matrix.one_mul, hSm_sp]
  have hR_hw : (kron2 (spinProj n a) 1).mulVec (hwVec3 n u.1.1.1 u.1.2) =
      if u.1.2 = a then hwVec3 n u.1.1.1 u.1.2 else 0 := by
    funext ⟨x, w⟩
    simp only [Matrix.mulVec, dotProduct, kron2, Matrix.of_apply, Matrix.one_apply]
    rw [Fintype.sum_prod_type]
    have h1 : (∑ x' : TwoCopyIdx n, ∑ y : Fin (n + 1),
        spinProj n a x x' * (if w = y then 1 else 0) * hwVec3 n u.1.1.1 u.1.2 (x', y)) =
        ∑ x' : TwoCopyIdx n, spinProj n a x x' * hwVec3 n u.1.1.1 u.1.2 (x', w) := by
      refine Finset.sum_congr rfl (fun x' _ => ?_)
      rw [Finset.sum_eq_single w]
      · simp
      · intro y _ hne; simp [Ne.symm hne]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [h1]
    by_cases hu : u.1.2 = a
    · rw [if_pos hu]
      unfold hwVec3; dsimp only
      by_cases hle : w.1 ≤ (2 * u.1.2.1 + n - u.1.1.1) / 2
      · simp only [hle, ↓reduceIte]
        have hlt : (2 * u.1.2.1 + n - u.1.1.1) / 2 - w.1 < 2 * u.1.2.1 + 1 := by
          have := (couplingS_spec u.2).2.1; omega
        have hsp := congrFun (spinProj_mulVec_ladderVec n a u.1.2 ⟨_, hlt⟩) x
        simp only [Matrix.mulVec, dotProduct, if_pos hu] at hsp
        calc ∑ x' : TwoCopyIdx n, spinProj n a x x' *
                (hw3Coeff n u.1.2.1 ((2 * u.1.2.1 + n - u.1.1.1) / 2) ((2 * u.1.2.1 + n - u.1.1.1) / 2 - w.1) *
                  ladderVec n u.1.2 ((2 * u.1.2.1 + n - u.1.1.1) / 2 - w.1) x')
            = hw3Coeff n u.1.2.1 ((2 * u.1.2.1 + n - u.1.1.1) / 2) ((2 * u.1.2.1 + n - u.1.1.1) / 2 - w.1) *
                ∑ x' : TwoCopyIdx n, spinProj n a x x' * ladderVec n u.1.2 ((2 * u.1.2.1 + n - u.1.1.1) / 2 - w.1) x' := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
          _ = _ := by rw [hsp]
      · simp [hle]
    · rw [if_neg hu, Pi.zero_apply]
      unfold hwVec3; dsimp only
      by_cases hle : w.1 ≤ (2 * u.1.2.1 + n - u.1.1.1) / 2
      · simp only [hle, ↓reduceIte]
        have hlt : (2 * u.1.2.1 + n - u.1.1.1) / 2 - w.1 < 2 * u.1.2.1 + 1 := by
          have := (couplingS_spec u.2).2.1; omega
        have hsp := congrFun (spinProj_mulVec_ladderVec n a u.1.2 ⟨_, hlt⟩) x
        simp only [Matrix.mulVec, dotProduct, if_neg hu, Pi.zero_apply] at hsp
        calc ∑ x' : TwoCopyIdx n, spinProj n a x x' *
                (hw3Coeff n u.1.2.1 ((2 * u.1.2.1 + n - u.1.1.1) / 2) ((2 * u.1.2.1 + n - u.1.1.1) / 2 - w.1) *
                  ladderVec n u.1.2 ((2 * u.1.2.1 + n - u.1.1.1) / 2 - w.1) x')
            = hw3Coeff n u.1.2.1 ((2 * u.1.2.1 + n - u.1.1.1) / 2) ((2 * u.1.2.1 + n - u.1.1.1) / 2 - w.1) *
                ∑ x' : TwoCopyIdx n, spinProj n a x x' * ladderVec n u.1.2 ((2 * u.1.2.1 + n - u.1.1.1) / 2 - w.1) x' := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
          _ = 0 := by rw [hsp, mul_zero]
      · simp [hle]
  have hR : (kron2 (spinProj n a) 1).mulVec (ladderVec3 n u.1.1.1 u.1.2 r.1) =
      if u.1.2 = a then ladderVec3 n u.1.1.1 u.1.2 r.1 else 0 := by
    have hpow : ∀ k : ℕ, (kron2 (spinProj n a) 1).mulVec (ladderVec3 n u.1.1.1 u.1.2 k) =
        if u.1.2 = a then ladderVec3 n u.1.1.1 u.1.2 k else 0 := by
      intro k
      induction k with
      | zero => simpa [ladderVec3] using hR_hw
      | succ k ih =>
        have hstep : ladderVec3 n u.1.1.1 u.1.2 (k + 1) = (S123m n).mulVec (ladderVec3 n u.1.1.1 u.1.2 k) := by
          unfold ladderVec3; rw [pow_succ', ← Matrix.mulVec_mulVec]
        rw [hstep, Matrix.mulVec_mulVec, hcomm_Sm, ← Matrix.mulVec_mulVec, ih]
        split_ifs
        · rfl
        · exact Matrix.mulVec_zero _
    exact hpow r.1
  rw [hL, hR]

/-- Exact rational `betaSqQ n J2 a` matching `betaSqR n J2 a`. -/
def betaSqQ (n J2 a : ℕ) : ℚ :=
  (((n + 1 : ℚ) ^ 2 - (a + 1 : ℚ) ^ 2) *
   ((J2 + n + 2 : ℚ) ^ 2 - 4 * (a + 1 : ℚ) ^ 2) *
   (4 * (a + 1 : ℚ) ^ 2 - ((J2 : ℚ) - (n : ℚ)) ^ 2)) /
  (64 * (2 * (a : ℚ) + 1) * (2 * (a : ℚ) + 3))

lemma betaSqQ_cast (n J2 a : ℕ) : ((betaSqQ n J2 a : ℚ) : ℝ) = betaSqR n J2 a := by
  unfold betaSqQ betaSqR; push_cast; rfl

/-- Exact diagonal entry of `S₂₃²` in `ℚ`. -/
def diagS23Q (n J2 a : ℕ) : ℚ :=
  ((((J2 * (J2 + 2) : ℕ) : ℚ) / 4) + 3 * (((n * (n + 2) : ℕ) : ℚ) / 4) -
    ((a * (a + 1) : ℕ) : ℚ)) / 2

lemma diagS23Q_cast (n J2 a : ℕ) : ((diagS23Q n J2 a : ℚ) : ℂ) = diagS23 n J2 a := by
  unfold diagS23Q diagS23; push_cast; rfl

/-- **Specialization of `mat_unique_of_comm_tridiag` to `SWAP₂₃` in the rescaled `d` gauge**:
any rational `Rp` satisfying the 3 rational checks equals `diag(1/√d) R_orth diag(√d)`! -/
lemma swap23_mat_eq_of_cert {n : ℕ} (J2 : Fin (3 * n + 1)) (hpar : J2.1 % 2 = n % 2)
    (d : Fin (n + 1) → ℚ) (hd_pos : ∀ a, IsValidPair3 n J2.1 a.1 → 0 < d a)
    (S23p Rp : Fin (n + 1) → Fin (n + 1) → ℚ)
    (hS23p_diag : ∀ a, IsValidPair3 n J2.1 a.1 → S23p a a = diagS23Q n J2.1 a.1)
    (hS23p_up : ∀ a b, IsValidPair3 n J2.1 a.1 → IsValidPair3 n J2.1 b.1 → b.1 = a.1 + 1 →
      S23p a b < 0 ∧ S23p a b * S23p a b * d a = betaSqQ n J2.1 a.1 * d b)
    (hS23p_dn : ∀ a b, IsValidPair3 n J2.1 a.1 → IsValidPair3 n J2.1 b.1 → a.1 = b.1 + 1 →
      d a * S23p a b = d b * S23p b a)
    (hS23p_far : ∀ a b, (a.1 + 2 ≤ b.1 ∨ b.1 + 2 ≤ a.1) → S23p a b = 0)
    (hS23p_supp : ∀ a b, ¬ (IsValidPair3 n J2.1 a.1 ∧ IsValidPair3 n J2.1 b.1) → S23p a b = 0)
    (hRp_supp : ∀ a b, ¬ (IsValidPair3 n J2.1 a.1 ∧ IsValidPair3 n J2.1 b.1) → Rp a b = 0)
    (hRp_S23 : ∀ a b, IsValidPair3 n J2.1 a.1 → IsValidPair3 n J2.1 b.1 →
      (∑ c : Fin (n + 1), Rp a c * S23p c b) = ∑ c : Fin (n + 1), S23p a c * Rp c b)
    (hRp_D12 : ∀ a b, IsValidPair3 n J2.1 a.1 → IsValidPair3 n J2.1 b.1 →
      Rp a b * ((b.1 * (b.1 + 1) : ℕ) : ℚ) =
      ((((J2.1 * (J2.1 + 2) + 3 * n * (n + 2) : ℕ) : ℚ) / 4) - ((a.1 * (a.1 + 1) : ℕ) : ℚ)) * Rp a b -
      ∑ c : Fin (n + 1), S23p a c * Rp c b)
    (hRp_tr : (∑ a : Fin (n + 1), if IsValidPair3 n J2.1 a.1 then
        ∑ c : Fin (n + 1), (S23p a c + if a = c then 1 else 0) * Rp c a else 0) =
      ∑ a : Fin (n + 1), if IsValidPair3 n J2.1 a.1 then
        (if (n - a.1) % 2 = 0 then (1 : ℚ) else -1) * (((a.1 * (a.1 + 1) + 1 : ℕ) : ℚ)) else 0) :
    ∀ a b : Fin (n + 1), IsValidPair3 n J2.1 a.1 → IsValidPair3 n J2.1 b.1 →
      ((Rp a b : ℚ) : ℂ) =
      ((Real.sqrt ((d b : ℝ) / (d a : ℝ)) : ℝ) : ℂ) *
        ((E3 n J2.1 b.1 a.1 * swap23 n).trace / ((J2.1 + 1 : ℕ) : ℂ)) := by
  have hJ_lt : J2.1 < 3 * n + 1 := J2.2
  let a_lo : ℕ := if J2.1 ≤ n then (n - J2.1) / 2 else (J2.1 - n) / 2
  let a_hi : ℕ := min n ((J2.1 + n) / 2)
  have ha_lo_le : a_lo ≤ a_hi := by dsimp only [a_lo, a_hi]; split_ifs <;> omega
  let m : ℕ := a_hi - a_lo + 1
  have hm_pos : 0 < m := by omega
  let aOf : Fin m → Fin (n + 1) := fun i => ⟨a_lo + i.1, by dsimp only [m, a_hi] at *; omega⟩
  have haOf_valid : ∀ i : Fin m, IsValidPair3 n J2.1 (aOf i).1 := by
    intro i; have hi := i.2
    dsimp only [aOf, a_lo, a_hi, m] at hi ⊢; unfold IsValidPair3
    split_ifs at hi ⊢ <;> omega
  have haOf_bij : ∀ a : Fin (n + 1), IsValidPair3 n J2.1 a.1 → ∃ i : Fin m, aOf i = a := by
    intro a ha
    rcases ha with ⟨ha0, _, h1, h2, h3⟩
    have hge : a_lo ≤ a.1 := by dsimp only [a_lo]; split_ifs <;> omega
    have hle : a.1 ≤ a_hi := by dsimp only [a_hi]; omega
    exact ⟨⟨a.1 - a_lo, by dsimp only [m]; omega⟩, Fin.ext (by dsimp only [aOf]; omega)⟩
  have haOf_inj : Function.Injective aOf := by
    intro i j h; apply Fin.ext; have := congrArg Fin.val h; dsimp only [aOf] at this; omega
  have hsum_valid : ∀ {α : Type} [AddCommMonoid α] (f : Fin (n + 1) → α),
      (∀ a, ¬ IsValidPair3 n J2.1 a.1 → f a = 0) →
      (∑ a : Fin (n + 1), f a) = ∑ i : Fin m, f (aOf i) := by
    intro α _ f hf0
    rw [← Finset.sum_filter_of_ne (p := fun a : Fin (n + 1) => IsValidPair3 n J2.1 a.1)
      (fun a _ hne => by by_contra h; exact hne (hf0 a h))]
    symm
    refine Finset.sum_bij (fun i _ => aOf i)
      (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, haOf_valid i⟩)
      (fun i _ j _ h => haOf_inj h)
      (fun a ha => by obtain ⟨i, rfl⟩ := haOf_bij a (Finset.mem_filter.mp ha).2; exact ⟨i, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  let cJ : ℂ := ((J2.1 * (J2.1 + 2) + 3 * n * (n + 2) : ℕ) : ℂ) / 4
  let D12 : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i j =>
    if i = j then (((aOf i).1 * ((aOf i).1 + 1) : ℕ) : ℂ) else 0
  let S23_m : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i j => ((S23p (aOf i) (aOf j) : ℚ) : ℂ)
  let R_m : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i j => ((Rp (aOf i) (aOf j) : ℚ) : ℂ)
  let R_orth_m : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i j =>
    (E3 n J2.1 (aOf j).1 (aOf i).1 * swap23 n).trace / ((J2.1 + 1 : ℕ) : ℂ)
  let R_true_m : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i j =>
    ((Real.sqrt ((d (aOf j) : ℝ) / (d (aOf i) : ℝ)) : ℝ) : ℂ) * R_orth_m i j
  have hS23_eq : ∀ i j : Fin m,
      S23_m i j = ((Real.sqrt ((d (aOf j) : ℝ) / (d (aOf i) : ℝ)) : ℝ) : ℂ) *
        S23OrthEntry n J2.1 (aOf i).1 (aOf j).1 := by
    intro i j
    dsimp only [S23_m]; simp only [Matrix.of_apply]
    have hdi : (0 : ℝ) < (d (aOf i) : ℝ) := by exact_mod_cast hd_pos (aOf i) (haOf_valid i)
    have hdj : (0 : ℝ) < (d (aOf j) : ℝ) := by exact_mod_cast hd_pos (aOf j) (haOf_valid j)
    unfold S23OrthEntry
    by_cases hij : (aOf i).1 = (aOf j).1
    · have hEq : i = j := haOf_inj (Fin.ext hij)
      subst hEq
      rw [if_pos rfl, div_self hdi.ne', Real.sqrt_one, Complex.ofReal_one, one_mul,
        hS23p_diag (aOf i) (haOf_valid i), diagS23Q_cast]
    · rw [if_neg hij]
      by_cases h1 : (aOf j).1 = (aOf i).1 + 1
      · rw [if_pos h1]
        obtain ⟨hneg, hsq⟩ := hS23p_up (aOf i) (aOf j) (haOf_valid i) (haOf_valid j) h1
        have hsqR : ((S23p (aOf i) (aOf j) : ℚ) : ℝ) * ((S23p (aOf i) (aOf j) : ℚ) : ℝ) * (d (aOf i) : ℝ) =
            betaSqR n J2.1 (aOf i).1 * (d (aOf j) : ℝ) := by
          have := congrArg (Rat.cast (K := ℝ)) hsq
          simpa [betaSqQ_cast] using this
        have hreal : ((S23p (aOf i) (aOf j) : ℚ) : ℝ) =
            Real.sqrt ((d (aOf j) : ℝ) / (d (aOf i) : ℝ)) * (-(Real.sqrt (betaSqR n J2.1 (aOf i).1))) := by
          have hLneg : ((S23p (aOf i) (aOf j) : ℚ) : ℝ) ≤ 0 := by exact_mod_cast hneg.le
          have hRneg : Real.sqrt ((d (aOf j) : ℝ) / (d (aOf i) : ℝ)) *
              (-(Real.sqrt (betaSqR n J2.1 (aOf i).1))) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) (neg_nonpos.mpr (Real.sqrt_nonneg _))
          have hsq2 : ((S23p (aOf i) (aOf j) : ℚ) : ℝ) * ((S23p (aOf i) (aOf j) : ℚ) : ℝ) =
              (Real.sqrt ((d (aOf j) : ℝ) / (d (aOf i) : ℝ)) * (-(Real.sqrt (betaSqR n J2.1 (aOf i).1)))) *
              (Real.sqrt ((d (aOf j) : ℝ) / (d (aOf i) : ℝ)) * (-(Real.sqrt (betaSqR n J2.1 (aOf i).1)))) := by
            have hb_pos : 0 < betaSqR n J2.1 (aOf i).1 :=
              betaSqR_pos (haOf_valid i) (by rw [← h1]; exact haOf_valid j)
            have hs1 : Real.sqrt ((d (aOf j) : ℝ) / (d (aOf i) : ℝ)) *
                Real.sqrt ((d (aOf j) : ℝ) / (d (aOf i) : ℝ)) = (d (aOf j) : ℝ) / (d (aOf i) : ℝ) :=
              Real.mul_self_sqrt (div_pos hdj hdi).le
            have hs2 : Real.sqrt (betaSqR n J2.1 (aOf i).1) * Real.sqrt (betaSqR n J2.1 (aOf i).1) =
                betaSqR n J2.1 (aOf i).1 := Real.mul_self_sqrt hb_pos.le
            have hR : (Real.sqrt ((d (aOf j) : ℝ) / (d (aOf i) : ℝ)) * (-(Real.sqrt (betaSqR n J2.1 (aOf i).1)))) *
                (Real.sqrt ((d (aOf j) : ℝ) / (d (aOf i) : ℝ)) * (-(Real.sqrt (betaSqR n J2.1 (aOf i).1)))) =
                ((d (aOf j) : ℝ) / (d (aOf i) : ℝ)) * betaSqR n J2.1 (aOf i).1 := by
              calc _ = (Real.sqrt ((d (aOf j) : ℝ) / (d (aOf i) : ℝ)) * Real.sqrt ((d (aOf j) : ℝ) / (d (aOf i) : ℝ))) *
                    (Real.sqrt (betaSqR n J2.1 (aOf i).1) * Real.sqrt (betaSqR n J2.1 (aOf i).1)) := by ring
                _ = _ := by rw [hs1, hs2]
            rw [hR]; field_simp [hdi.ne']; linarith
          nlinarith
        have hc := congrArg Complex.ofReal hreal
        simpa [Complex.ofReal_ratCast] using hc
      · rw [if_neg h1]
        by_cases h2 : (aOf i).1 = (aOf j).1 + 1
        · rw [if_pos h2]
          have hsym := hS23p_dn (aOf i) (aOf j) (haOf_valid i) (haOf_valid j) h2
          obtain ⟨hneg, hsq⟩ := hS23p_up (aOf j) (aOf i) (haOf_valid j) (haOf_valid i) h2
          have hsymR : (d (aOf i) : ℝ) * ((S23p (aOf i) (aOf j) : ℚ) : ℝ) =
              (d (aOf j) : ℝ) * ((S23p (aOf j) (aOf i) : ℚ) : ℝ) := by exact_mod_cast hsym
          have hsqR : ((S23p (aOf j) (aOf i) : ℚ) : ℝ) * ((S23p (aOf j) (aOf i) : ℚ) : ℝ) * (d (aOf j) : ℝ) =
              betaSqR n J2.1 (aOf j).1 * (d (aOf i) : ℝ) := by
            have := congrArg (Rat.cast (K := ℝ)) hsq
            simpa [betaSqQ_cast] using this
          have hreal : ((S23p (aOf i) (aOf j) : ℚ) : ℝ) =
              Real.sqrt ((d (aOf j) : ℝ) / (d (aOf i) : ℝ)) * (-(Real.sqrt (betaSqR n J2.1 (aOf j).1))) := by
            have hLneg : ((S23p (aOf i) (aOf j) : ℚ) : ℝ) ≤ 0 := by
              have : ((S23p (aOf j) (aOf i) : ℚ) : ℝ) ≤ 0 := by exact_mod_cast hneg.le
              nlinarith
            have hRneg : Real.sqrt ((d (aOf j) : ℝ) / (d (aOf i) : ℝ)) *
                (-(Real.sqrt (betaSqR n J2.1 (aOf j).1))) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) (neg_nonpos.mpr (Real.sqrt_nonneg _))
            have hsq2 : ((S23p (aOf i) (aOf j) : ℚ) : ℝ) * ((S23p (aOf i) (aOf j) : ℚ) : ℝ) =
                (Real.sqrt ((d (aOf j) : ℝ) / (d (aOf i) : ℝ)) * (-(Real.sqrt (betaSqR n J2.1 (aOf j).1)))) *
                (Real.sqrt ((d (aOf j) : ℝ) / (d (aOf i) : ℝ)) * (-(Real.sqrt (betaSqR n J2.1 (aOf j).1)))) := by
              have hb_pos : 0 < betaSqR n J2.1 (aOf j).1 :=
                betaSqR_pos (haOf_valid j) (by rw [← h2]; exact haOf_valid i)
              have hs1 : Real.sqrt ((d (aOf j) : ℝ) / (d (aOf i) : ℝ)) *
                  Real.sqrt ((d (aOf j) : ℝ) / (d (aOf i) : ℝ)) = (d (aOf j) : ℝ) / (d (aOf i) : ℝ) :=
                Real.mul_self_sqrt (div_pos hdj hdi).le
              have hs2 : Real.sqrt (betaSqR n J2.1 (aOf j).1) * Real.sqrt (betaSqR n J2.1 (aOf j).1) =
                  betaSqR n J2.1 (aOf j).1 := Real.mul_self_sqrt hb_pos.le
              have hR : (Real.sqrt ((d (aOf j) : ℝ) / (d (aOf i) : ℝ)) * (-(Real.sqrt (betaSqR n J2.1 (aOf j).1)))) *
                  (Real.sqrt ((d (aOf j) : ℝ) / (d (aOf i) : ℝ)) * (-(Real.sqrt (betaSqR n J2.1 (aOf j).1)))) =
                  ((d (aOf j) : ℝ) / (d (aOf i) : ℝ)) * betaSqR n J2.1 (aOf j).1 := by
                calc _ = (Real.sqrt ((d (aOf j) : ℝ) / (d (aOf i) : ℝ)) * Real.sqrt ((d (aOf j) : ℝ) / (d (aOf i) : ℝ))) *
                      (Real.sqrt (betaSqR n J2.1 (aOf j).1) * Real.sqrt (betaSqR n J2.1 (aOf j).1)) := by ring
                  _ = _ := by rw [hs1, hs2]
              rw [hR]
              have hmul : ((d (aOf i) : ℝ) * ((S23p (aOf i) (aOf j) : ℚ) : ℝ)) *
                  ((d (aOf i) : ℝ) * ((S23p (aOf i) (aOf j) : ℚ) : ℝ)) =
                  ((d (aOf j) : ℝ) * ((S23p (aOf j) (aOf i) : ℚ) : ℝ)) *
                  ((d (aOf j) : ℝ) * ((S23p (aOf j) (aOf i) : ℚ) : ℝ)) := by rw [hsymR]
              field_simp [hdi.ne']
              nlinarith [hmul, hsqR]
            nlinarith
          have hc := congrArg Complex.ofReal hreal
          simpa [Complex.ofReal_ratCast] using hc
        · rw [if_neg h2, mul_zero, hS23p_far (aOf i) (aOf j) (by omega)]; simp
  have hmul_orth : ∀ (A B : Matrix (Idx3 n) (Idx3 n) ℂ),
      A * (S123 n).x = (S123 n).x * A → A * (S123 n).y = (S123 n).y * A → A * (S123 n).z = (S123 n).z * A →
      B * (S123 n).x = (S123 n).x * B → B * (S123 n).y = (S123 n).y * B → B * (S123 n).z = (S123 n).z * B →
      ∀ i j : Fin m,
        (E3 n J2.1 (aOf j).1 (aOf i).1 * (A * B)).trace / ((J2.1 + 1 : ℕ) : ℂ) =
        ∑ k : Fin m, ((E3 n J2.1 (aOf k).1 (aOf i).1 * A).trace / ((J2.1 + 1 : ℕ) : ℂ)) *
          ((E3 n J2.1 (aOf j).1 (aOf k).1 * B).trace / ((J2.1 + 1 : ℕ) : ℂ)) := by
    intro A B hAx hAy hAz hBx hBy hBz i j
    have hAB : proj3Opt n J2.1 (aOf i).1 * (A * B) * proj3Opt n J2.1 (aOf j).1 =
        (∑ k : Fin m, ((E3 n J2.1 (aOf k).1 (aOf i).1 * A).trace / ((J2.1 + 1 : ℕ) : ℂ)) *
          ((E3 n J2.1 (aOf j).1 (aOf k).1 * B).trace / ((J2.1 + 1 : ℕ) : ℂ))) •
          E3 n J2.1 (aOf i).1 (aOf j).1 := by
      have hmid : proj3Opt n J2.1 (aOf i).1 * (A * B) * proj3Opt n J2.1 (aOf j).1 =
          ∑ J' : Fin (3 * n + 1), ∑ c : Fin (n + 1),
            (proj3Opt n J2.1 (aOf i).1 * A * proj3Opt n J'.1 c.1) *
            (proj3Opt n J'.1 c.1 * B * proj3Opt n J2.1 (aOf j).1) := by
        have h1 : A * B = ∑ J' : Fin (3 * n + 1), ∑ c : Fin (n + 1),
            A * (proj3Opt n J'.1 c.1 * proj3Opt n J'.1 c.1) * B := by
          calc A * B = A * 1 * B := by rw [Matrix.mul_one]
            _ = A * (∑ J' : Fin (3 * n + 1), ∑ c : Fin (n + 1), proj3Opt n J'.1 c.1) * B := by rw [sum_proj3Opt]
            _ = _ := by simp only [Matrix.mul_sum, Matrix.sum_mul, proj3Opt_mul_self]
        rw [h1]
        simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
      rw [hmid, Finset.sum_eq_single J2]
      · have hfilt := hsum_valid (fun c : Fin (n + 1) =>
            (proj3Opt n J2.1 (aOf i).1 * A * proj3Opt n J2.1 c.1) *
            (proj3Opt n J2.1 c.1 * B * proj3Opt n J2.1 (aOf j).1))
            (fun c hc => by rw [proj3Opt_eq_zero_of_not_valid hc]; simp)
        rw [hfilt, Finset.sum_smul]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [schur_E3 (haOf_valid i) (haOf_valid k) hAx hAy hAz,
            schur_E3 (haOf_valid k) (haOf_valid j) hBx hBy hBz,
            smul_mul_assoc, mul_smul_comm, smul_smul,
            E3_mul_E3 (haOf_valid i) (haOf_valid k) (haOf_valid k) (haOf_valid j), if_pos rfl,
            mul_comm]
      · intro J' _ hne
        refine Finset.sum_eq_zero (fun c _ => ?_)
        rw [proj3Opt_mul_comm_S123_mul_proj3Opt_eq_zero hAx hAy hAz (fun h => hne (Fin.ext h.symm)),
          Matrix.zero_mul]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hAB_x : (A * B) * (S123 n).x = (S123 n).x * (A * B) := by
      rw [Matrix.mul_assoc, hBx, ← Matrix.mul_assoc, hAx, Matrix.mul_assoc]
    have hAB_y : (A * B) * (S123 n).y = (S123 n).y * (A * B) := by
      rw [Matrix.mul_assoc, hBy, ← Matrix.mul_assoc, hAy, Matrix.mul_assoc]
    have hAB_z : (A * B) * (S123 n).z = (S123 n).z * (A * B) := by
      rw [Matrix.mul_assoc, hBz, ← Matrix.mul_assoc, hAz, Matrix.mul_assoc]
    rw [schur_E3 (haOf_valid i) (haOf_valid j) hAB_x hAB_y hAB_z] at hAB
    have htr := congrArg (fun M => (E3 n J2.1 (aOf j).1 (aOf i).1 * M).trace) hAB
    simp only [mul_smul_comm, Matrix.trace_smul, E3_mul_E3 (haOf_valid j) (haOf_valid i) (haOf_valid i) (haOf_valid j),
      ↓reduceIte, E3_diag, proj3Opt_trace (haOf_valid j), smul_eq_mul] at htr
    have hJne : ((J2.1 + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    exact mul_right_cancel₀ hJne htr
  have hsqrt_mul : ∀ i k j : Fin m,
      ((Real.sqrt ((d (aOf k) : ℝ) / (d (aOf i) : ℝ)) : ℝ) : ℂ) *
      ((Real.sqrt ((d (aOf j) : ℝ) / (d (aOf k) : ℝ)) : ℝ) : ℂ) =
      ((Real.sqrt ((d (aOf j) : ℝ) / (d (aOf i) : ℝ)) : ℝ) : ℂ) := by
    intro i k j
    have hdi : (0 : ℝ) < (d (aOf i) : ℝ) := by exact_mod_cast hd_pos (aOf i) (haOf_valid i)
    have hdk : (0 : ℝ) < (d (aOf k) : ℝ) := by exact_mod_cast hd_pos (aOf k) (haOf_valid k)
    have hdj : (0 : ℝ) < (d (aOf j) : ℝ) := by exact_mod_cast hd_pos (aOf j) (haOf_valid j)
    have hr : Real.sqrt ((d (aOf k) : ℝ) / (d (aOf i) : ℝ)) * Real.sqrt ((d (aOf j) : ℝ) / (d (aOf k) : ℝ)) =
        Real.sqrt ((d (aOf j) : ℝ) / (d (aOf i) : ℝ)) := by
      rw [← Real.sqrt_mul (div_pos hdk hdi).le]
      congr 1; field_simp [hdi.ne', hdk.ne']
    exact_mod_cast hr
  have hTr_true : ((S23_m + 1) * R_true_m).trace =
      ∑ i : Fin m, ((-1 : ℂ) ^ (n - (aOf i).1)) * ((((aOf i).1 * ((aOf i).1 + 1) + 1 : ℕ) : ℂ)) := by
    have hP_J2 : (∑ i : Fin m, proj3Opt n J2.1 (aOf i).1) * swap13 n =
        swap13 n * (∑ i : Fin m, proj3Opt n J2.1 (aOf i).1) := by
      have hP_eq : ∀ u : Sector3 n, ∀ r : Fin (u.1.1.1 + 1),
          (∑ i : Fin m, proj3Opt n J2.1 (aOf i).1).mulVec (ladderVec3 n u.1.1.1 u.1.2 r.1) =
          if u.1.1 = J2 then ladderVec3 n u.1.1.1 u.1.2 r.1 else 0 := by
        intro u r
        have hsum : (∑ i : Fin m, proj3Opt n J2.1 (aOf i).1).mulVec (ladderVec3 n u.1.1.1 u.1.2 r.1) =
            ∑ i : Fin m, (proj3Opt n J2.1 (aOf i).1).mulVec (ladderVec3 n u.1.1.1 u.1.2 r.1) := by
          funext p; simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_apply, Finset.sum_mul]
          exact Finset.sum_comm
        rw [hsum]
        by_cases hJ : u.1.1 = J2
        · rw [if_pos hJ]
          obtain ⟨i₀, hi₀⟩ := haOf_bij u.1.2 (by rw [← hJ]; exact u.2)
          rw [Finset.sum_eq_single i₀]
          · unfold proj3Opt; rw [dif_pos (haOf_valid i₀)]
            have hs : (⟨(⟨J2.1, (validPair3_bounds (haOf_valid i₀)).1⟩, ⟨(aOf i₀).1, (validPair3_bounds (haOf_valid i₀)).2⟩), haOf_valid i₀⟩ : Sector3 n) = u := by
              apply Subtype.ext; apply Prod.ext
              · exact Fin.ext (congrArg Fin.val hJ).symm
              · exact Fin.ext (congrArg Fin.val hi₀)
            rw [hs, proj3_mulVec_ladderVec3, if_pos rfl]
          · intro i _ hne
            unfold proj3Opt; rw [dif_pos (haOf_valid i), proj3_mulVec_ladderVec3]
            have hs : (⟨(⟨J2.1, (validPair3_bounds (haOf_valid i)).1⟩, ⟨(aOf i).1, (validPair3_bounds (haOf_valid i)).2⟩), haOf_valid i⟩ : Sector3 n) ≠ u := by
              intro hc; have h2 : aOf i = u.1.2 := Fin.ext (congrArg (fun x : Sector3 n => x.1.2.1) hc)
              exact hne (haOf_inj (h2.trans hi₀.symm))
            rw [if_neg hs]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        · rw [if_neg hJ]
          refine Finset.sum_eq_zero (fun i _ => ?_)
          unfold proj3Opt; rw [dif_pos (haOf_valid i), proj3_mulVec_ladderVec3]
          have hs : (⟨(⟨J2.1, (validPair3_bounds (haOf_valid i)).1⟩, ⟨(aOf i).1, (validPair3_bounds (haOf_valid i)).2⟩), haOf_valid i⟩ : Sector3 n) ≠ u := by
            intro hc; exact hJ (Fin.ext (congrArg (fun x : Sector3 n => x.1.1.1) hc).symm)
          rw [if_neg hs]
      apply eq_of_mulVec_ladderVec3
      intro ⟨u, r⟩
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hP_eq u r]
      have hS123_sw : ((S123 n).casimir).mulVec ((swap13 n).mulVec (ladderVec3 n u.1.1.1 u.1.2 r.1)) =
          (((u.1.1.1 * (u.1.1.1 + 2) : ℕ) : ℂ) / 4) • (swap13 n).mulVec (ladderVec3 n u.1.1.1 u.1.2 r.1) := by
        rw [Matrix.mulVec_mulVec, ← comm_swap13_S123_casimir, ← Matrix.mulVec_mulVec,
          S123sq_mulVec_ladderVec3 u.2, Matrix.mulVec_smul]
      let w := (swap13 n).mulVec (ladderVec3 n u.1.1.1 u.1.2 r.1)
      have hrep := ((ladderBasis3 n).sum_repr w).symm
      have hzero : ∀ j : LadderIdx3 n, j.1.1.1 ≠ u.1.1 → (ladderBasis3 n).repr w j = 0 := by
        intro j hneJ
        have hsym := vecInner_mulVec ((S123 n).casimir) (ladderVec3 n j.1.1.1.1 j.1.1.2 j.2.1) w
        rw [S123_casimir_conjTranspose, S123sq_mulVec_ladderVec3 j.1.2, hS123_sw] at hsym
        have hL : vecInner ((((j.1.1.1.1 * (j.1.1.1.1 + 2) : ℕ) : ℂ) / 4) • ladderVec3 n j.1.1.1.1 j.1.1.2 j.2.1) w =
            (((j.1.1.1.1 * (j.1.1.1.1 + 2) : ℕ) : ℂ) / 4) * vecInner (ladderVec3 n j.1.1.1.1 j.1.1.2 j.2.1) w := by
          unfold vecInner; rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by simp [mul_assoc])
        have hR : vecInner (ladderVec3 n j.1.1.1.1 j.1.1.2 j.2.1) ((((u.1.1.1 * (u.1.1.1 + 2) : ℕ) : ℂ) / 4) • w) =
            (((u.1.1.1 * (u.1.1.1 + 2) : ℕ) : ℂ) / 4) * vecInner (ladderVec3 n j.1.1.1.1 j.1.1.2 j.2.1) w := by
          unfold vecInner; rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by simp; ring)
        rw [hL, hR] at hsym
        have hdiff : (((j.1.1.1.1 * (j.1.1.1.1 + 2) : ℕ) : ℂ) / 4) - (((u.1.1.1 * (u.1.1.1 + 2) : ℕ) : ℂ) / 4) ≠ 0 := by
          intro hc; have hnat : j.1.1.1.1 * (j.1.1.1.1 + 2) = u.1.1.1 * (u.1.1.1 + 2) :=
            Nat.cast_injective (by linear_combination (4 : ℂ) * hc)
          exact hneJ (Fin.ext (by nlinarith))
        have horth : vecInner (ladderVec3 n j.1.1.1.1 j.1.1.2 j.2.1) w = 0 :=
          (mul_eq_zero.mp (by linear_combination -hsym)).resolve_left hdiff
        conv_lhs at horth => rw [hrep]
        have hexp : vecInner (ladderVec3 n j.1.1.1.1 j.1.1.2 j.2.1)
            (∑ k : LadderIdx3 n, (ladderBasis3 n).repr w k • ladderBasis3 n k) =
            (ladderBasis3 n).repr w j *
              vecInner (ladderVec3 n j.1.1.1.1 j.1.1.2 j.2.1) (ladderVec3 n j.1.1.1.1 j.1.1.2 j.2.1) := by
          unfold vecInner
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ladderBasis3_apply]
          rw [Finset.sum_comm, Finset.sum_eq_single j]
          · exact Finset.sum_congr rfl (fun _ _ => by ring)
          · intro k _ hnek
            have : ∑ x : Idx3 n, star (ladderVec3 n j.1.1.1.1 j.1.1.2 j.2.1 x) *
                ((ladderBasis3 n).repr w k * ladderVec3 n k.1.1.1.1 k.1.1.2 k.2.1 x) =
                (ladderBasis3 n).repr w k *
                  vecInner (ladderVec3 n j.1.1.1.1 j.1.1.2 j.2.1) (ladderVec3 n k.1.1.1.1 k.1.1.2 k.2.1) := by
              unfold vecInner; rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
            rw [this, ladderVec3_orthogonal n j k (Ne.symm hnek), mul_zero]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        rw [hexp] at horth
        exact (mul_eq_zero.mp horth).resolve_right
          (ladderVec3_norm_sq_ne_zero j.1.2 j.2.1 (Nat.lt_succ_iff.mp j.2.2))
      have hP_w : (∑ i : Fin m, proj3Opt n J2.1 (aOf i).1).mulVec w = if u.1.1 = J2 then w else 0 := by
        conv_lhs => rw [hrep]
        have hlin : (∑ i : Fin m, proj3Opt n J2.1 (aOf i).1).mulVec
            (∑ k : LadderIdx3 n, (ladderBasis3 n).repr w k • ladderBasis3 n k) =
            ∑ k : LadderIdx3 n, (ladderBasis3 n).repr w k •
              (∑ i : Fin m, proj3Opt n J2.1 (aOf i).1).mulVec (ladderBasis3 n k) := by
          funext p
          simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun q _ => by ring))
        rw [hlin]
        split_ifs with hJ
        · conv_rhs => rw [hrep]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          by_cases hk : k.1.1.1 = u.1.1
          · rw [ladderBasis3_apply, hP_eq k.1 k.2, if_pos (hk.trans hJ)]
          · rw [hzero k hk, zero_smul, zero_smul]
        · refine Finset.sum_eq_zero (fun k _ => ?_)
          by_cases hk : k.1.1.1 = u.1.1
          · rw [ladderBasis3_apply, hP_eq k.1 k.2, if_neg (by rwa [hk]), smul_zero]
          · rw [hzero k hk, zero_smul]
      rw [hP_w]
      split_ifs
      · rfl
      · exact (Matrix.mulVec_zero _).symm
    have hLHS_tr : ((S23_m + 1) * R_true_m).trace =
        ((∑ i : Fin m, proj3Opt n J2.1 (aOf i).1) * (((S23 n).casimir + 1) * swap23 n)).trace / ((J2.1 + 1 : ℕ) : ℂ) := by
      have h1 : ∀ i : Fin m,
          ((S23_m + 1) * R_true_m) i i =
          (proj3Opt n J2.1 (aOf i).1 * (((S23 n).casimir + 1) * swap23 n)).trace / ((J2.1 + 1 : ℕ) : ℂ) := by
        intro i
        simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply, R_true_m, Matrix.of_apply]
        have hsplit : (∑ k : Fin m, (S23_m i k + if i = k then 1 else 0) *
            (((Real.sqrt ((d (aOf i) : ℝ) / (d (aOf k) : ℝ)) : ℝ) : ℂ) * R_orth_m k i)) =
            (∑ k : Fin m, S23_m i k * (((Real.sqrt ((d (aOf i) : ℝ) / (d (aOf k) : ℝ)) : ℝ) : ℂ) * R_orth_m k i)) +
            R_orth_m i i := by
          simp_rw [add_mul, Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_eq_single i]
          · have hdi : (0 : ℝ) < (d (aOf i) : ℝ) := by exact_mod_cast hd_pos (aOf i) (haOf_valid i)
            simp [div_self hdi.ne']
          · intro k _ hne; simp [Ne.symm hne]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        rw [hsplit]
        obtain ⟨hx, hy, hz⟩ := comm_S23_casimir_S123_xyz n
        have hS23_i : (∑ k : Fin m, S23_m i k * (((Real.sqrt ((d (aOf i) : ℝ) / (d (aOf k) : ℝ)) : ℝ) : ℂ) * R_orth_m k i)) =
            (proj3Opt n J2.1 (aOf i).1 * ((S23 n).casimir * swap23 n)).trace / ((J2.1 + 1 : ℕ) : ℂ) := by
          rw [← E3_diag, hmul_orth (S23 n).casimir (swap23 n) hx hy hz (comm_swap23_S123_x n)
            (comm_swap23_S123_y n) (comm_swap23_S123_z n) i i]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          have hS23_tr : S23OrthEntry n J2.1 (aOf i).1 (aOf k).1 =
              (E3 n J2.1 (aOf k).1 (aOf i).1 * (S23 n).casimir).trace / ((J2.1 + 1 : ℕ) : ℂ) := by
            have h2 := proj3Opt_S23_proj3Opt_eq_E3 (haOf_valid i) (haOf_valid k)
            rw [schur_E3 (haOf_valid i) (haOf_valid k) hx hy hz] at h2
            have htr := congrArg (fun M => (E3 n J2.1 (aOf k).1 (aOf i).1 * M).trace) h2
            simp only [mul_smul_comm, Matrix.trace_smul, E3_mul_E3 (haOf_valid k) (haOf_valid i) (haOf_valid i) (haOf_valid k),
              ↓reduceIte, E3_diag, proj3Opt_trace (haOf_valid k), smul_eq_mul] at htr
            exact (mul_right_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)) htr).symm
          rw [hS23_eq i k, hS23_tr]; dsimp only [R_orth_m]; simp only [Matrix.of_apply]
          have hdi : (0 : ℝ) < (d (aOf i) : ℝ) := by exact_mod_cast hd_pos (aOf i) (haOf_valid i)
          have hsq1 : ((Real.sqrt ((d (aOf k) : ℝ) / (d (aOf i) : ℝ)) : ℝ) : ℂ) *
              ((Real.sqrt ((d (aOf i) : ℝ) / (d (aOf k) : ℝ)) : ℝ) : ℂ) = 1 := by
            rw [hsqrt_mul i k i, div_self hdi.ne', Real.sqrt_one, Complex.ofReal_one]
          linear_combination
            ((E3 n J2.1 (aOf k).1 (aOf i).1 * (S23 n).casimir).trace / ((J2.1 + 1 : ℕ) : ℂ) *
              ((E3 n J2.1 (aOf i).1 (aOf k).1 * swap23 n).trace / ((J2.1 + 1 : ℕ) : ℂ))) * hsq1
        rw [hS23_i]
        dsimp only [R_orth_m]; simp only [Matrix.of_apply, E3_diag, Matrix.add_mul, Matrix.one_mul,
          Matrix.mul_add, Matrix.trace_add, add_div]
      simp only [Matrix.trace, Matrix.diag, h1, ← Finset.sum_div, Matrix.sum_mul, Matrix.sum_apply]
      rw [Finset.sum_comm]
    rw [hLHS_tr]
    have hconj : ((∑ i : Fin m, proj3Opt n J2.1 (aOf i).1) * (((S23 n).casimir + 1) * swap23 n)).trace =
        ((∑ i : Fin m, proj3Opt n J2.1 (aOf i).1) * (((S12 n).casimir + 1) * swap12 n)).trace := by
      have hsw13_23 : swap13 n * (S23 n).casimir * swap13 n = (S12 n).casimir := by
        rw [← swap13_mul_S12_casimir]
        calc swap13 n * (swap13 n * (S12 n).casimir * swap13 n) * swap13 n
            = (swap13 n * swap13 n) * (S12 n).casimir * (swap13 n * swap13 n) := by simp only [Matrix.mul_assoc]
          _ = (S12 n).casimir := by rw [swap13_mul_self, Matrix.one_mul, Matrix.mul_one]
      have hsw13_sw23 : swap13 n * swap23 n * swap13 n = swap12 n := by
        rw [← swap13_mul_swap12]
        calc swap13 n * (swap13 n * swap12 n * swap13 n) * swap13 n
            = (swap13 n * swap13 n) * swap12 n * (swap13 n * swap13 n) := by simp only [Matrix.mul_assoc]
          _ = swap12 n := by rw [swap13_mul_self, Matrix.one_mul, Matrix.mul_one]
      let P_J2 := ∑ i : Fin m, proj3Opt n J2.1 (aOf i).1
      calc (P_J2 * (((S23 n).casimir + 1) * swap23 n)).trace
          = (swap13 n * (P_J2 * (((S23 n).casimir + 1) * swap23 n)) * swap13 n).trace := by
              rw [Matrix.trace_mul_comm _ (swap13 n), ← Matrix.mul_assoc (swap13 n), swap13_mul_self, Matrix.one_mul]
        _ = (P_J2 * ((swap13 n * ((S23 n).casimir + 1) * swap13 n) * (swap13 n * swap23 n * swap13 n))).trace := by
              have hP : swap13 n * P_J2 = P_J2 * swap13 n := hP_J2.symm
              calc (swap13 n * (P_J2 * (((S23 n).casimir + 1) * swap23 n)) * swap13 n).trace
                  = ((swap13 n * P_J2) * (((S23 n).casimir + 1) * swap23 n) * swap13 n).trace := by
                      simp only [Matrix.mul_assoc]
                _ = (P_J2 * (swap13 n * ((S23 n).casimir + 1) * (1 * swap23 n) * swap13 n)).trace := by
                      rw [hP, Matrix.one_mul]; simp only [Matrix.mul_assoc]
                _ = (P_J2 * ((swap13 n * ((S23 n).casimir + 1) * swap13 n) * (swap13 n * swap23 n * swap13 n))).trace := by
                      rw [← swap13_mul_self n]; simp only [Matrix.mul_assoc]
        _ = (P_J2 * (((S12 n).casimir + 1) * swap12 n)).trace := by
              rw [hsw13_sw23]
              have h1 : swap13 n * ((S23 n).casimir + 1) * swap13 n = (S12 n).casimir + 1 := by
                simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, swap13_mul_self, hsw13_23]
              rw [h1]
    rw [hconj, Matrix.sum_mul, Matrix.trace_sum, Finset.sum_div]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hterm : proj3Opt n J2.1 (aOf i).1 * (((S12 n).casimir + 1) * swap12 n) =
        (((-1 : ℂ) ^ (n - (aOf i).1)) * ((((aOf i).1 * ((aOf i).1 + 1) + 1 : ℕ) : ℂ))) •
          proj3Opt n J2.1 (aOf i).1 := by
      calc proj3Opt n J2.1 (aOf i).1 * (((S12 n).casimir + 1) * swap12 n)
          = (proj3Opt n J2.1 (aOf i).1 * (S12 n).casimir + proj3Opt n J2.1 (aOf i).1) * swap12 n := by
              rw [← Matrix.mul_assoc, Matrix.mul_add, Matrix.mul_one]
        _ = ((((aOf i).1 * ((aOf i).1 + 1) + 1 : ℕ) : ℂ) • proj3Opt n J2.1 (aOf i).1) * swap12 n := by
              rw [proj3Opt_mul_S12_casimir, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
        _ = _ := by
              rw [smul_mul_assoc, proj3Opt_mul_swap12, smul_smul, mul_comm]
    rw [hterm, Matrix.trace_smul, proj3Opt_trace (haOf_valid i), smul_eq_mul,
      mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))]
  have hRt_eq : R_m = R_true_m := by
    apply mat_unique_of_comm_tridiag D12 S23_m R_m R_true_m cJ
    · intro i j hij; dsimp only [D12]; simp [hij]
    · intro i j hij; dsimp only [D12]; simp only [Matrix.of_apply, ↓reduceIte]
      intro hc
      have hnat := Nat.cast_injective hc
      have : (aOf i).1 = (aOf j).1 := by nlinarith
      exact hij (haOf_inj (Fin.ext this))
    · intro i hi
      rw [hS23_eq]
      have hdi : (0 : ℝ) < (d (aOf i) : ℝ) := by exact_mod_cast hd_pos (aOf i) (haOf_valid i)
      have hdj : (0 : ℝ) < (d (aOf ⟨i.1 + 1, hi⟩) : ℝ) := by
        exact_mod_cast hd_pos (aOf ⟨i.1 + 1, hi⟩) (haOf_valid ⟨i.1 + 1, hi⟩)
      have hstep : (aOf ⟨i.1 + 1, hi⟩).1 = (aOf i).1 + 1 := by dsimp only [aOf]; omega
      unfold S23OrthEntry
      rw [if_neg (by omega), if_pos hstep]
      have h1 : Real.sqrt ((d (aOf ⟨i.1 + 1, hi⟩) : ℝ) / (d (aOf i) : ℝ)) ≠ 0 :=
        (Real.sqrt_pos.mpr (div_pos hdj hdi)).ne'
      have h2 : Real.sqrt (betaSqR n J2.1 (aOf i).1) ≠ 0 :=
        (Real.sqrt_pos.mpr (betaSqR_pos (haOf_valid i) (by rw [← hstep]; exact haOf_valid ⟨i.1 + 1, hi⟩))).ne'
      exact mul_ne_zero (by exact_mod_cast h1) (by exact_mod_cast (neg_ne_zero.mpr h2))
    · ext i j
      simp only [Matrix.mul_apply, R_true_m, Matrix.of_apply]
      have h1 : ∀ k : Fin m,
          ((Real.sqrt ((d (aOf k) : ℝ) / (d (aOf i) : ℝ)) : ℝ) : ℂ) * R_orth_m i k *
            (((Real.sqrt ((d (aOf j) : ℝ) / (d (aOf k) : ℝ)) : ℝ) : ℂ) * R_orth_m k j) =
          ((Real.sqrt ((d (aOf j) : ℝ) / (d (aOf i) : ℝ)) : ℝ) : ℂ) * (R_orth_m i k * R_orth_m k j) := by
        intro k
        calc _ = (((Real.sqrt ((d (aOf k) : ℝ) / (d (aOf i) : ℝ)) : ℝ) : ℂ) *
              ((Real.sqrt ((d (aOf j) : ℝ) / (d (aOf k) : ℝ)) : ℝ) : ℂ)) * (R_orth_m i k * R_orth_m k j) := by ring
          _ = _ := by rw [hsqrt_mul]
      simp_rw [h1, ← Finset.mul_sum]
      have hm := hmul_orth (swap23 n) (swap23 n) (comm_swap23_S123_x n) (comm_swap23_S123_y n)
        (comm_swap23_S123_z n) (comm_swap23_S123_x n) (comm_swap23_S123_y n) (comm_swap23_S123_z n) i j
      dsimp only [R_orth_m]; simp only [Matrix.of_apply]
      rw [← hm, swap23_mul_self, Matrix.mul_one, E3_trace (haOf_valid j) (haOf_valid i)]
      by_cases hij : i = j
      · subst hij
        have hdi : (0 : ℝ) < (d (aOf i) : ℝ) := by exact_mod_cast hd_pos (aOf i) (haOf_valid i)
        have hJne : ((J2.1 + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
        rw [if_pos rfl, Matrix.one_apply_eq, div_self hdi.ne', Real.sqrt_one, Complex.ofReal_one,
          one_mul, div_self hJne]
      · have hne : (aOf j).1 ≠ (aOf i).1 := fun hc => hij (haOf_inj (Fin.ext hc)).symm
        rw [if_neg hne, Matrix.one_apply_ne hij, zero_div, mul_zero]
    · ext i j
      simp only [Matrix.mul_apply, R_true_m, Matrix.of_apply]
      have hS23_tr : ∀ u v : Fin m,
          S23OrthEntry n J2.1 (aOf u).1 (aOf v).1 =
          (E3 n J2.1 (aOf v).1 (aOf u).1 * (S23 n).casimir).trace / ((J2.1 + 1 : ℕ) : ℂ) := by
        intro u v
        have h1 := proj3Opt_S23_proj3Opt_eq_E3 (haOf_valid u) (haOf_valid v)
        obtain ⟨hx, hy, hz⟩ := comm_S23_casimir_S123_xyz n
        rw [schur_E3 (haOf_valid u) (haOf_valid v) hx hy hz] at h1
        have htr := congrArg (fun M => (E3 n J2.1 (aOf v).1 (aOf u).1 * M).trace) h1
        simp only [mul_smul_comm, Matrix.trace_smul, E3_mul_E3 (haOf_valid v) (haOf_valid u) (haOf_valid u) (haOf_valid v),
          ↓reduceIte, E3_diag, proj3Opt_trace (haOf_valid v), smul_eq_mul] at htr
        exact (mul_right_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)) htr).symm
      have hL : (∑ k : Fin m, ((Real.sqrt ((d (aOf k) : ℝ) / (d (aOf i) : ℝ)) : ℝ) : ℂ) * R_orth_m i k * S23_m k j) =
          ((Real.sqrt ((d (aOf j) : ℝ) / (d (aOf i) : ℝ)) : ℝ) : ℂ) *
            ((E3 n J2.1 (aOf j).1 (aOf i).1 * (swap23 n * (S23 n).casimir)).trace / ((J2.1 + 1 : ℕ) : ℂ)) := by
        obtain ⟨hx, hy, hz⟩ := comm_S23_casimir_S123_xyz n
        rw [hmul_orth (swap23 n) (S23 n).casimir (comm_swap23_S123_x n) (comm_swap23_S123_y n)
          (comm_swap23_S123_z n) hx hy hz i j, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [hS23_eq k j, hS23_tr k j]; dsimp only [R_orth_m]; simp only [Matrix.of_apply]
        linear_combination
          (((E3 n J2.1 (aOf k).1 (aOf i).1 * swap23 n).trace / ((J2.1 + 1 : ℕ) : ℂ)) *
            ((E3 n J2.1 (aOf j).1 (aOf k).1 * (S23 n).casimir).trace / ((J2.1 + 1 : ℕ) : ℂ))) * hsqrt_mul i k j
      have hR : (∑ k : Fin m, S23_m i k * (((Real.sqrt ((d (aOf j) : ℝ) / (d (aOf k) : ℝ)) : ℝ) : ℂ) * R_orth_m k j)) =
          ((Real.sqrt ((d (aOf j) : ℝ) / (d (aOf i) : ℝ)) : ℝ) : ℂ) *
            ((E3 n J2.1 (aOf j).1 (aOf i).1 * ((S23 n).casimir * swap23 n)).trace / ((J2.1 + 1 : ℕ) : ℂ)) := by
        obtain ⟨hx, hy, hz⟩ := comm_S23_casimir_S123_xyz n
        rw [hmul_orth (S23 n).casimir (swap23 n) hx hy hz (comm_swap23_S123_x n) (comm_swap23_S123_y n)
          (comm_swap23_S123_z n) i j, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [hS23_eq i k, hS23_tr i k]; dsimp only [R_orth_m]; simp only [Matrix.of_apply]
        linear_combination
          (((E3 n J2.1 (aOf k).1 (aOf i).1 * (S23 n).casimir).trace / ((J2.1 + 1 : ℕ) : ℂ)) *
            ((E3 n J2.1 (aOf j).1 (aOf k).1 * swap23 n).trace / ((J2.1 + 1 : ℕ) : ℂ))) * hsqrt_mul i k j
      rw [hL, hR, comm_swap23_S23_casimir]
    · have hsw_S12 : swap23 n * (S12 n).casimir =
          ((S123 n).casimir + (3 * (((n * (n + 2) : ℕ) : ℂ) / 4)) • 1 - (S12 n).casimir - (S23 n).casimir) * swap23 n := by
        have h13 : swap23 n * (S12 n).casimir * swap23 n = ((T1 n).add (T3 n) (comm_T1_T3 n)).casimir := by
          have hx : swap23 n * (S12 n).x * swap23 n = ((T1 n).add (T3 n) (comm_T1_T3 n)).x := by
            change swap23 n * (kron2 (kron (dickeJx n) 1) 1 + kron2 (kron 1 (dickeJx n)) 1) * swap23 n =
              kron2 (kron (dickeJx n) 1) 1 + kron2 1 (dickeJx n)
            rw [← kron_one (ι := Fin (n + 1))]
            simp only [Matrix.mul_add, Matrix.add_mul, swap23_mul_kron3, Matrix.mul_assoc,
              swap23_mul_self, Matrix.mul_one]
          have hy : swap23 n * (S12 n).y * swap23 n = ((T1 n).add (T3 n) (comm_T1_T3 n)).y := by
            change swap23 n * (kron2 (kron (dickeJy n) 1) 1 + kron2 (kron 1 (dickeJy n)) 1) * swap23 n =
              kron2 (kron (dickeJy n) 1) 1 + kron2 1 (dickeJy n)
            rw [← kron_one (ι := Fin (n + 1))]
            simp only [Matrix.mul_add, Matrix.add_mul, swap23_mul_kron3, Matrix.mul_assoc,
              swap23_mul_self, Matrix.mul_one]
          have hz : swap23 n * (S12 n).z * swap23 n = ((T1 n).add (T3 n) (comm_T1_T3 n)).z := by
            change swap23 n * (kron2 (kron (dickeJz n) 1) 1 + kron2 (kron 1 (dickeJz n)) 1) * swap23 n =
              kron2 (kron (dickeJz n) 1) 1 + kron2 1 (dickeJz n)
            rw [← kron_one (ι := Fin (n + 1))]
            simp only [Matrix.mul_add, Matrix.add_mul, swap23_mul_kron3, Matrix.mul_assoc,
              swap23_mul_self, Matrix.mul_one]
          have hsq : ∀ A : Matrix (Idx3 n) (Idx3 n) ℂ,
              swap23 n * (A * A) * swap23 n = (swap23 n * A * swap23 n) * (swap23 n * A * swap23 n) := by
            intro A
            calc swap23 n * (A * A) * swap23 n
                = swap23 n * A * ((swap23 n * swap23 n) * A) * swap23 n := by rw [swap23_mul_self, Matrix.one_mul]; simp only [Matrix.mul_assoc]
              _ = _ := by simp only [Matrix.mul_assoc]
          unfold Su2Triple.casimir; simp only [Matrix.mul_add, Matrix.add_mul, hsq, hx, hy, hz]
        have hsum3 : ((T1 n).add (T3 n) (comm_T1_T3 n)).casimir =
            (S123 n).casimir + (3 * (((n * (n + 2) : ℕ) : ℂ) / 4)) • 1 - (S12 n).casimir - (S23 n).casimir := by
          have hc12 : (S12 n).casimir = (T1 n).casimir + (T2 n).casimir + (2 : ℂ) • (T1 n).dot (T2 n) :=
            (comm_T1_T2 n).casimir_add
          have hc23 : (S23 n).casimir = (T2 n).casimir + (T3 n).casimir + (2 : ℂ) • (T2 n).dot (T3 n) :=
            (comm_T2_T3 n).casimir_add
          have hc13 : ((T1 n).add (T3 n) (comm_T1_T3 n)).casimir =
              (T1 n).casimir + (T3 n).casimir + (2 : ℂ) • (T1 n).dot (T3 n) :=
            (comm_T1_T3 n).casimir_add
          have hc123 : (S123 n).casimir = (S12 n).casimir + (T3 n).casimir + (2 : ℂ) • (S12 n).dot (T3 n) :=
            ((comm_T1_T2 n).add_left (comm_T1_T3 n) (comm_T2_T3 n)).casimir_add
          have hdot : (S12 n).dot (T3 n) = (T1 n).dot (T3 n) + (T2 n).dot (T3 n) := by
            unfold Su2Triple.dot S12 Su2Triple.add; simp only [Matrix.add_mul]; abel
          rw [hc123, hc12, hc23, hc13, hdot, T1_casimir, T2_casimir, T3_casimir]; module
        calc swap23 n * (S12 n).casimir = (swap23 n * (S12 n).casimir * swap23 n) * swap23 n := by
                rw [Matrix.mul_assoc, swap23_mul_self, Matrix.mul_one]
          _ = _ := by rw [h13, hsum3]
      ext i j
      have hL : (R_true_m * D12) i j =
          ((Real.sqrt ((d (aOf j) : ℝ) / (d (aOf i) : ℝ)) : ℝ) : ℂ) *
            ((E3 n J2.1 (aOf j).1 (aOf i).1 * (swap23 n * (S12 n).casimir)).trace / ((J2.1 + 1 : ℕ) : ℂ)) := by
        simp only [Matrix.mul_apply, D12, Matrix.of_apply]
        rw [Finset.sum_eq_single j]
        · simp only [↓reduceIte, R_true_m, R_orth_m, Matrix.of_apply]
          have htr : (E3 n J2.1 (aOf j).1 (aOf i).1 * (swap23 n * (S12 n).casimir)).trace =
              (((aOf j).1 * ((aOf j).1 + 1) : ℕ) : ℂ) * (E3 n J2.1 (aOf j).1 (aOf i).1 * swap23 n).trace := by
            calc (E3 n J2.1 (aOf j).1 (aOf i).1 * (swap23 n * (S12 n).casimir)).trace
                = (((S12 n).casimir * E3 n J2.1 (aOf j).1 (aOf i).1) * swap23 n).trace := by
                    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
              _ = (((aOf j).1 * ((aOf j).1 + 1) : ℕ) : ℂ) * (E3 n J2.1 (aOf j).1 (aOf i).1 * swap23 n).trace := by
                    rw [← E3_left_proj n J2.1 (aOf j).1 (aOf i).1, ← Matrix.mul_assoc,
                      S12_casimir_mul_proj3Opt, smul_mul_assoc, smul_mul_assoc, Matrix.trace_smul,
                      E3_left_proj, smul_eq_mul]
          rw [htr]; ring
        · intro k _ hne; simp [hne]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      have hR : ((cJ • 1 - D12 - S23_m) * R_true_m) i j =
          ((Real.sqrt ((d (aOf j) : ℝ) / (d (aOf i) : ℝ)) : ℝ) : ℂ) *
            ((E3 n J2.1 (aOf j).1 (aOf i).1 *
              (((S123 n).casimir + (3 * (((n * (n + 2) : ℕ) : ℂ) / 4)) • 1 - (S12 n).casimir - (S23 n).casimir) *
                swap23 n)).trace / ((J2.1 + 1 : ℕ) : ℂ)) := by
        have hS23_part : (S23_m * R_true_m) i j =
            ((Real.sqrt ((d (aOf j) : ℝ) / (d (aOf i) : ℝ)) : ℝ) : ℂ) *
              ((E3 n J2.1 (aOf j).1 (aOf i).1 * ((S23 n).casimir * swap23 n)).trace / ((J2.1 + 1 : ℕ) : ℂ)) := by
          simp only [Matrix.mul_apply, R_true_m, Matrix.of_apply]
          obtain ⟨hx, hy, hz⟩ := comm_S23_casimir_S123_xyz n
          rw [hmul_orth (S23 n).casimir (swap23 n) hx hy hz (comm_swap23_S123_x n) (comm_swap23_S123_y n)
            (comm_swap23_S123_z n) i j, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          have hS23_tr : S23OrthEntry n J2.1 (aOf i).1 (aOf k).1 =
              (E3 n J2.1 (aOf k).1 (aOf i).1 * (S23 n).casimir).trace / ((J2.1 + 1 : ℕ) : ℂ) := by
            have h1 := proj3Opt_S23_proj3Opt_eq_E3 (haOf_valid i) (haOf_valid k)
            rw [schur_E3 (haOf_valid i) (haOf_valid k) hx hy hz] at h1
            have htr := congrArg (fun M => (E3 n J2.1 (aOf k).1 (aOf i).1 * M).trace) h1
            simp only [mul_smul_comm, Matrix.trace_smul, E3_mul_E3 (haOf_valid k) (haOf_valid i) (haOf_valid i) (haOf_valid k),
              ↓reduceIte, E3_diag, proj3Opt_trace (haOf_valid k), smul_eq_mul] at htr
            exact (mul_right_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)) htr).symm
          rw [hS23_eq i k, hS23_tr]; dsimp only [R_orth_m]; simp only [Matrix.of_apply]
          linear_combination
            (((E3 n J2.1 (aOf k).1 (aOf i).1 * (S23 n).casimir).trace / ((J2.1 + 1 : ℕ) : ℂ)) *
              ((E3 n J2.1 (aOf j).1 (aOf k).1 * swap23 n).trace / ((J2.1 + 1 : ℕ) : ℂ))) * hsqrt_mul i k j
        have hD12_part : (D12 * R_true_m) i j = (((aOf i).1 * ((aOf i).1 + 1) : ℕ) : ℂ) * R_true_m i j := by
          simp only [Matrix.mul_apply, D12, Matrix.of_apply]
          rw [Finset.sum_eq_single i]
          · simp
          · intro k _ hne; simp [Ne.symm hne]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        have htr_lin : (E3 n J2.1 (aOf j).1 (aOf i).1 *
            (((S123 n).casimir + (3 * (((n * (n + 2) : ℕ) : ℂ) / 4)) • 1 - (S12 n).casimir - (S23 n).casimir) *
              swap23 n)).trace =
            (cJ - (((aOf i).1 * ((aOf i).1 + 1) : ℕ) : ℂ)) * (E3 n J2.1 (aOf j).1 (aOf i).1 * swap23 n).trace -
            (E3 n J2.1 (aOf j).1 (aOf i).1 * ((S23 n).casimir * swap23 n)).trace := by
          have h1 : E3 n J2.1 (aOf j).1 (aOf i).1 * (S123 n).casimir =
              (((J2.1 * (J2.1 + 2) : ℕ) : ℂ) / 4) • E3 n J2.1 (aOf j).1 (aOf i).1 := by
            rw [← E3_right_proj n J2.1 (aOf j).1 (aOf i).1, Matrix.mul_assoc, proj3Opt_mul_S123_casimir,
              mul_smul_comm, E3_right_proj]
          have h2 : E3 n J2.1 (aOf j).1 (aOf i).1 * (S12 n).casimir =
              (((aOf i).1 * ((aOf i).1 + 1) : ℕ) : ℂ) • E3 n J2.1 (aOf j).1 (aOf i).1 := by
            rw [← E3_right_proj n J2.1 (aOf j).1 (aOf i).1, Matrix.mul_assoc, proj3Opt_mul_S12_casimir,
              mul_smul_comm, E3_right_proj]
          simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_add, Matrix.trace_sub,
            Matrix.trace_add, ← Matrix.mul_assoc (E3 n J2.1 (aOf j).1 (aOf i).1), h1, h2,
            smul_mul_assoc, mul_smul_comm, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
          dsimp only [cJ]; push_cast; ring
        have hLHS_exp : ((cJ • 1 - D12 - S23_m) * R_true_m) i j =
            (cJ - (((aOf i).1 * ((aOf i).1 + 1) : ℕ) : ℂ)) * R_true_m i j - (S23_m * R_true_m) i j := by
          simp only [Matrix.sub_mul, smul_mul_assoc, Matrix.one_mul, Matrix.sub_apply, Matrix.smul_apply,
            smul_eq_mul, hD12_part]; ring
        rw [hLHS_exp, hS23_part, htr_lin]
        dsimp only [R_true_m, R_orth_m]; simp only [Matrix.of_apply]; ring
      rw [hL, hR, hsw_S12]
    · ext i j; simp only [Matrix.mul_apply, R_m, S23_m, Matrix.of_apply]
      have h1 := congrArg (Rat.cast (K := ℂ)) (hRp_S23 (aOf i) (aOf j) (haOf_valid i) (haOf_valid j))
      simp only [Rat.cast_sum, Rat.cast_mul] at h1
      rw [hsum_valid (fun c => ((Rp (aOf i) c : ℚ) : ℂ) * ((S23p c (aOf j) : ℚ) : ℂ))
            (fun c hc => by rw [hRp_supp _ _ (fun h => hc h.2)]; simp),
          hsum_valid (fun c => ((S23p (aOf i) c : ℚ) : ℂ) * ((Rp c (aOf j) : ℚ) : ℂ))
            (fun c hc => by rw [hS23p_supp _ _ (fun h => hc h.2)]; simp)] at h1
      exact h1
    · ext i j
      have hL : (R_m * D12) i j = ((Rp (aOf i) (aOf j) : ℚ) : ℂ) * (((aOf j).1 * ((aOf j).1 + 1) : ℕ) : ℂ) := by
        simp only [Matrix.mul_apply, R_m, D12, Matrix.of_apply]
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hne; simp [hne]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      have hR : ((cJ • 1 - D12 - S23_m) * R_m) i j =
          (cJ - (((aOf i).1 * ((aOf i).1 + 1) : ℕ) : ℂ)) * ((Rp (aOf i) (aOf j) : ℚ) : ℂ) -
          ∑ k : Fin m, ((S23p (aOf i) (aOf k) : ℚ) : ℂ) * ((Rp (aOf k) (aOf j) : ℚ) : ℂ) := by
        have hD : (D12 * R_m) i j = (((aOf i).1 * ((aOf i).1 + 1) : ℕ) : ℂ) * ((Rp (aOf i) (aOf j) : ℚ) : ℂ) := by
          simp only [Matrix.mul_apply, D12, R_m, Matrix.of_apply]
          rw [Finset.sum_eq_single i]
          · simp
          · intro k _ hne; simp [Ne.symm hne]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        simp only [Matrix.sub_mul, smul_mul_assoc, Matrix.one_mul, Matrix.sub_apply, Matrix.smul_apply,
          smul_eq_mul, hD]
        simp only [Matrix.mul_apply, S23_m, R_m, Matrix.of_apply]; ring
      rw [hL, hR]
      have h1 := congrArg (Rat.cast (K := ℂ)) (hRp_D12 (aOf i) (aOf j) (haOf_valid i) (haOf_valid j))
      simp only [Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_sum, Rat.cast_natCast, Rat.cast_ofNat] at h1
      rw [hsum_valid (fun c => ((S23p (aOf i) c : ℚ) : ℂ) * ((Rp c (aOf j) : ℚ) : ℂ))
            (fun c hc => by rw [hS23p_supp _ _ (fun h => hc h.2)]; simp)] at h1
      exact h1
    · rw [hTr_true]
      have h1 := congrArg (Rat.cast (K := ℂ)) hRp_tr
      have hL_eq : ((S23_m + 1) * R_m).trace =
          ∑ a : Fin (n + 1), if IsValidPair3 n J2.1 a.1 then
            ∑ c : Fin (n + 1), (((S23p a c : ℚ) : ℂ) + if a = c then 1 else 0) * ((Rp c a : ℚ) : ℂ) else 0 := by
        rw [hsum_valid (fun a => if IsValidPair3 n J2.1 a.1 then
              ∑ c : Fin (n + 1), (((S23p a c : ℚ) : ℂ) + if a = c then 1 else 0) * ((Rp c a : ℚ) : ℂ) else 0)
            (fun a ha => by rw [if_neg ha])]
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply,
          S23_m, R_m, Matrix.of_apply]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [if_pos (haOf_valid i),
          hsum_valid (fun c => (((S23p (aOf i) c : ℚ) : ℂ) + if aOf i = c then 1 else 0) * ((Rp c (aOf i) : ℚ) : ℂ))
            (fun c hc => by rw [hRp_supp _ _ (fun h => hc h.1)]; simp)]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        by_cases hik : i = k
        · subst hik; rw [if_pos rfl, if_pos rfl]
        · have : aOf i ≠ aOf k := fun hc => hik (haOf_inj hc)
          rw [if_neg hik, if_neg this]
      have hR_eq : (∑ i : Fin m, ((-1 : ℂ) ^ (n - (aOf i).1)) * ((((aOf i).1 * ((aOf i).1 + 1) + 1 : ℕ) : ℂ))) =
          ∑ a : Fin (n + 1), if IsValidPair3 n J2.1 a.1 then
            (if (n - a.1) % 2 = 0 then (1 : ℂ) else -1) * (((a.1 * (a.1 + 1) + 1 : ℕ) : ℂ)) else 0 := by
        rw [hsum_valid _ (fun a ha => by rw [if_neg ha])]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [if_pos (haOf_valid i)]
        have hp : (-1 : ℂ) ^ (n - (aOf i).1) = if (n - (aOf i).1) % 2 = 0 then 1 else -1 := by
          rcases Nat.even_or_odd' (n - (aOf i).1) with ⟨k, hk | hk⟩
          · rw [hk]; simp [pow_mul]
          · rw [hk]; simp [pow_add, pow_mul]
        rw [hp]
      rw [hL_eq, hR_eq]
      have h1L : (((∑ a : Fin (n + 1), if IsValidPair3 n J2.1 a.1 then
          ∑ c : Fin (n + 1), (S23p a c + if a = c then 1 else 0) * Rp c a else 0 : ℚ) : ℂ)) =
          ∑ a : Fin (n + 1), if IsValidPair3 n J2.1 a.1 then
            ∑ c : Fin (n + 1), (((S23p a c : ℚ) : ℂ) + if a = c then 1 else 0) * ((Rp c a : ℚ) : ℂ) else 0 := by
        rw [Rat.cast_sum]; refine Finset.sum_congr rfl (fun a _ => ?_)
        split_ifs
        · rw [Rat.cast_sum]; refine Finset.sum_congr rfl (fun c _ => ?_)
          rw [Rat.cast_mul, Rat.cast_add]; split_ifs <;> simp
        · simp
      have h1R : (((∑ a : Fin (n + 1), if IsValidPair3 n J2.1 a.1 then
          (if (n - a.1) % 2 = 0 then (1 : ℚ) else -1) * (((a.1 * (a.1 + 1) + 1 : ℕ) : ℚ)) else 0 : ℚ) : ℂ)) =
          ∑ a : Fin (n + 1), if IsValidPair3 n J2.1 a.1 then
            (if (n - a.1) % 2 = 0 then (1 : ℂ) else -1) * (((a.1 * (a.1 + 1) + 1 : ℕ) : ℂ)) else 0 := by
        rw [Rat.cast_sum]; refine Finset.sum_congr rfl (fun a _ => ?_)
        split_ifs <;> simp
      rw [← h1L, ← h1R]; exact h1
    · rw [hTr_true]
      let f : ℕ → ℤ := fun k => (((a_lo + k) * (a_lo + k + 1) + 1 : ℕ) : ℤ)
      have hf_pos : 0 < f 0 := by dsimp [f]; exact_mod_cast Nat.succ_pos _
      have hf_inc : ∀ k, f k < f (k + 1) := by intro k; dsimp [f]; push_cast; nlinarith
      have halt : ∀ q : ℕ, 0 < q → 0 < ((-1 : ℤ) ^ (q - 1)) * ∑ i : Fin q, ((-1 : ℤ) ^ i.1) * f i.1 := by
        intro q
        induction q using Nat.strong_induction_on with
        | ind q ih =>
          intro hq
          match q with
          | 0 => omega
          | 1 => simp [hf_pos]
          | 2 => simp [Fin.sum_univ_two]; linarith [hf_inc 0]
          | q' + 2 =>
            match q' with
            | 0 => simp [Fin.sum_univ_two]; linarith [hf_inc 0]
            | q'' + 1 =>
              have hprev := ih (q'' + 1) (by omega) (by omega)
              rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
              simp only [Fin.val_castSucc, Fin.val_last]
              have hp1 : (-1 : ℤ) ^ (q'' + 1 + 2 - 1) = (-1 : ℤ) ^ (q'' + 1 - 1) := by
                have : q'' + 1 + 2 - 1 = (q'' + 1 - 1) + 2 := by omega
                rw [this, pow_add]; norm_num
              have hp2 : (-1 : ℤ) ^ (q'' + 1 - 1) * (-1 : ℤ) ^ (q'' + 1) = -1 := by
                rw [← pow_add]
                have : q'' + 1 - 1 + (q'' + 1) = 2 * q'' + 1 := by omega
                rw [this, pow_add, pow_mul]; norm_num
              have hp3 : (-1 : ℤ) ^ (q'' + 1 - 1) * (-1 : ℤ) ^ (q'' + 2) = 1 := by
                rw [← pow_add]
                have : q'' + 1 - 1 + (q'' + 2) = 2 * (q'' + 1) := by omega
                rw [this, pow_mul]; norm_num
              rw [hp1, mul_add, mul_add, ← mul_assoc, ← mul_assoc, hp2, hp3]
              linarith [hf_inc (q'' + 1)]
      have hneZ : (∑ i : Fin m, ((-1 : ℤ) ^ i.1) * f i.1) ≠ 0 := by
        intro hz
        have hp := halt m hm_pos
        rw [hz, mul_zero] at hp
        exact lt_irrefl 0 hp
      have hfact : (∑ i : Fin m, ((-1 : ℂ) ^ (n - (aOf i).1)) * ((((aOf i).1 * ((aOf i).1 + 1) + 1 : ℕ) : ℂ))) =
          ((-1 : ℂ) ^ (n - a_lo)) * (((∑ i : Fin m, ((-1 : ℤ) ^ i.1) * f i.1 : ℤ) : ℂ)) := by
        push_cast; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        have hle : a_lo + i.1 ≤ n := by have := (haOf_valid i).1; dsimp [aOf] at this; exact this
        have hpow : (-1 : ℂ) ^ (n - (a_lo + i.1)) = (-1 : ℂ) ^ (n - a_lo) * (-1 : ℂ) ^ i.1 := by
          have : n - a_lo = (n - (a_lo + i.1)) + i.1 := by omega
          rw [this, pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num
        dsimp only [aOf, f]; push_cast; rw [hpow]; ring
      rw [hfact]
      exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (Int.cast_ne_zero.mpr hneZ)
  intro a b ha hb
  obtain ⟨i, rfl⟩ := haOf_bij a ha
  obtain ⟨j, rfl⟩ := haOf_bij b hb
  have h := congrFun (congrFun hRt_eq i) j
  simpa [R_m, R_true_m, R_orth_m] using h

/-! ### Part 3: Direct PSD Trace Inequality (`Tr(Q * Z_M) ≥ 0`) Without Spectral Theorem -/

lemma trace_psd_mul_moment_nonneg {n : ℕ} (J2 : Fin (3 * n + 1)) (hpar : J2.1 % 2 = n % 2)
    (d : Fin (n + 1) → ℝ) (hd_pos : ∀ a, IsValidPair3 n J2.1 a.1 → 0 < d a)
    (A : Matrix (Idx3 n) (Idx3 n) ℂ)
    (Q : Fin (n + 1) → Fin (n + 1) → ℝ)
    (hQ_psd : ∀ x : Fin (n + 1) → ℝ, 0 ≤ ∑ a : Fin (n + 1), ∑ b : Fin (n + 1), x a * Q a b * x b) :
    0 ≤ ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
      Q a b *
        if IsValidPair3 n J2.1 a.1 ∧ IsValidPair3 n J2.1 b.1 then
          ((Aᴴ * A * E3 n J2.1 b.1 a.1).trace /
            (((J2.1 + 1 : ℕ) : ℂ) * ((Real.sqrt (d a * d b) : ℝ) : ℂ))).re
        else 0 := by
  have hJ_lt : J2.1 < 3 * n + 1 := J2.2
  let a0_nat : ℕ := if J2.1 ≤ n then (n - J2.1) / 2 else (J2.1 - n) / 2
  have ha0_valid : IsValidPair3 n J2.1 a0_nat := by
    dsimp only [a0_nat]; unfold IsValidPair3; split_ifs <;> omega
  let X (p q : Idx3 n) : Fin (n + 1) → ℝ := fun a =>
    if IsValidPair3 n J2.1 a.1 then ((A * E3 n J2.1 a.1 a0_nat) p q).re / Real.sqrt (d a) else 0
  let Y (p q : Idx3 n) : Fin (n + 1) → ℝ := fun a =>
    if IsValidPair3 n J2.1 a.1 then ((A * E3 n J2.1 a.1 a0_nat) p q).im / Real.sqrt (d a) else 0
  have hpoint : ∀ a b : Fin (n + 1),
      (if IsValidPair3 n J2.1 a.1 ∧ IsValidPair3 n J2.1 b.1 then
        ((Aᴴ * A * E3 n J2.1 b.1 a.1).trace /
          (((J2.1 + 1 : ℕ) : ℂ) * ((Real.sqrt (d a * d b) : ℝ) : ℂ))).re
      else 0) =
      (((J2.1 + 1 : ℕ) : ℝ)⁻¹) *
        ∑ p : Idx3 n, ∑ q : Idx3 n, (X p q a * X p q b + Y p q a * Y p q b) := by
    intro a b
    by_cases hv : IsValidPair3 n J2.1 a.1 ∧ IsValidPair3 n J2.1 b.1
    · rw [if_pos hv]
      have hE : E3 n J2.1 b.1 a.1 = E3 n J2.1 b.1 a0_nat * (E3 n J2.1 a.1 a0_nat)ᴴ := by
        rw [E3_conjTranspose, E3_mul_E3 hv.2 ha0_valid ha0_valid hv.1, if_pos rfl]
      have htr : (Aᴴ * A * E3 n J2.1 b.1 a.1).trace =
          ∑ p : Idx3 n, ∑ q : Idx3 n,
            star ((A * E3 n J2.1 a.1 a0_nat) p q) * (A * E3 n J2.1 b.1 a0_nat) p q := by
        rw [hE]
        have h1 : (Aᴴ * A * (E3 n J2.1 b.1 a0_nat * (E3 n J2.1 a.1 a0_nat)ᴴ)).trace =
            ((A * E3 n J2.1 a.1 a0_nat)ᴴ * (A * E3 n J2.1 b.1 a0_nat)).trace := by
          rw [Matrix.conjTranspose_mul]
          calc (Aᴴ * A * (E3 n J2.1 b.1 a0_nat * (E3 n J2.1 a.1 a0_nat)ᴴ)).trace
              = ((Aᴴ * A * E3 n J2.1 b.1 a0_nat) * (E3 n J2.1 a.1 a0_nat)ᴴ).trace := by
                  simp only [Matrix.mul_assoc]
            _ = ((E3 n J2.1 a.1 a0_nat)ᴴ * (Aᴴ * A * E3 n J2.1 b.1 a0_nat)).trace :=
                  Matrix.trace_mul_comm _ _
            _ = _ := by simp only [Matrix.mul_assoc]
        rw [h1]
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
        rw [Finset.sum_comm]
      have hden : ((((J2.1 + 1 : ℕ) : ℂ) * ((Real.sqrt (d a * d b) : ℝ) : ℂ))) =
          ((((J2.1 + 1 : ℕ) : ℝ) * (Real.sqrt (d a) * Real.sqrt (d b)) : ℝ) : ℂ) := by
        rw [Real.sqrt_mul (hd_pos a hv.1).le]; push_cast; rfl
      rw [htr, hden, Complex.div_ofReal_re, Complex.re_sum, div_eq_inv_mul, mul_inv]
      rw [mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun q _ => ?_)
      dsimp only [X, Y]
      simp only [hv.1, hv.2, ↓reduceIte, mul_inv, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    · rw [if_neg hv]
      have : ∀ p q, X p q a * X p q b + Y p q a * Y p q b = 0 := by
        intro p q; dsimp only [X, Y]
        by_cases ha : IsValidPair3 n J2.1 a.1
        · have hb : ¬ IsValidPair3 n J2.1 b.1 := fun hb => hv ⟨ha, hb⟩
          simp [ha, hb]
        · simp [ha]
      simp [this]
  simp_rw [hpoint]
  have hre : (∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
      Q a b * ((((J2.1 + 1 : ℕ) : ℝ)⁻¹) * ∑ p : Idx3 n, ∑ q : Idx3 n, (X p q a * X p q b + Y p q a * Y p q b))) =
      (((J2.1 + 1 : ℕ) : ℝ)⁻¹) * ∑ p : Idx3 n, ∑ q : Idx3 n,
        ((∑ a : Fin (n + 1), ∑ b : Fin (n + 1), X p q a * Q a b * X p q b) +
         (∑ a : Fin (n + 1), ∑ b : Fin (n + 1), Y p q a * Q a b * Y p q b)) := by
    have h1 : ∀ a b, Q a b * ((((J2.1 + 1 : ℕ) : ℝ)⁻¹) *
        ∑ p : Idx3 n, ∑ q : Idx3 n, (X p q a * X p q b + Y p q a * Y p q b)) =
        (((J2.1 + 1 : ℕ) : ℝ)⁻¹) * ∑ p : Idx3 n, ∑ q : Idx3 n,
          (X p q a * Q a b * X p q b + Y p q a * Q a b * Y p q b) := by
      intro a b
      rw [← mul_assoc, mul_comm (Q a b), mul_assoc, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl (fun p _ => ?_)
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun q _ => by ring)
    simp_rw [h1, ← Finset.mul_sum]
    congr 1
    calc ∑ a : Fin (n + 1), ∑ b : Fin (n + 1), ∑ p : Idx3 n, ∑ q : Idx3 n,
            (X p q a * Q a b * X p q b + Y p q a * Q a b * Y p q b)
        = ∑ p : Idx3 n, ∑ q : Idx3 n, ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
            (X p q a * Q a b * X p q b + Y p q a * Q a b * Y p q b) := by
            have hswap : ∀ f : Fin (n + 1) → Fin (n + 1) → Idx3 n → Idx3 n → ℝ,
                (∑ a, ∑ b, ∑ p, ∑ q, f a b p q) = ∑ p, ∑ q, ∑ a, ∑ b, f a b p q := by
              intro f
              conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl (fun p _ => ?_)
              conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
            exact hswap _
      _ = _ := by
            refine Finset.sum_congr rfl (fun p _ => Finset.sum_congr rfl (fun q _ => ?_))
            simp_rw [Finset.sum_add_distrib]
  rw [hre]
  exact mul_nonneg (inv_nonneg.mpr (by positivity))
    (Finset.sum_nonneg (fun p _ => Finset.sum_nonneg (fun q _ => add_nonneg (hQ_psd _) (hQ_psd _))))

end PIQEC.Lower.ThreeCopy
