import PIQEC.Lower.ThreeCopy.CoupledBasis

/-!
# `S₂₃²`-Aligned Matrix Units `E3 n J2 a b` and `SWAP₂₃` Uniqueness

Uses `racah_double_comm` and `racah_double_comm_symm` from `RacahAlgebra.lean` together with
the spectral projectors `proj3` from `CoupledBasis.lean` to prove:
1. `S₂₃²` selection rule (`|a - b| ≥ 2 ⇒ Π_{J,a} S₂₃² Π_{J,b} = 0`),
   exact diagonal `Π_{J,a} S₂₃² Π_{J,a} = d_{J,a} Π_{J,a}`, and exact off-diagonal square
   `Π_{J,a} S₂₃² Π_{J,a+1} S₂₃² Π_{J,a} = β_{J,a}² Π_{J,a}`.
2. Explicit `S₂₃²`-aligned orthonormal matrix units `E3 n J2 a b` with
   `E3 a b * E3 c d = δ_{bc} E3 a d`, `(E3 a b)ᴴ = E3 b a`, `Tr(E3 a b) = δ_{ab} (J₂ + 1)`,
   and full Schur expansion `Π_{J,a} M Π_{J,b} = (Tr(E3 b a * M) / (J₂ + 1)) • E3 a b`.
3. Elementary uniqueness of the rescaled `SWAP₂₃` matrix `R'_J` from three finite rational checks:
   `R' S'₂₃ = S'₂₃ R'`, `R' D₁₂ = S'₁₃ R'`, and `Tr((S'₂₃ + I) R') = ∑_{a ∈ I_J} (-1)^{n-a} (a(a+1) + 1)`.
-/

namespace PIQEC.Lower.ThreeCopy

open Matrix PIQEC.Lower

/-! ### Option-free Spectral Projectors `proj3Opt n J2 a` -/

lemma validPair3_bounds {n J2 a : ℕ} (h : IsValidPair3 n J2 a) :
    J2 < 3 * n + 1 ∧ a < n + 1 := by
  rcases h with ⟨ha, _, _, _, h3⟩
  omega

/-- Spectral projector onto sector `(J2, a)` when `IsValidPair3 n J2 a`, and `0` otherwise. -/
noncomputable def proj3Opt (n J2 a : ℕ) : Matrix (Idx3 n) (Idx3 n) ℂ :=
  if h : IsValidPair3 n J2 a then
    proj3 n ⟨(⟨J2, (validPair3_bounds h).1⟩, ⟨a, (validPair3_bounds h).2⟩), h⟩
  else 0

lemma proj3Opt_eq_zero_of_not_valid {n J2 a : ℕ} (h : ¬ IsValidPair3 n J2 a) :
    proj3Opt n J2 a = 0 := dif_neg h

lemma proj3Opt_conjTranspose (n J2 a : ℕ) : (proj3Opt n J2 a)ᴴ = proj3Opt n J2 a := by
  unfold proj3Opt
  split_ifs with h
  · exact proj3_conjTranspose n _
  · simp

lemma proj3Opt_mul_proj3Opt (n J2 a J2' b : ℕ) :
    proj3Opt n J2 a * proj3Opt n J2' b = if J2 = J2' ∧ a = b then proj3Opt n J2 a else 0 := by
  unfold proj3Opt
  by_cases h1 : IsValidPair3 n J2 a <;> by_cases h2 : IsValidPair3 n J2' b <;>
    by_cases h3 : J2 = J2' ∧ a = b
  · rw [dif_pos h1, dif_pos h2, if_pos h3, proj3_mul_proj3]
    have heq : (⟨(⟨J2, (validPair3_bounds h1).1⟩, ⟨a, (validPair3_bounds h1).2⟩), h1⟩ : Sector3 n) =
        ⟨(⟨J2', (validPair3_bounds h2).1⟩, ⟨b, (validPair3_bounds h2).2⟩), h2⟩ := by
      apply Subtype.ext; apply Prod.ext
      · exact Fin.ext h3.1
      · exact Fin.ext h3.2
    rw [if_pos heq]
  · rw [dif_pos h1, dif_pos h2, if_neg h3, proj3_mul_proj3]
    have hne : (⟨(⟨J2, (validPair3_bounds h1).1⟩, ⟨a, (validPair3_bounds h1).2⟩), h1⟩ : Sector3 n) ≠
        ⟨(⟨J2', (validPair3_bounds h2).1⟩, ⟨b, (validPair3_bounds h2).2⟩), h2⟩ := by
      intro hc
      exact h3 ⟨congrArg (fun x : Sector3 n => x.1.1.1) hc, congrArg (fun x : Sector3 n => x.1.2.1) hc⟩
    rw [if_neg hne]
  · rcases h3 with ⟨rfl, rfl⟩; exact (h2 h1).elim
  · rw [dif_pos h1, dif_neg h2, if_neg h3, Matrix.mul_zero]
  · rcases h3 with ⟨rfl, rfl⟩; exact (h1 h2).elim
  · rw [dif_neg h1, dif_pos h2, if_neg h3, Matrix.zero_mul]
  · rw [dif_neg h1, dif_neg h2, if_pos h3, Matrix.zero_mul]
  · rw [dif_neg h1, dif_neg h2, if_neg h3, Matrix.zero_mul]

lemma proj3Opt_mul_self (n J2 a : ℕ) : proj3Opt n J2 a * proj3Opt n J2 a = proj3Opt n J2 a := by
  rw [proj3Opt_mul_proj3Opt]; simp

lemma proj3Opt_trace {n J2 a : ℕ} (h : IsValidPair3 n J2 a) :
    (proj3Opt n J2 a).trace = ((J2 + 1 : ℕ) : ℂ) := by
  unfold proj3Opt; rw [dif_pos h]; exact proj3_trace n _

lemma sum_proj3Opt (n : ℕ) :
    (∑ J2 : Fin (3 * n + 1), ∑ a : Fin (n + 1), proj3Opt n J2.1 a.1) = 1 := by
  rw [← Fintype.sum_prod_type', ← sum_proj3 n]
  have h1 : (∑ p : Fin (3 * n + 1) × Fin (n + 1), proj3Opt n p.1.1 p.2.1) =
      ∑ p ∈ (Finset.univ : Finset (Fin (3 * n + 1) × Fin (n + 1))).filter
        (fun p => IsValidPair3 n p.1.1 p.2.1), proj3Opt n p.1.1 p.2.1 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    by_cases hp : IsValidPair3 n p.1.1 p.2.1
    · simp [hp]
    · simp [hp, proj3Opt_eq_zero_of_not_valid hp]
  rw [h1]
  have hsub : (∑ p ∈ (Finset.univ : Finset (Fin (3 * n + 1) × Fin (n + 1))).filter
        (fun p => IsValidPair3 n p.1.1 p.2.1), proj3Opt n p.1.1 p.2.1) =
      ∑ s : Sector3 n, proj3Opt n s.1.1.1 s.1.2.1 :=
    Finset.sum_subtype (p := fun p : Fin (3 * n + 1) × Fin (n + 1) =>
      IsValidPair3 n p.1.1 p.2.1)
      ((Finset.univ : Finset (Fin (3 * n + 1) × Fin (n + 1))).filter
        (fun p => IsValidPair3 n p.1.1 p.2.1))
      (by intro x; simp) (fun p => proj3Opt n p.1.1 p.2.1)
  rw [hsub]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  unfold proj3Opt; rw [dif_pos s.2]

lemma S12_casimir_mul_proj3Opt (n J2 a : ℕ) :
    (S12 n).casimir * proj3Opt n J2 a = ((a * (a + 1) : ℕ) : ℂ) • proj3Opt n J2 a := by
  unfold proj3Opt; split_ifs with h
  · exact S12_casimir_mul_proj3 n _
  · simp

lemma proj3Opt_mul_S12_casimir (n J2 a : ℕ) :
    proj3Opt n J2 a * (S12 n).casimir = ((a * (a + 1) : ℕ) : ℂ) • proj3Opt n J2 a := by
  unfold proj3Opt; split_ifs with h
  · exact proj3_mul_S12_casimir n _
  · simp

lemma S123_casimir_mul_proj3Opt (n J2 a : ℕ) :
    (S123 n).casimir * proj3Opt n J2 a = (((J2 * (J2 + 2) : ℕ) : ℂ) / 4) • proj3Opt n J2 a := by
  unfold proj3Opt; split_ifs with h
  · exact S123_casimir_mul_proj3 n _
  · simp

lemma proj3Opt_mul_S123_casimir (n J2 a : ℕ) :
    proj3Opt n J2 a * (S123 n).casimir = (((J2 * (J2 + 2) : ℕ) : ℂ) / 4) • proj3Opt n J2 a := by
  unfold proj3Opt; split_ifs with h
  · exact proj3_mul_S123_casimir n _
  · simp

lemma swap12_mul_proj3Opt (n J2 a : ℕ) :
    swap12 n * proj3Opt n J2 a = ((-1 : ℂ) ^ (n - a)) • proj3Opt n J2 a := by
  unfold proj3Opt; split_ifs with h
  · exact swap12_mul_proj3 n _
  · simp

lemma proj3Opt_mul_swap12 (n J2 a : ℕ) :
    proj3Opt n J2 a * swap12 n = ((-1 : ℂ) ^ (n - a)) • proj3Opt n J2 a := by
  have h := congrArg Matrix.conjTranspose (swap12_mul_proj3Opt n J2 a)
  have hstar : star ((-1 : ℂ) ^ (n - a)) = (-1 : ℂ) ^ (n - a) := by simp
  simpa [Matrix.conjTranspose_mul, proj3Opt_conjTranspose, swap12_conjTranspose, hstar] using h

lemma comm_S123_xyz_proj3Opt (n J2 a : ℕ) :
    (S123 n).x * proj3Opt n J2 a = proj3Opt n J2 a * (S123 n).x ∧
    (S123 n).y * proj3Opt n J2 a = proj3Opt n J2 a * (S123 n).y ∧
    (S123 n).z * proj3Opt n J2 a = proj3Opt n J2 a * (S123 n).z := by
  unfold proj3Opt; split_ifs with h
  · exact comm_S123_xyz_proj3 n _
  · simp

lemma schur_proj3Opt {n J2 a : ℕ} {M : Matrix (Idx3 n) (Idx3 n) ℂ}
    (hMx : M * (S123 n).x = (S123 n).x * M)
    (hMy : M * (S123 n).y = (S123 n).y * M)
    (hMz : M * (S123 n).z = (S123 n).z * M) :
    proj3Opt n J2 a * M * proj3Opt n J2 a =
    ((proj3Opt n J2 a * M).trace / ((J2 + 1 : ℕ) : ℂ)) • proj3Opt n J2 a := by
  unfold proj3Opt; split_ifs with h
  · exact schur_proj3 hMx hMy hMz _
  · simp

lemma proj3Opt_mul_comm_S123_mul_proj3Opt_eq_zero {n J2 a J2' b : ℕ}
    {M : Matrix (Idx3 n) (Idx3 n) ℂ}
    (hMx : M * (S123 n).x = (S123 n).x * M)
    (hMy : M * (S123 n).y = (S123 n).y * M)
    (hMz : M * (S123 n).z = (S123 n).z * M)
    (hJ : J2 ≠ J2') :
    proj3Opt n J2 a * M * proj3Opt n J2' b = 0 := by
  unfold proj3Opt; split_ifs with h1 h2
  · exact proj3_mul_comm_S123_mul_proj3_eq_zero hMx hMy hMz _ _ (fun hc => hJ (congrArg Fin.val hc))
  · simp
  · simp
  · simp

/-- `(S23 n).casimir` commutes with `(S123 n).{x, y, z}`. -/
lemma comm_S23_casimir_S123_xyz (n : ℕ) :
    (S23 n).casimir * (S123 n).x = (S123 n).x * (S23 n).casimir ∧
    (S23 n).casimir * (S123 n).y = (S123 n).y * (S23 n).casimir ∧
    (S23 n).casimir * (S123 n).z = (S123 n).z * (S23 n).casimir := by
  have hT1_S23 : (T1 n).Commutes (S23 n) := by
    have h12 := comm_T1_T2 n
    have h13 := comm_T1_T3 n
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (dsimp [S23, Su2Triple.add]; simp only [Matrix.mul_add, Matrix.add_mul])
    · rw [h12.xx, h13.xx]
    · rw [h12.xy, h13.xy]
    · rw [h12.xz, h13.xz]
    · rw [h12.yx, h13.yx]
    · rw [h12.yy, h13.yy]
    · rw [h12.yz, h13.yz]
    · rw [h12.zx, h13.zx]
    · rw [h12.zy, h13.zy]
    · rw [h12.zz, h13.zz]
  have hT1c : ∀ (M : Matrix (Idx3 n) (Idx3 n) ℂ),
      (M * (S23 n).x = (S23 n).x * M ∧ M * (S23 n).y = (S23 n).y * M ∧ M * (S23 n).z = (S23 n).z * M) →
      (S23 n).casimir * M = M * (S23 n).casimir := by
    rintro M ⟨hx, hy, hz⟩
    unfold Su2Triple.casimir
    simp only [Matrix.add_mul, Matrix.mul_add]
    rw [Matrix.mul_assoc, hx.symm, ← Matrix.mul_assoc, hx.symm, Matrix.mul_assoc,
        Matrix.mul_assoc (S23 n).y, hy.symm, ← Matrix.mul_assoc (S23 n).y, hy.symm, Matrix.mul_assoc,
        Matrix.mul_assoc (S23 n).z, hz.symm, ← Matrix.mul_assoc (S23 n).z, hz.symm, Matrix.mul_assoc]
  have hx1 : (S23 n).casimir * (T1 n).x = (T1 n).x * (S23 n).casimir :=
    hT1c _ ⟨hT1_S23.xx, hT1_S23.xy, hT1_S23.xz⟩
  have hy1 : (S23 n).casimir * (T1 n).y = (T1 n).y * (S23 n).casimir :=
    hT1c _ ⟨hT1_S23.yx, hT1_S23.yy, hT1_S23.yz⟩
  have hz1 : (S23 n).casimir * (T1 n).z = (T1 n).z * (S23 n).casimir :=
    hT1c _ ⟨hT1_S23.zx, hT1_S23.zy, hT1_S23.zz⟩
  have hSx : (S123 n).x = (T1 n).x + (S23 n).x := by dsimp [S123, S12, S23, Su2Triple.add]; abel
  have hSy : (S123 n).y = (T1 n).y + (S23 n).y := by dsimp [S123, S12, S23, Su2Triple.add]; abel
  have hSz : (S123 n).z = (T1 n).z + (S23 n).z := by dsimp [S123, S12, S23, Su2Triple.add]; abel
  refine ⟨?_, ?_, ?_⟩
  · rw [hSx, Matrix.mul_add, Matrix.add_mul, hx1, (S23 n).comm_casimir_x]
  · rw [hSy, Matrix.mul_add, Matrix.add_mul, hy1, (S23 n).comm_casimir_y]
  · rw [hSz, Matrix.mul_add, Matrix.add_mul, hz1, (S23 n).comm_casimir_z]

/-! ### Racah Consequences on `S₂₃²`: Selection Rule, Exact Diagonal, Exact `β_{J,a}²` -/

/-- Exact diagonal entry of `S₂₃²` on `proj3Opt n J2 a`:
`(J₂(J₂+2)/4 + 3 n(n+2)/4 - a(a+1)) / 2`. -/
noncomputable def diagS23 (n J2 a : ℕ) : ℂ :=
  ((((J2 * (J2 + 2) : ℕ) : ℂ) / 4) + 3 * (((n * (n + 2) : ℕ) : ℂ) / 4) -
    ((a * (a + 1) : ℕ) : ℂ)) / 2

/-- Selection rule: `|a - b| ≥ 2 ⇒ Π_{J,a} S₂₃² Π_{J,b} = 0`. -/
lemma proj3Opt_S23_proj3Opt_eq_zero_of_abs_ge_two (n J2 a b : ℕ) (h : a + 2 ≤ b ∨ b + 2 ≤ a) :
    proj3Opt n J2 a * (S23 n).casimir * proj3Opt n J2 b = 0 := by
  have hrac := Su2Triple.racah_double_comm_symm (comm_T1_T2 n) (comm_T1_T3 n) (comm_T2_T3 n)
    (T1_casimir n) (T2_casimir n) (T3_casimir n)
  dsimp only at hrac
  change (S12 n).casimir * ((S23 n).casimir * (S12 n).casimir - (S12 n).casimir * (S23 n).casimir) -
      ((S23 n).casimir * (S12 n).casimir - (S12 n).casimir * (S23 n).casimir) * (S12 n).casimir =
      (6 * (((n * (n + 2) : ℕ) : ℂ) / 4)) • (S12 n).casimir -
      (2 : ℂ) • ((S12 n).casimir * (S12 n).casimir) -
      (2 : ℂ) • ((S23 n).casimir * (S12 n).casimir + (S12 n).casimir * (S23 n).casimir) +
      (2 : ℂ) • ((S123 n).casimir * (S12 n).casimir) at hrac
  have hs := congrArg (fun M => proj3Opt n J2 a * M * proj3Opt n J2 b) hrac
  have hab : a ≠ b := by omega
  have hPab : proj3Opt n J2 a * proj3Opt n J2 b = 0 := by rw [proj3Opt_mul_proj3Opt]; simp [hab]
  set la : ℂ := ((a * (a + 1) : ℕ) : ℂ)
  set lb : ℂ := ((b * (b + 1) : ℕ) : ℂ)
  set X : Matrix (Idx3 n) (Idx3 n) ℂ := proj3Opt n J2 a * (S23 n).casimir * proj3Opt n J2 b
  have hLHS : proj3Opt n J2 a *
      ((S12 n).casimir * ((S23 n).casimir * (S12 n).casimir - (S12 n).casimir * (S23 n).casimir) -
       ((S23 n).casimir * (S12 n).casimir - (S12 n).casimir * (S23 n).casimir) * (S12 n).casimir) *
      proj3Opt n J2 b = (-(la - lb) ^ 2) • X := by
    have h1 : proj3Opt n J2 a * ((S12 n).casimir * (S23 n).casimir * (S12 n).casimir) * proj3Opt n J2 b =
        (la * lb) • X := by
      calc proj3Opt n J2 a * ((S12 n).casimir * (S23 n).casimir * (S12 n).casimir) * proj3Opt n J2 b
          = (proj3Opt n J2 a * (S12 n).casimir) * (S23 n).casimir * ((S12 n).casimir * proj3Opt n J2 b) := by
              simp only [Matrix.mul_assoc]
        _ = (la * lb) • X := by
              rw [proj3Opt_mul_S12_casimir, S12_casimir_mul_proj3Opt]
              simp only [smul_mul_assoc, mul_smul_comm, smul_smul]; rw [mul_comm]
    have h2 : proj3Opt n J2 a * ((S12 n).casimir * (S12 n).casimir * (S23 n).casimir) * proj3Opt n J2 b =
        (la * la) • X := by
      calc proj3Opt n J2 a * ((S12 n).casimir * (S12 n).casimir * (S23 n).casimir) * proj3Opt n J2 b
          = ((proj3Opt n J2 a * (S12 n).casimir) * (S12 n).casimir) * (S23 n).casimir * proj3Opt n J2 b := by
              simp only [Matrix.mul_assoc]
        _ = (la * la) • X := by
              rw [proj3Opt_mul_S12_casimir, smul_mul_assoc, proj3Opt_mul_S12_casimir]
              simp only [smul_mul_assoc, smul_smul]; rfl
    have h3 : proj3Opt n J2 a * ((S23 n).casimir * (S12 n).casimir * (S12 n).casimir) * proj3Opt n J2 b =
        (lb * lb) • X := by
      calc proj3Opt n J2 a * ((S23 n).casimir * (S12 n).casimir * (S12 n).casimir) * proj3Opt n J2 b
          = proj3Opt n J2 a * (S23 n).casimir * ((S12 n).casimir * ((S12 n).casimir * proj3Opt n J2 b)) := by
              simp only [Matrix.mul_assoc]
        _ = (lb * lb) • X := by
              rw [S12_casimir_mul_proj3Opt, mul_smul_comm, S12_casimir_mul_proj3Opt]
              simp only [mul_smul_comm, smul_smul]; rfl
    have hexp : (S12 n).casimir * ((S23 n).casimir * (S12 n).casimir - (S12 n).casimir * (S23 n).casimir) -
        ((S23 n).casimir * (S12 n).casimir - (S12 n).casimir * (S23 n).casimir) * (S12 n).casimir =
        (2 : ℂ) • ((S12 n).casimir * (S23 n).casimir * (S12 n).casimir) -
        (S12 n).casimir * (S12 n).casimir * (S23 n).casimir -
        (S23 n).casimir * (S12 n).casimir * (S12 n).casimir := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, two_smul]; abel
    rw [hexp]
    simp only [Matrix.mul_sub, Matrix.sub_mul, mul_smul_comm, smul_mul_assoc, h1, h2, h3]
    module
  have hRHS : proj3Opt n J2 a *
      ((6 * (((n * (n + 2) : ℕ) : ℂ) / 4)) • (S12 n).casimir -
       (2 : ℂ) • ((S12 n).casimir * (S12 n).casimir) -
       (2 : ℂ) • ((S23 n).casimir * (S12 n).casimir + (S12 n).casimir * (S23 n).casimir) +
       (2 : ℂ) • ((S123 n).casimir * (S12 n).casimir)) * proj3Opt n J2 b =
      (-2 * (la + lb)) • X := by
    have hz1 : proj3Opt n J2 a * (S12 n).casimir * proj3Opt n J2 b = 0 := by
      rw [proj3Opt_mul_S12_casimir, smul_mul_assoc, hPab, smul_zero]
    have hz2 : proj3Opt n J2 a * ((S12 n).casimir * (S12 n).casimir) * proj3Opt n J2 b = 0 := by
      rw [← Matrix.mul_assoc, proj3Opt_mul_S12_casimir, smul_mul_assoc, proj3Opt_mul_S12_casimir,
        smul_mul_assoc, smul_mul_assoc, hPab, smul_zero, smul_zero]
    have hz3 : proj3Opt n J2 a * ((S123 n).casimir * (S12 n).casimir) * proj3Opt n J2 b = 0 := by
      rw [← Matrix.mul_assoc, proj3Opt_mul_S123_casimir, smul_mul_assoc, proj3Opt_mul_S12_casimir,
        smul_mul_assoc, smul_mul_assoc, hPab, smul_zero, smul_zero]
    have hm1 : proj3Opt n J2 a * ((S23 n).casimir * (S12 n).casimir) * proj3Opt n J2 b = lb • X := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, S12_casimir_mul_proj3Opt, mul_smul_comm, mul_smul_comm,
        ← Matrix.mul_assoc]
    have hm2 : proj3Opt n J2 a * ((S12 n).casimir * (S23 n).casimir) * proj3Opt n J2 b = la • X := by
      rw [← Matrix.mul_assoc, proj3Opt_mul_S12_casimir, smul_mul_assoc, smul_mul_assoc]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, mul_smul_comm,
      smul_mul_assoc, hz1, hz2, hz3, hm1, hm2, smul_zero, sub_zero, zero_sub, add_zero]
    module
  rw [hLHS, hRHS] at hs
  have hfac : ((la - lb) ^ 2 - 2 * (la + lb)) • X = 0 := by
    calc ((la - lb) ^ 2 - 2 * (la + lb)) • X
        = -((-(la - lb) ^ 2) • X - (-2 * (la + lb)) • X) := by module
      _ = 0 := by rw [hs, sub_self, neg_zero]
  have hne : (la - lb) ^ 2 - 2 * (la + lb) ≠ 0 := by
    have hident : (la - lb) ^ 2 - 2 * (la + lb) =
        ((a : ℂ) - (b : ℂ) - 1) * ((a : ℂ) - (b : ℂ) + 1) * ((a : ℂ) + (b : ℂ)) * ((a : ℂ) + (b : ℂ) + 2) := by
      dsimp only [la, lb]; push_cast; ring
    rw [hident]
    have h1 : (a : ℂ) - (b : ℂ) - 1 ≠ 0 := by
      intro hc; have : ((a : ℤ) : ℂ) - ((b : ℤ) : ℂ) = 1 := by exact_mod_cast sub_eq_zero.mp hc
      have : (a : ℤ) - (b : ℤ) = 1 := by exact_mod_cast this
      omega
    have h2 : (a : ℂ) - (b : ℂ) + 1 ≠ 0 := by
      intro hc; have : ((a : ℤ) : ℂ) - ((b : ℤ) : ℂ) = -1 := by
        have : ((a : ℂ) - (b : ℂ)) = -1 := by linear_combination hc
        exact_mod_cast this
      have : (a : ℤ) - (b : ℤ) = -1 := by exact_mod_cast this
      omega
    have h3 : (a : ℂ) + (b : ℂ) ≠ 0 := by
      have hpos : 0 < a + b := by omega
      exact_mod_cast hpos.ne'
    have h4 : (a : ℂ) + (b : ℂ) + 2 ≠ 0 := by
      have hpos : 0 < a + b + 2 := by omega
      exact_mod_cast hpos.ne'
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4
  exact (smul_eq_zero.mp hfac).resolve_left hne

/-- Exact diagonal of `S₂₃²` on `proj3Opt n J2 a`. -/
lemma proj3Opt_S23_proj3Opt_diag (n J2 a : ℕ) :
    proj3Opt n J2 a * (S23 n).casimir * proj3Opt n J2 a = diagS23 n J2 a • proj3Opt n J2 a := by
  by_cases ha : a = 0
  · subst ha
    -- When `a = 0`: `S12² + S23² + S13² = S123² + 3 c₀`, `S13² = swap12 S23² swap12`,
    -- and `swap12` acts as `(-1)^n` on `proj3Opt n J2 0`!
    have hsum3 : (S12 n).casimir + (S23 n).casimir + swap12 n * (S23 n).casimir * swap12 n =
        (S123 n).casimir + (3 * (((n * (n + 2) : ℕ) : ℂ) / 4)) • (1 : Matrix (Idx3 n) (Idx3 n) ℂ) := by
      have h13 : swap12 n * (S23 n).casimir * swap12 n =
          ((T1 n).add (T3 n) (comm_T1_T3 n)).casimir := by
        have hsw_kron : ∀ A B C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ,
            swap12 n * kron2 (kron A B) C * swap12 n = kron2 (kron B A) C := by
          intro A B C
          unfold swap12
          rw [kron2_mul, kron2_mul, swapMat_mul_kron]
          simp only [Matrix.mul_assoc, swapMat_mul_self, Matrix.mul_one, Matrix.one_mul]
        have hx : swap12 n * (S23 n).x * swap12 n = ((T1 n).add (T3 n) (comm_T1_T3 n)).x := by
          change swap12 n * (kron2 (kron 1 (dickeJx n)) 1 + kron2 1 (dickeJx n)) * swap12 n =
            kron2 (kron (dickeJx n) 1) 1 + kron2 1 (dickeJx n)
          rw [← kron_one (ι := Fin (n + 1))]
          simp only [Matrix.mul_add, Matrix.add_mul, hsw_kron]
        have hy : swap12 n * (S23 n).y * swap12 n = ((T1 n).add (T3 n) (comm_T1_T3 n)).y := by
          change swap12 n * (kron2 (kron 1 (dickeJy n)) 1 + kron2 1 (dickeJy n)) * swap12 n =
            kron2 (kron (dickeJy n) 1) 1 + kron2 1 (dickeJy n)
          rw [← kron_one (ι := Fin (n + 1))]
          simp only [Matrix.mul_add, Matrix.add_mul, hsw_kron]
        have hz : swap12 n * (S23 n).z * swap12 n = ((T1 n).add (T3 n) (comm_T1_T3 n)).z := by
          change swap12 n * (kron2 (kron 1 (dickeJz n)) 1 + kron2 1 (dickeJz n)) * swap12 n =
            kron2 (kron (dickeJz n) 1) 1 + kron2 1 (dickeJz n)
          rw [← kron_one (ι := Fin (n + 1))]
          simp only [Matrix.mul_add, Matrix.add_mul, hsw_kron]
        have hsq : ∀ A : Matrix (Idx3 n) (Idx3 n) ℂ,
            swap12 n * (A * A) * swap12 n = (swap12 n * A * swap12 n) * (swap12 n * A * swap12 n) := by
          intro A
          calc swap12 n * (A * A) * swap12 n
              = swap12 n * A * (1 * A) * swap12 n := by rw [Matrix.one_mul]; simp only [Matrix.mul_assoc]
            _ = swap12 n * A * ((swap12 n * swap12 n) * A) * swap12 n := by rw [swap12_mul_self]
            _ = _ := by simp only [Matrix.mul_assoc]
        unfold Su2Triple.casimir
        simp only [Matrix.mul_add, Matrix.add_mul, hsq, hx, hy, hz]
      rw [h13]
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
      rw [hc123, hc12, hc23, hc13, hdot, T1_casimir, T2_casimir, T3_casimir]
      module
    have hs := congrArg (fun M => proj3Opt n J2 0 * M * proj3Opt n J2 0) hsum3
    have hsw : proj3Opt n J2 0 * (swap12 n * (S23 n).casimir * swap12 n) * proj3Opt n J2 0 =
        proj3Opt n J2 0 * (S23 n).casimir * proj3Opt n J2 0 := by
      calc proj3Opt n J2 0 * (swap12 n * (S23 n).casimir * swap12 n) * proj3Opt n J2 0
          = (proj3Opt n J2 0 * swap12 n) * (S23 n).casimir * (swap12 n * proj3Opt n J2 0) := by
              simp only [Matrix.mul_assoc]
        _ = ((-1 : ℂ) ^ (n - 0) * (-1 : ℂ) ^ (n - 0)) •
              (proj3Opt n J2 0 * (S23 n).casimir * proj3Opt n J2 0) := by
              rw [proj3Opt_mul_swap12, swap12_mul_proj3Opt]
              simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
        _ = proj3Opt n J2 0 * (S23 n).casimir * proj3Opt n J2 0 := by
              rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have h0 : proj3Opt n J2 0 * (S12 n).casimir * proj3Opt n J2 0 = 0 := by
      rw [proj3Opt_mul_S12_casimir]; simp
    have hJ : proj3Opt n J2 0 * (S123 n).casimir * proj3Opt n J2 0 =
        (((J2 * (J2 + 2) : ℕ) : ℂ) / 4) • proj3Opt n J2 0 := by
      rw [proj3Opt_mul_S123_casimir, smul_mul_assoc, proj3Opt_mul_self]
    simp only [Matrix.mul_add, Matrix.add_mul, h0, zero_add, hsw, hJ, mul_smul_comm, smul_mul_assoc,
      Matrix.mul_one, proj3Opt_mul_self] at hs
    have h2 : (2 : ℂ) • (proj3Opt n J2 0 * (S23 n).casimir * proj3Opt n J2 0) =
        (2 * diagS23 n J2 0) • proj3Opt n J2 0 := by
      rw [two_smul, hs]
      unfold diagS23; simp only [zero_mul, Nat.cast_zero, sub_zero]
      rw [← add_smul]; congr 1; ring
    have h2ne : (2 : ℂ) ≠ 0 := by norm_num
    calc proj3Opt n J2 0 * (S23 n).casimir * proj3Opt n J2 0
        = ((2 : ℂ)⁻¹) • ((2 : ℂ) • (proj3Opt n J2 0 * (S23 n).casimir * proj3Opt n J2 0)) := by
            rw [smul_smul, inv_mul_cancel₀ h2ne, one_smul]
      _ = ((2 : ℂ)⁻¹) • ((2 * diagS23 n J2 0) • proj3Opt n J2 0) := by rw [h2]
      _ = diagS23 n J2 0 • proj3Opt n J2 0 := by rw [smul_smul]; congr 1; field_simp
  · -- When `a > 0`: directly from `racah_double_comm_symm` divided by `4 a(a+1) ≠ 0`!
    have hrac := Su2Triple.racah_double_comm_symm (comm_T1_T2 n) (comm_T1_T3 n) (comm_T2_T3 n)
      (T1_casimir n) (T2_casimir n) (T3_casimir n)
    dsimp only at hrac
    change (S12 n).casimir * ((S23 n).casimir * (S12 n).casimir - (S12 n).casimir * (S23 n).casimir) -
        ((S23 n).casimir * (S12 n).casimir - (S12 n).casimir * (S23 n).casimir) * (S12 n).casimir =
        (6 * (((n * (n + 2) : ℕ) : ℂ) / 4)) • (S12 n).casimir -
        (2 : ℂ) • ((S12 n).casimir * (S12 n).casimir) -
        (2 : ℂ) • ((S23 n).casimir * (S12 n).casimir + (S12 n).casimir * (S23 n).casimir) +
        (2 : ℂ) • ((S123 n).casimir * (S12 n).casimir) at hrac
    have hs := congrArg (fun M => proj3Opt n J2 a * M * proj3Opt n J2 a) hrac
    set la : ℂ := ((a * (a + 1) : ℕ) : ℂ)
    set X : Matrix (Idx3 n) (Idx3 n) ℂ := proj3Opt n J2 a * (S23 n).casimir * proj3Opt n J2 a
    have hLHS : proj3Opt n J2 a *
        ((S12 n).casimir * ((S23 n).casimir * (S12 n).casimir - (S12 n).casimir * (S23 n).casimir) -
         ((S23 n).casimir * (S12 n).casimir - (S12 n).casimir * (S23 n).casimir) * (S12 n).casimir) *
        proj3Opt n J2 a = 0 := by
      have h1 : proj3Opt n J2 a * ((S12 n).casimir * (S23 n).casimir * (S12 n).casimir) * proj3Opt n J2 a =
          (la * la) • X := by
        calc proj3Opt n J2 a * ((S12 n).casimir * (S23 n).casimir * (S12 n).casimir) * proj3Opt n J2 a
            = (proj3Opt n J2 a * (S12 n).casimir) * (S23 n).casimir * ((S12 n).casimir * proj3Opt n J2 a) := by
                simp only [Matrix.mul_assoc]
          _ = (la * la) • X := by
                rw [proj3Opt_mul_S12_casimir, S12_casimir_mul_proj3Opt]
                simp only [smul_mul_assoc, mul_smul_comm, smul_smul]; rfl
      have h2 : proj3Opt n J2 a * ((S12 n).casimir * (S12 n).casimir * (S23 n).casimir) * proj3Opt n J2 a =
          (la * la) • X := by
        calc proj3Opt n J2 a * ((S12 n).casimir * (S12 n).casimir * (S23 n).casimir) * proj3Opt n J2 a
            = ((proj3Opt n J2 a * (S12 n).casimir) * (S12 n).casimir) * (S23 n).casimir * proj3Opt n J2 a := by
                simp only [Matrix.mul_assoc]
          _ = (la * la) • X := by
                rw [proj3Opt_mul_S12_casimir, smul_mul_assoc, proj3Opt_mul_S12_casimir]
                simp only [smul_mul_assoc, smul_smul]; rfl
      have h3 : proj3Opt n J2 a * ((S23 n).casimir * (S12 n).casimir * (S12 n).casimir) * proj3Opt n J2 a =
          (la * la) • X := by
        calc proj3Opt n J2 a * ((S23 n).casimir * (S12 n).casimir * (S12 n).casimir) * proj3Opt n J2 a
            = proj3Opt n J2 a * (S23 n).casimir * ((S12 n).casimir * ((S12 n).casimir * proj3Opt n J2 a)) := by
                simp only [Matrix.mul_assoc]
          _ = (la * la) • X := by
                rw [S12_casimir_mul_proj3Opt, mul_smul_comm, S12_casimir_mul_proj3Opt]
                simp only [mul_smul_comm, smul_smul]; rfl
      have hexp : (S12 n).casimir * ((S23 n).casimir * (S12 n).casimir - (S12 n).casimir * (S23 n).casimir) -
          ((S23 n).casimir * (S12 n).casimir - (S12 n).casimir * (S23 n).casimir) * (S12 n).casimir =
          (2 : ℂ) • ((S12 n).casimir * (S23 n).casimir * (S12 n).casimir) -
          (S12 n).casimir * (S12 n).casimir * (S23 n).casimir -
          (S23 n).casimir * (S12 n).casimir * (S12 n).casimir := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, two_smul]; abel
      rw [hexp]; simp only [Matrix.mul_sub, Matrix.sub_mul, mul_smul_comm, smul_mul_assoc, h1, h2, h3]
      module
    have hz1 : proj3Opt n J2 a * (S12 n).casimir * proj3Opt n J2 a = la • proj3Opt n J2 a := by
      rw [proj3Opt_mul_S12_casimir, smul_mul_assoc, proj3Opt_mul_self]
    have hz2 : proj3Opt n J2 a * ((S12 n).casimir * (S12 n).casimir) * proj3Opt n J2 a =
        (la * la) • proj3Opt n J2 a := by
      rw [← Matrix.mul_assoc, proj3Opt_mul_S12_casimir, smul_mul_assoc, proj3Opt_mul_S12_casimir,
        smul_mul_assoc, smul_mul_assoc, proj3Opt_mul_self, smul_smul]
    have hz3 : proj3Opt n J2 a * ((S123 n).casimir * (S12 n).casimir) * proj3Opt n J2 a =
        ((((J2 * (J2 + 2) : ℕ) : ℂ) / 4) * la) • proj3Opt n J2 a := by
      rw [← Matrix.mul_assoc, proj3Opt_mul_S123_casimir, smul_mul_assoc, proj3Opt_mul_S12_casimir,
        smul_mul_assoc, smul_mul_assoc, proj3Opt_mul_self, smul_smul]
    have hm1 : proj3Opt n J2 a * ((S23 n).casimir * (S12 n).casimir) * proj3Opt n J2 a = la • X := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, S12_casimir_mul_proj3Opt, mul_smul_comm, mul_smul_comm,
        ← Matrix.mul_assoc]
    have hm2 : proj3Opt n J2 a * ((S12 n).casimir * (S23 n).casimir) * proj3Opt n J2 a = la • X := by
      rw [← Matrix.mul_assoc, proj3Opt_mul_S12_casimir, smul_mul_assoc, smul_mul_assoc]
    rw [hLHS] at hs
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, mul_smul_comm,
      smul_mul_assoc, hz1, hz2, hz3, hm1, hm2] at hs
    have h4 : (4 * la) • X = (4 * la * diagS23 n J2 a) • proj3Opt n J2 a := by
      unfold diagS23
      have hsub : (4 * la) • X - (4 * la * (((((J2 * (J2 + 2) : ℕ) : ℂ) / 4) +
          3 * (((n * (n + 2) : ℕ) : ℂ) / 4) - la) / 2)) • proj3Opt n J2 a = 0 := by
        calc _ = -( (6 * (((n * (n + 2) : ℕ) : ℂ) / 4)) • (la • proj3Opt n J2 a) -
              (2 : ℂ) • ((la * la) • proj3Opt n J2 a) -
              (2 : ℂ) • (la • X + la • X) +
              (2 : ℂ) • (((((J2 * (J2 + 2) : ℕ) : ℂ) / 4) * la) • proj3Opt n J2 a) ) := by module
          _ = 0 := by rw [← hs, neg_zero]
      exact sub_eq_zero.mp hsub
    have hla_ne : (4 * la) ≠ 0 := by
      have hpos : 0 < 4 * (a * (a + 1)) := Nat.mul_pos (by omega) (Nat.mul_pos (Nat.pos_of_ne_zero ha) (Nat.succ_pos a))
      have : (4 * la) = ((4 * (a * (a + 1)) : ℕ) : ℂ) := by dsimp only [la]; push_cast; ring
      rw [this]; exact_mod_cast hpos.ne'
    calc X = (4 * la)⁻¹ • ((4 * la) • X) := by rw [smul_smul, inv_mul_cancel₀ hla_ne, one_smul]
      _ = (4 * la)⁻¹ • ((4 * la * diagS23 n J2 a) • proj3Opt n J2 a) := by rw [h4]
      _ = diagS23 n J2 a • proj3Opt n J2 a := by rw [smul_smul, inv_mul_cancel_left₀ hla_ne]

/-- Closed-form real off-diagonal squared matrix element `β_{J,a}²` of `S₂₃²`. -/
noncomputable def betaSqR (n J2 a : ℕ) : ℝ :=
  (((n + 1 : ℝ) ^ 2 - (a + 1 : ℝ) ^ 2) *
   ((J2 + n + 2 : ℝ) ^ 2 - 4 * (a + 1 : ℝ) ^ 2) *
   (4 * (a + 1 : ℝ) ^ 2 - ((J2 : ℝ) - (n : ℝ)) ^ 2)) /
  (64 * (2 * (a : ℝ) + 1) * (2 * (a : ℝ) + 3))

lemma betaSqR_pos {n J2 a : ℕ} (h1 : IsValidPair3 n J2 a) (h2 : IsValidPair3 n J2 (a + 1)) :
    0 < betaSqR n J2 a := by
  rcases h1 with ⟨ha1, hpar1, h11, h12, h13⟩
  rcases h2 with ⟨ha2, _, h21, h22, h23⟩
  unfold betaSqR
  have hf1 : 0 < (n + 1 : ℝ) ^ 2 - (a + 1 : ℝ) ^ 2 := by
    have : (a + 1 : ℝ) < (n + 1 : ℝ) := by exact_mod_cast (show a + 1 < n + 1 by omega)
    nlinarith
  have hf2 : 0 < (J2 + n + 2 : ℝ) ^ 2 - 4 * (a + 1 : ℝ) ^ 2 := by
    have : 2 * (a + 1 : ℝ) < (J2 + n + 2 : ℝ) := by exact_mod_cast (show 2 * (a + 1) < J2 + n + 2 by omega)
    nlinarith
  have hf3 : 0 < 4 * (a + 1 : ℝ) ^ 2 - ((J2 : ℝ) - (n : ℝ)) ^ 2 := by
    have hlt1 : (J2 : ℝ) - (n : ℝ) < 2 * (a + 1 : ℝ) := by
      have : (J2 : ℤ) - (n : ℤ) < 2 * ((a : ℤ) + 1) := by omega
      exact_mod_cast this
    have hlt2 : -(2 * (a + 1 : ℝ)) < (J2 : ℝ) - (n : ℝ) := by
      have : -(2 * ((a : ℤ) + 1)) < (J2 : ℤ) - (n : ℤ) := by omega
      exact_mod_cast this
    nlinarith
  have hden : 0 < 64 * (2 * (a : ℝ) + 1) * (2 * (a : ℝ) + 3) := by positivity
  exact div_pos (mul_pos (mul_pos hf1 hf2) hf3) hden

lemma betaSqR_eq_zero_of_upper_boundary {n J2 a : ℕ}
    (h1 : IsValidPair3 n J2 a) (h2 : ¬ IsValidPair3 n J2 (a + 1)) :
    betaSqR n J2 a = 0 := by
  rcases h1 with ⟨ha1, hpar1, h11, h12, h13⟩
  unfold betaSqR
  have hcase : a = n ∨ 2 * (a + 1) = J2 + n + 2 := by
    by_contra hc; push Not at hc
    apply h2; unfold IsValidPair3; omega
  rcases hcase with h_an | h2eq
  · rw [h_an]; ring
  · have hcast : (J2 + n + 2 : ℝ) = 2 * (a + 1 : ℝ) := by exact_mod_cast h2eq.symm
    rw [hcast]; ring

lemma betaSqR_eq_zero_of_lower_boundary {n J2 a : ℕ}
    (h1 : ¬ IsValidPair3 n J2 a) (h2 : IsValidPair3 n J2 (a + 1)) :
    betaSqR n J2 a = 0 := by
  rcases h2 with ⟨ha2, hpar2, h21, h22, h23⟩
  unfold betaSqR
  have hcase : 2 * (a + 1) + J2 = n ∨ J2 = 2 * (a + 1) + n := by
    by_contra hc; push Not at hc
    apply h1; unfold IsValidPair3; omega
  rcases hcase with h1' | h2'
  · have : (J2 : ℝ) - (n : ℝ) = -(2 * (a + 1 : ℝ)) := by
      have : (J2 : ℤ) - (n : ℤ) = -(2 * ((a : ℤ) + 1)) := by omega
      exact_mod_cast this
    rw [this]; ring
  · have : (J2 : ℝ) - (n : ℝ) = 2 * (a + 1 : ℝ) := by
      have : (J2 : ℤ) - (n : ℤ) = 2 * ((a : ℤ) + 1) := by omega
      exact_mod_cast this
    rw [this]; ring

/-- Exact off-diagonal squared identity:
`Π_{J,a} S₂₃² Π_{J,a+1} S₂₃² Π_{J,a} = β_{J,a}² Π_{J,a}`
and its companion `Π_{J,a+1} S₂₃² Π_{J,a} S₂₃² Π_{J,a+1} = β_{J,a}² Π_{J,a+1}`! -/
theorem proj3Opt_S23_succ_S23 (n J2 a : ℕ) :
    proj3Opt n J2 a * (S23 n).casimir * proj3Opt n J2 (a + 1) * (S23 n).casimir * proj3Opt n J2 a =
      ((betaSqR n J2 a : ℂ)) • proj3Opt n J2 a ∧
    proj3Opt n J2 (a + 1) * (S23 n).casimir * proj3Opt n J2 a * (S23 n).casimir * proj3Opt n J2 (a + 1) =
      ((betaSqR n J2 a : ℂ)) • proj3Opt n J2 (a + 1) := by
  -- Both matrices commute with `S123.{x,y,z}`, so by `schur_proj3Opt` they are scalar multiples
  -- of `proj3Opt n J2 a` and `proj3Opt n J2 (a+1)` respectively, with equal traces hence equal scalars!
  obtain ⟨hS23x, hS23y, hS23z⟩ := comm_S23_casimir_S123_xyz n
  have hcomm_M : ∀ b : ℕ,
      let M := (S23 n).casimir * proj3Opt n J2 b * (S23 n).casimir
      M * (S123 n).x = (S123 n).x * M ∧
      M * (S123 n).y = (S123 n).y * M ∧
      M * (S123 n).z = (S123 n).z * M := by
    intro b
    obtain ⟨hpx, hpy, hpz⟩ := comm_S123_xyz_proj3Opt n J2 b
    refine ⟨?_, ?_, ?_⟩
    · calc (S23 n).casimir * proj3Opt n J2 b * (S23 n).casimir * (S123 n).x
          = (S23 n).casimir * proj3Opt n J2 b * ((S123 n).x * (S23 n).casimir) := by
              rw [Matrix.mul_assoc, hS23x]
        _ = (S23 n).casimir * ((S123 n).x * proj3Opt n J2 b) * (S23 n).casimir := by
              simp only [Matrix.mul_assoc, hpx]
        _ = (S123 n).x * ((S23 n).casimir * proj3Opt n J2 b * (S23 n).casimir) := by
              simp only [← Matrix.mul_assoc, hS23x]
    · calc (S23 n).casimir * proj3Opt n J2 b * (S23 n).casimir * (S123 n).y
          = (S23 n).casimir * proj3Opt n J2 b * ((S123 n).y * (S23 n).casimir) := by
              rw [Matrix.mul_assoc, hS23y]
        _ = (S23 n).casimir * ((S123 n).y * proj3Opt n J2 b) * (S23 n).casimir := by
              simp only [Matrix.mul_assoc, hpy]
        _ = (S123 n).y * ((S23 n).casimir * proj3Opt n J2 b * (S23 n).casimir) := by
              simp only [← Matrix.mul_assoc, hS23y]
    · calc (S23 n).casimir * proj3Opt n J2 b * (S23 n).casimir * (S123 n).z
          = (S23 n).casimir * proj3Opt n J2 b * ((S123 n).z * (S23 n).casimir) := by
              rw [Matrix.mul_assoc, hS23z]
        _ = (S23 n).casimir * ((S123 n).z * proj3Opt n J2 b) * (S23 n).casimir := by
              simp only [Matrix.mul_assoc, hpz]
        _ = (S123 n).z * ((S23 n).casimir * proj3Opt n J2 b * (S23 n).casimir) := by
              simp only [← Matrix.mul_assoc, hS23z]
  -- Helper: from `proj3Opt a * S23 * proj3Opt (a+1) * S23 * proj3Opt a = c • proj3Opt a`,
  -- deduce the reverse `proj3Opt (a+1) * S23 * proj3Opt a * S23 * proj3Opt (a+1) = c • proj3Opt (a+1)`
  -- (whenever both `(J2, a)` and `(J2, a+1)` are valid; if either is invalid, `betaSqR = 0`!).
  have hrev_of_fwd : ∀ k : ℕ,
      proj3Opt n J2 k * (S23 n).casimir * proj3Opt n J2 (k + 1) * (S23 n).casimir * proj3Opt n J2 k =
        ((betaSqR n J2 k : ℂ)) • proj3Opt n J2 k →
      proj3Opt n J2 (k + 1) * (S23 n).casimir * proj3Opt n J2 k * (S23 n).casimir * proj3Opt n J2 (k + 1) =
        ((betaSqR n J2 k : ℂ)) • proj3Opt n J2 (k + 1) := by
    intro k hfwd
    by_cases hv1 : IsValidPair3 n J2 k
    · by_cases hv2 : IsValidPair3 n J2 (k + 1)
      · obtain ⟨hx, hy, hz⟩ := hcomm_M k
        have hsch := schur_proj3Opt (n := n) (J2 := J2) (a := k + 1) hx hy hz
        have htr_eq : (proj3Opt n J2 (k + 1) * ((S23 n).casimir * proj3Opt n J2 k * (S23 n).casimir)).trace =
            (proj3Opt n J2 k * (S23 n).casimir * proj3Opt n J2 (k + 1) * (S23 n).casimir * proj3Opt n J2 k).trace := by
          calc (proj3Opt n J2 (k + 1) * ((S23 n).casimir * proj3Opt n J2 k * (S23 n).casimir)).trace
              = ((proj3Opt n J2 (k + 1) * (S23 n).casimir * proj3Opt n J2 k) *
                  (proj3Opt n J2 k * (S23 n).casimir)).trace := by
                  simp only [Matrix.mul_assoc]
                  rw [← Matrix.mul_assoc (proj3Opt n J2 k) (proj3Opt n J2 k), proj3Opt_mul_self]
            _ = ((proj3Opt n J2 k * (S23 n).casimir) *
                  (proj3Opt n J2 (k + 1) * (S23 n).casimir * proj3Opt n J2 k)).trace :=
                  Matrix.trace_mul_comm _ _
            _ = (proj3Opt n J2 k * (S23 n).casimir * proj3Opt n J2 (k + 1) * (S23 n).casimir * proj3Opt n J2 k).trace := by
                  simp only [Matrix.mul_assoc]
        rw [htr_eq, hfwd, Matrix.trace_smul, proj3Opt_trace hv1, smul_eq_mul] at hsch
        have hJne : ((J2 + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero J2)
        rw [mul_div_cancel_right₀ _ hJne] at hsch
        simpa only [Matrix.mul_assoc] using hsch
      · rw [proj3Opt_eq_zero_of_not_valid hv2]; simp
    · rw [proj3Opt_eq_zero_of_not_valid hv1]; simp [betaSqR_eq_zero_of_lower_boundary hv1]
      by_cases hv2 : IsValidPair3 n J2 (k + 1)
      · rw [betaSqR_eq_zero_of_lower_boundary hv1 hv2]; simp
      · rw [proj3Opt_eq_zero_of_not_valid hv2]; simp
  -- Universal tridiagonal decomposition of `P_k * (S23 * D * S23) * P_k` for any `D` diagonal on `proj3Opt`:
  have hdecomp : ∀ (k : ℕ) (hv : IsValidPair3 n J2 k) (f : ℕ → ℂ) (D : Matrix (Idx3 n) (Idx3 n) ℂ),
      (∀ J2' b, D * proj3Opt n J2' b = f b • proj3Opt n J2' b) →
      proj3Opt n J2 k * ((S23 n).casimir * D * (S23 n).casimir) * proj3Opt n J2 k =
      (f k * (diagS23 n J2 k * diagS23 n J2 k)) • proj3Opt n J2 k +
      f (k + 1) • (proj3Opt n J2 k * (S23 n).casimir * proj3Opt n J2 (k + 1) * (S23 n).casimir * proj3Opt n J2 k) +
      (if k = 0 then 0 else
        f (k - 1) • (proj3Opt n J2 k * (S23 n).casimir * proj3Opt n J2 (k - 1) * (S23 n).casimir * proj3Opt n J2 k)) := by
    intro k hv f D hD
    have h1 : (S23 n).casimir * D * (S23 n).casimir =
        ∑ J2' : Fin (3 * n + 1), ∑ b : Fin (n + 1),
          f b.1 • ((S23 n).casimir * proj3Opt n J2'.1 b.1 * (S23 n).casimir) := by
      calc (S23 n).casimir * D * (S23 n).casimir
          = (S23 n).casimir * (D * 1) * (S23 n).casimir := by rw [Matrix.mul_one]
        _ = (S23 n).casimir * (D * ∑ J2' : Fin (3 * n + 1), ∑ b : Fin (n + 1), proj3Opt n J2'.1 b.1) *
              (S23 n).casimir := by rw [sum_proj3Opt]
        _ = ∑ J2' : Fin (3 * n + 1), ∑ b : Fin (n + 1),
              (S23 n).casimir * (D * proj3Opt n J2'.1 b.1) * (S23 n).casimir := by
              simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
        _ = _ := by
              refine Finset.sum_congr rfl (fun J2' _ => Finset.sum_congr rfl (fun b _ => ?_))
              rw [hD J2'.1 b.1, mul_smul_comm, smul_mul_assoc]
    rw [h1]
    simp only [Matrix.mul_sum, Matrix.sum_mul, mul_smul_comm, smul_mul_assoc]
    rw [Finset.sum_eq_single ⟨J2, (validPair3_bounds hv).1⟩]
    · have hdiag_term : proj3Opt n J2 k * ((S23 n).casimir * proj3Opt n J2 k * (S23 n).casimir) * proj3Opt n J2 k =
          (diagS23 n J2 k * diagS23 n J2 k) • proj3Opt n J2 k := by
        calc proj3Opt n J2 k * ((S23 n).casimir * proj3Opt n J2 k * (S23 n).casimir) * proj3Opt n J2 k
            = (proj3Opt n J2 k * (S23 n).casimir * proj3Opt n J2 k) *
              (proj3Opt n J2 k * (S23 n).casimir * proj3Opt n J2 k) := by
                simp only [Matrix.mul_assoc]
                rw [← Matrix.mul_assoc (proj3Opt n J2 k) (proj3Opt n J2 k), proj3Opt_mul_self]
          _ = (diagS23 n J2 k * diagS23 n J2 k) • proj3Opt n J2 k := by
                rw [proj3Opt_S23_proj3Opt_diag, smul_mul_assoc, mul_smul_comm, proj3Opt_mul_self, smul_smul]
      let g : ℕ → Matrix (Idx3 n) (Idx3 n) ℂ := fun b =>
        f b • (proj3Opt n J2 k * ((S23 n).casimir * proj3Opt n J2 b * (S23 n).casimir) * proj3Opt n J2 k)
      have hg_zero : ∀ b : ℕ, b ≠ k → b ≠ k + 1 → (k = 0 ∨ b ≠ k - 1) → g b = 0 := by
        intro b h1' h2' h3'
        dsimp only [g]
        have hge2 : k + 2 ≤ b ∨ b + 2 ≤ k := by omega
        have hz := proj3Opt_S23_proj3Opt_eq_zero_of_abs_ge_two n J2 k b hge2
        have hre : proj3Opt n J2 k * ((S23 n).casimir * proj3Opt n J2 b * (S23 n).casimir) * proj3Opt n J2 k =
            (proj3Opt n J2 k * (S23 n).casimir * proj3Opt n J2 b) * (S23 n).casimir * proj3Opt n J2 k := by
          simp only [Matrix.mul_assoc]
        rw [hre, hz, Matrix.zero_mul, Matrix.zero_mul, smul_zero]
      have hk_lt : k < n + 1 := (validPair3_bounds hv).2
      -- Split `∑ b : Fin (n+1), g b.1` into `{k} ∪ {k+1 if < n+1} ∪ {k-1 if k > 0}`:
      have hsum_eq : (∑ b : Fin (n + 1), g b.1) = g k + g (k + 1) + (if k = 0 then 0 else g (k - 1)) := by
        have hterm : ∀ b : Fin (n + 1), g b.1 =
            (if b.1 = k then g k else 0) +
            (if b.1 = k + 1 then g (k + 1) else 0) +
            (if k ≠ 0 ∧ b.1 = k - 1 then g (k - 1) else 0) := by
          intro b
          by_cases hbk : b.1 = k
          · have h1' : b.1 ≠ k + 1 := by omega
            have h2' : ¬ (k ≠ 0 ∧ b.1 = k - 1) := by omega
            rw [if_pos hbk, if_neg h1', if_neg h2', hbk, add_zero, add_zero]
          · by_cases hbk1 : b.1 = k + 1
            · have h2' : ¬ (k ≠ 0 ∧ b.1 = k - 1) := by omega
              rw [if_neg hbk, if_pos hbk1, if_neg h2', hbk1, zero_add, add_zero]
            · by_cases hbk2 : k ≠ 0 ∧ b.1 = k - 1
              · rw [if_neg hbk, if_neg hbk1, if_pos hbk2, hbk2.2, zero_add, zero_add]
              · have h3' : k = 0 ∨ b.1 ≠ k - 1 := by tauto
                rw [if_neg hbk, if_neg hbk1, if_neg hbk2, add_zero, add_zero, hg_zero b.1 hbk hbk1 h3']
        simp_rw [hterm, Finset.sum_add_distrib]
        have hs1 : (∑ b : Fin (n + 1), if b.1 = k then g k else 0) = g k := by
          rw [Finset.sum_eq_single ⟨k, hk_lt⟩]
          · simp
          · intro b _ hne; have : b.1 ≠ k := fun h => hne (Fin.ext h); simp [this]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        have hs2 : (∑ b : Fin (n + 1), if b.1 = k + 1 then g (k + 1) else 0) = g (k + 1) := by
          by_cases hk1 : k + 1 < n + 1
          · rw [Finset.sum_eq_single ⟨k + 1, hk1⟩]
            · simp
            · intro b _ hne; have : b.1 ≠ k + 1 := fun h => hne (Fin.ext h); simp [this]
            · intro hm; exact (hm (Finset.mem_univ _)).elim
          · have hinv : ¬ IsValidPair3 n J2 (k + 1) := by unfold IsValidPair3; omega
            have hg0 : g (k + 1) = 0 := by
              dsimp only [g]; rw [proj3Opt_eq_zero_of_not_valid hinv]; simp
            rw [hg0]
            exact Finset.sum_eq_zero (fun b _ => by
              have hne : b.1 ≠ k + 1 := by omega
              simp [hne])
        have hs3 : (∑ b : Fin (n + 1), if k ≠ 0 ∧ b.1 = k - 1 then g (k - 1) else 0) =
            if k = 0 then 0 else g (k - 1) := by
          by_cases hk0 : k = 0
          · subst hk0; simp
          · rw [if_neg hk0, Finset.sum_eq_single ⟨k - 1, by omega⟩]
            · simp [hk0]
            · intro b _ hne; have : b.1 ≠ k - 1 := fun h => hne (Fin.ext h); simp [this]
            · intro hm; exact (hm (Finset.mem_univ _)).elim
        rw [hs1, hs2, hs3]
      change (∑ b : Fin (n + 1), g b.1) = _
      rw [hsum_eq]
      dsimp only [g]
      rw [hdiag_term, smul_smul]
      simp only [Matrix.mul_assoc]
    · intro J2' _ hneJ
      refine Finset.sum_eq_zero (fun b _ => ?_)
      have hJne : J2 ≠ J2'.1 := fun h => hneJ (Fin.ext h.symm)
      have hz := proj3Opt_mul_comm_S123_mul_proj3Opt_eq_zero (a := k) (b := b.1) hS23x hS23y hS23z hJne
      have hre : proj3Opt n J2 k * ((S23 n).casimir * proj3Opt n J2'.1 b.1 * (S23 n).casimir) * proj3Opt n J2 k =
          (proj3Opt n J2 k * (S23 n).casimir * proj3Opt n J2'.1 b.1) * (S23 n).casimir * proj3Opt n J2 k := by
        simp only [Matrix.mul_assoc]
      rw [hre, hz, Matrix.zero_mul, Matrix.zero_mul, smul_zero]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  -- Now prove the forward statement for ALL `k` by induction on `k` using `racah_double_comm` + `hdecomp`!
  have hfwd_all : ∀ k : ℕ,
      proj3Opt n J2 k * (S23 n).casimir * proj3Opt n J2 (k + 1) * (S23 n).casimir * proj3Opt n J2 k =
        ((betaSqR n J2 k : ℂ)) • proj3Opt n J2 k := by
    intro k
    induction k with
    | zero =>
      by_cases hv0 : IsValidPair3 n J2 0
      · have hrac := Su2Triple.racah_double_comm (comm_T1_T2 n) (comm_T1_T3 n) (comm_T2_T3 n)
          (T1_casimir n) (T2_casimir n) (T3_casimir n)
        dsimp only at hrac
        change (S23 n).casimir * ((S12 n).casimir * (S23 n).casimir - (S23 n).casimir * (S12 n).casimir) -
            ((S12 n).casimir * (S23 n).casimir - (S23 n).casimir * (S12 n).casimir) * (S23 n).casimir =
            (6 * (((n * (n + 2) : ℕ) : ℂ) / 4)) • (S23 n).casimir -
            (2 : ℂ) • ((S23 n).casimir * (S23 n).casimir) -
            (2 : ℂ) • ((S12 n).casimir * (S23 n).casimir + (S23 n).casimir * (S12 n).casimir) +
            (2 : ℂ) • ((S123 n).casimir * (S23 n).casimir) at hrac
        have hs := congrArg (fun M => proj3Opt n J2 0 * M * proj3Opt n J2 0) hrac
        have hd1 := hdecomp 0 hv0 (fun _ => 1) 1 (fun _ _ => by simp)
        have hdS := hdecomp 0 hv0 (fun b => ((b * (b + 1) : ℕ) : ℂ)) (S12 n).casimir
          (fun J2' b => S12_casimir_mul_proj3Opt n J2' b)
        simp only [↓reduceIte, add_zero, Matrix.mul_one, one_mul, one_smul] at hd1 hdS
        set X0 := proj3Opt n J2 0 * (S23 n).casimir * proj3Opt n J2 1 * (S23 n).casimir * proj3Opt n J2 0
        set c0 : ℂ := ((n * (n + 2) : ℕ) : ℂ) / 4
        set Jsq : ℂ := ((J2 * (J2 + 2) : ℕ) : ℂ) / 4
        have hLHS : proj3Opt n J2 0 *
            ((S23 n).casimir * ((S12 n).casimir * (S23 n).casimir - (S23 n).casimir * (S12 n).casimir) -
             ((S12 n).casimir * (S23 n).casimir - (S23 n).casimir * (S12 n).casimir) * (S23 n).casimir) *
            proj3Opt n J2 0 = (4 : ℂ) • X0 := by
          have hexp : (S23 n).casimir * ((S12 n).casimir * (S23 n).casimir - (S23 n).casimir * (S12 n).casimir) -
              ((S12 n).casimir * (S23 n).casimir - (S23 n).casimir * (S12 n).casimir) * (S23 n).casimir =
              (2 : ℂ) • ((S23 n).casimir * (S12 n).casimir * (S23 n).casimir) -
              (S12 n).casimir * ((S23 n).casimir * (S23 n).casimir) -
              ((S23 n).casimir * (S23 n).casimir) * (S12 n).casimir := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, two_smul]; abel
          have hz1 : proj3Opt n J2 0 * ((S12 n).casimir * ((S23 n).casimir * (S23 n).casimir)) * proj3Opt n J2 0 = 0 := by
            rw [← Matrix.mul_assoc, proj3Opt_mul_S12_casimir]; simp
          have hz2 : proj3Opt n J2 0 * (((S23 n).casimir * (S23 n).casimir) * (S12 n).casimir) * proj3Opt n J2 0 = 0 := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, S12_casimir_mul_proj3Opt]; simp
          rw [hexp]; simp only [Matrix.mul_sub, Matrix.sub_mul, mul_smul_comm, smul_mul_assoc,
            hz1, hz2, sub_zero, hdS]
          simp only [zero_mul, Nat.cast_zero, zero_smul, zero_add, Nat.cast_mul, Nat.cast_add,
            Nat.cast_one]
          module
        have hRHS : proj3Opt n J2 0 *
            ((6 * c0) • (S23 n).casimir - (2 : ℂ) • ((S23 n).casimir * (S23 n).casimir) -
             (2 : ℂ) • ((S12 n).casimir * (S23 n).casimir + (S23 n).casimir * (S12 n).casimir) +
             (2 : ℂ) • ((S123 n).casimir * (S23 n).casimir)) * proj3Opt n J2 0 =
            ((6 * c0 + 2 * Jsq - 2 * diagS23 n J2 0) * diagS23 n J2 0) • proj3Opt n J2 0 - (2 : ℂ) • X0 := by
          have hz1 : proj3Opt n J2 0 * ((S12 n).casimir * (S23 n).casimir) * proj3Opt n J2 0 = 0 := by
            rw [← Matrix.mul_assoc, proj3Opt_mul_S12_casimir]; simp
          have hz2 : proj3Opt n J2 0 * ((S23 n).casimir * (S12 n).casimir) * proj3Opt n J2 0 = 0 := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, S12_casimir_mul_proj3Opt]; simp
          have hJ : proj3Opt n J2 0 * ((S123 n).casimir * (S23 n).casimir) * proj3Opt n J2 0 =
              (Jsq * diagS23 n J2 0) • proj3Opt n J2 0 := by
            rw [← Matrix.mul_assoc, proj3Opt_mul_S123_casimir, smul_mul_assoc, smul_mul_assoc,
              proj3Opt_S23_proj3Opt_diag, smul_smul]
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, mul_smul_comm,
            smul_mul_assoc, proj3Opt_S23_proj3Opt_diag, hd1, hz1, hz2, hJ, add_zero, smul_zero, sub_zero]
          module
        rw [hLHS, hRHS] at hs
        have h6 : (6 : ℂ) • X0 = ((6 * c0 + 2 * Jsq - 2 * diagS23 n J2 0) * diagS23 n J2 0) • proj3Opt n J2 0 := by
          calc (6 : ℂ) • X0 = (4 : ℂ) • X0 + (2 : ℂ) • X0 := by module
            _ = _ := by rw [hs]; abel
        have halg : (6 * c0 + 2 * Jsq - 2 * diagS23 n J2 0) * diagS23 n J2 0 = 6 * (betaSqR n J2 0 : ℂ) := by
          -- Note: `IsValidPair3 n J2 0` implies `J2 = n`!
          have hJn : J2 = n := by rcases hv0 with ⟨_, _, _, h2, h3⟩; omega
          subst hJn
          unfold diagS23 betaSqR c0 Jsq
          push_cast; field_simp; ring
        rw [halg] at h6
        have h6ne : (6 : ℂ) ≠ 0 := by norm_num
        calc X0 = (6 : ℂ)⁻¹ • ((6 : ℂ) • X0) := by rw [smul_smul, inv_mul_cancel₀ h6ne, one_smul]
          _ = (6 : ℂ)⁻¹ • ((6 * (betaSqR n J2 0 : ℂ)) • proj3Opt n J2 0) := by rw [h6]
          _ = (betaSqR n J2 0 : ℂ) • proj3Opt n J2 0 := by rw [smul_smul]; congr 1; field_simp
      · rw [proj3Opt_eq_zero_of_not_valid hv0]; simp
    | succ k ih =>
      by_cases hvk : IsValidPair3 n J2 (k + 1)
      · have hY := hrev_of_fwd k ih
        have hrac := Su2Triple.racah_double_comm (comm_T1_T2 n) (comm_T1_T3 n) (comm_T2_T3 n)
          (T1_casimir n) (T2_casimir n) (T3_casimir n)
        dsimp only at hrac
        change (S23 n).casimir * ((S12 n).casimir * (S23 n).casimir - (S23 n).casimir * (S12 n).casimir) -
            ((S12 n).casimir * (S23 n).casimir - (S23 n).casimir * (S12 n).casimir) * (S23 n).casimir =
            (6 * (((n * (n + 2) : ℕ) : ℂ) / 4)) • (S23 n).casimir -
            (2 : ℂ) • ((S23 n).casimir * (S23 n).casimir) -
            (2 : ℂ) • ((S12 n).casimir * (S23 n).casimir + (S23 n).casimir * (S12 n).casimir) +
            (2 : ℂ) • ((S123 n).casimir * (S23 n).casimir) at hrac
        have hs := congrArg (fun M => proj3Opt n J2 (k + 1) * M * proj3Opt n J2 (k + 1)) hrac
        have hd1 := hdecomp (k + 1) hvk (fun _ => 1) 1 (fun _ _ => by simp)
        have hdS := hdecomp (k + 1) hvk (fun b => ((b * (b + 1) : ℕ) : ℂ)) (S12 n).casimir
          (fun J2' b => S12_casimir_mul_proj3Opt n J2' b)
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
          Matrix.mul_one, one_mul, one_smul, hY] at hd1 hdS
        set Xk := proj3Opt n J2 (k + 1) * (S23 n).casimir * proj3Opt n J2 (k + 2) * (S23 n).casimir * proj3Opt n J2 (k + 1)
        set c0 : ℂ := ((n * (n + 2) : ℕ) : ℂ) / 4
        set Jsq : ℂ := ((J2 * (J2 + 2) : ℕ) : ℂ) / 4
        set l0 : ℂ := ((k * (k + 1) : ℕ) : ℂ)
        set l1 : ℂ := (((k + 1) * (k + 2) : ℕ) : ℂ)
        set l2 : ℂ := (((k + 2) * (k + 3) : ℕ) : ℂ)
        have hLHS : proj3Opt n J2 (k + 1) *
            ((S23 n).casimir * ((S12 n).casimir * (S23 n).casimir - (S23 n).casimir * (S12 n).casimir) -
             ((S12 n).casimir * (S23 n).casimir - (S23 n).casimir * (S12 n).casimir) * (S23 n).casimir) *
            proj3Opt n J2 (k + 1) =
            (2 * (l2 - l1)) • Xk + (2 * (l0 - l1) * (betaSqR n J2 k : ℂ)) • proj3Opt n J2 (k + 1) := by
          have hexp : (S23 n).casimir * ((S12 n).casimir * (S23 n).casimir - (S23 n).casimir * (S12 n).casimir) -
              ((S12 n).casimir * (S23 n).casimir - (S23 n).casimir * (S12 n).casimir) * (S23 n).casimir =
              (2 : ℂ) • ((S23 n).casimir * (S12 n).casimir * (S23 n).casimir) -
              (S12 n).casimir * ((S23 n).casimir * (S23 n).casimir) -
              ((S23 n).casimir * (S23 n).casimir) * (S12 n).casimir := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, two_smul]; abel
          have hm1 : proj3Opt n J2 (k + 1) * ((S12 n).casimir * ((S23 n).casimir * (S23 n).casimir)) * proj3Opt n J2 (k + 1) =
              l1 • (proj3Opt n J2 (k + 1) * ((S23 n).casimir * (S23 n).casimir) * proj3Opt n J2 (k + 1)) := by
            rw [← Matrix.mul_assoc, proj3Opt_mul_S12_casimir, smul_mul_assoc, smul_mul_assoc]
          have hm2 : proj3Opt n J2 (k + 1) * (((S23 n).casimir * (S23 n).casimir) * (S12 n).casimir) * proj3Opt n J2 (k + 1) =
              l1 • (proj3Opt n J2 (k + 1) * ((S23 n).casimir * (S23 n).casimir) * proj3Opt n J2 (k + 1)) := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, S12_casimir_mul_proj3Opt, mul_smul_comm, mul_smul_comm,
              ← Matrix.mul_assoc]
          rw [hexp]; simp only [Matrix.mul_sub, Matrix.sub_mul, mul_smul_comm, smul_mul_assoc,
            hm1, hm2, hdS, hd1]
          module
        have hRHS : proj3Opt n J2 (k + 1) *
            ((6 * c0) • (S23 n).casimir - (2 : ℂ) • ((S23 n).casimir * (S23 n).casimir) -
             (2 : ℂ) • ((S12 n).casimir * (S23 n).casimir + (S23 n).casimir * (S12 n).casimir) +
             (2 : ℂ) • ((S123 n).casimir * (S23 n).casimir)) * proj3Opt n J2 (k + 1) =
            ((6 * c0 + 2 * Jsq - 4 * l1 - 2 * diagS23 n J2 (k + 1)) * diagS23 n J2 (k + 1) -
              2 * (betaSqR n J2 k : ℂ)) • proj3Opt n J2 (k + 1) - (2 : ℂ) • Xk := by
          have hm1 : proj3Opt n J2 (k + 1) * ((S12 n).casimir * (S23 n).casimir) * proj3Opt n J2 (k + 1) =
              (l1 * diagS23 n J2 (k + 1)) • proj3Opt n J2 (k + 1) := by
            rw [← Matrix.mul_assoc, proj3Opt_mul_S12_casimir, smul_mul_assoc, smul_mul_assoc,
              proj3Opt_S23_proj3Opt_diag, smul_smul]
          have hm2 : proj3Opt n J2 (k + 1) * ((S23 n).casimir * (S12 n).casimir) * proj3Opt n J2 (k + 1) =
              (l1 * diagS23 n J2 (k + 1)) • proj3Opt n J2 (k + 1) := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, S12_casimir_mul_proj3Opt, mul_smul_comm, mul_smul_comm,
              ← Matrix.mul_assoc, proj3Opt_S23_proj3Opt_diag, smul_smul]
          have hJ : proj3Opt n J2 (k + 1) * ((S123 n).casimir * (S23 n).casimir) * proj3Opt n J2 (k + 1) =
              (Jsq * diagS23 n J2 (k + 1)) • proj3Opt n J2 (k + 1) := by
            rw [← Matrix.mul_assoc, proj3Opt_mul_S123_casimir, smul_mul_assoc, smul_mul_assoc,
              proj3Opt_S23_proj3Opt_diag, smul_smul]
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, mul_smul_comm,
            smul_mul_assoc, proj3Opt_S23_proj3Opt_diag, hd1, hm1, hm2, hJ]
          module
        rw [hLHS, hRHS] at hs
        have hlin : (2 * (l2 - l1) + 2) • Xk =
            (((6 * c0 + 2 * Jsq - 4 * l1 - 2 * diagS23 n J2 (k + 1)) * diagS23 n J2 (k + 1)) +
              (2 * (l1 - l0) - 2) * (betaSqR n J2 k : ℂ)) • proj3Opt n J2 (k + 1) := by
          have h1 : (2 * (l2 - l1) + 2) • Xk -
              (((6 * c0 + 2 * Jsq - 4 * l1 - 2 * diagS23 n J2 (k + 1)) * diagS23 n J2 (k + 1)) +
                (2 * (l1 - l0) - 2) * (betaSqR n J2 k : ℂ)) • proj3Opt n J2 (k + 1) =
              ((2 * (l2 - l1)) • Xk + (2 * (l0 - l1) * (betaSqR n J2 k : ℂ)) • proj3Opt n J2 (k + 1)) -
              (((6 * c0 + 2 * Jsq - 4 * l1 - 2 * diagS23 n J2 (k + 1)) * diagS23 n J2 (k + 1) -
                2 * (betaSqR n J2 k : ℂ)) • proj3Opt n J2 (k + 1) - (2 : ℂ) • Xk) := by module
          exact sub_eq_zero.mp (by rw [h1, hs, sub_self])
        have hcoeff_ne : (2 * (l2 - l1) + 2 : ℂ) ≠ 0 := by
          have : (2 * (l2 - l1) + 2 : ℂ) = (((4 * k + 10 : ℕ) : ℂ)) := by
            dsimp only [l1, l2]; push_cast; ring
          rw [this]; exact_mod_cast (show 4 * k + 10 ≠ 0 by omega)
        have halg : ((6 * c0 + 2 * Jsq - 4 * l1 - 2 * diagS23 n J2 (k + 1)) * diagS23 n J2 (k + 1)) +
            (2 * (l1 - l0) - 2) * (betaSqR n J2 k : ℂ) =
            (2 * (l2 - l1) + 2) * (betaSqR n J2 (k + 1) : ℂ) := by
          unfold diagS23 betaSqR c0 Jsq l0 l1 l2
          have hd1 : (2 * (k : ℂ) + 1) ≠ 0 := by
            have : (2 * (k : ℂ) + 1) = ((2 * k + 1 : ℕ) : ℂ) := by push_cast; ring
            rw [this]; exact_mod_cast (show 2 * k + 1 ≠ 0 by omega)
          have hd2 : (2 * (k : ℂ) + 3) ≠ 0 := by
            have : (2 * (k : ℂ) + 3) = ((2 * k + 3 : ℕ) : ℂ) := by push_cast; ring
            rw [this]; exact_mod_cast (show 2 * k + 3 ≠ 0 by omega)
          have hd3 : (2 * (k : ℂ) + 5) ≠ 0 := by
            have : (2 * (k : ℂ) + 5) = ((2 * k + 5 : ℕ) : ℂ) := by push_cast; ring
            rw [this]; exact_mod_cast (show 2 * k + 5 ≠ 0 by omega)
          have hd2' : 2 * ((k : ℂ) + 1) + 1 ≠ 0 := by convert hd2 using 1; ring
          have hd3' : 2 * ((k : ℂ) + 1) + 3 ≠ 0 := by convert hd3 using 1; ring
          push_cast
          field_simp [hd1, hd2, hd3, hd2', hd3']
          ring
        rw [halg] at hlin
        calc Xk = (2 * (l2 - l1) + 2)⁻¹ • ((2 * (l2 - l1) + 2) • Xk) := by
              rw [smul_smul, inv_mul_cancel₀ hcoeff_ne, one_smul]
          _ = (2 * (l2 - l1) + 2)⁻¹ • (((2 * (l2 - l1) + 2) * (betaSqR n J2 (k + 1) : ℂ)) • proj3Opt n J2 (k + 1)) := by
              rw [hlin]
          _ = (betaSqR n J2 (k + 1) : ℂ) • proj3Opt n J2 (k + 1) := by
              rw [smul_smul, inv_mul_cancel_left₀ hcoeff_ne]
      · rw [proj3Opt_eq_zero_of_not_valid hvk]; simp
  exact ⟨hfwd_all a, hrev_of_fwd a (hfwd_all a)⟩

/-! ### `S₂₃²`-Aligned Matrix Units `E3 n J2 a b` -/

/-- One-step raising matrix unit `E3Step n J2 a : W_{J, a+1} → W_{J, a}` aligned with `-S₂₃²`. -/
noncomputable def E3Step (n J2 a : ℕ) : Matrix (Idx3 n) (Idx3 n) ℂ :=
  ((-(1 / Real.sqrt (betaSqR n J2 a)) : ℝ) : ℂ) •
    (proj3Opt n J2 a * (S23 n).casimir * proj3Opt n J2 (a + 1))

private lemma mul_conj_proj_helper {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P1 P2 S : Matrix ι ι ℂ) (hP2 : P2 * P2 = P2) :
    (P1 * S * P2) * (P2 * (S * P1)) = P1 * S * P2 * S * P1 := by
  calc (P1 * S * P2) * (P2 * (S * P1))
      = P1 * S * (P2 * P2) * S * P1 := by simp only [Matrix.mul_assoc]
    _ = P1 * S * P2 * S * P1 := by rw [hP2]

lemma E3Step_mul_conjTranspose {n J2 a : ℕ}
    (h1 : IsValidPair3 n J2 a) (h2 : IsValidPair3 n J2 (a + 1)) :
    E3Step n J2 a * (E3Step n J2 a)ᴴ = proj3Opt n J2 a := by
  have hpos := betaSqR_pos h1 h2
  have hsq : Real.sqrt (betaSqR n J2 a) * Real.sqrt (betaSqR n J2 a) = betaSqR n J2 a :=
    Real.mul_self_sqrt hpos.le
  unfold E3Step
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    proj3Opt_conjTranspose, proj3Opt_conjTranspose, S23_casimir_conjTranspose]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, Complex.star_def, Complex.conj_ofReal]
  rw [mul_conj_proj_helper (proj3Opt n J2 a) (proj3Opt n J2 (a + 1)) (S23 n).casimir
      (proj3Opt_mul_self n J2 (a + 1)),
    (proj3Opt_S23_succ_S23 n J2 a).1, smul_smul]
  have hreal : (-(1 / Real.sqrt (betaSqR n J2 a))) * (-(1 / Real.sqrt (betaSqR n J2 a))) *
      betaSqR n J2 a = 1 := by
    have hne : Real.sqrt (betaSqR n J2 a) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    field_simp [hne]; linarith
  have hsc : ((-(1 / Real.sqrt (betaSqR n J2 a)) : ℝ) : ℂ) *
      ((-(1 / Real.sqrt (betaSqR n J2 a)) : ℝ) : ℂ) * (betaSqR n J2 a : ℂ) = 1 := by
    exact_mod_cast hreal
  rw [hsc, one_smul]

lemma E3Step_conjTranspose_mul {n J2 a : ℕ}
    (h1 : IsValidPair3 n J2 a) (h2 : IsValidPair3 n J2 (a + 1)) :
    (E3Step n J2 a)ᴴ * E3Step n J2 a = proj3Opt n J2 (a + 1) := by
  have hpos := betaSqR_pos h1 h2
  have hsq : Real.sqrt (betaSqR n J2 a) * Real.sqrt (betaSqR n J2 a) = betaSqR n J2 a :=
    Real.mul_self_sqrt hpos.le
  unfold E3Step
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    proj3Opt_conjTranspose, proj3Opt_conjTranspose, S23_casimir_conjTranspose]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, Complex.star_def, Complex.conj_ofReal]
  have hmul : (proj3Opt n J2 (a + 1) * ((S23 n).casimir * proj3Opt n J2 a)) *
      (proj3Opt n J2 a * (S23 n).casimir * proj3Opt n J2 (a + 1)) =
      proj3Opt n J2 (a + 1) * (S23 n).casimir * proj3Opt n J2 a * (S23 n).casimir * proj3Opt n J2 (a + 1) := by
    have h := mul_conj_proj_helper (proj3Opt n J2 (a + 1)) (proj3Opt n J2 a) (S23 n).casimir
      (proj3Opt_mul_self n J2 a)
    simpa only [Matrix.mul_assoc] using h
  rw [hmul, (proj3Opt_S23_succ_S23 n J2 a).2, smul_smul]
  have hreal : (-(1 / Real.sqrt (betaSqR n J2 a))) * (-(1 / Real.sqrt (betaSqR n J2 a))) *
      betaSqR n J2 a = 1 := by
    have hne : Real.sqrt (betaSqR n J2 a) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    field_simp [hne]; linarith
  have hsc : ((-(1 / Real.sqrt (betaSqR n J2 a)) : ℝ) : ℂ) *
      ((-(1 / Real.sqrt (betaSqR n J2 a)) : ℝ) : ℂ) * (betaSqR n J2 a : ℂ) = 1 := by
    exact_mod_cast hreal
  rw [hsc, one_smul]

private lemma comm_triple_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℂ) (A B C M : Matrix ι ι ℂ)
    (hA : M * A = A * M) (hB : B * M = M * B) (hC : M * C = C * M) :
    (c • (A * B * C)) * M = M * (c • (A * B * C)) := by
  rw [smul_mul_assoc, mul_smul_comm]
  refine congrArg (c • ·) ?_
  calc A * B * C * M = A * B * (M * C) := by rw [Matrix.mul_assoc, hC.symm]
    _ = A * (B * M) * C := by simp only [Matrix.mul_assoc]
    _ = A * (M * B) * C := by rw [hB]
    _ = (A * M) * B * C := by simp only [Matrix.mul_assoc]
    _ = M * (A * B * C) := by rw [← hA]; simp only [Matrix.mul_assoc]

lemma E3Step_comm_S123 (n J2 a : ℕ) :
    E3Step n J2 a * (S123 n).x = (S123 n).x * E3Step n J2 a ∧
    E3Step n J2 a * (S123 n).y = (S123 n).y * E3Step n J2 a ∧
    E3Step n J2 a * (S123 n).z = (S123 n).z * E3Step n J2 a := by
  obtain ⟨hS23x, hS23y, hS23z⟩ := comm_S23_casimir_S123_xyz n
  obtain ⟨h1x, h1y, h1z⟩ := comm_S123_xyz_proj3Opt n J2 a
  obtain ⟨h2x, h2y, h2z⟩ := comm_S123_xyz_proj3Opt n J2 (a + 1)
  unfold E3Step
  exact ⟨comm_triple_smul _ _ _ _ _ h1x hS23x h2x,
    comm_triple_smul _ _ _ _ _ h1y hS23y h2y,
    comm_triple_smul _ _ _ _ _ h1z hS23z h2z⟩

/-- Upward chain `E3Up n J2 a k = E3Step a * E3Step (a+1) * ... * E3Step (a+k-1)`. -/
noncomputable def E3Up (n J2 a : ℕ) : ℕ → Matrix (Idx3 n) (Idx3 n) ℂ
  | 0 => proj3Opt n J2 a
  | k + 1 => E3Up n J2 a k * E3Step n J2 (a + k)

/-- Full `S₂₃²`-aligned matrix units `E3 n J2 a b` for any `a, b`. -/
noncomputable def E3 (n J2 a b : ℕ) : Matrix (Idx3 n) (Idx3 n) ℂ :=
  if a ≤ b then E3Up n J2 a (b - a) else (E3Up n J2 b (a - b))ᴴ

lemma validPair3_between {n J2 a b c : ℕ} (ha : IsValidPair3 n J2 a) (hb : IsValidPair3 n J2 b)
    (h1 : a ≤ c) (h2 : c ≤ b) : IsValidPair3 n J2 c := by
  rcases ha with ⟨_, hpar, _, ha2, _⟩
  rcases hb with ⟨hb0, _, hb1, _, hb3⟩
  unfold IsValidPair3; omega

lemma E3Up_left_proj (n J2 a k : ℕ) : proj3Opt n J2 a * E3Up n J2 a k = E3Up n J2 a k := by
  induction k with
  | zero => exact proj3Opt_mul_self n J2 a
  | succ k ih => unfold E3Up; rw [← Matrix.mul_assoc, ih]

lemma E3Up_right_proj (n J2 a k : ℕ) : E3Up n J2 a k * proj3Opt n J2 (a + k) = E3Up n J2 a k := by
  induction k with
  | zero => simpa [E3Up] using proj3Opt_mul_self n J2 a
  | succ k _ =>
    have hstep : E3Step n J2 (a + k) * proj3Opt n J2 (a + k + 1) = E3Step n J2 (a + k) := by
      unfold E3Step; rw [smul_mul_assoc, Matrix.mul_assoc, proj3Opt_mul_self]
    change E3Up n J2 a k * E3Step n J2 (a + k) * proj3Opt n J2 (a + k + 1) =
      E3Up n J2 a k * E3Step n J2 (a + k)
    rw [Matrix.mul_assoc, hstep]

lemma E3Up_add (n J2 a k m : ℕ) : E3Up n J2 a (k + m) = E3Up n J2 a k * E3Up n J2 (a + k) m := by
  induction m with
  | zero => simp [E3Up, E3Up_right_proj]
  | succ m ih =>
    rw [← Nat.add_assoc, E3Up, ih, E3Up, Matrix.mul_assoc, Nat.add_assoc]

lemma E3Up_mul_conjTranspose {n J2 a k : ℕ}
    (ha : IsValidPair3 n J2 a) (hb : IsValidPair3 n J2 (a + k)) :
    E3Up n J2 a k * (E3Up n J2 a k)ᴴ = proj3Opt n J2 a := by
  induction k with
  | zero => simp [E3Up, proj3Opt_conjTranspose, proj3Opt_mul_self]
  | succ k ih =>
    have hmid : IsValidPair3 n J2 (a + k) := validPair3_between ha hb (by omega) (by omega)
    unfold E3Up
    rw [Matrix.conjTranspose_mul]
    calc E3Up n J2 a k * E3Step n J2 (a + k) * ((E3Step n J2 (a + k))ᴴ * (E3Up n J2 a k)ᴴ)
        = E3Up n J2 a k * (E3Step n J2 (a + k) * (E3Step n J2 (a + k))ᴴ) * (E3Up n J2 a k)ᴴ := by
            simp only [Matrix.mul_assoc]
      _ = E3Up n J2 a k * proj3Opt n J2 (a + k) * (E3Up n J2 a k)ᴴ := by
            rw [E3Step_mul_conjTranspose hmid hb]
      _ = E3Up n J2 a k * (E3Up n J2 a k)ᴴ := by rw [E3Up_right_proj]
      _ = proj3Opt n J2 a := ih hmid

lemma E3Up_conjTranspose_mul {n J2 a k : ℕ}
    (ha : IsValidPair3 n J2 a) (hb : IsValidPair3 n J2 (a + k)) :
    (E3Up n J2 a k)ᴴ * E3Up n J2 a k = proj3Opt n J2 (a + k) := by
  induction k with
  | zero => simp [E3Up, proj3Opt_conjTranspose, proj3Opt_mul_self]
  | succ k ih =>
    have hmid : IsValidPair3 n J2 (a + k) := validPair3_between ha hb (by omega) (by omega)
    unfold E3Up
    rw [Matrix.conjTranspose_mul]
    calc (E3Step n J2 (a + k))ᴴ * (E3Up n J2 a k)ᴴ * (E3Up n J2 a k * E3Step n J2 (a + k))
        = (E3Step n J2 (a + k))ᴴ * ((E3Up n J2 a k)ᴴ * E3Up n J2 a k) * E3Step n J2 (a + k) := by
            simp only [Matrix.mul_assoc]
      _ = (E3Step n J2 (a + k))ᴴ * proj3Opt n J2 (a + k) * E3Step n J2 (a + k) := by rw [ih hmid]
      _ = (E3Step n J2 (a + k))ᴴ * E3Step n J2 (a + k) := by
            have hL : proj3Opt n J2 (a + k) * E3Step n J2 (a + k) = E3Step n J2 (a + k) := by
              unfold E3Step; simp only [mul_smul_comm, ← Matrix.mul_assoc, proj3Opt_mul_self]
            rw [Matrix.mul_assoc, hL]
      _ = proj3Opt n J2 (a + k + 1) := E3Step_conjTranspose_mul hmid hb

lemma E3Up_comm_S123 (n J2 a k : ℕ) :
    E3Up n J2 a k * (S123 n).x = (S123 n).x * E3Up n J2 a k ∧
    E3Up n J2 a k * (S123 n).y = (S123 n).y * E3Up n J2 a k ∧
    E3Up n J2 a k * (S123 n).z = (S123 n).z * E3Up n J2 a k := by
  induction k with
  | zero =>
    unfold E3Up
    obtain ⟨hx, hy, hz⟩ := comm_S123_xyz_proj3Opt n J2 a
    exact ⟨hx.symm, hy.symm, hz.symm⟩
  | succ k ih =>
    obtain ⟨hx1, hy1, hz1⟩ := ih
    obtain ⟨hx2, hy2, hz2⟩ := E3Step_comm_S123 n J2 (a + k)
    unfold E3Up
    refine ⟨?_, ?_, ?_⟩
    · rw [Matrix.mul_assoc, hx2, ← Matrix.mul_assoc, hx1, Matrix.mul_assoc]
    · rw [Matrix.mul_assoc, hy2, ← Matrix.mul_assoc, hy1, Matrix.mul_assoc]
    · rw [Matrix.mul_assoc, hz2, ← Matrix.mul_assoc, hz1, Matrix.mul_assoc]

lemma E3_diag (n J2 a : ℕ) : E3 n J2 a a = proj3Opt n J2 a := by
  unfold E3; simp [E3Up]

lemma E3_conjTranspose (n J2 a b : ℕ) : (E3 n J2 a b)ᴴ = E3 n J2 b a := by
  unfold E3
  by_cases h : a < b
  · rw [if_pos h.le, if_neg (not_le_of_gt h)]
  · by_cases heq : a = b
    · subst heq; simp [E3Up, proj3Opt_conjTranspose]
    · have hlt : b < a := by omega
      rw [if_neg (not_le_of_gt hlt), if_pos hlt.le, Matrix.conjTranspose_conjTranspose]

lemma E3_left_proj (n J2 a b : ℕ) : proj3Opt n J2 a * E3 n J2 a b = E3 n J2 a b := by
  unfold E3; split_ifs with h
  · exact E3Up_left_proj n J2 a (b - a)
  · have h1 := congrArg Matrix.conjTranspose (E3Up_right_proj n J2 b (a - b))
    rw [Matrix.conjTranspose_mul, proj3Opt_conjTranspose, Nat.add_sub_of_le (by omega)] at h1
    exact h1

lemma E3_right_proj (n J2 a b : ℕ) : E3 n J2 a b * proj3Opt n J2 b = E3 n J2 a b := by
  have h := congrArg Matrix.conjTranspose (E3_left_proj n J2 b a)
  simpa [Matrix.conjTranspose_mul, proj3Opt_conjTranspose, E3_conjTranspose] using h

lemma E3_comm_S123 (n J2 a b : ℕ) :
    E3 n J2 a b * (S123 n).x = (S123 n).x * E3 n J2 a b ∧
    E3 n J2 a b * (S123 n).y = (S123 n).y * E3 n J2 a b ∧
    E3 n J2 a b * (S123 n).z = (S123 n).z * E3 n J2 a b := by
  unfold E3; split_ifs with h
  · exact E3Up_comm_S123 n J2 a (b - a)
  · obtain ⟨hx, hy, hz⟩ := E3Up_comm_S123 n J2 b (a - b)
    refine ⟨?_, ?_, ?_⟩
    · have h1 := congrArg Matrix.conjTranspose hx
      simpa [Matrix.conjTranspose_mul, S123_x_conjTranspose] using h1.symm
    · have h1 := congrArg Matrix.conjTranspose hy
      simpa [Matrix.conjTranspose_mul, S123_y_conjTranspose] using h1.symm
    · have h1 := congrArg Matrix.conjTranspose hz
      simpa [Matrix.conjTranspose_mul, S123_z_conjTranspose] using h1.symm

/-- Matrix-unit multiplication: `E3 n J2 a b * E3 n J2 c d = if b = c then E3 n J2 a d else 0`
for all valid `(J2, a), (J2, b), (J2, c), (J2, d)`. -/
lemma E3_mul_E3 {n J2 a b c d : ℕ}
    (ha : IsValidPair3 n J2 a) (hb : IsValidPair3 n J2 b)
    (hc : IsValidPair3 n J2 c) (hd : IsValidPair3 n J2 d) :
    E3 n J2 a b * E3 n J2 c d = if b = c then E3 n J2 a d else 0 := by
  by_cases hbc : b = c
  · subst hbc
    rw [if_pos rfl]
    -- All 6 orderings of `(a, b, d)` reduce immediately to `E3Up_add`, `E3Up_mul_conjTranspose`,
    -- `E3Up_conjTranspose_mul`, and `E3_conjTranspose`!
    by_cases hab : a ≤ b
    · by_cases hbd : b ≤ d
      · -- `a ≤ b ≤ d`
        unfold E3
        rw [if_pos hab, if_pos hbd, if_pos (le_trans hab hbd)]
        have hsub : d - a = (b - a) + (d - b) := by omega
        rw [hsub, E3Up_add, Nat.add_sub_of_le hab]
      · -- `a ≤ b`, `d < b`
        have hdb : d < b := by omega
        by_cases had : a ≤ d
        · -- `a ≤ d < b`
          unfold E3
          rw [if_pos hab, if_neg (not_le_of_gt hdb), if_pos had]
          have hsub : b - a = (d - a) + (b - d) := by omega
          rw [hsub, E3Up_add, Nat.add_sub_of_le had, Matrix.mul_assoc,
            E3Up_mul_conjTranspose hd (by rwa [Nat.add_sub_of_le hdb.le])]
          have hR := E3Up_right_proj n J2 a (d - a)
          rwa [Nat.add_sub_of_le had] at hR
        · -- `d < a ≤ b`
          have hda : d < a := by omega
          unfold E3
          rw [if_pos hab, if_neg (not_le_of_gt hdb), if_neg (not_le_of_gt hda)]
          have hsub : b - d = (a - d) + (b - a) := by omega
          rw [hsub, E3Up_add, Nat.add_sub_of_le hda.le, Matrix.conjTranspose_mul,
            ← Matrix.mul_assoc, E3Up_mul_conjTranspose ha (by rwa [Nat.add_sub_of_le hab])]
          have hL := congrArg Matrix.conjTranspose (E3Up_right_proj n J2 d (a - d))
          rw [Matrix.conjTranspose_mul, proj3Opt_conjTranspose, Nat.add_sub_of_le hda.le] at hL
          exact hL
    · -- `b < a`
      have hba : b < a := by omega
      by_cases hbd : b ≤ d
      · by_cases had : a ≤ d
        · -- `b < a ≤ d`
          unfold E3
          rw [if_neg (not_le_of_gt hba), if_pos hbd, if_pos had]
          have hsub : d - b = (a - b) + (d - a) := by omega
          rw [hsub, E3Up_add, Nat.add_sub_of_le hba.le, ← Matrix.mul_assoc,
            E3Up_conjTranspose_mul hb (by rwa [Nat.add_sub_of_le hba.le]),
            Nat.add_sub_of_le hba.le, E3Up_left_proj]
        · -- `b ≤ d < a`
          have hda : d < a := by omega
          unfold E3
          rw [if_neg (not_le_of_gt hba), if_pos hbd, if_neg (not_le_of_gt hda)]
          have hsub : a - b = (d - b) + (a - d) := by omega
          rw [hsub, E3Up_add, Nat.add_sub_of_le hbd, Matrix.conjTranspose_mul,
            Matrix.mul_assoc, E3Up_conjTranspose_mul hb (by rwa [Nat.add_sub_of_le hbd]),
            Nat.add_sub_of_le hbd]
          have hR := congrArg Matrix.conjTranspose (E3Up_left_proj n J2 d (a - d))
          rw [Matrix.conjTranspose_mul, proj3Opt_conjTranspose] at hR
          exact hR
      · -- `d < b < a`
        have hdb : d < b := by omega
        unfold E3
        rw [if_neg (not_le_of_gt hba), if_neg (not_le_of_gt hdb), if_neg (not_le_of_gt (lt_trans hdb hba))]
        have hsub : a - d = (b - d) + (a - b) := by omega
        rw [hsub, E3Up_add, Nat.add_sub_of_le hdb.le, Matrix.conjTranspose_mul]
  · rw [if_neg hbc]
    calc E3 n J2 a b * E3 n J2 c d
        = (E3 n J2 a b * proj3Opt n J2 b) * (proj3Opt n J2 c * E3 n J2 c d) := by
            rw [E3_right_proj, E3_left_proj]
      _ = E3 n J2 a b * (proj3Opt n J2 b * proj3Opt n J2 c) * E3 n J2 c d := by
            simp only [Matrix.mul_assoc]
      _ = 0 := by rw [proj3Opt_mul_proj3Opt]; simp [hbc]

lemma E3_trace {n J2 a b : ℕ} (ha : IsValidPair3 n J2 a) (hb : IsValidPair3 n J2 b) :
    (E3 n J2 a b).trace = if a = b then ((J2 + 1 : ℕ) : ℂ) else 0 := by
  by_cases hab : a = b
  · subst hab; rw [if_pos rfl, E3_diag, proj3Opt_trace ha]
  · rw [if_neg hab]
    calc (E3 n J2 a b).trace
        = (proj3Opt n J2 a * E3 n J2 a b * proj3Opt n J2 b).trace := by
            rw [E3_left_proj, E3_right_proj]
      _ = (proj3Opt n J2 b * proj3Opt n J2 a * E3 n J2 a b).trace := by
            rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
      _ = 0 := by rw [proj3Opt_mul_proj3Opt]; simp [Ne.symm hab]

/-- Full Schur expansion in the `E3` matrix-unit basis: any matrix `M` commuting with `S123.{x,y,z}`
satisfies `Π_{J,a} M Π_{J,b} = (Tr(E3 b a * M) / (J2 + 1)) • E3 a b`. -/
lemma schur_E3 {n J2 a b : ℕ} {M : Matrix (Idx3 n) (Idx3 n) ℂ}
    (ha : IsValidPair3 n J2 a) (hb : IsValidPair3 n J2 b)
    (hMx : M * (S123 n).x = (S123 n).x * M)
    (hMy : M * (S123 n).y = (S123 n).y * M)
    (hMz : M * (S123 n).z = (S123 n).z * M) :
    proj3Opt n J2 a * M * proj3Opt n J2 b =
    ((E3 n J2 b a * M).trace / ((J2 + 1 : ℕ) : ℂ)) • E3 n J2 a b := by
  let N := E3 n J2 b a * M
  obtain ⟨hEx, hEy, hEz⟩ := E3_comm_S123 n J2 b a
  have hNx : N * (S123 n).x = (S123 n).x * N := by
    dsimp only [N]; rw [Matrix.mul_assoc, hMx, ← Matrix.mul_assoc, hEx, Matrix.mul_assoc]
  have hNy : N * (S123 n).y = (S123 n).y * N := by
    dsimp only [N]; rw [Matrix.mul_assoc, hMy, ← Matrix.mul_assoc, hEy, Matrix.mul_assoc]
  have hNz : N * (S123 n).z = (S123 n).z * N := by
    dsimp only [N]; rw [Matrix.mul_assoc, hMz, ← Matrix.mul_assoc, hEz, Matrix.mul_assoc]
  have hsch := schur_proj3Opt (n := n) (J2 := J2) (a := b) hNx hNy hNz
  have hleft := congrArg (fun X => E3 n J2 a b * X) hsch
  dsimp only [N] at hleft
  have hL : E3 n J2 a b * (proj3Opt n J2 b * (E3 n J2 b a * M) * proj3Opt n J2 b) =
      proj3Opt n J2 a * M * proj3Opt n J2 b := by
    calc E3 n J2 a b * (proj3Opt n J2 b * (E3 n J2 b a * M) * proj3Opt n J2 b)
        = (E3 n J2 a b * proj3Opt n J2 b) * E3 n J2 b a * M * proj3Opt n J2 b := by
            simp only [Matrix.mul_assoc]
      _ = (E3 n J2 a b * E3 n J2 b a) * M * proj3Opt n J2 b := by rw [E3_right_proj]
      _ = proj3Opt n J2 a * M * proj3Opt n J2 b := by rw [E3_mul_E3 ha hb hb ha, if_pos rfl, E3_diag]
  have htr : (proj3Opt n J2 b * (E3 n J2 b a * M)).trace = (E3 n J2 b a * M).trace := by
    rw [← Matrix.mul_assoc, E3_left_proj]
  rw [hL, htr, mul_smul_comm, E3_right_proj] at hleft
  exact hleft

/-- Exact `S₂₃²` matrix elements in the `E3` basis. -/
noncomputable def S23OrthEntry (n J2 a b : ℕ) : ℂ :=
  if a = b then diagS23 n J2 a
  else if b = a + 1 then (-(Real.sqrt (betaSqR n J2 a)) : ℂ)
  else if a = b + 1 then (-(Real.sqrt (betaSqR n J2 b)) : ℂ)
  else 0

lemma proj3Opt_S23_proj3Opt_eq_E3 {n J2 a b : ℕ}
    (ha : IsValidPair3 n J2 a) (hb : IsValidPair3 n J2 b) :
    proj3Opt n J2 a * (S23 n).casimir * proj3Opt n J2 b =
    S23OrthEntry n J2 a b • E3 n J2 a b := by
  unfold S23OrthEntry
  by_cases hab : a = b
  · subst hab; rw [if_pos rfl, E3_diag]; exact proj3Opt_S23_proj3Opt_diag n J2 a
  · rw [if_neg hab]
    by_cases h1 : b = a + 1
    · subst h1; rw [if_pos rfl]
      have hpos := betaSqR_pos ha hb
      have hne : Real.sqrt (betaSqR n J2 a) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      have hE : E3 n J2 a (a + 1) = E3Step n J2 a := by
        unfold E3; rw [if_pos (Nat.le_succ a), Nat.add_sub_cancel_left]
        change proj3Opt n J2 a * E3Step n J2 (a + 0) = E3Step n J2 a
        rw [Nat.add_zero a]; unfold E3Step
        rw [mul_smul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, proj3Opt_mul_self]
      rw [hE]; unfold E3Step; rw [smul_smul]
      have hsc : (-(Real.sqrt (betaSqR n J2 a)) : ℂ) *
          ((-(1 / Real.sqrt (betaSqR n J2 a)) : ℝ) : ℂ) = 1 := by
        have hr : (-(Real.sqrt (betaSqR n J2 a))) * (-(1 / Real.sqrt (betaSqR n J2 a))) = 1 := by
          field_simp [hne]
        have hcast : (-(Real.sqrt (betaSqR n J2 a)) : ℂ) *
            ((-(1 / Real.sqrt (betaSqR n J2 a)) : ℝ) : ℂ) =
            (((-(Real.sqrt (betaSqR n J2 a))) * (-(1 / Real.sqrt (betaSqR n J2 a))) : ℝ) : ℂ) := by
          push_cast; rfl
        rw [hcast, hr, Complex.ofReal_one]
      rw [hsc, one_smul]
    · rw [if_neg h1]
      by_cases h2 : a = b + 1
      · subst h2; rw [if_pos rfl]
        have hpos := betaSqR_pos hb ha
        have hne : Real.sqrt (betaSqR n J2 b) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
        have hE : E3 n J2 (b + 1) b = (E3Step n J2 b)ᴴ := by
          rw [← E3_conjTranspose]
          have : E3 n J2 b (b + 1) = E3Step n J2 b := by
            unfold E3; rw [if_pos (Nat.le_succ b), Nat.add_sub_cancel_left]
            change proj3Opt n J2 b * E3Step n J2 (b + 0) = E3Step n J2 b
            rw [Nat.add_zero b]; unfold E3Step
            rw [mul_smul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, proj3Opt_mul_self]
          rw [this]
        rw [hE]; unfold E3Step
        rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          proj3Opt_conjTranspose, proj3Opt_conjTranspose, S23_casimir_conjTranspose,
          Complex.star_def, Complex.conj_ofReal, smul_smul, ← Matrix.mul_assoc]
        have hsc : (-(Real.sqrt (betaSqR n J2 b)) : ℂ) *
            ((-(1 / Real.sqrt (betaSqR n J2 b)) : ℝ) : ℂ) = 1 := by
          have hr : (-(Real.sqrt (betaSqR n J2 b))) * (-(1 / Real.sqrt (betaSqR n J2 b))) = 1 := by
            field_simp [hne]
          have hcast : (-(Real.sqrt (betaSqR n J2 b)) : ℂ) *
              ((-(1 / Real.sqrt (betaSqR n J2 b)) : ℝ) : ℂ) =
              (((-(Real.sqrt (betaSqR n J2 b))) * (-(1 / Real.sqrt (betaSqR n J2 b))) : ℝ) : ℂ) := by
            push_cast; rfl
          rw [hcast, hr, Complex.ofReal_one]
        rw [hsc, one_smul]
      · rw [if_neg h2, zero_smul]
        exact proj3Opt_S23_proj3Opt_eq_zero_of_abs_ge_two n J2 a b (by omega)

/-! ### Abstract Uniqueness Theorem for `SWAP₂₃` in the `E3` Basis -/

/-- **Uniqueness of `R` from commutation with an irreducible tridiagonal `S23` and conjugation of
a distinct-diagonal `D12` to `S13 = c • 1 - D12 - S23`**:
If `R_true` satisfies `R_true^2 = 1`, `R_true * S23 = S23 * R_true`, `R_true * D12 = S13 * R_true`,
and ANY matrix `R` satisfies `R * S23 = S23 * R`, `R * D12 = S13 * R`, and
`((S23 + 1) * R).trace = ((S23 + 1) * R_true).trace ≠ 0`, then `R = R_true`! -/
theorem mat_unique_of_comm_tridiag {m : ℕ}
    (D12 S23 R R_true : Matrix (Fin m) (Fin m) ℂ) (cJ : ℂ)
    (hD12_diag : ∀ i j : Fin m, i ≠ j → D12 i j = 0)
    (hD12_inj : ∀ i j : Fin m, i ≠ j → D12 i i ≠ D12 j j)
    (hS23_off_ne : ∀ i : Fin m, ∀ hi : i.1 + 1 < m, S23 i ⟨i.1 + 1, hi⟩ ≠ 0)
    (hRt_sq : R_true * R_true = 1)
    (hRt_S23 : R_true * S23 = S23 * R_true)
    (hRt_D12 : R_true * D12 = (cJ • 1 - D12 - S23) * R_true)
    (hR_S23 : R * S23 = S23 * R)
    (hR_D12 : R * D12 = (cJ • 1 - D12 - S23) * R)
    (hTr_eq : ((S23 + 1) * R).trace = ((S23 + 1) * R_true).trace)
    (hTr_ne : ((S23 + 1) * R_true).trace ≠ 0) :
    R = R_true := by
  let S13 := cJ • (1 : Matrix (Fin m) (Fin m) ℂ) - D12 - S23
  let M := R * R_true
  have hRt_S13 : R_true * S13 = D12 * R_true := by
    calc R_true * S13
        = R_true * S13 * (R_true * R_true) := by rw [hRt_sq, Matrix.mul_one]
      _ = R_true * (S13 * R_true) * R_true := by simp only [Matrix.mul_assoc]
      _ = R_true * (R_true * D12) * R_true := by rw [← hRt_D12]
      _ = (R_true * R_true) * D12 * R_true := by simp only [Matrix.mul_assoc]
      _ = D12 * R_true := by rw [hRt_sq, Matrix.one_mul]
  have hM_S23 : M * S23 = S23 * M := by
    dsimp only [M]; rw [Matrix.mul_assoc, hRt_S23, ← Matrix.mul_assoc, hR_S23, Matrix.mul_assoc]
  have hM_S13 : M * S13 = S13 * M := by
    dsimp only [M]; rw [Matrix.mul_assoc, hRt_S13, ← Matrix.mul_assoc, hR_D12, Matrix.mul_assoc]
  have hM_D12 : M * D12 = D12 * M := by
    have hD : D12 = cJ • (1 : Matrix (Fin m) (Fin m) ℂ) - S13 - S23 := by dsimp only [S13]; abel
    rw [hD]
    simp only [Matrix.mul_sub, Matrix.sub_mul, mul_smul_comm, smul_mul_assoc, Matrix.mul_one,
      Matrix.one_mul, hM_S13, hM_S23]
  -- `M` commutes with distinct-diagonal `D12`, so `M` is diagonal!
  have hM_diag : ∀ i j : Fin m, i ≠ j → M i j = 0 := by
    intro i j hij
    have h := congrFun (congrFun hM_D12 i) j
    simp only [Matrix.mul_apply] at h
    rw [Finset.sum_eq_single j, Finset.sum_eq_single i] at h
    · have hsub : (D12 j j - D12 i i) * M i j = 0 := by linear_combination h
      exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (hD12_inj j i hij.symm))
    · intro k _ hki; rw [hD12_diag i k hki.symm, zero_mul]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro k _ hkj; rw [hD12_diag k j hkj, mul_zero]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  -- `M` is diagonal and commutes with `S23` having nonzero superdiagonal, so `M i i = M (i+1) (i+1)`!
  have hM_step : ∀ (k : ℕ) (hk : k + 1 < m), M ⟨k, by omega⟩ ⟨k, by omega⟩ = M ⟨k + 1, hk⟩ ⟨k + 1, hk⟩ := by
    intro k hk
    let i : Fin m := ⟨k, by omega⟩
    let j : Fin m := ⟨k + 1, hk⟩
    have h := congrFun (congrFun hM_S23 i) j
    simp only [Matrix.mul_apply] at h
    rw [Finset.sum_eq_single i, Finset.sum_eq_single j] at h
    · have hsub : (M i i - M j j) * S23 i j = 0 := by linear_combination h
      exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right (hS23_off_ne i hk))
    · intro l _ hlj; rw [hM_diag l j hlj, mul_zero]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro l _ hli; rw [hM_diag i l hli.symm, zero_mul]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · ext i; exact Fin.elim0 i
  · let c : ℂ := M ⟨0, hmpos⟩ ⟨0, hmpos⟩
    have hM_all : ∀ k : ℕ, ∀ hk : k < m, M ⟨k, hk⟩ ⟨k, hk⟩ = c := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih => intro hk; rw [← hM_step k hk]; exact ih (by omega)
    have hM_eq : M = c • (1 : Matrix (Fin m) (Fin m) ℂ) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [hM_all i.1 i.2]
      · simp [hM_diag i j hij, hij]
    have hR_eq : R = c • R_true := by
      calc R = R * (R_true * R_true) := by rw [hRt_sq, Matrix.mul_one]
        _ = M * R_true := by simp only [M, Matrix.mul_assoc]
        _ = c • R_true := by rw [hM_eq, smul_mul_assoc, Matrix.one_mul]
    have hc1 : c = 1 := by
      rw [hR_eq, mul_smul_comm, Matrix.trace_smul, smul_eq_mul] at hTr_eq
      have : (c - 1) * ((S23 + 1) * R_true).trace = 0 := by linear_combination hTr_eq
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hTr_ne)
    rw [hR_eq, hc1, one_smul]

end PIQEC.Lower.ThreeCopy

