import PIQEC.Lower.TwoCopyProjectors
import PIQEC.Lower.ThreeCopy.RacahAlgebra

/-!
# Three-Copy Coupled Basis and Spectral Projectors `Π3 n J2 a`

Constructs the 3-copy Hilbert space `Idx3 n := TwoCopyIdx n × Fin (n + 1)` (`dim = (n + 1)³`),
the three mutually commuting `su(2)` triples `T1, T2, T3` (with total spin `S12 = T1 + T2`,
`S23 = T2 + T3`, `S123 = T1 + T2 + T3`), the swap operators `swap12, swap23, swap13`,
the explicit coupled highest-weight and ladder basis `ladderVec3 n J2 a r`, the spectral
projectors `Π3 n J2 a`, and Schur's lemma on `range(Π3 n J2 a)`.
-/

namespace PIQEC.Lower.ThreeCopy

open Matrix PIQEC.Lower

/-- General Kronecker product of two square matrices on possibly different index types. -/
def kron2 {ι₁ ι₂ : Type*} (A : Matrix ι₁ ι₁ ℂ) (B : Matrix ι₂ ι₂ ℂ) :
    Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ :=
  Matrix.of fun p q => A p.1 q.1 * B p.2 q.2

lemma kron2_mul {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (A C : Matrix ι₁ ι₁ ℂ) (B D : Matrix ι₂ ι₂ ℂ) :
    kron2 A B * kron2 C D = kron2 (A * C) (B * D) := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  simp only [Matrix.mul_apply, kron2, Matrix.of_apply, Fintype.sum_prod_type]
  calc ∑ x : ι₁, ∑ y : ι₂, A i1 x * B i2 y * (C x j1 * D y j2)
      = ∑ x : ι₁, (A i1 x * C x j1) * ∑ y : ι₂, B i2 y * D y j2 := by
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun y _ => by ring)
    _ = (∑ x : ι₁, A i1 x * C x j1) * ∑ y : ι₂, B i2 y * D y j2 := by
          rw [← Finset.sum_mul]

lemma kron2_one {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂] :
    kron2 (1 : Matrix ι₁ ι₁ ℂ) (1 : Matrix ι₂ ι₂ ℂ) = 1 := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  by_cases h1 : i1 = j1 <;> by_cases h2 : i2 = j2 <;>
    simp [kron2, Matrix.one_apply, h1, h2]

lemma kron2_conjTranspose {ι₁ ι₂ : Type*} (A : Matrix ι₁ ι₁ ℂ) (B : Matrix ι₂ ι₂ ℂ) :
    (kron2 A B)ᴴ = kron2 Aᴴ Bᴴ := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  simp [kron2, Matrix.conjTranspose_apply, mul_comm]

lemma kron2_add_left {ι₁ ι₂ : Type*} (A C : Matrix ι₁ ι₁ ℂ) (B : Matrix ι₂ ι₂ ℂ) :
    kron2 (A + C) B = kron2 A B + kron2 C B := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩; simp [kron2, add_mul]

lemma kron2_add_right {ι₁ ι₂ : Type*} (A : Matrix ι₁ ι₁ ℂ) (B D : Matrix ι₂ ι₂ ℂ) :
    kron2 A (B + D) = kron2 A B + kron2 A D := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩; simp [kron2, mul_add]

lemma kron2_sub_left {ι₁ ι₂ : Type*} (A C : Matrix ι₁ ι₁ ℂ) (B : Matrix ι₂ ι₂ ℂ) :
    kron2 (A - C) B = kron2 A B - kron2 C B := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩; simp [kron2, sub_mul]

lemma kron2_sub_right {ι₁ ι₂ : Type*} (A : Matrix ι₁ ι₁ ℂ) (B D : Matrix ι₂ ι₂ ℂ) :
    kron2 A (B - D) = kron2 A B - kron2 A D := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩; simp [kron2, mul_sub]

lemma kron2_smul_left {ι₁ ι₂ : Type*} (c : ℂ) (A : Matrix ι₁ ι₁ ℂ) (B : Matrix ι₂ ι₂ ℂ) :
    kron2 (c • A) B = c • kron2 A B := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩; simp [kron2, mul_assoc]

lemma kron2_smul_right {ι₁ ι₂ : Type*} (c : ℂ) (A : Matrix ι₁ ι₁ ℂ) (B : Matrix ι₂ ι₂ ℂ) :
    kron2 A (c • B) = c • kron2 A B := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩; simp [kron2]; ring

lemma kron2_trace {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (A : Matrix ι₁ ι₁ ℂ) (B : Matrix ι₂ ι₂ ℂ) :
    (kron2 A B).trace = A.trace * B.trace := by
  simp only [Matrix.trace, Matrix.diag, kron2, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl (fun x _ => (Finset.mul_sum _ _ _).symm)

lemma kron2_mulVec {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (A : Matrix ι₁ ι₁ ℂ) (B : Matrix ι₂ ι₂ ℂ) (u : ι₁ → ℂ) (v : ι₂ → ℂ) :
    (kron2 A B).mulVec (fun p => u p.1 * v p.2) = fun p => (A.mulVec u p.1) * (B.mulVec v p.2) := by
  funext ⟨i1, i2⟩
  simp only [Matrix.mulVec, dotProduct, kron2, Matrix.of_apply, Fintype.sum_prod_type]
  calc ∑ x : ι₁, ∑ y : ι₂, A i1 x * B i2 y * (u x * v y)
      = ∑ x : ι₁, (A i1 x * u x) * ∑ y : ι₂, B i2 y * v y := by
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun y _ => by ring)
    _ = (∑ x : ι₁, A i1 x * u x) * ∑ y : ι₂, B i2 y * v y := by rw [← Finset.sum_mul]

/-- Three-copy Dicke index space `((u, v), w) ∈ (Fin (n+1) × Fin (n+1)) × Fin (n+1)`. -/
abbrev Idx3 (n : ℕ) := TwoCopyIdx n × Fin (n + 1)

/-- Single-copy `su(2)` triple on `Fin (n + 1)`. -/
noncomputable def dickeTriple (n : ℕ) : Su2Triple (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) where
  x := dickeJx n
  y := dickeJy n
  z := dickeJz n
  comm_xy := comm_dickeJx_dickeJy n
  comm_yz := comm_dickeJy_dickeJz n
  comm_zx := comm_dickeJz_dickeJx n

lemma dickeTriple_casimir (n : ℕ) :
    (dickeTriple n).casimir = (((n * (n + 2) : ℕ) : ℂ) / 4) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :=
  dickeJ_casimir n

/-- Copy-1, copy-2, copy-3 `su(2)` triples on `Idx3 n`. -/
noncomputable def T1 (n : ℕ) : Su2Triple (Matrix (Idx3 n) (Idx3 n) ℂ) where
  x := kron2 (J1x n) 1
  y := kron2 (J1y n) 1
  z := kron2 (J1z n) 1
  comm_xy := by
    simp only [kron2_mul, J1x, J1y, J1z, kron_mul, Matrix.mul_one, ← kron_sub_left, ← kron2_sub_left,
      comm_dickeJx_dickeJy, kron_smul_left, kron2_smul_left]
  comm_yz := by
    simp only [kron2_mul, J1x, J1y, J1z, kron_mul, Matrix.mul_one, ← kron_sub_left, ← kron2_sub_left,
      comm_dickeJy_dickeJz, kron_smul_left, kron2_smul_left]
  comm_zx := by
    simp only [kron2_mul, J1x, J1y, J1z, kron_mul, Matrix.mul_one, ← kron_sub_left, ← kron2_sub_left,
      comm_dickeJz_dickeJx, kron_smul_left, kron2_smul_left]

noncomputable def T2 (n : ℕ) : Su2Triple (Matrix (Idx3 n) (Idx3 n) ℂ) where
  x := kron2 (Kx n) 1
  y := kron2 (Ky n) 1
  z := kron2 (Kz n) 1
  comm_xy := by
    simp only [kron2_mul, Kx, Ky, Kz, kron_mul, Matrix.mul_one, ← kron_sub_right, ← kron2_sub_left,
      comm_dickeJx_dickeJy, kron_smul_right, kron2_smul_left]
  comm_yz := by
    simp only [kron2_mul, Kx, Ky, Kz, kron_mul, Matrix.mul_one, ← kron_sub_right, ← kron2_sub_left,
      comm_dickeJy_dickeJz, kron_smul_right, kron2_smul_left]
  comm_zx := by
    simp only [kron2_mul, Kx, Ky, Kz, kron_mul, Matrix.mul_one, ← kron_sub_right, ← kron2_sub_left,
      comm_dickeJz_dickeJx, kron_smul_right, kron2_smul_left]

noncomputable def T3 (n : ℕ) : Su2Triple (Matrix (Idx3 n) (Idx3 n) ℂ) where
  x := kron2 1 (dickeJx n)
  y := kron2 1 (dickeJy n)
  z := kron2 1 (dickeJz n)
  comm_xy := by
    simp only [kron2_mul, Matrix.mul_one, ← kron2_sub_right, comm_dickeJx_dickeJy, kron2_smul_right]
  comm_yz := by
    simp only [kron2_mul, Matrix.mul_one, ← kron2_sub_right, comm_dickeJy_dickeJz, kron2_smul_right]
  comm_zx := by
    simp only [kron2_mul, Matrix.mul_one, ← kron2_sub_right, comm_dickeJz_dickeJx, kron2_smul_right]

lemma comm_T1_T2 (n : ℕ) : (T1 n).Commutes (T2 n) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [T1, T2, J1x, J1y, J1z, Kx, Ky, Kz, kron2_mul, comm_J1_K]

lemma comm_T1_T3 (n : ℕ) : (T1 n).Commutes (T3 n) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [T1, T3, kron2_mul]

lemma comm_T2_T3 (n : ℕ) : (T2 n).Commutes (T3 n) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [T2, T3, kron2_mul]

lemma T1_casimir (n : ℕ) :
    (T1 n).casimir = (((n * (n + 2) : ℕ) : ℂ) / 4) • (1 : Matrix (Idx3 n) (Idx3 n) ℂ) := by
  unfold Su2Triple.casimir T1 J1x J1y J1z
  simp only [kron2_mul, kron_mul, Matrix.mul_one, ← kron_add_left, ← kron2_add_left,
    dickeJ_casimir, kron_smul_left, kron_one, kron2_smul_left, kron2_one]

lemma T2_casimir (n : ℕ) :
    (T2 n).casimir = (((n * (n + 2) : ℕ) : ℂ) / 4) • (1 : Matrix (Idx3 n) (Idx3 n) ℂ) := by
  unfold Su2Triple.casimir T2 Kx Ky Kz
  simp only [kron2_mul, kron_mul, Matrix.mul_one, ← kron_add_right, ← kron2_add_left,
    dickeJ_casimir, kron_smul_right, kron_one, kron2_smul_left, kron2_one]

lemma T3_casimir (n : ℕ) :
    (T3 n).casimir = (((n * (n + 2) : ℕ) : ℂ) / 4) • (1 : Matrix (Idx3 n) (Idx3 n) ℂ) := by
  unfold Su2Triple.casimir T3
  simp only [kron2_mul, Matrix.mul_one, ← kron2_add_right, dickeJ_casimir, kron2_smul_right, kron2_one]

/-- Combined `su(2)` triples `S12 = T1 + T2`, `S23 = T2 + T3`, `S123 = T1 + T2 + T3`. -/
noncomputable def S12 (n : ℕ) : Su2Triple (Matrix (Idx3 n) (Idx3 n) ℂ) :=
  (T1 n).add (T2 n) (comm_T1_T2 n)

noncomputable def S23 (n : ℕ) : Su2Triple (Matrix (Idx3 n) (Idx3 n) ℂ) :=
  (T2 n).add (T3 n) (comm_T2_T3 n)

noncomputable def S123 (n : ℕ) : Su2Triple (Matrix (Idx3 n) (Idx3 n) ℂ) :=
  (S12 n).add (T3 n) ((comm_T1_T2 n).add_left (comm_T1_T3 n) (comm_T2_T3 n))

lemma S12_casimir_eq (n : ℕ) : (S12 n).casimir = kron2 (casimirS2 n) 1 := by
  unfold Su2Triple.casimir S12 Su2Triple.add T1 T2 casimirS2 Sx Sy Sz
  simp only [← kron2_add_left, kron2_mul, Matrix.mul_one]

/-- Total 3-copy ladder operators `S123p`, `S123m`, `S123z`. -/
noncomputable def S123p (n : ℕ) : Matrix (Idx3 n) (Idx3 n) ℂ :=
  kron2 (Sp n) 1 + kron2 1 (dickeJp n)

noncomputable def S123m (n : ℕ) : Matrix (Idx3 n) (Idx3 n) ℂ :=
  kron2 (Sm n) 1 + kron2 1 (dickeJm n)

lemma S123p_conjTranspose (n : ℕ) : (S123p n)ᴴ = S123m n := by
  unfold S123p S123m
  simp only [Matrix.conjTranspose_add, kron2_conjTranspose, Matrix.conjTranspose_one,
    Sp_conjTranspose, dickeJp_conjTranspose]

lemma S123m_conjTranspose (n : ℕ) : (S123m n)ᴴ = S123p n := by
  rw [← S123p_conjTranspose, Matrix.conjTranspose_conjTranspose]

lemma S123_x_eq (n : ℕ) : (S123 n).x = ((1 : ℂ) / 2) • (S123p n + S123m n) := by
  change kron2 (J1x n) 1 + kron2 (Kx n) 1 + kron2 1 (dickeJx n) = _
  rw [← kron2_add_left]
  change kron2 (Sx n) 1 + kron2 1 (dickeJx n) = _
  rw [Sx_eq_Sp_Sm, dickeJx]
  unfold S123p S123m
  simp only [kron2_smul_left, kron2_smul_right, kron2_add_left, kron2_add_right, smul_add]
  have hre : ∀ (a b c d : Matrix (Idx3 n) (Idx3 n) ℂ), (a + b) + (c + d) = (a + c) + (b + d) := by
    intro a b c d; abel
  exact hre _ _ _ _

lemma S123_y_eq (n : ℕ) : (S123 n).y = (-Complex.I / 2) • (S123p n - S123m n) := by
  change kron2 (J1y n) 1 + kron2 (Ky n) 1 + kron2 1 (dickeJy n) = _
  rw [← kron2_add_left]
  change kron2 (Sy n) 1 + kron2 1 (dickeJy n) = _
  rw [Sy_eq_Sp_Sm, dickeJy]
  unfold S123p S123m
  simp only [kron2_smul_left, kron2_smul_right, kron2_sub_left, kron2_sub_right, smul_sub, smul_add]
  have hre : ∀ (a b c d : Matrix (Idx3 n) (Idx3 n) ℂ), (a - b) + (c - d) = (a + c) - (b + d) := by
    intro a b c d; abel
  exact hre _ _ _ _

lemma S123_z_eq (n : ℕ) : (S123 n).z = kron2 (Sz n) 1 + kron2 1 (dickeJz n) := by
  change kron2 (J1z n) 1 + kron2 (Kz n) 1 + kron2 1 (dickeJz n) = _
  rw [← kron2_add_left]; rfl

lemma S123_x_conjTranspose (n : ℕ) : ((S123 n).x)ᴴ = (S123 n).x := by
  rw [S123_x_eq, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, S123p_conjTranspose,
    S123m_conjTranspose, add_comm]; simp

lemma S123_y_conjTranspose (n : ℕ) : ((S123 n).y)ᴴ = (S123 n).y := by
  rw [S123_y_eq, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, S123p_conjTranspose,
    S123m_conjTranspose]
  have hstar : star (-Complex.I / 2) = Complex.I / 2 := by simp
  rw [hstar, show Complex.I / 2 = -(-Complex.I / 2) by ring, neg_smul, ← smul_neg, neg_sub]

lemma S123_z_conjTranspose (n : ℕ) : ((S123 n).z)ᴴ = (S123 n).z := by
  rw [S123_z_eq]
  simp only [Matrix.conjTranspose_add, kron2_conjTranspose, Matrix.conjTranspose_one,
    Sz_conjTranspose, dickeJz_conjTranspose]

lemma S123_casimir_conjTranspose (n : ℕ) : ((S123 n).casimir)ᴴ = (S123 n).casimir := by
  unfold Su2Triple.casimir
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
    S123_x_conjTranspose, S123_y_conjTranspose, S123_z_conjTranspose]

lemma S23_casimir_conjTranspose (n : ℕ) : ((S23 n).casimir)ᴴ = (S23 n).casimir := by
  have hx : ((S23 n).x)ᴴ = (S23 n).x := by
    change (kron2 (Kx n) 1 + kron2 1 (dickeJx n))ᴴ = kron2 (Kx n) 1 + kron2 1 (dickeJx n)
    simp only [Matrix.conjTranspose_add, kron2_conjTranspose, Matrix.conjTranspose_one, Kx,
      kron_conjTranspose, dickeJx_conjTranspose]
  have hy : ((S23 n).y)ᴴ = (S23 n).y := by
    change (kron2 (Ky n) 1 + kron2 1 (dickeJy n))ᴴ = kron2 (Ky n) 1 + kron2 1 (dickeJy n)
    simp only [Matrix.conjTranspose_add, kron2_conjTranspose, Matrix.conjTranspose_one, Ky,
      kron_conjTranspose, dickeJy_conjTranspose]
  have hz : ((S23 n).z)ᴴ = (S23 n).z := by
    change (kron2 (Kz n) 1 + kron2 1 (dickeJz n))ᴴ = kron2 (Kz n) 1 + kron2 1 (dickeJz n)
    simp only [Matrix.conjTranspose_add, kron2_conjTranspose, Matrix.conjTranspose_one, Kz,
      kron_conjTranspose, dickeJz_conjTranspose]
  unfold Su2Triple.casimir
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, hx, hy, hz]

private lemma comm_kron2_sum {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂]
    (A₁ B₁ : Matrix ι₁ ι₁ ℂ) (A₂ B₂ : Matrix ι₂ ι₂ ℂ) :
    (kron2 A₁ 1 + kron2 1 A₂) * (kron2 B₁ 1 + kron2 1 B₂) -
    (kron2 B₁ 1 + kron2 1 B₂) * (kron2 A₁ 1 + kron2 1 A₂) =
    kron2 (A₁ * B₁ - B₁ * A₁) 1 + kron2 1 (A₂ * B₂ - B₂ * A₂) := by
  simp only [Matrix.add_mul, Matrix.mul_add, kron2_mul, Matrix.one_mul, Matrix.mul_one,
    kron2_sub_left, kron2_sub_right]
  have h : ∀ (u v w x y z : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ),
      (u + v + (w + x)) - (y + w + (v + z)) = (u - y) + (x - z) := by
    intro u v w x y z; abel
  exact h _ _ _ _ _ _

lemma comm_S123z_S123p (n : ℕ) : (S123 n).z * S123p n - S123p n * (S123 n).z = S123p n := by
  rw [S123_z_eq]; unfold S123p
  rw [comm_kron2_sum, comm_Sz_Sp, comm_dickeJz_dickeJp]

lemma comm_S123z_S123m (n : ℕ) : (S123 n).z * S123m n - S123m n * (S123 n).z = -S123m n := by
  have h := congrArg Matrix.conjTranspose (comm_S123z_S123p n)
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, S123_z_conjTranspose,
    S123p_conjTranspose] at h
  calc (S123 n).z * S123m n - S123m n * (S123 n).z
      = -(S123m n * (S123 n).z - (S123 n).z * S123m n) := by abel
    _ = -S123m n := by rw [h]

lemma comm_S123p_S123m (n : ℕ) : S123p n * S123m n - S123m n * S123p n = (2 : ℂ) • (S123 n).z := by
  rw [S123_z_eq]; unfold S123p S123m
  rw [comm_kron2_sum, comm_Sp_Sm, comm_dickeJp_dickeJm, kron2_smul_left, kron2_smul_right, smul_add]

lemma S123_casimir_eq_z_m_p (n : ℕ) :
    (S123 n).casimir = (S123 n).z * (S123 n).z + (S123 n).z + S123m n * S123p n := by
  unfold Su2Triple.casimir
  rw [S123_x_eq, S123_y_eq]
  have hxy : ((1 : ℂ) / 2) • (S123p n + S123m n) * (((1 : ℂ) / 2) • (S123p n + S123m n)) +
      (-Complex.I / 2) • (S123p n - S123m n) * ((-Complex.I / 2) • (S123p n - S123m n)) =
      ((1 : ℂ) / 2) • (S123p n * S123m n + S123m n * S123p n) := by
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.sub_mul, Matrix.mul_sub]
    have h1 : ((1 : ℂ) / 2) * ((1 : ℂ) / 2) = 1 / 4 := by ring
    have h2 : (-Complex.I / 2) * (-Complex.I / 2) = -(1 / 4) := by
      have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination (1 / 4 : ℂ) * hI
    rw [h1, h2]
    module
  rw [hxy]
  have hpm := comm_S123p_S123m n
  have hsum : S123p n * S123m n + S123m n * S123p n = (2 : ℂ) • (S123 n).z + (2 : ℂ) • (S123m n * S123p n) := by
    calc S123p n * S123m n + S123m n * S123p n
        = (S123p n * S123m n - S123m n * S123p n) + (2 : ℂ) • (S123m n * S123p n) := by module
      _ = _ := by rw [hpm]
  rw [hsum, smul_add, smul_smul, smul_smul]
  norm_num; abel

lemma comm_S123_casimir_S123m (n : ℕ) : (S123 n).casimir * S123m n = S123m n * (S123 n).casimir := by
  have h1 := (S123 n).comm_casimir_x
  have h2 := (S123 n).comm_casimir_y
  have hSm : S123m n = (S123 n).x - Complex.I • (S123 n).y := by
    rw [S123_x_eq, S123_y_eq]
    have hI : Complex.I * (-Complex.I / 2) = 1 / 2 := by
      have := Complex.I_mul_I; linear_combination -(1 / 2 : ℂ) * this
    rw [smul_smul, hI]
    module
  rw [hSm, Matrix.mul_sub, Matrix.sub_mul, mul_smul_comm, smul_mul_assoc, h1, h2]

lemma comm_S123_casimir_S123p (n : ℕ) : (S123 n).casimir * S123p n = S123p n * (S123 n).casimir := by
  have h := congrArg Matrix.conjTranspose (comm_S123_casimir_S123m n)
  simp only [Matrix.conjTranspose_mul, S123_casimir_conjTranspose, S123m_conjTranspose] at h
  exact h.symm

lemma comm_S12_casimir_S123m (n : ℕ) : (S12 n).casimir * S123m n = S123m n * (S12 n).casimir := by
  rw [S12_casimir_eq]; unfold S123m
  simp only [Matrix.mul_add, Matrix.add_mul, kron2_mul, Matrix.mul_one, Matrix.one_mul,
    comm_casimirS2_Sm]

/-- Swap operators on the 3-copy space `Idx3 n = ((u, v), w)`. -/
def swap12 (n : ℕ) : Matrix (Idx3 n) (Idx3 n) ℂ :=
  kron2 (swapMat (Fin (n + 1))) 1

def swap23 (n : ℕ) : Matrix (Idx3 n) (Idx3 n) ℂ :=
  Matrix.of fun p q => if p.1.1 = q.1.1 ∧ p.1.2 = q.2 ∧ p.2 = q.1.2 then 1 else 0

def swap13 (n : ℕ) : Matrix (Idx3 n) (Idx3 n) ℂ :=
  Matrix.of fun p q => if p.1.1 = q.2 ∧ p.1.2 = q.1.2 ∧ p.2 = q.1.1 then 1 else 0

lemma swap12_conjTranspose (n : ℕ) : (swap12 n)ᴴ = swap12 n := by
  unfold swap12; rw [kron2_conjTranspose, swapMat_conjTranspose, Matrix.conjTranspose_one]

lemma swap23_conjTranspose (n : ℕ) : (swap23 n)ᴴ = swap23 n := by
  ext ⟨⟨u1, v1⟩, w1⟩ ⟨⟨u2, v2⟩, w2⟩
  simp only [Matrix.conjTranspose_apply, swap23, Matrix.of_apply]
  by_cases h : u1 = u2 ∧ v1 = w2 ∧ w1 = v2
  · rcases h with ⟨rfl, rfl, rfl⟩; simp
  · have h' : ¬ (u2 = u1 ∧ v2 = w1 ∧ w2 = v1) := fun ⟨a, b, c⟩ => h ⟨a.symm, c.symm, b.symm⟩
    simp [h, h']

lemma swap13_conjTranspose (n : ℕ) : (swap13 n)ᴴ = swap13 n := by
  ext ⟨⟨u1, v1⟩, w1⟩ ⟨⟨u2, v2⟩, w2⟩
  simp only [Matrix.conjTranspose_apply, swap13, Matrix.of_apply]
  by_cases h : u1 = w2 ∧ v1 = v2 ∧ w1 = u2
  · rcases h with ⟨rfl, rfl, rfl⟩; simp
  · have h' : ¬ (u2 = w1 ∧ v2 = v1 ∧ w2 = u1) := fun ⟨a, b, c⟩ => h ⟨c.symm, b.symm, a.symm⟩
    simp [h, h']

lemma swap12_mul_self (n : ℕ) : swap12 n * swap12 n = 1 := by
  unfold swap12; rw [kron2_mul, swapMat_mul_self, Matrix.mul_one, kron2_one]

lemma swap23_mul_self (n : ℕ) : swap23 n * swap23 n = 1 := by
  ext ⟨⟨u1, v1⟩, w1⟩ ⟨⟨u2, v2⟩, w2⟩
  rw [Matrix.mul_apply]
  let k₀ : Idx3 n := ((u1, w1), v1)
  rw [Finset.sum_eq_single k₀]
  · simp only [swap23, Matrix.of_apply, k₀, Matrix.one_apply, Prod.mk.injEq, and_self, ↓reduceIte,
      one_mul]
    by_cases h1 : u1 = u2 <;> by_cases h2 : v1 = v2 <;> by_cases h3 : w1 = w2 <;> simp [h1, h2, h3]
  · intro ⟨⟨a, b⟩, c⟩ _ hne
    have : ¬ (u1 = a ∧ v1 = c ∧ w1 = b) := fun ⟨h1, h2, h3⟩ =>
      hne (by simp [k₀, h1, h2, h3])
    simp [swap23, this]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

lemma swap13_mul_self (n : ℕ) : swap13 n * swap13 n = 1 := by
  ext ⟨⟨u1, v1⟩, w1⟩ ⟨⟨u2, v2⟩, w2⟩
  rw [Matrix.mul_apply]
  let k₀ : Idx3 n := ((w1, v1), u1)
  rw [Finset.sum_eq_single k₀]
  · simp only [swap13, Matrix.of_apply, k₀, Matrix.one_apply, Prod.mk.injEq, and_self, ↓reduceIte,
      one_mul]
    by_cases h1 : u1 = u2 <;> by_cases h2 : v1 = v2 <;> by_cases h3 : w1 = w2 <;> simp [h1, h2, h3]
  · intro ⟨⟨a, b⟩, c⟩ _ hne
    have : ¬ (u1 = c ∧ v1 = b ∧ w1 = a) := fun ⟨h1, h2, h3⟩ =>
      hne (by simp [k₀, h1, h2, h3])
    simp [swap13, this]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

lemma swap23_mul_kron3 {n : ℕ} (A B C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    swap23 n * kron2 (kron A B) C = kron2 (kron A C) B * swap23 n := by
  ext ⟨⟨u1, v1⟩, w1⟩ ⟨⟨u2, v2⟩, w2⟩
  rw [Matrix.mul_apply, Matrix.mul_apply]
  let kL : Idx3 n := ((u1, w1), v1)
  let kR : Idx3 n := ((u2, w2), v2)
  rw [Finset.sum_eq_single kL, Finset.sum_eq_single kR]
  · simp [swap23, kron2, kron, kL, kR]; ring
  · intro ⟨⟨a, b⟩, c⟩ _ hne
    have : ¬ (a = u2 ∧ b = w2 ∧ c = v2) := fun ⟨h1, h2, h3⟩ => hne (by simp [kR, h1, h2, h3])
    simp [swap23, this]
  · intro hm; exact (hm (Finset.mem_univ _)).elim
  · intro ⟨⟨a, b⟩, c⟩ _ hne
    have : ¬ (u1 = a ∧ v1 = c ∧ w1 = b) := fun ⟨h1, h2, h3⟩ => hne (by simp [kL, h1, h2, h3])
    simp [swap23, this]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

lemma swap13_mul_kron3 {n : ℕ} (A B C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    swap13 n * kron2 (kron A B) C = kron2 (kron C B) A * swap13 n := by
  ext ⟨⟨u1, v1⟩, w1⟩ ⟨⟨u2, v2⟩, w2⟩
  rw [Matrix.mul_apply, Matrix.mul_apply]
  let kL : Idx3 n := ((w1, v1), u1)
  let kR : Idx3 n := ((w2, v2), u2)
  rw [Finset.sum_eq_single kL, Finset.sum_eq_single kR]
  · simp [swap13, kron2, kron, kL, kR]; ring
  · intro ⟨⟨a, b⟩, c⟩ _ hne
    have : ¬ (a = w2 ∧ b = v2 ∧ c = u2) := fun ⟨h1, h2, h3⟩ => hne (by simp [kR, h1, h2, h3])
    simp [swap13, this]
  · intro hm; exact (hm (Finset.mem_univ _)).elim
  · intro ⟨⟨a, b⟩, c⟩ _ hne
    have : ¬ (u1 = c ∧ v1 = b ∧ w1 = a) := fun ⟨h1, h2, h3⟩ => hne (by simp [kL, h1, h2, h3])
    simp [swap13, this]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

lemma swap13_mul_swap12 (n : ℕ) : swap13 n * swap12 n * swap13 n = swap23 n := by
  ext ⟨⟨u1, v1⟩, w1⟩ ⟨⟨u2, v2⟩, w2⟩
  rw [Matrix.mul_apply]
  let k2 : Idx3 n := ((w2, v2), u2)
  rw [Finset.sum_eq_single k2]
  · rw [Matrix.mul_apply]
    let k1 : Idx3 n := ((w1, v1), u1)
    rw [Finset.sum_eq_single k1]
    · simp only [swap13, swap12, swap23, kron2, swapMat, Matrix.of_apply, k1, k2, Matrix.one_apply,
        and_self, ↓reduceIte, one_mul, mul_one]
      by_cases h1 : u1 = u2 <;> by_cases h2 : v1 = w2 <;> by_cases h3 : w1 = v2 <;> simp [h1, h2, h3]
    · intro ⟨⟨a, b⟩, c⟩ _ hne
      have : ¬ (u1 = c ∧ v1 = b ∧ w1 = a) := fun ⟨h1, h2, h3⟩ => hne (by simp [k1, h1, h2, h3])
      simp [swap13, this]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · intro ⟨⟨a, b⟩, c⟩ _ hne
    have : ¬ (a = w2 ∧ b = v2 ∧ c = u2) := fun ⟨h1, h2, h3⟩ => hne (by simp [k2, h1, h2, h3])
    simp [swap13, this]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

lemma comm_swap12_S123m (n : ℕ) : swap12 n * S123m n = S123m n * swap12 n := by
  unfold swap12 S123m
  simp only [Matrix.mul_add, Matrix.add_mul, kron2_mul, Matrix.one_mul, Matrix.mul_one,
    comm_swapMat_Sm]

private lemma comm_swap23_sum3 {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    swap23 n * (kron2 (kron A 1) 1 + kron2 (kron 1 A) 1 + kron2 1 A) =
    (kron2 (kron A 1) 1 + kron2 (kron 1 A) 1 + kron2 1 A) * swap23 n := by
  rw [← kron_one (ι := Fin (n + 1))]
  simp only [Matrix.mul_add, Matrix.add_mul, swap23_mul_kron3]
  have h : ∀ (u v w : Matrix (Idx3 n) (Idx3 n) ℂ), u + v + w = u + w + v := fun u v w => by abel
  exact h _ _ _

lemma comm_swap23_S123_x (n : ℕ) : swap23 n * (S123 n).x = (S123 n).x * swap23 n :=
  comm_swap23_sum3 (dickeJx n)

lemma comm_swap23_S123_y (n : ℕ) : swap23 n * (S123 n).y = (S123 n).y * swap23 n :=
  comm_swap23_sum3 (dickeJy n)

lemma comm_swap23_S123_z (n : ℕ) : swap23 n * (S123 n).z = (S123 n).z * swap23 n :=
  comm_swap23_sum3 (dickeJz n)

private lemma comm_swap23_sum2 {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    swap23 n * (kron2 (kron 1 A) 1 + kron2 1 A) =
    (kron2 (kron 1 A) 1 + kron2 1 A) * swap23 n := by
  rw [← kron_one (ι := Fin (n + 1))]
  simp only [Matrix.mul_add, Matrix.add_mul, swap23_mul_kron3]
  exact add_comm _ _

lemma comm_swap23_S23_casimir (n : ℕ) : swap23 n * (S23 n).casimir = (S23 n).casimir * swap23 n := by
  have hx : swap23 n * (S23 n).x = (S23 n).x * swap23 n := comm_swap23_sum2 (dickeJx n)
  have hy : swap23 n * (S23 n).y = (S23 n).y * swap23 n := comm_swap23_sum2 (dickeJy n)
  have hz : swap23 n * (S23 n).z = (S23 n).z * swap23 n := comm_swap23_sum2 (dickeJz n)
  unfold Su2Triple.casimir
  simp only [Matrix.mul_add, Matrix.add_mul]
  rw [← Matrix.mul_assoc, hx, Matrix.mul_assoc, hx, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc (swap23 n) (S23 n).y, hy, Matrix.mul_assoc (S23 n).y, hy, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc (swap23 n) (S23 n).z, hz, Matrix.mul_assoc (S23 n).z, hz, ← Matrix.mul_assoc]

private lemma swap13_conj_sum2 {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    swap13 n * (kron2 (kron A 1) 1 + kron2 (kron 1 A) 1) * swap13 n =
    kron2 (kron 1 A) 1 + kron2 1 A := by
  rw [← kron_one (ι := Fin (n + 1))]
  simp only [Matrix.mul_add, Matrix.add_mul, swap13_mul_kron3, Matrix.mul_assoc, swap13_mul_self,
    Matrix.mul_one]
  exact add_comm _ _

lemma swap13_mul_S12_casimir (n : ℕ) : swap13 n * (S12 n).casimir * swap13 n = (S23 n).casimir := by
  have hx : swap13 n * (S12 n).x * swap13 n = (S23 n).x := swap13_conj_sum2 (dickeJx n)
  have hy : swap13 n * (S12 n).y * swap13 n = (S23 n).y := swap13_conj_sum2 (dickeJy n)
  have hz : swap13 n * (S12 n).z * swap13 n = (S23 n).z := swap13_conj_sum2 (dickeJz n)
  have hsq : ∀ A : Matrix (Idx3 n) (Idx3 n) ℂ,
      swap13 n * (A * A) * swap13 n = (swap13 n * A * swap13 n) * (swap13 n * A * swap13 n) := by
    intro A
    calc swap13 n * (A * A) * swap13 n
        = swap13 n * A * (1 * A) * swap13 n := by rw [Matrix.one_mul]; simp only [Matrix.mul_assoc]
      _ = swap13 n * A * ((swap13 n * swap13 n) * A) * swap13 n := by rw [swap13_mul_self]
      _ = (swap13 n * A * swap13 n) * (swap13 n * A * swap13 n) := by simp only [Matrix.mul_assoc]
  unfold Su2Triple.casimir
  simp only [Matrix.mul_add, Matrix.add_mul, hsq, hx, hy, hz]

private lemma comm_swap13_sum3 {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) :
    swap13 n * (kron2 (kron A 1) 1 + kron2 (kron 1 A) 1 + kron2 1 A) =
    (kron2 (kron A 1) 1 + kron2 (kron 1 A) 1 + kron2 1 A) * swap13 n := by
  rw [← kron_one (ι := Fin (n + 1))]
  simp only [Matrix.mul_add, Matrix.add_mul, swap13_mul_kron3]
  have h : ∀ (u v w : Matrix (Idx3 n) (Idx3 n) ℂ), u + v + w = w + v + u := fun u v w => by abel
  exact h _ _ _

lemma comm_swap13_S123_casimir (n : ℕ) : swap13 n * (S123 n).casimir = (S123 n).casimir * swap13 n := by
  have hx : swap13 n * (S123 n).x = (S123 n).x * swap13 n := comm_swap13_sum3 (dickeJx n)
  have hy : swap13 n * (S123 n).y = (S123 n).y * swap13 n := comm_swap13_sum3 (dickeJy n)
  have hz : swap13 n * (S123 n).z = (S123 n).z * swap13 n := comm_swap13_sum3 (dickeJz n)
  unfold Su2Triple.casimir
  simp only [Matrix.mul_add, Matrix.add_mul]
  rw [← Matrix.mul_assoc, hx, Matrix.mul_assoc, hx, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc (swap13 n) (S123 n).y, hy, Matrix.mul_assoc (S123 n).y, hy, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc (swap13 n) (S123 n).z, hz, Matrix.mul_assoc (S123 n).z, hz, ← Matrix.mul_assoc]

/-! ### Coupled Highest-Weight Vectors `hwVec3` and Ladder Basis `ladderVec3` -/

/-- Valid `(J2, a)` pairs for coupling 2-copy spin `a ∈ {0, ..., n}` with copy-3 spin `n/2`
to total spin `J = J2 / 2`: `|2a - n| ≤ J2 ≤ 2a + n` and `J2 ≡ n (mod 2)`. -/
def IsValidPair3 (n J2 a : ℕ) : Prop :=
  a ≤ n ∧ J2 % 2 = n % 2 ∧ 2 * a ≤ J2 + n ∧ n ≤ J2 + 2 * a ∧ J2 ≤ 2 * a + n

instance (n J2 a : ℕ) : Decidable (IsValidPair3 n J2 a) := by
  unfold IsValidPair3; infer_instance

/-- Index type for valid `(J2, a)` sectors in `V^{⊗ 3}`. -/
abbrev Sector3 (n : ℕ) := { p : Fin (3 * n + 1) × Fin (n + 1) // IsValidPair3 n p.1.1 p.2.1 }

/-- Index type for the complete 3-copy coupled ladder basis `(J2, a, r)`. -/
abbrev LadderIdx3 (n : ℕ) := Σ s : Sector3 n, Fin (s.1.1.1 + 1)

/-- The coupling parameter `s = (2a + n - J2) / 2` satisfies `0 ≤ s ≤ min(2a, n)` and
`2 * s + J2 = 2 * a + n`. -/
lemma couplingS_spec {n J2 a : ℕ} (h : IsValidPair3 n J2 a) :
    let s := (2 * a + n - J2) / 2
    2 * s + J2 = 2 * a + n ∧ s ≤ 2 * a ∧ s ≤ n := by
  rcases h with ⟨ha, hpar, h1, h2, h3⟩
  dsimp only
  omega

/-- Recurrence coefficients `c_k` for `hwVec3`:
`c_0 = 1`, `c_{k+1} = -√((n - s + k + 1)(s - k)) / ((k + 1)(2a - k)) * c_k`. -/
noncomputable def hw3Coeff (n a s : ℕ) : ℕ → ℂ
  | 0 => 1
  | k + 1 =>
    -(((Real.sqrt (((n - s + k + 1) * (s - k) : ℕ) : ℝ) : ℂ)) /
      (((k + 1) * (2 * a - k) : ℕ) : ℂ)) * hw3Coeff n a s k

/-- Explicit highest-weight vector `hwVec3 n J2 a` for total spin `J = J2 / 2` and
first-two-copy spin `a`:
`∑_{k=0}^{s} hw3Coeff n a s k • (ladderVec n a k ⊗ e_{s - k})`. -/
noncomputable def hwVec3 (n J2 : ℕ) (a : Fin (n + 1)) : Idx3 n → ℂ :=
  let s := (2 * a.1 + n - J2) / 2
  fun p =>
    if p.2.1 ≤ s then
      let k := s - p.2.1
      hw3Coeff n a.1 s k * ladderVec n a k p.1
    else 0

lemma hwVec3_ne_zero {n J2 : ℕ} {a : Fin (n + 1)} (h : IsValidPair3 n J2 a.1) :
    hwVec3 n J2 a ≠ 0 := by
  obtain ⟨_, _, hsn⟩ := couplingS_spec h
  let s := (2 * a.1 + n - J2) / 2
  have hhw0 : hwVec n a ≠ 0 := hwVec_ne_zero n a
  obtain ⟨u, hu⟩ : ∃ u : TwoCopyIdx n, hwVec n a u ≠ 0 := by
    by_contra hall; push_neg at hall; exact hhw0 (funext hall)
  intro hz
  have hv := congrFun hz (u, ⟨s, by omega⟩)
  simp only [hwVec3, s, le_refl, ↓reduceIte, Nat.sub_self, hw3Coeff, one_mul, Pi.zero_apply] at hv
  exact hu (by simpa [ladderVec] using hv)

lemma S12sq_mulVec_hwVec3 {n J2 : ℕ} {a : Fin (n + 1)} :
    ((S12 n).casimir).mulVec (hwVec3 n J2 a) = ((a.1 * (a.1 + 1) : ℕ) : ℂ) • hwVec3 n J2 a := by
  rw [S12_casimir_eq]
  funext ⟨u, w⟩
  simp only [Matrix.mulVec, dotProduct, kron2, Matrix.of_apply, Matrix.one_apply,
    Pi.smul_apply, smul_eq_mul]
  rw [Fintype.sum_prod_type]
  calc ∑ x : TwoCopyIdx n, ∑ y : Fin (n + 1),
        casimirS2 n u x * (if w = y then 1 else 0) * hwVec3 n J2 a (x, y)
      = ∑ x : TwoCopyIdx n, casimirS2 n u x * hwVec3 n J2 a (x, w) := by
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [Finset.sum_eq_single w]
          · simp
          · intro y _ hne; simp [Ne.symm hne]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
    _ = ((a.1 * (a.1 + 1) : ℕ) : ℂ) * hwVec3 n J2 a (u, w) := by
          unfold hwVec3; dsimp only
          split_ifs with hle
          · have hcas := congrFun (casimirS2_mulVec_ladderVec n a ((2 * a.1 + n - J2) / 2 - w.1)) u
            simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hcas
            calc ∑ x : TwoCopyIdx n, casimirS2 n u x *
                    (hw3Coeff n a.1 ((2 * a.1 + n - J2) / 2) ((2 * a.1 + n - J2) / 2 - w.1) *
                      ladderVec n a ((2 * a.1 + n - J2) / 2 - w.1) x)
                = hw3Coeff n a.1 ((2 * a.1 + n - J2) / 2) ((2 * a.1 + n - J2) / 2 - w.1) *
                    ∑ x : TwoCopyIdx n, casimirS2 n u x * ladderVec n a ((2 * a.1 + n - J2) / 2 - w.1) x := by
                      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
              _ = _ := by rw [hcas]; ring
          · simp

lemma swap12_mulVec_hwVec3 {n J2 : ℕ} {a : Fin (n + 1)} :
    (swap12 n).mulVec (hwVec3 n J2 a) = ((-1 : ℂ) ^ (n - a.1)) • hwVec3 n J2 a := by
  unfold swap12
  funext ⟨u, w⟩
  simp only [Matrix.mulVec, dotProduct, kron2, Matrix.of_apply, Matrix.one_apply,
    Pi.smul_apply, smul_eq_mul]
  rw [Fintype.sum_prod_type]
  calc ∑ x : TwoCopyIdx n, ∑ y : Fin (n + 1),
        swapMat (Fin (n + 1)) u x * (if w = y then 1 else 0) * hwVec3 n J2 a (x, y)
      = ∑ x : TwoCopyIdx n, swapMat (Fin (n + 1)) u x * hwVec3 n J2 a (x, w) := by
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [Finset.sum_eq_single w]
          · simp
          · intro y _ hne; simp [Ne.symm hne]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
    _ = ((-1 : ℂ) ^ (n - a.1)) * hwVec3 n J2 a (u, w) := by
          unfold hwVec3; dsimp only
          split_ifs with hle
          · have hsw := congrFun (swapMat_mulVec_ladderVec n a ((2 * a.1 + n - J2) / 2 - w.1)) u
            simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hsw
            calc ∑ x : TwoCopyIdx n, swapMat (Fin (n + 1)) u x *
                    (hw3Coeff n a.1 ((2 * a.1 + n - J2) / 2) ((2 * a.1 + n - J2) / 2 - w.1) *
                      ladderVec n a ((2 * a.1 + n - J2) / 2 - w.1) x)
                = hw3Coeff n a.1 ((2 * a.1 + n - J2) / 2) ((2 * a.1 + n - J2) / 2 - w.1) *
                    ∑ x : TwoCopyIdx n, swapMat (Fin (n + 1)) u x *
                      ladderVec n a ((2 * a.1 + n - J2) / 2 - w.1) x := by
                      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
              _ = _ := by
                    rw [hsw]
                    have hp : (-1 : ℂ) ^ (n - a.1) = if (n - a.1) % 2 = 0 then 1 else -1 := by
                      rcases Nat.even_or_odd' (n - a.1) with ⟨k, hk | hk⟩
                      · rw [hk]; simp [pow_mul]
                      · rw [hk]; simp [pow_add, pow_mul]
                    rw [hp]; ring
          · simp

lemma S123z_mulVec_hwVec3 {n J2 : ℕ} {a : Fin (n + 1)} (h : IsValidPair3 n J2 a.1) :
    ((S123 n).z).mulVec (hwVec3 n J2 a) = ((J2 : ℂ) / 2) • hwVec3 n J2 a := by
  obtain ⟨hs2, _, _⟩ := couplingS_spec h
  rw [S123_z_eq, Matrix.add_mulVec]
  funext ⟨u, w⟩
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, kron2, Matrix.of_apply,
    Matrix.one_apply, Pi.smul_apply, smul_eq_mul]
  conv_lhs => arg 1; rw [Fintype.sum_prod_type]
  conv_lhs => arg 2; rw [Fintype.sum_prod_type]
  have hT1 : (∑ x : TwoCopyIdx n, ∑ y : Fin (n + 1),
      Sz n u x * (if w = y then 1 else 0) * hwVec3 n J2 a (x, y)) =
      ∑ x : TwoCopyIdx n, Sz n u x * hwVec3 n J2 a (x, w) := by
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.sum_eq_single w]
    · simp
    · intro y _ hne; simp [Ne.symm hne]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hT2 : (∑ x : TwoCopyIdx n, ∑ y : Fin (n + 1),
      (if u = x then 1 else 0) * dickeJz n w y * hwVec3 n J2 a (x, y)) =
      ((n : ℂ) / 2 - (w.1 : ℂ)) * hwVec3 n J2 a (u, w) := by
    rw [Finset.sum_eq_single u]
    · rw [Finset.sum_eq_single w]
      · simp [dickeJz]
      · intro y _ hne; simp [dickeJz, Ne.symm hne]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro x _ hne; simp [Ne.symm hne]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  rw [hT1, hT2]
  unfold hwVec3; dsimp only
  split_ifs with hle
  · set s := (2 * a.1 + n - J2) / 2
    have hSz := congrFun (Sz_mulVec_ladderVec n a (s - w.1)) u
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hSz
    have hL : ∑ x : TwoCopyIdx n, Sz n u x * (hw3Coeff n a.1 s (s - w.1) * ladderVec n a (s - w.1) x) =
        ((a.1 : ℂ) - ((s - w.1 : ℕ) : ℂ)) * (hw3Coeff n a.1 s (s - w.1) * ladderVec n a (s - w.1) u) := by
      calc ∑ x : TwoCopyIdx n, Sz n u x * (hw3Coeff n a.1 s (s - w.1) * ladderVec n a (s - w.1) x)
          = hw3Coeff n a.1 s (s - w.1) * ∑ x : TwoCopyIdx n, Sz n u x * ladderVec n a (s - w.1) x := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
        _ = _ := by rw [hSz]; ring
    rw [hL]
    have hcast : ((s - w.1 : ℕ) : ℂ) = (s : ℂ) - (w.1 : ℂ) := Nat.cast_sub hle
    have hsc : (2 : ℂ) * (s : ℂ) + (J2 : ℂ) = 2 * (a.1 : ℂ) + (n : ℂ) := by exact_mod_cast hs2
    rw [hcast]
    linear_combination -(1 / 2 : ℂ) * (hw3Coeff n a.1 s (s - w.1) * ladderVec n a (s - w.1) u) * hsc
  · simp

lemma S123p_mulVec_hwVec3 {n J2 : ℕ} {a : Fin (n + 1)} (h : IsValidPair3 n J2 a.1) :
    (S123p n).mulVec (hwVec3 n J2 a) = 0 := by
  obtain ⟨hs2, hs2a, hsn⟩ := couplingS_spec h
  set s := (2 * a.1 + n - J2) / 2 with hs_def
  unfold S123p
  rw [Matrix.add_mulVec]
  funext ⟨u, w⟩
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, kron2, Matrix.of_apply,
    Matrix.one_apply, Pi.zero_apply]
  conv_lhs => arg 1; rw [Fintype.sum_prod_type]
  conv_lhs => arg 2; rw [Fintype.sum_prod_type]
  have hT1 : (∑ x : TwoCopyIdx n, ∑ y : Fin (n + 1),
      Sp n u x * (if w = y then 1 else 0) * hwVec3 n J2 a (x, y)) =
      ∑ x : TwoCopyIdx n, Sp n u x * hwVec3 n J2 a (x, w) := by
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.sum_eq_single w]
    · simp
    · intro y _ hne; simp [Ne.symm hne]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hT2 : (∑ x : TwoCopyIdx n, ∑ y : Fin (n + 1),
      (if u = x then 1 else 0) * dickeJp n w y * hwVec3 n J2 a (x, y)) =
      ∑ y : Fin (n + 1), dickeJp n w y * hwVec3 n J2 a (u, y) := by
    rw [Finset.sum_eq_single u]
    · simp
    · intro x _ hne; simp [Ne.symm hne]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  rw [hT1, hT2]
  by_cases hlt : w.1 < s
  · have hle : w.1 ≤ s := Nat.le_of_lt hlt
    let k := s - w.1 - 1
    have hk_succ : s - w.1 = k + 1 := by omega
    have hk_le : k < s := by omega
    have h1 : ∑ x : TwoCopyIdx n, Sp n u x * hwVec3 n J2 a (x, w) =
        hw3Coeff n a.1 s (k + 1) * (((k + 1) * (2 * a.1 - k) : ℕ) : ℂ) * ladderVec n a k u := by
      have hSp := congrFun (Sp_mulVec_ladderVec_succ n a k) u
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hSp
      calc ∑ x : TwoCopyIdx n, Sp n u x * hwVec3 n J2 a (x, w)
          = ∑ x : TwoCopyIdx n, Sp n u x * (hw3Coeff n a.1 s (k + 1) * ladderVec n a (k + 1) x) := by
              refine Finset.sum_congr rfl (fun x _ => ?_)
              simp only [hwVec3, ← hs_def, hle, ↓reduceIte, hk_succ]
        _ = hw3Coeff n a.1 s (k + 1) * ∑ x : TwoCopyIdx n, Sp n u x * ladderVec n a (k + 1) x := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
        _ = _ := by
              rw [hSp]
              have hsub2a : ((2 * a.1 - k : ℕ) : ℂ) = 2 * (a.1 : ℂ) - (k : ℂ) := by
                have hk2a : k ≤ 2 * a.1 := by omega
                rw [Nat.cast_sub hk2a]; push_cast; rfl
              rw [Nat.cast_mul, hsub2a]; push_cast; ring
    have hw1_lt : w.1 + 1 < n + 1 := by omega
    let w1 : Fin (n + 1) := ⟨w.1 + 1, hw1_lt⟩
    have h2 : ∑ y : Fin (n + 1), dickeJp n w y * hwVec3 n J2 a (u, y) =
        (Real.sqrt (((n - w.1) * (w.1 + 1) : ℕ) : ℝ) : ℂ) *
          hw3Coeff n a.1 s k * ladderVec n a k u := by
      rw [Finset.sum_eq_single w1]
      · have hle1 : w1.1 ≤ s := by dsimp [w1]; omega
        have hsub1 : s - w1.1 = k := by dsimp [w1, k]; omega
        simp only [dickeJp, Matrix.of_apply, hwVec3, ← hs_def, hle1, ↓reduceIte, hsub1, w1]
        ring
      · intro y _ hne
        have hne' : y.1 ≠ w.1 + 1 := fun heq => hne (Fin.ext heq)
        simp [dickeJp, hne']
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [h1, h2]
    have harg1 : n - w.1 = n - s + k + 1 := by omega
    have harg2 : w.1 + 1 = s - k := by omega
    rw [harg1, harg2]
    conv_lhs => arg 1; rw [hw3Coeff]
    have hden_ne : (((k + 1) * (2 * a.1 - k) : ℕ) : ℂ) ≠ 0 := by
      have hpos : 0 < (k + 1) * (2 * a.1 - k) := Nat.mul_pos (Nat.succ_pos k) (by omega)
      exact_mod_cast hpos.ne'
    field_simp [hden_ne]
    ring
  · have h2zero : ∑ y : Fin (n + 1), dickeJp n w y * hwVec3 n J2 a (u, y) = 0 := by
      refine Finset.sum_eq_zero (fun y _ => ?_)
      by_cases hy : y.1 = w.1 + 1
      · have hgt : ¬ y.1 ≤ s := by omega
        simp [hwVec3, ← hs_def, hgt]
      · simp [dickeJp, hy]
    rw [h2zero, add_zero]
    by_cases hws : w.1 = s
    · have hle : w.1 ≤ s := le_of_eq hws
      have hsub : s - w.1 = 0 := by omega
      have hSp0 := congrFun (Sp_mulVec_hwVec n a) u
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hSp0
      calc ∑ x : TwoCopyIdx n, Sp n u x * hwVec3 n J2 a (x, w)
          = ∑ x : TwoCopyIdx n, Sp n u x * hwVec n a x := by
              refine Finset.sum_congr rfl (fun x _ => ?_)
              simp [hwVec3, ← hs_def, hle, hsub, hw3Coeff, ladderVec]
        _ = 0 := hSp0
    · have hgt : ¬ w.1 ≤ s := by omega
      refine Finset.sum_eq_zero (fun x _ => ?_)
      simp [hwVec3, ← hs_def, hgt]

/-- Three-copy coupled ladder vector `(S123m)^r *ᵥ hwVec3 n J2 a`. -/
noncomputable def ladderVec3 (n J2 : ℕ) (a : Fin (n + 1)) (r : ℕ) : Idx3 n → ℂ :=
  ((S123m n) ^ r).mulVec (hwVec3 n J2 a)

lemma S123z_mulVec_ladderVec3 {n J2 : ℕ} {a : Fin (n + 1)} (h : IsValidPair3 n J2 a.1) (r : ℕ) :
    ((S123 n).z).mulVec (ladderVec3 n J2 a r) = ((J2 : ℂ) / 2 - (r : ℂ)) • ladderVec3 n J2 a r := by
  induction r with
  | zero => simpa [ladderVec3] using S123z_mulVec_hwVec3 h
  | succ r ih =>
    have hstep : ladderVec3 n J2 a (r + 1) = (S123m n).mulVec (ladderVec3 n J2 a r) := by
      unfold ladderVec3; rw [pow_succ', ← Matrix.mulVec_mulVec]
    rw [hstep, Matrix.mulVec_mulVec]
    have hcomm : (S123 n).z * S123m n = S123m n * (S123 n).z - S123m n := by
      have hc := comm_S123z_S123m n
      calc (S123 n).z * S123m n
          = S123m n * (S123 n).z + ((S123 n).z * S123m n - S123m n * (S123 n).z) := by abel
        _ = S123m n * (S123 n).z - S123m n := by rw [hc]; abel
    rw [hcomm, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul]
    funext p; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_one]; ring

lemma S123p_mulVec_ladderVec3_succ {n J2 : ℕ} {a : Fin (n + 1)} (h : IsValidPair3 n J2 a.1) (r : ℕ) :
    (S123p n).mulVec (ladderVec3 n J2 a (r + 1)) =
    (((r + 1 : ℕ) : ℂ) * ((J2 : ℂ) - (r : ℂ))) • ladderVec3 n J2 a r := by
  induction r with
  | zero =>
    have hstep : ladderVec3 n J2 a 1 = (S123m n).mulVec (hwVec3 n J2 a) := by
      unfold ladderVec3; simp
    rw [hstep, Matrix.mulVec_mulVec]
    have hcomm : S123p n * S123m n = S123m n * S123p n + (2 : ℂ) • (S123 n).z := by
      have hc := comm_S123p_S123m n
      calc S123p n * S123m n = S123m n * S123p n + (S123p n * S123m n - S123m n * S123p n) := by abel
        _ = _ := by rw [hc]
    rw [hcomm, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, S123p_mulVec_hwVec3 h, Matrix.mulVec_zero,
      zero_add, Matrix.smul_mulVec, S123z_mulVec_hwVec3 h, smul_smul]
    simp only [ladderVec3, pow_zero, Matrix.one_mulVec]
    congr 1; push_cast; ring
  | succ r ih =>
    have hstep : ladderVec3 n J2 a (r + 2) = (S123m n).mulVec (ladderVec3 n J2 a (r + 1)) := by
      unfold ladderVec3; rw [pow_succ', ← Matrix.mulVec_mulVec]
    rw [hstep, Matrix.mulVec_mulVec]
    have hcomm : S123p n * S123m n = S123m n * S123p n + (2 : ℂ) • (S123 n).z := by
      have hc := comm_S123p_S123m n
      calc S123p n * S123m n = S123m n * S123p n + (S123p n * S123m n - S123m n * S123p n) := by abel
        _ = _ := by rw [hc]
    rw [hcomm, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul,
      Matrix.smul_mulVec, S123z_mulVec_ladderVec3 h (r + 1), smul_smul]
    have hstep1 : (S123m n).mulVec (ladderVec3 n J2 a r) = ladderVec3 n J2 a (r + 1) := by
      unfold ladderVec3; rw [pow_succ', ← Matrix.mulVec_mulVec]
    rw [hstep1]
    funext p
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_one]
    ring

lemma S12sq_mulVec_ladderVec3 {n J2 : ℕ} {a : Fin (n + 1)} (r : ℕ) :
    ((S12 n).casimir).mulVec (ladderVec3 n J2 a r) = ((a.1 * (a.1 + 1) : ℕ) : ℂ) • ladderVec3 n J2 a r := by
  induction r with
  | zero => simpa [ladderVec3] using S12sq_mulVec_hwVec3
  | succ r ih =>
    have hstep : ladderVec3 n J2 a (r + 1) = (S123m n).mulVec (ladderVec3 n J2 a r) := by
      unfold ladderVec3; rw [pow_succ', ← Matrix.mulVec_mulVec]
    rw [hstep, Matrix.mulVec_mulVec, comm_S12_casimir_S123m, ← Matrix.mulVec_mulVec, ih,
      Matrix.mulVec_smul]

lemma swap12_mulVec_ladderVec3 {n J2 : ℕ} {a : Fin (n + 1)} (r : ℕ) :
    (swap12 n).mulVec (ladderVec3 n J2 a r) = ((-1 : ℂ) ^ (n - a.1)) • ladderVec3 n J2 a r := by
  induction r with
  | zero => simpa [ladderVec3] using swap12_mulVec_hwVec3
  | succ r ih =>
    have hstep : ladderVec3 n J2 a (r + 1) = (S123m n).mulVec (ladderVec3 n J2 a r) := by
      unfold ladderVec3; rw [pow_succ', ← Matrix.mulVec_mulVec]
    rw [hstep, Matrix.mulVec_mulVec, comm_swap12_S123m, ← Matrix.mulVec_mulVec, ih,
      Matrix.mulVec_smul]

lemma S123sq_mulVec_ladderVec3 {n J2 : ℕ} {a : Fin (n + 1)} (h : IsValidPair3 n J2 a.1) (r : ℕ) :
    ((S123 n).casimir).mulVec (ladderVec3 n J2 a r) =
    (((J2 * (J2 + 2) : ℕ) : ℂ) / 4) • ladderVec3 n J2 a r := by
  induction r with
  | zero =>
    unfold ladderVec3; simp only [pow_zero, Matrix.one_mulVec]
    rw [S123_casimir_eq_z_m_p, Matrix.add_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, S123p_mulVec_hwVec3 h, Matrix.mulVec_zero, add_zero,
      S123z_mulVec_hwVec3 h, Matrix.mulVec_smul, S123z_mulVec_hwVec3 h, smul_smul]
    funext p; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_mul, Nat.cast_add,
      Nat.cast_ofNat]; ring
  | succ r ih =>
    have hstep : ladderVec3 n J2 a (r + 1) = (S123m n).mulVec (ladderVec3 n J2 a r) := by
      unfold ladderVec3; rw [pow_succ', ← Matrix.mulVec_mulVec]
    rw [hstep, Matrix.mulVec_mulVec, comm_S123_casimir_S123m, ← Matrix.mulVec_mulVec, ih,
      Matrix.mulVec_smul]

lemma ladderVec3_ne_zero {n J2 : ℕ} {a : Fin (n + 1)} (h : IsValidPair3 n J2 a.1)
    (r : ℕ) (hr : r ≤ J2) : ladderVec3 n J2 a r ≠ 0 := by
  induction r with
  | zero => simpa [ladderVec3] using hwVec3_ne_zero h
  | succ r ih =>
    intro h0
    have h1 := congrArg (S123p n).mulVec h0
    rw [Matrix.mulVec_zero, S123p_mulVec_ladderVec3_succ h r] at h1
    have hsc : (((r + 1 : ℕ) : ℂ) * ((J2 : ℂ) - (r : ℂ))) ≠ 0 := by
      have h1' : ((r + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
      have h2' : (J2 : ℂ) - (r : ℂ) ≠ 0 := by
        intro hc
        have : (J2 : ℂ) = (r : ℂ) := sub_eq_zero.mp hc
        have : J2 = r := Nat.cast_injective this
        omega
      exact mul_ne_zero h1' h2'
    have hprev : ladderVec3 n J2 a r = 0 := (smul_eq_zero.mp h1).resolve_left hsc
    exact ih (by omega) hprev

lemma ladderVec3_norm_sq_ne_zero {n J2 : ℕ} {a : Fin (n + 1)} (h : IsValidPair3 n J2 a.1)
    (r : ℕ) (hr : r ≤ J2) : vecInner (ladderVec3 n J2 a r) (ladderVec3 n J2 a r) ≠ 0 :=
  fun hz => ladderVec3_ne_zero h r hr (vecInner_self_eq_zero hz)

lemma ladderVec3_orthogonal (n : ℕ) (p q : LadderIdx3 n) (hne : p ≠ q) :
    vecInner (ladderVec3 n p.1.1.1.1 p.1.1.2 p.2.1) (ladderVec3 n q.1.1.1.1 q.1.1.2 q.2.1) = 0 := by
  by_cases hJ : p.1.1.1 ≠ q.1.1.1
  · have hsym := vecInner_mulVec ((S123 n).casimir)
      (ladderVec3 n p.1.1.1.1 p.1.1.2 p.2.1) (ladderVec3 n q.1.1.1.1 q.1.1.2 q.2.1)
    rw [S123_casimir_conjTranspose, S123sq_mulVec_ladderVec3 p.1.2, S123sq_mulVec_ladderVec3 q.1.2] at hsym
    have hL : vecInner ((((p.1.1.1.1 * (p.1.1.1.1 + 2) : ℕ) : ℂ) / 4) • ladderVec3 n p.1.1.1.1 p.1.1.2 p.2.1)
        (ladderVec3 n q.1.1.1.1 q.1.1.2 q.2.1) =
        ((((p.1.1.1.1 * (p.1.1.1.1 + 2) : ℕ) : ℂ) / 4)) *
          vecInner (ladderVec3 n p.1.1.1.1 p.1.1.2 p.2.1) (ladderVec3 n q.1.1.1.1 q.1.1.2 q.2.1) := by
      unfold vecInner; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun x _ => ?_)
      simp [mul_assoc]
    have hR : vecInner (ladderVec3 n p.1.1.1.1 p.1.1.2 p.2.1)
        ((((q.1.1.1.1 * (q.1.1.1.1 + 2) : ℕ) : ℂ) / 4) • ladderVec3 n q.1.1.1.1 q.1.1.2 q.2.1) =
        ((((q.1.1.1.1 * (q.1.1.1.1 + 2) : ℕ) : ℂ) / 4)) *
          vecInner (ladderVec3 n p.1.1.1.1 p.1.1.2 p.2.1) (ladderVec3 n q.1.1.1.1 q.1.1.2 q.2.1) := by
      unfold vecInner; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun x _ => ?_)
      simp; ring
    rw [hL, hR] at hsym
    have hdiff : (((p.1.1.1.1 * (p.1.1.1.1 + 2) : ℕ) : ℂ) / 4) -
        (((q.1.1.1.1 * (q.1.1.1.1 + 2) : ℕ) : ℂ) / 4) ≠ 0 := by
      intro hc
      have heq : ((p.1.1.1.1 * (p.1.1.1.1 + 2) : ℕ) : ℂ) = ((q.1.1.1.1 * (q.1.1.1.1 + 2) : ℕ) : ℂ) := by
        linear_combination 4 * hc
      have hnat : p.1.1.1.1 * (p.1.1.1.1 + 2) = q.1.1.1.1 * (q.1.1.1.1 + 2) := Nat.cast_injective heq
      exact hJ (Fin.ext (by nlinarith))
    exact (mul_eq_zero.mp (by linear_combination -hsym)).resolve_left hdiff
  · push_neg at hJ
    by_cases ha : p.1.1.2 ≠ q.1.1.2
    · have hsym := vecInner_mulVec ((S12 n).casimir)
        (ladderVec3 n p.1.1.1.1 p.1.1.2 p.2.1) (ladderVec3 n q.1.1.1.1 q.1.1.2 q.2.1)
      have hS12H : ((S12 n).casimir)ᴴ = (S12 n).casimir := by
        rw [S12_casimir_eq, kron2_conjTranspose, casimirS2_conjTranspose, Matrix.conjTranspose_one]
      rw [hS12H, S12sq_mulVec_ladderVec3, S12sq_mulVec_ladderVec3] at hsym
      have hL : vecInner (((p.1.1.2.1 * (p.1.1.2.1 + 1) : ℕ) : ℂ) • ladderVec3 n p.1.1.1.1 p.1.1.2 p.2.1)
          (ladderVec3 n q.1.1.1.1 q.1.1.2 q.2.1) =
          ((p.1.1.2.1 * (p.1.1.2.1 + 1) : ℕ) : ℂ) *
            vecInner (ladderVec3 n p.1.1.1.1 p.1.1.2 p.2.1) (ladderVec3 n q.1.1.1.1 q.1.1.2 q.2.1) := by
        unfold vecInner; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun x _ => ?_)
        simp [mul_assoc]
      have hR : vecInner (ladderVec3 n p.1.1.1.1 p.1.1.2 p.2.1)
          (((q.1.1.2.1 * (q.1.1.2.1 + 1) : ℕ) : ℂ) • ladderVec3 n q.1.1.1.1 q.1.1.2 q.2.1) =
          ((q.1.1.2.1 * (q.1.1.2.1 + 1) : ℕ) : ℂ) *
            vecInner (ladderVec3 n p.1.1.1.1 p.1.1.2 p.2.1) (ladderVec3 n q.1.1.1.1 q.1.1.2 q.2.1) := by
        unfold vecInner; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun x _ => ?_)
        simp; ring
      rw [hL, hR] at hsym
      have hdiff : ((p.1.1.2.1 * (p.1.1.2.1 + 1) : ℕ) : ℂ) - ((q.1.1.2.1 * (q.1.1.2.1 + 1) : ℕ) : ℂ) ≠ 0 := by
        intro hc
        have hnat : p.1.1.2.1 * (p.1.1.2.1 + 1) = q.1.1.2.1 * (q.1.1.2.1 + 1) :=
          Nat.cast_injective (sub_eq_zero.mp hc)
        exact ha (Fin.ext (by nlinarith))
      exact (mul_eq_zero.mp (by linear_combination -hsym)).resolve_left hdiff
    · push_neg at ha
      have hsec : p.1 = q.1 := Subtype.ext (Prod.ext hJ ha)
      have hr : p.2.1 ≠ q.2.1 := by
        intro hreq
        rcases p with ⟨sp, rp⟩; rcases q with ⟨sq, rq⟩
        dsimp only at hsec hreq; subst hsec
        exact hne (by congr 1; exact Fin.ext hreq)
      have hsym := vecInner_mulVec ((S123 n).z)
        (ladderVec3 n p.1.1.1.1 p.1.1.2 p.2.1) (ladderVec3 n q.1.1.1.1 q.1.1.2 q.2.1)
      rw [S123_z_conjTranspose, S123z_mulVec_ladderVec3 p.1.2, S123z_mulVec_ladderVec3 q.1.2] at hsym
      have hL : vecInner ((((p.1.1.1.1 : ℂ) / 2 - (p.2.1 : ℂ))) • ladderVec3 n p.1.1.1.1 p.1.1.2 p.2.1)
          (ladderVec3 n q.1.1.1.1 q.1.1.2 q.2.1) =
          ((p.1.1.1.1 : ℂ) / 2 - (p.2.1 : ℂ)) *
            vecInner (ladderVec3 n p.1.1.1.1 p.1.1.2 p.2.1) (ladderVec3 n q.1.1.1.1 q.1.1.2 q.2.1) := by
        unfold vecInner; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun x _ => ?_)
        simp [mul_assoc]
      have hR : vecInner (ladderVec3 n p.1.1.1.1 p.1.1.2 p.2.1)
          ((((q.1.1.1.1 : ℂ) / 2 - (q.2.1 : ℂ))) • ladderVec3 n q.1.1.1.1 q.1.1.2 q.2.1) =
          ((q.1.1.1.1 : ℂ) / 2 - (q.2.1 : ℂ)) *
            vecInner (ladderVec3 n p.1.1.1.1 p.1.1.2 p.2.1) (ladderVec3 n q.1.1.1.1 q.1.1.2 q.2.1) := by
        unfold vecInner; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun x _ => ?_)
        simp; ring
      rw [hL, hR] at hsym
      have hJeq : (p.1.1.1.1 : ℂ) = (q.1.1.1.1 : ℂ) := by rw [hJ]
      have hdiff : ((p.1.1.1.1 : ℂ) / 2 - (p.2.1 : ℂ)) - ((q.1.1.1.1 : ℂ) / 2 - (q.2.1 : ℂ)) ≠ 0 := by
        rw [hJeq]; intro hc
        have : (p.2.1 : ℂ) = (q.2.1 : ℂ) := by linear_combination -hc
        exact hr (Nat.cast_injective this)
      exact (mul_eq_zero.mp (by linear_combination -hsym)).resolve_left hdiff

lemma ladderVec3_linearIndependent (n : ℕ) :
    LinearIndependent ℂ (fun idx : LadderIdx3 n => ladderVec3 n idx.1.1.1.1 idx.1.1.2 idx.2.1) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc idx
  have h0 : vecInner (ladderVec3 n idx.1.1.1.1 idx.1.1.2 idx.2.1)
      (∑ j : LadderIdx3 n, c j • ladderVec3 n j.1.1.1.1 j.1.1.2 j.2.1) = 0 := by
    rw [hc]; unfold vecInner; simp
  have hexp : vecInner (ladderVec3 n idx.1.1.1.1 idx.1.1.2 idx.2.1)
      (∑ j : LadderIdx3 n, c j • ladderVec3 n j.1.1.1.1 j.1.1.2 j.2.1) =
      ∑ j : LadderIdx3 n, c j *
        vecInner (ladderVec3 n idx.1.1.1.1 idx.1.1.2 idx.2.1) (ladderVec3 n j.1.1.1.1 j.1.1.2 j.2.1) := by
    unfold vecInner
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun j _ => by
      exact Finset.sum_congr rfl (fun _ _ => by ring))
  rw [hexp, Finset.sum_eq_single idx] at h0
  · exact (mul_eq_zero.mp h0).resolve_right (ladderVec3_norm_sq_ne_zero idx.1.2 idx.2.1 (Nat.lt_succ_iff.mp idx.2.2))
  · intro j _ hne; rw [ladderVec3_orthogonal n idx j (Ne.symm hne), mul_zero]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- Dimension count: `∑_{(J2, a) valid} (J2 + 1) = (n + 1)³`. -/
lemma card_ladderIdx3 (n : ℕ) : Fintype.card (LadderIdx3 n) = (n + 1) * (n + 1) * (n + 1) := by
  rw [Fintype.card_sigma]
  have hfib : ∀ a : Fin (n + 1),
      (∑ J2 ∈ (Finset.univ : Finset (Fin (3 * n + 1))).filter (fun J2 => IsValidPair3 n J2.1 a.1),
        (J2.1 + 1)) = (2 * a.1 + 1) * (n + 1) := by
    intro a
    -- Re-index valid `J2` by `k ∈ Fin (min (2*a) n + 1)` via `J2 = |2*a - n| + 2*k`!
    -- Wait: the number of terms is `m + 1` where `m = min (2 * a.1) n`, and the first term is
    -- `lo = max (2 * a.1) n - min (2 * a.1) n`, and the last term is `2 * a.1 + n`!
    -- Check sum: `∑_{k=0}^{m} (lo + 2*k + 1) = (m + 1) * (lo + m + 1) = (min(2a,n) + 1) * (max(2a,n) + 1) = (2a + 1) * (n + 1)`!!
    let lo : ℕ := if 2 * a.1 ≤ n then n - 2 * a.1 else 2 * a.1 - n
    let m : ℕ := min (2 * a.1) n
    have hbij : (∑ J2 ∈ (Finset.univ : Finset (Fin (3 * n + 1))).filter (fun J2 => IsValidPair3 n J2.1 a.1),
        (J2.1 + 1)) = ∑ k : Fin (m + 1), (lo + 2 * k.1 + 1) := by
      refine Finset.sum_bij (fun J2 hJ2 => ⟨(J2.1 - lo) / 2, by
          have hmem := (Finset.mem_filter.mp hJ2).2
          rcases hmem with ⟨_, _, h1, h2, h3⟩
          dsimp only [lo, m]; split_ifs <;> omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun J2₁ h1 J2₂ h2 heq => by
          have hv1 := (Finset.mem_filter.mp h1).2
          have hv2 := (Finset.mem_filter.mp h2).2
          have hval := congrArg Fin.val heq
          dsimp only [lo] at hval
          rcases hv1 with ⟨_, hp1, ha1, hb1, hc1⟩
          rcases hv2 with ⟨_, hp2, ha2, hb2, hc2⟩
          apply Fin.ext
          split_ifs at hval <;> omega)
        (fun k _ => by
          refine ⟨⟨lo + 2 * k.1, by dsimp only [lo, m]; split_ifs <;> omega⟩, ?_, ?_⟩
          · rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            unfold IsValidPair3
            dsimp only [lo, m]; split_ifs <;> omega
          · apply Fin.ext; dsimp only; omega)
        (fun J2 hJ2 => by
          have hv := (Finset.mem_filter.mp hJ2).2
          rcases hv with ⟨_, hp, h1, h2, h3⟩
          dsimp only [lo]; split_ifs <;> omega)
    rw [hbij]
    have hsum_k : ∑ k : Fin (m + 1), (lo + 2 * k.1 + 1) = (m + 1) * (lo + m + 1) := by
      clear hbij
      induction m with
      | zero => simp
      | succ m' ih =>
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih]; ring
    rw [hsum_k]
    dsimp only [lo, m]
    by_cases hle : 2 * a.1 ≤ n
    · rw [if_pos hle, min_eq_left hle]
      have : n - 2 * a.1 + 2 * a.1 + 1 = n + 1 := by omega
      rw [this]
    · rw [if_neg hle, min_eq_right (le_of_not_ge hle)]
      have : 2 * a.1 - n + n + 1 = 2 * a.1 + 1 := by omega
      rw [this, mul_comm]
  have htot : (∑ s : Sector3 n, (s.1.1.1 + 1)) =
      ∑ a : Fin (n + 1), ∑ J2 ∈ (Finset.univ : Finset (Fin (3 * n + 1))).filter
        (fun J2 => IsValidPair3 n J2.1 a.1), (J2.1 + 1) := by
    have hsub : (∑ p ∈ (Finset.univ : Finset (Fin (3 * n + 1) × Fin (n + 1))).filter
        (fun p => IsValidPair3 n p.1.1 p.2.1), (p.1.1 + 1)) =
        ∑ s : Sector3 n, (s.1.1.1 + 1) :=
      Finset.sum_subtype (p := fun p : Fin (3 * n + 1) × Fin (n + 1) =>
        IsValidPair3 n p.1.1 p.2.1)
        ((Finset.univ : Finset (Fin (3 * n + 1) × Fin (n + 1))).filter
          (fun p => IsValidPair3 n p.1.1 p.2.1))
        (by intro x; simp) (fun p => p.1.1 + 1)
    rw [← hsub, Finset.sum_filter, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.sum_filter]
  calc ∑ s : Sector3 n, Fintype.card (Fin (s.1.1.1 + 1))
      = ∑ s : Sector3 n, (s.1.1.1 + 1) := by simp
    _ = ∑ a : Fin (n + 1), (2 * a.1 + 1) * (n + 1) := by
          rw [htot]; exact Finset.sum_congr rfl (fun a _ => hfib a)
    _ = (∑ a : Fin (n + 1), (2 * a.1 + 1)) * (n + 1) := by rw [← Finset.sum_mul]
    _ = (n + 1) * (n + 1) * (n + 1) := by
          have hsq : ∑ a : Fin (n + 1), (2 * a.1 + 1) = (n + 1) * (n + 1) := by
            have := card_ladderIdx n
            rw [Fintype.card_sigma] at this
            simpa using this
          rw [hsq]

instance (n : ℕ) : Nonempty (LadderIdx3 n) :=
  ⟨⟨⟨(⟨n, by omega⟩, ⟨0, Nat.succ_pos _⟩),
    by refine ⟨Nat.zero_le n, rfl, ?_, ?_, ?_⟩ <;> dsimp only <;> omega⟩, ⟨0, Nat.succ_pos _⟩⟩⟩

noncomputable def ladderBasis3 (n : ℕ) : Module.Basis (LadderIdx3 n) ℂ (Idx3 n → ℂ) :=
  basisOfLinearIndependentOfCardEqFinrank (ladderVec3_linearIndependent n)
    (by
      rw [card_ladderIdx3, Module.finrank_pi, Fintype.card_prod, Fintype.card_prod,
        Fintype.card_fin, mul_assoc])

lemma ladderBasis3_apply (n : ℕ) (idx : LadderIdx3 n) :
    ladderBasis3 n idx = ladderVec3 n idx.1.1.1.1 idx.1.1.2 idx.2.1 := by
  simp [ladderBasis3]

lemma eq_of_mulVec_ladderVec3 {n : ℕ} (A B : Matrix (Idx3 n) (Idx3 n) ℂ)
    (h : ∀ idx : LadderIdx3 n,
      A.mulVec (ladderVec3 n idx.1.1.1.1 idx.1.1.2 idx.2.1) =
      B.mulVec (ladderVec3 n idx.1.1.1.1 idx.1.1.2 idx.2.1)) : A = B := by
  have hlin : Matrix.toLin' A = Matrix.toLin' B :=
    (ladderBasis3 n).ext (fun idx => by
      simp only [Matrix.toLin'_apply, ladderBasis3_apply]; exact h idx)
  exact Matrix.toLin'.injective hlin

/-! ### Spectral Projectors `proj3 n s` and Schur's Lemma -/

/-- Orthogonal spectral projector onto the irreducible `su(2)`-subspace `W_{J2, a}` of spin `J = J2 / 2`
and first-two-copy spin `a`. -/
noncomputable def proj3 (n : ℕ) (s : Sector3 n) : Matrix (Idx3 n) (Idx3 n) ℂ :=
  Matrix.of fun p q =>
    ∑ r : Fin (s.1.1.1 + 1),
      (vecInner (ladderVec3 n s.1.1.1 s.1.2 r.1) (ladderVec3 n s.1.1.1 s.1.2 r.1))⁻¹ *
      (ladderVec3 n s.1.1.1 s.1.2 r.1 p * star (ladderVec3 n s.1.1.1 s.1.2 r.1 q))

lemma proj3_mulVec_ladderVec3 (n : ℕ) (s t : Sector3 n) (r : Fin (t.1.1.1 + 1)) :
    (proj3 n s).mulVec (ladderVec3 n t.1.1.1 t.1.2 r.1) =
    if s = t then ladderVec3 n t.1.1.1 t.1.2 r.1 else 0 := by
  funext p
  simp only [Matrix.mulVec, dotProduct, proj3, Matrix.of_apply]
  have hswap : ∑ q : Idx3 n,
      (∑ k : Fin (s.1.1.1 + 1),
        (vecInner (ladderVec3 n s.1.1.1 s.1.2 k.1) (ladderVec3 n s.1.1.1 s.1.2 k.1))⁻¹ *
        (ladderVec3 n s.1.1.1 s.1.2 k.1 p * star (ladderVec3 n s.1.1.1 s.1.2 k.1 q))) *
      ladderVec3 n t.1.1.1 t.1.2 r.1 q =
      ∑ k : Fin (s.1.1.1 + 1),
        (vecInner (ladderVec3 n s.1.1.1 s.1.2 k.1) (ladderVec3 n s.1.1.1 s.1.2 k.1))⁻¹ *
        ladderVec3 n s.1.1.1 s.1.2 k.1 p *
        vecInner (ladderVec3 n s.1.1.1 s.1.2 k.1) (ladderVec3 n t.1.1.1 t.1.2 r.1) := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    unfold vecInner
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun q _ => by ring)
  rw [hswap]
  split_ifs with hst
  · subst hst
    rw [Finset.sum_eq_single r]
    · have hne := ladderVec3_norm_sq_ne_zero s.2 r.1 (Nat.lt_succ_iff.mp r.2)
      field_simp [hne]
    · intro k _ hne
      have : (⟨s, k⟩ : LadderIdx3 n) ≠ ⟨s, r⟩ := fun h => hne (by simpa using h)
      rw [ladderVec3_orthogonal n ⟨s, k⟩ ⟨s, r⟩ this, mul_zero]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · refine Finset.sum_eq_zero (fun k _ => ?_)
    have : (⟨s, k⟩ : LadderIdx3 n) ≠ ⟨t, r⟩ := fun h => hst (congrArg Sigma.fst h)
    rw [ladderVec3_orthogonal n ⟨s, k⟩ ⟨t, r⟩ this, mul_zero]

lemma proj3_mul_proj3 (n : ℕ) (s t : Sector3 n) :
    proj3 n s * proj3 n t = if s = t then proj3 n s else 0 := by
  apply eq_of_mulVec_ladderVec3
  intro ⟨u, r⟩
  rw [← Matrix.mulVec_mulVec, proj3_mulVec_ladderVec3]
  split_ifs with h1 h2 h3
  · subst h1; subst h2; rw [proj3_mulVec_ladderVec3, if_pos rfl]
  · subst h1; rw [proj3_mulVec_ladderVec3, if_neg h2, Matrix.zero_mulVec]
  · subst h3; rw [Matrix.mulVec_zero, proj3_mulVec_ladderVec3, if_neg h1]
  · rw [Matrix.mulVec_zero, Matrix.zero_mulVec]

lemma sum_proj3 (n : ℕ) : (∑ s : Sector3 n, proj3 n s) = 1 := by
  apply eq_of_mulVec_ladderVec3
  intro ⟨u, r⟩
  have hsum : (∑ s : Sector3 n, proj3 n s).mulVec (ladderVec3 n u.1.1.1 u.1.2 r.1) =
      ∑ s : Sector3 n, (proj3 n s).mulVec (ladderVec3 n u.1.1.1 u.1.2 r.1) := by
    funext p
    simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_apply, Finset.sum_mul]
    exact Finset.sum_comm
  rw [hsum, Matrix.one_mulVec]
  rw [Finset.sum_eq_single u]
  · rw [proj3_mulVec_ladderVec3, if_pos rfl]
  · intro s _ hne; rw [proj3_mulVec_ladderVec3, if_neg hne]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

lemma proj3_conjTranspose (n : ℕ) (s : Sector3 n) : (proj3 n s)ᴴ = proj3 n s := by
  ext p q
  simp only [Matrix.conjTranspose_apply, proj3, Matrix.of_apply, star_sum, star_mul', star_inv₀,
    star_star]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  have hreal : star (vecInner (ladderVec3 n s.1.1.1 s.1.2 r.1) (ladderVec3 n s.1.1.1 s.1.2 r.1)) =
      vecInner (ladderVec3 n s.1.1.1 s.1.2 r.1) (ladderVec3 n s.1.1.1 s.1.2 r.1) := by
    unfold vecInner; simp only [star_sum, star_mul', star_star]
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  rw [hreal]; ring

lemma proj3_trace (n : ℕ) (s : Sector3 n) : (proj3 n s).trace = ((s.1.1.1 + 1 : ℕ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, proj3, Matrix.of_apply]
  rw [Finset.sum_comm]
  have hterm : ∀ r : Fin (s.1.1.1 + 1),
      ∑ p : Idx3 n,
        (vecInner (ladderVec3 n s.1.1.1 s.1.2 r.1) (ladderVec3 n s.1.1.1 s.1.2 r.1))⁻¹ *
        (ladderVec3 n s.1.1.1 s.1.2 r.1 p * star (ladderVec3 n s.1.1.1 s.1.2 r.1 p)) = 1 := by
    intro r
    rw [← Finset.mul_sum]
    have hs : ∑ p : Idx3 n, ladderVec3 n s.1.1.1 s.1.2 r.1 p * star (ladderVec3 n s.1.1.1 s.1.2 r.1 p) =
        vecInner (ladderVec3 n s.1.1.1 s.1.2 r.1) (ladderVec3 n s.1.1.1 s.1.2 r.1) := by
      unfold vecInner; exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
    rw [hs, inv_mul_cancel₀ (ladderVec3_norm_sq_ne_zero s.2 r.1 (Nat.lt_succ_iff.mp r.2))]
  rw [Finset.sum_congr rfl (fun r _ => hterm r)]
  simp

lemma S12_casimir_mul_proj3 (n : ℕ) (s : Sector3 n) :
    (S12 n).casimir * proj3 n s = ((s.1.2.1 * (s.1.2.1 + 1) : ℕ) : ℂ) • proj3 n s := by
  apply eq_of_mulVec_ladderVec3
  intro ⟨u, r⟩
  rw [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, proj3_mulVec_ladderVec3]
  split_ifs with h
  · subst h; exact S12sq_mulVec_ladderVec3 r.1
  · simp

lemma proj3_mul_S12_casimir (n : ℕ) (s : Sector3 n) :
    proj3 n s * (S12 n).casimir = ((s.1.2.1 * (s.1.2.1 + 1) : ℕ) : ℂ) • proj3 n s := by
  have h := congrArg Matrix.conjTranspose (S12_casimir_mul_proj3 n s)
  have hH : ((S12 n).casimir)ᴴ = (S12 n).casimir := by
    rw [S12_casimir_eq, kron2_conjTranspose, casimirS2_conjTranspose, Matrix.conjTranspose_one]
  simpa [Matrix.conjTranspose_mul, proj3_conjTranspose, hH] using h

lemma S123_casimir_mul_proj3 (n : ℕ) (s : Sector3 n) :
    (S123 n).casimir * proj3 n s = (((s.1.1.1 * (s.1.1.1 + 2) : ℕ) : ℂ) / 4) • proj3 n s := by
  apply eq_of_mulVec_ladderVec3
  intro ⟨u, r⟩
  rw [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, proj3_mulVec_ladderVec3]
  split_ifs with h
  · subst h; exact S123sq_mulVec_ladderVec3 s.2 r.1
  · simp

lemma proj3_mul_S123_casimir (n : ℕ) (s : Sector3 n) :
    proj3 n s * (S123 n).casimir = (((s.1.1.1 * (s.1.1.1 + 2) : ℕ) : ℂ) / 4) • proj3 n s := by
  have h := congrArg Matrix.conjTranspose (S123_casimir_mul_proj3 n s)
  have hstar : star ((((s.1.1.1 * (s.1.1.1 + 2) : ℕ) : ℂ) / 4)) =
      (((s.1.1.1 * (s.1.1.1 + 2) : ℕ) : ℂ) / 4) := by simp
  simpa [Matrix.conjTranspose_mul, proj3_conjTranspose, S123_casimir_conjTranspose, hstar] using h

lemma swap12_mul_proj3 (n : ℕ) (s : Sector3 n) :
    swap12 n * proj3 n s = ((-1 : ℂ) ^ (n - s.1.2.1)) • proj3 n s := by
  apply eq_of_mulVec_ladderVec3
  intro ⟨u, r⟩
  rw [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, proj3_mulVec_ladderVec3]
  split_ifs with h
  · subst h; exact swap12_mulVec_ladderVec3 r.1
  · simp

lemma comm_S123m_proj3 (n : ℕ) (s : Sector3 n) : S123m n * proj3 n s = proj3 n s * S123m n := by
  apply eq_of_mulVec_ladderVec3
  intro ⟨u, r⟩
  dsimp only
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, proj3_mulVec_ladderVec3]
  have hstep : (S123m n).mulVec (ladderVec3 n u.1.1.1 u.1.2 r.1) =
      ladderVec3 n u.1.1.1 u.1.2 (r.1 + 1) := by
    unfold ladderVec3; rw [pow_succ', ← Matrix.mulVec_mulVec]
  rw [hstep]
  by_cases hlast : r.1 + 1 < u.1.1.1 + 1
  · let r' : Fin (u.1.1.1 + 1) := ⟨r.1 + 1, hlast⟩
    have hr' : (r'.1 : ℕ) = r.1 + 1 := rfl
    rw [← hr', proj3_mulVec_ladderVec3]
    split_ifs with hsu
    · rw [hstep, hr']
    · exact Matrix.mulVec_zero _
  · have hreq : r.1 = u.1.1.1 := by omega
    have hzero : ladderVec3 n u.1.1.1 u.1.2 (u.1.1.1 + 1) = 0 := by
      have horth : ∀ j : LadderIdx3 n,
          vecInner (ladderVec3 n j.1.1.1.1 j.1.1.2 j.2.1) (ladderVec3 n u.1.1.1 u.1.2 (u.1.1.1 + 1)) = 0 := by
        intro j
        by_cases hJ : j.1.1.1 ≠ u.1.1
        · have hsym := vecInner_mulVec ((S123 n).casimir)
            (ladderVec3 n j.1.1.1.1 j.1.1.2 j.2.1) (ladderVec3 n u.1.1.1 u.1.2 (u.1.1.1 + 1))
          rw [S123_casimir_conjTranspose, S123sq_mulVec_ladderVec3 j.1.2,
            S123sq_mulVec_ladderVec3 u.2] at hsym
          have hL : vecInner ((((j.1.1.1.1 * (j.1.1.1.1 + 2) : ℕ) : ℂ) / 4) •
                ladderVec3 n j.1.1.1.1 j.1.1.2 j.2.1) (ladderVec3 n u.1.1.1 u.1.2 (u.1.1.1 + 1)) =
              (((j.1.1.1.1 * (j.1.1.1.1 + 2) : ℕ) : ℂ) / 4) *
                vecInner (ladderVec3 n j.1.1.1.1 j.1.1.2 j.2.1) (ladderVec3 n u.1.1.1 u.1.2 (u.1.1.1 + 1)) := by
            unfold vecInner; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by simp [mul_assoc])
          have hR : vecInner (ladderVec3 n j.1.1.1.1 j.1.1.2 j.2.1)
              ((((u.1.1.1 * (u.1.1.1 + 2) : ℕ) : ℂ) / 4) • ladderVec3 n u.1.1.1 u.1.2 (u.1.1.1 + 1)) =
              (((u.1.1.1 * (u.1.1.1 + 2) : ℕ) : ℂ) / 4) *
                vecInner (ladderVec3 n j.1.1.1.1 j.1.1.2 j.2.1) (ladderVec3 n u.1.1.1 u.1.2 (u.1.1.1 + 1)) := by
            unfold vecInner; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by simp; ring)
          rw [hL, hR] at hsym
          have hdiff : (((j.1.1.1.1 * (j.1.1.1.1 + 2) : ℕ) : ℂ) / 4) -
              (((u.1.1.1 * (u.1.1.1 + 2) : ℕ) : ℂ) / 4) ≠ 0 := by
            intro hc
            have hnat : j.1.1.1.1 * (j.1.1.1.1 + 2) = u.1.1.1 * (u.1.1.1 + 2) :=
              Nat.cast_injective (by linear_combination (4 : ℂ) * hc)
            exact hJ (Fin.ext (by nlinarith))
          exact (mul_eq_zero.mp (by linear_combination -hsym)).resolve_left hdiff
        · push Not at hJ
          have hsym := vecInner_mulVec ((S123 n).z)
            (ladderVec3 n j.1.1.1.1 j.1.1.2 j.2.1) (ladderVec3 n u.1.1.1 u.1.2 (u.1.1.1 + 1))
          rw [S123_z_conjTranspose, S123z_mulVec_ladderVec3 j.1.2, S123z_mulVec_ladderVec3 u.2] at hsym
          have hL : vecInner ((((j.1.1.1.1 : ℂ) / 2 - (j.2.1 : ℂ))) •
                ladderVec3 n j.1.1.1.1 j.1.1.2 j.2.1) (ladderVec3 n u.1.1.1 u.1.2 (u.1.1.1 + 1)) =
              ((j.1.1.1.1 : ℂ) / 2 - (j.2.1 : ℂ)) *
                vecInner (ladderVec3 n j.1.1.1.1 j.1.1.2 j.2.1) (ladderVec3 n u.1.1.1 u.1.2 (u.1.1.1 + 1)) := by
            unfold vecInner; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by simp [mul_assoc])
          have hR : vecInner (ladderVec3 n j.1.1.1.1 j.1.1.2 j.2.1)
              ((((u.1.1.1 : ℂ) / 2 - ((u.1.1.1 + 1 : ℕ) : ℂ))) • ladderVec3 n u.1.1.1 u.1.2 (u.1.1.1 + 1)) =
              ((u.1.1.1 : ℂ) / 2 - ((u.1.1.1 + 1 : ℕ) : ℂ)) *
                vecInner (ladderVec3 n j.1.1.1.1 j.1.1.2 j.2.1) (ladderVec3 n u.1.1.1 u.1.2 (u.1.1.1 + 1)) := by
            unfold vecInner; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by simp; ring)
          rw [hL, hR] at hsym
          have hJeq : (j.1.1.1.1 : ℂ) = (u.1.1.1 : ℂ) := by rw [hJ]
          have hdiff : ((j.1.1.1.1 : ℂ) / 2 - (j.2.1 : ℂ)) -
              ((u.1.1.1 : ℂ) / 2 - ((u.1.1.1 + 1 : ℕ) : ℂ)) ≠ 0 := by
            rw [hJeq]; intro hc
            have hnat : j.2.1 = u.1.1.1 + 1 := Nat.cast_injective (by linear_combination -hc)
            have hjlt : j.2.1 < u.1.1.1 + 1 := by rw [← hJ]; exact j.2.2
            omega
          exact (mul_eq_zero.mp (by linear_combination -hsym)).resolve_left hdiff
      have hrep := ((ladderBasis3 n).sum_repr (ladderVec3 n u.1.1.1 u.1.2 (u.1.1.1 + 1))).symm
      have hcoeff : ∀ j : LadderIdx3 n,
          (ladderBasis3 n).repr (ladderVec3 n u.1.1.1 u.1.2 (u.1.1.1 + 1)) j = 0 := by
        intro j
        have hv := horth j
        conv_lhs at hv => rw [hrep]
        have hexp : vecInner (ladderVec3 n j.1.1.1.1 j.1.1.2 j.2.1)
            (∑ k : LadderIdx3 n, (ladderBasis3 n).repr (ladderVec3 n u.1.1.1 u.1.2 (u.1.1.1 + 1)) k •
              ladderBasis3 n k) =
            (ladderBasis3 n).repr (ladderVec3 n u.1.1.1 u.1.2 (u.1.1.1 + 1)) j *
              vecInner (ladderVec3 n j.1.1.1.1 j.1.1.2 j.2.1) (ladderVec3 n j.1.1.1.1 j.1.1.2 j.2.1) := by
          unfold vecInner
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ladderBasis3_apply]
          rw [Finset.sum_comm, Finset.sum_eq_single j]
          · exact Finset.sum_congr rfl (fun _ _ => by ring)
          · intro k _ hne
            have : ∑ x : Idx3 n, star (ladderVec3 n j.1.1.1.1 j.1.1.2 j.2.1 x) *
                ((ladderBasis3 n).repr (ladderVec3 n u.1.1.1 u.1.2 (u.1.1.1 + 1)) k *
                  ladderVec3 n k.1.1.1.1 k.1.1.2 k.2.1 x) =
                (ladderBasis3 n).repr (ladderVec3 n u.1.1.1 u.1.2 (u.1.1.1 + 1)) k *
                  vecInner (ladderVec3 n j.1.1.1.1 j.1.1.2 j.2.1) (ladderVec3 n k.1.1.1.1 k.1.1.2 k.2.1) := by
              unfold vecInner; rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
            rw [this, ladderVec3_orthogonal n j k (Ne.symm hne), mul_zero]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        rw [hexp] at hv
        exact (mul_eq_zero.mp hv).resolve_right
          (ladderVec3_norm_sq_ne_zero j.1.2 j.2.1 (Nat.lt_succ_iff.mp j.2.2))
      rw [hrep]
      exact Finset.sum_eq_zero (fun j _ => by rw [hcoeff j, zero_smul])
    have h0' : (S123m n).mulVec (ladderVec3 n u.1.1.1 u.1.2 u.1.1.1) = 0 := by
      unfold ladderVec3; rw [Matrix.mulVec_mulVec, ← pow_succ']; exact hzero
    rw [hreq, hzero, Matrix.mulVec_zero]
    split_ifs
    · exact h0'
    · exact Matrix.mulVec_zero _

lemma comm_S123p_proj3 (n : ℕ) (s : Sector3 n) : S123p n * proj3 n s = proj3 n s * S123p n := by
  have h := congrArg Matrix.conjTranspose (comm_S123m_proj3 n s)
  simpa [Matrix.conjTranspose_mul, S123m_conjTranspose, proj3_conjTranspose] using h.symm

lemma comm_S123z_proj3 (n : ℕ) (s : Sector3 n) : (S123 n).z * proj3 n s = proj3 n s * (S123 n).z := by
  apply eq_of_mulVec_ladderVec3
  intro ⟨u, r⟩
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, proj3_mulVec_ladderVec3,
    S123z_mulVec_ladderVec3 u.2, Matrix.mulVec_smul, proj3_mulVec_ladderVec3]
  split_ifs with h
  · subst h; exact S123z_mulVec_ladderVec3 s.2 r.1
  · simp

lemma comm_S123_xyz_proj3 (n : ℕ) (s : Sector3 n) :
    (S123 n).x * proj3 n s = proj3 n s * (S123 n).x ∧
    (S123 n).y * proj3 n s = proj3 n s * (S123 n).y ∧
    (S123 n).z * proj3 n s = proj3 n s * (S123 n).z := by
  refine ⟨?_, ?_, comm_S123z_proj3 n s⟩
  · rw [S123_x_eq, smul_mul_assoc, mul_smul_comm, Matrix.add_mul, Matrix.mul_add,
      comm_S123p_proj3, comm_S123m_proj3]
  · rw [S123_y_eq, smul_mul_assoc, mul_smul_comm, Matrix.sub_mul, Matrix.mul_sub,
      comm_S123p_proj3, comm_S123m_proj3]

/-- **Schur's Lemma on `proj3 n s`**: Any 3-copy matrix `M` commuting with `S123.{x,y,z}` acts
as a scalar multiple of the identity on `range(proj3 n s)`, and maps `range(proj3 n t)` to
`range(proj3 n s)` only when `s.1.1 = t.1.1` (equal total spin `J2`) via a single scalar on
the ladder vectors `ladderVec3`. -/
lemma schur_proj3_intertwine {n : ℕ} {M : Matrix (Idx3 n) (Idx3 n) ℂ}
    (hMx : M * (S123 n).x = (S123 n).x * M)
    (hMy : M * (S123 n).y = (S123 n).y * M)
    (hMz : M * (S123 n).z = (S123 n).z * M)
    (s t : Sector3 n) (hJ : s.1.1 = t.1.1) :
    ∃ c : ℂ, ∀ r : Fin (t.1.1.1 + 1),
      (proj3 n s * M * proj3 n t).mulVec (ladderVec3 n t.1.1.1 t.1.2 r.1) =
      c • ladderVec3 n s.1.1.1 s.1.2 r.1 := by
  have hMm : M * S123m n = S123m n * M := by
    have hSm : S123m n = (S123 n).x - Complex.I • (S123 n).y := by
      rw [S123_x_eq, S123_y_eq]
      have hI : Complex.I * (-Complex.I / 2) = 1 / 2 := by
        have := Complex.I_mul_I; linear_combination -(1 / 2 : ℂ) * this
      rw [smul_smul, hI]; module
    rw [hSm, Matrix.mul_sub, Matrix.sub_mul, mul_smul_comm, smul_mul_assoc, hMx, hMy]
  let A := proj3 n s * M * proj3 n t
  have hAm : A * S123m n = S123m n * A := by
    dsimp only [A]
    calc proj3 n s * M * proj3 n t * S123m n
        = proj3 n s * M * (proj3 n t * S123m n) := by rw [Matrix.mul_assoc]
      _ = proj3 n s * M * (S123m n * proj3 n t) := by rw [comm_S123m_proj3]
      _ = proj3 n s * (M * S123m n) * proj3 n t := by simp only [Matrix.mul_assoc]
      _ = proj3 n s * (S123m n * M) * proj3 n t := by rw [hMm]
      _ = (proj3 n s * S123m n) * M * proj3 n t := by simp only [Matrix.mul_assoc]
      _ = (S123m n * proj3 n s) * M * proj3 n t := by rw [comm_S123m_proj3]
      _ = S123m n * (proj3 n s * M * proj3 n t) := by simp only [Matrix.mul_assoc]
  have hAz : A * (S123 n).z = (S123 n).z * A := by
    dsimp only [A]
    calc proj3 n s * M * proj3 n t * (S123 n).z
        = proj3 n s * M * (proj3 n t * (S123 n).z) := by rw [Matrix.mul_assoc]
      _ = proj3 n s * M * ((S123 n).z * proj3 n t) := by rw [comm_S123z_proj3]
      _ = proj3 n s * (M * (S123 n).z) * proj3 n t := by simp only [Matrix.mul_assoc]
      _ = proj3 n s * ((S123 n).z * M) * proj3 n t := by rw [hMz]
      _ = (proj3 n s * (S123 n).z) * M * proj3 n t := by simp only [Matrix.mul_assoc]
      _ = ((S123 n).z * proj3 n s) * M * proj3 n t := by rw [comm_S123z_proj3]
      _ = (S123 n).z * (proj3 n s * M * proj3 n t) := by simp only [Matrix.mul_assoc]
  let v := A.mulVec (hwVec3 n t.1.1.1 t.1.2)
  have hrep := ((ladderBasis3 n).sum_repr v).symm
  let r0 : Fin (s.1.1.1 + 1) := ⟨0, Nat.succ_pos _⟩
  refine ⟨(ladderBasis3 n).repr v ⟨s, r0⟩, ?_⟩
  have hv_eq : v = (ladderBasis3 n).repr v ⟨s, r0⟩ • hwVec3 n s.1.1.1 s.1.2 := by
    have hcoeff0 : ∀ j : LadderIdx3 n, j ≠ ⟨s, r0⟩ → (ladderBasis3 n).repr v j = 0 := by
      intro j hne
      have horth : vecInner (ladderVec3 n j.1.1.1.1 j.1.1.2 j.2.1) v = 0 := by
        by_cases hjs : j.1 ≠ s
        · have h1 : (proj3 n s).mulVec v = v := by
            dsimp only [v, A]; rw [Matrix.mulVec_mulVec]
            have : proj3 n s * (proj3 n s * M * proj3 n t) = proj3 n s * M * proj3 n t := by
              rw [← Matrix.mul_assoc (proj3 n s), ← Matrix.mul_assoc (proj3 n s), proj3_mul_proj3,
                if_pos rfl]
            rw [this]
          rw [← h1, vecInner_mulVec, proj3_conjTranspose, proj3_mulVec_ladderVec3, if_neg (Ne.symm hjs)]
          unfold vecInner; simp
        · push Not at hjs
          have hjr : j.2.1 ≠ 0 := by
            intro h0
            rcases j with ⟨sj, rj⟩; dsimp only at hjs h0; subst hjs
            exact hne (by congr 1; exact Fin.ext h0)
          have hsym := vecInner_mulVec ((S123 n).z) (ladderVec3 n j.1.1.1.1 j.1.1.2 j.2.1) v
          have hvz : ((S123 n).z).mulVec v = ((t.1.1.1 : ℂ) / 2) • v := by
            dsimp only [v]; rw [Matrix.mulVec_mulVec, ← hAz, ← Matrix.mulVec_mulVec,
              S123z_mulVec_hwVec3 t.2, Matrix.mulVec_smul]
          rw [S123_z_conjTranspose, S123z_mulVec_ladderVec3 j.1.2, hvz] at hsym
          have hL : vecInner ((((j.1.1.1.1 : ℂ) / 2 - (j.2.1 : ℂ))) •
                ladderVec3 n j.1.1.1.1 j.1.1.2 j.2.1) v =
              ((j.1.1.1.1 : ℂ) / 2 - (j.2.1 : ℂ)) * vecInner (ladderVec3 n j.1.1.1.1 j.1.1.2 j.2.1) v := by
            unfold vecInner; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by simp [mul_assoc])
          have hR : vecInner (ladderVec3 n j.1.1.1.1 j.1.1.2 j.2.1) ((((t.1.1.1 : ℂ) / 2)) • v) =
              ((t.1.1.1 : ℂ) / 2) * vecInner (ladderVec3 n j.1.1.1.1 j.1.1.2 j.2.1) v := by
            unfold vecInner; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun _ _ => by simp; ring)
          rw [hL, hR] at hsym
          have hJeq : (j.1.1.1.1 : ℂ) = (t.1.1.1 : ℂ) := by rw [hjs, hJ]
          have hdiff : ((j.1.1.1.1 : ℂ) / 2 - (j.2.1 : ℂ)) - ((t.1.1.1 : ℂ) / 2) ≠ 0 := by
            rw [hJeq]; intro hc
            have : (j.2.1 : ℂ) = 0 := by linear_combination -hc
            exact hjr (Nat.cast_injective this)
          exact (mul_eq_zero.mp (by linear_combination -hsym)).resolve_left hdiff
      conv_lhs at horth => rw [hrep]
      have hexp : vecInner (ladderVec3 n j.1.1.1.1 j.1.1.2 j.2.1)
          (∑ k : LadderIdx3 n, (ladderBasis3 n).repr v k • ladderBasis3 n k) =
          (ladderBasis3 n).repr v j *
            vecInner (ladderVec3 n j.1.1.1.1 j.1.1.2 j.2.1) (ladderVec3 n j.1.1.1.1 j.1.1.2 j.2.1) := by
        unfold vecInner
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ladderBasis3_apply]
        rw [Finset.sum_comm, Finset.sum_eq_single j]
        · exact Finset.sum_congr rfl (fun _ _ => by ring)
        · intro k _ hnek
          have : ∑ x : Idx3 n, star (ladderVec3 n j.1.1.1.1 j.1.1.2 j.2.1 x) *
              ((ladderBasis3 n).repr v k * ladderVec3 n k.1.1.1.1 k.1.1.2 k.2.1 x) =
              (ladderBasis3 n).repr v k *
                vecInner (ladderVec3 n j.1.1.1.1 j.1.1.2 j.2.1) (ladderVec3 n k.1.1.1.1 k.1.1.2 k.2.1) := by
            unfold vecInner; rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
          rw [this, ladderVec3_orthogonal n j k (Ne.symm hnek), mul_zero]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      rw [hexp] at horth
      exact (mul_eq_zero.mp horth).resolve_right
        (ladderVec3_norm_sq_ne_zero j.1.2 j.2.1 (Nat.lt_succ_iff.mp j.2.2))
    conv_lhs => rw [hrep]
    rw [Finset.sum_eq_single ⟨s, r0⟩]
    · simp only [ladderBasis3_apply, r0, ladderVec3, pow_zero, Matrix.one_mulVec]
    · intro j _ hne; rw [hcoeff0 j hne, zero_smul]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  intro r
  have hpow : ∀ k : ℕ, A.mulVec (ladderVec3 n t.1.1.1 t.1.2 k) =
      (ladderBasis3 n).repr v ⟨s, r0⟩ • ladderVec3 n s.1.1.1 s.1.2 k := by
    intro k
    induction k with
    | zero => simpa [ladderVec3] using hv_eq
    | succ k ih =>
      have h1 : ladderVec3 n t.1.1.1 t.1.2 (k + 1) = (S123m n).mulVec (ladderVec3 n t.1.1.1 t.1.2 k) := by
        unfold ladderVec3; rw [pow_succ', ← Matrix.mulVec_mulVec]
      have h2 : ladderVec3 n s.1.1.1 s.1.2 (k + 1) = (S123m n).mulVec (ladderVec3 n s.1.1.1 s.1.2 k) := by
        unfold ladderVec3; rw [pow_succ', ← Matrix.mulVec_mulVec]
      rw [h1, Matrix.mulVec_mulVec, hAm, ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, ← h2]
  exact hpow r.1

/-- **Schur's Lemma on `proj3 n s`**: Any 3-copy matrix `M` commuting with `S123.{x,y,z}` satisfies
`proj3 n s * M * proj3 n s = ((proj3 n s * M).trace / (J2 + 1)) • proj3 n s`. -/
lemma schur_proj3 {n : ℕ} {M : Matrix (Idx3 n) (Idx3 n) ℂ}
    (hMx : M * (S123 n).x = (S123 n).x * M)
    (hMy : M * (S123 n).y = (S123 n).y * M)
    (hMz : M * (S123 n).z = (S123 n).z * M)
    (s : Sector3 n) :
    proj3 n s * M * proj3 n s =
    ((proj3 n s * M).trace / ((s.1.1.1 + 1 : ℕ) : ℂ)) • proj3 n s := by
  obtain ⟨c, hc⟩ := schur_proj3_intertwine hMx hMy hMz s s rfl
  have heq : proj3 n s * M * proj3 n s = c • proj3 n s := by
    apply eq_of_mulVec_ladderVec3
    intro ⟨u, r⟩
    by_cases hu : u = s
    · subst hu
      rw [hc r, Matrix.smul_mulVec, proj3_mulVec_ladderVec3, if_pos rfl]
    · rw [Matrix.smul_mulVec, proj3_mulVec_ladderVec3, if_neg (Ne.symm hu), smul_zero,
        ← Matrix.mulVec_mulVec, proj3_mulVec_ladderVec3, if_neg (Ne.symm hu), Matrix.mulVec_zero]
  have htr : (proj3 n s * M).trace = c * ((s.1.1.1 + 1 : ℕ) : ℂ) := by
    have h1 : (proj3 n s * M * proj3 n s).trace = (proj3 n s * M).trace := by
      rw [Matrix.trace_mul_comm (proj3 n s * M) (proj3 n s), ← Matrix.mul_assoc,
        proj3_mul_proj3, if_pos rfl]
    rw [← h1, heq, Matrix.trace_smul, proj3_trace, smul_eq_mul]
  have hne : ((s.1.1.1 + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have hc_eq : c = (proj3 n s * M).trace / ((s.1.1.1 + 1 : ℕ) : ℂ) := by
    rw [htr, mul_div_cancel_right₀ _ hne]
  rw [heq, hc_eq]

/-- Any matrix `M` commuting with `S123.{x,y,z}` vanishes between sectors of different total spin `J2`. -/
lemma proj3_mul_comm_S123_mul_proj3_eq_zero {n : ℕ} {M : Matrix (Idx3 n) (Idx3 n) ℂ}
    (hMx : M * (S123 n).x = (S123 n).x * M)
    (hMy : M * (S123 n).y = (S123 n).y * M)
    (hMz : M * (S123 n).z = (S123 n).z * M)
    (s t : Sector3 n) (hJ : s.1.1 ≠ t.1.1) :
    proj3 n s * M * proj3 n t = 0 := by
  have hMc : M * (S123 n).casimir = (S123 n).casimir * M := by
    unfold Su2Triple.casimir
    simp only [Matrix.mul_add, Matrix.add_mul]
    rw [← Matrix.mul_assoc, hMx, Matrix.mul_assoc, hMx, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc M (S123 n).y, hMy, Matrix.mul_assoc (S123 n).y, hMy, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc M (S123 n).z, hMz, Matrix.mul_assoc (S123 n).z, hMz, ← Matrix.mul_assoc]
  have h1 : (((s.1.1.1 * (s.1.1.1 + 2) : ℕ) : ℂ) / 4) • (proj3 n s * M * proj3 n t) =
      (((t.1.1.1 * (t.1.1.1 + 2) : ℕ) : ℂ) / 4) • (proj3 n s * M * proj3 n t) := by
    calc (((s.1.1.1 * (s.1.1.1 + 2) : ℕ) : ℂ) / 4) • (proj3 n s * M * proj3 n t)
        = (proj3 n s * (S123 n).casimir) * M * proj3 n t := by
            rw [proj3_mul_S123_casimir, smul_mul_assoc, smul_mul_assoc]
      _ = proj3 n s * (M * (S123 n).casimir) * proj3 n t := by simp only [Matrix.mul_assoc, hMc]
      _ = proj3 n s * M * ((S123 n).casimir * proj3 n t) := by simp only [Matrix.mul_assoc]
      _ = (((t.1.1.1 * (t.1.1.1 + 2) : ℕ) : ℂ) / 4) • (proj3 n s * M * proj3 n t) := by
            rw [S123_casimir_mul_proj3, mul_smul_comm]
  have hdiff : (((s.1.1.1 * (s.1.1.1 + 2) : ℕ) : ℂ) / 4) -
      (((t.1.1.1 * (t.1.1.1 + 2) : ℕ) : ℂ) / 4) ≠ 0 := by
    intro hc
    have hnat : s.1.1.1 * (s.1.1.1 + 2) = t.1.1.1 * (t.1.1.1 + 2) :=
      Nat.cast_injective (by linear_combination (4 : ℂ) * hc)
    exact hJ (Fin.ext (by nlinarith))
  have hsub : ((((s.1.1.1 * (s.1.1.1 + 2) : ℕ) : ℂ) / 4) -
      (((t.1.1.1 * (t.1.1.1 + 2) : ℕ) : ℂ) / 4)) • (proj3 n s * M * proj3 n t) = 0 := by
    rw [sub_smul, h1, sub_self]
  exact (smul_eq_zero.mp hsub).resolve_left hdiff

end PIQEC.Lower.ThreeCopy

