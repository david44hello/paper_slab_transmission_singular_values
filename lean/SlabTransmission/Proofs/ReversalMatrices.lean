-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SlabTransmission.Defs.Core
public import SlabTransmission.Proofs.BadMatrix
public import SlabTransmission.Proofs.SingularValues
public import SlabTransmission.Proofs.SingularValuesFinDim
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

open Set Filter Topology Real Matrix Classical
open scoped Matrix Kronecker RealInnerProductSpace

noncomputable section

namespace SlabTransmission.ReversalMatrices

open SlabTransmission.SingularValues
open SlabTransmission.SingularValuesFinDim
open SlabTransmission.BadMatrix

/-! ## 1. Finite-matrix determinant and Schatten sum helpers -/

/-- For any square real matrix `X : Matrix (Fin n) (Fin n) ℝ`, the product of its `n` singular
values equals `|X.det|`. -/
theorem singProd_toEuclideanLin_eq_abs_det {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) :
    singProd (Matrix.toEuclideanLin X).toContinuousLinearMap n = |X.det| := by
  let T := (Matrix.toEuclideanLin X).toContinuousLinearMap
  have hfin : n ≤ Module.finrank ℝ (Euc n) := by simp
  obtain ⟨g, hg_orth, hg_eq⟩ := exists_orthonormal_sqrt_det_gram_eq_singProd_finDim T hfin
  rw [← hg_eq]
  let Q : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i k => (g i) k
  have hQ_orth : Q * Qᵀ = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Q, Matrix.of_apply]
    have hinner : ∑ k : Fin n, (g i) k * (g j) k = ⟪g i, g j⟫ := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [hinner]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      rw [real_inner_self_eq_norm_sq, hg_orth.1 i, one_pow]
    · simp only [hij, ↓reduceIte]
      exact hg_orth.2 hij
  have hdetQ : (Q.det) ^ 2 = 1 := by
    calc (Q.det) ^ 2 = Q.det * Qᵀ.det := by rw [Matrix.det_transpose, sq]
      _ = (Q * Qᵀ).det := (Matrix.det_mul Q Qᵀ).symm
      _ = 1 := by rw [hQ_orth, Matrix.det_one]
  have hgram : (Matrix.of fun i j : Fin n => ⟪T (g i), T (g j)⟫) = Q * (Xᵀ * X) * Qᵀ := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, Q,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    change ∑ m : Fin n, (X *ᵥ (g j).ofLp) m * (X *ᵥ (g i).ofLp) m = _
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
    calc ∑ m : Fin n, ∑ k : Fin n, ∑ l : Fin n, X m l * (g j) l * (X m k * (g i) k)
        = ∑ m : Fin n, ∑ l : Fin n, ∑ k : Fin n, X m l * (g j) l * (X m k * (g i) k) :=
          Finset.sum_congr rfl fun m _ => Finset.sum_comm
      _ = ∑ l : Fin n, ∑ m : Fin n, ∑ k : Fin n, X m l * (g j) l * (X m k * (g i) k) :=
          Finset.sum_comm
      _ = ∑ l : Fin n, ∑ k : Fin n, ∑ m : Fin n, X m l * (g j) l * (X m k * (g i) k) :=
          Finset.sum_congr rfl fun l _ => Finset.sum_comm
      _ = ∑ l : Fin n, ∑ k : Fin n, ∑ m : Fin n, (g i) k * (X m k * X m l) * (g j) l :=
          Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ =>
            Finset.sum_congr rfl fun m _ => by ring
  rw [hgram, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    Matrix.det_transpose]
  have hrew : Q.det * (X.det * X.det) * Q.det = (Q.det) ^ 2 * (X.det) ^ 2 := by ring
  rw [hrew, hdetQ, one_mul, Real.sqrt_sq_eq_abs]

/-- Determinant of `c • I_n + d • 1 1ᵀ` for `n ≥ 1` and `c ≠ 0`. -/
lemma det_smul_one_add_smul_allOnes {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : c ≠ 0) (d : ℝ) :
    (c • (1 : Matrix (Fin n) (Fin n) ℝ) + d • (Matrix.of fun _ _ => (1 : ℝ))).det =
      c ^ (n - 1) * (c + (n : ℝ) * d) := by
  have hfac : c • (1 : Matrix (Fin n) (Fin n) ℝ) + d • (Matrix.of fun _ _ => (1 : ℝ)) =
      c • ((1 : Matrix (Fin n) (Fin n) ℝ) + Matrix.of fun _ _ => (d / c) * (1 : ℝ)) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
      smul_eq_mul, mul_one]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, mul_one]; field_simp
    · simp only [hij, ↓reduceIte, mul_zero, zero_add]; field_simp
  rw [hfac, Matrix.det_smul, Fintype.card_fin, det_one_add_vecMulVec]
  simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hpow : c ^ n = c ^ (n - 1) * c := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]
  rw [hpow]
  field_simp

/-- Finite-range sum formula for `matrixSchattenSum q A`. -/
lemma matrixSchattenSum_eq_sum_range {m n : ℕ} {q : ℝ} (hq : 0 < q)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    matrixSchattenSum q A =
      ∑ j ∈ Finset.range n,
        (singularValue (Matrix.toEuclideanLin A).toContinuousLinearMap j) ^ q := by
  let T := (Matrix.toEuclideanLin A).toContinuousLinearMap
  unfold matrixSchattenSum schattenSum
  have hsupp : ∀ j : ℕ, n ≤ j → (singularValue T j) ^ q = 0 := fun j hj => by
    rw [singularValue_eq_linearMap_singularValues,
      T.toLinearMap.singularValues_of_finrank_le (by simpa using hj), Real.zero_rpow hq.ne']
  exact tsum_eq_sum fun j hj => hsupp j (not_lt.mp (Finset.mem_range.not.mp hj))

/-- Any matrix with a nonzero entry has strictly positive Schatten `q`-power sum. -/
lemma matrixSchattenSum_pos_of_entry_ne_zero {m n : ℕ} {q : ℝ} (hq : 0 < q)
    (A : Matrix (Fin m) (Fin n) ℝ) {i : Fin m} {j : Fin n} (hij : A i j ≠ 0) :
    0 < matrixSchattenSum q A := by
  rw [matrixSchattenSum_eq_sum_range hq A]
  let T := (Matrix.toEuclideanLin A).toContinuousLinearMap
  have hn_pos : 0 < n := Fin.pos j
  have h0_mem : 0 ∈ Finset.range n := Finset.mem_range.mpr hn_pos
  have hT_pos : 0 < ‖T‖ := by
    let ej : Euc n := WithLp.toLp 2 (Pi.single j (1 : ℝ))
    have hej_norm : ‖ej‖ = 1 := by
      have hsq : ‖ej‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        rw [Finset.sum_eq_single j]
        · simp [ej]
        · intro k _ hkj; simp [ej, hkj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      nlinarith [norm_nonneg ej]
    have hTi : (T ej) i = A i j := by
      change (A *ᵥ ej.ofLp) i = A i j
      simp only [Matrix.mulVec, dotProduct, ej]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [hkj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hle1 : |A i j| ≤ ‖T ej‖ := by
      rw [← hTi]
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (T ej) i
    have hle2 : ‖T ej‖ ≤ ‖T‖ := by
      simpa [hej_norm] using T.le_opNorm ej
    exact lt_of_lt_of_le (abs_pos.mpr hij) (hle1.trans hle2)
  have hterm0 : 0 < (singularValue T 0) ^ q := by
    rw [singularValue_zero_eq_opNorm]
    exact Real.rpow_pos_of_pos hT_pos q
  have hle_sum : (singularValue T 0) ^ q ≤
      ∑ k ∈ Finset.range n, (singularValue T k) ^ q :=
    Finset.single_le_sum (fun k _ => Real.rpow_nonneg (singularValue_nonneg T k) q) h0_mem
  exact lt_of_lt_of_le hterm0 hle_sum

/-! ## 2. Product inclusion-reversal matrix pair -/

/-- **Product inclusion-reversal matrix pair**: for every `n ≥ 2` and `M > 0`, there exist
entrywise strictly positive `n × n` matrices `A ≤ B` such that `0 < 𝒫_n(B)` and
`M * 𝒫_n(B) < 𝒫_n(A)`. -/
theorem exists_pos_matrix_pair_singProd_reversal {n : ℕ} (hn : 2 ≤ n) {M : ℝ} (hM : 0 < M) :
    ∃ A B : Matrix (Fin n) (Fin n) ℝ,
      (∀ i j, 0 < A i j ∧ A i j ≤ B i j) ∧
      0 < singProd (Matrix.toEuclideanLin B).toContinuousLinearMap n ∧
      M * singProd (Matrix.toEuclideanLin B).toContinuousLinearMap n <
        singProd (Matrix.toEuclideanLin A).toContinuousLinearMap n := by
  let δ : ℝ := min (1 / 2) (1 / (M * (2 * (n : ℝ) + 1) + 1))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_le_one : δ ≤ 1 := hδ_le_half.trans (by norm_num)
  let J : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ => (1 : ℝ)
  let A : Matrix (Fin n) (Fin n) ℝ := (1 + δ) • (1 : Matrix (Fin n) (Fin n) ℝ) + (δ ^ 2) • J
  let B : Matrix (Fin n) (Fin n) ℝ := δ • (1 : Matrix (Fin n) (Fin n) ℝ) + (1 + δ ^ 2) • J
  refine ⟨A, B, ?_, ?_, ?_⟩
  · intro i j
    by_cases hij : i = j
    · subst hij
      simp only [A, B, J, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        Matrix.of_apply, smul_eq_mul, mul_one]
      exact ⟨by positivity, by linarith⟩
    · simp only [A, B, J, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hij,
        Matrix.of_apply, smul_eq_mul, mul_zero, zero_add, mul_one]
      exact ⟨by positivity, by linarith⟩
  · rw [singProd_toEuclideanLin_eq_abs_det]
    have hB_det : B.det = δ ^ (n - 1) * (δ + (n : ℝ) * (1 + δ ^ 2)) :=
      det_smul_one_add_smul_allOnes (by omega) hδ_pos.ne' (1 + δ ^ 2)
    have hB_pos : 0 < B.det := by rw [hB_det]; positivity
    rwa [abs_of_pos hB_pos]
  · rw [singProd_toEuclideanLin_eq_abs_det, singProd_toEuclideanLin_eq_abs_det]
    have hA_det : A.det = (1 + δ) ^ (n - 1) * (1 + δ + (n : ℝ) * δ ^ 2) :=
      det_smul_one_add_smul_allOnes (by omega) (by positivity) (δ ^ 2)
    have hB_det : B.det = δ ^ (n - 1) * (δ + (n : ℝ) * (1 + δ ^ 2)) :=
      det_smul_one_add_smul_allOnes (by omega) hδ_pos.ne' (1 + δ ^ 2)
    have hA_gt_one : 1 < A.det := by
      rw [hA_det]
      have h1 : (1 : ℝ) ≤ (1 + δ) ^ (n - 1) := one_le_pow₀ (by linarith)
      have h2 : 1 < 1 + δ + (n : ℝ) * δ ^ 2 := by nlinarith [sq_nonneg δ]
      nlinarith
    have hB_pos : 0 < B.det := by rw [hB_det]; positivity
    rw [abs_of_pos (lt_trans zero_lt_one hA_gt_one), abs_of_pos hB_pos]
    have hpow_le : δ ^ (n - 1) ≤ δ := by
      simpa using pow_le_pow_of_le_one hδ_pos.le hδ_le_one (show 1 ≤ n - 1 by omega)
    have hfac_le : δ + (n : ℝ) * (1 + δ ^ 2) ≤ 2 * (n : ℝ) + 1 := by
      have hδ2 : δ ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have hB_le : B.det ≤ δ * (2 * (n : ℝ) + 1) := by
      rw [hB_det]
      exact mul_le_mul hpow_le hfac_le (by positivity) hδ_pos.le
    have hδ_bound : δ * (M * (2 * (n : ℝ) + 1)) < 1 := by
      have h1 : δ ≤ 1 / (M * (2 * (n : ℝ) + 1) + 1) := min_le_right _ _
      have hden : 0 < M * (2 * (n : ℝ) + 1) + 1 := by positivity
      have h2 : δ * (M * (2 * (n : ℝ) + 1) + 1) ≤ 1 := (le_div_iff₀ hden).mp h1
      nlinarith
    have hMB_lt_one : M * B.det < 1 := by
      calc M * B.det ≤ M * (δ * (2 * (n : ℝ) + 1)) := mul_le_mul_of_nonneg_left hB_le hM.le
        _ = δ * (M * (2 * (n : ℝ) + 1)) := by ring
        _ < 1 := hδ_bound
    exact lt_trans hMB_lt_one hA_gt_one

/-! ## 3. Kronecker reindexing and Schatten inclusion-reversal matrix pair -/

private def eucReindex {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (e : ι₁ ≃ ι₂) :
    EuclideanSpace ℝ ι₁ →L[ℝ] EuclideanSpace ℝ ι₂ :=
  LinearMap.mkContinuous
    { toFun := fun x => WithLp.toLp 2 (fun j => x (e.symm j))
      map_add' := fun x y => by ext j; rfl
      map_smul' := fun c x => by ext j; rfl }
    1
    (fun x => by
      rw [one_mul]
      have hsq : ‖WithLp.toLp 2 (fun j => x (e.symm j))‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
      change ‖WithLp.toLp 2 (fun j => x (e.symm j))‖ ≤ ‖x‖
      nlinarith [norm_nonneg (WithLp.toLp 2 (fun j => x (e.symm j))), norm_nonneg x])

private lemma singularValue_reindex {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] (e : ι₁ ≃ ι₂) (X : Matrix ι₁ ι₁ ℝ) (k : ℕ) :
    singularValue (Matrix.toEuclideanLin (Matrix.reindex e e X)).toContinuousLinearMap k =
      singularValue (Matrix.toEuclideanLin X).toContinuousLinearMap k := by
  let U := eucReindex e
  let V := eucReindex e.symm
  have hU_norm : ‖U‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  have hV_norm : ‖V‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  have hUV : U.comp V = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι₂) := by
    ext x j; simp [U, V, eucReindex]
  have hVU : V.comp U = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι₁) := by
    ext x i; simp [U, V, eucReindex]
  let TX := (Matrix.toEuclideanLin X).toContinuousLinearMap
  let TX' := (Matrix.toEuclideanLin (Matrix.reindex e e X)).toContinuousLinearMap
  have hconj : TX' = U.comp (TX.comp V) := by
    ext v j
    change ∑ l : ι₂, (Matrix.reindex e e X) j l * v l =
      ∑ k : ι₁, X (e.symm j) k * v (e k)
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
    exact Fintype.sum_equiv e.symm _ _ (fun l => by simp)
  have hconj' : TX = V.comp (TX'.comp U) := by
    rw [hconj]
    ext x i
    simp [U, V, eucReindex]
  have hle1 : singularValue TX' k ≤ singularValue TX k := by
    rw [hconj]
    calc singularValue (U.comp (TX.comp V)) k
        ≤ ‖U‖ * singularValue (TX.comp V) k := singularValue_ideal_le _ _ _
      _ ≤ 1 * (singularValue TX k * ‖V‖) :=
          mul_le_mul hU_norm (singularValue_comp_right_le _ _ _)
            (singularValue_nonneg _ _) zero_le_one
      _ ≤ singularValue TX k := by nlinarith [singularValue_nonneg TX k]
  have hle2 : singularValue TX k ≤ singularValue TX' k := by
    rw [hconj']
    calc singularValue (V.comp (TX'.comp U)) k
        ≤ ‖V‖ * singularValue (TX'.comp U) k := singularValue_ideal_le _ _ _
      _ ≤ 1 * (singularValue TX' k * ‖U‖) :=
          mul_le_mul hV_norm (singularValue_comp_right_le _ _ _)
            (singularValue_nonneg _ _) zero_le_one
      _ ≤ singularValue TX' k := by nlinarith [singularValue_nonneg TX' k]
  exact le_antisymm hle1 hle2

/-- Reindexed Kronecker product of two square `Fin`-indexed matrices. -/
def kronFin {n₁ n₂ : ℕ} (A : Matrix (Fin n₁) (Fin n₁) ℝ) (B : Matrix (Fin n₂) (Fin n₂) ℝ) :
    Matrix (Fin (n₁ * n₂)) (Fin (n₁ * n₂)) ℝ :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv (A ⊗ₖ B)

/-- Multiplicativity of `matrixSchattenSum q` under `kronFin`. -/
theorem matrixSchattenSum_kronFin {n₁ n₂ : ℕ} {q : ℝ} (hq : 0 < q)
    (A : Matrix (Fin n₁) (Fin n₁) ℝ) (B : Matrix (Fin n₂) (Fin n₂) ℝ) :
    matrixSchattenSum q (kronFin A B) = matrixSchattenSum q A * matrixSchattenSum q B := by
  rw [← matrixSchattenSum_kronecker hq A B]
  unfold matrixSchattenSum schattenSum kronFin
  congr 1; ext k
  rw [singularValue_reindex]

/-- Iterated reindexed Kronecker power `A^{⊗ r}` on `Fin (n^r)`. -/
def kronPow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : (r : ℕ) → Matrix (Fin (n ^ r)) (Fin (n ^ r)) ℝ
  | 0 => Matrix.of fun _ _ => (1 : ℝ)
  | r + 1 => kronFin (kronPow A r) A

lemma matrixSchattenSum_one_fin1 {q : ℝ} (hq : 0 < q) :
    matrixSchattenSum q (Matrix.of fun (_ _ : Fin 1) => (1 : ℝ)) = 1 := by
  rw [matrixSchattenSum_eq_sum_range hq]
  simp only [Finset.range_one, Finset.sum_singleton, singularValue_zero_eq_opNorm]
  let T := (Matrix.toEuclideanLin (Matrix.of fun (_ _ : Fin 1) => (1 : ℝ))).toContinuousLinearMap
  have hT_id : T = ContinuousLinearMap.id ℝ (Euc 1) := by
    ext x i
    change ∑ j : Fin 1, (1 : ℝ) * x j = x i
    fin_cases i; simp
  have hnorm : ‖T‖ = 1 := by
    rw [hT_id]
    apply le_antisymm
    · exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp
    · let e0 : Euc 1 := WithLp.toLp 2 (fun _ => (1 : ℝ))
      have he0 : ‖e0‖ = 1 := by
        have hsq : ‖e0‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [e0]
        nlinarith [norm_nonneg e0]
      have h1 := (ContinuousLinearMap.id ℝ (Euc 1)).le_opNorm e0
      rw [ContinuousLinearMap.id_apply, he0, mul_one] at h1
      exact h1
  rw [hnorm, Real.one_rpow]

lemma matrixSchattenSum_kronPow {n : ℕ} {q : ℝ} (hq : 0 < q)
    (A : Matrix (Fin n) (Fin n) ℝ) (r : ℕ) :
    matrixSchattenSum q (kronPow A r) = (matrixSchattenSum q A) ^ r := by
  induction r with
  | zero =>
    simp only [kronPow, pow_zero]
    exact matrixSchattenSum_one_fin1 hq
  | succ r ih =>
    exact (matrixSchattenSum_kronFin hq (kronPow A r) A).trans (by rw [ih, pow_succ])

lemma kronPow_pos_le {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hAB : ∀ i j, 0 < A i j ∧ A i j ≤ B i j) (r : ℕ) :
    ∀ i j : Fin (n ^ r), 0 < kronPow A r i j ∧ kronPow A r i j ≤ kronPow B r i j := by
  induction r with
  | zero =>
    intro i j
    exact ⟨one_pos, le_rfl⟩
  | succ r ih =>
    intro i j
    set p := finProdFinEquiv.symm (i : Fin (n ^ r * n))
    set s := finProdFinEquiv.symm (j : Fin (n ^ r * n))
    have h1 := ih p.1 s.1
    have h2 := hAB p.2 s.2
    exact ⟨mul_pos h1.1 h2.1, mul_le_mul h1.2 h2.2 h2.1.le (le_trans h1.1.le h1.2)⟩

private lemma exists_pos_lt_of_hasDerivAt_neg {f : ℝ → ℝ} {D : ℝ}
    (hd : HasDerivAt f D 0) (hD : D < 0) :
    ∃ t > 0, f t < f 0 := by
  have hslope : Tendsto (fun t : ℝ => t⁻¹ * (f t - f 0)) (𝓝[>] 0) (𝓝 D) := by
    have h1 := (hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left
      (nhdsWithin_mono (0 : ℝ) (s := Set.Ioi 0) (t := {(0 : ℝ)}ᶜ) fun x hx => ne_of_gt hx)
    simpa [smul_eq_mul, zero_add] using h1
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t⁻¹ * (f t - f 0) < 0 :=
    Filter.Eventually.and self_mem_nhdsWithin (hslope.eventually (isOpen_Iio.mem_nhds hD))
  obtain ⟨t, ht_pos, ht_neg⟩ := hev.exists
  refine ⟨t, ht_pos, ?_⟩
  have h1 : t * (t⁻¹ * (f t - f 0)) < 0 := mul_neg_of_pos_of_neg ht_pos ht_neg
  rw [← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul] at h1
  linarith

/-- **Schatten inclusion-reversal matrix pair**: for every `q > 0` not a positive even integer
and every `M > 0`, there exist `N ≥ 1` and entrywise strictly positive `N × N` matrices `A ≤ B`
with `0 < 𝒮_q(B)` and `M * 𝒮_q(B) < 𝒮_q(A)`. -/
theorem exists_pos_matrix_pair_schattenSum_reversal {q : ℝ} (hq : 0 < q)
    (hne : ∀ m : ℕ, 1 ≤ m → q ≠ 2 * (m : ℝ)) {M : ℝ} (hM : 0 < M) :
    ∃ (N : ℕ) (_ : 1 ≤ N) (A B : Matrix (Fin N) (Fin N) ℝ),
      (∀ i j, 0 < A i j ∧ A i j ≤ B i j) ∧
      0 < matrixSchattenSum q B ∧
      M * matrixSchattenSum q B < matrixSchattenSum q A := by
  have _ := hM
  set d : ℕ := Nat.floor (q / 2) + 1
  set n : ℕ := d + 1
  have hn : 2 ≤ n := by omega
  let i0 : Fin n := ⟨0, by omega⟩
  let j0 : Fin n := ⟨n - 1, by omega⟩
  have hbad := lemma_badmatrix hq hne
  obtain ⟨p, hp_pos, _, D, hD_neg, hderiv⟩ :
      ∃ p > 0, (badMatrix n p).det ≠ 0 ∧
        ∃ D < 0, HasDerivAt
          (fun t : ℝ => matrixSchattenSum q (badMatrix n p + t • matrixUnit i0 j0)) D 0 := by
    have hev : ∀ᶠ p : ℝ in 𝓝[>] 0,
        0 < p ∧ (badMatrix n p).det ≠ 0 ∧
        ∃ D < 0, HasDerivAt
          (fun t : ℝ => matrixSchattenSum q (badMatrix n p + t • matrixUnit i0 j0)) D 0 :=
      Filter.Eventually.and self_mem_nhdsWithin hbad
    exact hev.exists
  let A₀ : Matrix (Fin n) (Fin n) ℝ := badMatrix n p
  obtain ⟨t, ht_pos, ht_lt⟩ := exists_pos_lt_of_hasDerivAt_neg hderiv hD_neg
  let B₀ : Matrix (Fin n) (Fin n) ℝ := A₀ + t • matrixUnit i0 j0
  have hA₀B₀ : ∀ i j, 0 < A₀ i j ∧ A₀ i j ≤ B₀ i j := by
    intro i j
    have hApos : 0 < A₀ i j := by
      simp only [A₀, badMatrix, Matrix.of_apply]
      exact zpow_pos hp_pos _
    have hle : A₀ i j ≤ B₀ i j := by
      simp only [B₀, Matrix.add_apply, Matrix.smul_apply, matrixUnit, Matrix.of_apply, smul_eq_mul]
      split_ifs <;> linarith
    exact ⟨hApos, hle⟩
  have hS_lt : matrixSchattenSum q B₀ < matrixSchattenSum q A₀ := by
    simpa [B₀, A₀] using ht_lt
  have hSB₀_pos : 0 < matrixSchattenSum q B₀ :=
    matrixSchattenSum_pos_of_entry_ne_zero hq B₀ (lt_of_lt_of_le (hA₀B₀ i0 i0).1 (hA₀B₀ i0 i0).2).ne'
  set ρ : ℝ := matrixSchattenSum q A₀ / matrixSchattenSum q B₀
  have hρ_gt : 1 < ρ := (one_lt_div hSB₀_pos).mpr hS_lt
  have htend := tendsto_pow_atTop_atTop_of_one_lt hρ_gt
  obtain ⟨r, hr⟩ := (htend.eventually (eventually_gt_atTop M)).exists
  refine ⟨n ^ r, Nat.one_le_pow r n (by omega), kronPow A₀ r, kronPow B₀ r,
    kronPow_pos_le hA₀B₀ r, ?_, ?_⟩
  · rw [matrixSchattenSum_kronPow hq]
    exact pow_pos hSB₀_pos r
  · rw [matrixSchattenSum_kronPow hq, matrixSchattenSum_kronPow hq]
    have hpow_pos : 0 < (matrixSchattenSum q B₀) ^ r := pow_pos hSB₀_pos r
    have hdiv : M < (matrixSchattenSum q A₀) ^ r / (matrixSchattenSum q B₀) ^ r := by
      rwa [← div_pow]
    exact (lt_div_iff₀ hpow_pos).mp hdiv

/-! ## 4. Product energy-reversal matrix curve -/

private lemma det_allOnes_add_one_add_smul_unit {n : ℕ} (hn : 2 ≤ n) (s : ℝ) :
    (((1 : Matrix (Fin n) (Fin n) ℝ) + Matrix.of fun _ _ => (1 : ℝ)) +
      s • matrixUnit ⟨0, by omega⟩ ⟨n - 1, by omega⟩).det = ((n : ℝ) + 1) - s := by
  let M : Matrix (Fin n) (Fin n) ℝ := 1 + Matrix.of fun _ _ => (1 : ℝ)
  let c : ℝ := 1 / ((n : ℝ) + 1)
  let Minv : Matrix (Fin n) (Fin n) ℝ := 1 - c • Matrix.of fun _ _ => (1 : ℝ)
  have hM_det : M.det = (n : ℝ) + 1 := by
    have h := det_one_add_vecMulVec (fun _ : Fin n => (1 : ℝ)) (fun _ : Fin n => (1 : ℝ))
    simpa [M, add_comm] using h
  have hMM : M * Minv = 1 := by
    ext i j
    simp only [M, Minv, Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.of_apply, Matrix.one_apply, smul_eq_mul, mul_one]
    have hsplit : ∀ x : Fin n,
        ((if i = x then (1 : ℝ) else 0) + 1) * ((if x = j then 1 else 0) - c) =
        (if i = x then (if x = j then 1 else 0) else 0) - (if i = x then c else 0) +
        (if x = j then 1 else 0) - c := fun x => by split_ifs <;> ring
    simp_rw [hsplit]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hs1 : ∑ x : Fin n, (if i = x then (if x = j then (1 : ℝ) else 0) else 0) =
        if i = j then 1 else 0 := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro x _ hxi; simp [Ne.symm hxi]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hs2 : ∑ x : Fin n, (if i = x then c else 0) = c := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro x _ hxi; simp [Ne.symm hxi]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hs3 : ∑ x : Fin n, (if x = j then (1 : ℝ) else 0) = 1 := by simp
    have hs4 : ∑ _x : Fin n, c = (n : ℝ) * c := by simp
    rw [hs1, hs2, hs3, hs4]
    have hnc : (n : ℝ) * c + c = 1 := by
      dsimp [c]
      have hne : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    linarith
  let i0 : Fin n := ⟨0, by omega⟩
  let j0 : Fin n := ⟨n - 1, by omega⟩
  have hij : i0 ≠ j0 := by intro h; have := congrArg Fin.val h; dsimp [i0, j0] at this; omega
  let u : Fin n → ℝ := fun i => s * Minv i i0
  let v : Fin n → ℝ := fun j => if j = j0 then 1 else 0
  have hfac : M + s • matrixUnit i0 j0 = M * (1 + Matrix.of fun i j => u i * v j) := by
    rw [Matrix.mul_add, Matrix.mul_one]
    congr 1
    have hME : M * (Matrix.of fun i j => u i * v j) = s • (M * Minv * matrixUnit i0 j0) := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, matrixUnit, u, v, smul_eq_mul]
      by_cases hj : j = j0
      · subst hj
        simp only [↓reduceIte, mul_one, and_true]
        calc ∑ x : Fin n, M i x * (s * Minv x i0)
            = s * ∑ x : Fin n, M i x * Minv x i0 := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          _ = s * (M * Minv) i i0 := rfl
          _ = s * ∑ x : Fin n, (M * Minv) i x * (if x = i0 then 1 else 0) := by
              congr 1; symm; rw [Finset.sum_eq_single i0] <;> simp
      · simp [hj]
    rw [hME, hMM, Matrix.one_mul]
  change (M + s • matrixUnit i0 j0).det = _
  rw [hfac, Matrix.det_mul, hM_det, det_one_add_vecMulVec]
  have hsum : ∑ i : Fin n, u i * v i = s * Minv j0 i0 := by
    rw [Finset.sum_eq_single j0]
    · simp [u, v]
    · intro i _ hi; simp [v, hi]
    · intro hj; exact absurd (Finset.mem_univ j0) hj
  rw [hsum]
  have hMinv_entry : Minv j0 i0 = -c := by
    simp [Minv, Matrix.one_apply_ne (Ne.symm hij)]
  rw [hMinv_entry]
  dsimp [c]
  have hne : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp; ring

/-- **Product energy-reversal matrix curve**: for every `n ≥ 2`, `β > 0`, and `δ > 0`, there exist
an entrywise nonnegative `M₀` vanishing only at `(0, n - 1)`, `u > 0`, and `t₀ ∈ (0, δ)` such that
`t ↦ 𝒫_n(M₀ + u e^{β t} E_{0, n-1})` violates both monotonicity and midpoint log-convexity at `t = 0`. -/
theorem exists_matrix_curve_singProd_energy_reversal {n : ℕ} (hn : 2 ≤ n)
    {β : ℝ} (hβ : 0 < β) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (M₀ : Matrix (Fin n) (Fin n) ℝ) (u : ℝ) (t₀ : ℝ),
      (∀ i j, 0 ≤ M₀ i j) ∧
      M₀ ⟨0, by omega⟩ ⟨n - 1, by omega⟩ = 0 ∧
      (∀ i j : Fin n, (i, j) ≠ (⟨0, by omega⟩, ⟨n - 1, by omega⟩) → 0 < M₀ i j) ∧
      0 < u ∧ 0 < t₀ ∧ t₀ < δ ∧
      let M : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t =>
        M₀ + (u * Real.exp (β * t)) • matrixUnit ⟨0, by omega⟩ ⟨n - 1, by omega⟩
      0 < singProd (Matrix.toEuclideanLin (M t₀)).toContinuousLinearMap n ∧
      singProd (Matrix.toEuclideanLin (M t₀)).toContinuousLinearMap n <
        singProd (Matrix.toEuclideanLin (M 0)).toContinuousLinearMap n ∧
      (singProd (Matrix.toEuclideanLin (M (-t₀))).toContinuousLinearMap n) ^ (1 / 2 : ℝ) *
        (singProd (Matrix.toEuclideanLin (M t₀)).toContinuousLinearMap n) ^ (1 / 2 : ℝ) <
        singProd (Matrix.toEuclideanLin (M 0)).toContinuousLinearMap n := by
  let i0 : Fin n := ⟨0, by omega⟩
  let j0 : Fin n := ⟨n - 1, by omega⟩
  have hij : i0 ≠ j0 := by intro h; have := congrArg Fin.val h; dsimp [i0, j0] at this; omega
  let M_base : Matrix (Fin n) (Fin n) ℝ := 1 + Matrix.of fun _ _ => (1 : ℝ)
  let M₀ : Matrix (Fin n) (Fin n) ℝ := M_base - matrixUnit i0 j0
  let t₀ : ℝ := min (δ / 2) (Real.log 2 / β)
  have ht₀_pos : 0 < t₀ := lt_min (by linarith) (div_pos (Real.log_pos one_lt_two) hβ)
  have ht₀_lt : t₀ < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hM₀_zero : M₀ i0 j0 = 0 := by
    simp [M₀, M_base, Matrix.one_apply_ne hij, matrixUnit]
  have hM₀_pos : ∀ i j : Fin n, (i, j) ≠ (i0, j0) → 0 < M₀ i j := by
    intro i j hne
    have hunit : matrixUnit i0 j0 i j = 0 := by
      simp only [matrixUnit, Matrix.of_apply, ite_eq_right_iff, and_imp]
      intro hi hj; exfalso; exact hne (Prod.ext hi hj)
    simp only [M₀, M_base, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply,
      hunit, sub_zero]
    split_ifs <;> norm_num
  have hM₀_nonneg : ∀ i j : Fin n, 0 ≤ M₀ i j := by
    intro i j
    by_cases h : (i, j) = (i0, j0)
    · have hi : i = i0 := congrArg Prod.fst h
      have hj : j = j0 := congrArg Prod.snd h
      subst hi; subst hj; rw [hM₀_zero]
    · exact (hM₀_pos i j h).le
  refine ⟨M₀, 1, t₀, hM₀_nonneg, hM₀_zero, hM₀_pos, one_pos, ht₀_pos, ht₀_lt, ?_⟩
  dsimp only
  let M : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t =>
    M₀ + (1 * Real.exp (β * t)) • matrixUnit i0 j0
  have hdet : ∀ t : ℝ, (M t).det = ((n : ℝ) + 2) - Real.exp (β * t) := fun t => by
    have hrew : M t = M_base + (Real.exp (β * t) - 1) • matrixUnit i0 j0 := by
      ext i j
      simp only [M, M₀, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, one_mul]
      ring
    rw [hrew, det_allOnes_add_one_add_smul_unit hn]
    ring
  set x : ℝ := Real.exp (β * t₀)
  have hx_gt_one : 1 < x := Real.one_lt_exp_iff.mpr (mul_pos hβ ht₀_pos)
  have hx_le_two : x ≤ 2 := by
    have hle : β * t₀ ≤ Real.log 2 := by
      have ht : t₀ ≤ Real.log 2 / β := min_le_right _ _
      exact (le_div_iff₀' hβ).mp ht
    calc x = Real.exp (β * t₀) := rfl
      _ ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr hle
      _ = 2 := Real.exp_log two_pos
  have hn_cast : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hdet_pos_t₀ : 0 < (M t₀).det := by rw [hdet t₀]; change 0 < (n : ℝ) + 2 - x; linarith
  have hdet_pos_0 : 0 < (M 0).det := by rw [hdet 0, mul_zero, Real.exp_zero]; linarith
  have hx_inv : Real.exp (β * (-t₀)) = x⁻¹ := by rw [mul_neg, Real.exp_neg]
  have hdet_pos_neg : 0 < (M (-t₀)).det := by
    rw [hdet (-t₀), hx_inv]
    have hinv_lt : x⁻¹ < 1 := inv_lt_one_of_one_lt₀ hx_gt_one
    linarith
  have hsp_t₀ : singProd (Matrix.toEuclideanLin (M t₀)).toContinuousLinearMap n = (n : ℝ) + 2 - x := by
    rw [singProd_toEuclideanLin_eq_abs_det, abs_of_pos hdet_pos_t₀, hdet t₀]
  have hsp_0 : singProd (Matrix.toEuclideanLin (M 0)).toContinuousLinearMap n = (n : ℝ) + 1 := by
    rw [singProd_toEuclideanLin_eq_abs_det, abs_of_pos hdet_pos_0, hdet 0, mul_zero, Real.exp_zero]
    ring
  have hsp_neg : singProd (Matrix.toEuclideanLin (M (-t₀))).toContinuousLinearMap n = (n : ℝ) + 2 - x⁻¹ := by
    rw [singProd_toEuclideanLin_eq_abs_det, abs_of_pos hdet_pos_neg, hdet (-t₀), hx_inv]
  refine ⟨?_, ?_, ?_⟩
  · rw [hsp_t₀]; linarith
  · rw [hsp_t₀, hsp_0]; linarith
  · rw [hsp_neg, hsp_t₀, hsp_0]
    set a := (n : ℝ) + 2 - x⁻¹
    set b := (n : ℝ) + 2 - x
    set c := (n : ℝ) + 1
    have ha_pos : 0 < a := by have := inv_lt_one_of_one_lt₀ hx_gt_one; dsimp [a]; linarith
    have hb_pos : 0 < b := by dsimp [b]; linarith
    have hc_pos : 0 < c := by dsimp [c]; linarith
    have hprod_lt : a * b < c ^ 2 := by
      have hx_pos : 0 < x := lt_trans zero_lt_one hx_gt_one
      have hdiff : c ^ 2 - a * b = ((n : ℝ) + 2) * (x - 1) ^ 2 / x := by
        dsimp [a, b, c]
        field_simp [hx_pos.ne']
        ring
      have hpos_diff : 0 < ((n : ℝ) + 2) * (x - 1) ^ 2 / x := by
        have hsq : 0 < (x - 1) ^ 2 := sq_pos_of_pos (by linarith)
        positivity
      linarith
    have hsq_lhs : (a ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ)) ^ 2 = a * b := by
      rw [mul_pow, ← Real.rpow_natCast (a ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul ha_pos.le,
        ← Real.rpow_natCast (b ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hb_pos.le]
      norm_num
    have hlhs_nn : 0 ≤ a ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ) :=
      mul_nonneg (Real.rpow_nonneg ha_pos.le _) (Real.rpow_nonneg hb_pos.le _)
    nlinarith

/-! ## 5. Schatten energy-reversal matrix curve -/

/-- Pure 1D energy-reversal criterion: if `G : ℝ → ℝ` is continuous and strictly positive on `ℝ`
and drops between two positive arguments `0 < s₁ < s₂` (`G s₂ < G s₁`), then for every `β > 0`
and `δ > 0`, there exist `u > 0` and `t₀ ∈ (0, δ)` such that `t ↦ G (u * exp (β * t))` violates
both monotonicity and midpoint log-convexity at `t = 0`. -/
theorem exists_energy_reversal_of_continuous_pos_drop {G : ℝ → ℝ}
    (hG_cont : Continuous G) (hG_pos : ∀ s : ℝ, 0 < G s)
    {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₁₂ : s₁ < s₂) (hdrop : G s₂ < G s₁)
    {β : ℝ} (hβ : 0 < β) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (u : ℝ) (t₀ : ℝ), 0 < u ∧ 0 < t₀ ∧ t₀ < δ ∧
      0 < G (u * Real.exp (β * (-t₀))) ∧
      0 < G (u * Real.exp (β * 0)) ∧
      0 < G (u * Real.exp (β * t₀)) ∧
      G (u * Real.exp (β * t₀)) < G (u * Real.exp (β * 0)) ∧
      (G (u * Real.exp (β * (-t₀)))) ^ (1 / 2 : ℝ) *
        (G (u * Real.exp (β * t₀))) ^ (1 / 2 : ℝ) <
        G (u * Real.exp (β * 0)) := by
  let f : ℝ → ℝ := fun x => Real.log (G (Real.exp x))
  have hf_cont : Continuous f :=
    Continuous.log (hG_cont.comp Real.continuous_exp) fun x => (hG_pos (Real.exp x)).ne'
  set a : ℝ := Real.log s₁
  set b : ℝ := Real.log s₂
  have hab : a < b := Real.log_lt_log hs₁ hs₁₂
  have hfa_gt : f b < f a := by
    simp only [f, a, b, Real.exp_log hs₁, Real.exp_log (lt_trans hs₁ hs₁₂)]
    exact (Real.log_lt_log_iff (hG_pos s₂) (hG_pos s₁)).mpr hdrop
  set ε : ℝ := (f a - f b) / (2 * (b - a))
  have hε_pos : 0 < ε := div_pos (by linarith) (by linarith)
  let g : ℝ → ℝ := fun x => f x + ε * x
  have hg_cont : Continuous g := hf_cont.add (continuous_const.mul continuous_id)
  have hgb_lt : g b < g a := by
    have hdiff : g b - g a = -(f a - f b) / 2 := by
      dsimp [g, ε]
      have hba : b - a ≠ 0 := by linarith
      field_simp [hba]
      ring
    linarith
  have hf_lim : Tendsto f atBot (𝓝 (Real.log (G 0))) := by
    have h1 : ContinuousAt (fun s => Real.log (G s)) 0 :=
      (Real.continuousAt_log (hG_pos 0).ne').comp hG_cont.continuousAt
    exact h1.tendsto.comp Real.tendsto_exp_atBot
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atBot.mp
    (hf_lim.eventually (isOpen_Iio.mem_nhds (show Real.log (G 0) < Real.log (G 0) + 1 by linarith)))
  set A : ℝ := min (min X₁ (a - 1)) ((g a - Real.log (G 0) - 1) / ε)
  have hA_lt_a : A < a := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (by linarith)
  have hA_le_b : A ≤ b := (lt_trans hA_lt_a hab).le
  have hg_left : ∀ x ≤ A, g x < g a := by
    intro x hx
    have hx1 : x ≤ X₁ := hx.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hx2 : x ≤ (g a - Real.log (G 0) - 1) / ε := hx.trans (min_le_right _ _)
    have hfx : f x < Real.log (G 0) + 1 := hX₁ x hx1
    have hεx : ε * x ≤ g a - Real.log (G 0) - 1 := by
      have := (le_div_iff₀' hε_pos).mp hx2
      linarith
    dsimp [g]
    linarith
  obtain ⟨xm, hxm_mem, hxm_max⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hA_le_b) hg_cont.continuousOn
  set M_g : ℝ := g xm
  have ha_mem : a ∈ Set.Icc A b := ⟨hA_lt_a.le, hab.le⟩
  have hga_le_Mg : g a ≤ M_g := hxm_max ha_mem
  have hg_le_Mg : ∀ y ≤ b, g y ≤ M_g := by
    intro y hy
    by_cases hyA : y ≤ A
    · exact (hg_left y hyA).le.trans hga_le_Mg
    · exact hxm_max ⟨le_of_not_ge hyA, hy⟩
  let S : Set ℝ := {x ∈ Set.Icc A b | g x = M_g}
  have hS_ne : S.Nonempty := ⟨xm, hxm_mem, rfl⟩
  have hS_closed : IsClosed S :=
    isClosed_Icc.inter (isClosed_eq hg_cont continuous_const)
  have hS_bdd : BddAbove S := ⟨b, fun x hx => hx.1.2⟩
  set xstar : ℝ := sSup S
  have hxstar_mem : xstar ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have hxstar_lt_b : xstar < b := by
    refine lt_of_le_of_ne hxstar_mem.1.2 ?_
    intro heq
    have : g b = M_g := by rw [← heq]; exact hxstar_mem.2
    linarith
  have hg_strict_right : ∀ y ∈ Set.Ioc xstar b, g y < g xstar := by
    intro y hy
    have hle : g y ≤ M_g := hg_le_Mg y hy.2
    rw [hxstar_mem.2]
    refine lt_of_le_of_ne hle ?_
    intro heq
    have hyS : y ∈ S := ⟨⟨le_trans hxstar_mem.1.1 hy.1.le, hy.2⟩, heq⟩
    have := le_csSup hS_bdd hyS
    linarith [hy.1]
  have hg_le_left : ∀ y ≤ xstar, g y ≤ g xstar := fun y hy => by
    rw [hxstar_mem.2]
    exact hg_le_Mg y (hy.trans hxstar_mem.1.2)
  set u : ℝ := Real.exp xstar
  set t₀ : ℝ := min (δ / 2) ((b - xstar) / (2 * β))
  have hu_pos : 0 < u := Real.exp_pos xstar
  have ht₀_pos : 0 < t₀ := lt_min (by linarith) (div_pos (by linarith) (by linarith))
  have ht₀_lt : t₀ < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  set h : ℝ := β * t₀
  have hh_pos : 0 < h := mul_pos hβ ht₀_pos
  have hh_lt : h < b - xstar := by
    have ht : t₀ ≤ (b - xstar) / (2 * β) := min_le_right _ _
    have h1 : 2 * β * t₀ ≤ b - xstar := (le_div_iff₀' (by positivity : (0 : ℝ) < 2 * β)).mp ht
    dsimp [h]
    linarith
  have hgt_right : g (xstar + h) < g xstar := hg_strict_right (xstar + h) ⟨by linarith, by linarith⟩
  have hle_left : g (xstar - h) ≤ g xstar := hg_le_left (xstar - h) (by linarith)
  have hf_drop : f (xstar + h) < f xstar := by
    dsimp [g] at hgt_right
    nlinarith
  have hf_mid : f (xstar - h) + f (xstar + h) < 2 * f xstar := by
    dsimp [g] at hgt_right hle_left
    linarith
  have harg0 : u * Real.exp (β * 0) = Real.exp xstar := by simp [u]
  have harg_pos : u * Real.exp (β * t₀) = Real.exp (xstar + h) := by
    simp only [u, h, Real.exp_add]
  have harg_neg : u * Real.exp (β * (-t₀)) = Real.exp (xstar - h) := by
    simp only [u, h, mul_neg, sub_eq_add_neg, Real.exp_add]
  refine ⟨u, t₀, hu_pos, ht₀_pos, ht₀_lt, hG_pos _, hG_pos _, hG_pos _, ?_, ?_⟩
  · rw [harg_pos, harg0]
    exact (Real.log_lt_log_iff (hG_pos _) (hG_pos _)).mp hf_drop
  · rw [harg_neg, harg_pos, harg0]
    have hpos_prod : 0 < (G (Real.exp (xstar - h))) ^ (1 / 2 : ℝ) *
        (G (Real.exp (xstar + h))) ^ (1 / 2 : ℝ) :=
      mul_pos (Real.rpow_pos_of_pos (hG_pos _) _) (Real.rpow_pos_of_pos (hG_pos _) _)
    refine (Real.log_lt_log_iff hpos_prod (hG_pos _)).mp ?_
    rw [Real.log_mul (Real.rpow_pos_of_pos (hG_pos _) _).ne'
        (Real.rpow_pos_of_pos (hG_pos _) _).ne',
      Real.log_rpow (hG_pos _), Real.log_rpow (hG_pos _)]
    dsimp [f] at hf_mid
    linarith

/-- **Schatten energy-reversal matrix curve**: for every `q > 0` not a positive even integer,
`β > 0`, and `δ > 0`, there exist `n ≥ 2`, an entrywise nonnegative `n × n` matrix `M₀` vanishing
only at `(0, n - 1)`, `u > 0`, and `t₀ ∈ (0, δ)` such that
`t ↦ 𝒮_q(M₀ + u e^{β t} E_{0, n-1})` is strictly positive at `-t₀, 0, t₀` and violates both
monotonicity and midpoint log-convexity at `t = 0`. -/
theorem exists_matrix_curve_schattenSum_energy_reversal {q : ℝ} (hq : 0 < q)
    (hne : ∀ m : ℕ, 1 ≤ m → q ≠ 2 * (m : ℝ)) {β : ℝ} (hβ : 0 < β) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (_ : 2 ≤ n) (M₀ : Matrix (Fin n) (Fin n) ℝ) (u : ℝ) (t₀ : ℝ),
      (∀ i j, 0 ≤ M₀ i j) ∧
      M₀ ⟨0, by omega⟩ ⟨n - 1, by omega⟩ = 0 ∧
      (∀ i j : Fin n, (i, j) ≠ (⟨0, by omega⟩, ⟨n - 1, by omega⟩) → 0 < M₀ i j) ∧
      0 < u ∧ 0 < t₀ ∧ t₀ < δ ∧
      let M : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t =>
        M₀ + (u * Real.exp (β * t)) • matrixUnit ⟨0, by omega⟩ ⟨n - 1, by omega⟩
      0 < matrixSchattenSum q (M (-t₀)) ∧
      0 < matrixSchattenSum q (M 0) ∧
      0 < matrixSchattenSum q (M t₀) ∧
      matrixSchattenSum q (M t₀) < matrixSchattenSum q (M 0) ∧
      (matrixSchattenSum q (M (-t₀))) ^ (1 / 2 : ℝ) *
        (matrixSchattenSum q (M t₀)) ^ (1 / 2 : ℝ) <
        matrixSchattenSum q (M 0) := by
  set d : ℕ := Nat.floor (q / 2) + 1
  set n : ℕ := d + 1
  have hn : 2 ≤ n := by omega
  let i0 : Fin n := ⟨0, by omega⟩
  let j0 : Fin n := ⟨n - 1, by omega⟩
  have hij : i0 ≠ j0 := by intro h; have := congrArg Fin.val h; dsimp [i0, j0] at this; omega
  have hbad := lemma_badmatrix hq hne
  obtain ⟨p, hp_pos, _, D, hD_neg, hderiv⟩ :
      ∃ p > 0, (badMatrix n p).det ≠ 0 ∧
        ∃ D < 0, HasDerivAt
          (fun t : ℝ => matrixSchattenSum q (badMatrix n p + t • matrixUnit i0 j0)) D 0 := by
    have hev : ∀ᶠ p : ℝ in 𝓝[>] 0,
        0 < p ∧ (badMatrix n p).det ≠ 0 ∧
        ∃ D < 0, HasDerivAt
          (fun t : ℝ => matrixSchattenSum q (badMatrix n p + t • matrixUnit i0 j0)) D 0 :=
      Filter.Eventually.and self_mem_nhdsWithin hbad
    exact hev.exists
  let s₁ : ℝ := badMatrix n p i0 j0
  have hs₁_pos : 0 < s₁ := by
    simp only [s₁, badMatrix, Matrix.of_apply]
    exact zpow_pos hp_pos _
  let M₀ : Matrix (Fin n) (Fin n) ℝ := badMatrix n p - s₁ • matrixUnit i0 j0
  have hM₀_zero : M₀ i0 j0 = 0 := by
    simp [M₀, s₁, matrixUnit]
  have hM₀_pos : ∀ i j : Fin n, (i, j) ≠ (i0, j0) → 0 < M₀ i j := by
    intro i j hne'
    have hunit : matrixUnit i0 j0 i j = 0 := by
      simp only [matrixUnit, Matrix.of_apply, ite_eq_right_iff, and_imp]
      intro hi hj; exfalso; exact hne' (Prod.ext hi hj)
    simp only [M₀, Matrix.sub_apply, Matrix.smul_apply, hunit, smul_eq_mul, mul_zero, sub_zero,
      badMatrix, Matrix.of_apply]
    exact zpow_pos hp_pos _
  have hM₀_nonneg : ∀ i j : Fin n, 0 ≤ M₀ i j := by
    intro i j
    by_cases h : (i, j) = (i0, j0)
    · have hi : i = i0 := congrArg Prod.fst h
      have hj : j = j0 := congrArg Prod.snd h
      subst hi; subst hj; rw [hM₀_zero]
    · exact (hM₀_pos i j h).le
  let G : ℝ → ℝ := fun s => matrixSchattenSum q (M₀ + s • matrixUnit i0 j0)
  have hG_cont : Continuous G := by
    have hrew : G = fun s => ∑ j ∈ Finset.range n,
        (singularValue (Matrix.toEuclideanLin (M₀ + s • matrixUnit i0 j0)).toContinuousLinearMap j) ^ q :=
      funext fun s => matrixSchattenSum_eq_sum_range hq _
    rw [hrew]
    have hterm_cont : ∀ j : ℕ, Continuous (fun s : ℝ =>
        (singularValue (Matrix.toEuclideanLin (M₀ + s • matrixUnit i0 j0)).toContinuousLinearMap j) ^ q) := by
      intro j
      refine Continuous.rpow_const ?_ (fun _ => Or.inr hq.le)
      let T₀ := (Matrix.toEuclideanLin M₀).toContinuousLinearMap
      let T₁ := (Matrix.toEuclideanLin (matrixUnit i0 j0)).toContinuousLinearMap
      have hT_eq : ∀ s : ℝ,
          (Matrix.toEuclideanLin (M₀ + s • matrixUnit i0 j0)).toContinuousLinearMap =
            T₀ + s • T₁ := fun s => by
        ext x i
        change ((M₀ + s • matrixUnit i0 j0) *ᵥ x.ofLp) i =
          (M₀ *ᵥ x.ofLp) i + s * ((matrixUnit i0 j0) *ᵥ x.ofLp) i
        simp [Matrix.add_mulVec, Matrix.smul_mulVec]
      rw [Metric.continuous_iff]
      intro s ε hε
      refine ⟨ε / (‖T₁‖ + 1), by positivity, fun s' hs' => ?_⟩
      rw [Real.dist_eq, hT_eq s', hT_eq s]
      have hdiff : (T₀ + s' • T₁) - (T₀ + s • T₁) = (s' - s) • T₁ := by
        ext x; simp [sub_smul]
      calc |singularValue (T₀ + s' • T₁) j - singularValue (T₀ + s • T₁) j|
          ≤ ‖(T₀ + s' • T₁) - (T₀ + s • T₁)‖ := abs_singularValue_sub_le _ _ j
        _ = |s' - s| * ‖T₁‖ := by rw [hdiff, norm_smul, Real.norm_eq_abs]
        _ ≤ |s' - s| * (‖T₁‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        _ < (ε / (‖T₁‖ + 1)) * (‖T₁‖ + 1) := by
            rw [Real.dist_eq] at hs'
            exact mul_lt_mul_of_pos_right hs' (by positivity)
        _ = ε := div_mul_cancel₀ ε (by positivity)
    have hsum_cont : ∀ s : Finset ℕ, Continuous (fun x : ℝ =>
        ∑ j ∈ s, (singularValue (Matrix.toEuclideanLin (M₀ + x • matrixUnit i0 j0)).toContinuousLinearMap j) ^ q) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [continuous_const]
      | insert a s ha ih =>
        have : (fun x : ℝ => ∑ j ∈ insert a s,
            (singularValue (Matrix.toEuclideanLin (M₀ + x • matrixUnit i0 j0)).toContinuousLinearMap j) ^ q) =
            fun x => (singularValue (Matrix.toEuclideanLin (M₀ + x • matrixUnit i0 j0)).toContinuousLinearMap a) ^ q +
              ∑ j ∈ s, (singularValue (Matrix.toEuclideanLin (M₀ + x • matrixUnit i0 j0)).toContinuousLinearMap j) ^ q := by
          ext x; exact Finset.sum_insert ha
        rw [this]
        exact (hterm_cont a).add ih
    exact hsum_cont (Finset.range n)
  have hG_pos : ∀ s : ℝ, 0 < G s := fun s => by
    refine matrixSchattenSum_pos_of_entry_ne_zero hq _ (i := i0) (j := i0) ?_
    have hne' : (i0, i0) ≠ (i0, j0) := fun h => hij (congrArg Prod.snd h)
    have hunit : matrixUnit i0 j0 i0 i0 = 0 := by simp [matrixUnit, hij]
    simp only [Matrix.add_apply, Matrix.smul_apply, hunit, smul_eq_mul, mul_zero, add_zero]
    exact (hM₀_pos i0 i0 hne').ne'
  have hshift : ∀ t : ℝ, G (s₁ + t) = matrixSchattenSum q (badMatrix n p + t • matrixUnit i0 j0) := by
    intro t
    dsimp [G]
    congr 1
    ext i j
    simp only [M₀, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hderivG : HasDerivAt (fun t : ℝ => G (s₁ + t)) D 0 := by
    simpa [funext hshift] using hderiv
  obtain ⟨t, ht_pos, ht_lt⟩ := exists_pos_lt_of_hasDerivAt_neg hderivG hD_neg
  have hdrop : G (s₁ + t) < G s₁ := by simpa using ht_lt
  obtain ⟨u, t₀, hu_pos, ht₀_pos, ht₀_lt, hpos_neg, hpos_0, hpos_pos, hlt_mono, hlt_lc⟩ :=
    exists_energy_reversal_of_continuous_pos_drop hG_cont hG_pos hs₁_pos (by linarith) hdrop hβ hδ
  exact ⟨n, hn, M₀, u, t₀, hM₀_nonneg, hM₀_zero, hM₀_pos, hu_pos, ht₀_pos, ht₀_lt,
    hpos_neg, hpos_0, hpos_pos, hlt_mono, hlt_lc⟩

end SlabTransmission.ReversalMatrices
end
