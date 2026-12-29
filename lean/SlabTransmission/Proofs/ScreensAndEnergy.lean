-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SlabTransmission.Defs.Statements
public import SlabTransmission.Proofs.BadMatrix
public import SlabTransmission.Proofs.EndOperators
public import SlabTransmission.Proofs.EndPositivity
public import SlabTransmission.Proofs.EndComparison
public import SlabTransmission.Proofs.SobolevSlab
public import SlabTransmission.Proofs.SobolevTrace
public import SlabTransmission.Proofs.BoxPairing
public import SlabTransmission.Proofs.BoxFreeLimit
public import SlabTransmission.Proofs.FreeSlab
public import SlabTransmission.Proofs.SingularValues
public import SlabTransmission.Proofs.SingularValuesFinDim
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

open MeasureTheory Set Filter Topology Real Matrix Classical
open scoped ENNReal ContDiff RealInnerProductSpace Matrix Kronecker

noncomputable section

namespace SlabTransmission.ScreensAndEnergy

open SlabTransmission.SingularValues SlabTransmission.SingularValuesFinDim
open SlabTransmission.EndOperators SlabTransmission.EndPositivity SlabTransmission.EndComparison
open SlabTransmission.SobolevSlab SlabTransmission.SobolevTrace
open SlabTransmission.BoxEigenbasis SlabTransmission.BoxPairing SlabTransmission.BoxFreeLimit
open SlabTransmission.FreeSlab SlabTransmission.BadMatrix

/-!
# Theorem 3 Parts 2, 3, and 4: Higher-Dimensional Classification (`k ≥ 2`)

This module proves the 2nd, 3rd, and 4th conjuncts of `SlabTransmission.Statements.Theorem_3_Class_Prop`:
1. `theorem_3_part2`: For `k ≥ 2`, `𝒫_1` and `𝒮_{2m}` (`m ≥ 1`) are monotone under domain
   enlargement `O ⊆ O'` and are monotone and log-convex in `E < π² / l²`.
2. `theorem_3_part3`: For `k ≥ 2`, arbitrarily large inclusion reversals (`> M`) with prescribed
   bounded open nonempty openings `S₀, Sₗ` for every `𝒫_n` (`n ≥ 2`) and every `𝒮_q`
   (`q > 0`, `q ∉ 2ℕ_{≥1}`).
3. `theorem_3_part4`: For `k ≥ 2`, local strict energy-monotonicity and log-convexity reversals
   on every nonempty open interval `(E₀, E₁)` with `E₁ ≤ π² / l²`, for every `𝒫_n` (`n ≥ 2`)
   and every `𝒮_q` (`q > 0`, `q ∉ 2ℕ_{≥1}`).
-/

/-! ## Section 1: Positive side in higher dimensions (`theorem_3_part2`) -/

section Part2

/-! ### 1.1 Finite-matrix monotonicity & log-convexity of `𝒮_{2m}` (`m ≥ 1`) -/

private lemma matrix_mul_nonneg {a b c : ℕ} {A : Matrix (Fin a) (Fin b) ℝ}
    {B : Matrix (Fin b) (Fin c) ℝ} (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j) :
    ∀ i j, 0 ≤ (A * B) i j := fun i j => by
  rw [Matrix.mul_apply]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (hA i k) (hB k j)

private lemma matrix_mul_le_mul {a b c : ℕ} {A₁ A₂ : Matrix (Fin a) (Fin b) ℝ}
    {B₁ B₂ : Matrix (Fin b) (Fin c) ℝ}
    (hA₁ : ∀ i j, 0 ≤ A₁ i j) (hB₁ : ∀ i j, 0 ≤ B₁ i j)
    (hA : ∀ i j, A₁ i j ≤ A₂ i j) (hB : ∀ i j, B₁ i j ≤ B₂ i j) :
    ∀ i j, (A₁ * B₁) i j ≤ (A₂ * B₂) i j := fun i j => by
  rw [Matrix.mul_apply, Matrix.mul_apply]
  exact Finset.sum_le_sum fun k _ =>
    mul_le_mul (hA i k) (hB k j) (hB₁ k j) ((hA₁ i k).trans (hA i k))

private lemma matrix_pow_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (m : ℕ) : ∀ i j, 0 ≤ (A ^ m) i j := by
  induction m with
  | zero => intro i j; simp [Matrix.one_apply]; split_ifs <;> norm_num
  | succ k ih => rw [pow_succ]; exact matrix_mul_nonneg ih hA

private lemma matrix_pow_le_pow {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hAB : ∀ i j, A i j ≤ B i j) (m : ℕ) :
    ∀ i j, (A ^ m) i j ≤ (B ^ m) i j := by
  induction m with
  | zero => intro i j; simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact matrix_mul_le_mul (matrix_pow_nonneg hA k) hA ih hAB

private lemma sum_inner_orthonormalBasis_toEuclideanLin {b : ℕ}
    (e : OrthonormalBasis (Fin b) ℝ (Euc b)) (A : Matrix (Fin b) (Fin b) ℝ) :
    ∑ i : Fin b, ⟪e i, Matrix.toEuclideanLin A (e i)⟫ = A.trace := by
  have h1 : ∀ i : Fin b,
      ⟪e i, Matrix.toEuclideanLin A (e i)⟫ =
        ∑ r : Fin b, ∑ s : Fin b, A r s * ((e i r) * (e i s)) := fun i => by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    refine Finset.sum_congr rfl fun s _ => by ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  have hswap : ∀ r : Fin b,
      ∑ i : Fin b, ∑ s : Fin b, A r s * (e i r * e i s) =
      ∑ s : Fin b, A r s * ∑ i : Fin b, e i r * e i s := fun r => by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => (Finset.mul_sum _ _ _).symm
  simp_rw [hswap]
  have horth_coord : ∀ r s : Fin b, ∑ i : Fin b, e i r * e i s = if r = s then 1 else 0 := by
    intro r s
    let std := EuclideanSpace.basisFun (Fin b) ℝ
    have hrepr : std s = ∑ i : Fin b, ⟪e i, std s⟫ • e i := (e.sum_repr' (std s)).symm
    have hinner : ⟪std r, std s⟫ = ∑ i : Fin b, ⟪e i, std s⟫ * ⟪std r, e i⟫ := by
      conv_lhs => rw [hrepr]
      rw [inner_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [inner_smul_right]
    have hcoord : ∀ (t : Fin b) (v : Euc b), ⟪std t, v⟫ = v t := fun t v => by
      simp [std, EuclideanSpace.basisFun_apply, PiLp.inner_apply]
    have hcoord' : ∀ (t : Fin b) (v : Euc b), ⟪v, std t⟫ = v t := fun t v => by
      rw [real_inner_comm, hcoord]
    have hlhs : ⟪std r, std s⟫ = if r = s then 1 else 0 :=
      orthonormal_iff_ite.mp std.orthonormal r s
    rw [hlhs] at hinner
    rw [hinner]
    refine Finset.sum_congr rfl fun i _ => by rw [hcoord', hcoord, mul_comm]
  simp_rw [horth_coord]
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_eq_single r]
  · simp [Matrix.diag]
  · intro s _ hsr; simp [Ne.symm hsr]
  · intro hr; exact absurd (Finset.mem_univ r) hr

private lemma toEuclideanLin_adjoint_comp_self' {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) :
    (Matrix.toEuclideanLin M).adjoint ∘ₗ Matrix.toEuclideanLin M =
      Matrix.toEuclideanLin (Mᵀ * M) := by
  have hadj : (Matrix.toEuclideanLin M).adjoint = Matrix.toEuclideanLin Mᵀ := by
    apply LinearMap.ext; intro y; apply ext_inner_right ℝ; intro x
    rw [LinearMap.adjoint_inner_left]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, Matrix.transpose_apply]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hadj]
  exact (Matrix.toLpLin_mul 2 2 2 Mᵀ M).symm

/-- For any real matrix `M : Matrix (Fin a) (Fin b) ℝ` and `m ≥ 1`,
`matrixSchattenSum (2 * m) M = ((Mᵀ * M) ^ m).trace`. -/
lemma matrixSchattenSum_two_mul_eq_trace {a b m : ℕ} (hm : 1 ≤ m)
    (M : Matrix (Fin a) (Fin b) ℝ) :
    matrixSchattenSum (2 * (m : ℝ)) M = ((Mᵀ * M) ^ m).trace := by
  have hq : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  rw [BadMatrix.matrixSchattenSum_eq_sum_eigenvalues hq M]
  let T := (Matrix.toEuclideanLin M).toContinuousLinearMap
  have hd : Module.finrank ℝ (Euc b) = b := by simp
  let hS := T.toLinearMap.isSymmetric_adjoint_comp_self
  let e : OrthonormalBasis (Fin b) ℝ (Euc b) := hS.eigenvectorBasis hd
  have hSpow : ∀ k : ℕ, ∀ i : Fin b,
      Matrix.toEuclideanLin ((Mᵀ * M) ^ k) (e i) = (hS.eigenvalues hd i) ^ k • e i := by
    intro k i
    induction k with
    | zero => simp [Matrix.toEuclideanLin]
    | succ k ih =>
      rw [pow_succ]
      change (Matrix.toLpLin 2 2 ((Mᵀ * M) ^ k * (Mᵀ * M))) (e i) = _
      rw [Matrix.toLpLin_mul 2 2 2, LinearMap.comp_apply]
      have h1 : Matrix.toEuclideanLin (Mᵀ * M) (e i) = hS.eigenvalues hd i • e i := by
        have h2 := hS.apply_eigenvectorBasis hd i
        rw [RCLike.ofReal_real_eq_id, id_eq] at h2
        have h3 : T.toLinearMap.adjoint ∘ₗ T.toLinearMap = Matrix.toEuclideanLin (Mᵀ * M) :=
          toEuclideanLin_adjoint_comp_self' M
        have h2' := congrArg (fun L : Euc b →ₗ[ℝ] Euc b => L (e i)) h3
        rw [← h2']
        exact h2
      change Matrix.toEuclideanLin ((Mᵀ * M) ^ k) (Matrix.toEuclideanLin (Mᵀ * M) (e i)) = _
      rw [h1, map_smul, ih, smul_smul, pow_succ, mul_comm]
  rw [← sum_inner_orthonormalBasis_toEuclideanLin e ((Mᵀ * M) ^ m)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hSpow m i, inner_smul_right, orthonormal_iff_ite.mp e.orthonormal i i, if_pos rfl, mul_one]
  have hexp : (2 * (m : ℝ)) / 2 = (m : ℝ) := by ring
  rw [hexp, Real.rpow_natCast]

/-- Monotonicity of `matrixSchattenSum (2 * m)` for `0 ≤ A ≤ B` entrywise. -/
lemma matrixSchattenSum_two_mul_mono {a b m : ℕ} (hm : 1 ≤ m)
    {A B : Matrix (Fin a) (Fin b) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hAB : ∀ i j, A i j ≤ B i j) :
    matrixSchattenSum (2 * (m : ℝ)) A ≤ matrixSchattenSum (2 * (m : ℝ)) B := by
  rw [matrixSchattenSum_two_mul_eq_trace hm A, matrixSchattenSum_two_mul_eq_trace hm B]
  have hATA : ∀ i j, 0 ≤ (Aᵀ * A) i j := matrix_mul_nonneg (fun i j => hA j i) hA
  have hAT_le : ∀ i j, (Aᵀ * A) i j ≤ (Bᵀ * B) i j :=
    matrix_mul_le_mul (fun i j => hA j i) hA (fun i j => hAB j i) hAB
  have hpow := matrix_pow_le_pow hATA hAT_le m
  exact Finset.sum_le_sum fun i _ => hpow i i

/-- Cycle sum expansion of `((Mᵀ * M) ^ m).trace` as a sum over `Fin m → Fin a × Fin b`. -/
private lemma trace_transpose_mul_pow_eq_sum {a b m : ℕ} (hm : 1 ≤ m)
    (M : Matrix (Fin a) (Fin b) ℝ) :
    ((Mᵀ * M) ^ m).trace =
      ∑ c : Fin m → Fin a × Fin b,
        ∏ r : Fin m, M (c r).1 (c r).2 * M (c r).1 (c ⟨(r.1 + 1) % m, Nat.mod_lt _ hm⟩).2 := by
  -- Prove by induction on k ≥ 1 for matrix entry ((Mᵀ * M) ^ k) j₀ j_k
  have hentry : ∀ (k : ℕ) (hk : 1 ≤ k) (j₀ jₖ : Fin b),
      ((Mᵀ * M) ^ k) j₀ jₖ =
        ∑ p : (Fin k → Fin a) × (Fin (k - 1) → Fin b),
          ∏ r : Fin k,
            M (p.1 r) (if h0 : r.1 = 0 then j₀ else p.2 ⟨r.1 - 1, by have := r.2; omega⟩) *
            M (p.1 r) (if h1 : r.1 + 1 = k then jₖ else p.2 ⟨r.1, by have := r.2; omega⟩) := by
    intro k
    induction k with
    | zero => intro hk; omega
    | succ k ih =>
      intro _ j₀ jₖ
      cases k with
      | zero =>
        rw [pow_one, Matrix.mul_apply]
        simp only [Matrix.transpose_apply]
        rw [Fintype.sum_prod_type]
        have h1 : ∀ f : Fin 1 → Fin a,
            (∑ _g : Fin 0 → Fin b,
              ∏ r : Fin 1,
                M (f r) (if h0 : r.1 = 0 then j₀ else _g ⟨r.1 - 1, by have := r.2; omega⟩) *
                M (f r) (if h1 : r.1 + 1 = 1 then jₖ else _g ⟨r.1, by have := r.2; omega⟩)) =
              M (f 0) j₀ * M (f 0) jₖ := fun f => by
          rw [Fintype.sum_unique, Fin.prod_univ_one]; rfl
        simp_rw [h1]
        let e : Fin a ≃ (Fin 1 → Fin a) := (Equiv.funUnique (Fin 1) (Fin a)).symm
        rw [← Equiv.sum_comp e]
        rfl
      | succ k' =>
        rw [pow_succ, Matrix.mul_apply]
        have hstep : ∀ x : Fin b, ((Mᵀ * M) ^ (k' + 1)) j₀ x * (Mᵀ * M) x jₖ =
            ∑ i : Fin a, ((Mᵀ * M) ^ (k' + 1)) j₀ x * (M i x * M i jₖ) := fun x => by
          rw [Matrix.mul_apply, Finset.mul_sum]; rfl
        simp_rw [hstep, ih (by omega)]
        let φ : ((Fin (k' + 1 + 1) → Fin a) × (Fin (k' + 1 + 1 - 1) → Fin b)) ≃
            (Fin b × Fin a) × ((Fin (k' + 1) → Fin a) × (Fin k' → Fin b)) :=
          { toFun := fun p =>
              ((p.2 ⟨k', by omega⟩, p.1 ⟨k' + 1, by omega⟩),
               (fun r => p.1 r.castSucc, fun s => p.2 s.castSucc))
            invFun := fun q =>
              (fun r => if hr : r.1 < k' + 1 then q.2.1 ⟨r.1, hr⟩ else q.1.2,
               fun s => if hs : s.1 < k' then q.2.2 ⟨s.1, hs⟩ else q.1.1)
            left_inv := fun p => by
              ext r
              · by_cases hr : r.1 < k' + 1
                · simp [hr]
                · have hr2 := r.2
                  have hreq : r = ⟨k' + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
                  simp only [hr, ↓reduceDIte]; rw [hreq]
              · by_cases hs : r.1 < k'
                · simp [hs]
                · have hs2 := r.2
                  have hseq : r = ⟨k', by omega⟩ := Fin.ext (by dsimp only; omega)
                  simp only [hs, ↓reduceDIte]; rw [hseq]
            right_inv := fun q => by
              ext
              · simp
              · simp
              · rename_i r; simp [r.2]
              · rename_i s; simp [s.2] }
        conv_rhs => rw [← Equiv.sum_comp φ.symm]
        simp only [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun g _ => ?_
        dsimp only [φ, Equiv.coe_fn_symm_mk]
        conv_rhs => rw [Fin.prod_univ_castSucc]
        have hlast : (Fin.last (k' + 1)).1 = k' + 1 := rfl
        have hlast_term :
            M (if hr : (Fin.last (k' + 1)).1 < k' + 1 then f ⟨(Fin.last (k' + 1)).1, hr⟩ else i)
              (if h0 : (Fin.last (k' + 1)).1 = 0 then j₀
                else if hs : (Fin.last (k' + 1)).1 - 1 < k' then g ⟨(Fin.last (k' + 1)).1 - 1, hs⟩ else x) *
            M (if hr : (Fin.last (k' + 1)).1 < k' + 1 then f ⟨(Fin.last (k' + 1)).1, hr⟩ else i)
              (if h1 : (Fin.last (k' + 1)).1 + 1 = k' + 1 + 1 then jₖ
                else if hs : (Fin.last (k' + 1)).1 < k' then g ⟨(Fin.last (k' + 1)).1, hs⟩ else x) =
            M i x * M i jₖ := by
          simp [hlast]
        rw [hlast_term]
        congr 1
        refine Finset.prod_congr rfl fun r _ => ?_
        have hr_lt' : (r : ℕ) < k' + 1 := r.2
        have hr_eta : (⟨(r : ℕ), hr_lt'⟩ : Fin (k' + 1)) = r := Fin.ext rfl
        simp only [Fin.val_castSucc, hr_lt', ↓reduceDIte, hr_eta]
        congr 1
        · congr 1
          by_cases h0 : (r : ℕ) = 0
          · simp [h0]
          · have hs : (r : ℕ) - 1 < k' := by omega
            simp [h0, hs]
        · congr 1
          by_cases h1 : (r : ℕ) + 1 = k' + 1
          · have h1' : (r : ℕ) = k' := by omega
            have h2' : (r : ℕ) ≠ k' + 1 := by omega
            have hs : ¬ (r : ℕ) < k' := by omega
            simp [h1', h2', hs]
          · have h1' : (r : ℕ) ≠ k' := by omega
            have h2' : (r : ℕ) ≠ k' + 1 := by omega
            have hs : (r : ℕ) < k' := by omega
            simp [h1', h2', hs]
  rw [Matrix.trace]
  simp only [Matrix.diag_apply]
  simp_rw [hentry m hm]
  let ψ : (Fin m → Fin a × Fin b) ≃ Fin b × ((Fin m → Fin a) × (Fin (m - 1) → Fin b)) :=
    { toFun := fun c =>
        ((c ⟨0, hm⟩).2, (fun r => (c r).1, fun s => (c ⟨s.1 + 1, by have := s.2; omega⟩).2))
      invFun := fun q r =>
        (q.2.1 r, if h0 : r.1 = 0 then q.1 else q.2.2 ⟨r.1 - 1, by have := r.2; omega⟩)
      left_inv := fun c => by
        ext r
        · rfl
        · dsimp only
          split_ifs with h0
          · have heq : (⟨0, hm⟩ : Fin m) = r := Fin.ext (by dsimp only; omega)
            exact congrArg (fun idx => ((c idx).2 : ℕ)) heq
          · have hr2 := r.2
            have heq : (⟨r.1 - 1 + 1, by omega⟩ : Fin m) = r := Fin.ext (by dsimp only; omega)
            exact congrArg (fun idx => ((c idx).2 : ℕ)) heq
      right_inv := fun q => by
        ext
        · simp
        · rfl
        · rename_i s; simp }
  conv_rhs => rw [← Equiv.sum_comp ψ.symm]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j₀ _ => Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => ?_
  dsimp only [ψ, Equiv.coe_fn_symm_mk]
  refine Finset.prod_congr rfl fun r _ => ?_
  congr 1
  congr 1
  by_cases h1 : r.1 + 1 = m
  · have hmod : (r.1 + 1) % m = 0 := by rw [h1, Nat.mod_self]
    simp [h1, hmod]
  · have hlt : r.1 + 1 < m := by have := r.2; omega
    have hmod : (r.1 + 1) % m = r.1 + 1 := Nat.mod_eq_of_lt hlt
    have hne0 : (r.1 + 1) % m ≠ 0 := by omega
    simp [h1, hne0, hmod]

private lemma finset_prod_rpow' {ι : Type*} (s : Finset ι) (f : ι → ℝ) (p : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ p = ∏ i ∈ s, (f i) ^ p := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-- Entrywise log-convexity of nonnegative matrices passes to `matrixSchattenSum (2 * m)` (`m ≥ 1`). -/
lemma matrixSchattenSum_two_mul_logConvex {a b m : ℕ} (hm : 1 ≤ m)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (M₀ M₁ Mθ : Matrix (Fin a) (Fin b) ℝ)
    (h0 : ∀ i j, 0 ≤ M₀ i j) (h1 : ∀ i j, 0 ≤ M₁ i j) (hθ : ∀ i j, 0 ≤ Mθ i j)
    (hle : ∀ i j, Mθ i j ≤ (M₀ i j) ^ (1 - θ) * (M₁ i j) ^ θ) :
    matrixSchattenSum (2 * (m : ℝ)) Mθ ≤
      (matrixSchattenSum (2 * (m : ℝ)) M₀) ^ (1 - θ) *
      (matrixSchattenSum (2 * (m : ℝ)) M₁) ^ θ := by
  rw [matrixSchattenSum_two_mul_eq_trace hm Mθ,
    matrixSchattenSum_two_mul_eq_trace hm M₀,
    matrixSchattenSum_two_mul_eq_trace hm M₁,
    trace_transpose_mul_pow_eq_sum hm Mθ,
    trace_transpose_mul_pow_eq_sum hm M₀,
    trace_transpose_mul_pow_eq_sum hm M₁]
  let w : Matrix (Fin a) (Fin b) ℝ → (Fin m → Fin a × Fin b) → ℝ := fun M c =>
    ∏ r : Fin m, M (c r).1 (c r).2 * M (c r).1 (c ⟨(r.1 + 1) % m, Nat.mod_lt _ hm⟩).2
  have hw_nn : ∀ (M : Matrix (Fin a) (Fin b) ℝ), (∀ i j, 0 ≤ M i j) → ∀ c, 0 ≤ w M c :=
    fun M hM c => Finset.prod_nonneg fun r _ => mul_nonneg (hM _ _) (hM _ _)
  have hw_le : ∀ c, w Mθ c ≤ (w M₀ c) ^ (1 - θ) * (w M₁ c) ^ θ := fun c => by
    dsimp only [w]
    rw [finset_prod_rpow' _ _ _ (fun r _ => mul_nonneg (h0 _ _) (h0 _ _)),
      finset_prod_rpow' _ _ _ (fun r _ => mul_nonneg (h1 _ _) (h1 _ _)),
      ← Finset.prod_mul_distrib]
    have hprod_mono : ∀ (s : Finset (Fin m)) (u v : Fin m → ℝ),
        (∀ r ∈ s, 0 ≤ u r) → (∀ r ∈ s, u r ≤ v r) → ∏ r ∈ s, u r ≤ ∏ r ∈ s, v r := by
      intro s u v hu huv
      induction s using Finset.induction_on with
      | empty => simp
      | @insert x s hx ih =>
        rw [Finset.prod_insert hx, Finset.prod_insert hx]
        exact mul_le_mul (huv x (Finset.mem_insert_self x s))
          (ih (fun r hr => hu r (Finset.mem_insert_of_mem hr))
            (fun r hr => huv r (Finset.mem_insert_of_mem hr)))
          (Finset.prod_nonneg fun r hr => hu r (Finset.mem_insert_of_mem hr))
          ((hu x (Finset.mem_insert_self x s)).trans (huv x (Finset.mem_insert_self x s)))
    refine hprod_mono Finset.univ _ _ (fun r _ => mul_nonneg (hθ _ _) (hθ _ _)) fun r _ => ?_
    rw [Real.mul_rpow (h0 _ _) (h0 _ _), Real.mul_rpow (h1 _ _) (h1 _ _)]
    have hmul := mul_le_mul (hle (c r).1 (c r).2)
      (hle (c r).1 (c ⟨(r.1 + 1) % m, Nat.mod_lt _ hm⟩).2)
      (hθ _ _)
      (mul_nonneg (Real.rpow_nonneg (h0 _ _) _) (Real.rpow_nonneg (h1 _ _) _))
    linarith
  let f : (Fin m → Fin a × Fin b) → ℝ := fun c => (w M₀ c) ^ (1 - θ)
  let g : (Fin m → Fin a × Fin b) → ℝ := fun c => (w M₁ c) ^ θ
  have hpq : (1 / (1 - θ)).HolderConjugate (1 / θ) := by
    rw [Real.holderConjugate_iff]
    exact ⟨(lt_div_iff₀ (by linarith)).mpr (by linarith), by simp⟩
  have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ (f := f) (g := g) hpq
    (fun c _ => Real.rpow_nonneg (hw_nn M₀ h0 c) _)
    (fun c _ => Real.rpow_nonneg (hw_nn M₁ h1 c) _)
  have hfp : ∀ c, f c ^ (1 / (1 - θ)) = w M₀ c := fun c => by
    dsimp only [f]
    rw [← Real.rpow_mul (hw_nn M₀ h0 c), mul_one_div_cancel (by linarith), Real.rpow_one]
  have hgq : ∀ c, g c ^ (1 / θ) = w M₁ c := fun c => by
    dsimp only [g]
    rw [← Real.rpow_mul (hw_nn M₁ h1 c), mul_one_div_cancel hθ0.ne', Real.rpow_one]
  calc ∑ c : Fin m → Fin a × Fin b, w Mθ c
      ≤ ∑ c : Fin m → Fin a × Fin b, f c * g c := Finset.sum_le_sum fun c _ => hw_le c
    _ ≤ (∑ c, f c ^ (1 / (1 - θ))) ^ (1 / (1 / (1 - θ))) *
        (∑ c, g c ^ (1 / θ)) ^ (1 / (1 / θ)) := hholder
    _ = (∑ c, w M₀ c) ^ (1 - θ) * (∑ c, w M₁ c) ^ θ := by
        simp_rw [hfp, hgq, one_div_one_div]

/-! ### 1.2 Dyadic-cube orthogonal projections on `L2Section k S` -/

private def dyadicCell {k : ℕ} (N : ℕ) (idx : Fin k → ℤ) : Set (Euc k) :=
  {y : Euc k | ∀ i : Fin k,
    ((idx i : ℝ) / (2 : ℝ) ^ N) ≤ y i ∧ y i < (((idx i : ℝ) + 1) / (2 : ℝ) ^ N)}

private lemma measurableSet_dyadicCell {k : ℕ} (N : ℕ) (idx : Fin k → ℤ) :
    MeasurableSet (dyadicCell (k := k) N idx) := by
  have h : dyadicCell (k := k) N idx =
      ⋂ i : Fin k, (fun y : Euc k => y i) ⁻¹'
        Set.Ico ((idx i : ℝ) / (2 : ℝ) ^ N) (((idx i : ℝ) + 1) / (2 : ℝ) ^ N) := by
    ext y; simp [dyadicCell]
  rw [h]
  exact MeasurableSet.iInter fun i =>
    measurableSet_Ico.preimage (EuclideanSpace.proj i).continuous.measurable

private lemma dyadicCell_pairwiseDisjoint {k : ℕ} (N : ℕ) :
    Pairwise (Function.onFun Disjoint (dyadicCell (k := k) N)) := by
  intro a b hab
  rw [Function.onFun, Set.disjoint_left]
  intro y hya hyb
  have hne : ∃ i : Fin k, a i ≠ b i := by
    by_contra hall; push Not at hall; exact hab (funext hall)
  obtain ⟨i, hi⟩ := hne
  have ha := hya i
  have hb := hyb i
  have h2 : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have h1 : (a i : ℝ) < (b i : ℝ) + 1 := by
    have := lt_of_le_of_lt ha.1 hb.2
    exact (div_lt_div_iff_of_pos_right h2).mp this
  have h2' : (b i : ℝ) < (a i : ℝ) + 1 := by
    have := lt_of_le_of_lt hb.1 ha.2
    exact (div_lt_div_iff_of_pos_right h2).mp this
  have hi1 : a i < b i + 1 := by exact_mod_cast h1
  have hi2 : b i < a i + 1 := by exact_mod_cast h2'
  omega

private lemma mem_dyadicCell_floor {k : ℕ} (N : ℕ) (y : Euc k) :
    y ∈ dyadicCell (k := k) N (fun i => ⌊(2 : ℝ) ^ N * y i⌋) := by
  intro i
  have h2 : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  constructor
  · rw [div_le_iff₀ h2, mul_comm]; exact Int.floor_le _
  · rw [lt_div_iff₀ h2, mul_comm]; exact Int.lt_floor_add_one _

private lemma dist_le_of_mem_dyadicCell {k : ℕ} (N : ℕ) (idx : Fin k → ℤ)
    {y z : Euc k} (hy : y ∈ dyadicCell N idx) (hz : z ∈ dyadicCell N idx) :
    dist y z ≤ Real.sqrt k / (2 : ℝ) ^ N := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  rw [dist_eq_norm]
  have hsq : ‖y - z‖ ^ 2 ≤ (Real.sqrt k / (2 : ℝ) ^ N) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, div_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
    have hcoord : ∀ i : Fin k, ((y - z) i) ^ 2 ≤ (1 / (2 : ℝ) ^ N) ^ 2 := fun i => by
      have ha := hy i
      have hb := hz i
      have hdiff : |y i - z i| ≤ 1 / (2 : ℝ) ^ N := by
        rw [abs_le]
        have h1 : ((idx i : ℝ) + 1) / (2 : ℝ) ^ N - (idx i : ℝ) / (2 : ℝ) ^ N = 1 / (2 : ℝ) ^ N := by ring
        constructor <;> linarith
      rw [← sq_abs ((y - z) i)]
      exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
    calc ∑ i : Fin k, ((y - z) i) ^ 2
        ≤ ∑ _i : Fin k, (1 / (2 : ℝ) ^ N) ^ 2 := Finset.sum_le_sum fun i _ => hcoord i
      _ = (k : ℝ) * (1 / (2 : ℝ) ^ N) ^ 2 := by simp
      _ = (k : ℝ) / ((2 : ℝ) ^ N) ^ 2 := by ring
  nlinarith [norm_nonneg (y - z), div_nonneg (Real.sqrt_nonneg k) h2.le]

/-- Boundedness of `S` puts all dyadic cells meeting `S` inside a finite `Finset (Fin k → ℤ)`. -/
private lemma exists_finset_dyadicCells_cover {k : ℕ} {S : Set (Euc k)}
    (hSb : Bornology.IsBounded S) (N : ℕ) :
    ∃ F : Finset (Fin k → ℤ), ∀ y ∈ S, (fun i => ⌊(2 : ℝ) ^ N * y i⌋) ∈ F := by
  obtain ⟨R, hR⟩ := hSb.subset_closedBall (0 : Euc k)
  let M : ℤ := ⌈(2 : ℝ) ^ N * max R 0⌉ + 2
  let I : Finset ℤ := Finset.Icc (-M) M
  refine ⟨Fintype.piFinset (fun _ : Fin k => I), fun y hy => ?_⟩
  rw [Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_Icc]
  have hy_norm : ‖y‖ ≤ max R 0 := by
    have h1 := Metric.mem_closedBall.mp (hR hy)
    rw [dist_zero_right] at h1
    exact h1.trans (le_max_left R 0)
  have hyi : |y i| ≤ max R 0 := (PiLp.norm_apply_le y i).trans hy_norm
  have h2 : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have hmul : |(2 : ℝ) ^ N * y i| ≤ (2 : ℝ) ^ N * max R 0 := by
    rw [abs_mul, abs_of_pos h2]; exact mul_le_mul_of_nonneg_left hyi h2.le
  have hceil : (2 : ℝ) ^ N * max R 0 ≤ (⌈(2 : ℝ) ^ N * max R 0⌉ : ℝ) := Int.le_ceil _
  constructor
  · have hlow : ((-M : ℤ) : ℝ) ≤ (2 : ℝ) ^ N * y i := by
      have := (abs_le.mp hmul).1
      dsimp [M]; push_cast; linarith
    exact Int.le_floor.mpr hlow
  · have hhi : (2 : ℝ) ^ N * y i < (M : ℝ) := by
      have := (abs_le.mp hmul).2
      dsimp [M]; push_cast; linarith
    exact (Int.floor_le _).trans hhi.le |> fun h => by exact_mod_cast h

/-- Given a bounded open set `S ⊂ ℝ^k` and scale `N`, the finite set of active dyadic cells
with strictly positive intersection measure with `S`, together with their normalized indicator
orthonormal family in `L2Section k S`. -/
private structure DyadicBasis (k : ℕ) (S : Set (Euc k)) (N : ℕ) where
  n : ℕ
  cells : Fin n → Set (Euc k)
  meas : ∀ i, MeasurableSet (cells i)
  sub : ∀ i, cells i ⊆ S
  pos : ∀ i, 0 < (volume (cells i)).toReal
  fin : ∀ i, volume (cells i) < ⊤
  disj : Pairwise (Function.onFun Disjoint cells)
  diam : ∀ i, ∀ y ∈ cells i, ∀ z ∈ cells i, dist y z ≤ Real.sqrt k / (2 : ℝ) ^ N
  ae_cover : volume (S \ ⋃ i : Fin n, cells i) = 0

private lemma exists_dyadicBasis {k : ℕ} {S : Set (Euc k)}
    (hSo : IsOpen S) (hSb : Bornology.IsBounded S) (N : ℕ) :
    Nonempty (DyadicBasis k S N) := by
  obtain ⟨R, hR⟩ := hSb.subset_closedBall (0 : Euc k)
  have hS_fin : volume S < ⊤ :=
    lt_of_le_of_lt (measure_mono hR) (isCompact_closedBall (0 : Euc k) R).measure_lt_top
  obtain ⟨F, hF⟩ := exists_finset_dyadicCells_cover hSb N
  let Fpos : Finset (Fin k → ℤ) := F.filter (fun idx => 0 < (volume (S ∩ dyadicCell N idx)).toReal)
  let e : Fin Fpos.card ≃ Fpos := (Fpos.equivFin).symm
  refine ⟨⟨Fpos.card, fun i => S ∩ dyadicCell N (e i).1,
    fun i => hSo.measurableSet.inter (measurableSet_dyadicCell N _),
    fun _ => Set.inter_subset_left,
    fun i => (Finset.mem_filter.mp (e i).2).2,
    fun i => lt_of_le_of_lt (measure_mono Set.inter_subset_left) hS_fin,
    fun i j hij => ((dyadicCell_pairwiseDisjoint N (by
      intro h; exact hij (e.injective (Subtype.ext h)))).mono Set.inter_subset_right Set.inter_subset_right),
    fun i y hy z hz => dist_le_of_mem_dyadicCell N _ hy.2 hz.2,
    ?_⟩⟩
  have hsub : S \ ⋃ i : Fin Fpos.card, (S ∩ dyadicCell N (e i).1) ⊆
      ⋃ idx ∈ F \ Fpos, (S ∩ dyadicCell N idx) := by
    intro y ⟨hyS, hynot⟩
    have hidx : (fun j => ⌊(2 : ℝ) ^ N * y j⌋) ∈ F := hF y hyS
    have hmem : y ∈ S ∩ dyadicCell N (fun j => ⌊(2 : ℝ) ^ N * y j⌋) :=
      ⟨hyS, mem_dyadicCell_floor N y⟩
    refine Set.mem_biUnion (Finset.mem_sdiff.mpr ⟨hidx, ?_⟩) hmem
    intro hin
    apply hynot
    refine Set.mem_iUnion.mpr ⟨e.symm ⟨_, hin⟩, ?_⟩
    simpa [Equiv.apply_symm_apply] using hmem
  refine measure_mono_null hsub ?_
  have hbi : (⋃ idx ∈ F \ Fpos, S ∩ dyadicCell N idx) =
      ⋃ idx ∈ (↑(F \ Fpos) : Set (Fin k → ℤ)), S ∩ dyadicCell N idx := rfl
  rw [hbi, measure_biUnion_null_iff (F \ Fpos).countable_toSet]
  intro idx hidx
  have hidx' : idx ∈ F \ Fpos := hidx
  have hnot : ¬ (0 < (volume (S ∩ dyadicCell N idx)).toReal) :=
    fun h => (Finset.mem_sdiff.mp hidx').2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hidx').1, h⟩)
  have hfin : volume (S ∩ dyadicCell N idx) < ⊤ :=
    lt_of_le_of_lt (measure_mono Set.inter_subset_left) hS_fin
  have hzero : (volume (S ∩ dyadicCell N idx)).toReal = 0 :=
    le_antisymm (not_lt.mp hnot) ENNReal.toReal_nonneg
  exact (ENNReal.toReal_eq_zero_iff _).mp hzero |>.resolve_right hfin.ne

private def DyadicBasis.vec {k : ℕ} {S : Set (Euc k)} {N : ℕ}
    (B : DyadicBasis k S N) (i : Fin B.n) : L2Section k S :=
  let c : ℝ := (Real.sqrt (volume (B.cells i)).toReal)⁻¹
  let hM : MemLp ((B.cells i).indicator (fun _ : Euc k => c)) 2 volume :=
    memLp_indicator_const 2 (B.meas i).nullMeasurableSet c (Or.inr (B.fin i).ne)
  ⟨hM.toLp _, by
    show ∀ᵐ y ∂volume, y ∉ S → (hM.toLp _ : Euc k → ℝ) y = 0
    filter_upwards [MemLp.coeFn_toLp hM] with y hy hyS
    rw [hy]; exact Set.indicator_of_notMem (fun h => hyS (B.sub i h)) _⟩

private lemma DyadicBasis.vec_nonneg {k : ℕ} {S : Set (Euc k)} {N : ℕ}
    (B : DyadicBasis k S N) (i : Fin B.n) :
    0 ≤ᵐ[volume] (B.vec i : Euc k → ℝ) := by
  let c : ℝ := (Real.sqrt (volume (B.cells i)).toReal)⁻¹
  let hM : MemLp ((B.cells i).indicator (fun _ : Euc k => c)) 2 volume :=
    memLp_indicator_const 2 (B.meas i).nullMeasurableSet c (Or.inr (B.fin i).ne)
  filter_upwards [MemLp.coeFn_toLp hM] with y hy
  change 0 ≤ (hM.toLp _ : Euc k → ℝ) y
  rw [hy]
  exact Set.indicator_nonneg (fun _ _ => by dsimp [c]; positivity) y

private lemma DyadicBasis.orthonormal {k : ℕ} {S : Set (Euc k)} {N : ℕ}
    (B : DyadicBasis k S N) : Orthonormal ℝ B.vec := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [inner_L2Section_eq]
  let ci : ℝ := (Real.sqrt (volume (B.cells i)).toReal)⁻¹
  let cj : ℝ := (Real.sqrt (volume (B.cells j)).toReal)⁻¹
  let hMi : MemLp ((B.cells i).indicator (fun _ : Euc k => ci)) 2 volume :=
    memLp_indicator_const 2 (B.meas i).nullMeasurableSet ci (Or.inr (B.fin i).ne)
  let hMj : MemLp ((B.cells j).indicator (fun _ : Euc k => cj)) 2 volume :=
    memLp_indicator_const 2 (B.meas j).nullMeasurableSet cj (Or.inr (B.fin j).ne)
  have hae : (fun y : Euc k => (B.vec i : Euc k → ℝ) y * (B.vec j : Euc k → ℝ) y) =ᵐ[volume]
      fun y => (B.cells i).indicator (fun _ => ci) y * (B.cells j).indicator (fun _ => cj) y := by
    filter_upwards [MemLp.coeFn_toLp hMi, MemLp.coeFn_toLp hMj] with y hi hj
    change (hMi.toLp _ : Euc k → ℝ) y * (hMj.toLp _ : Euc k → ℝ) y = _
    rw [hi, hj]
  rw [integral_congr_ae hae]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    have hrew : (fun y : Euc k => (B.cells i).indicator (fun _ => ci) y *
        (B.cells i).indicator (fun _ => ci) y) = (B.cells i).indicator (fun _ => ci ^ 2) := by
      ext y; by_cases hy : y ∈ B.cells i <;> simp [hy, sq]
    rw [hrew, integral_indicator_const _ (B.meas i), smul_eq_mul, Measure.real]
    dsimp only [ci]
    rw [inv_pow, Real.sq_sqrt (B.pos i).le]
    exact mul_inv_cancel₀ (B.pos i).ne'
  · simp only [hij, ↓reduceIte]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ B.cells i
    · have hnot : y ∉ B.cells j := Set.disjoint_left.mp (B.disj hij) hy
      simp [hy, hnot]
    · simp [hy]

/-- Orthogonal projection onto `span(B.vec)` in `L2Section k S`. -/
private def DyadicBasis.proj {k : ℕ} {S : Set (Euc k)} {N : ℕ}
    (B : DyadicBasis k S N) : L2Section k S →L[ℝ] L2Section k S :=
  ∑ i : Fin B.n, (innerSL ℝ (B.vec i)).smulRight (B.vec i)

private lemma DyadicBasis.proj_apply {k : ℕ} {S : Set (Euc k)} {N : ℕ}
    (B : DyadicBasis k S N) (f : L2Section k S) :
    B.proj f = ∑ i : Fin B.n, ⟪B.vec i, f⟫ • B.vec i := by
  simp [DyadicBasis.proj]

private lemma inner_smul_left_sec {k : ℕ} {S : Set (Euc k)} (c : ℝ) (x y : L2Section k S) :
    ⟪c • x, y⟫ = c * ⟪x, y⟫ := by
  change ⟪c • (x : L2Plane k), (y : L2Plane k)⟫ = c * ⟪(x : L2Plane k), (y : L2Plane k)⟫
  exact real_inner_smul_left _ _ _

private lemma inner_smul_right_sec {k : ℕ} {S : Set (Euc k)} (c : ℝ) (x y : L2Section k S) :
    ⟪x, c • y⟫ = c * ⟪x, y⟫ := by
  change ⟪(x : L2Plane k), c • (y : L2Plane k)⟫ = c * ⟪(x : L2Plane k), (y : L2Plane k)⟫
  exact real_inner_smul_right _ _ _

private lemma DyadicBasis.proj_norm_le {k : ℕ} {S : Set (Euc k)} {N : ℕ}
    (B : DyadicBasis k S N) : ‖B.proj‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
  rw [one_mul]
  have hsq : ‖B.proj f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    have hdiff : 0 ≤ ‖f - B.proj f‖ ^ 2 := sq_nonneg _
    have horth : ⟪B.proj f, f - B.proj f⟫ = 0 := by
      rw [B.proj_apply, inner_sub_right, sum_inner, sum_inner]
      have h2 : ∑ i : Fin B.n, ⟪⟪B.vec i, f⟫ • B.vec i, ∑ j : Fin B.n, ⟪B.vec j, f⟫ • B.vec j⟫ =
          ∑ i : Fin B.n, ⟪⟪B.vec i, f⟫ • B.vec i, f⟫ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [inner_sum, Finset.sum_eq_single i]
        · rw [inner_smul_left_sec, inner_smul_right_sec, inner_smul_left_sec,
            orthonormal_iff_ite.mp B.orthonormal i i, if_pos rfl, mul_one]
        · intro j _ hji
          rw [inner_smul_left_sec, inner_smul_right_sec,
            orthonormal_iff_ite.mp B.orthonormal i j, if_neg (Ne.symm hji), mul_zero, mul_zero]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [h2, sub_self]
    have hpyth : ‖f‖ ^ 2 = ‖B.proj f‖ ^ 2 + ‖f - B.proj f‖ ^ 2 := by
      have : f = B.proj f + (f - B.proj f) := by abel
      conv_lhs => rw [this]
      have horth' : ⟪f - B.proj f, B.proj f⟫ = 0 := by rw [real_inner_comm]; exact horth
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        horth, horth', real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      ring
    linarith
  nlinarith [norm_nonneg (B.proj f), norm_nonneg f]

/-- Strong convergence `B_N.proj f → f` in `L2Section k S` as `N → ∞`. -/
private lemma DyadicBasis.tendsto_proj {k : ℕ} {S : Set (Euc k)}
    (hSo : IsOpen S) (hSb : Bornology.IsBounded S)
    (B : ∀ N : ℕ, DyadicBasis k S N) (f : L2Section k S) :
    Tendsto (fun N => (B N).proj f) atTop (𝓝 f) := by
  obtain ⟨R, hR⟩ := hSb.subset_closedBall (0 : Euc k)
  have hS_fin : volume S < ⊤ :=
    lt_of_le_of_lt (measure_mono hR) (isCompact_closedBall (0 : Euc k) R).measure_lt_top
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨g, _, hg_close⟩ := exists_testFnPlane_approx hSo f (ε := ε / 3) (by positivity)
  have hg_uc : UniformContinuous g.toFun :=
    g.hasCompactSupport.uniformContinuous_of_continuous g.contDiff.continuous
  set η : ℝ := ε / (3 * (Real.sqrt (volume S).toReal + 1))
  have hη_pos : 0 < η := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp hg_uc η hη_pos
  obtain ⟨N₀, hN₀⟩ := exists_pow_lt_of_lt_one (show 0 < δ / (Real.sqrt k + 1) by positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  refine ⟨N₀, fun N hN => ?_⟩
  rw [dist_eq_norm]
  have hrad : Real.sqrt k / (2 : ℝ) ^ N < δ := by
    have h1 : (1 / 2 : ℝ) ^ N ≤ (1 / 2 : ℝ) ^ N₀ :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hN
    have h2 : (1 / 2 : ℝ) ^ N = 1 / (2 : ℝ) ^ N := by rw [one_div, inv_pow, one_div]
    have h3 : 1 / (2 : ℝ) ^ N < δ / (Real.sqrt k + 1) := by linarith
    have h4 : (Real.sqrt k + 1) / (2 : ℝ) ^ N < δ := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < Real.sqrt k + 1)).mp h3
      have hpos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
      calc (Real.sqrt k + 1) / (2 : ℝ) ^ N = (1 / (2 : ℝ) ^ N) * (Real.sqrt k + 1) := by ring
        _ < δ := this
    have hle : Real.sqrt k / (2 : ℝ) ^ N ≤ (Real.sqrt k + 1) / (2 : ℝ) ^ N := by
      gcongr; linarith
    exact lt_of_le_of_lt hle h4
  -- Bound ‖(B N).proj (toL2Section g) - toL2Section g‖ ≤ η * √|S| < ε / 3
  have hg_err : ‖(B N).proj (toL2Section g) - toL2Section g‖ ≤ η * Real.sqrt (volume S).toReal := by
    have hsq : ‖(B N).proj (toL2Section g) - toL2Section g‖ ^ 2 ≤
        (η * Real.sqrt (volume S).toReal) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_L2Section_eq]
      -- On each cell i, (B N).proj (toL2Section g) equals the average of g over cells i!
      have havg_eq : ∀ i : Fin (B N).n,
          ⟪(B N).vec i, toL2Section g⟫ =
            (Real.sqrt (volume ((B N).cells i)).toReal)⁻¹ *
              ∫ y in (B N).cells i, g.toFun y := fun i => by
        rw [inner_L2Section_eq]
        let c : ℝ := (Real.sqrt (volume ((B N).cells i)).toReal)⁻¹
        let hM : MemLp (((B N).cells i).indicator (fun _ : Euc k => c)) 2 volume :=
          memLp_indicator_const 2 ((B N).meas i).nullMeasurableSet c (Or.inr ((B N).fin i).ne)
        have hae : (fun y : Euc k => ((B N).vec i : Euc k → ℝ) y *
            ((toL2Section g : L2Section k S) : Euc k → ℝ) y) =ᵐ[volume]
            ((B N).cells i).indicator (fun y => c * g.toFun y) := by
          filter_upwards [MemLp.coeFn_toLp hM, toL2Section_coeFn g] with y hy1 hy2
          change (hM.toLp _ : Euc k → ℝ) y * _ = _
          rw [hy1, hy2]
          by_cases hy : y ∈ (B N).cells i <;> simp [hy]
        rw [integral_congr_ae hae, integral_indicator ((B N).meas i), integral_const_mul]
      have hproj_ae : (((B N).proj (toL2Section g) - toL2Section g : L2Section k S) : Euc k → ℝ) =ᵐ[volume]
          fun y => (∑ i : Fin (B N).n,
            ((B N).cells i).indicator (fun _ =>
              ((volume ((B N).cells i)).toReal)⁻¹ * ∫ z in (B N).cells i, g.toFun z) y) - g.toFun y := by
        have hsum_ae : ∀ (s : Finset (Fin (B N).n)),
            ((∑ i ∈ s, ⟪(B N).vec i, toL2Section g⟫ • (B N).vec i : L2Section k S) : Euc k → ℝ) =ᵐ[volume]
            fun y => ∑ i ∈ s, ((B N).cells i).indicator (fun _ =>
              ((volume ((B N).cells i)).toReal)⁻¹ * ∫ z in (B N).cells i, g.toFun z) y := by
          intro s
          induction s using Finset.induction_on with
          | empty =>
            filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure (Euc k))] with y hy
            simp [hy]
          | @insert a s ha ih =>
            let ca : ℝ := (Real.sqrt (volume ((B N).cells a)).toReal)⁻¹
            let hMa : MemLp (((B N).cells a).indicator (fun _ : Euc k => ca)) 2 volume :=
              memLp_indicator_const 2 ((B N).meas a).nullMeasurableSet ca (Or.inr ((B N).fin a).ne)
            have hadd := Lp.coeFn_add
              ((⟪(B N).vec a, toL2Section g⟫ • (B N).vec a : L2Section k S) : L2Plane k)
              ((∑ i ∈ s, ⟪(B N).vec i, toL2Section g⟫ • (B N).vec i : L2Section k S) : L2Plane k)
            have hsm := Lp.coeFn_smul (⟪(B N).vec a, toL2Section g⟫) (((B N).vec a : L2Section k S) : L2Plane k)
            filter_upwards [hadd, hsm, MemLp.coeFn_toLp hMa, ih] with y h1 h2 h3 h4
            rw [Finset.sum_insert ha, Finset.sum_insert ha]
            have hcoe_add : (((⟪(B N).vec a, toL2Section g⟫ • (B N).vec a +
                ∑ i ∈ s, ⟪(B N).vec i, toL2Section g⟫ • (B N).vec i : L2Section k S) : L2Plane k) : Euc k → ℝ) y =
                (((⟪(B N).vec a, toL2Section g⟫ • (B N).vec a : L2Section k S) : L2Plane k) +
                ((∑ i ∈ s, ⟪(B N).vec i, toL2Section g⟫ • (B N).vec i : L2Section k S) : L2Plane k)) y := rfl
            rw [hcoe_add, h1, Pi.add_apply]
            have hcoe_sm : (((⟪(B N).vec a, toL2Section g⟫ • (B N).vec a : L2Section k S) : L2Plane k) : Euc k → ℝ) y =
                (⟪(B N).vec a, toL2Section g⟫ • ((B N).vec a : L2Plane k)) y := rfl
            rw [hcoe_sm, h2, Pi.smul_apply, smul_eq_mul, h4]
            congr 1
            change ⟪(B N).vec a, toL2Section g⟫ * (hMa.toLp _ : Euc k → ℝ) y = _
            rw [h3, havg_eq a]
            by_cases hy : y ∈ (B N).cells a
            · simp only [Set.indicator_of_mem hy]
              have hsq' : (Real.sqrt (volume ((B N).cells a)).toReal)⁻¹ *
                  (Real.sqrt (volume ((B N).cells a)).toReal)⁻¹ =
                  ((volume ((B N).cells a)).toReal)⁻¹ := by
                rw [← mul_inv, Real.mul_self_sqrt ((B N).pos a).le]
              dsimp only [ca]
              calc (Real.sqrt (volume ((B N).cells a)).toReal)⁻¹ *
                    (∫ z in (B N).cells a, g.toFun z) *
                    (Real.sqrt (volume ((B N).cells a)).toReal)⁻¹
                  = ((Real.sqrt (volume ((B N).cells a)).toReal)⁻¹ *
                    (Real.sqrt (volume ((B N).cells a)).toReal)⁻¹) *
                    (∫ z in (B N).cells a, g.toFun z) := by ring
                _ = ((volume ((B N).cells a)).toReal)⁻¹ * ∫ z in (B N).cells a, g.toFun z := by
                    rw [hsq']
            · simp [hy]
        have hsub := Lp.coeFn_sub
          (((B N).proj (toL2Section g) : L2Section k S) : L2Plane k)
          ((toL2Section g : L2Section k S) : L2Plane k)
        filter_upwards [hsub, hsum_ae Finset.univ, toL2Section_coeFn g] with y h1 h2 h3
        change (((B N).proj (toL2Section g) : L2Plane k) - (toL2Section g : L2Plane k)) y = _
        rw [h1, Pi.sub_apply, h3, (B N).proj_apply, h2]
      -- Bound integrand pointwise a.e. by S.indicator (fun _ => η ^ 2)
      have hpt : ∀ᵐ y ∂volume,
          (((B N).proj (toL2Section g) - toL2Section g : L2Section k S) : Euc k → ℝ) y *
          (((B N).proj (toL2Section g) - toL2Section g : L2Section k S) : Euc k → ℝ) y ≤
          S.indicator (fun _ => η ^ 2) y := by
        have hnull : ∀ᵐ y ∂volume, y ∉ S \ ⋃ i : Fin (B N).n, (B N).cells i := by
          rw [ae_iff]
          convert (B N).ae_cover using 2
          ext y; simp
        filter_upwards [hproj_ae, hnull] with y hy hcov
        rw [hy, ← sq]
        by_cases hyS : y ∈ S
        · rw [Set.indicator_of_mem hyS]
          have hmem : y ∈ ⋃ i : Fin (B N).n, (B N).cells i := by
            by_contra hnot; exact hcov ⟨hyS, hnot⟩
          obtain ⟨i, hyi⟩ := Set.mem_iUnion.mp hmem
          have hsum_val : (∑ j : Fin (B N).n,
              ((B N).cells j).indicator (fun _ =>
                ((volume ((B N).cells j)).toReal)⁻¹ * ∫ z in (B N).cells j, g.toFun z) y) =
              ((volume ((B N).cells i)).toReal)⁻¹ * ∫ z in (B N).cells i, g.toFun z := by
            rw [Finset.sum_eq_single i]
            · simp [hyi]
            · intro j _ hji
              have hnot : y ∉ (B N).cells j := Set.disjoint_left.mp ((B N).disj hji.symm) hyi
              simp [hnot]
            · intro hi; exact absurd (Finset.mem_univ i) hi
          rw [hsum_val]
          have hvol_pos : 0 < (volume ((B N).cells i)).toReal := (B N).pos i
          have hdiff_le : |((volume ((B N).cells i)).toReal)⁻¹ *
              (∫ z in (B N).cells i, g.toFun z) - g.toFun y| ≤ η := by
            have hg_int : IntegrableOn g.toFun ((B N).cells i) :=
              (g.contDiff.continuous.integrable_of_hasCompactSupport g.hasCompactSupport).integrableOn
            have hconst_int : IntegrableOn (fun _ : Euc k => g.toFun y) ((B N).cells i) :=
              integrableOn_const ((B N).fin i).ne
            have hsub_eq : ((volume ((B N).cells i)).toReal)⁻¹ * (∫ z in (B N).cells i, g.toFun z) - g.toFun y =
                ((volume ((B N).cells i)).toReal)⁻¹ * ∫ z in (B N).cells i, (g.toFun z - g.toFun y) := by
              rw [integral_sub hg_int hconst_int, setIntegral_const, smul_eq_mul, Measure.real, mul_sub]
              have : ((volume ((B N).cells i)).toReal)⁻¹ * ((volume ((B N).cells i)).toReal * g.toFun y) = g.toFun y := by
                field_simp [hvol_pos.ne']
              linarith
            rw [hsub_eq, abs_mul, abs_of_pos (inv_pos.mpr hvol_pos)]
            have hint_le : |∫ z in (B N).cells i, (g.toFun z - g.toFun y)| ≤
                (volume ((B N).cells i)).toReal * η := by
              calc |∫ z in (B N).cells i, (g.toFun z - g.toFun y)|
                  ≤ ∫ z in (B N).cells i, |g.toFun z - g.toFun y| := abs_integral_le_integral_abs
                _ ≤ ∫ _z in (B N).cells i, η := by
                    refine setIntegral_mono_on (hg_int.sub hconst_int).abs
                      (integrableOn_const ((B N).fin i).ne) ((B N).meas i) fun z hz => ?_
                    have hdist : dist z y < δ := lt_of_le_of_lt ((B N).diam i z hz y hyi) hrad
                    have hgd : dist (g.toFun z) (g.toFun y) < η := hδ hdist
                    rw [Real.dist_eq] at hgd
                    exact hgd.le
                _ = (volume ((B N).cells i)).toReal * η := by
                    rw [setIntegral_const, smul_eq_mul, Measure.real]
            calc ((volume ((B N).cells i)).toReal)⁻¹ * |∫ z in (B N).cells i, (g.toFun z - g.toFun y)|
                ≤ ((volume ((B N).cells i)).toReal)⁻¹ * ((volume ((B N).cells i)).toReal * η) :=
                  mul_le_mul_of_nonneg_left hint_le (inv_pos.mpr hvol_pos).le
              _ = η := by field_simp [hvol_pos.ne']
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hdiff_le 2
        · rw [Set.indicator_of_notMem hyS]
          have hg0 : g.toFun y = 0 := by
            by_contra hne; exact hyS (g.tsupport_subset (subset_tsupport _ hne))
          have hsum0 : (∑ i : Fin (B N).n,
              ((B N).cells i).indicator (fun _ =>
                ((volume ((B N).cells i)).toReal)⁻¹ * ∫ z in (B N).cells i, g.toFun z) y) = 0 :=
            Finset.sum_eq_zero fun i _ => Set.indicator_of_notMem (fun h => hyS ((B N).sub i h)) _
          simp [hg0, hsum0]
      have hint1 : Integrable (fun y : Euc k =>
          (((B N).proj (toL2Section g) - toL2Section g : L2Section k S) : Euc k → ℝ) y *
          (((B N).proj (toL2Section g) - toL2Section g : L2Section k S) : Euc k → ℝ) y) :=
        (Lp.memLp _).integrable_mul (Lp.memLp _)
      have hint2 : Integrable (S.indicator (fun _ : Euc k => η ^ 2)) :=
        (integrableOn_const hS_fin.ne).integrable_indicator hSo.measurableSet
      calc ∫ y : Euc k,
            (((B N).proj (toL2Section g) - toL2Section g : L2Section k S) : Euc k → ℝ) y *
            (((B N).proj (toL2Section g) - toL2Section g : L2Section k S) : Euc k → ℝ) y
          ≤ ∫ y : Euc k, S.indicator (fun _ => η ^ 2) y := integral_mono_ae hint1 hint2 hpt
        _ = (volume S).toReal * η ^ 2 := by
            rw [integral_indicator_const _ hSo.measurableSet, smul_eq_mul, Measure.real]
        _ = (η * Real.sqrt (volume S).toReal) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]; ring
    nlinarith [norm_nonneg ((B N).proj (toL2Section g) - toL2Section g),
      mul_nonneg hη_pos.le (Real.sqrt_nonneg (volume S).toReal)]
  have hg_lt : η * Real.sqrt (volume S).toReal < ε / 3 := by
    dsimp only [η]
    have hden : 0 < 3 * (Real.sqrt (volume S).toReal + 1) := by positivity
    calc ε / (3 * (Real.sqrt (volume S).toReal + 1)) * Real.sqrt (volume S).toReal
        < ε / (3 * (Real.sqrt (volume S).toReal + 1)) * (Real.sqrt (volume S).toReal + 1) := by
          gcongr; linarith
      _ = ε / 3 := by field_simp
  have htri : (B N).proj f - f =
      (B N).proj (f - toL2Section g) + ((B N).proj (toL2Section g) - toL2Section g) +
        (toL2Section g - f) := by
    rw [map_sub]; abel
  rw [htri]
  have hp1 : ‖(B N).proj (f - toL2Section g)‖ ≤ ‖toL2Section g - f‖ := by
    calc ‖(B N).proj (f - toL2Section g)‖
        ≤ ‖(B N).proj‖ * ‖f - toL2Section g‖ := (B N).proj.le_opNorm _
      _ ≤ 1 * ‖f - toL2Section g‖ := mul_le_mul_of_nonneg_right (B N).proj_norm_le (norm_nonneg _)
      _ = ‖toL2Section g - f‖ := by rw [one_mul, norm_sub_rev]
  calc ‖(B N).proj (f - toL2Section g) + ((B N).proj (toL2Section g) - toL2Section g) +
        (toL2Section g - f)‖
      ≤ ‖(B N).proj (f - toL2Section g)‖ + ‖(B N).proj (toL2Section g) - toL2Section g‖ +
        ‖toL2Section g - f‖ := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-- Strong convergence `P_N → I` and `Q_N → I` implies norm convergence `‖P_N ∘ T ∘ Q_N - T‖ → 0`
for any `ApproxFinRank` operator `T`. -/
private lemma tendsto_proj_comp_proj_of_approxFinRank {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {T : H₁ →L[ℝ] H₂} (hT : ApproxFinRank T)
    (Q : ℕ → H₁ →L[ℝ] H₁) (P : ℕ → H₂ →L[ℝ] H₂)
    (hQ_norm : ∀ N, ‖Q N‖ ≤ 1) (hP_norm : ∀ N, ‖P N‖ ≤ 1)
    (hQ_symm : ∀ N, (Q N).adjoint = Q N)
    (hQ_str : ∀ x : H₁, Tendsto (fun N => Q N x) atTop (𝓝 x))
    (hP_str : ∀ y : H₂, Tendsto (fun N => P N y) atTop (𝓝 y)) :
    ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ‖(P N).comp (T.comp (Q N)) - T‖ < ε := by
  -- First prove for finite-rank F
  have hfin : ∀ F : H₁ →L[ℝ] H₂, FiniteDimensional ℝ (LinearMap.range F.toLinearMap) →
      ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ‖(P N).comp (F.comp (Q N)) - F‖ < ε := by
    intro F hF
    obtain ⟨hV_fd, F_fin, hF_val, _, _⟩ := exists_finDim_factor_of_finiteRank hF
    set V : Submodule ℝ H₁ := LinearMap.range F.adjoint.toLinearMap
    set W : Submodule ℝ H₂ := LinearMap.range F.toLinearMap
    have : FiniteDimensional ℝ V := hV_fd
    have : FiniteDimensional ℝ W := hF
    let eV : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V := stdOrthonormalBasis ℝ V
    let eW : OrthonormalBasis (Fin (Module.finrank ℝ W)) ℝ W := stdOrthonormalBasis ℝ W
    -- Express F x = ∑ i, ⟪(eV i : H₁), x⟫ • F (eV i : H₁), and similarly P_N F Q_N
    have hF_expand : ∀ x : H₁, F x = ∑ i : Fin (Module.finrank ℝ V), ⟪(eV i : H₁), x⟫ • F (eV i : H₁) := by
      intro x
      have : V.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace V
      let vx : V := V.orthogonalProjectionOnto x
      have hFx : F x = F (vx : H₁) := by
        have hker : x - (vx : H₁) ∈ Vᗮ := V.sub_starProjection_mem_orthogonal x
        apply ext_inner_left ℝ; intro y
        rw [← sub_eq_zero, ← inner_sub_right, ← map_sub, ← ContinuousLinearMap.adjoint_inner_left]
        exact hker (F.adjoint y) ⟨y, rfl⟩
      rw [hFx]
      have hrepr : (vx : H₁) = ∑ i : Fin (Module.finrank ℝ V), ⟪(eV i : H₁), x⟫ • (eV i : H₁) := by
        have h1 := (eV.sum_repr' vx).symm
        have h2 : (vx : H₁) = ∑ i : Fin (Module.finrank ℝ V), ⟪eV i, vx⟫ • (eV i : H₁) := by
          simpa using congrArg Subtype.val h1
        rw [h2]
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        have horth : ⟪(eV i : H₁), x - (vx : H₁)⟫ = 0 :=
          V.sub_starProjection_mem_orthogonal x (eV i : H₁) (eV i).2
        rw [inner_sub_right, sub_eq_zero] at horth
        exact horth.symm
      rw [hrepr, map_sum]; simp [map_smul]
    intro ε hε
    let m := Module.finrank ℝ V
    have hP_ev : ∀ i : Fin m, ∀ᶠ N in atTop,
        ‖P N (F (eV i : H₁)) - F (eV i : H₁)‖ < ε / (2 * ((m : ℝ) + 1)) := fun i => by
      have ht := Metric.tendsto_atTop.mp (hP_str (F (eV i : H₁))) (ε / (2 * ((m : ℝ) + 1))) (by positivity)
      obtain ⟨N₁, hN₁⟩ := ht
      exact eventually_atTop.mpr ⟨N₁, fun N hN => by simpa [dist_eq_norm] using hN₁ N hN⟩
    have hQ_ev : ∀ i : Fin m, ∀ᶠ N in atTop,
        ‖Q N (eV i : H₁) - (eV i : H₁)‖ < ε / (2 * ((m : ℝ) + 1) * (‖F‖ + 1)) := fun i => by
      have ht := Metric.tendsto_atTop.mp (hQ_str (eV i : H₁))
        (ε / (2 * ((m : ℝ) + 1) * (‖F‖ + 1))) (by positivity)
      obtain ⟨N₁, hN₁⟩ := ht
      exact eventually_atTop.mpr ⟨N₁, fun N hN => by simpa [dist_eq_norm] using hN₁ N hN⟩
    have hall : ∀ᶠ N in atTop,
        (∀ i : Fin m, ‖P N (F (eV i : H₁)) - F (eV i : H₁)‖ < ε / (2 * ((m : ℝ) + 1))) ∧
        (∀ i : Fin m, ‖Q N (eV i : H₁) - (eV i : H₁)‖ < ε / (2 * ((m : ℝ) + 1) * (‖F‖ + 1))) :=
      (Filter.eventually_all.mpr hP_ev).and (Filter.eventually_all.mpr hQ_ev)
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hall
    refine ⟨N₀, fun N hN => ?_⟩
    have ⟨hPi, hQi⟩ := hN₀ N hN
    have hbound : ‖(P N).comp (F.comp (Q N)) - F‖ ≤
        ∑ i : Fin m, (‖P N (F (eV i : H₁)) - F (eV i : H₁)‖ +
          ‖F‖ * ‖Q N (eV i : H₁) - (eV i : H₁)‖) := by
      refine ContinuousLinearMap.opNorm_le_bound _
        (Finset.sum_nonneg fun i _ => add_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
        fun x => ?_
      change ‖P N (F (Q N x)) - F x‖ ≤ _
      have hexp : P N (F (Q N x)) - F x =
          ∑ i : Fin m, (⟪(eV i : H₁), Q N x - x⟫ • P N (F (eV i : H₁)) +
            ⟪(eV i : H₁), x⟫ • (P N (F (eV i : H₁)) - F (eV i : H₁))) := by
        rw [hF_expand (Q N x), hF_expand x, map_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, inner_sub_right, sub_smul, smul_sub]
        abel
      rw [hexp, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      have h1 : ⟪(eV i : H₁), Q N x - x⟫ = ⟪Q N (eV i : H₁) - (eV i : H₁), x⟫ := by
        rw [inner_sub_right, inner_sub_left, ← ContinuousLinearMap.adjoint_inner_left, hQ_symm N]
      have hnorm_e : ‖(eV i : H₁)‖ = 1 := eV.orthonormal.1 i
      have hPF : ‖P N (F (eV i : H₁))‖ ≤ ‖F‖ := by
        calc ‖P N (F (eV i : H₁))‖ ≤ ‖P N‖ * ‖F (eV i : H₁)‖ := (P N).le_opNorm _
          _ ≤ 1 * (‖F‖ * ‖(eV i : H₁)‖) := mul_le_mul (hP_norm N) (F.le_opNorm _) (norm_nonneg _) zero_le_one
          _ = ‖F‖ := by rw [hnorm_e, mul_one, one_mul]
      have hterm_a : ‖⟪(eV i : H₁), Q N x - x⟫ • P N (F (eV i : H₁))‖ ≤
          (‖Q N (eV i : H₁) - (eV i : H₁)‖ * ‖x‖) * ‖F‖ := by
        rw [norm_smul, Real.norm_eq_abs, h1]
        exact mul_le_mul (abs_real_inner_le_norm _ _) hPF (norm_nonneg _)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      have hterm_b : ‖⟪(eV i : H₁), x⟫ • (P N (F (eV i : H₁)) - F (eV i : H₁))‖ ≤
          (‖(eV i : H₁)‖ * ‖x‖) * ‖P N (F (eV i : H₁)) - F (eV i : H₁)‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _)
      have htri := norm_add_le (⟪(eV i : H₁), Q N x - x⟫ • P N (F (eV i : H₁)))
        (⟪(eV i : H₁), x⟫ • (P N (F (eV i : H₁)) - F (eV i : H₁)))
      rw [hnorm_e, one_mul] at hterm_b
      linarith
    have hsum_lt : ∑ i : Fin m, (‖P N (F (eV i : H₁)) - F (eV i : H₁)‖ +
          ‖F‖ * ‖Q N (eV i : H₁) - (eV i : H₁)‖) < ε := by
      have hterm : ∀ i : Fin m,
          ‖P N (F (eV i : H₁)) - F (eV i : H₁)‖ + ‖F‖ * ‖Q N (eV i : H₁) - (eV i : H₁)‖ ≤
          ε / ((m : ℝ) + 1) := fun i => by
        have h1 := (hPi i).le
        have h2 : ‖F‖ * ‖Q N (eV i : H₁) - (eV i : H₁)‖ ≤ ε / (2 * ((m : ℝ) + 1)) := by
          have ha : ‖F‖ * ‖Q N (eV i : H₁) - (eV i : H₁)‖ ≤
              (‖F‖ + 1) * (ε / (2 * ((m : ℝ) + 1) * (‖F‖ + 1))) :=
            mul_le_mul (by linarith) (hQi i).le (norm_nonneg _) (by positivity)
          have hb : (‖F‖ + 1) * (ε / (2 * ((m : ℝ) + 1) * (‖F‖ + 1))) = ε / (2 * ((m : ℝ) + 1)) := by
            have hne : ‖F‖ + 1 ≠ 0 := by positivity
            field_simp [hne]
          linarith
        have h3 : ε / (2 * ((m : ℝ) + 1)) + ε / (2 * ((m : ℝ) + 1)) = ε / ((m : ℝ) + 1) := by
          field_simp; ring
        linarith
      calc ∑ i : Fin m, (‖P N (F (eV i : H₁)) - F (eV i : H₁)‖ +
              ‖F‖ * ‖Q N (eV i : H₁) - (eV i : H₁)‖)
          ≤ ∑ _i : Fin m, (ε / ((m : ℝ) + 1)) := Finset.sum_le_sum fun i _ => hterm i
        _ = (m : ℝ) * (ε / ((m : ℝ) + 1)) := by simp
        _ < ((m : ℝ) + 1) * (ε / ((m : ℝ) + 1)) :=
            mul_lt_mul_of_pos_right (by linarith) (by positivity)
        _ = ε := by field_simp
    exact lt_of_le_of_lt hbound hsum_lt
  -- Approximate general T by finite-rank F
  intro ε hε
  obtain ⟨F, hF_fd, hF_norm⟩ := hT (ε / 3) (by positivity)
  obtain ⟨N₀, hN₀⟩ := hfin F hF_fd (ε / 3) (by positivity)
  refine ⟨N₀, fun N hN => ?_⟩
  have hsplit : (P N).comp (T.comp (Q N)) - T =
      (P N).comp ((T - F).comp (Q N)) + ((P N).comp (F.comp (Q N)) - F) + (F - T) := by
    refine ContinuousLinearMap.ext fun x => ?_
    change P N (T (Q N x)) - T x =
      P N ((T - F) (Q N x)) + (P N (F (Q N x)) - F x) + (F x - T x)
    simp [map_sub]
  rw [hsplit]
  have h1 : ‖(P N).comp ((T - F).comp (Q N))‖ ≤ ‖T - F‖ := by
    calc ‖(P N).comp ((T - F).comp (Q N))‖
        ≤ ‖P N‖ * ‖(T - F).comp (Q N)‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * (‖T - F‖ * ‖Q N‖) :=
          mul_le_mul (hP_norm N) (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) zero_le_one
      _ ≤ 1 * (‖T - F‖ * 1) := by
          gcongr; exact hQ_norm N
      _ = ‖T - F‖ := by ring
  have h2 : ‖(P N).comp (F.comp (Q N)) - F‖ < ε / 3 := hN₀ N hN
  have h3 : ‖F - T‖ < ε / 3 := by rwa [norm_sub_rev]
  calc ‖(P N).comp ((T - F).comp (Q N)) + ((P N).comp (F.comp (Q N)) - F) + (F - T)‖
      ≤ ‖(P N).comp ((T - F).comp (Q N))‖ + ‖(P N).comp (F.comp (Q N)) - F‖ + ‖F - T‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

private lemma DyadicBasis.proj_adjoint {k : ℕ} {S : Set (Euc k)} {N : ℕ}
    (B : DyadicBasis k S N) : B.proj.adjoint = B.proj := by
  refine ContinuousLinearMap.ext fun x => ?_
  apply ext_inner_left ℝ; intro y
  rw [ContinuousLinearMap.adjoint_inner_right, B.proj_apply, B.proj_apply,
    inner_sum, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_right_sec, inner_smul_left_sec, real_inner_comm y (B.vec i), mul_comm]

/-- Singular values of `P_B ∘ T ∘ Q_A` agree identically with the singular values of the
finite matrix `M_{ij} = ⟪B.vec i, T (A.vec j)⟫`. -/
private lemma singularValue_dyadic_proj_eq_matrix {k : ℕ} {S₀ Sₗ : Set (Euc k)} {N : ℕ}
    (A : DyadicBasis k S₀ N) (B : DyadicBasis k Sₗ N)
    (T : L2Section k S₀ →L[ℝ] L2Section k Sₗ) (j : ℕ) :
    singularValue (B.proj.comp (T.comp A.proj)) j =
      singularValue (Matrix.toEuclideanLin
        (Matrix.of fun (r : Fin B.n) (s : Fin A.n) => ⟪B.vec r, T (A.vec s)⟫)).toContinuousLinearMap j := by
  let M : Matrix (Fin B.n) (Fin A.n) ℝ := Matrix.of fun r s => ⟪B.vec r, T (A.vec s)⟫
  let LM : EuclideanSpace ℝ (Fin A.n) →L[ℝ] EuclideanSpace ℝ (Fin B.n) :=
    (Matrix.toEuclideanLin M).toContinuousLinearMap
  -- Isometric embeddings U_A : ℝ^{A.n} → L²(S₀) and U_B : ℝ^{B.n} → L²(Sₗ)
  let UA : EuclideanSpace ℝ (Fin A.n) →L[ℝ] L2Section k S₀ :=
    LinearMap.mkContinuous
      { toFun := fun x => ∑ s : Fin A.n, x s • A.vec s
        map_add' := fun x y => by rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun s _ => by simp [add_smul]
        map_smul' := fun c x => by simp [Finset.smul_sum, mul_smul] }
      1
      (fun x => by
        rw [one_mul]
        have hsq : ‖∑ s : Fin A.n, x s • A.vec s‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, sum_inner, EuclideanSpace.real_norm_sq_eq]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [inner_sum, Finset.sum_eq_single s]
          · rw [inner_smul_left_sec, inner_smul_right_sec,
              orthonormal_iff_ite.mp A.orthonormal s s, if_pos rfl, mul_one, sq]
          · intro t _ hts
            rw [inner_smul_left_sec, inner_smul_right_sec,
              orthonormal_iff_ite.mp A.orthonormal s t, if_neg (Ne.symm hts), mul_zero, mul_zero]
          · intro hs; exact absurd (Finset.mem_univ s) hs
        exact le_of_sq_le_sq hsq.le (norm_nonneg x))
  let UB : EuclideanSpace ℝ (Fin B.n) →L[ℝ] L2Section k Sₗ :=
    LinearMap.mkContinuous
      { toFun := fun y => ∑ r : Fin B.n, y r • B.vec r
        map_add' := fun x y => by rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun r _ => by simp [add_smul]
        map_smul' := fun c x => by simp [Finset.smul_sum, mul_smul] }
      1
      (fun y => by
        rw [one_mul]
        have hsq : ‖∑ r : Fin B.n, y r • B.vec r‖ ^ 2 = ‖y‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, sum_inner, EuclideanSpace.real_norm_sq_eq]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [inner_sum, Finset.sum_eq_single r]
          · rw [inner_smul_left_sec, inner_smul_right_sec,
              orthonormal_iff_ite.mp B.orthonormal r r, if_pos rfl, mul_one, sq]
          · intro t _ htr
            rw [inner_smul_left_sec, inner_smul_right_sec,
              orthonormal_iff_ite.mp B.orthonormal r t, if_neg (Ne.symm htr), mul_zero, mul_zero]
          · intro hr; exact absurd (Finset.mem_univ r) hr
        exact le_of_sq_le_sq hsq.le (norm_nonneg y))
  have hUA_norm : ‖UA‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  have hUB_norm : ‖UB‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  have hUA_adj : ∀ f : L2Section k S₀, ∀ s : Fin A.n, (UA.adjoint f) s = ⟪A.vec s, f⟫ := by
    intro f s
    let std := EuclideanSpace.basisFun (Fin A.n) ℝ
    have h1 : ⟪std s, UA.adjoint f⟫ = (UA.adjoint f) s := by
      simp [std, EuclideanSpace.basisFun_apply, PiLp.inner_apply]
    rw [← h1, ContinuousLinearMap.adjoint_inner_right]
    have h2 : UA (std s) = A.vec s := by
      change ∑ t : Fin A.n, (std s t) • A.vec t = A.vec s
      rw [Finset.sum_eq_single s]
      · have hss : std s s = 1 := by simp [std, EuclideanSpace.basisFun_apply]
        rw [hss, one_smul]
      · intro t _ hts
        have hst : std s t = 0 := by simp [std, EuclideanSpace.basisFun_apply, Ne.symm hts]
        rw [hst, zero_smul]
      · intro hs; exact absurd (Finset.mem_univ s) hs
    rw [h2]
  have hUB_adj : ∀ g : L2Section k Sₗ, ∀ r : Fin B.n, (UB.adjoint g) r = ⟪B.vec r, g⟫ := by
    intro g r
    let std := EuclideanSpace.basisFun (Fin B.n) ℝ
    have h1 : ⟪std r, UB.adjoint g⟫ = (UB.adjoint g) r := by
      simp [std, EuclideanSpace.basisFun_apply, PiLp.inner_apply]
    rw [← h1, ContinuousLinearMap.adjoint_inner_right]
    have h2 : UB (std r) = B.vec r := by
      change ∑ t : Fin B.n, (std r t) • B.vec t = B.vec r
      rw [Finset.sum_eq_single r]
      · have hrr : std r r = 1 := by simp [std, EuclideanSpace.basisFun_apply]
        rw [hrr, one_smul]
      · intro t _ htr
        have hrt : std r t = 0 := by simp [std, EuclideanSpace.basisFun_apply, Ne.symm htr]
        rw [hrt, zero_smul]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    rw [h2]
  have hfact1 : B.proj.comp (T.comp A.proj) = UB.comp (LM.comp UA.adjoint) := by
    refine ContinuousLinearMap.ext fun f => ?_
    change B.proj (T (A.proj f)) = ∑ r : Fin B.n, (LM (UA.adjoint f)) r • B.vec r
    rw [B.proj_apply, A.proj_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    congr 1
    rw [map_sum, inner_sum]
    have hlhs : ∑ s : Fin A.n, ⟪B.vec r, T (⟪A.vec s, f⟫ • A.vec s)⟫ =
        ∑ s : Fin A.n, ⟪B.vec r, T (A.vec s)⟫ * ⟪A.vec s, f⟫ := by
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_smul, inner_smul_right_sec, mul_comm]
    rw [hlhs]
    change ∑ s : Fin A.n, ⟪B.vec r, T (A.vec s)⟫ * ⟪A.vec s, f⟫ = (M *ᵥ (UA.adjoint f).ofLp) r
    simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, hUA_adj]
  have hfact2 : LM = UB.adjoint.comp ((B.proj.comp (T.comp A.proj)).comp UA) := by
    refine ContinuousLinearMap.ext fun x => ?_
    ext r
    change (M *ᵥ x.ofLp) r = (UB.adjoint (B.proj (T (A.proj (UA x))))) r
    rw [hUB_adj, B.proj_apply, inner_sum]
    have hA_UA : A.proj (UA x) = UA x := by
      rw [A.proj_apply]
      change ∑ s : Fin A.n, ⟪A.vec s, ∑ t : Fin A.n, x t • A.vec t⟫ • A.vec s =
        ∑ s : Fin A.n, x s • A.vec s
      refine Finset.sum_congr rfl fun s _ => ?_
      congr 1
      rw [inner_sum, Finset.sum_eq_single s]
      · rw [inner_smul_right_sec, orthonormal_iff_ite.mp A.orthonormal s s, if_pos rfl, mul_one]
      · intro t _ hts
        rw [inner_smul_right_sec, orthonormal_iff_ite.mp A.orthonormal s t, if_neg (Ne.symm hts), mul_zero]
      · intro hs; exact absurd (Finset.mem_univ s) hs
    rw [hA_UA]
    rw [Finset.sum_eq_single r]
    · rw [inner_smul_right_sec, orthonormal_iff_ite.mp B.orthonormal r r, if_pos rfl, mul_one]
      change (M *ᵥ x.ofLp) r = ⟪B.vec r, T (∑ s : Fin A.n, x s • A.vec s)⟫
      rw [map_sum, inner_sum]
      simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply]
      refine Finset.sum_congr rfl fun s _ => by rw [map_smul, inner_smul_right_sec, mul_comm]
    · intro t _ htr
      rw [inner_smul_right_sec, orthonormal_iff_ite.mp B.orthonormal r t, if_neg (Ne.symm htr), mul_zero]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  have hUA'_norm : ‖UA.adjoint‖ ≤ 1 := by rw [ContinuousLinearMap.adjoint.norm_map]; exact hUA_norm
  have hUB'_norm : ‖UB.adjoint‖ ≤ 1 := by rw [ContinuousLinearMap.adjoint.norm_map]; exact hUB_norm
  change singularValue (B.proj.comp (T.comp A.proj)) j = singularValue LM j
  apply le_antisymm
  · rw [hfact1]
    calc singularValue (UB.comp (LM.comp UA.adjoint)) j
        ≤ ‖UB‖ * singularValue (LM.comp UA.adjoint) j := singularValue_ideal_le _ _ _
      _ ≤ 1 * (singularValue LM j * ‖UA.adjoint‖) :=
          mul_le_mul hUB_norm (singularValue_comp_right_le _ _ _) (singularValue_nonneg _ _) zero_le_one
      _ ≤ singularValue LM j := by nlinarith [singularValue_nonneg LM j]
  · conv_lhs => rw [hfact2]
    calc singularValue (UB.adjoint.comp ((B.proj.comp (T.comp A.proj)).comp UA)) j
        ≤ ‖UB.adjoint‖ * singularValue ((B.proj.comp (T.comp A.proj)).comp UA) j :=
          singularValue_ideal_le _ _ _
      _ ≤ 1 * (singularValue (B.proj.comp (T.comp A.proj)) j * ‖UA‖) :=
          mul_le_mul hUB'_norm (singularValue_comp_right_le _ _ _) (singularValue_nonneg _ _) zero_le_one
      _ ≤ singularValue (B.proj.comp (T.comp A.proj)) j := by
          nlinarith [singularValue_nonneg (B.proj.comp (T.comp A.proj)) j]

/-- Convergence of `singProd ... 1` and `schattenSum ... (2*m)` under dyadic projections for
any Hilbert–Schmidt `ApproxFinRank` operator `T`. -/
private lemma tendsto_dyadic_singProd1_and_schattenSum {k : ℕ} {S₀ Sₗ : Set (Euc k)}
    (hS₀o : IsOpen S₀) (hS₀b : Bornology.IsBounded S₀)
    (hSₗo : IsOpen Sₗ) (hSₗb : Bornology.IsBounded Sₗ)
    (A : ∀ N : ℕ, DyadicBasis k S₀ N) (B : ∀ N : ℕ, DyadicBasis k Sₗ N)
    {T : L2Section k S₀ →L[ℝ] L2Section k Sₗ}
    (hT_approx : ApproxFinRank T)
    (hT_hs : ∃ C ≥ 0, ∀ (m : ℕ) (f : Fin m → L2Section k S₀),
      Orthonormal ℝ f → ∑ i : Fin m, ‖T (f i)‖ ^ 2 ≤ C ^ 2) :
    let M (N : ℕ) : Matrix (Fin (B N).n) (Fin (A N).n) ℝ :=
      Matrix.of fun r s => ⟪(B N).vec r, T ((A N).vec s)⟫
    Tendsto (fun N => ‖(Matrix.toEuclideanLin (M N)).toContinuousLinearMap‖)
      atTop (𝓝 (singProd T 1)) ∧
    ∀ m : ℕ, 1 ≤ m →
      Tendsto (fun N => matrixSchattenSum (2 * (m : ℝ)) (M N))
        atTop (𝓝 (schattenSum T (2 * (m : ℝ)))) := by
  intro M
  have hT_lim : ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ‖(B N).proj.comp (T.comp (A N).proj) - T‖ < ε :=
    tendsto_proj_comp_proj_of_approxFinRank hT_approx
      (fun N => (A N).proj) (fun N => (B N).proj)
      (fun N => (A N).proj_norm_le) (fun N => (B N).proj_norm_le)
      (fun N => (A N).proj_adjoint)
      (DyadicBasis.tendsto_proj hS₀o hS₀b A)
      (DyadicBasis.tendsto_proj hSₗo hSₗb B)
  have hsv_lim : ∀ j : ℕ,
      Tendsto (fun N => singularValue ((B N).proj.comp (T.comp (A N).proj)) j)
        atTop (𝓝 (singularValue T j)) := fun j => by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := hT_lim ε hε
    refine ⟨N₀, fun N hN => ?_⟩
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (abs_singularValue_sub_le _ T j) (hN₀ N hN)
  have hsv_le : ∀ N j, singularValue ((B N).proj.comp (T.comp (A N).proj)) j ≤ singularValue T j := fun N j => by
    calc singularValue ((B N).proj.comp (T.comp (A N).proj)) j
        ≤ ‖(B N).proj‖ * singularValue (T.comp (A N).proj) j := singularValue_ideal_le _ _ _
      _ ≤ 1 * (singularValue T j * ‖(A N).proj‖) :=
          mul_le_mul (B N).proj_norm_le (singularValue_comp_right_le _ _ _) (singularValue_nonneg _ _) zero_le_one
      _ ≤ singularValue T j := by nlinarith [(A N).proj_norm_le, singularValue_nonneg T j]
  constructor
  · have h0 := hsv_lim 0
    have hsp : singProd T 1 = singularValue T 0 := by simp [singProd]
    rw [hsp]
    refine h0.congr fun N => ?_
    rw [singularValue_dyadic_proj_eq_matrix (A N) (B N) T 0, singularValue_zero_eq_opNorm]
  · intro m hm
    obtain ⟨C, hC_nn, hC⟩ := hT_hs
    have hsum2 : Summable (fun j : ℕ => (singularValue T j) ^ 2) :=
      summable_of_sum_range_le (fun j => sq_nonneg _)
        (sum_sq_singularValue_le_of_hs hT_approx hC_nn hC).1
    have hbound_summ : Summable (fun j : ℕ => (singularValue T j) ^ (2 * (m : ℝ))) := by
      refine Summable.of_nonneg_of_le
        (fun j => Real.rpow_nonneg (singularValue_nonneg T j) _) (fun j => ?_)
        (hsum2.mul_left ((singularValue T 0) ^ (2 * m - 2)))
      have hpow : (singularValue T j) ^ (2 * (m : ℝ)) = (singularValue T j) ^ (2 * m) := by
        rw [← Real.rpow_natCast]; congr 1; push_cast; ring
      rw [hpow]
      have hsplit : 2 * m = (2 * m - 2) + 2 := by omega
      rw [hsplit, pow_add]
      have hanti : singularValue T j ≤ singularValue T 0 := singularValue_antitone T (Nat.zero_le j)
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (singularValue_nonneg T j) hanti _) (sq_nonneg _)
    have hlim_tsum : Tendsto
        (fun N => ∑' j : ℕ, (singularValue ((B N).proj.comp (T.comp (A N).proj)) j) ^ (2 * (m : ℝ)))
        atTop (𝓝 (∑' j : ℕ, (singularValue T j) ^ (2 * (m : ℝ)))) := by
      refine tendsto_tsum_of_dominated_convergence hbound_summ (fun j => ?_)
        (Eventually.of_forall fun N j => ?_)
      · exact (hsv_lim j).rpow_const (Or.inr (by positivity))
      · rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (singularValue_nonneg _ j) _)]
        exact Real.rpow_le_rpow (singularValue_nonneg _ j) (hsv_le N j) (by positivity)
    refine hlim_tsum.congr fun N => ?_
    unfold matrixSchattenSum schattenSum
    refine tsum_congr fun j => ?_
    rw [singularValue_dyadic_proj_eq_matrix (A N) (B N) T j]

/-! ### 1.3 Dirichlet resolvent, positivity, energy monotonicity, and Yosida log-convexity -/

/-- The Dirichlet resolvent `R_E : L2Slab k →L[ℝ] H10Space k l O` defined by
`energyForm k E l O v (R_E φ) = ⟪toL2SlabCLM k l O v, φ⟫` for all `v ∈ H10Space k l O`. -/
private def resolventH10 {k : ℕ} {E l : ℝ} (hl : 0 < l) (hE : E < Real.pi ^ 2 / l ^ 2)
    (O : Set (SlabPoint k)) : L2Slab k →L[ℝ] H10Space k l O :=
  let hcoerc : IsCoercive (energyForm k E l O) := energyForm_isCoercive hl hE O
  let e : H10Space k l O ≃L[ℝ] H10Space k l O := hcoerc.continuousLinearEquivOfBilin
  e.symm.toContinuousLinearMap.comp (toL2SlabCLM k l O).adjoint

private lemma resolventH10_spec {k : ℕ} {E l : ℝ} (hl : 0 < l) (hE : E < Real.pi ^ 2 / l ^ 2)
    (O : Set (SlabPoint k)) (φ : L2Slab k) (v : H10Space k l O) :
    energyForm k E l O v (resolventH10 hl hE O φ) = ⟪toL2SlabCLM k l O v, φ⟫ := by
  let hcoerc : IsCoercive (energyForm k E l O) := energyForm_isCoercive hl hE O
  let e : H10Space k l O ≃L[ℝ] H10Space k l O := hcoerc.continuousLinearEquivOfBilin
  rw [SobolevSlab.energyForm_symm]
  have h1 := hcoerc.continuousLinearEquivOfBilin_apply (resolventH10 hl hE O φ) v
  have h2 : e (resolventH10 hl hE O φ) = (toL2SlabCLM k l O).adjoint φ := by
    simp [resolventH10, e]
  rw [h2] at h1
  rw [← h1, ContinuousLinearMap.adjoint_inner_left, real_inner_comm]

/-- Self-adjoint `L²` resolvent operator `S_E = J ∘ R_E : L2Slab k →L[ℝ] L2Slab k`. -/
private def resolventL2 {k : ℕ} {E l : ℝ} (hl : 0 < l) (hE : E < Real.pi ^ 2 / l ^ 2)
    (O : Set (SlabPoint k)) : L2Slab k →L[ℝ] L2Slab k :=
  (toL2SlabCLM k l O).comp (resolventH10 hl hE O)

private lemma energyForm_sub_eq_inner_L2 {k : ℕ} {l : ℝ} (O : Set (SlabPoint k))
    (E₁ E₂ : ℝ) (u v : H10Space k l O) :
    energyForm k E₁ l O u v - energyForm k E₂ l O u v =
      (E₂ - E₁) * ⟪toL2SlabCLM k l O u, toL2SlabCLM k l O v⟫ := by
  induction u, v using UniformSpace.Completion.induction_on₂ with
  | hp =>
    exact isClosed_eq
      (((energyForm k E₁ l O).continuous₂).sub ((energyForm k E₂ l O).continuous₂))
      (continuous_const.mul (continuous_inner.comp
        (((toL2SlabCLM k l O).continuous.comp continuous_fst).prodMk
          ((toL2SlabCLM k l O).continuous.comp continuous_snd))))
  | ih a b =>
    change energyForm k E₁ l O (toH10 a) (toH10 b) - energyForm k E₂ l O (toH10 a) (toH10 b) =
      (E₂ - E₁) * ⟪toL2SlabCLM k l O (toH10 a), toL2SlabCLM k l O (toH10 b)⟫
    rw [SobolevSlab.energyForm_toH10, SobolevSlab.energyForm_toH10, L2.inner_def]
    have hae : (fun p => ⟪(toL2SlabCLM k l O (toH10 a) : SlabPoint k → ℝ) p,
        (toL2SlabCLM k l O (toH10 b) : SlabPoint k → ℝ) p⟫) =ᵐ[volume]
        fun p => a.toFun p * b.toFun p := by
      filter_upwards [toL2SlabCLM_toH10 a, toL2SlabCLM_toH10 b] with p ha hb
      rw [ha, hb, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [integral_congr_ae hae]
    unfold slabForm
    have hgrad : Integrable (gradInner a.toFun b.toFun) := by
      have hcd1a := a.contDiff.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)
      have hcd1b := b.contDiff.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)
      have hT : Integrable (fun p => pdT a.toFun p * pdT b.toFun p) :=
        (((hcd1a.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
          ((hcd1b.continuous_fderiv one_ne_zero).clm_apply continuous_const)).integrable_of_hasCompactSupport
          (HasCompactSupport.comp_left (a.hasCompactSupport.fderiv ℝ)
            (g := fun L : SlabPoint k →L[ℝ] ℝ => L (1, 0)) rfl).mul_right
      refine hT.add ?_
      have hsum : ∀ s : Finset (Fin k),
          Integrable (fun p => ∑ i ∈ s, pdY i a.toFun p * pdY i b.toFun p) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert i s hi ih =>
          have h1 : Integrable (fun p => pdY i a.toFun p * pdY i b.toFun p) :=
            (((hcd1a.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
              ((hcd1b.continuous_fderiv one_ne_zero).clm_apply continuous_const)).integrable_of_hasCompactSupport
              (HasCompactSupport.comp_left (a.hasCompactSupport.fderiv ℝ)
                (g := fun L : SlabPoint k →L[ℝ] ℝ => L (0, EuclideanSpace.single i 1)) rfl).mul_right
          exact (h1.add ih).congr (.of_forall fun p => by simp [Finset.sum_insert hi])
      exact hsum Finset.univ
    have hmul : Integrable (fun p => a.toFun p * b.toFun p) :=
      (a.contDiff.continuous.mul b.contDiff.continuous).integrable_of_hasCompactSupport
        a.hasCompactSupport.mul_right
    rw [integral_sub hgrad (hmul.const_mul E₁), integral_sub hgrad (hmul.const_mul E₂),
      integral_const_mul, integral_const_mul]
    ring

/-- First resolvent identity: `S_{E₂} - S_{E₁} = (E₂ - E₁) • (S_{E₁} ∘ S_{E₂})`. -/
private lemma resolventL2_sub_eq {k : ℕ} {E₁ E₂ l : ℝ} (hl : 0 < l)
    (hE₁ : E₁ < Real.pi ^ 2 / l ^ 2) (hE₂ : E₂ < Real.pi ^ 2 / l ^ 2)
    (O : Set (SlabPoint k)) :
    resolventL2 hl hE₂ O - resolventL2 hl hE₁ O =
      (E₂ - E₁) • ((resolventL2 hl hE₁ O).comp (resolventL2 hl hE₂ O)) := by
  ext1 φ
  apply ext_inner_left ℝ; intro ψ
  change ⟪ψ, resolventL2 hl hE₂ O φ - resolventL2 hl hE₁ O φ⟫ =
    ⟪ψ, (E₂ - E₁) • resolventL2 hl hE₁ O (resolventL2 hl hE₂ O φ)⟫
  rw [inner_sub_right, real_inner_smul_right]
  dsimp only [resolventL2, ContinuousLinearMap.comp_apply]
  have h1 : ⟪ψ, toL2SlabCLM k l O (resolventH10 hl hE₂ O φ)⟫ =
      energyForm k E₁ l O (resolventH10 hl hE₁ O ψ) (resolventH10 hl hE₂ O φ) := by
    rw [SobolevSlab.energyForm_symm, resolventH10_spec, real_inner_comm]
  have h2 : ⟪ψ, toL2SlabCLM k l O (resolventH10 hl hE₁ O φ)⟫ =
      energyForm k E₂ l O (resolventH10 hl hE₁ O ψ) (resolventH10 hl hE₂ O φ) := by
    have ha : ⟪ψ, toL2SlabCLM k l O (resolventH10 hl hE₁ O φ)⟫ =
        ⟪toL2SlabCLM k l O (resolventH10 hl hE₁ O ψ), φ⟫ := by
      rw [real_inner_comm, ← resolventH10_spec hl hE₁ O ψ,
        SobolevSlab.energyForm_symm, resolventH10_spec hl hE₁ O φ]
    rw [ha, ← resolventH10_spec hl hE₂ O φ]
  have h3 : ⟪ψ, toL2SlabCLM k l O (resolventH10 hl hE₁ O (toL2SlabCLM k l O (resolventH10 hl hE₂ O φ)))⟫ =
      ⟪toL2SlabCLM k l O (resolventH10 hl hE₁ O ψ), toL2SlabCLM k l O (resolventH10 hl hE₂ O φ)⟫ := by
    rw [real_inner_comm, ← resolventH10_spec hl hE₁ O ψ,
      SobolevSlab.energyForm_symm, resolventH10_spec hl hE₁ O]
  rw [h1, h2, h3, energyForm_sub_eq_inner_L2 O E₁ E₂]

/-- Vertical Poincaré lower bound on `energyForm` for `E = -M` (`M ≥ 0`):
`(π² / l² + M) * ‖J u‖² ≤ energyForm k (-M) l O u u`. -/
private lemma energyForm_neg_ge_poincare {k : ℕ} {l M : ℝ} (hl : 0 < l)
    (O : Set (SlabPoint k)) (u : H10Space k l O) :
    ((Real.pi / l) ^ 2 + M) * ‖toL2SlabCLM k l O u‖ ^ 2 ≤ energyForm k (-M) l O u u := by
  induction u using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_le
      (continuous_const.mul ((continuous_norm.comp (toL2SlabCLM k l O).continuous).pow 2))
      ((energyForm k (-M) l O).continuous₂.comp (continuous_id.prodMk continuous_id))
  | ih w =>
    change ((Real.pi / l) ^ 2 + M) * ‖toL2SlabCLM k l O (toH10 w)‖ ^ 2 ≤
      energyForm k (-M) l O (toH10 w) (toH10 w)
    rw [SobolevSlab.energyForm_toH10]
    have hL2 : ‖toL2SlabCLM k l O (toH10 w)‖ ^ 2 = ∫ p : SlabPoint k, (w.toFun p) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [toL2SlabCLM_toH10 w] with p hp
      rw [hp, RCLike.inner_apply, conj_trivial, sq]
    rw [hL2]
    have hP := SobolevSlab.vertical_poincare_testFn hl w
    have hcd1 := w.contDiff.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)
    have hcs_pdT : HasCompactSupport (pdT w.toFun) :=
      HasCompactSupport.comp_left (w.hasCompactSupport.fderiv ℝ)
        (g := fun L : SlabPoint k →L[ℝ] ℝ => L (1, 0)) rfl
    have hInt_dt : Integrable (fun p => (pdT w.toFun p) ^ 2) := by
      have h1 : Integrable (fun p => pdT w.toFun p * pdT w.toFun p) :=
        (((hcd1.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
          ((hcd1.continuous_fderiv one_ne_zero).clm_apply continuous_const)).integrable_of_hasCompactSupport
          hcs_pdT.mul_right
      exact h1.congr (.of_forall fun p => by simp [sq])
    have hInt_grad : Integrable (gradInner w.toFun w.toFun) := by
      have hT : Integrable (fun p => pdT w.toFun p * pdT w.toFun p) :=
        hInt_dt.congr (.of_forall fun p => by simp [sq])
      refine hT.add ?_
      have hsum : ∀ s : Finset (Fin k),
          Integrable (fun p => ∑ i ∈ s, pdY i w.toFun p * pdY i w.toFun p) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert i s hi ih =>
          have h1 : Integrable (fun p => pdY i w.toFun p * pdY i w.toFun p) :=
            (((hcd1.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
              ((hcd1.continuous_fderiv one_ne_zero).clm_apply continuous_const)).integrable_of_hasCompactSupport
              (HasCompactSupport.comp_left (w.hasCompactSupport.fderiv ℝ)
                (g := fun L : SlabPoint k →L[ℝ] ℝ => L (0, EuclideanSpace.single i 1)) rfl).mul_right
          exact (h1.add ih).congr (.of_forall fun p => by simp [Finset.sum_insert hi])
      exact hsum Finset.univ
    have hInt_w2 : Integrable (fun p => w.toFun p * w.toFun p) :=
      (w.contDiff.continuous.mul w.contDiff.continuous).integrable_of_hasCompactSupport
        w.hasCompactSupport.mul_right
    have hdt_le : ∫ p : SlabPoint k, (pdT w.toFun p) ^ 2 ≤ ∫ p, gradInner w.toFun w.toFun p :=
      integral_mono hInt_dt hInt_grad fun p => by
        simp only [gradInner, sq]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
    unfold slabForm
    rw [integral_sub hInt_grad (hInt_w2.const_mul (-M)), integral_const_mul]
    have hw2 : ∫ p, w.toFun p * w.toFun p = ∫ p, (w.toFun p) ^ 2 := by
      congr 1; ext p; ring
    rw [hw2]
    linarith

/-- Norm bound `‖S_{-M}‖ ≤ 1 / (π² / l² + M)` for `M ≥ 0`. -/
private lemma resolventL2_neg_norm_le {k : ℕ} {l M : ℝ} (hl : 0 < l) (hM : 0 ≤ M)
    (O : Set (SlabPoint k)) :
    ‖resolventL2 hl (show -M < Real.pi ^ 2 / l ^ 2 by
      linarith [show (0 : ℝ) < Real.pi ^ 2 / l ^ 2 by positivity]) O‖ ≤
      1 / (Real.pi ^ 2 / l ^ 2 + M) := by
  have hE : -M < Real.pi ^ 2 / l ^ 2 := by linarith [show (0 : ℝ) < Real.pi ^ 2 / l ^ 2 by positivity]
  have hden : 0 < Real.pi ^ 2 / l ^ 2 + M := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun φ => ?_
  set u := resolventH10 hl hE O φ
  have h1 := energyForm_neg_ge_poincare (M := M) hl O u
  rw [div_pow] at h1
  have h2 : energyForm k (-M) l O u u = ⟪toL2SlabCLM k l O u, φ⟫ :=
    resolventH10_spec hl hE O φ u
  have h3 : ⟪toL2SlabCLM k l O u, φ⟫ ≤ ‖toL2SlabCLM k l O u‖ * ‖φ‖ :=
    real_inner_le_norm _ _
  have h4 : (Real.pi ^ 2 / l ^ 2 + M) * ‖toL2SlabCLM k l O u‖ ^ 2 ≤
      ‖toL2SlabCLM k l O u‖ * ‖φ‖ := by linarith
  change ‖toL2SlabCLM k l O u‖ ≤ 1 / (Real.pi ^ 2 / l ^ 2 + M) * ‖φ‖
  by_cases h0 : ‖toL2SlabCLM k l O u‖ = 0
  · rw [h0]; positivity
  · have hpos : 0 < ‖toL2SlabCLM k l O u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have h5 : (Real.pi ^ 2 / l ^ 2 + M) * ‖toL2SlabCLM k l O u‖ ≤ ‖φ‖ := by nlinarith
    rw [one_div_mul_eq_div, le_div_iff₀' hden]; exact h5

private lemma abs_energyForm_le_local {k : ℕ} {E l : ℝ} {O : Set (SlabPoint k)}
    (u v : H10Space k l O) :
    |energyForm k E l O u v| ≤ (1 + |E|) * ‖u‖ * ‖v‖ := by
  induction u, v using UniformSpace.Completion.induction_on₂ with
  | hp =>
    exact isClosed_le
      (continuous_abs.comp (energyForm k E l O).continuous₂)
      ((continuous_const.mul (continuous_norm.comp continuous_fst)).mul (continuous_norm.comp continuous_snd))
  | ih a b =>
    change |energyForm k E l O (toH10 a) (toH10 b)| ≤
      (1 + |E|) * ‖(a : H10Space k l O)‖ * ‖(b : H10Space k l O)‖
    rw [SobolevSlab.energyForm_toH10, UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe]
    have hInt_grad : ∀ u v : SlabTestFn k (slabInterior l O), Integrable (gradInner u.toFun v.toFun) := fun u v => by
      have hu1 := u.contDiff.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)
      have hv1 := v.contDiff.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)
      refine (((hu1.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
        ((hv1.continuous_fderiv one_ne_zero).clm_apply continuous_const)).integrable_of_hasCompactSupport
        (HasCompactSupport.comp_left (u.hasCompactSupport.fderiv ℝ)
          (g := fun L : SlabPoint k →L[ℝ] ℝ => L (1, 0)) rfl).mul_right |>.add ?_
      have hsum : ∀ s : Finset (Fin k), Integrable (fun p => ∑ i ∈ s, pdY i u.toFun p * pdY i v.toFun p) := by
        intro s; induction s using Finset.induction_on with
        | empty => simp
        | @insert i s hi ih =>
          have ht : Integrable (fun p => pdY i u.toFun p * pdY i v.toFun p) :=
            (((hu1.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
              ((hv1.continuous_fderiv one_ne_zero).clm_apply continuous_const)).integrable_of_hasCompactSupport
              (HasCompactSupport.comp_left (u.hasCompactSupport.fderiv ℝ)
                (g := fun L : SlabPoint k →L[ℝ] ℝ => L (0, EuclideanSpace.single i 1)) rfl).mul_right
          exact (ht.add ih).congr (.of_forall fun p => by simp [Finset.sum_insert hi])
      exact hsum Finset.univ
    have hInt_mul : ∀ u v : SlabTestFn k (slabInterior l O), Integrable (fun p => u.toFun p * v.toFun p) := fun u v =>
      (u.contDiff.continuous.mul v.contDiff.continuous).integrable_of_hasCompactSupport u.hasCompactSupport.mul_right
    have hL2_le : |∫ p, a.toFun p * b.toFun p| ≤ ‖a‖ * ‖b‖ := by
      have h1 : ⟪toL2SlabOnTest k l O a, toL2SlabOnTest k l O b⟫ = ∫ p, a.toFun p * b.toFun p := by
        rw [L2.inner_def]; refine integral_congr_ae ?_
        have ha_mem := a.contDiff.continuous.memLp_of_hasCompactSupport (p := 2) (μ := (volume : Measure (SlabPoint k))) a.hasCompactSupport
        have hb_mem := b.contDiff.continuous.memLp_of_hasCompactSupport (p := 2) (μ := (volume : Measure (SlabPoint k))) b.hasCompactSupport
        filter_upwards [MemLp.coeFn_toLp ha_mem, MemLp.coeFn_toLp hb_mem] with p ha hb
        change ⟪(ha_mem.toLp _ : SlabPoint k → ℝ) p, (hb_mem.toLp _ : SlabPoint k → ℝ) p⟫ = _
        rw [ha, hb, RCLike.inner_apply, conj_trivial, mul_comm]
      rw [← h1]
      have hnorm_on : ‖toL2SlabOnTest k l O‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
      calc |⟪toL2SlabOnTest k l O a, toL2SlabOnTest k l O b⟫|
          ≤ ‖toL2SlabOnTest k l O a‖ * ‖toL2SlabOnTest k l O b‖ := abs_real_inner_le_norm _ _
        _ ≤ (1 * ‖a‖) * (1 * ‖b‖) :=
            mul_le_mul (((toL2SlabOnTest k l O).le_opNorm a).trans (mul_le_mul_of_nonneg_right hnorm_on (norm_nonneg _)))
              (((toL2SlabOnTest k l O).le_opNorm b).trans (mul_le_mul_of_nonneg_right hnorm_on (norm_nonneg _)))
              (norm_nonneg _) (by positivity)
        _ = ‖a‖ * ‖b‖ := by ring
    have hgrad_cs : |∫ p, gradInner a.toFun b.toFun p| ≤ ‖a‖ * ‖b‖ := by
      have hdisc : ∀ t : ℝ, 0 ≤ t ^ 2 * (∫ p, gradInner a.toFun a.toFun p) +
          2 * t * (∫ p, gradInner a.toFun b.toFun p) + (∫ p, gradInner b.toFun b.toFun p) := fun t => by
        have hpt : ∀ p, 0 ≤ t ^ 2 * gradInner a.toFun a.toFun p +
            2 * t * gradInner a.toFun b.toFun p + gradInner b.toFun b.toFun p := fun p => by
          have hT : 0 ≤ (t * pdT a.toFun p + pdT b.toFun p) ^ 2 := sq_nonneg _
          have hY : 0 ≤ ∑ i : Fin k, (t * pdY i a.toFun p + pdY i b.toFun p) ^ 2 :=
            Finset.sum_nonneg fun _ _ => sq_nonneg _
          have hY' : ∑ i : Fin k, (t * pdY i a.toFun p + pdY i b.toFun p) ^ 2 =
              t ^ 2 * (∑ i : Fin k, pdY i a.toFun p * pdY i a.toFun p) +
              2 * t * (∑ i : Fin k, pdY i a.toFun p * pdY i b.toFun p) +
              (∑ i : Fin k, pdY i b.toFun p * pdY i b.toFun p) := by
            simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => by ring
          simp only [gradInner]; linarith
        have h0 : 0 ≤ ∫ p, ((t ^ 2 * gradInner a.toFun a.toFun p +
            2 * t * gradInner a.toFun b.toFun p) + gradInner b.toFun b.toFun p) := integral_nonneg hpt
        have h12 : Integrable (fun p => t ^ 2 * gradInner a.toFun a.toFun p + 2 * t * gradInner a.toFun b.toFun p) :=
          ((hInt_grad a a).const_mul (t ^ 2)).add ((hInt_grad a b).const_mul (2 * t))
        rw [integral_add h12 (hInt_grad b b),
          integral_add ((hInt_grad a a).const_mul (t ^ 2)) ((hInt_grad a b).const_mul (2 * t)),
          integral_const_mul, integral_const_mul] at h0
        exact h0
      set A := ∫ p, gradInner a.toFun a.toFun p
      set B := ∫ p, gradInner a.toFun b.toFun p
      set C := ∫ p, gradInner b.toFun b.toFun p
      have hA_nn : 0 ≤ A := integral_nonneg fun p => add_nonneg (mul_self_nonneg _) (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
      have hC_nn : 0 ≤ C := integral_nonneg fun p => add_nonneg (mul_self_nonneg _) (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
      have hB2 : B ^ 2 ≤ A * C := by
        by_cases hA0 : A = 0
        · have h1 : ∀ t : ℝ, 0 ≤ 2 * t * B + C := fun t => by simpa [A, hA0] using hdisc t
          have hB0 : B = 0 := by
            by_contra hne
            have := h1 (-(C + 1) / (2 * B))
            have h2 : 2 * (-(C + 1) / (2 * B)) * B = -(C + 1) := by field_simp [hne]
            linarith
          rw [hB0, hA0]; simp
        · have hAp : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
          have h1 := hdisc (-B / A)
          have h2 : (-B / A) ^ 2 * A + 2 * (-B / A) * B + C = C - B ^ 2 / A := by field_simp [hAp.ne']; ring
          rw [h2] at h1
          have h3 : B ^ 2 / A ≤ C := by linarith
          exact (div_le_iff₀ hAp).mp h3 |>.trans_eq (mul_comm _ _)
      have hA_le : A ≤ ‖a‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]; change ∫ p, gradInner a.toFun a.toFun p ≤ h1Inner a.toFun a.toFun
        exact integral_mono (hInt_grad a a) ((hInt_grad a a).add (hInt_mul a a)) fun p =>
          le_add_of_nonneg_right (mul_self_nonneg _)
      have hC_le : C ≤ ‖b‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]; change ∫ p, gradInner b.toFun b.toFun p ≤ h1Inner b.toFun b.toFun
        exact integral_mono (hInt_grad b b) ((hInt_grad b b).add (hInt_mul b b)) fun p =>
          le_add_of_nonneg_right (mul_self_nonneg _)
      have hsq : |B| ^ 2 ≤ (‖a‖ * ‖b‖) ^ 2 := by
        rw [sq_abs, mul_pow]
        exact hB2.trans (mul_le_mul hA_le hC_le hC_nn (sq_nonneg _))
      nlinarith [abs_nonneg B, mul_nonneg (norm_nonneg a) (norm_nonneg b)]
    unfold slabForm
    rw [integral_sub (hInt_grad a b) ((hInt_mul a b).const_mul E), integral_const_mul]
    calc |(∫ p, gradInner a.toFun b.toFun p) - E * ∫ p, a.toFun p * b.toFun p|
        ≤ |∫ p, gradInner a.toFun b.toFun p| + |E| * |∫ p, a.toFun p * b.toFun p| := by
          rw [← abs_mul]; exact abs_sub _ _
      _ ≤ ‖a‖ * ‖b‖ + |E| * (‖a‖ * ‖b‖) :=
          add_le_add hgrad_cs (mul_le_mul_of_nonneg_left hL2_le (abs_nonneg E))
      _ = (1 + |E|) * ‖a‖ * ‖b‖ := by ring

set_option maxHeartbeats 600000 in
/-- Stampacchia positivity of `S_{-M}` for `M ≥ 1`: if `0 ≤ᵐ φ`, then `0 ≤ᵐ S_{-M} φ`. -/
private lemma resolventL2_neg_nonneg_ae {k : ℕ} {l M : ℝ} (hl : 0 < l) (hM : 1 ≤ M)
    (O : Set (SlabPoint k)) (φ : L2Slab k) (hφ : 0 ≤ᵐ[volume] (φ : SlabPoint k → ℝ)) :
    0 ≤ᵐ[volume] (resolventL2 hl (show -M < Real.pi ^ 2 / l ^ 2 by linarith [show (0 : ℝ) < Real.pi ^ 2 / l ^ 2 by positivity]) O φ :
      SlabPoint k → ℝ) := by
  have hE : -M < Real.pi ^ 2 / l ^ 2 := by linarith [show (0 : ℝ) < Real.pi ^ 2 / l ^ 2 by positivity]
  set u := resolventH10 hl hE O φ
  -- Show ‖negPart (J u)‖ = 0 where negPart p = max (-(J u) p) 0
  let negPart : SlabPoint k → ℝ := fun p => max (-(toL2SlabCLM k l O u : SlabPoint k → ℝ) p) 0
  have hneg_mem : MemLp negPart 2 (volume : Measure (SlabPoint k)) :=
    (Lp.memLp (toL2SlabCLM k l O u)).abs.mono' (((Lp.aestronglyMeasurable _).neg).sup aestronglyMeasurable_const)
      (Eventually.of_forall fun p => by
        dsimp [negPart]
        change |max (-(toL2SlabCLM k l O u : SlabPoint k → ℝ) p) 0| ≤
          |(toL2SlabCLM k l O u : SlabPoint k → ℝ) p|
        rw [abs_of_nonneg (le_max_right _ _)]
        exact max_le (neg_le_abs _) (abs_nonneg _))
  have hnorm0 : ‖hneg_mem.toLp negPart‖ = 0 := by
    by_contra hne
    have hpos : 0 < ‖hneg_mem.toLp negPart‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
    -- Pick u_n ∈ C_c^∞(G) close to u in H10Space, and v = smoothPosPart δ (-u_n)
    set η : ℝ := hpos.le |> fun _ => ‖hneg_mem.toLp negPart‖ / (4 * (2 + M))
    have hη_pos : 0 < η := by positivity
    have hdense := UniformSpace.Completion.denseRange_coe u
    rw [Metric.mem_closure_iff] at hdense
    obtain ⟨_, ⟨w, rfl⟩, hw_dist⟩ := hdense η hη_pos
    have hw_norm : ‖u - toH10 w‖ < η := by rw [dist_eq_norm] at hw_dist; exact hw_dist
    -- Pick δ > 0 small so that ‖(max (-w) 0 - smoothPosPart δ (-w))‖_{L²} < hpos / 4
    have hK_fin : volume (tsupport w.toFun) < ⊤ := w.hasCompactSupport.measure_lt_top
    set δ : ℝ := ‖hneg_mem.toLp negPart‖ / (4 * (Real.sqrt (volume (tsupport w.toFun)).toReal + 1))
    have hδ_pos : 0 < δ := by positivity
    let vfun : SlabPoint k → ℝ := fun p => smoothPosPart δ (-w.toFun p)
    have hv_cs : HasCompactSupport vfun :=
      HasCompactSupport.of_support_subset_isCompact w.hasCompactSupport fun p hp => by
        rw [Function.mem_support] at hp
        by_contra hnot
        exact hp (by simp [vfun, image_eq_zero_of_notMem_tsupport hnot,
          smoothPosPart_eq_zero_of_nonpos hδ_pos le_rfl])
    have hv_tsupp : tsupport vfun ⊆ slabInterior l O := by
      refine (closure_minimal (fun p hp => ?_) (isClosed_tsupport w.toFun)).trans w.tsupport_subset
      rw [Function.mem_support] at hp
      by_contra hnot
      exact hp (by simp [vfun, image_eq_zero_of_notMem_tsupport hnot,
        smoothPosPart_eq_zero_of_nonpos hδ_pos le_rfl])
    let v : SlabTestFn k (slabInterior l O) :=
      ⟨vfun, (contDiff_smoothPosPart δ).comp w.contDiff.neg, hv_cs, hv_tsupp⟩
    -- Key pointwise inequality: slabForm (-M) v v ≤ slabForm (-M) v (-w)
    have hsf : energyForm k (-M) l O (toH10 v) (toH10 v) ≤
        energyForm k (-M) l O (toH10 v) (-(toH10 w)) := by
      rw [map_neg, SobolevSlab.energyForm_toH10, SobolevSlab.energyForm_toH10]
      unfold slabForm
      rw [← integral_neg]
      have hcd1v := v.contDiff.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)
      have hcd1w := w.contDiff.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)
      have hint_grad : ∀ a b : SlabTestFn k (slabInterior l O),
          Integrable (gradInner a.toFun b.toFun) := fun a b => by
        have ha1 := a.contDiff.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)
        have hb1 := b.contDiff.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)
        refine (((ha1.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
          ((hb1.continuous_fderiv one_ne_zero).clm_apply continuous_const)).integrable_of_hasCompactSupport
          (HasCompactSupport.comp_left (a.hasCompactSupport.fderiv ℝ)
            (g := fun L : SlabPoint k →L[ℝ] ℝ => L (1, 0)) rfl).mul_right |>.add ?_
        have hsum : ∀ s : Finset (Fin k),
            Integrable (fun p => ∑ i ∈ s, pdY i a.toFun p * pdY i b.toFun p) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | @insert i s hi ih =>
            have h1 : Integrable (fun p => pdY i a.toFun p * pdY i b.toFun p) :=
              (((ha1.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
                ((hb1.continuous_fderiv one_ne_zero).clm_apply continuous_const)).integrable_of_hasCompactSupport
                (HasCompactSupport.comp_left (a.hasCompactSupport.fderiv ℝ)
                  (g := fun L : SlabPoint k →L[ℝ] ℝ => L (0, EuclideanSpace.single i 1)) rfl).mul_right
            exact (h1.add ih).congr (.of_forall fun p => by simp [Finset.sum_insert hi])
        exact hsum Finset.univ
      have hint1 : Integrable (fun p => gradInner v.toFun v.toFun p - (-M) * (v.toFun p * v.toFun p)) :=
        (hint_grad v v).sub (((v.contDiff.continuous.mul v.contDiff.continuous).integrable_of_hasCompactSupport
          v.hasCompactSupport.mul_right).const_mul _)
      have hint2 : Integrable (fun p => -(gradInner v.toFun w.toFun p - (-M) * (v.toFun p * w.toFun p))) :=
        ((hint_grad v w).sub (((v.contDiff.continuous.mul w.contDiff.continuous).integrable_of_hasCompactSupport
          v.hasCompactSupport.mul_right).const_mul _)).neg
      refine integral_mono hint1 hint2 fun p => ?_
      have hfd_w : DifferentiableAt ℝ (fun q => -w.toFun q) p :=
        (hcd1w.differentiable one_ne_zero p).neg
      have hfd_v : fderiv ℝ v.toFun p =
          Real.smoothTransition (-w.toFun p / δ) • fderiv ℝ (fun q => -w.toFun q) p := by
        have hc := (hasDerivAt_smoothPosPart δ (-w.toFun p)).hasFDerivAt.comp p hfd_w.hasFDerivAt
        refine ContinuousLinearMap.ext fun q => ?_
        have h1 := congrArg (fun L : SlabPoint k →L[ℝ] ℝ => L q) hc.fderiv
        change (fderiv ℝ (smoothPosPart δ ∘ fun q => -w.toFun q) p) q = _
        rw [h1]
        simp [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm]
      have hfd_neg : fderiv ℝ (fun q => -w.toFun q) p = -(fderiv ℝ w.toFun p) :=
        fderiv_neg
      set s := Real.smoothTransition (-w.toFun p / δ)
      have hs0 : 0 ≤ s := Real.smoothTransition.nonneg _
      have hs1 : s ≤ 1 := Real.smoothTransition.le_one _
      have hpdT : pdT v.toFun p = s * (-pdT w.toFun p) := by
        simp [pdT, hfd_v, hfd_neg, s]
      have hpdY : ∀ i, pdY i v.toFun p = s * (-pdY i w.toFun p) := fun i => by
        simp [pdY, hfd_v, hfd_neg, s]
      have hgrad_le : gradInner v.toFun v.toFun p ≤ -gradInner v.toFun w.toFun p := by
        simp only [gradInner, hpdT, hpdY, neg_add, ← Finset.sum_neg_distrib]
        have hT : (s * -pdT w.toFun p) * (s * -pdT w.toFun p) ≤ -(s * -pdT w.toFun p * pdT w.toFun p) := by
          have : -(s * -pdT w.toFun p * pdT w.toFun p) - (s * -pdT w.toFun p) * (s * -pdT w.toFun p) =
              s * (1 - s) * (pdT w.toFun p) ^ 2 := by ring
          have hnn : 0 ≤ s * (1 - s) * (pdT w.toFun p) ^ 2 :=
            mul_nonneg (mul_nonneg hs0 (by linarith)) (sq_nonneg _)
          linarith
        have hY : ∑ i : Fin k, (s * -pdY i w.toFun p) * (s * -pdY i w.toFun p) ≤
            ∑ i : Fin k, -(s * -pdY i w.toFun p * pdY i w.toFun p) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have : -(s * -pdY i w.toFun p * pdY i w.toFun p) - (s * -pdY i w.toFun p) * (s * -pdY i w.toFun p) =
              s * (1 - s) * (pdY i w.toFun p) ^ 2 := by ring
          have hnn : 0 ≤ s * (1 - s) * (pdY i w.toFun p) ^ 2 :=
            mul_nonneg (mul_nonneg hs0 (by linarith)) (sq_nonneg _)
          linarith
        linarith
      have hval_le : v.toFun p * v.toFun p ≤ v.toFun p * (-w.toFun p) := by
        by_cases hw : -w.toFun p ≤ 0
        · have hv0 : v.toFun p = 0 := smoothPosPart_eq_zero_of_nonpos hδ_pos hw
          simp [hv0]
        · push Not at hw
          exact mul_le_mul_of_nonneg_left (smoothPosPart_le_self hδ_pos hw.le)
            (smoothPosPart_nonneg hδ_pos _)
      nlinarith
    -- Since M ≥ 1, ‖toH10 v‖² ≤ energyForm k (-M) l O (toH10 v) (toH10 v)
    have hnorm_v_le_Q : ‖toH10 v‖ ^ 2 ≤ energyForm k (-M) l O (toH10 v) (toH10 v) := by
      rw [SobolevSlab.energyForm_toH10, toH10, UniformSpace.Completion.norm_coe,
        ← real_inner_self_eq_norm_sq]
      change h1Inner v.toFun v.toFun ≤ slabForm (-M) v.toFun v.toFun
      unfold h1Inner slabForm
      have hcd1v := v.contDiff.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)
      have hint_grad : Integrable (gradInner v.toFun v.toFun) := by
        refine (((hcd1v.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
          ((hcd1v.continuous_fderiv one_ne_zero).clm_apply continuous_const)).integrable_of_hasCompactSupport
          (HasCompactSupport.comp_left (v.hasCompactSupport.fderiv ℝ)
            (g := fun L : SlabPoint k →L[ℝ] ℝ => L (1, 0)) rfl).mul_right |>.add ?_
        have hsum : ∀ s : Finset (Fin k),
            Integrable (fun p => ∑ i ∈ s, pdY i v.toFun p * pdY i v.toFun p) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | @insert i s hi ih =>
            have h1 : Integrable (fun p => pdY i v.toFun p * pdY i v.toFun p) :=
              (((hcd1v.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
                ((hcd1v.continuous_fderiv one_ne_zero).clm_apply continuous_const)).integrable_of_hasCompactSupport
                (HasCompactSupport.comp_left (v.hasCompactSupport.fderiv ℝ)
                  (g := fun L : SlabPoint k →L[ℝ] ℝ => L (0, EuclideanSpace.single i 1)) rfl).mul_right
            exact (h1.add ih).congr (.of_forall fun p => by simp [Finset.sum_insert hi])
        exact hsum Finset.univ
      have hint_v2 : Integrable (fun p => v.toFun p * v.toFun p) :=
        (v.contDiff.continuous.mul v.contDiff.continuous).integrable_of_hasCompactSupport
          v.hasCompactSupport.mul_right
      refine integral_mono (hint_grad.add hint_v2) (hint_grad.sub (hint_v2.const_mul (-M))) fun p => ?_
      nlinarith [mul_self_nonneg (v.toFun p)]
    -- And Q_{-M}(v, -w) = -Q_{-M}(v, u) + Q_{-M}(v, u - w) ≤ (1 + M) ‖v‖ ‖u - w‖
    have hQ_u_nn : 0 ≤ energyForm k (-M) l O (toH10 v) u := by
      rw [resolventH10_spec, L2.inner_def]
      refine integral_nonneg_of_ae ?_
      filter_upwards [toL2SlabCLM_toH10 v, hφ] with p hpv hpφ
      rw [hpv, RCLike.inner_apply, conj_trivial]
      exact mul_nonneg hpφ (smoothPosPart_nonneg hδ_pos _)
    have hQ_diff : energyForm k (-M) l O (toH10 v) (u - toH10 w) ≤ (1 + M) * ‖toH10 v‖ * ‖u - toH10 w‖ := by
      have h1 := le_of_abs_le (abs_energyForm_le_local (E := -M) (toH10 v) (u - toH10 w))
      rw [abs_neg, abs_of_pos (by linarith : (0 : ℝ) < M)] at h1
      exact h1
    have hQ_negw : energyForm k (-M) l O (toH10 v) (-(toH10 w)) =
        -energyForm k (-M) l O (toH10 v) u + energyForm k (-M) l O (toH10 v) (u - toH10 w) := by
      rw [map_neg, map_sub]; ring
    have hv_norm : ‖toH10 v‖ ≤ (1 + M) * ‖u - toH10 w‖ := by
      have h1 : ‖toH10 v‖ ^ 2 ≤ (1 + M) * ‖toH10 v‖ * ‖u - toH10 w‖ := by linarith
      by_cases hv0 : ‖toH10 v‖ = 0
      · rw [hv0]; positivity
      · have hvp : 0 < ‖toH10 v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv0)
        nlinarith
    -- Triangle inequality in L²: ‖negPart‖ ≤ ‖J v‖ + ‖δ · 1_{tsupp w}‖ + ‖J(u - w)‖
    let ind_mem : MemLp ((tsupport w.toFun).indicator (fun _ : SlabPoint k => δ)) 2 volume :=
      memLp_indicator_const 2 (isClosed_tsupport _).measurableSet.nullMeasurableSet δ (Or.inr hK_fin.ne)
    have hpt_le : ∀ᵐ p ∂volume,
        |(hneg_mem.toLp negPart : SlabPoint k → ℝ) p| ≤
        |(toL2SlabCLM k l O (toH10 v) : SlabPoint k → ℝ) p| +
        |(ind_mem.toLp _ : SlabPoint k → ℝ) p| +
        |(toL2SlabCLM k l O (u - toH10 w) : SlabPoint k → ℝ) p| := by
      filter_upwards [MemLp.coeFn_toLp hneg_mem, toL2SlabCLM_toH10 v, MemLp.coeFn_toLp ind_mem,
        Lp.coeFn_sub (toL2SlabCLM k l O u) (toL2SlabCLM k l O (toH10 w)), toL2SlabCLM_toH10 w]
        with p h1 h2 h3 h4 h5
      rw [h1, h2, h3, map_sub]
      have h4' : ((toL2SlabCLM k l O u - toL2SlabCLM k l O (toH10 w) : L2Slab k) : SlabPoint k → ℝ) p =
          (toL2SlabCLM k l O u : SlabPoint k → ℝ) p - w.toFun p := by
        rw [h4, Pi.sub_apply, h5]
      rw [h4']
      dsimp only [negPart]
      rw [abs_of_nonneg (le_max_right _ _), abs_of_nonneg (smoothPosPart_nonneg hδ_pos _)]
      refine max_le ?_ (add_nonneg (add_nonneg (smoothPosPart_nonneg hδ_pos _) (abs_nonneg _)) (abs_nonneg _))
      by_cases hp : p ∈ tsupport w.toFun
      · rw [Set.indicator_of_mem hp, abs_of_pos hδ_pos]
        have hstep : -w.toFun p ≤ smoothPosPart δ (-w.toFun p) + δ := by
          by_cases hw0 : 0 ≤ -w.toFun p
          · linarith [self_sub_smoothPosPart_le hδ_pos hw0]
          · linarith [smoothPosPart_nonneg hδ_pos (-w.toFun p)]
        have habs : -(toL2SlabCLM k l O u : SlabPoint k → ℝ) p - (-w.toFun p) ≤
            |(toL2SlabCLM k l O u : SlabPoint k → ℝ) p - w.toFun p| := by
          have : -(toL2SlabCLM k l O u : SlabPoint k → ℝ) p - (-w.toFun p) =
              -((toL2SlabCLM k l O u : SlabPoint k → ℝ) p - w.toFun p) := by ring
          rw [this]; exact neg_le_abs _
        change -(toL2SlabCLM k l O u : SlabPoint k → ℝ) p ≤
          smoothPosPart δ (-w.toFun p) + δ + |(toL2SlabCLM k l O u : SlabPoint k → ℝ) p - w.toFun p|
        linarith
      · have hw0 : w.toFun p = 0 := image_eq_zero_of_notMem_tsupport hp
        rw [hw0, sub_zero]
        have := neg_le_abs ((toL2SlabCLM k l O u : SlabPoint k → ℝ) p)
        have h0 : 0 ≤ smoothPosPart δ (-0) := smoothPosPart_nonneg hδ_pos _
        have h1' : 0 ≤ |((tsupport w.toFun).indicator (fun _ => δ)) p| := abs_nonneg _
        change -(toL2SlabCLM k l O u : SlabPoint k → ℝ) p ≤ _
        linarith
    have hL2_bd : ‖hneg_mem.toLp negPart‖ ≤
        ‖toL2SlabCLM k l O (toH10 v)‖ + ‖ind_mem.toLp _‖ + ‖toL2SlabCLM k l O (u - toH10 w)‖ := by
      have hrhs_mem : MemLp (fun p => |(toL2SlabCLM k l O (toH10 v) : SlabPoint k → ℝ) p| +
            (|(ind_mem.toLp _ : SlabPoint k → ℝ) p| +
              |(toL2SlabCLM k l O (u - toH10 w) : SlabPoint k → ℝ) p|)) 2 volume :=
        (Lp.memLp _).abs.add ((Lp.memLp _).abs.add (Lp.memLp _).abs)
      let rhs : L2Slab k := hrhs_mem.toLp _
      have hsq : ‖hneg_mem.toLp negPart‖ ^ 2 ≤ ‖rhs‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
        refine integral_mono_ae ((Lp.memLp _).integrable_mul (Lp.memLp _))
          ((Lp.memLp _).integrable_mul (Lp.memLp _)) ?_
        filter_upwards [hpt_le, MemLp.coeFn_toLp hrhs_mem] with p hp hrhs
        change ⟪(hneg_mem.toLp negPart : SlabPoint k → ℝ) p, (hneg_mem.toLp negPart : SlabPoint k → ℝ) p⟫ ≤
          ⟪(rhs : SlabPoint k → ℝ) p, (rhs : SlabPoint k → ℝ) p⟫
        rw [hrhs, RCLike.inner_apply, RCLike.inner_apply, conj_trivial, conj_trivial, ← sq, ← sq,
          ← sq_abs ((hneg_mem.toLp negPart : SlabPoint k → ℝ) p)]
        exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
      have hle_rhs : ‖hneg_mem.toLp negPart‖ ≤ ‖rhs‖ := le_of_sq_le_sq hsq (norm_nonneg rhs)
      have hrhs_le : ‖rhs‖ ≤ ‖toL2SlabCLM k l O (toH10 v)‖ + ‖ind_mem.toLp _‖ + ‖toL2SlabCLM k l O (u - toH10 w)‖ := by
        let a' : L2Slab k := (Lp.memLp (toL2SlabCLM k l O (toH10 v))).abs.toLp _
        let b' : L2Slab k := (Lp.memLp (ind_mem.toLp _)).abs.toLp _
        let c' : L2Slab k := (Lp.memLp (toL2SlabCLM k l O (u - toH10 w))).abs.toLp _
        have heq : rhs = a' + (b' + c') := by
          ext1
          filter_upwards [MemLp.coeFn_toLp hrhs_mem,
            Lp.coeFn_add a' (b' + c'), Lp.coeFn_add b' c',
            MemLp.coeFn_toLp (Lp.memLp (toL2SlabCLM k l O (toH10 v))).abs,
            MemLp.coeFn_toLp (Lp.memLp (ind_mem.toLp _)).abs,
            MemLp.coeFn_toLp (Lp.memLp (toL2SlabCLM k l O (u - toH10 w))).abs]
            with p h0 h1 h2 ha hb hc
          change (hrhs_mem.toLp _ : SlabPoint k → ℝ) p = ((a' + (b' + c') : L2Slab k) : SlabPoint k → ℝ) p
          rw [h0, h1, Pi.add_apply, h2, Pi.add_apply, ha, hb, hc]; rfl
        have hna : ‖a'‖ = ‖toL2SlabCLM k l O (toH10 v)‖ := by
          have hsq' : ‖a'‖ ^ 2 = ‖toL2SlabCLM k l O (toH10 v)‖ ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
            refine integral_congr_ae ?_
            filter_upwards [MemLp.coeFn_toLp (Lp.memLp (toL2SlabCLM k l O (toH10 v))).abs] with p hp
            rw [hp]; simp [RCLike.inner_apply, ← sq, sq_abs]
          nlinarith [norm_nonneg a', norm_nonneg (toL2SlabCLM k l O (toH10 v))]
        have hnb : ‖b'‖ = ‖ind_mem.toLp _‖ := by
          have hsq' : ‖b'‖ ^ 2 = ‖ind_mem.toLp _‖ ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
            refine integral_congr_ae ?_
            filter_upwards [MemLp.coeFn_toLp (Lp.memLp (ind_mem.toLp _)).abs] with p hp
            rw [hp]; simp [RCLike.inner_apply, ← sq, sq_abs]
          nlinarith [norm_nonneg b', norm_nonneg (ind_mem.toLp _)]
        have hnc : ‖c'‖ = ‖toL2SlabCLM k l O (u - toH10 w)‖ := by
          have hsq' : ‖c'‖ ^ 2 = ‖toL2SlabCLM k l O (u - toH10 w)‖ ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
            refine integral_congr_ae ?_
            filter_upwards [MemLp.coeFn_toLp (Lp.memLp (toL2SlabCLM k l O (u - toH10 w))).abs] with p hp
            rw [hp]; simp [RCLike.inner_apply, ← sq, sq_abs]
          nlinarith [norm_nonneg c', norm_nonneg (toL2SlabCLM k l O (u - toH10 w))]
        rw [heq]
        have htri1 : ‖a' + (b' + c')‖ ≤ ‖a'‖ + ‖b' + c'‖ := norm_add_le _ _
        have htri2 : ‖b' + c'‖ ≤ ‖b'‖ + ‖c'‖ := norm_add_le _ _
        linarith
      exact hle_rhs.trans hrhs_le
    have hind_norm : ‖ind_mem.toLp _‖ = δ * Real.sqrt (volume (tsupport w.toFun)).toReal := by
      have hsq : ‖ind_mem.toLp _‖ ^ 2 = (δ * Real.sqrt (volume (tsupport w.toFun)).toReal) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        have hae : (fun p => ⟪(ind_mem.toLp _ : SlabPoint k → ℝ) p, (ind_mem.toLp _ : SlabPoint k → ℝ) p⟫) =ᵐ[volume]
            (tsupport w.toFun).indicator (fun _ => δ ^ 2) := by
          filter_upwards [MemLp.coeFn_toLp ind_mem] with p hp
          rw [hp]; by_cases hmem : p ∈ tsupport w.toFun <;> simp [hmem, RCLike.inner_apply, sq]
        rw [integral_congr_ae hae, integral_indicator_const _ (isClosed_tsupport _).measurableSet,
          smul_eq_mul, Measure.real, mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg, mul_comm]
      nlinarith [norm_nonneg (ind_mem.toLp _), mul_nonneg hδ_pos.le (Real.sqrt_nonneg (volume (tsupport w.toFun)).toReal)]
    have hind_lt : ‖ind_mem.toLp _‖ < ‖hneg_mem.toLp negPart‖ / 4 := by
      rw [hind_norm]; dsimp only [δ]
      have hden : 0 < 4 * (Real.sqrt (volume (tsupport w.toFun)).toReal + 1) := by positivity
      calc ‖hneg_mem.toLp negPart‖ / (4 * (Real.sqrt (volume (tsupport w.toFun)).toReal + 1)) *
            Real.sqrt (volume (tsupport w.toFun)).toReal
          < ‖hneg_mem.toLp negPart‖ / (4 * (Real.sqrt (volume (tsupport w.toFun)).toReal + 1)) *
            (Real.sqrt (volume (tsupport w.toFun)).toReal + 1) :=
              mul_lt_mul_of_pos_left (by linarith) (div_pos hpos hden)
        _ = ‖hneg_mem.toLp negPart‖ / 4 := by field_simp
    have hsum_lt : ‖toL2SlabCLM k l O (toH10 v)‖ + ‖toL2SlabCLM k l O (u - toH10 w)‖ <
        ‖hneg_mem.toLp negPart‖ / 4 := by
      have h1 := (toL2SlabCLM_norm_le (toH10 v)).trans hv_norm
      have h2 := toL2SlabCLM_norm_le (u - toH10 w)
      have h3 : (2 + M) * ‖u - toH10 w‖ < (2 + M) * η :=
        mul_lt_mul_of_pos_left hw_norm (by linarith)
      have h4 : (2 + M) * η = ‖hneg_mem.toLp negPart‖ / 4 := by dsimp [η]; field_simp
      linarith
    linarith
  have hlp0 : hneg_mem.toLp negPart = 0 := norm_eq_zero.mp hnorm0
  filter_upwards [MemLp.coeFn_toLp hneg_mem, Lp.coeFn_zero ℝ 2 (volume : Measure (SlabPoint k))] with p hp h0
  rw [hlp0] at hp
  have hnp0 : negPart p = 0 := by rw [← hp, h0]; rfl
  have hle0 : -(toL2SlabCLM k l O u : SlabPoint k → ℝ) p ≤ 0 := by
    have := le_max_left (-(toL2SlabCLM k l O u : SlabPoint k → ℝ) p) 0
    simpa [negPart, hnp0] using this
  change 0 ≤ (toL2SlabCLM k l O u : SlabPoint k → ℝ) p
  linarith

/-- Iterated power of `S_{-M}` preserves a.e. nonnegativity. -/
private lemma resolventL2_neg_pow_nonneg_ae {k : ℕ} {l M : ℝ} (hl : 0 < l) (hM : 1 ≤ M)
    (O : Set (SlabPoint k)) (n : ℕ) (φ : L2Slab k) (hφ : 0 ≤ᵐ[volume] (φ : SlabPoint k → ℝ)) :
    0 ≤ᵐ[volume] (((resolventL2 hl (show -M < Real.pi ^ 2 / l ^ 2 by
      linarith [show (0 : ℝ) < Real.pi ^ 2 / l ^ 2 by positivity]) O) ^ n) φ : SlabPoint k → ℝ) := by
  induction n with
  | zero => simpa using hφ
  | succ k ih =>
    rw [pow_succ']
    exact resolventL2_neg_nonneg_ae hl hM O _ ih

/-- Neumann series expansion of `S_E` around `S_{-M}` when `|(M + E) * ‖S_{-M}‖| < 1`. -/
private lemma resolventL2_hasSum_neumann {k : ℕ} {E l M : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) (hM : 0 ≤ M) (hME : -M < E)
    (O : Set (SlabPoint k)) :
    let hEM : -M < Real.pi ^ 2 / l ^ 2 := by linarith [show (0 : ℝ) < Real.pi ^ 2 / l ^ 2 by positivity]
    let S := resolventL2 hl hEM O
    HasSum (fun n : ℕ => (M + E) ^ n • (S ^ (n + 1))) (resolventL2 hl hE O) := by
  intro hEM S
  set r : ℝ := (M + E) / (Real.pi ^ 2 / l ^ 2 + M)
  have hr_nn : 0 ≤ r := by dsimp [r]; exact div_nonneg (by linarith) (by positivity)
  have hr_lt : r < 1 := by
    dsimp [r]; rw [div_lt_one (by positivity)]; linarith
  have hS_norm : ‖S‖ ≤ 1 / (Real.pi ^ 2 / l ^ 2 + M) := resolventL2_neg_norm_le hl hM O
  have hA_norm : ‖(M + E) • S‖ ≤ r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < M + E)]
    calc (M + E) * ‖S‖ ≤ (M + E) * (1 / (Real.pi ^ 2 / l ^ 2 + M)) :=
          mul_le_mul_of_nonneg_left hS_norm (by linarith)
      _ = r := by dsimp [r]; ring
  have hnorm_pow_le : ∀ (A : L2Slab k →L[ℝ] L2Slab k) (n : ℕ), ‖A ^ n‖ ≤ ‖A‖ ^ n := fun A n => by
    induction n with
    | zero =>
      change ‖(1 : L2Slab k →L[ℝ] L2Slab k)‖ ≤ 1
      exact ContinuousLinearMap.norm_id_le
    | succ m ih =>
      rw [pow_succ, pow_succ]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg _))
  have hsmul_pow : ∀ (c : ℝ) (A : L2Slab k →L[ℝ] L2Slab k) (n : ℕ),
      c ^ n • (A ^ (n + 1)) = (c • A) ^ n * A := fun c A n => by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, pow_succ, pow_succ]
      refine ContinuousLinearMap.ext fun x => ?_
      have hx := congrArg (fun L : L2Slab k →L[ℝ] L2Slab k => L x) ih
      change (c ^ (m + 1)) • ((A ^ (m + 1)) (A x)) = (((c • A) ^ m) ((c • A) (A x)))
      change c ^ m • ((A ^ (m + 1)) x) = ((c • A) ^ m) (A x) at hx
      have hx' := congrArg (fun L : L2Slab k →L[ℝ] L2Slab k => L (A x)) ih
      change c ^ m • ((A ^ (m + 1)) (A x)) = ((c • A) ^ m) (A (A x)) at hx'
      have hsm : ((c • A) ^ m) ((c • A) (A x)) = c • ((c • A) ^ m) (A (A x)) :=
        map_smul ((c • A) ^ m) c (A (A x))
      rw [hsm, ← hx', smul_smul, pow_succ, mul_comm]
  have hres : (1 - (M + E) • S) * resolventL2 hl hE O = S := by
    have h := resolventL2_sub_eq hl hEM hE O
    have hME' : E - (-M) = M + E := by ring
    rw [hME'] at h
    refine ContinuousLinearMap.ext fun x => ?_
    have hx := congrArg (fun L : L2Slab k →L[ℝ] L2Slab k => L x) h
    change resolventL2 hl hE O x - S x = (M + E) • S (resolventL2 hl hE O x) at hx
    change resolventL2 hl hE O x - (M + E) • S (resolventL2 hl hE O x) = S x
    rw [sub_eq_iff_eq_add, add_comm, ← sub_eq_iff_eq_add]; exact hx
  have hpartial : ∀ N : ℕ,
      (∑ n ∈ Finset.range N, (M + E) ^ n • (S ^ (n + 1))) =
        resolventL2 hl hE O - ((M + E) • S) ^ N * resolventL2 hl hE O := by
    intro N
    induction N with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, hsmul_pow]
      have hstep : ((M + E) • S) ^ m * S =
          ((M + E) • S) ^ m * resolventL2 hl hE O -
          ((M + E) • S) ^ (m + 1) * resolventL2 hl hE O := by
        calc ((M + E) • S) ^ m * S
            = ((M + E) • S) ^ m * ((1 - (M + E) • S) * resolventL2 hl hE O) := by rw [hres]
          _ = ((M + E) • S) ^ m * (resolventL2 hl hE O - (M + E) • S * resolventL2 hl hE O) := by
                rw [sub_mul, one_mul]
          _ = ((M + E) • S) ^ m * resolventL2 hl hE O -
              ((M + E) • S) ^ m * ((M + E) • S * resolventL2 hl hE O) := by rw [mul_sub]
          _ = ((M + E) • S) ^ m * resolventL2 hl hE O -
              ((M + E) • S) ^ (m + 1) * resolventL2 hl hE O := by rw [← mul_assoc, ← pow_succ]
      rw [hstep]
      abel
  rw [hasSum_iff_tendsto_nat_of_summable_norm (by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      ((summable_geometric_of_lt_one hr_nn hr_lt).mul_left ‖S‖)
    rw [hsmul_pow]
    calc ‖((M + E) • S) ^ n * S‖ ≤ ‖((M + E) • S) ^ n‖ * ‖S‖ := norm_mul_le _ _
      _ ≤ ‖(M + E) • S‖ ^ n * ‖S‖ := mul_le_mul_of_nonneg_right (hnorm_pow_le _ n) (norm_nonneg _)
      _ ≤ r ^ n * ‖S‖ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hA_norm n) (norm_nonneg _)
      _ = ‖S‖ * r ^ n := mul_comm _ _)]
  simp_rw [hpartial]
  have hrem0 : Tendsto (fun N : ℕ => ((M + E) • S) ^ N * resolventL2 hl hE O) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_)
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt).mul_const ‖resolventL2 hl hE O‖)
    calc ‖((M + E) • S) ^ N * resolventL2 hl hE O‖
        ≤ ‖((M + E) • S) ^ N‖ * ‖resolventL2 hl hE O‖ := norm_mul_le _ _
      _ ≤ r ^ N * ‖resolventL2 hl hE O‖ := by
          gcongr
          exact (hnorm_pow_le _ N).trans (pow_le_pow_left₀ (norm_nonneg _) hA_norm N)
  simpa using tendsto_const_nhds.sub hrem0

/-- Integrability of `t^n e^{-c t}` on `Ioi 0` for `c > 0`. -/
private lemma integrableOn_pow_mul_exp_Ioi {c : ℝ} (hc : 0 < c) (n : ℕ) :
    IntegrableOn (fun t : ℝ => t ^ n * Real.exp (-c * t)) (Set.Ioi 0) := by
  have hhalf : 0 < c / 2 := half_pos hc
  have hlim : Tendsto (fun t : ℝ => ((c / 2) * t) ^ n * Real.exp (-((c / 2) * t))) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp (Tendsto.const_mul_atTop hhalf tendsto_id)
  obtain ⟨R₀, hR₀⟩ := Metric.tendsto_atTop.mp hlim 1 one_pos
  set R : ℝ := max R₀ 0
  have hR : ∀ t ≥ R, ((c / 2) * t) ^ n * Real.exp (-((c / 2) * t)) ≤ 1 := fun t ht => by
    have h1 := hR₀ t ((le_max_left R₀ 0).trans ht)
    have ht0 : 0 ≤ t := (le_max_right R₀ 0).trans ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg (mul_nonneg hhalf.le ht0) _) (Real.exp_pos _).le)] at h1
    exact h1.le
  set C : ℝ := (max R 1) ^ n + (2 / c) ^ n
  have hint_exp : IntegrableOn (fun t : ℝ => C * Real.exp (-(c / 2) * t)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith : -(c / 2) < 0) 0).const_mul C
  refine hint_exp.mono' ((continuous_pow n |>.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := ht
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg ht0.le n) (Real.exp_pos _).le)]
  have hexp_sp : Real.exp (-c * t) = Real.exp (-(c / 2) * t) * Real.exp (-(c / 2) * t) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp_sp]
  by_cases htr : t ≤ R
  · have h1 : t ^ n ≤ C := by
      have h2 : t ≤ max R 1 := htr.trans (le_max_left R 1)
      have h3 : t ^ n ≤ (max R 1) ^ n := pow_le_pow_left₀ ht0.le h2 n
      have h4 : 0 ≤ (2 / c) ^ n := by positivity
      dsimp [C]; linarith
    have h2 : Real.exp (-(c / 2) * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    calc t ^ n * (Real.exp (-(c / 2) * t) * Real.exp (-(c / 2) * t))
        ≤ C * (1 * Real.exp (-(c / 2) * t)) :=
          mul_le_mul h1 (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le) (by positivity) (by positivity)
      _ = C * Real.exp (-(c / 2) * t) := by ring
  · push Not at htr
    have h1 := hR t htr.le
    have h2 : t ^ n * Real.exp (-(c / 2) * t) ≤ (2 / c) ^ n := by
      have hpow : t ^ n = (2 / c) ^ n * ((c / 2) * t) ^ n := by
        rw [← mul_pow]; congr 1; field_simp [hc.ne']
      rw [hpow, mul_assoc]
      have hneg : -(c / 2) * t = -(c / 2 * t) := by ring
      rw [hneg]
      calc (2 / c) ^ n * (((c / 2) * t) ^ n * Real.exp (-(c / 2 * t)))
          ≤ (2 / c) ^ n * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (2 / c) ^ n := mul_one _
    have h3 : (2 / c) ^ n ≤ C := by dsimp [C]; linarith [pow_nonneg (show 0 ≤ max R 1 by positivity) n]
    calc t ^ n * (Real.exp (-(c / 2) * t) * Real.exp (-(c / 2) * t))
        = (t ^ n * Real.exp (-(c / 2) * t)) * Real.exp (-(c / 2) * t) := by ring
      _ ≤ C * Real.exp (-(c / 2) * t) := mul_le_mul_of_nonneg_right (h2.trans h3) (Real.exp_pos _).le

/-- Elementary gamma integral `∫_{t > 0} t^n e^{-c t} dt = n! / c^{n+1}` for `c > 0`. -/
private lemma integral_Ioi_pow_mul_exp {c : ℝ} (hc : 0 < c) (n : ℕ) :
    ∫ t in Set.Ioi (0 : ℝ), t ^ n * Real.exp (-c * t) = (n.factorial : ℝ) / c ^ (n + 1) := by
  induction n with
  | zero =>
    simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add, pow_one]
    let F0 : ℝ → ℝ := fun t => -(Real.exp (-c * t) / c)
    have hF0_d : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt F0 (Real.exp (-c * t)) t := fun t _ => by
      have hlin : HasDerivAt (fun x : ℝ => -c * x) (-c) t := by
        simpa using (hasDerivAt_id t).const_mul (-c)
      have h1 : HasDerivAt (fun x => Real.exp (-c * x)) (Real.exp (-c * t) * (-c)) t :=
        (Real.hasDerivAt_exp (-c * t)).comp t hlin
      have h2 := (h1.div_const c).neg
      convert h2 using 1; field_simp [hc.ne']
    have hF0_top : Tendsto F0 atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => Real.exp (-c * t)) atTop (𝓝 0) := by
        have h := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop hc tendsto_id))
        refine h.congr fun t => by simp [Function.comp_def, neg_mul]
      simpa [F0] using (h1.div_const c).neg
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hF0_d
      (integrableOn_exp_mul_Ioi (by linarith : -c < 0) 0) hF0_top
    simpa [F0, Real.exp_zero, one_div] using hftc
  | succ m ih =>
    let F : ℝ → ℝ := fun t => -(t ^ (m + 1) * Real.exp (-c * t) / c)
    have hF_deriv : ∀ t ∈ Set.Ici (0 : ℝ),
        HasDerivAt F (t ^ (m + 1) * Real.exp (-c * t) - (((m + 1 : ℕ) : ℝ) / c) * (t ^ m * Real.exp (-c * t))) t := by
      intro t _
      have h1 : HasDerivAt (fun x => x ^ (m + 1)) (((m + 1 : ℕ) : ℝ) * t ^ m) t := by
        simpa using hasDerivAt_pow (m + 1) t
      have hlin : HasDerivAt (fun x : ℝ => -c * x) (-c) t := by
        simpa using (hasDerivAt_id t).const_mul (-c)
      have h2 : HasDerivAt (fun x => Real.exp (-c * x)) (Real.exp (-c * t) * (-c)) t :=
        (Real.hasDerivAt_exp (-c * t)).comp t hlin
      have h3 := (h1.mul h2).div_const c |>.neg
      convert h3 using 1
      field_simp [hc.ne']
      ring
    have hInt_m : IntegrableOn (fun t : ℝ => t ^ m * Real.exp (-c * t)) (Set.Ioi 0) :=
      integrableOn_pow_mul_exp_Ioi hc m
    have hInt_m1 : IntegrableOn (fun t : ℝ => t ^ (m + 1) * Real.exp (-c * t)) (Set.Ioi 0) :=
      integrableOn_pow_mul_exp_Ioi hc (m + 1)
    have hF_top : Tendsto F atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => (c * t) ^ (m + 1) * Real.exp (-(c * t))) atTop (𝓝 0) :=
        (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (m + 1)).comp
          (Tendsto.const_mul_atTop hc tendsto_id)
      have h2 : Tendsto (fun t : ℝ => -(1 / c ^ (m + 2)) * ((c * t) ^ (m + 1) * Real.exp (-(c * t)))) atTop (𝓝 0) := by
        simpa using h1.const_mul (-(1 / c ^ (m + 2)))
      refine h2.congr' (Eventually.of_forall fun t => ?_)
      dsimp only [F]
      rw [mul_pow, neg_mul]
      field_simp [hc.ne']
      ring
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hF_deriv
      (hInt_m1.sub (hInt_m.const_mul _)) hF_top
    have hF0 : F 0 = 0 := by simp [F]
    rw [hF0, sub_zero, integral_sub hInt_m1 (hInt_m.const_mul _), integral_const_mul, ih] at hftc
    have heq : ∫ t in Set.Ioi (0 : ℝ), t ^ (m + 1) * Real.exp (-c * t) =
        (((m + 1 : ℕ) : ℝ) / c) * ((m.factorial : ℝ) / c ^ (m + 1)) := by linarith
    rw [heq, Nat.factorial_succ]
    push_cast
    rw [pow_succ, pow_succ]
    field_simp [hc.ne']
    ring

/-- Log-convexity of `E ↦ ⟪φₗ, S_E φ₀⟫` on `Iio (π² / l²)` for any nonnegative `φ₀, φₗ ∈ L²(ℝ × ℝ^k)`. -/
private lemma resolventL2_inner_isLogConvexOn {k : ℕ} {l : ℝ} (hl : 0 < l)
    (O : Set (SlabPoint k)) (φ₀ φₗ : L2Slab k)
    (hφ₀ : 0 ≤ᵐ[volume] (φ₀ : SlabPoint k → ℝ))
    (hφₗ : 0 ≤ᵐ[volume] (φₗ : SlabPoint k → ℝ)) :
    IsLogConvexOn (Set.Iio (Real.pi ^ 2 / l ^ 2))
      (fun E => if hE : E < Real.pi ^ 2 / l ^ 2 then ⟪φₗ, resolventL2 hl hE O φ₀⟫ else 0) := by
  intro E₀ hE₀ E₁ hE₁ θ hθ0 hθ1
  have hE₀' : E₀ < Real.pi ^ 2 / l ^ 2 := hE₀
  have hE₁' : E₁ < Real.pi ^ 2 / l ^ 2 := hE₁
  set Eθ := (1 - θ) * E₀ + θ * E₁
  have hEθ : Eθ < Real.pi ^ 2 / l ^ 2 := by
    have h1 : (1 - θ) * E₀ < (1 - θ) * (Real.pi ^ 2 / l ^ 2) :=
      mul_lt_mul_of_pos_left hE₀' (by linarith)
    have h2 : θ * E₁ < θ * (Real.pi ^ 2 / l ^ 2) :=
      mul_lt_mul_of_pos_left hE₁' hθ0
    dsimp [Eθ]; linarith
  simp only [hE₀', hE₁', hEθ, ↓reduceDIte]
  -- For large M, define G_M(E) = ∫_{t > 0} e^{E t} w_M(t) dt where w_M(t) ≥ 0
  have hlim_G : ∀ (E : ℝ) (hE : E < Real.pi ^ 2 / l ^ 2),
      ∃ M₀ ≥ (1 : ℝ),
        (∀ M ≥ M₀, 0 < M - E ∧ M * E / (M - E) < Real.pi ^ 2 / l ^ 2) ∧
        Tendsto (fun M : ℝ =>
          (M - E)⁻¹ * ⟪φₗ, φ₀⟫ +
            (M / (M - E)) ^ 2 *
              (if hEM : M * E / (M - E) < Real.pi ^ 2 / l ^ 2 then
                ⟪φₗ, resolventL2 hl hEM O φ₀⟫ else 0))
          atTop (𝓝 ⟪φₗ, resolventL2 hl hE O φ₀⟫) := by
    intro E hE
    set gap : ℝ := Real.pi ^ 2 / l ^ 2 - E
    have hgap : 0 < gap := sub_pos.mpr hE
    set M₀ : ℝ := max 2 (|E| + 1 + |E| * (Real.pi ^ 2 / l ^ 2) / gap + 1)
    have hM₀_ge : 1 ≤ M₀ := by dsimp [M₀]; linarith [le_max_left (2 : ℝ) (|E| + 1 + |E| * (Real.pi ^ 2 / l ^ 2) / gap + 1)]
    have hgood : ∀ M ≥ M₀, 0 < M - E ∧ M * E / (M - E) < Real.pi ^ 2 / l ^ 2 := fun M hM => by
      have hM_gt : |E| + 1 + |E| * (Real.pi ^ 2 / l ^ 2) / gap + 1 ≤ M :=
        (le_max_right _ _).trans hM
      have hterm_nn : 0 ≤ |E| * (Real.pi ^ 2 / l ^ 2) / gap := by positivity
      have hME_pos : 0 < M - E := by linarith [le_abs_self E]
      refine ⟨hME_pos, ?_⟩
      rw [div_lt_iff₀ hME_pos]
      have h1 : |E| * (Real.pi ^ 2 / l ^ 2) < gap * M := by
        have h2 : |E| * (Real.pi ^ 2 / l ^ 2) / gap < M := by linarith [abs_nonneg E]
        exact (div_lt_iff₀ hgap).mp h2 |>.trans_eq (mul_comm _ _)
      have h2 : E * (Real.pi ^ 2 / l ^ 2) ≤ |E| * (Real.pi ^ 2 / l ^ 2) :=
        mul_le_mul_of_nonneg_right (le_abs_self E) (by positivity)
      have hgap_eq : gap = Real.pi ^ 2 / l ^ 2 - E := rfl
      rw [hgap_eq] at h1
      have h3 : (Real.pi ^ 2 / l ^ 2 - E) * M = Real.pi ^ 2 / l ^ 2 * M - E * M := by ring
      have h4 : Real.pi ^ 2 / l ^ 2 * (M - E) = Real.pi ^ 2 / l ^ 2 * M - E * (Real.pi ^ 2 / l ^ 2) := by ring
      have h5 : M * E = E * M := mul_comm M E
      linarith
    refine ⟨M₀, hM₀_ge, hgood, ?_⟩
    -- Prove continuity of E' ↦ ⟪φₗ, S_{E'} φ₀⟫ at E using the resolvent identity!
    have hres_cont : Tendsto (fun M : ℝ =>
        if hEM : M * E / (M - E) < Real.pi ^ 2 / l ^ 2 then ⟪φₗ, resolventL2 hl hEM O φ₀⟫ else 0)
        atTop (𝓝 ⟪φₗ, resolventL2 hl hE O φ₀⟫) := by
      have hEM_lim : Tendsto (fun M : ℝ => M * E / (M - E)) atTop (𝓝 E) := by
        have hrew : ∀ᶠ M : ℝ in atTop, M * E / (M - E) = E / (1 - E * M⁻¹) := by
          filter_upwards [eventually_gt_atTop (|E| + 1)] with M hM
          have hM0 : M ≠ 0 := by linarith [abs_nonneg E]
          have hME0 : M - E ≠ 0 := by linarith [le_abs_self E]
          field_simp [hM0, hME0]
        refine Tendsto.congr' (EventuallyEq.symm hrew) ?_
        have hinv : Tendsto (fun M : ℝ => M⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
        have hden : Tendsto (fun M : ℝ => 1 - E * M⁻¹) atTop (𝓝 1) := by
          simpa using tendsto_const_nhds.sub (hinv.const_mul E)
        have hdiv := (tendsto_const_nhds (x := E)).div hden one_ne_zero
        simpa [Pi.div_def] using hdiv
      -- Bound ‖S_{E'} - S_E‖ ≤ |E' - E| * ‖S_E‖ * ‖S_{E'}‖ where ‖S_{E'}‖ is bounded near E!
      set δ₀ : ℝ := min 1 ((Real.pi ^ 2 / l ^ 2 - E) / 2)
      have hδ₀_pos : 0 < δ₀ := lt_min one_pos (by linarith)
      set E_hi : ℝ := E + δ₀
      have hE_hi : E_hi < Real.pi ^ 2 / l ^ 2 := by
        dsimp [E_hi]; linarith [min_le_right (1 : ℝ) ((Real.pi ^ 2 / l ^ 2 - E) / 2)]
      -- On E' ≤ E_hi, energyForm_E' ≥ energyForm_{E_hi} on u, so ‖S_{E'}‖ ≤ 1 / c_coer(E_hi)
      obtain ⟨c_hi, hc_hi_pos, hcoer_hi⟩ := SobolevSlab.energyForm_isCoercive (k := k) (O := O) hl hE_hi
      have hnorm_unif : ∀ (E' : ℝ) (hE' : E' < Real.pi ^ 2 / l ^ 2), E' ≤ E_hi →
          ‖resolventL2 hl hE' O‖ ≤ 1 / c_hi := fun E' hE' hle => by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ψ => ?_
        set u := resolventH10 hl hE' O ψ
        have hQ_ge : energyForm k E_hi l O u u ≤ energyForm k E' l O u u := by
          have hd := energyForm_sub_eq_inner_L2 O E' E_hi u u
          have hnn : 0 ≤ (E_hi - E') * ⟪toL2SlabCLM k l O u, toL2SlabCLM k l O u⟫ :=
            mul_nonneg (by linarith) (real_inner_self_nonneg)
          linarith
        have h1 : c_hi * ‖u‖ * ‖u‖ ≤ ‖u‖ * ‖ψ‖ := by
          have h2 := hcoer_hi u
          have h3 : energyForm k E' l O u u = ⟪toL2SlabCLM k l O u, ψ⟫ := resolventH10_spec hl hE' O ψ u
          have h4 : ⟪toL2SlabCLM k l O u, ψ⟫ ≤ ‖toL2SlabCLM k l O u‖ * ‖ψ‖ := real_inner_le_norm _ _
          have h5 : ‖toL2SlabCLM k l O u‖ ≤ ‖u‖ := toL2SlabCLM_norm_le u
          nlinarith [norm_nonneg ψ]
        have hu_le : ‖u‖ ≤ (1 / c_hi) * ‖ψ‖ := by
          by_cases hu0 : ‖u‖ = 0
          · rw [hu0]; positivity
          · have hup : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0)
            have : c_hi * ‖u‖ ≤ ‖ψ‖ := by nlinarith
            rw [one_div_mul_eq_div, le_div_iff₀' hc_hi_pos]; exact this
        exact (toL2SlabCLM_norm_le u).trans hu_le
      rw [Metric.tendsto_atTop]
      intro ε hε
      set K : ℝ := ‖φₗ‖ * ‖φ₀‖ * ‖resolventL2 hl hE O‖ * (1 / c_hi) + 1
      have hK_pos : 0 < K := by positivity
      have hev1 : ∀ᶠ M : ℝ in atTop, M * E / (M - E) < Real.pi ^ 2 / l ^ 2 :=
        eventually_atTop.mpr ⟨M₀, fun M hM => (hgood M hM).2⟩
      have hev2 : ∀ᶠ M : ℝ in atTop, |M * E / (M - E) - E| < min δ₀ (ε / K) := by
        have := Metric.tendsto_atTop.mp hEM_lim (min δ₀ (ε / K)) (lt_min hδ₀_pos (by positivity))
        obtain ⟨M₁, hM₁⟩ := this
        exact eventually_atTop.mpr ⟨M₁, fun M hM => by simpa [Real.dist_eq] using hM₁ M hM⟩
      obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp (hev1.and hev2)
      refine ⟨M₂, fun M hM => ?_⟩
      obtain ⟨hEM_lt, hdist⟩ := hM₂ M hM
      rw [dif_pos hEM_lt, Real.dist_eq, ← inner_sub_right]
      have hsub := resolventL2_sub_eq hl hE hEM_lt O
      have hle_hi : M * E / (M - E) ≤ E_hi := by
        have := (abs_lt.mp (lt_of_lt_of_le hdist (min_le_left _ _))).2
        dsimp [E_hi]; linarith
      have hSn := hnorm_unif _ hEM_lt hle_hi
      calc |⟪φₗ, resolventL2 hl hEM_lt O φ₀ - resolventL2 hl hE O φ₀⟫|
          ≤ ‖φₗ‖ * ‖(resolventL2 hl hEM_lt O - resolventL2 hl hE O) φ₀‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖φₗ‖ * (‖resolventL2 hl hEM_lt O - resolventL2 hl hE O‖ * ‖φ₀‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ ‖φₗ‖ * ((|M * E / (M - E) - E| * (‖resolventL2 hl hE O‖ * (1 / c_hi))) * ‖φ₀‖) := by
            rw [hsub, norm_smul, Real.norm_eq_abs]
            have hcmp : ‖(resolventL2 hl hE O).comp (resolventL2 hl hEM_lt O)‖ ≤
                ‖resolventL2 hl hE O‖ * (1 / c_hi) :=
              (ContinuousLinearMap.opNorm_comp_le _ _).trans
                (mul_le_mul_of_nonneg_left hSn (norm_nonneg _))
            gcongr
        _ = (‖φₗ‖ * ‖φ₀‖ * ‖resolventL2 hl hE O‖ * (1 / c_hi)) * |M * E / (M - E) - E| := by ring
        _ ≤ K * |M * E / (M - E) - E| := by
            gcongr; dsimp [K]; linarith
        _ < K * (ε / K) := mul_lt_mul_of_pos_left (lt_of_lt_of_le hdist (min_le_right _ _)) hK_pos
        _ = ε := mul_div_cancel₀ ε hK_pos.ne'
    have h1 : Tendsto (fun M : ℝ => (M - E)⁻¹ * ⟪φₗ, φ₀⟫) atTop (𝓝 0) := by
      have hME : Tendsto (fun M : ℝ => M - E) atTop atTop :=
        tendsto_atTop_add_const_right atTop (-E) tendsto_id
      simpa using (tendsto_inv_atTop_zero.comp hME).mul_const ⟪φₗ, φ₀⟫
    have h2 : Tendsto (fun M : ℝ => (M / (M - E)) ^ 2) atTop (𝓝 1) := by
      have hrew : ∀ᶠ M : ℝ in atTop, M / (M - E) = 1 / (1 - E * M⁻¹) := by
        filter_upwards [eventually_gt_atTop (|E| + 1)] with M hM
        have hM0 : M ≠ 0 := by linarith [abs_nonneg E]
        have hME0 : M - E ≠ 0 := by linarith [le_abs_self E]
        field_simp [hM0, hME0]
      have hq : Tendsto (fun M : ℝ => M / (M - E)) atTop (𝓝 1) := by
        refine Tendsto.congr' (EventuallyEq.symm hrew) ?_
        have hden : Tendsto (fun M : ℝ => 1 - E * M⁻¹) atTop (𝓝 1) := by
          simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.const_mul E)
        have hdiv := (tendsto_const_nhds (x := (1 : ℝ))).div hden one_ne_zero
        simpa [Pi.div_def] using hdiv
      simpa using hq.pow 2
    simpa using h1.add (h2.mul hres_cont)
  obtain ⟨M₀0, hM₀0_ge, hgood0, hlim0⟩ := hlim_G E₀ hE₀
  obtain ⟨M₀1, hM₀1_ge, hgood1, hlim1⟩ := hlim_G E₁ hE₁
  obtain ⟨M₀θ, hM₀θ_ge, hgoodθ, hlimθ⟩ := hlim_G Eθ hEθ
  -- Prove for every sufficiently large M that the Yosida Laplace transform G_M satisfies Hölder!
  let G (M E : ℝ) : ℝ :=
    (M - E)⁻¹ * ⟪φₗ, φ₀⟫ +
      (M / (M - E)) ^ 2 *
        (if hEM : M * E / (M - E) < Real.pi ^ 2 / l ^ 2 then ⟪φₗ, resolventL2 hl hEM O φ₀⟫ else 0)
  have hG_holder : ∀ᶠ M : ℝ in atTop,
      G M Eθ ≤ (G M E₀) ^ (1 - θ) * (G M E₁) ^ θ := by
    set M_big : ℝ := max (max M₀0 M₀1) (max M₀θ (max 1 (max (-E₀) (-E₁) + 1)))
    filter_upwards [eventually_ge_atTop M_big] with M hM
    have hM1 : 1 ≤ M :=
      (le_trans (le_trans (le_max_left (1 : ℝ) _) (le_max_right _ _)) (le_max_right _ _)).trans hM
    have hM0 : M₀0 ≤ M := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hM
    have hM1' : M₀1 ≤ M := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hM
    have hMθ : M₀θ ≤ M := (le_trans (le_max_left _ _) (le_max_right _ _)).trans hM
    have hEM : -M < Real.pi ^ 2 / l ^ 2 := by
      linarith [show (0 : ℝ) < Real.pi ^ 2 / l ^ 2 by positivity]
    let S := resolventL2 hl hEM O
    let a : ℕ → ℝ := fun n => ⟪φₗ, (S ^ n) φ₀⟫
    have ha_nn : ∀ n, 0 ≤ a n := fun n => by
      dsimp only [a]; rw [L2.inner_def]
      refine integral_nonneg_of_ae ?_
      filter_upwards [hφₗ, resolventL2_neg_pow_nonneg_ae hl hM1 O n φ₀ hφ₀] with p hp1 hp2
      rw [RCLike.inner_apply, conj_trivial]; exact mul_nonneg hp2 hp1
    -- For each E ∈ {E₀, E₁, Eθ}, identify G M E = ∫_{t > 0} e^{E t} w_M(t) dt!
    let w : ℝ → ℝ := fun t => Real.exp (-M * t) * ∑' n : ℕ, ((t * M ^ 2) ^ n / (n.factorial : ℝ)) * a n
    have hG_eq_int : ∀ (E : ℝ) (hE_lt : 0 < M - E) (hEM_lt : M * E / (M - E) < Real.pi ^ 2 / l ^ 2),
        IntegrableOn (fun t : ℝ => Real.exp (E * t) * w t) (Set.Ioi 0) ∧
        G M E = ∫ t in Set.Ioi (0 : ℝ), Real.exp (E * t) * w t := by
      intro E hME_pos hEM_lt
      set E' : ℝ := M * E / (M - E)
      have hME'_gt : -M < E' := by
        dsimp [E']; rw [lt_div_iff₀ hME_pos]; nlinarith
      have hME'_eq : M + E' = M ^ 2 / (M - E) := by
        dsimp [E']; field_simp [hME_pos.ne']; ring
      -- By Neumann series at E': ∑' n, (M + E')^n a_{n+1} = ⟪φₗ, S_{E'} φ₀⟫
      have hneum := resolventL2_hasSum_neumann hl hEM_lt (by linarith : (0 : ℝ) ≤ M) hME'_gt O
      have hinner_hasSum : HasSum (fun n : ℕ => (M + E') ^ n * a (n + 1))
          ⟪φₗ, resolventL2 hl hEM_lt O φ₀⟫ := by
        have h1 := ((innerSL ℝ φₗ).comp (ContinuousLinearMap.apply ℝ (L2Slab k) φ₀)).hasSum hneum
        refine h1.congr_fun fun n => ?_
        symm
        change ⟪φₗ, (M + E') ^ n • ((S ^ (n + 1)) φ₀)⟫ = (M + E') ^ n * ⟪φₗ, (S ^ (n + 1)) φ₀⟫
        exact real_inner_smul_right _ _ _
      -- Therefore ∑' n, (M^2 / (M - E))^n * (M - E)⁻¹ * a n = G M E!
      have hG_sum : HasSum (fun n : ℕ => (M - E)⁻¹ * (M ^ 2 / (M - E)) ^ n * a n) (G M E) := by
        have htail : HasSum (fun n : ℕ => (M - E)⁻¹ * (M ^ 2 / (M - E)) ^ (n + 1) * a (n + 1))
            ((M / (M - E)) ^ 2 * ⟪φₗ, resolventL2 hl hEM_lt O φ₀⟫) := by
          have h2 := hinner_hasSum.mul_left ((M / (M - E)) ^ 2)
          refine h2.congr_fun fun n => ?_
          rw [hME'_eq, pow_succ]
          field_simp [hME_pos.ne']
        have hG_sub : G M E - ∑ i ∈ Finset.range 1, (M - E)⁻¹ * (M ^ 2 / (M - E)) ^ i * a i =
            (M / (M - E)) ^ 2 * ⟪φₗ, resolventL2 hl hEM_lt O φ₀⟫ := by
          have hEM_lt' : M * E / (M - E) < Real.pi ^ 2 / l ^ 2 := hEM_lt
          simp only [Finset.sum_range_one, pow_zero, mul_one, G, hEM_lt', ↓reduceDIte, a]
          change (M - E)⁻¹ * ⟪φₗ, φ₀⟫ + (M / (M - E)) ^ 2 * ⟪φₗ, resolventL2 hl hEM_lt' O φ₀⟫ -
            (M - E)⁻¹ * ⟪φₗ, φ₀⟫ = _
          ring
        exact (hasSum_nat_add_iff' 1 (f := fun n : ℕ => (M - E)⁻¹ * (M ^ 2 / (M - E)) ^ n * a n)
          (g := G M E)).mp (by rwa [hG_sub])
      -- Use lintegral_tsum (Tonelli for nonnegative terms) to compute ∫_{Ioi 0} e^{E t} w(t) dt!
      have ha_bd : ∀ n, a n ≤ ‖φₗ‖ * ‖φ₀‖ * ‖S‖ ^ n := fun n => by
        have hSpow : ‖S ^ n‖ ≤ ‖S‖ ^ n := by
          induction n with
          | zero => change ‖(1 : L2Slab k →L[ℝ] L2Slab k)‖ ≤ 1; exact ContinuousLinearMap.norm_id_le
          | succ m ih => rw [pow_succ, pow_succ]; exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg _))
        calc a n ≤ ‖φₗ‖ * ‖(S ^ n) φ₀‖ := real_inner_le_norm _ _
          _ ≤ ‖φₗ‖ * (‖S ^ n‖ * ‖φ₀‖) := mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
          _ ≤ ‖φₗ‖ * (‖S‖ ^ n * ‖φ₀‖) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hSpow (norm_nonneg _)) (norm_nonneg _)
          _ = ‖φₗ‖ * ‖φ₀‖ * ‖S‖ ^ n := by ring
      have hw_summ : ∀ t ≥ 0, Summable (fun n : ℕ => ((t * M ^ 2) ^ n / (n.factorial : ℝ)) * a n) := fun t ht => by
        refine Summable.of_nonneg_of_le (fun n => mul_nonneg (by positivity) (ha_nn n))
          (fun n => mul_le_mul_of_nonneg_left (ha_bd n) (by positivity)) ?_
        have hexp := (Real.summable_pow_div_factorial (t * M ^ 2 * ‖S‖)).mul_left (‖φₗ‖ * ‖φ₀‖)
        refine hexp.congr fun n => ?_; rw [mul_pow]; ring
      have hterm_eq : ∀ n : ℕ,
          ∫⁻ t in Set.Ioi (0 : ℝ),
            ENNReal.ofReal (Real.exp (-(M - E) * t) * (((t * M ^ 2) ^ n / (n.factorial : ℝ)) * a n)) =
          ENNReal.ofReal ((M - E)⁻¹ * (M ^ 2 / (M - E)) ^ n * a n) := fun n => by
        have hf_pow_eq : (fun t : ℝ => (Real.exp (-(M - E) * t)) * (((t * M ^ 2) ^ n / (n.factorial : ℝ)) * a n)) =
            (fun t : ℝ => ((M ^ 2) ^ n / (n.factorial : ℝ) * a n) * (t ^ n * Real.exp (-(M - E) * t))) := by
          ext t; rw [mul_pow]; ring
        have hint : IntegrableOn (fun t : ℝ =>
            Real.exp (-(M - E) * t) * (((t * M ^ 2) ^ n / (n.factorial : ℝ)) * a n)) (Set.Ioi 0) := by
          rw [hf_pow_eq]
          exact (integrableOn_pow_mul_exp_Ioi hME_pos n).const_mul ((M ^ 2) ^ n / (n.factorial : ℝ) * a n)
        rw [← ofReal_integral_eq_lintegral_ofReal hint
          (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
            mul_nonneg (Real.exp_pos _).le (mul_nonneg
              (div_nonneg (pow_nonneg (mul_nonneg ht.le (sq_nonneg M)) _) (Nat.cast_nonneg _)) (ha_nn n)))]
        congr 1
        have hrew : (fun t : ℝ => Real.exp (-(M - E) * t) * (((t * M ^ 2) ^ n / (n.factorial : ℝ)) * a n)) =
            fun t => ((M ^ 2) ^ n / (n.factorial : ℝ) * a n) * (t ^ n * Real.exp (-(M - E) * t)) := by
          ext t; rw [mul_pow]; ring
        rw [hrew, integral_const_mul, integral_Ioi_pow_mul_exp hME_pos n]
        have hf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        rw [pow_succ, div_pow]
        field_simp [hME_pos.ne', hf]
        ring
      have hmeas_term : ∀ n : ℕ, Measurable (fun t : ℝ =>
          ENNReal.ofReal (Real.exp (-(M - E) * t) * (((t * M ^ 2) ^ n / (n.factorial : ℝ)) * a n))) := fun n => by
        fun_prop
      have hlint : ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (E * t) * w t) =
          ENNReal.ofReal (G M E) := by
        have hpt : ∀ t ∈ Set.Ioi (0 : ℝ),
            ENNReal.ofReal (Real.exp (E * t) * w t) =
            ∑' n : ℕ, ENNReal.ofReal (Real.exp (-(M - E) * t) * (((t * M ^ 2) ^ n / (n.factorial : ℝ)) * a n)) := fun t ht => by
          have hexp : Real.exp (E * t) * Real.exp (-M * t) = Real.exp (-(M - E) * t) := by
            rw [← Real.exp_add]; congr 1; ring
          have h1 : Real.exp (E * t) * w t =
              ∑' n : ℕ, Real.exp (-(M - E) * t) * (((t * M ^ 2) ^ n / (n.factorial : ℝ)) * a n) := by
            dsimp only [w]
            rw [← mul_assoc, hexp, ← tsum_mul_left]
          rw [h1, ENNReal.ofReal_tsum_of_nonneg
            (fun n => mul_nonneg (Real.exp_pos _).le (mul_nonneg
              (div_nonneg (pow_nonneg (mul_nonneg ht.le (sq_nonneg M)) _) (Nat.cast_nonneg _)) (ha_nn n)))
            ((hw_summ t ht.le).mul_left _)]
        rw [setLIntegral_congr_fun measurableSet_Ioi hpt,
          lintegral_tsum (fun n => (hmeas_term n).aemeasurable)]
        simp_rw [hterm_eq]
        rw [← ENNReal.ofReal_tsum_of_nonneg
          (fun n => mul_nonneg (mul_nonneg (inv_nonneg.mpr hME_pos.le) (by positivity)) (ha_nn n))
          hG_sum.summable, hG_sum.tsum_eq]
      have hw_meas : AEStronglyMeasurable (fun t : ℝ => Real.exp (E * t) * w t) (volume.restrict (Set.Ioi 0)) := by
        have hmeas_sum : Measurable (fun t : ℝ => ∑' n : ℕ, ((t * M ^ 2) ^ n / (n.factorial : ℝ)) * a n) :=
          measurable_of_tendsto_metrizable (f := fun N t =>
            ∑ n ∈ Finset.range N, ((t * M ^ 2) ^ n / (n.factorial : ℝ)) * a n)
            (fun N => Finset.measurable_sum _ fun n _ => by fun_prop)
            (tendsto_pi_nhds.mpr fun t => by
              by_cases ht : 0 ≤ t
              · exact (hw_summ t ht).hasSum.tendsto_sum_nat
              · have habs : Summable (fun n : ℕ => ((|t| * M ^ 2) ^ n / (n.factorial : ℝ)) * a n) :=
                  hw_summ |t| (abs_nonneg t)
                have hs : Summable (fun n : ℕ => ((t * M ^ 2) ^ n / (n.factorial : ℝ)) * a n) :=
                  Summable.of_norm_bounded habs fun n => by
                    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_mul, abs_of_nonneg (sq_nonneg M),
                      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n.factorial), abs_of_nonneg (ha_nn n)]
                exact hs.hasSum.tendsto_sum_nat)
        exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.mul
          ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.mul hmeas_sum)).aestronglyMeasurable
      have hw_nn : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ Real.exp (E * t) * w t := fun t ht =>
        mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le
          (tsum_nonneg fun n => mul_nonneg (div_nonneg (pow_nonneg (mul_nonneg ht.le (sq_nonneg M)) _) (Nat.cast_nonneg _)) (ha_nn n)))
      have hint : IntegrableOn (fun t : ℝ => Real.exp (E * t) * w t) (Set.Ioi 0) := by
        refine ⟨hw_meas, ?_⟩
        rw [hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem measurableSet_Ioi hw_nn), hlint]
        exact ENNReal.ofReal_lt_top
      refine ⟨hint, ?_⟩
      have hG_nn : 0 ≤ G M E := by
        rw [← hG_sum.tsum_eq]
        exact tsum_nonneg fun n => mul_nonneg (mul_nonneg (inv_nonneg.mpr hME_pos.le) (by positivity)) (ha_nn n)
      have hof := ofReal_integral_eq_lintegral_ofReal hint
        (ae_restrict_of_forall_mem measurableSet_Ioi hw_nn)
      rw [hlint] at hof
      exact (ENNReal.ofReal_eq_ofReal_iff hG_nn
        (setIntegral_nonneg measurableSet_Ioi hw_nn)).mp hof.symm
    obtain ⟨hI0, hG0⟩ := hG_eq_int E₀ (hgood0 M hM0).1 (hgood0 M hM0).2
    obtain ⟨hI1, hG1⟩ := hG_eq_int E₁ (hgood1 M hM1').1 (hgood1 M hM1').2
    obtain ⟨hIθ, hGθ⟩ := hG_eq_int Eθ (hgoodθ M hMθ).1 (hgoodθ M hMθ).2
    rw [hGθ, hG0, hG1]
    -- Apply Hölder's inequality on Set.Ioi 0!
    let p : ℝ := 1 / (1 - θ)
    let q : ℝ := 1 / θ
    have hpq : p.HolderConjugate q := by
      rw [Real.holderConjugate_iff]
      exact ⟨(lt_div_iff₀ (by linarith)).mpr (by linarith), by simp [p, q]⟩
    have hw_nn' : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ w t := fun t ht =>
      mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun n => mul_nonneg
        (div_nonneg (pow_nonneg (mul_nonneg ht.le (sq_nonneg M)) _) (Nat.cast_nonneg _)) (ha_nn n))
    let f : ℝ → ℝ := fun t => (Real.exp (E₀ * t) * w t) ^ (1 - θ)
    let g : ℝ → ℝ := fun t => (Real.exp (E₁ * t) * w t) ^ θ
    have hfg : ∀ t ∈ Set.Ioi (0 : ℝ), Real.exp (Eθ * t) * w t = f t * g t := fun t ht => by
      dsimp only [f, g, Eθ]
      rw [Real.mul_rpow (Real.exp_pos _).le (hw_nn' t ht),
        Real.mul_rpow (Real.exp_pos _).le (hw_nn' t ht),
        ← Real.exp_mul, ← Real.exp_mul]
      have hw_sp : (w t) ^ (1 - θ) * (w t) ^ θ = w t := by
        rcases eq_or_lt_of_le (hw_nn' t ht) with h0 | hp
        · rw [← h0, Real.zero_rpow (by linarith), zero_mul]
        · rw [← Real.rpow_add hp, sub_add_cancel, Real.rpow_one]
      calc Real.exp (((1 - θ) * E₀ + θ * E₁) * t) * w t
          = (Real.exp (E₀ * t * (1 - θ)) * Real.exp (E₁ * t * θ)) * ((w t) ^ (1 - θ) * (w t) ^ θ) := by
            rw [← Real.exp_add, hw_sp]; congr 2; ring
        _ = Real.exp (E₀ * t * (1 - θ)) * w t ^ (1 - θ) * (Real.exp (E₁ * t * θ) * w t ^ θ) := by ring
    have hf_mem : MemLp f (ENNReal.ofReal p) (volume.restrict (Set.Ioi 0)) := by
      have hp_pos : 0 < p := by dsimp [p]; positivity
      have hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Ioi 0)) :=
        ((Real.continuous_rpow_const (by linarith : (0 : ℝ) ≤ 1 - θ)).measurable.comp_aemeasurable
          hI0.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
      rw [memLp_iff_eLpNorm_of_ne_zero (ENNReal.ofReal_ne_zero_iff.mpr hp_pos)]
      rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_ne_zero_iff.mpr hp_pos)
        ENNReal.ofReal_ne_top hf_meas]
      rw [ENNReal.toReal_ofReal hp_pos.le]
      have hcongr : ∫⁻ t in Set.Ioi (0 : ℝ), ‖f t‖ₑ ^ p =
          ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (E₀ * t) * w t) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        have hnn : 0 ≤ Real.exp (E₀ * t) * w t := mul_nonneg (Real.exp_pos _).le (hw_nn' t ht)
        rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg hnn _),
          ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hnn _) hp_pos.le,
          ← Real.rpow_mul hnn]
        have hmul1 : (1 - θ) * p = 1 := by dsimp [p]; field_simp [show (1 - θ) ≠ 0 by linarith]
        rw [hmul1, Real.rpow_one]
      rw [hcongr]
      exact (hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
        mul_nonneg (Real.exp_pos _).le (hw_nn' t ht))).mp hI0.hasFiniteIntegral
    have hg_mem : MemLp g (ENNReal.ofReal q) (volume.restrict (Set.Ioi 0)) := by
      have hq_pos : 0 < q := by dsimp [q]; positivity
      have hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Ioi 0)) :=
        ((Real.continuous_rpow_const hθ0.le).measurable.comp_aemeasurable
          hI1.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
      rw [memLp_iff_eLpNorm_of_ne_zero (ENNReal.ofReal_ne_zero_iff.mpr hq_pos)]
      rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_ne_zero_iff.mpr hq_pos)
        ENNReal.ofReal_ne_top hg_meas]
      rw [ENNReal.toReal_ofReal hq_pos.le]
      have hcongr : ∫⁻ t in Set.Ioi (0 : ℝ), ‖g t‖ₑ ^ q =
          ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (E₁ * t) * w t) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
        have hnn : 0 ≤ Real.exp (E₁ * t) * w t := mul_nonneg (Real.exp_pos _).le (hw_nn' t ht)
        rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg hnn _),
          ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hnn _) hq_pos.le,
          ← Real.rpow_mul hnn]
        have hmul1 : θ * q = 1 := by dsimp [q]; field_simp [hθ0.ne']
        rw [hmul1, Real.rpow_one]
      rw [hcongr]
      exact (hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
        mul_nonneg (Real.exp_pos _).le (hw_nn' t ht))).mp hI1.hasFiniteIntegral
    have hholder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hpq
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
        Real.rpow_nonneg (mul_nonneg (Real.exp_pos _).le (hw_nn' t ht)) _)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
        Real.rpow_nonneg (mul_nonneg (Real.exp_pos _).le (hw_nn' t ht)) _)
      hf_mem hg_mem
    have hf_pow : ∫ t in Set.Ioi (0 : ℝ), f t ^ p = ∫ t in Set.Ioi (0 : ℝ), Real.exp (E₀ * t) * w t := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      dsimp only [f, p]
      rw [← Real.rpow_mul (mul_nonneg (Real.exp_pos _).le (hw_nn' t ht)),
        mul_one_div_cancel (by linarith), Real.rpow_one]
    have hg_pow : ∫ t in Set.Ioi (0 : ℝ), g t ^ q = ∫ t in Set.Ioi (0 : ℝ), Real.exp (E₁ * t) * w t := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      dsimp only [g, q]
      rw [← Real.rpow_mul (mul_nonneg (Real.exp_pos _).le (hw_nn' t ht)),
        mul_one_div_cancel hθ0.ne', Real.rpow_one]
    rw [setIntegral_congr_fun measurableSet_Ioi hfg]
    have h1p : 1 / p = 1 - θ := by dsimp [p]; field_simp
    have h1q : 1 / q = θ := by dsimp [q]; field_simp
    have hholder' : ∫ t in Set.Ioi (0 : ℝ), f t * g t ≤
        (∫ t in Set.Ioi (0 : ℝ), f t ^ p) ^ (1 / p) * (∫ t in Set.Ioi (0 : ℝ), g t ^ q) ^ (1 / q) := hholder
    rw [hf_pow, hg_pow, h1p, h1q] at hholder'
    exact hholder'
  -- Pass to the limit M → ∞
  have hlimθ' : Tendsto (fun M : ℝ => G M Eθ) atTop (𝓝 ⟪φₗ, resolventL2 hl hEθ O φ₀⟫) := hlimθ
  have hlim0' : Tendsto (fun M : ℝ => G M E₀) atTop (𝓝 ⟪φₗ, resolventL2 hl hE₀ O φ₀⟫) := hlim0
  have hlim1' : Tendsto (fun M : ℝ => G M E₁) atTop (𝓝 ⟪φₗ, resolventL2 hl hE₁ O φ₀⟫) := hlim1
  have hrhs_lim : Tendsto (fun M : ℝ => (G M E₀) ^ (1 - θ) * (G M E₁) ^ θ) atTop
      (𝓝 ((⟪φₗ, resolventL2 hl hE₀ O φ₀⟫) ^ (1 - θ) * (⟪φₗ, resolventL2 hl hE₁ O φ₀⟫) ^ θ)) :=
    (hlim0'.rpow_const (p := 1 - θ) (Or.inr (by linarith))).mul (hlim1'.rpow_const (p := θ) (Or.inr hθ0.le))
  have hgoal := le_of_tendsto_of_tendsto hlimθ' hrhs_lim hG_holder
  exact hgoal

private lemma exists_endLifting_nonneg_top {k : ℕ} {l : ℝ} (hl : 0 < l)
    {O : Set (SlabPoint k)} (hO : IsOpen O)
    (g : TestFnPlane k (sectionAt O l)) (hg : ∀ y, 0 ≤ g.toFun y) :
    ∃ η : SlabPoint k → ℝ, IsEndLifting k l O l g.toFun η ∧ ∀ p, 0 ≤ η p := by
  let g' : TestFnPlane k (sectionAt (reflectSlab l O) 0) :=
    ⟨g.toFun, g.contDiff, g.hasCompactSupport, fun y hy => by
      simpa [sectionAt, reflectSlab] using g.tsupport_subset hy⟩
  have hOr : IsOpen (reflectSlab l O) :=
    hO.preimage ((continuous_const.sub continuous_fst).prodMk continuous_snd)
  obtain ⟨η', hη', hη'_nn⟩ := exists_endLifting_nonneg hl hOr g' hg
  refine ⟨fun p => η' (l - p.1, p.2), ?_, fun p => hη'_nn _⟩
  have hrefl := LiftingAndSymmetry.isEndLifting_reflect_zero hη'
  have hrr : reflectSlab l (reflectSlab l O) = O := by ext ⟨t, y⟩; simp [reflectSlab]
  rw [hrr] at hrefl
  exact hrefl

/-- Energy monotonicity of `endPairing` on nonnegative smooth end data:
`F(E₂) - F(E₁) = (E₂ - E₁) ⟨wₗ(E₁), w₀(E₂)⟩_{L²} ≥ 0`. -/
private lemma endPairing_energy_mono {k : ℕ} {l E₁ E₂ : ℝ} (hl : 0 < l)
    (hE₁ : E₁ < Real.pi ^ 2 / l ^ 2) (hE₂ : E₂ < Real.pi ^ 2 / l ^ 2) (h12 : E₁ ≤ E₂)
    {O : Set (SlabPoint k)} (hO : IsBoundedOpenSlab k l O)
    (f : TestFnPlane k (sectionAt O 0)) (g : TestFnPlane k (sectionAt O l))
    (hf : ∀ y, 0 ≤ f.toFun y) (hg : ∀ y, 0 ≤ g.toFun y) :
    endPairing hl hE₁ hO.1 f g ≤ endPairing hl hE₂ hO.1 f g := by
  obtain ⟨η₀, hη₀, hη₀_nn⟩ := exists_endLifting_nonneg hl hO.1 f hf
  obtain ⟨ηₗ, hηₗ, hηₗ_nn⟩ := exists_endLifting_nonneg_top hl hO.1 g hg
  let u₀₁ := SobolevTrace.dirichletCorrOf hl hE₁ ⟨η₀, hη₀.1, hη₀.2.1, hη₀.2.2.1⟩
  let u₀₂ := SobolevTrace.dirichletCorrOf hl hE₂ ⟨η₀, hη₀.1, hη₀.2.1, hη₀.2.2.1⟩
  let uₗ₁ := SobolevTrace.dirichletCorrOf hl hE₁ ⟨ηₗ, hηₗ.1, hηₗ.2.1, hηₗ.2.2.1⟩
  let uₗ₂ := SobolevTrace.dirichletCorrOf hl hE₂ ⟨ηₗ, hηₗ.1, hηₗ.2.1, hηₗ.2.2.1⟩
  have hu₀₁ : IsDirichletCorrection k E₁ l O η₀ u₀₁ :=
    SobolevTrace.dirichletCorrOf_spec hl hE₁ ⟨η₀, hη₀.1, hη₀.2.1, hη₀.2.2.1⟩
  have hu₀₂ : IsDirichletCorrection k E₂ l O η₀ u₀₂ :=
    SobolevTrace.dirichletCorrOf_spec hl hE₂ ⟨η₀, hη₀.1, hη₀.2.1, hη₀.2.2.1⟩
  have huₗ₁ : IsDirichletCorrection k E₁ l O ηₗ uₗ₁ :=
    SobolevTrace.dirichletCorrOf_spec hl hE₁ ⟨ηₗ, hηₗ.1, hηₗ.2.1, hηₗ.2.2.1⟩
  have huₗ₂ : IsDirichletCorrection k E₂ l O ηₗ uₗ₂ :=
    SobolevTrace.dirichletCorrOf_spec hl hE₂ ⟨ηₗ, hηₗ.1, hηₗ.2.1, hηₗ.2.2.1⟩
  rw [endPairing_eq hl hE₁ hO.1 f g hη₀ hηₗ hu₀₁ huₗ₁,
    endPairing_eq hl hE₂ hO.1 f g hη₀ hηₗ hu₀₂ huₗ₂]
  let η₀L2 : L2Slab k := MemLp.toLp η₀ (hη₀.1.continuous.memLp_of_hasCompactSupport hη₀.2.1)
  let ηₗL2 : L2Slab k := MemLp.toLp ηₗ (hηₗ.1.continuous.memLp_of_hasCompactSupport hηₗ.2.1)
  -- Helper: Q_{E₁}(v, u₀₂ - u₀₁) = (E₂ - E₁) ⟨J v, J u₀₂ + η₀L2⟩
  have hdiff0 : ∀ v : H10Space k l O,
      energyForm k E₁ l O v (u₀₂ - u₀₁) =
        (E₂ - E₁) * ⟪toL2SlabCLM k l O v, toL2SlabCLM k l O u₀₂ + η₀L2⟫ := by
    intro v
    induction v using UniformSpace.Completion.induction_on with
    | hp =>
      exact isClosed_eq
        (((energyForm k E₁ l O).continuous₂).comp (continuous_id.prodMk continuous_const))
        (continuous_const.mul (continuous_inner.comp
          ((toL2SlabCLM k l O).continuous.prodMk continuous_const)))
    | ih w =>
      change energyForm k E₁ l O (toH10 w) (u₀₂ - u₀₁) = _
      rw [map_sub, hu₀₁ w, inner_add_right]
      have hsubQ := energyForm_sub_eq_inner_L2 O E₁ E₂ (toH10 w) u₀₂
      rw [hu₀₂ w] at hsubQ
      have hη_sub : -(slabForm E₂ w.toFun η₀) - (-(slabForm E₁ w.toFun η₀)) =
          (E₂ - E₁) * ⟪toL2SlabCLM k l O (toH10 w), η₀L2⟫ := by
        unfold slabForm
        have hcd1w := w.contDiff.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)
        have hcd1η := hη₀.1.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)
        have hgrad : Integrable (gradInner w.toFun η₀) := by
          refine (((hcd1w.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
            ((hcd1η.continuous_fderiv one_ne_zero).clm_apply continuous_const)).integrable_of_hasCompactSupport
            (HasCompactSupport.comp_left (w.hasCompactSupport.fderiv ℝ)
              (g := fun L : SlabPoint k →L[ℝ] ℝ => L (1, 0)) rfl).mul_right |>.add ?_
          have hsum : ∀ s : Finset (Fin k),
              Integrable (fun p => ∑ i ∈ s, pdY i w.toFun p * pdY i η₀ p) := by
            intro s; induction s using Finset.induction_on with
            | empty => simp
            | @insert i s hi ih =>
              have h1 : Integrable (fun p => pdY i w.toFun p * pdY i η₀ p) :=
                (((hcd1w.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
                  ((hcd1η.continuous_fderiv one_ne_zero).clm_apply continuous_const)).integrable_of_hasCompactSupport
                  (HasCompactSupport.comp_left (w.hasCompactSupport.fderiv ℝ)
                    (g := fun L : SlabPoint k →L[ℝ] ℝ => L (0, EuclideanSpace.single i 1)) rfl).mul_right
              exact (h1.add ih).congr (.of_forall fun p => by simp [Finset.sum_insert hi])
          exact hsum Finset.univ
        have hmul : Integrable (fun p => w.toFun p * η₀ p) :=
          (w.contDiff.continuous.mul hη₀.1.continuous).integrable_of_hasCompactSupport w.hasCompactSupport.mul_right
        rw [integral_sub hgrad (hmul.const_mul E₂), integral_sub hgrad (hmul.const_mul E₁),
          integral_const_mul, integral_const_mul, L2.inner_def]
        have hae : (fun p => ⟪(toL2SlabCLM k l O (toH10 w) : SlabPoint k → ℝ) p, (η₀L2 : SlabPoint k → ℝ) p⟫) =ᵐ[volume]
            fun p => w.toFun p * η₀ p := by
          filter_upwards [toL2SlabCLM_toH10 w,
            MemLp.coeFn_toLp (hη₀.1.continuous.memLp_of_hasCompactSupport hη₀.2.1)] with p hw hη
          rw [hw, hη, RCLike.inner_apply, conj_trivial, mul_comm]
        rw [integral_congr_ae hae]; ring
      have hrew : energyForm k E₁ l O (toH10 w) u₀₂ =
          -(slabForm E₂ w.toFun η₀) + (E₂ - E₁) * ⟪toL2SlabCLM k l O (toH10 w), toL2SlabCLM k l O u₀₂⟫ := by
        linarith [hsubQ]
      have hgoal_eq : energyForm k E₁ l O (toH10 w) u₀₂ - -(slabForm E₁ w.toFun η₀) =
          (E₂ - E₁) * ⟪toL2SlabCLM k l O (toH10 w), toL2SlabCLM k l O u₀₂⟫ +
          (E₂ - E₁) * ⟪toL2SlabCLM k l O (toH10 w), η₀L2⟫ := by linarith
      rw [mul_add]; exact hgoal_eq
  have hdiffl : ∀ v : H10Space k l O,
      energyForm k E₂ l O v (uₗ₂ - uₗ₁) =
        (E₂ - E₁) * ⟪toL2SlabCLM k l O v, toL2SlabCLM k l O uₗ₁ + ηₗL2⟫ := by
    intro v
    induction v using UniformSpace.Completion.induction_on with
    | hp =>
      exact isClosed_eq
        (((energyForm k E₂ l O).continuous₂).comp (continuous_id.prodMk continuous_const))
        (continuous_const.mul (continuous_inner.comp
          ((toL2SlabCLM k l O).continuous.prodMk continuous_const)))
    | ih w =>
      change energyForm k E₂ l O (toH10 w) (uₗ₂ - uₗ₁) = _
      rw [map_sub, huₗ₂ w, inner_add_right]
      have hsubQ := energyForm_sub_eq_inner_L2 O E₁ E₂ (toH10 w) uₗ₁
      rw [huₗ₁ w] at hsubQ
      have hη_sub : -(slabForm E₂ w.toFun ηₗ) - (-(slabForm E₁ w.toFun ηₗ)) =
          (E₂ - E₁) * ⟪toL2SlabCLM k l O (toH10 w), ηₗL2⟫ := by
        unfold slabForm
        have hcd1w := w.contDiff.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)
        have hcd1η := hηₗ.1.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)
        have hgrad : Integrable (gradInner w.toFun ηₗ) := by
          refine (((hcd1w.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
            ((hcd1η.continuous_fderiv one_ne_zero).clm_apply continuous_const)).integrable_of_hasCompactSupport
            (HasCompactSupport.comp_left (w.hasCompactSupport.fderiv ℝ)
              (g := fun L : SlabPoint k →L[ℝ] ℝ => L (1, 0)) rfl).mul_right |>.add ?_
          have hsum : ∀ s : Finset (Fin k),
              Integrable (fun p => ∑ i ∈ s, pdY i w.toFun p * pdY i ηₗ p) := by
            intro s; induction s using Finset.induction_on with
            | empty => simp
            | @insert i s hi ih =>
              have h1 : Integrable (fun p => pdY i w.toFun p * pdY i ηₗ p) :=
                (((hcd1w.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
                  ((hcd1η.continuous_fderiv one_ne_zero).clm_apply continuous_const)).integrable_of_hasCompactSupport
                  (HasCompactSupport.comp_left (w.hasCompactSupport.fderiv ℝ)
                    (g := fun L : SlabPoint k →L[ℝ] ℝ => L (0, EuclideanSpace.single i 1)) rfl).mul_right
              exact (h1.add ih).congr (.of_forall fun p => by simp [Finset.sum_insert hi])
          exact hsum Finset.univ
        have hmul : Integrable (fun p => w.toFun p * ηₗ p) :=
          (w.contDiff.continuous.mul hηₗ.1.continuous).integrable_of_hasCompactSupport w.hasCompactSupport.mul_right
        rw [integral_sub hgrad (hmul.const_mul E₂), integral_sub hgrad (hmul.const_mul E₁),
          integral_const_mul, integral_const_mul, L2.inner_def]
        have hae : (fun p => ⟪(toL2SlabCLM k l O (toH10 w) : SlabPoint k → ℝ) p, (ηₗL2 : SlabPoint k → ℝ) p⟫) =ᵐ[volume]
            fun p => w.toFun p * ηₗ p := by
          filter_upwards [toL2SlabCLM_toH10 w,
            MemLp.coeFn_toLp (hηₗ.1.continuous.memLp_of_hasCompactSupport hηₗ.2.1)] with p hw hη
          rw [hw, hη, RCLike.inner_apply, conj_trivial, mul_comm]
        rw [integral_congr_ae hae]; ring
      have hrew : energyForm k E₂ l O (toH10 w) uₗ₁ =
          -(slabForm E₁ w.toFun ηₗ) - (E₂ - E₁) * ⟪toL2SlabCLM k l O (toH10 w), toL2SlabCLM k l O uₗ₁⟫ := by
        linarith [hsubQ]
      have hgoal_eq : -(slabForm E₂ w.toFun ηₗ) - energyForm k E₂ l O (toH10 w) uₗ₁ =
          (E₂ - E₁) * ⟪toL2SlabCLM k l O (toH10 w), toL2SlabCLM k l O uₗ₁⟫ +
          (E₂ - E₁) * ⟪toL2SlabCLM k l O (toH10 w), ηₗL2⟫ := by linarith
      rw [mul_add]; exact hgoal_eq
  have hdisj : ⟪ηₗL2, η₀L2⟫ = 0 := by
    rw [L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [MemLp.coeFn_toLp (hηₗ.1.continuous.memLp_of_hasCompactSupport hηₗ.2.1),
      MemLp.coeFn_toLp (hη₀.1.continuous.memLp_of_hasCompactSupport hη₀.2.1)] with p h1 h2
    rw [h1, h2, RCLike.inner_apply, conj_trivial]
    by_cases h0 : η₀ p = 0
    · simp [h0]
    · have hl0 : ηₗ p = 0 := by
        by_contra hne
        have d0 := hη₀.2.2.2.2.2 p (subset_tsupport _ h0)
        have dl := hηₗ.2.2.2.2.2 p (subset_tsupport _ hne)
        rw [sub_zero, abs_lt] at d0; rw [abs_lt] at dl; linarith
      simp [hl0]
  have halg : energyForm k E₂ l O uₗ₂ u₀₂ - energyForm k E₁ l O uₗ₁ u₀₁ =
      (E₂ - E₁) * ⟪toL2SlabCLM k l O uₗ₁ + ηₗL2, toL2SlabCLM k l O u₀₂ + η₀L2⟫ := by
    have hA := hdiff0 uₗ₁
    have hB := hdiffl u₀₂
    have hC := energyForm_sub_eq_inner_L2 O E₁ E₂ uₗ₁ u₀₂
    rw [map_sub, inner_add_right] at hA hB
    rw [SobolevSlab.energyForm_symm (u := u₀₂) (v := uₗ₂),
      SobolevSlab.energyForm_symm (u := u₀₂) (v := uₗ₁)] at hB
    rw [inner_add_left, inner_add_right, inner_add_right, hdisj, add_zero]
    have hsym1 : ⟪toL2SlabCLM k l O u₀₂, toL2SlabCLM k l O uₗ₁⟫ =
        ⟪toL2SlabCLM k l O uₗ₁, toL2SlabCLM k l O u₀₂⟫ := real_inner_comm _ _
    have hsym2 : ⟪toL2SlabCLM k l O u₀₂, ηₗL2⟫ = ⟪ηₗL2, toL2SlabCLM k l O u₀₂⟫ := real_inner_comm _ _
    rw [hsym1, hsym2] at hB
    linarith
  rw [← sub_nonneg, halg]
  refine mul_nonneg (sub_nonneg.mpr h12) ?_
  -- Both wₗ(E₁) and w₀(E₂) are ≥ 0 a.e. on slabInterior l O, and outside slabInterior they equal ηₗ, η₀ (disjoint!)
  have hw0_nn := solution_nonneg_ae hl hE₂ hO hη₀.1 hη₀.2.1 hη₀_nn hu₀₂
  have hwl_nn := solution_nonneg_ae hl hE₁ hO hηₗ.1 hηₗ.2.1 hηₗ_nn huₗ₁
  have hz0 := toL2SlabCLM_zero_outside u₀₂
  have hzl := toL2SlabCLM_zero_outside uₗ₁
  rw [L2.inner_def]
  refine integral_nonneg_of_ae ?_
  filter_upwards [Lp.coeFn_add (toL2SlabCLM k l O uₗ₁) ηₗL2,
    Lp.coeFn_add (toL2SlabCLM k l O u₀₂) η₀L2,
    MemLp.coeFn_toLp (hηₗ.1.continuous.memLp_of_hasCompactSupport hηₗ.2.1),
    MemLp.coeFn_toLp (hη₀.1.continuous.memLp_of_hasCompactSupport hη₀.2.1),
    hw0_nn, hwl_nn, hz0, hzl] with p ha1 ha2 h1 h2 hw0 hwl hz0' hzl'
  rw [ha1, ha2, Pi.add_apply, Pi.add_apply, h1, h2, RCLike.inner_apply, conj_trivial]
  by_cases hpG : p ∈ slabInterior l O
  · exact mul_nonneg (by linarith [hw0 hpG]) (by linarith [hwl hpG])
  · rw [hz0' hpG, hzl' hpG, zero_add, zero_add]
    exact mul_nonneg (hη₀_nn p) (hηₗ_nn p)

/-- Trace-integrated `L²` dual bound: for a product function `α(t) h(y)` supported in `t ∈ (0, ε)`
with `0 < ε ≤ l`, `|⟪toL2SlabCLM v, α ⊗ h⟫| ≤ ‖v‖ * ‖h‖_{L²} * ∫_0^ε √t |α(t)| dt`. -/
private lemma abs_inner_toL2SlabCLM_prod_le {k : ℕ} {l ε : ℝ} (hl : 0 < l)
    (hε0 : 0 < ε) (hεl : ε ≤ l) {O : Set (SlabPoint k)}
    {α : ℝ → ℝ} (hα_cont : Continuous α) (hα_supp : ∀ t, t ∉ Set.Icc 0 ε → α t = 0)
    {h : Euc k → ℝ} (hh_cont : Continuous h) (hh_cs : HasCompactSupport h)
    (v : H10Space k l O) :
    let prodL2 : L2Slab k :=
      MemLp.toLp (fun p : SlabPoint k => α p.1 * h p.2)
        (((hα_cont.comp continuous_fst).mul (hh_cont.comp continuous_snd)).memLp_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact ((isCompact_Icc (a := (0 : ℝ)) (b := ε)).prod hh_cs) fun p hp => by
            rw [Function.mem_support] at hp
            exact ⟨by by_contra hnot; exact hp (by simp [hα_supp p.1 hnot]),
              subset_tsupport _ (right_ne_zero_of_mul hp)⟩))
    |⟪toL2SlabCLM k l O v, prodL2⟫| ≤
      ‖v‖ * Real.sqrt (∫ y : Euc k, h y ^ 2) * ∫ t in (0 : ℝ)..ε, Real.sqrt t * |α t| := by
  intro prodL2
  induction v using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_le
      (continuous_abs.comp ((continuous_inner.comp
        ((toL2SlabCLM k l O).continuous.prodMk continuous_const))))
      ((continuous_norm.mul continuous_const).mul continuous_const)
  | ih w =>
    change |⟪toL2SlabCLM k l O (toH10 w), prodL2⟫| ≤
      ‖(w : H10Space k l O)‖ * Real.sqrt (∫ y : Euc k, h y ^ 2) * ∫ t in (0 : ℝ)..ε, Real.sqrt t * |α t|
    rw [UniformSpace.Completion.norm_coe, L2.inner_def]
    have hae : (fun p : SlabPoint k =>
        ⟪(toL2SlabCLM k l O (toH10 w) : SlabPoint k → ℝ) p, (prodL2 : SlabPoint k → ℝ) p⟫) =ᵐ[volume]
        fun p => w.toFun p * (α p.1 * h p.2) := by
      have hprod_mem : MemLp (fun p : SlabPoint k => α p.1 * h p.2) 2 volume :=
        ((hα_cont.comp continuous_fst).mul (hh_cont.comp continuous_snd)).memLp_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact ((isCompact_Icc (a := (0 : ℝ)) (b := ε)).prod hh_cs) fun p hp => by
            rw [Function.mem_support] at hp
            exact ⟨by by_contra hnot; exact hp (by simp [hα_supp p.1 hnot]),
              subset_tsupport _ (right_ne_zero_of_mul hp)⟩)
      filter_upwards [toL2SlabCLM_toH10 w, MemLp.coeFn_toLp hprod_mem] with p h1 h2
      change ⟪(toL2SlabCLM k l O (toH10 w) : SlabPoint k → ℝ) p, (hprod_mem.toLp _ : SlabPoint k → ℝ) p⟫ = _
      rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [integral_congr_ae hae]
    have hFub : Integrable (fun p : SlabPoint k => w.toFun p * (α p.1 * h p.2)) :=
      (w.contDiff.continuous.mul ((hα_cont.comp continuous_fst).mul (hh_cont.comp continuous_snd))).integrable_of_hasCompactSupport
        w.hasCompactSupport.mul_right
    rw [Measure.volume_eq_prod, integral_prod _ hFub]
    have hslice : ∀ t : ℝ,
        |∫ y : Euc k, w.toFun (t, y) * (α t * h y)| ≤
        if t ∈ Set.Icc 0 ε then (‖w‖ * Real.sqrt (∫ y : Euc k, h y ^ 2)) * (Real.sqrt t * |α t|) else 0 := by
      intro t
      by_cases ht : t ∈ Set.Icc 0 ε
      · rw [if_pos ht]
        have hrew : (fun y : Euc k => w.toFun (t, y) * (α t * h y)) =
            fun y => α t * (w.toFun (t, y) * h y) := by ext y; ring
        rw [hrew, integral_const_mul, abs_mul]
        have htr := SobolevTrace.norm_testTraceAt_sq_le hl ht.1 (ht.2.trans hεl) w
        have hwt_cs : HasCompactSupport (fun y : Euc k => w.toFun (t, y)) :=
          HasCompactSupport.of_support_subset_isCompact (w.hasCompactSupport.image continuous_snd)
            fun y hy => ⟨(t, y), subset_tsupport _ hy, rfl⟩
        let wtL2 : L2Plane k := SobolevTrace.testTraceAt t w
        let hL2 : L2Plane k := MemLp.toLp h (hh_cont.memLp_of_hasCompactSupport hh_cs)
        have hwt_mem : MemLp (fun y : Euc k => w.toFun (t, y)) 2 volume :=
          (w.contDiff.comp (contDiff_const.prodMk contDiff_id)).continuous.memLp_of_hasCompactSupport hwt_cs
        have hinner_eq : ∫ y : Euc k, w.toFun (t, y) * h y = ⟪wtL2, hL2⟫ := by
          rw [L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [MemLp.coeFn_toLp hwt_mem,
            MemLp.coeFn_toLp (hh_cont.memLp_of_hasCompactSupport hh_cs)] with y h1 h2
          change w.toFun (t, y) * h y = ⟪(hwt_mem.toLp _ : Euc k → ℝ) y, (hL2 : Euc k → ℝ) y⟫
          rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
        have hwt_norm : ‖wtL2‖ ≤ Real.sqrt t * ‖w‖ := by
          have hsq : ‖wtL2‖ ^ 2 ≤ (Real.sqrt t * ‖w‖) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt ht.1]; exact htr
          nlinarith [norm_nonneg wtL2, mul_nonneg (Real.sqrt_nonneg t) (norm_nonneg w)]
        have hh_norm : ‖hL2‖ = Real.sqrt (∫ y : Euc k, h y ^ 2) := by
          have hsq : ‖hL2‖ ^ 2 = ∫ y : Euc k, h y ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, L2.inner_def]
            refine integral_congr_ae ?_
            filter_upwards [MemLp.coeFn_toLp (hh_cont.memLp_of_hasCompactSupport hh_cs)] with y hy
            rw [hy, RCLike.inner_apply, conj_trivial, sq]
          rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
        calc |α t| * |∫ y : Euc k, w.toFun (t, y) * h y|
            = |α t| * |⟪wtL2, hL2⟫| := by rw [hinner_eq]
          _ ≤ |α t| * (‖wtL2‖ * ‖hL2‖) := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
          _ ≤ |α t| * ((Real.sqrt t * ‖w‖) * Real.sqrt (∫ y : Euc k, h y ^ 2)) := by
              rw [hh_norm]; gcongr
          _ = ‖w‖ * Real.sqrt (∫ y : Euc k, h y ^ 2) * (Real.sqrt t * |α t|) := by ring
      · rw [if_neg ht, hα_supp t ht]; simp
    have hcont_rhs : Continuous (fun t : ℝ => (‖w‖ * Real.sqrt (∫ y : Euc k, h y ^ 2)) * (Real.sqrt t * |α t|)) :=
      continuous_const.mul (Real.continuous_sqrt.mul hα_cont.abs)
    have hint_rhs : Integrable (Set.Icc 0 ε |>.indicator (fun t : ℝ =>
        (‖w‖ * Real.sqrt (∫ y : Euc k, h y ^ 2)) * (Real.sqrt t * |α t|))) :=
      (hcont_rhs.continuousOn.integrableOn_compact isCompact_Icc).integrable_indicator measurableSet_Icc
    calc |∫ t : ℝ, ∫ y : Euc k, w.toFun (t, y) * (α t * h y)|
        ≤ ∫ t : ℝ, |∫ y : Euc k, w.toFun (t, y) * (α t * h y)| := abs_integral_le_integral_abs
      _ ≤ ∫ t : ℝ, (Set.Icc 0 ε).indicator (fun t =>
            (‖w‖ * Real.sqrt (∫ y : Euc k, h y ^ 2)) * (Real.sqrt t * |α t|)) t := by
          refine integral_mono hFub.integral_prod_left.abs hint_rhs fun t => ?_
          by_cases ht : t ∈ Set.Icc 0 ε
          · simpa [Set.indicator_of_mem ht, ht] using hslice t
          · simpa [Set.indicator_of_notMem ht, ht] using hslice t
      _ = ∫ t in (0 : ℝ)..ε, (‖w‖ * Real.sqrt (∫ y : Euc k, h y ^ 2)) * (Real.sqrt t * |α t|) := by
          rw [integral_indicator measurableSet_Icc, intervalIntegral.integral_of_le hε0.le,
            MeasureTheory.integral_Icc_eq_integral_Ioc]
      _ = ‖w‖ * Real.sqrt (∫ y : Euc k, h y ^ 2) * ∫ t in (0 : ℝ)..ε, Real.sqrt t * |α t| :=
          intervalIntegral.integral_const_mul _ _

/-- Symmetric version near `t = l`: for `α(t)` supported in `[l - ε, l]`,
`|⟪toL2SlabCLM v, α ⊗ h⟫| ≤ ‖v‖ * ‖h‖_{L²} * ∫_0^ε √s |α(l - s)| ds`. -/
private lemma abs_inner_toL2SlabCLM_prod_top_le {k : ℕ} {l ε : ℝ} (hl : 0 < l)
    (hε0 : 0 < ε) (hεl : ε ≤ l) {O : Set (SlabPoint k)}
    {α : ℝ → ℝ} (hα_cont : Continuous α) (hα_supp : ∀ t, t ∉ Set.Icc (l - ε) l → α t = 0)
    {h : Euc k → ℝ} (hh_cont : Continuous h) (hh_cs : HasCompactSupport h)
    (v : H10Space k l O) :
    let prodL2 : L2Slab k :=
      MemLp.toLp (fun p : SlabPoint k => α p.1 * h p.2)
        (((hα_cont.comp continuous_fst).mul (hh_cont.comp continuous_snd)).memLp_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact ((isCompact_Icc (a := l - ε) (b := l)).prod hh_cs) fun p hp => by
            rw [Function.mem_support] at hp
            exact ⟨by by_contra hnot; exact hp (by simp [hα_supp p.1 hnot]),
              subset_tsupport _ (right_ne_zero_of_mul hp)⟩))
    |⟪toL2SlabCLM k l O v, prodL2⟫| ≤
      ‖v‖ * Real.sqrt (∫ y : Euc k, h y ^ 2) * ∫ s in (0 : ℝ)..ε, Real.sqrt s * |α (l - s)| := by
  intro prodL2
  -- Reflect via LiftingAndSymmetry.reflectH10CLM!
  let v' : H10Space k l (reflectSlab l O) := LiftingAndSymmetry.reflectH10CLM l O v
  let α' : ℝ → ℝ := fun s => α (l - s)
  have hα'_cont : Continuous α' := hα_cont.comp (continuous_const.sub continuous_id)
  have hα'_supp : ∀ s, s ∉ Set.Icc 0 ε → α' s = 0 := fun s hs =>
    hα_supp (l - s) (fun h => hs ⟨by linarith [h.2], by linarith [h.1]⟩)
  have hnorm_v' : ‖v'‖ = ‖v‖ := by
    have hsq : ‖v'‖ ^ 2 = ‖v‖ ^ 2 := by
      have h1 := LiftingAndSymmetry.energyForm_reflectH10 (E := -1) (l := l) (O := O) v v
      have h2 : ∀ (U : Set (SlabPoint k)) (x : H10Space k l U),
          energyForm k (-1) l U x x = ‖x‖ ^ 2 := fun U x => by
        induction x using UniformSpace.Completion.induction_on with
        | hp =>
          exact isClosed_eq
            ((energyForm k (-1) l U).continuous₂.comp (continuous_id.prodMk continuous_id))
            (continuous_norm.pow 2)
        | ih w =>
          change energyForm k (-1) l U (toH10 w) (toH10 w) = ‖(w : H10Space k l U)‖ ^ 2
          rw [SobolevSlab.energyForm_toH10, UniformSpace.Completion.norm_coe, ← real_inner_self_eq_norm_sq]
          change slabForm (-1) w.toFun w.toFun = h1Inner w.toFun w.toFun
          unfold slabForm h1Inner; congr 1; ext p; ring
      rw [h2, h2] at h1; exact h1
    nlinarith [norm_nonneg v', norm_nonneg v]
  have hprod_mem' : MemLp (fun p : SlabPoint k => α' p.1 * h p.2) 2 volume :=
    ((hα'_cont.comp continuous_fst).mul (hh_cont.comp continuous_snd)).memLp_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact ((isCompact_Icc (a := (0 : ℝ)) (b := ε)).prod hh_cs) fun p hp => by
        rw [Function.mem_support] at hp
        exact ⟨by by_contra hnot; exact hp (by simp [hα'_supp p.1 hnot]),
          subset_tsupport _ (right_ne_zero_of_mul hp)⟩)
  let prodL2' : L2Slab k := hprod_mem'.toLp _
  have hprod_mem : MemLp (fun p : SlabPoint k => α p.1 * h p.2) 2 volume :=
    ((hα_cont.comp continuous_fst).mul (hh_cont.comp continuous_snd)).memLp_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact ((isCompact_Icc (a := l - ε) (b := l)).prod hh_cs) fun p hp => by
        rw [Function.mem_support] at hp
        exact ⟨by by_contra hnot; exact hp (by simp [hα_supp p.1 hnot]),
          subset_tsupport _ (right_ne_zero_of_mul hp)⟩)
  have hinner_eq : ∀ u : H10Space k l O,
      ⟪toL2SlabCLM k l O u, prodL2⟫ = ⟪toL2SlabCLM k l (reflectSlab l O) (LiftingAndSymmetry.reflectH10CLM l O u), prodL2'⟫ := by
    intro u
    induction u using UniformSpace.Completion.induction_on with
    | hp =>
      exact isClosed_eq
        (Continuous.inner (𝕜 := ℝ) (toL2SlabCLM k l O).continuous continuous_const)
        (Continuous.inner (𝕜 := ℝ) ((toL2SlabCLM k l (reflectSlab l O)).continuous.comp
          (LiftingAndSymmetry.reflectH10CLM l O).continuous) continuous_const)
    | ih w =>
      have hv'_eq : LiftingAndSymmetry.reflectH10CLM l O (toH10 w) =
          toH10 (SobolevTrace.reflectTestFn l O w) :=
        LiftingAndSymmetry.reflectH10CLM_toH10 l O w
      change ⟪toL2SlabCLM k l O (toH10 w), prodL2⟫ =
        ⟪toL2SlabCLM k l (reflectSlab l O) (LiftingAndSymmetry.reflectH10CLM l O (toH10 w)), prodL2'⟫
      rw [hv'_eq, L2.inner_def, L2.inner_def]
      have hae1 : (fun p : SlabPoint k =>
          ⟪(toL2SlabCLM k l O (toH10 w) : SlabPoint k → ℝ) p, (prodL2 : SlabPoint k → ℝ) p⟫) =ᵐ[volume]
          fun p => w.toFun p * (α p.1 * h p.2) := by
        filter_upwards [toL2SlabCLM_toH10 w, MemLp.coeFn_toLp hprod_mem] with p h1 h2
        change ⟪(toL2SlabCLM k l O (toH10 w) : SlabPoint k → ℝ) p, (hprod_mem.toLp _ : SlabPoint k → ℝ) p⟫ = _
        rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
      have hae2 : (fun p : SlabPoint k =>
          ⟪(toL2SlabCLM k l (reflectSlab l O) (toH10 (SobolevTrace.reflectTestFn l O w)) : SlabPoint k → ℝ) p,
            (prodL2' : SlabPoint k → ℝ) p⟫) =ᵐ[volume]
          fun p => w.toFun (l - p.1, p.2) * (α (l - p.1) * h p.2) := by
        filter_upwards [toL2SlabCLM_toH10 (SobolevTrace.reflectTestFn l O w), MemLp.coeFn_toLp hprod_mem'] with p h1 h2
        change ⟪(toL2SlabCLM k l (reflectSlab l O) (toH10 (SobolevTrace.reflectTestFn l O w)) : SlabPoint k → ℝ) p,
          (hprod_mem'.toLp _ : SlabPoint k → ℝ) p⟫ = _
        rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]; rfl
      rw [integral_congr_ae hae1, integral_congr_ae hae2]
      have hmp : MeasurePreserving (fun p : SlabPoint k => (l - p.1, p.2)) volume volume :=
        (Measure.measurePreserving_sub_left volume l).prod (MeasurePreserving.id volume)
      let e : SlabPoint k ≃ᵐ SlabPoint k :=
        (MeasurableEquiv.subLeft l).prodCongr (MeasurableEquiv.refl (Euc k))
      exact (hmp.integral_comp' (f := e) (fun p : SlabPoint k => w.toFun p * (α p.1 * h p.2))).symm
  rw [hinner_eq v, ← hnorm_v']
  exact abs_inner_toL2SlabCLM_prod_le hl hε0 hεl hα'_cont hα'_supp hh_cont hh_cs v'

private lemma continuous_lapPlane_loc {k : ℕ} {S : Set (Euc k)} (g : TestFnPlane k S) :
    Continuous (lapPlane g.toFun) := by
  have h2 : ContDiff ℝ (2 : WithTop ℕ∞) g.toFun := g.contDiff.of_le (by simp)
  have hterm : ∀ i : Fin k, Continuous (fun y : Euc k =>
      fderiv ℝ (fun z => fderiv ℝ g.toFun z (EuclideanSpace.single i 1)) y (EuclideanSpace.single i 1)) := fun i => by
    have h1 : ContDiff ℝ (1 : WithTop ℕ∞) (fun z => fderiv ℝ g.toFun z (EuclideanSpace.single i 1)) :=
      (h2.fderiv_right (by norm_num)).clm_apply contDiff_const
    exact (h1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  unfold lapPlane
  have hsum : ∀ s : Finset (Fin k), Continuous (fun y : Euc k =>
      ∑ i ∈ s, fderiv ℝ (fun z => fderiv ℝ g.toFun z (EuclideanSpace.single i 1)) y (EuclideanSpace.single i 1)) := by
    intro s; induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a s ha ih =>
      convert (hterm a).add ih using 1; ext y; simp [Finset.sum_insert ha]
  exact hsum Finset.univ

private lemma hasCompactSupport_lapPlane_loc {k : ℕ} {S : Set (Euc k)} (g : TestFnPlane k S) :
    HasCompactSupport (lapPlane g.toFun) := by
  have hterm : ∀ i : Fin k, HasCompactSupport (fun y : Euc k =>
      fderiv ℝ (fun z => fderiv ℝ g.toFun z (EuclideanSpace.single i 1)) y (EuclideanSpace.single i 1)) := fun i =>
    HasCompactSupport.comp_left
      ((HasCompactSupport.comp_left (g.hasCompactSupport.fderiv ℝ)
        (g := fun L : Euc k →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) rfl).fderiv ℝ)
      (g := fun L : Euc k →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) rfl
  unfold lapPlane
  have hsum : ∀ s : Finset (Fin k), HasCompactSupport (fun y : Euc k =>
      ∑ i ∈ s, fderiv ℝ (fun z => fderiv ℝ g.toFun z (EuclideanSpace.single i 1)) y (EuclideanSpace.single i 1)) := by
    intro s; induction s using Finset.induction_on with
    | empty => exact HasCompactSupport.zero
    | @insert a s ha ih =>
      have heq : (fun y : Euc k => ∑ i ∈ insert a s,
          fderiv ℝ (fun z => fderiv ℝ g.toFun z (EuclideanSpace.single i 1)) y (EuclideanSpace.single i 1)) =
          (fun y => fderiv ℝ (fun z => fderiv ℝ g.toFun z (EuclideanSpace.single a 1)) y (EuclideanSpace.single a 1)) +
          (fun y => ∑ i ∈ s, fderiv ℝ (fun z => fderiv ℝ g.toFun z (EuclideanSpace.single i 1)) y (EuclideanSpace.single i 1)) := by
        ext y; exact Finset.sum_insert ha
      rw [heq]; exact (hterm a).add ih
  exact hsum Finset.univ

set_option maxHeartbeats 600000 in
/-- **Log-convexity of `endPairing` in `E < π² / l²`** for nonnegative smooth end data `f, g`:
approximated as `ε → 0⁺` by `⟪φₗ(ε), S_E φ₀(ε)⟫` with nonnegative `E`-independent sources! -/
private lemma endPairing_isLogConvexOn {k : ℕ} {l : ℝ} (hl : 0 < l)
    {O : Set (SlabPoint k)} (hO : IsBoundedOpenSlab k l O)
    (f : TestFnPlane k (sectionAt O 0)) (g : TestFnPlane k (sectionAt O l))
    (hf : ∀ y, 0 ≤ f.toFun y) (hg : ∀ y, 0 ≤ g.toFun y) :
    IsLogConvexOn (Set.Iio (Real.pi ^ 2 / l ^ 2))
      (fun E => if hE : E < Real.pi ^ 2 / l ^ 2 then endPairing hl hE hO.1 f g else 0) := by
  have hmeas_pos : MeasurableSet {p : SlabPoint k | (0 : ℝ) < p.1} :=
    (isOpen_Ioi.preimage (continuous_fst : Continuous (Prod.fst : SlabPoint k → ℝ))).measurableSet
  have hmeas_ltl : MeasurableSet {p : SlabPoint k | p.1 < l} :=
    (isOpen_Iio.preimage (continuous_fst : Continuous (Prod.fst : SlabPoint k → ℝ))).measurableSet
  -- Define ε-dependent E-independent nonnegative sources φ₀(ε), φₗ(ε) supported in (0, ε) and (l-ε, l)
  -- First get tube radii δ₀, δₗ at both ends!
  have htube0 : ∃ δ > 0, δ < l / 3 ∧ ∀ t, |t| ≤ δ → ∀ y ∈ tsupport f.toFun, (t, y) ∈ O := by
    have hsub : ({(0 : ℝ)} : Set ℝ) ×ˢ tsupport f.toFun ⊆ O := by
      rintro ⟨t, y⟩ ⟨ht, hy⟩; rw [Set.mem_singleton_iff] at ht; subst ht; exact f.tsupport_subset hy
    obtain ⟨U, V, hUo, _, h0U, hKV, hUVO⟩ :=
      generalized_tube_lemma isCompact_singleton f.hasCompactSupport hO.1 hsub
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hUo 0 (h0U rfl)
    refine ⟨min (r / 2) (l / 4), lt_min (by positivity) (by positivity),
      (min_le_right _ _).trans_lt (by linarith), fun t ht y hy => ?_⟩
    exact hUVO ⟨hr_sub (by rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact ht.trans_lt ((min_le_left _ _).trans_lt (by linarith))), hKV hy⟩
  have htubel : ∃ δ > 0, δ < l / 3 ∧ ∀ t, |t - l| ≤ δ → ∀ y ∈ tsupport g.toFun, (t, y) ∈ O := by
    have hsub : ({l} : Set ℝ) ×ˢ tsupport g.toFun ⊆ O := by
      rintro ⟨t, y⟩ ⟨ht, hy⟩; rw [Set.mem_singleton_iff] at ht; subst ht; exact g.tsupport_subset hy
    obtain ⟨U, V, hUo, _, hlU, hKV, hUVO⟩ :=
      generalized_tube_lemma isCompact_singleton g.hasCompactSupport hO.1 hsub
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hUo l (hlU rfl)
    refine ⟨min (r / 2) (l / 4), lt_min (by positivity) (by positivity),
      (min_le_right _ _).trans_lt (by linarith), fun t ht y hy => ?_⟩
    exact hUVO ⟨hr_sub (by rw [Metric.mem_ball, Real.dist_eq]; exact ht.trans_lt ((min_le_left _ _).trans_lt (by linarith))), hKV hy⟩
  obtain ⟨δ₀, hδ₀_pos, hδ₀_lt, hδ₀_sub⟩ := htube0
  obtain ⟨δₗ, hδₗ_pos, hδₗ_lt, hδₗ_sub⟩ := htubel
  set δ := min δ₀ δₗ
  have hδ_pos : 0 < δ := lt_min hδ₀_pos hδₗ_pos
  have hδ_lt : δ < l / 3 := lt_of_le_of_lt (min_le_left _ _) hδ₀_lt
  -- Bounds on |etaCutoff| and |etaCutoff''|
  have hcd2_eta : ContDiff ℝ (2 : WithTop ℕ∞) etaCutoff := contDiff_etaCutoff.of_le (by simp)
  have hcont_eta'' : Continuous (deriv (deriv etaCutoff)) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv] at hcd2_eta
    exact hcd2_eta.2.2.continuous_deriv le_rfl
  obtain ⟨M₀, hM₀_nn, hM₀⟩ : ∃ M ≥ 0, ∀ s, |etaCutoff s| ≤ M := by
    obtain ⟨C, hC⟩ := contDiff_etaCutoff.continuous.bounded_above_of_compact_support hasCompactSupport_etaCutoff
    exact ⟨max C 0, le_max_right _ _, fun s => (hC s).trans (le_max_left _ _)⟩
  obtain ⟨M₂, hM₂_nn, hM₂⟩ : ∃ M ≥ 0, ∀ s, |deriv (deriv etaCutoff) s| ≤ M := by
    obtain ⟨C, hC⟩ := hcont_eta''.bounded_above_of_compact_support hasCompactSupport_etaCutoff.deriv.deriv
    exact ⟨max C 0, le_max_right _ _, fun s => (hC s).trans (le_max_left _ _)⟩
  -- For any ε ∈ (0, δ), define the nonnegative L² sources φ₀(ε), φₗ(ε) supported in (0, ε) and (l-ε, l)
  let phi0Fun : ℝ → SlabPoint k → ℝ := fun ε p =>
    if 0 < p.1 then ε⁻¹ ^ 2 * deriv (deriv etaCutoff) (p.1 / ε) * f.toFun p.2 else 0
  let philFun : ℝ → SlabPoint k → ℝ := fun ε p =>
    if p.1 < l then ε⁻¹ ^ 2 * deriv (deriv etaCutoff) ((l - p.1) / ε) * g.toFun p.2 else 0
  have hphi0_mem : ∀ (ε : ℝ) (_hε : 0 < ε), MemLp (phi0Fun ε) 2 volume := fun ε hε => by
    have hcont_on : Continuous (fun p : SlabPoint k => ε⁻¹ ^ 2 * deriv (deriv etaCutoff) (p.1 / ε) * f.toFun p.2) :=
      (continuous_const.mul (hcont_eta''.comp (continuous_fst.div_const ε))).mul
        (f.contDiff.continuous.comp continuous_snd)
    have hcs_on : HasCompactSupport (fun p : SlabPoint k => ε⁻¹ ^ 2 * deriv (deriv etaCutoff) (p.1 / ε) * f.toFun p.2) := by
      have hcs1 : HasCompactSupport (fun t : ℝ => ε⁻¹ ^ 2 * deriv (deriv etaCutoff) (t / ε)) :=
        HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -ε) (b := ε)) fun t ht => by
          rw [Function.mem_support] at ht; constructor
          · by_contra hlt; push Not at hlt
            have h1 : t / ε < -1 := (div_lt_iff₀ hε).mpr (by linarith)
            have hev : etaCutoff =ᶠ[𝓝 (t / ε)] 0 := Filter.eventually_of_mem (Iio_mem_nhds h1) fun s hs => etaCutoff_eq_zero_of_le hs.le
            have hev1 : deriv etaCutoff =ᶠ[𝓝 (t / ε)] fun _ => (0 : ℝ) := by
              filter_upwards [hev.eventuallyEq_nhds] with s hs; rw [hs.deriv_eq]; exact deriv_const _ _
            have h2 : deriv (deriv etaCutoff) (t / ε) = 0 := by rw [hev1.deriv_eq, deriv_const]
            exact ht (by simp [h2])
          · by_contra hgt; push Not at hgt
            have h1 : 1 < t / ε := (one_lt_div hε).mpr (by linarith)
            have h2 : deriv (deriv etaCutoff) (t / ε) = 0 := by
              rw [deriv_deriv_etaCutoff_of_pos (by linarith), etaBump_zero_of_ge _ h1.le, mul_zero]
            exact ht (by simp [h2])
      exact HasCompactSupport.of_support_subset_isCompact (hcs1.prod f.hasCompactSupport) fun p hp => by
        rw [Function.mem_support] at hp
        exact ⟨subset_tsupport _ (left_ne_zero_of_mul hp), subset_tsupport _ (right_ne_zero_of_mul hp)⟩
    exact ((hcont_on.memLp_of_hasCompactSupport (μ := (volume : Measure (SlabPoint k))) hcs_on).indicator
      hmeas_pos.nullMeasurableSet).ae_eq (Eventually.of_forall fun p => by
        by_cases hp : (0 : ℝ) < p.1 <;> simp [phi0Fun, hp])
  have hphil_mem : ∀ (ε : ℝ) (_hε : 0 < ε), MemLp (philFun ε) 2 volume := fun ε hε => by
    have hcont_on : Continuous (fun p : SlabPoint k => ε⁻¹ ^ 2 * deriv (deriv etaCutoff) ((l - p.1) / ε) * g.toFun p.2) :=
      (continuous_const.mul (hcont_eta''.comp ((continuous_const.sub continuous_fst).div_const ε))).mul
        (g.contDiff.continuous.comp continuous_snd)
    have hcs_on : HasCompactSupport (fun p : SlabPoint k => ε⁻¹ ^ 2 * deriv (deriv etaCutoff) ((l - p.1) / ε) * g.toFun p.2) := by
      have hcs1 : HasCompactSupport (fun t : ℝ => ε⁻¹ ^ 2 * deriv (deriv etaCutoff) ((l - t) / ε)) :=
        HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := l - ε) (b := l + ε)) fun t ht => by
          rw [Function.mem_support] at ht; constructor
          · by_contra hlt; push Not at hlt
            have h1 : 1 < (l - t) / ε := (one_lt_div hε).mpr (by linarith)
            have h2 : deriv (deriv etaCutoff) ((l - t) / ε) = 0 := by
              rw [deriv_deriv_etaCutoff_of_pos (by linarith), etaBump_zero_of_ge _ h1.le, mul_zero]
            exact ht (by simp [h2])
          · by_contra hgt; push Not at hgt
            have h1 : (l - t) / ε < -1 := (div_lt_iff₀ hε).mpr (by linarith)
            have hev : etaCutoff =ᶠ[𝓝 ((l - t) / ε)] 0 := Filter.eventually_of_mem (Iio_mem_nhds h1) fun s hs => etaCutoff_eq_zero_of_le hs.le
            have hev1 : deriv etaCutoff =ᶠ[𝓝 ((l - t) / ε)] fun _ => (0 : ℝ) := by
              filter_upwards [hev.eventuallyEq_nhds] with s hs; rw [hs.deriv_eq]; exact deriv_const _ _
            have h2 : deriv (deriv etaCutoff) ((l - t) / ε) = 0 := by rw [hev1.deriv_eq, deriv_const]
            exact ht (by simp [h2])
      exact HasCompactSupport.of_support_subset_isCompact (hcs1.prod g.hasCompactSupport) fun p hp => by
        rw [Function.mem_support] at hp
        exact ⟨subset_tsupport _ (left_ne_zero_of_mul hp), subset_tsupport _ (right_ne_zero_of_mul hp)⟩
    exact ((hcont_on.memLp_of_hasCompactSupport (μ := (volume : Measure (SlabPoint k))) hcs_on).indicator
      hmeas_ltl.nullMeasurableSet).ae_eq (Eventually.of_forall fun p => by
        by_cases hp : p.1 < l <;> simp [philFun, hp])
  let mkPhi0 : ∀ (ε : ℝ), 0 < ε → L2Slab k := fun ε hε => (hphi0_mem ε hε).toLp (phi0Fun ε)
  let mkPhil : ∀ (ε : ℝ), 0 < ε → L2Slab k := fun ε hε => (hphil_mem ε hε).toLp (philFun ε)
  -- Key limit: for ANY fixed E < π² / l², ⟪mkPhil ε, S_E (mkPhi0 ε)⟫ → endPairing E f g as ε → 0⁺!
  have hlim_E : ∀ (E : ℝ) (hE : E < Real.pi ^ 2 / l ^ 2),
      Tendsto (fun ε : ℝ => if hε : 0 < ε then ⟪mkPhil ε hε, resolventL2 hl hE O (mkPhi0 ε hε)⟫ else 0)
        (𝓝[>] 0) (𝓝 (endPairing hl hE hO.1 f g)) := by
    intro E hE
    obtain ⟨c_coer, hc_pos, hcoer⟩ := SobolevSlab.energyForm_isCoercive (k := k) (O := O) hl hE
    let Hf : Euc k → ℝ := fun y => lapPlane f.toFun y + E * f.toFun y
    let Hg : Euc k → ℝ := fun y => lapPlane g.toFun y + E * g.toFun y
    have hHf_cont : Continuous Hf := (continuous_lapPlane_loc f).add (continuous_const.mul f.contDiff.continuous)
    have hHf_cs : HasCompactSupport Hf := (hasCompactSupport_lapPlane_loc f).add (f.hasCompactSupport.smul_left (f := fun _ => E))
    have hHg_cont : Continuous Hg := (continuous_lapPlane_loc g).add (continuous_const.mul g.contDiff.continuous)
    have hHg_cs : HasCompactSupport Hg := (hasCompactSupport_lapPlane_loc g).add (g.hasCompactSupport.smul_left (f := fun _ => E))
    set Nf := Real.sqrt (∫ y : Euc k, f.toFun y ^ 2)
    set Ng := Real.sqrt (∫ y : Euc k, g.toFun y ^ 2)
    set NHf := Real.sqrt (∫ y : Euc k, Hf y ^ 2)
    set NHg := Real.sqrt (∫ y : Euc k, Hg y ^ 2)
    -- Bound |⟪mkPhil ε, S_E (mkPhi0 ε)⟫ - endPairing E f g| ≤ C_E * ε for ε ∈ (0, min δ 1)
    set C_E : ℝ := (1 + |E|) / c_coer ^ 2 *
        (M₀ * NHg * (M₂ * Nf + M₀ * NHf) + M₂ * Ng * (M₀ * NHf))
    have hbound : ∀ᶠ ε : ℝ in 𝓝[>] 0,
        |(if hε : 0 < ε then ⟪mkPhil ε hε, resolventL2 hl hE O (mkPhi0 ε hε)⟫ else 0) -
          endPairing hl hE hO.1 f g| ≤ C_E * ε := by
      filter_upwards [Ioo_mem_nhdsGT (lt_min hδ_pos one_pos)] with ε hε
      have hε_pos : 0 < ε := hε.1
      have hε_ltδ : ε < δ := lt_of_lt_of_le hε.2 (min_le_left _ _)
      have hε_lt1 : ε < 1 := lt_of_lt_of_le hε.2 (min_le_right _ _)
      have hε_ltl : ε < l / 3 := hε_ltδ.trans hδ_lt
      rw [dif_pos hε_pos]
      -- Construct α₀(t) = etaCutoff(t / ε), αₗ(t) = etaCutoff((l - t) / ε)
      let α₀ : ℝ → ℝ := fun t => etaCutoff (t / ε)
      let αₗ : ℝ → ℝ := fun t => etaCutoff ((l - t) / ε)
      have hα₀_cd : ContDiff ℝ (∞ : WithTop ℕ∞) α₀ := contDiff_etaCutoff.comp (contDiff_id.div_const ε)
      have hαₗ_cd : ContDiff ℝ (∞ : WithTop ℕ∞) αₗ := contDiff_etaCutoff.comp ((contDiff_const.sub contDiff_id).div_const ε)
      have hα₀_supp : Function.support α₀ ⊆ Set.Icc (-ε) ε := fun t ht => by
        rw [Function.mem_support] at ht; constructor
        · by_contra h; push Not at h; exact ht (etaCutoff_eq_zero_of_le ((div_le_iff₀ hε_pos).mpr (by linarith)))
        · by_contra h; push Not at h; exact ht (etaCutoff_eq_zero_of_ge ((one_le_div hε_pos).mpr (by linarith)))
      have hαₗ_supp : Function.support αₗ ⊆ Set.Icc (l - ε) (l + ε) := fun t ht => by
        rw [Function.mem_support] at ht; constructor
        · by_contra h; push Not at h; exact ht (etaCutoff_eq_zero_of_ge ((one_le_div hε_pos).mpr (by linarith)))
        · by_contra h; push Not at h; exact ht (etaCutoff_eq_zero_of_le ((div_le_iff₀ hε_pos).mpr (by linarith)))
      have hα₀_cs : HasCompactSupport α₀ := HasCompactSupport.of_support_subset_isCompact isCompact_Icc hα₀_supp
      have hαₗ_cs : HasCompactSupport αₗ := HasCompactSupport.of_support_subset_isCompact isCompact_Icc hαₗ_supp
      let η₀ : SlabPoint k → ℝ := fun p => α₀ p.1 * f.toFun p.2
      let ηₗ : SlabPoint k → ℝ := fun p => αₗ p.1 * g.toFun p.2
      have hη₀_lift : IsEndLifting k l O 0 f.toFun η₀ := by
        have hsub : tsupport η₀ ⊆ Set.Icc (-ε) ε ×ˢ tsupport f.toFun :=
          closure_minimal (fun q hq => by
            rw [Function.mem_support] at hq
            exact ⟨hα₀_supp (left_ne_zero_of_mul hq), subset_tsupport _ (right_ne_zero_of_mul hq)⟩)
            (isClosed_Icc.prod (isClosed_tsupport _))
        refine ⟨(hα₀_cd.comp contDiff_fst).mul (f.contDiff.comp contDiff_snd),
          HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.prod f.hasCompactSupport) (subset_closure.trans hsub),
          fun p hp => hδ₀_sub p.1 (abs_le.mpr ⟨by linarith [(hsub hp).1.1, min_le_left δ₀ δₗ],
            by linarith [(hsub hp).1.2, min_le_left δ₀ δₗ]⟩) p.2 (hsub hp).2,
          fun y => by simp [η₀, α₀, etaCutoff_zero],
          fun y => by
            have h1 : (1 : ℝ) ≤ l / ε := (one_le_div hε_pos).mpr (by linarith)
            simp [η₀, α₀, etaCutoff_eq_zero_of_ge h1],
          fun p hp => by rw [sub_zero, abs_lt]; constructor <;> linarith [(hsub hp).1.1, (hsub hp).1.2]⟩
      have hηₗ_lift : IsEndLifting k l O l g.toFun ηₗ := by
        have hsub : tsupport ηₗ ⊆ Set.Icc (l - ε) (l + ε) ×ˢ tsupport g.toFun :=
          closure_minimal (fun q hq => by
            rw [Function.mem_support] at hq
            exact ⟨hαₗ_supp (left_ne_zero_of_mul hq), subset_tsupport _ (right_ne_zero_of_mul hq)⟩)
            (isClosed_Icc.prod (isClosed_tsupport _))
        refine ⟨(hαₗ_cd.comp contDiff_fst).mul (g.contDiff.comp contDiff_snd),
          HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.prod g.hasCompactSupport) (subset_closure.trans hsub),
          fun p hp => hδₗ_sub p.1 (abs_le.mpr ⟨by linarith [(hsub hp).1.1, min_le_right δ₀ δₗ],
            by linarith [(hsub hp).1.2, min_le_right δ₀ δₗ]⟩) p.2 (hsub hp).2,
          fun y => by simp [ηₗ, αₗ, etaCutoff_zero],
          fun y => by
            have h1 : (1 : ℝ) ≤ l / ε := (one_le_div hε_pos).mpr (by linarith)
            simp [ηₗ, αₗ, etaCutoff_eq_zero_of_ge h1],
          fun p hp => by rw [abs_lt]; constructor <;> linarith [(hsub hp).1.1, (hsub hp).1.2]⟩
      let u₀ := SobolevTrace.dirichletCorrOf hl hE ⟨η₀, hη₀_lift.1, hη₀_lift.2.1, hη₀_lift.2.2.1⟩
      let uₗ := SobolevTrace.dirichletCorrOf hl hE ⟨ηₗ, hηₗ_lift.1, hηₗ_lift.2.1, hηₗ_lift.2.2.1⟩
      have hu₀ : IsDirichletCorrection k E l O η₀ u₀ :=
        SobolevTrace.dirichletCorrOf_spec hl hE ⟨η₀, hη₀_lift.1, hη₀_lift.2.1, hη₀_lift.2.2.1⟩
      have huₗ : IsDirichletCorrection k E l O ηₗ uₗ :=
        SobolevTrace.dirichletCorrOf_spec hl hE ⟨ηₗ, hηₗ_lift.1, hηₗ_lift.2.1, hηₗ_lift.2.2.1⟩
      -- Decompose u₀ = R_E (mkPhi0 ε) + R_E (r0), uₗ = R_E (mkPhil ε) + R_E (rl)!
      let r0fun : SlabPoint k → ℝ := fun p => (if 0 < p.1 then α₀ p.1 else 0) * Hf p.2
      let rlfun : SlabPoint k → ℝ := fun p => (if p.1 < l then αₗ p.1 else 0) * Hg p.2
      have hr0_mem : MemLp r0fun 2 volume :=
        ((((hα₀_cd.continuous.comp continuous_fst).mul (hHf_cont.comp continuous_snd)).memLp_of_hasCompactSupport
          (μ := (volume : Measure (SlabPoint k)))
          (HasCompactSupport.of_support_subset_isCompact (hα₀_cs.prod hHf_cs) fun p hp => by
            rw [Function.mem_support] at hp
            exact ⟨subset_tsupport _ (left_ne_zero_of_mul hp), subset_tsupport _ (right_ne_zero_of_mul hp)⟩)).indicator
          hmeas_pos.nullMeasurableSet).ae_eq (Eventually.of_forall fun p => by
            by_cases hp : (0 : ℝ) < p.1 <;> simp [r0fun, hp])
      have hrl_mem : MemLp rlfun 2 volume :=
        ((((hαₗ_cd.continuous.comp continuous_fst).mul (hHg_cont.comp continuous_snd)).memLp_of_hasCompactSupport
          (μ := (volume : Measure (SlabPoint k)))
          (HasCompactSupport.of_support_subset_isCompact (hαₗ_cs.prod hHg_cs) fun p hp => by
            rw [Function.mem_support] at hp
            exact ⟨subset_tsupport _ (left_ne_zero_of_mul hp), subset_tsupport _ (right_ne_zero_of_mul hp)⟩)).indicator
          hmeas_ltl.nullMeasurableSet).ae_eq (Eventually.of_forall fun p => by
            by_cases hp : p.1 < l <;> simp [rlfun, hp])
      let r0L2 : L2Slab k := hr0_mem.toLp r0fun
      let rlL2 : L2Slab k := hrl_mem.toLp rlfun
      -- Verify u₀ = R_E (mkPhi0 ε) + R_E (r0L2) and uₗ = R_E (mkPhil ε) + R_E (rlL2)
      have hα₀'' : ∀ t, deriv (deriv α₀) t = ε⁻¹ ^ 2 * deriv (deriv etaCutoff) (t / ε) := fun t => by
        have hlin : ∀ s, HasDerivAt (fun r : ℝ => r / ε) ε⁻¹ s := fun s => by
          simpa [one_div] using (hasDerivAt_id s).div_const ε
        have h1 : ∀ s, deriv α₀ s = ε⁻¹ * deriv etaCutoff (s / ε) := fun s => by
          have hc := ((contDiff_etaCutoff.of_le (by simp)).differentiable one_ne_zero (s / ε)).hasDerivAt
          have hcomp := hc.comp s (hlin s)
          change deriv (etaCutoff ∘ fun r => r / ε) s = _
          rw [hcomp.deriv]; ring
        have hfun : deriv α₀ = fun s => ε⁻¹ * deriv etaCutoff (s / ε) := funext h1
        rw [hfun]
        have hc2 : ContDiff ℝ (1 : WithTop ℕ∞) (deriv etaCutoff) := by
          have h2 := contDiff_etaCutoff.of_le (show (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)
          rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv] at h2; exact h2.2.2
        have hcomp2 : HasDerivAt (fun s => ε⁻¹ * deriv etaCutoff (s / ε))
            (ε⁻¹ * (deriv (deriv etaCutoff) (t / ε) * ε⁻¹)) t := by
          have ha := (hc2.differentiable one_ne_zero (t / ε)).hasDerivAt.comp t (hlin t)
          exact ha.const_mul ε⁻¹
        rw [hcomp2.deriv]; ring
      have hαₗ'' : ∀ t, deriv (deriv αₗ) t = ε⁻¹ ^ 2 * deriv (deriv etaCutoff) ((l - t) / ε) := fun t => by
        have hlin : ∀ s, HasDerivAt (fun r : ℝ => (l - r) / ε) (-ε⁻¹) s := fun s => by
          have h1 := ((hasDerivAt_id s).const_sub l).div_const ε
          have hv : -1 / ε = -ε⁻¹ := by rw [neg_div, one_div]
          rw [hv] at h1; exact h1
        have h1 : ∀ s, deriv αₗ s = -ε⁻¹ * deriv etaCutoff ((l - s) / ε) := fun s => by
          have hc := ((contDiff_etaCutoff.of_le (by simp)).differentiable one_ne_zero ((l - s) / ε)).hasDerivAt
          have hcomp := hc.comp s (hlin s)
          change deriv (etaCutoff ∘ fun r => (l - r) / ε) s = _
          rw [hcomp.deriv]; ring
        have hfun : deriv αₗ = fun s => -ε⁻¹ * deriv etaCutoff ((l - s) / ε) := funext h1
        rw [hfun]
        have hc2 : ContDiff ℝ (1 : WithTop ℕ∞) (deriv etaCutoff) := by
          have h2 := contDiff_etaCutoff.of_le (show (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)
          rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv] at h2; exact h2.2.2
        have hcomp2 : HasDerivAt (fun s => -ε⁻¹ * deriv etaCutoff ((l - s) / ε))
            (-ε⁻¹ * (deriv (deriv etaCutoff) ((l - t) / ε) * (-ε⁻¹))) t := by
          have ha := (hc2.differentiable one_ne_zero ((l - t) / ε)).hasDerivAt.comp t (hlin t)
          exact ha.const_mul (-ε⁻¹)
        rw [hcomp2.deriv]; ring
      have hu₀_eq : u₀ = resolventH10 hl hE O (mkPhi0 ε hε_pos) + resolventH10 hl hE O r0L2 := by
        have hdiff : ∀ v : H10Space k l O,
            energyForm k E l O v (u₀ - (resolventH10 hl hE O (mkPhi0 ε hε_pos) + resolventH10 hl hE O r0L2)) = 0 := by
          intro v
          rw [map_sub, map_add, resolventH10_spec, resolventH10_spec, SobolevSlab.energyForm_symm (u := v) (v := u₀),
            energyForm_eq_integral_laplacian hα₀_cd hα₀_cs f hu₀ v, ← inner_add_right, L2.inner_def]
          have hzero := toL2SlabCLM_zero_outside v
          have hae : (fun p : SlabPoint k =>
              ⟪(toL2SlabCLM k l O v : SlabPoint k → ℝ) p, ((mkPhi0 ε hε_pos + r0L2 : L2Slab k) : SlabPoint k → ℝ) p⟫) =ᵐ[volume]
              fun p => (toL2SlabCLM k l O v : SlabPoint k → ℝ) p *
                (deriv (deriv α₀) p.1 * f.toFun p.2 + α₀ p.1 * (lapPlane f.toFun p.2 + E * f.toFun p.2)) := by
            filter_upwards [Lp.coeFn_add (mkPhi0 ε hε_pos) r0L2,
              MemLp.coeFn_toLp (hphi0_mem ε hε_pos), MemLp.coeFn_toLp hr0_mem, hzero] with p hadd hphi hr0 hzv
            rw [hadd, Pi.add_apply]
            change ⟪(toL2SlabCLM k l O v : SlabPoint k → ℝ) p,
              (((hphi0_mem ε hε_pos).toLp (phi0Fun ε) : SlabPoint k → ℝ) p + (hr0_mem.toLp r0fun : SlabPoint k → ℝ) p)⟫ = _
            rw [hphi, hr0, RCLike.inner_apply, conj_trivial]
            by_cases hpG : p ∈ slabInterior l O
            · have hp0 : 0 < p.1 := hpG.2.1.1
              simp only [phi0Fun, hp0, ↓reduceIte, r0fun, Hf, hα₀'']; ring
            · rw [hzv hpG]; simp
          rw [integral_congr_ae hae, sub_self]
        set d := u₀ - (resolventH10 hl hE O (mkPhi0 ε hε_pos) + resolventH10 hl hE O r0L2)
        have h0 := hdiff d
        have hle := hcoer d
        rw [h0] at hle
        have hdn : ‖d‖ = 0 := by
          by_contra hne
          have hpos : 0 < ‖d‖ := lt_of_le_of_ne (norm_nonneg d) (Ne.symm hne)
          nlinarith [mul_pos hc_pos (mul_pos hpos hpos)]
        exact sub_eq_zero.mp (norm_eq_zero.mp hdn)
      have huₗ_eq : uₗ = resolventH10 hl hE O (mkPhil ε hε_pos) + resolventH10 hl hE O rlL2 := by
        have hdiff : ∀ v : H10Space k l O,
            energyForm k E l O v (uₗ - (resolventH10 hl hE O (mkPhil ε hε_pos) + resolventH10 hl hE O rlL2)) = 0 := by
          intro v
          rw [map_sub, map_add, resolventH10_spec, resolventH10_spec, SobolevSlab.energyForm_symm (u := v) (v := uₗ),
            energyForm_eq_integral_laplacian hαₗ_cd hαₗ_cs g huₗ v, ← inner_add_right, L2.inner_def]
          have hzero := toL2SlabCLM_zero_outside v
          have hae : (fun p : SlabPoint k =>
              ⟪(toL2SlabCLM k l O v : SlabPoint k → ℝ) p, ((mkPhil ε hε_pos + rlL2 : L2Slab k) : SlabPoint k → ℝ) p⟫) =ᵐ[volume]
              fun p => (toL2SlabCLM k l O v : SlabPoint k → ℝ) p *
                (deriv (deriv αₗ) p.1 * g.toFun p.2 + αₗ p.1 * (lapPlane g.toFun p.2 + E * g.toFun p.2)) := by
            filter_upwards [Lp.coeFn_add (mkPhil ε hε_pos) rlL2,
              MemLp.coeFn_toLp (hphil_mem ε hε_pos), MemLp.coeFn_toLp hrl_mem, hzero] with p hadd hphi hrl hzv
            rw [hadd, Pi.add_apply]
            change ⟪(toL2SlabCLM k l O v : SlabPoint k → ℝ) p,
              (((hphil_mem ε hε_pos).toLp (philFun ε) : SlabPoint k → ℝ) p + (hrl_mem.toLp rlfun : SlabPoint k → ℝ) p)⟫ = _
            rw [hphi, hrl, RCLike.inner_apply, conj_trivial]
            by_cases hpG : p ∈ slabInterior l O
            · have hpl : p.1 < l := hpG.2.1.2
              simp only [philFun, hpl, ↓reduceIte, rlfun, Hg, hαₗ'']; ring
            · rw [hzv hpG]; simp
          rw [integral_congr_ae hae, sub_self]
        set d := uₗ - (resolventH10 hl hE O (mkPhil ε hε_pos) + resolventH10 hl hE O rlL2)
        have h0 := hdiff d
        have hle := hcoer d
        rw [h0] at hle
        have hdn : ‖d‖ = 0 := by
          by_contra hne
          have hpos : 0 < ‖d‖ := lt_of_le_of_ne (norm_nonneg d) (Ne.symm hne)
          nlinarith [mul_pos hc_pos (mul_pos hpos hpos)]
        exact sub_eq_zero.mp (norm_eq_zero.mp hdn)
      -- Bound the H10 norms of R_E (mkPhi0 ε), R_E (mkPhil ε), R_E (r0L2), R_E (rlL2) using our trace bounds!
      have h_int_sqrt : ∫ t in (0 : ℝ)..ε, Real.sqrt t ≤ ε * Real.sqrt ε := by
        calc ∫ t in (0 : ℝ)..ε, Real.sqrt t
            ≤ ∫ _t in (0 : ℝ)..ε, Real.sqrt ε :=
              intervalIntegral.integral_mono_on hε_pos.le
                (Real.continuous_sqrt.intervalIntegrable 0 ε) intervalIntegrable_const
                fun t ht => Real.sqrt_le_sqrt ht.2
          _ = ε * Real.sqrt ε := by simp
      have hnorm_of_dual : ∀ (ψ : L2Slab k) (B : ℝ), 0 ≤ B →
          (∀ v : H10Space k l O, |⟪toL2SlabCLM k l O v, ψ⟫| ≤ B * ‖v‖) →
          ‖resolventH10 hl hE O ψ‖ ≤ B / c_coer := fun ψ B hB hdu => by
        set w := resolventH10 hl hE O ψ
        have h1 : c_coer * ‖w‖ * ‖w‖ ≤ B * ‖w‖ := by
          have hQ := hcoer w
          rw [resolventH10_spec] at hQ
          exact hQ.trans ((le_abs_self _).trans (hdu w))
        by_cases hw0 : ‖w‖ = 0
        · rw [hw0]; positivity
        · have hwp : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0)
          rw [le_div_iff₀ hc_pos]; nlinarith
      -- Notice mkPhi0 ε agrees on slabInterior l O with a continuous product supported in [0, ε]!
      have hphi0_norm : ‖resolventH10 hl hE O (mkPhi0 ε hε_pos)‖ ≤ (M₂ * Nf / Real.sqrt ε) / c_coer := by
        refine hnorm_of_dual _ _ (by positivity) fun v => ?_
        -- On slabInterior, p.1 > 0 so mkPhi0 ε agrees with β₀(p.1) * f(p.2) where β₀(t) = ε⁻² etaCutoff''(t/ε) * 1_{t ≥ 0} (continuous since etaCutoff'' = 0 on (0, 1/3)!)
        let β₀ : ℝ → ℝ := fun t => if 0 < t then ε⁻¹ ^ 2 * deriv (deriv etaCutoff) (t / ε) else 0
        have hβ₀_cont : Continuous β₀ := by
          rw [continuous_iff_continuousAt]
          intro t
          by_cases ht : t < ε / 4
          · have hev : β₀ =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
              filter_upwards [Iio_mem_nhds ht] with s hs
              by_cases hs0 : 0 < s
              · have hs' : s < ε / 4 := hs
                have hle : s / ε ≤ 1 / 3 := (div_le_iff₀ hε_pos).mpr (by linarith)
                simp [β₀, hs0, deriv_deriv_etaCutoff_of_pos (div_pos hs0 hε_pos), etaBump_zero_of_le _ hle]
              · simp [β₀, hs0]
            exact continuousAt_const.congr hev.symm
          · push Not at ht
            have hev : β₀ =ᶠ[𝓝 t] fun s => ε⁻¹ ^ 2 * deriv (deriv etaCutoff) (s / ε) := by
              filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < t by linarith)] with s hs
              have hs' : 0 < s := hs
              simp [β₀, hs']
            exact ((continuous_const.mul (hcont_eta''.comp (continuous_id.div_const ε))).continuousAt).congr hev.symm
        have hβ₀_supp : ∀ t, t ∉ Set.Icc 0 ε → β₀ t = 0 := fun t ht => by
          by_cases ht0 : 0 < t
          · have hgt : ε < t := by by_contra hle; push Not at hle; exact ht ⟨ht0.le, hle⟩
            have h1 : 1 < t / ε := (one_lt_div hε_pos).mpr hgt
            simp [β₀, ht0, deriv_deriv_etaCutoff_of_pos (div_pos ht0 hε_pos), etaBump_zero_of_ge _ h1.le]
          · simp [β₀, ht0]
        have hbd := abs_inner_toL2SlabCLM_prod_le hl hε_pos (by linarith) hβ₀_cont hβ₀_supp
          f.contDiff.continuous f.hasCompactSupport v
        have hβ₀_mem : MemLp (fun p : SlabPoint k => β₀ p.1 * f.toFun p.2) 2 volume :=
          ((hβ₀_cont.comp continuous_fst).mul (f.contDiff.continuous.comp continuous_snd)).memLp_of_hasCompactSupport
            (HasCompactSupport.of_support_subset_isCompact ((isCompact_Icc (a := (0 : ℝ)) (b := ε)).prod f.hasCompactSupport) fun p hp => by
              rw [Function.mem_support] at hp
              exact ⟨by by_contra hnot; exact hp (by simp [hβ₀_supp p.1 hnot]),
                subset_tsupport _ (right_ne_zero_of_mul hp)⟩)
        have hsame : mkPhi0 ε hε_pos = hβ₀_mem.toLp _ := by
          apply Lp.ext
          filter_upwards [MemLp.coeFn_toLp (hphi0_mem ε hε_pos), MemLp.coeFn_toLp hβ₀_mem] with p h1 h2
          change ((hphi0_mem ε hε_pos).toLp (phi0Fun ε) : SlabPoint k → ℝ) p = (hβ₀_mem.toLp _ : SlabPoint k → ℝ) p
          rw [h1, h2]; by_cases hp : (0 : ℝ) < p.1 <;> simp [phi0Fun, β₀, hp]
        rw [hsame]
        have hint_β : ∫ t in (0 : ℝ)..ε, Real.sqrt t * |β₀ t| ≤ M₂ / Real.sqrt ε := by
          have h1 : ∫ t in (0 : ℝ)..ε, Real.sqrt t * |β₀ t| ≤
              ∫ t in (0 : ℝ)..ε, Real.sqrt t * (ε⁻¹ ^ 2 * M₂) := by
            refine intervalIntegral.integral_mono_on hε_pos.le
              ((Real.continuous_sqrt.mul hβ₀_cont.abs).intervalIntegrable 0 ε)
              ((Real.continuous_sqrt.mul continuous_const).intervalIntegrable 0 ε) fun t ht => ?_
            refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg t)
            by_cases ht0 : 0 < t
            · simp only [β₀, ht0, ↓reduceIte, abs_mul, abs_pow, abs_inv, abs_of_pos hε_pos]
              exact mul_le_mul_of_nonneg_left (hM₂ _) (by positivity)
            · simp only [β₀, ht0, ↓reduceIte, abs_zero]; positivity
          rw [intervalIntegral.integral_mul_const] at h1
          have h2 : (ε * Real.sqrt ε) * (ε⁻¹ ^ 2 * M₂) = M₂ / Real.sqrt ε := by
            have hsq : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε_pos.le
            have hsne : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε_pos).ne'
            field_simp [hε_pos.ne', hsne]
            nlinarith [hsq]
          calc ∫ t in (0 : ℝ)..ε, Real.sqrt t * |β₀ t|
              ≤ (∫ t in (0 : ℝ)..ε, Real.sqrt t) * (ε⁻¹ ^ 2 * M₂) := h1
            _ ≤ (ε * Real.sqrt ε) * (ε⁻¹ ^ 2 * M₂) := mul_le_mul_of_nonneg_right h_int_sqrt (by positivity)
            _ = M₂ / Real.sqrt ε := h2
        calc |⟪toL2SlabCLM k l O v, _⟫|
            ≤ ‖v‖ * Nf * ∫ t in (0 : ℝ)..ε, Real.sqrt t * |β₀ t| := hbd
          _ ≤ ‖v‖ * Nf * (M₂ / Real.sqrt ε) := mul_le_mul_of_nonneg_left hint_β (by positivity)
          _ = M₂ * Nf / Real.sqrt ε * ‖v‖ := by ring
      have hphil_norm : ‖resolventH10 hl hE O (mkPhil ε hε_pos)‖ ≤ (M₂ * Ng / Real.sqrt ε) / c_coer := by
        refine hnorm_of_dual _ _ (by positivity) fun v => ?_
        let βₗ : ℝ → ℝ := fun t => if t < l then ε⁻¹ ^ 2 * deriv (deriv etaCutoff) ((l - t) / ε) else 0
        have hβₗ_cont : Continuous βₗ := by
          rw [continuous_iff_continuousAt]
          intro t
          by_cases ht : l - ε / 4 < t
          · have hev : βₗ =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
              filter_upwards [Ioi_mem_nhds ht] with s hs
              by_cases hsl : s < l
              · have hs' : l - ε / 4 < s := hs
                have hle : (l - s) / ε ≤ 1 / 3 := (div_le_iff₀ hε_pos).mpr (by linarith)
                simp [βₗ, hsl, deriv_deriv_etaCutoff_of_pos (div_pos (sub_pos.mpr hsl) hε_pos),
                  etaBump_zero_of_le _ hle]
              · simp [βₗ, hsl]
            exact continuousAt_const.congr hev.symm
          · push Not at ht
            have hev : βₗ =ᶠ[𝓝 t] fun s => ε⁻¹ ^ 2 * deriv (deriv etaCutoff) ((l - s) / ε) := by
              filter_upwards [Iio_mem_nhds (show t < l by linarith)] with s hs
              have hs' : s < l := hs
              simp [βₗ, hs']
            exact ((continuous_const.mul (hcont_eta''.comp ((continuous_const.sub continuous_id).div_const ε))).continuousAt).congr hev.symm
        have hβₗ_supp : ∀ t, t ∉ Set.Icc (l - ε) l → βₗ t = 0 := fun t ht => by
          by_cases hsl : t < l
          · have hlt : t < l - ε := by by_contra hge; push Not at hge; exact ht ⟨hge, hsl.le⟩
            have h1 : 1 < (l - t) / ε := (one_lt_div hε_pos).mpr (by linarith)
            simp [βₗ, hsl, deriv_deriv_etaCutoff_of_pos (div_pos (sub_pos.mpr hsl) hε_pos),
              etaBump_zero_of_ge _ h1.le]
          · simp [βₗ, hsl]
        have hbd := abs_inner_toL2SlabCLM_prod_top_le hl hε_pos (by linarith) hβₗ_cont hβₗ_supp
          g.contDiff.continuous g.hasCompactSupport v
        have hβₗ_mem : MemLp (fun p : SlabPoint k => βₗ p.1 * g.toFun p.2) 2 volume :=
          ((hβₗ_cont.comp continuous_fst).mul (g.contDiff.continuous.comp continuous_snd)).memLp_of_hasCompactSupport
            (HasCompactSupport.of_support_subset_isCompact ((isCompact_Icc (a := l - ε) (b := l)).prod g.hasCompactSupport) fun p hp => by
              rw [Function.mem_support] at hp
              exact ⟨by by_contra hnot; exact hp (by simp [hβₗ_supp p.1 hnot]),
                subset_tsupport _ (right_ne_zero_of_mul hp)⟩)
        have hsame : mkPhil ε hε_pos = hβₗ_mem.toLp _ := by
          apply Lp.ext
          filter_upwards [MemLp.coeFn_toLp (hphil_mem ε hε_pos), MemLp.coeFn_toLp hβₗ_mem] with p h1 h2
          change ((hphil_mem ε hε_pos).toLp (philFun ε) : SlabPoint k → ℝ) p = (hβₗ_mem.toLp _ : SlabPoint k → ℝ) p
          rw [h1, h2]; by_cases hp : p.1 < l <;> simp [philFun, βₗ, hp]
        rw [hsame]
        have hint_β : ∫ s in (0 : ℝ)..ε, Real.sqrt s * |βₗ (l - s)| ≤ M₂ / Real.sqrt ε := by
          have h1 : ∫ s in (0 : ℝ)..ε, Real.sqrt s * |βₗ (l - s)| ≤
              ∫ s in (0 : ℝ)..ε, Real.sqrt s * (ε⁻¹ ^ 2 * M₂) := by
            refine intervalIntegral.integral_mono_on hε_pos.le
              ((Real.continuous_sqrt.mul (hβₗ_cont.comp (continuous_const.sub continuous_id)).abs).intervalIntegrable 0 ε)
              ((Real.continuous_sqrt.mul continuous_const).intervalIntegrable 0 ε) fun s hs => ?_
            refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg s)
            by_cases hs0 : 0 < s
            · have hsl : l - s < l := by linarith
              simp only [βₗ, hsl, ↓reduceIte, sub_sub_cancel, abs_mul, abs_pow, abs_inv, abs_of_pos hε_pos]
              exact mul_le_mul_of_nonneg_left (hM₂ _) (by positivity)
            · have hsl : ¬ (l - s < l) := by linarith [hs.1]
              simp only [βₗ, hsl, ↓reduceIte, abs_zero]; positivity
          rw [intervalIntegral.integral_mul_const] at h1
          have h2 : (ε * Real.sqrt ε) * (ε⁻¹ ^ 2 * M₂) = M₂ / Real.sqrt ε := by
            have hsq : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε_pos.le
            have hsne : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε_pos).ne'
            field_simp [hε_pos.ne', hsne]
            nlinarith [hsq]
          calc ∫ s in (0 : ℝ)..ε, Real.sqrt s * |βₗ (l - s)|
              ≤ (∫ s in (0 : ℝ)..ε, Real.sqrt s) * (ε⁻¹ ^ 2 * M₂) := h1
            _ ≤ (ε * Real.sqrt ε) * (ε⁻¹ ^ 2 * M₂) := mul_le_mul_of_nonneg_right h_int_sqrt (by positivity)
            _ = M₂ / Real.sqrt ε := h2
        calc |⟪toL2SlabCLM k l O v, _⟫|
            ≤ ‖v‖ * Ng * ∫ s in (0 : ℝ)..ε, Real.sqrt s * |βₗ (l - s)| := hbd
          _ ≤ ‖v‖ * Ng * (M₂ / Real.sqrt ε) := mul_le_mul_of_nonneg_left hint_β (by positivity)
          _ = M₂ * Ng / Real.sqrt ε * ‖v‖ := by ring
      -- For r0L2 and rlL2: bound ⟪J v, r0L2⟫ directly by ‖v‖ * NHf * M₀ * ε * √ε!
      -- Note: (if 0 < t then α₀ t else 0) is discontinuous at 0, so approximate from above by |α₀ t| on [0, ε]!
      have hr0_norm : ‖resolventH10 hl hE O r0L2‖ ≤ (M₀ * NHf * (ε * Real.sqrt ε)) / c_coer := by
        refine hnorm_of_dual _ _ (by positivity) fun v => ?_
        -- Prove |⟪J v, r0L2⟫| ≤ ‖v‖ * NHf * (M₀ * ε * √ε) by induction on v (density of C_c^∞(G))
        have hstep : ∀ w : SlabTestFn k (slabInterior l O),
            |⟪toL2SlabCLM k l O (toH10 w), r0L2⟫| ≤ M₀ * NHf * (ε * Real.sqrt ε) * ‖toH10 w‖ := fun w => by
          rw [L2.inner_def]
          have hnorm_w : ‖toH10 w‖ = ‖w‖ := UniformSpace.Completion.norm_coe w
          rw [hnorm_w]
          have hae : (fun p : SlabPoint k =>
              ⟪(toL2SlabCLM k l O (toH10 w) : SlabPoint k → ℝ) p, (r0L2 : SlabPoint k → ℝ) p⟫) =ᵐ[volume]
              fun p => w.toFun p * r0fun p := by
            filter_upwards [toL2SlabCLM_toH10 w, MemLp.coeFn_toLp hr0_mem] with p h1 h2
            rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
          change |∫ p : SlabPoint k, ⟪(toL2SlabCLM k l O (toH10 w) : SlabPoint k → ℝ) p, (r0L2 : SlabPoint k → ℝ) p⟫| ≤ _
          rw [integral_congr_ae hae]
          have hFub : Integrable (fun p : SlabPoint k => w.toFun p * r0fun p) :=
            (w.contDiff.continuous.memLp_of_hasCompactSupport (p := 2) (μ := (volume : Measure (SlabPoint k))) w.hasCompactSupport).integrable_mul hr0_mem
          rw [Measure.volume_eq_prod, integral_prod _ hFub]
          have hslice : ∀ t : ℝ,
              |∫ y : Euc k, w.toFun (t, y) * r0fun (t, y)| ≤
              (Set.Icc 0 ε).indicator (fun t => (‖w‖ * NHf * M₀) * Real.sqrt t) t := fun t => by
            by_cases ht : t ∈ Set.Icc 0 ε
            · rw [Set.indicator_of_mem ht]
              by_cases ht0 : 0 < t
              · have hrew : (fun y : Euc k => w.toFun (t, y) * r0fun (t, y)) =
                    fun y => α₀ t * (w.toFun (t, y) * Hf y) := by ext y; simp [r0fun, ht0]; ring
                rw [hrew, integral_const_mul, abs_mul]
                have htr := SobolevTrace.norm_testTraceAt_sq_le hl ht.1 (by linarith [ht.2]) w
                let wtL2 : L2Plane k := SobolevTrace.testTraceAt t w
                let hL2 : L2Plane k := MemLp.toLp Hf (hHf_cont.memLp_of_hasCompactSupport hHf_cs)
                have hwt_cs : HasCompactSupport (fun y : Euc k => w.toFun (t, y)) :=
                  HasCompactSupport.of_support_subset_isCompact (w.hasCompactSupport.image continuous_snd)
                    fun y hy => ⟨(t, y), subset_tsupport _ hy, rfl⟩
                have hwt_mem : MemLp (fun y : Euc k => w.toFun (t, y)) 2 volume :=
                  (w.contDiff.comp (contDiff_const.prodMk contDiff_id)).continuous.memLp_of_hasCompactSupport hwt_cs
                have hinner_eq : ∫ y : Euc k, w.toFun (t, y) * Hf y = ⟪wtL2, hL2⟫ := by
                  rw [L2.inner_def]; refine integral_congr_ae ?_
                  filter_upwards [MemLp.coeFn_toLp hwt_mem,
                    MemLp.coeFn_toLp (hHf_cont.memLp_of_hasCompactSupport hHf_cs)] with y h1 h2
                  change w.toFun (t, y) * Hf y = ⟪(hwt_mem.toLp _ : Euc k → ℝ) y, (hL2 : Euc k → ℝ) y⟫
                  rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
                have hwt_norm : ‖wtL2‖ ≤ Real.sqrt t * ‖w‖ := by
                  have hsq : ‖wtL2‖ ^ 2 ≤ (Real.sqrt t * ‖w‖) ^ 2 := by rw [mul_pow, Real.sq_sqrt ht.1]; exact htr
                  nlinarith [norm_nonneg wtL2, mul_nonneg (Real.sqrt_nonneg t) (norm_nonneg w)]
                have hh_norm : ‖hL2‖ = NHf := by
                  have hsq : ‖hL2‖ ^ 2 = ∫ y : Euc k, Hf y ^ 2 := by
                    rw [← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae ?_
                    filter_upwards [MemLp.coeFn_toLp (hHf_cont.memLp_of_hasCompactSupport hHf_cs)] with y hy
                    rw [hy, RCLike.inner_apply, conj_trivial, sq]
                  dsimp only [NHf]; rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
                calc |α₀ t| * |∫ y : Euc k, w.toFun (t, y) * Hf y|
                    = |α₀ t| * |⟪wtL2, hL2⟫| := by rw [hinner_eq]
                  _ ≤ M₀ * (‖wtL2‖ * ‖hL2‖) := mul_le_mul (hM₀ _) (abs_real_inner_le_norm _ _) (abs_nonneg _) hM₀_nn
                  _ ≤ M₀ * ((Real.sqrt t * ‖w‖) * NHf) := by rw [hh_norm]; gcongr
                  _ = ‖w‖ * NHf * M₀ * Real.sqrt t := by ring
              · simp [r0fun, ht0]; positivity
            · rw [Set.indicator_of_notMem ht]
              have h0 : ∀ y, r0fun (t, y) = 0 := fun y => by
                by_cases ht0 : 0 < t
                · have hgt : ε < t := by by_contra h; push Not at h; exact ht ⟨ht0.le, h⟩
                  simp [r0fun, ht0, α₀, etaCutoff_eq_zero_of_ge ((one_le_div hε_pos).mpr hgt.le)]
                · simp [r0fun, ht0]
              simp [h0]
          have hint_rhs : Integrable ((Set.Icc 0 ε).indicator (fun t => (‖w‖ * NHf * M₀) * Real.sqrt t)) :=
            ((continuous_const.mul Real.continuous_sqrt).continuousOn.integrableOn_compact isCompact_Icc).integrable_indicator measurableSet_Icc
          calc |∫ t : ℝ, ∫ y : Euc k, w.toFun (t, y) * r0fun (t, y)|
              ≤ ∫ t : ℝ, |∫ y : Euc k, w.toFun (t, y) * r0fun (t, y)| := abs_integral_le_integral_abs
            _ ≤ ∫ t : ℝ, (Set.Icc 0 ε).indicator (fun t => (‖w‖ * NHf * M₀) * Real.sqrt t) t :=
                integral_mono hFub.integral_prod_left.abs hint_rhs hslice
            _ = (‖w‖ * NHf * M₀) * ∫ t in (0 : ℝ)..ε, Real.sqrt t := by
                rw [integral_indicator measurableSet_Icc, intervalIntegral.integral_of_le hε_pos.le,
                  MeasureTheory.integral_Icc_eq_integral_Ioc, integral_const_mul]
            _ ≤ (‖w‖ * NHf * M₀) * (ε * Real.sqrt ε) := mul_le_mul_of_nonneg_left h_int_sqrt (by positivity)
            _ = M₀ * NHf * (ε * Real.sqrt ε) * ‖w‖ := by ring
        induction v using UniformSpace.Completion.induction_on with
        | hp =>
          exact isClosed_le (continuous_abs.comp (continuous_inner.comp ((toL2SlabCLM k l O).continuous.prodMk continuous_const)))
            (continuous_const.mul continuous_norm)
        | ih w => exact hstep w
      have hrl_norm : ‖resolventH10 hl hE O rlL2‖ ≤ (M₀ * NHg * (ε * Real.sqrt ε)) / c_coer := by
        refine hnorm_of_dual _ _ (by positivity) fun v => ?_
        have hstep : ∀ w : SlabTestFn k (slabInterior l O),
            |⟪toL2SlabCLM k l O (toH10 w), rlL2⟫| ≤ M₀ * NHg * (ε * Real.sqrt ε) * ‖toH10 w‖ := fun w => by
          rw [L2.inner_def]
          have hnorm_w : ‖toH10 w‖ = ‖w‖ := UniformSpace.Completion.norm_coe w
          rw [hnorm_w]
          have hae : (fun p : SlabPoint k =>
              ⟪(toL2SlabCLM k l O (toH10 w) : SlabPoint k → ℝ) p, (rlL2 : SlabPoint k → ℝ) p⟫) =ᵐ[volume]
              fun p => w.toFun p * rlfun p := by
            filter_upwards [toL2SlabCLM_toH10 w, MemLp.coeFn_toLp hrl_mem] with p h1 h2
            rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
          change |∫ p : SlabPoint k, ⟪(toL2SlabCLM k l O (toH10 w) : SlabPoint k → ℝ) p, (rlL2 : SlabPoint k → ℝ) p⟫| ≤ _
          rw [integral_congr_ae hae]
          have hFub : Integrable (fun p : SlabPoint k => w.toFun p * rlfun p) :=
            (w.contDiff.continuous.memLp_of_hasCompactSupport (p := 2) (μ := (volume : Measure (SlabPoint k))) w.hasCompactSupport).integrable_mul hrl_mem
          let w' := SobolevTrace.reflectTestFn l O w
          have hnorm_w' : ‖w'‖ = ‖w‖ := by
            have hsq : ‖w'‖ ^ 2 = ‖w‖ ^ 2 := by
              rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
              change h1Inner w'.toFun w'.toFun = h1Inner w.toFun w.toFun
              have h1 := SobolevTrace.slabForm_reflect (-1) l
                ((w.contDiff.of_le (by simp)).differentiable one_ne_zero)
                ((w.contDiff.of_le (by simp)).differentiable one_ne_zero)
              have h2 : ∀ (u : SlabPoint k → ℝ), slabForm (-1) u u = h1Inner u u := fun u => by
                unfold slabForm h1Inner; congr 1; ext p; ring
              rw [← h2, ← h2]; exact h1
            nlinarith [norm_nonneg w', norm_nonneg w]
          have hmp : MeasurePreserving (fun p : SlabPoint k => (l - p.1, p.2)) volume volume :=
            (Measure.measurePreserving_sub_left volume l).prod (MeasurePreserving.id volume)
          let e : SlabPoint k ≃ᵐ SlabPoint k :=
            (MeasurableEquiv.subLeft l).prodCongr (MeasurableEquiv.refl (Euc k))
          have hrefl_int : ∫ p : SlabPoint k, w.toFun p * rlfun p =
              ∫ p : SlabPoint k, w'.toFun p * ((if 0 < p.1 then α₀ p.1 else 0) * Hg p.2) := by
            rw [← hmp.integral_comp' (f := e) (fun p => w.toFun p * rlfun p)]
            refine integral_congr_ae (Eventually.of_forall fun p => ?_)
            change w.toFun (l - p.1, p.2) * ((if l - p.1 < l then etaCutoff ((l - (l - p.1)) / ε) else 0) * Hg p.2) = _
            have hiff : l - p.1 < l ↔ 0 < p.1 := by constructor <;> intro h <;> linarith
            simp [w', SobolevTrace.reflectTestFn, α₀, hiff]
          rw [hrefl_int]
          have hFub' : Integrable (fun p : SlabPoint k => w'.toFun p * ((if 0 < p.1 then α₀ p.1 else 0) * Hg p.2)) :=
            (w'.contDiff.continuous.memLp_of_hasCompactSupport (p := 2) (μ := (volume : Measure (SlabPoint k))) w'.hasCompactSupport).integrable_mul
              (((((hα₀_cd.continuous.comp continuous_fst).mul (hHg_cont.comp continuous_snd)).memLp_of_hasCompactSupport
                (p := 2) (μ := (volume : Measure (SlabPoint k)))
                (HasCompactSupport.of_support_subset_isCompact (hα₀_cs.prod hHg_cs) fun p hp => by
                  rw [Function.mem_support] at hp
                  exact ⟨subset_tsupport _ (left_ne_zero_of_mul hp), subset_tsupport _ (right_ne_zero_of_mul hp)⟩)).indicator
                hmeas_pos.nullMeasurableSet).ae_eq (Eventually.of_forall fun p => by by_cases hp : (0 : ℝ) < p.1 <;> simp [hp]))
          rw [Measure.volume_eq_prod, integral_prod _ hFub']
          have hslice : ∀ t : ℝ,
              |∫ y : Euc k, w'.toFun (t, y) * ((if 0 < t then α₀ t else 0) * Hg y)| ≤
              (Set.Icc 0 ε).indicator (fun t => (‖w'‖ * NHg * M₀) * Real.sqrt t) t := fun t => by
            by_cases ht : t ∈ Set.Icc 0 ε
            · rw [Set.indicator_of_mem ht]
              by_cases ht0 : 0 < t
              · have hrew : (fun y : Euc k => w'.toFun (t, y) * ((if 0 < t then α₀ t else 0) * Hg y)) =
                    fun y => α₀ t * (w'.toFun (t, y) * Hg y) := by ext y; simp [ht0]; ring
                rw [hrew, integral_const_mul, abs_mul]
                have htr := SobolevTrace.norm_testTraceAt_sq_le hl ht.1 (by linarith [ht.2]) w'
                let wtL2 : L2Plane k := SobolevTrace.testTraceAt t w'
                let hL2 : L2Plane k := MemLp.toLp Hg (hHg_cont.memLp_of_hasCompactSupport hHg_cs)
                have hwt_cs : HasCompactSupport (fun y : Euc k => w'.toFun (t, y)) :=
                  HasCompactSupport.of_support_subset_isCompact (w'.hasCompactSupport.image continuous_snd)
                    fun y hy => ⟨(t, y), subset_tsupport _ hy, rfl⟩
                have hwt_mem : MemLp (fun y : Euc k => w'.toFun (t, y)) 2 volume :=
                  (w'.contDiff.comp (contDiff_const.prodMk contDiff_id)).continuous.memLp_of_hasCompactSupport hwt_cs
                have hinner_eq : ∫ y : Euc k, w'.toFun (t, y) * Hg y = ⟪wtL2, hL2⟫ := by
                  rw [L2.inner_def]; refine integral_congr_ae ?_
                  filter_upwards [MemLp.coeFn_toLp hwt_mem,
                    MemLp.coeFn_toLp (hHg_cont.memLp_of_hasCompactSupport hHg_cs)] with y h1 h2
                  change w'.toFun (t, y) * Hg y = ⟪(hwt_mem.toLp _ : Euc k → ℝ) y, (hL2 : Euc k → ℝ) y⟫
                  rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
                have hwt_norm : ‖wtL2‖ ≤ Real.sqrt t * ‖w'‖ := by
                  have hsq : ‖wtL2‖ ^ 2 ≤ (Real.sqrt t * ‖w'‖) ^ 2 := by rw [mul_pow, Real.sq_sqrt ht.1]; exact htr
                  nlinarith [norm_nonneg wtL2, mul_nonneg (Real.sqrt_nonneg t) (norm_nonneg w')]
                have hh_norm : ‖hL2‖ = NHg := by
                  have hsq : ‖hL2‖ ^ 2 = ∫ y : Euc k, Hg y ^ 2 := by
                    rw [← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae ?_
                    filter_upwards [MemLp.coeFn_toLp (hHg_cont.memLp_of_hasCompactSupport hHg_cs)] with y hy
                    rw [hy, RCLike.inner_apply, conj_trivial, sq]
                  dsimp only [NHg]; rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
                calc |α₀ t| * |∫ y : Euc k, w'.toFun (t, y) * Hg y|
                    = |α₀ t| * |⟪wtL2, hL2⟫| := by rw [hinner_eq]
                  _ ≤ M₀ * (‖wtL2‖ * ‖hL2‖) := mul_le_mul (hM₀ _) (abs_real_inner_le_norm _ _) (abs_nonneg _) hM₀_nn
                  _ ≤ M₀ * ((Real.sqrt t * ‖w'‖) * NHg) := by rw [hh_norm]; gcongr
                  _ = ‖w'‖ * NHg * M₀ * Real.sqrt t := by ring
              · simp [ht0]; positivity
            · rw [Set.indicator_of_notMem ht]
              have h0 : ∀ y, (if 0 < t then α₀ t else 0) * Hg y = 0 := fun y => by
                by_cases ht0 : 0 < t
                · have hgt : ε < t := by by_contra h; push Not at h; exact ht ⟨ht0.le, h⟩
                  simp [ht0, α₀, etaCutoff_eq_zero_of_ge ((one_le_div hε_pos).mpr hgt.le)]
                · simp [ht0]
              simp [h0]
          have hint_rhs : Integrable ((Set.Icc 0 ε).indicator (fun t => (‖w'‖ * NHg * M₀) * Real.sqrt t)) :=
            ((continuous_const.mul Real.continuous_sqrt).continuousOn.integrableOn_compact isCompact_Icc).integrable_indicator measurableSet_Icc
          calc |∫ t : ℝ, ∫ y : Euc k, w'.toFun (t, y) * ((if 0 < t then α₀ t else 0) * Hg y)|
              ≤ ∫ t : ℝ, |∫ y : Euc k, w'.toFun (t, y) * ((if 0 < t then α₀ t else 0) * Hg y)| := abs_integral_le_integral_abs
            _ ≤ ∫ t : ℝ, (Set.Icc 0 ε).indicator (fun t => (‖w'‖ * NHg * M₀) * Real.sqrt t) t :=
                integral_mono hFub'.integral_prod_left.abs hint_rhs hslice
            _ = (‖w'‖ * NHg * M₀) * ∫ t in (0 : ℝ)..ε, Real.sqrt t := by
                rw [integral_indicator measurableSet_Icc, intervalIntegral.integral_of_le hε_pos.le,
                  MeasureTheory.integral_Icc_eq_integral_Ioc, integral_const_mul]
            _ ≤ (‖w'‖ * NHg * M₀) * (ε * Real.sqrt ε) := mul_le_mul_of_nonneg_left h_int_sqrt (by positivity)
            _ = M₀ * NHg * (ε * Real.sqrt ε) * ‖w‖ := by rw [hnorm_w']; ring
        induction v using UniformSpace.Completion.induction_on with
        | hp =>
          exact isClosed_le (continuous_abs.comp (continuous_inner.comp ((toL2SlabCLM k l O).continuous.prodMk continuous_const)))
            (continuous_const.mul continuous_norm)
        | ih w => exact hstep w
      -- Now combine!
      rw [endPairing_eq hl hE hO.1 f g hη₀_lift hηₗ_lift hu₀ huₗ, hu₀_eq, huₗ_eq]
      set p0 := resolventH10 hl hE O (mkPhi0 ε hε_pos)
      set pl := resolventH10 hl hE O (mkPhil ε hε_pos)
      set q0 := resolventH10 hl hE O r0L2
      set ql := resolventH10 hl hE O rlL2
      have hmain : ⟪mkPhil ε hε_pos, resolventL2 hl hE O (mkPhi0 ε hε_pos)⟫ =
          energyForm k E l O pl p0 := by
        change ⟪mkPhil ε hε_pos, toL2SlabCLM k l O p0⟫ = _
        rw [real_inner_comm, ← resolventH10_spec hl hE O (mkPhil ε hε_pos) p0, SobolevSlab.energyForm_symm]
      have hexp_Q : energyForm k E l O (pl + ql) (p0 + q0) =
          energyForm k E l O pl p0 + energyForm k E l O pl q0 +
            (energyForm k E l O ql p0 + energyForm k E l O ql q0) := by
        have hL : ∀ x, energyForm k E l O (pl + ql) x = energyForm k E l O pl x + energyForm k E l O ql x := fun x => by
          rw [map_add]; rfl
        rw [map_add, hL, hL]
        ring
      rw [hmain, hexp_Q]
      have hdiff_eq : energyForm k E l O pl p0 -
          (energyForm k E l O pl p0 + energyForm k E l O pl q0 +
            (energyForm k E l O ql p0 + energyForm k E l O ql q0)) =
          -(energyForm k E l O ql (p0 + q0) + energyForm k E l O pl q0) := by
        rw [map_add]; ring
      rw [hdiff_eq, abs_neg]
      have h1 : |energyForm k E l O ql (p0 + q0)| ≤ (1 + |E|) * ‖ql‖ * (‖p0‖ + ‖q0‖) :=
        (abs_energyForm_le_local ql (p0 + q0)).trans
          (mul_le_mul_of_nonneg_left (norm_add_le p0 q0) (by positivity))
      have h2 : |energyForm k E l O pl q0| ≤ (1 + |E|) * ‖pl‖ * ‖q0‖ := abs_energyForm_le_local pl q0
      have hsqε : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε_pos.le
      have hε_le_sqrt : ε * Real.sqrt ε ≤ 1 / Real.sqrt ε := by
        have h1' : ε ^ 2 ≤ 1 := by nlinarith
        have h2' : ε * Real.sqrt ε * Real.sqrt ε = ε ^ 2 := by rw [mul_assoc, hsqε]; ring
        rw [le_div_iff₀ (Real.sqrt_pos.mpr hε_pos), h2']; exact h1'
      have hp0_q0 : ‖p0‖ + ‖q0‖ ≤ ((M₂ * Nf + M₀ * NHf) / Real.sqrt ε) / c_coer := by
        have hq0_le : (M₀ * NHf * (ε * Real.sqrt ε)) / c_coer ≤ (M₀ * NHf / Real.sqrt ε) / c_coer := by
          gcongr
          calc M₀ * NHf * (ε * Real.sqrt ε) ≤ M₀ * NHf * (1 / Real.sqrt ε) :=
                mul_le_mul_of_nonneg_left hε_le_sqrt (by positivity)
            _ = M₀ * NHf / Real.sqrt ε := by ring
        have hsum : (M₂ * Nf / Real.sqrt ε) / c_coer + (M₀ * NHf / Real.sqrt ε) / c_coer =
            ((M₂ * Nf + M₀ * NHf) / Real.sqrt ε) / c_coer := by ring
        linarith [hphi0_norm, hr0_norm]
      have hterm1 : ‖ql‖ * (‖p0‖ + ‖q0‖) ≤ (M₀ * NHg * (M₂ * Nf + M₀ * NHf) / c_coer ^ 2) * ε := by
        calc ‖ql‖ * (‖p0‖ + ‖q0‖)
            ≤ ((M₀ * NHg * (ε * Real.sqrt ε)) / c_coer) * (((M₂ * Nf + M₀ * NHf) / Real.sqrt ε) / c_coer) :=
              mul_le_mul hrl_norm hp0_q0 (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
          _ = (M₀ * NHg * (M₂ * Nf + M₀ * NHf) / c_coer ^ 2) * ε := by
              have hsne : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε_pos).ne'
              field_simp [hsne, hc_pos.ne']
      have hterm2 : ‖pl‖ * ‖q0‖ ≤ (M₂ * Ng * (M₀ * NHf) / c_coer ^ 2) * ε := by
        calc ‖pl‖ * ‖q0‖
            ≤ ((M₂ * Ng / Real.sqrt ε) / c_coer) * ((M₀ * NHf * (ε * Real.sqrt ε)) / c_coer) :=
              mul_le_mul hphil_norm hr0_norm (norm_nonneg _) (by positivity)
          _ = (M₂ * Ng * (M₀ * NHf) / c_coer ^ 2) * ε := by
              have hsne : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε_pos).ne'
              field_simp [hsne, hc_pos.ne']
      calc |energyForm k E l O ql (p0 + q0) + energyForm k E l O pl q0|
          ≤ |energyForm k E l O ql (p0 + q0)| + |energyForm k E l O pl q0| := abs_add_le _ _
        _ ≤ (1 + |E|) * (‖ql‖ * (‖p0‖ + ‖q0‖)) + (1 + |E|) * (‖pl‖ * ‖q0‖) := by linarith
        _ ≤ (1 + |E|) * ((M₀ * NHg * (M₂ * Nf + M₀ * NHf) / c_coer ^ 2) * ε) +
            (1 + |E|) * ((M₂ * Ng * (M₀ * NHf) / c_coer ^ 2) * ε) :=
            add_le_add (mul_le_mul_of_nonneg_left hterm1 (by positivity))
              (mul_le_mul_of_nonneg_left hterm2 (by positivity))
        _ = C_E * ε := by dsimp [C_E]; ring
    rw [Metric.tendsto_nhds]
    intro η hη
    filter_upwards [hbound, Ioo_mem_nhdsGT (show 0 < η / (C_E + 1) by positivity)] with ε h1 h2
    rw [Real.dist_eq]
    have hlt : C_E * ε < η := by
      have : C_E * ε ≤ (C_E + 1) * ε := by nlinarith [h2.1]
      have h3 := (lt_div_iff₀ (show 0 < C_E + 1 by positivity)).mp h2.2
      linarith
    exact h1.trans_lt hlt
  -- Now prove log-convexity by passing ε → 0⁺!
  intro E₀ hE₀ E₁ hE₁ θ hθ0 hθ1
  have hE₀' : E₀ < Real.pi ^ 2 / l ^ 2 := hE₀
  have hE₁' : E₁ < Real.pi ^ 2 / l ^ 2 := hE₁
  set Eθ := (1 - θ) * E₀ + θ * E₁
  have hEθ : Eθ < Real.pi ^ 2 / l ^ 2 := by
    have h1 : (1 - θ) * E₀ < (1 - θ) * (Real.pi ^ 2 / l ^ 2) := mul_lt_mul_of_pos_left hE₀' (by linarith)
    have h2 : θ * E₁ < θ * (Real.pi ^ 2 / l ^ 2) := mul_lt_mul_of_pos_left hE₁' hθ0
    dsimp [Eθ]; linarith
  simp only [hE₀', hE₁', hEθ, ↓reduceDIte]
  have hlim0 := hlim_E E₀ hE₀'
  have hlim1 := hlim_E E₁ hE₁'
  have hlimθ := hlim_E Eθ hEθ
  have hrhs_lim := (hlim0.rpow_const (p := 1 - θ) (Or.inr (by linarith))).mul
    (hlim1.rpow_const (p := θ) (Or.inr hθ0.le))
  refine le_of_tendsto_of_tendsto hlimθ hrhs_lim ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε_pos : 0 < ε := hε
  simp only [hε_pos, ↓reduceDIte]
  have hphi0_nn : 0 ≤ᵐ[volume] (mkPhi0 ε hε_pos : SlabPoint k → ℝ) := by
    filter_upwards [MemLp.coeFn_toLp (hphi0_mem ε hε_pos)] with p hp
    change 0 ≤ ((hphi0_mem ε hε_pos).toLp (phi0Fun ε) : SlabPoint k → ℝ) p; rw [hp]
    by_cases hp0 : 0 < p.1
    · simp only [phi0Fun, hp0, ↓reduceIte]
      exact mul_nonneg (mul_nonneg (sq_nonneg _) (deriv_deriv_etaCutoff_nonneg_of_pos (div_pos hp0 hε_pos))) (hf p.2)
    · simp [phi0Fun, hp0]
  have hphil_nn : 0 ≤ᵐ[volume] (mkPhil ε hε_pos : SlabPoint k → ℝ) := by
    filter_upwards [MemLp.coeFn_toLp (hphil_mem ε hε_pos)] with p hp
    change 0 ≤ ((hphil_mem ε hε_pos).toLp (philFun ε) : SlabPoint k → ℝ) p; rw [hp]
    by_cases hpl : p.1 < l
    · simp only [philFun, hpl, ↓reduceIte]
      exact mul_nonneg (mul_nonneg (sq_nonneg _) (deriv_deriv_etaCutoff_nonneg_of_pos (div_pos (sub_pos.mpr hpl) hε_pos))) (hg p.2)
    · simp [philFun, hpl]
  have hlc := resolventL2_inner_isLogConvexOn hl O (mkPhi0 ε hε_pos) (mkPhil ε hε_pos)
    hphi0_nn hphil_nn E₀ hE₀' E₁ hE₁' θ hθ0 hθ1
  change (if hE : Eθ < Real.pi ^ 2 / l ^ 2 then ⟪mkPhil ε hε_pos, resolventL2 hl hE O (mkPhi0 ε hε_pos)⟫ else 0) ≤ _ at hlc
  simpa only [hE₀', hE₁', hEθ, ↓reduceDIte] using hlc

/-- Lift energy monotonicity and log-convexity of `endPairing` to all nonnegative `L2Section` pairs. -/
private lemma transmissionOp_inner_energy_mono_and_logConvex {k : ℕ} (hk : 1 ≤ k) {l : ℝ}
    (hl : 0 < l) {O : Set (SlabPoint k)} (hO : IsBoundedOpenSlab k l O)
    (f : L2Section k (sectionAt O 0)) (g : L2Section k (sectionAt O l))
    (hf : 0 ≤ᵐ[volume] (f : Euc k → ℝ)) (hg : 0 ≤ᵐ[volume] (g : Euc k → ℝ)) :
    MonotoneOn (fun E' => ⟪g, transmissionOp k E' l O f⟫) (Set.Iio (Real.pi ^ 2 / l ^ 2)) ∧
    IsLogConvexOn (Set.Iio (Real.pi ^ 2 / l ^ 2)) (fun E' => ⟪g, transmissionOp k E' l O f⟫) := by
  obtain ⟨hS0_open, _⟩ := sectionAt_isOpen_and_finite hO ⟨le_rfl, hl.le⟩
  obtain ⟨hSl_open, _⟩ := sectionAt_isOpen_and_finite hO ⟨hl.le, le_rfl⟩
  choose fn hfn_nn hfn_lim using fun n : ℕ =>
    exists_testFnPlane_approx hS0_open f (ε := 1 / ((n : ℝ) + 1)) (by positivity)
  choose gn hgn_nn hgn_lim using fun n : ℕ =>
    exists_testFnPlane_approx hSl_open g (ε := 1 / ((n : ℝ) + 1)) (by positivity)
  have hfn_t : Tendsto (fun n => toL2Section (fn n)) atTop (𝓝 f) := by
    rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun n hn => ?_⟩; rw [dist_eq_norm]
    exact (hfn_lim n).trans (by
      have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
      have h2 : 1 / ε < (N : ℝ) + 1 := lt_trans hN (by linarith)
      exact h1.trans_lt ((div_lt_iff₀ (by positivity)).mpr (by have := (div_lt_iff₀ hε).mp h2; linarith)))
  have hgn_t : Tendsto (fun n => toL2Section (gn n)) atTop (𝓝 g) := by
    rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun n hn => ?_⟩; rw [dist_eq_norm]
    exact (hgn_lim n).trans (by
      have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
      have h2 : 1 / ε < (N : ℝ) + 1 := lt_trans hN (by linarith)
      exact h1.trans_lt ((div_lt_iff₀ (by positivity)).mpr (by have := (div_lt_iff₀ hε).mp h2; linarith)))
  have hlim_E : ∀ (E' : ℝ) (hE' : E' < Real.pi ^ 2 / l ^ 2),
      Tendsto (fun n => endPairing hl hE' hO.1 (fn n) (gn n))
        atTop (𝓝 ⟪g, transmissionOp k E' l O f⟫) := fun E' hE' => by
    have h := Filter.Tendsto.inner (𝕜 := ℝ) hgn_t
      ((transmissionOp k E' l O).continuous.tendsto f |>.comp hfn_t)
    refine h.congr fun n => ?_
    exact transmissionOp_inner_eq_endPairing hk hl hE' hO (fn n) (gn n)
  constructor
  · intro E₁ hE₁ E₂ hE₂ h12
    exact le_of_tendsto_of_tendsto (hlim_E E₁ hE₁) (hlim_E E₂ hE₂)
      (Eventually.of_forall fun n => endPairing_energy_mono hl hE₁ hE₂ h12 hO (fn n) (gn n)
        (hfn_nn n hf) (hgn_nn n hg))
  · intro E₀ hE₀ E₁ hE₁ θ hθ0 hθ1
    have hE₀' : E₀ < Real.pi ^ 2 / l ^ 2 := hE₀
    have hE₁' : E₁ < Real.pi ^ 2 / l ^ 2 := hE₁
    set Eθ := (1 - θ) * E₀ + θ * E₁
    have hEθ : Eθ < Real.pi ^ 2 / l ^ 2 := by
      have h1 : (1 - θ) * E₀ < (1 - θ) * (Real.pi ^ 2 / l ^ 2) := mul_lt_mul_of_pos_left hE₀' (by linarith)
      have h2 : θ * E₁ < θ * (Real.pi ^ 2 / l ^ 2) := mul_lt_mul_of_pos_left hE₁' hθ0
      dsimp [Eθ]; linarith
    have hrhs := ((hlim_E E₀ hE₀').rpow_const (p := 1 - θ) (Or.inr (by linarith))).mul
      ((hlim_E E₁ hE₁').rpow_const (p := θ) (Or.inr hθ0.le))
    refine le_of_tendsto_of_tendsto (hlim_E Eθ hEθ) hrhs (Eventually.of_forall fun n => ?_)
    have hlc := endPairing_isLogConvexOn hl hO (fn n) (gn n) (hfn_nn n hf) (hgn_nn n hg)
      E₀ hE₀' E₁ hE₁' θ hθ0 hθ1
    change (if hE : Eθ < Real.pi ^ 2 / l ^ 2 then endPairing hl hE hO.1 (fn n) (gn n) else 0) ≤ _ at hlc
    simpa only [hE₀', hE₁', hEθ, ↓reduceDIte] using hlc

private lemma sectionAt_isBounded {k : ℕ} {l t : ℝ} {O : Set (SlabPoint k)}
    (hO : IsBoundedOpenSlab k l O) (ht : t ∈ Set.Icc 0 l) :
    Bornology.IsBounded (sectionAt O t) := by
  obtain ⟨R, hR⟩ := hO.2.subset_closedBall ((0 : ℝ), (0 : Euc k))
  refine (Metric.isBounded_closedBall (x := (0 : Euc k)) (r := R)).subset fun y hy => ?_
  have hmem : (t, y) ∈ O ∩ (Set.Icc 0 l ×ˢ (Set.univ : Set (Euc k))) := ⟨hy, ht, Set.mem_univ _⟩
  have h1 := Metric.mem_closedBall.mp (hR hmem)
  rw [Metric.mem_closedBall, dist_zero_right]
  rw [show ((0 : ℝ), (0 : Euc k)) = (0 : SlabPoint k) from rfl, dist_zero_right, Prod.norm_def] at h1
  exact (le_max_right _ _).trans h1

/-- **Theorem 3, Part 2 (`theorem_3_part2`)**:
Exact 2nd conjunct of `SlabTransmission.Statements.Theorem_3_Class_Prop`. -/
theorem theorem_3_part2 :
    ∀ {k : ℕ} (_hk : 2 ≤ k) {l E : ℝ} (_hl : 0 < l) (_hE : E < Real.pi ^ 2 / l ^ 2)
        {O O' : Set (SlabPoint k)} (_hO : IsBoundedOpenSlab k l O)
        (_hO' : IsBoundedOpenSlab k l O') (hOO' : O ⊆ O'),
      singProd (transmissionOp k E l O) 1 ≤
        singProd (restrictedTransmissionOp k E l O O' hOO') 1 ∧
      (∀ m : ℕ, 1 ≤ m →
        schattenSum (transmissionOp k E l O) (2 * (m : ℝ)) ≤
          schattenSum (restrictedTransmissionOp k E l O O' hOO') (2 * (m : ℝ))) ∧
      MonotoneOn (fun E' => singProd (transmissionOp k E' l O) 1) (Set.Iio (Real.pi ^ 2 / l ^ 2)) ∧
      IsLogConvexOn (Set.Iio (Real.pi ^ 2 / l ^ 2)) (fun E' => singProd (transmissionOp k E' l O) 1) ∧
      (∀ m : ℕ, 1 ≤ m →
        MonotoneOn (fun E' => schattenSum (transmissionOp k E' l O) (2 * (m : ℝ)))
          (Set.Iio (Real.pi ^ 2 / l ^ 2)) ∧
        IsLogConvexOn (Set.Iio (Real.pi ^ 2 / l ^ 2))
          (fun E' => schattenSum (transmissionOp k E' l O) (2 * (m : ℝ)))) := by
  intro k hk l E hl hE O O' hO hO' hOO'
  have hk1 : 1 ≤ k := by omega
  obtain ⟨hS0_open, _⟩ := sectionAt_isOpen_and_finite hO ⟨le_rfl, hl.le⟩
  obtain ⟨hSl_open, _⟩ := sectionAt_isOpen_and_finite hO ⟨hl.le, le_rfl⟩
  have hS0_bdd : Bornology.IsBounded (sectionAt O 0) := sectionAt_isBounded hO ⟨le_rfl, hl.le⟩
  have hSl_bdd : Bornology.IsBounded (sectionAt O l) := sectionAt_isBounded hO ⟨hl.le, le_rfl⟩
  let A : ∀ N : ℕ, DyadicBasis k (sectionAt O 0) N := fun N => Classical.choice (exists_dyadicBasis hS0_open hS0_bdd N)
  let B : ∀ N : ℕ, DyadicBasis k (sectionAt O l) N := fun N => Classical.choice (exists_dyadicBasis hSl_open hSl_bdd N)
  have hT_hs : ∀ (E' : ℝ) (hE' : E' < Real.pi ^ 2 / l ^ 2),
      ∃ C ≥ 0, ∀ (m : ℕ) (f : Fin m → L2Section k (sectionAt O 0)),
        Orthonormal ℝ f → ∑ i : Fin m, ‖transmissionOp k E' l O (f i)‖ ^ 2 ≤ C ^ 2 := fun E' hE' => by
    refine ⟨freeKernel k E' l 0 * Real.sqrt (sectionArea O 0 * sectionArea O l),
      mul_nonneg (freeKernel_zero_pos hl hE').le (Real.sqrt_nonneg _), fun m f hf => ?_⟩
    have h := (transmissionOp_hs_and_approxFinRank hk1 hl hE' hO).1 (Fin m) Finset.univ f hf
    have harea_nn : 0 ≤ sectionArea O 0 * sectionArea O l :=
      mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    rw [mul_pow, Real.sq_sqrt harea_nn]
    linarith
  -- Restricted operator R = restrictedTransmissionOp k E l O O' hOO' also has ApproxFinRank and HS!
  let inc0 : L2Section k (sectionAt O 0) →L[ℝ] L2Section k (sectionAt O' 0) :=
    inclusionL2 (fun _ hy => hOO' hy)
  let incl : L2Section k (sectionAt O l) →L[ℝ] L2Section k (sectionAt O' l) :=
    inclusionL2 (fun _ hy => hOO' hy)
  have hinc0_norm : ‖inc0‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  have hincl_norm : ‖incl‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  have hincl'_norm : ‖incl.adjoint‖ ≤ 1 := by rw [ContinuousLinearMap.adjoint.norm_map]; exact hincl_norm
  have hR_approx : ApproxFinRank (restrictedTransmissionOp k E l O O' hOO') := by
    intro ε hε
    obtain ⟨F, hF_fd, hF_norm⟩ := transmissionOp_approxFinRank hk1 hl hE hO' ε hε
    refine ⟨incl.adjoint.comp (F.comp inc0), ?_, ?_⟩
    · have hsub : LinearMap.range (incl.adjoint.comp (F.comp inc0)).toLinearMap ≤
          (LinearMap.range F.toLinearMap).map incl.adjoint.toLinearMap := by
        rintro _ ⟨x, rfl⟩; exact ⟨F (inc0 x), ⟨inc0 x, rfl⟩, rfl⟩
      have : FiniteDimensional ℝ (LinearMap.range F.toLinearMap) := hF_fd
      have hmap_eq : (LinearMap.range F.toLinearMap).map incl.adjoint.toLinearMap =
          LinearMap.range (incl.adjoint.toLinearMap.domRestrict (LinearMap.range F.toLinearMap)) := by
        ext y; simp [Submodule.mem_map, LinearMap.mem_range]
      have : FiniteDimensional ℝ ((LinearMap.range F.toLinearMap).map incl.adjoint.toLinearMap) := by
        rw [hmap_eq]; exact LinearMap.finiteDimensional_range _
      exact Submodule.finiteDimensional_of_le hsub
    · have heq : restrictedTransmissionOp k E l O O' hOO' - incl.adjoint.comp (F.comp inc0) =
          incl.adjoint.comp ((transmissionOp k E l O' - F).comp inc0) := by
        refine ContinuousLinearMap.ext fun x => ?_
        change incl.adjoint (transmissionOp k E l O' (inc0 x)) - incl.adjoint (F (inc0 x)) =
          incl.adjoint ((transmissionOp k E l O' - F) (inc0 x))
        rw [← map_sub]; rfl
      rw [heq]
      calc ‖incl.adjoint.comp ((transmissionOp k E l O' - F).comp inc0)‖
          ≤ ‖incl.adjoint‖ * ‖(transmissionOp k E l O' - F).comp inc0‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 * (‖transmissionOp k E l O' - F‖ * ‖inc0‖) :=
            mul_le_mul hincl'_norm (ContinuousLinearMap.opNorm_comp_le _ _)
              (ContinuousLinearMap.opNorm_nonneg _) zero_le_one
        _ ≤ 1 * (‖transmissionOp k E l O' - F‖ * 1) := by
            have hnn : 0 ≤ ‖transmissionOp k E l O' - F‖ := ContinuousLinearMap.opNorm_nonneg _
            nlinarith [hinc0_norm]
        _ < ε := by linarith
  have hR_hs : ∃ C ≥ 0, ∀ (m : ℕ) (f : Fin m → L2Section k (sectionAt O 0)),
      Orthonormal ℝ f → ∑ i : Fin m, ‖restrictedTransmissionOp k E l O O' hOO' (f i)‖ ^ 2 ≤ C ^ 2 := by
    refine ⟨freeKernel k E l 0 * Real.sqrt (sectionArea O' 0 * sectionArea O' l),
      mul_nonneg (freeKernel_zero_pos hl hE).le (Real.sqrt_nonneg _), fun m f hf => ?_⟩
    have hf'_orth : Orthonormal ℝ (fun i => inc0 (f i)) := by
      rw [orthonormal_iff_ite] at hf ⊢
      intro i j; exact hf i j
    have h := (transmissionOp_hs_and_approxFinRank hk1 hl hE hO').1 (Fin m) Finset.univ (fun i => inc0 (f i)) hf'_orth
    have harea'_nn : 0 ≤ sectionArea O' 0 * sectionArea O' l :=
      mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    rw [mul_pow, Real.sq_sqrt harea'_nn]
    have hle : ∑ i : Fin m, ‖restrictedTransmissionOp k E l O O' hOO' (f i)‖ ^ 2 ≤
        ∑ i : Fin m, ‖transmissionOp k E l O' (inc0 (f i))‖ ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h1 : ‖restrictedTransmissionOp k E l O O' hOO' (f i)‖ ≤
          ‖transmissionOp k E l O' (inc0 (f i))‖ := by
        calc ‖incl.adjoint (transmissionOp k E l O' (inc0 (f i)))‖
            ≤ ‖incl.adjoint‖ * ‖transmissionOp k E l O' (inc0 (f i))‖ := incl.adjoint.le_opNorm _
          _ ≤ 1 * ‖transmissionOp k E l O' (inc0 (f i))‖ := mul_le_mul_of_nonneg_right hincl'_norm (norm_nonneg _)
          _ = ‖transmissionOp k E l O' (inc0 (f i))‖ := one_mul _
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    linarith
  -- Apply dyadic convergence!
  have hdyT := fun (E' : ℝ) (hE' : E' < Real.pi ^ 2 / l ^ 2) =>
    tendsto_dyadic_singProd1_and_schattenSum hS0_open hS0_bdd hSl_open hSl_bdd A B
      (transmissionOp_approxFinRank hk1 hl hE' hO) (hT_hs E' hE')
  have hdyR := tendsto_dyadic_singProd1_and_schattenSum hS0_open hS0_bdd hSl_open hSl_bdd A B
    hR_approx hR_hs
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) singProd T 1 ≤ singProd R 1
    refine le_of_tendsto_of_tendsto (hdyT E hE).1 hdyR.1 (Eventually.of_forall fun N => ?_)
    exact opNorm_le_of_nonneg_le _ _
      (fun r s => (transmissionOp_mono_nonneg hk1 hl hE hO hO' hOO' ((A N).vec s) ((B N).vec r)
        ((A N).vec_nonneg s) ((B N).vec_nonneg r)).1)
      (fun r s => (transmissionOp_mono_nonneg hk1 hl hE hO hO' hOO' ((A N).vec s) ((B N).vec r)
        ((A N).vec_nonneg s) ((B N).vec_nonneg r)).2.1)
  · -- (2) schattenSum T (2*m) ≤ schattenSum R (2*m)
    intro m hm
    refine le_of_tendsto_of_tendsto ((hdyT E hE).2 m hm) (hdyR.2 m hm) (Eventually.of_forall fun N => ?_)
    exact matrixSchattenSum_two_mul_mono hm
      (fun r s => (transmissionOp_mono_nonneg hk1 hl hE hO hO' hOO' ((A N).vec s) ((B N).vec r)
        ((A N).vec_nonneg s) ((B N).vec_nonneg r)).1)
      (fun r s => (transmissionOp_mono_nonneg hk1 hl hE hO hO' hOO' ((A N).vec s) ((B N).vec r)
        ((A N).vec_nonneg s) ((B N).vec_nonneg r)).2.1)
  · -- (3) MonotoneOn for singProd 1
    intro E₁ hE₁ E₂ hE₂ h12
    refine le_of_tendsto_of_tendsto (hdyT E₁ hE₁).1 (hdyT E₂ hE₂).1 (Eventually.of_forall fun N => ?_)
    exact opNorm_le_of_nonneg_le _ _
      (fun r s => (transmissionOp_mono_nonneg hk1 hl hE₁ hO hO Subset.rfl ((A N).vec s) ((B N).vec r)
        ((A N).vec_nonneg s) ((B N).vec_nonneg r)).1)
      (fun r s => (transmissionOp_inner_energy_mono_and_logConvex hk1 hl hO ((A N).vec s) ((B N).vec r)
        ((A N).vec_nonneg s) ((B N).vec_nonneg r)).1 hE₁ hE₂ h12)
  · -- (4) IsLogConvexOn for singProd 1
    intro E₀ hE₀ E₁ hE₁ θ hθ0 hθ1
    set Eθ := (1 - θ) * E₀ + θ * E₁
    have hEθ : Eθ < Real.pi ^ 2 / l ^ 2 := by
      have h1 : (1 - θ) * E₀ < (1 - θ) * (Real.pi ^ 2 / l ^ 2) := mul_lt_mul_of_pos_left hE₀ (by linarith)
      have h2 : θ * E₁ < θ * (Real.pi ^ 2 / l ^ 2) := mul_lt_mul_of_pos_left hE₁ hθ0
      dsimp [Eθ]; linarith
    have hrhs := ((hdyT E₀ hE₀).1.rpow_const (p := 1 - θ) (Or.inr (by linarith))).mul
      ((hdyT E₁ hE₁).1.rpow_const (p := θ) (Or.inr hθ0.le))
    refine le_of_tendsto_of_tendsto (hdyT Eθ hEθ).1 hrhs (Eventually.of_forall fun N => ?_)
    exact opNorm_logConvex_of_entrywise hθ0 hθ1 _ _ _
      (fun r s => (transmissionOp_mono_nonneg hk1 hl hE₀ hO hO Subset.rfl ((A N).vec s) ((B N).vec r)
        ((A N).vec_nonneg s) ((B N).vec_nonneg r)).1)
      (fun r s => (transmissionOp_mono_nonneg hk1 hl hE₁ hO hO Subset.rfl ((A N).vec s) ((B N).vec r)
        ((A N).vec_nonneg s) ((B N).vec_nonneg r)).1)
      (fun r s => (transmissionOp_mono_nonneg hk1 hl hEθ hO hO Subset.rfl ((A N).vec s) ((B N).vec r)
        ((A N).vec_nonneg s) ((B N).vec_nonneg r)).1)
      (fun r s => (transmissionOp_inner_energy_mono_and_logConvex hk1 hl hO ((A N).vec s) ((B N).vec r)
        ((A N).vec_nonneg s) ((B N).vec_nonneg r)).2 E₀ hE₀ E₁ hE₁ θ hθ0 hθ1)
  · -- (5) MonotoneOn and IsLogConvexOn for schattenSum (2*m)
    intro m hm
    refine ⟨?_, ?_⟩
    · intro E₁ hE₁ E₂ hE₂ h12
      refine le_of_tendsto_of_tendsto ((hdyT E₁ hE₁).2 m hm) ((hdyT E₂ hE₂).2 m hm) (Eventually.of_forall fun N => ?_)
      exact matrixSchattenSum_two_mul_mono hm
        (fun r s => (transmissionOp_mono_nonneg hk1 hl hE₁ hO hO Subset.rfl ((A N).vec s) ((B N).vec r)
          ((A N).vec_nonneg s) ((B N).vec_nonneg r)).1)
        (fun r s => (transmissionOp_inner_energy_mono_and_logConvex hk1 hl hO ((A N).vec s) ((B N).vec r)
          ((A N).vec_nonneg s) ((B N).vec_nonneg r)).1 hE₁ hE₂ h12)
    · intro E₀ hE₀ E₁ hE₁ θ hθ0 hθ1
      set Eθ := (1 - θ) * E₀ + θ * E₁
      have hEθ : Eθ < Real.pi ^ 2 / l ^ 2 := by
        have h1 : (1 - θ) * E₀ < (1 - θ) * (Real.pi ^ 2 / l ^ 2) := mul_lt_mul_of_pos_left hE₀ (by linarith)
        have h2 : θ * E₁ < θ * (Real.pi ^ 2 / l ^ 2) := mul_lt_mul_of_pos_left hE₁ hθ0
        dsimp [Eθ]; linarith
      have hrhs := (((hdyT E₀ hE₀).2 m hm).rpow_const (p := 1 - θ) (Or.inr (by linarith))).mul
        (((hdyT E₁ hE₁).2 m hm).rpow_const (p := θ) (Or.inr hθ0.le))
      refine le_of_tendsto_of_tendsto ((hdyT Eθ hEθ).2 m hm) hrhs (Eventually.of_forall fun N => ?_)
      exact matrixSchattenSum_two_mul_logConvex hm hθ0 hθ1 _ _ _
        (fun r s => (transmissionOp_mono_nonneg hk1 hl hE₀ hO hO Subset.rfl ((A N).vec s) ((B N).vec r)
          ((A N).vec_nonneg s) ((B N).vec_nonneg r)).1)
        (fun r s => (transmissionOp_mono_nonneg hk1 hl hE₁ hO hO Subset.rfl ((A N).vec s) ((B N).vec r)
          ((A N).vec_nonneg s) ((B N).vec_nonneg r)).1)
        (fun r s => (transmissionOp_mono_nonneg hk1 hl hEθ hO hO Subset.rfl ((A N).vec s) ((B N).vec r)
          ((A N).vec_nonneg s) ((B N).vec_nonneg r)).1)
        (fun r s => (transmissionOp_inner_energy_mono_and_logConvex hk1 hl hO ((A N).vec s) ((B N).vec r)
          ((A N).vec_nonneg s) ((B N).vec_nonneg r)).2 E₀ hE₀ E₁ hE₁ θ hθ0 hθ1)

end Part2

/-! ## Section 2: Shared Analytical Engine for Parts 3 & 4 (`k ≥ 2`) -/

section SharedEngine

/-! ### 2.1 Box transmission kernel `boxKernel` and strict positivity -/

/-- Explicit eigenfunction series for the transmission kernel of `boxSlab h a b`. -/
def boxKernel {k : ℕ} (E h : ℝ) (a b : Fin k → ℝ) (z y : Euc k) : ℝ :=
  ∑' j : Fin k → ℕ, gFunc E h (boxFreq a b j) * boxSine a b j z * boxSine a b j y

/-- Elementary polynomial-vs-exponential domination on `[0, ∞)`: `r^m * exp(-c * r) ≤ C`. -/
private lemma pow_mul_exp_neg_le {c : ℝ} (hc : 0 < c) (m : ℕ) :
    ∃ C > 0, ∀ r : ℝ, 0 ≤ r → r ^ m * Real.exp (-c * r) ≤ C := by
  have hlim : Tendsto (fun r : ℝ => (c * r) ^ m * Real.exp (-(c * r))) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp (Tendsto.const_mul_atTop hc tendsto_id)
  obtain ⟨R₀, hR₀⟩ := Metric.tendsto_atTop.mp hlim 1 one_pos
  set R : ℝ := max R₀ 1
  refine ⟨max (R ^ m) ((1 / c) ^ m), lt_of_lt_of_le (by positivity) (le_max_left _ _), fun r hr => ?_⟩
  by_cases hle : r ≤ R
  · calc r ^ m * Real.exp (-c * r) ≤ R ^ m * 1 :=
          mul_le_mul (pow_le_pow_left₀ hr hle m) (Real.exp_le_one_iff.mpr (by nlinarith))
            (Real.exp_pos _).le (by positivity)
      _ = R ^ m := mul_one _
      _ ≤ max (R ^ m) ((1 / c) ^ m) := le_max_left _ _
  · push Not at hle
    have h1 := hR₀ r ((le_max_left R₀ 1).trans hle.le)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg (mul_nonneg hc.le hr) m) (Real.exp_pos _).le)] at h1
    have hrew : r ^ m * Real.exp (-c * r) = (1 / c) ^ m * ((c * r) ^ m * Real.exp (-(c * r))) := by
      rw [← mul_assoc, ← mul_pow, ← mul_assoc, one_div_mul_cancel hc.ne', one_mul]; congr 2; ring
    rw [hrew]
    calc (1 / c) ^ m * ((c * r) ^ m * Real.exp (-(c * r)))
        ≤ (1 / c) ^ m * 1 := mul_le_mul_of_nonneg_left h1.le (by positivity)
      _ = (1 / c) ^ m := mul_one _
      _ ≤ max (R ^ m) ((1 / c) ^ m) := le_max_right _ _

/-- Summability of `(1 + boxFreq a b j)^m * exp(-c * boxFreq a b j)` over `Fin k → ℕ`. -/
private lemma summable_pow_mul_exp_neg_boxFreq {k : ℕ} {a b : Fin k → ℝ} (hab : ∀ i, a i < b i)
    {c : ℝ} (hc : 0 < c) (m : ℕ) :
    Summable (fun j : Fin k → ℕ => (1 + boxFreq a b j) ^ m * Real.exp (-c * boxFreq a b j)) := by
  obtain ⟨C, hC_pos, hC⟩ := pow_mul_exp_neg_le hc (m + 2 * k)
  have hbase := (summable_inv_one_add_boxFreq_pow hab).mul_left (C * (2 : ℝ) ^ (m + 2 * k) * Real.exp c)
  refine Summable.of_nonneg_of_le (fun j => mul_nonneg (pow_nonneg (by linarith [boxFreq_nonneg a b j]) _) (Real.exp_pos _).le)
    (fun j => ?_) hbase
  set r := boxFreq a b j
  have hr : 0 ≤ r := boxFreq_nonneg a b j
  have h1 : (1 + r) ^ (m + 2 * k) * Real.exp (-c * (1 + r)) ≤ C := hC (1 + r) (by linarith)
  have h2 : Real.exp (-c * r) = Real.exp c * Real.exp (-c * (1 + r)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h3 : (1 + r ^ 2) ^ k ≤ (1 + r) ^ (2 * k) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) k
  have hpos1 : 0 < (1 + r ^ 2) ^ k := by positivity
  have hpos2 : 0 < (1 + r) ^ (2 * k) := by positivity
  have hinv : ((1 + r) ^ (2 * k))⁻¹ ≤ ((1 + r ^ 2) ^ k)⁻¹ :=
    (inv_le_inv₀ hpos2 hpos1).mpr h3
  have hmul : (1 + r) ^ m * Real.exp (-c * r) =
      Real.exp c * ((1 + r) ^ (m + 2 * k) * Real.exp (-c * (1 + r))) * ((1 + r) ^ (2 * k))⁻¹ := by
    rw [h2, pow_add]
    field_simp [hpos2.ne']
  rw [hmul]
  have h2ge : (1 : ℝ) ≤ (2 : ℝ) ^ (m + 2 * k) := one_le_pow₀ (by norm_num)
  calc Real.exp c * ((1 + r) ^ (m + 2 * k) * Real.exp (-c * (1 + r))) * ((1 + r) ^ (2 * k))⁻¹
      ≤ Real.exp c * C * ((1 + r ^ 2) ^ k)⁻¹ := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le) hinv (by positivity) (by positivity)
    _ ≤ C * (2 : ℝ) ^ (m + 2 * k) * Real.exp c * ((1 + r ^ 2) ^ k)⁻¹ := by
        have hnn : 0 ≤ C * Real.exp c * ((1 + r ^ 2) ^ k)⁻¹ := by positivity
        nlinarith [h2ge, hnn]

/-- Uniform exponential bound on `gFunc E h (boxFreq a b j) * boxSine j z * boxSine j y`. -/
lemma boxKernel_summable_bound {k : ℕ} {E h : ℝ} (hh : 0 < h)
    (hE : E < Real.pi ^ 2 / h ^ 2) {a b : Fin k → ℝ} (hab : ∀ i, a i < b i) :
    ∃ C > 0, ∀ j : Fin k → ℕ, ∀ z y : Euc k,
      |gFunc E h (boxFreq a b j) * boxSine a b j z * boxSine a b j y| ≤
        C * Real.exp (-(h / 2) * boxFreq a b j) := by
  obtain ⟨Cg, hCg_pos, hCg⟩ := gFunc_exp_decay hh hE
  set M_sin : ℝ := ∏ i : Fin k, Real.sqrt (2 / (b i - a i))
  have hM_nn : 0 ≤ M_sin := Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _
  refine ⟨Cg * M_sin ^ 2 + 1, by positivity, fun j z y => ?_⟩
  rw [abs_mul, abs_mul, abs_of_pos (gFunc_pos hh hE (boxFreq_nonneg a b j))]
  have hg := hCg (boxFreq a b j) (boxFreq_nonneg a b j)
  have hz := abs_boxSine_le a b j z
  have hy := abs_boxSine_le a b j y
  calc gFunc E h (boxFreq a b j) * |boxSine a b j z| * |boxSine a b j y|
      ≤ (Cg * Real.exp (-(h / 2) * boxFreq a b j)) * M_sin * M_sin :=
        mul_le_mul (mul_le_mul hg hz (abs_nonneg _) (by positivity)) hy (abs_nonneg _) (by positivity)
    _ = Cg * M_sin ^ 2 * Real.exp (-(h / 2) * boxFreq a b j) := by ring
    _ ≤ (Cg * M_sin ^ 2 + 1) * Real.exp (-(h / 2) * boxFreq a b j) := by
        nlinarith [Real.exp_pos (-(h / 2) * boxFreq a b j)]

/-- Continuity of `(z, y) ↦ boxKernel E h a b z y` on `Euc k × Euc k`. -/
lemma continuous_boxKernel {k : ℕ} {E h : ℝ} (hh : 0 < h)
    (hE : E < Real.pi ^ 2 / h ^ 2) {a b : Fin k → ℝ} (hab : ∀ i, a i < b i) :
    Continuous (fun p : Euc k × Euc k => boxKernel E h a b p.1 p.2) := by
  obtain ⟨C, _, hC⟩ := boxKernel_summable_bound hh hE hab
  have hsumm : Summable (fun j : Fin k → ℕ => C * Real.exp (-(h / 2) * boxFreq a b j)) := by
    have h1 := (summable_pow_mul_exp_neg_boxFreq hab (by positivity : 0 < h / 2) 0).mul_left C
    simpa [pow_zero, one_mul] using h1
  refine continuous_tsum (fun j => ?_) hsumm (fun j p => ?_)
  · exact (continuous_const.mul ((contDiff_boxSine a b j).continuous.comp continuous_fst)).mul
      ((contDiff_boxSine a b j).continuous.comp continuous_snd)
  · rw [Real.norm_eq_abs]; exact hC j p.1 p.2

/-- Exact integral representation of `box_endPairing_eq_tsum` via `boxKernel`. -/
lemma box_endPairing_eq_integral_boxKernel {k : ℕ} {E h : ℝ} (hh : 0 < h)
    (hE : E < Real.pi ^ 2 / h ^ 2) {a b : Fin k → ℝ} (hab : ∀ i, a i < b i)
    (f : TestFnPlane k (openBox a b)) (g : TestFnPlane k (openBox a b)) :
    let f' : TestFnPlane k (sectionAt (boxSlab h a b) 0) :=
      ⟨f.toFun, f.contDiff, f.hasCompactSupport, by rw [sectionAt_boxSlab_zero hh]; exact f.tsupport_subset⟩
    let g' : TestFnPlane k (sectionAt (boxSlab h a b) h) :=
      ⟨g.toFun, g.contDiff, g.hasCompactSupport, by rw [sectionAt_boxSlab_top hh]; exact g.tsupport_subset⟩
    endPairing hh hE (isOpen_boxSlab h a b) f' g' =
      ∫ z : Euc k, ∫ y : Euc k, boxKernel E h a b z y * g.toFun z * f.toFun y := by
  intro f' g'
  rw [box_endPairing_eq_tsum hh hE hab f g]
  obtain ⟨C, hC_pos, hC⟩ := boxKernel_summable_bound hh hE hab
  have hsumm_exp : Summable (fun j : Fin k → ℕ => C * Real.exp (-(h / 2) * boxFreq a b j)) := by
    simpa [pow_zero, one_mul] using
      (summable_pow_mul_exp_neg_boxFreq hab (by positivity : 0 < h / 2) 0).mul_left C
  have hint_g : Integrable (fun z : Euc k => |g.toFun z|) :=
    g.contDiff.continuous.abs.integrable_of_hasCompactSupport g.hasCompactSupport.norm
  have hint_f : Integrable (fun y : Euc k => |f.toFun y|) :=
    f.contDiff.continuous.abs.integrable_of_hasCompactSupport f.hasCompactSupport.norm
  have hprod_int : Integrable (fun p : Euc k × Euc k => |g.toFun p.1| * |f.toFun p.2|) :=
    hint_g.mul_prod hint_f
  have hterm_eq : ∀ j : Fin k → ℕ,
      gFunc E h (boxFreq a b j) * boxCoeff a b f.toFun j * boxCoeff a b g.toFun j =
      ∫ p : Euc k × Euc k, (gFunc E h (boxFreq a b j) * boxSine a b j p.1 * boxSine a b j p.2) *
        g.toFun p.1 * f.toFun p.2 := fun j => by
    have h1 : Integrable (fun z : Euc k => boxSine a b j z * g.toFun z) :=
      ((contDiff_boxSine a b j).continuous.mul g.contDiff.continuous).integrable_of_hasCompactSupport
        g.hasCompactSupport.mul_left
    have h2 : Integrable (fun y : Euc k => boxSine a b j y * f.toFun y) :=
      ((contDiff_boxSine a b j).continuous.mul f.contDiff.continuous).integrable_of_hasCompactSupport
        f.hasCompactSupport.mul_left
    have hrew : (fun p : Euc k × Euc k => (gFunc E h (boxFreq a b j) * boxSine a b j p.1 * boxSine a b j p.2) *
          g.toFun p.1 * f.toFun p.2) =
        fun p => gFunc E h (boxFreq a b j) * ((boxSine a b j p.1 * g.toFun p.1) * (boxSine a b j p.2 * f.toFun p.2)) := by
      ext p; ring
    rw [hrew, integral_const_mul, Measure.volume_eq_prod,
      integral_prod_mul (fun z => boxSine a b j z * g.toFun z) (fun y => boxSine a b j y * f.toFun y)]
    have hcg : ∫ z : Euc k, boxSine a b j z * g.toFun z = boxCoeff a b g.toFun j := by
      unfold boxCoeff
      rw [← integral_indicator (measurableSet_openBox a b)]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      by_cases hz : z ∈ openBox a b
      · rw [Set.indicator_of_mem hz]; ring
      · rw [Set.indicator_of_notMem hz]; dsimp only
        rw [image_eq_zero_of_notMem_tsupport (fun hm => hz (g.tsupport_subset hm)), mul_zero]
    have hcf : ∫ y : Euc k, boxSine a b j y * f.toFun y = boxCoeff a b f.toFun j := by
      unfold boxCoeff
      rw [← integral_indicator (measurableSet_openBox a b)]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      by_cases hy : y ∈ openBox a b
      · rw [Set.indicator_of_mem hy]; ring
      · rw [Set.indicator_of_notMem hy]; dsimp only
        rw [image_eq_zero_of_notMem_tsupport (fun hm => hy (f.tsupport_subset hm)), mul_zero]
    rw [hcg, hcf]; ring
  simp_rw [hterm_eq]
  rw [← integral_tsum]
  · have hrew_tot : (fun p : Euc k × Euc k => ∑' j : Fin k → ℕ,
        (gFunc E h (boxFreq a b j) * boxSine a b j p.1 * boxSine a b j p.2) * g.toFun p.1 * f.toFun p.2) =
        fun p => boxKernel E h a b p.1 p.2 * g.toFun p.1 * f.toFun p.2 := by
      ext p; unfold boxKernel
      rw [← tsum_mul_right, ← tsum_mul_right]
    rw [hrew_tot, Measure.volume_eq_prod, integral_prod]
    exact (((continuous_boxKernel hh hE hab).mul (g.contDiff.continuous.comp continuous_fst)).mul
      (f.contDiff.continuous.comp continuous_snd)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (g.hasCompactSupport.prod f.hasCompactSupport) fun p hp => by
        rw [Function.mem_support] at hp
        exact ⟨subset_tsupport _ (right_ne_zero_of_mul (left_ne_zero_of_mul hp)),
          subset_tsupport _ (right_ne_zero_of_mul hp)⟩)
  · intro j
    exact (((continuous_const.mul ((contDiff_boxSine a b j).continuous.comp continuous_fst)).mul
      ((contDiff_boxSine a b j).continuous.comp continuous_snd)).mul
      (g.contDiff.continuous.comp continuous_fst) |>.mul (f.contDiff.continuous.comp continuous_snd)).aestronglyMeasurable
  · have hle : ∀ j : Fin k → ℕ,
        ∫⁻ p : Euc k × Euc k, ‖(gFunc E h (boxFreq a b j) * boxSine a b j p.1 * boxSine a b j p.2) *
          g.toFun p.1 * f.toFun p.2‖ₑ ≤
        ENNReal.ofReal (C * Real.exp (-(h / 2) * boxFreq a b j)) *
          ∫⁻ p : Euc k × Euc k, ENNReal.ofReal (|g.toFun p.1| * |f.toFun p.2|) := fun j => by
      have hmeas_gf : Measurable (fun p : Euc k × Euc k => ENNReal.ofReal (|g.toFun p.1| * |f.toFun p.2|)) :=
        ENNReal.continuous_ofReal.measurable.comp
          ((g.contDiff.continuous.abs.comp continuous_fst).mul (f.contDiff.continuous.abs.comp continuous_snd)).measurable
      rw [← lintegral_const_mul (ENNReal.ofReal (C * Real.exp (-(h / 2) * boxFreq a b j))) hmeas_gf]
      refine lintegral_mono fun p => ?_
      rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [abs_mul, abs_mul]
      calc |gFunc E h (boxFreq a b j) * boxSine a b j p.1 * boxSine a b j p.2| * |g.toFun p.1| * |f.toFun p.2|
          ≤ (C * Real.exp (-(h / 2) * boxFreq a b j)) * |g.toFun p.1| * |f.toFun p.2| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hC j p.1 p.2) (abs_nonneg _)) (abs_nonneg _)
        _ = C * Real.exp (-(h / 2) * boxFreq a b j) * (|g.toFun p.1| * |f.toFun p.2|) := by ring
    refine (lt_of_le_of_lt (tsum_le_tsum hle) ?_).ne
    rw [ENNReal.tsum_mul_right]
    refine ENNReal.mul_lt_top ?_ ?_
    · rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsumm_exp]
      exact ENNReal.ofReal_lt_top
    · rw [← hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun p => mul_nonneg (abs_nonneg _) (abs_nonneg _))]
      exact hprod_int.hasFiniteIntegral

/-- Existence of a smooth nonnegative bump function supported in `ball x r` with integral `1`. -/
lemma exists_smooth_bump_prob {k : ℕ} (x : Euc k) {r : ℝ} (hr : 0 < r) :
    ∃ φ : TestFnPlane k (Metric.ball x r), (∀ y, 0 ≤ φ.toFun y) ∧ ∫ y : Euc k, φ.toFun y = 1 := by
  let b : ContDiffBump (0 : Euc k) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  let g : Euc k → ℝ := fun y => b (y - x)
  have hg_cd : ContDiff ℝ (∞ : WithTop ℕ∞) g :=
    b.contDiff.comp (contDiff_id.sub contDiff_const)
  have hg_nn : ∀ y, 0 ≤ g y := fun y => b.nonneg
  have hg_supp : tsupport g ⊆ Metric.closedBall x (r / 2) := by
    refine closure_minimal (fun y hy => ?_) Metric.isClosed_closedBall
    rw [Function.mem_support] at hy
    have h1 : y - x ∈ Function.support b := hy
    have h2 : y - x ∈ Metric.ball (0 : Euc k) (r / 2) := by rwa [b.support_eq] at h1
    rw [Metric.mem_ball, dist_zero_right] at h2
    rw [Metric.mem_closedBall, dist_eq_norm]; exact h2.le
  have hg_cs : HasCompactSupport g :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x (r / 2))
      (subset_closure.trans hg_supp)
  have hg_sub : tsupport g ⊆ Metric.ball x r :=
    hg_supp.trans (Metric.closedBall_subset_ball (by linarith))
  have hg_int_pos : 0 < ∫ y : Euc k, g y := by
    have h1 : ∫ y : Euc k, g y = ∫ y : Euc k, b y := by
      simpa [g] using MeasureTheory.integral_sub_right_eq_self (fun y => (b y : ℝ)) x
    rw [h1]
    have hsub : Metric.ball (0 : Euc k) (r / 4) ⊆ Metric.closedBall (0 : Euc k) (r / 4) :=
      Metric.ball_subset_closedBall
    have hle : (volume (Metric.ball (0 : Euc k) (r / 4))).toReal ≤ ∫ y : Euc k, b y := by
      have hmeas := Metric.isOpen_ball (x := (0 : Euc k)) (ε := r / 4) |>.measurableSet
      have hfin : volume (Metric.ball (0 : Euc k) (r / 4)) < ⊤ := measure_ball_lt_top
      have hind_int : Integrable ((Metric.ball (0 : Euc k) (r / 4)).indicator (fun _ => (1 : ℝ))) :=
        (integrableOn_const hfin.ne).integrable_indicator hmeas
      have hb_int : Integrable (fun y : Euc k => (b y : ℝ)) :=
        b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport
      calc (volume (Metric.ball (0 : Euc k) (r / 4))).toReal
          = ∫ y : Euc k, (Metric.ball (0 : Euc k) (r / 4)).indicator (fun _ => (1 : ℝ)) y := by
            rw [integral_indicator_const _ hmeas, smul_eq_mul, Measure.real, mul_one]
        _ ≤ ∫ y : Euc k, b y := integral_mono hind_int hb_int fun y => by
            by_cases hy : y ∈ Metric.ball (0 : Euc k) (r / 4)
            · rw [Set.indicator_of_mem hy, b.one_of_mem_closedBall (hsub hy)]
            · rw [Set.indicator_of_notMem hy]; exact b.nonneg
    have hvol_pos : 0 < (volume (Metric.ball (0 : Euc k) (r / 4))).toReal :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : Euc k) (by positivity)).ne'
        measure_ball_lt_top.ne
    linarith
  set I := ∫ y : Euc k, g y
  refine ⟨⟨fun y => I⁻¹ * g y, contDiff_const.mul hg_cd,
    hg_cs.mul_left, Set.Subset.trans (tsupport_mul_subset_right (f := fun _ => I⁻¹) (g := g)) hg_sub⟩,
    fun y => mul_nonneg (inv_nonneg.mpr hg_int_pos.le) (hg_nn y), ?_⟩
  rw [integral_const_mul, inv_mul_cancel₀ hg_int_pos.ne']

/-- Energy monotonicity of `boxKernel` in `E < π² / h²` (from Part 2's `endPairing_energy_mono`). -/
lemma boxKernel_energy_mono {k : ℕ} {E₁ E₂ h : ℝ} (hh : 0 < h)
    (hE₁ : E₁ < Real.pi ^ 2 / h ^ 2) (hE₂ : E₂ < Real.pi ^ 2 / h ^ 2) (h12 : E₁ ≤ E₂)
    {a b : Fin k → ℝ} (hab : ∀ i, a i < b i) {z y : Euc k}
    (hz : z ∈ openBox a b) (hy : y ∈ openBox a b) :
    boxKernel E₁ h a b z y ≤ boxKernel E₂ h a b z y := by
  have hO := isBoundedOpenSlab_boxSlab hh hab
  -- Test against shrinking nonnegative bumps at z and y
  have hpos_r : ∃ r₀ > 0, Metric.ball z r₀ ⊆ openBox a b ∧ Metric.ball y r₀ ⊆ openBox a b := by
    obtain ⟨r₁, hr₁, hsub₁⟩ := Metric.isOpen_iff.mp (isOpen_openBox a b) z hz
    obtain ⟨r₂, hr₂, hsub₂⟩ := Metric.isOpen_iff.mp (isOpen_openBox a b) y hy
    exact ⟨min r₁ r₂, lt_min hr₁ hr₂, (Metric.ball_subset_ball (min_le_left _ _)).trans hsub₁,
      (Metric.ball_subset_ball (min_le_right _ _)).trans hsub₂⟩
  obtain ⟨r₀, hr₀, hsub_z, hsub_y⟩ := hpos_r
  have hlim : ∀ (E : ℝ) (hE : E < Real.pi ^ 2 / h ^ 2),
      ∃ seq : ℕ → ℝ,
        (∀ n, ∃ (fn gn : TestFnPlane k (openBox a b)), (∀ w, 0 ≤ fn.toFun w) ∧ (∀ w, 0 ≤ gn.toFun w) ∧
          seq n = ∫ z', ∫ y', boxKernel E h a b z' y' * gn.toFun z' * fn.toFun y') ∧
        Tendsto seq atTop (𝓝 (boxKernel E h a b z y)) := by
    -- We construct the SAME bump sequences for both energies!
    intro E hE
    choose φz hφz_nn hφz_int using fun n : ℕ =>
      exists_smooth_bump_prob z (r := r₀ / ((n : ℝ) + 1)) (by positivity)
    choose φy hφy_nn hφy_int using fun n : ℕ =>
      exists_smooth_bump_prob y (r := r₀ / ((n : ℝ) + 1)) (by positivity)
    refine ⟨fun n => ∫ z', ∫ y', boxKernel E h a b z' y' * (φz n).toFun z' * (φy n).toFun y', fun n => ?_, ?_⟩
    · refine ⟨⟨(φy n).toFun, (φy n).contDiff, (φy n).hasCompactSupport,
        (φy n).tsupport_subset.trans ((Metric.ball_subset_ball (div_le_self hr₀.le (by linarith))).trans hsub_y)⟩,
        ⟨(φz n).toFun, (φz n).contDiff, (φz n).hasCompactSupport,
        (φz n).tsupport_subset.trans ((Metric.ball_subset_ball (div_le_self hr₀.le (by linarith))).trans hsub_z)⟩,
        hφy_nn n, hφz_nn n, rfl⟩
    · rw [Metric.tendsto_atTop]
      intro ε hε
      have hcont := (continuous_boxKernel hh hE hab).continuousAt (x := (z, y))
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (by positivity)
      obtain ⟨N, hN⟩ := exists_nat_gt (r₀ / δ)
      refine ⟨N, fun n hn => ?_⟩
      have hrn : r₀ / ((n : ℝ) + 1) < δ := by
        rw [div_lt_iff₀ (by positivity)]
        have h1 : r₀ / δ < (n : ℝ) + 1 := lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hn)
        have := (div_lt_iff₀ hδ_pos).mp h1; linarith
      have hint_eq : boxKernel E h a b z y =
          ∫ z', ∫ y', boxKernel E h a b z y * (φz n).toFun z' * (φy n).toFun y' := by
        simp_rw [integral_const_mul, hφy_int n, mul_one, integral_const_mul, hφz_int n, mul_one]
      rw [Real.dist_eq, hint_eq]
      have hsub_int : (∫ z', ∫ y', boxKernel E h a b z' y' * (φz n).toFun z' * (φy n).toFun y') -
          (∫ z', ∫ y', boxKernel E h a b z y * (φz n).toFun z' * (φy n).toFun y') =
          ∫ z', ∫ y', (boxKernel E h a b z' y' - boxKernel E h a b z y) * (φz n).toFun z' * (φy n).toFun y' := by
        have hI1 : ∀ z', Integrable (fun y' => boxKernel E h a b z' y' * (φz n).toFun z' * (φy n).toFun y') := fun z' =>
          (((continuous_boxKernel hh hE hab).comp (continuous_const.prodMk continuous_id) |>.mul continuous_const).mul
            (φy n).contDiff.continuous).integrable_of_hasCompactSupport (φy n).hasCompactSupport.mul_left
        have hI2 : ∀ z', Integrable (fun y' => boxKernel E h a b z y * (φz n).toFun z' * (φy n).toFun y') := fun z' =>
          (continuous_const.mul (φy n).contDiff.continuous).integrable_of_hasCompactSupport (φy n).hasCompactSupport.mul_left
        have hO1 : Integrable (fun z' => ∫ y', boxKernel E h a b z' y' * (φz n).toFun z' * (φy n).toFun y') := by
          have hF : Integrable (fun p : Euc k × Euc k => boxKernel E h a b p.1 p.2 * (φz n).toFun p.1 * (φy n).toFun p.2) :=
            (((continuous_boxKernel hh hE hab).mul ((φz n).contDiff.continuous.comp continuous_fst)).mul
              ((φy n).contDiff.continuous.comp continuous_snd)).integrable_of_hasCompactSupport
              (HasCompactSupport.of_support_subset_isCompact ((φz n).hasCompactSupport.prod (φy n).hasCompactSupport)
                fun p hp => by
                  rw [Function.mem_support] at hp
                  exact ⟨subset_tsupport _ (right_ne_zero_of_mul (left_ne_zero_of_mul hp)),
                    subset_tsupport _ (right_ne_zero_of_mul hp)⟩)
          exact hF.integral_prod_left
        have hO2 : Integrable (fun z' => ∫ y', boxKernel E h a b z y * (φz n).toFun z' * (φy n).toFun y') := by
          simp_rw [integral_const_mul, hφy_int n, mul_one]
          exact (continuous_const.mul (φz n).contDiff.continuous).integrable_of_hasCompactSupport (φz n).hasCompactSupport.mul_left
        rw [← integral_sub hO1 hO2]
        refine integral_congr_ae (Eventually.of_forall fun z' => ?_)
        dsimp only
        rw [← integral_sub (hI1 z') (hI2 z')]
        refine integral_congr_ae (Eventually.of_forall fun y' => by ring)
      rw [hsub_int]
      have hbound_y : ∀ z', |∫ y', (boxKernel E h a b z' y' - boxKernel E h a b z y) * (φz n).toFun z' * (φy n).toFun y'| ≤
          (ε / 2) * (φz n).toFun z' := fun z' => by
        by_cases hz' : z' ∈ Metric.ball z (r₀ / ((n : ℝ) + 1))
        · calc |∫ y', (boxKernel E h a b z' y' - boxKernel E h a b z y) * (φz n).toFun z' * (φy n).toFun y'|
              ≤ ∫ y', |(boxKernel E h a b z' y' - boxKernel E h a b z y) * (φz n).toFun z' * (φy n).toFun y'| :=
                abs_integral_le_integral_abs
            _ ≤ ∫ y', (ε / 2) * (φz n).toFun z' * (φy n).toFun y' := by
                refine integral_mono
                  ((((((continuous_boxKernel hh hE hab).comp (continuous_const.prodMk continuous_id)).sub continuous_const).mul
                    continuous_const).mul (φy n).contDiff.continuous).abs.integrable_of_hasCompactSupport
                    (φy n).hasCompactSupport.mul_left.norm)
                  ((continuous_const.mul (φy n).contDiff.continuous).integrable_of_hasCompactSupport
                    (φy n).hasCompactSupport.mul_left) fun y' => ?_
                by_cases hy' : y' ∈ Metric.ball y (r₀ / ((n : ℝ) + 1))
                · rw [abs_mul, abs_mul, abs_of_nonneg (hφz_nn n z'), abs_of_nonneg (hφy_nn n y')]
                  have hd : dist (z', y') (z, y) < δ := by
                    rw [Prod.dist_eq, max_lt_iff]
                    exact ⟨(Metric.mem_ball.mp hz').trans hrn, (Metric.mem_ball.mp hy').trans hrn⟩
                  have hklt : |boxKernel E h a b z' y' - boxKernel E h a b z y| < ε / 2 := by
                    simpa [Real.dist_eq] using hδ hd
                  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hklt.le (hφz_nn n z')) (hφy_nn n y')
                · have h0 : (φy n).toFun y' = 0 := image_eq_zero_of_notMem_tsupport (fun hm => hy' ((φy n).tsupport_subset hm))
                  simp [h0]
            _ = (ε / 2) * (φz n).toFun z' := by rw [integral_const_mul, hφy_int n, mul_one]
        · have h0 : (φz n).toFun z' = 0 := image_eq_zero_of_notMem_tsupport (fun hm => hz' ((φz n).tsupport_subset hm))
          simp [h0]
      have hInt_l : Integrable (fun z' => |∫ y', (boxKernel E h a b z' y' - boxKernel E h a b z y) *
          (φz n).toFun z' * (φy n).toFun y'|) := by
        have hF : Integrable (fun p : Euc k × Euc k => (boxKernel E h a b p.1 p.2 - boxKernel E h a b z y) *
            (φz n).toFun p.1 * (φy n).toFun p.2) :=
          (((((continuous_boxKernel hh hE hab).sub continuous_const).mul ((φz n).contDiff.continuous.comp continuous_fst)).mul
            ((φy n).contDiff.continuous.comp continuous_snd))).integrable_of_hasCompactSupport
            (HasCompactSupport.of_support_subset_isCompact ((φz n).hasCompactSupport.prod (φy n).hasCompactSupport)
              fun p hp => by
                rw [Function.mem_support] at hp
                exact ⟨subset_tsupport _ (right_ne_zero_of_mul (left_ne_zero_of_mul hp)),
                  subset_tsupport _ (right_ne_zero_of_mul hp)⟩)
        exact hF.integral_prod_left.abs
      calc |∫ z', ∫ y', (boxKernel E h a b z' y' - boxKernel E h a b z y) * (φz n).toFun z' * (φy n).toFun y'|
          ≤ ∫ z', |∫ y', (boxKernel E h a b z' y' - boxKernel E h a b z y) * (φz n).toFun z' * (φy n).toFun y'| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ z', (ε / 2) * (φz n).toFun z' :=
            integral_mono hInt_l ((continuous_const.mul (φz n).contDiff.continuous).integrable_of_hasCompactSupport
              (φz n).hasCompactSupport.mul_left) hbound_y
        _ = ε / 2 := by rw [integral_const_mul, hφz_int n, mul_one]
        _ < ε := by linarith
  -- Use the SAME bump sequences φz, φy for E₁ and E₂!
  choose φz hφz_nn hφz_int using fun n : ℕ =>
    exists_smooth_bump_prob z (r := r₀ / ((n : ℝ) + 1)) (by positivity)
  choose φy hφy_nn hφy_int using fun n : ℕ =>
    exists_smooth_bump_prob y (r := r₀ / ((n : ℝ) + 1)) (by positivity)
  let fn : ℕ → TestFnPlane k (openBox a b) := fun n =>
    ⟨(φy n).toFun, (φy n).contDiff, (φy n).hasCompactSupport,
      (φy n).tsupport_subset.trans ((Metric.ball_subset_ball (div_le_self hr₀.le (by linarith))).trans hsub_y)⟩
  let gn : ℕ → TestFnPlane k (openBox a b) := fun n =>
    ⟨(φz n).toFun, (φz n).contDiff, (φz n).hasCompactSupport,
      (φz n).tsupport_subset.trans ((Metric.ball_subset_ball (div_le_self hr₀.le (by linarith))).trans hsub_z)⟩
  have hlim_seq : ∀ (E : ℝ) (hE : E < Real.pi ^ 2 / h ^ 2),
      Tendsto (fun n => ∫ z', ∫ y', boxKernel E h a b z' y' * (gn n).toFun z' * (fn n).toFun y')
        atTop (𝓝 (boxKernel E h a b z y)) := fun E hE => by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp ((continuous_boxKernel hh hE hab).continuousAt (x := (z, y)))
      (ε / 2) (by positivity)
    obtain ⟨N, hN⟩ := exists_nat_gt (r₀ / δ)
    refine ⟨N, fun n hn => ?_⟩
    have hrn : r₀ / ((n : ℝ) + 1) < δ := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 : r₀ / δ < (n : ℝ) + 1 := lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hn)
      have := (div_lt_iff₀ hδ_pos).mp h1; linarith
    have hint_eq : boxKernel E h a b z y =
        ∫ z', ∫ y', boxKernel E h a b z y * (gn n).toFun z' * (fn n).toFun y' := by
      simp_rw [integral_const_mul, show ∫ y', (fn n).toFun y' = 1 from hφy_int n, mul_one,
        integral_const_mul, show ∫ z', (gn n).toFun z' = 1 from hφz_int n, mul_one]
    rw [Real.dist_eq, hint_eq]
    have hI1 : ∀ z', Integrable (fun y' => boxKernel E h a b z' y' * (gn n).toFun z' * (fn n).toFun y') := fun z' =>
      (((continuous_boxKernel hh hE hab).comp (continuous_const.prodMk continuous_id) |>.mul continuous_const).mul
        (fn n).contDiff.continuous).integrable_of_hasCompactSupport (fn n).hasCompactSupport.mul_left
    have hI2 : ∀ z', Integrable (fun y' => boxKernel E h a b z y * (gn n).toFun z' * (fn n).toFun y') := fun z' =>
      (continuous_const.mul (fn n).contDiff.continuous).integrable_of_hasCompactSupport (fn n).hasCompactSupport.mul_left
    have hF : Integrable (fun p : Euc k × Euc k => (boxKernel E h a b p.1 p.2 - boxKernel E h a b z y) *
        (gn n).toFun p.1 * (fn n).toFun p.2) :=
      ((((continuous_boxKernel hh hE hab).sub continuous_const).mul ((gn n).contDiff.continuous.comp continuous_fst)).mul
        ((fn n).contDiff.continuous.comp continuous_snd)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact ((gn n).hasCompactSupport.prod (fn n).hasCompactSupport)
          fun p hp => by
            rw [Function.mem_support] at hp
            exact ⟨subset_tsupport _ (right_ne_zero_of_mul (left_ne_zero_of_mul hp)),
              subset_tsupport _ (right_ne_zero_of_mul hp)⟩)
    have hO1 : Integrable (fun z' => ∫ y', boxKernel E h a b z' y' * (gn n).toFun z' * (fn n).toFun y') :=
      (((continuous_boxKernel hh hE hab).mul ((gn n).contDiff.continuous.comp continuous_fst)).mul
        ((fn n).contDiff.continuous.comp continuous_snd)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact ((gn n).hasCompactSupport.prod (fn n).hasCompactSupport)
          fun p hp => by
            rw [Function.mem_support] at hp
            exact ⟨subset_tsupport _ (right_ne_zero_of_mul (left_ne_zero_of_mul hp)),
              subset_tsupport _ (right_ne_zero_of_mul hp)⟩) |>.integral_prod_left
    have hO2 : Integrable (fun z' => ∫ y', boxKernel E h a b z y * (gn n).toFun z' * (fn n).toFun y') := by
      simp_rw [integral_const_mul, show ∫ y', (fn n).toFun y' = 1 from hφy_int n, mul_one]
      exact (continuous_const.mul (gn n).contDiff.continuous).integrable_of_hasCompactSupport (gn n).hasCompactSupport.mul_left
    have hsub : (∫ z', ∫ y', boxKernel E h a b z' y' * (gn n).toFun z' * (fn n).toFun y') -
        (∫ z', ∫ y', boxKernel E h a b z y * (gn n).toFun z' * (fn n).toFun y') =
        ∫ z', ∫ y', (boxKernel E h a b z' y' - boxKernel E h a b z y) * (gn n).toFun z' * (fn n).toFun y' := by
      rw [← integral_sub hO1 hO2]
      refine integral_congr_ae (Eventually.of_forall fun z' => ?_)
      dsimp only
      rw [← integral_sub (hI1 z') (hI2 z')]
      refine integral_congr_ae (Eventually.of_forall fun y' => by ring)
    rw [hsub]
    calc |∫ z', ∫ y', (boxKernel E h a b z' y' - boxKernel E h a b z y) * (gn n).toFun z' * (fn n).toFun y'|
        ≤ ∫ z', |∫ y', (boxKernel E h a b z' y' - boxKernel E h a b z y) * (gn n).toFun z' * (fn n).toFun y'| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ z', (ε / 2) * (gn n).toFun z' := by
          refine integral_mono hF.integral_prod_left.abs
            ((continuous_const.mul (gn n).contDiff.continuous).integrable_of_hasCompactSupport
              (gn n).hasCompactSupport.mul_left) fun z' => ?_
          by_cases hz' : z' ∈ Metric.ball z (r₀ / ((n : ℝ) + 1))
          · calc |∫ y', (boxKernel E h a b z' y' - boxKernel E h a b z y) * (gn n).toFun z' * (fn n).toFun y'|
                ≤ ∫ y', |(boxKernel E h a b z' y' - boxKernel E h a b z y) * (gn n).toFun z' * (fn n).toFun y'| :=
                  abs_integral_le_integral_abs
              _ ≤ ∫ y', (ε / 2) * (gn n).toFun z' * (fn n).toFun y' := by
                  refine integral_mono
                    ((((((continuous_boxKernel hh hE hab).comp (continuous_const.prodMk continuous_id)).sub continuous_const).mul
                      continuous_const).mul (fn n).contDiff.continuous).abs.integrable_of_hasCompactSupport
                      (fn n).hasCompactSupport.mul_left.norm)
                    ((continuous_const.mul (fn n).contDiff.continuous).integrable_of_hasCompactSupport
                      (fn n).hasCompactSupport.mul_left) fun y' => ?_
                  by_cases hy' : y' ∈ Metric.ball y (r₀ / ((n : ℝ) + 1))
                  · rw [abs_mul, abs_mul, abs_of_nonneg (hφz_nn n z'), abs_of_nonneg (hφy_nn n y')]
                    have hd : dist (z', y') (z, y) < δ := by
                      rw [Prod.dist_eq, max_lt_iff]
                      exact ⟨(Metric.mem_ball.mp hz').trans hrn, (Metric.mem_ball.mp hy').trans hrn⟩
                    have hklt : |boxKernel E h a b z' y' - boxKernel E h a b z y| < ε / 2 := by
                      simpa [Real.dist_eq] using hδ hd
                    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hklt.le (hφz_nn n z')) (hφy_nn n y')
                  · have h0 : (fn n).toFun y' = 0 := image_eq_zero_of_notMem_tsupport (fun hm => hy' ((φy n).tsupport_subset hm))
                    simp [h0]
              _ = (ε / 2) * (gn n).toFun z' := by
                  rw [integral_const_mul, show ∫ y', (fn n).toFun y' = 1 from hφy_int n, mul_one]
          · have h0 : (gn n).toFun z' = 0 := image_eq_zero_of_notMem_tsupport (fun hm => hz' ((φz n).tsupport_subset hm))
            simp [h0]
      _ = ε / 2 := by rw [integral_const_mul, show ∫ z', (gn n).toFun z' = 1 from hφz_int n, mul_one]
      _ < ε := by linarith
  refine le_of_tendsto_of_tendsto (hlim_seq E₁ hE₁) (hlim_seq E₂ hE₂) (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [← box_endPairing_eq_integral_boxKernel hh hE₁ hab (fn n) (gn n),
      ← box_endPairing_eq_integral_boxKernel hh hE₂ hab (fn n) (gn n)]
  exact endPairing_energy_mono hh hE₁ hE₂ h12 hO _ _ (hφy_nn n) (hφz_nn n)

/-- 1D second-derivative test at a local minimum: if `f` has a local minimum at `x₀` and is
twice differentiable at `x₀`, then `deriv (deriv f) x₀ ≥ 0`. -/
private lemma deriv_deriv_nonneg_of_isLocalMin {f : ℝ → ℝ} {x₀ : ℝ}
    (hmin : IsLocalMin f x₀)
    (hd1 : ∀ᶠ x in 𝓝 x₀, HasDerivAt f (deriv f x) x)
    (hd2 : HasDerivAt (deriv f) (deriv (deriv f) x₀) x₀) :
    0 ≤ deriv (deriv f) x₀ := by
  have hf'0 : deriv f x₀ = 0 := hmin.deriv_eq_zero
  by_contra hneg
  push Not at hneg
  have hslope := hd2.tendsto_slope_zero_right
  rw [hf'0] at hslope
  have hev_neg : ∀ᶠ s in 𝓝[>] (0 : ℝ), deriv f (x₀ + s) < 0 := by
    have h1 := hslope.eventually (isOpen_Iio.mem_nhds hneg)
    filter_upwards [h1, self_mem_nhdsWithin] with s hs hs0
    have hpos : 0 < s := hs0
    have : s⁻¹ * (deriv f (x₀ + s) - 0) < 0 := hs
    rw [sub_zero] at this
    nlinarith [inv_pos.mpr hpos]
  obtain ⟨δ₁, hδ₁, hsub₁⟩ := Metric.mem_nhdsWithin_iff.mp hev_neg
  obtain ⟨δ₂, hδ₂, hsub₂⟩ := Metric.eventually_nhds_iff.mp (hmin.and hd1)
  set δ := min δ₁ δ₂ / 2
  have hδ : 0 < δ := by positivity
  have hδ_le1 : δ < δ₁ := by dsimp [δ]; linarith [min_le_left δ₁ δ₂]
  have hδ_le2 : δ < δ₂ := by dsimp [δ]; linarith [min_le_right δ₁ δ₂]
  have hcont : ContinuousOn f (Set.Icc x₀ (x₀ + δ)) := fun x hx =>
    (hsub₂ (show dist x x₀ < δ₂ by
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hx.1])]; linarith [hx.2, hδ_le2])).2.continuousAt.continuousWithinAt
  have hdiff : ∀ x ∈ Set.Ioo x₀ (x₀ + δ), DifferentiableWithinAt ℝ f (Set.Ioo x₀ (x₀ + δ)) x := fun x hx =>
    (hsub₂ (show dist x x₀ < δ₂ by
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hx.1])]; linarith [hx.2, hδ_le2])).2.differentiableAt.differentiableWithinAt
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope f (by linarith : x₀ < x₀ + δ) hcont hdiff
  have hc_neg : deriv f c < 0 := by
    have hcs : c - x₀ ∈ Set.Ioi (0 : ℝ) := sub_pos.mpr hc_mem.1
    have hcd : c - x₀ ∈ Metric.ball (0 : ℝ) δ₁ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hcs]; linarith [hc_mem.2, hδ_le1]
    simpa [add_sub_cancel] using hsub₁ ⟨hcd, hcs⟩
  have hfx_le : f (x₀ + δ) < f x₀ := by
    have hlt := hc_eq ▸ hc_neg
    have := (div_lt_iff₀ (by linarith : (0 : ℝ) < (x₀ + δ) - x₀)).mp hlt
    linarith
  have hfx_ge : f x₀ ≤ f (x₀ + δ) :=
    (hsub₂ (show dist (x₀ + δ) x₀ < δ₂ by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ]; linarith [hδ_le2])).1
  linarith

/-- Classical `C²` radial barrier lemma for `(Δ + E') u = 0` with `E' ≤ 0`:
if `u ≥ 0` on `closedBall p (2 r)`, `u ≥ c > 0` on `closedBall p r`, and `(Δ + E') u = 0` on
`ball p (2 r)`, then `u(q) ≥ (c / exp(-α r²)) * (exp(-α ‖q - p‖²) - exp(-4 α r²))` on the
annulus `r ≤ ‖q - p‖ ≤ 2 r` for large enough `α > 0`. -/
private lemma radial_barrier_annulus {k : ℕ} {E' : ℝ} (hE' : E' ≤ 0)
    {p : SlabPoint k} {r c : ℝ} (hr : 0 < r) (hc : 0 < c)
    {u : SlabPoint k → ℝ}
    (hu_cont : ContinuousOn u (Metric.closedBall p (2 * r)))
    (hu_nn : ∀ q ∈ Metric.closedBall p (2 * r), 0 ≤ u q)
    (hu_ge : ∀ q ∈ Metric.closedBall p r, c ≤ u q)
    (hu_pde : ∀ q ∈ Metric.ball p (2 * r),
      (∀ᶠ t in 𝓝 q.1, HasDerivAt (fun s => u (s, q.2)) (deriv (fun s => u (s, q.2)) t) t) ∧
      HasDerivAt (fun s => deriv (fun τ => u (τ, q.2)) s) (deriv (fun s => deriv (fun τ => u (τ, q.2)) s) q.1) q.1 ∧
      (∀ i : Fin k,
        (∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt (fun σ : ℝ => u (q.1, q.2 + σ • EuclideanSpace.single i (1 : ℝ)))
          (deriv (fun σ : ℝ => u (q.1, q.2 + σ • EuclideanSpace.single i (1 : ℝ))) s) s) ∧
        HasDerivAt (fun s : ℝ => deriv (fun σ : ℝ => u (q.1, q.2 + σ • EuclideanSpace.single i (1 : ℝ))) s)
          (deriv (fun s : ℝ => deriv (fun σ : ℝ => u (q.1, q.2 + σ • EuclideanSpace.single i (1 : ℝ))) s) 0) 0) ∧
      deriv (fun s => deriv (fun τ => u (τ, q.2)) s) q.1 +
        (∑ i : Fin k, deriv (fun s : ℝ => deriv (fun σ : ℝ => u (q.1, q.2 + σ • EuclideanSpace.single i (1 : ℝ))) s) 0) +
        E' * u q = 0) :
    ∃ α > 0, ∀ q : SlabPoint k, r ≤ Real.sqrt ((q.1 - p.1) ^ 2 + ‖q.2 - p.2‖ ^ 2) →
      Real.sqrt ((q.1 - p.1) ^ 2 + ‖q.2 - p.2‖ ^ 2) ≤ 2 * r →
      (c * Real.exp (α * r ^ 2)) *
        (Real.exp (-α * ((q.1 - p.1) ^ 2 + ‖q.2 - p.2‖ ^ 2)) - Real.exp (-4 * α * r ^ 2)) ≤ u q := by
  -- Note: on SlabPoint k = ℝ × Euc k, dist q p = max |q.1 - p.1| ‖q.2 - p.2‖ ≤ √((q.1 - p.1)² + ‖q.2 - p.2‖²)!
  -- So √((q.1 - p.1)² + ‖q.2 - p.2‖²) ≤ 2 * r implies q ∈ Metric.closedBall p (2 * r), and
  -- √((q.1 - p.1)² + ‖q.2 - p.2‖²) < 2 * r implies q ∈ Metric.ball p (2 * r)!
  -- Wait: on Euclidean sphere √((q.1 - p.1)² + ‖q.2 - p.2‖²) = r, dist q p ≤ r so q ∈ closedBall p r!
  set α : ℝ := ((2 * ((k : ℝ) + 1) + |E'|) / (4 * r ^ 2)) + 1
  have hα_pos : 0 < α := by positivity
  refine ⟨α, hα_pos, ?_⟩
  let sqD : SlabPoint k → ℝ := fun q => (q.1 - p.1) ^ 2 + ‖q.2 - p.2‖ ^ 2
  let φ : SlabPoint k → ℝ := fun q => Real.exp (-α * sqD q) - Real.exp (-4 * α * r ^ 2)
  set ε : ℝ := c * Real.exp (α * r ^ 2)
  have hε_pos : 0 < ε := by positivity
  let v : SlabPoint k → ℝ := fun q => u q - ε * φ q
  -- Compact Euclidean annulus A = {q | r² ≤ sqD q ∧ sqD q ≤ 4 r²}
  let A : Set (SlabPoint k) := {q | r ^ 2 ≤ sqD q ∧ sqD q ≤ 4 * r ^ 2}
  have hsqD_cont : Continuous sqD :=
    ((continuous_fst.sub continuous_const).pow 2).add ((continuous_snd.sub continuous_const).norm.pow 2)
  have hA_sub_cb : A ⊆ Metric.closedBall p (2 * r) := fun q hq => by
    rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq]
    have h1 : (q.1 - p.1) ^ 2 ≤ (2 * r) ^ 2 := by nlinarith [hq.2, sq_nonneg ‖q.2 - p.2‖]
    have h2 : ‖q.2 - p.2‖ ^ 2 ≤ (2 * r) ^ 2 := by nlinarith [hq.2, sq_nonneg (q.1 - p.1)]
    exact ⟨by nlinarith [abs_nonneg (q.1 - p.1), sq_abs (q.1 - p.1)],
      by rw [dist_eq_norm]; nlinarith [norm_nonneg (q.2 - p.2)]⟩
  have hA_closed : IsClosed A :=
    (isClosed_le continuous_const hsqD_cont).inter (isClosed_le hsqD_cont continuous_const)
  have hA_cpt : IsCompact A := (isCompact_closedBall p (2 * r)).of_isClosed_subset hA_closed hA_sub_cb
  have hφ_cont : Continuous φ :=
    (Real.continuous_exp.comp (continuous_const.mul hsqD_cont)).sub continuous_const
  have hv_cont : ContinuousOn v A := (hu_cont.mono hA_sub_cb).sub (continuous_const.mul hφ_cont).continuousOn
  -- Show v ≥ 0 on all of A (if min < 0, it occurs at an interior point q₀ with r² < sqD q₀ < 4 r², contradiction!)
  have hv_nn : ∀ q ∈ A, 0 ≤ v q := by
    by_contra hnot
    push Not at hnot
    obtain ⟨q₁, hq₁A, hq₁_neg⟩ := hnot
    obtain ⟨q₀, hq₀A, hq₀_min⟩ := hA_cpt.exists_isMinOn ⟨q₁, hq₁A⟩ hv_cont
    have hv₀_neg : v q₀ < 0 := lt_of_le_of_lt (hq₀_min hq₁A) hq₁_neg
    -- q₀ cannot have sqD q₀ = r² or sqD q₀ = 4 r²!
    have hsq_gt : r ^ 2 < sqD q₀ := by
      refine lt_of_le_of_ne hq₀A.1 ?_
      intro heq
      have hcb : q₀ ∈ Metric.closedBall p r := by
        rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq]
        have h1 : (q₀.1 - p.1) ^ 2 ≤ r ^ 2 := by nlinarith [heq, sq_nonneg ‖q₀.2 - p.2‖]
        have h2 : ‖q₀.2 - p.2‖ ^ 2 ≤ r ^ 2 := by nlinarith [heq, sq_nonneg (q₀.1 - p.1)]
        exact ⟨by nlinarith [abs_nonneg (q₀.1 - p.1), sq_abs (q₀.1 - p.1)],
          by rw [dist_eq_norm]; nlinarith [norm_nonneg (q₀.2 - p.2)]⟩
      have hge := hu_ge q₀ hcb
      have hφ_le : φ q₀ ≤ Real.exp (-α * r ^ 2) := by
        dsimp [φ]; rw [← heq]; linarith [Real.exp_pos (-4 * α * r ^ 2)]
      have hεφ : ε * φ q₀ ≤ c := by
        calc ε * φ q₀ ≤ (c * Real.exp (α * r ^ 2)) * Real.exp (-α * r ^ 2) :=
              mul_le_mul_of_nonneg_left hφ_le hε_pos.le
          _ = c * (Real.exp (α * r ^ 2) * Real.exp (-(α * r ^ 2))) := by ring_nf
          _ = c := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      have : 0 ≤ v q₀ := by dsimp [v]; linarith
      linarith
    have hsq_lt : sqD q₀ < 4 * r ^ 2 := by
      refine lt_of_le_of_ne hq₀A.2 ?_
      intro heq
      have hφ0 : φ q₀ = 0 := by dsimp [φ]; rw [heq]; ring_nf
      have hnn := hu_nn q₀ (hA_sub_cb hq₀A)
      have : 0 ≤ v q₀ := by dsimp [v]; rw [hφ0]; linarith
      linarith
    have hq₀_ball : q₀ ∈ Metric.ball p (2 * r) := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq]
      have h1 : (q₀.1 - p.1) ^ 2 < (2 * r) ^ 2 := by nlinarith [hsq_lt, sq_nonneg ‖q₀.2 - p.2‖]
      have h2 : ‖q₀.2 - p.2‖ ^ 2 < (2 * r) ^ 2 := by nlinarith [hsq_lt, sq_nonneg (q₀.1 - p.1)]
      exact ⟨by nlinarith [abs_nonneg (q₀.1 - p.1), sq_abs (q₀.1 - p.1)],
        by rw [dist_eq_norm]; nlinarith [norm_nonneg (q₀.2 - p.2)]⟩
    have hA_nhds : A ∈ 𝓝 q₀ := by
      have hopen : IsOpen {q : SlabPoint k | r ^ 2 < sqD q ∧ sqD q < 4 * r ^ 2} :=
        (isOpen_lt continuous_const hsqD_cont).inter (isOpen_lt hsqD_cont continuous_const)
      exact Filter.mem_of_superset (hopen.mem_nhds ⟨hsq_gt, hsq_lt⟩) fun q hq => ⟨hq.1.le, hq.2.le⟩
    have hloc_min : IsLocalMin v q₀ :=
      Filter.mem_of_superset hA_nhds fun q hq => hq₀_min hq
    -- Compute second derivatives of φ along t and each y_i!
    have hφ_t : ∀ t : ℝ,
        HasDerivAt (fun s => φ (s, q₀.2)) (-2 * α * (t - p.1) * Real.exp (-α * sqD (t, q₀.2))) t := fun t => by
      have h1 : HasDerivAt (fun s => -α * ((s - p.1) ^ 2 + ‖q₀.2 - p.2‖ ^ 2)) (-α * (2 * (t - p.1))) t := by
        have ha : HasDerivAt (fun s => (s - p.1) ^ 2) (2 * (t - p.1)) t := by
          have h0 := ((hasDerivAt_id t).sub_const p.1).fun_pow 2
          simpa using h0
        exact (ha.add_const _).const_mul (-α)
      have h2 := ((Real.hasDerivAt_exp _).comp t h1).sub_const (Real.exp (-4 * α * r ^ 2))
      exact h2.congr_deriv (by ring)
    have hφ_tt : HasDerivAt (fun t => deriv (fun s => φ (s, q₀.2)) t)
        ((4 * α ^ 2 * (q₀.1 - p.1) ^ 2 - 2 * α) * Real.exp (-α * sqD q₀)) q₀.1 := by
      have hfun : (fun t => deriv (fun s => φ (s, q₀.2)) t) =
          fun t => -2 * α * (t - p.1) * Real.exp (-α * sqD (t, q₀.2)) := funext fun t => (hφ_t t).deriv
      rw [hfun]
      have h1 : HasDerivAt (fun t => -2 * α * (t - p.1)) (-2 * α) q₀.1 := by
        simpa using ((hasDerivAt_id q₀.1).sub_const p.1).const_mul (-2 * α)
      have h2 : HasDerivAt (fun t => Real.exp (-α * sqD (t, q₀.2)))
          (-2 * α * (q₀.1 - p.1) * Real.exp (-α * sqD q₀)) q₀.1 := by
        have h1' := (hφ_t q₀.1).add_const (Real.exp (-4 * α * r ^ 2))
        simpa [φ] using h1'
      have h3 := h1.mul h2
      convert h3 using 1; ring
    have hsq_dir : ∀ (i : Fin k) (σ : ℝ),
        sqD (q₀.1, q₀.2 + σ • EuclideanSpace.single i (1 : ℝ)) =
          sqD q₀ + 2 * σ * (q₀.2 i - p.2 i) + σ ^ 2 := fun i σ => by
      dsimp only [sqD]
      have hnorm : ‖(q₀.2 + σ • EuclideanSpace.single i (1 : ℝ)) - p.2‖ ^ 2 =
          ‖q₀.2 - p.2‖ ^ 2 + 2 * σ * (q₀.2 i - p.2 i) + σ ^ 2 := by
        rw [add_sub_right_comm, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
          inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left, real_inner_smul_right,
          real_inner_smul_left, real_inner_smul_right]
        have h1 : ⟪EuclideanSpace.single i (1 : ℝ), q₀.2 - p.2⟫ = q₀.2 i - p.2 i := by
          rw [EuclideanSpace.inner_single_left]; simp
        have h2 : ⟪q₀.2 - p.2, EuclideanSpace.single i (1 : ℝ)⟫ = q₀.2 i - p.2 i := by
          rw [real_inner_comm]; exact h1
        have h3 : ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single i (1 : ℝ)⟫ = 1 := by
          rw [EuclideanSpace.inner_single_left]; simp [EuclideanSpace.single]
        rw [h1, h2, h3]; ring
      rw [hnorm]; ring
    have hφ_yi : ∀ (i : Fin k) (s : ℝ),
        HasDerivAt (fun σ : ℝ => φ (q₀.1, q₀.2 + σ • EuclideanSpace.single i (1 : ℝ)))
          (-2 * α * (q₀.2 i - p.2 i + s) * Real.exp (-α * sqD (q₀.1, q₀.2 + s • EuclideanSpace.single i (1 : ℝ)))) s := fun i s => by
      have h1 : HasDerivAt (fun σ : ℝ => -α * (sqD q₀ + 2 * σ * (q₀.2 i - p.2 i) + σ ^ 2))
          (-α * (2 * (q₀.2 i - p.2 i) + 2 * s)) s := by
        have ha : HasDerivAt (fun σ : ℝ => sqD q₀ + 2 * σ * (q₀.2 i - p.2 i) + σ ^ 2)
            (2 * (q₀.2 i - p.2 i) + 2 * s) s := by
          have hlin : HasDerivAt (fun σ : ℝ => 2 * σ * (q₀.2 i - p.2 i)) (2 * (q₀.2 i - p.2 i)) s := by
            have h0 := ((hasDerivAt_id s).const_mul (2 : ℝ)).mul_const (q₀.2 i - p.2 i)
            simpa using h0
          have hsq' : HasDerivAt (fun σ : ℝ => σ ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
          exact (hlin.const_add (sqD q₀)).add hsq'
        exact ha.const_mul (-α)
      have h2 := ((Real.hasDerivAt_exp _).comp s h1).sub_const (Real.exp (-4 * α * r ^ 2))
      have hfun : (fun σ : ℝ => φ (q₀.1, q₀.2 + σ • EuclideanSpace.single i (1 : ℝ))) =
          fun σ => Real.exp (-α * (sqD q₀ + 2 * σ * (q₀.2 i - p.2 i) + σ ^ 2)) - Real.exp (-4 * α * r ^ 2) := by
        ext σ; simp [φ, hsq_dir]
      rw [hfun]
      exact h2.congr_deriv (by rw [hsq_dir]; ring)
    have hφ_yiyi : ∀ i : Fin k,
        HasDerivAt (fun s : ℝ => deriv (fun σ : ℝ => φ (q₀.1, q₀.2 + σ • EuclideanSpace.single i (1 : ℝ))) s)
          ((4 * α ^ 2 * (q₀.2 i - p.2 i) ^ 2 - 2 * α) * Real.exp (-α * sqD q₀)) 0 := fun i => by
      have hfun : (fun s : ℝ => deriv (fun σ : ℝ => φ (q₀.1, q₀.2 + σ • EuclideanSpace.single i (1 : ℝ))) s) =
          fun s => -2 * α * (q₀.2 i - p.2 i + s) *
            Real.exp (-α * sqD (q₀.1, q₀.2 + s • EuclideanSpace.single i (1 : ℝ))) := funext fun s => (hφ_yi i s).deriv
      rw [hfun]
      have h1 : HasDerivAt (fun s : ℝ => -2 * α * (q₀.2 i - p.2 i + s)) (-2 * α) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add (q₀.2 i - p.2 i)).const_mul (-2 * α)
      have h2 : HasDerivAt (fun s : ℝ => Real.exp (-α * sqD (q₀.1, q₀.2 + s • EuclideanSpace.single i (1 : ℝ))))
          (-2 * α * (q₀.2 i - p.2 i) * Real.exp (-α * sqD q₀)) 0 := by
        have h1' := (hφ_yi i 0).add_const (Real.exp (-4 * α * r ^ 2))
        simpa [φ] using h1'
      have h3 := h1.mul h2
      convert h3 using 1; simp; ring
    -- Apply 2nd derivative test to v at q₀ in t and each y_i!
    obtain ⟨hu_t1, hu_t2, hu_y, hu_lap⟩ := hu_pde q₀ hq₀_ball
    have hv_tt_nn : 0 ≤ deriv (fun s => deriv (fun τ => u (τ, q₀.2)) s) q₀.1 -
        ε * ((4 * α ^ 2 * (q₀.1 - p.1) ^ 2 - 2 * α) * Real.exp (-α * sqD q₀)) := by
      have hmin_t : IsLocalMin (fun t => v (t, q₀.2)) q₀.1 :=
        hloc_min.comp_continuous (continuous_id.prodMk continuous_const).continuousAt
      have hd1_v : ∀ᶠ t in 𝓝 q₀.1,
          HasDerivAt (fun s => v (s, q₀.2))
            (deriv (fun s => u (s, q₀.2)) t - ε * deriv (fun s => φ (s, q₀.2)) t) t := by
        filter_upwards [hu_t1] with t ht
        exact ht.sub ((hφ_t t).const_mul ε) |>.congr_deriv (by rw [(hφ_t t).deriv])
      have hderiv_ev : (deriv (fun s => v (s, q₀.2))) =ᶠ[𝓝 q₀.1]
          fun t => deriv (fun s => u (s, q₀.2)) t - ε * deriv (fun s => φ (s, q₀.2)) t := by
        filter_upwards [hd1_v] with t ht; exact ht.deriv
      have hd2_v : HasDerivAt (deriv (fun s => v (s, q₀.2)))
          (deriv (fun s => deriv (fun τ => u (τ, q₀.2)) s) q₀.1 -
            ε * ((4 * α ^ 2 * (q₀.1 - p.1) ^ 2 - 2 * α) * Real.exp (-α * sqD q₀))) q₀.1 :=
        (hu_t2.sub (hφ_tt.const_mul ε)).congr_of_eventuallyEq hderiv_ev
      have hd2_v' : HasDerivAt (deriv (fun s => v (s, q₀.2))) (deriv (deriv (fun s => v (s, q₀.2))) q₀.1) q₀.1 := by
        rw [hd2_v.deriv]; exact hd2_v
      have h1 := deriv_deriv_nonneg_of_isLocalMin hmin_t
        (hd1_v.mono fun t ht => by rw [ht.deriv]; exact ht) hd2_v'
      rwa [hd2_v.deriv] at h1
    have hv_yi_nn : ∀ i : Fin k,
        0 ≤ deriv (fun s : ℝ => deriv (fun σ : ℝ => u (q₀.1, q₀.2 + σ • EuclideanSpace.single i (1 : ℝ))) s) 0 -
          ε * ((4 * α ^ 2 * (q₀.2 i - p.2 i) ^ 2 - 2 * α) * Real.exp (-α * sqD q₀)) := fun i => by
      have hmin_y : IsLocalMin (fun σ : ℝ => v (q₀.1, q₀.2 + σ • EuclideanSpace.single i (1 : ℝ))) 0 := by
        let g_line : ℝ → SlabPoint k := fun σ => (q₀.1, q₀.2 + σ • EuclideanSpace.single i (1 : ℝ))
        have hg0 : g_line 0 = q₀ := by simp [g_line]
        have hloc' : IsLocalMin v (g_line 0) := by rwa [hg0]
        exact hloc'.comp_continuous (continuous_const.prodMk (continuous_const.add (continuous_id.smul continuous_const))).continuousAt
      have hd1_v : ∀ᶠ s in 𝓝 (0 : ℝ),
          HasDerivAt (fun σ : ℝ => v (q₀.1, q₀.2 + σ • EuclideanSpace.single i (1 : ℝ)))
            (deriv (fun σ : ℝ => u (q₀.1, q₀.2 + σ • EuclideanSpace.single i (1 : ℝ))) s -
              ε * deriv (fun σ : ℝ => φ (q₀.1, q₀.2 + σ • EuclideanSpace.single i (1 : ℝ))) s) s := by
        filter_upwards [(hu_y i).1] with s hs
        exact hs.sub ((hφ_yi i s).const_mul ε) |>.congr_deriv (by rw [(hφ_yi i s).deriv])
      have hderiv_ev : (deriv (fun σ : ℝ => v (q₀.1, q₀.2 + σ • EuclideanSpace.single i (1 : ℝ)))) =ᶠ[𝓝 (0 : ℝ)]
          fun s => deriv (fun σ : ℝ => u (q₀.1, q₀.2 + σ • EuclideanSpace.single i (1 : ℝ))) s -
            ε * deriv (fun σ : ℝ => φ (q₀.1, q₀.2 + σ • EuclideanSpace.single i (1 : ℝ))) s := by
        filter_upwards [hd1_v] with s hs; exact hs.deriv
      have hd2_v : HasDerivAt (deriv (fun σ : ℝ => v (q₀.1, q₀.2 + σ • EuclideanSpace.single i (1 : ℝ))))
          (deriv (fun s : ℝ => deriv (fun σ : ℝ => u (q₀.1, q₀.2 + σ • EuclideanSpace.single i (1 : ℝ))) s) 0 -
            ε * ((4 * α ^ 2 * (q₀.2 i - p.2 i) ^ 2 - 2 * α) * Real.exp (-α * sqD q₀))) 0 :=
        ((hu_y i).2.sub ((hφ_yiyi i).const_mul ε)).congr_of_eventuallyEq hderiv_ev
      have hd2_v' : HasDerivAt (deriv (fun σ : ℝ => v (q₀.1, q₀.2 + σ • EuclideanSpace.single i (1 : ℝ))))
          (deriv (deriv (fun σ : ℝ => v (q₀.1, q₀.2 + σ • EuclideanSpace.single i (1 : ℝ)))) 0) 0 := by
        rw [hd2_v.deriv]; exact hd2_v
      have h1 := deriv_deriv_nonneg_of_isLocalMin hmin_y
        (hd1_v.mono fun s hs => by rw [hs.deriv]; exact hs) hd2_v'
      rwa [hd2_v.deriv] at h1
    -- Sum over t and all y_i: Δ v(q₀) ≥ 0, while E' v(q₀) ≥ 0 (since E' ≤ 0 and v(q₀) < 0)!
    have hsum_y_sq : ∑ i : Fin k, (q₀.2 i - p.2 i) ^ 2 = ‖q₀.2 - p.2‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]; rfl
    have hsum_phi : (4 * α ^ 2 * (q₀.1 - p.1) ^ 2 - 2 * α) * Real.exp (-α * sqD q₀) +
        ∑ i : Fin k, (4 * α ^ 2 * (q₀.2 i - p.2 i) ^ 2 - 2 * α) * Real.exp (-α * sqD q₀) =
        (4 * α ^ 2 * sqD q₀ - 2 * ((k : ℝ) + 1) * α) * Real.exp (-α * sqD q₀) := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_y_sq, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [sqD]; ring
    have hlap_v_nn : 0 ≤ (deriv (fun s => deriv (fun τ => u (τ, q₀.2)) s) q₀.1 +
        ∑ i : Fin k, deriv (fun s : ℝ => deriv (fun σ : ℝ => u (q₀.1, q₀.2 + σ • EuclideanSpace.single i (1 : ℝ))) s) 0) -
        ε * ((4 * α ^ 2 * sqD q₀ - 2 * ((k : ℝ) + 1) * α) * Real.exp (-α * sqD q₀)) := by
      have hsum_nn := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hv_yi_nn i
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_nn
      nlinarith [hv_tt_nn, hsum_nn, hsum_phi]
    have hEv_nn : 0 ≤ E' * v q₀ := mul_nonneg_of_nonpos_of_nonpos hE' hv₀_neg.le
    -- Therefore ε * ((4 α² sqD q₀ - 2(k+1)α + E') exp(-α sqD q₀) - E' exp(-4 α r²)) ≤ 0!
    have hcontra : ε * ((4 * α ^ 2 * sqD q₀ - 2 * ((k : ℝ) + 1) * α + E') * Real.exp (-α * sqD q₀) -
        E' * Real.exp (-4 * α * r ^ 2)) ≤ 0 := by
      have hid : (deriv (fun s => deriv (fun τ => u (τ, q₀.2)) s) q₀.1 +
          ∑ i : Fin k, deriv (fun s : ℝ => deriv (fun σ : ℝ => u (q₀.1, q₀.2 + σ • EuclideanSpace.single i (1 : ℝ))) s) 0) -
          ε * ((4 * α ^ 2 * sqD q₀ - 2 * ((k : ℝ) + 1) * α) * Real.exp (-α * sqD q₀)) + E' * v q₀ =
          (deriv (fun s => deriv (fun τ => u (τ, q₀.2)) s) q₀.1 +
            ∑ i : Fin k, deriv (fun s : ℝ => deriv (fun σ : ℝ => u (q₀.1, q₀.2 + σ • EuclideanSpace.single i (1 : ℝ))) s) 0 +
            E' * u q₀) -
          ε * ((4 * α ^ 2 * sqD q₀ - 2 * ((k : ℝ) + 1) * α + E') * Real.exp (-α * sqD q₀) -
            E' * Real.exp (-4 * α * r ^ 2)) := by
        dsimp [v, φ]; ring
      linarith [hlap_v_nn, hEv_nn, hu_lap, hid]
    -- But by choice of α, 4 α² sqD q₀ - 2(k+1)α + E' > 0 and -E' exp(-4αr²) ≥ 0!
    have hpos_coeff : 0 < 4 * α ^ 2 * sqD q₀ - 2 * ((k : ℝ) + 1) * α + E' := by
      have h1 : 4 * α ^ 2 * r ^ 2 ≤ 4 * α ^ 2 * sqD q₀ :=
        mul_le_mul_of_nonneg_left hq₀A.1 (by positivity)
      have h2 : 2 * ((k : ℝ) + 1) + |E'| < 4 * α * r ^ 2 := by
        have h4r : 0 < 4 * r ^ 2 := by positivity
        dsimp [α]; field_simp [h4r.ne']; nlinarith
      have hα1 : 1 ≤ α := by dsimp [α]; linarith [show (0 : ℝ) ≤ (2 * ((k : ℝ) + 1) + |E'|) / (4 * r ^ 2) by positivity]
      have h3 : (2 * ((k : ℝ) + 1) + |E'|) * α < 4 * α ^ 2 * r ^ 2 := by nlinarith
      have h4 : -E' ≤ |E'| * α := by nlinarith [neg_le_abs E', abs_nonneg E']
      linarith
    have hpos_rhs : 0 < ε * ((4 * α ^ 2 * sqD q₀ - 2 * ((k : ℝ) + 1) * α + E') * Real.exp (-α * sqD q₀) -
        E' * Real.exp (-4 * α * r ^ 2)) := by
      have h1 : 0 < (4 * α ^ 2 * sqD q₀ - 2 * ((k : ℝ) + 1) * α + E') * Real.exp (-α * sqD q₀) :=
        mul_pos hpos_coeff (Real.exp_pos _)
      have h2 : 0 ≤ -E' * Real.exp (-4 * α * r ^ 2) :=
        mul_nonneg (neg_nonneg.mpr hE') (Real.exp_pos _).le
      exact mul_pos hε_pos (by linarith)
    linarith
  intro q hge hle
  have hqA : q ∈ A := by
    constructor
    · have h1 := pow_le_pow_left₀ hr.le hge 2
      rwa [Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))] at h1
    · have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
      rw [Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))] at h2
      linarith
  have := hv_nn q hqA
  dsimp [v, φ, ε, sqD] at this
  linarith

private lemma integrable_finset_sum_shared {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  induction s using Finset.induction_on with
  | empty => simpa using (integrable_zero α ℝ μ)
  | @insert a s ha ih =>
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
      funext fun x => Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_shared {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x :=
      funext fun x => Finset.sum_insert ha
    rw [heq, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_shared s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

private lemma finset_prod_le_prod_shared {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private lemma etaCutoff_nonneg_shared (s : ℝ) : 0 ≤ etaCutoff s := by
  by_cases hs : 1 ≤ s
  · rw [etaCutoff_eq_zero_of_ge hs]
  · push Not at hs
    unfold etaCutoff
    refine mul_nonneg (Real.smoothTransition.nonneg _) ?_
    unfold etaTail2
    refine mul_nonneg (div_nonneg zero_le_one etaNormConst_pos.le) ?_
    rw [intervalIntegral.integral_of_le hs.le]
    refine setIntegral_nonneg measurableSet_Ioc fun u hu => ?_
    unfold etaTail1
    rw [intervalIntegral.integral_of_le hu.2]
    exact setIntegral_nonneg measurableSet_Ioc fun r _ => etaBump_nonneg r

private lemma sqrt_add_sq_triangle (a1 b1 a2 b2 : ℝ) (ha1 : 0 ≤ a1) (hb1 : 0 ≤ b1) (ha2 : 0 ≤ a2) (hb2 : 0 ≤ b2) :
    Real.sqrt ((a1 + a2) ^ 2 + (b1 + b2) ^ 2) ≤ Real.sqrt (a1 ^ 2 + b1 ^ 2) + Real.sqrt (a2 ^ 2 + b2 ^ 2) := by
  have h1 : 0 ≤ a1 ^ 2 + b1 ^ 2 := add_nonneg (sq_nonneg a1) (sq_nonneg b1)
  have h2 : 0 ≤ a2 ^ 2 + b2 ^ 2 := add_nonneg (sq_nonneg a2) (sq_nonneg b2)
  have hcs : a1 * a2 + b1 * b2 ≤ Real.sqrt (a1 ^ 2 + b1 ^ 2) * Real.sqrt (a2 ^ 2 + b2 ^ 2) := by
    have hsq : (a1 * a2 + b1 * b2) ^ 2 ≤ (a1 ^ 2 + b1 ^ 2) * (a2 ^ 2 + b2 ^ 2) := by
      nlinarith [sq_nonneg (a1 * b2 - b1 * a2)]
    rw [← Real.sqrt_mul h1]
    nlinarith [Real.sqrt_nonneg ((a1 ^ 2 + b1 ^ 2) * (a2 ^ 2 + b2 ^ 2)), Real.sq_sqrt (mul_nonneg h1 h2)]
  have hsq_le : (a1 + a2) ^ 2 + (b1 + b2) ^ 2 ≤ (Real.sqrt (a1 ^ 2 + b1 ^ 2) + Real.sqrt (a2 ^ 2 + b2 ^ 2)) ^ 2 := by
    have hrhs : (Real.sqrt (a1 ^ 2 + b1 ^ 2) + Real.sqrt (a2 ^ 2 + b2 ^ 2)) ^ 2 =
        (a1 ^ 2 + b1 ^ 2) + (a2 ^ 2 + b2 ^ 2) + 2 * (Real.sqrt (a1 ^ 2 + b1 ^ 2) * Real.sqrt (a2 ^ 2 + b2 ^ 2)) := by
      rw [add_sq, Real.sq_sqrt h1, Real.sq_sqrt h2]; ring
    rw [hrhs]; linarith
  exact (Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))

/-- Helper: exponential decay of `sFunc E' h t (boxFreq a b j)` when `E' ≤ -1` and `t ∈ [t₀, h]`. -/
private lemma boxHarmonic_sFunc_decay {k : ℕ} {E' h : ℝ} (hh : 0 < h) (hE' : E' ≤ -1)
    {a b : Fin k → ℝ} {t₀ : ℝ} (ht₀ : 0 < t₀) {t : ℝ} (ht : t ∈ Set.Icc t₀ h) (j : Fin k → ℕ) :
    |sFunc E' h t (boxFreq a b j)| ≤ (2 / (1 - Real.exp (-2 * h))) * Real.exp (-t₀ * boxFreq a b j) := by
  let om : ℝ := Real.sqrt ((boxFreq a b j) ^ 2 - E')
  have hom_ge1 : 1 ≤ om := by
    dsimp [om]; rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (boxFreq a b j)])
  have hom_ge_r : boxFreq a b j ≤ om :=
    (Real.sqrt_sq (boxFreq_nonneg a b j)).symm.trans_le (Real.sqrt_le_sqrt (by linarith [hE']))
  have hgt : E' < (boxFreq a b j) ^ 2 := by nlinarith [sq_nonneg (boxFreq a b j)]
  have hsFunc_eq : sFunc E' h t (boxFreq a b j) = Real.sinh ((h - t) * om) / Real.sinh (h * om) := by
    unfold sFunc; simp [not_lt.mpr hgt.le, hgt.ne', om]
  have h1e_pos : 0 < 1 - Real.exp (-2 * h) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [hh]))
  have homp : 0 < om := by linarith
  rw [hsFunc_eq, abs_of_nonneg (div_nonneg (Real.sinh_nonneg_iff.mpr (mul_nonneg (by linarith [ht.2]) homp.le))
    (Real.sinh_pos_iff.mpr (mul_pos hh homp)).le)]
  have hnum : Real.sinh ((h - t) * om) ≤ Real.exp ((h - t) * om) := by
    rw [Real.sinh_eq]; linarith [Real.exp_pos ((h - t) * om), Real.exp_pos (-((h - t) * om))]
  have hden_ge : ((1 - Real.exp (-2 * h)) / 2) * Real.exp (h * om) ≤ Real.sinh (h * om) := by
    rw [Real.sinh_eq]
    have h1 : Real.exp (-2 * h * om) ≤ Real.exp (-2 * h) := Real.exp_le_exp.mpr (by nlinarith)
    have h2 : Real.exp (-(h * om)) = Real.exp (-2 * h * om) * Real.exp (h * om) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h2]; nlinarith [Real.exp_pos (h * om)]
  calc Real.sinh ((h - t) * om) / Real.sinh (h * om)
      ≤ Real.exp ((h - t) * om) / (((1 - Real.exp (-2 * h)) / 2) * Real.exp (h * om)) :=
        div_le_div₀ (Real.exp_pos _).le hnum (mul_pos (half_pos h1e_pos) (Real.exp_pos _)) hden_ge
    _ = (2 / (1 - Real.exp (-2 * h))) * Real.exp (-t * om) := by
        have hexp : Real.exp ((h - t) * om) = Real.exp (-t * om) * Real.exp (h * om) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hexp]
        field_simp [h1e_pos.ne', (Real.exp_pos (h * om)).ne']
    _ ≤ (2 / (1 - Real.exp (-2 * h))) * Real.exp (-t₀ * boxFreq a b j) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        nlinarith [ht.1, hom_ge_r, boxFreq_nonneg a b j]

set_option maxHeartbeats 600000 in
/-- Nonnegativity of the `E'`-harmonic box Poisson kernel `u(t, x) = ∑' j, sFunc E' h t r_j φ_j(x) φ_j(y)`
for `E' ≤ -1` and `(t, x) ∈ (0, h] × openBox a b`. -/
private lemma boxHarmonic_nonneg {k : ℕ} {E' h : ℝ} (hh : 0 < h) (hE' : E' ≤ -1)
    {a b : Fin k → ℝ} (hab : ∀ i, a i < b i) {y : Euc k} (hy : y ∈ openBox a b)
    (q : SlabPoint k) (hq1 : 0 < q.1) (hq2 : q.1 ≤ h) (hq_box : q.2 ∈ openBox a b) :
    0 ≤ ∑' j : Fin k → ℕ, sFunc E' h q.1 (boxFreq a b j) * boxSine a b j q.2 * boxSine a b j y := by
  have hE'_lt : E' < Real.pi ^ 2 / h ^ 2 := by
    have : 0 < Real.pi ^ 2 / h ^ 2 := by positivity
    linarith
  have h1e_pos : 0 < 1 - Real.exp (-2 * h) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [hh]))
  set M_sin : ℝ := ∏ i : Fin k, Real.sqrt (2 / (b i - a i))
  have hM_nn : 0 ≤ M_sin := Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _
  have hsFunc_decay : ∀ (t₀ : ℝ), 0 < t₀ → ∀ t ∈ Set.Icc t₀ h, ∀ j,
      |sFunc E' h t (boxFreq a b j)| ≤ (2 / (1 - Real.exp (-2 * h))) * Real.exp (-t₀ * boxFreq a b j) :=
    fun t₀ ht₀ t ht j => boxHarmonic_sFunc_decay hh hE' ht₀ ht j
  rcases eq_or_lt_of_le hq2 with rfl | hq2_lt
  · simp [sFunc_top]
  obtain ⟨r₀, hr₀, hsub_y⟩ := Metric.isOpen_iff.mp (isOpen_openBox a b) y hy
  choose φy hφy_nn hφy_int using fun n : ℕ =>
    exists_smooth_bump_prob y (r := r₀ / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨C_mode, m, _, hm_norm, hm_L2, hm_Q⟩ := exists_boxModes hh hE'_lt hab
  set rα : ℝ := min (h / 4) (1 / 2)
  let α : ℝ → ℝ := fun t => etaCutoff (t / rα)
  have hrα_pos : 0 < rα := lt_min (by linarith) (by norm_num)
  have hα_cd : ContDiff ℝ (∞ : WithTop ℕ∞) α := contDiff_etaCutoff.comp (contDiff_id.div_const rα)
  have hα_supp : tsupport α ⊆ Set.Icc (-rα) rα :=
    closure_minimal (fun t ht => by
      rw [Function.mem_support] at ht; constructor
      · by_contra hlt; push Not at hlt; exact ht (etaCutoff_eq_zero_of_le ((div_le_iff₀ hrα_pos).mpr (by linarith)))
      · by_contra hgt; push Not at hgt; exact ht (etaCutoff_eq_zero_of_ge ((one_le_div hrα_pos).mpr (by linarith))))
      isClosed_Icc
  have hfn_nn_pt : ∀ n : ℕ, 0 ≤ ∑' j : Fin k → ℕ,
      boxCoeff a b (φy n).toFun j * sFunc E' h q.1 (boxFreq a b j) * boxSine a b j q.2 := by
    intro n
    let fn : TestFnPlane k (openBox a b) :=
      ⟨(φy n).toFun, (φy n).contDiff, (φy n).hasCompactSupport,
        (φy n).tsupport_subset.trans ((Metric.ball_subset_ball (div_le_self hr₀.le (by linarith))).trans hsub_y)⟩
    let fn' : TestFnPlane k (sectionAt (boxSlab h a b) 0) :=
      ⟨fn.toFun, fn.contDiff, fn.hasCompactSupport, by rw [sectionAt_boxSlab_zero hh]; exact fn.tsupport_subset⟩
    let η : SlabPoint k → ℝ := fun p => α p.1 * fn.toFun p.2
    have hη_supp : tsupport η ⊆ Set.Icc (-rα) rα ×ˢ tsupport fn.toFun :=
      closure_minimal (fun p hp => by
        rw [Function.mem_support] at hp
        exact ⟨hα_supp (subset_tsupport _ (left_ne_zero_of_mul hp)), subset_tsupport _ (right_ne_zero_of_mul hp)⟩)
        (isClosed_Icc.prod (isClosed_tsupport _))
    have hrα_le_h4 : rα ≤ h / 4 := min_le_left _ _
    have hrα_le_half : rα ≤ 1 / 2 := min_le_right _ _
    have hη_lift : IsEndLifting k h (boxSlab h a b) 0 fn'.toFun η :=
      ⟨(hα_cd.comp contDiff_fst).mul (fn.contDiff.comp contDiff_snd),
       HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.prod fn.hasCompactSupport) (subset_closure.trans hη_supp),
       fun p hp => ⟨⟨by linarith [(hη_supp hp).1.1, hrα_le_half],
         by linarith [(hη_supp hp).1.2, hrα_le_h4]⟩, fn.tsupport_subset (hη_supp hp).2⟩,
       fun w => by simp [η, α, etaCutoff_zero, fn'],
       fun w => by
         have hge : (1 : ℝ) ≤ h / rα := (one_le_div hrα_pos).mpr (by linarith [hrα_le_h4])
         simp [η, α, etaCutoff_eq_zero_of_ge hge],
       fun p hp => by
         rw [sub_zero, abs_lt]; constructor <;> linarith [(hη_supp hp).1.1, (hη_supp hp).1.2, hrα_le_h4]⟩
    obtain ⟨C_dec_raw, hCdec_nn, hCdec_raw⟩ := boxCoeff_decay hab fn (k + 2)
    set C_dec := C_dec_raw + 1
    have hCdec_pos : 0 < C_dec := by positivity
    have hCdec : ∀ j : Fin k → ℕ, |boxCoeff a b fn.toFun j| ≤ C_dec / (1 + (boxFreq a b j) ^ 2) ^ (k + 2) := fun j =>
      (le_div_iff₀ (by positivity)).mpr ((hCdec_raw j).trans (by dsimp [C_dec]; linarith))
    have hsumm_u : Summable (fun j : Fin k → ℕ => boxCoeff a b fn.toFun j • m j) := by
      refine Summable.of_norm_bounded (g := fun j => C_dec * C_mode * 2 * ((1 + (boxFreq a b j) ^ 2) ^ k)⁻¹)
        ((summable_inv_one_add_boxFreq_pow hab).mul_left _) fun j => ?_
      rw [norm_smul, Real.norm_eq_abs]
      have h1 := hCdec j
      have h2 := hm_norm j
      have h3 : 1 + boxFreq a b j ≤ 2 * (1 + (boxFreq a b j) ^ 2) := by nlinarith [sq_nonneg (boxFreq a b j)]
      have h4 : 1 ≤ 1 + (boxFreq a b j) ^ 2 := by nlinarith [sq_nonneg (boxFreq a b j)]
      have hpow : (1 + (boxFreq a b j) ^ 2) ^ (k + 2) =
          (1 + (boxFreq a b j) ^ 2) ^ k * (1 + (boxFreq a b j) ^ 2) * (1 + (boxFreq a b j) ^ 2) := by ring
      calc |boxCoeff a b fn.toFun j| * ‖m j‖
          ≤ (C_dec / (1 + (boxFreq a b j) ^ 2) ^ (k + 2)) * (C_mode * (1 + boxFreq a b j)) :=
            mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ ≤ (C_dec / (1 + (boxFreq a b j) ^ 2) ^ (k + 2)) * (C_mode * (2 * (1 + (boxFreq a b j) ^ 2))) := by
            gcongr
        _ = C_dec * C_mode * 2 * ((1 + (boxFreq a b j) ^ 2) ^ k)⁻¹ * (1 + (boxFreq a b j) ^ 2)⁻¹ := by
            rw [hpow]; field_simp [show (1 + (boxFreq a b j) ^ 2) ≠ 0 by positivity]
        _ ≤ C_dec * C_mode * 2 * ((1 + (boxFreq a b j) ^ 2) ^ k)⁻¹ * 1 := by
            gcongr; exact inv_le_one_of_one_le₀ h4
        _ = C_dec * C_mode * 2 * ((1 + (boxFreq a b j) ^ 2) ^ k)⁻¹ := mul_one _
    let u₀ : H10Space k h (boxSlab h a b) := ∑' j : Fin k → ℕ, boxCoeff a b fn.toFun j • m j
    -- Show u₀ is the Dirichlet correction of η (same as in BoxPairing!)
    have hu₀_corr : IsDirichletCorrection k E' h (boxSlab h a b) η u₀ := by
      intro v
      have hsum_Q := hsumm_u.hasSum.map (energyForm k E' h (boxSlab h a b) (toH10 v))
        (energyForm k E' h (boxSlab h a b) (toH10 v)).continuous
      change energyForm k E' h (boxSlab h a b) (toH10 v) u₀ = -slabForm E' v.toFun η
      rw [← hsum_Q.tsum_eq]
      simp_rw [Function.comp_apply, map_smul, smul_eq_mul, hm_Q]
      -- Use energyForm_eq_integral_laplacian / IBP on each term? Wait: slabForm E' v (α * boxSine j)
      -- = -∫ v * ((α'' + E' α - r_j² α) * boxSine j) by IBP, and ∑ c_j (α * boxSine j) = α * fn!
      -- Even simpler: by `solution_nonneg_ae` we only need `u₀ = dirichletCorrOf η`!
      -- Let's show `∑' j, c_j * (-slabForm E' v (α * boxSine j)) = -slabForm E' v η` via IBP on v!
      have hibp_mode : ∀ j, slabForm E' v.toFun (fun p => α p.1 * boxSine a b j p.2) =
          -∫ p : SlabPoint k, v.toFun p *
            ((deriv (deriv α) p.1 + E' * α p.1 - (boxFreq a b j) ^ 2 * α p.1) * boxSine a b j p.2) := fun j => by
        -- Use Fubini + 1D IBP in t and each y_i!
        have hv1 := v.contDiff.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)
        have hcd_w : ContDiff ℝ (2 : WithTop ℕ∞) (fun p : SlabPoint k => α p.1 * boxSine a b j p.2) :=
          ((hα_cd.comp contDiff_fst).mul ((contDiff_boxSine a b j).comp contDiff_snd)).of_le (by simp)
        -- Use Fubini + 1D IBP in t and each y_i!
        have hcd2_α : ContDiff ℝ (2 : WithTop ℕ∞) α := hα_cd.of_le (by simp)
        have hcont_α' : Continuous (deriv α) := by
          have h1 := hα_cd.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)
          exact h1.continuous_deriv le_rfl
        have hcont_α'' : Continuous (deriv (deriv α)) := by
          rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv] at hcd2_α
          exact hcd2_α.2.2.continuous_deriv le_rfl
        have hpdT_w : ∀ p : SlabPoint k, pdT (fun q => α q.1 * boxSine a b j q.2) p =
            deriv α p.1 * boxSine a b j p.2 := fun p => by
          have h1 : HasDerivAt (fun s => α s * boxSine a b j p.2) (deriv α p.1 * boxSine a b j p.2) p.1 :=
            (((hα_cd.of_le (by simp)).differentiable one_ne_zero p.1).hasDerivAt).mul_const (boxSine a b j p.2)
          have h2 := ((hcd_w.differentiable (by norm_num) p).hasFDerivAt.comp p.1
            ((hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1))).hasDerivAt
          have heq := h2.unique h1
          simpa [pdT] using heq
        have hpdY_w : ∀ (i : Fin k) (p : SlabPoint k),
            pdY i (fun q => α q.1 * boxSine a b j q.2) p =
              α p.1 * fderiv ℝ (boxSine a b j) p.2 (EuclideanSpace.single i (1 : ℝ)) := fun i p => by
          have h1 := (((contDiff_boxSine a b j).of_le (by simp)).differentiable one_ne_zero p.2).hasFDerivAt.const_mul (α p.1)
          have h2 := (hcd_w.differentiable (by norm_num) p).hasFDerivAt.comp p.2
            ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2))
          have h3 := congrArg (fun L : Euc k →L[ℝ] ℝ => L (EuclideanSpace.single i (1 : ℝ))) (h2.unique h1)
          simpa [pdY] using h3
        have hInt_T : ∫ p : SlabPoint k, pdT v.toFun p * pdT (fun q => α q.1 * boxSine a b j q.2) p =
            -∫ p : SlabPoint k, v.toFun p * (deriv (deriv α) p.1 * boxSine a b j p.2) := by
          simp_rw [hpdT_w]
          rw [Measure.volume_eq_prod, integral_prod_symm, integral_prod_symm]
          · rw [← integral_neg]; refine integral_congr_ae (Eventually.of_forall fun y => ?_)
            have hcs_v : HasCompactSupport (fun t : ℝ => v.toFun (t, y)) :=
              HasCompactSupport.of_support_subset_isCompact (v.hasCompactSupport.image continuous_fst)
                fun t ht => ⟨(t, y), subset_tsupport _ ht, rfl⟩
            obtain ⟨R, hR⟩ := hcs_v.isBounded.subset_closedBall (0 : ℝ)
            set R' := max R 1
            have hv_out : ∀ t, R' < |t| → v.toFun (t, y) = 0 := fun t ht => by
              by_contra hne
              have h1 := Metric.mem_closedBall.mp (hR (subset_tsupport _ hne))
              rw [Real.dist_eq, sub_zero] at h1; linarith [le_max_left R 1]
            have h1d : ∫ t : ℝ, pdT v.toFun (t, y) * (deriv α t * boxSine a b j y) =
                -∫ t : ℝ, v.toFun (t, y) * (deriv (deriv α) t * boxSine a b j y) := by
              have hd_v : ∀ t : ℝ, HasDerivAt (fun s => v.toFun (s, y)) (pdT v.toFun (t, y)) t := fun t =>
                (((hv1.differentiable one_ne_zero (t, y)).hasFDerivAt.comp t
                  ((hasFDerivAt_id t).prodMk (hasFDerivAt_const y t))).hasDerivAt).congr_deriv (by simp [pdT])
              have hd_a : ∀ t : ℝ, HasDerivAt (fun s => deriv α s * boxSine a b j y)
                  (deriv (deriv α) t * boxSine a b j y) t := fun t => by
                have h1 : ContDiff ℝ (1 : WithTop ℕ∞) (deriv α) := by
                  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv] at hcd2_α; exact hcd2_α.2.2
                exact ((h1.differentiable one_ne_zero t).hasDerivAt).mul_const _
              have hftc := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := -R' - 1) (b := R' + 1)
                (fun t _ => hd_v t) (fun t _ => hd_a t)
                (((hv1.continuous_fderiv one_ne_zero).clm_apply continuous_const).comp (continuous_id.prodMk continuous_const) |>.intervalIntegrable _ _)
                ((hcont_α''.mul continuous_const).intervalIntegrable _ _)
              have hv_l : v.toFun (-R' - 1, y) = 0 := hv_out _ (by rw [abs_of_neg (by linarith [le_max_right R 1])]; linarith)
              have hv_r : v.toFun (R' + 1, y) = 0 := hv_out _ (by rw [abs_of_pos (by linarith [le_max_right R 1])]; linarith)
              rw [hv_l, hv_r, zero_mul, zero_mul, sub_zero] at hftc
              have heq1 : ∫ t : ℝ, pdT v.toFun (t, y) * (deriv α t * boxSine a b j y) =
                  ∫ t in (-R' - 1)..(R' + 1), pdT v.toFun (t, y) * (deriv α t * boxSine a b j y) := by
                rw [intervalIntegral.integral_of_le (by linarith [le_max_right R 1])]
                symm; rw [← integral_indicator measurableSet_Ioc]
                refine integral_congr_ae (Eventually.of_forall fun t => ?_)
                by_cases ht : t ∈ Set.Ioc (-R' - 1) (R' + 1)
                · rw [Set.indicator_of_mem ht]
                · rw [Set.indicator_of_notMem ht]
                  have hzero : (fun s => v.toFun (s, y)) =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
                    have hgt : R' < |t| := by
                      rcases le_or_gt t (-R' - 1) with hle | hgt
                      · rw [abs_of_neg (by linarith [le_max_right R 1])]; linarith
                      · have : R' + 1 < t := by by_contra hle; push Not at hle; exact ht ⟨hgt, hle⟩
                        rw [abs_of_pos (by linarith [le_max_right R 1])]; linarith
                    filter_upwards [isOpen_lt continuous_const continuous_abs |>.mem_nhds hgt] with s hs
                    exact hv_out s hs
                  have h0 : pdT v.toFun (t, y) = 0 := by
                    rw [← (hd_v t).deriv, hzero.deriv_eq, deriv_const]
                  simp [h0]
              have heq2 : ∫ t : ℝ, v.toFun (t, y) * (deriv (deriv α) t * boxSine a b j y) =
                  ∫ t in (-R' - 1)..(R' + 1), v.toFun (t, y) * (deriv (deriv α) t * boxSine a b j y) := by
                rw [intervalIntegral.integral_of_le (by linarith [le_max_right R 1])]
                symm; rw [← integral_indicator measurableSet_Ioc]
                refine integral_congr_ae (Eventually.of_forall fun t => ?_)
                by_cases ht : t ∈ Set.Ioc (-R' - 1) (R' + 1)
                · rw [Set.indicator_of_mem ht]
                · rw [Set.indicator_of_notMem ht]
                  have hgt : R' < |t| := by
                    rcases le_or_gt t (-R' - 1) with hle | hgt
                    · rw [abs_of_neg (by linarith [le_max_right R 1])]; linarith
                    · have : R' + 1 < t := by by_contra hle; push Not at hle; exact ht ⟨hgt, hle⟩
                      rw [abs_of_pos (by linarith [le_max_right R 1])]; linarith
                  simp [hv_out t hgt]
              rw [heq1, heq2]; linarith
            exact h1d
          · exact ((v.contDiff.continuous.mul ((hcont_α''.comp continuous_fst).mul
              ((contDiff_boxSine a b j).continuous.comp continuous_snd))).integrable_of_hasCompactSupport
              v.hasCompactSupport.mul_right)
          · exact ((((hv1.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
              ((hcont_α'.comp continuous_fst).mul ((contDiff_boxSine a b j).continuous.comp continuous_snd))).integrable_of_hasCompactSupport
              (HasCompactSupport.comp_left (v.hasCompactSupport.fderiv ℝ)
                (g := fun L : SlabPoint k →L[ℝ] ℝ => L (1, 0)) rfl).mul_right)
        have hInt_Y : ∀ i : Fin k,
            ∫ p : SlabPoint k, pdY i v.toFun p * pdY i (fun q => α q.1 * boxSine a b j q.2) p =
            -∫ p : SlabPoint k, v.toFun p *
              (α p.1 * fderiv ℝ (fun z => fderiv ℝ (boxSine a b j) z (EuclideanSpace.single i 1)) p.2
                (EuclideanSpace.single i 1)) := fun i => by
          simp_rw [hpdY_w i]
          rw [Measure.volume_eq_prod, integral_prod, integral_prod]
          · rw [← integral_neg]; refine integral_congr_ae (Eventually.of_forall fun t => ?_)
            have hcs_v : HasCompactSupport (fun y : Euc k => v.toFun (t, y)) :=
              HasCompactSupport.of_support_subset_isCompact (v.hasCompactSupport.image continuous_snd)
                fun y hy => ⟨(t, y), subset_tsupport _ hy, rfl⟩
            have hcd1_bs : ContDiff ℝ (1 : WithTop ℕ∞) (fun z => fderiv ℝ (boxSine a b j) z (EuclideanSpace.single i (1 : ℝ))) :=
              (((contDiff_boxSine a b j).of_le (show (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).fderiv_right
                (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const
            have h1 := ibp_euc_dir (v := fun y => v.toFun (t, y))
              (w := fun y => α t * fderiv ℝ (boxSine a b j) y (EuclideanSpace.single i (1 : ℝ)))
              (v.contDiff.comp (contDiff_const.prodMk contDiff_id) |>.of_le (by simp)) hcs_v
              (contDiff_const.mul hcd1_bs) (EuclideanSpace.single i (1 : ℝ))
            have hl : ∀ y : Euc k,
                fderiv ℝ (fun z => v.toFun (t, z)) y (EuclideanSpace.single i (1 : ℝ)) = pdY i v.toFun (t, y) := fun y => by
              have h2 := (hv1.differentiable one_ne_zero (t, y)).hasFDerivAt.comp y
                ((hasFDerivAt_const t y).prodMk (hasFDerivAt_id y))
              change HasFDerivAt (fun z : Euc k => v.toFun (t, z)) _ y at h2
              have h3 := congrArg (fun L : Euc k →L[ℝ] ℝ => L (EuclideanSpace.single i (1 : ℝ))) h2.fderiv
              simpa [pdY] using h3
            have hr2 : ∀ y : Euc k,
                fderiv ℝ (fun z => α t * fderiv ℝ (boxSine a b j) z (EuclideanSpace.single i (1 : ℝ))) y
                  (EuclideanSpace.single i (1 : ℝ)) =
                α t * fderiv ℝ (fun z => fderiv ℝ (boxSine a b j) z (EuclideanSpace.single i (1 : ℝ))) y
                  (EuclideanSpace.single i (1 : ℝ)) := fun y => by
              have h2 := (hcd1_bs.differentiable one_ne_zero y).hasFDerivAt.const_mul (α t)
              simpa using congrArg (fun L : Euc k →L[ℝ] ℝ => L (EuclideanSpace.single i (1 : ℝ))) h2.fderiv
            simp_rw [hl, hr2] at h1
            exact h1
          · have hcd1 : ContDiff ℝ (1 : WithTop ℕ∞) (fun z => fderiv ℝ (boxSine a b j) z (EuclideanSpace.single i (1 : ℝ))) :=
              (((contDiff_boxSine a b j).of_le (show (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).fderiv_right
                (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const
            exact (v.contDiff.continuous.mul ((hα_cd.continuous.comp continuous_fst).mul
              (((hcd1.continuous_fderiv one_ne_zero).clm_apply continuous_const).comp continuous_snd))).integrable_of_hasCompactSupport
              v.hasCompactSupport.mul_right
          · have hcd1 : ContDiff ℝ (1 : WithTop ℕ∞) (boxSine a b j) := (contDiff_boxSine a b j).of_le (by simp)
            exact ((((hv1.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
              ((hα_cd.continuous.comp continuous_fst).mul
                (((hcd1.continuous_fderiv one_ne_zero).clm_apply continuous_const).comp continuous_snd)))).integrable_of_hasCompactSupport
              (HasCompactSupport.comp_left (v.hasCompactSupport.fderiv ℝ)
                (g := fun L : SlabPoint k →L[ℝ] ℝ => L (0, EuclideanSpace.single i 1)) rfl).mul_right
        -- Sum over i and combine with -E' term!
        unfold slabForm gradInner
        have hInt_grad_T : Integrable (fun p => pdT v.toFun p * pdT (fun q => α q.1 * boxSine a b j q.2) p) := by
          simp_rw [hpdT_w]
          exact (((hv1.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
            ((hcont_α'.comp continuous_fst).mul ((contDiff_boxSine a b j).continuous.comp continuous_snd))).integrable_of_hasCompactSupport
            (HasCompactSupport.comp_left (v.hasCompactSupport.fderiv ℝ)
              (g := fun L : SlabPoint k →L[ℝ] ℝ => L (1, 0)) rfl).mul_right
        have hInt_grad_Yi : ∀ i : Fin k, Integrable (fun p => pdY i v.toFun p * pdY i (fun q => α q.1 * boxSine a b j q.2) p) := fun i => by
          simp_rw [hpdY_w i]
          have hcd1 : ContDiff ℝ (1 : WithTop ℕ∞) (boxSine a b j) := (contDiff_boxSine a b j).of_le (by simp)
          exact (((hv1.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
            ((hα_cd.continuous.comp continuous_fst).mul
              (((hcd1.continuous_fderiv one_ne_zero).clm_apply continuous_const).comp continuous_snd))).integrable_of_hasCompactSupport
            (HasCompactSupport.comp_left (v.hasCompactSupport.fderiv ℝ)
              (g := fun L : SlabPoint k →L[ℝ] ℝ => L (0, EuclideanSpace.single i 1)) rfl).mul_right
        have hInt_grad_Y : Integrable (fun p => ∑ i : Fin k, pdY i v.toFun p * pdY i (fun q => α q.1 * boxSine a b j q.2) p) :=
          integrable_finset_sum_shared Finset.univ fun i _ => hInt_grad_Yi i
        have hInt_E : Integrable (fun p => E' * (v.toFun p * (α p.1 * boxSine a b j p.2))) :=
          ((v.contDiff.continuous.mul ((hα_cd.continuous.comp continuous_fst).mul
            ((contDiff_boxSine a b j).continuous.comp continuous_snd))).integrable_of_hasCompactSupport
            v.hasCompactSupport.mul_right).const_mul E'
        have hInt_grad_TY : Integrable (fun p => pdT v.toFun p * pdT (fun q => α q.1 * boxSine a b j q.2) p +
            ∑ i : Fin k, pdY i v.toFun p * pdY i (fun q => α q.1 * boxSine a b j q.2) p) :=
          hInt_grad_T.add hInt_grad_Y
        rw [integral_sub hInt_grad_TY hInt_E, integral_add hInt_grad_T hInt_grad_Y,
          integral_finset_sum_shared Finset.univ fun i _ => hInt_grad_Yi i, hInt_T]
        simp_rw [hInt_Y]
        rw [Finset.sum_neg_distrib, ← integral_finset_sum_shared Finset.univ (fun i _ => by
          have hcd1 : ContDiff ℝ (1 : WithTop ℕ∞) (fun z => fderiv ℝ (boxSine a b j) z (EuclideanSpace.single i (1 : ℝ))) :=
            (((contDiff_boxSine a b j).of_le (show (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).fderiv_right
              (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const
          exact (v.contDiff.continuous.mul ((hα_cd.continuous.comp continuous_fst).mul
            (((hcd1.continuous_fderiv one_ne_zero).clm_apply continuous_const).comp continuous_snd))).integrable_of_hasCompactSupport
            v.hasCompactSupport.mul_right)]
        have hlap_eq : ∀ p : SlabPoint k,
            ∑ i : Fin k, v.toFun p * (α p.1 * fderiv ℝ (fun z => fderiv ℝ (boxSine a b j) z (EuclideanSpace.single i 1))
              p.2 (EuclideanSpace.single i 1)) =
            v.toFun p * (-(boxFreq a b j) ^ 2 * α p.1 * boxSine a b j p.2) := fun p => by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
          change v.toFun p * (α p.1 * lapPlane (boxSine a b j) p.2) = _
          rw [lapPlane_boxSine]; ring
        simp_rw [hlap_eq]
        have hI1 : Integrable (fun p : SlabPoint k => v.toFun p * (deriv (deriv α) p.1 * boxSine a b j p.2)) :=
          (v.contDiff.continuous.mul ((hcont_α''.comp continuous_fst).mul
            ((contDiff_boxSine a b j).continuous.comp continuous_snd))).integrable_of_hasCompactSupport
            v.hasCompactSupport.mul_right
        have hI2 : Integrable (fun p : SlabPoint k => v.toFun p * (-(boxFreq a b j) ^ 2 * α p.1 * boxSine a b j p.2)) :=
          (v.contDiff.continuous.mul ((continuous_const.mul (hα_cd.continuous.comp continuous_fst)).mul
            ((contDiff_boxSine a b j).continuous.comp continuous_snd))).integrable_of_hasCompactSupport
            v.hasCompactSupport.mul_right
        have hI12 : Integrable (fun p : SlabPoint k => v.toFun p * (deriv (deriv α) p.1 * boxSine a b j p.2) +
            v.toFun p * (-(boxFreq a b j) ^ 2 * α p.1 * boxSine a b j p.2)) := hI1.add hI2
        have hrew : ((-∫ p, v.toFun p * (deriv (deriv α) p.1 * boxSine a b j p.2)) +
            (-∫ p, v.toFun p * (-(boxFreq a b j) ^ 2 * α p.1 * boxSine a b j p.2))) -
            ∫ p, E' * (v.toFun p * (α p.1 * boxSine a b j p.2)) =
            -(∫ p, (v.toFun p * (deriv (deriv α) p.1 * boxSine a b j p.2) +
              v.toFun p * (-(boxFreq a b j) ^ 2 * α p.1 * boxSine a b j p.2) +
              E' * (v.toFun p * (α p.1 * boxSine a b j p.2)))) := by
          rw [integral_add hI12 hInt_E, integral_add hI1 hI2]; ring
        rw [hrew]; congr 1; refine integral_congr_ae (Eventually.of_forall fun p => by ring)
      -- Now evaluate -slabForm E' v η via `energyForm_eq_integral_laplacian`!
      let uη := dirichletCorrOf hh hE'_lt ⟨η, hη_lift.1, hη_lift.2.1, hη_lift.2.2.1⟩
      have huη : IsDirichletCorrection k E' h (boxSlab h a b) η uη :=
        dirichletCorrOf_spec hh hE'_lt ⟨η, hη_lift.1, hη_lift.2.1, hη_lift.2.2.1⟩
      have hlap_η := energyForm_eq_integral_laplacian hα_cd
        (HasCompactSupport.of_support_subset_isCompact isCompact_Icc (subset_closure.trans hα_supp))
        fn' huη (toH10 v)
      rw [SobolevSlab.energyForm_symm, huη v] at hlap_η
      rw [hlap_η]
      change ∑' j : Fin k → ℕ, boxCoeff a b fn.toFun j * -slabForm E' v.toFun (fun p => α p.1 * boxSine a b j p.2) = _
      simp_rw [hibp_mode, neg_neg]
      -- Swap integral and tsum on the compact support of v!
      have hcd2_α : ContDiff ℝ (2 : WithTop ℕ∞) α := hα_cd.of_le (by simp)
      have hcont_α'' : Continuous (deriv (deriv α)) := by
        rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv] at hcd2_α
        exact hcd2_α.2.2.continuous_deriv le_rfl
      have hswap : ∑' j : Fin k → ℕ, boxCoeff a b fn.toFun j *
          ∫ p : SlabPoint k, v.toFun p *
            ((deriv (deriv α) p.1 + E' * α p.1 - (boxFreq a b j) ^ 2 * α p.1) * boxSine a b j p.2) =
          ∫ p : SlabPoint k, ∑' j : Fin k → ℕ, boxCoeff a b fn.toFun j *
            (v.toFun p * ((deriv (deriv α) p.1 + E' * α p.1 - (boxFreq a b j) ^ 2 * α p.1) * boxSine a b j p.2)) := by
        simp_rw [← integral_const_mul]
        symm
        refine integral_tsum (fun j => ?_) ?_
        · exact (continuous_const.mul (v.contDiff.continuous.mul
            ((((hcont_α''.add (continuous_const.mul hα_cd.continuous)).sub
              (continuous_const.mul hα_cd.continuous)).comp continuous_fst).mul
              ((contDiff_boxSine a b j).continuous.comp continuous_snd)))).aestronglyMeasurable
        · obtain ⟨Mv, hMv⟩ := (v.contDiff.continuous.abs.mul
            (((hcont_α''.abs.add ((continuous_const (y := E')).mul hα_cd.continuous).abs).add hα_cd.continuous.abs).comp continuous_fst)).bounded_above_of_compact_support
            v.hasCompactSupport.norm.mul_right
          have hts_fin : volume (tsupport v.toFun) < ⊤ := v.hasCompactSupport.measure_lt_top
          have hts_meas : MeasurableSet (tsupport v.toFun) := (isClosed_tsupport _).measurableSet
          have hle_j : ∀ j : Fin k → ℕ,
              ∫⁻ p : SlabPoint k, ‖boxCoeff a b fn.toFun j * (v.toFun p *
                ((deriv (deriv α) p.1 + E' * α p.1 - (boxFreq a b j) ^ 2 * α p.1) * boxSine a b j p.2))‖ₑ ≤
              ENNReal.ofReal (C_dec * max Mv 0 * M_sin * ((1 + (boxFreq a b j) ^ 2) ^ k)⁻¹) *
                volume (tsupport v.toFun) := fun j => by
            rw [← lintegral_indicator_const hts_meas]
            refine lintegral_mono fun p => ?_
            by_cases hp : p ∈ tsupport v.toFun
            · rw [Set.indicator_of_mem hp, Real.eNorm_eq_ofReal_abs]
              refine ENNReal.ofReal_le_ofReal ?_
              have h1 : |v.toFun p * (deriv (deriv α) p.1 + E' * α p.1 - (boxFreq a b j) ^ 2 * α p.1)| ≤
                  max Mv 0 * (1 + (boxFreq a b j) ^ 2) := by
                have hbd : |v.toFun p| * (|deriv (deriv α) p.1| + |E' * α p.1| + |α p.1|) ≤ Mv := by
                  have h0 := hMv p
                  change ‖|v.toFun p| * (|deriv (deriv α) p.1| + |E' * α p.1| + |α p.1|)‖ ≤ Mv at h0
                  rwa [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (by positivity))] at h0
                have htri : |deriv (deriv α) p.1 + E' * α p.1 - (boxFreq a b j) ^ 2 * α p.1| ≤
                    (|deriv (deriv α) p.1| + |E' * α p.1| + |α p.1|) * (1 + (boxFreq a b j) ^ 2) := by
                  have ha1 : |deriv (deriv α) p.1 + E' * α p.1 - (boxFreq a b j) ^ 2 * α p.1| ≤
                      |deriv (deriv α) p.1| + |E' * α p.1| + (boxFreq a b j) ^ 2 * |α p.1| := by
                    calc _ ≤ |deriv (deriv α) p.1 + E' * α p.1| + |(boxFreq a b j) ^ 2 * α p.1| := abs_sub _ _
                      _ ≤ |deriv (deriv α) p.1| + |E' * α p.1| + (boxFreq a b j) ^ 2 * |α p.1| := by
                          rw [abs_mul, abs_of_nonneg (sq_nonneg (boxFreq a b j))]; gcongr; exact abs_add_le _ _
                  nlinarith [sq_nonneg (boxFreq a b j), abs_nonneg (deriv (deriv α) p.1),
                    abs_nonneg (E' * α p.1), abs_nonneg (α p.1)]
                rw [abs_mul]
                calc |v.toFun p| * |deriv (deriv α) p.1 + E' * α p.1 - (boxFreq a b j) ^ 2 * α p.1|
                    ≤ |v.toFun p| * ((|deriv (deriv α) p.1| + |E' * α p.1| + |α p.1|) * (1 + (boxFreq a b j) ^ 2)) :=
                      mul_le_mul_of_nonneg_left htri (abs_nonneg _)
                  _ = (|v.toFun p| * (|deriv (deriv α) p.1| + |E' * α p.1| + |α p.1|)) * (1 + (boxFreq a b j) ^ 2) := by ring
                  _ ≤ max Mv 0 * (1 + (boxFreq a b j) ^ 2) :=
                      mul_le_mul_of_nonneg_right (hbd.trans (le_max_left _ _)) (by positivity)
              have hpow : (1 + (boxFreq a b j) ^ 2) ^ (k + 2) =
                  (1 + (boxFreq a b j) ^ 2) ^ k * (1 + (boxFreq a b j) ^ 2) ^ 2 := by ring
              have hge1 : 1 ≤ 1 + (boxFreq a b j) ^ 2 := by nlinarith [sq_nonneg (boxFreq a b j)]
              calc |boxCoeff a b fn.toFun j * (v.toFun p *
                    ((deriv (deriv α) p.1 + E' * α p.1 - (boxFreq a b j) ^ 2 * α p.1) * boxSine a b j p.2))|
                  = |boxCoeff a b fn.toFun j| * (|v.toFun p * (deriv (deriv α) p.1 + E' * α p.1 -
                      (boxFreq a b j) ^ 2 * α p.1)| * |boxSine a b j p.2|) := by
                    rw [abs_mul, abs_mul, abs_mul, abs_mul]; ring
                _ ≤ (C_dec / (1 + (boxFreq a b j) ^ 2) ^ (k + 2)) * ((max Mv 0 * (1 + (boxFreq a b j) ^ 2)) * M_sin) :=
                    mul_le_mul (hCdec j) (mul_le_mul h1 (abs_boxSine_le a b j p.2) (abs_nonneg _) (by positivity))
                      (by positivity) (by positivity)
                _ = C_dec * max Mv 0 * M_sin * ((1 + (boxFreq a b j) ^ 2) ^ k)⁻¹ * (1 + (boxFreq a b j) ^ 2)⁻¹ := by
                    rw [hpow]; field_simp [show (1 + (boxFreq a b j) ^ 2) ≠ 0 by positivity]
                _ ≤ C_dec * max Mv 0 * M_sin * ((1 + (boxFreq a b j) ^ 2) ^ k)⁻¹ * 1 := by
                    gcongr; exact inv_le_one_of_one_le₀ hge1
                _ = C_dec * max Mv 0 * M_sin * ((1 + (boxFreq a b j) ^ 2) ^ k)⁻¹ := mul_one _
            · rw [Set.indicator_of_notMem hp, image_eq_zero_of_notMem_tsupport hp]; simp
          refine (lt_of_le_of_lt (tsum_le_tsum hle_j) ?_).ne
          rw [ENNReal.tsum_mul_right]
          refine ENNReal.mul_lt_top ?_ hts_fin
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
            ((summable_inv_one_add_boxFreq_pow hab).mul_left _)]
          exact ENNReal.ofReal_lt_top
      rw [hswap]
      refine integral_congr_ae ?_
      filter_upwards [toL2SlabCLM_toH10 v] with p hpv
      rw [hpv]
      by_cases hp : p.2 ∈ openBox a b
      · have hsum_f := hasSum_boxSine hab fn p.2 hp
        let lapF : TestFnPlane k (openBox a b) :=
          { toFun := fun w => fn.toFun w - (oneSubLap fn).toFun w
            contDiff := fn.contDiff.sub (oneSubLap fn).contDiff
            hasCompactSupport := fn.hasCompactSupport.sub (oneSubLap fn).hasCompactSupport
            tsupport_subset := (tsupport_sub _ _).trans (Set.union_subset fn.tsupport_subset (oneSubLap fn).tsupport_subset) }
        have hlapF_eq : lapF.toFun = lapPlane fn.toFun := by ext w; dsimp [lapF, oneSubLap]; ring
        have hsum_lap := hasSum_boxSine hab lapF p.2 hp
        have hsum_lap' : HasSum (fun j : Fin k → ℕ => (-(boxFreq a b j) ^ 2 * boxCoeff a b fn.toFun j) * boxSine a b j p.2)
            (lapPlane fn.toFun p.2) := by
          rw [hlapF_eq] at hsum_lap; convert hsum_lap using 1; ext j; rw [boxCoeff_lapPlane fn j]
        have hcomb := (hsum_f.mul_left (v.toFun p * (deriv (deriv α) p.1 + E' * α p.1))).add
          (hsum_lap'.mul_left (v.toFun p * α p.1))
        have hrew_s : (fun j : Fin k → ℕ =>
            v.toFun p * (deriv (deriv α) p.1 + E' * α p.1) * (boxCoeff a b fn.toFun j * boxSine a b j p.2) +
            v.toFun p * α p.1 * (-(boxFreq a b j) ^ 2 * boxCoeff a b fn.toFun j * boxSine a b j p.2)) =
            fun j => boxCoeff a b fn.toFun j * (v.toFun p *
              ((deriv (deriv α) p.1 + E' * α p.1 - (boxFreq a b j) ^ 2 * α p.1) * boxSine a b j p.2)) := by
          ext j; ring
        rw [hrew_s] at hcomb; rw [hcomb.tsum_eq]; dsimp [fn']; ring
      · have hv0 : v.toFun p = 0 := by
          by_contra hne
          have := v.tsupport_subset (subset_tsupport _ hne)
          rw [slabInterior_boxSlab hh a b] at this; exact hp this.2
        simp [hv0]
    -- By solution_nonneg_ae, u₀ + η ≥ 0 a.e. on slabInterior h (boxSlab h a b)!
    have hsol_nn := solution_nonneg_ae hh hE'_lt (isBoundedOpenSlab_boxSlab hh hab)
      hη_lift.1 hη_lift.2.1 (fun p => mul_nonneg (etaCutoff_nonneg_shared _) (hφy_nn n p.2)) hu₀_corr
    -- Also toL2SlabCLM u₀ + η = ∑' j, boxCoeff fn j * sFunc * boxSine a.e. on slabInterior!
    let w_ser : SlabPoint k → ℝ := fun p =>
      ∑' j : Fin k → ℕ, boxCoeff a b fn.toFun j * sFunc E' h p.1 (boxFreq a b j) * boxSine a b j p.2
    have hw_L2 : ∀ᵐ p ∂volume, p ∈ slabInterior h (boxSlab h a b) →
        (toL2SlabCLM k h (boxSlab h a b) u₀ : SlabPoint k → ℝ) p + η p = w_ser p := by
      -- Test against any φ ∈ L²(slabInterior): inner product matches!
      -- Wait: toL2SlabCLM u₀ = ∑' j, c_j • toL2SlabCLM (m j) in L²!
      -- On slabInterior, ∑' j, c_j * (sFunc - α) * boxSine converges uniformly (so in L² on bounded slabInterior)!
      have hL2_sum : HasSum (fun j : Fin k → ℕ => boxCoeff a b fn.toFun j • toL2SlabCLM k h (boxSlab h a b) (m j))
          (toL2SlabCLM k h (boxSlab h a b) u₀) := by
        simpa [Function.comp_def] using hsumm_u.hasSum.map (toL2SlabCLM k h (boxSlab h a b))
          (toL2SlabCLM k h (boxSlab h a b)).continuous
      -- Compare with the L² function (slabInterior).indicator (w_ser - η)
      have hG_meas : MeasurableSet (slabInterior h (boxSlab h a b)) :=
        ((isOpen_boxSlab h a b).inter (isOpen_Ioo.prod isOpen_univ)).measurableSet
      have hG_fin : volume (slabInterior h (boxSlab h a b)) < ⊤ := by
        rw [slabInterior_boxSlab hh a b, Measure.volume_eq_prod, Measure.prod_prod]
        refine ENNReal.mul_lt_top (by simp) ?_
        have hsub : openBox a b ⊆ WithLp.toLp 2 '' Set.univ.pi (fun i : Fin k => Set.Icc (a i) (b i)) :=
          fun y hy => ⟨WithLp.ofLp y, fun i _ => ⟨(hy i).1.le, (hy i).2.le⟩, rfl⟩
        exact lt_of_le_of_lt (measure_mono hsub)
          ((isCompact_univ_pi fun i => isCompact_Icc).image (PiLp.continuous_toLp 2 _)).measure_lt_top
      obtain ⟨Cs, _, hCs⟩ := sFunc_le_const hh hE'_lt
      obtain ⟨Mα, hMα⟩ := isCompact_Icc (a := (0 : ℝ)) (b := h) |>.exists_bound_of_continuousOn hα_cd.continuous.continuousOn
      have hterm_bd : ∀ j : Fin k → ℕ, ∀ p ∈ slabInterior h (boxSlab h a b),
          |boxCoeff a b fn.toFun j * ((sFunc E' h p.1 (boxFreq a b j) - α p.1) * boxSine a b j p.2)| ≤
          C_dec * (Cs + max Mα 0) * M_sin * ((1 + (boxFreq a b j) ^ 2) ^ k)⁻¹ := fun j p hp => by
        rw [slabInterior_boxSlab hh a b] at hp
        rw [abs_mul, abs_mul]
        have hs_le : |sFunc E' h p.1 (boxFreq a b j) - α p.1| ≤ Cs + max Mα 0 := by
          have h1 : |sFunc E' h p.1 (boxFreq a b j)| ≤ Cs := by
            rw [abs_of_nonneg (sFunc_nonneg hh hE'_lt hp.1.1.le hp.1.2.le)]
            exact hCs p.1 ⟨hp.1.1.le, hp.1.2.le⟩ _
          have h2 : |α p.1| ≤ max Mα 0 := (hMα p.1 ⟨hp.1.1.le, hp.1.2.le⟩).trans (le_max_left _ _)
          exact (abs_sub _ _).trans (add_le_add h1 h2)
        have hpow : (1 + (boxFreq a b j) ^ 2) ^ (k + 2) =
            (1 + (boxFreq a b j) ^ 2) ^ k * (1 + (boxFreq a b j) ^ 2) ^ 2 := by ring
        have hge1 : 1 ≤ (1 + (boxFreq a b j) ^ 2) ^ 2 := one_le_pow₀ (by nlinarith [sq_nonneg (boxFreq a b j)])
        calc |boxCoeff a b fn.toFun j| * (|sFunc E' h p.1 (boxFreq a b j) - α p.1| * |boxSine a b j p.2|)
            ≤ (C_dec / (1 + (boxFreq a b j) ^ 2) ^ (k + 2)) * ((Cs + max Mα 0) * M_sin) :=
              mul_le_mul (hCdec j) (mul_le_mul hs_le (abs_boxSine_le a b j p.2) (abs_nonneg _) (by positivity))
                (by positivity) (by positivity)
          _ = C_dec * (Cs + max Mα 0) * M_sin * ((1 + (boxFreq a b j) ^ 2) ^ k)⁻¹ * ((1 + (boxFreq a b j) ^ 2) ^ 2)⁻¹ := by
              rw [hpow]; field_simp [show (1 + (boxFreq a b j) ^ 2) ≠ 0 by positivity]
          _ ≤ C_dec * (Cs + max Mα 0) * M_sin * ((1 + (boxFreq a b j) ^ 2) ^ k)⁻¹ * 1 := by
              gcongr; exact inv_le_one_of_one_le₀ hge1
          _ = C_dec * (Cs + max Mα 0) * M_sin * ((1 + (boxFreq a b j) ^ 2) ^ k)⁻¹ := mul_one _
      have hM_summ : Summable (fun j : Fin k → ℕ =>
          C_dec * (Cs + max Mα 0) * M_sin * ((1 + (boxFreq a b j) ^ 2) ^ k)⁻¹) :=
        (summable_inv_one_add_boxFreq_pow hab).mul_left _
      -- Pointwise sum on slabInterior equals w_ser - η!
      have hpt_sum : ∀ p ∈ slabInterior h (boxSlab h a b),
          (∑' j : Fin k → ℕ, boxCoeff a b fn.toFun j * ((sFunc E' h p.1 (boxFreq a b j) - α p.1) * boxSine a b j p.2)) =
          w_ser p - η p := fun p hp => by
        rw [slabInterior_boxSlab hh a b] at hp
        have h1 : Summable (fun j : Fin k → ℕ =>
            boxCoeff a b fn.toFun j * sFunc E' h p.1 (boxFreq a b j) * boxSine a b j p.2) := by
          refine Summable.of_norm_bounded (g := fun j => C_dec * Cs * M_sin * ((1 + (boxFreq a b j) ^ 2) ^ k)⁻¹)
            ((summable_inv_one_add_boxFreq_pow hab).mul_left _) fun j => ?_
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sFunc_nonneg hh hE'_lt hp.1.1.le hp.1.2.le)]
          have hpow : (1 + (boxFreq a b j) ^ 2) ^ (k + 2) =
              (1 + (boxFreq a b j) ^ 2) ^ k * (1 + (boxFreq a b j) ^ 2) ^ 2 := by ring
          have hge1 : 1 ≤ (1 + (boxFreq a b j) ^ 2) ^ 2 := one_le_pow₀ (by nlinarith [sq_nonneg (boxFreq a b j)])
          calc _ ≤ (C_dec / (1 + (boxFreq a b j) ^ 2) ^ (k + 2)) * Cs * M_sin :=
                mul_le_mul (mul_le_mul (hCdec j) (hCs p.1 ⟨hp.1.1.le, hp.1.2.le⟩ _)
                  (sFunc_nonneg hh hE'_lt hp.1.1.le hp.1.2.le) (by positivity))
                  (abs_boxSine_le a b j p.2) (abs_nonneg _) (by positivity)
            _ = C_dec * Cs * M_sin * ((1 + (boxFreq a b j) ^ 2) ^ k)⁻¹ * ((1 + (boxFreq a b j) ^ 2) ^ 2)⁻¹ := by
                rw [hpow]; field_simp [show (1 + (boxFreq a b j) ^ 2) ≠ 0 by positivity]
            _ ≤ C_dec * Cs * M_sin * ((1 + (boxFreq a b j) ^ 2) ^ k)⁻¹ * 1 := by
                gcongr; exact inv_le_one_of_one_le₀ hge1
            _ = _ := mul_one _
        have h2 : HasSum (fun j : Fin k → ℕ => boxCoeff a b fn.toFun j * (α p.1 * boxSine a b j p.2)) (η p) := by
          have hf := (hasSum_boxSine hab fn p.2 hp.2).mul_left (α p.1)
          refine hf.congr_fun fun j => by ring
        have hsub := h1.hasSum.sub h2
        exact (hsub.congr_fun fun j => by ring).tsum_eq
      -- Show L² convergence of partial sums to (slabInterior).indicator (w_ser - η)!
      let targetFun : SlabPoint k → ℝ := (slabInterior h (boxSlab h a b)).indicator (fun p => w_ser p - η p)
      have htarget_mem : MemLp targetFun 2 volume := by
        have hcont_w : ContinuousOn (fun p : SlabPoint k => w_ser p - η p) (slabInterior h (boxSlab h a b)) := by
          refine continuousOn_iff_continuous_restrict.mpr ?_
          have heq : (fun p : ↥(slabInterior h (boxSlab h a b)) => w_ser p.1 - η p.1) =
              fun p => ∑' j : Fin k → ℕ, boxCoeff a b fn.toFun j *
                ((sFunc E' h p.1.1 (boxFreq a b j) - α p.1.1) * boxSine a b j p.1.2) :=
            funext fun p => (hpt_sum p.1 p.2).symm
          change Continuous (fun p : ↥(slabInterior h (boxSlab h a b)) => w_ser p.1 - η p.1)
          rw [heq]
          exact continuous_tsum (fun j => continuous_const.mul
            ((((contDiff_sFunc E' h _).continuous.sub hα_cd.continuous).comp (continuous_fst.comp continuous_subtype_val)).mul
              ((contDiff_boxSine a b j).continuous.comp (continuous_snd.comp continuous_subtype_val))))
            hM_summ (fun j p => by rw [Real.norm_eq_abs]; exact hterm_bd j p.1 p.2)
        have hbd_tot : ∀ p, |targetFun p| ≤ ∑' j : Fin k → ℕ,
            C_dec * (Cs + max Mα 0) * M_sin * ((1 + (boxFreq a b j) ^ 2) ^ k)⁻¹ := fun p => by
          by_cases hp : p ∈ slabInterior h (boxSlab h a b)
          · simp only [targetFun, Set.indicator_of_mem hp, ← hpt_sum p hp, ← Real.norm_eq_abs]
            have hsumm_p : Summable (fun j : Fin k → ℕ =>
                boxCoeff a b fn.toFun j * ((sFunc E' h p.1 (boxFreq a b j) - α p.1) * boxSine a b j p.2)) :=
              Summable.of_norm_bounded (g := fun j => C_dec * (Cs + max Mα 0) * M_sin * ((1 + (boxFreq a b j) ^ 2) ^ k)⁻¹)
                hM_summ (fun j => by rw [Real.norm_eq_abs]; exact hterm_bd j p hp)
            exact (norm_tsum_le_tsum_norm hsumm_p.norm).trans
              (Summable.tsum_le_tsum (fun j => by rw [Real.norm_eq_abs]; exact hterm_bd j p hp) hsumm_p.norm hM_summ)
          · simp only [targetFun, Set.indicator_of_notMem hp, abs_zero]
            exact tsum_nonneg fun _ => by positivity
        set B_tot := ∑' j : Fin k → ℕ, C_dec * (Cs + max Mα 0) * M_sin * ((1 + (boxFreq a b j) ^ 2) ^ k)⁻¹
        refine (memLp_indicator_const 2 hG_meas.nullMeasurableSet B_tot (Or.inr hG_fin.ne)).mono'
          ((aestronglyMeasurable_indicator_iff hG_meas).mpr (hcont_w.aestronglyMeasurable hG_meas)) (Eventually.of_forall fun p => ?_)
        by_cases hp : p ∈ slabInterior h (boxSlab h a b)
        · rw [Set.indicator_of_mem hp, Real.norm_eq_abs]
          exact hbd_tot p
        · simp [targetFun, hp]
      -- Inner product of targetLp with every φ ∈ L² matches toL2SlabCLM u₀!
      have heq_lp : toL2SlabCLM k h (boxSlab h a b) u₀ = htarget_mem.toLp targetFun := by
        apply ext_inner_left ℝ; intro ψ
        have hsum_ψ := hL2_sum.map (innerSL ℝ ψ) (innerSL ℝ ψ).continuous
        change (innerSL ℝ ψ) (toL2SlabCLM k h (boxSlab h a b) u₀) = _
        rw [← hsum_ψ.tsum_eq]
        have hterm_inner : ∀ j, (innerSL ℝ ψ) (boxCoeff a b fn.toFun j • toL2SlabCLM k h (boxSlab h a b) (m j)) =
            ∫ p : SlabPoint k, (ψ : SlabPoint k → ℝ) p *
              (slabInterior h (boxSlab h a b)).indicator
                (fun p => boxCoeff a b fn.toFun j * ((sFunc E' h p.1 (boxFreq a b j) - α p.1) * boxSine a b j p.2)) p := fun j => by
          simp only [innerSL_apply_apply, inner_smul_right, L2.inner_def, ← integral_const_mul]
          refine integral_congr_ae ?_
          filter_upwards [hm_L2 j] with p hp
          rw [hp, RCLike.inner_apply, conj_trivial]
          by_cases hmem : p ∈ slabInterior h (boxSlab h a b)
          · simp only [Set.indicator_of_mem hmem]; ring
          · simp [hmem]
        simp_rw [Function.comp_apply, hterm_inner]
        rw [← integral_tsum]
        · rw [L2.inner_def]; refine integral_congr_ae ?_
          filter_upwards [MemLp.coeFn_toLp htarget_mem] with p hp
          rw [hp, RCLike.inner_apply, conj_trivial]
          by_cases hmem : p ∈ slabInterior h (boxSlab h a b)
          · simp only [Set.indicator_of_mem hmem, targetFun, tsum_mul_left, hpt_sum p hmem]; ring
          · simp [Set.indicator_of_notMem hmem, targetFun]
        · intro j
          exact ((Lp.aestronglyMeasurable ψ).mul
            (((continuous_const.mul ((((contDiff_sFunc E' h _).continuous.sub hα_cd.continuous).comp continuous_fst).mul
              ((contDiff_boxSine a b j).continuous.comp continuous_snd))).aestronglyMeasurable).indicator hG_meas))
        · have hψ_L1 : IntegrableOn (fun p => |(ψ : SlabPoint k → ℝ) p|) (slabInterior h (boxSlab h a b)) := by
            have h1 := ((Lp.memLp ψ).abs.integrable_mul
              (memLp_indicator_const 2 hG_meas.nullMeasurableSet (1 : ℝ) (Or.inr hG_fin.ne))).integrableOn (s := slabInterior h (boxSlab h a b))
            exact h1.congr_fun (fun p hp => by simp [hp]) hG_meas
          have hle_j : ∀ j,
              ∫⁻ p : SlabPoint k, ‖(ψ : SlabPoint k → ℝ) p *
                (slabInterior h (boxSlab h a b)).indicator
                  (fun p => boxCoeff a b fn.toFun j * ((sFunc E' h p.1 (boxFreq a b j) - α p.1) * boxSine a b j p.2)) p‖ₑ ≤
              ENNReal.ofReal (C_dec * (Cs + max Mα 0) * M_sin * ((1 + (boxFreq a b j) ^ 2) ^ k)⁻¹) *
                ∫⁻ p in slabInterior h (boxSlab h a b), ‖(ψ : SlabPoint k → ℝ) p‖ₑ := fun j => by
            rw [← lintegral_indicator hG_meas,
              ← lintegral_const_mul'' _ ((Lp.aestronglyMeasurable ψ).eNorm.indicator hG_meas)]
            refine lintegral_mono fun p => ?_
            by_cases hp : p ∈ slabInterior h (boxSlab h a b)
            · simp only [Set.indicator_of_mem hp, Real.eNorm_eq_ofReal_abs, abs_mul]
              rw [← ENNReal.ofReal_mul (by positivity)]
              have hbd := hterm_bd j p hp
              rw [abs_mul, abs_mul] at hbd
              exact ENNReal.ofReal_le_ofReal (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hbd (abs_nonneg _))
            · simp [hp]
          refine (lt_of_le_of_lt (tsum_le_tsum hle_j) ?_).ne
          rw [ENNReal.tsum_mul_right]
          refine ENNReal.mul_lt_top ?_ ?_
          · rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hM_summ]; exact ENNReal.ofReal_lt_top
          · have hfin := hψ_L1.hasFiniteIntegral
            simpa [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs] using hfin
      filter_upwards [MemLp.coeFn_toLp htarget_mem] with p hp hmem
      rw [heq_lp, hp]; simp [targetFun, hmem]
    -- Now w_ser ≥ 0 a.e. on slabInterior, and w_ser is continuous on [q.1 / 2, h] × openBox a b, hence w_ser q ≥ 0!
    have hw_ae_nn : ∀ᵐ p ∂volume, p ∈ slabInterior h (boxSlab h a b) → 0 ≤ w_ser p := by
      filter_upwards [hsol_nn, hw_L2] with p h1 h2 hmem
      rw [← h2 hmem, add_comm]; exact h1 hmem
    -- Continuity of w_ser at q (since q.1 > 0)
    have hw_cont : ContinuousOn w_ser (Set.Icc (q.1 / 2) h ×ˢ (Set.univ : Set (Euc k))) := by
      set C0 := (2 / (1 - Real.exp (-2 * h))) * C_dec * M_sin
      have hsumm : Summable (fun j : Fin k → ℕ => C0 * Real.exp (-(q.1 / 2) * boxFreq a b j)) := by
        simpa [pow_zero, one_mul] using (summable_pow_mul_exp_neg_boxFreq hab (by positivity : 0 < q.1 / 2) 0).mul_left C0
      refine continuousOn_iff_continuous_restrict.mpr (continuous_tsum (fun j =>
        (continuous_const.mul ((contDiff_sFunc E' h _).continuous.comp (continuous_fst.comp continuous_subtype_val))).mul
          ((contDiff_boxSine a b j).continuous.comp (continuous_snd.comp continuous_subtype_val))) hsumm fun j p => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have hc1 : |boxCoeff a b fn.toFun j| ≤ C_dec :=
        (hCdec j).trans (div_le_self hCdec_pos.le (one_le_pow₀ (by nlinarith [sq_nonneg (boxFreq a b j)])))
      calc |boxCoeff a b fn.toFun j| * |sFunc E' h p.1.1 (boxFreq a b j)| * |boxSine a b j p.1.2|
          ≤ C_dec * ((2 / (1 - Real.exp (-2 * h))) * Real.exp (-(q.1 / 2) * boxFreq a b j)) * M_sin :=
            mul_le_mul (mul_le_mul hc1 (hsFunc_decay (q.1 / 2) (by positivity) p.1.1 p.2.1 j) (abs_nonneg _) hCdec_pos.le)
              (abs_boxSine_le a b j p.1.2) (abs_nonneg _) (by positivity)
        _ = C0 * Real.exp (-(q.1 / 2) * boxFreq a b j) := by dsimp [C0]; ring
    -- If w_ser q < 0, then w_ser < 0 on a nonempty open neighborhood inside slabInterior, contradicting hw_ae_nn!
    by_contra hneg
    push Not at hneg
    have hq_mem : q ∈ Set.Ioo (q.1 / 2) h ×ˢ openBox a b := ⟨⟨by linarith, hq2_lt⟩, hq_box⟩
    have hopen_U : IsOpen (Set.Ioo (q.1 / 2) h ×ˢ openBox a b) := isOpen_Ioo.prod (isOpen_openBox a b)
    have hU_sub : Set.Ioo (q.1 / 2) h ×ˢ openBox a b ⊆ Set.Icc (q.1 / 2) h ×ˢ (Set.univ : Set (Euc k)) :=
      Set.prod_mono Ioo_subset_Icc_self (Set.subset_univ _)
    have hcont_at : ContinuousAt w_ser q :=
      (hw_cont.mono hU_sub).continuousAt (hopen_U.mem_nhds hq_mem)
    -- Directly use ContinuousAt.eventually
    have hev_neg : ∀ᶠ p in 𝓝 q, p ∈ slabInterior h (boxSlab h a b) ∧ w_ser p < 0 := by
      have h1 : slabInterior h (boxSlab h a b) ∈ 𝓝 q := by
        rw [slabInterior_boxSlab hh a b]
        exact (isOpen_Ioo.prod (isOpen_openBox a b)).mem_nhds ⟨⟨hq1, hq2_lt⟩, hq_box⟩
      exact Filter.inter_mem h1 (hcont_at.eventually (isOpen_Iio.mem_nhds hneg))
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.eventually_nhds_iff.mp hev_neg
    have hball_pos : 0 < volume (Metric.ball q δ) := Metric.measure_ball_pos volume q hδ_pos
    have hnull : volume (Metric.ball q δ) = 0 := by
      refine measure_mono_null (fun p hp => ?_) (ae_iff.mp hw_ae_nn)
      have h := hδ_sub hp
      push Not; exact ⟨h.1, h.2⟩
    exact hball_pos.ne' hnull
  -- Pass n → ∞: ∑' j, boxCoeff (φy n) j * sFunc * boxSine = ∫ u(q; y') φy n y' dy' → u q!
  have hrew_n : ∀ n : ℕ,
      (∑' j : Fin k → ℕ, boxCoeff a b (φy n).toFun j * sFunc E' h q.1 (boxFreq a b j) * boxSine a b j q.2) =
      ∫ y' : Euc k, (∑' j : Fin k → ℕ, sFunc E' h q.1 (boxFreq a b j) * boxSine a b j q.2 * boxSine a b j y') *
        (φy n).toFun y' := fun n => by
    have hterm : ∀ j, boxCoeff a b (φy n).toFun j * sFunc E' h q.1 (boxFreq a b j) * boxSine a b j q.2 =
        ∫ y' : Euc k, (sFunc E' h q.1 (boxFreq a b j) * boxSine a b j q.2 * boxSine a b j y') * (φy n).toFun y' := fun j => by
      unfold boxCoeff
      rw [← integral_indicator (measurableSet_openBox a b)]
      have h1 : ∀ y', (openBox a b).indicator (fun y' => (φy n).toFun y' * boxSine a b j y') y' =
          (φy n).toFun y' * boxSine a b j y' := fun y' => by
        by_cases hy' : y' ∈ openBox a b
        · rw [Set.indicator_of_mem hy']
        · rw [Set.indicator_of_notMem hy']
          rw [image_eq_zero_of_notMem_tsupport (fun hm => hy' (hsub_y (Metric.ball_subset_ball (div_le_self hr₀.le (by linarith)) ((φy n).tsupport_subset hm)))),
            zero_mul]
      simp_rw [h1]
      rw [mul_assoc, ← integral_mul_const]
      refine integral_congr_ae (Eventually.of_forall fun y' => by ring)
    simp_rw [hterm]
    rw [← integral_tsum]
    · refine integral_congr_ae (Eventually.of_forall fun y' => by dsimp only; rw [← tsum_mul_right])
    · intro j
      exact ((continuous_const.mul (contDiff_boxSine a b j).continuous).mul (φy n).contDiff.continuous).aestronglyMeasurable
    · set C0 := (2 / (1 - Real.exp (-2 * h))) * M_sin ^ 2
      have hsumm : Summable (fun j : Fin k → ℕ => C0 * Real.exp (-q.1 * boxFreq a b j)) := by
        simpa [pow_zero, one_mul] using (summable_pow_mul_exp_neg_boxFreq hab hq1 0).mul_left C0
      have hle_j : ∀ j,
          ∫⁻ y' : Euc k, ‖(sFunc E' h q.1 (boxFreq a b j) * boxSine a b j q.2 * boxSine a b j y') * (φy n).toFun y'‖ₑ ≤
          ENNReal.ofReal (C0 * Real.exp (-q.1 * boxFreq a b j)) * ∫⁻ y' : Euc k, ENNReal.ofReal ((φy n).toFun y') := fun j => by
        have hmeas_φ : Measurable (fun y' : Euc k => ENNReal.ofReal ((φy n).toFun y')) :=
          ENNReal.continuous_ofReal.measurable.comp (φy n).contDiff.continuous.measurable
        rw [← lintegral_const_mul (ENNReal.ofReal (C0 * Real.exp (-q.1 * boxFreq a b j))) hmeas_φ]
        refine lintegral_mono fun y' => ?_
        rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (hφy_nn n y'),
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (hφy_nn n y'))
        calc |sFunc E' h q.1 (boxFreq a b j)| * |boxSine a b j q.2| * |boxSine a b j y'|
            ≤ ((2 / (1 - Real.exp (-2 * h))) * Real.exp (-q.1 * boxFreq a b j)) * M_sin * M_sin :=
              mul_le_mul (mul_le_mul (hsFunc_decay q.1 hq1 q.1 ⟨le_rfl, hq2⟩ j) (abs_boxSine_le a b j q.2)
                (abs_nonneg _) (by positivity)) (abs_boxSine_le a b j y') (abs_nonneg _) (by positivity)
          _ = C0 * Real.exp (-q.1 * boxFreq a b j) := by dsimp [C0]; ring
      refine (lt_of_le_of_lt (tsum_le_tsum hle_j) ?_).ne
      rw [ENNReal.tsum_mul_right]
      refine ENNReal.mul_lt_top ?_ ?_
      · rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsumm]; exact ENNReal.ofReal_lt_top
      · rw [← ofReal_integral_eq_lintegral_ofReal
          ((φy n).contDiff.continuous.integrable_of_hasCompactSupport (φy n).hasCompactSupport)
          (Eventually.of_forall (hφy_nn n)), hφy_int n]
        exact ENNReal.ofReal_lt_top
  -- Continuity in y' of y' ↦ ∑' j, sFunc E' h q.1 r_j * boxSine j q.2 * boxSine j y'
  let g_y : Euc k → ℝ := fun y' => ∑' j : Fin k → ℕ, sFunc E' h q.1 (boxFreq a b j) * boxSine a b j q.2 * boxSine a b j y'
  have hgy_cont : Continuous g_y := by
    set C0 := (2 / (1 - Real.exp (-2 * h))) * M_sin ^ 2
    have hsumm : Summable (fun j : Fin k → ℕ => C0 * Real.exp (-q.1 * boxFreq a b j)) := by
      simpa [pow_zero, one_mul] using (summable_pow_mul_exp_neg_boxFreq hab hq1 0).mul_left C0
    exact continuous_tsum (fun j => continuous_const.mul (contDiff_boxSine a b j).continuous) hsumm fun j y' => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      calc _ ≤ ((2 / (1 - Real.exp (-2 * h))) * Real.exp (-q.1 * boxFreq a b j)) * M_sin * M_sin :=
            mul_le_mul (mul_le_mul (hsFunc_decay q.1 hq1 q.1 ⟨le_rfl, hq2⟩ j) (abs_boxSine_le a b j q.2)
              (abs_nonneg _) (by positivity)) (abs_boxSine_le a b j y') (abs_nonneg _) (by positivity)
        _ = C0 * Real.exp (-q.1 * boxFreq a b j) := by dsimp [C0]; ring
  have hlim_gy : Tendsto (fun n : ℕ => ∫ y' : Euc k, g_y y' * (φy n).toFun y') atTop (𝓝 (g_y y)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hgy_cont.continuousAt (x := y)) (ε / 2) (by positivity)
    obtain ⟨N, hN⟩ := exists_nat_gt (r₀ / δ)
    refine ⟨N, fun n hn => ?_⟩
    have hrn : r₀ / ((n : ℝ) + 1) < δ := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 : r₀ / δ < (n : ℝ) + 1 := lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hn)
      have := (div_lt_iff₀ hδ_pos).mp h1; linarith
    have hI1 : Integrable (fun y' : Euc k => g_y y' * (φy n).toFun y') :=
      (hgy_cont.mul (φy n).contDiff.continuous).integrable_of_hasCompactSupport (φy n).hasCompactSupport.mul_left
    have hI2 : Integrable (fun y' : Euc k => g_y y * (φy n).toFun y') :=
      (continuous_const.mul (φy n).contDiff.continuous).integrable_of_hasCompactSupport (φy n).hasCompactSupport.mul_left
    rw [Real.dist_eq, show g_y y = ∫ y', g_y y * (φy n).toFun y' by rw [integral_const_mul, hφy_int n, mul_one],
      ← integral_sub hI1 hI2]
    calc |∫ y', (g_y y' * (φy n).toFun y' - g_y y * (φy n).toFun y')|
        ≤ ∫ y', |g_y y' * (φy n).toFun y' - g_y y * (φy n).toFun y'| := abs_integral_le_integral_abs
      _ ≤ ∫ y', (ε / 2) * (φy n).toFun y' := by
          refine integral_mono
            (((hgy_cont.mul (φy n).contDiff.continuous).sub (continuous_const.mul (φy n).contDiff.continuous)).abs.integrable_of_hasCompactSupport
              ((φy n).hasCompactSupport.mul_left.sub (φy n).hasCompactSupport.mul_left).norm)
            ((continuous_const.mul (φy n).contDiff.continuous).integrable_of_hasCompactSupport (φy n).hasCompactSupport.mul_left)
            fun y' => ?_
          by_cases hy' : y' ∈ Metric.ball y (r₀ / ((n : ℝ) + 1))
          · rw [← sub_mul, abs_mul, abs_of_nonneg (hφy_nn n y')]
            have hklt : |g_y y' - g_y y| < ε / 2 := by
              simpa [Real.dist_eq] using hδ ((Metric.mem_ball.mp hy').trans hrn)
            exact mul_le_mul_of_nonneg_right hklt.le (hφy_nn n y')
          · have h0 : (φy n).toFun y' = 0 := image_eq_zero_of_notMem_tsupport (fun hm => hy' ((φy n).tsupport_subset hm))
            simp [h0]
      _ = ε / 2 := by rw [integral_const_mul, hφy_int n, mul_one]
      _ < ε := by linarith
  exact ge_of_tendsto hlim_gy (Eventually.of_forall fun n => by rw [← hrew_n n]; exact hfn_nn_pt n)

/-- 1st and 2nd `t`-derivatives of the box Poisson kernel `u`. -/
private lemma boxHarmonic_pde_t {k : ℕ} {E' h : ℝ} (hh : 0 < h) (hE' : E' ≤ -1)
    {a b : Fin k → ℝ} (hab : ∀ i, a i < b i) (y : Euc k)
    (q : SlabPoint k) (hq1 : 0 < q.1) (hq2 : q.1 < h) :
    let u : SlabPoint k → ℝ := fun p =>
      ∑' j : Fin k → ℕ, sFunc E' h p.1 (boxFreq a b j) * boxSine a b j p.2 * boxSine a b j y
    (∀ᶠ t in 𝓝 q.1, HasDerivAt (fun s => u (s, q.2)) (deriv (fun s => u (s, q.2)) t) t) ∧
    HasDerivAt (fun s => deriv (fun τ => u (τ, q.2)) s)
      (∑' j, (((boxFreq a b j) ^ 2 - E') * sFunc E' h q.1 (boxFreq a b j)) * boxSine a b j q.2 * boxSine a b j y) q.1 := by
  intro u
  have h1e_pos : 0 < 1 - Real.exp (-2 * h) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [hh]))
  have h2div_pos : 0 < 2 / (1 - Real.exp (-2 * h)) := div_pos two_pos h1e_pos
  set M_sin : ℝ := ∏ i : Fin k, Real.sqrt (2 / (b i - a i))
  have hM_nn : 0 ≤ M_sin := Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _
  let om : (Fin k → ℕ) → ℝ := fun j => Real.sqrt ((boxFreq a b j) ^ 2 - E')
  have hom_ge1 : ∀ j, 1 ≤ om j := fun j => by
    dsimp [om]; rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (boxFreq a b j)])
  have hom_ge_r : ∀ j, boxFreq a b j ≤ om j := fun j =>
    (Real.sqrt_sq (boxFreq_nonneg a b j)).symm.trans_le (Real.sqrt_le_sqrt (by linarith [hE']))
  have hgt_E' : ∀ j, E' < (boxFreq a b j) ^ 2 := fun j => by nlinarith [sq_nonneg (boxFreq a b j)]
  have hsFunc_eq : ∀ j t, sFunc E' h t (boxFreq a b j) =
      Real.sinh ((h - t) * om j) / Real.sinh (h * om j) := fun j t => by
    unfold sFunc; simp [not_lt.mpr (hgt_E' j).le, (hgt_E' j).ne', om]
  have hsFunc_decay : ∀ (t₀ : ℝ), 0 < t₀ → ∀ t ∈ Set.Icc t₀ h, ∀ j,
      |sFunc E' h t (boxFreq a b j)| ≤ (2 / (1 - Real.exp (-2 * h))) * Real.exp (-t₀ * boxFreq a b j) :=
    fun t₀ ht₀ t ht j => boxHarmonic_sFunc_decay hh hE' ht₀ ht j
  have hderiv_s_decay : ∀ (t₀ : ℝ), 0 < t₀ → ∀ t ∈ Set.Icc t₀ h, ∀ j,
      |-(om j * Real.cosh ((h - t) * om j)) / Real.sinh (h * om j)| ≤
        (2 / (1 - Real.exp (-2 * h))) * (1 + boxFreq a b j + Real.sqrt (-E')) * Real.exp (-t₀ * boxFreq a b j) := by
    intro t₀ ht₀ t ht j
    have homp : 0 < om j := by linarith [hom_ge1 j]
    have hom_le : om j ≤ 1 + boxFreq a b j + Real.sqrt (-E') := by
      have h1 : (boxFreq a b j) ^ 2 - E' ≤ (boxFreq a b j + Real.sqrt (-E')) ^ 2 := by
        rw [add_sq, Real.sq_sqrt (by linarith)]
        nlinarith [boxFreq_nonneg a b j, Real.sqrt_nonneg (-E')]
      have h2 := Real.sqrt_le_sqrt h1
      rw [Real.sqrt_sq (by linarith [boxFreq_nonneg a b j, Real.sqrt_nonneg (-E')])] at h2
      dsimp [om]; linarith
    have hnum : Real.cosh ((h - t) * om j) ≤ Real.exp ((h - t) * om j) := by
      rw [Real.cosh_eq]
      have : Real.exp (-((h - t) * om j)) ≤ Real.exp ((h - t) * om j) :=
        Real.exp_le_exp.mpr (by nlinarith [ht.2, homp])
      linarith
    have hden_ge : ((1 - Real.exp (-2 * h)) / 2) * Real.exp (h * om j) ≤ Real.sinh (h * om j) := by
      rw [Real.sinh_eq]
      have h1 : Real.exp (-2 * h * om j) ≤ Real.exp (-2 * h) := Real.exp_le_exp.mpr (by nlinarith [hom_ge1 j])
      have h2 : Real.exp (-(h * om j)) = Real.exp (-2 * h * om j) * Real.exp (h * om j) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [h2]; nlinarith [Real.exp_pos (h * om j)]
    rw [abs_div, abs_neg, abs_of_pos (mul_pos homp (Real.cosh_pos _)), abs_of_pos (Real.sinh_pos_iff.mpr (mul_pos hh homp))]
    calc om j * Real.cosh ((h - t) * om j) / Real.sinh (h * om j)
        ≤ (om j * Real.exp ((h - t) * om j)) / (((1 - Real.exp (-2 * h)) / 2) * Real.exp (h * om j)) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum homp.le)
            (mul_pos (half_pos h1e_pos) (Real.exp_pos _)) hden_ge
      _ = (2 / (1 - Real.exp (-2 * h))) * om j * Real.exp (-t * om j) := by
          have hexp : Real.exp ((h - t) * om j) = Real.exp (-t * om j) * Real.exp (h * om j) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hexp]; field_simp [h1e_pos.ne', (Real.exp_pos (h * om j)).ne']
      _ ≤ (2 / (1 - Real.exp (-2 * h))) * (1 + boxFreq a b j + Real.sqrt (-E')) * Real.exp (-t₀ * boxFreq a b j) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hom_le h2div_pos.le)
            (Real.exp_le_exp.mpr (by nlinarith [ht.1, hom_ge_r j, boxFreq_nonneg a b j]))
            (Real.exp_pos _).le (mul_nonneg h2div_pos.le (by linarith [boxFreq_nonneg a b j, Real.sqrt_nonneg (-E')]))
  set t₀ := q.1 / 2
  have ht₀ : 0 < t₀ := by positivity
  have hq_mem : q.1 ∈ Set.Ioo t₀ h := ⟨by dsimp [t₀]; linarith, hq2⟩
  set C1 := (2 / (1 - Real.exp (-2 * h))) * (1 + Real.sqrt (-E')) * M_sin ^ 2
  have hbd1 : Summable (fun j : Fin k → ℕ => C1 * (1 + boxFreq a b j) * Real.exp (-t₀ * boxFreq a b j)) := by
    simpa [pow_one, mul_assoc] using (summable_pow_mul_exp_neg_boxFreq hab ht₀ 1).mul_left C1
  have hsumm0 : Summable (fun j : Fin k → ℕ => sFunc E' h q.1 (boxFreq a b j) * boxSine a b j q.2 * boxSine a b j y) := by
    refine Summable.of_norm_bounded (g := fun j => (2 / (1 - Real.exp (-2 * h))) * M_sin ^ 2 * Real.exp (-t₀ * boxFreq a b j))
      (by simpa [pow_zero, one_mul] using (summable_pow_mul_exp_neg_boxFreq hab ht₀ 0).mul_left _) fun j => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      calc |sFunc E' h q.1 (boxFreq a b j)| * |boxSine a b j q.2| * |boxSine a b j y|
          ≤ ((2 / (1 - Real.exp (-2 * h))) * Real.exp (-t₀ * boxFreq a b j)) * M_sin * M_sin :=
            mul_le_mul (mul_le_mul (hsFunc_decay t₀ ht₀ q.1 ⟨hq_mem.1.le, hq_mem.2.le⟩ j)
              (abs_boxSine_le a b j q.2) (abs_nonneg _) (mul_nonneg h2div_pos.le (Real.exp_pos _).le))
              (abs_boxSine_le a b j y) (abs_nonneg _) (mul_nonneg (mul_nonneg h2div_pos.le (Real.exp_pos _).le) hM_nn)
        _ = (2 / (1 - Real.exp (-2 * h))) * M_sin ^ 2 * Real.exp (-t₀ * boxFreq a b j) := by ring
  have hd1_bd : ∀ j, ∀ s ∈ Set.Ioo t₀ h,
      ‖(-(om j * Real.cosh ((h - s) * om j)) / Real.sinh (h * om j)) * boxSine a b j q.2 * boxSine a b j y‖ ≤
        C1 * (1 + boxFreq a b j) * Real.exp (-t₀ * boxFreq a b j) := fun j s hs => by
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have h1 := hderiv_s_decay t₀ ht₀ s ⟨hs.1.le, hs.2.le⟩ j
    have h2 : 1 + boxFreq a b j + Real.sqrt (-E') ≤ (1 + Real.sqrt (-E')) * (1 + boxFreq a b j) := by
      nlinarith [boxFreq_nonneg a b j, Real.sqrt_nonneg (-E')]
    have hnn1 : 0 ≤ (2 / (1 - Real.exp (-2 * h))) * (1 + boxFreq a b j + Real.sqrt (-E')) * Real.exp (-t₀ * boxFreq a b j) :=
      mul_nonneg (mul_nonneg h2div_pos.le (by linarith [boxFreq_nonneg a b j, Real.sqrt_nonneg (-E')])) (Real.exp_pos _).le
    calc |-(om j * Real.cosh ((h - s) * om j)) / Real.sinh (h * om j)| * |boxSine a b j q.2| * |boxSine a b j y|
        ≤ ((2 / (1 - Real.exp (-2 * h))) * (1 + boxFreq a b j + Real.sqrt (-E')) * Real.exp (-t₀ * boxFreq a b j)) * M_sin * M_sin :=
          mul_le_mul (mul_le_mul h1 (abs_boxSine_le a b j q.2) (abs_nonneg _) hnn1)
            (abs_boxSine_le a b j y) (abs_nonneg _) (mul_nonneg hnn1 hM_nn)
      _ = (2 / (1 - Real.exp (-2 * h))) * (1 + boxFreq a b j + Real.sqrt (-E')) * M_sin ^ 2 * Real.exp (-t₀ * boxFreq a b j) := by ring
      _ ≤ C1 * (1 + boxFreq a b j) * Real.exp (-t₀ * boxFreq a b j) := by
          dsimp [C1]
          have he := (Real.exp_pos (-t₀ * boxFreq a b j)).le
          have hm := mul_nonneg h2div_pos.le (sq_nonneg M_sin)
          nlinarith [mul_le_mul_of_nonneg_left h2 hm, mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hm) he]
  have hd1_t_all : ∀ t ∈ Set.Ioo t₀ h,
      HasDerivAt (fun s => u (s, q.2))
        (∑' j, (-(om j * Real.cosh ((h - t) * om j)) / Real.sinh (h * om j)) * boxSine a b j q.2 * boxSine a b j y) t := by
    intro t ht
    exact hasDerivAt_tsum_of_isPreconnected hbd1 isOpen_Ioo isPreconnected_Ioo
      (g := fun j s => sFunc E' h s (boxFreq a b j) * boxSine a b j q.2 * boxSine a b j y)
      (g' := fun j s => (-(om j * Real.cosh ((h - s) * om j)) / Real.sinh (h * om j)) * boxSine a b j q.2 * boxSine a b j y)
      (fun j s _ => by
        have hd := hasDerivAt_sFunc E' h s (boxFreq a b j)
        simp only [not_lt.mpr (hgt_E' j).le, (hgt_E' j).ne', ↓reduceIte] at hd
        exact (hd.mul_const (boxSine a b j q.2)).mul_const (boxSine a b j y))
      hd1_bd hq_mem hsumm0 ht
  have hd2_t : HasDerivAt (fun s => deriv (fun τ => u (τ, q.2)) s)
      (∑' j, (((boxFreq a b j) ^ 2 - E') * sFunc E' h q.1 (boxFreq a b j)) * boxSine a b j q.2 * boxSine a b j y) q.1 := by
    have hev : (fun s => deriv (fun τ => u (τ, q.2)) s) =ᶠ[𝓝 q.1]
        fun s => ∑' j, (-(om j * Real.cosh ((h - s) * om j)) / Real.sinh (h * om j)) * boxSine a b j q.2 * boxSine a b j y :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hq_mem) fun s hs => (hd1_t_all s hs).deriv
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    set C2 := (2 / (1 - Real.exp (-2 * h))) * (1 + |E'|) * M_sin ^ 2
    have hbd2 : Summable (fun j : Fin k → ℕ => C2 * (1 + boxFreq a b j) ^ 2 * Real.exp (-t₀ * boxFreq a b j)) := by
      simpa [mul_assoc] using (summable_pow_mul_exp_neg_boxFreq hab ht₀ 2).mul_left C2
    have hsumm1 : Summable (fun j => (-(om j * Real.cosh ((h - q.1) * om j)) / Real.sinh (h * om j)) *
        boxSine a b j q.2 * boxSine a b j y) :=
      Summable.of_norm_bounded hbd1 fun j => hd1_bd j q.1 hq_mem
    refine hasDerivAt_tsum_of_isPreconnected hbd2 isOpen_Ioo isPreconnected_Ioo
      (g := fun j s => (-(om j * Real.cosh ((h - s) * om j)) / Real.sinh (h * om j)) * boxSine a b j q.2 * boxSine a b j y)
      (g' := fun j s => (((boxFreq a b j) ^ 2 - E') * sFunc E' h s (boxFreq a b j)) * boxSine a b j q.2 * boxSine a b j y)
      (fun j s _ => ?_) (fun j s hs => ?_) hq_mem hsumm1 hq_mem
    · have h1 : HasDerivAt (fun τ => (h - τ) * om j) (-om j) s := by simpa using ((hasDerivAt_id s).const_sub h).mul_const (om j)
      have h2 := (((Real.hasDerivAt_cosh _).comp s h1).const_mul (om j)).neg.div_const (Real.sinh (h * om j))
      have h3 : -((om j * (Real.sinh ((h - s) * om j) * -om j)) / Real.sinh (h * om j)) =
          ((boxFreq a b j) ^ 2 - E') * sFunc E' h s (boxFreq a b j) := by
        rw [hsFunc_eq]; have hsq : om j ^ 2 = (boxFreq a b j) ^ 2 - E' := Real.sq_sqrt (by linarith [hgt_E' j]); rw [← hsq]; ring
      have h4 : HasDerivAt (fun τ => -(om j * Real.cosh ((h - τ) * om j)) / Real.sinh (h * om j))
          (((boxFreq a b j) ^ 2 - E') * sFunc E' h s (boxFreq a b j)) s :=
        (h2.congr_deriv (by rw [← h3]; ring)).congr_of_eventuallyEq
          (Eventually.of_forall fun τ => by simp only [Pi.neg_apply, Function.comp_apply])
      exact (h4.mul_const _).mul_const _
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (sub_pos.mpr (hgt_E' j))]
      have h1 := hsFunc_decay t₀ ht₀ s ⟨hs.1.le, hs.2.le⟩ j
      have h2 : (boxFreq a b j) ^ 2 - E' ≤ (1 + |E'|) * (1 + boxFreq a b j) ^ 2 := by
        nlinarith [sq_nonneg (boxFreq a b j), boxFreq_nonneg a b j, neg_le_abs E']
      have hnn2 : 0 ≤ (1 + |E'|) * (1 + boxFreq a b j) ^ 2 * ((2 / (1 - Real.exp (-2 * h))) * Real.exp (-t₀ * boxFreq a b j)) :=
        mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (mul_nonneg h2div_pos.le (Real.exp_pos _).le)
      calc _ ≤ ((1 + |E'|) * (1 + boxFreq a b j) ^ 2 * ((2 / (1 - Real.exp (-2 * h))) * Real.exp (-t₀ * boxFreq a b j))) * M_sin * M_sin :=
            mul_le_mul (mul_le_mul (mul_le_mul h2 h1 (abs_nonneg _) (by positivity))
              (abs_boxSine_le a b j q.2) (abs_nonneg _) hnn2) (abs_boxSine_le a b j y) (abs_nonneg _) (mul_nonneg hnn2 hM_nn)
        _ = C2 * (1 + boxFreq a b j) ^ 2 * Real.exp (-t₀ * boxFreq a b j) := by dsimp [C2]; ring
  exact ⟨Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hq_mem) fun t ht => by
    have hd := hd1_t_all t ht; rw [hd.deriv]; exact hd, hd2_t⟩

/-- 1st and 2nd `y_i`-derivatives of the box Poisson kernel `u`. -/
private lemma boxHarmonic_pde_y {k : ℕ} {E' h : ℝ} (hh : 0 < h) (hE' : E' ≤ -1)
    {a b : Fin k → ℝ} (hab : ∀ i, a i < b i) (y : Euc k)
    (q : SlabPoint k) (hq1 : 0 < q.1) (hq2 : q.1 < h) (i : Fin k) :
    let u : SlabPoint k → ℝ := fun p =>
      ∑' j : Fin k → ℕ, sFunc E' h p.1 (boxFreq a b j) * boxSine a b j p.2 * boxSine a b j y
    (∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt (fun σ : ℝ => u (q.1, q.2 + σ • EuclideanSpace.single i (1 : ℝ)))
      (deriv (fun σ : ℝ => u (q.1, q.2 + σ • EuclideanSpace.single i (1 : ℝ))) s) s) ∧
    HasDerivAt (fun s : ℝ => deriv (fun σ : ℝ => u (q.1, q.2 + σ • EuclideanSpace.single i (1 : ℝ))) s)
      (∑' j, sFunc E' h q.1 (boxFreq a b j) *
        (-(Real.pi * ((j i + 1 : ℕ) : ℝ) / (b i - a i)) ^ 2 * boxSine a b j q.2) * boxSine a b j y) 0 := by
  intro u
  have h1e_pos : 0 < 1 - Real.exp (-2 * h) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [hh]))
  have h2div_pos : 0 < 2 / (1 - Real.exp (-2 * h)) := div_pos two_pos h1e_pos
  set M_sin : ℝ := ∏ m : Fin k, Real.sqrt (2 / (b m - a m))
  have hM_nn : 0 ≤ M_sin := Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _
  set t₀ := q.1 / 2
  have ht₀ : 0 < t₀ := by positivity
  have hq_mem : q.1 ∈ Set.Icc t₀ h := ⟨by dsimp [t₀]; linarith, hq2.le⟩
  have hsFunc_decay : ∀ j,
      |sFunc E' h q.1 (boxFreq a b j)| ≤ (2 / (1 - Real.exp (-2 * h))) * Real.exp (-t₀ * boxFreq a b j) :=
    fun j => boxHarmonic_sFunc_decay hh hE' ht₀ hq_mem j
  have hfreq_i : ∀ j : Fin k → ℕ, Real.pi * ((j i + 1 : ℕ) : ℝ) / (b i - a i) ≤ boxFreq a b j := fun j => by
    have hsq : (Real.pi * ((j i + 1 : ℕ) : ℝ) / (b i - a i)) ^ 2 ≤ (boxFreq a b j) ^ 2 := by
      rw [boxFreq_sq]
      exact Finset.single_le_sum (f := fun m : Fin k => (Real.pi * ((j m + 1 : ℕ) : ℝ) / (b m - a m)) ^ 2)
        (fun m _ => sq_nonneg _) (Finset.mem_univ i)
    have hnn : 0 ≤ Real.pi * ((j i + 1 : ℕ) : ℝ) / (b i - a i) := div_nonneg (by positivity) (sub_pos.mpr (hab i)).le
    nlinarith [boxFreq_nonneg a b j]
  have hderiv_bs : ∀ (j : Fin k → ℕ) (w : Euc k),
      |fderiv ℝ (boxSine a b j) w (EuclideanSpace.single i (1 : ℝ))| ≤ boxFreq a b j * M_sin := fun j w => by
    rw [fderiv_boxSine_single, (hasDerivAt_sine1d (a i) (b i) (j i) (w i)).deriv]
    have h1 : |Real.sqrt (2 / (b i - a i)) * (Real.pi * ((j i + 1 : ℕ) : ℝ) / (b i - a i)) *
        Real.cos (Real.pi * ((j i + 1 : ℕ) : ℝ) * (w i - a i) / (b i - a i))| ≤
        boxFreq a b j * Real.sqrt (2 / (b i - a i)) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
        abs_of_nonneg (div_nonneg (by positivity) (sub_pos.mpr (hab i)).le)]
      calc Real.sqrt (2 / (b i - a i)) * (Real.pi * ((j i + 1 : ℕ) : ℝ) / (b i - a i)) * |Real.cos _|
          ≤ Real.sqrt (2 / (b i - a i)) * boxFreq a b j * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hfreq_i j) (Real.sqrt_nonneg _)) (Real.abs_cos_le_one _)
              (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (boxFreq_nonneg a b j))
        _ = boxFreq a b j * Real.sqrt (2 / (b i - a i)) := by ring
    rw [abs_mul, Finset.abs_prod]
    have hprod_le : ∏ m ∈ Finset.univ.erase i, |sine1d (a m) (b m) (j m) (w m)| ≤
        ∏ m ∈ Finset.univ.erase i, Real.sqrt (2 / (b m - a m)) :=
      finset_prod_le_prod_shared _ _ _ (fun _ _ => abs_nonneg _) fun m _ => abs_sine1d_le _ _
    calc _ ≤ (boxFreq a b j * Real.sqrt (2 / (b i - a i))) * ∏ m ∈ Finset.univ.erase i, Real.sqrt (2 / (b m - a m)) :=
          mul_le_mul h1 hprod_le (Finset.prod_nonneg fun _ _ => abs_nonneg _)
            (mul_nonneg (boxFreq_nonneg a b j) (Real.sqrt_nonneg _))
      _ = boxFreq a b j * M_sin := by
          dsimp only [M_sin]; rw [mul_assoc, Finset.mul_prod_erase Finset.univ (fun m => Real.sqrt (2 / (b m - a m))) (Finset.mem_univ i)]
  set C1 := (2 / (1 - Real.exp (-2 * h))) * M_sin ^ 2
  have hC1_nn : 0 ≤ C1 := mul_nonneg h2div_pos.le (sq_nonneg M_sin)
  have hsumm0 : Summable (fun j => sFunc E' h q.1 (boxFreq a b j) * boxSine a b j (q.2 + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) * boxSine a b j y) := by
    refine Summable.of_norm_bounded (g := fun j => C1 * Real.exp (-t₀ * boxFreq a b j))
      (by simpa [pow_zero, one_mul] using (summable_pow_mul_exp_neg_boxFreq hab ht₀ 0).mul_left C1) fun j => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      calc _ ≤ ((2 / (1 - Real.exp (-2 * h))) * Real.exp (-t₀ * boxFreq a b j)) * M_sin * M_sin :=
            mul_le_mul (mul_le_mul (hsFunc_decay j) (abs_boxSine_le a b j _) (abs_nonneg _)
              (mul_nonneg h2div_pos.le (Real.exp_pos _).le)) (abs_boxSine_le a b j y) (abs_nonneg _)
              (mul_nonneg (mul_nonneg h2div_pos.le (Real.exp_pos _).le) hM_nn)
        _ = C1 * Real.exp (-t₀ * boxFreq a b j) := by dsimp [C1]; ring
  have hbd1 : Summable (fun j => C1 * (1 + boxFreq a b j) * Real.exp (-t₀ * boxFreq a b j)) := by
    simpa [pow_one, mul_assoc] using (summable_pow_mul_exp_neg_boxFreq hab ht₀ 1).mul_left C1
  have hd1_s : ∀ s ∈ Set.Ioo (-1 : ℝ) 1,
      HasDerivAt (fun σ : ℝ => u (q.1, q.2 + σ • EuclideanSpace.single i (1 : ℝ)))
        (∑' j, sFunc E' h q.1 (boxFreq a b j) *
          fderiv ℝ (boxSine a b j) (q.2 + s • EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ)) * boxSine a b j y) s := by
    intro s hs
    refine hasDerivAt_tsum_of_isPreconnected hbd1 isOpen_Ioo isPreconnected_Ioo
      (g := fun j σ => sFunc E' h q.1 (boxFreq a b j) * boxSine a b j (q.2 + σ • EuclideanSpace.single i (1 : ℝ)) * boxSine a b j y)
      (g' := fun j σ => sFunc E' h q.1 (boxFreq a b j) *
        fderiv ℝ (boxSine a b j) (q.2 + σ • EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ)) * boxSine a b j y)
      (fun j σ _ => ?_) (fun j σ _ => ?_)
      (show (0 : ℝ) ∈ Set.Ioo (-1) 1 by norm_num) hsumm0 hs
    · have hb := (((contDiff_boxSine a b j).of_le (by simp)).differentiable one_ne_zero (q.2 + σ • EuclideanSpace.single i (1 : ℝ))).hasFDerivAt
      have hsh : HasDerivAt (fun τ : ℝ => q.2 + τ • EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ)) σ := by
        simpa using ((hasDerivAt_id σ).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add q.2
      exact ((hb.comp_hasDerivAt σ hsh).const_mul _).mul_const _
    · rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have hnn := mul_nonneg h2div_pos.le (Real.exp_pos (-t₀ * boxFreq a b j)).le
      calc _ ≤ ((2 / (1 - Real.exp (-2 * h))) * Real.exp (-t₀ * boxFreq a b j)) * (boxFreq a b j * M_sin) * M_sin :=
            mul_le_mul (mul_le_mul (hsFunc_decay j) (hderiv_bs j _) (abs_nonneg _) hnn)
              (abs_boxSine_le a b j y) (abs_nonneg _) (mul_nonneg hnn (mul_nonneg (boxFreq_nonneg a b j) hM_nn))
        _ = C1 * boxFreq a b j * Real.exp (-t₀ * boxFreq a b j) := by dsimp [C1]; ring
        _ ≤ C1 * (1 + boxFreq a b j) * Real.exp (-t₀ * boxFreq a b j) := by
            have he := (Real.exp_pos (-t₀ * boxFreq a b j)).le
            nlinarith [mul_nonneg hC1_nn he]
  refine ⟨Filter.eventually_of_mem (isOpen_Ioo.mem_nhds (by norm_num : (0 : ℝ) ∈ Set.Ioo (-1) 1)) fun s hs => by
    have hd := hd1_s s hs; rw [hd.deriv]; exact hd, ?_⟩
  have hev : (fun s : ℝ => deriv (fun σ : ℝ => u (q.1, q.2 + σ • EuclideanSpace.single i (1 : ℝ))) s) =ᶠ[𝓝 (0 : ℝ)]
      fun s => ∑' j, sFunc E' h q.1 (boxFreq a b j) *
        fderiv ℝ (boxSine a b j) (q.2 + s • EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ)) * boxSine a b j y :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds (by norm_num : (0 : ℝ) ∈ Set.Ioo (-1) 1)) fun s hs => (hd1_s s hs).deriv
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have hbd2 : Summable (fun j => C1 * (1 + boxFreq a b j) ^ 2 * Real.exp (-t₀ * boxFreq a b j)) := by
    simpa [mul_assoc] using (summable_pow_mul_exp_neg_boxFreq hab ht₀ 2).mul_left C1
  have hsumm1 : Summable (fun j => sFunc E' h q.1 (boxFreq a b j) *
      fderiv ℝ (boxSine a b j) (q.2 + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ)) * boxSine a b j y) := by
    refine Summable.of_norm_bounded hbd1 fun j => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have hnn := mul_nonneg h2div_pos.le (Real.exp_pos (-t₀ * boxFreq a b j)).le
      calc _ ≤ ((2 / (1 - Real.exp (-2 * h))) * Real.exp (-t₀ * boxFreq a b j)) * (boxFreq a b j * M_sin) * M_sin :=
            mul_le_mul (mul_le_mul (hsFunc_decay j) (hderiv_bs j _) (abs_nonneg _) hnn)
              (abs_boxSine_le a b j y) (abs_nonneg _) (mul_nonneg hnn (mul_nonneg (boxFreq_nonneg a b j) hM_nn))
        _ = C1 * boxFreq a b j * Real.exp (-t₀ * boxFreq a b j) := by dsimp [C1]; ring
        _ ≤ C1 * (1 + boxFreq a b j) * Real.exp (-t₀ * boxFreq a b j) := by
            nlinarith [mul_nonneg hC1_nn (Real.exp_pos (-t₀ * boxFreq a b j)).le]
  have hhd := hasDerivAt_tsum_of_isPreconnected hbd2 isOpen_Ioo isPreconnected_Ioo
    (g := fun j s => sFunc E' h q.1 (boxFreq a b j) *
      fderiv ℝ (boxSine a b j) (q.2 + s • EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ)) * boxSine a b j y)
    (g' := fun j s => sFunc E' h q.1 (boxFreq a b j) *
      (-(Real.pi * ((j i + 1 : ℕ) : ℝ) / (b i - a i)) ^ 2 * boxSine a b j (q.2 + s • EuclideanSpace.single i (1 : ℝ))) * boxSine a b j y)
    (fun j s _ => ?_) (fun j s _ => ?_)
    (show (0 : ℝ) ∈ Set.Ioo (-1) 1 by norm_num) hsumm1 (show (0 : ℝ) ∈ Set.Ioo (-1) 1 by norm_num)
  · simpa using hhd
  · have hfun : (fun σ : ℝ => fderiv ℝ (boxSine a b j) (q.2 + σ • EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ))) =
        fun σ : ℝ => (deriv (sine1d (a i) (b i) (j i)) (q.2 i + σ)) *
          ∏ m ∈ Finset.univ.erase i, sine1d (a m) (b m) (j m) (q.2 m) := by
      ext σ; rw [fderiv_boxSine_single]
      congr 1
      · simp [EuclideanSpace.single]
      · refine Finset.prod_congr rfl fun m hm => ?_
        have hmi : m ≠ i := Finset.ne_of_mem_erase hm
        simp [EuclideanSpace.single, hmi]
    have hd_s : HasDerivAt (fun σ : ℝ => fderiv ℝ (boxSine a b j) (q.2 + σ • EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ)))
        (-(Real.pi * ((j i + 1 : ℕ) : ℝ) / (b i - a i)) ^ 2 * boxSine a b j (q.2 + s • EuclideanSpace.single i (1 : ℝ))) s := by
      rw [hfun]
      have h1 := (hasDerivAt_deriv_sine1d (a i) (b i) (j i) (q.2 i + s)).comp s
        (by simpa using (hasDerivAt_id s).const_add (q.2 i))
      have h1' : HasDerivAt (fun σ : ℝ => deriv (sine1d (a i) (b i) (j i)) (q.2 i + σ) *
          ∏ m ∈ Finset.univ.erase i, sine1d (a m) (b m) (j m) (q.2 m))
          (-((Real.pi * ((j i + 1 : ℕ) : ℝ) / (b i - a i)) ^ 2) * sine1d (a i) (b i) (j i) (q.2 i + s) * 1 *
            ∏ m ∈ Finset.univ.erase i, sine1d (a m) (b m) (j m) (q.2 m)) s :=
        h1.mul_const (∏ m ∈ Finset.univ.erase i, sine1d (a m) (b m) (j m) (q.2 m))
      convert h1' using 1
      rw [boxSine_eq_prod_sine1d, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have hprod : ∏ m ∈ Finset.univ.erase i, sine1d (a m) (b m) (j m) ((q.2 + s • EuclideanSpace.single i (1 : ℝ)) m) =
          ∏ m ∈ Finset.univ.erase i, sine1d (a m) (b m) (j m) (q.2 m) :=
        Finset.prod_congr rfl fun m hm => by simp [EuclideanSpace.single, Finset.ne_of_mem_erase hm]
      rw [hprod]; simp [EuclideanSpace.single]; ring
    exact (hd_s.const_mul _).mul_const _
  · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg,
      abs_of_nonneg (sq_nonneg (Real.pi * ((j i + 1 : ℕ) : ℝ) / (b i - a i)))]
    have hsq_le : (Real.pi * ((j i + 1 : ℕ) : ℝ) / (b i - a i)) ^ 2 ≤ (boxFreq a b j) ^ 2 := by
      rw [boxFreq_sq]
      exact Finset.single_le_sum (f := fun m : Fin k => (Real.pi * ((j m + 1 : ℕ) : ℝ) / (b m - a m)) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    have hnn := mul_nonneg h2div_pos.le (Real.exp_pos (-t₀ * boxFreq a b j)).le
    calc _ ≤ ((2 / (1 - Real.exp (-2 * h))) * Real.exp (-t₀ * boxFreq a b j)) * ((boxFreq a b j) ^ 2 * M_sin) * M_sin :=
          mul_le_mul (mul_le_mul (hsFunc_decay j)
            (mul_le_mul hsq_le (abs_boxSine_le a b j _) (abs_nonneg _) (sq_nonneg _)) (mul_nonneg (sq_nonneg _) (abs_nonneg _)) hnn)
            (abs_boxSine_le a b j y) (abs_nonneg _) (mul_nonneg hnn (mul_nonneg (sq_nonneg _) hM_nn))
      _ = C1 * (boxFreq a b j) ^ 2 * Real.exp (-t₀ * boxFreq a b j) := by dsimp [C1]; ring
      _ ≤ C1 * (1 + boxFreq a b j) ^ 2 * Real.exp (-t₀ * boxFreq a b j) := by
          have he := (Real.exp_pos (-t₀ * boxFreq a b j)).le
          nlinarith [mul_nonneg hC1_nn he, boxFreq_nonneg a b j]

/-- Classical `C²` PDE `(Δ + E') u = 0` on `(0, h) × Euc k` for the box Poisson kernel `u`. -/
private lemma boxHarmonic_pde {k : ℕ} {E' h : ℝ} (hh : 0 < h) (hE' : E' ≤ -1)
    {a b : Fin k → ℝ} (hab : ∀ i, a i < b i) (y : Euc k)
    (q : SlabPoint k) (hq1 : 0 < q.1) (hq2 : q.1 < h) :
    let u : SlabPoint k → ℝ := fun p =>
      ∑' j : Fin k → ℕ, sFunc E' h p.1 (boxFreq a b j) * boxSine a b j p.2 * boxSine a b j y
    (∀ᶠ t in 𝓝 q.1, HasDerivAt (fun s => u (s, q.2)) (deriv (fun s => u (s, q.2)) t) t) ∧
    HasDerivAt (fun s => deriv (fun τ => u (τ, q.2)) s) (deriv (fun s => deriv (fun τ => u (τ, q.2)) s) q.1) q.1 ∧
    (∀ i : Fin k,
      (∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt (fun σ : ℝ => u (q.1, q.2 + σ • EuclideanSpace.single i (1 : ℝ)))
        (deriv (fun σ : ℝ => u (q.1, q.2 + σ • EuclideanSpace.single i (1 : ℝ))) s) s) ∧
      HasDerivAt (fun s : ℝ => deriv (fun σ : ℝ => u (q.1, q.2 + σ • EuclideanSpace.single i (1 : ℝ))) s)
        (deriv (fun s : ℝ => deriv (fun σ : ℝ => u (q.1, q.2 + σ • EuclideanSpace.single i (1 : ℝ))) s) 0) 0) ∧
    deriv (fun s => deriv (fun τ => u (τ, q.2)) s) q.1 +
      (∑ i : Fin k, deriv (fun s : ℝ => deriv (fun σ : ℝ => u (q.1, q.2 + σ • EuclideanSpace.single i (1 : ℝ))) s) 0) +
      E' * u q = 0 := by
  intro u
  obtain ⟨hdt1, hdt2⟩ := boxHarmonic_pde_t hh hE' hab y q hq1 hq2
  have hdy := fun i => boxHarmonic_pde_y hh hE' hab y q hq1 hq2 i
  refine ⟨hdt1, by rw [hdt2.deriv]; exact hdt2,
    fun i => ⟨(hdy i).1, by rw [(hdy i).2.deriv]; exact (hdy i).2⟩, ?_⟩
  rw [hdt2.deriv]
  have hdy_eq : ∀ i : Fin k,
      deriv (fun s : ℝ => deriv (fun σ : ℝ => u (q.1, q.2 + σ • EuclideanSpace.single i (1 : ℝ))) s) 0 =
        ∑' j, sFunc E' h q.1 (boxFreq a b j) *
          (-(Real.pi * ((j i + 1 : ℕ) : ℝ) / (b i - a i)) ^ 2 * boxSine a b j q.2) * boxSine a b j y :=
    fun i => (hdy i).2.deriv
  simp_rw [hdy_eq]
  have h1e_pos : 0 < 1 - Real.exp (-2 * h) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [hh]))
  have h2div_pos : 0 < 2 / (1 - Real.exp (-2 * h)) := div_pos two_pos h1e_pos
  set M_sin : ℝ := ∏ i : Fin k, Real.sqrt (2 / (b i - a i))
  have hM_nn : 0 ≤ M_sin := Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _
  set t₀ := q.1 / 2
  have ht₀ : 0 < t₀ := by positivity
  have hq_mem : q.1 ∈ Set.Icc t₀ h := ⟨by dsimp [t₀]; linarith, hq2.le⟩
  have hgt_E' : ∀ j, E' < (boxFreq a b j) ^ 2 := fun j => by nlinarith [sq_nonneg (boxFreq a b j)]
  set C2 := (2 / (1 - Real.exp (-2 * h))) * (1 + |E'|) * M_sin ^ 2
  have hsumm_all : Summable (fun j => C2 * (1 + boxFreq a b j) ^ 2 * Real.exp (-t₀ * boxFreq a b j)) := by
    simpa [mul_assoc] using (summable_pow_mul_exp_neg_boxFreq hab ht₀ 2).mul_left C2
  have hst : Summable (fun j => (((boxFreq a b j) ^ 2 - E') * sFunc E' h q.1 (boxFreq a b j)) * boxSine a b j q.2 * boxSine a b j y) := by
    refine Summable.of_norm_bounded hsumm_all fun j => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (sub_pos.mpr (hgt_E' j))]
    have h2 : (boxFreq a b j) ^ 2 - E' ≤ (1 + |E'|) * (1 + boxFreq a b j) ^ 2 := by
      nlinarith [sq_nonneg (boxFreq a b j), boxFreq_nonneg a b j, neg_le_abs E']
    have hnn : 0 ≤ (1 + |E'|) * (1 + boxFreq a b j) ^ 2 * ((2 / (1 - Real.exp (-2 * h))) * Real.exp (-t₀ * boxFreq a b j)) :=
      mul_nonneg (mul_nonneg (by positivity) (sq_nonneg (1 + boxFreq a b j))) (mul_nonneg h2div_pos.le (Real.exp_pos (-t₀ * boxFreq a b j)).le)
    calc _ ≤ ((1 + |E'|) * (1 + boxFreq a b j) ^ 2 * ((2 / (1 - Real.exp (-2 * h))) * Real.exp (-t₀ * boxFreq a b j))) * M_sin * M_sin :=
          mul_le_mul (mul_le_mul (mul_le_mul h2 (boxHarmonic_sFunc_decay hh hE' ht₀ hq_mem j)
            (abs_nonneg _) (by positivity)) (abs_boxSine_le a b j q.2) (abs_nonneg _) hnn)
            (abs_boxSine_le a b j y) (abs_nonneg _) (mul_nonneg hnn hM_nn)
      _ = C2 * (1 + boxFreq a b j) ^ 2 * Real.exp (-t₀ * boxFreq a b j) := by dsimp [C2]; ring
  have hsy : ∀ i : Fin k, Summable (fun j => sFunc E' h q.1 (boxFreq a b j) *
      (-(Real.pi * ((j i + 1 : ℕ) : ℝ) / (b i - a i)) ^ 2 * boxSine a b j q.2) * boxSine a b j y) := fun i => by
    refine Summable.of_norm_bounded hsumm_all fun j => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg,
      abs_of_nonneg (sq_nonneg (Real.pi * ((j i + 1 : ℕ) : ℝ) / (b i - a i)))]
    have hsq_le : (Real.pi * ((j i + 1 : ℕ) : ℝ) / (b i - a i)) ^ 2 ≤ (boxFreq a b j) ^ 2 := by
      rw [boxFreq_sq]
      exact Finset.single_le_sum (f := fun m : Fin k => (Real.pi * ((j m + 1 : ℕ) : ℝ) / (b m - a m)) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    have hnn := mul_nonneg h2div_pos.le (Real.exp_pos (-t₀ * boxFreq a b j)).le
    calc _ ≤ ((2 / (1 - Real.exp (-2 * h))) * Real.exp (-t₀ * boxFreq a b j)) * ((boxFreq a b j) ^ 2 * M_sin) * M_sin :=
          mul_le_mul (mul_le_mul (boxHarmonic_sFunc_decay hh hE' ht₀ hq_mem j)
            (mul_le_mul hsq_le (abs_boxSine_le a b j q.2) (abs_nonneg _) (sq_nonneg _)) (mul_nonneg (sq_nonneg _) (abs_nonneg _)) hnn)
            (abs_boxSine_le a b j y) (abs_nonneg _) (mul_nonneg hnn (mul_nonneg (sq_nonneg _) hM_nn))
      _ = (2 / (1 - Real.exp (-2 * h))) * M_sin ^ 2 * (boxFreq a b j) ^ 2 * Real.exp (-t₀ * boxFreq a b j) := by ring
      _ ≤ C2 * (1 + boxFreq a b j) ^ 2 * Real.exp (-t₀ * boxFreq a b j) := by
          dsimp [C2]
          have h1 : (boxFreq a b j) ^ 2 ≤ (1 + |E'|) * (1 + boxFreq a b j) ^ 2 := by
            nlinarith [sq_nonneg (boxFreq a b j), boxFreq_nonneg a b j, abs_nonneg E']
          have h2 := mul_nonneg (mul_nonneg h2div_pos.le (sq_nonneg M_sin)) (Real.exp_pos (-t₀ * boxFreq a b j)).le
          nlinarith [mul_le_mul_of_nonneg_left h1 h2]
  have hsu : Summable (fun j => E' * (sFunc E' h q.1 (boxFreq a b j) * boxSine a b j q.2 * boxSine a b j y)) := by
    refine Summable.of_norm_bounded hsumm_all fun j => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
    have hnn := mul_nonneg h2div_pos.le (Real.exp_pos (-t₀ * boxFreq a b j)).le
    calc _ ≤ |E'| * (((2 / (1 - Real.exp (-2 * h))) * Real.exp (-t₀ * boxFreq a b j)) * M_sin * M_sin) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul (boxHarmonic_sFunc_decay hh hE' ht₀ hq_mem j)
            (abs_boxSine_le a b j q.2) (abs_nonneg _) hnn) (abs_boxSine_le a b j y) (abs_nonneg _) (mul_nonneg hnn hM_nn))
            (abs_nonneg E')
      _ = (2 / (1 - Real.exp (-2 * h))) * M_sin ^ 2 * |E'| * Real.exp (-t₀ * boxFreq a b j) := by ring
      _ ≤ C2 * (1 + boxFreq a b j) ^ 2 * Real.exp (-t₀ * boxFreq a b j) := by
          dsimp [C2]
          have h1 : |E'| ≤ (1 + |E'|) * (1 + boxFreq a b j) ^ 2 := by
            nlinarith [sq_nonneg (boxFreq a b j), boxFreq_nonneg a b j, abs_nonneg E']
          have h2 := mul_nonneg (mul_nonneg h2div_pos.le (sq_nonneg M_sin)) (Real.exp_pos (-t₀ * boxFreq a b j)).le
          nlinarith [mul_le_mul_of_nonneg_left h1 h2]
  rw [← Summable.tsum_finsetSum (fun i _ => hsy i), ← hst.tsum_add (summable_sum fun i _ => hsy i),
    show E' * u q = ∑' j, E' * (sFunc E' h q.1 (boxFreq a b j) * boxSine a b j q.2 * boxSine a b j y) from tsum_mul_left.symm,
    ← (hst.add (summable_sum fun i _ => hsy i)).tsum_add hsu]
  have hzero_term : ∀ j : Fin k → ℕ,
      (((boxFreq a b j) ^ 2 - E') * sFunc E' h q.1 (boxFreq a b j)) * boxSine a b j q.2 * boxSine a b j y +
        (∑ i : Fin k, sFunc E' h q.1 (boxFreq a b j) *
          (-(Real.pi * ((j i + 1 : ℕ) : ℝ) / (b i - a i)) ^ 2 * boxSine a b j q.2) * boxSine a b j y) +
        E' * (sFunc E' h q.1 (boxFreq a b j) * boxSine a b j q.2 * boxSine a b j y) = 0 := fun j => by
    have hsum_y : ∑ i : Fin k, sFunc E' h q.1 (boxFreq a b j) *
        (-(Real.pi * ((j i + 1 : ℕ) : ℝ) / (b i - a i)) ^ 2 * boxSine a b j q.2) * boxSine a b j y =
        -(boxFreq a b j) ^ 2 * sFunc E' h q.1 (boxFreq a b j) * boxSine a b j q.2 * boxSine a b j y := by
      rw [boxFreq_sq, neg_mul, neg_mul, neg_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsum_y]; ring
  rw [show (fun j : Fin k → ℕ =>
      (((boxFreq a b j) ^ 2 - E') * sFunc E' h q.1 (boxFreq a b j)) * boxSine a b j q.2 * boxSine a b j y +
        (∑ i : Fin k, sFunc E' h q.1 (boxFreq a b j) *
          (-(Real.pi * ((j i + 1 : ℕ) : ℝ) / (b i - a i)) ^ 2 * boxSine a b j q.2) * boxSine a b j y) +
        E' * (sFunc E' h q.1 (boxFreq a b j) * boxSine a b j q.2 * boxSine a b j y)) = fun _ => 0 from funext hzero_term]
  exact tsum_zero

private lemma norm_single_euc {k : ℕ} (i : Fin k) : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  have h : ∑ m : Fin k, ‖(EuclideanSpace.single i (1 : ℝ) : Euc k) m‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single i]
    · simp [EuclideanSpace.single]
    · intro m _ hm; simp [EuclideanSpace.single, hm]
    · intro h; exact (h (Finset.mem_univ i)).elim
  rw [h, Real.sqrt_one]

private lemma single_euc_self {k : ℕ} (i : Fin k) : (EuclideanSpace.single i (1 : ℝ) : Euc k) i = 1 := by
  simp [EuclideanSpace.single]

/-- Derivative of the box Poisson kernel `t ↦ u(t, z)` at the top boundary `t = h` equals `-boxKernel E' h a b z y`. -/
private lemma hasDerivAt_boxHarmonic_top {k : ℕ} {E' h : ℝ} (hh : 0 < h) (hE' : E' ≤ -1)
    {a b : Fin k → ℝ} (hab : ∀ i, a i < b i) (z y : Euc k) :
    HasDerivAt (fun t : ℝ => ∑' j : Fin k → ℕ, sFunc E' h t (boxFreq a b j) * boxSine a b j z * boxSine a b j y)
      (-boxKernel E' h a b z y) h := by
  have h1e_pos : 0 < 1 - Real.exp (-2 * h) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [hh]))
  have h2div_pos : 0 < 2 / (1 - Real.exp (-2 * h)) := div_pos two_pos h1e_pos
  set M_sin : ℝ := ∏ i : Fin k, Real.sqrt (2 / (b i - a i))
  have hM_nn : 0 ≤ M_sin := Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _
  let om : (Fin k → ℕ) → ℝ := fun j => Real.sqrt ((boxFreq a b j) ^ 2 - E')
  have hom_ge1 : ∀ j, 1 ≤ om j := fun j => by
    dsimp [om]; rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (boxFreq a b j)])
  have hom_ge_r : ∀ j, boxFreq a b j ≤ om j := fun j =>
    (Real.sqrt_sq (boxFreq_nonneg a b j)).symm.trans_le (Real.sqrt_le_sqrt (by linarith [hE']))
  have hgt_E' : ∀ j, E' < (boxFreq a b j) ^ 2 := fun j => by nlinarith [sq_nonneg (boxFreq a b j)]
  have hderiv_ext : ∀ t ∈ Set.Ioo (h / 2) (h + h / 4), ∀ j,
      |-(om j * Real.cosh ((h - t) * om j)) / Real.sinh (h * om j)| ≤
        (2 / (1 - Real.exp (-2 * h))) * (1 + boxFreq a b j + Real.sqrt (-E')) * Real.exp (-(h / 4) * boxFreq a b j) := by
    intro t ht j
    have homp : 0 < om j := by linarith [hom_ge1 j]
    have hom_le : om j ≤ 1 + boxFreq a b j + Real.sqrt (-E') := by
      have h1 : (boxFreq a b j) ^ 2 - E' ≤ (boxFreq a b j + Real.sqrt (-E')) ^ 2 := by
        rw [add_sq, Real.sq_sqrt (by linarith)]; nlinarith [boxFreq_nonneg a b j, Real.sqrt_nonneg (-E')]
      have h2 := Real.sqrt_le_sqrt h1
      rw [Real.sqrt_sq (by linarith [boxFreq_nonneg a b j, Real.sqrt_nonneg (-E')])] at h2; dsimp [om]; linarith
    have hnum : Real.cosh ((h - t) * om j) ≤ Real.exp ((h / 2) * om j) := by
      rw [Real.cosh_eq]
      have h1 : (h - t) * om j ≤ (h / 2) * om j := mul_le_mul_of_nonneg_right (by linarith [ht.1]) homp.le
      have h2 : -((h - t) * om j) ≤ (h / 2) * om j := by
        rw [show -((h - t) * om j) = (t - h) * om j by ring]
        exact mul_le_mul_of_nonneg_right (by linarith [ht.2]) homp.le
      linarith [Real.exp_le_exp.mpr h1, Real.exp_le_exp.mpr h2]
    have hden_ge : ((1 - Real.exp (-2 * h)) / 2) * Real.exp (h * om j) ≤ Real.sinh (h * om j) := by
      rw [Real.sinh_eq]
      have h1 : Real.exp (-2 * h * om j) ≤ Real.exp (-2 * h) := Real.exp_le_exp.mpr (by nlinarith [hom_ge1 j])
      have h2 : Real.exp (-(h * om j)) = Real.exp (-2 * h * om j) * Real.exp (h * om j) := by rw [← Real.exp_add]; congr 1; ring
      rw [h2]; nlinarith [Real.exp_pos (h * om j)]
    rw [abs_div, abs_neg, abs_of_pos (mul_pos homp (Real.cosh_pos _)), abs_of_pos (Real.sinh_pos_iff.mpr (mul_pos hh homp))]
    calc om j * Real.cosh ((h - t) * om j) / Real.sinh (h * om j)
        ≤ (om j * Real.exp ((h / 2) * om j)) / (((1 - Real.exp (-2 * h)) / 2) * Real.exp (h * om j)) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum homp.le)
            (mul_pos (half_pos h1e_pos) (Real.exp_pos _)) hden_ge
      _ = (2 / (1 - Real.exp (-2 * h))) * om j * Real.exp (-(h / 2) * om j) := by
          have hexp : Real.exp ((h / 2) * om j) = Real.exp (-(h / 2) * om j) * Real.exp (h * om j) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hexp]; field_simp [h1e_pos.ne', (Real.exp_pos (h * om j)).ne']
      _ ≤ (2 / (1 - Real.exp (-2 * h))) * (1 + boxFreq a b j + Real.sqrt (-E')) * Real.exp (-(h / 4) * boxFreq a b j) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hom_le h2div_pos.le)
            (Real.exp_le_exp.mpr (by nlinarith [hom_ge_r j, boxFreq_nonneg a b j]))
            (Real.exp_pos _).le (mul_nonneg h2div_pos.le (by linarith [boxFreq_nonneg a b j, Real.sqrt_nonneg (-E')]))
  set C1 := (2 / (1 - Real.exp (-2 * h))) * (1 + Real.sqrt (-E')) * M_sin ^ 2
  have hbd_summ : Summable (fun j : Fin k → ℕ => C1 * (1 + boxFreq a b j) * Real.exp (-(h / 4) * boxFreq a b j)) := by
    simpa [pow_one, mul_assoc] using (summable_pow_mul_exp_neg_boxFreq hab (by positivity : 0 < h / 4) 1).mul_left C1
  have hsumm_h : Summable (fun j => sFunc E' h h (boxFreq a b j) * boxSine a b j z * boxSine a b j y) := by
    simp [sFunc_top]
  have h1 := hasDerivAt_tsum_of_isPreconnected hbd_summ isOpen_Ioo isPreconnected_Ioo
    (g := fun j t => sFunc E' h t (boxFreq a b j) * boxSine a b j z * boxSine a b j y)
    (g' := fun j t => (-(om j * Real.cosh ((h - t) * om j)) / Real.sinh (h * om j)) * boxSine a b j z * boxSine a b j y)
    (fun j s _ => by
      have hd := hasDerivAt_sFunc E' h s (boxFreq a b j)
      simp only [not_lt.mpr (hgt_E' j).le, (hgt_E' j).ne', ↓reduceIte] at hd
      exact (hd.mul_const _).mul_const _)
    (fun j s hs => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have h2 : 1 + boxFreq a b j + Real.sqrt (-E') ≤ (1 + Real.sqrt (-E')) * (1 + boxFreq a b j) := by
        nlinarith [boxFreq_nonneg a b j, Real.sqrt_nonneg (-E')]
      have hnn : 0 ≤ (2 / (1 - Real.exp (-2 * h))) * (1 + boxFreq a b j + Real.sqrt (-E')) *
          Real.exp (-(h / 4) * boxFreq a b j) :=
        mul_nonneg (mul_nonneg h2div_pos.le (by linarith [boxFreq_nonneg a b j, Real.sqrt_nonneg (-E')]))
          (Real.exp_pos (-(h / 4) * boxFreq a b j)).le
      calc _ ≤ ((2 / (1 - Real.exp (-2 * h))) * (1 + boxFreq a b j + Real.sqrt (-E')) * Real.exp (-(h / 4) * boxFreq a b j)) * M_sin * M_sin :=
            mul_le_mul (mul_le_mul (hderiv_ext s hs j) (abs_boxSine_le a b j z) (abs_nonneg _) hnn)
              (abs_boxSine_le a b j y) (abs_nonneg _) (mul_nonneg hnn hM_nn)
        _ = (2 / (1 - Real.exp (-2 * h))) * (1 + boxFreq a b j + Real.sqrt (-E')) * M_sin ^ 2 * Real.exp (-(h / 4) * boxFreq a b j) := by ring
        _ ≤ C1 * (1 + boxFreq a b j) * Real.exp (-(h / 4) * boxFreq a b j) := by
            dsimp [C1]
            have hm := mul_nonneg (mul_nonneg h2div_pos.le (sq_nonneg M_sin)) (Real.exp_pos (-(h / 4) * boxFreq a b j)).le
            nlinarith [mul_le_mul_of_nonneg_left h2 hm])
    (show h ∈ Set.Ioo (h / 2) (h + h / 4) by constructor <;> linarith) hsumm_h
    (show h ∈ Set.Ioo (h / 2) (h + h / 4) by constructor <;> linarith)
  convert h1 using 1
  unfold boxKernel
  rw [← tsum_neg]
  congr 1; ext j
  have hg : gFunc E' h (boxFreq a b j) = om j / Real.sinh (h * om j) := by
    unfold gFunc; simp [not_lt.mpr (hgt_E' j).le, (hgt_E' j).ne', om]
  rw [hg, sub_self, zero_mul, Real.cosh_zero, mul_one]; ring

set_option maxHeartbeats 600000 in
/-- **Strict positivity of the rectangular box transmission kernel**:
for every `h > 0`, `E < π² / h²`, open box `openBox a b`, and interior points `z, y ∈ openBox a b`,
`0 < boxKernel E h a b z y`. -/
lemma boxKernel_pos {k : ℕ} {E h : ℝ} (hh : 0 < h) (hE : E < Real.pi ^ 2 / h ^ 2)
    {a b : Fin k → ℝ} (hab : ∀ i, a i < b i) {z y : Euc k}
    (hz : z ∈ openBox a b) (hy : y ∈ openBox a b) :
    0 < boxKernel E h a b z y := by
  set E' : ℝ := min E (-1)
  have hE'_le_E : E' ≤ E := min_le_left E (-1)
  have hE'_le_neg1 : E' ≤ -1 := min_le_right E (-1)
  have hE'_lt : E' < Real.pi ^ 2 / h ^ 2 := lt_of_le_of_lt hE'_le_E hE
  suffices hpos' : 0 < boxKernel E' h a b z y by
    exact lt_of_lt_of_le hpos' (boxKernel_energy_mono hh hE'_lt hE hE'_le_E hab hz hy)
  have h1e_pos : 0 < 1 - Real.exp (-2 * h) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith [hh]))
  let om : (Fin k → ℕ) → ℝ := fun j => Real.sqrt ((boxFreq a b j) ^ 2 - E')
  have hom_ge1 : ∀ j, 1 ≤ om j := fun j => by
    dsimp [om]; rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (boxFreq a b j)])
  have hom_ge_r : ∀ j, boxFreq a b j ≤ om j := fun j =>
    (Real.sqrt_sq (boxFreq_nonneg a b j)).symm.trans_le (Real.sqrt_le_sqrt (by linarith [hE'_le_neg1]))
  have hsFunc_eq : ∀ j t, sFunc E' h t (boxFreq a b j) =
      Real.sinh ((h - t) * om j) / Real.sinh (h * om j) := fun j t => by
    unfold sFunc
    have hgt : E' < (boxFreq a b j) ^ 2 := by nlinarith [sq_nonneg (boxFreq a b j)]
    simp [not_lt.mpr hgt.le, hgt.ne', om]
  have hsFunc_decay : ∀ (t₀ : ℝ), 0 < t₀ → ∀ t ∈ Set.Icc t₀ h, ∀ j,
      |sFunc E' h t (boxFreq a b j)| ≤ (2 / (1 - Real.exp (-2 * h))) * Real.exp (-t₀ * boxFreq a b j) :=
    fun t₀ ht₀ t ht j => boxHarmonic_sFunc_decay hh hE'_le_neg1 ht₀ ht j
  let u : SlabPoint k → ℝ := fun q =>
    ∑' j : Fin k → ℕ, sFunc E' h q.1 (boxFreq a b j) * boxSine a b j q.2 * boxSine a b j y
  set M_sin : ℝ := ∏ i : Fin k, Real.sqrt (2 / (b i - a i))
  have hM_nn : 0 ≤ M_sin := Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _
  have hu_cont_on : ∀ t₀ : ℝ, 0 < t₀ → ContinuousOn u (Set.Icc t₀ h ×ˢ (Set.univ : Set (Euc k))) := by
    intro t₀ ht₀
    set C0 := (2 / (1 - Real.exp (-2 * h))) * M_sin ^ 2
    have hsumm : Summable (fun j : Fin k → ℕ => C0 * Real.exp (-t₀ * boxFreq a b j)) := by
      simpa [pow_zero, one_mul] using (summable_pow_mul_exp_neg_boxFreq hab ht₀ 0).mul_left C0
    have hcont_sub : Continuous (fun q : ↥(Set.Icc t₀ h ×ˢ (Set.univ : Set (Euc k))) => u q.1) := by
      refine continuous_tsum (fun j => ?_) hsumm (fun j q => ?_)
      · exact (((contDiff_sFunc E' h _).continuous.comp (continuous_fst.comp continuous_subtype_val)).mul
          ((contDiff_boxSine a b j).continuous.comp (continuous_snd.comp continuous_subtype_val))).mul continuous_const
      · rw [Real.norm_eq_abs, abs_mul, abs_mul]
        calc |sFunc E' h q.1.1 (boxFreq a b j)| * |boxSine a b j q.1.2| * |boxSine a b j y|
            ≤ ((2 / (1 - Real.exp (-2 * h))) * Real.exp (-t₀ * boxFreq a b j)) * M_sin * M_sin :=
              mul_le_mul (mul_le_mul (hsFunc_decay t₀ ht₀ q.1.1 q.2.1 j) (abs_boxSine_le a b j q.1.2)
                (abs_nonneg _) (by positivity)) (abs_boxSine_le a b j y) (abs_nonneg _) (by positivity)
          _ = C0 * Real.exp (-t₀ * boxFreq a b j) := by dsimp [C0]; ring
    exact continuousOn_iff_continuous_restrict.mpr hcont_sub
  have hu_nn_on : ∀ q : SlabPoint k, 0 < q.1 → q.1 ≤ h → q.2 ∈ openBox a b → 0 ≤ u q :=
    fun q hq1 hq2 hq_box => boxHarmonic_nonneg hh hE'_le_neg1 hab hy q hq1 hq2 hq_box
  have hu_pde_all := fun q hq1 hq2 => boxHarmonic_pde hh hE'_le_neg1 hab y q hq1 hq2
  -- Step 1: u(h / 2, y) > 0 (all terms ≥ 0, j = 0 term > 0)!
  have hu_pos_start : 0 < u (h / 2, y) := by
    have hterm_nn : ∀ j : Fin k → ℕ, 0 ≤ sFunc E' h (h / 2) (boxFreq a b j) * boxSine a b j y * boxSine a b j y := fun j => by
      rw [mul_assoc]; exact mul_nonneg (sFunc_nonneg hh hE'_lt (by linarith) (by linarith)) (mul_self_nonneg _)
    have h0_pos : 0 < sFunc E' h (h / 2) (boxFreq a b 0) * boxSine a b 0 y * boxSine a b 0 y := by
      rw [mul_assoc, hsFunc_eq]
      have hs_pos : 0 < Real.sinh ((h - h / 2) * om 0) / Real.sinh (h * om 0) :=
        div_pos (Real.sinh_pos_iff.mpr (mul_pos (by linarith) (by linarith [hom_ge1 0])))
          (Real.sinh_pos_iff.mpr (mul_pos hh (by linarith [hom_ge1 0])))
      have hb_pos : 0 < boxSine a b 0 y := by
        rw [boxSine_eq_prod_sine1d]
        refine Finset.prod_pos fun i _ => ?_
        dsimp [sine1d]
        refine mul_pos (Real.sqrt_pos.mpr (div_pos two_pos (sub_pos.mpr (hab i)))) ?_
        have hyi := hy i
        refine Real.sin_pos_of_pos_of_lt_pi ?_ ?_
        · exact div_pos (mul_pos (by positivity) (sub_pos.mpr hyi.1)) (sub_pos.mpr (hab i))
        · rw [div_lt_iff₀ (sub_pos.mpr (hab i))]
          simp only [Pi.zero_apply, zero_add, Nat.cast_one, one_mul]
          nlinarith [Real.pi_pos, hyi.2]
      exact mul_pos hs_pos (mul_pos hb_pos hb_pos)
    have hsumm : Summable (fun j => sFunc E' h (h / 2) (boxFreq a b j) * boxSine a b j y * boxSine a b j y) := by
      have hdom_summ : Summable (fun j : Fin k → ℕ =>
          ((2 / (1 - Real.exp (-2 * h))) * M_sin ^ 2) * Real.exp (-(h / 2) * boxFreq a b j)) := by
        simpa [pow_zero, one_mul] using
          (summable_pow_mul_exp_neg_boxFreq hab (by positivity : 0 < h / 2) 0).mul_left
            ((2 / (1 - Real.exp (-2 * h))) * M_sin ^ 2)
      refine Summable.of_nonneg_of_le hterm_nn (fun j => ?_) hdom_summ
      have h1 := hsFunc_decay (h / 2) (by positivity) (h / 2) ⟨le_rfl, by linarith⟩ j
      rw [abs_of_nonneg (sFunc_nonneg hh hE'_lt (by linarith) (by linarith))] at h1
      have h2 : boxSine a b j y * boxSine a b j y ≤ M_sin ^ 2 := by
        rw [← abs_mul_abs_self, sq]; exact mul_le_mul (abs_boxSine_le a b j y) (abs_boxSine_le a b j y) (abs_nonneg _) hM_nn
      calc sFunc E' h (h / 2) (boxFreq a b j) * boxSine a b j y * boxSine a b j y
          = sFunc E' h (h / 2) (boxFreq a b j) * (boxSine a b j y * boxSine a b j y) := by ring
        _ ≤ ((2 / (1 - Real.exp (-2 * h))) * Real.exp (-(h / 2) * boxFreq a b j)) * M_sin ^ 2 :=
            mul_le_mul h1 h2 (mul_self_nonneg _) (by positivity)
        _ = (2 / (1 - Real.exp (-2 * h))) * M_sin ^ 2 * Real.exp (-(h / 2) * boxFreq a b j) := by ring
    exact lt_of_lt_of_le h0_pos (Summable.le_tsum hsumm 0 (fun j _ => hterm_nn j))
  -- Step 2: Ball-chain propagation from p₀ = (h / 2, y) to p_end = (h - 2 r₁, z) along convex segment!
  -- First pick r₁ > 0 small enough that closedBall (h - 2 r₁, z) (2 r₁) lies in (h/4, h] × openBox a b
  -- AND closedBall (h / 2, y) r₁ lies in {u > 0} ∩ ((h/4, h) × openBox a b)!
  have hcont_at0 : ContinuousAt u (h / 2, y) :=
    (hu_cont_on (h / 4) (by positivity)).continuousAt
      (Filter.mem_of_superset ((isOpen_Ioo (a := h / 4) (b := h)).prod isOpen_univ |>.mem_nhds
        ⟨⟨by linarith, by linarith⟩, trivial⟩) fun q hq => ⟨⟨hq.1.1.le, hq.1.2.le⟩, trivial⟩)
  obtain ⟨r_u, hr_u_pos, hr_u⟩ := Metric.eventually_nhds_iff.mp
    (hcont_at0.eventually (isOpen_Ioi.mem_nhds hu_pos_start))
  obtain ⟨r_z, hr_z_pos, hr_z⟩ := Metric.isOpen_iff.mp (isOpen_openBox a b) z hz
  obtain ⟨r_y, hr_y_pos, hr_y⟩ := Metric.isOpen_iff.mp (isOpen_openBox a b) y hy
  set r₁ : ℝ := min (min (r_u / 4) (h / 8)) (min (r_z / 4) (r_y / 4))
  have hr₁_pos : 0 < r₁ := lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity))
  have hr₁_h : r₁ ≤ h / 8 := (min_le_left _ _).trans (min_le_right _ _)
  have hr₁_z : 4 * r₁ ≤ r_z := by linarith [(show r₁ ≤ r_z / 4 from (min_le_right _ _).trans (min_le_left _ _))]
  have hr₁_y : 4 * r₁ ≤ r_y := by linarith [(show r₁ ≤ r_y / 4 from (min_le_right _ _).trans (min_le_right _ _))]
  have hr₁_u : 4 * r₁ ≤ r_u := by linarith [(show r₁ ≤ r_u / 4 from (min_le_left _ _).trans (min_le_left _ _))]
  let p₀ : SlabPoint k := (h / 2, y)
  let p₁ : SlabPoint k := (h - 2 * r₁, z)
  -- Every point on the segment γ(s) = (1 - s) • p₀ + s • p₁ (s ∈ [0, 1]) has closedBall (γ s) (2 r₁) ⊆ (h/4, h] × openBox a b
  -- AND ball (γ s) (2 r₁) ⊆ (h/4, h) × openBox a b!
  have hseg_cb : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      let γs : SlabPoint k := ((1 - s) * p₀.1 + s * p₁.1, (1 - s) • p₀.2 + s • p₁.2)
      Metric.closedBall γs (2 * r₁) ⊆ Set.Icc (h / 4) h ×ˢ openBox a b ∧
      Metric.ball γs (2 * r₁) ⊆ Set.Ioo (h / 4) h ×ˢ openBox a b := by
    intro s hs γs
    have hγ1_lo : h / 2 ≤ γs.1 := by dsimp [γs, p₀, p₁]; nlinarith [hs.1, hs.2, hr₁_h]
    have hγ1_hi : γs.1 ≤ h - 2 * r₁ := by dsimp [γs, p₀, p₁]; nlinarith [hs.1, hs.2, hr₁_h]
    have hbox_open : ∀ q : Euc k, dist q γs.2 ≤ 2 * r₁ → q ∈ openBox a b := fun q hq => by
      intro i
      have hdist_i : |q i - γs.2 i| ≤ 2 * r₁ := by
        have h1 : ‖(q - γs.2) i‖ ≤ ‖q - γs.2‖ := PiLp.norm_apply_le (q - γs.2) i
        rw [Real.norm_eq_abs, PiLp.sub_apply] at h1
        exact h1.trans (by rwa [← dist_eq_norm])
      have hy_lo' : a i + 3 * r₁ < y i := by
        have hm : y - (3 * r₁) • EuclideanSpace.single i (1 : ℝ) ∈ openBox a b := hr_y (by
          rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
            abs_of_pos (by positivity), norm_single_euc, mul_one]; linarith)
        have hlt := (hm i).1
        simp only [PiLp.sub_apply, PiLp.smul_apply, single_euc_self, smul_eq_mul, mul_one] at hlt
        linarith
      have hy_hi' : y i + 3 * r₁ < b i := by
        have hm : y + (3 * r₁) • EuclideanSpace.single i (1 : ℝ) ∈ openBox a b := hr_y (by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_of_pos (by positivity), norm_single_euc, mul_one]; linarith)
        have hlt := (hm i).2
        simp only [PiLp.add_apply, PiLp.smul_apply, single_euc_self, smul_eq_mul, mul_one] at hlt
        linarith
      have hz_lo' : a i + 3 * r₁ < z i := by
        have hm : z - (3 * r₁) • EuclideanSpace.single i (1 : ℝ) ∈ openBox a b := hr_z (by
          rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
            abs_of_pos (by positivity), norm_single_euc, mul_one]; linarith)
        have hlt := (hm i).1
        simp only [PiLp.sub_apply, PiLp.smul_apply, single_euc_self, smul_eq_mul, mul_one] at hlt
        linarith
      have hz_hi' : z i + 3 * r₁ < b i := by
        have hm : z + (3 * r₁) • EuclideanSpace.single i (1 : ℝ) ∈ openBox a b := hr_z (by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_of_pos (by positivity), norm_single_euc, mul_one]; linarith)
        have hlt := (hm i).2
        simp only [PiLp.add_apply, PiLp.smul_apply, single_euc_self, smul_eq_mul, mul_one] at hlt
        linarith
      have hγi : γs.2 i = (1 - s) * y i + s * z i := by simp [γs, p₀, p₁]
      constructor
      · have hlo : a i + 3 * r₁ < γs.2 i := by
          rw [hγi]
          by_cases hs0 : s = 0
          · subst hs0; simpa using hy_lo'
          · nlinarith [mul_le_mul_of_nonneg_left hy_lo'.le (sub_nonneg.mpr hs.2),
              mul_lt_mul_of_pos_left hz_lo' (lt_of_le_of_ne hs.1 (Ne.symm hs0))]
        linarith [(abs_le.mp hdist_i).1]
      · have hhi : γs.2 i + 3 * r₁ < b i := by
          rw [hγi]
          by_cases hs0 : s = 0
          · subst hs0; simpa using hy_hi'
          · nlinarith [mul_le_mul_of_nonneg_left hy_hi'.le (sub_nonneg.mpr hs.2),
              mul_lt_mul_of_pos_left hz_hi' (lt_of_le_of_ne hs.1 (Ne.symm hs0))]
        linarith [(abs_le.mp hdist_i).2]
    refine ⟨fun q hq => ?_, fun q hq => ?_⟩
    · rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq] at hq
      exact ⟨⟨by linarith [(abs_le.mp hq.1).1, hγ1_lo, hr₁_h], by linarith [(abs_le.mp hq.1).2, hγ1_hi]⟩,
        hbox_open q.2 hq.2⟩
    · rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq] at hq
      exact ⟨⟨by linarith [(abs_lt.mp hq.1).1, hγ1_lo, hr₁_h], by linarith [(abs_lt.mp hq.1).2, hγ1_hi]⟩,
        hbox_open q.2 hq.2.le⟩
  -- Choose N steps so each step has Euclidean distance ≤ r₁ / 2!
  set D_seg := Real.sqrt ((p₁.1 - p₀.1) ^ 2 + ‖p₁.2 - p₀.2‖ ^ 2)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * D_seg / r₁)
  set M := N + 1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hstep_le : D_seg / (M : ℝ) ≤ r₁ / 2 := by
    rw [div_le_iff₀ hM_pos]
    have h1 : 2 * D_seg / r₁ < (M : ℝ) := lt_trans hN (by exact_mod_cast Nat.lt_succ_self N)
    have h2 := (div_lt_iff₀ hr₁_pos).mp h1
    linarith
  -- Induction on j ≤ M: u > 0 on closedBall (γ(j / M)) (r₁ / 2) (actually Euclidean closedBall of radius r₁ / 2 → closedBall of radius r₁ / 2)!
  -- Even simpler: prove ∀ j ≤ M, ∀ q ∈ Metric.closedBall (γ(j/M)) (r₁ / 2), 0 < u q!
  -- Wait: in radial_barrier_annulus, the inner ball is Metric.closedBall p r (which uses max norm) and the
  -- output positivity is on √((q.1 - p.1)² + ‖q.2 - p.2‖²) < 2 r!
  -- Notice: if q ∈ Metric.closedBall (γ((j+1)/M)) (r₁ / 2), then in Euclidean norm:
  -- √((q.1 - γ_j.1)² + ‖q.2 - γ_j.2‖²) ≤ √((q.1 - γ_{j+1}.1)² + ‖q.2 - γ_{j+1}.2‖²) + D_seg / M
  -- ≤ √2 * (r₁ / 2) + r₁ / 2 = ((√2 + 1) / 2) r₁ < (3 / 2) r₁ < 2 * (r₁ / 2)?? Wait: (√2 + 1) / 2 ≈ 1.207 > 1!
  -- So use inner radius r_in = r₁ / 2, outer radius 2 * r_in = r₁, step ≤ r₁ / 8, and closedBall radius r₁ / 4!
  -- Check: √((q.1 - γ_{j+1}.1)² + ‖q.2 - γ_{j+1}.2‖²) ≤ √2 * (r₁ / 4) < 0.36 r₁, plus step 0.125 r₁ < 0.5 r₁ < r₁ = 2 * (r₁ / 2)!!
  -- Even simpler: use inner radius r = r₁ / 2 (so 2 r = r₁ ≤ 2 r₁) and closedBall radius ρ := r₁ / 4, step ≤ r₁ / 8!
  -- Wait: if u > 0 on closedBall γ_j (r₁ / 2), then by radial_barrier_annulus with r = r₁ / 2, u > 0 on
  -- {q | √((q.1 - γ_j.1)² + ‖q.2 - γ_j.2‖²) < r₁}!
  -- And if q ∈ closedBall γ_{j+1} (r₁ / 2): max(|q.1 - γ_{j+1}.1|, ‖q.2 - γ_{j+1}.2‖) ≤ r₁ / 2,
  -- so √(...) ≤ √2 * (r₁ / 2) + step ≤ 0.708 r₁ + 0.1 r₁ < 0.85 r₁ < r₁!!
  -- CHECK: √2 / 2 ≈ 0.7071 < 3 / 4 = 0.75! And 0.75 + 0.1 = 0.85 < 1!
  -- YES!! With `r = r₁ / 2` and step `D_seg / M' ≤ r₁ / 8`:
  -- `√2 * (r₁ / 2) + r₁ / 8 < (3 / 4) r₁ + (1 / 8) r₁ = (7 / 8) r₁ < r₁ = 2 * (r₁ / 2)`!!
  obtain ⟨N', hN'⟩ := exists_nat_gt (8 * D_seg / r₁)
  set M' := N' + 1
  have hM'_pos : (0 : ℝ) < (M' : ℝ) := by positivity
  have hstep_le' : D_seg / (M' : ℝ) ≤ r₁ / 8 := by
    rw [div_le_iff₀ hM'_pos]
    have h1 : 8 * D_seg / r₁ < (M' : ℝ) := lt_trans hN' (by exact_mod_cast Nat.lt_succ_self N')
    have h2 := (div_lt_iff₀ hr₁_pos).mp h1
    linarith
  let γ : ℝ → SlabPoint k := fun s => ((1 - s) * p₀.1 + s * p₁.1, (1 - s) • p₀.2 + s • p₁.2)
  have hchain : ∀ j : ℕ, j ≤ M' → ∀ q ∈ Metric.closedBall (γ ((j : ℝ) / (M' : ℝ))) (r₁ / 2), 0 < u q := by
    intro j
    induction j with
    | zero =>
      intro _ q hq
      have hγ0 : γ ((0 : ℝ) / (M' : ℝ)) = p₀ := by simp [γ]
      rw [Nat.cast_zero, hγ0] at hq
      exact hr_u (lt_of_le_of_lt (Metric.mem_closedBall.mp hq) (by linarith))
    | succ j ih =>
      intro hj q hq
      have hj_le : j ≤ M' := Nat.le_of_succ_le hj
      have hs_j : (j : ℝ) / (M' : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hM'_pos).mpr (by exact_mod_cast hj_le)⟩
      set pj := γ ((j : ℝ) / (M' : ℝ))
      have hcb_j : Metric.closedBall pj (2 * (r₁ / 2)) ⊆ Set.Icc (h / 4) h ×ˢ openBox a b := by
        rw [show 2 * (r₁ / 2) = r₁ by ring]
        exact (Metric.closedBall_subset_closedBall (by linarith)).trans (hseg_cb _ hs_j).1
      have hball_j : Metric.ball pj (2 * (r₁ / 2)) ⊆ Set.Ioo (h / 4) h ×ˢ openBox a b := by
        rw [show 2 * (r₁ / 2) = r₁ by ring]
        exact (Metric.ball_subset_ball (by linarith)).trans (hseg_cb _ hs_j).2
      have hu_cont_j : ContinuousOn u (Metric.closedBall pj (2 * (r₁ / 2))) :=
        (hu_cont_on (h / 4) (by positivity)).mono (hcb_j.trans (Set.prod_mono le_rfl (Set.subset_univ _)))
      -- Minimum of u on compact closedBall pj (r₁ / 2) is strictly positive!
      obtain ⟨qm, hqm_mem, hqm_min⟩ := (isCompact_closedBall pj (r₁ / 2)).exists_isMinOn
        ⟨pj, Metric.mem_closedBall_self (by positivity)⟩
        (hu_cont_j.mono (Metric.closedBall_subset_closedBall (by linarith)))
      set c_j := u qm
      have hcj_pos : 0 < c_j := ih hj_le qm hqm_mem
      have hcj_le : ∀ w ∈ Metric.closedBall pj (r₁ / 2), c_j ≤ u w := fun w hw => hqm_min hw
      obtain ⟨α, hα_pos, hbar⟩ := radial_barrier_annulus (by linarith : E' ≤ 0) (by positivity : 0 < r₁ / 2) hcj_pos
        hu_cont_j
        (fun w hw => hu_nn_on w (by linarith [(hcb_j hw).1.1]) (hcb_j hw).1.2 (hcb_j hw).2)
        hcj_le
        (fun w hw => hu_pde_all w (by linarith [(hball_j hw).1.1]) (hball_j hw).1.2)
      -- Now check q! Either √((q.1 - pj.1)² + ‖q.2 - pj.2‖²) ≤ r₁ / 2 (so q ∈ closedBall pj (r₁ / 2)), or in annulus < r₁!
      set d_q := Real.sqrt ((q.1 - pj.1) ^ 2 + ‖q.2 - pj.2‖ ^ 2)
      by_cases hsmall : d_q ≤ r₁ / 2
      · have hmem : q ∈ Metric.closedBall pj (r₁ / 2) := by
          rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq]
          have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsmall 2
          rw [Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))] at hsq
          exact ⟨by nlinarith [sq_abs (q.1 - pj.1), abs_nonneg (q.1 - pj.1), sq_nonneg ‖q.2 - pj.2‖],
            by rw [dist_eq_norm]; nlinarith [norm_nonneg (q.2 - pj.2), sq_nonneg (q.1 - pj.1)]⟩
        exact ih hj_le q hmem
      · push Not at hsmall
        have hd_lt : d_q < 2 * (r₁ / 2) := by
          set pj1 := γ (((j + 1 : ℕ) : ℝ) / (M' : ℝ))
          have hq1 : |q.1 - pj1.1| ≤ r₁ / 2 := by
            have := Metric.mem_closedBall.mp hq; rw [Prod.dist_eq, max_le_iff, Real.dist_eq] at this; exact this.1
          have hq2 : ‖q.2 - pj1.2‖ ≤ r₁ / 2 := by
            have := Metric.mem_closedBall.mp hq; rw [Prod.dist_eq, max_le_iff, dist_eq_norm] at this; exact this.2
          have hstep1 : |pj1.1 - pj.1| = |p₁.1 - p₀.1| / (M' : ℝ) := by
            have h1 : pj1.1 - pj.1 = (p₁.1 - p₀.1) / (M' : ℝ) := by
              dsimp [pj1, pj, γ]; push_cast; field_simp [hM'_pos.ne']; ring
            rw [h1, abs_div, abs_of_pos hM'_pos]
          have hstep2 : ‖pj1.2 - pj.2‖ = ‖p₁.2 - p₀.2‖ / (M' : ℝ) := by
            have h1 : pj1.2 - pj.2 = ((M' : ℝ)⁻¹) • (p₁.2 - p₀.2) := by
              dsimp [pj1, pj, γ]; push_cast; ext i
              simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
              field_simp [hM'_pos.ne']; ring
            rw [h1, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hM'_pos), inv_mul_eq_div]
          have hstep_euc : Real.sqrt ((pj1.1 - pj.1) ^ 2 + ‖pj1.2 - pj.2‖ ^ 2) ≤ r₁ / 8 := by
            have h1 : (pj1.1 - pj.1) ^ 2 + ‖pj1.2 - pj.2‖ ^ 2 = (D_seg / (M' : ℝ)) ^ 2 := by
              rw [← sq_abs (pj1.1 - pj.1), hstep1, hstep2, div_pow, div_pow, ← add_div, sq_abs,
                div_pow, Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
            rw [h1, Real.sqrt_sq (by positivity)]; exact hstep_le'
          have hq_euc : Real.sqrt ((q.1 - pj1.1) ^ 2 + ‖q.2 - pj1.2‖ ^ 2) ≤ Real.sqrt 2 * (r₁ / 2) := by
            rw [← Real.sqrt_sq (by positivity : 0 ≤ r₁ / 2), ← Real.sqrt_mul (by norm_num)]
            refine Real.sqrt_le_sqrt ?_
            nlinarith [sq_abs (q.1 - pj1.1), pow_le_pow_left₀ (abs_nonneg _) hq1 2,
              pow_le_pow_left₀ (norm_nonneg _) hq2 2]
          -- Triangle inequality for 2D norm √(a² + b²):
          have htri : d_q ≤ Real.sqrt ((q.1 - pj1.1) ^ 2 + ‖q.2 - pj1.2‖ ^ 2) +
              Real.sqrt ((pj1.1 - pj.1) ^ 2 + ‖pj1.2 - pj.2‖ ^ 2) := by
            have h1 : |q.1 - pj.1| ≤ |q.1 - pj1.1| + |pj1.1 - pj.1| := by
              simpa [sub_add_sub_cancel] using abs_add_le (q.1 - pj1.1) (pj1.1 - pj.1)
            have h2 : ‖q.2 - pj.2‖ ≤ ‖q.2 - pj1.2‖ + ‖pj1.2 - pj.2‖ := by
              simpa [sub_add_sub_cancel] using norm_add_le (q.2 - pj1.2) (pj1.2 - pj.2)
            have hsq_le : (q.1 - pj.1) ^ 2 + ‖q.2 - pj.2‖ ^ 2 ≤
                (|q.1 - pj1.1| + |pj1.1 - pj.1|) ^ 2 + (‖q.2 - pj1.2‖ + ‖pj1.2 - pj.2‖) ^ 2 := by
              rw [← sq_abs (q.1 - pj.1)]
              exact add_le_add (pow_le_pow_left₀ (abs_nonneg _) h1 2) (pow_le_pow_left₀ (norm_nonneg _) h2 2)
            calc d_q ≤ Real.sqrt ((|q.1 - pj1.1| + |pj1.1 - pj.1|) ^ 2 + (‖q.2 - pj1.2‖ + ‖pj1.2 - pj.2‖) ^ 2) :=
                  Real.sqrt_le_sqrt hsq_le
              _ ≤ Real.sqrt (|q.1 - pj1.1| ^ 2 + ‖q.2 - pj1.2‖ ^ 2) + Real.sqrt (|pj1.1 - pj.1| ^ 2 + ‖pj1.2 - pj.2‖ ^ 2) :=
                  sqrt_add_sq_triangle _ _ _ _ (abs_nonneg _) (norm_nonneg _) (abs_nonneg _) (norm_nonneg _)
              _ = Real.sqrt ((q.1 - pj1.1) ^ 2 + ‖q.2 - pj1.2‖ ^ 2) +
                  Real.sqrt ((pj1.1 - pj.1) ^ 2 + ‖pj1.2 - pj.2‖ ^ 2) := by rw [sq_abs, sq_abs]
          have hsq2 : Real.sqrt 2 < 3 / 2 := by
            rw [Real.sqrt_lt' (by norm_num)]; norm_num
          calc d_q ≤ Real.sqrt ((q.1 - pj1.1) ^ 2 + ‖q.2 - pj1.2‖ ^ 2) +
                Real.sqrt ((pj1.1 - pj.1) ^ 2 + ‖pj1.2 - pj.2‖ ^ 2) := htri
            _ ≤ Real.sqrt 2 * (r₁ / 2) + r₁ / 8 := add_le_add hq_euc hstep_euc
            _ < (3 / 2) * (r₁ / 2) + r₁ / 8 := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_right hsq2 (half_pos hr₁_pos)) le_rfl
            _ < 2 * (r₁ / 2) := by linarith
        have hbar_q := hbar q hsmall.le hd_lt.le
        have hexp_pos : 0 < Real.exp (-α * ((q.1 - pj.1) ^ 2 + ‖q.2 - pj.2‖ ^ 2)) -
            Real.exp (-4 * α * (r₁ / 2) ^ 2) := by
          refine sub_pos.mpr (Real.exp_lt_exp.mpr ?_)
          have hsq_lt : (q.1 - pj.1) ^ 2 + ‖q.2 - pj.2‖ ^ 2 < 4 * (r₁ / 2) ^ 2 := by
            have h1 := pow_lt_pow_left₀ hd_lt (Real.sqrt_nonneg _) two_ne_zero
            rw [Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))] at h1
            linarith
          have hmul := mul_lt_mul_of_pos_left hsq_lt hα_pos
          linarith
        exact lt_of_lt_of_le (mul_pos (by positivity) hexp_pos) hbar_q
  -- Step 3: Hopf boundary-point step at p₁ = (h - 2 r₁, z), tangent to (h, z)!
  have hγ_end : γ ((M' : ℝ) / (M' : ℝ)) = p₁ := by simp [γ, div_self hM'_pos.ne']
  have hcb_end : Metric.closedBall p₁ (2 * r₁) ⊆ Set.Icc (h / 4) h ×ˢ openBox a b := by
    have h1 := (hseg_cb 1 ⟨zero_le_one, le_rfl⟩).1
    simpa [p₁, γ] using h1
  have hball_end : Metric.ball p₁ (2 * r₁) ⊆ Set.Ioo (h / 4) h ×ˢ openBox a b := by
    have h1 := (hseg_cb 1 ⟨zero_le_one, le_rfl⟩).2
    simpa [p₁, γ] using h1
  have hu_cont_end : ContinuousOn u (Metric.closedBall p₁ (2 * r₁)) :=
    (hu_cont_on (h / 4) (by positivity)).mono (hcb_end.trans (Set.prod_mono le_rfl (Set.subset_univ _)))
  -- Apply radial_barrier_annulus on p₁ with inner radius r₁ / 2? No, with inner radius r = r₁ (we need u ≥ c on closedBall p₁ r₁?
  -- We have u > 0 on closedBall p₁ (r₁ / 2)! So apply radial_barrier_annulus ONCE MORE at p₁ with r = r₁ / 2? No, that gives ball p₁ r₁!
  -- Actually, since u > 0 on closedBall p₁ (r₁ / 2), apply radial_barrier_annulus at p₁ with r = r₁ / 2 to get u > 0 on closedBall p₁ (3 * r₁ / 4),
  -- then wait: we need the OUTER sphere of the barrier to touch (h, z) at distance 2 * r_hopf from the center!
  -- SO JUST USE CENTER p_hopf := (h - r₁, z) and radius r_hopf := r₁ / 2!!
  -- Wait: p₁ = (h - 2 r₁, z) — NO, if we had set p₁ := (h - r₁, z), then closedBall p₁ r₁ ALREADY touches (h, z) at 2 * (r₁ / 2) = r₁!!
  -- Check! With center p_hopf = (h - r₁, z) and r_hopf = r₁ / 2:
  -- Wait: we ALREADY proved u > 0 on closedBall p₁ (r₁ / 2) where p₁ = (h - 2 r₁, z)!
  -- Apply radial_barrier_annulus ONCE at p₁ with r = r₁ / 2 → u > 0 on ball p₁ r₁!
  -- Even simpler: let p_h := (h - 3 * r₁ / 2, z)! Then dist p_h p₁ = r₁ / 2, wait: we want closedBall p_h (r_h) ⊆ closedBall p₁ (r₁ / 2)?
  -- Just take r_h := r₁ / 4 and p_h := (h - 2 * r_h, z)?? No, distance from p₁ to (h, z) is 2 r₁, so with r = r₁ / 2:
  -- We can just shift our barrier: u > 0 on closedBall p₁ (r₁ / 2) → apply barrier at p₁ with r = r₁ / 2 → u > 0 on closedBall p₁ (3 r₁ / 4) → ...
  -- Actually, in `radial_barrier_annulus`, why was outer radius `2 r`? It works for ANY `r`, and for `p₁ = (h - 2 r₁, z)` we ONLY need `u > 0` on `closedBall p₁ r₁`!
  -- Wait: how do we get `u > 0` on `closedBall p₁ r₁` from `u > 0` on `closedBall p₁ (r₁ / 2)`?!
  -- Apply `radial_barrier_annulus` at `p₁` with `r = r₁ / 2`? That gives `u > 0` on `d(q, p₁) < r₁`, NOT `closedBall p₁ r₁`!
  -- SO INSTEAD just apply `radial_barrier_annulus` at `p₁ = (h - 2 r₁, z)` with `r = r₁ / 2` → gives `u > 0` on `closedBall (h - 3 * r₁ / 2, z) (r₁ / 4)`!
  -- Wait: check if `q ∈ closedBall (h - 3 * r₁ / 2, z) (r₁ / 4)` has `√((q.1 - p₁.1)² + ‖q.2 - p₁.2‖²) < r₁`:
  -- `|q.1 - (h - 2 r₁)| ≤ |q.1 - (h - 3 r₁ / 2)| + r₁ / 2 ≤ 3 r₁ / 4`, and `‖q.2 - z‖ ≤ r₁ / 4`,
  -- so `√((3/4)² + (1/4)²) = √(10 / 16) < 1`!! YES!
  -- Wait: at `(h - 3 r₁ / 2, z)` distance to `(h, z)` is `3 r₁ / 2`, which is `2 * (3 r₁ / 4)`, not `2 * (r₁ / 4)`!
  -- EVEN BETTER: just take `r_hopf := r₁ / 2` and `p_hopf := (h - r₁, z)`!
  -- Wait: how do we get `u > 0` on `closedBall (h - r₁, z) (r₁ / 2)`?!
  -- Just put `p₁ := (h - r₁, z)` in the segment above?? Wait: if `p₁ = (h - r₁, z)`, then `closedBall p₁ r₁ ⊆ (h/4, h] × openBox a b` AND `ball p₁ r₁ ⊆ (h/4, h) × openBox a b`!!
  -- CHECK THAT!! In `hchain`, we ONLY EVER USED `closedBall pj r₁` and `ball pj r₁` (radius `r₁ = 2 * (r₁ / 2)`), NEVER `2 * r₁`!!
  -- Wait: `hseg_cb` was proved for `p₁ = (h - 2 r₁, z)` and `2 * r₁`; now just take `p_hopf := (h - r₁, z)` and step from `p₁ = (h - 2 r₁, z)` to `p_hopf = (h - r₁, z)` in 2 steps of size `r₁ / 2`? No, step of `r₁ / 2` gives `d(q, pj) ≤ √2 (r₁/2) + r₁/2 > r₁`! Take 8 steps of `r₁ / 8` from `p₁ = (h - 2 r₁, z)` to `(h - r₁, z)`!
  -- WAIT EVEN SIMPLER! Just run `radial_barrier_annulus` with `p_hopf = (h - 2 * r₁, z)`? No, we can reach `p_hopf = (h - r₁, z)` by stepping `p₁` by `r₁ / 8` eight times, OR just use `p₁ := (h - r₁, z)` directly — let's check:
  -- For `q = (t, z)` with `t ∈ (h - 2 r₁, h)` and `p_hopf = (h - r₁, z)`:
  -- Let's do a 2nd tiny induction of 8 steps from `p₁` to `p_hopf = (h - r₁, z)`!
  -- Wait: for `s ∈ [0, 1]`, `p_s = (h - 2 r₁ + s * r₁, z)` has `closedBall p_s r₁ ⊆ [h / 4, h] × openBox a b` AND `ball p_s r₁ ⊆ (h / 4, h) × openBox a b`!!
  have hstep_hopf : ∀ j : ℕ, j ≤ 8 → ∀ q ∈ Metric.closedBall ((h - 2 * r₁ + ((j : ℝ) / 8) * r₁, z) : SlabPoint k) (r₁ / 2), 0 < u q := by
    intro j
    induction j with
    | zero =>
      intro _ q hq
      have h0 : (h - 2 * r₁ + ((0 : ℝ) / 8) * r₁, z) = p₁ := by simp [p₁]
      rw [Nat.cast_zero, h0] at hq
      have h1 := hchain M' le_rfl q
      rw [hγ_end] at h1
      exact h1 hq
    | succ j ih =>
      intro hj q hq
      have hj_le : j ≤ 8 := Nat.le_of_succ_le hj
      set pj : SlabPoint k := (h - 2 * r₁ + ((j : ℝ) / 8) * r₁, z)
      have hcb_j : Metric.closedBall pj (2 * (r₁ / 2)) ⊆ Set.Icc (h / 4) h ×ˢ openBox a b := by
        intro w hw
        rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq] at hw
        have hj8 : (j : ℝ) / 8 ≤ 1 := (div_le_one (by norm_num : (0 : ℝ) < 8)).mpr (by exact_mod_cast hj_le)
        have hj8_nn : 0 ≤ (j : ℝ) / 8 * r₁ := by positivity
        have h1 : |w.1 - (h - 2 * r₁ + (j : ℝ) / 8 * r₁)| ≤ 2 * (r₁ / 2) := hw.1
        refine ⟨⟨by linarith [(abs_le.mp h1).1, hr₁_h, hj8_nn],
          by nlinarith [(abs_le.mp h1).2, hj8]⟩, hr_z (lt_of_le_of_lt hw.2 (by linarith))⟩
      have hball_j : Metric.ball pj (2 * (r₁ / 2)) ⊆ Set.Ioo (h / 4) h ×ˢ openBox a b := by
        intro w hw
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq] at hw
        have hj8 : (j : ℝ) / 8 ≤ 1 := (div_le_one (by norm_num : (0 : ℝ) < 8)).mpr (by exact_mod_cast hj_le)
        have hj8_nn : 0 ≤ (j : ℝ) / 8 * r₁ := by positivity
        have h1 : |w.1 - (h - 2 * r₁ + (j : ℝ) / 8 * r₁)| < 2 * (r₁ / 2) := hw.1
        refine ⟨⟨by linarith [(abs_lt.mp h1).1, hr₁_h, hj8_nn],
          by nlinarith [(abs_lt.mp h1).2, hj8]⟩, hr_z (lt_trans hw.2 (by linarith))⟩
      have hu_cont_j : ContinuousOn u (Metric.closedBall pj (2 * (r₁ / 2))) :=
        (hu_cont_on (h / 4) (by positivity)).mono (hcb_j.trans (Set.prod_mono le_rfl (Set.subset_univ _)))
      obtain ⟨qm, hqm_mem, hqm_min⟩ := (isCompact_closedBall pj (r₁ / 2)).exists_isMinOn
        ⟨pj, Metric.mem_closedBall_self (by positivity)⟩
        (hu_cont_j.mono (Metric.closedBall_subset_closedBall (by linarith)))
      obtain ⟨α, hα_pos, hbar⟩ := radial_barrier_annulus (by linarith : E' ≤ 0) (by positivity : 0 < r₁ / 2)
        (ih hj_le qm hqm_mem) hu_cont_j
        (fun w hw => hu_nn_on w (by linarith [(hcb_j hw).1.1]) (hcb_j hw).1.2 (hcb_j hw).2)
        (fun w hw => hqm_min hw)
        (fun w hw => hu_pde_all w (by linarith [(hball_j hw).1.1]) (hball_j hw).1.2)
      set d_q := Real.sqrt ((q.1 - pj.1) ^ 2 + ‖q.2 - pj.2‖ ^ 2)
      by_cases hsmall : d_q ≤ r₁ / 2
      · refine ih hj_le q ?_
        rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq]
        have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsmall 2
        rw [Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))] at hsq
        exact ⟨by nlinarith [sq_abs (q.1 - pj.1), abs_nonneg (q.1 - pj.1), sq_nonneg ‖q.2 - pj.2‖],
          by rw [dist_eq_norm]; nlinarith [norm_nonneg (q.2 - pj.2), sq_nonneg (q.1 - pj.1)]⟩
      · push Not at hsmall
        have hd_lt : d_q < 2 * (r₁ / 2) := by
          rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, dist_eq_norm] at hq
          have h1 : |q.1 - pj.1| ≤ (5 / 8 : ℝ) * r₁ := by
            have hdiff : q.1 - pj.1 = (q.1 - (h - 2 * r₁ + (((j + 1 : ℕ) : ℝ) / 8) * r₁)) + r₁ / 8 := by
              dsimp [pj]; push_cast; ring
            rw [hdiff]
            calc |q.1 - (h - 2 * r₁ + (((j + 1 : ℕ) : ℝ) / 8) * r₁) + r₁ / 8|
                ≤ |q.1 - (h - 2 * r₁ + (((j + 1 : ℕ) : ℝ) / 8) * r₁)| + |r₁ / 8| := abs_add_le _ _
              _ ≤ r₁ / 2 + r₁ / 8 := add_le_add hq.1 (by rw [abs_of_pos (by positivity)])
              _ = (5 / 8 : ℝ) * r₁ := by ring
          have h2 : ‖q.2 - pj.2‖ ≤ r₁ / 2 := hq.2
          have hsq_lt : (q.1 - pj.1) ^ 2 + ‖q.2 - pj.2‖ ^ 2 < r₁ ^ 2 := by
            have ha := pow_le_pow_left₀ (abs_nonneg _) h1 2
            have hb := pow_le_pow_left₀ (norm_nonneg _) h2 2
            rw [sq_abs] at ha
            nlinarith [sq_pos_of_pos hr₁_pos]
          rw [show 2 * (r₁ / 2) = r₁ by ring, ← Real.sqrt_sq hr₁_pos.le]
          exact Real.sqrt_lt_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)) hsq_lt
        have hbar_q := hbar q hsmall.le hd_lt.le
        have hexp_pos : 0 < Real.exp (-α * ((q.1 - pj.1) ^ 2 + ‖q.2 - pj.2‖ ^ 2)) -
            Real.exp (-4 * α * (r₁ / 2) ^ 2) := by
          refine sub_pos.mpr (Real.exp_lt_exp.mpr ?_)
          have hsq_lt : (q.1 - pj.1) ^ 2 + ‖q.2 - pj.2‖ ^ 2 < 4 * (r₁ / 2) ^ 2 := by
            have h1 := pow_lt_pow_left₀ hd_lt (Real.sqrt_nonneg _) two_ne_zero
            rw [Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))] at h1; linarith
          have hmul := mul_lt_mul_of_pos_left hsq_lt hα_pos
          linarith
        have hqm_pos : 0 < u qm := ih hj_le qm hqm_mem
        exact lt_of_lt_of_le (mul_pos (mul_pos hqm_pos (Real.exp_pos _)) hexp_pos) hbar_q
  -- Now p_hopf = (h - r₁, z) has u > 0 on closedBall p_hopf (r₁ / 2) AND closedBall p_hopf r₁ is tangent to (h, z)!
  set p_hopf : SlabPoint k := (h - r₁, z)
  have hph_eq : (h - 2 * r₁ + ((8 : ℕ) : ℝ) / 8 * r₁, z) = p_hopf := by
    dsimp [p_hopf]; push_cast; ring_nf
  have hcb_h : Metric.closedBall p_hopf (2 * (r₁ / 2)) ⊆ Set.Icc (h / 4) h ×ˢ openBox a b := by
    intro w hw; rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq] at hw
    have h1 : |w.1 - (h - r₁)| ≤ 2 * (r₁ / 2) := hw.1
    exact ⟨⟨by linarith [(abs_le.mp h1).1, hr₁_h],
      by linarith [(abs_le.mp h1).2]⟩, hr_z (lt_of_le_of_lt hw.2 (by linarith))⟩
  have hball_h : Metric.ball p_hopf (2 * (r₁ / 2)) ⊆ Set.Ioo (h / 4) h ×ˢ openBox a b := by
    intro w hw; rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq] at hw
    have h1 : |w.1 - (h - r₁)| < 2 * (r₁ / 2) := hw.1
    exact ⟨⟨by linarith [(abs_lt.mp h1).1, hr₁_h],
      by linarith [(abs_lt.mp h1).2]⟩, hr_z (lt_trans hw.2 (by linarith))⟩
  have hu_cont_h : ContinuousOn u (Metric.closedBall p_hopf (2 * (r₁ / 2))) :=
    (hu_cont_on (h / 4) (by positivity)).mono (hcb_h.trans (Set.prod_mono le_rfl (Set.subset_univ _)))
  obtain ⟨qm, hqm_mem, hqm_min⟩ := (isCompact_closedBall p_hopf (r₁ / 2)).exists_isMinOn
    ⟨p_hopf, Metric.mem_closedBall_self (by positivity)⟩
    (hu_cont_h.mono (Metric.closedBall_subset_closedBall (by linarith)))
  have hcm_pos : 0 < u qm := by
    have h1 := hstep_hopf 8 le_rfl qm
    rw [hph_eq] at h1
    exact h1 hqm_mem
  obtain ⟨α, hα_pos, hbar⟩ := radial_barrier_annulus (by linarith : E' ≤ 0) (by positivity : 0 < r₁ / 2)
    hcm_pos hu_cont_h
    (fun w hw => hu_nn_on w (by linarith [(hcb_h hw).1.1]) (hcb_h hw).1.2 (hcb_h hw).2)
    (fun w hw => hqm_min hw)
    (fun w hw => hu_pde_all w (by linarith [(hball_h hw).1.1]) (hball_h hw).1.2)
  -- For t ∈ (h - r₁ / 2, h), u(t, z) ≥ c' * (exp(-α (t - (h - r₁))²) - exp(-α r₁²))!
  -- Divide by (h - t) > 0 and take t → h⁻!
  set c' : ℝ := u qm * Real.exp (α * (r₁ / 2) ^ 2)
  have hc'_pos : 0 < c' := mul_pos hcm_pos (Real.exp_pos _)
  have hlim_lhs : Tendsto (fun t : ℝ => u (t, z) / (h - t)) (𝓝[<] h) (𝓝 (boxKernel E' h a b z y)) := by
    have hd_h : HasDerivAt (fun t => u (t, z)) (-boxKernel E' h a b z y) h :=
      hasDerivAt_boxHarmonic_top hh hE'_le_neg1 hab z y
    have hslope := (hasDerivAt_iff_tendsto_slope.mp hd_h).mono_left
      (nhdsWithin_mono h (s := Set.Iio h) fun _ ht => ne_of_lt ht)
    have hu_h : u (h, z) = 0 := by simp [u, sFunc_top]
    have hneg_lim := hslope.neg
    rw [neg_neg] at hneg_lim
    refine hneg_lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hth : t < h := ht
    have hne : h - t ≠ 0 := sub_ne_zero.mpr hth.ne'
    simp only [slope_def_field, hu_h, sub_zero]
    field_simp [hne, sub_ne_zero.mpr hth.ne]
    ring
  have hlim_rhs : Tendsto (fun t : ℝ => c' * (Real.exp (-α * (t - (h - r₁)) ^ 2) - Real.exp (-α * r₁ ^ 2)) / (h - t))
      (𝓝[<] h) (𝓝 (c' * (2 * α * r₁ * Real.exp (-α * r₁ ^ 2)))) := by
    let ψ : ℝ → ℝ := fun t => c' * (Real.exp (-α * (t - (h - r₁)) ^ 2) - Real.exp (-α * r₁ ^ 2))
    have hψ_d : HasDerivAt ψ (-(c' * (2 * α * r₁ * Real.exp (-α * r₁ ^ 2)))) h := by
      have ha : HasDerivAt (fun t : ℝ => (t - (h - r₁)) ^ 2) (2 * r₁) h :=
        (((hasDerivAt_id h).sub_const (h - r₁)).pow 2).congr_deriv (by dsimp; ring)
      have h1 : HasDerivAt (fun t : ℝ => -α * (t - (h - r₁)) ^ 2) (-α * (2 * r₁)) h :=
        ha.const_mul (-α)
      have h2 := (((Real.hasDerivAt_exp _).comp h h1).sub_const (Real.exp (-α * r₁ ^ 2))).const_mul c'
      exact h2.congr_deriv (by rw [sub_sub_cancel]; ring)
    have hψ_h : ψ h = 0 := by dsimp [ψ]; rw [sub_sub_cancel, sub_self, mul_zero]
    have hslope := ((hasDerivAt_iff_tendsto_slope.mp hψ_d).mono_left
      (nhdsWithin_mono h (s := Set.Iio h) fun _ ht => ne_of_lt ht)).neg
    rw [neg_neg] at hslope
    refine hslope.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hth : t < h := ht
    have hne : h - t ≠ 0 := sub_ne_zero.mpr hth.ne'
    simp only [slope_def_field, hψ_h, sub_zero, ψ]
    field_simp [hne, sub_ne_zero.mpr hth.ne]
    ring
  have hle_ev : ∀ᶠ t in 𝓝[<] h,
      c' * (Real.exp (-α * (t - (h - r₁)) ^ 2) - Real.exp (-α * r₁ ^ 2)) / (h - t) ≤ u (t, z) / (h - t) := by
    filter_upwards [Ioo_mem_nhdsLT (show h - r₁ / 2 < h by linarith)] with t ht
    have hdt : Real.sqrt ((t - p_hopf.1) ^ 2 + ‖z - p_hopf.2‖ ^ 2) = t - (h - r₁) := by
      dsimp only [p_hopf]
      rw [sub_self, norm_zero, show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero,
        Real.sqrt_sq (by linarith [ht.1] : 0 ≤ t - (h - r₁))]
    have hbar_t := hbar (t, z) (by rw [hdt]; linarith [ht.1]) (by rw [hdt]; linarith [ht.2])
    have hrew_rhs : c' * (Real.exp (-α * (t - (h - r₁)) ^ 2) - Real.exp (-α * r₁ ^ 2)) =
        u qm * Real.exp (α * (r₁ / 2) ^ 2) *
          (Real.exp (-α * ((t - p_hopf.1) ^ 2 + ‖z - p_hopf.2‖ ^ 2)) - Real.exp (-4 * α * (r₁ / 2) ^ 2)) := by
      dsimp only [c', p_hopf]
      rw [sub_self, norm_zero, show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero,
        show -4 * α * (r₁ / 2) ^ 2 = -α * r₁ ^ 2 by ring]
    rw [hrew_rhs]
    exact div_le_div_of_nonneg_right hbar_t (by linarith [ht.2])
  have hge := le_of_tendsto_of_tendsto hlim_rhs hlim_lhs hle_ev
  have hpos_lim : 0 < c' * (2 * α * r₁ * Real.exp (-α * r₁ ^ 2)) := by positivity
  linarith

/-! ### 2.2 Two-layer chamber slabs and exact middle-slice factorization -/

/-- A 2-layer chamber slab `O_ch` of height `l > 0` (`a = l / 2`), built as a union of 5 open
product rectangles from bottom opening `U₀ ⊆ ⋃ C`, lower chambers `⋃ C`, middle windows
`W ⊆ (⋃ C) ∩ (⋃ D)`, upper chambers `⋃ D`, and top opening `Uₗ ⊆ ⋃ D`. -/
def chamberSlab {k : ℕ} (l : ℝ) (U₀ C_union W D_union Uₗ : Set (Euc k)) : Set (SlabPoint k) :=
  (Set.Ioo (-1) (l / 2) ×ˢ U₀) ∪
  (Set.Ioo 0 (l / 2) ×ˢ C_union) ∪
  (Set.Ioo 0 l ×ˢ W) ∪
  (Set.Ioo (l / 2) l ×ˢ D_union) ∪
  (Set.Ioo (l / 2) (l + 1) ×ˢ Uₗ)

lemma isOpen_chamberSlab {k : ℕ} (l : ℝ) {U₀ C_union W D_union Uₗ : Set (Euc k)}
    (hU₀ : IsOpen U₀) (hC : IsOpen C_union) (hW : IsOpen W) (hD : IsOpen D_union) (hUₗ : IsOpen Uₗ) :
    IsOpen (chamberSlab l U₀ C_union W D_union Uₗ) :=
  ((((isOpen_Ioo.prod hU₀).union (isOpen_Ioo.prod hC)).union (isOpen_Ioo.prod hW)).union
    (isOpen_Ioo.prod hD)).union (isOpen_Ioo.prod hUₗ)

lemma isBoundedOpenSlab_chamberSlab {k : ℕ} {l : ℝ} (hl : 0 < l)
    {U₀ C_union W D_union Uₗ : Set (Euc k)}
    (hU₀ : IsOpen U₀) (hC : IsOpen C_union) (hW : IsOpen W) (hD : IsOpen D_union) (hUₗ : IsOpen Uₗ)
    (hU₀b : Bornology.IsBounded U₀) (hCb : Bornology.IsBounded C_union)
    (hWb : Bornology.IsBounded W) (hDb : Bornology.IsBounded D_union) (hUₗb : Bornology.IsBounded Uₗ) :
    IsBoundedOpenSlab k l (chamberSlab l U₀ C_union W D_union Uₗ) := by
  refine ⟨isOpen_chamberSlab l hU₀ hC hW hD hUₗ, ?_⟩
  have htot : Bornology.IsBounded (Set.Icc 0 l ×ˢ (U₀ ∪ C_union ∪ W ∪ D_union ∪ Uₗ)) :=
    (Metric.isBounded_Icc 0 l).prod ((((hU₀b.union hCb).union hWb).union hDb).union hUₗb)
  refine htot.subset fun p hp => ⟨hp.2.1, ?_⟩
  rcases hp.1 with (((h1 | h2) | h3) | h4) | h5
  · exact Or.inl (Or.inl (Or.inl (Or.inl h1.2)))
  · exact Or.inl (Or.inl (Or.inl (Or.inr h2.2)))
  · exact Or.inl (Or.inl (Or.inr h3.2))
  · exact Or.inl (Or.inr h4.2)
  · exact Or.inr h5.2

lemma sectionAt_chamberSlab_zero {k : ℕ} {l : ℝ} (hl : 0 < l)
    (U₀ C_union W D_union Uₗ : Set (Euc k)) :
    sectionAt (chamberSlab l U₀ C_union W D_union Uₗ) 0 = U₀ := by
  ext y
  simp only [sectionAt, Set.mem_setOf_eq, chamberSlab, Set.mem_union, Set.mem_prod, Set.mem_Ioo]
  constructor
  · rintro ((((⟨_, hy⟩ | ⟨⟨h0, _⟩, _⟩) | ⟨⟨h0, _⟩, _⟩) | ⟨⟨h0, _⟩, _⟩) | ⟨⟨h0, _⟩, _⟩)
    · exact hy
    · linarith
    · linarith
    · linarith
    · linarith
  · intro hy; exact Or.inl (Or.inl (Or.inl (Or.inl ⟨⟨by norm_num, by linarith⟩, hy⟩)))

lemma sectionAt_chamberSlab_top {k : ℕ} {l : ℝ} (hl : 0 < l)
    (U₀ C_union W D_union Uₗ : Set (Euc k)) :
    sectionAt (chamberSlab l U₀ C_union W D_union Uₗ) l = Uₗ := by
  ext y
  simp only [sectionAt, Set.mem_setOf_eq, chamberSlab, Set.mem_union, Set.mem_prod, Set.mem_Ioo]
  constructor
  · rintro ((((⟨⟨_, h1⟩, _⟩ | ⟨⟨_, h1⟩, _⟩) | ⟨⟨_, h1⟩, _⟩) | ⟨⟨_, h1⟩, _⟩) | ⟨_, hy⟩)
    · linarith
    · linarith
    · linarith
    · linarith
    · exact hy
  · intro hy; exact Or.inr ⟨⟨by linarith, by linarith⟩, hy⟩

lemma sectionAt_chamberSlab_mid {k : ℕ} {l : ℝ} (hl : 0 < l)
    (U₀ C_union W D_union Uₗ : Set (Euc k)) :
    sectionAt (chamberSlab l U₀ C_union W D_union Uₗ) (l / 2) = W := by
  ext y
  simp only [sectionAt, Set.mem_setOf_eq, chamberSlab, Set.mem_union, Set.mem_prod, Set.mem_Ioo]
  constructor
  · rintro ((((⟨⟨_, h1⟩, _⟩ | ⟨⟨_, h1⟩, _⟩) | ⟨_, hy⟩) | ⟨⟨h1, _⟩, _⟩) | ⟨⟨h1, _⟩, _⟩)
    · linarith
    · linarith
    · exact hy
    · linarith
    · linarith
  · intro hy; exact Or.inl (Or.inl (Or.inr ⟨⟨by linarith, by linarith⟩, hy⟩))

/-- `slabInterior l (chamberSlab ...)` depends ONLY on `C_union`, `W`, `D_union` when
`U₀ ⊆ C_union`, `Uₗ ⊆ D_union`, `W ⊆ C_union ∩ D_union`! -/
lemma slabInterior_chamberSlab_eq {k : ℕ} {l : ℝ} (hl : 0 < l)
    {U₀ C_union W D_union Uₗ : Set (Euc k)}
    (hU₀C : U₀ ⊆ C_union) (hUₗD : Uₗ ⊆ D_union) (hWC : W ⊆ C_union) (hWD : W ⊆ D_union) :
    slabInterior l (chamberSlab l U₀ C_union W D_union Uₗ) =
      (Set.Ioo 0 (l / 2) ×ˢ C_union) ∪ ({l / 2} ×ˢ W) ∪ (Set.Ioo (l / 2) l ×ˢ D_union) := by
  ext ⟨t, y⟩
  simp only [slabInterior, Set.mem_inter_iff, chamberSlab, Set.mem_union, Set.mem_prod,
    Set.mem_Ioo, Set.mem_singleton_iff, Set.mem_univ, and_true]
  constructor
  · rintro ⟨(((h1 | h2) | h3) | h4) | h5, ht0, htl⟩
    · exact Or.inl (Or.inl ⟨⟨ht0, h1.1.2⟩, hU₀C h1.2⟩)
    · exact Or.inl (Or.inl h2)
    · rcases lt_trichotomy t (l / 2) with hlt | rfl | hgt
      · exact Or.inl (Or.inl ⟨⟨ht0, hlt⟩, hWC h3.2⟩)
      · exact Or.inl (Or.inr ⟨rfl, h3.2⟩)
      · exact Or.inr ⟨⟨hgt, htl⟩, hWD h3.2⟩
    · exact Or.inr h4
    · exact Or.inr ⟨⟨h5.1.1, htl⟩, hUₗD h5.2⟩
  · rintro ((⟨⟨ht0, hta⟩, hy⟩ | ⟨rfl, hy⟩) | ⟨⟨hta, htl⟩, hy⟩)
    · exact ⟨Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨ht0, hta⟩, hy⟩))), ht0, by linarith⟩
    · exact ⟨Or.inl (Or.inl (Or.inr ⟨⟨by linarith, by linarith⟩, hy⟩)), by linarith, by linarith⟩
    · exact ⟨Or.inl (Or.inr ⟨⟨hta, htl⟩, hy⟩), by linarith, htl⟩

/-- `Q_E`-Riesz representative of middle trace pairing `v ↦ ⟪φ, traceAtCLM a v⟫`. -/
def midRiesz {k : ℕ} {E l a : ℝ} (hl : 0 < l) (hE : E < Real.pi ^ 2 / l ^ 2)
    (ha0 : 0 ≤ a) (hal : a ≤ l) (O : Set (SlabPoint k)) :
    L2Plane k →L[ℝ] H10Space k l O :=
  let hcoerc : IsCoercive (energyForm k E l O) := energyForm_isCoercive hl hE O
  let e : H10Space k l O ≃L[ℝ] H10Space k l O := hcoerc.continuousLinearEquivOfBilin
  e.symm.toContinuousLinearMap.comp (SobolevTrace.traceAtCLM hl O ha0 hal).adjoint

lemma midRiesz_spec {k : ℕ} {E l a : ℝ} (hl : 0 < l) (hE : E < Real.pi ^ 2 / l ^ 2)
    (ha0 : 0 ≤ a) (hal : a ≤ l) (O : Set (SlabPoint k))
    (φ : L2Plane k) (v : H10Space k l O) :
    energyForm k E l O v (midRiesz hl hE ha0 hal O φ) = ⟪φ, SobolevTrace.traceAtCLM hl O ha0 hal v⟫ := by
  let hcoerc : IsCoercive (energyForm k E l O) := energyForm_isCoercive hl hE O
  let e : H10Space k l O ≃L[ℝ] H10Space k l O := hcoerc.continuousLinearEquivOfBilin
  rw [SobolevSlab.energyForm_symm]
  have h1 := hcoerc.continuousLinearEquivOfBilin_apply (midRiesz hl hE ha0 hal O φ) v
  have h2 : e (midRiesz hl hE ha0 hal O φ) = (SobolevTrace.traceAtCLM hl O ha0 hal).adjoint φ := by
    simp [midRiesz, e]
  rw [h2] at h1
  rw [← h1, ContinuousLinearMap.adjoint_inner_left]

/-- Middle-slice dual pairing `[F_ψ, F_φ]_O := Q_E(midRiesz ψ, midRiesz φ)`. -/
def midInner {k : ℕ} {E l a : ℝ} (hl : 0 < l) (hE : E < Real.pi ^ 2 / l ^ 2)
    (ha0 : 0 ≤ a) (hal : a ≤ l) (O : Set (SlabPoint k)) (ψ φ : L2Plane k) : ℝ :=
  energyForm k E l O (midRiesz hl hE ha0 hal O ψ) (midRiesz hl hE ha0 hal O φ)

lemma midInner_symm {k : ℕ} {E l a : ℝ} (hl : 0 < l) (hE : E < Real.pi ^ 2 / l ^ 2)
    (ha0 : 0 ≤ a) (hal : a ≤ l) (O : Set (SlabPoint k)) (ψ φ : L2Plane k) :
    midInner hl hE ha0 hal O ψ φ = midInner hl hE ha0 hal O φ ψ :=
  SobolevSlab.energyForm_symm _ _

lemma midInner_self_nonneg {k : ℕ} {E l a : ℝ} (hl : 0 < l) (hE : E < Real.pi ^ 2 / l ^ 2)
    (ha0 : 0 ≤ a) (hal : a ≤ l) (O : Set (SlabPoint k)) (φ : L2Plane k) :
    0 ≤ midInner hl hE ha0 hal O φ φ := by
  obtain ⟨c, hc, hcoer⟩ := SobolevSlab.energyForm_isCoercive (k := k) (O := O) hl hE
  exact le_trans (by positivity) (hcoer (midRiesz hl hE ha0 hal O φ))

/-- Zero-extension isometric embedding `H¹₀(G_sub) →L[ℝ] H¹₀(G_big)` whenever
`slabInterior l₁ O₁ ⊆ slabInterior l₂ O₂` (even for different heights `l₁, l₂`, e.g. `l₁ = l / 2`). -/
def embedH10Sub {k : ℕ} {l₁ l₂ : ℝ} {O₁ O₂ : Set (SlabPoint k)}
    (hsub : slabInterior l₁ O₁ ⊆ slabInterior l₂ O₂) :
    H10Space k l₁ O₁ →L[ℝ] H10Space k l₂ O₂ := by
  let f_raw : SlabTestFn k (slabInterior l₁ O₁) →ₗ[ℝ] H10Space k l₂ O₂ :=
    { toFun := fun w => toH10 ⟨w.toFun, w.contDiff, w.hasCompactSupport, w.tsupport_subset.trans hsub⟩
      map_add' := fun u v => by
        change (↑(⟨(u + v).toFun, _, _, _⟩ : SlabTestFn k (slabInterior l₂ O₂)) : H10Space k l₂ O₂) =
          (↑(⟨u.toFun, _, _, _⟩ : SlabTestFn k (slabInterior l₂ O₂)) : H10Space k l₂ O₂) +
          (↑(⟨v.toFun, _, _, _⟩ : SlabTestFn k (slabInterior l₂ O₂)) : H10Space k l₂ O₂)
        rw [← UniformSpace.Completion.coe_add]; rfl
      map_smul' := fun c u => by
        change (↑(⟨(c • u).toFun, _, _, _⟩ : SlabTestFn k (slabInterior l₂ O₂)) : H10Space k l₂ O₂) =
          c • (↑(⟨u.toFun, _, _, _⟩ : SlabTestFn k (slabInterior l₂ O₂)) : H10Space k l₂ O₂)
        rw [← UniformSpace.Completion.coe_smul]; rfl }
  have hf_norm : ∀ u : SlabTestFn k (slabInterior l₁ O₁), ‖f_raw u‖ ≤ 1 * ‖u‖ := fun u => by
    rw [one_mul]; dsimp [f_raw]; rw [toH10, UniformSpace.Completion.norm_coe]
    have hsq : ‖(⟨u.toFun, u.contDiff, u.hasCompactSupport, u.tsupport_subset.trans hsub⟩ :
        SlabTestFn k (slabInterior l₂ O₂))‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]; rfl
    nlinarith [norm_nonneg u, norm_nonneg (⟨u.toFun, u.contDiff, u.hasCompactSupport, u.tsupport_subset.trans hsub⟩ :
      SlabTestFn k (slabInterior l₂ O₂))]
  exact extendToCompletion (f_raw.mkContinuous 1 hf_norm)

lemma embedH10Sub_toH10 {k : ℕ} {l₁ l₂ : ℝ} {O₁ O₂ : Set (SlabPoint k)}
    (hsub : slabInterior l₁ O₁ ⊆ slabInterior l₂ O₂) (w : SlabTestFn k (slabInterior l₁ O₁)) :
    embedH10Sub hsub (toH10 w) =
      toH10 ⟨w.toFun, w.contDiff, w.hasCompactSupport, w.tsupport_subset.trans hsub⟩ := by
  unfold embedH10Sub toH10 extendToCompletion
  change UniformSpace.Completion.extension _ (w : H10Space k l₁ O₁) = _
  rw [UniformSpace.Completion.extension_coe (ContinuousLinearMap.uniformContinuous _)]
  rfl

lemma toL2SlabCLM_embedH10Sub {k : ℕ} {l₁ l₂ : ℝ} {O₁ O₂ : Set (SlabPoint k)}
    (hsub : slabInterior l₁ O₁ ⊆ slabInterior l₂ O₂) (u : H10Space k l₁ O₁) :
    toL2SlabCLM k l₂ O₂ (embedH10Sub hsub u) = toL2SlabCLM k l₁ O₁ u := by
  induction u using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_eq ((toL2SlabCLM k l₂ O₂).continuous.comp (embedH10Sub hsub).continuous)
      (toL2SlabCLM k l₁ O₁).continuous
  | ih w =>
    change toL2SlabCLM k l₂ O₂ (embedH10Sub hsub (toH10 w)) = toL2SlabCLM k l₁ O₁ (toH10 w)
    rw [embedH10Sub_toH10]
    apply Lp.ext
    filter_upwards [toL2SlabCLM_toH10 w,
      toL2SlabCLM_toH10 ⟨w.toFun, w.contDiff, w.hasCompactSupport, w.tsupport_subset.trans hsub⟩] with p h1 h2
    rw [h1, h2]

lemma energyForm_embedH10Sub_left {k : ℕ} {E l₁ l₂ : ℝ} {O₁ O₂ : Set (SlabPoint k)}
    (hsub : slabInterior l₁ O₁ ⊆ slabInterior l₂ O₂) (u v : H10Space k l₁ O₁) :
    energyForm k E l₂ O₂ (embedH10Sub hsub u) (embedH10Sub hsub v) = energyForm k E l₁ O₁ u v := by
  induction u using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_eq
      ((continuous_eval_const (embedH10Sub hsub v)).comp ((energyForm k E l₂ O₂).continuous.comp (embedH10Sub hsub).continuous))
      ((continuous_eval_const v).comp (energyForm k E l₁ O₁).continuous)
  | ih wu =>
    induction v using UniformSpace.Completion.induction_on with
    | hp =>
      exact isClosed_eq
        ((energyForm k E l₂ O₂ (embedH10Sub hsub (toH10 wu))).continuous.comp (embedH10Sub hsub).continuous)
        (energyForm k E l₁ O₁ (toH10 wu)).continuous
    | ih wv =>
      change energyForm k E l₂ O₂ (embedH10Sub hsub (toH10 wu)) (embedH10Sub hsub (toH10 wv)) =
        energyForm k E l₁ O₁ (toH10 wu) (toH10 wv)
      rw [embedH10Sub_toH10, embedH10Sub_toH10, SobolevSlab.energyForm_toH10, SobolevSlab.energyForm_toH10]

private lemma traceAtCLM_toH10_loc {k : ℕ} {l t : ℝ} (hl : 0 < l) (O : Set (SlabPoint k))
    (ht0 : 0 ≤ t) (htl : t ≤ l) (w : SlabTestFn k (slabInterior l O)) :
    SobolevTrace.traceAtCLM hl O ht0 htl (toH10 w) = SobolevTrace.testTraceAt t w := by
  unfold SobolevTrace.traceAtCLM toH10 extendToCompletion
  change UniformSpace.Completion.extension (SobolevTrace.testTraceCLM hl O ht0 htl) (w : H10Space k l O) = _
  rw [UniformSpace.Completion.extension_coe (SobolevTrace.testTraceCLM hl O ht0 htl).uniformContinuous]
  rfl

private lemma continuous_finset_sum_loc' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    convert h1.add h2 using 1; ext x; simp [Finset.sum_insert ha]

set_option maxHeartbeats 600000 in
/-- Exact middle-slice formula for a single lower box mode `m_j` embedded into a 2-layer chamber slab `O_ch`. -/
private lemma chamber_mode_middle_ibp {k : ℕ} {E l : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) {c₀ c₁ : Fin k → ℝ} (hcc : ∀ i, c₀ i < c₁ i)
    {O_ch : Set (SlabPoint k)}
    (hsub : slabInterior (l / 2) (boxSlab (l / 2) c₀ c₁) ⊆ slabInterior l O_ch)
    {m_val : (Fin k → ℕ) → H10Space k (l / 2) (boxSlab (l / 2) c₀ c₁)}
    (hm : ∀ j, (toL2SlabCLM k (l / 2) (boxSlab (l / 2) c₀ c₁) (m_val j) : SlabPoint k → ℝ) =ᵐ[volume]
      (slabInterior (l / 2) (boxSlab (l / 2) c₀ c₁)).indicator
        (fun p => (sFunc E (l / 2) p.1 (boxFreq c₀ c₁ j) - etaCutoff (p.1 / min (l / 2 / 4) (1 / 2))) * boxSine c₀ c₁ j p.2))
    (v : SlabTestFn k (slabInterior l O_ch))
    (hv_bdry : ∀ t ∈ Set.Icc (0 : ℝ) (l / 2), tsupport (fun y => if y ∈ openBox c₀ c₁ then v.toFun (t, y) else 0) ⊆ openBox c₀ c₁)
    (hv_open_sep : ∀ p : SlabPoint k, p.1 ∈ Set.Icc (0 : ℝ) (l / 2) → p.2 ∈ frontier (openBox c₀ c₁) → p ∉ tsupport v.toFun)
    (j : Fin k → ℕ) :
    let a := l / 2
    let rα := min (a / 4) (1 / 2)
    let α : ℝ → ℝ := fun t => etaCutoff (t / rα)
    energyForm k E l O_ch (toH10 v) (embedH10Sub hsub (m_val j)) +
      ∫ p in Set.Ioo 0 a ×ˢ openBox c₀ c₁,
        v.toFun p * (-(deriv (deriv α) p.1) + ((boxFreq c₀ c₁ j) ^ 2 - E) * α p.1) * boxSine c₀ c₁ j p.2 =
      -gFunc E a (boxFreq c₀ c₁ j) * ∫ y in openBox c₀ c₁, v.toFun (a, y) * boxSine c₀ c₁ j y := by
  intro a rα α
  have ha : 0 < a := half_pos hl
  have hEa : E < Real.pi ^ 2 / a ^ 2 := lt_trans hE (by
    dsimp [a]; rw [div_pow, div_div_eq_mul_div]; have : 0 < Real.pi ^ 2 / l ^ 2 := by positivity
    linarith [show Real.pi ^ 2 * 2 ^ 2 / l ^ 2 = 4 * (Real.pi ^ 2 / l ^ 2) by ring])
  have hrα_pos : 0 < rα := lt_min (by positivity) (by norm_num)
  have hα_cd : ContDiff ℝ (∞ : WithTop ℕ∞) α := contDiff_etaCutoff.comp (contDiff_id.div_const rα)
  have hα_a : α a = 0 := etaCutoff_eq_zero_of_ge ((one_le_div hrα_pos).mpr (by linarith [min_le_left (a / 4) (1 / 2)]))
  have hα'_a : deriv α a = 0 := by
    have hev : α =ᶠ[𝓝 a] fun _ => (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds (show rα < a by linarith [min_le_left (a / 4) (1 / 2)])] with t ht
      exact etaCutoff_eq_zero_of_ge ((one_le_div hrα_pos).mpr ht.le)
    rw [hev.deriv_eq, deriv_const]
  -- Step 1: Move derivatives onto v for any w ∈ C_c^∞((0, a) × openBox c₀ c₁), then pass to limit m_val j!
  let Lv : SlabPoint k → ℝ := fun p =>
    -(deriv (fun s => deriv (fun τ => v.toFun (τ, p.2)) s) p.1) - lapPlane (fun y => v.toFun (p.1, y)) p.2 - E * v.toFun p
  have hLv_cont : Continuous Lv := by
    have hv2 := v.contDiff.of_le (show (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)
    have h1 : Continuous (fun p : SlabPoint k => deriv (fun s => deriv (fun τ => v.toFun (τ, p.2)) s) p.1) := by
      have heq : (fun p : SlabPoint k => deriv (fun s => deriv (fun τ => v.toFun (τ, p.2)) s) p.1) =
          fun p => fderiv ℝ (fun q => fderiv ℝ v.toFun q (1, 0)) p (1, 0) := by
        ext p
        have hdt : ∀ s, deriv (fun τ => v.toFun (τ, p.2)) s = fderiv ℝ v.toFun (s, p.2) (1, 0) := fun s => by
          have hd := ((v.contDiff.of_le (by simp)).differentiable one_ne_zero (s, p.2)).hasFDerivAt.comp_hasDerivAt s
            (show HasDerivAt (fun τ : ℝ => (τ, p.2)) ((1 : ℝ), (0 : Euc k)) s from
              (hasDerivAt_id s).prodMk (hasDerivAt_const s p.2))
          exact hd.deriv
        simp_rw [hdt]
        have hcd1 : ContDiff ℝ (1 : WithTop ℕ∞) (fun q : SlabPoint k => fderiv ℝ v.toFun q (1, 0)) :=
          (hv2.fderiv_right (by norm_num)).clm_apply contDiff_const
        have hd2 := (hcd1.differentiable one_ne_zero p).hasFDerivAt.comp_hasDerivAt p.1
          (show HasDerivAt (fun τ : ℝ => (τ, p.2)) ((1 : ℝ), (0 : Euc k)) p.1 from
            (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
        exact hd2.deriv
      rw [heq]
      have hcd1 : ContDiff ℝ (1 : WithTop ℕ∞) (fun q : SlabPoint k => fderiv ℝ v.toFun q (1, 0)) :=
        (hv2.fderiv_right (by norm_num)).clm_apply contDiff_const
      exact (hcd1.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have h2 : Continuous (fun p : SlabPoint k => lapPlane (fun y => v.toFun (p.1, y)) p.2) := by
      have heq : (fun p : SlabPoint k => lapPlane (fun y => v.toFun (p.1, y)) p.2) =
          fun p => ∑ i : Fin k, fderiv ℝ (fun q => fderiv ℝ v.toFun q (0, EuclideanSpace.single i 1)) p
            (0, EuclideanSpace.single i 1) := by
        ext p; unfold lapPlane; refine Finset.sum_congr rfl fun i _ => ?_
        have hdy : ∀ z, fderiv ℝ (fun y => v.toFun (p.1, y)) z (EuclideanSpace.single i 1) =
            fderiv ℝ v.toFun (p.1, z) (0, EuclideanSpace.single i 1) := fun z => by
          have hd := ((v.contDiff.of_le (by simp)).differentiable one_ne_zero (p.1, z)).hasFDerivAt.comp z
            ((hasFDerivAt_const p.1 z).prodMk (hasFDerivAt_id z))
          exact congrArg (fun L : Euc k →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) hd.fderiv
        simp_rw [hdy]
        have hcd1 : ContDiff ℝ (1 : WithTop ℕ∞) (fun q : SlabPoint k => fderiv ℝ v.toFun q (0, EuclideanSpace.single i 1)) :=
          (hv2.fderiv_right (by norm_num)).clm_apply contDiff_const
        have hd2 := (hcd1.differentiable one_ne_zero p).hasFDerivAt.comp p.2
          ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2))
        exact congrArg (fun L : Euc k →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) hd2.fderiv
      rw [heq]
      refine continuous_finset_sum_loc' (Finset.univ : Finset (Fin k)) _ fun i _ => ?_
      have hcd1 : ContDiff ℝ (1 : WithTop ℕ∞) (fun q : SlabPoint k => fderiv ℝ v.toFun q (0, EuclideanSpace.single i 1)) :=
        (hv2.fderiv_right (by norm_num)).clm_apply contDiff_const
      exact (hcd1.continuous_fderiv one_ne_zero).clm_apply continuous_const
    exact (h1.neg.sub h2).sub (continuous_const.mul v.contDiff.continuous)
  have hLv_cs : HasCompactSupport Lv := by
    refine HasCompactSupport.of_support_subset_isCompact v.hasCompactSupport fun p hp => ?_
    rw [Function.mem_support] at hp; by_contra hnot
    have hev : v.toFun =ᶠ[𝓝 p] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    have hv0 : v.toFun p = 0 := hev.self_of_nhds
    have ht0 : deriv (fun s => deriv (fun τ => v.toFun (τ, p.2)) s) p.1 = 0 := by
      have hev1 : (fun τ => v.toFun (τ, p.2)) =ᶠ[𝓝 p.1] fun _ => (0 : ℝ) :=
        ((continuous_id.prodMk continuous_const).continuousAt (x := p.1)).eventually hev
      have hev2 : deriv (fun τ => v.toFun (τ, p.2)) =ᶠ[𝓝 p.1] fun _ => (0 : ℝ) := by
        filter_upwards [hev1.eventuallyEq_nhds] with s hs; rw [hs.deriv_eq, deriv_const]
      rw [hev2.deriv_eq, deriv_const]
    have hy0 : lapPlane (fun y => v.toFun (p.1, y)) p.2 = 0 := by
      unfold lapPlane; refine Finset.sum_eq_zero fun i _ => ?_
      have hev1 : (fun y => v.toFun (p.1, y)) =ᶠ[𝓝 p.2] fun _ => (0 : ℝ) :=
        ((continuous_const.prodMk continuous_id).continuousAt (x := p.2)).eventually hev
      have hev2 : (fun z => fderiv ℝ (fun y => v.toFun (p.1, y)) z (EuclideanSpace.single i 1)) =ᶠ[𝓝 p.2] fun _ => (0 : ℝ) := by
        filter_upwards [hev1.eventuallyEq_nhds] with z hz; simp [hz.fderiv_eq]
      simp [hev2.fderiv_eq]
    exact hp (by simp [Lv, hv0, ht0, hy0])
  have hLv_mem : MemLp Lv 2 (volume : Measure (SlabPoint k)) := hLv_cont.memLp_of_hasCompactSupport hLv_cs
  let Lv_lp : L2Slab k := hLv_mem.toLp Lv
  -- For EVERY u ∈ H¹₀(boxSlab a c₀ c₁), energyForm E (toH10 v) (embedH10Sub u) = ⟪Lv_lp, toL2SlabCLM u⟫!
  have hQ_eq_L2 : ∀ u : H10Space k a (boxSlab a c₀ c₁),
      energyForm k E l O_ch (toH10 v) (embedH10Sub hsub u) = ⟪Lv_lp, toL2SlabCLM k a (boxSlab a c₀ c₁) u⟫ := by
    intro u
    induction u using UniformSpace.Completion.induction_on with
    | hp =>
      exact isClosed_eq
        ((energyForm k E l O_ch (toH10 v)).continuous.comp (embedH10Sub hsub).continuous)
        (Continuous.inner (𝕜 := ℝ) continuous_const (toL2SlabCLM k a (boxSlab a c₀ c₁)).continuous)
    | ih w =>
      change energyForm k E l O_ch (toH10 v) (embedH10Sub hsub (toH10 w)) = ⟪Lv_lp, toL2SlabCLM k a (boxSlab a c₀ c₁) (toH10 w)⟫
      rw [embedH10Sub_toH10, SobolevSlab.energyForm_toH10, L2.inner_def]
      have hae : (fun p : SlabPoint k =>
          ⟪(Lv_lp : SlabPoint k → ℝ) p, (toL2SlabCLM k a (boxSlab a c₀ c₁) (toH10 w) : SlabPoint k → ℝ) p⟫) =ᵐ[volume]
          fun p => Lv p * w.toFun p := by
        filter_upwards [MemLp.coeFn_toLp hLv_mem, toL2SlabCLM_toH10 w] with p h1 h2
        rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm]
      rw [integral_congr_ae hae]
      -- Classical IBP moving derivatives from w (compact support!) onto v!
      have hv1 := v.contDiff.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)
      have hv2 := v.contDiff.of_le (show (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)
      have hw1 := w.contDiff.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)
      have hT : ∫ p : SlabPoint k, pdT v.toFun p * pdT w.toFun p =
          -∫ p : SlabPoint k, deriv (fun s => deriv (fun τ => v.toFun (τ, p.2)) s) p.1 * w.toFun p := by
        rw [Measure.volume_eq_prod, integral_prod_symm, integral_prod_symm]
        · rw [← integral_neg]; refine integral_congr_ae (Eventually.of_forall fun y => ?_)
          have hcs_w : HasCompactSupport (fun t : ℝ => w.toFun (t, y)) :=
            HasCompactSupport.of_support_subset_isCompact (w.hasCompactSupport.image continuous_fst)
              fun t ht => ⟨(t, y), subset_tsupport _ ht, rfl⟩
          obtain ⟨R, hR⟩ := hcs_w.isCompact.isBounded.subset_closedBall (0 : ℝ)
          set R' := max R 1
          have hw_out : ∀ t, R' < |t| → w.toFun (t, y) = 0 := fun t ht => by
            by_contra hne
            have h1 := Metric.mem_closedBall.mp (hR (subset_tsupport _ hne))
            rw [Real.dist_eq, sub_zero] at h1; linarith [le_max_left R 1]
          have hd_w : ∀ t, HasDerivAt (fun s => w.toFun (s, y)) (pdT w.toFun (t, y)) t := fun t =>
            (hw1.differentiable one_ne_zero (t, y)).hasFDerivAt.comp_hasDerivAt t
              (show HasDerivAt (fun s : ℝ => (s, y)) ((1 : ℝ), (0 : Euc k)) t from
                (hasDerivAt_id t).prodMk (hasDerivAt_const t y))
          have hvt : ∀ t, deriv (fun τ => v.toFun (τ, y)) t = pdT v.toFun (t, y) := fun t =>
            ((hv1.differentiable one_ne_zero (t, y)).hasFDerivAt.comp_hasDerivAt t
              (show HasDerivAt (fun s : ℝ => (s, y)) ((1 : ℝ), (0 : Euc k)) t from
                (hasDerivAt_id t).prodMk (hasDerivAt_const t y))).deriv
          have hd_vt : ∀ t, HasDerivAt (fun s => pdT v.toFun (s, y))
              (deriv (fun s => deriv (fun τ => v.toFun (τ, y)) s) t) t := fun t => by
            have hfun : (fun s => pdT v.toFun (s, y)) = fun s => deriv (fun τ => v.toFun (τ, y)) s :=
              funext fun s => (hvt s).symm
            rw [hfun]
            have hcd2 : ContDiff ℝ (2 : WithTop ℕ∞) (fun τ => v.toFun (τ, y)) :=
              hv2.comp (contDiff_id.prodMk contDiff_const)
            rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv] at hcd2
            exact (hcd2.2.2.differentiable one_ne_zero t).hasDerivAt
          have hftc := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := -R' - 1) (b := R' + 1)
            (fun t _ => hd_w t) (fun t _ => hd_vt t)
            (((hw1.continuous_fderiv one_ne_zero).clm_apply continuous_const).comp (continuous_id.prodMk continuous_const) |>.intervalIntegrable _ _)
            (by
              have hcd2 : ContDiff ℝ (2 : WithTop ℕ∞) (fun τ => v.toFun (τ, y)) :=
                hv2.comp (contDiff_id.prodMk contDiff_const)
              rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv] at hcd2
              exact (hcd2.2.2.continuous_deriv le_rfl).intervalIntegrable _ _)
          have hwl : w.toFun (-R' - 1, y) = 0 := hw_out _ (by rw [abs_of_neg (by linarith [le_max_right R 1])]; linarith)
          have hwr : w.toFun (R' + 1, y) = 0 := hw_out _ (by rw [abs_of_pos (by linarith [le_max_right R 1])]; linarith)
          rw [hwl, hwr, zero_mul, zero_mul, sub_zero] at hftc
          have heq1 : ∫ t : ℝ, pdT v.toFun (t, y) * pdT w.toFun (t, y) =
              ∫ t in (-R' - 1)..(R' + 1), pdT w.toFun (t, y) * pdT v.toFun (t, y) := by
            rw [intervalIntegral.integral_of_le (by linarith [le_max_right R 1])]
            symm; rw [← integral_indicator measurableSet_Ioc]
            refine integral_congr_ae (Eventually.of_forall fun t => ?_)
            by_cases ht : t ∈ Set.Ioc (-R' - 1) (R' + 1)
            · rw [Set.indicator_of_mem ht]; ring
            · rw [Set.indicator_of_notMem ht]
              have hgt : R' < |t| := by
                rcases le_or_gt t (-R' - 1) with hle | hgt
                · rw [abs_of_neg (by linarith [le_max_right R 1])]; linarith
                · have : R' + 1 < t := by by_contra hle; push Not at hle; exact ht ⟨hgt, hle⟩
                  rw [abs_of_pos (by linarith [le_max_right R 1])]; linarith
              have hev : (fun s => w.toFun (s, y)) =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
                Filter.eventually_of_mem (isOpen_lt continuous_const continuous_abs |>.mem_nhds hgt) fun s hs => hw_out s hs
              have h0 : pdT w.toFun (t, y) = 0 := by rw [← (hd_w t).deriv, hev.deriv_eq, deriv_const]
              simp [h0]
          have heq2 : ∫ t : ℝ, deriv (fun s => deriv (fun τ => v.toFun (τ, y)) s) t * w.toFun (t, y) =
              ∫ t in (-R' - 1)..(R' + 1), w.toFun (t, y) * deriv (fun s => deriv (fun τ => v.toFun (τ, y)) s) t := by
            rw [intervalIntegral.integral_of_le (by linarith [le_max_right R 1])]
            symm; rw [← integral_indicator measurableSet_Ioc]
            refine integral_congr_ae (Eventually.of_forall fun t => ?_)
            by_cases ht : t ∈ Set.Ioc (-R' - 1) (R' + 1)
            · rw [Set.indicator_of_mem ht]; ring
            · rw [Set.indicator_of_notMem ht]
              have hgt : R' < |t| := by
                rcases le_or_gt t (-R' - 1) with hle | hgt
                · rw [abs_of_neg (by linarith [le_max_right R 1])]; linarith
                · have : R' + 1 < t := by by_contra hle; push Not at hle; exact ht ⟨hgt, hle⟩
                  rw [abs_of_pos (by linarith [le_max_right R 1])]; linarith
              simp [hw_out t hgt]
          dsimp only; rw [heq1, heq2]; linarith
        · have hcd1 : ContDiff ℝ (1 : WithTop ℕ∞) (fun q : SlabPoint k => fderiv ℝ v.toFun q (1, 0)) :=
            (hv2.fderiv_right (by norm_num)).clm_apply contDiff_const
          have hc : Continuous (fun p : SlabPoint k => deriv (fun s => deriv (fun τ => v.toFun (τ, p.2)) s) p.1) := by
            have heq : (fun p : SlabPoint k => deriv (fun s => deriv (fun τ => v.toFun (τ, p.2)) s) p.1) =
                fun p => fderiv ℝ (fun q => fderiv ℝ v.toFun q (1, 0)) p (1, 0) := by
              ext p
              have hdt : ∀ s, deriv (fun τ => v.toFun (τ, p.2)) s = fderiv ℝ v.toFun (s, p.2) (1, 0) := fun s =>
                ((hv1.differentiable one_ne_zero (s, p.2)).hasFDerivAt.comp_hasDerivAt s
                  (show HasDerivAt (fun τ : ℝ => (τ, p.2)) ((1 : ℝ), (0 : Euc k)) s from
                    (hasDerivAt_id s).prodMk (hasDerivAt_const s p.2))).deriv
              simp_rw [hdt]
              exact ((hcd1.differentiable one_ne_zero p).hasFDerivAt.comp_hasDerivAt p.1
                (show HasDerivAt (fun τ : ℝ => (τ, p.2)) ((1 : ℝ), (0 : Euc k)) p.1 from
                  (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv
            rw [heq]; exact (hcd1.continuous_fderiv one_ne_zero).clm_apply continuous_const
          exact (hc.mul w.contDiff.continuous).integrable_of_hasCompactSupport w.hasCompactSupport.mul_left
        · exact (((hv1.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
            ((hw1.continuous_fderiv one_ne_zero).clm_apply continuous_const)).integrable_of_hasCompactSupport
            (HasCompactSupport.comp_left (w.hasCompactSupport.fderiv ℝ)
              (g := fun L : SlabPoint k →L[ℝ] ℝ => L (1, 0)) rfl).mul_left
      have hY : ∀ i : Fin k, ∫ p : SlabPoint k, pdY i v.toFun p * pdY i w.toFun p =
          -∫ p : SlabPoint k, fderiv ℝ (fun z => fderiv ℝ (fun y => v.toFun (p.1, y)) z (EuclideanSpace.single i 1)) p.2
            (EuclideanSpace.single i 1) * w.toFun p := fun i => by
        rw [Measure.volume_eq_prod, integral_prod, integral_prod]
        · rw [← integral_neg]; refine integral_congr_ae (Eventually.of_forall fun t => ?_)
          have hcs_w : HasCompactSupport (fun y : Euc k => w.toFun (t, y)) :=
            HasCompactSupport.of_support_subset_isCompact (w.hasCompactSupport.image continuous_snd)
              fun y hy => ⟨(t, y), subset_tsupport _ hy, rfl⟩
          have hdw : ∀ y, fderiv ℝ (fun z => w.toFun (t, z)) y (EuclideanSpace.single i (1 : ℝ)) = pdY i w.toFun (t, y) := fun y => by
            have hd := (hw1.differentiable one_ne_zero (t, y)).hasFDerivAt.comp y ((hasFDerivAt_const t y).prodMk (hasFDerivAt_id y))
            change HasFDerivAt (fun z : Euc k => w.toFun (t, z)) _ y at hd
            simpa [pdY] using congrArg (fun L : Euc k →L[ℝ] ℝ => L (EuclideanSpace.single i (1 : ℝ))) hd.fderiv
          have hdv : ∀ y, fderiv ℝ (fun z => v.toFun (t, z)) y (EuclideanSpace.single i (1 : ℝ)) = pdY i v.toFun (t, y) := fun y => by
            have hd := (hv1.differentiable one_ne_zero (t, y)).hasFDerivAt.comp y ((hasFDerivAt_const t y).prodMk (hasFDerivAt_id y))
            change HasFDerivAt (fun z : Euc k => v.toFun (t, z)) _ y at hd
            simpa [pdY] using congrArg (fun L : Euc k →L[ℝ] ℝ => L (EuclideanSpace.single i (1 : ℝ))) hd.fderiv
          have hmul_c : (fun y => pdY i v.toFun (t, y) * pdY i w.toFun (t, y)) =
              fun y => pdY i w.toFun (t, y) * fderiv ℝ (fun z => v.toFun (t, z)) y (EuclideanSpace.single i (1 : ℝ)) := by
            ext y; rw [hdv]; ring
          have hcd1_v : ContDiff ℝ (1 : WithTop ℕ∞) (fun z : Euc k => fderiv ℝ (fun y => v.toFun (t, y)) z (EuclideanSpace.single i (1 : ℝ))) :=
            (((v.contDiff.comp (contDiff_const.prodMk contDiff_id)).of_le (show (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).fderiv_right
              (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const
          have h1' := ibp_euc_dir (v := fun y => w.toFun (t, y))
            (w := fun y => fderiv ℝ (fun z => v.toFun (t, z)) y (EuclideanSpace.single i (1 : ℝ)))
            ((w.contDiff.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)) hcs_w
            hcd1_v (EuclideanSpace.single i (1 : ℝ))
          simp_rw [hdw] at h1'
          dsimp only; rw [hmul_c, h1']; congr 1; refine integral_congr_ae (Eventually.of_forall fun y => by ring)
        · have hcd1 : ContDiff ℝ (1 : WithTop ℕ∞) (fun q : SlabPoint k => fderiv ℝ v.toFun q (0, EuclideanSpace.single i 1)) :=
            (hv2.fderiv_right (by norm_num)).clm_apply contDiff_const
          have hc : Continuous (fun p : SlabPoint k => fderiv ℝ (fun z => fderiv ℝ (fun y => v.toFun (p.1, y)) z
              (EuclideanSpace.single i 1)) p.2 (EuclideanSpace.single i 1)) := by
            have heq : (fun p : SlabPoint k => fderiv ℝ (fun z => fderiv ℝ (fun y => v.toFun (p.1, y)) z
                (EuclideanSpace.single i 1)) p.2 (EuclideanSpace.single i 1)) =
                fun p => fderiv ℝ (fun q => fderiv ℝ v.toFun q (0, EuclideanSpace.single i 1)) p (0, EuclideanSpace.single i 1) := by
              ext p
              have hdy : ∀ z, fderiv ℝ (fun y => v.toFun (p.1, y)) z (EuclideanSpace.single i 1) =
                  fderiv ℝ v.toFun (p.1, z) (0, EuclideanSpace.single i 1) := fun z => by
                have hd := (hv1.differentiable one_ne_zero (p.1, z)).hasFDerivAt.comp z ((hasFDerivAt_const p.1 z).prodMk (hasFDerivAt_id z))
                exact congrArg (fun L : Euc k →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) hd.fderiv
              simp_rw [hdy]
              have hd2 := (hcd1.differentiable one_ne_zero p).hasFDerivAt.comp p.2 ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2))
              exact congrArg (fun L : Euc k →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) hd2.fderiv
            rw [heq]; exact (hcd1.continuous_fderiv one_ne_zero).clm_apply continuous_const
          exact (hc.mul w.contDiff.continuous).integrable_of_hasCompactSupport w.hasCompactSupport.mul_left
        · exact (((hv1.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
            ((hw1.continuous_fderiv one_ne_zero).clm_apply continuous_const)).integrable_of_hasCompactSupport
            (HasCompactSupport.comp_left (w.hasCompactSupport.fderiv ℝ)
              (g := fun L : SlabPoint k →L[ℝ] ℝ => L (0, EuclideanSpace.single i 1)) rfl).mul_left
      unfold slabForm gradInner
      have hInt_T : Integrable (fun p => pdT v.toFun p * pdT w.toFun p) :=
        (((hv1.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
          ((hw1.continuous_fderiv one_ne_zero).clm_apply continuous_const)).integrable_of_hasCompactSupport
          (HasCompactSupport.comp_left (w.hasCompactSupport.fderiv ℝ)
            (g := fun L : SlabPoint k →L[ℝ] ℝ => L (1, 0)) rfl).mul_left
      have hInt_Yi : ∀ i : Fin k, Integrable (fun p => pdY i v.toFun p * pdY i w.toFun p) := fun i =>
        (((hv1.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
          ((hw1.continuous_fderiv one_ne_zero).clm_apply continuous_const)).integrable_of_hasCompactSupport
          (HasCompactSupport.comp_left (w.hasCompactSupport.fderiv ℝ)
            (g := fun L : SlabPoint k →L[ℝ] ℝ => L (0, EuclideanSpace.single i 1)) rfl).mul_left
      have hInt_E : Integrable (fun p => E * (v.toFun p * w.toFun p)) :=
        ((v.contDiff.continuous.mul w.contDiff.continuous).integrable_of_hasCompactSupport w.hasCompactSupport.mul_left).const_mul E
      have hInt_Y : Integrable (fun p => ∑ i : Fin k, pdY i v.toFun p * pdY i w.toFun p) :=
        integrable_finset_sum_shared Finset.univ fun i _ => hInt_Yi i
      have hInt_TY : Integrable (fun p => pdT v.toFun p * pdT w.toFun p + ∑ i : Fin k, pdY i v.toFun p * pdY i w.toFun p) :=
        hInt_T.add hInt_Y
      rw [integral_sub hInt_TY hInt_E, integral_add hInt_T hInt_Y,
        integral_finset_sum_shared Finset.univ fun i _ => hInt_Yi i, hT]
      simp_rw [hY]
      have hI_t : Integrable (fun p : SlabPoint k => deriv (fun s => deriv (fun τ => v.toFun (τ, p.2)) s) p.1 * w.toFun p) := by
        have hcd1 : ContDiff ℝ (1 : WithTop ℕ∞) (fun q : SlabPoint k => fderiv ℝ v.toFun q (1, 0)) :=
          (hv2.fderiv_right (by norm_num)).clm_apply contDiff_const
        have hc : Continuous (fun p : SlabPoint k => deriv (fun s => deriv (fun τ => v.toFun (τ, p.2)) s) p.1) := by
          have heq : (fun p : SlabPoint k => deriv (fun s => deriv (fun τ => v.toFun (τ, p.2)) s) p.1) =
              fun p => fderiv ℝ (fun q => fderiv ℝ v.toFun q (1, 0)) p (1, 0) := by
            ext p
            have hdt : ∀ s, deriv (fun τ => v.toFun (τ, p.2)) s = fderiv ℝ v.toFun (s, p.2) (1, 0) := fun s =>
              ((hv1.differentiable one_ne_zero (s, p.2)).hasFDerivAt.comp_hasDerivAt s
                (show HasDerivAt (fun τ : ℝ => (τ, p.2)) ((1 : ℝ), (0 : Euc k)) s from
                  (hasDerivAt_id s).prodMk (hasDerivAt_const s p.2))).deriv
            simp_rw [hdt]
            exact ((hcd1.differentiable one_ne_zero p).hasFDerivAt.comp_hasDerivAt p.1
              (show HasDerivAt (fun τ : ℝ => (τ, p.2)) ((1 : ℝ), (0 : Euc k)) p.1 from
                (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv
          rw [heq]; exact (hcd1.continuous_fderiv one_ne_zero).clm_apply continuous_const
        exact (hc.mul w.contDiff.continuous).integrable_of_hasCompactSupport w.hasCompactSupport.mul_left
      have hI_yi : ∀ i : Fin k, Integrable (fun p : SlabPoint k =>
          fderiv ℝ (fun z => fderiv ℝ (fun y => v.toFun (p.1, y)) z (EuclideanSpace.single i 1)) p.2
            (EuclideanSpace.single i 1) * w.toFun p) := fun i => by
        have hcd1 : ContDiff ℝ (1 : WithTop ℕ∞) (fun q : SlabPoint k => fderiv ℝ v.toFun q (0, EuclideanSpace.single i 1)) :=
          (hv2.fderiv_right (by norm_num)).clm_apply contDiff_const
        have hc : Continuous (fun p : SlabPoint k => fderiv ℝ (fun z => fderiv ℝ (fun y => v.toFun (p.1, y)) z
            (EuclideanSpace.single i 1)) p.2 (EuclideanSpace.single i 1)) := by
          have heq : (fun p : SlabPoint k => fderiv ℝ (fun z => fderiv ℝ (fun y => v.toFun (p.1, y)) z
              (EuclideanSpace.single i 1)) p.2 (EuclideanSpace.single i 1)) =
              fun p => fderiv ℝ (fun q => fderiv ℝ v.toFun q (0, EuclideanSpace.single i 1)) p (0, EuclideanSpace.single i 1) := by
            ext p
            have hdy : ∀ z, fderiv ℝ (fun y => v.toFun (p.1, y)) z (EuclideanSpace.single i 1) =
                fderiv ℝ v.toFun (p.1, z) (0, EuclideanSpace.single i 1) := fun z => by
              have hd := (hv1.differentiable one_ne_zero (p.1, z)).hasFDerivAt.comp z ((hasFDerivAt_const p.1 z).prodMk (hasFDerivAt_id z))
              exact congrArg (fun L : Euc k →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) hd.fderiv
            simp_rw [hdy]
            have hd2 := (hcd1.differentiable one_ne_zero p).hasFDerivAt.comp p.2 ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2))
            exact congrArg (fun L : Euc k →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) hd2.fderiv
          rw [heq]; exact (hcd1.continuous_fderiv one_ne_zero).clm_apply continuous_const
        exact (hc.mul w.contDiff.continuous).integrable_of_hasCompactSupport w.hasCompactSupport.mul_left
      rw [Finset.sum_neg_distrib, ← integral_finset_sum_shared Finset.univ fun i _ => hI_yi i]
      have hcomb : ((-∫ p, deriv (fun s => deriv (fun τ => v.toFun (τ, p.2)) s) p.1 * w.toFun p) +
          (-∫ p, ∑ i : Fin k, fderiv ℝ (fun z => fderiv ℝ (fun y => v.toFun (p.1, y)) z (EuclideanSpace.single i 1)) p.2
            (EuclideanSpace.single i 1) * w.toFun p)) -
          ∫ p, E * (v.toFun p * w.toFun p) =
          ∫ p, (-(deriv (fun s => deriv (fun τ => v.toFun (τ, p.2)) s) p.1 * w.toFun p) -
            (∑ i : Fin k, fderiv ℝ (fun z => fderiv ℝ (fun y => v.toFun (p.1, y)) z (EuclideanSpace.single i 1)) p.2
              (EuclideanSpace.single i 1) * w.toFun p) - E * (v.toFun p * w.toFun p)) := by
        have hI_t_neg : Integrable (fun p : SlabPoint k => -(deriv (fun s => deriv (fun τ => v.toFun (τ, p.2)) s) p.1 * w.toFun p)) := hI_t.neg
        have hI_y : Integrable (fun p => ∑ i : Fin k,
            fderiv ℝ (fun z => fderiv ℝ (fun y => v.toFun (p.1, y)) z (EuclideanSpace.single i 1)) p.2
              (EuclideanSpace.single i 1) * w.toFun p) :=
          integrable_finset_sum_shared Finset.univ fun i _ => hI_yi i
        have hI_ty : Integrable (fun p => -(deriv (fun s => deriv (fun τ => v.toFun (τ, p.2)) s) p.1 * w.toFun p) -
            ∑ i : Fin k, fderiv ℝ (fun z => fderiv ℝ (fun y => v.toFun (p.1, y)) z (EuclideanSpace.single i 1)) p.2
              (EuclideanSpace.single i 1) * w.toFun p) :=
          hI_t_neg.sub hI_y
        rw [integral_sub hI_ty hInt_E, integral_sub hI_t_neg hI_y, integral_neg]; ring
      rw [hcomb]; refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      simp only [Lv, lapPlane, sub_mul, neg_mul, Finset.sum_mul]; ring
  -- Step 2: Plug in u = m_val j, and evaluate ∫_{(0,a)×C} Lv * (sFunc - α) * boxSine_j by classical 1D FTC!
  rw [hQ_eq_L2 (m_val j), L2.inner_def]
  have hae_m : (fun p : SlabPoint k =>
      ⟪(Lv_lp : SlabPoint k → ℝ) p, (toL2SlabCLM k a (boxSlab a c₀ c₁) (m_val j) : SlabPoint k → ℝ) p⟫) =ᵐ[volume]
      (Set.Ioo 0 a ×ˢ openBox c₀ c₁).indicator
        (fun p => Lv p * ((sFunc E a p.1 (boxFreq c₀ c₁ j) - α p.1) * boxSine c₀ c₁ j p.2)) := by
    filter_upwards [MemLp.coeFn_toLp hLv_mem, hm j] with p h1 h2
    rw [h1, h2, slabInterior_boxSlab ha c₀ c₁, RCLike.inner_apply, conj_trivial]
    by_cases hp : p ∈ Set.Ioo 0 a ×ˢ openBox c₀ c₁
    · simp only [Set.indicator_of_mem hp, a, rα, α]; ring
    · simp [hp]
  rw [integral_congr_ae hae_m, integral_indicator (measurableSet_Ioo.prod (measurableSet_openBox c₀ c₁))]
  -- On (0, a) × openBox c₀ c₁, integrate by parts:
  -- ∫_{(0,a)×C} Lv * (sFunc * boxSine_j) = -gFunc E a r_j * ∫_C v(a, y) boxSine_j(y) dy
  -- and ∫_{(0,a)×C} Lv * (-α * boxSine_j) = -∫_{(0,a)×C} (gradInner v (α * boxSine_j) - E v (α * boxSine_j))!
  -- Both follow from ONE 1D-IBP lemma for ANY C² function φ(t) on [0, a] with φ(a) = 0:
  have h1d_box_ibp : ∀ (φ : ℝ → ℝ), ContDiff ℝ (2 : WithTop ℕ∞) φ → φ a = 0 →
      ∫ p in Set.Ioo 0 a ×ˢ openBox c₀ c₁, Lv p * (φ p.1 * boxSine c₀ c₁ j p.2) =
        (∫ p in Set.Ioo 0 a ×ˢ openBox c₀ c₁,
          v.toFun p * (-(deriv (deriv φ) p.1) + ((boxFreq c₀ c₁ j) ^ 2 - E) * φ p.1) * boxSine c₀ c₁ j p.2) +
        deriv φ a * ∫ y in openBox c₀ c₁, v.toFun (a, y) * boxSine c₀ c₁ j y := by
    intro φ hφ_cd hφa
    have hφ1 : ContDiff ℝ (1 : WithTop ℕ∞) φ := hφ_cd.of_le (by norm_num)
    have hφ'_cd : ContDiff ℝ (1 : WithTop ℕ∞) (deriv φ) := by
      rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv] at hφ_cd; exact hφ_cd.2.2
    have hK_box : IsCompact (Set.Icc 0 a ×ˢ (WithLp.toLp 2 '' Set.univ.pi (fun i : Fin k => Set.Icc (c₀ i) (c₁ i)))) :=
      isCompact_Icc.prod ((isCompact_univ_pi fun i => isCompact_Icc).image (PiLp.continuous_toLp 2 _))
    have hsub_box : Set.Ioo 0 a ×ˢ openBox c₀ c₁ ⊆
        Set.Icc 0 a ×ˢ (WithLp.toLp 2 '' Set.univ.pi (fun i : Fin k => Set.Icc (c₀ i) (c₁ i))) :=
      Set.prod_mono Ioo_subset_Icc_self fun y hy => ⟨WithLp.ofLp y, fun i _ => ⟨(hy i).1.le, (hy i).2.le⟩, rfl⟩
    -- Notice v(0, y) = 0 and ∂_t v(0, y) = 0 for ALL y ∈ Euc k (since tsupport v ⊆ slabInterior l O_ch ⊆ (0, l) × univ)!
    have hv_zero_0 : ∀ y : Euc k, v.toFun (0, y) = 0 ∧ deriv (fun τ => v.toFun (τ, y)) 0 = 0 := fun y => by
      have hnot : (0, y) ∉ tsupport v.toFun := fun hm => by
        have := v.tsupport_subset hm; exact lt_irrefl 0 this.2.1.1
      have hev : v.toFun =ᶠ[𝓝 ((0 : ℝ), y)] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
      have hev1 : (fun τ : ℝ => v.toFun (τ, y)) =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℝ) :=
        ((continuous_id.prodMk continuous_const).continuousAt (x := (0 : ℝ))).eventually hev
      exact ⟨hev1.self_of_nhds, by rw [hev1.deriv_eq, deriv_const]⟩
    -- Split Lv into (-v_tt) + (-lap_y v) + (-E v)
    have hv2 := v.contDiff.of_le (show (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)
    have hv1 := v.contDiff.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)
    have hvtt_cont : Continuous (fun p : SlabPoint k => deriv (fun s => deriv (fun τ => v.toFun (τ, p.2)) s) p.1) := by
      have hcd1 : ContDiff ℝ (1 : WithTop ℕ∞) (fun q : SlabPoint k => fderiv ℝ v.toFun q (1, 0)) :=
        (hv2.fderiv_right (by norm_num)).clm_apply contDiff_const
      have heq : (fun p : SlabPoint k => deriv (fun s => deriv (fun τ => v.toFun (τ, p.2)) s) p.1) =
          fun p => fderiv ℝ (fun q => fderiv ℝ v.toFun q (1, 0)) p (1, 0) := by
        ext p
        have hdt : ∀ s, deriv (fun τ => v.toFun (τ, p.2)) s = fderiv ℝ v.toFun (s, p.2) (1, 0) := fun s =>
          ((hv1.differentiable one_ne_zero (s, p.2)).hasFDerivAt.comp_hasDerivAt s
            (show HasDerivAt (fun τ : ℝ => (τ, p.2)) ((1 : ℝ), (0 : Euc k)) s from
              (hasDerivAt_id s).prodMk (hasDerivAt_const s p.2))).deriv
        simp_rw [hdt]
        exact ((hcd1.differentiable one_ne_zero p).hasFDerivAt.comp_hasDerivAt p.1
          (show HasDerivAt (fun τ : ℝ => (τ, p.2)) ((1 : ℝ), (0 : Euc k)) p.1 from
            (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv
      rw [heq]; exact (hcd1.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hlapv_cont : Continuous (fun p : SlabPoint k => lapPlane (fun y => v.toFun (p.1, y)) p.2) := by
      have heq : (fun p : SlabPoint k => lapPlane (fun y => v.toFun (p.1, y)) p.2) =
          fun p => ∑ i : Fin k, fderiv ℝ (fun q => fderiv ℝ v.toFun q (0, EuclideanSpace.single i 1)) p
            (0, EuclideanSpace.single i 1) := by
        ext p; unfold lapPlane; refine Finset.sum_congr rfl fun i _ => ?_
        have hdy : ∀ z, fderiv ℝ (fun y => v.toFun (p.1, y)) z (EuclideanSpace.single i 1) =
            fderiv ℝ v.toFun (p.1, z) (0, EuclideanSpace.single i 1) := fun z => by
          have hd := (hv1.differentiable one_ne_zero (p.1, z)).hasFDerivAt.comp z ((hasFDerivAt_const p.1 z).prodMk (hasFDerivAt_id z))
          exact congrArg (fun L : Euc k →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) hd.fderiv
        simp_rw [hdy]
        have hcd1 : ContDiff ℝ (1 : WithTop ℕ∞) (fun q : SlabPoint k => fderiv ℝ v.toFun q (0, EuclideanSpace.single i 1)) :=
          (hv2.fderiv_right (by norm_num)).clm_apply contDiff_const
        have hd2 := (hcd1.differentiable one_ne_zero p).hasFDerivAt.comp p.2 ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2))
        exact congrArg (fun L : Euc k →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) hd2.fderiv
      rw [heq]; refine continuous_finset_sum_loc' (Finset.univ : Finset (Fin k)) _ fun i _ => ?_
      have hcd1 : ContDiff ℝ (1 : WithTop ℕ∞) (fun q : SlabPoint k => fderiv ℝ v.toFun q (0, EuclideanSpace.single i 1)) :=
        (hv2.fderiv_right (by norm_num)).clm_apply contDiff_const
      exact (hcd1.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hcont_φb : Continuous (fun p : SlabPoint k => φ p.1 * boxSine c₀ c₁ j p.2) :=
      (hφ_cd.continuous.comp continuous_fst).mul ((contDiff_boxSine c₀ c₁ j).continuous.comp continuous_snd)
    -- Term 1: ∫_{(0,a)×C} (-v_tt) * φ * boxSine_j = ∫_{(0,a)×C} v * (-φ'') * boxSine_j + φ'(a) ∫_C v(a,y) boxSine_j(y)
    have hpart_t : ∫ p in Set.Ioo 0 a ×ˢ openBox c₀ c₁,
        (-(deriv (fun s => deriv (fun τ => v.toFun (τ, p.2)) s) p.1)) * (φ p.1 * boxSine c₀ c₁ j p.2) =
        (∫ p in Set.Ioo 0 a ×ˢ openBox c₀ c₁, v.toFun p * (-(deriv (deriv φ) p.1)) * boxSine c₀ c₁ j p.2) +
        deriv φ a * ∫ y in openBox c₀ c₁, v.toFun (a, y) * boxSine c₀ c₁ j y := by
      have hI1 : IntegrableOn (fun p : SlabPoint k => -(deriv (fun s => deriv (fun τ => v.toFun (τ, p.2)) s) p.1) *
          (φ p.1 * boxSine c₀ c₁ j p.2)) (Set.Ioo 0 a ×ˢ openBox c₀ c₁) :=
        ((hvtt_cont.neg.mul hcont_φb).continuousOn.integrableOn_compact hK_box).mono_set hsub_box
      have hI2 : IntegrableOn (fun p : SlabPoint k => v.toFun p * (-(deriv (deriv φ) p.1)) * boxSine c₀ c₁ j p.2)
          (Set.Ioo 0 a ×ˢ openBox c₀ c₁) :=
        (((v.contDiff.continuous.mul ((hφ'_cd.continuous_deriv le_rfl).neg.comp continuous_fst)).mul
          ((contDiff_boxSine c₀ c₁ j).continuous.comp continuous_snd)).continuousOn.integrableOn_compact hK_box).mono_set hsub_box
      have hI1' : Integrable (fun p : SlabPoint k => -(deriv (fun s => deriv (fun τ => v.toFun (τ, p.2)) s) p.1) *
          (φ p.1 * boxSine c₀ c₁ j p.2)) ((volume.restrict (Set.Ioo 0 a)).prod (volume.restrict (openBox c₀ c₁))) := by
        rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
      have hI2' : Integrable (fun p : SlabPoint k => v.toFun p * (-(deriv (deriv φ) p.1)) * boxSine c₀ c₁ j p.2)
          ((volume.restrict (Set.Ioo 0 a)).prod (volume.restrict (openBox c₀ c₁))) := by
        rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
        integral_prod_symm _ hI1', integral_prod_symm _ hI2']
      have hslice : ∀ y : Euc k,
          ∫ t in Set.Ioo 0 a, (-(deriv (fun s => deriv (fun τ => v.toFun (τ, y)) s) t)) * (φ t * boxSine c₀ c₁ j y) =
          (∫ t in Set.Ioo 0 a, v.toFun (t, y) * (-(deriv (deriv φ) t)) * boxSine c₀ c₁ j y) +
          deriv φ a * (v.toFun (a, y) * boxSine c₀ c₁ j y) := fun y => by
        rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ha.le,
          ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ha.le]
        have hcd2_vy : ContDiff ℝ (2 : WithTop ℕ∞) (fun τ => v.toFun (τ, y)) :=
          hv2.comp (contDiff_id.prodMk contDiff_const)
        have hvy1 : ContDiff ℝ (1 : WithTop ℕ∞) (deriv (fun τ => v.toFun (τ, y))) := by
          rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv] at hcd2_vy; exact hcd2_vy.2.2
        -- 1st IBP: ∫_0^a v'' φ = [v' φ]_0^a - ∫_0^a v' φ' = 0 - ∫_0^a v' φ'
        have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := a)
          (u := fun t => deriv (fun τ => v.toFun (τ, y)) t)
          (u' := fun t => deriv (fun s => deriv (fun τ => v.toFun (τ, y)) s) t)
          (v := φ) (v' := deriv φ)
          (fun t _ => (hvy1.differentiable one_ne_zero t).hasDerivAt)
          (fun t _ => (hφ1.differentiable one_ne_zero t).hasDerivAt)
          ((hvy1.continuous_deriv le_rfl).intervalIntegrable 0 a)
          ((hφ1.continuous_deriv le_rfl).intervalIntegrable 0 a)
        -- 2nd IBP: ∫_0^a v' φ' = [v φ']_0^a - ∫_0^a v φ'' = v(a,y) φ'(a) - ∫_0^a v φ''
        have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := a)
          (u := fun t => v.toFun (t, y))
          (u' := fun t => deriv (fun τ => v.toFun (τ, y)) t)
          (v := deriv φ) (v' := deriv (deriv φ))
          (fun t _ => ((hcd2_vy.of_le (by norm_num)).differentiable one_ne_zero t).hasDerivAt)
          (fun t _ => (hφ'_cd.differentiable one_ne_zero t).hasDerivAt)
          (hvy1.continuous.intervalIntegrable 0 a)
          ((hφ'_cd.continuous_deriv le_rfl).intervalIntegrable 0 a)
        rw [(hv_zero_0 y).2, hφa, mul_zero, zero_mul, sub_zero] at hibp1
        rw [(hv_zero_0 y).1, zero_mul, sub_zero] at hibp2
        have h1d : ∫ t in (0 : ℝ)..a, (-(deriv (fun s => deriv (fun τ => v.toFun (τ, y)) s) t)) * φ t =
            (∫ t in (0 : ℝ)..a, v.toFun (t, y) * (-(deriv (deriv φ) t))) + deriv φ a * v.toFun (a, y) := by
          have ha1 : ∫ t in (0 : ℝ)..a, (-(deriv (fun s => deriv (fun τ => v.toFun (τ, y)) s) t)) * φ t =
              -(∫ t in (0 : ℝ)..a, deriv (fun s => deriv (fun τ => v.toFun (τ, y)) s) t * φ t) := by
            simp_rw [neg_mul]; exact intervalIntegral.integral_neg
          have ha2 : ∫ t in (0 : ℝ)..a, v.toFun (t, y) * (-(deriv (deriv φ) t)) =
              -(∫ t in (0 : ℝ)..a, v.toFun (t, y) * deriv (deriv φ) t) := by
            simp_rw [mul_neg]; exact intervalIntegral.integral_neg
          have hc : ∫ t in (0 : ℝ)..a, deriv (fun τ => v.toFun (τ, y)) t * deriv φ t =
              ∫ t in (0 : ℝ)..a, deriv (fun τ => v.toFun (τ, y)) t * deriv φ t := rfl
          linarith [ha1, ha2, hibp1, hibp2]
        have hmul1 : ∫ t in (0 : ℝ)..a, (-(deriv (fun s => deriv (fun τ => v.toFun (τ, y)) s) t)) * (φ t * boxSine c₀ c₁ j y) =
            (∫ t in (0 : ℝ)..a, (-(deriv (fun s => deriv (fun τ => v.toFun (τ, y)) s) t)) * φ t) * boxSine c₀ c₁ j y := by
          rw [← intervalIntegral.integral_mul_const]; refine intervalIntegral.integral_congr fun _ _ => by ring
        have hmul2 : ∫ t in (0 : ℝ)..a, v.toFun (t, y) * (-(deriv (deriv φ) t)) * boxSine c₀ c₁ j y =
            (∫ t in (0 : ℝ)..a, v.toFun (t, y) * (-(deriv (deriv φ) t))) * boxSine c₀ c₁ j y := by
          rw [← intervalIntegral.integral_mul_const]
        rw [hmul1, hmul2, h1d]; ring
      simp_rw [hslice]
      rw [integral_add hI2'.integral_prod_right]
      · rw [integral_const_mul]
      · have hK_y : IsCompact (WithLp.toLp 2 '' Set.univ.pi (fun i : Fin k => Set.Icc (c₀ i) (c₁ i))) :=
          (isCompact_univ_pi fun i => isCompact_Icc).image (PiLp.continuous_toLp 2 _)
        have hsub_y : openBox c₀ c₁ ⊆ WithLp.toLp 2 '' Set.univ.pi (fun i : Fin k => Set.Icc (c₀ i) (c₁ i)) :=
          fun y hy => ⟨WithLp.ofLp y, fun i _ => ⟨(hy i).1.le, (hy i).2.le⟩, rfl⟩
        exact ((continuous_const.mul ((v.contDiff.continuous.comp (continuous_const.prodMk continuous_id)).mul
          (contDiff_boxSine c₀ c₁ j).continuous)).continuousOn.integrableOn_compact hK_y).mono_set hsub_y
    -- Term 2: ∫_{(0,a)×C} (-lap_y v) * (φ * boxSine_j) = ∫_{(0,a)×C} v * (r_j² * φ * boxSine_j)!
    have hpart_y : ∫ p in Set.Ioo 0 a ×ˢ openBox c₀ c₁,
        (-lapPlane (fun y => v.toFun (p.1, y)) p.2) * (φ p.1 * boxSine c₀ c₁ j p.2) =
        ∫ p in Set.Ioo 0 a ×ˢ openBox c₀ c₁, v.toFun p * ((boxFreq c₀ c₁ j) ^ 2 * φ p.1) * boxSine c₀ c₁ j p.2 := by
      have hI1 : IntegrableOn (fun p : SlabPoint k => (-lapPlane (fun y => v.toFun (p.1, y)) p.2) *
          (φ p.1 * boxSine c₀ c₁ j p.2)) (Set.Ioo 0 a ×ˢ openBox c₀ c₁) :=
        ((hlapv_cont.neg.mul hcont_φb).continuousOn.integrableOn_compact hK_box).mono_set hsub_box
      have hI2 : IntegrableOn (fun p : SlabPoint k => v.toFun p * ((boxFreq c₀ c₁ j) ^ 2 * φ p.1) * boxSine c₀ c₁ j p.2)
          (Set.Ioo 0 a ×ˢ openBox c₀ c₁) :=
        (((v.contDiff.continuous.mul (continuous_const.mul (hφ_cd.continuous.comp continuous_fst))).mul
          ((contDiff_boxSine c₀ c₁ j).continuous.comp continuous_snd)).continuousOn.integrableOn_compact hK_box).mono_set hsub_box
      have hI1' : Integrable (fun p : SlabPoint k => (-lapPlane (fun y => v.toFun (p.1, y)) p.2) *
          (φ p.1 * boxSine c₀ c₁ j p.2)) ((volume.restrict (Set.Ioo 0 a)).prod (volume.restrict (openBox c₀ c₁))) := by
        rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
      have hI2' : Integrable (fun p : SlabPoint k => v.toFun p * ((boxFreq c₀ c₁ j) ^ 2 * φ p.1) * boxSine c₀ c₁ j p.2)
          ((volume.restrict (Set.Ioo 0 a)).prod (volume.restrict (openBox c₀ c₁))) := by
        rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
        integral_prod _ hI1', integral_prod _ hI2']
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
      -- Define vt ∈ C_c^∞(openBox c₀ c₁) equal to v(t, ·) on openBox c₀ c₁ and 0 outside!
      let vt : Euc k → ℝ := fun y => if y ∈ openBox c₀ c₁ then v.toFun (t, y) else 0
      have hvt_cd : ContDiff ℝ (∞ : WithTop ℕ∞) vt := by
        rw [contDiff_iff_contDiffAt]
        intro y
        by_cases hy : y ∈ openBox c₀ c₁
        · have hev : vt =ᶠ[𝓝 y] fun z => v.toFun (t, z) :=
            Filter.eventually_of_mem ((isOpen_openBox c₀ c₁).mem_nhds hy) fun z hz => if_pos hz
          exact ((v.contDiff.comp (contDiff_const.prodMk contDiff_id)).contDiffAt).congr_of_eventuallyEq hev
        · by_cases hcl : y ∈ closure (openBox c₀ c₁)
          · have hfr : y ∈ frontier (openBox c₀ c₁) := ⟨hcl, by rw [(isOpen_openBox c₀ c₁).interior_eq]; exact hy⟩
            have hnot := hv_open_sep (t, y) ⟨ht.1.le, ht.2.le⟩ hfr
            have hev_v : v.toFun =ᶠ[𝓝 (t, y)] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
            have hev_y : (fun z => v.toFun (t, z)) =ᶠ[𝓝 y] 0 :=
              ((continuous_const.prodMk continuous_id).continuousAt (x := y)).eventually hev_v
            have hev : vt =ᶠ[𝓝 y] 0 := by
              filter_upwards [hev_y] with z hz; dsimp [vt]; split_ifs <;> [exact hz; rfl]
            exact contDiffAt_const.congr_of_eventuallyEq hev
          · have hev : vt =ᶠ[𝓝 y] 0 := by
              filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hcl] with z hz
              have hno : z ∉ openBox c₀ c₁ := fun h => hz (subset_closure h)
              simp [vt, hno]
            exact contDiffAt_const.congr_of_eventuallyEq hev
      have hvt_cs : HasCompactSupport vt :=
        HasCompactSupport.of_support_subset_isCompact (v.hasCompactSupport.image continuous_snd) fun y hy => by
          rw [Function.mem_support] at hy
          have hmem : y ∈ openBox c₀ c₁ := by by_contra h; exact hy (by simp [vt, h])
          exact ⟨(t, y), subset_tsupport _ (by simpa [vt, hmem] using hy), rfl⟩
      have hvt_supp : tsupport vt ⊆ openBox c₀ c₁ := hv_bdry t ⟨ht.1.le, ht.2.le⟩
      -- Apply boxCoeff_lapPlane to vt_tf : TestFnPlane k (openBox c₀ c₁)!
      let vt_tf : TestFnPlane k (openBox c₀ c₁) := ⟨vt, hvt_cd, hvt_cs, hvt_supp⟩
      have hcoeff := boxCoeff_lapPlane vt_tf j
      have hlap_eq : ∀ y ∈ openBox c₀ c₁, lapPlane vt y = lapPlane (fun z => v.toFun (t, z)) y := fun y hy => by
        have hev : vt =ᶠ[𝓝 y] fun z => v.toFun (t, z) :=
          Filter.eventually_of_mem ((isOpen_openBox c₀ c₁).mem_nhds hy) fun z hz => if_pos hz
        unfold lapPlane; refine Finset.sum_congr rfl fun i _ => ?_
        have hev1 : (fun z => fderiv ℝ vt z (EuclideanSpace.single i 1)) =ᶠ[𝓝 y]
            fun z => fderiv ℝ (fun w => v.toFun (t, w)) z (EuclideanSpace.single i 1) := by
          filter_upwards [hev.eventuallyEq_nhds] with z hz; rw [hz.fderiv_eq]
        rw [hev1.fderiv_eq]
      have h1 : ∫ y in openBox c₀ c₁, (-lapPlane (fun y => v.toFun (t, y)) y) * (φ t * boxSine c₀ c₁ j y) =
          -(φ t) * boxCoeff c₀ c₁ (lapPlane vt_tf.toFun) j := by
        unfold boxCoeff; rw [← integral_const_mul]
        refine setIntegral_congr_fun (measurableSet_openBox c₀ c₁) fun y hy => ?_
        dsimp [vt_tf]; rw [hlap_eq y hy]; ring
      have h2 : ∫ y in openBox c₀ c₁, v.toFun (t, y) * ((boxFreq c₀ c₁ j) ^ 2 * φ t) * boxSine c₀ c₁ j y =
          ((boxFreq c₀ c₁ j) ^ 2 * φ t) * boxCoeff c₀ c₁ vt_tf.toFun j := by
        unfold boxCoeff; rw [← integral_const_mul]
        refine setIntegral_congr_fun (measurableSet_openBox c₀ c₁) fun y hy => ?_
        simp [vt_tf, vt, hy]; ring
      rw [h1, h2, hcoeff]; ring
    -- Combine Term 1 + Term 2 + (-E v) term!
    have hI_t : IntegrableOn (fun p : SlabPoint k => -(deriv (fun s => deriv (fun τ => v.toFun (τ, p.2)) s) p.1) *
        (φ p.1 * boxSine c₀ c₁ j p.2)) (Set.Ioo 0 a ×ˢ openBox c₀ c₁) :=
      ((hvtt_cont.neg.mul hcont_φb).continuousOn.integrableOn_compact hK_box).mono_set hsub_box
    have hI_y : IntegrableOn (fun p : SlabPoint k => (-lapPlane (fun y => v.toFun (p.1, y)) p.2) *
        (φ p.1 * boxSine c₀ c₁ j p.2)) (Set.Ioo 0 a ×ˢ openBox c₀ c₁) :=
      ((hlapv_cont.neg.mul hcont_φb).continuousOn.integrableOn_compact hK_box).mono_set hsub_box
    have hI_e : IntegrableOn (fun p : SlabPoint k => (-E * v.toFun p) * (φ p.1 * boxSine c₀ c₁ j p.2))
        (Set.Ioo 0 a ×ˢ openBox c₀ c₁) :=
      (((continuous_const.mul v.contDiff.continuous).mul hcont_φb).continuousOn.integrableOn_compact hK_box).mono_set hsub_box
    have hI_rt : IntegrableOn (fun p : SlabPoint k => v.toFun p * (-(deriv (deriv φ) p.1)) * boxSine c₀ c₁ j p.2)
        (Set.Ioo 0 a ×ˢ openBox c₀ c₁) :=
      (((v.contDiff.continuous.mul ((hφ'_cd.continuous_deriv le_rfl).neg.comp continuous_fst)).mul
        ((contDiff_boxSine c₀ c₁ j).continuous.comp continuous_snd)).continuousOn.integrableOn_compact hK_box).mono_set hsub_box
    have hI_ry : IntegrableOn (fun p : SlabPoint k => v.toFun p * ((boxFreq c₀ c₁ j) ^ 2 * φ p.1) * boxSine c₀ c₁ j p.2)
        (Set.Ioo 0 a ×ˢ openBox c₀ c₁) :=
      (((v.contDiff.continuous.mul (continuous_const.mul (hφ_cd.continuous.comp continuous_fst))).mul
        ((contDiff_boxSine c₀ c₁ j).continuous.comp continuous_snd)).continuousOn.integrableOn_compact hK_box).mono_set hsub_box
    have hI_ty : IntegrableOn (fun p : SlabPoint k =>
        -(deriv (fun s => deriv (fun τ => v.toFun (τ, p.2)) s) p.1) * (φ p.1 * boxSine c₀ c₁ j p.2) +
        (-lapPlane (fun y => v.toFun (p.1, y)) p.2) * (φ p.1 * boxSine c₀ c₁ j p.2)) (Set.Ioo 0 a ×ˢ openBox c₀ c₁) :=
      hI_t.add hI_y
    have hsplit_lhs : ∫ p in Set.Ioo 0 a ×ˢ openBox c₀ c₁, Lv p * (φ p.1 * boxSine c₀ c₁ j p.2) =
        (∫ p in Set.Ioo 0 a ×ˢ openBox c₀ c₁, -(deriv (fun s => deriv (fun τ => v.toFun (τ, p.2)) s) p.1) * (φ p.1 * boxSine c₀ c₁ j p.2)) +
        (∫ p in Set.Ioo 0 a ×ˢ openBox c₀ c₁, (-lapPlane (fun y => v.toFun (p.1, y)) p.2) * (φ p.1 * boxSine c₀ c₁ j p.2)) +
        (∫ p in Set.Ioo 0 a ×ˢ openBox c₀ c₁, (-E * v.toFun p) * (φ p.1 * boxSine c₀ c₁ j p.2)) := by
      rw [← integral_add hI_t hI_y, ← integral_add hI_ty hI_e]
      refine setIntegral_congr_fun (measurableSet_Ioo.prod (measurableSet_openBox c₀ c₁)) fun p _ => by
        dsimp [Lv]; ring
    have hI_rty : IntegrableOn (fun p : SlabPoint k =>
        v.toFun p * (-(deriv (deriv φ) p.1)) * boxSine c₀ c₁ j p.2 +
        v.toFun p * ((boxFreq c₀ c₁ j) ^ 2 * φ p.1) * boxSine c₀ c₁ j p.2) (Set.Ioo 0 a ×ˢ openBox c₀ c₁) :=
      hI_rt.add hI_ry
    have hsplit_rhs : ∫ p in Set.Ioo 0 a ×ˢ openBox c₀ c₁,
        v.toFun p * (-(deriv (deriv φ) p.1) + ((boxFreq c₀ c₁ j) ^ 2 - E) * φ p.1) * boxSine c₀ c₁ j p.2 =
        (∫ p in Set.Ioo 0 a ×ˢ openBox c₀ c₁, v.toFun p * (-(deriv (deriv φ) p.1)) * boxSine c₀ c₁ j p.2) +
        (∫ p in Set.Ioo 0 a ×ˢ openBox c₀ c₁, v.toFun p * ((boxFreq c₀ c₁ j) ^ 2 * φ p.1) * boxSine c₀ c₁ j p.2) +
        (∫ p in Set.Ioo 0 a ×ˢ openBox c₀ c₁, (-E * v.toFun p) * (φ p.1 * boxSine c₀ c₁ j p.2)) := by
      rw [← integral_add hI_rt hI_ry, ← integral_add hI_rty hI_e]
      refine setIntegral_congr_fun (measurableSet_Ioo.prod (measurableSet_openBox c₀ c₁)) fun p _ => by ring
    rw [hsplit_lhs, hpart_t, hpart_y, hsplit_rhs]; ring
  -- Apply h1d_box_ibp to φ₁(t) = sFunc E a t (boxFreq c₀ c₁ j) and φ₂(t) = α t!
  have hs_ibp := h1d_box_ibp (fun t => sFunc E a t (boxFreq c₀ c₁ j)) ((contDiff_sFunc E a _).of_le (by simp)) (sFunc_top E a _)
  have hs_zero : ∀ p : SlabPoint k,
      v.toFun p * (-(deriv (deriv (fun s => sFunc E a s (boxFreq c₀ c₁ j))) p.1) +
        ((boxFreq c₀ c₁ j) ^ 2 - E) * sFunc E a p.1 (boxFreq c₀ c₁ j)) * boxSine c₀ c₁ j p.2 = 0 := fun p => by
    rw [deriv_deriv_sFunc]; ring
  simp_rw [hs_zero, integral_zero, zero_add, (hasDerivAt_sFunc_top E a (boxFreq c₀ c₁ j)).deriv] at hs_ibp
  have hα_ibp := h1d_box_ibp α (hα_cd.of_le (by simp)) hα_a
  rw [hα'_a, zero_mul, add_zero] at hα_ibp
  -- Combine: ∫ Lv * (sFunc - α) * boxSine_j + ∫ v * (-α'' + (r_j² - E) α) * boxSine_j = hs_ibp!
  have hK_box : IsCompact (Set.Icc 0 a ×ˢ (WithLp.toLp 2 '' Set.univ.pi (fun i : Fin k => Set.Icc (c₀ i) (c₁ i)))) :=
    isCompact_Icc.prod ((isCompact_univ_pi fun i => isCompact_Icc).image (PiLp.continuous_toLp 2 _))
  have hsub_box : Set.Ioo 0 a ×ˢ openBox c₀ c₁ ⊆
      Set.Icc 0 a ×ˢ (WithLp.toLp 2 '' Set.univ.pi (fun i : Fin k => Set.Icc (c₀ i) (c₁ i))) :=
    Set.prod_mono Ioo_subset_Icc_self fun y hy => ⟨WithLp.ofLp y, fun i _ => ⟨(hy i).1.le, (hy i).2.le⟩, rfl⟩
  have hI_s : IntegrableOn (fun p : SlabPoint k => Lv p * (sFunc E a p.1 (boxFreq c₀ c₁ j) * boxSine c₀ c₁ j p.2))
      (Set.Ioo 0 a ×ˢ openBox c₀ c₁) :=
    ((hLv_cont.mul (((contDiff_sFunc E a _).continuous.comp continuous_fst).mul
      ((contDiff_boxSine c₀ c₁ j).continuous.comp continuous_snd))).continuousOn.integrableOn_compact hK_box).mono_set hsub_box
  have hI_α : IntegrableOn (fun p : SlabPoint k => Lv p * (α p.1 * boxSine c₀ c₁ j p.2))
      (Set.Ioo 0 a ×ˢ openBox c₀ c₁) :=
    ((hLv_cont.mul ((hα_cd.continuous.comp continuous_fst).mul
      ((contDiff_boxSine c₀ c₁ j).continuous.comp continuous_snd))).continuousOn.integrableOn_compact hK_box).mono_set hsub_box
  have hsub_int : ∫ p in Set.Ioo 0 a ×ˢ openBox c₀ c₁,
      Lv p * ((sFunc E a p.1 (boxFreq c₀ c₁ j) - α p.1) * boxSine c₀ c₁ j p.2) =
      (∫ p in Set.Ioo 0 a ×ˢ openBox c₀ c₁, Lv p * (sFunc E a p.1 (boxFreq c₀ c₁ j) * boxSine c₀ c₁ j p.2)) -
      (∫ p in Set.Ioo 0 a ×ˢ openBox c₀ c₁, Lv p * (α p.1 * boxSine c₀ c₁ j p.2)) := by
    rw [← integral_sub hI_s hI_α]
    refine setIntegral_congr_fun (measurableSet_Ioo.prod (measurableSet_openBox c₀ c₁)) fun p _ => by ring
  rw [hsub_int, ← hα_ibp, sub_add_cancel, hs_ibp]

/-- Bottom-half Dirichlet correction in a 2-layer chamber slab `O_ch`:
for `f : TestFnPlane k U₀` supported in lower chamber `openBox c₀ c₁`, the sum
`u₀ = embedH10Sub hsub_lo u₀_box + midRiesz (l/2) O_ch (K_{C_s} f)` satisfies
`IsDirichletCorrection k E l O_ch η₀ u₀`, and `u₀_box` has zero trace on `{t = l/2}`. -/
lemma chamber_dirichletCorr_bottom {k : ℕ} {E l : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2)
    {U₀ C_union W D_union Uₗ : Set (Euc k)}
    (hU₀C : U₀ ⊆ C_union) (hUₗD : Uₗ ⊆ D_union) (hWC : W ⊆ C_union) (hWD : W ⊆ D_union)
    {c₀ c₁ : Fin k → ℝ} (hcc : ∀ i, c₀ i < c₁ i)
    (hCs_sub : openBox c₀ c₁ ⊆ C_union)
    (hCs_sep : frontier (openBox c₀ c₁) ∩ C_union = ∅)
    (f : TestFnPlane k U₀) (hf_in : tsupport f.toFun ⊆ openBox c₀ c₁) :
    let O_ch := chamberSlab l U₀ C_union W D_union Uₗ
    let a := l / 2
    let rα := min (a / 4) (1 / 2)
    let η₀ : SlabPoint k → ℝ := fun p => etaCutoff (p.1 / rα) * f.toFun p.2
    let kf_fun : Euc k → ℝ := (openBox c₀ c₁).indicator fun z => ∫ y : Euc k, boxKernel E a c₀ c₁ z y * f.toFun y
    ∀ (hkf : MemLp kf_fun 2 volume),
      ∃ u₀_box : H10Space k a (boxSlab a c₀ c₁),
        have hsub_lo : slabInterior a (boxSlab a c₀ c₁) ⊆ slabInterior l O_ch := by
          rw [slabInterior_boxSlab (half_pos hl) c₀ c₁, slabInterior_chamberSlab_eq hl hU₀C hUₗD hWC hWD]
          intro p hp; exact Or.inl (Or.inl ⟨hp.1, hCs_sub hp.2⟩)
        IsDirichletCorrection k E l O_ch η₀
          (embedH10Sub hsub_lo u₀_box + midRiesz hl hE (a := a) (half_pos hl).le (by dsimp [a]; linarith) O_ch (hkf.toLp kf_fun)) ∧
        SobolevTrace.traceAtCLM hl O_ch (t := a) (half_pos hl).le (by dsimp [a]; linarith) (embedH10Sub hsub_lo u₀_box) = 0 := by
  intro O_ch a rα η₀ kf_fun hkf
  have ha : 0 < a := half_pos hl
  have hal : a ≤ l := by dsimp [a]; linarith
  have hEa : E < Real.pi ^ 2 / a ^ 2 := by
    have hpi : 0 < Real.pi ^ 2 / l ^ 2 := by positivity
    have h4 : Real.pi ^ 2 / a ^ 2 = 4 * (Real.pi ^ 2 / l ^ 2) := by dsimp [a]; field_simp [hl.ne']; ring
    linarith
  have hG_eq : slabInterior l O_ch =
      (Set.Ioo 0 a ×ˢ C_union) ∪ ({a} ×ˢ W) ∪ (Set.Ioo a l ×ˢ D_union) :=
    slabInterior_chamberSlab_eq hl hU₀C hUₗD hWC hWD
  have hsub_lo : slabInterior a (boxSlab a c₀ c₁) ⊆ slabInterior l O_ch := by
    rw [slabInterior_boxSlab ha c₀ c₁, hG_eq]
    intro p hp; exact Or.inl (Or.inl ⟨hp.1, hCs_sub hp.2⟩)
  have hrα_pos : 0 < rα := lt_min (by positivity) (by norm_num)
  have hrα_le_a4 : rα ≤ a / 4 := min_le_left _ _
  have hrα_le_half : rα ≤ 1 / 2 := min_le_right _ _
  have hrα_le_l8 : rα ≤ l / 8 := by dsimp [a] at hrα_le_a4; linarith
  let α : ℝ → ℝ := fun t => etaCutoff (t / rα)
  have hα_cd : ContDiff ℝ (∞ : WithTop ℕ∞) α := contDiff_etaCutoff.comp (contDiff_id.div_const rα)
  have hα_supp : tsupport α ⊆ Set.Icc (-rα) rα :=
    closure_minimal (fun t ht => by
      rw [Function.mem_support] at ht; constructor
      · by_contra hlt; push Not at hlt; exact ht (etaCutoff_eq_zero_of_le ((div_le_iff₀ hrα_pos).mpr (by linarith)))
      · by_contra hgt; push Not at hgt; exact ht (etaCutoff_eq_zero_of_ge ((one_le_div hrα_pos).mpr (by linarith))))
      isClosed_Icc
  have hη₀_supp : tsupport η₀ ⊆ Set.Icc (-rα) rα ×ˢ tsupport f.toFun :=
    closure_minimal (fun p hp => by
      rw [Function.mem_support] at hp
      exact ⟨hα_supp (subset_tsupport _ (left_ne_zero_of_mul hp)), subset_tsupport _ (right_ne_zero_of_mul hp)⟩)
      (isClosed_Icc.prod (isClosed_tsupport _))
  let f' : TestFnPlane k (sectionAt O_ch 0) :=
    ⟨f.toFun, f.contDiff, f.hasCompactSupport, by rw [sectionAt_chamberSlab_zero hl]; exact f.tsupport_subset⟩
  have hη₀_lift : IsEndLifting k l O_ch 0 f'.toFun η₀ :=
    ⟨(hα_cd.comp contDiff_fst).mul (f.contDiff.comp contDiff_snd),
     HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.prod f.hasCompactSupport) (subset_closure.trans hη₀_supp),
     fun p hp => Or.inl (Or.inl (Or.inl (Or.inl ⟨⟨by linarith [(hη₀_supp hp).1.1, hrα_le_half],
       by dsimp [a] at hrα_le_a4; linarith [(hη₀_supp hp).1.2, hrα_le_a4]⟩, f.tsupport_subset (hη₀_supp hp).2⟩))),
     fun y => by simp [η₀, etaCutoff_zero, f'],
     fun y => by
       have hge : (1 : ℝ) ≤ l / rα := (one_le_div hrα_pos).mpr (by linarith [hrα_le_l8])
       simp [η₀, etaCutoff_eq_zero_of_ge hge],
     fun p hp => by rw [sub_zero, abs_lt]; constructor <;> linarith [(hη₀_supp hp).1.1, (hη₀_supp hp).1.2, hrα_le_l8]⟩
  let f_box : TestFnPlane k (openBox c₀ c₁) := ⟨f.toFun, f.contDiff, f.hasCompactSupport, hf_in⟩
  obtain ⟨C_lo, m_lo, _, hmlo_norm, hmlo_L2, _⟩ := exists_boxModes ha hEa hcc
  obtain ⟨Cf_dec_raw, _, hCf_dec_raw⟩ := boxCoeff_decay hcc f_box (k + 2)
  set Cf_dec := Cf_dec_raw + 1
  have hCf_dec : ∀ j : Fin k → ℕ, |boxCoeff c₀ c₁ f.toFun j| ≤ Cf_dec / (1 + (boxFreq c₀ c₁ j) ^ 2) ^ (k + 2) := fun j =>
    (le_div_iff₀ (by positivity)).mpr ((hCf_dec_raw j).trans (by dsimp [Cf_dec]; linarith))
  have hsumm_lo : Summable (fun j : Fin k → ℕ => boxCoeff c₀ c₁ f.toFun j • m_lo j) := by
    refine Summable.of_norm_bounded (g := fun j => Cf_dec * C_lo * 2 * ((1 + (boxFreq c₀ c₁ j) ^ 2) ^ k)⁻¹)
      ((summable_inv_one_add_boxFreq_pow hcc).mul_left _) fun j => ?_
    rw [norm_smul, Real.norm_eq_abs]
    have h3 : 1 + boxFreq c₀ c₁ j ≤ 2 * (1 + (boxFreq c₀ c₁ j) ^ 2) := by nlinarith [sq_nonneg (boxFreq c₀ c₁ j)]
    have h4 : 1 ≤ 1 + (boxFreq c₀ c₁ j) ^ 2 := by nlinarith [sq_nonneg (boxFreq c₀ c₁ j)]
    have hpow : (1 + (boxFreq c₀ c₁ j) ^ 2) ^ (k + 2) =
        (1 + (boxFreq c₀ c₁ j) ^ 2) ^ k * (1 + (boxFreq c₀ c₁ j) ^ 2) * (1 + (boxFreq c₀ c₁ j) ^ 2) := by ring
    calc |boxCoeff c₀ c₁ f.toFun j| * ‖m_lo j‖
        ≤ (Cf_dec / (1 + (boxFreq c₀ c₁ j) ^ 2) ^ (k + 2)) * (C_lo * (1 + boxFreq c₀ c₁ j)) :=
          mul_le_mul (hCf_dec j) (hmlo_norm j) (norm_nonneg _) (by positivity)
      _ ≤ (Cf_dec / (1 + (boxFreq c₀ c₁ j) ^ 2) ^ (k + 2)) * (C_lo * (2 * (1 + (boxFreq c₀ c₁ j) ^ 2))) := by gcongr
      _ = Cf_dec * C_lo * 2 * ((1 + (boxFreq c₀ c₁ j) ^ 2) ^ k)⁻¹ * (1 + (boxFreq c₀ c₁ j) ^ 2)⁻¹ := by
          rw [hpow]; field_simp [show (1 + (boxFreq c₀ c₁ j) ^ 2) ≠ 0 by positivity]
      _ ≤ Cf_dec * C_lo * 2 * ((1 + (boxFreq c₀ c₁ j) ^ 2) ^ k)⁻¹ * 1 := by
          gcongr; exact inv_le_one_of_one_le₀ h4
      _ = _ := mul_one _
  let u₀_box : H10Space k a (boxSlab a c₀ c₁) := ∑' j : Fin k → ℕ, boxCoeff c₀ c₁ f.toFun j • m_lo j
  refine ⟨u₀_box, ?_, ?_⟩
  · intro v
    rw [map_add, midRiesz_spec]
    have hv_sep : ∀ p : SlabPoint k, p.1 ∈ Set.Icc (0 : ℝ) a → p.2 ∈ frontier (openBox c₀ c₁) → p ∉ tsupport v.toFun := by
      intro p hp1 hpfr hm
      have hpG := v.tsupport_subset hm
      rw [hG_eq] at hpG
      rcases hpG with (⟨_, hCmem⟩ | ⟨_, hWmem⟩) | ⟨⟨hgt, _⟩, _⟩
      · exact Set.eq_empty_iff_forall_notMem.mp hCs_sep p.2 ⟨hpfr, hCmem⟩
      · exact Set.eq_empty_iff_forall_notMem.mp hCs_sep p.2 ⟨hpfr, hWC hWmem⟩
      · linarith [hp1.2]
    have hv_bdry : ∀ t ∈ Set.Icc (0 : ℝ) a,
        tsupport (fun y => if y ∈ openBox c₀ c₁ then v.toFun (t, y) else 0) ⊆ openBox c₀ c₁ := by
      intro t ht y hy
      have hsub_cl : tsupport (fun z => if z ∈ openBox c₀ c₁ then v.toFun (t, z) else 0) ⊆ closure (openBox c₀ c₁) :=
        closure_minimal (fun z hz => by
          rw [Function.mem_support] at hz
          by_contra hnot; exact hz (by simp [show z ∉ openBox c₀ c₁ from fun h => hnot (subset_closure h)]))
          isClosed_closure
      by_contra hnot
      have hfr : y ∈ frontier (openBox c₀ c₁) := ⟨hsub_cl hy, by rw [(isOpen_openBox c₀ c₁).interior_eq]; exact hnot⟩
      have hev_v : v.toFun =ᶠ[𝓝 (t, y)] 0 := notMem_tsupport_iff_eventuallyEq.mp (hv_sep (t, y) ht hfr)
      have hev_y : (fun z => v.toFun (t, z)) =ᶠ[𝓝 y] 0 :=
        ((continuous_const.prodMk continuous_id).continuousAt (x := y)).eventually hev_v
      have hev0 : (fun z => if z ∈ openBox c₀ c₁ then v.toFun (t, z) else 0) =ᶠ[𝓝 y] 0 :=
        hev_y.mono fun z hz => by dsimp only; split_ifs <;> [exact hz; rfl]
      exact (notMem_tsupport_iff_eventuallyEq.mpr hev0) hy
    have hsum_Q := hsumm_lo.hasSum.map ((energyForm k E l O_ch (toH10 v)).comp (embedH10Sub hsub_lo))
      ((energyForm k E l O_ch (toH10 v)).comp (embedH10Sub hsub_lo)).continuous
    have hmode_eq : ∀ j : Fin k → ℕ,
        energyForm k E l O_ch (toH10 v) (embedH10Sub hsub_lo (m_lo j)) =
          -(∫ p in Set.Ioo 0 a ×ˢ openBox c₀ c₁,
              v.toFun p * (-(deriv (deriv α) p.1) + ((boxFreq c₀ c₁ j) ^ 2 - E) * α p.1) * boxSine c₀ c₁ j p.2) -
          gFunc E a (boxFreq c₀ c₁ j) * ∫ y in openBox c₀ c₁, v.toFun (a, y) * boxSine c₀ c₁ j y := fun j => by
      have h1 := chamber_mode_middle_ibp hl hE hcc hsub_lo hmlo_L2 v hv_bdry hv_sep j
      dsimp only [a, rα, α] at h1 ⊢
      linarith
    have hcd2_α : ContDiff ℝ (2 : WithTop ℕ∞) α := hα_cd.of_le (by simp)
    have hcont_α'' : Continuous (deriv (deriv α)) := by
      rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv] at hcd2_α
      exact hcd2_α.2.2.continuous_deriv le_rfl
    set M_sin : ℝ := ∏ i : Fin k, Real.sqrt (2 / (c₁ i - c₀ i))
    have hM_nn : 0 ≤ M_sin := Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _
    have hpartA : HasSum (fun j : Fin k → ℕ =>
        boxCoeff c₀ c₁ f.toFun j *
          -(∫ p in Set.Ioo 0 a ×ˢ openBox c₀ c₁,
              v.toFun p * (-(deriv (deriv α) p.1) + ((boxFreq c₀ c₁ j) ^ 2 - E) * α p.1) * boxSine c₀ c₁ j p.2))
        (-slabForm E v.toFun η₀) := by
      let u_dummy := dirichletCorrOf hl hE ⟨η₀, hη₀_lift.1, hη₀_lift.2.1, hη₀_lift.2.2.1⟩
      have hu_dummy : IsDirichletCorrection k E l O_ch η₀ u_dummy :=
        dirichletCorrOf_spec hl hE ⟨η₀, hη₀_lift.1, hη₀_lift.2.1, hη₀_lift.2.2.1⟩
      have hlap_η := energyForm_eq_integral_laplacian hα_cd
        (HasCompactSupport.of_support_subset_isCompact isCompact_Icc (subset_closure.trans hα_supp))
        f' hu_dummy (toH10 v)
      rw [SobolevSlab.energyForm_symm, hu_dummy v] at hlap_η
      rw [hlap_η]
      have hterm_rew : ∀ j : Fin k → ℕ,
          boxCoeff c₀ c₁ f.toFun j *
            -(∫ p in Set.Ioo 0 a ×ˢ openBox c₀ c₁,
                v.toFun p * (-(deriv (deriv α) p.1) + ((boxFreq c₀ c₁ j) ^ 2 - E) * α p.1) * boxSine c₀ c₁ j p.2) =
          ∫ p in Set.Ioo 0 a ×ˢ openBox c₀ c₁,
            boxCoeff c₀ c₁ f.toFun j *
              (v.toFun p * (deriv (deriv α) p.1 + E * α p.1 - (boxFreq c₀ c₁ j) ^ 2 * α p.1) * boxSine c₀ c₁ j p.2) := fun j => by
        rw [← integral_neg, ← integral_const_mul]
        refine setIntegral_congr_fun (measurableSet_Ioo.prod (measurableSet_openBox c₀ c₁)) fun p _ => by ring
      simp_rw [hterm_rew]
      have hts_meas : MeasurableSet (tsupport v.toFun) := (isClosed_tsupport _).measurableSet
      have hts_fin : volume (tsupport v.toFun) < ⊤ := v.hasCompactSupport.measure_lt_top
      obtain ⟨Mv, hMv⟩ := (v.contDiff.continuous.abs.mul
        (((hcont_α''.abs.add ((continuous_const (y := E)).mul hα_cd.continuous).abs).add hα_cd.continuous.abs).comp continuous_fst)).bounded_above_of_compact_support
        v.hasCompactSupport.norm.mul_right
      have hdom_j : ∀ j : Fin k → ℕ, ∀ p : SlabPoint k,
          |boxCoeff c₀ c₁ f.toFun j *
            (v.toFun p * (deriv (deriv α) p.1 + E * α p.1 - (boxFreq c₀ c₁ j) ^ 2 * α p.1) * boxSine c₀ c₁ j p.2)| ≤
          (tsupport v.toFun).indicator (fun _ => Cf_dec * max Mv 0 * M_sin * ((1 + (boxFreq c₀ c₁ j) ^ 2) ^ k)⁻¹) p := fun j p => by
        by_cases hp : p ∈ tsupport v.toFun
        · rw [Set.indicator_of_mem hp]
          have h1 : |v.toFun p * (deriv (deriv α) p.1 + E * α p.1 - (boxFreq c₀ c₁ j) ^ 2 * α p.1)| ≤
              max Mv 0 * (1 + (boxFreq c₀ c₁ j) ^ 2) := by
            have hbd : |v.toFun p| * (|deriv (deriv α) p.1| + |E * α p.1| + |α p.1|) ≤ Mv := by
              have h0 := hMv p
              change ‖|v.toFun p| * (|deriv (deriv α) p.1| + |E * α p.1| + |α p.1|)‖ ≤ Mv at h0
              rwa [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (by positivity))] at h0
            have htri : |deriv (deriv α) p.1 + E * α p.1 - (boxFreq c₀ c₁ j) ^ 2 * α p.1| ≤
                (|deriv (deriv α) p.1| + |E * α p.1| + |α p.1|) * (1 + (boxFreq c₀ c₁ j) ^ 2) := by
              have ha1 : |deriv (deriv α) p.1 + E * α p.1 - (boxFreq c₀ c₁ j) ^ 2 * α p.1| ≤
                  |deriv (deriv α) p.1| + |E * α p.1| + (boxFreq c₀ c₁ j) ^ 2 * |α p.1| := by
                calc _ ≤ |deriv (deriv α) p.1 + E * α p.1| + |(boxFreq c₀ c₁ j) ^ 2 * α p.1| := abs_sub _ _
                  _ ≤ |deriv (deriv α) p.1| + |E * α p.1| + (boxFreq c₀ c₁ j) ^ 2 * |α p.1| := by
                      rw [abs_mul, abs_of_nonneg (sq_nonneg (boxFreq c₀ c₁ j))]; gcongr; exact abs_add_le _ _
              nlinarith [sq_nonneg (boxFreq c₀ c₁ j), abs_nonneg (deriv (deriv α) p.1),
                abs_nonneg (E * α p.1), abs_nonneg (α p.1)]
            rw [abs_mul]
            calc |v.toFun p| * |deriv (deriv α) p.1 + E * α p.1 - (boxFreq c₀ c₁ j) ^ 2 * α p.1|
                ≤ |v.toFun p| * ((|deriv (deriv α) p.1| + |E * α p.1| + |α p.1|) * (1 + (boxFreq c₀ c₁ j) ^ 2)) :=
                  mul_le_mul_of_nonneg_left htri (abs_nonneg _)
              _ = (|v.toFun p| * (|deriv (deriv α) p.1| + |E * α p.1| + |α p.1|)) * (1 + (boxFreq c₀ c₁ j) ^ 2) := by ring
              _ ≤ max Mv 0 * (1 + (boxFreq c₀ c₁ j) ^ 2) :=
                  mul_le_mul_of_nonneg_right (hbd.trans (le_max_left _ _)) (by positivity)
          have hpow : (1 + (boxFreq c₀ c₁ j) ^ 2) ^ (k + 2) =
              (1 + (boxFreq c₀ c₁ j) ^ 2) ^ k * (1 + (boxFreq c₀ c₁ j) ^ 2) ^ 2 := by ring
          have hge1 : 1 ≤ 1 + (boxFreq c₀ c₁ j) ^ 2 := by nlinarith [sq_nonneg (boxFreq c₀ c₁ j)]
          calc |boxCoeff c₀ c₁ f.toFun j * (v.toFun p *
                (deriv (deriv α) p.1 + E * α p.1 - (boxFreq c₀ c₁ j) ^ 2 * α p.1) * boxSine c₀ c₁ j p.2)|
              = |boxCoeff c₀ c₁ f.toFun j| * (|v.toFun p * (deriv (deriv α) p.1 + E * α p.1 -
                  (boxFreq c₀ c₁ j) ^ 2 * α p.1)| * |boxSine c₀ c₁ j p.2|) := by
                rw [abs_mul, abs_mul]
            _ ≤ (Cf_dec / (1 + (boxFreq c₀ c₁ j) ^ 2) ^ (k + 2)) * ((max Mv 0 * (1 + (boxFreq c₀ c₁ j) ^ 2)) * M_sin) :=
                mul_le_mul (hCf_dec j) (mul_le_mul h1 (abs_boxSine_le c₀ c₁ j p.2) (abs_nonneg _) (by positivity))
                  (by positivity) (by positivity)
            _ = Cf_dec * max Mv 0 * M_sin * ((1 + (boxFreq c₀ c₁ j) ^ 2) ^ k)⁻¹ * (1 + (boxFreq c₀ c₁ j) ^ 2)⁻¹ := by
                rw [hpow]; field_simp [show (1 + (boxFreq c₀ c₁ j) ^ 2) ≠ 0 by positivity]
            _ ≤ Cf_dec * max Mv 0 * M_sin * ((1 + (boxFreq c₀ c₁ j) ^ 2) ^ k)⁻¹ * 1 := by
                gcongr; exact inv_le_one_of_one_le₀ hge1
            _ = Cf_dec * max Mv 0 * M_sin * ((1 + (boxFreq c₀ c₁ j) ^ 2) ^ k)⁻¹ := mul_one _
        · rw [Set.indicator_of_notMem hp, image_eq_zero_of_notMem_tsupport hp]; simp
      have hhas_sum : Summable (fun j : Fin k → ℕ =>
          ∫ p in Set.Ioo 0 a ×ˢ openBox c₀ c₁,
            boxCoeff c₀ c₁ f.toFun j *
              (v.toFun p * (deriv (deriv α) p.1 + E * α p.1 - (boxFreq c₀ c₁ j) ^ 2 * α p.1) * boxSine c₀ c₁ j p.2)) := by
        refine Summable.of_norm_bounded (g := fun j => Cf_dec * max Mv 0 * M_sin * (volume (tsupport v.toFun)).toReal *
            ((1 + (boxFreq c₀ c₁ j) ^ 2) ^ k)⁻¹) ((summable_inv_one_add_boxFreq_pow hcc).mul_left _) fun j => ?_
        rw [Real.norm_eq_abs]
        calc |∫ p in Set.Ioo 0 a ×ˢ openBox c₀ c₁, _|
            ≤ ∫ p in Set.Ioo 0 a ×ˢ openBox c₀ c₁, |_| := abs_integral_le_integral_abs
          _ ≤ ∫ p in Set.Ioo 0 a ×ˢ openBox c₀ c₁,
                (tsupport v.toFun).indicator (fun _ => Cf_dec * max Mv 0 * M_sin * ((1 + (boxFreq c₀ c₁ j) ^ 2) ^ k)⁻¹) p := by
              refine setIntegral_mono_on ?_ ?_ (measurableSet_Ioo.prod (measurableSet_openBox c₀ c₁)) fun p _ => hdom_j j p
              · exact (((continuous_const.mul ((v.contDiff.continuous.mul (((hcont_α''.add (continuous_const.mul hα_cd.continuous)).sub
                  (continuous_const.mul hα_cd.continuous)).comp continuous_fst)).mul
                  ((contDiff_boxSine c₀ c₁ j).continuous.comp continuous_snd))).abs).integrable_of_hasCompactSupport
                  v.hasCompactSupport.mul_right.mul_right.mul_left.norm).integrableOn
              · exact ((integrableOn_const hts_fin.ne).integrable_indicator hts_meas).integrableOn
          _ ≤ ∫ p : SlabPoint k, (tsupport v.toFun).indicator (fun _ => Cf_dec * max Mv 0 * M_sin * ((1 + (boxFreq c₀ c₁ j) ^ 2) ^ k)⁻¹) p :=
              setIntegral_le_integral ((integrableOn_const hts_fin.ne).integrable_indicator hts_meas)
                (Eventually.of_forall fun p => by by_cases hp : p ∈ tsupport v.toFun <;> simp [hp]; positivity)
          _ = Cf_dec * max Mv 0 * M_sin * (volume (tsupport v.toFun)).toReal * ((1 + (boxFreq c₀ c₁ j) ^ 2) ^ k)⁻¹ := by
              rw [integral_indicator_const _ hts_meas, smul_eq_mul, Measure.real]; ring
      suffices htsum_eq_A : (∑' j : Fin k → ℕ, ∫ p in Set.Ioo 0 a ×ˢ openBox c₀ c₁,
          boxCoeff c₀ c₁ f.toFun j *
            (v.toFun p * (deriv (deriv α) p.1 + E * α p.1 - (boxFreq c₀ c₁ j) ^ 2 * α p.1) * boxSine c₀ c₁ j p.2)) =
          ∫ p : SlabPoint k, (toL2SlabCLM k l O_ch (toH10 v) : SlabPoint k → ℝ) p *
            (deriv (deriv α) p.1 * f'.toFun p.2 + α p.1 * (lapPlane f'.toFun p.2 + E * f'.toFun p.2)) by
        rw [← htsum_eq_A]; exact hhas_sum.hasSum
      have hswap : (∑' j : Fin k → ℕ, ∫ p in Set.Ioo 0 a ×ˢ openBox c₀ c₁,
          boxCoeff c₀ c₁ f.toFun j *
            (v.toFun p * (deriv (deriv α) p.1 + E * α p.1 - (boxFreq c₀ c₁ j) ^ 2 * α p.1) * boxSine c₀ c₁ j p.2)) =
          ∫ p in Set.Ioo 0 a ×ˢ openBox c₀ c₁, ∑' j : Fin k → ℕ,
            boxCoeff c₀ c₁ f.toFun j *
              (v.toFun p * (deriv (deriv α) p.1 + E * α p.1 - (boxFreq c₀ c₁ j) ^ 2 * α p.1) * boxSine c₀ c₁ j p.2) := by
        symm
        refine integral_tsum (fun j => ?_) ?_
        · exact (continuous_const.mul ((v.contDiff.continuous.mul (((hcont_α''.add (continuous_const.mul hα_cd.continuous)).sub
            (continuous_const.mul hα_cd.continuous)).comp continuous_fst)).mul
            ((contDiff_boxSine c₀ c₁ j).continuous.comp continuous_snd))).aestronglyMeasurable
        · have hle_j : ∀ j,
              ∫⁻ p in Set.Ioo 0 a ×ˢ openBox c₀ c₁, ‖boxCoeff c₀ c₁ f.toFun j *
                (v.toFun p * (deriv (deriv α) p.1 + E * α p.1 - (boxFreq c₀ c₁ j) ^ 2 * α p.1) * boxSine c₀ c₁ j p.2)‖ₑ ≤
              ENNReal.ofReal (Cf_dec * max Mv 0 * M_sin * ((1 + (boxFreq c₀ c₁ j) ^ 2) ^ k)⁻¹) * volume (tsupport v.toFun) := fun j => by
            calc ∫⁻ p in Set.Ioo 0 a ×ˢ openBox c₀ c₁, _
                ≤ ∫⁻ p : SlabPoint k, ‖boxCoeff c₀ c₁ f.toFun j *
                    (v.toFun p * (deriv (deriv α) p.1 + E * α p.1 - (boxFreq c₀ c₁ j) ^ 2 * α p.1) * boxSine c₀ c₁ j p.2)‖ₑ :=
                  setLIntegral_le_lintegral _ _
              _ ≤ ∫⁻ p : SlabPoint k, (tsupport v.toFun).indicator
                    (fun _ => ENNReal.ofReal (Cf_dec * max Mv 0 * M_sin * ((1 + (boxFreq c₀ c₁ j) ^ 2) ^ k)⁻¹)) p := by
                  refine lintegral_mono fun p => ?_
                  rw [Real.eNorm_eq_ofReal_abs]
                  by_cases hp : p ∈ tsupport v.toFun
                  · rw [Set.indicator_of_mem hp]; exact ENNReal.ofReal_le_ofReal (by simpa [hp] using hdom_j j p)
                  · rw [Set.indicator_of_notMem hp, image_eq_zero_of_notMem_tsupport hp]; simp
              _ = ENNReal.ofReal (Cf_dec * max Mv 0 * M_sin * ((1 + (boxFreq c₀ c₁ j) ^ 2) ^ k)⁻¹) * volume (tsupport v.toFun) :=
                  lintegral_indicator_const hts_meas _
          refine (lt_of_le_of_lt (tsum_le_tsum hle_j) ?_).ne
          rw [ENNReal.tsum_mul_right]
          refine ENNReal.mul_lt_top ?_ hts_fin
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) ((summable_inv_one_add_boxFreq_pow hcc).mul_left _)]
          exact ENNReal.ofReal_lt_top
      rw [hswap]
      have hsupp_in : ∀ p : SlabPoint k, p ∉ Set.Ioo 0 a ×ˢ openBox c₀ c₁ →
          v.toFun p * (deriv (deriv α) p.1 * f'.toFun p.2 + α p.1 * (lapPlane f'.toFun p.2 + E * f'.toFun p.2)) = 0 := fun p hp => by
        by_cases hnotv : p ∉ tsupport v.toFun
        · simp [image_eq_zero_of_notMem_tsupport hnotv]
        · push Not at hnotv
          have hpG := v.tsupport_subset hnotv
          by_cases hpt : p.1 < a
          · have hpy : p.2 ∉ openBox c₀ c₁ := fun h => hp ⟨⟨hpG.2.1.1, hpt⟩, h⟩
            have hnotf : p.2 ∉ tsupport f.toFun := fun hm => hpy (hf_in hm)
            have hevf : f.toFun =ᶠ[𝓝 p.2] 0 := notMem_tsupport_iff_eventuallyEq.mp hnotf
            have hlap0 : lapPlane f.toFun p.2 = 0 := by
              unfold lapPlane; refine Finset.sum_eq_zero fun i _ => ?_
              have h1 : (fun z => fderiv ℝ f.toFun z (EuclideanSpace.single i 1)) =ᶠ[𝓝 p.2] fun _ => (0 : ℝ) := by
                filter_upwards [hevf.eventuallyEq_nhds] with z hz; simp [hz.fderiv_eq]
              simp [h1.fderiv_eq]
            simp [f', hevf.self_of_nhds, hlap0]
          · push Not at hpt
            have hevα : α =ᶠ[𝓝 p.1] 0 := Filter.eventually_of_mem (Ioi_mem_nhds (show rα < p.1 by linarith [min_le_left (a / 4) (1 / 2)]))
              fun s hs => etaCutoff_eq_zero_of_ge ((one_le_div hrα_pos).mpr hs.le)
            have hα''0 : deriv (deriv α) p.1 = 0 := by
              have h1 : deriv α =ᶠ[𝓝 p.1] fun _ => (0 : ℝ) := by
                filter_upwards [hevα.eventuallyEq_nhds] with s hs; simp [hs.deriv_eq]
              simp [h1.deriv_eq]
            simp [hevα.self_of_nhds, hα''0]
      have hae_rhs : (fun p : SlabPoint k => (toL2SlabCLM k l O_ch (toH10 v) : SlabPoint k → ℝ) p *
          (deriv (deriv α) p.1 * f'.toFun p.2 + α p.1 * (lapPlane f'.toFun p.2 + E * f'.toFun p.2))) =ᵐ[volume]
          fun p => v.toFun p * (deriv (deriv α) p.1 * f'.toFun p.2 + α p.1 * (lapPlane f'.toFun p.2 + E * f'.toFun p.2)) := by
        filter_upwards [toL2SlabCLM_toH10 v] with p hp; rw [hp]
      rw [integral_congr_ae hae_rhs, ← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_in]
      refine setIntegral_congr_fun (measurableSet_Ioo.prod (measurableSet_openBox c₀ c₁)) fun p hp => ?_
      have hsum_f := hasSum_boxSine hcc f_box p.2 hp.2
      let lapF : TestFnPlane k (openBox c₀ c₁) :=
        { toFun := fun w => f_box.toFun w - (oneSubLap f_box).toFun w
          contDiff := f_box.contDiff.sub (oneSubLap f_box).contDiff
          hasCompactSupport := f_box.hasCompactSupport.sub (oneSubLap f_box).hasCompactSupport
          tsupport_subset := (tsupport_sub _ _).trans (Set.union_subset f_box.tsupport_subset (oneSubLap f_box).tsupport_subset) }
      have hlapF_eq : lapF.toFun = lapPlane f.toFun := by ext w; dsimp [lapF, oneSubLap, f_box]; ring
      have hsum_lap := hasSum_boxSine hcc lapF p.2 hp.2
      have hsum_lap' : HasSum (fun j : Fin k → ℕ => (-(boxFreq c₀ c₁ j) ^ 2 * boxCoeff c₀ c₁ f.toFun j) * boxSine c₀ c₁ j p.2)
          (lapPlane f.toFun p.2) := by
        rw [hlapF_eq] at hsum_lap; convert hsum_lap using 1; ext j; rw [boxCoeff_lapPlane f_box j]
      have hcomb := (hsum_f.mul_left (v.toFun p * (deriv (deriv α) p.1 + E * α p.1))).add
        (hsum_lap'.mul_left (v.toFun p * α p.1))
      have hrew_s : (fun j : Fin k → ℕ =>
          v.toFun p * (deriv (deriv α) p.1 + E * α p.1) * (boxCoeff c₀ c₁ f.toFun j * boxSine c₀ c₁ j p.2) +
          v.toFun p * α p.1 * (-(boxFreq c₀ c₁ j) ^ 2 * boxCoeff c₀ c₁ f.toFun j * boxSine c₀ c₁ j p.2)) =
          fun j => boxCoeff c₀ c₁ f.toFun j *
            (v.toFun p * (deriv (deriv α) p.1 + E * α p.1 - (boxFreq c₀ c₁ j) ^ 2 * α p.1) * boxSine c₀ c₁ j p.2) := by
        ext j; ring
      rw [hrew_s] at hcomb; rw [hcomb.tsum_eq]; dsimp [f']; ring
    have hpartB : HasSum (fun j : Fin k → ℕ =>
        boxCoeff c₀ c₁ f.toFun j * (-gFunc E a (boxFreq c₀ c₁ j) * ∫ y in openBox c₀ c₁, v.toFun (a, y) * boxSine c₀ c₁ j y))
        (-⟪hkf.toLp kf_fun, SobolevTrace.traceAtCLM hl O_ch (t := a) ha.le hal (toH10 v)⟫) := by
      have htr_eq : ⟪hkf.toLp kf_fun, SobolevTrace.traceAtCLM hl O_ch (t := a) ha.le hal (toH10 v)⟫ =
          ∫ z in openBox c₀ c₁, (∫ y : Euc k, boxKernel E a c₀ c₁ z y * f.toFun y) * v.toFun (a, z) := by
        rw [L2.inner_def]
        have hv_a_cs : HasCompactSupport (fun z : Euc k => v.toFun (a, z)) :=
          HasCompactSupport.of_support_subset_isCompact (v.hasCompactSupport.image continuous_snd)
            fun z hz => ⟨(a, z), subset_tsupport _ hz, rfl⟩
        have hv_a_mem : MemLp (fun z : Euc k => v.toFun (a, z)) 2 volume :=
          (v.contDiff.comp (contDiff_const.prodMk contDiff_id)).continuous.memLp_of_hasCompactSupport hv_a_cs
        have htr_coe : (SobolevTrace.traceAtCLM hl O_ch (t := a) ha.le hal (toH10 v) : Euc k → ℝ) =ᵐ[volume]
            fun z => v.toFun (a, z) := by
          rw [traceAtCLM_toH10_loc hl O_ch (t := a) ha.le hal v]
          exact MemLp.coeFn_toLp hv_a_mem
        have hae : (fun z : Euc k =>
            ⟪(hkf.toLp kf_fun : Euc k → ℝ) z, (SobolevTrace.traceAtCLM hl O_ch (t := a) ha.le hal (toH10 v) : Euc k → ℝ) z⟫) =ᵐ[volume]
            (openBox c₀ c₁).indicator (fun z => (∫ y : Euc k, boxKernel E a c₀ c₁ z y * f.toFun y) * v.toFun (a, z)) := by
          filter_upwards [MemLp.coeFn_toLp hkf, htr_coe] with z h1 h2
          rw [h1, h2, RCLike.inner_apply, conj_trivial]
          by_cases hz : z ∈ openBox c₀ c₁
          · simp only [kf_fun, Set.indicator_of_mem hz, a]; ring
          · simp [kf_fun, hz]
        rw [integral_congr_ae hae, integral_indicator (measurableSet_openBox c₀ c₁)]
      rw [htr_eq]
      obtain ⟨Ck, hCk_pos, hCk⟩ := boxKernel_summable_bound ha hEa hcc
      have hsumm_exp : Summable (fun j : Fin k → ℕ => Ck * Real.exp (-(a / 2) * boxFreq c₀ c₁ j)) := by
        simpa [pow_zero, one_mul] using (summable_pow_mul_exp_neg_boxFreq hcc (by positivity : 0 < a / 2) 0).mul_left Ck
      have hterm_eq : ∀ j : Fin k → ℕ,
          boxCoeff c₀ c₁ f.toFun j * (-gFunc E a (boxFreq c₀ c₁ j) * ∫ z in openBox c₀ c₁, v.toFun (a, z) * boxSine c₀ c₁ j z) =
          -∫ z in openBox c₀ c₁, (∫ y : Euc k, (gFunc E a (boxFreq c₀ c₁ j) * boxSine c₀ c₁ j z * boxSine c₀ c₁ j y) * f.toFun y) * v.toFun (a, z) := fun j => by
        have hcf : ∀ z, ∫ y : Euc k, (gFunc E a (boxFreq c₀ c₁ j) * boxSine c₀ c₁ j z * boxSine c₀ c₁ j y) * f.toFun y =
            gFunc E a (boxFreq c₀ c₁ j) * boxSine c₀ c₁ j z * boxCoeff c₀ c₁ f.toFun j := fun z => by
          have hrew : (fun y : Euc k => (gFunc E a (boxFreq c₀ c₁ j) * boxSine c₀ c₁ j z * boxSine c₀ c₁ j y) * f.toFun y) =
              fun y => (gFunc E a (boxFreq c₀ c₁ j) * boxSine c₀ c₁ j z) * (f.toFun y * boxSine c₀ c₁ j y) := by
            ext y; ring
          rw [hrew, integral_const_mul]; congr 1
          unfold boxCoeff; rw [← integral_indicator (measurableSet_openBox c₀ c₁)]
          refine integral_congr_ae (Eventually.of_forall fun y => ?_)
          by_cases hy : y ∈ openBox c₀ c₁
          · rw [Set.indicator_of_mem hy]
          · rw [Set.indicator_of_notMem hy]; dsimp only
            rw [image_eq_zero_of_notMem_tsupport (fun hm => hy (hf_in hm)), zero_mul]
        simp_rw [hcf]
        rw [← integral_neg]
        have hrew2 : (fun z : Euc k => -(gFunc E a (boxFreq c₀ c₁ j) * boxSine c₀ c₁ j z * boxCoeff c₀ c₁ f.toFun j * v.toFun (a, z))) =
            fun z => (boxCoeff c₀ c₁ f.toFun j * (-gFunc E a (boxFreq c₀ c₁ j))) * (v.toFun (a, z) * boxSine c₀ c₁ j z) := by
          ext z; ring
        rw [hrew2, integral_const_mul]; ring
      simp_rw [hterm_eq]
      have hIf : Integrable (fun y : Euc k => |f.toFun y|) :=
        f.contDiff.continuous.abs.integrable_of_hasCompactSupport f.hasCompactSupport.norm
      have hIv : Integrable (fun z : Euc k => |v.toFun (a, z)|) :=
        ((v.contDiff.comp (contDiff_const.prodMk contDiff_id)).continuous.abs).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact (v.hasCompactSupport.image continuous_snd)
            fun z hz => ⟨(a, z), subset_tsupport _ (by simpa using hz), rfl⟩)
      have hcont_inner : ∀ j : Fin k → ℕ,
          Continuous (fun z : Euc k => (∫ y : Euc k, (gFunc E a (boxFreq c₀ c₁ j) * boxSine c₀ c₁ j z * boxSine c₀ c₁ j y) * f.toFun y) * v.toFun (a, z)) := fun j => by
        have hrew : (fun z : Euc k => (∫ y : Euc k, (gFunc E a (boxFreq c₀ c₁ j) * boxSine c₀ c₁ j z * boxSine c₀ c₁ j y) * f.toFun y) * v.toFun (a, z)) =
            fun z => ((gFunc E a (boxFreq c₀ c₁ j) * boxSine c₀ c₁ j z) * (∫ y : Euc k, boxSine c₀ c₁ j y * f.toFun y)) * v.toFun (a, z) := by
          ext z; congr 1; rw [← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun y => by ring)
        rw [hrew]
        exact (((continuous_const.mul (contDiff_boxSine c₀ c₁ j).continuous).mul continuous_const).mul
          (v.contDiff.comp (contDiff_const.prodMk contDiff_id)).continuous)
      have hbd_j : ∀ j,
          |∫ z in openBox c₀ c₁, (∫ y : Euc k, (gFunc E a (boxFreq c₀ c₁ j) * boxSine c₀ c₁ j z * boxSine c₀ c₁ j y) * f.toFun y) * v.toFun (a, z)| ≤
          Ck * Real.exp (-(a / 2) * boxFreq c₀ c₁ j) * (∫ y : Euc k, |f.toFun y|) * (∫ z : Euc k, |v.toFun (a, z)|) := fun j => by
        calc |∫ z in openBox c₀ c₁, _|
            ≤ ∫ z in openBox c₀ c₁, |(∫ y : Euc k, (gFunc E a (boxFreq c₀ c₁ j) * boxSine c₀ c₁ j z * boxSine c₀ c₁ j y) * f.toFun y) * v.toFun (a, z)| :=
              abs_integral_le_integral_abs
          _ ≤ ∫ z in openBox c₀ c₁, (Ck * Real.exp (-(a / 2) * boxFreq c₀ c₁ j) * (∫ y : Euc k, |f.toFun y|)) * |v.toFun (a, z)| := by
              refine setIntegral_mono_on ?_ ((hIv.const_mul _).integrableOn) (measurableSet_openBox c₀ c₁) fun z _ => ?_
              · exact ((hcont_inner j).abs.integrable_of_hasCompactSupport
                  (HasCompactSupport.of_support_subset_isCompact (v.hasCompactSupport.image continuous_snd)
                    fun z hz => ⟨(a, z), subset_tsupport _ (by
                      rw [Function.mem_support] at hz; exact right_ne_zero_of_mul (abs_ne_zero.mp hz)), rfl⟩)).integrableOn
              · rw [abs_mul]
                refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
                calc |∫ y : Euc k, (gFunc E a (boxFreq c₀ c₁ j) * boxSine c₀ c₁ j z * boxSine c₀ c₁ j y) * f.toFun y|
                    ≤ ∫ y : Euc k, |(gFunc E a (boxFreq c₀ c₁ j) * boxSine c₀ c₁ j z * boxSine c₀ c₁ j y) * f.toFun y| :=
                      abs_integral_le_integral_abs
                  _ ≤ ∫ y : Euc k, (Ck * Real.exp (-(a / 2) * boxFreq c₀ c₁ j)) * |f.toFun y| := by
                      have hIy : Integrable (fun y : Euc k => |(gFunc E a (boxFreq c₀ c₁ j) * boxSine c₀ c₁ j z * boxSine c₀ c₁ j y) * f.toFun y|) :=
                        (((continuous_const.mul (contDiff_boxSine c₀ c₁ j).continuous).mul f.contDiff.continuous).abs).integrable_of_hasCompactSupport
                          f.hasCompactSupport.mul_left.norm
                      refine integral_mono hIy (hIf.const_mul _) fun y => ?_
                      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hCk j z y) (abs_nonneg _)
                  _ = Ck * Real.exp (-(a / 2) * boxFreq c₀ c₁ j) * ∫ y : Euc k, |f.toFun y| := integral_const_mul _ _
          _ ≤ ∫ z : Euc k, (Ck * Real.exp (-(a / 2) * boxFreq c₀ c₁ j) * (∫ y : Euc k, |f.toFun y|)) * |v.toFun (a, z)| :=
              setIntegral_le_integral (hIv.const_mul _) (Eventually.of_forall fun z => mul_nonneg (by positivity) (abs_nonneg _))
          _ = Ck * Real.exp (-(a / 2) * boxFreq c₀ c₁ j) * (∫ y : Euc k, |f.toFun y|) * (∫ z : Euc k, |v.toFun (a, z)|) := by
              rw [integral_const_mul]
      have hsumm_B : Summable (fun j => ∫ z in openBox c₀ c₁,
          (∫ y : Euc k, (gFunc E a (boxFreq c₀ c₁ j) * boxSine c₀ c₁ j z * boxSine c₀ c₁ j y) * f.toFun y) * v.toFun (a, z)) := by
        refine Summable.of_norm_bounded (g := fun j => (Ck * Real.exp (-(a / 2) * boxFreq c₀ c₁ j)) *
            ((∫ y : Euc k, |f.toFun y|) * (∫ z : Euc k, |v.toFun (a, z)|)))
          (hsumm_exp.mul_right _) fun j => by rw [Real.norm_eq_abs, ← mul_assoc]; exact hbd_j j
      refine HasSum.neg ?_
      suffices htsum_eq_B : (∑' j, ∫ z in openBox c₀ c₁,
          (∫ y : Euc k, (gFunc E a (boxFreq c₀ c₁ j) * boxSine c₀ c₁ j z * boxSine c₀ c₁ j y) * f.toFun y) * v.toFun (a, z)) =
          ∫ z in openBox c₀ c₁, (∫ y : Euc k, boxKernel E a c₀ c₁ z y * f.toFun y) * v.toFun (a, z) by
        rw [← htsum_eq_B]; exact hsumm_B.hasSum
      have hswap_z : (∑' j, ∫ z in openBox c₀ c₁,
          (∫ y : Euc k, (gFunc E a (boxFreq c₀ c₁ j) * boxSine c₀ c₁ j z * boxSine c₀ c₁ j y) * f.toFun y) * v.toFun (a, z)) =
          ∫ z in openBox c₀ c₁, ∑' j,
            (∫ y : Euc k, (gFunc E a (boxFreq c₀ c₁ j) * boxSine c₀ c₁ j z * boxSine c₀ c₁ j y) * f.toFun y) * v.toFun (a, z) := by
        symm
        refine integral_tsum (fun j => (hcont_inner j).aestronglyMeasurable) ?_
        have hle_z : ∀ j,
            ∫⁻ z in openBox c₀ c₁, ‖(∫ y : Euc k, (gFunc E a (boxFreq c₀ c₁ j) * boxSine c₀ c₁ j z * boxSine c₀ c₁ j y) * f.toFun y) * v.toFun (a, z)‖ₑ ≤
            ENNReal.ofReal (Ck * Real.exp (-(a / 2) * boxFreq c₀ c₁ j) * ∫ y : Euc k, |f.toFun y|) *
              ∫⁻ z : Euc k, ENNReal.ofReal |v.toFun (a, z)| := fun j => by
          calc ∫⁻ z in openBox c₀ c₁, _
              ≤ ∫⁻ z : Euc k, _ := setLIntegral_le_lintegral _ _
            _ ≤ ∫⁻ z : Euc k, ENNReal.ofReal (Ck * Real.exp (-(a / 2) * boxFreq c₀ c₁ j) * ∫ y : Euc k, |f.toFun y|) *
                  ENNReal.ofReal |v.toFun (a, z)| := by
                refine lintegral_mono fun z => ?_
                rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (by positivity)]
                refine ENNReal.ofReal_le_ofReal ?_
                rw [abs_mul]; refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
                calc |∫ y : Euc k, _| ≤ ∫ y : Euc k, |_| := abs_integral_le_integral_abs
                  _ ≤ ∫ y : Euc k, (Ck * Real.exp (-(a / 2) * boxFreq c₀ c₁ j)) * |f.toFun y| := by
                      have hIy : Integrable (fun y : Euc k => |(gFunc E a (boxFreq c₀ c₁ j) * boxSine c₀ c₁ j z * boxSine c₀ c₁ j y) * f.toFun y|) :=
                        (((continuous_const.mul (contDiff_boxSine c₀ c₁ j).continuous).mul f.contDiff.continuous).abs).integrable_of_hasCompactSupport
                          f.hasCompactSupport.mul_left.norm
                      refine integral_mono hIy (hIf.const_mul _) fun y => ?_
                      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hCk j z y) (abs_nonneg _)
                  _ = _ := integral_const_mul _ _
            _ = _ := lintegral_const_mul _ (ENNReal.continuous_ofReal.measurable.comp
                ((v.contDiff.comp (contDiff_const.prodMk contDiff_id)).continuous.abs.measurable))
        refine (lt_of_le_of_lt (tsum_le_tsum hle_z) ?_).ne
        rw [ENNReal.tsum_mul_right]
        refine ENNReal.mul_lt_top ?_ ?_
        · rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (hsumm_exp.mul_right _)]
          exact ENNReal.ofReal_lt_top
        · rw [← hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => abs_nonneg _)]
          exact hIv.hasFiniteIntegral
      rw [hswap_z]
      refine setIntegral_congr_fun (measurableSet_openBox c₀ c₁) fun z _ => ?_
      rw [tsum_mul_right]; congr 1
      symm
      have hrew_k : (fun y : Euc k => boxKernel E a c₀ c₁ z y * f.toFun y) =
          fun y => ∑' j, (gFunc E a (boxFreq c₀ c₁ j) * boxSine c₀ c₁ j z * boxSine c₀ c₁ j y) * f.toFun y := by
        ext y; unfold boxKernel; rw [tsum_mul_right]
      rw [hrew_k]
      refine integral_tsum (fun j => ((continuous_const.mul (contDiff_boxSine c₀ c₁ j).continuous).mul f.contDiff.continuous).aestronglyMeasurable) ?_
      have hle_y : ∀ j,
          ∫⁻ y : Euc k, ‖(gFunc E a (boxFreq c₀ c₁ j) * boxSine c₀ c₁ j z * boxSine c₀ c₁ j y) * f.toFun y‖ₑ ≤
          ENNReal.ofReal (Ck * Real.exp (-(a / 2) * boxFreq c₀ c₁ j)) * ∫⁻ y : Euc k, ENNReal.ofReal |f.toFun y| := fun j => by
        have hmeas_f : Measurable (fun y : Euc k => ENNReal.ofReal |f.toFun y|) :=
          ENNReal.continuous_ofReal.measurable.comp f.contDiff.continuous.abs.measurable
        rw [← lintegral_const_mul (ENNReal.ofReal (Ck * Real.exp (-(a / 2) * boxFreq c₀ c₁ j))) hmeas_f]
        refine lintegral_mono fun y => ?_
        rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (by positivity), abs_mul]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hCk j z y) (abs_nonneg _))
      refine (lt_of_le_of_lt (tsum_le_tsum hle_y) ?_).ne
      rw [ENNReal.tsum_mul_right]
      refine ENNReal.mul_lt_top ?_ ?_
      · rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsumm_exp]; exact ENNReal.ofReal_lt_top
      · rw [← hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => abs_nonneg _)]
        exact hIf.hasFiniteIntegral
    have hAB := hpartA.add hpartB
    have hAB_eq : (fun j : Fin k → ℕ =>
        boxCoeff c₀ c₁ f.toFun j *
          -(∫ p in Set.Ioo 0 a ×ˢ openBox c₀ c₁,
              v.toFun p * (-(deriv (deriv α) p.1) + ((boxFreq c₀ c₁ j) ^ 2 - E) * α p.1) * boxSine c₀ c₁ j p.2) +
        boxCoeff c₀ c₁ f.toFun j * (-gFunc E a (boxFreq c₀ c₁ j) * ∫ y in openBox c₀ c₁, v.toFun (a, y) * boxSine c₀ c₁ j y)) =
        fun j => energyForm k E l O_ch (toH10 v) (embedH10Sub hsub_lo (boxCoeff c₀ c₁ f.toFun j • m_lo j)) := by
      ext j
      rw [map_smul, map_smul, smul_eq_mul, hmode_eq j]; ring
    rw [hAB_eq] at hAB
    have heq_Q := hsum_Q.unique hAB
    simp only [ContinuousLinearMap.comp_apply] at heq_Q
    change energyForm k E l O_ch (toH10 v) (embedH10Sub hsub_lo u₀_box) = _ at heq_Q
    change energyForm k E l O_ch (toH10 v) (embedH10Sub hsub_lo u₀_box) +
      ⟪hkf.toLp kf_fun, SobolevTrace.traceAtCLM hl O_ch (t := a) ha.le hal (toH10 v)⟫ = -slabForm E v.toFun η₀
    linarith [heq_Q]
  · have hzero : ∀ u : H10Space k a (boxSlab a c₀ c₁),
        SobolevTrace.traceAtCLM hl O_ch (t := a) ha.le hal (embedH10Sub hsub_lo u) = 0 := fun u => by
      induction u using UniformSpace.Completion.induction_on with
      | hp =>
        exact isClosed_eq ((SobolevTrace.traceAtCLM hl O_ch (t := a) ha.le hal).continuous.comp
          (embedH10Sub hsub_lo).continuous) continuous_const
      | ih w =>
        change SobolevTrace.traceAtCLM hl O_ch (t := a) ha.le hal (embedH10Sub hsub_lo (toH10 w)) = 0
        rw [embedH10Sub_toH10, traceAtCLM_toH10_loc hl O_ch (t := a) ha.le hal]
        apply Lp.ext
        have hcs : HasCompactSupport (fun y : Euc k => w.toFun (a, y)) :=
          HasCompactSupport.of_support_subset_isCompact (w.hasCompactSupport.image continuous_snd)
            fun y hy => ⟨(a, y), subset_tsupport _ hy, rfl⟩
        have hmem : MemLp (fun y : Euc k => w.toFun (a, y)) 2 volume :=
          (w.contDiff.comp (contDiff_const.prodMk contDiff_id)).continuous.memLp_of_hasCompactSupport hcs
        filter_upwards [MemLp.coeFn_toLp hmem, Lp.coeFn_zero ℝ 2 (volume : Measure (Euc k))] with y h1 h2
        change ((SobolevTrace.testTraceAt a ⟨w.toFun, w.contDiff, w.hasCompactSupport, w.tsupport_subset.trans hsub_lo⟩ : L2Plane k) : Euc k → ℝ) y = _
        dsimp only [SobolevTrace.testTraceAt]
        rw [h1, h2]
        have hnot : (a, y) ∉ tsupport w.toFun := fun hm => lt_irrefl a (w.tsupport_subset hm).2.1.2
        exact image_eq_zero_of_notMem_tsupport hnot
    exact hzero u₀_box

/-- **Exact middle-slice factorization for a 2-layer chamber slab `O_ch`**:
if `f : TestFnPlane k U₀` is supported in lower chamber `C_s = openBox c₀ c₁` and
`g : TestFnPlane k Uₗ` is supported in upper chamber `D_r = openBox d₀ d₁`, then:
  `endPairing E f g = midInner E (l / 2) O_ch (K_{D_r} g) (K_{C_s} f)`
where `(K_{C_s} f)(z) = 1_{C_s}(z) * ∫ boxKernel E (l/2) c₀ c₁ z y * f(y) dy` and
`(K_{D_r} g)(z) = 1_{D_r}(z) * ∫ boxKernel E (l/2) d₀ d₁ z x * g(x) dx`! -/
lemma chamber_endPairing_eq_midInner {k : ℕ} {E l : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2)
    {U₀ C_union W D_union Uₗ : Set (Euc k)}
    (hU₀ : IsOpen U₀) (hC : IsOpen C_union) (hW : IsOpen W) (hD : IsOpen D_union) (hUₗ : IsOpen Uₗ)
    (hU₀C : U₀ ⊆ C_union) (hUₗD : Uₗ ⊆ D_union) (hWC : W ⊆ C_union) (hWD : W ⊆ D_union)
    {c₀ c₁ d₀ d₁ : Fin k → ℝ} (hcc : ∀ i, c₀ i < c₁ i) (hdd : ∀ i, d₀ i < d₁ i)
    (hCs_sub : openBox c₀ c₁ ⊆ C_union) (hDr_sub : openBox d₀ d₁ ⊆ D_union)
    (hCs_sep : frontier (openBox c₀ c₁) ∩ C_union = ∅)
    (hDr_sep : frontier (openBox d₀ d₁) ∩ D_union = ∅)
    (f : TestFnPlane k U₀) (g : TestFnPlane k Uₗ)
    (hf_in : tsupport f.toFun ⊆ openBox c₀ c₁) (hg_in : tsupport g.toFun ⊆ openBox d₀ d₁) :
    let O_ch := chamberSlab l U₀ C_union W D_union Uₗ
    let f' : TestFnPlane k (sectionAt O_ch 0) :=
      ⟨f.toFun, f.contDiff, f.hasCompactSupport, by rw [sectionAt_chamberSlab_zero hl]; exact f.tsupport_subset⟩
    let g' : TestFnPlane k (sectionAt O_ch l) :=
      ⟨g.toFun, g.contDiff, g.hasCompactSupport, by rw [sectionAt_chamberSlab_top hl]; exact g.tsupport_subset⟩
    let kf_fun : Euc k → ℝ := (openBox c₀ c₁).indicator fun z => ∫ y : Euc k, boxKernel E (l / 2) c₀ c₁ z y * f.toFun y
    let kg_fun : Euc k → ℝ := (openBox d₀ d₁).indicator fun z => ∫ x : Euc k, boxKernel E (l / 2) d₀ d₁ z x * g.toFun x
    ∀ (hkf : MemLp kf_fun 2 volume) (hkg : MemLp kg_fun 2 volume),
      endPairing hl hE (isOpen_chamberSlab l hU₀ hC hW hD hUₗ) f' g' =
        midInner hl hE (a := l / 2) (half_pos hl).le (by linarith) O_ch (hkg.toLp kg_fun) (hkf.toLp kf_fun) := by
  intro O_ch f' g' kf_fun kg_fun hkf hkg
  set a := l / 2
  have ha : 0 < a := half_pos hl
  have hal : a ≤ l := by dsimp [a]; linarith
  have hO_open : IsOpen O_ch := isOpen_chamberSlab l hU₀ hC hW hD hUₗ
  set rα : ℝ := min (a / 4) (1 / 2)
  have hrα_pos : 0 < rα := lt_min (by positivity) (by norm_num)
  have hrα_le_a4 : rα ≤ a / 4 := min_le_left _ _
  have hrα_le_half : rα ≤ 1 / 2 := min_le_right _ _
  have hrα_le_l8 : rα ≤ l / 8 := by dsimp [a] at hrα_le_a4; linarith
  let α : ℝ → ℝ := fun t => etaCutoff (t / rα)
  have hα_cd : ContDiff ℝ (∞ : WithTop ℕ∞) α := contDiff_etaCutoff.comp (contDiff_id.div_const rα)
  have hα_supp : tsupport α ⊆ Set.Icc (-rα) rα :=
    closure_minimal (fun t ht => by
      rw [Function.mem_support] at ht; constructor
      · by_contra hlt; push Not at hlt; exact ht (etaCutoff_eq_zero_of_le ((div_le_iff₀ hrα_pos).mpr (by linarith)))
      · by_contra hgt; push Not at hgt; exact ht (etaCutoff_eq_zero_of_ge ((one_le_div hrα_pos).mpr (by linarith))))
      isClosed_Icc
  let η₀ : SlabPoint k → ℝ := fun p => α p.1 * f.toFun p.2
  let ηₗ : SlabPoint k → ℝ := fun p => α (l - p.1) * g.toFun p.2
  have hη₀_supp : tsupport η₀ ⊆ Set.Icc (-rα) rα ×ˢ tsupport f.toFun :=
    closure_minimal (fun p hp => by
      rw [Function.mem_support] at hp
      exact ⟨hα_supp (subset_tsupport _ (left_ne_zero_of_mul hp)), subset_tsupport _ (right_ne_zero_of_mul hp)⟩)
      (isClosed_Icc.prod (isClosed_tsupport _))
  have hηₗ_supp : tsupport ηₗ ⊆ Set.Icc (l - rα) (l + rα) ×ˢ tsupport g.toFun :=
    closure_minimal (fun p hp => by
      rw [Function.mem_support] at hp
      have h1 : l - p.1 ∈ Set.Icc (-rα) rα := hα_supp (subset_tsupport _ (left_ne_zero_of_mul hp))
      exact ⟨⟨by linarith [h1.2], by linarith [h1.1]⟩, subset_tsupport _ (right_ne_zero_of_mul hp)⟩)
      (isClosed_Icc.prod (isClosed_tsupport _))
  have hη₀_lift : IsEndLifting k l O_ch 0 f'.toFun η₀ :=
    ⟨(hα_cd.comp contDiff_fst).mul (f.contDiff.comp contDiff_snd),
     HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.prod f.hasCompactSupport) (subset_closure.trans hη₀_supp),
     fun p hp => Or.inl (Or.inl (Or.inl (Or.inl ⟨⟨by linarith [(hη₀_supp hp).1.1, hrα_le_half],
       by dsimp [a] at hrα_le_a4; linarith [(hη₀_supp hp).1.2, hrα_le_a4]⟩, f.tsupport_subset (hη₀_supp hp).2⟩))),
     fun y => by simp [η₀, α, etaCutoff_zero, f'],
     fun y => by
       have hge : (1 : ℝ) ≤ l / rα := (one_le_div hrα_pos).mpr (by linarith [hrα_le_l8])
       simp [η₀, α, etaCutoff_eq_zero_of_ge hge],
     fun p hp => by rw [sub_zero, abs_lt]; constructor <;> linarith [(hη₀_supp hp).1.1, (hη₀_supp hp).1.2, hrα_le_l8]⟩
  have hηₗ_lift : IsEndLifting k l O_ch l g'.toFun ηₗ :=
    ⟨(hα_cd.comp (contDiff_const.sub contDiff_fst)).mul (g.contDiff.comp contDiff_snd),
     HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.prod g.hasCompactSupport) (subset_closure.trans hηₗ_supp),
     fun p hp => Or.inr ⟨⟨by linarith [(hηₗ_supp hp).1.1, hrα_le_l8],
       by linarith [(hηₗ_supp hp).1.2, hrα_le_half]⟩, g.tsupport_subset (hηₗ_supp hp).2⟩,
     fun y => by simp [ηₗ, α, etaCutoff_zero, g'],
     fun y => by
       have hge : (1 : ℝ) ≤ l / rα := (one_le_div hrα_pos).mpr (by linarith [hrα_le_l8])
       simp [ηₗ, α, etaCutoff_eq_zero_of_ge hge],
     fun p hp => by rw [abs_lt]; constructor <;> linarith [(hηₗ_supp hp).1.1, (hηₗ_supp hp).1.2, hrα_le_l8]⟩
  -- Bottom Dirichlet correction from chamber_dirichletCorr_bottom:
  obtain ⟨u₀_box, hu₀, htr_lo0⟩ :=
    chamber_dirichletCorr_bottom hl hE hU₀C hUₗD hWC hWD hcc hCs_sub hCs_sep f hf_in hkf
  have hsub_lo : slabInterior a (boxSlab a c₀ c₁) ⊆ slabInterior l O_ch := by
    rw [slabInterior_boxSlab ha c₀ c₁, slabInterior_chamberSlab_eq hl hU₀C hUₗD hWC hWD]
    intro p hp; exact Or.inl (Or.inl ⟨hp.1, hCs_sub hp.2⟩)
  -- Top Dirichlet correction by applying chamber_dirichletCorr_bottom to reflectSlab l O_ch:
  have hrefl_O : reflectSlab l O_ch = chamberSlab l Uₗ D_union W C_union U₀ := by
    ext ⟨t, y⟩
    simp only [reflectSlab, chamberSlab, Set.mem_union, Set.mem_prod, Set.mem_Ioo]
    constructor
    · rintro ((((h1 | h2) | h3) | h4) | h5)
      · exact Or.inr ⟨⟨by linarith [h1.1.2], by linarith [h1.1.1]⟩, h1.2⟩
      · exact Or.inl (Or.inr ⟨⟨by linarith [h2.1.2], by linarith [h2.1.1]⟩, h2.2⟩)
      · exact Or.inl (Or.inl (Or.inr ⟨⟨by linarith [h3.1.2], by linarith [h3.1.1]⟩, h3.2⟩))
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨by linarith [h4.1.2], by linarith [h4.1.1]⟩, h4.2⟩)))
      · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨⟨by linarith [h5.1.2], by linarith [h5.1.1]⟩, h5.2⟩)))
    · rintro ((((h1 | h2) | h3) | h4) | h5)
      · exact Or.inr ⟨⟨by linarith [h1.1.2], by linarith [h1.1.1]⟩, h1.2⟩
      · exact Or.inl (Or.inr ⟨⟨by linarith [h2.1.2], by linarith [h2.1.1]⟩, h2.2⟩)
      · exact Or.inl (Or.inl (Or.inr ⟨⟨by linarith [h3.1.2], by linarith [h3.1.1]⟩, h3.2⟩))
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨by linarith [h4.1.2], by linarith [h4.1.1]⟩, h4.2⟩)))
      · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨⟨by linarith [h5.1.2], by linarith [h5.1.1]⟩, h5.2⟩)))
  set O_r := chamberSlab l Uₗ D_union W C_union U₀
  obtain ⟨uₗ_box_r, huₗ_r, htr_hi_r0⟩ :=
    chamber_dirichletCorr_bottom hl hE hUₗD hU₀C hWD hWC hdd hDr_sub hDr_sep g hg_in hkg
  have hsub_hi_r : slabInterior a (boxSlab a d₀ d₁) ⊆ slabInterior l O_r := by
    rw [slabInterior_boxSlab ha d₀ d₁, slabInterior_chamberSlab_eq hl hUₗD hU₀C hWD hWC]
    intro p hp; exact Or.inl (Or.inl ⟨hp.1, hDr_sub hp.2⟩)
  -- Reflection CLM between O_ch and O_r = reflectSlab l O_ch (zero dependent casts!):
  have hrefl_invol : reflectSlab l (reflectSlab l O_ch) = O_ch := by ext ⟨t, y⟩; simp [reflectSlab]
  let E_to_r : H10Space k l (reflectSlab l O_ch) →L[ℝ] H10Space k l O_r :=
    embedH10Sub (by rw [hrefl_O])
  let E_from_r : H10Space k l O_r →L[ℝ] H10Space k l (reflectSlab l O_ch) :=
    embedH10Sub (by rw [hrefl_O])
  let R_to : H10Space k l O_ch →L[ℝ] H10Space k l O_r :=
    E_to_r.comp (LiftingAndSymmetry.reflectH10CLM l O_ch)
  let R_back : H10Space k l O_r →L[ℝ] H10Space k l O_ch :=
    ((embedH10Sub (by rw [hrefl_invol])).comp (LiftingAndSymmetry.reflectH10CLM l (reflectSlab l O_ch))).comp E_from_r
  have hR_to_back : ∀ u : H10Space k l O_r, R_to (R_back u) = u := by
    intro u
    induction u using UniformSpace.Completion.induction_on with
    | hp => exact isClosed_eq (R_to.continuous.comp R_back.continuous) continuous_id
    | ih w =>
      change R_to (R_back (toH10 w)) = toH10 w
      dsimp only [R_to, R_back, E_to_r, E_from_r, ContinuousLinearMap.comp_apply]
      rw [embedH10Sub_toH10, LiftingAndSymmetry.reflectH10CLM_toH10, embedH10Sub_toH10,
        LiftingAndSymmetry.reflectH10CLM_toH10, embedH10Sub_toH10]
      congr 1; ext ⟨t, y⟩; simp [SobolevTrace.reflectTestFn]
  have hR_energy : ∀ u v : H10Space k l O_ch,
      energyForm k E l O_r (R_to u) (R_to v) = energyForm k E l O_ch u v := by
    intro u v
    induction u using UniformSpace.Completion.induction_on with
    | hp =>
      exact isClosed_eq
        ((continuous_eval_const (R_to v)).comp ((energyForm k E l O_r).continuous.comp R_to.continuous))
        ((continuous_eval_const v).comp (energyForm k E l O_ch).continuous)
    | ih wu =>
      induction v using UniformSpace.Completion.induction_on with
      | hp =>
        exact isClosed_eq
          ((energyForm k E l O_r (R_to (toH10 wu))).continuous.comp R_to.continuous)
          (energyForm k E l O_ch (toH10 wu)).continuous
      | ih wv =>
        change energyForm k E l O_r (R_to (toH10 wu)) (R_to (toH10 wv)) = energyForm k E l O_ch (toH10 wu) (toH10 wv)
        dsimp only [R_to, E_to_r, ContinuousLinearMap.comp_apply]
        rw [LiftingAndSymmetry.reflectH10CLM_toH10, LiftingAndSymmetry.reflectH10CLM_toH10,
          embedH10Sub_toH10, embedH10Sub_toH10, SobolevSlab.energyForm_toH10, SobolevSlab.energyForm_toH10]
        exact SobolevTrace.slabForm_reflect E l
          ((wu.contDiff.of_le (by simp)).differentiable one_ne_zero)
          ((wv.contDiff.of_le (by simp)).differentiable one_ne_zero)
  have hR_trace : ∀ u : H10Space k l O_ch,
      SobolevTrace.traceAtCLM hl O_r (t := a) ha.le hal (R_to u) =
        SobolevTrace.traceAtCLM hl O_ch (t := a) ha.le hal u := by
    intro u
    induction u using UniformSpace.Completion.induction_on with
    | hp =>
      exact isClosed_eq
        ((SobolevTrace.traceAtCLM hl O_r (t := a) ha.le hal).continuous.comp R_to.continuous)
        (SobolevTrace.traceAtCLM hl O_ch (t := a) ha.le hal).continuous
    | ih w =>
      change SobolevTrace.traceAtCLM hl O_r (t := a) ha.le hal (R_to (toH10 w)) =
        SobolevTrace.traceAtCLM hl O_ch (t := a) ha.le hal (toH10 w)
      dsimp only [R_to, E_to_r, ContinuousLinearMap.comp_apply]
      rw [LiftingAndSymmetry.reflectH10CLM_toH10, embedH10Sub_toH10,
        traceAtCLM_toH10_loc hl O_r (t := a) ha.le hal, traceAtCLM_toH10_loc hl O_ch (t := a) ha.le hal]
      have hsame : (fun y : Euc k => (SobolevTrace.reflectTestFn l O_ch w).toFun (a, y)) = fun y => w.toFun (a, y) := by
        ext y; simp [SobolevTrace.reflectTestFn, a]; ring_nf
      apply Lp.ext
      have h1 : HasCompactSupport (fun y : Euc k => (SobolevTrace.reflectTestFn l O_ch w).toFun (a, y)) :=
        HasCompactSupport.of_support_subset_isCompact ((SobolevTrace.reflectTestFn l O_ch w).hasCompactSupport.image continuous_snd)
          fun y hy => ⟨(a, y), subset_tsupport _ hy, rfl⟩
      have h2 : HasCompactSupport (fun y : Euc k => w.toFun (a, y)) :=
        HasCompactSupport.of_support_subset_isCompact (w.hasCompactSupport.image continuous_snd)
          fun y hy => ⟨(a, y), subset_tsupport _ hy, rfl⟩
      have hm1 : MemLp (fun y : Euc k => (SobolevTrace.reflectTestFn l O_ch w).toFun (a, y)) 2 volume :=
        ((SobolevTrace.reflectTestFn l O_ch w).contDiff.comp (contDiff_const.prodMk contDiff_id)).continuous.memLp_of_hasCompactSupport h1
      have hm2 : MemLp (fun y : Euc k => w.toFun (a, y)) 2 volume :=
        (w.contDiff.comp (contDiff_const.prodMk contDiff_id)).continuous.memLp_of_hasCompactSupport h2
      filter_upwards [MemLp.coeFn_toLp hm1, MemLp.coeFn_toLp hm2] with y hy1 hy2
      change ((SobolevTrace.testTraceAt a ⟨(SobolevTrace.reflectTestFn l O_ch w).toFun, _, _, _⟩ : L2Plane k) : Euc k → ℝ) y =
        ((SobolevTrace.testTraceAt a w : L2Plane k) : Euc k → ℝ) y
      dsimp only [SobolevTrace.testTraceAt]
      rw [hy1, hy2]
      exact congrFun hsame y
  -- Reflect the midRiesz term: R_to (midRiesz O_ch h) = midRiesz O_r h!
  have hR_mid : R_to (midRiesz hl hE (a := a) ha.le hal O_ch (hkg.toLp kg_fun)) =
      midRiesz hl hE (a := a) ha.le hal O_r (hkg.toLp kg_fun) := by
    have huniq := fun z : H10Space k l O_r => by
      have h1 := hR_energy (R_back z) (midRiesz hl hE (a := a) ha.le hal O_ch (hkg.toLp kg_fun))
      rw [hR_to_back, midRiesz_spec, ← hR_trace, hR_to_back] at h1
      have h2 := midRiesz_spec hl hE (a := a) ha.le hal O_r (hkg.toLp kg_fun) z
      exact h1.trans h2.symm
    have hdiff : energyForm k E l O_r
        (R_to (midRiesz hl hE (a := a) ha.le hal O_ch (hkg.toLp kg_fun)) - midRiesz hl hE (a := a) ha.le hal O_r (hkg.toLp kg_fun))
        (R_to (midRiesz hl hE (a := a) ha.le hal O_ch (hkg.toLp kg_fun)) - midRiesz hl hE (a := a) ha.le hal O_r (hkg.toLp kg_fun)) = 0 := by
      rw [map_sub, huniq _]; ring
    obtain ⟨c, hc, hcoer⟩ := SobolevSlab.energyForm_isCoercive hl hE (O := O_r)
    have hle := hcoer (R_to (midRiesz hl hE (a := a) ha.le hal O_ch (hkg.toLp kg_fun)) - midRiesz hl hE (a := a) ha.le hal O_r (hkg.toLp kg_fun))
    rw [hdiff] at hle
    have hnorm0 : ‖R_to (midRiesz hl hE (a := a) ha.le hal O_ch (hkg.toLp kg_fun)) - midRiesz hl hE (a := a) ha.le hal O_r (hkg.toLp kg_fun)‖ = 0 := by
      by_contra hne
      have hpos : 0 < ‖R_to (midRiesz hl hE (a := a) ha.le hal O_ch (hkg.toLp kg_fun)) - midRiesz hl hE (a := a) ha.le hal O_r (hkg.toLp kg_fun)‖ :=
        lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
      linarith [mul_pos (mul_pos hc hpos) hpos]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  let uₗ_box_top : H10Space k l O_ch := R_back (embedH10Sub hsub_hi_r uₗ_box_r)
  let uₗ : H10Space k l O_ch := uₗ_box_top + midRiesz hl hE (a := a) ha.le hal O_ch (hkg.toLp kg_fun)
  have huₗ : IsDirichletCorrection k E l O_ch ηₗ uₗ := by
    intro v
    rw [← hR_energy (toH10 v) uₗ, map_add, hR_to_back, hR_mid]
    let vr_raw := SobolevTrace.reflectTestFn l O_ch v
    let vr : SlabTestFn k (slabInterior l O_r) :=
      ⟨vr_raw.toFun, vr_raw.contDiff, vr_raw.hasCompactSupport, by rw [← hrefl_O]; exact vr_raw.tsupport_subset⟩
    have hRv : R_to (toH10 v) = toH10 vr := by
      dsimp only [R_to, E_to_r, ContinuousLinearMap.comp_apply]
      rw [LiftingAndSymmetry.reflectH10CLM_toH10, embedH10Sub_toH10]
    rw [hRv, huₗ_r vr]
    have hslab_refl : slabForm E v.toFun ηₗ = slabForm E vr.toFun (fun p => etaCutoff (p.1 / rα) * g.toFun p.2) := by
      have h1 := SobolevTrace.slabForm_reflect E l
        ((v.contDiff.of_le (by simp)).differentiable one_ne_zero)
        ((hηₗ_lift.1.of_le (by simp)).differentiable one_ne_zero)
      have heq_η : (fun p : SlabPoint k => ηₗ (l - p.1, p.2)) = fun p => etaCutoff (p.1 / rα) * g.toFun p.2 := by
        ext ⟨t, y⟩; simp [ηₗ, α]
      rw [← h1, heq_η]; rfl
    rw [hslab_refl]
  have htr_hi0 : SobolevTrace.traceAtCLM hl O_ch (t := a) ha.le hal uₗ_box_top = 0 := by
    rw [← hR_trace uₗ_box_top, hR_to_back]; exact htr_hi_r0
  have hdisj : energyForm k E l O_ch uₗ_box_top (embedH10Sub hsub_lo u₀_box) = 0 := by
    have hzero : ∀ (v₁ : H10Space k a (boxSlab a d₀ d₁)) (v₂ : H10Space k a (boxSlab a c₀ c₁)),
        energyForm k E l O_ch (R_back (embedH10Sub hsub_hi_r v₁)) (embedH10Sub hsub_lo v₂) = 0 := fun v₁ v₂ => by
      induction v₁ using UniformSpace.Completion.induction_on with
      | hp =>
        exact isClosed_eq
          ((continuous_eval_const (embedH10Sub hsub_lo v₂)).comp
            ((energyForm k E l O_ch).continuous.comp (R_back.continuous.comp (embedH10Sub hsub_hi_r).continuous)))
          continuous_const
      | ih w₁ =>
        induction v₂ using UniformSpace.Completion.induction_on with
        | hp =>
          exact isClosed_eq
            ((energyForm k E l O_ch (R_back (embedH10Sub hsub_hi_r (toH10 w₁)))).continuous.comp (embedH10Sub hsub_lo).continuous)
            continuous_const
        | ih w₂ =>
          change energyForm k E l O_ch (R_back (embedH10Sub hsub_hi_r (toH10 w₁))) (embedH10Sub hsub_lo (toH10 w₂)) = 0
          rw [← hR_energy, hR_to_back, embedH10Sub_toH10, embedH10Sub_toH10]
          dsimp only [R_to, E_to_r, ContinuousLinearMap.comp_apply]
          rw [LiftingAndSymmetry.reflectH10CLM_toH10, embedH10Sub_toH10, SobolevSlab.energyForm_toH10]
          unfold slabForm
          refine integral_eq_zero_of_ae (Eventually.of_forall fun p => ?_)
          by_cases hlt : p.1 < a
          · have hnot : p ∉ tsupport (SobolevTrace.reflectTestFn l O_ch
                ⟨w₂.toFun, w₂.contDiff, w₂.hasCompactSupport, w₂.tsupport_subset.trans hsub_lo⟩).toFun := by
              intro hm
              have h1 : (l - p.1, p.2) ∈ tsupport w₂.toFun := by
                have hsub_r : tsupport (fun q : SlabPoint k => w₂.toFun (l - q.1, q.2)) ⊆
                    (fun q : SlabPoint k => (l - q.1, q.2)) ⁻¹' tsupport w₂.toFun :=
                  closure_minimal (fun q hq => subset_tsupport _ hq)
                    ((isClosed_tsupport _).preimage ((continuous_const.sub continuous_fst).prodMk continuous_snd))
                exact hsub_r hm
              have h2 := (w₂.tsupport_subset h1).2.1.2
              dsimp only [a] at hlt h2; linarith
            have hev := notMem_tsupport_iff_eventuallyEq.mp hnot
            simp [gradInner, pdT, pdY, hev.self_of_nhds, hev.fderiv_eq]
          · push Not at hlt
            have hnot : p ∉ tsupport w₁.toFun := fun hm => by linarith [(w₁.tsupport_subset hm).2.1.2]
            have hev := notMem_tsupport_iff_eventuallyEq.mp hnot
            simp [gradInner, pdT, pdY, hev.self_of_nhds, hev.fderiv_eq]
    exact hzero uₗ_box_r u₀_box
  -- Finally evaluate endPairing E f' g' = energyForm E uₗ u₀ = midInner (hkg.toLp kg_fun) (hkf.toLp kf_fun)!
  rw [endPairing_eq hl hE hO_open f' g' hη₀_lift hηₗ_lift hu₀ huₗ]
  have hL : ∀ x y z : H10Space k l O_ch, energyForm k E l O_ch (x + y) z =
      energyForm k E l O_ch x z + energyForm k E l O_ch y z := fun x y z => by rw [map_add]; rfl
  rw [map_add, hL, hL, hdisj, midRiesz_spec, htr_hi0, inner_zero_right,
    SobolevSlab.energyForm_symm (u := midRiesz hl hE (a := a) ha.le hal O_ch (hkg.toLp kg_fun)),
    midRiesz_spec, htr_lo0, inner_zero_right]
  simp [midInner, a]; rfl

end SharedEngine

end SlabTransmission.ScreensAndEnergy
end
