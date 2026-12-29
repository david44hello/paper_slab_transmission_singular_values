-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SlabTransmission.Defs.Core
public import SlabTransmission.Proofs.SingularValues
public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section

open MeasureTheory Set Filter Topology Real Matrix Classical
open scoped Matrix Kronecker RealInnerProductSpace

noncomputable section

namespace SlabTransmission.BadMatrix

open SlabTransmission.SingularValues

/-! ## 1. Invertibility of `badMatrix n p` for small `p > 0` -/

private lemma badMatrix_exp_pos {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    1 ≤ 2 * ((i : ℤ) - (j : ℤ)) ^ 2 - ((i : ℤ) - (j : ℤ)) := by
  set d : ℤ := (i : ℤ) - (j : ℤ)
  have hd : d ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Fin.val_ne_of_ne hij)
  by_cases hpos : 0 < d
  · nlinarith
  · have hneg : d ≤ -1 := by omega
    nlinarith

/-- Invertibility of `M_{ij}(p) = p^{2(i-j)² - (i-j)}` for sufficiently small `p > 0`. -/
theorem badMatrix_det_ne_zero (n : ℕ) :
    ∀ᶠ (p : ℝ) in 𝓝[>] 0, (badMatrix n p).det ≠ 0 := by
  have htend : ∀ i j : Fin n,
      Tendsto (fun p : ℝ => badMatrix n p i j) (𝓝[>] 0) (𝓝 ((1 : Matrix (Fin n) (Fin n) ℝ) i j)) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp only [badMatrix, Matrix.of_apply, sub_self, sq, mul_zero, zpow_zero, Matrix.one_apply_eq]
      exact tendsto_const_nhds
    · simp only [badMatrix, Matrix.of_apply, Matrix.one_apply_ne hij]
      set e : ℤ := 2 * ((i : ℤ) - (j : ℤ)) ^ 2 - ((i : ℤ) - (j : ℤ))
      have he : 1 ≤ e := badMatrix_exp_pos hij
      have hcast : e = ((e.toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
      have hpos : 0 < e.toNat := by omega
      have heq : (fun p : ℝ => p ^ e) = fun p : ℝ => p ^ e.toNat := by
        ext p; rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
      rw [heq]
      have hcont : Continuous (fun p : ℝ => p ^ e.toNat) := continuous_pow e.toNat
      have h0 : (0 : ℝ) ^ e.toNat = 0 := zero_pow hpos.ne'
      have hlim := (hcont.continuousAt (x := (0 : ℝ))).tendsto
      rw [h0] at hlim
      exact hlim.mono_left nhdsWithin_le_nhds
  have hdet_lim : Tendsto (fun p : ℝ => (badMatrix n p).det) (𝓝[>] 0) (𝓝 (1 : ℝ)) := by
    have h1 : (1 : ℝ) = (1 : Matrix (Fin n) (Fin n) ℝ).det := Matrix.det_one.symm
    rw [h1]
    simp only [Matrix.det_apply]
    have hsum_tend : ∀ (s : Finset (Equiv.Perm (Fin n))) (f : Equiv.Perm (Fin n) → ℝ → ℝ) (g : Equiv.Perm (Fin n) → ℝ),
        (∀ σ ∈ s, Tendsto (f σ) (𝓝[>] 0) (𝓝 (g σ))) →
        Tendsto (fun p => ∑ σ ∈ s, f σ p) (𝓝[>] 0) (𝓝 (∑ σ ∈ s, g σ)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _ _ _; simp
      | insert a s ha ih =>
        intro f g hf
        simp only [Finset.sum_insert ha]
        exact (hf a (Finset.mem_insert_self a s)).add (ih f g fun σ hσ => hf σ (Finset.mem_insert_of_mem hσ))
    have hprod_tend : ∀ (s : Finset (Fin n)) (f : Fin n → ℝ → ℝ) (g : Fin n → ℝ),
        (∀ i ∈ s, Tendsto (f i) (𝓝[>] 0) (𝓝 (g i))) →
        Tendsto (fun p => ∏ i ∈ s, f i p) (𝓝[>] 0) (𝓝 (∏ i ∈ s, g i)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _ _ _; simp
      | insert a s ha ih =>
        intro f g hf
        simp only [Finset.prod_insert ha]
        exact (hf a (Finset.mem_insert_self a s)).mul (ih f g fun i hi => hf i (Finset.mem_insert_of_mem hi))
    refine hsum_tend Finset.univ _ _ fun σ _ => ?_
    have hmul : ∀ x : ℝ, Equiv.Perm.sign σ • x = ((Equiv.Perm.sign σ : ℤ) : ℝ) * x := fun x => by
      rw [Units.smul_def, zsmul_eq_mul]
    simp_rw [hmul]
    exact (hprod_tend Finset.univ _ _ fun i _ => htend (σ i) i).const_mul ((Equiv.Perm.sign σ : ℤ) : ℝ)
  have hmem : {x : ℝ | x ≠ 0} ∈ 𝓝 (1 : ℝ) := isOpen_ne.mem_nhds one_ne_zero
  exact hdet_lim.eventually hmem

/-! ## 2. Section 9 counterexample matrix `M = I + 1 1ᵀ` -/

/-- Rank-1 matrix determinant lemma: `det (1 + u vᵀ) = 1 + ∑ i, u i * v i` for `u, v : Fin n → ℝ`. -/
lemma det_one_add_vecMulVec {n : ℕ} (u v : Fin n → ℝ) :
    ((1 : Matrix (Fin n) (Fin n) ℝ) + Matrix.of fun i j => u i * v j).det = 1 + ∑ i : Fin n, u i * v i := by
  induction n with
  | zero => simp
  | succ m ih =>
    -- Split column 0 as `e_0 + v 0 • u` using `Matrix.det_updateColumn_add`!
    let A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := 1 + Matrix.of fun i j => u i * v j
    let A1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := A.updateCol 0 (fun i => if i = 0 then 1 else 0)
    let A2 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := A.updateCol 0 (fun i => u i * v 0)
    have hA_split : A = A.updateCol 0 ((fun i => if i = 0 then 1 else 0) + (fun i => u i * v 0)) := by
      ext i j
      by_cases hj : j = 0
      · subst hj; simp [A, Matrix.updateCol_self, Matrix.one_apply]
      · simp [Matrix.updateCol_ne hj]
    have hdet_add : A.det = A1.det + A2.det := by
      conv_lhs => rw [hA_split]
      exact Matrix.det_updateCol_add A 0 _ _
    -- A1 has column 0 equal to e_0, so by det_succ_column_zero its det equals the (m × m) minor!
    have hA1 : A1.det = 1 + ∑ i : Fin m, u i.succ * v i.succ := by
      rw [Matrix.det_succ_column_zero]
      rw [Finset.sum_eq_single (0 : Fin (m + 1))]
      · simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
        have h00 : A1 0 0 = 1 := by simp [A1]
        have hsub : A1.submatrix Fin.succ Fin.succ =
            (1 : Matrix (Fin m) (Fin m) ℝ) + Matrix.of fun i j => u i.succ * v j.succ := by
          ext i j
          simp [A1, A, Matrix.one_apply, Fin.succ_inj]
        rw [h00, one_mul, hsub, ih]
      · intro i _ hi
        simp [A1, Matrix.updateCol_self, hi]
      · intro h0; exact absurd (Finset.mem_univ 0) h0
    -- For A2: column 0 is (v 0) • u; subtract (v j) • col 0 / (v 0)?
    -- Better: factor out v 0 from column 0! Let B be A2 with col 0 replaced by u.
    -- Then col j (for j ≥ 1) of B is e_j + (v j) • u = e_j + (v j) • col 0!
    -- Subtract (v j) • col 0 from col j for each j ≥ 1 → matrix has col 0 = u and col j = e_j (j ≥ 1)!
    -- Its determinant is literally `u 0`! So `A2.det = v 0 * u 0 = u 0 * v 0`!
    have hA2 : A2.det = u 0 * v 0 := by
      let B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := A.updateCol 0 u
      have hA2_smul : A2 = B.updateCol 0 (v 0 • u) := by
        ext i j
        by_cases hj : j = 0
        · subst hj; simp [A2, B, mul_comm]
        · simp [A2, B, Matrix.updateCol_ne hj]
      have hA2_eq : A2.det = v 0 * B.det := by
        rw [hA2_smul, Matrix.det_updateCol_smul]
        have hB : B.updateCol 0 u = B := by
          ext i j; by_cases hj : j = 0 <;> simp [B, hj]
        rw [hB]
      -- Compute B.det = u 0 by multiplying B on the right by upper-triangular U with det U = 1
      -- where U = 1 - ∑_{j ≥ 1} v j • e_0 e_jᵀ!
      let U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
        Matrix.of fun i j => if i = j then 1 else if i = 0 then -(v j) else 0
      have hU_tri : U.BlockTriangular id := by
        intro i j hij
        have hne : i ≠ j := ne_of_gt hij
        have hi0 : i ≠ 0 := fun h => by subst h; exact Fin.not_lt_zero j hij
        simp [U, hne, hi0]
      have hU_det : U.det = 1 := by
        rw [hU_tri.det]
        refine Finset.prod_eq_one fun i _ => by simp [U]
      have hBU : B * U = Matrix.of fun i j => if j = 0 then u i else if i = j then 1 else 0 := by
        ext i j
        simp only [Matrix.mul_apply, Matrix.of_apply]
        by_cases hj : j = 0
        · subst hj
          rw [Finset.sum_eq_single (0 : Fin (m + 1))]
          · simp [B, U]
          · intro k _ hk; simp [U, hk]
          · intro h0; exact absurd (Finset.mem_univ 0) h0
        · simp only [hj, ↓reduceIte]
          have hsum : ∑ k : Fin (m + 1), B i k * U k j = B i 0 * U 0 j + B i j * U j j := by
            rw [← Finset.sum_subset (s₁ := {0, j}) (Finset.subset_univ _)]
            · rw [Finset.sum_pair (Ne.symm hj)]
            · intro k _ hk
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
              simp [U, hk.1, hk.2]
          rw [hsum]
          simp [B, A, U, hj, Ne.symm hj, Matrix.one_apply]
      have hBU_det : (B * U).det = u 0 := by
        rw [hBU, Matrix.det_succ_column_zero]
        rw [Finset.sum_eq_single (0 : Fin (m + 1))]
        · simp only [Fin.val_zero, pow_zero, one_mul, Matrix.of_apply, ↓reduceIte, Fin.succAbove_zero]
          have hsub : (Matrix.of fun i j : Fin (m + 1) => if j = 0 then u i else if i = j then 1 else 0).submatrix
              Fin.succ Fin.succ = (1 : Matrix (Fin m) (Fin m) ℝ) := by
            ext i j; simp [Fin.succ_ne_zero, Matrix.one_apply, Fin.succ_inj]
          rw [hsub, Matrix.det_one, mul_one]
        · intro i _ hi
          have hzero : ((Matrix.of fun a b : Fin (m + 1) => if b = 0 then u a else if a = b then 1 else 0).submatrix
              i.succAbove Fin.succ).det = 0 := by
            -- Row 0 of the submatrix is all 0 (since i ≠ 0, i.succAbove 0 = 0, and Fin.succ j ≠ 0!)
            have hm_pos : 0 < m := by
              have h1 : i.1 ≠ 0 := Fin.val_ne_of_ne hi
              omega
            let z : Fin m := ⟨0, hm_pos⟩
            refine Matrix.det_eq_zero_of_row_eq_zero z fun j => ?_
            have h0 : i.succAbove z = 0 := by
              rw [Fin.succAbove_of_castSucc_lt i z (show z.castSucc < i by exact Fin.pos_iff_ne_zero.mpr hi)]
              rfl
            simp [h0, Fin.succ_ne_zero, (Fin.succ_ne_zero j).symm]
          rw [hzero, mul_zero]
        · intro h0; exact absurd (Finset.mem_univ 0) h0
      have hB_det : B.det = u 0 := by
        have := Matrix.det_mul B U
        rw [hU_det, mul_one] at this
        linarith
      rw [hA2_eq, hB_det, mul_comm]
    rw [hdet_add, hA1, hA2, Fin.sum_univ_succ]; ring

/-- Section 9 product counterexample matrix `M = I + 1 1ᵀ` of size `n ≥ 2`:
`det M = n + 1 > 0` and its derivative in entry `(0, n - 1)` is strictly negative (`-1`). -/
theorem allOnes_add_one_det_deriv_neg {n : ℕ} (hn : 2 ≤ n) :
    let M : Matrix (Fin n) (Fin n) ℝ := 1 + Matrix.of fun _ _ => (1 : ℝ)
    0 < M.det ∧
    HasDerivAt
      (fun t : ℝ => (M + t • matrixUnit ⟨0, by omega⟩ ⟨n - 1, by omega⟩).det)
      (-1 : ℝ) 0 := by
  intro M
  have hM_det : M.det = (n : ℝ) + 1 := by
    have h := det_one_add_vecMulVec (fun _ : Fin n => (1 : ℝ)) (fun _ : Fin n => (1 : ℝ))
    simpa [M, add_comm] using h
  refine ⟨by rw [hM_det]; positivity, ?_⟩
  -- Explicit inverse Minv = 1 - (1 / (n + 1)) • J
  let c : ℝ := 1 / ((n : ℝ) + 1)
  let Minv : Matrix (Fin n) (Fin n) ℝ := 1 - c • Matrix.of fun _ _ => (1 : ℝ)
  have hMM : M * Minv = 1 := by
    ext i j
    simp only [M, Minv, Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.of_apply, Matrix.one_apply, smul_eq_mul, mul_one]
    have h1 : ∑ x : Fin n, ((if i = x then (1 : ℝ) else 0) + 1) * ((if x = j then 1 else 0) - c) =
        (if i = j then 1 else 0) - c + 1 - (n : ℝ) * c := by
      have hsplit : ∀ x : Fin n,
          ((if i = x then (1 : ℝ) else 0) + 1) * ((if x = j then 1 else 0) - c) =
          (if i = x then (if x = j then 1 else 0) else 0) - (if i = x then c else 0) +
          (if x = j then 1 else 0) - c := fun x => by split_ifs <;> ring
      simp_rw [hsplit]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hs1 : ∑ x : Fin n, (if i = x then (if x = j then (1 : ℝ) else 0) else 0) = if i = j then 1 else 0 := by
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
    rw [h1]
    have hnc : (n : ℝ) * c + c = 1 := by
      dsimp [c]
      have hne : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    linarith
  -- For any t, M + t • E_{0, n-1} = M * (1 + t • (Minv * E_{0, n-1}))
  let i0 : Fin n := ⟨0, by omega⟩
  let j0 : Fin n := ⟨n - 1, by omega⟩
  have hij : i0 ≠ j0 := by intro h; have := congrArg Fin.val h; dsimp [i0, j0] at this; omega
  have hdet_t : ∀ t : ℝ, (M + t • matrixUnit i0 j0).det = ((n : ℝ) + 1) - t := by
    intro t
    let u : Fin n → ℝ := fun i => t * Minv i i0
    let v : Fin n → ℝ := fun j => if j = j0 then 1 else 0
    have hfac : M + t • matrixUnit i0 j0 = M * (1 + Matrix.of fun i j => u i * v j) := by
      rw [Matrix.mul_add, Matrix.mul_one]
      congr 1
      have hME : M * (Matrix.of fun i j => u i * v j) = t • (M * Minv * matrixUnit i0 j0) := by
        ext i j
        simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, matrixUnit, u, v, smul_eq_mul]
        by_cases hj : j = j0
        · subst hj
          simp only [↓reduceIte, mul_one, and_true]
          calc ∑ x : Fin n, M i x * (t * Minv x i0)
              = t * ∑ x : Fin n, M i x * Minv x i0 := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
            _ = t * (M * Minv) i i0 := rfl
            _ = t * ∑ x : Fin n, (M * Minv) i x * (if x = i0 then 1 else 0) := by
                congr 1; symm; rw [Finset.sum_eq_single i0] <;> simp
        · simp [hj]
      rw [hME, hMM, Matrix.one_mul]
    rw [hfac, Matrix.det_mul, hM_det, det_one_add_vecMulVec]
    have hsum : ∑ i : Fin n, u i * v i = t * Minv j0 i0 := by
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
  have hfun : (fun t : ℝ => (M + t • matrixUnit i0 j0).det) = fun t => ((n : ℝ) + 1) - t := funext hdet_t
  rw [hfun]
  simpa using (hasDerivAt_id (0 : ℝ)).const_sub ((n : ℝ) + 1)

/-! ## 3. Section 9 perturbation criterion -/

private lemma contDiffAt_deriv_of_succ {f : ℝ → ℝ} {x : ℝ} {n : ℕ}
    (hf : ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞) f x) :
    ContDiffAt ℝ (n : WithTop ℕ∞) (deriv f) x := by
  have hev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞) f y := hf.eventually (by simp)
  obtain ⟨s, hs_sub, hs_open, hx_mem⟩ := mem_nhds_iff.mp hev
  have hcd : ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) f s :=
    fun y hy => (hs_sub hy).contDiffWithinAt
  have h1 : ContDiffOn ℝ (n : WithTop ℕ∞) (deriv f) s :=
    hcd.deriv_of_isOpen hs_open (by norm_cast)
  exact h1.contDiffAt (hs_open.mem_nhds hx_mem)

/-- Section 9 perturbation criterion: if `F` is `C²` near `x = 0` with `F(0) > 0` and `F'(0) < 0`,
then for small enough `u > 0`, `t ↦ log (F (u * (exp t - 1)))` is strictly decreasing and
violates midpoint log-convexity on arbitrarily small neighborhoods of `0`. -/
theorem strict_decrease_and_non_logConvex_of_neg_deriv
    {F : ℝ → ℝ} (hF : ContDiffAt ℝ 2 F 0) (hpos : 0 < F 0) (hneg : deriv F 0 < 0) :
    ∀ᶠ (u : ℝ) in 𝓝[>] 0, ∀ δ > 0,
      ∃ t₀ t₁ : ℝ, |t₀| < δ ∧ |t₁| < δ ∧ t₀ < t₁ ∧
        F (u * (Real.exp t₁ - 1)) < F (u * (Real.exp t₀ - 1)) ∧
        (F (u * (Real.exp t₀ - 1))) ^ (1 / 2 : ℝ) * (F (u * (Real.exp t₁ - 1))) ^ (1 / 2 : ℝ) <
          F (u * (Real.exp ((t₀ + t₁) / 2) - 1)) := by
  -- L(x) = log (F x) is C² near 0, with L'(0) = F'(0)/F(0) < 0!
  let L : ℝ → ℝ := fun x => Real.log (F x)
  have hL : ContDiffAt ℝ 2 L 0 := (Real.contDiffAt_log.mpr hpos.ne').comp 0 hF
  have hF_diff : DifferentiableAt ℝ F 0 := (hF.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableAt one_ne_zero
  have hL_deriv0 : deriv L 0 = deriv F 0 / F 0 := by
    have h1 : HasDerivAt L (deriv F 0 / F 0) 0 := (hF_diff.hasDerivAt).log hpos.ne'
    exact h1.deriv
  have hL'_neg : deriv L 0 < 0 := by rw [hL_deriv0]; exact div_neg_of_neg_of_pos hneg hpos
  -- Choose u₀ > 0 such that u₀ * |deriv (deriv L) 0| < |deriv L 0| / 2
  set a := deriv L 0
  set b := deriv (deriv L) 0
  have ha_neg : a < 0 := hL'_neg
  have hna_pos : 0 < -a := neg_pos.mpr ha_neg
  set u₀ := (-a) / (2 * (|b| + 1))
  have hu₀_pos : 0 < u₀ := by positivity
  filter_upwards [Ioo_mem_nhdsGT hu₀_pos] with u hu
  have hu_pos : 0 < u := hu.1
  have hu_lt : u < u₀ := hu.2
  -- Define g(t) = L (u * (exp t - 1))
  let φ : ℝ → ℝ := fun t => u * (Real.exp t - 1)
  let g : ℝ → ℝ := fun t => L (φ t)
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφ_cd : ContDiff ℝ 2 φ := contDiff_const.mul ((Real.contDiff_exp.of_le le_top).sub contDiff_const)
  have hL_at : ContDiffAt ℝ 2 L (φ 0) := by rwa [hφ0]
  have hg_cd : ContDiffAt ℝ 2 g 0 := hL_at.comp (0 : ℝ) hφ_cd.contDiffAt
  -- Since g is C² at 0, g' is continuous near 0 and g'' is continuous near 0!
  -- Specifically, compute g'(0) = u * a < 0 and g''(0) = u * a + u^2 * b < u * a / 2 < 0!
  have hφ_deriv : ∀ t, HasDerivAt φ (u * Real.exp t) t := fun t => by
    simpa using ((Real.hasDerivAt_exp t).sub_const 1).const_mul u
  have hg_ev_cd2 : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 g t := hg_cd.eventually (by norm_num)
  have hg_ev_Fpos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < F (φ t) := by
    have hF_at : ContinuousAt F (φ 0) := by rw [hφ0]; exact hF.continuousAt
    have hc : ContinuousAt (fun t => F (φ t)) 0 := hF_at.comp hφ_cd.continuous.continuousAt
    exact hc.eventually (isOpen_Ioi.mem_nhds (by simpa [hφ0] using hpos))
  -- Compute deriv g near 0 and deriv (deriv g) at 0
  have hL_ev_cd1 : ∀ᶠ x in 𝓝 (0 : ℝ), ContDiffAt ℝ 1 L x :=
    (hL.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).eventually (by norm_num)
  have hφ_cont : ContinuousAt φ 0 := hφ_cd.continuous.continuousAt
  have hg_deriv_ev : (deriv g) =ᶠ[𝓝 (0 : ℝ)] (fun t => deriv L (φ t) * (u * Real.exp t)) := by
    have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 1 L (φ t) :=
      hφ_cont.eventually (by rwa [hφ0])
    filter_upwards [h1] with t ht
    have hLd : HasDerivAt L (deriv L (φ t)) (φ t) := (ht.differentiableAt one_ne_zero).hasDerivAt
    exact (hLd.comp t (hφ_deriv t)).deriv
  have hg'_0 : deriv g 0 = u * a := by
    have := hg_deriv_ev.self_of_nhds
    simp [hφ0, a, mul_comm] at this ⊢; exact this
  have hg''_0 : deriv (deriv g) 0 = u * a + u ^ 2 * b := by
    rw [hg_deriv_ev.deriv_eq]
    have hL'_cd1 : ContDiffAt ℝ 1 (deriv L) 0 := contDiffAt_deriv_of_succ (n := 1) hL
    have hL'_d : HasDerivAt (deriv L) b 0 := (hL'_cd1.differentiableAt one_ne_zero).hasDerivAt
    have hL'_d' : HasDerivAt (deriv L) b (φ 0) := by rwa [hφ0]
    have hcomp : HasDerivAt (fun t => deriv L (φ t)) (b * (u * Real.exp 0)) 0 :=
      hL'_d'.comp (0 : ℝ) (hφ_deriv 0)
    have hexp : HasDerivAt (fun t => u * Real.exp t) (u * Real.exp 0) 0 := by
      simpa using (Real.hasDerivAt_exp 0).const_mul u
    have hmul := hcomp.fun_mul hexp
    rw [hmul.deriv, hφ0, Real.exp_zero, mul_one]
    dsimp [a, b]; ring
  have hg''_neg : deriv (deriv g) 0 < 0 := by
    rw [hg''_0]
    have h1 : u * |b| < -a / 2 := by
      have hlt : u * (|b| + 1) < -a / 2 := by
        have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (|b| + 1))).mp hu_lt
        linarith
      nlinarith [hu_pos]
    have h2 : u ^ 2 * b ≤ u * (u * |b|) := by
      have : b ≤ |b| := le_abs_self b
      nlinarith [sq_nonneg u, hu_pos]
    nlinarith [hu_pos, ha_neg, h1, h2]
  have hg'_neg : deriv g 0 < 0 := by rw [hg'_0]; nlinarith
  -- By continuity of deriv g and deriv (deriv g) at 0, find r > 0 where g' < 0 and g'' < 0 on (-r, r)
  have hg'_cont : ContinuousAt (deriv g) 0 :=
    (contDiffAt_deriv_of_succ (n := 1) hg_cd).continuousAt
  have hg''_cont : ContinuousAt (deriv (deriv g)) 0 :=
    (contDiffAt_deriv_of_succ (n := 0) (contDiffAt_deriv_of_succ (n := 1) hg_cd)).continuousAt
  have hev_all : ∀ᶠ t in 𝓝 (0 : ℝ),
      ContDiffAt ℝ 2 g t ∧ 0 < F (φ t) ∧ deriv g t < 0 ∧ deriv (deriv g) t < 0 :=
    hg_ev_cd2.and (hg_ev_Fpos.and ((hg'_cont.eventually (isOpen_Iio.mem_nhds hg'_neg)).and
      (hg''_cont.eventually (isOpen_Iio.mem_nhds hg''_neg))))
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.eventually_nhds_iff.mp hev_all
  intro δ hδ
  set h := min (δ / 2) (r / 2)
  have hh_pos : 0 < h := lt_min (by linarith) (by linarith)
  have hh_lt_δ : h < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hh_lt_r : h < r := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  refine ⟨0, h, by simpa using hδ, by rw [abs_of_pos hh_pos]; exact hh_lt_δ, hh_pos, ?_, ?_⟩
  · -- Strict decrease: g(h) < g(0) by MVT, then exp
    have hball : ∀ t ∈ Set.Icc (0 : ℝ) h, t ∈ Metric.ball (0 : ℝ) r := fun t ht => by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; exact lt_of_le_of_lt ht.2 hh_lt_r
    have hdiff : ∀ t ∈ Set.Ioo (0 : ℝ) h, DifferentiableAt ℝ g t := fun t ht =>
      ((hr_sub (hball t ⟨ht.1.le, ht.2.le⟩)).1.of_le (by norm_num)).differentiableAt one_ne_zero
    have hcont : ContinuousOn g (Set.Icc 0 h) := fun t ht =>
      (hr_sub (hball t ht)).1.continuousAt.continuousWithinAt
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope g hh_pos hcont (fun t ht => (hdiff t ht).differentiableWithinAt)
    have hc_neg : deriv g c < 0 := (hr_sub (hball c ⟨hc_mem.1.le, hc_mem.2.le⟩)).2.2.1
    have hg_lt : g h < g 0 := by
      have := (div_lt_iff₀ (by linarith : (0 : ℝ) < h - 0)).mp (hc_eq ▸ hc_neg)
      linarith
    have hF0 : 0 < F (φ 0) := (hr_sub (hball 0 ⟨le_rfl, hh_pos.le⟩)).2.1
    have hFh : 0 < F (φ h) := (hr_sub (hball h ⟨hh_pos.le, le_rfl⟩)).2.1
    exact (Real.log_lt_log_iff hFh hF0).mp hg_lt
  · -- Strict concavity: g(h/2) > (g(0) + g(h))/2 by MVT on [0, h/2] and [h/2, h], then exp!
    have hball : ∀ t ∈ Set.Icc (0 : ℝ) h, t ∈ Metric.ball (0 : ℝ) r := fun t ht => by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; exact lt_of_le_of_lt ht.2 hh_lt_r
    have hcont_g : ContinuousOn g (Set.Icc 0 h) := fun t ht =>
      (hr_sub (hball t ht)).1.continuousAt.continuousWithinAt
    have hdiff_g : ∀ t ∈ Set.Icc (0 : ℝ) h, DifferentiableAt ℝ g t := fun t ht =>
      ((hr_sub (hball t ht)).1.of_le (by norm_num)).differentiableAt one_ne_zero
    obtain ⟨c₁, hc₁, heq₁⟩ := exists_deriv_eq_slope g (show (0 : ℝ) < h / 2 by linarith)
      (hcont_g.mono fun t ht => ⟨ht.1, by linarith [ht.2]⟩)
      (fun t ht => (hdiff_g t ⟨ht.1.le, by linarith [ht.2]⟩).differentiableWithinAt)
    obtain ⟨c₂, hc₂, heq₂⟩ := exists_deriv_eq_slope g (show h / 2 < h by linarith)
      (hcont_g.mono fun t ht => ⟨by linarith [ht.1], ht.2⟩)
      (fun t ht => (hdiff_g t ⟨by linarith [ht.1], ht.2.le⟩).differentiableWithinAt)
    have hc₁₂ : c₁ < c₂ := lt_trans hc₁.2 hc₂.1
    have hcont_g' : ContinuousOn (deriv g) (Set.Icc c₁ c₂) := fun t ht =>
      (contDiffAt_deriv_of_succ (n := 1) (hr_sub (hball t ⟨by linarith [hc₁.1, ht.1], by linarith [hc₂.2, ht.2]⟩)).1).continuousAt.continuousWithinAt
    have hdiff_g' : ∀ t ∈ Set.Ioo c₁ c₂, DifferentiableAt ℝ (deriv g) t := fun t ht =>
      (contDiffAt_deriv_of_succ (n := 1) (hr_sub (hball t ⟨by linarith [hc₁.1, ht.1], by linarith [hc₂.2, ht.2]⟩)).1).differentiableAt one_ne_zero
    obtain ⟨c₃, hc₃, heq₃⟩ := exists_deriv_eq_slope (deriv g) hc₁₂ hcont_g'
      (fun t ht => (hdiff_g' t ht).differentiableWithinAt)
    have hc₃_neg : deriv (deriv g) c₃ < 0 :=
      (hr_sub (hball c₃ ⟨by linarith [hc₁.1, hc₃.1], by linarith [hc₂.2, hc₃.2]⟩)).2.2.2
    have hg'_lt : deriv g c₂ < deriv g c₁ := by
      have := (div_lt_iff₀ (sub_pos.mpr hc₁₂)).mp (heq₃ ▸ hc₃_neg)
      linarith
    have hmid_gt : (g 0 + g h) / 2 < g ((0 + h) / 2) := by
      have h1 : g (h / 2) - g 0 = (h / 2) * deriv g c₁ := by
        rw [heq₁]; field_simp [hh_pos.ne']; ring
      have h2 : g h - g (h / 2) = (h / 2) * deriv g c₂ := by
        rw [heq₂]; have hsub : h - h / 2 = h / 2 := by ring
        rw [hsub]; field_simp [hh_pos.ne']
      rw [zero_add]
      nlinarith [hh_pos]
    have hF0 : 0 < F (φ 0) := (hr_sub (hball 0 ⟨le_rfl, hh_pos.le⟩)).2.1
    have hFh : 0 < F (φ h) := (hr_sub (hball h ⟨hh_pos.le, le_rfl⟩)).2.1
    have hFm : 0 < F (φ ((0 + h) / 2)) :=
      (hr_sub (hball ((0 + h) / 2) ⟨by linarith, by linarith⟩)).2.1
    have hlog_lhs : Real.log ((F (φ 0)) ^ (1 / 2 : ℝ) * (F (φ h)) ^ (1 / 2 : ℝ)) = (g 0 + g h) / 2 := by
      rw [Real.log_mul (Real.rpow_pos_of_pos hF0 _).ne' (Real.rpow_pos_of_pos hFh _).ne',
        Real.log_rpow hF0, Real.log_rpow hFh]
      dsimp [g, L]; ring
    exact (Real.log_lt_log_iff (mul_pos (Real.rpow_pos_of_pos hF0 _) (Real.rpow_pos_of_pos hFh _)) hFm).mp
      (by rwa [hlog_lhs])

/-! ## 4. Section 8 Kronecker product multiplicativity -/

/-- For any finite-dimensional matrix `A : Matrix (Fin m) (Fin n) ℝ`,
`matrixSchattenSum q A = ∑ i : Fin n, (eigenvalues (Aᵀ A) i)^(q/2)`. -/
lemma matrixSchattenSum_eq_sum_eigenvalues {m n : ℕ} {q : ℝ} (hq : 0 < q)
    (A : Matrix (Fin m) (Fin n) ℝ) :
    let T := (Matrix.toEuclideanLin A).toContinuousLinearMap
    matrixSchattenSum q A =
      ∑ i : Fin n, (T.toLinearMap.isSymmetric_adjoint_comp_self.eigenvalues (by simp) i) ^ (q / 2) := by
  intro T
  unfold matrixSchattenSum schattenSum
  have hsupp : ∀ j : ℕ, n ≤ j → (singularValue T j) ^ q = 0 := fun j hj => by
    rw [singularValue_eq_linearMap_singularValues,
      T.toLinearMap.singularValues_of_finrank_le (by simpa using hj), Real.zero_rpow hq.ne']
  rw [tsum_eq_sum (s := Finset.range n) (fun j hj => hsupp j (not_lt.mp (Finset.mem_range.not.mp hj)))]
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [singularValue_eq_linearMap_singularValues]
  have h1 := T.toLinearMap.singularValues_fin (by simp : Module.finrank ℝ (Euc n) = n) i
  have hnn : 0 ≤ T.toLinearMap.isSymmetric_adjoint_comp_self.eigenvalues (by simp) i := by
    have hsq := T.toLinearMap.sq_singularValues_fin (by simp : Module.finrank ℝ (Euc n) = n) i
    rw [← hsq]; exact sq_nonneg _
  rw [h1, Real.sqrt_eq_rpow, ← Real.rpow_mul hnn]
  ring_nf

private lemma toEuclideanLin_adjoint_eq_transpose {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] (M : Matrix ι₁ ι₂ ℝ) :
    (Matrix.toEuclideanLin M).adjoint = Matrix.toEuclideanLin Mᵀ := by
  apply LinearMap.ext
  intro y
  apply ext_inner_right ℝ
  intro x
  rw [LinearMap.adjoint_inner_left]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, Matrix.transpose_apply]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma toEuclideanLin_adjoint_comp_self {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂] (M : Matrix ι₁ ι₂ ℝ) :
    (Matrix.toEuclideanLin M).adjoint ∘ₗ Matrix.toEuclideanLin M =
      Matrix.toEuclideanLin (Mᵀ * M) := by
  rw [toEuclideanLin_adjoint_eq_transpose]
  exact (Matrix.toLpLin_mul 2 2 2 Mᵀ M).symm

private lemma card_filter_eq_finrank_eigenspace
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {J : Type*} [Fintype J] [DecidableEq J]
    {S : E →ₗ[ℝ] E} (hS : S.IsSymmetric)
    (b : OrthonormalBasis J ℝ E) (α : J → ℝ)
    (hα : ∀ j, S (b j) = α j • b j) (c : ℝ) :
    (Finset.univ.filter (fun j : J => α j = c)).card =
      Module.finrank ℝ (Module.End.eigenspace S c) := by
  let s := Finset.univ.filter (fun j : J => α j = c)
  have hspan : Submodule.span ℝ (Set.range (fun j : s => b j.1)) = Module.End.eigenspace S c := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      dsimp only
      rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff, hα j.1, (Finset.mem_filter.mp j.2).2]
    · intro v hv
      rw [Module.End.mem_eigenspace_iff] at hv
      have hv_eq : v = ∑ j : J, ⟪b j, v⟫ • b j := by
        simpa [OrthonormalBasis.repr_apply_apply] using (b.sum_repr' v).symm
      have hzero : ∀ j : J, α j ≠ c → ⟪b j, v⟫ = 0 := by
        intro j hj
        have h1 : α j * ⟪b j, v⟫ = c * ⟪b j, v⟫ := by
          calc α j * ⟪b j, v⟫ = ⟪α j • b j, v⟫ := (real_inner_smul_left _ _ _).symm
            _ = ⟪S (b j), v⟫ := by rw [hα j]
            _ = ⟪b j, S v⟫ := hS (b j) v
            _ = ⟪b j, c • v⟫ := by rw [hv]
            _ = c * ⟪b j, v⟫ := real_inner_smul_right _ _ _
        have hsub : (α j - c) * ⟪b j, v⟫ = 0 := by linarith
        exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hj)
      rw [hv_eq]
      have hsum_s : ∑ j : J, ⟪b j, v⟫ • b j = ∑ j ∈ s, ⟪b j, v⟫ • b j := by
        symm
        refine Finset.sum_subset (Finset.subset_univ s) fun j _ hj => ?_
        have hne : α j ≠ c := by simpa [s] using hj
        rw [hzero j hne, zero_smul]
      rw [hsum_s]
      refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
  have hli : LinearIndependent ℝ (fun j : s => b j.1) :=
    (b.orthonormal.comp (fun j : s => j.1) (fun _ _ h => Subtype.ext h)).linearIndependent
  have hdim := finrank_span_eq_card hli
  rw [hspan, Fintype.card_coe] at hdim
  exact hdim.symm

/-- Spectral invariance: for any symmetric endomorphism `S` on a finite-dimensional real inner
product space `E`, if `(e_i, μ_i)` is any orthonormal eigenbasis of `S`, then for every function
`φ : ℝ → ℝ`, `∑ i, φ (μ_i) = ∑ j, φ (hS.eigenvalues hn j)`. -/
private lemma sum_apply_eigenvalues_eq_of_orthonormal_eigenvectors
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {I : Type*} [Fintype I] [DecidableEq I]
    {S : E →ₗ[ℝ] E} (hS : S.IsSymmetric) {N : ℕ} (hN : Module.finrank ℝ E = N)
    (e : I → E) (he : Orthonormal ℝ e) (hcard : Fintype.card I = N)
    (μ : I → ℝ) (heig : ∀ i : I, S (e i) = μ i • e i) (φ : ℝ → ℝ) :
    ∑ i : I, φ (μ i) = ∑ j : Fin N, φ (hS.eigenvalues hN j) := by
  -- For every c ∈ ℝ, #{i : μ i = c} = finrank (eigenspace S c) = #{j : eigenvalues j = c}!
  let hbasis_e : OrthonormalBasis I ℝ E :=
    (basisOfLinearIndependentOfCardEqFinrank' e he.linearIndependent (by rw [hcard, hN])).toOrthonormalBasis
      (by rwa [coe_basisOfLinearIndependentOfCardEqFinrank'])
  have hcount_eq : ∀ c : ℝ,
      (Finset.univ.filter (fun i : I => μ i = c)).card =
      (Finset.univ.filter (fun j : Fin N => hS.eigenvalues hN j = c)).card := fun c => by
    have h1 := card_filter_eq_finrank_eigenspace hS hbasis_e μ (fun i => by
      have : hbasis_e i = e i := by
        simp [hbasis_e, Module.Basis.coe_toOrthonormalBasis, coe_basisOfLinearIndependentOfCardEqFinrank']
      rw [this]; exact heig i) c
    have h2 := card_filter_eq_finrank_eigenspace hS (hS.eigenvectorBasis hN) (hS.eigenvalues hN)
      (fun j => by simp) c
    exact h1.trans h2.symm
  let vals : Finset ℝ := Finset.univ.image μ ∪ Finset.univ.image (hS.eigenvalues hN)
  have hsum1 : ∑ i : I, φ (μ i) =
      ∑ c ∈ vals, ((Finset.univ.filter (fun i : I => μ i = c)).card : ℝ) * φ c := by
    have hfiber := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := vals) (g := μ)
      (f := fun i => φ (μ i)) (fun i _ => Finset.mem_union_left _ (Finset.mem_image_of_mem μ (Finset.mem_univ i)))
    rw [← hfiber]
    refine Finset.sum_congr rfl fun c _ => ?_
    calc ∑ i ∈ Finset.univ.filter (fun i : I => μ i = c), φ (μ i)
        = ∑ _i ∈ Finset.univ.filter (fun i : I => μ i = c), φ c :=
          Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
      _ = ((Finset.univ.filter (fun i : I => μ i = c)).card : ℝ) * φ c := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hsum2 : ∑ j : Fin N, φ (hS.eigenvalues hN j) =
      ∑ c ∈ vals, ((Finset.univ.filter (fun j : Fin N => hS.eigenvalues hN j = c)).card : ℝ) * φ c := by
    have hfiber := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := vals) (g := hS.eigenvalues hN)
      (f := fun j => φ (hS.eigenvalues hN j))
      (fun j _ => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
    rw [← hfiber]
    refine Finset.sum_congr rfl fun c _ => ?_
    calc ∑ j ∈ Finset.univ.filter (fun j : Fin N => hS.eigenvalues hN j = c), φ (hS.eigenvalues hN j)
        = ∑ _j ∈ Finset.univ.filter (fun j : Fin N => hS.eigenvalues hN j = c), φ c :=
          Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]
      _ = ((Finset.univ.filter (fun j : Fin N => hS.eigenvalues hN j = c)).card : ℝ) * φ c := by
          simp [Finset.sum_const, nsmul_eq_mul]
  rw [hsum1, hsum2]
  exact Finset.sum_congr rfl fun c _ => by rw [hcount_eq c]

/-- Section 8 tensor-power multiplicativity: for real matrices `A, B` and `q > 0`,
the Schatten `q`-power sum of the Kronecker product `A ⊗_K B` equals the product of the
Schatten `q`-power sums of `A` and `B`. -/
theorem matrixSchattenSum_kronecker {m₁ n₁ m₂ n₂ : ℕ} {q : ℝ} (hq : 0 < q)
    (A : Matrix (Fin m₁) (Fin n₁) ℝ) (B : Matrix (Fin m₂) (Fin n₂) ℝ) :
    schattenSum
      ((Matrix.toEuclideanLin (A ⊗ₖ B)).toContinuousLinearMap) q =
      matrixSchattenSum q A * matrixSchattenSum q B := by
  let TA := (Matrix.toEuclideanLin A).toContinuousLinearMap
  let TB := (Matrix.toEuclideanLin B).toContinuousLinearMap
  let TK := (Matrix.toEuclideanLin (A ⊗ₖ B)).toContinuousLinearMap
  have hdimA : Module.finrank ℝ (Euc n₁) = n₁ := by simp
  have hdimB : Module.finrank ℝ (Euc n₂) = n₂ := by simp
  have hdimK : Module.finrank ℝ (EuclideanSpace ℝ (Fin n₁ × Fin n₂)) = n₁ * n₂ := by simp
  set hSA := TA.toLinearMap.isSymmetric_adjoint_comp_self
  set hSB := TB.toLinearMap.isSymmetric_adjoint_comp_self
  set hSK := TK.toLinearMap.isSymmetric_adjoint_comp_self
  set bA := hSA.eigenvectorBasis hdimA
  set bB := hSB.eigenvectorBasis hdimB
  set lamA := hSA.eigenvalues hdimA
  set lamB := hSB.eigenvalues hdimB
  let e_fun : Fin n₁ × Fin n₂ → EuclideanSpace ℝ (Fin n₁ × Fin n₂) := fun p =>
    WithLp.toLp 2 fun x : Fin n₁ × Fin n₂ => (bA p.1) x.1 * (bB p.2) x.2
  have he_orth : Orthonormal ℝ e_fun := by
    rw [orthonormal_iff_ite]
    intro p r
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, e_fun]
    rw [Fintype.sum_prod_type]
    have hfac : ∑ x₁ : Fin n₁, ∑ x₂ : Fin n₂,
        ((bA r.1) x₁ * (bB r.2) x₂) * ((bA p.1) x₁ * (bB p.2) x₂) =
        (∑ x₁ : Fin n₁, (bA r.1) x₁ * (bA p.1) x₁) * (∑ x₂ : Fin n₂, (bB r.2) x₂ * (bB p.2) x₂) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x₂ _ => by ring
    rw [hfac]
    have h1 : ∑ x₁ : Fin n₁, (bA r.1) x₁ * (bA p.1) x₁ = if p.1 = r.1 then 1 else 0 := by
      simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] using
        (orthonormal_iff_ite.mp bA.orthonormal p.1 r.1)
    have h2 : ∑ x₂ : Fin n₂, (bB r.2) x₂ * (bB p.2) x₂ = if p.2 = r.2 then 1 else 0 := by
      simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] using
        (orthonormal_iff_ite.mp bB.orthonormal p.2 r.2)
    rw [h1, h2]
    by_cases hpr : p = r
    · subst hpr; simp
    · simp only [hpr, ↓reduceIte]
      by_cases h1' : p.1 = r.1
      · have h2' : p.2 ≠ r.2 := fun h => hpr (Prod.ext h1' h)
        simp [h2']
      · simp [h1']
  have hTK_eig : ∀ p : Fin n₁ × Fin n₂,
      (TK.toLinearMap.adjoint ∘ₗ TK.toLinearMap) (e_fun p) = (lamA p.1 * lamB p.2) • e_fun p := by
    intro p
    have hTK_mat : TK.toLinearMap.adjoint ∘ₗ TK.toLinearMap =
        Matrix.toEuclideanLin ((Aᵀ * A) ⊗ₖ (Bᵀ * B)) := by
      change (Matrix.toEuclideanLin (A ⊗ₖ B)).adjoint ∘ₗ Matrix.toEuclideanLin (A ⊗ₖ B) = _
      rw [toEuclideanLin_adjoint_comp_self, ← Matrix.kroneckerMap_transpose, ← Matrix.mul_kronecker_mul]
    have hTA_mat : TA.toLinearMap.adjoint ∘ₗ TA.toLinearMap = Matrix.toEuclideanLin (Aᵀ * A) :=
      toEuclideanLin_adjoint_comp_self A
    have hTB_mat : TB.toLinearMap.adjoint ∘ₗ TB.toLinearMap = Matrix.toEuclideanLin (Bᵀ * B) :=
      toEuclideanLin_adjoint_comp_self B
    rw [hTK_mat]
    ext ⟨x₁, x₂⟩
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec,
      dotProduct, Matrix.kroneckerMap_apply, e_fun, PiLp.smul_apply, smul_eq_mul]
    rw [Fintype.sum_prod_type]
    have hfac : ∑ y₁ : Fin n₁, ∑ y₂ : Fin n₂,
        ((Aᵀ * A) x₁ y₁ * (Bᵀ * B) x₂ y₂) * ((bA p.1) y₁ * (bB p.2) y₂) =
        (∑ y₁ : Fin n₁, (Aᵀ * A) x₁ y₁ * (bA p.1) y₁) *
        (∑ y₂ : Fin n₂, (Bᵀ * B) x₂ y₂ * (bB p.2) y₂) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y₂ _ => by ring
    rw [hfac]
    have h1 : ∑ y₁ : Fin n₁, (Aᵀ * A) x₁ y₁ * (bA p.1) y₁ = lamA p.1 * (bA p.1) x₁ := by
      have he : Matrix.toEuclideanLin (Aᵀ * A) (bA p.1) = lamA p.1 • bA p.1 := by
        rw [← hTA_mat]; exact hSA.apply_eigenvectorBasis hdimA p.1
      have he' := congrArg (fun v : Euc n₁ => v x₁) he
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct] using he'
    have h2 : ∑ y₂ : Fin n₂, (Bᵀ * B) x₂ y₂ * (bB p.2) y₂ = lamB p.2 * (bB p.2) x₂ := by
      have he : Matrix.toEuclideanLin (Bᵀ * B) (bB p.2) = lamB p.2 • bB p.2 := by
        rw [← hTB_mat]; exact hSB.apply_eigenvectorBasis hdimB p.2
      have he' := congrArg (fun v : Euc n₂ => v x₂) he
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct] using he'
    rw [h1, h2]; ring
  -- Express schattenSum TK q as ∑ j : Fin (n₁ * n₂), (hSK.eigenvalues hdimK j)^(q/2)
  have hTK_sum : schattenSum TK q = ∑ j : Fin (n₁ * n₂), (hSK.eigenvalues hdimK j) ^ (q / 2) := by
    unfold schattenSum
    have hsupp : ∀ j : ℕ, n₁ * n₂ ≤ j → (singularValue TK j) ^ q = 0 := fun j hj => by
      rw [singularValue_eq_linearMap_singularValues,
        TK.toLinearMap.singularValues_of_finrank_le (by rw [hdimK]; exact hj), Real.zero_rpow hq.ne']
    rw [tsum_eq_sum (s := Finset.range (n₁ * n₂)) (fun j hj => hsupp j (not_lt.mp (Finset.mem_range.not.mp hj)))]
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [singularValue_eq_linearMap_singularValues]
    have h1 := TK.toLinearMap.singularValues_fin hdimK i
    have hnn : 0 ≤ hSK.eigenvalues hdimK i := by
      have hsq := TK.toLinearMap.sq_singularValues_fin hdimK i
      rw [← hsq]; exact sq_nonneg _
    rw [h1, Real.sqrt_eq_rpow, ← Real.rpow_mul hnn]; ring_nf
  rw [hTK_sum, ← sum_apply_eigenvalues_eq_of_orthonormal_eigenvectors hSK hdimK e_fun he_orth
    (by simp) (fun p => lamA p.1 * lamB p.2) hTK_eig (fun x => x ^ (q / 2))]
  rw [matrixSchattenSum_eq_sum_eigenvalues hq A, matrixSchattenSum_eq_sum_eigenvalues hq B]
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hA_nn : 0 ≤ lamA i := by
    have hsq := TA.toLinearMap.sq_singularValues_fin hdimA i
    dsimp only [lamA]; rw [← hsq]; exact sq_nonneg _
  have hB_nn : 0 ≤ lamB j := by
    have hsq := TB.toLinearMap.sq_singularValues_fin hdimB j
    dsimp only [lamB]; rw [← hsq]; exact sq_nonneg _
  exact Real.mul_rpow hA_nn hB_nn

/-! ## 5. Lemma 7.2 (`lem:badmatrix`): negative derivative of `F(X) = tr (Xᵀ X)^{q/2}` -/

private lemma ring_choose_ofReal (a : ℝ) (k : ℕ) :
    Ring.choose (a : ℂ) k = ((Ring.choose a k : ℝ) : ℂ) := by
  have hpoch : (descPochhammer ℤ k).smeval (a : ℂ) = (((descPochhammer ℤ k).smeval a : ℝ) : ℂ) := by
    induction k with
    | zero => simp
    | succ j ihj =>
      simp [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
        Polynomial.smeval_X, Polynomial.smeval_natCast, ihj]
  have h1 := Ring.descPochhammer_eq_factorial_smul_choose (a : ℂ) k
  have h2 := Ring.descPochhammer_eq_factorial_smul_choose a k
  have hfac : ((Nat.factorial k : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [nsmul_eq_mul] at h1 h2
  have h2C : ((Nat.factorial k : ℂ)) * ((Ring.choose a k : ℝ) : ℂ) =
      (((descPochhammer ℤ k).smeval a : ℝ) : ℂ) := by exact_mod_cast h2.symm
  rw [← hpoch, h1] at h2C
  exact (mul_left_cancel₀ hfac h2C).symm

private lemma summable_abs_choose_mul_pow (a : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun k : ℕ => |Ring.choose a k| * r ^ k) := by
  have hC := Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := (a : ℂ))
  let rNN : NNReal := ⟨r, hr0⟩
  have hlt1 : ENNReal.ofNNReal rNN < (binomialSeries ℂ (a : ℂ)).radius := by
    refine lt_of_lt_of_le ?_ hC.r_le
    rw [← ENNReal.coe_one, ENNReal.coe_lt_coe]
    exact NNReal.coe_lt_coe.mp hr1
  have hsum_norm := (binomialSeries ℂ (a : ℂ)).summable_norm_mul_pow hlt1
  refine hsum_norm.congr fun k => ?_
  rw [binomialSeries, FormalMultilinearSeries.ofScalars_norm, ring_choose_ofReal,
    Complex.norm_real, Real.norm_eq_abs]
  rfl

/-- Real binomial series `(1 + x)^a = ∑' k, Ring.choose a k * x^k` for `|x| < 1`. -/
private lemma hasSum_one_add_rpow {a x : ℝ} (hx : |x| < 1) :
    HasSum (fun k : ℕ => Ring.choose a k * x ^ k) ((1 + x) ^ a) := by
  have hC := Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := (a : ℂ))
  have hx_ball : (x : ℂ) ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    exact ENNReal.ofReal_lt_one.mpr hx
  have hsumC := hC.hasSum hx_ball
  have hre := Complex.reCLM.hasSum hsumC
  have hrhs : Complex.re ((1 + (x : ℂ)) ^ (a : ℂ)) = (1 + x) ^ a := by
    have hpos : (0 : ℝ) < 1 + x := by linarith [(abs_lt.mp hx).1]
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_cpow hpos.le, Complex.ofReal_re]
  simp only [zero_add, Complex.reCLM_apply, hrhs] at hre
  refine hre.congr_fun fun k => ?_
  symm
  change ((binomialSeries ℂ (a : ℂ) k) (fun _ => (x : ℂ))).re = Ring.choose a k * x ^ k
  rw [binomialSeries_apply]
  have hprod : (List.ofFn (fun _ : Fin k => (x : ℂ))).prod = ((x ^ k : ℝ) : ℂ) := by
    simp
  rw [hprod, ring_choose_ofReal, smul_eq_mul, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Frobenius norm `√(∑_{i,j} (A i j)²)` of a real `n × n` matrix. -/
private def frobNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2)

private lemma frobNorm_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ frobNorm A :=
  Real.sqrt_nonneg _

private lemma abs_entry_le_frobNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    |A i j| ≤ frobNorm A := by
  have h1 : (A i j) ^ 2 ≤ ∑ a : Fin n, ∑ b : Fin n, (A a b) ^ 2 := by
    have hrow : (A i j) ^ 2 ≤ ∑ b : Fin n, (A i b) ^ 2 :=
      Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    exact hrow.trans (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.mem_univ i))
  rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h1

private lemma frobNorm_mul_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    frobNorm (A * B) ≤ frobNorm A * frobNorm B := by
  unfold frobNorm
  have hnnA : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [← Real.sqrt_mul hnnA]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i : Fin n, ∑ j : Fin n, ((A * B) i j) ^ 2
      ≤ ∑ i : Fin n, ∑ j : Fin n, (∑ k : Fin n, (A i k) ^ 2) * (∑ k : Fin n, (B k j) ^ 2) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        simpa [Matrix.mul_apply] using
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => A i k) (fun k => B k j)
    _ = (∑ i : Fin n, ∑ k : Fin n, (A i k) ^ 2) * (∑ k : Fin n, ∑ j : Fin n, (B k j) ^ 2) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.mul_sum, Finset.sum_comm]

private lemma frobNorm_pow_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ∀ k : ℕ, 1 ≤ k → frobNorm (A ^ k) ≤ (frobNorm A) ^ k := by
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m' =>
      rw [pow_succ, pow_succ]
      exact (frobNorm_mul_le (A ^ (m' + 1)) A).trans
        (mul_le_mul_of_nonneg_right (ih (by omega)) (frobNorm_nonneg A))

private lemma abs_trace_le_frobNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    |Matrix.trace A| ≤ (n : ℝ) * frobNorm A := by
  unfold Matrix.trace Matrix.diag
  calc |∑ i : Fin n, A i i|
      ≤ ∑ i : Fin n, |A i i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, frobNorm A := Finset.sum_le_sum fun i _ => abs_entry_le_frobNorm A i i
    _ = (n : ℝ) * frobNorm A := by simp

private lemma abs_eigenvalue_sub_one_le_frobNorm {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ)
    (hS : (Matrix.toEuclideanLin S).IsSymmetric) (i : Fin n) :
    |hS.eigenvalues (by simp) i - 1| ≤ frobNorm (S - 1) := by
  set b := hS.eigenvectorBasis (by simp : Module.finrank ℝ (Euc n) = n)
  set v := b i
  have hv_norm : ‖v‖ = 1 := b.orthonormal.1 i
  have h1 : (Matrix.toEuclideanLin (S - 1)) v = (hS.eigenvalues (by simp) i - 1) • v := by
    have heig := hS.apply_eigenvectorBasis (by simp : Module.finrank ℝ (Euc n) = n) i
    ext a
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.sub_mulVec,
      Matrix.one_mulVec, Pi.sub_apply, PiLp.smul_apply, smul_eq_mul, sub_mul, one_mul]
    have hea := congrArg (fun u : Euc n => u a) heig
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, PiLp.smul_apply,
      smul_eq_mul, RCLike.ofReal_real_eq_id, id_eq] at hea
    linarith
  have h2 : ‖(Matrix.toEuclideanLin (S - 1)) v‖ ≤ frobNorm (S - 1) * ‖v‖ := by
    have hsq : ‖(Matrix.toEuclideanLin (S - 1)) v‖ ^ 2 ≤ (frobNorm (S - 1) * ‖v‖) ^ 2 := by
      unfold frobNorm
      have hnnS : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, ((S - 1) i j) ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt hnnS, EuclideanSpace.norm_sq_eq]
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec,
        dotProduct, Real.norm_eq_abs, sq_abs]
      calc ∑ a : Fin n, (∑ c : Fin n, (S - 1) a c * v c) ^ 2
          ≤ ∑ a : Fin n, (∑ c : Fin n, ((S - 1) a c) ^ 2) * (∑ c : Fin n, (v c) ^ 2) :=
            Finset.sum_le_sum fun a _ => Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun c => (S - 1) a c) (fun c => v c)
        _ = (∑ a : Fin n, ∑ c : Fin n, ((S - 1) a c) ^ 2) * (∑ c : Fin n, (v c) ^ 2) := (Finset.sum_mul _ _ _).symm
    nlinarith [norm_nonneg ((Matrix.toEuclideanLin (S - 1)) v), mul_nonneg (frobNorm_nonneg (S - 1)) (norm_nonneg v)]
  rw [h1, norm_smul, Real.norm_eq_abs, hv_norm, mul_one, mul_one] at h2
  exact h2

/-- Trace of a polynomial `((Xᵀ X) - 1)^k` equals `∑_i (λ_i - 1)^k`. -/
private lemma trace_pow_sub_one_eq_sum_eigenvalues {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    let T := (Matrix.toEuclideanLin X).toContinuousLinearMap
    let hS := T.toLinearMap.isSymmetric_adjoint_comp_self
    Matrix.trace ((Xᵀ * X - 1) ^ k) = ∑ i : Fin n, (hS.eigenvalues (by simp) i - 1) ^ k := by
  intro T hS
  have hS_eq : T.toLinearMap.adjoint ∘ₗ T.toLinearMap = Matrix.toEuclideanLin (Xᵀ * X) :=
    toEuclideanLin_adjoint_comp_self X
  set b := hS.eigenvectorBasis (by simp : Module.finrank ℝ (Euc n) = n)
  -- Express trace via the orthonormal basis b: tr M = ∑ i, ⟪b i, M (b i)⟫!
  have htr_basis : ∀ M : Matrix (Fin n) (Fin n) ℝ,
      Matrix.trace M = ∑ i : Fin n, ⟪b i, Matrix.toEuclideanLin M (b i)⟫ := by
    intro M
    let e := EuclideanSpace.basisFun (Fin n) ℝ
    have htr_e : Matrix.trace M = ∑ a : Fin n, ∑ c : Fin n, M a c * (if a = c then 1 else 0) := by
      unfold Matrix.trace Matrix.diag
      refine Finset.sum_congr rfl fun a _ => by simp
    have horth_comp : ∀ a c : Fin n, ∑ i : Fin n, (b i) a * (b i) c = if a = c then 1 else 0 := by
      intro a c
      have h1 : ⟪e a, e c⟫ = ∑ i : Fin n, ⟪e a, b i⟫ * ⟪b i, e c⟫ := by
        have hea : e a = ∑ i, ⟪b i, e a⟫ • b i := by
          simpa [OrthonormalBasis.repr_apply_apply] using (b.sum_repr' (e a)).symm
        conv_lhs => rw [hea]
        simp only [sum_inner, real_inner_smul_left]
        refine Finset.sum_congr rfl fun i _ => by rw [real_inner_comm (e a) (b i)]
      have h2 : ⟪e a, e c⟫ = if a = c then 1 else 0 := by
        simpa using orthonormal_iff_ite.mp e.orthonormal a c
      have h3 : ∀ i : Fin n, ⟪e a, b i⟫ = (b i) a := fun i => by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, e, EuclideanSpace.basisFun_apply,
          Pi.single_apply]
      have h4 : ∀ i : Fin n, ⟪b i, e c⟫ = (b i) c := fun i => by
        rw [real_inner_comm]
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, e, EuclideanSpace.basisFun_apply,
          Pi.single_apply]
      rw [← h2, h1]
      exact Finset.sum_congr rfl fun i _ => by rw [h3 i, h4 i]
    calc Matrix.trace M
        = ∑ a : Fin n, ∑ c : Fin n, M a c * (∑ i : Fin n, (b i) a * (b i) c) := by
          rw [htr_e]; exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by rw [horth_comp a c]
      _ = ∑ i : Fin n, ∑ a : Fin n, ∑ c : Fin n, (b i) a * (M a c * (b i) c) := by
          simp_rw [Finset.mul_sum]
          conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ =>
            Finset.sum_congr rfl fun c _ => by ring
      _ = ∑ i : Fin n, ⟪b i, Matrix.toEuclideanLin M (b i)⟫ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
            Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by ring
  rw [htr_basis]
  refine Finset.sum_congr rfl fun i _ => ?_
  have heig_pow : ∀ m : ℕ, Matrix.toEuclideanLin ((Xᵀ * X - 1) ^ m) (b i) =
      (hS.eigenvalues (by simp) i - 1) ^ m • b i := by
    intro m
    induction m with
    | zero => simp [Matrix.toEuclideanLin]
    | succ m ih =>
      rw [pow_succ, pow_succ]
      have hcomp : Matrix.toEuclideanLin ((Xᵀ * X - 1) ^ m * (Xᵀ * X - 1)) (b i) =
          Matrix.toEuclideanLin ((Xᵀ * X - 1) ^ m) (Matrix.toEuclideanLin (Xᵀ * X - 1) (b i)) := by
        simp [Matrix.toEuclideanLin]
      have hstep : Matrix.toEuclideanLin (Xᵀ * X - 1) (b i) = (hS.eigenvalues (by simp) i - 1) • b i := by
        have he : Matrix.toEuclideanLin (Xᵀ * X) (b i) = hS.eigenvalues (by simp) i • b i := by
          rw [← hS_eq]
          exact hS.apply_eigenvectorBasis (by simp : Module.finrank ℝ (Euc n) = n) i
        ext a
        have hea := congrArg (fun u : Euc n => u a) he
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.sub_mulVec,
          Matrix.one_mulVec, Pi.sub_apply, PiLp.smul_apply, smul_eq_mul] at hea ⊢
        linarith
      rw [hcomp, hstep, map_smul, ih, smul_smul]; ring_nf
  rw [heig_pow k, real_inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one]

/-- Binomial series formula for `matrixSchattenSum q X` when `frobNorm (Xᵀ * X - 1) < 1`. -/
private lemma hasSum_matrixSchattenSum_binomial {n : ℕ} {q : ℝ} (hq : 0 < q)
    (X : Matrix (Fin n) (Fin n) ℝ) (hB : frobNorm (Xᵀ * X - 1) < 1) :
    HasSum (fun k : ℕ => Ring.choose (q / 2) k * Matrix.trace ((Xᵀ * X - 1) ^ k))
      (matrixSchattenSum q X) := by
  let T := (Matrix.toEuclideanLin X).toContinuousLinearMap
  set hS := T.toLinearMap.isSymmetric_adjoint_comp_self
  have hS_eq : T.toLinearMap.adjoint ∘ₗ T.toLinearMap = Matrix.toEuclideanLin (Xᵀ * X) :=
    toEuclideanLin_adjoint_comp_self X
  rw [matrixSchattenSum_eq_sum_eigenvalues hq X]
  have hterm : ∀ i : Fin n,
      HasSum (fun k : ℕ => Ring.choose (q / 2) k * (hS.eigenvalues (by simp) i - 1) ^ k)
        ((hS.eigenvalues (by simp) i) ^ (q / 2)) := by
    intro i
    have hsymm : (Matrix.toEuclideanLin (Xᵀ * X)).IsSymmetric := hS_eq ▸ hS
    have hlt : |hS.eigenvalues (by simp) i - 1| < 1 := by
      have hle := abs_eigenvalue_sub_one_le_frobNorm (Xᵀ * X) hsymm i
      have heq_eig : hsymm.eigenvalues (by simp) i = hS.eigenvalues (by simp) i := by
        congr 1
        exact hS_eq.symm
      linarith [heq_eig ▸ hle]
    have h1 := hasSum_one_add_rpow (a := q / 2) hlt
    simpa [add_sub_cancel] using h1
  have hsum := hasSum_sum fun i (_ : i ∈ Finset.univ) => hterm i
  refine hsum.congr_fun fun k => ?_
  rw [trace_pow_sub_one_eq_sum_eigenvalues X k, Finset.mul_sum]

/-- Derivative of `t ↦ tr ((S(t) - 1)^k)` at `t = 0` for `S(t) = (M + t Y)ᵀ (M + t Y)`:
equals `2 * k * (M * (Mᵀ M - 1)^(k - 1))_{i0, j0}` when `Y = matrixUnit i0 j0` and `k ≥ 1`. -/
private lemma hasDerivAt_trace_pow_pert {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (i0 j0 : Fin n) (k : ℕ) :
    let Y := matrixUnit i0 j0
    let B := Mᵀ * M - 1
    let S (t : ℝ) := (M + t • Y)ᵀ * (M + t • Y) - 1
    HasDerivAt (fun t : ℝ => Matrix.trace ((S t) ^ k))
      (match k with | 0 => 0 | m + 1 => 2 * ((m + 1 : ℕ) : ℝ) * (M * B ^ m) i0 j0) 0 := by
  intro Y B S
  have hS_exp : ∀ t : ℝ, S t = B + t • (Mᵀ * Y + Yᵀ * M) + (t ^ 2) • (Yᵀ * Y) := fun t => by
    simp only [S, B, Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul, sq]
    ext a b; simp [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply]; ring
  have hS_deriv : ∀ a b : Fin n, HasDerivAt (fun t => S t a b) ((Mᵀ * Y + Yᵀ * M) a b) 0 := by
    intro a b
    have hfun : (fun t => S t a b) = fun t => B a b + t * (Mᵀ * Y + Yᵀ * M) a b + t ^ 2 * (Yᵀ * Y) a b := by
      ext t; rw [hS_exp t]; simp [Matrix.add_apply, Matrix.smul_apply]; ring
    rw [hfun]
    have h1 := ((hasDerivAt_id (0 : ℝ)).mul_const ((Mᵀ * Y + Yᵀ * M) a b)).const_add (B a b)
    have h2 := ((hasDerivAt_pow 2 (0 : ℝ)).mul_const ((Yᵀ * Y) a b))
    simpa using h1.fun_add h2
  -- Prove by induction on k that for every (a, b), HasDerivAt (fun t => (S t ^ k) a b) ((∑ r < k, B^r * S' * B^(k-1-r)) a b) 0
  let S' := Mᵀ * Y + Yᵀ * M
  have hpow_deriv : ∀ m : ℕ, ∀ a b : Fin n,
      HasDerivAt (fun t => ((S t) ^ m) a b)
        ((∑ r ∈ Finset.range m, B ^ r * S' * B ^ (m - 1 - r)) a b) 0 := by
    intro m
    induction m with
    | zero =>
      intro a b; simp only [pow_zero, Finset.range_zero, Finset.sum_empty, Matrix.zero_apply]
      exact hasDerivAt_const 0 _
    | succ m ih =>
      intro a b
      have hmul : (fun t => ((S t) ^ (m + 1)) a b) = fun t => ∑ c : Fin n, ((S t) ^ m) a c * S t c b := by
        ext t; rw [pow_succ]; rfl
      rw [hmul]
      have hterm : ∀ c : Fin n,
          HasDerivAt (fun t => ((S t) ^ m) a c * S t c b)
            (((∑ r ∈ Finset.range m, B ^ r * S' * B ^ (m - 1 - r)) a c) * B c b +
              (B ^ m) a c * S' c b) 0 := fun c => by
        have hS0 : S 0 = B := by rw [hS_exp 0]; simp
        have h1 := (ih a c).fun_mul (hS_deriv c b)
        simpa [hS0, S'] using h1
      have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun c _ => hterm c)
      convert hsum using 1
      rw [Finset.sum_range_succ, Matrix.add_apply, Matrix.sum_apply, Finset.sum_add_distrib]
      have h1 : (∑ c : Fin n, (∑ r ∈ Finset.range m, B ^ r * S' * B ^ (m - 1 - r)) a c * B c b) =
          ∑ r ∈ Finset.range m, (B ^ r * S' * B ^ (m - r)) a b := by
        simp_rw [Matrix.sum_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hrm : r < m := Finset.mem_range.mp hr
        have hexp : m - 1 - r + 1 = m - r := by omega
        calc ∑ c : Fin n, (B ^ r * S' * B ^ (m - 1 - r)) a c * B c b
            = ((B ^ r * S' * B ^ (m - 1 - r)) * B) a b := rfl
          _ = (B ^ r * S' * B ^ (m - r)) a b := by rw [Matrix.mul_assoc, ← pow_succ, hexp]
      have h2 : ∑ c : Fin n, (B ^ m) a c * S' c b = (B ^ m * S' * B ^ (m - m)) a b := by
        rw [Nat.sub_self, pow_zero, Matrix.mul_one]; rfl
      rw [h1, h2]
      simp
  cases k with
  | zero => simp [Matrix.trace]; exact hasDerivAt_const 0 _
  | succ m =>
    have htr : HasDerivAt (fun t => Matrix.trace ((S t) ^ (m + 1)))
        (∑ a : Fin n, (∑ r ∈ Finset.range (m + 1), B ^ r * S' * B ^ (m - r)) a a) 0 := by
      unfold Matrix.trace Matrix.diag
      exact HasDerivAt.fun_sum (u := Finset.univ) fun a _ => hpow_deriv (m + 1) a a
    convert htr using 1
    -- By cyclicity of trace, tr (B^r * S' * B^(m-r)) = tr (B^m * S') for every r ≤ m!
    have hsum_tr : ∑ a : Fin n, (∑ r ∈ Finset.range (m + 1), B ^ r * S' * B ^ (m - r)) a a =
        ∑ r ∈ Finset.range (m + 1), Matrix.trace (B ^ r * S' * B ^ (m - r)) := by
      simp_rw [Matrix.sum_apply]; rw [Finset.sum_comm]; rfl
    rw [hsum_tr]
    have hcyc : ∀ r ∈ Finset.range (m + 1), Matrix.trace (B ^ r * S' * B ^ (m - r)) =
        2 * (M * B ^ m) i0 j0 := by
      intro r hr
      have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have h1 : Matrix.trace (B ^ r * S' * B ^ (m - r)) = Matrix.trace (B ^ m * S') := by
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← pow_add, Nat.sub_add_cancel hrm]
      rw [h1]
      have hB_symm : Bᵀ = B := by simp [B, Matrix.transpose_sub, Matrix.transpose_mul]
      have hBm_symm : (B ^ m)ᵀ = B ^ m := by rw [Matrix.transpose_pow, hB_symm]
      have h2 : Matrix.trace (B ^ m * S') = Matrix.trace (B ^ m * (Mᵀ * Y)) + Matrix.trace (B ^ m * (Yᵀ * M)) := by
        dsimp [S']; rw [Matrix.mul_add, Matrix.trace_add]
      have h3 : Matrix.trace (B ^ m * (Yᵀ * M)) = Matrix.trace (B ^ m * (Mᵀ * Y)) := by
        rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_mul, hBm_symm,
          Matrix.transpose_transpose, Matrix.trace_mul_comm]
      have h4 : Matrix.trace (B ^ m * (Mᵀ * Y)) = (M * B ^ m) i0 j0 := by
        rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
        -- tr (Y * (B^m * Mᵀ)) = (B^m * Mᵀ) j0 i0 = (M * B^m) i0 j0!
        have hYtr : ∀ A : Matrix (Fin n) (Fin n) ℝ, Matrix.trace (Y * A) = A j0 i0 := fun A => by
          unfold Matrix.trace Matrix.diag
          rw [Finset.sum_eq_single i0]
          · simp only [Matrix.mul_apply, Y, matrixUnit, Matrix.of_apply]
            rw [Finset.sum_eq_single j0] <;> simp
          · intro a _ ha
            simp only [Matrix.mul_apply, Y, matrixUnit, Matrix.of_apply]
            refine Finset.sum_eq_zero fun c _ => by simp [ha]
          · intro hi0; exact absurd (Finset.mem_univ i0) hi0
        rw [hYtr (B ^ m * Mᵀ)]
        have htrp : (M * B ^ m)ᵀ = B ^ m * Mᵀ := by rw [Matrix.transpose_mul, hBm_symm]
        rw [← htrp]; rfl
      rw [h2, h3, h4]; ring
    rw [Finset.sum_congr rfl hcyc, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- Sign of generalized binomial coefficient: for `d = ⌊q/2⌋ + 1` with `q > 0` not an even integer,
`Ring.choose (q / 2 - 1) d < 0`! -/
private lemma choose_neg_of_not_even {q : ℝ} (hq : 0 < q) (hne : ∀ m : ℕ, 1 ≤ m → q ≠ 2 * (m : ℝ)) :
    Ring.choose (q / 2 - 1) (Nat.floor (q / 2) + 1) < 0 := by
  set k := Nat.floor (q / 2)
  set d := k + 1
  set r := q / 2 - 1
  have hk_le : (k : ℝ) ≤ q / 2 := Nat.floor_le (by linarith)
  have hk_lt : q / 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one (q / 2)
  have hk_ne : q / 2 ≠ (k : ℝ) := by
    intro heq
    by_cases hk0 : k = 0
    · rw [hk0, Nat.cast_zero] at heq; linarith
    · exact hne k (Nat.pos_of_ne_zero hk0) (by linarith)
  have hk_strict : (k : ℝ) < q / 2 := lt_of_le_of_ne hk_le hk_ne.symm
  -- Express (d! : ℝ) * Ring.choose r d = ∏_{j < d} (r - j)
  have hpoch := Ring.descPochhammer_eq_factorial_smul_choose r d
  rw [nsmul_eq_mul] at hpoch
  have hprod : (descPochhammer ℤ d).smeval r = ∏ j ∈ Finset.range d, (r - (j : ℝ)) := by
    have h : ∀ m : ℕ, (descPochhammer ℤ m).smeval r = ∏ j ∈ Finset.range m, (r - (j : ℝ)) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
          Polynomial.smeval_X, Polynomial.smeval_natCast, ih, Finset.prod_range_succ]
        simp [pow_one, pow_zero, nsmul_eq_mul]
    exact h d
  have hfac_pos : (0 : ℝ) < (Nat.factorial d : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
  suffices hneg : ∏ j ∈ Finset.range d, (r - (j : ℝ)) < 0 by
    have heq : (Nat.factorial d : ℝ) * Ring.choose r d = ∏ j ∈ Finset.range d, (r - (j : ℝ)) := by
      rw [← hprod, hpoch]
    nlinarith
  rw [show d = k + 1 from rfl, Finset.prod_range_succ]
  have hpos_init : 0 < ∏ j ∈ Finset.range k, (r - (j : ℝ)) := by
    refine Finset.prod_pos fun j hj => ?_
    have hj_lt : j < k := Finset.mem_range.mp hj
    have hj1 : ((j + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hj_lt
    push_cast at hj1
    dsimp [r]; linarith
  have hneg_last : r - (k : ℝ) < 0 := by dsimp [r]; linarith
  exact mul_neg_of_pos_of_neg hpos_init hneg_last

/-- Termwise differentiation of `t ↦ matrixSchattenSum q (M + t • E_{i0,j0})` at `t = 0`
when `frobNorm (Mᵀ * M - 1) < 1 / 4`. -/
private lemma hasDerivAt_matrixSchattenSum_pert {n : ℕ} {q : ℝ} (hq : 0 < q)
    (i0 j0 : Fin n) (M : Matrix (Fin n) (Fin n) ℝ)
    (hM_B : frobNorm (Mᵀ * M - 1) < 1 / 4) :
    HasDerivAt (fun t : ℝ => matrixSchattenSum q (M + t • matrixUnit i0 j0))
      (q * ∑' k : ℕ, Ring.choose (q / 2 - 1) k * (M * (Mᵀ * M - 1) ^ k) i0 j0) 0 := by
  let Y := matrixUnit i0 j0
  set r : ℝ := q / 2 - 1
  set B := Mᵀ * M - 1
  let S (t : ℝ) := (M + t • Y)ᵀ * (M + t • Y) - 1
  have hS_cont : Continuous (fun t => frobNorm (S t)) := by
    unfold frobNorm
    simp only [S, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]
    fun_prop
  have hS0 : frobNorm (S 0) < 1 / 2 := by
    have : S 0 = B := by simp [S, B]
    rw [this]; linarith
  obtain ⟨δt, hδt_pos, hδt_sub⟩ := Metric.eventually_nhds_iff.mp
    ((hS_cont.continuousAt (x := (0 : ℝ))).eventually (isOpen_Iio.mem_nhds hS0))
  have hchoose_summ : Summable (fun k : ℕ => |Ring.choose (q / 2) k| * (k : ℝ) * (1 / 2 : ℝ) ^ (k - 1)) := by
    have hrad : Summable (fun k : ℕ => |Ring.choose (q / 2) k| * (3 / 4 : ℝ) ^ k) :=
      summable_abs_choose_mul_pow (q / 2) (by norm_num) (by norm_num)
    have hdom : ∀ k : ℕ, |Ring.choose (q / 2) k| * (k : ℝ) * (1 / 2 : ℝ) ^ (k - 1) ≤
        16 * (|Ring.choose (q / 2) k| * (3 / 4 : ℝ) ^ k) := by
      intro k
      have hratio : (k : ℝ) * (1 / 2 : ℝ) ^ (k - 1) ≤ 16 * (3 / 4 : ℝ) ^ k := by
        cases k with
        | zero => simp
        | succ m =>
          simp only [Nat.add_sub_cancel]
          have hpow : ((m + 1 : ℕ) : ℝ) ≤ 12 * (3 / 2 : ℝ) ^ m := by
            induction m with
            | zero => norm_num
            | succ j ih =>
              push_cast at ih ⊢
              rw [pow_succ]
              have hge1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
              nlinarith
          have hrew : 16 * (3 / 4 : ℝ) ^ (m + 1) = (12 * (3 / 2 : ℝ) ^ m) * (1 / 2 : ℝ) ^ m := by
            rw [pow_succ, mul_assoc (12 : ℝ), ← mul_pow]; norm_num; ring
          rw [hrew]
          exact mul_le_mul_of_nonneg_right hpow (by positivity)
      have hnn : 0 ≤ |Ring.choose (q / 2) k| := abs_nonneg _
      nlinarith
    exact (hrad.mul_left 16).of_nonneg_of_le (fun k => by positivity) hdom
  set ρ := min δt 1
  have hρ_pos : 0 < ρ := lt_min hδt_pos one_pos
  let C_Sp : ℝ := frobNorm (Mᵀ * Y + Yᵀ * M) + 2 * frobNorm (Yᵀ * Y) + 1
  have hCSp_nn : 0 ≤ C_Sp := by
    dsimp [C_Sp]; linarith [frobNorm_nonneg (Mᵀ * Y + Yᵀ * M), frobNorm_nonneg (Yᵀ * Y)]
  let u (k : ℕ) (t : ℝ) : ℝ := Ring.choose (q / 2) k * Matrix.trace ((S t) ^ k)
  let u' (k : ℕ) (t : ℝ) : ℝ :=
    match k with
    | 0 => 0
    | m + 1 => Ring.choose (q / 2) (m + 1) *
        (((m + 1 : ℕ) : ℝ) * Matrix.trace ((S t) ^ m * (Mᵀ * Y + Yᵀ * M + (2 * t) • (Yᵀ * Y))))
  have hu_deriv : ∀ k : ℕ, ∀ t ∈ Metric.ball (0 : ℝ) ρ, HasDerivAt (u k) (u' k t) t := by
    intro k t _
    let Mt := M + t • Y
    have hcomp : HasDerivAt (fun x : ℝ => Matrix.trace ((S x) ^ k))
        (match k with | 0 => 0 | m + 1 => 2 * ((m + 1 : ℕ) : ℝ) * (Mt * (Mtᵀ * Mt - 1) ^ m) i0 j0) t := by
      have h1 := hasDerivAt_trace_pow_pert Mt i0 j0 k
      have h1' : HasDerivAt (fun s : ℝ => Matrix.trace ((((Mt + s • Y)ᵀ * (Mt + s • Y) - 1)) ^ k))
          (match k with | 0 => 0 | m + 1 => 2 * ((m + 1 : ℕ) : ℝ) * (Mt * (Mtᵀ * Mt - 1) ^ m) i0 j0) (t - t) := by
        simpa [sub_self] using h1
      have hsub : HasDerivAt (fun x : ℝ => x - t) 1 t := (hasDerivAt_id t).sub_const t
      have hshift := HasDerivAt.comp (h := fun x : ℝ => x - t) t h1' hsub
      change HasDerivAt (fun x => Matrix.trace ((((Mt + (x - t) • Y)ᵀ * (Mt + (x - t) • Y) - 1)) ^ k)) _ t at hshift
      have hfun_eq : (fun x => Matrix.trace ((((Mt + (x - t) • Y)ᵀ * (Mt + (x - t) • Y) - 1)) ^ k)) =
          fun x => Matrix.trace ((S x) ^ k) := by
        ext x
        have hx : Mt + (x - t) • Y = M + x • Y := by
          simp only [Mt, sub_smul]; abel
        simp only [S, hx]
      rw [hfun_eq, mul_one] at hshift
      exact hshift
    have hmul := hcomp.const_mul (Ring.choose (q / 2) k)
    convert hmul using 1
    cases k with
    | zero => simp [u']
    | succ m =>
      simp only [u']
      congr 1
      have hSt_eq : Mtᵀ * Mt - 1 = S t := by simp [S, Mt]
      rw [hSt_eq]
      have hS't : Mᵀ * Y + Yᵀ * M + (2 * t) • (Yᵀ * Y) = Mtᵀ * Y + Yᵀ * Mt := by
        simp only [Mt, Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mul, Matrix.mul_add,
          Matrix.smul_mul, Matrix.mul_smul]
        ext a b; simp [Matrix.add_apply, Matrix.smul_apply]; ring
      rw [hS't]
      have hSt_symm : (S t)ᵀ = S t := by simp [S, Matrix.transpose_sub, Matrix.transpose_mul]
      have hStm_symm : ((S t) ^ m)ᵀ = (S t) ^ m := by rw [Matrix.transpose_pow, hSt_symm]
      have htr2 : Matrix.trace ((S t) ^ m * (Mtᵀ * Y + Yᵀ * Mt)) = 2 * (Mt * (S t) ^ m) i0 j0 := by
        rw [Matrix.mul_add, Matrix.trace_add]
        have hsym : Matrix.trace ((S t) ^ m * (Yᵀ * Mt)) = Matrix.trace ((S t) ^ m * (Mtᵀ * Y)) := by
          rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_mul, hStm_symm,
            Matrix.transpose_transpose, Matrix.trace_mul_comm]
        have hYtr : Matrix.trace ((S t) ^ m * (Mtᵀ * Y)) = (Mt * (S t) ^ m) i0 j0 := by
          rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
          have hA : ∀ A : Matrix (Fin n) (Fin n) ℝ, Matrix.trace (Y * A) = A j0 i0 := fun A => by
            unfold Matrix.trace Matrix.diag
            rw [Finset.sum_eq_single i0]
            · simp only [Matrix.mul_apply, Y, matrixUnit, Matrix.of_apply]
              rw [Finset.sum_eq_single j0] <;> simp
            · intro a _ ha
              simp only [Matrix.mul_apply, Y, matrixUnit, Matrix.of_apply]
              exact Finset.sum_eq_zero fun c _ => by simp [ha]
            · intro hi0; exact absurd (Finset.mem_univ i0) hi0
          rw [hA ((S t) ^ m * Mtᵀ)]
          have htrp : (Mt * (S t) ^ m)ᵀ = (S t) ^ m * Mtᵀ := by rw [Matrix.transpose_mul, hStm_symm]
          rw [← htrp]; rfl
        rw [hsym, hYtr]; ring
      rw [htr2]; ring
  have hu'_bound : ∀ k : ℕ, ∀ t ∈ Metric.ball (0 : ℝ) ρ,
      ‖u' k t‖ ≤ ((n : ℝ) * C_Sp * Real.sqrt (n : ℝ) + (n : ℝ) * C_Sp) *
        (|Ring.choose (q / 2) k| * (k : ℝ) * (1 / 2 : ℝ) ^ (k - 1)) := by
    intro k t ht
    cases k with
    | zero => simp [u']
    | succ m =>
      have ht_lt_δ : t ∈ Metric.ball (0 : ℝ) δt := Metric.ball_subset_ball (min_le_left _ _) ht
      have ht_lt_1 : |t| < 1 := by
        have := Metric.ball_subset_ball (min_le_right _ _) ht
        simpa [Metric.mem_ball, Real.dist_eq] using this
      have hSt_le : frobNorm (S t) ≤ 1 / 2 := (hδt_sub ht_lt_δ).le
      have hSp_le : frobNorm (Mᵀ * Y + Yᵀ * M + (2 * t) • (Yᵀ * Y)) ≤ C_Sp := by
        have hfrob_add : ∀ A₁ A₂ : Matrix (Fin n) (Fin n) ℝ, frobNorm (A₁ + A₂) ≤ frobNorm A₁ + frobNorm A₂ := by
          intro A₁ A₂
          have h1 : ∑ i : Fin n, ∑ j : Fin n, (A₁ i j + A₂ i j) ^ 2 ≤
              (frobNorm A₁ + frobNorm A₂) ^ 2 := by
            have hcs : ∑ i : Fin n, ∑ j : Fin n, A₁ i j * A₂ i j ≤ frobNorm A₁ * frobNorm A₂ := by
              have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n × Fin n))
                (fun p => A₁ p.1 p.2) (fun p => A₂ p.1 p.2)
              simp only [Fintype.sum_prod_type] at h
              have hA1_nn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (A₁ i j) ^ 2 :=
                Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
              have hle := Real.sqrt_le_sqrt h
              rw [Real.sqrt_mul hA1_nn] at hle
              exact (le_abs_self _).trans (by rwa [← Real.sqrt_sq_eq_abs])
            have hexp : ∑ i : Fin n, ∑ j : Fin n, (A₁ i j + A₂ i j) ^ 2 =
                frobNorm A₁ ^ 2 + 2 * (∑ i, ∑ j, A₁ i j * A₂ i j) + frobNorm A₂ ^ 2 := by
              have hsq1 : frobNorm A₁ ^ 2 = ∑ i, ∑ j, (A₁ i j) ^ 2 :=
                Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
              have hsq2 : frobNorm A₂ ^ 2 = ∑ i, ∑ j, (A₂ i j) ^ 2 :=
                Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
              rw [hsq1, hsq2]
              have hsum_add : ∑ i : Fin n, ∑ j : Fin n, (A₁ i j + A₂ i j) ^ 2 =
                  (∑ i, ∑ j, (A₁ i j) ^ 2) + 2 * (∑ i, ∑ j, A₁ i j * A₂ i j) + (∑ i, ∑ j, (A₂ i j) ^ 2) := by
                simp_rw [add_sq, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
              exact hsum_add
            rw [hexp]; nlinarith
          have h2 := Real.sqrt_le_sqrt h1
          rwa [Real.sqrt_sq (add_nonneg (frobNorm_nonneg A₁) (frobNorm_nonneg A₂))] at h2
        have hfrob_smul : ∀ (c : ℝ) (A₁ : Matrix (Fin n) (Fin n) ℝ), frobNorm (c • A₁) = |c| * frobNorm A₁ := by
          intro c A₁; unfold frobNorm
          have heq : ∑ i : Fin n, ∑ j : Fin n, (c * A₁ i j) ^ 2 = c ^ 2 * ∑ i, ∑ j, (A₁ i j) ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          simp only [Matrix.smul_apply, smul_eq_mul, heq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
        calc frobNorm (Mᵀ * Y + Yᵀ * M + (2 * t) • (Yᵀ * Y))
            ≤ frobNorm (Mᵀ * Y + Yᵀ * M) + frobNorm ((2 * t) • (Yᵀ * Y)) := hfrob_add _ _
          _ = frobNorm (Mᵀ * Y + Yᵀ * M) + |2 * t| * frobNorm (Yᵀ * Y) := by rw [hfrob_smul]
          _ ≤ frobNorm (Mᵀ * Y + Yᵀ * M) + 2 * frobNorm (Yᵀ * Y) := by
              have h2t : |2 * t| ≤ 2 := by rw [abs_mul, abs_of_pos two_pos]; linarith
              nlinarith [frobNorm_nonneg (Yᵀ * Y)]
          _ ≤ C_Sp := by dsimp [C_Sp]; linarith
      have htr_bd : |Matrix.trace ((S t) ^ m * (Mᵀ * Y + Yᵀ * M + (2 * t) • (Yᵀ * Y)))| ≤
          ((n : ℝ) * C_Sp * Real.sqrt (n : ℝ) + (n : ℝ) * C_Sp) * (1 / 2 : ℝ) ^ m := by
        cases m with
        | zero =>
          simp only [pow_zero, Matrix.one_mul, mul_one]
          calc |Matrix.trace (Mᵀ * Y + Yᵀ * M + (2 * t) • (Yᵀ * Y))|
              ≤ (n : ℝ) * frobNorm (Mᵀ * Y + Yᵀ * M + (2 * t) • (Yᵀ * Y)) := abs_trace_le_frobNorm _
            _ ≤ (n : ℝ) * C_Sp := mul_le_mul_of_nonneg_left hSp_le (Nat.cast_nonneg n)
            _ ≤ (n : ℝ) * C_Sp * Real.sqrt (n : ℝ) + (n : ℝ) * C_Sp := by
                have : 0 ≤ (n : ℝ) * C_Sp * Real.sqrt (n : ℝ) := by positivity
                linarith
        | succ m' =>
          calc |Matrix.trace ((S t) ^ (m' + 1) * (Mᵀ * Y + Yᵀ * M + (2 * t) • (Yᵀ * Y)))|
              ≤ (n : ℝ) * frobNorm ((S t) ^ (m' + 1) * (Mᵀ * Y + Yᵀ * M + (2 * t) • (Yᵀ * Y))) :=
                abs_trace_le_frobNorm _
            _ ≤ (n : ℝ) * (frobNorm ((S t) ^ (m' + 1)) * frobNorm (Mᵀ * Y + Yᵀ * M + (2 * t) • (Yᵀ * Y))) :=
                mul_le_mul_of_nonneg_left (frobNorm_mul_le _ _) (Nat.cast_nonneg n)
            _ ≤ (n : ℝ) * (((1 / 2 : ℝ) ^ (m' + 1)) * C_Sp) := by
                have hpow : frobNorm ((S t) ^ (m' + 1)) ≤ (1 / 2 : ℝ) ^ (m' + 1) :=
                  (frobNorm_pow_le (S t) (m' + 1) (by omega)).trans
                    (pow_le_pow_left₀ (frobNorm_nonneg _) hSt_le _)
                exact mul_le_mul_of_nonneg_left
                  (mul_le_mul hpow hSp_le (frobNorm_nonneg _) (by positivity)) (Nat.cast_nonneg n)
            _ ≤ ((n : ℝ) * C_Sp * Real.sqrt (n : ℝ) + (n : ℝ) * C_Sp) * (1 / 2 : ℝ) ^ (m' + 1) := by
                have : 0 ≤ (n : ℝ) * C_Sp * Real.sqrt (n : ℝ) * (1 / 2 : ℝ) ^ (m' + 1) := by
                  positivity
                linarith
      simp only [u', Real.norm_eq_abs, abs_mul, Nat.abs_cast, Nat.add_sub_cancel]
      calc |Ring.choose (q / 2) (m + 1)| * (((m + 1 : ℕ) : ℝ) *
            |Matrix.trace ((S t) ^ m * (Mᵀ * Y + Yᵀ * M + (2 * t) • (Yᵀ * Y)))|)
          ≤ |Ring.choose (q / 2) (m + 1)| * (((m + 1 : ℕ) : ℝ) *
            (((n : ℝ) * C_Sp * Real.sqrt (n : ℝ) + (n : ℝ) * C_Sp) * (1 / 2 : ℝ) ^ m)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htr_bd (Nat.cast_nonneg _)) (abs_nonneg _)
        _ = ((n : ℝ) * C_Sp * Real.sqrt (n : ℝ) + (n : ℝ) * C_Sp) *
            (|Ring.choose (q / 2) (m + 1)| * ((m + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ m) := by ring
  have htsum_deriv : HasDerivAt (fun t => ∑' k : ℕ, u k t) (∑' k : ℕ, u' k 0) 0 := by
    have hS0_eq : S 0 = Mᵀ * M - 1 := by simp [S]
    have hsumm0 : Summable (fun k => u k 0) := by
      simpa [u, hS0_eq] using (hasSum_matrixSchattenSum_binomial hq M (by linarith)).summable
    have hbd_summ : Summable (fun k : ℕ => ((n : ℝ) * C_Sp * Real.sqrt (n : ℝ) + (n : ℝ) * C_Sp) *
        (|Ring.choose (q / 2) k| * (k : ℝ) * (1 / 2 : ℝ) ^ (k - 1))) :=
      hchoose_summ.mul_left _
    exact hasDerivAt_tsum_of_isPreconnected hbd_summ Metric.isOpen_ball (convex_ball 0 ρ).isPreconnected
      (fun k t ht => hu_deriv k t ht) (fun k t ht => hu'_bound k t ht) (Metric.mem_ball_self hρ_pos)
      hsumm0 (Metric.mem_ball_self hρ_pos)
  have hev_eq : (fun t => matrixSchattenSum q (M + t • Y)) =ᶠ[𝓝 (0 : ℝ)] fun t => ∑' k, u k t := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hρ_pos] with t ht
    have hlt : frobNorm ((M + t • Y)ᵀ * (M + t • Y) - 1) < 1 :=
      lt_trans (hδt_sub (Metric.ball_subset_ball (min_le_left _ _) ht)) (by norm_num)
    exact (hasSum_matrixSchattenSum_binomial hq (M + t • Y) hlt).tsum_eq.symm
  have hd_main := htsum_deriv.congr_of_eventuallyEq hev_eq
  have hD_eq : ∑' k : ℕ, u' k 0 = q * ∑' k : ℕ, Ring.choose r k * (M * B ^ k) i0 j0 := by
    have hu'_summ : Summable (fun k : ℕ => u' k 0) := by
      have hbd_summ : Summable (fun k : ℕ => ((n : ℝ) * C_Sp * Real.sqrt (n : ℝ) + (n : ℝ) * C_Sp) *
          (|Ring.choose (q / 2) k| * (k : ℝ) * (1 / 2 : ℝ) ^ (k - 1))) := hchoose_summ.mul_left _
      exact Summable.of_norm_bounded hbd_summ fun k => hu'_bound k 0 (Metric.mem_ball_self hρ_pos)
    rw [hu'_summ.tsum_eq_zero_add]
    simp only [u', zero_add, mul_zero, zero_smul, add_zero]
    rw [← tsum_mul_left]
    congr 1; ext k
    have hch_id : Ring.choose (q / 2) (k + 1) * ((k + 1 : ℕ) : ℝ) = (q / 2) * Ring.choose r k := by
      have h1 := Ring.descPochhammer_eq_factorial_smul_choose (q / 2) (k + 1)
      have h2 := Ring.descPochhammer_eq_factorial_smul_choose r k
      rw [nsmul_eq_mul] at h1 h2
      have hpoch_shift : (descPochhammer ℤ (k + 1)).smeval (q / 2) =
          (q / 2) * (descPochhammer ℤ k).smeval r := by
        have h : ∀ m : ℕ, (descPochhammer ℤ (m + 1)).smeval (q / 2) =
            (q / 2) * (descPochhammer ℤ m).smeval (q / 2 - 1) := by
          intro m
          induction m with
          | zero => simp
          | succ j ihj =>
            rw [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
              Polynomial.smeval_X, Polynomial.smeval_natCast, ihj,
              descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
              Polynomial.smeval_X, Polynomial.smeval_natCast]
            ring
        exact h k
      have hfac : ((Nat.factorial (k + 1) : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      have hfac_ne : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hcomb : ((k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ) * Ring.choose (q / 2) (k + 1) =
          (q / 2) * ((Nat.factorial k : ℝ) * Ring.choose r k) := by
        rw [← hfac, ← h1, hpoch_shift, ← h2]
      have hcancel : (Nat.factorial k : ℝ) * (Ring.choose (q / 2) (k + 1) * ((k + 1 : ℕ) : ℝ)) =
          (Nat.factorial k : ℝ) * ((q / 2) * Ring.choose r k) := by linarith
      exact mul_left_cancel₀ hfac_ne hcancel
    have hS0 : S 0 = B := by simp [S, B]
    have htr_eval : Matrix.trace (B ^ k * (Mᵀ * Y + Yᵀ * M)) = 2 * (M * B ^ k) i0 j0 := by
      have hB_symm : Bᵀ = B := by simp [B, Matrix.transpose_sub, Matrix.transpose_mul]
      have hBk_symm : (B ^ k)ᵀ = B ^ k := by rw [Matrix.transpose_pow, hB_symm]
      rw [Matrix.mul_add, Matrix.trace_add]
      have hsym : Matrix.trace (B ^ k * (Yᵀ * M)) = Matrix.trace (B ^ k * (Mᵀ * Y)) := by
        rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_mul, hBk_symm,
          Matrix.transpose_transpose, Matrix.trace_mul_comm]
      have hYtr : Matrix.trace (B ^ k * (Mᵀ * Y)) = (M * B ^ k) i0 j0 := by
        rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
        have hA : ∀ A : Matrix (Fin n) (Fin n) ℝ, Matrix.trace (Y * A) = A j0 i0 := fun A => by
          unfold Matrix.trace Matrix.diag
          rw [Finset.sum_eq_single i0]
          · simp only [Matrix.mul_apply, Y, matrixUnit, Matrix.of_apply]
            rw [Finset.sum_eq_single j0] <;> simp
          · intro a _ ha
            simp only [Matrix.mul_apply, Y, matrixUnit, Matrix.of_apply]
            exact Finset.sum_eq_zero fun c _ => by simp [ha]
          · intro hi0; exact absurd (Finset.mem_univ i0) hi0
        rw [hA (B ^ k * Mᵀ)]
        have htrp : (M * B ^ k)ᵀ = B ^ k * Mᵀ := by rw [Matrix.transpose_mul, hBk_symm]
        rw [← htrp]; rfl
      rw [hsym, hYtr]; ring
    rw [hS0, htr_eval]
    calc Ring.choose (q / 2) (k + 1) * (((k + 1 : ℕ) : ℝ) * (2 * (M * B ^ k) i0 j0))
        = 2 * (Ring.choose (q / 2) (k + 1) * ((k + 1 : ℕ) : ℝ)) * (M * B ^ k) i0 j0 := by ring
      _ = 2 * ((q / 2) * Ring.choose r k) * (M * B ^ k) i0 j0 := by rw [hch_id]
      _ = q * (Ring.choose r k * (M * B ^ k) i0 j0) := by ring
  rwa [hD_eq] at hd_main

/-- Lemma 7.2 (`lem:badmatrix`): for every `q > 0` that is not a positive even integer,
setting `d = ⌊q / 2⌋₊ + 1` and `n = d + 1`, for all sufficiently small `p > 0` the real
`n × n` matrix `M = badMatrix n p` is invertible and satisfies
`D F_M [e_1 e_nᵀ] < 0` where `F(X) = tr (Xᵀ X)^{q/2} = matrixSchattenSum q X`. -/
theorem lemma_badmatrix {q : ℝ} (hq : 0 < q) (hne : ∀ m : ℕ, 1 ≤ m → q ≠ 2 * (m : ℝ)) :
    let d : ℕ := Nat.floor (q / 2) + 1
    let n : ℕ := d + 1
    ∀ᶠ (p : ℝ) in 𝓝[>] 0,
      (badMatrix n p).det ≠ 0 ∧
      ∃ D < 0, HasDerivAt
        (fun t : ℝ => matrixSchattenSum q (badMatrix n p + t • matrixUnit ⟨0, by omega⟩ ⟨n - 1, by omega⟩))
        D 0 := by
  intro d n
  let i0 : Fin n := ⟨0, by omega⟩
  let j0 : Fin n := ⟨n - 1, by omega⟩
  let Y := matrixUnit i0 j0
  set r : ℝ := q / 2 - 1
  have hchoose_neg : Ring.choose r d < 0 := choose_neg_of_not_even hq hne
  -- Step 1: Bound entries of M = badMatrix n p and B = Mᵀ M - 1 for p ∈ (0, 1)
  have hM_diag : ∀ (p : ℝ) (i : Fin n), badMatrix n p i i = 1 := fun p i => by
    simp [badMatrix]
  have hM_subdiag : ∀ (p : ℝ) (i j : Fin n), (i : ℤ) - (j : ℤ) = 1 → badMatrix n p i j = p := fun p i j h => by
    simp [badMatrix, h]
  have hM_other : ∀ {p : ℝ}, 0 < p → p ≤ 1 → ∀ (i j : Fin n),
      i ≠ j → (i : ℤ) - (j : ℤ) ≠ 1 →
      0 ≤ badMatrix n p i j ∧ badMatrix n p i j ≤ p ^ (Int.natAbs ((i : ℤ) - (j : ℤ)) + 1) := by
    intro p hp0 hp1 i j hne0 hne1
    simp only [badMatrix, Matrix.of_apply]
    set diff : ℤ := (i : ℤ) - (j : ℤ)
    set e : ℤ := 2 * diff ^ 2 - diff
    have he_ge : (Int.natAbs diff + 1 : ℤ) ≤ e := by
      have h1 : diff ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Fin.val_ne_of_ne hne0)
      by_cases hpos : 0 < diff
      · have h2 : 2 ≤ diff := by omega
        have habs : (Int.natAbs diff : ℤ) = diff := Int.natAbs_of_nonneg hpos.le
        rw [habs]; dsimp [e]; nlinarith
      · have h2 : diff ≤ -1 := by omega
        have habs : (Int.natAbs diff : ℤ) = -diff := Int.ofNat_natAbs_of_nonpos (by omega)
        rw [habs]; dsimp [e]; nlinarith
    have he_nn : 0 ≤ e := by omega
    have hcast : p ^ e = p ^ e.toNat := by
      rw [← zpow_natCast, Int.toNat_of_nonneg he_nn]
    rw [hcast]
    exact ⟨pow_nonneg hp0.le _, pow_le_pow_of_le_one hp0.le hp1 (by omega)⟩
  -- Bound B(p) = (badMatrix n p)ᵀ * (badMatrix n p) - 1:
  -- B(p) = p • A_adj + R(p), where A_adj has 1 on |i - j| = 1, and |R(p)_{ij}| ≤ C_R * p^{|i - j| + 1} (for i ≠ j) and ≤ C_R * p² (for i = j)!
  -- Even simpler: let expStep(i, j) = if |i - j| = 1 then 1 else max 2 (|i - j| + 1)
  -- Check: for ALL p ∈ (0, 1), |B(p) i j| ≤ C_B * p^{if |i-j|=1 then 1 else if i=j then 2 else |i-j|+1},
  -- AND for |i - j| = 1, |B(p) i j - p| ≤ C_B * p²!
  let C_B : ℝ := (n : ℝ) + 2
  have hCB_nn : 0 ≤ C_B := by dsimp [C_B]; positivity
  have hB_diag : ∀ {p : ℝ}, 0 < p → p ≤ 1 → ∀ i : Fin n,
      |((badMatrix n p)ᵀ * badMatrix n p - 1) i i| ≤ C_B * p ^ 2 := by
    intro p hp0 hp1 i
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq]
    have hsplit : ∑ a : Fin n, badMatrix n p a i * badMatrix n p a i - 1 =
        ∑ a ∈ Finset.univ.erase i, badMatrix n p a i * badMatrix n p a i := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hM_diag p i, one_mul, add_sub_cancel_left]
    rw [hsplit]
    calc |∑ a ∈ Finset.univ.erase i, badMatrix n p a i * badMatrix n p a i|
        ≤ ∑ a ∈ Finset.univ.erase i, |badMatrix n p a i * badMatrix n p a i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a ∈ Finset.univ.erase i, p ^ 2 := by
          refine Finset.sum_le_sum fun a ha => ?_
          have hne : a ≠ i := Finset.ne_of_mem_erase ha
          have he : 1 ≤ 2 * ((a : ℤ) - (i : ℤ)) ^ 2 - ((a : ℤ) - (i : ℤ)) := badMatrix_exp_pos hne
          have hma : 0 ≤ badMatrix n p a i ∧ badMatrix n p a i ≤ p := by
            simp only [badMatrix, Matrix.of_apply]
            have hcast : p ^ (2 * ((a : ℤ) - (i : ℤ)) ^ 2 - ((a : ℤ) - (i : ℤ))) =
                p ^ (2 * ((a : ℤ) - (i : ℤ)) ^ 2 - ((a : ℤ) - (i : ℤ))).toNat := by
              rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
            rw [hcast]
            exact ⟨pow_nonneg hp0.le _,
              (pow_le_pow_of_le_one hp0.le hp1
                (show 1 ≤ (2 * ((a : ℤ) - (i : ℤ)) ^ 2 - ((a : ℤ) - (i : ℤ))).toNat by omega)).trans_eq (pow_one p)⟩
          rw [abs_of_nonneg (mul_nonneg hma.1 hma.1), sq]
          exact mul_le_mul hma.2 hma.2 hma.1 hp0.le
      _ ≤ C_B * p ^ 2 := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          have hcard : ((Finset.univ.erase i).card : ℝ) ≤ C_B := by
            have h1 : (Finset.univ.erase i).card ≤ n := (Finset.card_le_univ _).trans (by simp)
            have h2 : ((Finset.univ.erase i).card : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
            dsimp [C_B]; linarith
          exact mul_le_mul_of_nonneg_right hcard (sq_nonneg p)
  have hB_adj : ∀ {p : ℝ}, 0 < p → p ≤ 1 → ∀ i j : Fin n, Int.natAbs ((i : ℤ) - (j : ℤ)) = 1 →
      |((badMatrix n p)ᵀ * badMatrix n p - 1) i j - p| ≤ C_B * p ^ 2 := by
    intro p hp0 hp1 i j hij
    have hne : i ≠ j := by intro h; subst h; simp at hij
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_ne hne, sub_zero]
    -- Split sum into a = i, a = j, and a ∉ {i, j}
    have hsplit : ∑ a : Fin n, badMatrix n p a i * badMatrix n p a j =
        badMatrix n p i j + badMatrix n p j i +
        ∑ a ∈ (Finset.univ.erase i).erase j, badMatrix n p a i * badMatrix n p a j := by
      have hi_mem : i ∈ Finset.univ := Finset.mem_univ i
      have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j⟩
      rw [← Finset.add_sum_erase _ _ hi_mem, ← Finset.add_sum_erase _ _ hj_mem, hM_diag p i, hM_diag p j,
        one_mul, mul_one]; ring
    rw [hsplit]
    -- One of (i, j) and (j, i) is subdiagonal (= p) and the other is superdiagonal (= p^3)!
    have hpair : badMatrix n p i j + badMatrix n p j i - p = p ^ 3 := by
      have hcases : (i : ℤ) - (j : ℤ) = 1 ∨ (j : ℤ) - (i : ℤ) = 1 := by omega
      rcases hcases with h1 | h2
      · have hji : (j : ℤ) - (i : ℤ) = -1 := by omega
        rw [hM_subdiag p i j h1]
        have hsup : badMatrix n p j i = p ^ 3 := by simp [badMatrix, hji]
        rw [hsup]; ring
      · have hij' : (i : ℤ) - (j : ℤ) = -1 := by omega
        rw [hM_subdiag p j i h2]
        have hsup : badMatrix n p i j = p ^ 3 := by simp [badMatrix, hij']
        rw [hsup]; ring
    have hrem : |∑ a ∈ (Finset.univ.erase i).erase j, badMatrix n p a i * badMatrix n p a j| ≤ (n : ℝ) * p ^ 2 := by
      calc |∑ a ∈ (Finset.univ.erase i).erase j, badMatrix n p a i * badMatrix n p a j|
          ≤ ∑ a ∈ (Finset.univ.erase i).erase j, |badMatrix n p a i * badMatrix n p a j| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _a ∈ (Finset.univ.erase i).erase j, p ^ 2 := by
            refine Finset.sum_le_sum fun a ha => ?_
            have haj : a ≠ j := Finset.ne_of_mem_erase ha
            have hai : a ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ha)
            have hle_p : ∀ c : Fin n, a ≠ c → 0 ≤ badMatrix n p a c ∧ badMatrix n p a c ≤ p := fun c hac => by
              simp only [badMatrix, Matrix.of_apply]
              have he := badMatrix_exp_pos hac
              have hcast : p ^ (2 * ((a : ℤ) - (c : ℤ)) ^ 2 - ((a : ℤ) - (c : ℤ))) =
                  p ^ (2 * ((a : ℤ) - (c : ℤ)) ^ 2 - ((a : ℤ) - (c : ℤ))).toNat := by
                rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
              rw [hcast]
              exact ⟨pow_nonneg hp0.le _,
                (pow_le_pow_of_le_one hp0.le hp1
                  (show 1 ≤ (2 * ((a : ℤ) - (c : ℤ)) ^ 2 - ((a : ℤ) - (c : ℤ))).toNat by omega)).trans_eq (pow_one p)⟩
            have h1 := hle_p i hai
            have h2 := hle_p j haj
            rw [abs_of_nonneg (mul_nonneg h1.1 h2.1), sq]
            exact mul_le_mul h1.2 h2.2 h2.1 hp0.le
        _ ≤ (n : ℝ) * p ^ 2 := by
            simp only [Finset.sum_const, nsmul_eq_mul]
            have hcard : (((Finset.univ.erase i).erase j).card : ℝ) ≤ (n : ℝ) := by
              exact_mod_cast (Finset.card_le_univ _).trans (by simp)
            exact mul_le_mul_of_nonneg_right hcard (sq_nonneg p)
    have hrew : badMatrix n p i j + badMatrix n p j i +
        (∑ a ∈ (Finset.univ.erase i).erase j, badMatrix n p a i * badMatrix n p a j) - p =
        p ^ 3 + ∑ a ∈ (Finset.univ.erase i).erase j, badMatrix n p a i * badMatrix n p a j := by linarith
    rw [hrew]
    calc |p ^ 3 + ∑ a ∈ (Finset.univ.erase i).erase j, badMatrix n p a i * badMatrix n p a j|
        ≤ |p ^ 3| + |∑ a ∈ (Finset.univ.erase i).erase j, badMatrix n p a i * badMatrix n p a j| := abs_add_le _ _
      _ ≤ p ^ 2 + (n : ℝ) * p ^ 2 := by
          have hp3 : |p ^ 3| ≤ p ^ 2 := by
            rw [abs_of_nonneg (pow_nonneg hp0.le 3)]
            exact pow_le_pow_of_le_one hp0.le hp1 (by omega)
          linarith
      _ ≤ C_B * p ^ 2 := by dsimp [C_B]; nlinarith [sq_nonneg p]
  have hB_far : ∀ {p : ℝ}, 0 < p → p ≤ 1 → ∀ i j : Fin n, 2 ≤ Int.natAbs ((i : ℤ) - (j : ℤ)) →
      |((badMatrix n p)ᵀ * badMatrix n p - 1) i j| ≤ C_B * p ^ (Int.natAbs ((i : ℤ) - (j : ℤ)) + 1) := by
    intro p hp0 hp1 i j hij
    have hne : i ≠ j := by intro h; subst h; simp at hij
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_ne hne, sub_zero]
    calc |∑ a : Fin n, badMatrix n p a i * badMatrix n p a j|
        ≤ ∑ a : Fin n, |badMatrix n p a i * badMatrix n p a j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a : Fin n, p ^ (Int.natAbs ((i : ℤ) - (j : ℤ)) + 1) := by
          refine Finset.sum_le_sum fun a _ => ?_
          simp only [badMatrix, Matrix.of_apply]
          set d1 : ℤ := (a : ℤ) - (i : ℤ)
          set d2 : ℤ := (a : ℤ) - (j : ℤ)
          set e1 : ℤ := 2 * d1 ^ 2 - d1
          set e2 : ℤ := 2 * d2 ^ 2 - d2
          have he1_nn : 0 ≤ e1 := by
            by_cases h0 : d1 = 0
            · simp [e1, h0]
            · have : 1 ≤ e1 := by
                by_cases hp : 0 < d1
                · nlinarith
                · have : d1 ≤ -1 := by omega
                  nlinarith
              omega
          have he2_nn : 0 ≤ e2 := by
            by_cases h0 : d2 = 0
            · simp [e2, h0]
            · have : 1 ≤ e2 := by
                by_cases hp : 0 < d2
                · nlinarith
                · have : d2 ≤ -1 := by omega
                  nlinarith
              omega
          -- Key inequality: e1 + e2 ≥ |i - j| + 1 whenever |i - j| ≥ 2!
          have he_sum : (Int.natAbs ((i : ℤ) - (j : ℤ)) + 1 : ℤ) ≤ e1 + e2 := by
            have h1 : (Int.natAbs d1 : ℤ) ≤ e1 := by
              by_cases h0 : 0 ≤ d1
              · rw [Int.natAbs_of_nonneg h0]; dsimp [e1]; nlinarith
              · rw [Int.ofNat_natAbs_of_nonpos (by omega)]; dsimp [e1]; nlinarith
            have h2 : (Int.natAbs d2 : ℤ) ≤ e2 := by
              by_cases h0 : 0 ≤ d2
              · rw [Int.natAbs_of_nonneg h0]; dsimp [e2]; nlinarith
              · rw [Int.ofNat_natAbs_of_nonpos (by omega)]; dsimp [e2]; nlinarith
            have htri : (Int.natAbs ((i : ℤ) - (j : ℤ)) : ℤ) ≤ (Int.natAbs d1 : ℤ) + (Int.natAbs d2 : ℤ) := by
              have : (i : ℤ) - (j : ℤ) = d2 - d1 := by dsimp [d1, d2]; ring
              omega
            by_contra hlt
            push Not at hlt
            -- Then e1 = |d1| and e2 = |d2|, so d1 ∈ {0, 1} and d2 ∈ {0, 1}, contradicting |d2 - d1| ≥ 2!
            have heq1 : e1 = (Int.natAbs d1 : ℤ) := by omega
            have heq2 : e2 = (Int.natAbs d2 : ℤ) := by omega
            have hd1_small : d1 = 0 ∨ d1 = 1 := by
              by_cases h0 : 0 ≤ d1
              · rw [Int.natAbs_of_nonneg h0] at heq1; dsimp [e1] at heq1
                have hfac : d1 * (d1 - 1) = 0 := by nlinarith
                rcases mul_eq_zero.mp hfac with h | h <;> [left; right] <;> omega
              · rw [Int.ofNat_natAbs_of_nonpos (by omega)] at heq1; dsimp [e1] at heq1; nlinarith
            have hd2_small : d2 = 0 ∨ d2 = 1 := by
              by_cases h0 : 0 ≤ d2
              · rw [Int.natAbs_of_nonneg h0] at heq2; dsimp [e2] at heq2
                have hfac : d2 * (d2 - 1) = 0 := by nlinarith
                rcases mul_eq_zero.mp hfac with h | h <;> [left; right] <;> omega
              · rw [Int.ofNat_natAbs_of_nonpos (by omega)] at heq2; dsimp [e2] at heq2; nlinarith
            have : (i : ℤ) - (j : ℤ) = d2 - d1 := by dsimp [d1, d2]; ring
            omega
          rw [← zpow_add₀ hp0.ne']
          have hcast : p ^ (e1 + e2) = p ^ (e1 + e2).toNat := by
            rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
          rw [hcast, abs_of_nonneg (pow_nonneg hp0.le _)]
          exact pow_le_pow_of_le_one hp0.le hp1 (by omega)
      _ ≤ C_B * p ^ (Int.natAbs ((i : ℤ) - (j : ℤ)) + 1) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by dsimp [C_B]; linarith) (pow_nonneg hp0.le _)
  -- Step 2: Uniform bound on B(p): for p ∈ (0, 1), |B i j| ≤ C_B1 * p^{max 1 |i - j|} and frobNorm B ≤ C_F * p!
  let C_B1 : ℝ := C_B + 1
  have hB_entry_le : ∀ {p : ℝ}, 0 < p → p ≤ 1 → ∀ i j : Fin n,
      |((badMatrix n p)ᵀ * badMatrix n p - 1) i j| ≤ C_B1 * p ^ (max 1 (Int.natAbs ((i : ℤ) - (j : ℤ)))) := by
    intro p hp0 hp1 i j
    by_cases h0 : i = j
    · subst h0
      have h := hB_diag hp0 hp1 i
      have hp2 : p ^ 2 ≤ p ^ 1 := pow_le_pow_of_le_one hp0.le hp1 (by omega)
      have h1 : C_B * p ^ 2 ≤ C_B1 * p ^ 1 := by
        dsimp [C_B1]; nlinarith [hCB_nn, pow_nonneg hp0.le 2, hp2, hp0.le]
      simpa using h.trans h1
    · by_cases h1 : Int.natAbs ((i : ℤ) - (j : ℤ)) = 1
      · have h := hB_adj hp0 hp1 i j h1
        have hp2 : p ^ 2 ≤ p := by simpa using pow_le_pow_of_le_one hp0.le hp1 (show 1 ≤ 2 by omega)
        have htri : |((badMatrix n p)ᵀ * badMatrix n p - 1) i j| ≤ p + C_B * p ^ 2 := by
          have := abs_sub_abs_le_abs_sub (((badMatrix n p)ᵀ * badMatrix n p - 1) i j) p
          rw [abs_of_pos hp0] at this; linarith
        rw [h1, max_self, pow_one]
        exact htri.trans (by dsimp [C_B1]; nlinarith [hCB_nn, hp0.le, hp2])
      · have h2 : 2 ≤ Int.natAbs ((i : ℤ) - (j : ℤ)) := by
          have hne : (i : ℤ) - (j : ℤ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Fin.val_ne_of_ne h0)
          omega
        have h := hB_far hp0 hp1 i j h2
        have hmax : max 1 (Int.natAbs ((i : ℤ) - (j : ℤ))) = Int.natAbs ((i : ℤ) - (j : ℤ)) := by omega
        rw [hmax]
        have hp_le : p ^ (Int.natAbs ((i : ℤ) - (j : ℤ)) + 1) ≤ p ^ (Int.natAbs ((i : ℤ) - (j : ℤ))) :=
          pow_le_pow_of_le_one hp0.le hp1 (by omega)
        exact h.trans (by
          dsimp [C_B1]
          have hnn : 0 ≤ p ^ Int.natAbs ((i : ℤ) - (j : ℤ)) := pow_nonneg hp0.le _
          nlinarith [hCB_nn, hp_le])
  -- Step 3: Exact walk expansion of (B(p)^k) i j for 0 ≤ k ≤ d!
  -- Show by induction on k that for all i, j ∈ Fin n and p ∈ (0, 1):
  --   (a) |(B^k) i j| ≤ K_k * p^{max k |i - j|},
  --   (b) if k < (j : ℤ) - (i : ℤ), |(B^k) i j| ≤ K_k * p^{(j - i) + 1},
  --   (c) if k = (j : ℤ) - (i : ℤ), |(B^k) i j - p^k| ≤ K_k * p^{k + 1}!
  have hBk_asymp : ∀ k : ℕ, ∃ K ≥ 0, ∀ {p : ℝ}, 0 < p → p ≤ 1 → ∀ i j : Fin n,
      |(((badMatrix n p)ᵀ * badMatrix n p - 1) ^ k) i j| ≤ K * p ^ (max k (Int.natAbs ((i : ℤ) - (j : ℤ)))) ∧
      ((k : ℤ) < (j : ℤ) - (i : ℤ) →
        |(((badMatrix n p)ᵀ * badMatrix n p - 1) ^ k) i j| ≤ K * p ^ (Int.natAbs ((i : ℤ) - (j : ℤ)) + 1)) ∧
      ((k : ℤ) = (j : ℤ) - (i : ℤ) →
        |(((badMatrix n p)ᵀ * badMatrix n p - 1) ^ k) i j - p ^ k| ≤ K * p ^ (k + 1)) := by
    intro k
    induction k with
    | zero =>
      refine ⟨1, zero_le_one, fun hp0 hp1 i j => ?_⟩
      simp only [pow_zero, CharP.cast_eq_zero, Nat.zero_max]
      by_cases hij : i = j
      · subst hij; simp [hp0.le]
      · simp only [Matrix.one_apply_ne hij, abs_zero]
        refine ⟨by positivity, fun _ => by positivity, fun h => ?_⟩
        exfalso; exact hij (Fin.ext (by omega))
    | succ m ih =>
      obtain ⟨Km, hKm_nn, hKm⟩ := ih
      set K' := (n : ℝ) * Km * C_B1 + Km * C_B + C_B1 + 1
      refine ⟨K', by positivity, fun {p} hp0 hp1 i j => ?_⟩
      set B := (badMatrix n p)ᵀ * badMatrix n p - 1
      have hstep : (B ^ (m + 1)) i j = ∑ a : Fin n, (B ^ m) i a * B a j := by
        rw [pow_succ]; rfl
      refine ⟨?_, ?_, ?_⟩
      · -- (a) |(B^(m+1)) i j| ≤ K' * p^{max (m+1) |i - j|}
        rw [hstep]
        calc |∑ a : Fin n, (B ^ m) i a * B a j|
            ≤ ∑ a : Fin n, |(B ^ m) i a| * |B a j| :=
              (Finset.abs_sum_le_sum_abs _ _).trans (by simp_rw [abs_mul]; rfl)
          _ ≤ ∑ _a : Fin n, (Km * C_B1) * p ^ (max (m + 1) (Int.natAbs ((i : ℤ) - (j : ℤ)))) := by
              refine Finset.sum_le_sum fun a _ => ?_
              have h1 := (hKm hp0 hp1 i a).1
              have h2 := hB_entry_le hp0 hp1 a j
              have hexp : max (m + 1) (Int.natAbs ((i : ℤ) - (j : ℤ))) ≤
                  max m (Int.natAbs ((i : ℤ) - (a : ℤ))) + max 1 (Int.natAbs ((a : ℤ) - (j : ℤ))) := by
                have htri : Int.natAbs ((i : ℤ) - (j : ℤ)) ≤
                    Int.natAbs ((i : ℤ) - (a : ℤ)) + Int.natAbs ((a : ℤ) - (j : ℤ)) := by
                  have : (i : ℤ) - (j : ℤ) = ((i : ℤ) - (a : ℤ)) + ((a : ℤ) - (j : ℤ)) := by ring
                  omega
                omega
              calc |(B ^ m) i a| * |B a j|
                  ≤ (Km * p ^ max m (Int.natAbs ((i : ℤ) - (a : ℤ)))) *
                    (C_B1 * p ^ max 1 (Int.natAbs ((a : ℤ) - (j : ℤ)))) :=
                    mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
                _ = (Km * C_B1) * p ^ (max m (Int.natAbs ((i : ℤ) - (a : ℤ))) + max 1 (Int.natAbs ((a : ℤ) - (j : ℤ)))) := by
                    rw [pow_add]; ring
                _ ≤ (Km * C_B1) * p ^ max (m + 1) (Int.natAbs ((i : ℤ) - (j : ℤ))) :=
                    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp0.le hp1 hexp) (by positivity)
          _ ≤ K' * p ^ max (m + 1) (Int.natAbs ((i : ℤ) - (j : ℤ))) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              rw [← mul_assoc]
              have hle : (n : ℝ) * (Km * C_B1) ≤ K' := by dsimp [K']; nlinarith [hKm_nn, show 0 ≤ C_B by dsimp [C_B]; positivity, show 0 ≤ C_B1 by dsimp [C_B1, C_B]; positivity]
              exact mul_le_mul_of_nonneg_right hle (pow_nonneg hp0.le _)
      · -- (b) if m + 1 < j - i, every term has exponent ≥ (j - i) + 1
        intro hlt
        rw [hstep]
        calc |∑ a : Fin n, (B ^ m) i a * B a j|
            ≤ ∑ a : Fin n, |(B ^ m) i a| * |B a j| :=
              (Finset.abs_sum_le_sum_abs _ _).trans (by simp_rw [abs_mul]; rfl)
          _ ≤ ∑ _a : Fin n, (Km * C_B1) * p ^ (Int.natAbs ((i : ℤ) - (j : ℤ)) + 1) := by
              refine Finset.sum_le_sum fun a _ => ?_
              have htri : Int.natAbs ((i : ℤ) - (j : ℤ)) ≤
                  Int.natAbs ((i : ℤ) - (a : ℤ)) + Int.natAbs ((a : ℤ) - (j : ℤ)) := by
                have : (i : ℤ) - (j : ℤ) = ((i : ℤ) - (a : ℤ)) + ((a : ℤ) - (j : ℤ)) := by ring
                omega
              by_cases hfar : 2 ≤ Int.natAbs ((a : ℤ) - (j : ℤ))
              · have h1 := (hKm hp0 hp1 i a).1
                have h2 := hB_far hp0 hp1 a j hfar
                have hexp : Int.natAbs ((i : ℤ) - (j : ℤ)) + 1 ≤
                    max m (Int.natAbs ((i : ℤ) - (a : ℤ))) + (Int.natAbs ((a : ℤ) - (j : ℤ)) + 1) := by omega
                calc |(B ^ m) i a| * |B a j|
                    ≤ (Km * p ^ max m (Int.natAbs ((i : ℤ) - (a : ℤ)))) *
                      (C_B * p ^ (Int.natAbs ((a : ℤ) - (j : ℤ)) + 1)) :=
                      mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
                  _ = (Km * C_B) * p ^ (max m (Int.natAbs ((i : ℤ) - (a : ℤ))) + (Int.natAbs ((a : ℤ) - (j : ℤ)) + 1)) := by
                      rw [pow_add p (max m _)]; ring
                  _ ≤ (Km * C_B1) * p ^ (max m (Int.natAbs ((i : ℤ) - (a : ℤ))) + (Int.natAbs ((a : ℤ) - (j : ℤ)) + 1)) :=
                      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by dsimp [C_B1]; linarith) hKm_nn) (pow_nonneg hp0.le _)
                  _ ≤ (Km * C_B1) * p ^ (Int.natAbs ((i : ℤ) - (j : ℤ)) + 1) :=
                      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp0.le hp1 hexp) (by positivity)
              · -- |a - j| ≤ 1: then a - i ≥ j - i - 1 > m! So by IH(b), |(B^m) i a| ≤ Km * p^{|i - a| + 1}!
                have ha_gt : (m : ℤ) < (a : ℤ) - (i : ℤ) := by omega
                have h1 := (hKm hp0 hp1 i a).2.1 ha_gt
                have h2 := hB_entry_le hp0 hp1 a j
                have hexp : Int.natAbs ((i : ℤ) - (j : ℤ)) + 1 ≤
                    (Int.natAbs ((i : ℤ) - (a : ℤ)) + 1) + max 1 (Int.natAbs ((a : ℤ) - (j : ℤ))) := by omega
                calc |(B ^ m) i a| * |B a j|
                    ≤ (Km * p ^ (Int.natAbs ((i : ℤ) - (a : ℤ)) + 1)) *
                      (C_B1 * p ^ max 1 (Int.natAbs ((a : ℤ) - (j : ℤ)))) :=
                      mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
                  _ = (Km * C_B1) * p ^ ((Int.natAbs ((i : ℤ) - (a : ℤ)) + 1) + max 1 (Int.natAbs ((a : ℤ) - (j : ℤ)))) := by
                      rw [pow_add]; ring
                  _ ≤ (Km * C_B1) * p ^ (Int.natAbs ((i : ℤ) - (j : ℤ)) + 1) :=
                      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp0.le hp1 hexp) (by positivity)
          _ ≤ K' * p ^ (Int.natAbs ((i : ℤ) - (j : ℤ)) + 1) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              rw [← mul_assoc]
              have hle : (n : ℝ) * (Km * C_B1) ≤ K' := by dsimp [K']; nlinarith [hKm_nn, show 0 ≤ C_B by dsimp [C_B]; positivity, show 0 ≤ C_B1 by dsimp [C_B1, C_B]; positivity]
              exact mul_le_mul_of_nonneg_right hle (pow_nonneg hp0.le _)
      · -- (c) if m + 1 = j - i, isolate a₀ = j - 1!
        intro heq
        have hj_pos : 1 ≤ j.1 := by omega
        let a0 : Fin n := ⟨j.1 - 1, by omega⟩
        have ha0_eq : (m : ℤ) = (a0 : ℤ) - (i : ℤ) := by dsimp [a0]; omega
        have ha0_adj : Int.natAbs ((a0 : ℤ) - (j : ℤ)) = 1 := by dsimp [a0]; omega
        rw [hstep, ← Finset.add_sum_erase _ _ (Finset.mem_univ a0)]
        have hmain : |(B ^ m) i a0 * B a0 j - p ^ (m + 1)| ≤ (Km * C_B1 + C_B) * p ^ (m + 2) := by
          have h1 := (hKm hp0 hp1 i a0).2.2 ha0_eq
          have h2 := hB_adj hp0 hp1 a0 j ha0_adj
          have h3 := hB_entry_le hp0 hp1 a0 j
          rw [ha0_adj, max_self, pow_one] at h3
          have hrew : (B ^ m) i a0 * B a0 j - p ^ (m + 1) =
              ((B ^ m) i a0 - p ^ m) * B a0 j + p ^ m * (B a0 j - p) := by rw [pow_succ]; ring
          rw [hrew]
          calc |((B ^ m) i a0 - p ^ m) * B a0 j + p ^ m * (B a0 j - p)|
              ≤ |(B ^ m) i a0 - p ^ m| * |B a0 j| + p ^ m * |B a0 j - p| := by
                have := abs_add_le (((B ^ m) i a0 - p ^ m) * B a0 j) (p ^ m * (B a0 j - p))
                rwa [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hp0.le m)] at this
            _ ≤ (Km * p ^ (m + 1)) * (C_B1 * p) + p ^ m * (C_B * p ^ 2) := by
                have t1 : |(B ^ m) i a0 - p ^ m| * |B a0 j| ≤ (Km * p ^ (m + 1)) * (C_B1 * p) :=
                  mul_le_mul h1 h3 (abs_nonneg _) (by positivity)
                have t2 : p ^ m * |B a0 j - p| ≤ p ^ m * (C_B * p ^ 2) :=
                  mul_le_mul_of_nonneg_left h2 (pow_nonneg hp0.le m)
                linarith
            _ = (Km * C_B1 + C_B) * p ^ (m + 2) := by rw [pow_succ, pow_succ, pow_succ]; ring
        have hrest : |∑ a ∈ Finset.univ.erase a0, (B ^ m) i a * B a j| ≤
            ((n : ℝ) - 1) * (Km * C_B1) * p ^ (m + 2) := by
          calc |∑ a ∈ Finset.univ.erase a0, (B ^ m) i a * B a j|
              ≤ ∑ a ∈ Finset.univ.erase a0, |(B ^ m) i a| * |B a j| :=
                (Finset.abs_sum_le_sum_abs _ _).trans (by simp_rw [abs_mul]; rfl)
            _ ≤ ∑ _a ∈ Finset.univ.erase a0, (Km * C_B1) * p ^ (m + 2) := by
                refine Finset.sum_le_sum fun a ha => ?_
                have ha_ne : a ≠ a0 := Finset.ne_of_mem_erase ha
                have hcases : (a : ℤ) ≤ (a0 : ℤ) - 1 ∨ a = j ∨ (j : ℤ) < (a : ℤ) := by
                  have hne_val : (a : ℤ) ≠ (a0 : ℤ) := by exact_mod_cast Fin.val_ne_of_ne ha_ne
                  dsimp [a0] at hne_val ⊢; omega
                rcases hcases with hleft | haj | hright
                · -- a ≤ j - 2: |a - j| ≥ 2 so hB_far applies!
                  have hfar : 2 ≤ Int.natAbs ((a : ℤ) - (j : ℤ)) := by dsimp [a0] at hleft; omega
                  have h1 := (hKm hp0 hp1 i a).1
                  have h2 := hB_far hp0 hp1 a j hfar
                  have hexp : m + 2 ≤ max m (Int.natAbs ((i : ℤ) - (a : ℤ))) + (Int.natAbs ((a : ℤ) - (j : ℤ)) + 1) := by
                    dsimp [a0] at hleft; omega
                  calc |(B ^ m) i a| * |B a j|
                      ≤ (Km * p ^ max m (Int.natAbs ((i : ℤ) - (a : ℤ)))) *
                        (C_B * p ^ (Int.natAbs ((a : ℤ) - (j : ℤ)) + 1)) :=
                        mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
                    _ = (Km * C_B) * p ^ (max m (Int.natAbs ((i : ℤ) - (a : ℤ))) + (Int.natAbs ((a : ℤ) - (j : ℤ)) + 1)) := by
                        rw [pow_add p (max m _)]; ring
                    _ ≤ (Km * C_B1) * p ^ (max m (Int.natAbs ((i : ℤ) - (a : ℤ))) + (Int.natAbs ((a : ℤ) - (j : ℤ)) + 1)) :=
                        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by dsimp [C_B1]; linarith) hKm_nn) (pow_nonneg hp0.le _)
                    _ ≤ (Km * C_B1) * p ^ (m + 2) :=
                        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp0.le hp1 hexp) (by positivity)
                · -- a = j: B j j = O(p^2), |(B^m) i j| ≤ Km * p^{m+1} → O(p^{m+3}) ≤ O(p^{m+2})!
                  rw [haj]
                  have h1 := (hKm hp0 hp1 i j).1
                  have h2 := hB_diag hp0 hp1 j
                  have hexp : m + 2 ≤ max m (Int.natAbs ((i : ℤ) - (j : ℤ))) + 2 := by omega
                  calc |(B ^ m) i j| * |B j j|
                      ≤ (Km * p ^ max m (Int.natAbs ((i : ℤ) - (j : ℤ)))) * (C_B * p ^ 2) :=
                        mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
                    _ = (Km * C_B) * p ^ (max m (Int.natAbs ((i : ℤ) - (j : ℤ))) + 2) := by
                        rw [pow_add p (max m _)]; ring
                    _ ≤ (Km * C_B1) * p ^ (max m (Int.natAbs ((i : ℤ) - (j : ℤ))) + 2) :=
                        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by dsimp [C_B1]; linarith) hKm_nn) (pow_nonneg hp0.le _)
                    _ ≤ (Km * C_B1) * p ^ (m + 2) :=
                        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp0.le hp1 hexp) (by positivity)
                · -- a > j: |i - a| ≥ m + 2, |a - j| ≥ 1 → exponent ≥ m + 3 ≥ m + 2!
                  have h1 := (hKm hp0 hp1 i a).1
                  have h2 := hB_entry_le hp0 hp1 a j
                  have hexp : m + 2 ≤ max m (Int.natAbs ((i : ℤ) - (a : ℤ))) + max 1 (Int.natAbs ((a : ℤ) - (j : ℤ))) := by
                    omega
                  calc |(B ^ m) i a| * |B a j|
                      ≤ (Km * p ^ max m (Int.natAbs ((i : ℤ) - (a : ℤ)))) *
                        (C_B1 * p ^ max 1 (Int.natAbs ((a : ℤ) - (j : ℤ)))) :=
                        mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
                    _ = (Km * C_B1) * p ^ (max m (Int.natAbs ((i : ℤ) - (a : ℤ))) + max 1 (Int.natAbs ((a : ℤ) - (j : ℤ)))) := by
                        rw [pow_add]; ring
                    _ ≤ (Km * C_B1) * p ^ (m + 2) :=
                        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp0.le hp1 hexp) (by positivity)
            _ = ((n : ℝ) - 1) * (Km * C_B1) * p ^ (m + 2) := by
                simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a0),
                  Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                have hn1 : 1 ≤ n := by omega
                rw [Nat.cast_sub hn1, Nat.cast_one]; ring
        have hrew : (B ^ m) i a0 * B a0 j + (∑ a ∈ Finset.univ.erase a0, (B ^ m) i a * B a j) - p ^ (m + 1) =
            ((B ^ m) i a0 * B a0 j - p ^ (m + 1)) + ∑ a ∈ Finset.univ.erase a0, (B ^ m) i a * B a j := by ring
        rw [hrew]
        calc |((B ^ m) i a0 * B a0 j - p ^ (m + 1)) + ∑ a ∈ Finset.univ.erase a0, (B ^ m) i a * B a j|
            ≤ |(B ^ m) i a0 * B a0 j - p ^ (m + 1)| + |∑ a ∈ Finset.univ.erase a0, (B ^ m) i a * B a j| :=
              abs_add_le _ _
          _ ≤ (Km * C_B1 + C_B) * p ^ (m + 2) + ((n : ℝ) - 1) * (Km * C_B1) * p ^ (m + 2) := by linarith
          _ = ((n : ℝ) * Km * C_B1 + C_B) * p ^ (m + 2) := by ring
          _ ≤ K' * p ^ (m + 2) := by
              have hle : (n : ℝ) * Km * C_B1 + C_B ≤ K' := by
                dsimp [K', C_B1]; nlinarith [hKm_nn, show 0 ≤ C_B by dsimp [C_B]; positivity]
              exact mul_le_mul_of_nonneg_right hle (pow_nonneg hp0.le _)
  -- Step 4: Combine termwise binomial differentiation + asymptotic leading term at order p^d!
  -- Extract uniform constant K_max for all k ≤ d
  choose Kf hKf_nn hKf using hBk_asymp
  set Kmax : ℝ := ∑ k ∈ Finset.range (d + 1), Kf k + 1
  have hKmax_pos : 0 < Kmax := by
    have : 0 ≤ ∑ k ∈ Finset.range (d + 1), Kf k := Finset.sum_nonneg fun k _ => hKf_nn k
    dsimp [Kmax]; linarith
  -- Choose p₀ > 0 small enough that for p ∈ (0, p₀):
  -- (1) det(M(p)) ≠ 0,
  -- (2) frobNorm(B(p)) < 1/4 (so binomial series + termwise deriv work on (-δ, δ)),
  -- (3) |D(p) / q - Ring.choose r d * p^d| < (|Ring.choose r d| / 2) * p^d!
  have hFrob_B : ∀ {p : ℝ}, 0 < p → p ≤ 1 → frobNorm ((badMatrix n p)ᵀ * badMatrix n p - 1) ≤ (n : ℝ) * C_B1 * p := by
    intro p hp0 hp1
    unfold frobNorm
    have hsq : ∑ i : Fin n, ∑ j : Fin n, (((badMatrix n p)ᵀ * badMatrix n p - 1) i j) ^ 2 ≤
        ((n : ℝ) * C_B1 * p) ^ 2 := by
      calc ∑ i : Fin n, ∑ j : Fin n, (((badMatrix n p)ᵀ * badMatrix n p - 1) i j) ^ 2
          ≤ ∑ _i : Fin n, ∑ _j : Fin n, (C_B1 * p) ^ 2 := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            have h1 := hB_entry_le hp0 hp1 i j
            have hp_le : p ^ max 1 (Int.natAbs ((i : ℤ) - (j : ℤ))) ≤ p := by
              simpa using pow_le_pow_of_le_one hp0.le hp1 (le_max_left 1 _)
            have h2 : |((badMatrix n p)ᵀ * badMatrix n p - 1) i j| ≤ C_B1 * p :=
              h1.trans (mul_le_mul_of_nonneg_left hp_le (by dsimp [C_B1, C_B]; positivity))
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
        _ = ((n : ℝ) * C_B1 * p) ^ 2 := by simp; ring
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by dsimp [C_B1, C_B]; positivity)] at h1
  -- Termwise differentiation of matrixSchattenSum q (M + t Y) for any M with frobNorm (Mᵀ M - 1) < 1/4:
  have hderiv_series : ∀ (M : Matrix (Fin n) (Fin n) ℝ),
      frobNorm (Mᵀ * M - 1) < 1 / 4 →
      HasDerivAt (fun t : ℝ => matrixSchattenSum q (M + t • Y))
        (q * ∑' k : ℕ, Ring.choose r k * (M * (Mᵀ * M - 1) ^ k) i0 j0) 0 :=
    fun M hM_B => hasDerivAt_matrixSchattenSum_pert hq i0 j0 M hM_B
  -- Step 5: Bound the error |∑' k, choose r k * (M * B^k)_{i0, j0} - choose r d * p^d| = O(p^{d+1})!
  have hchoose_r_summ : Summable (fun k : ℕ => |Ring.choose r k| * (1 / 2 : ℝ) ^ k) :=
    summable_abs_choose_mul_pow r (by norm_num) (by norm_num)
  set S_tail : ℝ := ∑' k : ℕ, |Ring.choose r k| * (1 / 2 : ℝ) ^ k
  have hStail_nn : 0 ≤ S_tail := tsum_nonneg fun k => by positivity
  -- Constant C_err such that for p ∈ (0, min 1 (1 / (4 * n * C_B1 + 1))), |∑' k, ... - choose r d * p^d| ≤ C_err * p^(d+1)!
  set p_small := min (1 : ℝ) (1 / (4 * (n : ℝ) * C_B1 + 1))
  have hps_pos : 0 < p_small := lt_min one_pos (by dsimp [C_B1, C_B]; positivity)
  set C_err : ℝ :=
    (∑ k ∈ Finset.range d, |Ring.choose r k| * (Kf k + (n : ℝ) * Kf k)) +
    |Ring.choose r d| * (Kf d + (n : ℝ) * Kf d) +
    (n : ℝ) * (2 * (n : ℝ) * C_B1) ^ (d + 1) * S_tail
  have hCerr_nn : 0 ≤ C_err := by
    have h1 : 0 ≤ ∑ k ∈ Finset.range d, |Ring.choose r k| * (Kf k + (n : ℝ) * Kf k) :=
      Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (by linarith [hKf_nn k, mul_nonneg (Nat.cast_nonneg n) (hKf_nn k)])
    have h2 : 0 ≤ |Ring.choose r d| * (Kf d + (n : ℝ) * Kf d) :=
      mul_nonneg (abs_nonneg _) (by linarith [hKf_nn d, mul_nonneg (Nat.cast_nonneg n) (hKf_nn d)])
    have h3 : 0 ≤ (n : ℝ) * (2 * (n : ℝ) * C_B1) ^ (d + 1) * S_tail := by dsimp [C_B1, C_B]; positivity
    dsimp [C_err]; linarith
  -- Choose final threshold p_cut < min p_small (|Ring.choose r d| / (2 * (C_err + 1)))
  set p_cut := min p_small (|Ring.choose r d| / (2 * (C_err + 1)))
  have hpcut_pos : 0 < p_cut := lt_min hps_pos (div_pos (abs_pos.mpr hchoose_neg.ne) (by positivity))
  filter_upwards [badMatrix_det_ne_zero n, Ioo_mem_nhdsGT hpcut_pos] with p hp_det hp
  have hp0 : 0 < p := hp.1
  have hp_lt_small : p < p_small := lt_of_lt_of_le hp.2 (min_le_left _ _)
  have hp1 : p ≤ 1 := (lt_of_lt_of_le hp_lt_small (min_le_left _ _)).le
  have hB_lt : frobNorm ((badMatrix n p)ᵀ * badMatrix n p - 1) < 1 / 4 := by
    have h1 := hFrob_B hp0 hp1
    have h2 : p < 1 / (4 * (n : ℝ) * C_B1 + 1) := lt_of_lt_of_le hp_lt_small (min_le_right _ _)
    have h3 : (4 * (n : ℝ) * C_B1 + 1) * p < 1 := by
      have hden : 0 < 4 * (n : ℝ) * C_B1 + 1 := by dsimp [C_B1, C_B]; positivity
      have := (lt_div_iff₀ hden).mp h2
      linarith
    have h4 : (n : ℝ) * C_B1 * p < 1 / 4 := by linarith
    exact lt_of_le_of_lt h1 h4
  refine ⟨hp_det, q * ∑' k : ℕ, Ring.choose r k * (badMatrix n p * ((badMatrix n p)ᵀ * badMatrix n p - 1) ^ k) i0 j0,
    ?_, hderiv_series (badMatrix n p) hB_lt⟩
  -- Prove the sum is strictly negative!
  set M := badMatrix n p
  set B := Mᵀ * M - 1
  have hM_frob : frobNorm M ≤ (n : ℝ) := by
    unfold frobNorm
    have hsq : ∑ i : Fin n, ∑ j : Fin n, (M i j) ^ 2 ≤ (n : ℝ) ^ 2 := by
      calc ∑ i : Fin n, ∑ j : Fin n, (M i j) ^ 2
          ≤ ∑ _i : Fin n, ∑ _j : Fin n, (1 : ℝ) := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            by_cases hij : i = j
            · subst hij; simp [M, hM_diag]
            · have he := badMatrix_exp_pos hij
              have hm : 0 ≤ M i j ∧ M i j ≤ 1 := by
                simp only [M, badMatrix, Matrix.of_apply]
                have hcast : p ^ (2 * ((i : ℤ) - (j : ℤ)) ^ 2 - ((i : ℤ) - (j : ℤ))) =
                    p ^ (2 * ((i : ℤ) - (j : ℤ)) ^ 2 - ((i : ℤ) - (j : ℤ))).toNat := by
                  rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
                rw [hcast]
                exact ⟨pow_nonneg hp0.le _, pow_le_one₀ hp0.le hp1⟩
              nlinarith
        _ = (n : ℝ) ^ 2 := by simp [sq]
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (Nat.cast_nonneg n)] at h1
  -- Show |(M * B^k)_{i0, j0} - (B^k)_{i0, j0}| ≤ n * Kf k * p^{d + 1} for k ≤ d!
  have hMB_diff : ∀ k : ℕ, |(M * B ^ k) i0 j0 - (B ^ k) i0 j0| ≤ (n : ℝ) * Kf k * p ^ (d + 1) := by
    intro k
    have hexp : (M * B ^ k) i0 j0 - (B ^ k) i0 j0 =
        ∑ a ∈ Finset.univ.erase i0, M i0 a * (B ^ k) a j0 := by
      simp only [Matrix.mul_apply]
      have hMi0 : M i0 i0 = 1 := hM_diag p i0
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0), hMi0, one_mul, add_sub_cancel_left]
    rw [hexp]
    calc |∑ a ∈ Finset.univ.erase i0, M i0 a * (B ^ k) a j0|
        ≤ ∑ a ∈ Finset.univ.erase i0, |M i0 a| * |(B ^ k) a j0| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (by simp_rw [abs_mul]; rfl)
      _ ≤ ∑ _a ∈ Finset.univ.erase i0, Kf k * p ^ (d + 1) := by
          refine Finset.sum_le_sum fun a ha => ?_
          have hne : a ≠ i0 := Finset.ne_of_mem_erase ha
          have ha_pos : 1 ≤ a.1 := by
            have : a.1 ≠ 0 := fun h => hne (Fin.ext h)
            omega
          have hne1 : (i0 : ℤ) - (a : ℤ) ≠ 1 := by dsimp [i0]; omega
          have hM_le := hM_other hp0 hp1 i0 a hne.symm hne1
          have hBk_le := (hKf k hp0 hp1 a j0).1
          have hexp_ge : d + 1 ≤ (Int.natAbs ((i0 : ℤ) - (a : ℤ)) + 1) + max k (Int.natAbs ((a : ℤ) - (j0 : ℤ))) := by
            dsimp [i0, j0, n]; omega
          calc |M i0 a| * |(B ^ k) a j0|
              ≤ p ^ (Int.natAbs ((i0 : ℤ) - (a : ℤ)) + 1) * (Kf k * p ^ max k (Int.natAbs ((a : ℤ) - (j0 : ℤ)))) := by
                rw [abs_of_nonneg hM_le.1]
                exact mul_le_mul hM_le.2 hBk_le (abs_nonneg _) (pow_nonneg hp0.le _)
            _ = Kf k * p ^ ((Int.natAbs ((i0 : ℤ) - (a : ℤ)) + 1) + max k (Int.natAbs ((a : ℤ) - (j0 : ℤ)))) := by
                rw [pow_add]; ring
            _ ≤ Kf k * p ^ (d + 1) :=
                mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp0.le hp1 hexp_ge) (hKf_nn k)
      _ ≤ (n : ℝ) * Kf k * p ^ (d + 1) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          have hcard : ((Finset.univ.erase i0).card : ℝ) ≤ (n : ℝ) := by
            exact_mod_cast (Finset.card_le_univ _).trans (by simp)
          have hnn : 0 ≤ Kf k * p ^ (d + 1) := mul_nonneg (hKf_nn k) (pow_nonneg hp0.le _)
          nlinarith
  -- Split tsum into k < d, k = d, k ≥ d + 1!
  have htail_summ : Summable (fun k : ℕ => Ring.choose r k * (M * B ^ k) i0 j0) := by
    refine Summable.of_norm_bounded (hchoose_r_summ.mul_left (n : ℝ)) fun k => ?_
    rw [Real.norm_eq_abs, abs_mul]
    have hMB_le : |(M * B ^ k) i0 j0| ≤ (n : ℝ) * (1 / 2 : ℝ) ^ k := by
      cases k with
      | zero =>
        simp only [pow_zero, mul_one]
        exact (abs_entry_le_frobNorm M i0 j0).trans hM_frob
      | succ m =>
        calc |(M * B ^ (m + 1)) i0 j0|
            ≤ frobNorm (M * B ^ (m + 1)) := abs_entry_le_frobNorm _ _ _
          _ ≤ frobNorm M * frobNorm (B ^ (m + 1)) := frobNorm_mul_le _ _
          _ ≤ (n : ℝ) * (1 / 2 : ℝ) ^ (m + 1) :=
              mul_le_mul hM_frob ((frobNorm_pow_le B (m + 1) (by omega)).trans
                (pow_le_pow_left₀ (frobNorm_nonneg B) (by linarith) _)) (frobNorm_nonneg _) (Nat.cast_nonneg n)
    calc |Ring.choose r k| * |(M * B ^ k) i0 j0|
        ≤ |Ring.choose r k| * ((n : ℝ) * (1 / 2 : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left hMB_le (abs_nonneg _)
      _ = (n : ℝ) * (|Ring.choose r k| * (1 / 2 : ℝ) ^ k) := by ring
  have hsplit := htail_summ.sum_add_tsum_nat_add (d + 1)
  have herr_tot : |(∑' k : ℕ, Ring.choose r k * (M * B ^ k) i0 j0) - Ring.choose r d * p ^ d| ≤
      C_err * p ^ (d + 1) := by
    rw [← hsplit, Finset.sum_range_succ]
    have hrew : (∑ k ∈ Finset.range d, Ring.choose r k * (M * B ^ k) i0 j0) +
        Ring.choose r d * (M * B ^ d) i0 j0 +
        (∑' k : ℕ, Ring.choose r (k + (d + 1)) * (M * B ^ (k + (d + 1))) i0 j0) -
        Ring.choose r d * p ^ d =
        (∑ k ∈ Finset.range d, Ring.choose r k * (M * B ^ k) i0 j0) +
        Ring.choose r d * ((M * B ^ d) i0 j0 - p ^ d) +
        (∑' k : ℕ, Ring.choose r (k + (d + 1)) * (M * B ^ (k + (d + 1))) i0 j0) := by ring
    rw [hrew]
    have hpart1 : |∑ k ∈ Finset.range d, Ring.choose r k * (M * B ^ k) i0 j0| ≤
        (∑ k ∈ Finset.range d, |Ring.choose r k| * (Kf k + (n : ℝ) * Kf k)) * p ^ (d + 1) := by
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
      have hkd : (k : ℤ) < (j0 : ℤ) - (i0 : ℤ) := by
        have := Finset.mem_range.mp hk; dsimp [i0, j0, n]; omega
      have h1 := (hKf k hp0 hp1 i0 j0).2.1 hkd
      have habs_ij : Int.natAbs ((i0 : ℤ) - (j0 : ℤ)) = d := by dsimp [i0, j0, n]; omega
      rw [habs_ij] at h1
      have h2 := hMB_diff k
      have h3 : |(M * B ^ k) i0 j0| ≤ (Kf k + (n : ℝ) * Kf k) * p ^ (d + 1) := by
        have htri : |(M * B ^ k) i0 j0| ≤ |(B ^ k) i0 j0| + |(M * B ^ k) i0 j0 - (B ^ k) i0 j0| := by
          have := abs_add_le ((B ^ k) i0 j0) ((M * B ^ k) i0 j0 - (B ^ k) i0 j0)
          simpa using this
        linarith
      rw [abs_mul]
      calc |Ring.choose r k| * |(M * B ^ k) i0 j0|
          ≤ |Ring.choose r k| * ((Kf k + (n : ℝ) * Kf k) * p ^ (d + 1)) :=
            mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
        _ = |Ring.choose r k| * (Kf k + (n : ℝ) * Kf k) * p ^ (d + 1) := by ring
    have hpart2 : |Ring.choose r d * ((M * B ^ d) i0 j0 - p ^ d)| ≤
        |Ring.choose r d| * (Kf d + (n : ℝ) * Kf d) * p ^ (d + 1) := by
      have heq_d : (d : ℤ) = (j0 : ℤ) - (i0 : ℤ) := by dsimp [i0, j0, n]; omega
      have h1 := (hKf d hp0 hp1 i0 j0).2.2 heq_d
      have h2 := hMB_diff d
      have h3 : |(M * B ^ d) i0 j0 - p ^ d| ≤ (Kf d + (n : ℝ) * Kf d) * p ^ (d + 1) := by
        have htri := abs_add_le ((M * B ^ d) i0 j0 - (B ^ d) i0 j0) ((B ^ d) i0 j0 - p ^ d)
        have hrew2 : ((M * B ^ d) i0 j0 - (B ^ d) i0 j0) + ((B ^ d) i0 j0 - p ^ d) = (M * B ^ d) i0 j0 - p ^ d := by ring
        rw [hrew2] at htri; linarith
      rw [abs_mul]
      calc |Ring.choose r d| * |(M * B ^ d) i0 j0 - p ^ d|
          ≤ |Ring.choose r d| * ((Kf d + (n : ℝ) * Kf d) * p ^ (d + 1)) :=
            mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
        _ = |Ring.choose r d| * (Kf d + (n : ℝ) * Kf d) * p ^ (d + 1) := by ring
    have hpart3 : |∑' k : ℕ, Ring.choose r (k + (d + 1)) * (M * B ^ (k + (d + 1))) i0 j0| ≤
        (n : ℝ) * (2 * (n : ℝ) * C_B1) ^ (d + 1) * S_tail * p ^ (d + 1) := by
      have hB_le_p : frobNorm B ≤ (n : ℝ) * C_B1 * p := hFrob_B hp0 hp1
      have hB_le_half : frobNorm B ≤ 1 / 2 := by linarith
      have hterm_le : ∀ k : ℕ,
          |Ring.choose r (k + (d + 1)) * (M * B ^ (k + (d + 1))) i0 j0| ≤
          ((n : ℝ) * (2 * (n : ℝ) * C_B1) ^ (d + 1) * p ^ (d + 1)) *
            (|Ring.choose r (k + (d + 1))| * (1 / 2 : ℝ) ^ (k + (d + 1))) := fun k => by
        rw [abs_mul]
        have hpow_le : |(M * B ^ (k + (d + 1))) i0 j0| ≤
            (n : ℝ) * ((1 / 2 : ℝ) ^ k * ((n : ℝ) * C_B1 * p) ^ (d + 1)) := by
          calc |(M * B ^ (k + (d + 1))) i0 j0|
              ≤ frobNorm (M * B ^ (k + (d + 1))) := abs_entry_le_frobNorm _ _ _
            _ ≤ frobNorm M * frobNorm (B ^ (k + (d + 1))) := frobNorm_mul_le _ _
            _ ≤ (n : ℝ) * (frobNorm B) ^ (k + (d + 1)) :=
                mul_le_mul hM_frob (frobNorm_pow_le B (k + (d + 1)) (by omega)) (frobNorm_nonneg _) (Nat.cast_nonneg n)
            _ = (n : ℝ) * ((frobNorm B) ^ k * (frobNorm B) ^ (d + 1)) := by rw [pow_add]
            _ ≤ (n : ℝ) * ((1 / 2 : ℝ) ^ k * ((n : ℝ) * C_B1 * p) ^ (d + 1)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul (pow_le_pow_left₀ (frobNorm_nonneg B) hB_le_half k)
                    (pow_le_pow_left₀ (frobNorm_nonneg B) hB_le_p (d + 1))
                    (pow_nonneg (frobNorm_nonneg B) _) (by positivity)) (Nat.cast_nonneg n)
        have h2half : (1 / 2 : ℝ) ^ k * ((n : ℝ) * C_B1 * p) ^ (d + 1) =
            (2 * (n : ℝ) * C_B1) ^ (d + 1) * p ^ (d + 1) * (1 / 2 : ℝ) ^ (k + (d + 1)) := by
          rw [pow_add (1 / 2 : ℝ) k (d + 1)]
          have h1 : (2 * (n : ℝ) * C_B1) ^ (d + 1) * (1 / 2 : ℝ) ^ (d + 1) = ((n : ℝ) * C_B1) ^ (d + 1) := by
            rw [← mul_pow]; congr 1; ring
          calc (1 / 2 : ℝ) ^ k * ((n : ℝ) * C_B1 * p) ^ (d + 1)
              = (1 / 2 : ℝ) ^ k * (((n : ℝ) * C_B1) ^ (d + 1) * p ^ (d + 1)) := by rw [mul_pow]
            _ = (1 / 2 : ℝ) ^ k * (((2 * (n : ℝ) * C_B1) ^ (d + 1) * (1 / 2 : ℝ) ^ (d + 1)) * p ^ (d + 1)) := by rw [h1]
            _ = (2 * (n : ℝ) * C_B1) ^ (d + 1) * p ^ (d + 1) * ((1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (d + 1)) := by ring
        rw [h2half] at hpow_le
        calc |Ring.choose r (k + (d + 1))| * |(M * B ^ (k + (d + 1))) i0 j0|
            ≤ |Ring.choose r (k + (d + 1))| * ((n : ℝ) * ((2 * (n : ℝ) * C_B1) ^ (d + 1) * p ^ (d + 1) *
                (1 / 2 : ℝ) ^ (k + (d + 1)))) := mul_le_mul_of_nonneg_left hpow_le (abs_nonneg _)
          _ = ((n : ℝ) * (2 * (n : ℝ) * C_B1) ^ (d + 1) * p ^ (d + 1)) *
              (|Ring.choose r (k + (d + 1))| * (1 / 2 : ℝ) ^ (k + (d + 1))) := by ring
      have hsumm_shift : Summable (fun k : ℕ => |Ring.choose r (k + (d + 1))| * (1 / 2 : ℝ) ^ (k + (d + 1))) :=
        hchoose_r_summ.comp_injective (add_left_injective (d + 1))
      have htsum_le : ∑' k : ℕ, |Ring.choose r (k + (d + 1))| * (1 / 2 : ℝ) ^ (k + (d + 1)) ≤ S_tail := by
        have hs := hchoose_r_summ.sum_add_tsum_nat_add (d + 1)
        have hnn : 0 ≤ ∑ k ∈ Finset.range (d + 1), |Ring.choose r k| * (1 / 2 : ℝ) ^ k :=
          Finset.sum_nonneg fun k _ => by positivity
        dsimp [S_tail]; linarith
      calc |∑' k : ℕ, Ring.choose r (k + (d + 1)) * (M * B ^ (k + (d + 1))) i0 j0|
          ≤ ∑' k : ℕ, |Ring.choose r (k + (d + 1)) * (M * B ^ (k + (d + 1))) i0 j0| := by
            simpa only [Real.norm_eq_abs, Function.comp_apply] using
              norm_tsum_le_tsum_norm (htail_summ.comp_injective (add_left_injective (d + 1))).norm
        _ ≤ ∑' k : ℕ, ((n : ℝ) * (2 * (n : ℝ) * C_B1) ^ (d + 1) * p ^ (d + 1)) *
              (|Ring.choose r (k + (d + 1))| * (1 / 2 : ℝ) ^ (k + (d + 1))) :=
            Summable.tsum_le_tsum hterm_le
              (htail_summ.comp_injective (add_left_injective (d + 1))).abs (hsumm_shift.mul_left _)
        _ = ((n : ℝ) * (2 * (n : ℝ) * C_B1) ^ (d + 1) * p ^ (d + 1)) *
              ∑' k : ℕ, |Ring.choose r (k + (d + 1))| * (1 / 2 : ℝ) ^ (k + (d + 1)) := tsum_mul_left
        _ ≤ ((n : ℝ) * (2 * (n : ℝ) * C_B1) ^ (d + 1) * p ^ (d + 1)) * S_tail :=
            mul_le_mul_of_nonneg_left htsum_le (by dsimp [C_B1, C_B]; positivity)
        _ = (n : ℝ) * (2 * (n : ℝ) * C_B1) ^ (d + 1) * S_tail * p ^ (d + 1) := by ring
    have htri : |(∑ k ∈ Finset.range d, Ring.choose r k * (M * B ^ k) i0 j0) +
        Ring.choose r d * ((M * B ^ d) i0 j0 - p ^ d) +
        (∑' k : ℕ, Ring.choose r (k + (d + 1)) * (M * B ^ (k + (d + 1))) i0 j0)| ≤
        |∑ k ∈ Finset.range d, Ring.choose r k * (M * B ^ k) i0 j0| +
        |Ring.choose r d * ((M * B ^ d) i0 j0 - p ^ d)| +
        |∑' k : ℕ, Ring.choose r (k + (d + 1)) * (M * B ^ (k + (d + 1))) i0 j0| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    have hsum_rhs : (∑ k ∈ Finset.range d, |Ring.choose r k| * (Kf k + (n : ℝ) * Kf k)) * p ^ (d + 1) +
        |Ring.choose r d| * (Kf d + (n : ℝ) * Kf d) * p ^ (d + 1) +
        (n : ℝ) * (2 * (n : ℝ) * C_B1) ^ (d + 1) * S_tail * p ^ (d + 1) = C_err * p ^ (d + 1) := by
      dsimp [C_err]; ring
    linarith
  -- Since C_err * p < |Ring.choose r d| / 2 and Ring.choose r d < 0, the sum is strictly negative!
  have hp_err : C_err * p < |Ring.choose r d| / 2 := by
    have hlt : p < |Ring.choose r d| / (2 * (C_err + 1)) := lt_of_lt_of_le hp.2 (min_le_right _ _)
    have hden : 0 < 2 * (C_err + 1) := by positivity
    have h1 := (lt_div_iff₀ hden).mp hlt
    have h2 : C_err * p ≤ (C_err + 1) * p := by nlinarith [hp0]
    linarith
  have hsum_neg : (∑' k : ℕ, Ring.choose r k * (M * B ^ k) i0 j0) < 0 := by
    have h1 := (abs_le.mp herr_tot).2
    have h2 : C_err * p ^ (d + 1) < (|Ring.choose r d| / 2) * p ^ d := by
      rw [pow_succ]
      have hrew : C_err * (p ^ d * p) = (C_err * p) * p ^ d := by ring
      rw [hrew]
      exact mul_lt_mul_of_pos_right hp_err (pow_pos hp0 d)
    have h3 : Ring.choose r d = -|Ring.choose r d| := by rw [abs_of_neg hchoose_neg, neg_neg]
    have hp_d : 0 < p ^ d := pow_pos hp0 d
    have hpos_half : 0 < (|Ring.choose r d| / 2) * p ^ d :=
      mul_pos (half_pos (abs_pos.mpr hchoose_neg.ne)) hp_d
    rw [h3] at h1
    linarith [h1, h2, hpos_half]
  exact mul_neg_of_pos_of_neg hq hsum_neg

end SlabTransmission.BadMatrix
end

