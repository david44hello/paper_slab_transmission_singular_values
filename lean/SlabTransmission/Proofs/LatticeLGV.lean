-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SlabTransmission.Defs.Core
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Normed.Lp.Matrix
public import Mathlib.GroupTheory.Perm.List
public import Mathlib.Data.Fintype.Pi

@[expose] public section

open MeasureTheory Set Filter Topology Real Matrix Classical
open scoped Matrix BigOperators RealInnerProductSpace

noncomputable section

namespace SlabTransmission.LatticeLGV

/-- A vertex on the planar interior grid `{1, ..., m - 1} × ℤ`. -/
abbrev GridVertex : Type := ℕ × ℤ

/-- Nearest-neighbor adjacency predicate on the square lattice `ℕ × ℤ`. -/
def gridAdj (u v : GridVertex) : Prop :=
  (u.1 = v.1 ∧ Int.natAbs (u.2 - v.2) = 1) ∨
  (u.2 = v.2 ∧ ((u.1 + 1 = v.1) ∨ (v.1 + 1 = u.1)))

/-- Nearest-neighbor adjacency matrix `A_V` on a finite vertex set `V : Finset GridVertex`. -/
def gridAdjMatrix (V : Finset GridVertex) : Matrix V V ℝ :=
  Matrix.of fun u v => if gridAdj u.1 v.1 then 1 else 0

/-- Discrete lattice Helmholtz operator `M_V(d) = d I - A_V`. -/
def latticeOp (V : Finset GridVertex) (d : ℝ) : Matrix V V ℝ :=
  d • (1 : Matrix V V ℝ) - gridAdjMatrix V

/-! ### Private spectral & quadratic-form helpers for `gridAdjMatrix` -/

private def horizAdj (u v : GridVertex) : Prop :=
  u.1 = v.1 ∧ Int.natAbs (u.2 - v.2) = 1

private def vertAdj (u v : GridVertex) : Prop :=
  u.2 = v.2 ∧ ((u.1 + 1 = v.1) ∨ (v.1 + 1 = u.1))

private lemma horizAdj_symm {u v : GridVertex} : horizAdj u v ↔ horizAdj v u := by
  simp only [horizAdj, eq_comm]
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, ?_⟩
  · rwa [← Int.natAbs_neg, neg_sub] at h2
  · rwa [← Int.natAbs_neg, neg_sub] at h2

private lemma vertAdj_symm {u v : GridVertex} : vertAdj u v ↔ vertAdj v u := by
  simp only [vertAdj]
  tauto

private lemma gridAdj_symm {u v : GridVertex} : gridAdj u v ↔ gridAdj v u := by
  change (horizAdj u v ∨ vertAdj u v) ↔ (horizAdj v u ∨ vertAdj v u)
  rw [horizAdj_symm, vertAdj_symm]

private lemma gridAdj_irrefl (u : GridVertex) : ¬ gridAdj u u := by
  rintro (⟨_, h⟩ | ⟨_, h | h⟩) <;> omega

private lemma not_horizAdj_and_vertAdj (u v : GridVertex) : ¬ (horizAdj u v ∧ vertAdj u v) := by
  rintro ⟨⟨_, h1⟩, ⟨h2, _⟩⟩
  rw [h2, sub_self] at h1
  simp at h1

private lemma gridAdj_ite_eq_add (u v : GridVertex) :
    (if gridAdj u v then (1 : ℝ) else 0) =
      (if horizAdj u v then 1 else 0) + (if vertAdj u v then 1 else 0) := by
  by_cases hh : horizAdj u v
  · have hg : gridAdj u v := Or.inl hh
    have hv : ¬ vertAdj u v := fun hv => not_horizAdj_and_vertAdj u v ⟨hh, hv⟩
    simp [hg, hh, hv]
  · by_cases hv : vertAdj u v
    · have hg : gridAdj u v := Or.inr hv
      simp [hg, hh, hv]
    · have hg : ¬ gridAdj u v := fun h => h.elim hh hv
      simp [hg, hh, hv]

private lemma gridAdjMatrix_symm (V : Finset GridVertex) (u v : V) :
    gridAdjMatrix V u v = gridAdjMatrix V v u := by
  simp only [gridAdjMatrix, Matrix.of_apply]
  exact if_congr gridAdj_symm rfl rfl

private lemma isSymmetric_gridAdjLin (V : Finset GridVertex) :
    (Matrix.toEuclideanLin (gridAdjMatrix V)).IsSymmetric := by
  intro x y
  simp only [Matrix.toLpLin_apply, PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real,
    Matrix.mulVec, dotProduct]
  calc ∑ u : V, y u * (∑ v : V, gridAdjMatrix V u v * x v)
      = ∑ u : V, ∑ v : V, y u * gridAdjMatrix V u v * x v := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => by ring
    _ = ∑ v : V, ∑ u : V, (gridAdjMatrix V v u * y u) * x v := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
        rw [gridAdjMatrix_symm V u v]
        ring
    _ = ∑ v : V, (∑ u : V, gridAdjMatrix V v u * y u) * x v := by
        refine Finset.sum_congr rfl fun v _ => (Finset.sum_mul _ _ _).symm

private lemma exists_orth_diag (V : Finset GridVertex) :
    ∃ (μ : V → ℝ) (U : Matrix V V ℝ),
      Uᵀ * U = 1 ∧
      U * Uᵀ = 1 ∧
      gridAdjMatrix V = U * Matrix.diagonal μ * Uᵀ ∧
      (∀ w : V, |μ w| ≤ ‖(Matrix.toEuclideanLin (gridAdjMatrix V)).toContinuousLinearMap‖) ∧
      (∀ C : ℝ, 0 ≤ C →
        (∀ x : V → ℝ,
          |∑ u : V, ∑ v : V, x u * gridAdjMatrix V u v * x v| ≤ C * ∑ u : V, (x u) ^ 2) →
        ‖(Matrix.toEuclideanLin (gridAdjMatrix V)).toContinuousLinearMap‖ ≤ C) ∧
      (∀ d : ℝ, (latticeOp V d).det = ∏ w : V, (d - μ w)) ∧
      (∀ r : ℕ, Matrix.trace ((gridAdjMatrix V) ^ r) = ∑ w : V, (μ w) ^ r) := by
  let A := gridAdjMatrix V
  let LA := (Matrix.toEuclideanLin A).toContinuousLinearMap
  have hS : LA.toLinearMap.IsSymmetric := isSymmetric_gridAdjLin V
  set k := Module.finrank ℝ (EuclideanSpace ℝ V)
  have hk : Module.finrank ℝ (EuclideanSpace ℝ V) = k := rfl
  have hk_card : Fintype.card V = k := (finrank_euclideanSpace (𝕜 := ℝ) (ι := V)).symm
  let eFin : V ≃ Fin k := (Fintype.equivFin V).trans (finCongr hk_card)
  let eb : OrthonormalBasis (Fin k) ℝ (EuclideanSpace ℝ V) := hS.eigenvectorBasis hk
  let μ : V → ℝ := fun w => hS.eigenvalues hk (eFin w)
  let U : Matrix V V ℝ := Matrix.of fun v w => (eb (eFin w)).ofLp v
  have hUtU : Uᵀ * U = 1 := by
    ext w₁ w₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, U, Matrix.of_apply, Matrix.one_apply]
    have hinner : ∑ v : V, (eb (eFin w₁)).ofLp v * (eb (eFin w₂)).ofLp v =
        ⟪eb (eFin w₂), eb (eFin w₁)⟫ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real]
    rw [hinner, orthonormal_iff_ite.mp eb.orthonormal]
    by_cases h : w₁ = w₂
    · subst h; simp
    · have hne : eFin w₂ ≠ eFin w₁ := fun h' => h (eFin.injective h').symm
      simp [h, hne]
  have hUUt : U * Uᵀ = 1 := by
    have hdet1 : U.det ≠ 0 := by
      have h1 : (Uᵀ * U).det = 1 := by rw [hUtU, Matrix.det_one]
      rw [Matrix.det_mul, Matrix.det_transpose] at h1
      intro h0
      rw [h0, mul_zero] at h1
      exact zero_ne_one h1
    have hU_inv : U * U⁻¹ = 1 := Matrix.mul_nonsing_inv U (isUnit_iff_ne_zero.mpr hdet1)
    have hUt_eq : Uᵀ = U⁻¹ := by
      calc Uᵀ = Uᵀ * 1 := (Matrix.mul_one Uᵀ).symm
        _ = Uᵀ * (U * U⁻¹) := by rw [hU_inv]
        _ = (Uᵀ * U) * U⁻¹ := (Matrix.mul_assoc Uᵀ U U⁻¹).symm
        _ = U⁻¹ := by rw [hUtU, Matrix.one_mul]
    rwa [hUt_eq]
  have hAU : A * U = U * Matrix.diagonal μ := by
    ext v w
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have happly : ∑ z : V, A v z * (eb (eFin w)).ofLp z = (LA.toLinearMap (eb (eFin w))).ofLp v := by
      rfl
    change ∑ z : V, A v z * (eb (eFin w)).ofLp z = (eb (eFin w)).ofLp v * μ w
    rw [happly, hS.apply_eigenvectorBasis hk (eFin w), RCLike.ofReal_real_eq_id, id_eq]
    change μ w * (eb (eFin w)).ofLp v = (eb (eFin w)).ofLp v * μ w
    ring
  have hA_diag : A = U * Matrix.diagonal μ * Uᵀ := by
    calc A = A * 1 := (Matrix.mul_one A).symm
      _ = A * (U * Uᵀ) := by rw [hUUt]
      _ = (A * U) * Uᵀ := (Matrix.mul_assoc A U Uᵀ).symm
      _ = U * Matrix.diagonal μ * Uᵀ := by rw [hAU]
  have hμ_le : ∀ w : V, |μ w| ≤ ‖LA‖ := by
    intro w
    have hnorm1 : ‖eb (eFin w)‖ = 1 := eb.orthonormal.1 (eFin w)
    have h1 : ‖LA (eb (eFin w))‖ = |μ w| := by
      change ‖LA.toLinearMap (eb (eFin w))‖ = |μ w|
      rw [hS.apply_eigenvectorBasis hk (eFin w), RCLike.ofReal_real_eq_id, id_eq,
        norm_smul, Real.norm_eq_abs, hnorm1, mul_one]
    calc |μ w| = ‖LA (eb (eFin w))‖ := h1.symm
      _ ≤ ‖LA‖ * ‖eb (eFin w)‖ := LA.le_opNorm _
      _ = ‖LA‖ := by rw [hnorm1, mul_one]
  have hquad_bound : ∀ C : ℝ, 0 ≤ C →
      (∀ x : V → ℝ, |∑ u : V, ∑ v : V, x u * A u v * x v| ≤ C * ∑ u : V, (x u) ^ 2) →
      ‖LA‖ ≤ C := by
    intro C hC hq
    have heig_bound : ∀ i : Fin k, |hS.eigenvalues hk i| ≤ C := by
      intro i
      have hnorm1 : ‖eb i‖ = 1 := eb.orthonormal.1 i
      have hsq1 : ∑ u : V, ((eb i).ofLp u) ^ 2 = 1 := by
        rw [← EuclideanSpace.real_norm_sq_eq, hnorm1, one_pow]
      have hval : ∑ u : V, ∑ v : V, (eb i).ofLp u * A u v * (eb i).ofLp v =
          hS.eigenvalues hk i := by
        have h1 : ∑ u : V, ∑ v : V, (eb i).ofLp u * A u v * (eb i).ofLp v =
            ⟪eb i, LA.toLinearMap (eb i)⟫ := by
          have hinner : ⟪eb i, LA.toLinearMap (eb i)⟫ =
              ∑ u : V, (∑ v : V, A u v * (eb i).ofLp v) * (eb i).ofLp u := by
            simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real]
            rfl
          rw [hinner]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun v _ => by ring
        rw [h1, hS.apply_eigenvectorBasis hk i, RCLike.ofReal_real_eq_id, id_eq,
          inner_smul_right, real_inner_self_eq_norm_sq, hnorm1, one_pow, mul_one]
      have hqi := hq (eb i).ofLp
      rwa [hval, hsq1, mul_one] at hqi
    refine ContinuousLinearMap.opNorm_le_bound LA hC fun z => ?_
    have hLAz : LA z = ∑ i : Fin k, (eb.repr z i * hS.eigenvalues hk i) • eb i := by
      conv_lhs => rw [← eb.sum_repr z]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change LA.toLinearMap (eb.repr z i • eb i) = _
      rw [map_smul, hS.apply_eigenvectorBasis hk i, RCLike.ofReal_real_eq_id, id_eq, smul_smul]
    have hsq : ‖LA z‖ ^ 2 ≤ (C * ‖z‖) ^ 2 := by
      have hrepr_LAz : ∀ i : Fin k, eb.repr (LA z) i = eb.repr z i * hS.eigenvalues hk i := by
        intro i
        have h1 : LA z = eb.repr.symm (WithLp.toLp 2 fun j : Fin k =>
            eb.repr z j * hS.eigenvalues hk j) := by
          rw [← OrthonormalBasis.sum_repr_symm, hLAz]
        rw [h1, LinearIsometryEquiv.apply_symm_apply]
      have h1 : ‖LA z‖ ^ 2 = ∑ i : Fin k, (eb.repr (LA z) i) ^ 2 := by
        rw [← eb.repr.norm_map (LA z), EuclideanSpace.real_norm_sq_eq]
      have h2 : ‖z‖ ^ 2 = ∑ i : Fin k, (eb.repr z i) ^ 2 := by
        rw [← eb.repr.norm_map z, EuclideanSpace.real_norm_sq_eq]
      rw [h1, mul_pow, h2, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [hrepr_LAz i, mul_pow]
      have hμsq : (hS.eigenvalues hk i) ^ 2 ≤ C ^ 2 := by
        rw [← sq_abs (hS.eigenvalues hk i)]
        exact pow_le_pow_left₀ (abs_nonneg _) (heig_bound i) 2
      have hnn : 0 ≤ (eb.repr z i) ^ 2 := sq_nonneg _
      nlinarith
    exact le_of_sq_le_sq hsq (mul_nonneg hC (norm_nonneg z))
  have hdet : ∀ d : ℝ, (latticeOp V d).det = ∏ w : V, (d - μ w) := by
    intro d
    have hop : latticeOp V d = U * Matrix.diagonal (fun w => d - μ w) * Uᵀ := by
      change d • (1 : Matrix V V ℝ) - A = _
      rw [← hUUt, hA_diag]
      ext v w
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
        Matrix.diagonal_apply, Matrix.transpose_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun z _ => by ring
    rw [hop, Matrix.det_mul, Matrix.det_mul, mul_comm (U.det * _), ← mul_assoc,
      ← Matrix.det_mul, hUtU, Matrix.det_one, one_mul, Matrix.det_diagonal]
  have hpow : ∀ r : ℕ, A ^ r = U * Matrix.diagonal (fun w => (μ w) ^ r) * Uᵀ := by
    intro r
    induction r with
    | zero =>
      simp only [pow_zero, Matrix.diagonal_one, Matrix.mul_one, hUUt]
    | succ r ih =>
      rw [pow_succ, ih, hA_diag]
      calc (U * Matrix.diagonal (fun w => μ w ^ r) * Uᵀ) * (U * Matrix.diagonal μ * Uᵀ)
          = U * Matrix.diagonal (fun w => μ w ^ r) * (Uᵀ * U) * Matrix.diagonal μ * Uᵀ := by
            simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun w => μ w ^ r) * Matrix.diagonal μ) * Uᵀ := by
            rw [hUtU, Matrix.mul_one, Matrix.mul_assoc U]
        _ = U * Matrix.diagonal (fun w => μ w ^ (r + 1)) * Uᵀ := by
            simp only [Matrix.diagonal_mul_diagonal, pow_succ]
  have htrace : ∀ r : ℕ, Matrix.trace (A ^ r) = ∑ w : V, (μ w) ^ r := by
    intro r
    rw [hpow r, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUtU, Matrix.one_mul,
      Matrix.trace_diagonal]
  exact ⟨μ, U, hUtU, hUUt, hA_diag, hμ_le, hquad_bound, hdet, htrace⟩

/-- Spectral norm bound on the interior grid of height `m ≥ 3`:
for every finite `V` with `∀ v ∈ V, 1 ≤ v.1 ∧ v.1 ≤ m - 1`,
the Euclidean operator norm of `A_V` is at most `2 + 2 * cos (π / m)`. -/
theorem opNorm_gridAdjMatrix_le {m : ℕ} (hm : 3 ≤ m) (V : Finset GridVertex)
    (hV : ∀ v ∈ V, 1 ≤ v.1 ∧ v.1 ≤ m - 1) :
    ‖(Matrix.toEuclideanLin (gridAdjMatrix V)).toContinuousLinearMap‖ ≤
      2 + 2 * Real.cos (Real.pi / (m : ℝ)) := by
  obtain ⟨_, _, _, _, _, _, hquad, _, _⟩ := exists_orth_diag V
  have hC_nn : 0 ≤ 2 + 2 * Real.cos (Real.pi / (m : ℝ)) := by
    linarith [Real.neg_one_le_cos (Real.pi / (m : ℝ))]
  refine hquad (2 + 2 * Real.cos (Real.pi / (m : ℝ))) hC_nn fun x => ?_
  have hsplit : |∑ u : V, ∑ v : V, x u * gridAdjMatrix V u v * x v| ≤
      (∑ u : V, ∑ v : V, if horizAdj u.1 v.1 then |x u| * |x v| else 0) +
      (∑ u : V, ∑ v : V, if vertAdj u.1 v.1 then |x u| * |x v| else 0) := by
    calc |∑ u : V, ∑ v : V, x u * gridAdjMatrix V u v * x v|
        ≤ ∑ u : V, |∑ v : V, x u * gridAdjMatrix V u v * x v| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ u : V, ∑ v : V, |x u * gridAdjMatrix V u v * x v| :=
          Finset.sum_le_sum fun u _ => Finset.abs_sum_le_sum_abs _ _
      _ = (∑ u : V, ∑ v : V, if horizAdj u.1 v.1 then |x u| * |x v| else 0) +
          (∑ u : V, ∑ v : V, if vertAdj u.1 v.1 then |x u| * |x v| else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v _ => ?_
          simp only [gridAdjMatrix, Matrix.of_apply, abs_mul]
          have hnn : 0 ≤ (if gridAdj u.1 v.1 then (1 : ℝ) else 0) := by split_ifs <;> positivity
          rw [abs_of_nonneg hnn, gridAdj_ite_eq_add]
          split_ifs <;> ring
  -- Part 1: Horizontal sum ≤ 2 * ∑ (x u)^2
  have hhoriz : (∑ u : V, ∑ v : V, if horizAdj u.1 v.1 then |x u| * |x v| else 0) ≤
      2 * ∑ u : V, (x u) ^ 2 := by
    have hamgm : (∑ u : V, ∑ v : V, if horizAdj u.1 v.1 then |x u| * |x v| else 0) ≤
        ∑ u : V, ∑ v : V, if horizAdj u.1 v.1 then ((x u) ^ 2 + (x v) ^ 2) / 2 else 0 := by
      refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
      split_ifs
      · have hsq : 0 ≤ (|x u| - |x v|) ^ 2 := sq_nonneg _
        have h1 : |x u| ^ 2 = (x u) ^ 2 := sq_abs _
        have h2 : |x v| ^ 2 = (x v) ^ 2 := sq_abs _
        linarith
      · exact le_rfl
    have hsymm_sum :
        (∑ u : V, ∑ v : V, if horizAdj u.1 v.1 then ((x u) ^ 2 + (x v) ^ 2) / 2 else 0) =
        ∑ u : V, (x u) ^ 2 * (∑ v : V, if horizAdj u.1 v.1 then (1 : ℝ) else 0) := by
      have h1 : (∑ u : V, ∑ v : V, if horizAdj u.1 v.1 then ((x u) ^ 2 + (x v) ^ 2) / 2 else 0) =
          (∑ u : V, ∑ v : V, if horizAdj u.1 v.1 then (x u) ^ 2 / 2 else 0) +
          (∑ u : V, ∑ v : V, if horizAdj u.1 v.1 then (x v) ^ 2 / 2 else 0) := by
        simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
        split_ifs <;> ring
      have h2 : (∑ u : V, ∑ v : V, if horizAdj u.1 v.1 then (x v) ^ 2 / 2 else 0) =
          (∑ u : V, ∑ v : V, if horizAdj u.1 v.1 then (x u) ^ 2 / 2 else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
        exact if_congr horizAdj_symm rfl rfl
      rw [h1, h2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      split_ifs <;> ring
    have hdeg : ∀ u : V, (∑ v : V, if horizAdj u.1 v.1 then (1 : ℝ) else 0) ≤ 2 := by
      intro u
      let Sh : Finset GridVertex := {(u.1.1, u.1.2 - 1), (u.1.1, u.1.2 + 1)}
      have hattach : (∑ v : V, if horizAdj u.1 v.1 then (1 : ℝ) else 0) =
          ∑ z ∈ V, if horizAdj u.1 z then (1 : ℝ) else 0 := by
        simpa using Finset.sum_attach V (fun z => if horizAdj u.1 z then (1 : ℝ) else 0)
      rw [hattach, ← Finset.sum_filter]
      have hsub : V.filter (horizAdj u.1) ⊆ Sh := by
        intro z hz
        rw [Finset.mem_filter] at hz
        rcases hz.2 with ⟨hz1, hz2⟩
        simp only [Sh, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
        omega
      calc (∑ _z ∈ V.filter (horizAdj u.1), (1 : ℝ))
          = ((V.filter (horizAdj u.1)).card : ℝ) := by simp
        _ ≤ (Sh.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)
        _ ≤ 2 := by exact_mod_cast Finset.card_le_two
    calc (∑ u : V, ∑ v : V, if horizAdj u.1 v.1 then |x u| * |x v| else 0)
        ≤ ∑ u : V, (x u) ^ 2 * (∑ v : V, if horizAdj u.1 v.1 then (1 : ℝ) else 0) := by
          rwa [hsymm_sum] at hamgm
      _ ≤ ∑ u : V, (x u) ^ 2 * 2 :=
          Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hdeg u) (sq_nonneg _)
      _ = 2 * ∑ u : V, (x u) ^ 2 := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  -- Part 2: Vertical sum ≤ 2 * cos(π/m) * ∑ (x u)^2
  have hvert : (∑ u : V, ∑ v : V, if vertAdj u.1 v.1 then |x u| * |x v| else 0) ≤
      (2 * Real.cos (Real.pi / (m : ℝ))) * ∑ u : V, (x u) ^ 2 := by
    let w : GridVertex → ℝ := fun z => Real.sin ((z.1 : ℝ) * Real.pi / (m : ℝ))
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hw_pos : ∀ u : V, 0 < w u.1 := by
      intro u
      obtain ⟨hu1, hu2⟩ := hV u.1 u.2
      apply Real.sin_pos_of_pos_of_lt_pi
      · refine div_pos (mul_pos ?_ Real.pi_pos) hm_pos
        exact_mod_cast (show 0 < u.1.1 by omega)
      · rw [div_lt_iff₀ hm_pos]
        have hlt : (u.1.1 : ℝ) < (m : ℝ) := by exact_mod_cast (show u.1.1 < m by omega)
        nlinarith [Real.pi_pos]
    have hw_amgm : (∑ u : V, ∑ v : V, if vertAdj u.1 v.1 then |x u| * |x v| else 0) ≤
        ∑ u : V, ∑ v : V,
          if vertAdj u.1 v.1 then
            ((w v.1 / w u.1) * (x u) ^ 2 + (w u.1 / w v.1) * (x v) ^ 2) / 2
          else 0 := by
      refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
      split_ifs
      · have hwu := hw_pos u
        have hwv := hw_pos v
        have h1 : |x u| ^ 2 = (x u) ^ 2 := sq_abs _
        have h2 : |x v| ^ 2 = (x v) ^ 2 := sq_abs _
        have hdiff_eq : ((w v.1 / w u.1) * (x u) ^ 2 + (w u.1 / w v.1) * (x v) ^ 2) / 2 -
            |x u| * |x v| = (w v.1 * |x u| - w u.1 * |x v|) ^ 2 / (2 * (w u.1 * w v.1)) := by
          have hwu0 : w u.1 ≠ 0 := hwu.ne'
          have hwv0 : w v.1 ≠ 0 := hwv.ne'
          field_simp
          rw [← h1, ← h2]
          ring
        have hnn : 0 ≤ (w v.1 * |x u| - w u.1 * |x v|) ^ 2 / (2 * (w u.1 * w v.1)) :=
          div_nonneg (sq_nonneg _) (by positivity)
        linarith
      · exact le_rfl
    have hsymm_sum :
        (∑ u : V, ∑ v : V,
          if vertAdj u.1 v.1 then
            ((w v.1 / w u.1) * (x u) ^ 2 + (w u.1 / w v.1) * (x v) ^ 2) / 2
          else 0) =
        ∑ u : V, (x u) ^ 2 * ((∑ v : V, if vertAdj u.1 v.1 then w v.1 else 0) / w u.1) := by
      have h1 :
          (∑ u : V, ∑ v : V,
            if vertAdj u.1 v.1 then
              ((w v.1 / w u.1) * (x u) ^ 2 + (w u.1 / w v.1) * (x v) ^ 2) / 2
            else 0) =
          (∑ u : V, ∑ v : V, if vertAdj u.1 v.1 then ((w v.1 / w u.1) * (x u) ^ 2) / 2 else 0) +
          (∑ u : V, ∑ v : V, if vertAdj u.1 v.1 then ((w u.1 / w v.1) * (x v) ^ 2) / 2 else 0) := by
        simp_rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
        split_ifs <;> ring
      have h2 :
          (∑ u : V, ∑ v : V, if vertAdj u.1 v.1 then ((w u.1 / w v.1) * (x v) ^ 2) / 2 else 0) =
          (∑ u : V, ∑ v : V, if vertAdj u.1 v.1 then ((w v.1 / w u.1) * (x u) ^ 2) / 2 else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
        exact if_congr vertAdj_symm rfl rfl
      rw [h1, h2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_add_distrib, Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      split_ifs <;> ring
    have hw_bound : ∀ u : V,
        (∑ v : V, if vertAdj u.1 v.1 then w v.1 else 0) / w u.1 ≤
          2 * Real.cos (Real.pi / (m : ℝ)) := by
      intro u
      have hwu := hw_pos u
      rw [div_le_iff₀ hwu]
      obtain ⟨hu1, hu2⟩ := hV u.1 u.2
      let um : GridVertex := (u.1.1 - 1, u.1.2)
      let up : GridVertex := (u.1.1 + 1, u.1.2)
      have hne_mp : um ≠ up := by
        intro h
        have : u.1.1 - 1 = u.1.1 + 1 := congr_arg Prod.fst h
        omega
      let Sv : Finset GridVertex := {um, up}
      have hw_Sv_nn : ∀ z ∈ Sv, 0 ≤ w z := by
        intro z hz
        have hz_le : z.1 ≤ m := by
          simp only [Sv, Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> dsimp [um, up] <;> omega
        apply Real.sin_nonneg_of_nonneg_of_le_pi
        · positivity
        · rw [div_le_iff₀ hm_pos]
          have hle' : (z.1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hz_le
          nlinarith [Real.pi_pos]
      have hattach : (∑ v : V, if vertAdj u.1 v.1 then w v.1 else 0) =
          ∑ z ∈ V.filter (vertAdj u.1), w z := by
        rw [Finset.sum_filter]
        simpa using Finset.sum_attach V (fun z => if vertAdj u.1 z then w z else 0)
      have hsub : V.filter (vertAdj u.1) ⊆ Sv := by
        intro z hz
        rw [Finset.mem_filter] at hz
        rcases hz.2 with ⟨hz2, hstep | hstep⟩
        · simp only [Sv, Finset.mem_insert, Finset.mem_singleton, up, Prod.ext_iff]
          omega
        · simp only [Sv, Finset.mem_insert, Finset.mem_singleton, um, Prod.ext_iff]
          omega
      have hsum_le : ∑ z ∈ V.filter (vertAdj u.1), w z ≤ ∑ z ∈ Sv, w z :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun z hz _ => hw_Sv_nn z hz
      have hSv_eq : ∑ z ∈ Sv, w z = 2 * Real.cos (Real.pi / (m : ℝ)) * w u.1 := by
        rw [Finset.sum_pair hne_mp]
        dsimp only [w, um, up]
        have hcast_m : ((u.1.1 - 1 : ℕ) : ℝ) = (u.1.1 : ℝ) - 1 := by
          rw [Nat.cast_sub hu1, Nat.cast_one]
        have hcast_p : ((u.1.1 + 1 : ℕ) : ℝ) = (u.1.1 : ℝ) + 1 := by push_cast; rfl
        rw [hcast_m, hcast_p]
        have harg_m : ((u.1.1 : ℝ) - 1) * Real.pi / (m : ℝ) =
            (u.1.1 : ℝ) * Real.pi / (m : ℝ) - Real.pi / (m : ℝ) := by ring
        have harg_p : ((u.1.1 : ℝ) + 1) * Real.pi / (m : ℝ) =
            (u.1.1 : ℝ) * Real.pi / (m : ℝ) + Real.pi / (m : ℝ) := by ring
        rw [harg_m, harg_p, Real.sin_sub, Real.sin_add]
        ring
      linarith
    calc (∑ u : V, ∑ v : V, if vertAdj u.1 v.1 then |x u| * |x v| else 0)
        ≤ ∑ u : V, (x u) ^ 2 * ((∑ v : V, if vertAdj u.1 v.1 then w v.1 else 0) / w u.1) := by
          rwa [hsymm_sum] at hw_amgm
      _ ≤ ∑ u : V, (x u) ^ 2 * (2 * Real.cos (Real.pi / (m : ℝ))) :=
          Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hw_bound u) (sq_nonneg _)
      _ = (2 * Real.cos (Real.pi / (m : ℝ))) * ∑ u : V, (x u) ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  linarith

/-- For `d > 4` (or more generally `d > ‖A_V‖`), `M_V(d) = d I - A_V` is invertible and
`det M_V(d) > 0`. -/
theorem latticeOp_det_pos {V : Finset GridVertex} {d : ℝ}
    (hd : ‖(Matrix.toEuclideanLin (gridAdjMatrix V)).toContinuousLinearMap‖ < d) :
    0 < (latticeOp V d).det := by
  obtain ⟨μ, _, _, _, _, hμ_le, _, hdet, _⟩ := exists_orth_diag V
  rw [hdet d]
  refine Finset.prod_pos fun w _ => ?_
  have h1 : μ w ≤ |μ w| := le_abs_self _
  linarith [hμ_le w]

/-- Extended inverse entry `(M_V(d)⁻¹)_{u, v}`, extended by `0` when `u ∉ V` or `v ∉ V`. -/
def extLatticeInv (V : Finset GridVertex) (d : ℝ) (u v : GridVertex) : ℝ :=
  if hu : u ∈ V then
    if hv : v ∈ V then (latticeOp V d)⁻¹ ⟨u, hu⟩ ⟨v, hv⟩ else 0
  else 0

/-- A simple path in `V` from `a` to `b` encoded as a `Nodup` list of vertices starting at `a`
and ending at `b` with consecutive `gridAdj` steps. -/
def IsSimpleGridPath (V : Finset GridVertex) (a b : GridVertex) (P : List GridVertex) : Prop :=
  P.Nodup ∧ P.head? = some a ∧ P.getLast? = some b ∧
  (∀ v ∈ P, v ∈ V) ∧
  P.IsChain gridAdj

/-! ### Step A1: Discrete planar grid path crossing impossibility -/

private def wStep (u v : ℤ × ℤ) : ℤ :=
  if u.1 ≤ 0 ∧ v.1 ≤ 0 then
    if u.2 ≤ 0 ∧ 1 ≤ v.2 then 1
    else if v.2 ≤ 0 ∧ 1 ≤ u.2 then -1
    else 0
  else 0

private def wInd (u : ℤ × ℤ) : ℤ :=
  if 1 ≤ u.2 then 1 else 0

private lemma wStep_plaquette_curl_zero (x y dp1 dp2 dq1 dq2 : ℤ)
    (hdp : (dp1 = 1 ∧ dp2 = 0) ∨ (dp1 = -1 ∧ dp2 = 0) ∨
           (dp1 = 0 ∧ dp2 = 1) ∨ (dp1 = 0 ∧ dp2 = -1))
    (hdq : (dq1 = 1 ∧ dq2 = 0) ∨ (dq1 = -1 ∧ dq2 = 0) ∨
           (dq1 = 0 ∧ dq2 = 1) ∨ (dq1 = 0 ∧ dq2 = -1))
    (h00 : ¬ (x = 0 ∧ y = 0))
    (h10 : ¬ (x + dp1 = 0 ∧ y + dp2 = 0))
    (h01 : ¬ (x + dq1 = 0 ∧ y + dq2 = 0))
    (h11 : ¬ (x + dp1 + dq1 = 0 ∧ y + dp2 + dq2 = 0)) :
    wStep (x, y) (x + dp1, y + dp2) +
    wStep (x + dp1, y + dp2) (x + dp1 + dq1, y + dp2 + dq2) -
    wStep (x + dq1, y + dq2) (x + dp1 + dq1, y + dp2 + dq2) -
    wStep (x, y) (x + dq1, y + dq2) = 0 := by
  rcases hdp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hdq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [add_zero] at h10 h01 h11 ⊢ <;>
    dsimp only [wStep] <;>
    omega

private lemma wStep_eq_wInd_sub (u v : ℤ × ℤ)
    (hu : u.1 ≤ 0) (hv : v.1 ≤ 0) (_hstep : -1 ≤ v.2 - u.2 ∧ v.2 - u.2 ≤ 1) :
    wStep u v = wInd v - wInd u := by
  dsimp only [wStep, wInd]
  omega

private lemma gridAdj_step_int {u v : GridVertex} (h : gridAdj u v) :
    (((v.1 : ℤ) - (u.1 : ℤ) = 1 ∧ v.2 - u.2 = 0) ∨
     ((v.1 : ℤ) - (u.1 : ℤ) = -1 ∧ v.2 - u.2 = 0) ∨
     ((v.1 : ℤ) - (u.1 : ℤ) = 0 ∧ v.2 - u.2 = 1) ∨
     ((v.1 : ℤ) - (u.1 : ℤ) = 0 ∧ v.2 - u.2 = -1)) := by
  rcases h with ⟨h1, h2⟩ | ⟨h2, h1 | h1⟩ <;> omega

private lemma isChain_iff_getElem_local {α : Type*} {R : α → α → Prop} :
    ∀ {l : List α}, l.IsChain R ↔ ∀ (i : ℕ) (hi : i + 1 < l.length), R l[i] l[i + 1]
  | [] => by simp
  | [_] => by simp
  | _ :: b :: t => by
    rw [List.isChain_cons_cons, isChain_iff_getElem_local (l := b :: t)]
    constructor
    · rintro ⟨hab, ht⟩ i hi
      cases i with
      | zero => exact hab
      | succ j => exact ht j (by simpa using hi)
    · intro h
      exact ⟨h 0 (by simp), fun j hj => h (j + 1) (by simpa using hj)⟩

private lemma planar_paths_not_disjoint_of_inversion {m : ℕ} (_hm : 3 ≤ m)
    {V : Finset GridVertex} (hV : ∀ v ∈ V, 1 ≤ v.1 ∧ v.1 ≤ m - 1)
    {a₁ a₂ b₁ b₂ : ℤ} (ha : a₁ < a₂) (hb : b₂ < b₁)
    {P Q : List GridVertex}
    (hP : IsSimpleGridPath V (1, a₁) (m - 1, b₁) P)
    (hQ : IsSimpleGridPath V (1, a₂) (m - 1, b₂) Q)
    (hdisj : Disjoint P.toFinset Q.toFinset) : False := by
  rcases hP with ⟨_, hPhead, hPlast, hPV, hPchain⟩
  rcases hQ with ⟨_, hQhead, hQlast, hQV, hQchain⟩
  have hPne : P ≠ [] := by intro h; simp [h] at hPhead
  have hQne : Q ≠ [] := by intro h; simp [h] at hQhead
  have hPlen : 1 ≤ P.length := List.length_pos_iff.mpr hPne
  have hQlen : 1 ≤ Q.length := List.length_pos_iff.mpr hQne
  let K : ℕ := P.length - 1
  let L : ℕ := Q.length - 1
  have hPK : P.length = K + 1 := by omega
  have hQL : Q.length = L + 1 := by omega
  let p : ℕ → GridVertex := fun s => if hs : s < P.length then P[s] else (m - 1, b₁)
  let q : ℕ → GridVertex := fun t => if ht : t < Q.length then Q[t] else (m - 1, b₂)
  have hp0 : p 0 = (1, a₁) := by
    have hlt : 0 < P.length := by omega
    simp only [p, hlt, ↓reduceDIte]
    cases P with
    | nil => contradiction
    | cons x xs => simpa using hPhead
  have hq0 : q 0 = (1, a₂) := by
    have hlt : 0 < Q.length := by omega
    simp only [q, hlt, ↓reduceDIte]
    cases Q with
    | nil => contradiction
    | cons x xs => simpa using hQhead
  have hpK : p K = (m - 1, b₁) := by
    have hlt : K < P.length := by omega
    simp only [p, hlt, ↓reduceDIte]
    rw [List.getLast?_eq_some_getLast hPne, Option.some.injEq] at hPlast
    rw [← hPlast, List.getLast_eq_getElem]
  have hqL : q L = (m - 1, b₂) := by
    have hlt : L < Q.length := by omega
    simp only [q, hlt, ↓reduceDIte]
    rw [List.getLast?_eq_some_getLast hQne, Option.some.injEq] at hQlast
    rw [← hQlast, List.getLast_eq_getElem]
  have hp_mem : ∀ s ≤ K, p s ∈ P := by
    intro s hs; have hlt : s < P.length := by omega
    simp only [p, hlt, ↓reduceDIte]; exact List.getElem_mem _
  have hq_mem : ∀ t ≤ L, q t ∈ Q := by
    intro t ht; have hlt : t < Q.length := by omega
    simp only [q, hlt, ↓reduceDIte]; exact List.getElem_mem _
  have hp_bounds : ∀ s ≤ K, 1 ≤ (p s).1 ∧ (p s).1 ≤ m - 1 :=
    fun s hs => hV _ (hPV _ (hp_mem s hs))
  have hq_bounds : ∀ t ≤ L, 1 ≤ (q t).1 ∧ (q t).1 ≤ m - 1 :=
    fun t ht => hV _ (hQV _ (hq_mem t ht))
  have hp_adj : ∀ s < K, gridAdj (p s) (p (s + 1)) := by
    intro s hs
    have h1 : s < P.length := by omega
    have h2 : s + 1 < P.length := by omega
    simp only [p, h1, h2, ↓reduceDIte]
    exact (isChain_iff_getElem_local.mp hPchain) s h2
  have hq_adj : ∀ t < L, gridAdj (q t) (q (t + 1)) := by
    intro t ht
    have h1 : t < Q.length := by omega
    have h2 : t + 1 < Q.length := by omega
    simp only [q, h1, h2, ↓reduceDIte]
    exact (isChain_iff_getElem_local.mp hQchain) t h2
  have hpq_ne : ∀ s ≤ K, ∀ t ≤ L, p s ≠ q t := by
    intro s hs t ht heq
    have h1 : p s ∈ P.toFinset := List.mem_toFinset.mpr (hp_mem s hs)
    have h2 : p s ∈ Q.toFinset := heq ▸ List.mem_toFinset.mpr (hq_mem t ht)
    exact Finset.disjoint_left.mp hdisj h1 h2
  let v : ℕ → ℕ → ℤ × ℤ := fun s t => ((q t).1 - (p s).1, (q t).2 - (p s).2)
  have hv_ne : ∀ s ≤ K, ∀ t ≤ L, ¬ ((v s t).1 = 0 ∧ (v s t).2 = 0) := by
    intro s hs t ht ⟨h1, h2⟩
    dsimp only [v] at h1 h2
    apply hpq_ne s hs t ht
    ext <;> omega
  have hcurl_sum_zero :
      ∑ s ∈ Finset.range K, ∑ t ∈ Finset.range L,
        (wStep (v s t) (v (s + 1) t) + wStep (v (s + 1) t) (v (s + 1) (t + 1)) -
         wStep (v s (t + 1)) (v (s + 1) (t + 1)) - wStep (v s t) (v s (t + 1))) = 0 := by
    refine Finset.sum_eq_zero fun s hs => Finset.sum_eq_zero fun t ht => ?_
    rw [Finset.mem_range] at hs ht
    let dp1 : ℤ := -(((p (s + 1)).1 : ℤ) - ((p s).1 : ℤ))
    let dp2 : ℤ := -((p (s + 1)).2 - (p s).2)
    let dq1 : ℤ := ((q (t + 1)).1 : ℤ) - ((q t).1 : ℤ)
    let dq2 : ℤ := (q (t + 1)).2 - (q t).2
    have hdp : (dp1 = 1 ∧ dp2 = 0) ∨ (dp1 = -1 ∧ dp2 = 0) ∨
               (dp1 = 0 ∧ dp2 = 1) ∨ (dp1 = 0 ∧ dp2 = -1) := by
      have h := gridAdj_step_int (hp_adj s hs)
      dsimp [dp1, dp2]
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    have hdq := gridAdj_step_int (hq_adj t ht)
    have hv10 : v (s + 1) t = ((v s t).1 + dp1, (v s t).2 + dp2) := by
      dsimp [v, dp1, dp2]; ext <;> omega
    have hv01 : v s (t + 1) = ((v s t).1 + dq1, (v s t).2 + dq2) := by
      dsimp [v, dq1, dq2]; ext <;> omega
    have hv11 : v (s + 1) (t + 1) = ((v s t).1 + dp1 + dq1, (v s t).2 + dp2 + dq2) := by
      dsimp [v, dp1, dp2, dq1, dq2]; ext <;> omega
    have h00 := hv_ne s (by omega) t (by omega)
    have h10 := hv_ne (s + 1) (by omega) t (by omega)
    have h01 := hv_ne s (by omega) (t + 1) (by omega)
    have h11 := hv_ne (s + 1) (by omega) (t + 1) (by omega)
    rw [hv10] at h10 ⊢
    rw [hv01] at h01 ⊢
    rw [hv11] at h11 ⊢
    exact wStep_plaquette_curl_zero (v s t).1 (v s t).2 dp1 dp2 dq1 dq2 hdp hdq h00 h10 h01 h11
  have htele1 : ∀ (f : ℕ → ℤ) (N : ℕ), ∑ i ∈ Finset.range N, (f i - f (i + 1)) = f 0 - f N := by
    intro f N
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ih]; ring
  have htele2 : ∀ (f : ℕ → ℤ) (N : ℕ), ∑ i ∈ Finset.range N, (f (i + 1) - f i) = f N - f 0 := by
    intro f N
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ih]; ring
  have hcurl_bdry :
      ∑ s ∈ Finset.range K, ∑ t ∈ Finset.range L,
        (wStep (v s t) (v (s + 1) t) + wStep (v (s + 1) t) (v (s + 1) (t + 1)) -
         wStep (v s (t + 1)) (v (s + 1) (t + 1)) - wStep (v s t) (v s (t + 1))) =
      (∑ s ∈ Finset.range K, wStep (v s 0) (v (s + 1) 0) +
       ∑ t ∈ Finset.range L, wStep (v K t) (v K (t + 1))) -
      (∑ s ∈ Finset.range K, wStep (v s L) (v (s + 1) L) +
       ∑ t ∈ Finset.range L, wStep (v 0 t) (v 0 (t + 1))) := by
    have hsplit :
        ∑ s ∈ Finset.range K, ∑ t ∈ Finset.range L,
          (wStep (v s t) (v (s + 1) t) + wStep (v (s + 1) t) (v (s + 1) (t + 1)) -
           wStep (v s (t + 1)) (v (s + 1) (t + 1)) - wStep (v s t) (v s (t + 1))) =
        (∑ s ∈ Finset.range K, ∑ t ∈ Finset.range L,
          (wStep (v s t) (v (s + 1) t) - wStep (v s (t + 1)) (v (s + 1) (t + 1)))) +
        (∑ s ∈ Finset.range K, ∑ t ∈ Finset.range L,
          (wStep (v (s + 1) t) (v (s + 1) (t + 1)) - wStep (v s t) (v s (t + 1)))) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by ring
    rw [hsplit]
    have hA : (∑ s ∈ Finset.range K, ∑ t ∈ Finset.range L,
        (wStep (v s t) (v (s + 1) t) - wStep (v s (t + 1)) (v (s + 1) (t + 1)))) =
        (∑ s ∈ Finset.range K, wStep (v s 0) (v (s + 1) 0)) -
        (∑ s ∈ Finset.range K, wStep (v s L) (v (s + 1) L)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun s _ => htele1 (fun t => wStep (v s t) (v (s + 1) t)) L
    have hB : (∑ s ∈ Finset.range K, ∑ t ∈ Finset.range L,
        (wStep (v (s + 1) t) (v (s + 1) (t + 1)) - wStep (v s t) (v s (t + 1)))) =
        (∑ t ∈ Finset.range L, wStep (v K t) (v K (t + 1))) -
        (∑ t ∈ Finset.range L, wStep (v 0 t) (v 0 (t + 1))) := by
      rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun t _ => htele2 (fun s => wStep (v s t) (v s (t + 1))) K
    rw [hA, hB]
    ring
  have hLeft : ∑ t ∈ Finset.range L, wStep (v 0 t) (v 0 (t + 1)) = 0 := by
    refine Finset.sum_eq_zero fun t ht => ?_
    rw [Finset.mem_range] at ht
    have hb1 := (hq_bounds t (by omega)).1
    have hb2 := (hq_bounds (t + 1) (by omega)).1
    have hne1 := hv_ne 0 (by omega) t (by omega)
    have hne2 := hv_ne 0 (by omega) (t + 1) (by omega)
    have hadj := gridAdj_step_int (hq_adj t ht)
    dsimp only [v, wStep] at hne1 hne2 ⊢
    rw [hp0] at hne1 hne2 ⊢
    omega
  have hTop : ∑ s ∈ Finset.range K, wStep (v s L) (v (s + 1) L) = 0 := by
    refine Finset.sum_eq_zero fun s hs => ?_
    rw [Finset.mem_range] at hs
    have hb1 := (hp_bounds s (by omega)).2
    have hb2 := (hp_bounds (s + 1) (by omega)).2
    have hne1 := hv_ne s (by omega) L (by omega)
    have hne2 := hv_ne (s + 1) (by omega) L (by omega)
    have hadj := gridAdj_step_int (hp_adj s hs)
    dsimp only [v, wStep] at hne1 hne2 ⊢
    rw [hqL] at hne1 hne2 ⊢
    omega
  have hBot : ∑ s ∈ Finset.range K, wStep (v s 0) (v (s + 1) 0) = wInd (v K 0) - wInd (v 0 0) := by
    have hcongr : ∑ s ∈ Finset.range K, wStep (v s 0) (v (s + 1) 0) =
        ∑ s ∈ Finset.range K, (wInd (v (s + 1) 0) - wInd (v s 0)) := by
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [Finset.mem_range] at hs
      have hb1 := (hp_bounds s (by omega)).1
      have hb2 := (hp_bounds (s + 1) (by omega)).1
      have hadj := gridAdj_step_int (hp_adj s hs)
      refine wStep_eq_wInd_sub _ _ ?_ ?_ ?_
      · dsimp [v]; rw [hq0]; omega
      · dsimp [v]; rw [hq0]; omega
      · dsimp [v]; rcases hadj with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
    rw [hcongr, htele2 (fun s => wInd (v s 0)) K]
  have hRight : ∑ t ∈ Finset.range L, wStep (v K t) (v K (t + 1)) = wInd (v K L) - wInd (v K 0) := by
    have hcongr : ∑ t ∈ Finset.range L, wStep (v K t) (v K (t + 1)) =
        ∑ t ∈ Finset.range L, (wInd (v K (t + 1)) - wInd (v K t)) := by
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [Finset.mem_range] at ht
      have hb1 := (hq_bounds t (by omega)).2
      have hb2 := (hq_bounds (t + 1) (by omega)).2
      have hadj := gridAdj_step_int (hq_adj t ht)
      refine wStep_eq_wInd_sub _ _ ?_ ?_ ?_
      · dsimp [v]; rw [hpK]; omega
      · dsimp [v]; rw [hpK]; omega
      · dsimp [v]; rcases hadj with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
    rw [hcongr, htele2 (fun t => wInd (v K t)) L]
  have hind00 : wInd (v 0 0) = 1 := by
    dsimp [wInd, v]; rw [hp0, hq0]; omega
  have hindKL : wInd (v K L) = 0 := by
    dsimp [wInd, v]; rw [hpK, hqL]; omega
  omega

/-! ### Step A2: Walk-minor determinant identity (`eq:walkminor`) -/

private def listsOfLen (V : Finset GridVertex) : ℕ → Finset (List GridVertex)
  | 0 => {[]}
  | k + 1 => V.biUnion fun v => (listsOfLen V k).image (fun l => v :: l)

private lemma mem_listsOfLen {V : Finset GridVertex} :
    ∀ {k : ℕ} {l : List GridVertex},
      l ∈ listsOfLen V k ↔ l.length = k ∧ ∀ v ∈ l, v ∈ V
  | 0, l => by
    simp only [listsOfLen, Finset.mem_singleton, List.length_eq_zero_iff]
    constructor
    · rintro rfl; simp
    · rintro ⟨rfl, _⟩; rfl
  | k + 1, l => by
    simp only [listsOfLen, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨v, hv, t, ht, rfl⟩
      rw [mem_listsOfLen] at ht
      refine ⟨by simp [ht.1], ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hxt
      · exact hv
      · exact ht.2 x hxt
    · cases l with
      | nil => simp
      | cons v t =>
        rintro ⟨hlen, hmem⟩
        refine ⟨v, hmem v List.mem_cons_self, t, ?_, rfl⟩
        rw [mem_listsOfLen]
        exact ⟨by simpa using hlen, fun x hx => hmem x (List.mem_cons_of_mem v hx)⟩

private def allSimpleLists (V : Finset GridVertex) : Finset (List GridVertex) :=
  (Finset.range (V.card + 1)).biUnion (listsOfLen V)

private lemma mem_allSimpleLists_of_nodup {V : Finset GridVertex} {l : List GridVertex}
    (hnod : l.Nodup) (hV : ∀ v ∈ l, v ∈ V) : l ∈ allSimpleLists V := by
  rw [allSimpleLists, Finset.mem_biUnion]
  refine ⟨l.length, Finset.mem_range.mpr ?_, mem_listsOfLen.mpr ⟨rfl, hV⟩⟩
  have hsub : l.toFinset ⊆ V := fun v hv => hV v (List.mem_toFinset.mp hv)
  have hcard : l.length ≤ V.card := by
    rw [← List.toFinset_card_of_nodup hnod]
    exact Finset.card_le_card hsub
  omega

private def IsDisjointPathSys {n : ℕ} (V : Finset GridVertex) (m : ℕ)
    (a b : Fin n → ℤ) (L : Fin n → List GridVertex) : Prop :=
  (∀ i : Fin n, IsSimpleGridPath V (1, a i) (m - 1, b i) (L i)) ∧
  (∀ i j : Fin n, i ≠ j → Disjoint (L i).toFinset (L j).toFinset)

private def pathSystemsFinset {n : ℕ} (V : Finset GridVertex) (m : ℕ)
    (a b : Fin n → ℤ) : Finset (Fin n → List GridVertex) :=
  (Fintype.piFinset fun _ : Fin n => allSimpleLists V).filter (IsDisjointPathSys V m a b)

private lemma mem_pathSystemsFinset {n : ℕ} {V : Finset GridVertex} {m : ℕ}
    {a b : Fin n → ℤ} {L : Fin n → List GridVertex} :
    L ∈ pathSystemsFinset V m a b ↔ IsDisjointPathSys V m a b L := by
  rw [pathSystemsFinset, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h => h.2, fun h => ⟨fun i => ?_, h⟩⟩
  exact mem_allSimpleLists_of_nodup (h.1 i).1 (h.1 i).2.2.2.1

private def pathSysVerts {n : ℕ} (L : Fin n → List GridVertex) : Finset GridVertex :=
  Finset.univ.biUnion fun i => (L i).toFinset

private lemma pathSysVerts_subset {n : ℕ} {V : Finset GridVertex} {m : ℕ}
    {a b : Fin n → ℤ} {L : Fin n → List GridVertex} (hL : IsDisjointPathSys V m a b L) :
    pathSysVerts L ⊆ V := by
  intro v hv
  rw [pathSysVerts, Finset.mem_biUnion] at hv
  rcases hv with ⟨i, _, hvi⟩
  exact (hL.1 i).2.2.2.1 v (List.mem_toFinset.mp hvi)

private lemma sign_formPerm_of_nodup {α : Type*} [DecidableEq α] [Fintype α] :
    ∀ {l : List α}, l.Nodup → 1 ≤ l.length →
      Equiv.Perm.sign (List.formPerm l) = (-1 : ℤˣ) ^ (l.length - 1)
  | [], _, hlen => by simp at hlen
  | [_], _, _ => by simp
  | x :: y :: t, hnod, _ => by
    rw [List.nodup_cons] at hnod
    have hxy : x ≠ y := fun h => hnod.1 (by simp [h])
    rw [List.formPerm_cons_cons, map_mul, Equiv.Perm.sign_swap hxy,
      sign_formPerm_of_nodup hnod.2 (by simp)]
    simp [pow_succ']

private lemma list_prod_perm_apply_of_notMem {α : Type*} :
    ∀ (ps : List (Equiv.Perm α)) (x : α),
      (∀ p ∈ ps, p x = x) → ps.prod x = x
  | [], _, _ => rfl
  | p :: ps, x, h => by
    rw [List.prod_cons, Equiv.Perm.mul_apply,
      list_prod_perm_apply_of_notMem ps x (fun q hq => h q (List.mem_cons_of_mem p hq)),
      h p List.mem_cons_self]

private lemma ofFn_prod_perm_apply_mem {α : Type*} [DecidableEq α] :
    ∀ {n : ℕ} (cyc : Fin n → Equiv.Perm α) (supp : Fin n → Finset α)
      (_hfix : ∀ i x, x ∉ supp i → cyc i x = x)
      (_hmem : ∀ i x, x ∈ supp i → cyc i x ∈ supp i)
      (_hdisj : ∀ i j, i ≠ j → Disjoint (supp i) (supp j))
      (i : Fin n) (x : α),
      x ∈ supp i → (List.ofFn cyc).prod x = cyc i x
  | 0, _, _, _, _, _, i, _, _ => Fin.elim0 i
  | n + 1, cyc, supp, hfix, hmem, hdisj, i, x, hx => by
    rw [List.ofFn_succ, List.prod_cons, Equiv.Perm.mul_apply]
    refine Fin.cases (motive := fun i => x ∈ supp i →
        cyc 0 ((List.ofFn fun j => cyc j.succ).prod x) = cyc i x) ?_ ?_ i hx
    · intro hx0
      have htail : (List.ofFn fun j : Fin n => cyc j.succ).prod x = x := by
        refine list_prod_perm_apply_of_notMem _ x ?_
        intro p hp
        rw [List.mem_ofFn] at hp
        rcases hp with ⟨j, rfl⟩
        refine hfix j.succ x ?_
        exact Finset.disjoint_left.mp (hdisj 0 j.succ (Fin.succ_ne_zero j).symm) hx0
      rw [htail]
    · intro j hxj
      have hrec := ofFn_prod_perm_apply_mem
        (fun k : Fin n => cyc k.succ) (fun k : Fin n => supp k.succ)
        (fun k y hy => hfix k.succ y hy)
        (fun k y hy => hmem k.succ y hy)
        (fun k₁ k₂ hne => hdisj k₁.succ k₂.succ (fun h => hne (Fin.succ_inj.mp h)))
        j x hxj
      rw [hrec]
      refine hfix 0 (cyc j.succ x) ?_
      exact Finset.disjoint_right.mp (hdisj 0 j.succ (Fin.succ_ne_zero j).symm)
        (hmem j.succ x hxj)

private def liftPath {V : Finset GridVertex} (P : List GridVertex)
    (hPV : ∀ v ∈ P, v ∈ V) : List V :=
  P.attach.map fun x => ⟨x.1, hPV x.1 x.2⟩

private lemma getElem_zero_of_head? {α : Type*} {l : List α} {a : α}
    (h : l.head? = some a) : ∃ h0 : 0 < l.length, l[0]'h0 = a := by
  cases l with
  | nil => simp at h
  | cons x xs =>
    simp only [List.head?_cons, Option.some.injEq] at h
    exact ⟨Nat.succ_pos _, h⟩

private lemma getElem_last_of_getLast? {α : Type*} {l : List α} {b : α}
    (h : l.getLast? = some b) : ∃ h0 : 0 < l.length,
      l[l.length - 1]'(Nat.sub_lt h0 Nat.zero_lt_one) = b := by
  have hne : l ≠ [] := by intro hnil; simp [hnil] at h
  rw [List.getLast?_eq_some_getLast hne, Option.some.injEq, List.getLast_eq_getElem] at h
  exact ⟨List.length_pos_iff.mpr hne, h⟩

private lemma liftPath_map_val {V : Finset GridVertex} (P : List GridVertex)
    (hPV : ∀ v ∈ P, v ∈ V) : (liftPath P hPV).map Subtype.val = P :=
  List.ext_getElem (by simp [liftPath]) fun _ _ _ => by simp [liftPath]

private lemma liftPath_length {V : Finset GridVertex} (P : List GridVertex)
    (hPV : ∀ v ∈ P, v ∈ V) : (liftPath P hPV).length = P.length := by
  simp [liftPath]

private lemma liftPath_getElem_val {V : Finset GridVertex} (P : List GridVertex)
    (hPV : ∀ v ∈ P, v ∈ V) (i : ℕ) (hi : i < (liftPath P hPV).length) :
    ((liftPath P hPV)[i]'hi).1 = P[i]'(by rwa [liftPath_length] at hi) := by
  simp [liftPath]

private lemma formPerm_apply_last_getElem {α : Type*} [DecidableEq α] :
    ∀ (xs : List α) (h : 0 < xs.length),
      xs.formPerm (xs[xs.length - 1]'(Nat.sub_lt h Nat.zero_lt_one)) = xs[0]'h
  | [], h => by simp at h
  | x :: tl, _ => by
    have hlast : (x :: tl)[(x :: tl).length - 1]'(by simp) =
        (x :: tl).getLast (List.cons_ne_nil x tl) :=
      (List.getLast_eq_getElem (List.cons_ne_nil x tl)).symm
    rw [hlast, List.formPerm_apply_getLast]
    rfl

private lemma liftPath_nodup {V : Finset GridVertex} {P : List GridVertex}
    (hnod : P.Nodup) (hPV : ∀ v ∈ P, v ∈ V) : (liftPath P hPV).Nodup := by
  have h := liftPath_map_val P hPV
  rw [← h] at hnod
  exact hnod.of_map _

private lemma mem_liftPath_iff {V : Finset GridVertex} {P : List GridVertex}
    (hPV : ∀ v ∈ P, v ∈ V) (x : V) : x ∈ liftPath P hPV ↔ x.1 ∈ P := by
  simp only [liftPath, List.mem_map, List.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨a, ha, heq⟩
    have : a = x.1 := congr_arg Subtype.val heq
    rwa [← this]
  · intro hx
    exact ⟨x.1, hx, Subtype.ext rfl⟩

private lemma det_eq_sum_perm_col {α : Type*} [Fintype α] [DecidableEq α] (A : Matrix α α ℝ) :
    A.det = ∑ σ : Equiv.Perm α, (Equiv.Perm.sign σ : ℝ) * ∏ x : α, A x (σ x) := by
  rw [← Matrix.det_transpose, Matrix.det_apply']
  rfl

private lemma strictMono_bijective_fin_id {n : ℕ} (permF : Fin n → Fin n)
    (hinj : Function.Injective permF) (hmono : ∀ i j : Fin n, i < j → permF i ≤ permF j) :
    ∀ i : Fin n, permF i = i := by
  have hsm : StrictMono permF := fun i j hij =>
    lt_of_le_of_ne (hmono i j hij) (fun h => hij.ne (hinj h))
  have hle : ∀ (k : ℕ) (hk : k < n), k ≤ (permF ⟨k, hk⟩ : ℕ) := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have hk' : k < n := Nat.lt_of_succ_lt hk
      have h1 := ih hk'
      have h2 : (permF ⟨k, hk'⟩ : ℕ) < (permF ⟨k + 1, hk⟩ : ℕ) :=
        hsm (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
      exact Nat.succ_le_of_lt (lt_of_le_of_lt h1 h2)
  have hsum_eq : ∑ i : Fin n, (permF i : ℕ) = ∑ i : Fin n, (i : ℕ) :=
    Fintype.sum_bijective permF (Finite.injective_iff_bijective.mp hinj) _ _ fun _ => rfl
  intro i
  apply Fin.ext
  by_contra hne
  have hlt : (i : ℕ) < (permF i : ℕ) := lt_of_le_of_ne (hle i.1 i.2) (Ne.symm hne)
  have hsum_lt : ∑ j : Fin n, (j : ℕ) < ∑ j : Fin n, (permF j : ℕ) :=
    Finset.sum_lt_sum (fun j _ => hle j.1 j.2) ⟨i, Finset.mem_univ i, hlt⟩
  omega

private lemma walk_minor_identity {m n : ℕ} (hm : 3 ≤ m)
    (V : Finset GridVertex) (hV : ∀ v ∈ V, 1 ≤ v.1 ∧ v.1 ≤ m - 1)
    (a b : Fin n → ℤ) (ha : StrictMono a) (hb : StrictMono b)
    (d : ℝ) (hdet_pos : 0 < (latticeOp V d).det) :
    (Matrix.of fun i j : Fin n => extLatticeInv V d (1, a i) (m - 1, b j)).det =
      ∑ L ∈ pathSystemsFinset V m a b,
        (latticeOp (V \ pathSysVerts L) d).det / (latticeOp V d).det := by
  by_cases hend : ∀ i : Fin n, (1, a i) ∈ V ∧ (m - 1, b i) ∈ V
  · -- All endpoints belong to V
    let M : Matrix V V ℝ := latticeOp V d
    have hM_unit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet_pos.ne'
    have hM_inv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hM_unit
    let u : Fin n → V := fun i => ⟨(1, a i), (hend i).1⟩
    let w : Fin n → V := fun j => ⟨(m - 1, b j), (hend j).2⟩
    have hu_inj : Function.Injective u := fun i j h =>
      ha.injective (Prod.mk.inj (Subtype.mk.inj h)).2
    have hw_inj : Function.Injective w := fun i j h =>
      hb.injective (Prod.mk.inj (Subtype.mk.inj h)).2
    have huw_ne : ∀ i j : Fin n, u i ≠ w j := by
      intro i j h
      have : (1 : ℕ) = m - 1 := (Prod.mk.inj (Subtype.mk.inj h)).1
      omega
    let Uset : Finset V := Finset.univ.image u
    have hmem_Uset : ∀ z : V, z ∈ Uset ↔ ∃ j : Fin n, u j = z := by
      intro z; simp [Uset]
    let K : Matrix V V ℝ := Matrix.of fun x z =>
      if hz : ∃ j : Fin n, u j = z then
        M⁻¹ x (w (Classical.choose hz))
      else if x = z then 1 else 0
    have hKu : ∀ (x : V) (j : Fin n), K x (u j) = M⁻¹ x (w j) := by
      intro x j
      have hz : ∃ k : Fin n, u k = u j := ⟨j, rfl⟩
      have hchoose : Classical.choose hz = j := hu_inj (Classical.choose_spec hz)
      simp only [K, Matrix.of_apply, hz, ↓reduceDIte, hchoose]
    have hKnot : ∀ (x z : V), (¬ ∃ j : Fin n, u j = z) → K x z = if x = z then 1 else 0 := by
      intro x z hz
      simp only [K, Matrix.of_apply, hz, ↓reduceDIte]
    -- Block-lower-triangular determinant of K equals minor V d
    have hK_det : K.det =
        (Matrix.of fun i j : Fin n => extLatticeInv V d (1, a i) (m - 1, b j)).det := by
      let Compl := {z : V // z ∉ Uset}
      let eV : Fin n ⊕ Compl ≃ V :=
        { toFun := Sum.elim u Subtype.val
          invFun := fun z =>
            if hz : z ∈ Uset then
              Sum.inl (Classical.choose ((hmem_Uset z).mp hz))
            else Sum.inr ⟨z, hz⟩
          left_inv := by
            rintro (i | ⟨z, hz⟩)
            · dsimp only
              have hiu : u i ∈ Uset := (hmem_Uset (u i)).mpr ⟨i, rfl⟩
              simp only [Sum.elim_inl, hiu, ↓reduceDIte]
              congr 1
              exact hu_inj (Classical.choose_spec ((hmem_Uset (u i)).mp hiu))
            · simp [hz]
          right_inv := by
            intro z
            dsimp only
            by_cases hz : z ∈ Uset
            · simp only [hz, ↓reduceDIte, Sum.elim_inl]
              exact Classical.choose_spec ((hmem_Uset z).mp hz)
            · simp [hz] }
      rw [← Matrix.det_submatrix_equiv_self eV K]
      let A11 : Matrix (Fin n) (Fin n) ℝ :=
        Matrix.of fun i j => extLatticeInv V d (1, a i) (m - 1, b j)
      let C21 : Matrix Compl (Fin n) ℝ := Matrix.of fun x j => M⁻¹ x.1 (w j)
      have hblocks : K.submatrix eV eV = Matrix.fromBlocks A11 0 C21 1 := by
        ext (i | x) (j | y)
        · simp only [Matrix.submatrix_apply, eV, Equiv.coe_fn_mk, Sum.elim_inl,
            Matrix.fromBlocks_apply₁₁, hKu, A11, Matrix.of_apply, extLatticeInv,
            (hend i).1, (hend j).2, ↓reduceDIte]
          rfl
        · simp only [Matrix.submatrix_apply, eV, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr,
            Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
          have hny : ¬ ∃ k : Fin n, u k = y.1 := by
            rw [← hmem_Uset]; exact y.2
          have hne_uy : u i ≠ y.1 := fun heq => hny ⟨i, heq⟩
          simp only [hKnot (u i) y.1 hny, hne_uy, ↓reduceIte]
        · simp only [Matrix.submatrix_apply, eV, Equiv.coe_fn_mk, Sum.elim_inr, Sum.elim_inl,
            Matrix.fromBlocks_apply₂₁, hKu, C21, Matrix.of_apply]
        · simp only [Matrix.submatrix_apply, eV, Equiv.coe_fn_mk, Sum.elim_inr,
            Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
          have hny : ¬ ∃ k : Fin n, u k = y.1 := by
            rw [← hmem_Uset]; exact y.2
          rw [hKnot x.1 y.1 hny]
          by_cases hxy : x = y
          · subst hxy; simp
          · have hne : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
            simp [hxy, hne]
      rw [hblocks, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
    let N : Matrix V V ℝ := M * K
    have hN_det_eq : N.det = M.det *
        (Matrix.of fun i j : Fin n => extLatticeInv V d (1, a i) (m - 1, b j)).det := by
      rw [← hK_det, Matrix.det_mul]
    have hNu : ∀ (x : V) (j : Fin n), N x (u j) = if x = w j then 1 else 0 := by
      intro x j
      calc N x (u j) = ∑ v : V, M x v * K v (u j) := rfl
        _ = ∑ v : V, M x v * M⁻¹ v (w j) := Finset.sum_congr rfl fun v _ => by rw [hKu]
        _ = (M * M⁻¹) x (w j) := rfl
        _ = if x = w j then 1 else 0 := by rw [hM_inv, Matrix.one_apply]
    have hNnot : ∀ (x z : V), (¬ ∃ j : Fin n, u j = z) → N x z = M x z := by
      intro x z hz
      calc N x z = ∑ v : V, M x v * K v z := rfl
        _ = ∑ v : V, M x v * (if v = z then 1 else 0) :=
            Finset.sum_congr rfl fun v _ => by rw [hKnot v z hz]
        _ = M x z := by simp
    -- Suffices to show N.det = ∑ L ∈ pathSystemsFinset V m a b, (latticeOp (V \ pathSysVerts L) d).det
    suffices hN_sum : N.det =
        ∑ L ∈ pathSystemsFinset V m a b, (latticeOp (V \ pathSysVerts L) d).det by
      have hM_ne : M.det ≠ 0 := hdet_pos.ne'
      rw [← Finset.sum_div]
      rw [eq_div_iff hM_ne]
      linarith [hN_det_eq, hN_sum]
    -- Construct the map φ from (L, τ) to Equiv.Perm V
    let SigmaType := Σ L : ↥(pathSystemsFinset V m a b), Equiv.Perm ↥(V \ pathSysVerts L.1)
    let cycOf (L : ↥(pathSystemsFinset V m a b)) (i : Fin n) : Equiv.Perm V :=
      (liftPath (L.1 i) ((mem_pathSystemsFinset.mp L.2).1 i).2.2.2.1).formPerm
    let suppOf (L : ↥(pathSystemsFinset V m a b)) (i : Fin n) : Finset V :=
      (liftPath (L.1 i) ((mem_pathSystemsFinset.mp L.2).1 i).2.2.2.1).toFinset
    let memRest (L : ↥(pathSystemsFinset V m a b)) (x : V) : Prop :=
      x.1 ∈ V \ pathSysVerts L.1
    let liftRest {L : ↥(pathSystemsFinset V m a b)} (τ : Equiv.Perm ↥(V \ pathSysVerts L.1)) :
        Equiv.Perm {x : V // memRest L x} :=
      { toFun := fun x => ⟨⟨(τ ⟨x.1.1, x.2⟩).1, Finset.sdiff_subset (τ ⟨x.1.1, x.2⟩).2⟩,
          (τ ⟨x.1.1, x.2⟩).2⟩
        invFun := fun x => ⟨⟨(τ.symm ⟨x.1.1, x.2⟩).1, Finset.sdiff_subset (τ.symm ⟨x.1.1, x.2⟩).2⟩,
          (τ.symm ⟨x.1.1, x.2⟩).2⟩
        left_inv := fun x => by apply Subtype.ext; apply Subtype.ext; simp
        right_inv := fun x => by apply Subtype.ext; apply Subtype.ext; simp }
    let φ : SigmaType → Equiv.Perm V := fun ⟨L, τ⟩ =>
      (List.ofFn (cycOf L)).prod * Equiv.Perm.ofSubtype (liftRest τ)
    -- Basic properties of liftPath for L ∈ pathSystemsFinset
    have hsupp_mem : ∀ (L : ↥(pathSystemsFinset V m a b)) (i : Fin n) (x : V),
        x ∈ suppOf L i ↔ x.1 ∈ L.1 i := by
      intro L i x
      simp only [suppOf, List.mem_toFinset, mem_liftPath_iff]
    have hsupp_disj : ∀ (L : ↥(pathSystemsFinset V m a b)) (i j : Fin n),
        i ≠ j → Disjoint (suppOf L i) (suppOf L j) := by
      intro L i j hij
      rw [Finset.disjoint_left]
      intro x hxi hxj
      rw [hsupp_mem] at hxi hxj
      exact Finset.disjoint_left.mp ((mem_pathSystemsFinset.mp L.2).2 i j hij)
        (List.mem_toFinset.mpr hxi) (List.mem_toFinset.mpr hxj)
    have hmemRest_iff : ∀ (L : ↥(pathSystemsFinset V m a b)) (x : V),
        memRest L x ↔ ∀ i : Fin n, x ∉ suppOf L i := by
      intro L x
      simp only [memRest, Finset.mem_sdiff, x.2, true_and, pathSysVerts, Finset.mem_biUnion,
        Finset.mem_univ, true_and, List.mem_toFinset, not_exists, hsupp_mem]
    have hφ_on_path : ∀ (L : ↥(pathSystemsFinset V m a b))
        (τ : Equiv.Perm ↥(V \ pathSysVerts L.1)) (i : Fin n) (x : V),
        x ∈ suppOf L i → φ ⟨L, τ⟩ x = cycOf L i x := by
      intro L τ i x hxi
      dsimp only [φ]
      rw [Equiv.Perm.mul_apply]
      have hnot_rest : ¬ memRest L x := by
        rw [hmemRest_iff]; push Not; exact ⟨i, hxi⟩
      rw [Equiv.Perm.ofSubtype_apply_of_not_mem (liftRest τ) hnot_rest]
      exact ofFn_prod_perm_apply_mem (cycOf L) (suppOf L)
        (fun j y hy => List.formPerm_apply_of_notMem (by simpa [suppOf] using hy))
        (fun j y hy => List.mem_toFinset.mpr (List.formPerm_apply_mem_of_mem (List.mem_toFinset.mp hy)))
        (hsupp_disj L) i x hxi
    have hφ_on_rest : ∀ (L : ↥(pathSystemsFinset V m a b))
        (τ : Equiv.Perm ↥(V \ pathSysVerts L.1)) (x : V) (hx : memRest L x),
        φ ⟨L, τ⟩ x = ⟨(τ ⟨x.1, hx⟩).1, Finset.sdiff_subset (τ ⟨x.1, hx⟩).2⟩ := by
      intro L τ x hx
      dsimp only [φ]
      rw [Equiv.Perm.mul_apply, Equiv.Perm.ofSubtype_apply_of_mem (liftRest τ) hx]
      let y : V := (liftRest τ ⟨x, hx⟩).1
      have hy_rest : memRest L y := (liftRest τ ⟨x, hx⟩).2
      have hy_not : ∀ i : Fin n, y ∉ suppOf L i := (hmemRest_iff L y).mp hy_rest
      change (List.ofFn (cycOf L)).prod y = y
      refine list_prod_perm_apply_of_notMem _ y ?_
      intro p hp
      rw [List.mem_ofFn] at hp
      rcases hp with ⟨i, rfl⟩
      exact List.formPerm_apply_of_notMem (by simpa [suppOf] using hy_not i)
    -- Iteration of φ ⟨L, τ⟩ along path i recovers L.1 i
    have hpath_iter : ∀ (L : ↥(pathSystemsFinset V m a b))
        (τ : Equiv.Perm ↥(V \ pathSysVerts L.1)) (i : Fin n),
        let l := liftPath (L.1 i) ((mem_pathSystemsFinset.mp L.2).1 i).2.2.2.1
        1 < l.length ∧
        l[0]'(by
          obtain ⟨h0, _⟩ := getElem_zero_of_head? ((mem_pathSystemsFinset.mp L.2).1 i).2.1
          rwa [liftPath_length]) = u i ∧
        l[l.length - 1]'(by
          obtain ⟨h0, _⟩ := getElem_zero_of_head? ((mem_pathSystemsFinset.mp L.2).1 i).2.1
          rw [liftPath_length]; exact Nat.sub_lt h0 Nat.zero_lt_one) = w i ∧
        (∀ (s : ℕ) (hs : s < l.length),
          ((φ ⟨L, τ⟩ : V → V)^[s]) (u i) = l[s]) ∧
        (∀ (s : ℕ) (hs : s + 1 < l.length), l[s] ∉ Set.range w) := by
      intro L τ i l
      have hLi := (mem_pathSystemsFinset.mp L.2).1 i
      rcases hLi with ⟨hnod, hhead, hlast, hPV, _⟩
      obtain ⟨hPpos, hP0⟩ := getElem_zero_of_head? hhead
      obtain ⟨_, hPlast_eq⟩ := getElem_last_of_getLast? hlast
      have hl_pos : 0 < l.length := by rwa [liftPath_length]
      have hl_nod : l.Nodup := liftPath_nodup hnod hPV
      have hl0 : l[0]'hl_pos = u i := by
        apply Subtype.ext
        rw [liftPath_getElem_val (L.1 i) hPV 0 hl_pos, hP0]
      have hllast : l[l.length - 1]'(Nat.sub_lt hl_pos Nat.zero_lt_one) = w i := by
        apply Subtype.ext
        have hidx_eq : l.length - 1 = (L.1 i).length - 1 := by simp [l, liftPath_length]
        have hval := liftPath_getElem_val (L.1 i) hPV (l.length - 1)
          (Nat.sub_lt hl_pos Nat.zero_lt_one)
        change ((liftPath (L.1 i) hPV)[l.length - 1]'(Nat.sub_lt hl_pos Nat.zero_lt_one)).1 =
          (m - 1, b i)
        rw [hval]
        have h1 : (L.1 i)[l.length - 1]'(by rw [← liftPath_length (L.1 i) hPV]; exact Nat.sub_lt hl_pos Nat.zero_lt_one) =
            (L.1 i)[(L.1 i).length - 1]'(Nat.sub_lt hPpos Nat.zero_lt_one) := by
          congr 1
        rw [h1, hPlast_eq]
      have hlen_gt1 : 1 < l.length := by
        by_contra hle
        have h1 : l.length = 1 := by omega
        have heq : l[0]'hl_pos = l[l.length - 1]'(Nat.sub_lt hl_pos Nat.zero_lt_one) := by
          congr 1; omega
        rw [hl0, hllast] at heq
        exact huw_ne i i heq
      have hiter : ∀ (s : ℕ) (hs : s < l.length), ((φ ⟨L, τ⟩ : V → V)^[s]) (u i) = l[s] := by
        intro s
        induction s with
        | zero => intro _; simpa using hl0.symm
        | succ s ih =>
          intro hs
          rw [Function.iterate_succ_apply', ih (Nat.lt_of_succ_lt hs)]
          have hmem_s : l[s]'(Nat.lt_of_succ_lt hs) ∈ suppOf L i :=
            List.mem_toFinset.mpr (List.getElem_mem _)
          rw [hφ_on_path L τ i _ hmem_s]
          exact List.formPerm_apply_lt_getElem l hl_nod s hs
      have hnot_w : ∀ (s : ℕ) (hs : s + 1 < l.length), l[s] ∉ Set.range w := by
        intro s hs ⟨j, hj⟩
        by_cases hij : j = i
        · subst hij
          rw [← hllast] at hj
          have hidx : l.length - 1 = s := (hl_nod.getElem_inj_iff.mp hj)
          omega
        · have h1 : w j ∈ suppOf L i := by
            rw [hj]; exact List.mem_toFinset.mpr (List.getElem_mem _)
          have h2 : w j ∈ suppOf L j := by
            rw [hsupp_mem]
            obtain ⟨hpos_j, hlast_j⟩ := getElem_last_of_getLast? ((mem_pathSystemsFinset.mp L.2).1 j).2.2.1
            change (m - 1, b j) ∈ L.1 j
            rw [← hlast_j]
            exact List.getElem_mem _
          exact Finset.disjoint_left.mp (hsupp_disj L i j (Ne.symm hij)) h1 h2
      exact ⟨hlen_gt1, hl0, hllast, hiter, hnot_w⟩
    -- Injectivity of φ
    have hφ_inj : Function.Injective φ := by
      rintro ⟨L₁, τ₁⟩ ⟨L₂, τ₂⟩ hφeq
      have hL_eq : L₁ = L₂ := by
        apply Subtype.ext
        ext1 i
        let l₁ := liftPath (L₁.1 i) ((mem_pathSystemsFinset.mp L₁.2).1 i).2.2.2.1
        let l₂ := liftPath (L₂.1 i) ((mem_pathSystemsFinset.mp L₂.2).1 i).2.2.2.1
        rcases hpath_iter L₁ τ₁ i with ⟨hlen1, _, hlast1, hiter1, hnotw1⟩
        rcases hpath_iter L₂ τ₂ i with ⟨hlen2, _, hlast2, hiter2, hnotw2⟩
        have hl1_def : (liftPath (L₁.1 i) ((mem_pathSystemsFinset.mp L₁.2).1 i).2.2.2.1).length = l₁.length := rfl
        have hl2_def : (liftPath (L₂.1 i) ((mem_pathSystemsFinset.mp L₂.2).1 i).2.2.2.1).length = l₂.length := rfl
        have hlen_eq : l₁.length = l₂.length := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hhit1 : ((φ ⟨L₁, τ₁⟩ : V → V)^[l₁.length - 1]) (u i) ∈ Set.range w := by
              rw [hiter1 (l₁.length - 1) (by omega), hlast1]; exact ⟨i, rfl⟩
            rw [hφeq, hiter2 (l₁.length - 1) (by omega)] at hhit1
            exact hnotw2 (l₁.length - 1) (by omega) hhit1
          · have hhit2 : ((φ ⟨L₂, τ₂⟩ : V → V)^[l₂.length - 1]) (u i) ∈ Set.range w := by
              rw [hiter2 (l₂.length - 1) (by omega), hlast2]; exact ⟨i, rfl⟩
            rw [← hφeq, hiter1 (l₂.length - 1) (by omega)] at hhit2
            exact hnotw1 (l₂.length - 1) (by omega) hhit2
        have hl_eq : l₁ = l₂ := List.ext_getElem hlen_eq fun s hs1 hs2 => by
          rw [← hiter1 s hs1, ← hiter2 s hs2, hφeq]
        rw [← liftPath_map_val (L₁.1 i) ((mem_pathSystemsFinset.mp L₁.2).1 i).2.2.2.1,
            ← liftPath_map_val (L₂.1 i) ((mem_pathSystemsFinset.mp L₂.2).1 i).2.2.2.1]
        exact congr_arg (List.map Subtype.val) hl_eq
      subst hL_eq
      congr 1
      ext1 y
      apply Subtype.ext
      have hy_rest : memRest L₁ ⟨y.1, Finset.sdiff_subset y.2⟩ := y.2
      have h1 := hφ_on_rest L₁ τ₁ ⟨y.1, Finset.sdiff_subset y.2⟩ hy_rest
      have h2 := hφ_on_rest L₁ τ₂ ⟨y.1, Finset.sdiff_subset y.2⟩ hy_rest
      rw [hφeq] at h1
      simpa using Subtype.mk.inj (h1.symm.trans h2)
    -- Term equality: sign(φ(L, τ)) * ∏_x N(x, φ(L, τ)(x)) = sign(τ) * ∏_y M_{V \ W}(y, τ y)
    have hφ_term : ∀ p : SigmaType,
        (Equiv.Perm.sign (φ p) : ℝ) * (∏ x : V, N x (φ p x)) =
        (Equiv.Perm.sign p.2 : ℝ) *
          ∏ y : ↥(V \ pathSysVerts p.1.1), (latticeOp (V \ pathSysVerts p.1.1) d) y (p.2 y) := by
      rintro ⟨L, τ⟩
      -- Sign computation
      have hsign_rest : Equiv.Perm.sign (Equiv.Perm.ofSubtype (liftRest τ)) = Equiv.Perm.sign τ := by
        rw [Equiv.Perm.sign_ofSubtype]
        let eSub : {x : V // memRest L x} ≃ ↥(V \ pathSysVerts L.1) :=
          { toFun := fun x => ⟨x.1.1, x.2⟩
            invFun := fun y => ⟨⟨y.1, Finset.sdiff_subset y.2⟩, y.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        have hperm_conj : liftRest τ = eSub.symm.permCongr τ := by
          ext1 x; apply Subtype.ext; apply Subtype.ext; rfl
        rw [hperm_conj, Equiv.Perm.sign_permCongr eSub.symm τ]
      have hsign_φ : Equiv.Perm.sign (φ ⟨L, τ⟩) =
          (∏ i : Fin n, (-1 : ℤˣ) ^ ((L.1 i).length - 1)) * Equiv.Perm.sign τ := by
        dsimp only [φ]
        rw [map_mul, hsign_rest, map_list_prod, List.map_ofFn, List.prod_ofFn]
        congr 1
        refine Finset.prod_congr rfl fun i _ => ?_
        obtain ⟨hlen, _, _, _, _⟩ := hpath_iter L τ i
        dsimp only [Function.comp_apply, cycOf]
        rw [sign_formPerm_of_nodup
          (liftPath_nodup ((mem_pathSystemsFinset.mp L.2).1 i).1
            ((mem_pathSystemsFinset.mp L.2).1 i).2.2.2.1)
          (by omega), liftPath_length]
      -- Product computation by partitioning V into (⋃ i, suppOf L i) and {x | memRest L x}
      let pathUnion : Finset V := Finset.univ.biUnion (suppOf L)
      let restSet : Finset V := Finset.univ.filter (fun x => memRest L x)
      have hdisj_PR : Disjoint pathUnion restSet := by
        rw [Finset.disjoint_left]
        intro x hxP hxR
        rw [Finset.mem_biUnion] at hxP
        rcases hxP with ⟨i, _, hxi⟩
        rw [Finset.mem_filter, hmemRest_iff] at hxR
        exact hxR.2 i hxi
      have hunion_PR : pathUnion ∪ restSet = Finset.univ := by
        ext x
        simp only [Finset.mem_union, Finset.mem_univ, iff_true, pathUnion, restSet,
          Finset.mem_biUnion, true_and, Finset.mem_filter, hmemRest_iff]
        tauto
      have hprod_split : (∏ x : V, N x (φ ⟨L, τ⟩ x)) =
          (∏ x ∈ pathUnion, N x (φ ⟨L, τ⟩ x)) * (∏ x ∈ restSet, N x (φ ⟨L, τ⟩ x)) := by
        rw [← Finset.prod_union hdisj_PR, hunion_PR]
      have hprod_paths : (∏ x ∈ pathUnion, N x (φ ⟨L, τ⟩ x)) =
          ∏ i : Fin n, (-1 : ℝ) ^ ((L.1 i).length - 1) := by
        rw [Finset.prod_biUnion (fun i _ j _ hij => hsupp_disj L i j hij)]
        refine Finset.prod_congr rfl fun i _ => ?_
        obtain ⟨hlen, hl0, hllast, _, _⟩ := hpath_iter L τ i
        set l := liftPath (L.1 i) ((mem_pathSystemsFinset.mp L.2).1 i).2.2.2.1
        have hl_nod : l.Nodup := liftPath_nodup ((mem_pathSystemsFinset.mp L.2).1 i).1
          ((mem_pathSystemsFinset.mp L.2).1 i).2.2.2.1
        have htoFinset_prod : (∏ x ∈ l.toFinset, N x (φ ⟨L, τ⟩ x)) =
            (l.map fun x => N x (φ ⟨L, τ⟩ x)).prod := by
          rw [List.prod_toFinset _ hl_nod]
        change (∏ x ∈ l.toFinset, N x (φ ⟨L, τ⟩ x)) = _
        rw [htoFinset_prod]
        have hmap_idx : l.map (fun x => N x (φ ⟨L, τ⟩ x)) =
            List.ofFn (fun idx : Fin l.length => N l[idx.1] (φ ⟨L, τ⟩ l[idx.1])) := by
          refine List.ext_getElem (by simp) fun s hs1 hs2 => ?_
          simp
        rw [hmap_idx, List.prod_ofFn]
        -- For idx < l.length - 1, factor is -1; for idx = l.length - 1, factor is 1
        let lastIdx : Fin l.length := ⟨l.length - 1, by omega⟩
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ lastIdx)]
        have hlast_val : N l[lastIdx.1] (φ ⟨L, τ⟩ l[lastIdx.1]) = 1 := by
          have hmem_last : l[lastIdx.1] ∈ suppOf L i := List.mem_toFinset.mpr (List.getElem_mem _)
          rw [hφ_on_path L τ i _ hmem_last]
          have hform_last : l.formPerm l[lastIdx.1] = u i := by
            have h0_pos : 0 < l.length := by omega
            have h1 := formPerm_apply_last_getElem l h0_pos
            have hl0' : l[0]'h0_pos = u i := hl0
            dsimp only [lastIdx]
            rw [h1, hl0']
          change N l[lastIdx.1] (l.formPerm l[lastIdx.1]) = 1
          rw [hform_last, hllast, hNu (w i) i]
          simp
        have herase_val : ∏ idx ∈ Finset.univ.erase lastIdx, N l[idx.1] (φ ⟨L, τ⟩ l[idx.1]) =
            (-1 : ℝ) ^ ((L.1 i).length - 1) := by
          have hconst : ∀ idx ∈ Finset.univ.erase lastIdx, N l[idx.1] (φ ⟨L, τ⟩ l[idx.1]) = -1 := by
            intro idx hidx
            rw [Finset.mem_erase] at hidx
            have hlt : idx.1 + 1 < l.length := by
              have : idx.1 ≠ l.length - 1 := fun h => hidx.1 (Fin.ext h)
              omega
            have hmem_idx : l[idx.1] ∈ suppOf L i := List.mem_toFinset.mpr (List.getElem_mem _)
            rw [hφ_on_path L τ i _ hmem_idx]
            change N l[idx.1] (l.formPerm l[idx.1]) = -1
            rw [List.formPerm_apply_lt_getElem l hl_nod idx.1 hlt]
            have hnot_u : ¬ ∃ j : Fin n, u j = l[idx.1 + 1] := by
              rintro ⟨j, hj⟩
              by_cases hij : j = i
              · subst hij
                rw [← hl0] at hj
                have := hl_nod.getElem_inj_iff.mp hj
                omega
              · have h1 : u j ∈ suppOf L i := by
                  rw [hj]; exact List.mem_toFinset.mpr (List.getElem_mem _)
                have h2 : u j ∈ suppOf L j := by
                  obtain ⟨_, hl0_j, _, _, _⟩ := hpath_iter L τ j
                  rw [← hl0_j]; exact List.mem_toFinset.mpr (List.getElem_mem _)
                exact Finset.disjoint_left.mp (hsupp_disj L i j (Ne.symm hij)) h1 h2
            rw [hNnot _ _ hnot_u]
            have hne_step : l[idx.1] ≠ l[idx.1 + 1] := by
              intro h; have := hl_nod.getElem_inj_iff.mp h; omega
            have hadj_step : gridAdj (l[idx.1]).1 (l[idx.1 + 1]).1 := by
              have hchain := ((mem_pathSystemsFinset.mp L.2).1 i).2.2.2.2
              have h1 := liftPath_getElem_val (L.1 i)
                ((mem_pathSystemsFinset.mp L.2).1 i).2.2.2.1 idx.1 idx.2
              have h2 := liftPath_getElem_val (L.1 i)
                ((mem_pathSystemsFinset.mp L.2).1 i).2.2.2.1 (idx.1 + 1) hlt
              change gridAdj ((liftPath (L.1 i) _)[idx.1]).1 ((liftPath (L.1 i) _)[idx.1 + 1]).1
              rw [h1, h2]
              exact (isChain_iff_getElem_local.mp hchain) idx.1
                (by rw [← liftPath_length (L.1 i) ((mem_pathSystemsFinset.mp L.2).1 i).2.2.2.1]; exact hlt)
            simp only [M, latticeOp, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
              hne_step, ↓reduceIte, smul_zero, zero_sub, gridAdjMatrix, Matrix.of_apply,
              hadj_step]
          rw [Finset.prod_congr rfl hconst, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, Fintype.card_fin, liftPath_length]
        rw [hlast_val, one_mul, herase_val]
      have hprod_rest : (∏ x ∈ restSet, N x (φ ⟨L, τ⟩ x)) =
          ∏ y : ↥(V \ pathSysVerts L.1), (latticeOp (V \ pathSysVerts L.1) d) y (τ y) := by
        refine Finset.prod_bij
          (fun (x : V) (hx : x ∈ restSet) => (⟨x.1, (Finset.mem_filter.mp hx).2⟩ : ↥(V \ pathSysVerts L.1)))
          (fun _ _ => Finset.mem_univ _)
          (fun x₁ _ x₂ _ h => Subtype.ext (Subtype.mk.inj h))
          (fun y _ => ⟨⟨y.1, Finset.sdiff_subset y.2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩, rfl⟩)
          (fun x hx => ?_)
        have hx_rest : memRest L x := (Finset.mem_filter.mp hx).2
        rw [hφ_on_rest L τ x hx_rest]
        let z : V := ⟨(τ ⟨x.1, hx_rest⟩).1, Finset.sdiff_subset (τ ⟨x.1, hx_rest⟩).2⟩
        have hz_not_u : ¬ ∃ j : Fin n, u j = z := by
          rintro ⟨j, hj⟩
          have hz_rest : memRest L z := (τ ⟨x.1, hx_rest⟩).2
          have hu_mem : u j ∈ suppOf L j := by
            obtain ⟨_, hl0_j, _, _, _⟩ := hpath_iter L τ j
            rw [← hl0_j]; exact List.mem_toFinset.mpr (List.getElem_mem _)
          rw [← hj] at hz_rest
          exact ((hmemRest_iff L (u j)).mp hz_rest) j hu_mem
        change N x z = _
        rw [hNnot x z hz_not_u]
        simp only [M, latticeOp, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
          gridAdjMatrix, Matrix.of_apply]
        congr 1
        split_ifs with h1 h2 h2
        · rfl
        · exfalso; exact h2 (Subtype.ext (Subtype.mk.inj h1))
        · exfalso; exact h1 (Subtype.ext (Subtype.mk.inj h2))
        · rfl
      -- Combine sign and product
      have hcast_sign : ∀ (s : ℤˣ), ((s : ℤ) : ℝ) = (Int.castRingHom ℝ) (s : ℤ) := fun _ => rfl
      have hunits_cast : (Equiv.Perm.sign (φ ⟨L, τ⟩) : ℝ) =
          (∏ i : Fin n, (-1 : ℝ) ^ ((L.1 i).length - 1)) * (Equiv.Perm.sign τ : ℝ) := by
        have h1 : ((Equiv.Perm.sign (φ ⟨L, τ⟩) : ℤ) : ℝ) =
            ((((∏ i : Fin n, (-1 : ℤˣ) ^ ((L.1 i).length - 1)) * Equiv.Perm.sign τ : ℤˣ) : ℤ) : ℝ) := by
          rw [hsign_φ]
        rw [Units.val_mul, Int.cast_mul] at h1
        rw [h1]
        congr 1
        have h2 : ∀ s : Finset (Fin n),
            ((((∏ i ∈ s, (-1 : ℤˣ) ^ ((L.1 i).length - 1) : ℤˣ) : ℤ) : ℝ)) =
            ∏ i ∈ s, (-1 : ℝ) ^ ((L.1 i).length - 1) := by
          intro s
          induction s using Finset.cons_induction with
          | empty => simp
          | cons a s ha ih =>
            rw [Finset.prod_cons, Finset.prod_cons, Units.val_mul, Int.cast_mul, ih]
            congr 1
            generalize (L.1 a).length - 1 = m_len
            induction m_len with
            | zero => simp
            | succ k ihk => rw [pow_succ, pow_succ, Units.val_mul, Int.cast_mul, ihk]; simp
        exact h2 Finset.univ
      rw [hunits_cast, hprod_split, hprod_paths, hprod_rest]
      have hsq_one : (∏ i : Fin n, (-1 : ℝ) ^ ((L.1 i).length - 1)) *
          (∏ i : Fin n, (-1 : ℝ) ^ ((L.1 i).length - 1)) = 1 := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_eq_one fun i _ => ?_
        rw [← mul_pow]
        norm_num
      calc ((∏ i : Fin n, (-1 : ℝ) ^ ((L.1 i).length - 1)) * (Equiv.Perm.sign τ : ℝ)) *
            ((∏ i : Fin n, (-1 : ℝ) ^ ((L.1 i).length - 1)) *
              ∏ y : ↥(V \ pathSysVerts L.1), (latticeOp (V \ pathSysVerts L.1) d) y (τ y))
          = ((∏ i : Fin n, (-1 : ℝ) ^ ((L.1 i).length - 1)) *
              (∏ i : Fin n, (-1 : ℝ) ^ ((L.1 i).length - 1))) *
            ((Equiv.Perm.sign τ : ℝ) *
              ∏ y : ↥(V \ pathSysVerts L.1), (latticeOp (V \ pathSysVerts L.1) d) y (τ y)) := by
            ring
        _ = (Equiv.Perm.sign τ : ℝ) *
              ∏ y : ↥(V \ pathSysVerts L.1), (latticeOp (V \ pathSysVerts L.1) d) y (τ y) := by
            rw [hsq_one, one_mul]
    -- Every σ with nonzero product is in the range of φ
    have hφ_surj_nonzero : ∀ σ : Equiv.Perm V,
        (∏ x : V, N x (σ x)) ≠ 0 → ∃ p : SigmaType, φ p = σ := by
      intro σ hprod_ne
      have hfactor_ne : ∀ x : V, N x (σ x) ≠ 0 := fun x hx0 =>
        hprod_ne (Finset.prod_eq_zero (Finset.mem_univ x) hx0)
      have hσw : ∀ j : Fin n, σ (w j) = u j := by
        intro j
        let x := σ.symm (u j)
        have hx : N x (σ x) ≠ 0 := hfactor_ne x
        have hσx : σ x = u j := σ.apply_symm_apply (u j)
        rw [hσx, hNu x j] at hx
        by_cases hxw : x = w j
        · rw [← hxw, hσx]
        · simp [hxw] at hx
      have hσM : ∀ x : V, x ∉ Set.range w → M x (σ x) ≠ 0 := by
        intro x hxw
        have hnot_u : ¬ ∃ j : Fin n, u j = σ x := by
          rintro ⟨j, hj⟩
          rw [← hσw j] at hj
          exact hxw ⟨j, σ.injective hj⟩
        have h := hfactor_ne x
        rwa [hNnot x (σ x) hnot_u] at h
      -- Orbit of u i under σ hits Set.range w
      have hex_hit : ∀ i : Fin n, ∃ k : ℕ, ((σ : V → V)^[k]) (u i) ∈ Set.range w := by
        intro i
        obtain ⟨s₁, s₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
          (fun s : Fin (Fintype.card V + 1) => ((σ : V → V)^[s.1]) (u i)) (by simp)
        wlog hlt : s₁.1 < s₂.1 generalizing s₁ s₂
        · exact this s₂ s₁ hne.symm heq.symm
            (lt_of_le_of_ne (Nat.not_lt.mp hlt) (Fin.val_ne_of_ne hne.symm))
        have hcancel : ∀ (m a b : ℕ), ((σ : V → V)^[m + a]) (u i) = ((σ : V → V)^[m + b]) (u i) →
            ((σ : V → V)^[a]) (u i) = ((σ : V → V)^[b]) (u i) := by
          intro m
          induction m with
          | zero => simp
          | succ m ih =>
            intro a b h
            simp only [Nat.succ_add, Function.iterate_succ_apply'] at h
            exact ih a b (σ.injective h)
        have hd_pos : 1 ≤ s₂.1 - s₁.1 := by omega
        have hloop : u i = ((σ : V → V)^[s₂.1 - s₁.1]) (u i) := by
          have h1 : s₁.1 + 0 = s₁.1 := Nat.add_zero _
          have h2 : s₁.1 + (s₂.1 - s₁.1) = s₂.1 := Nat.add_sub_of_le hlt.le
          have heq' : ((σ : V → V)^[s₁.1 + 0]) (u i) = ((σ : V → V)^[s₁.1 + (s₂.1 - s₁.1)]) (u i) := by
            rwa [h1, h2]
          simpa using hcancel s₁.1 0 (s₂.1 - s₁.1) heq'
        refine ⟨s₂.1 - s₁.1 - 1, i, ?_⟩
        apply σ.injective
        rw [hσw i, ← Function.iterate_succ_apply' (σ : V → V)]
        simp only [Nat.succ_eq_add_one, Nat.sub_add_cancel hd_pos]
        exact hloop
      let r : Fin n → ℕ := fun i => Nat.find (hex_hit i)
      have hr_spec : ∀ i : Fin n, ((σ : V → V)^[r i]) (u i) ∈ Set.range w :=
        fun i => Nat.find_spec (hex_hit i)
      have hr_min : ∀ (i : Fin n) (s : ℕ), s < r i → ((σ : V → V)^[s]) (u i) ∉ Set.range w :=
        fun i s hs => Nat.find_min (hex_hit i) hs
      let permF : Fin n → Fin n := fun i => Classical.choose (hr_spec i)
      have hπ_eq : ∀ i : Fin n, w (permF i) = ((σ : V → V)^[r i]) (u i) :=
        fun i => Classical.choose_spec (hr_spec i)
      let pathV : Fin n → List V := fun i =>
        (List.range (r i + 1)).map (fun s => ((σ : V → V)^[s]) (u i))
      -- Nodup & pairwise disjointness of pathV
      have hiter_inj : ∀ (i j : Fin n) (s₁ s₂ : ℕ),
          s₁ ≤ r i → s₂ ≤ r j →
          ((σ : V → V)^[s₁]) (u i) = ((σ : V → V)^[s₂]) (u j) →
          i = j ∧ s₁ = s₂ := by
        intro i j s₁ s₂ hs₁ hs₂ heq
        have hcancel : ∀ (m a b : ℕ), ((σ : V → V)^[m + a]) (u i) = ((σ : V → V)^[m + b]) (u j) →
            ((σ : V → V)^[a]) (u i) = ((σ : V → V)^[b]) (u j) := by
          intro m
          induction m with
          | zero => simp
          | succ m ih =>
            intro a b h
            simp only [Nat.succ_add, Function.iterate_succ_apply'] at h
            exact ih a b (σ.injective h)
        rcases lt_trichotomy s₁ s₂ with hlt | rfl | hgt
        · have h1 : u i = ((σ : V → V)^[s₂ - s₁]) (u j) := by
            have heq' : ((σ : V → V)^[s₁ + 0]) (u i) = ((σ : V → V)^[s₁ + (s₂ - s₁)]) (u j) := by
              simpa [Nat.add_sub_of_le hlt.le] using heq
            simpa using hcancel s₁ 0 (s₂ - s₁) heq'
          have hpos : 1 ≤ s₂ - s₁ := by omega
          have hw_eq : w i = ((σ : V → V)^[s₂ - s₁ - 1]) (u j) := by
            apply σ.injective
            rw [hσw i, h1, ← Function.iterate_succ_apply' (σ : V → V)]
            simp only [Nat.succ_eq_add_one, Nat.sub_add_cancel hpos]
          exact absurd ⟨i, hw_eq⟩ (hr_min j (s₂ - s₁ - 1) (by omega))
        · have h1 : u i = u j := by
            have heq' : ((σ : V → V)^[s₁ + 0]) (u i) = ((σ : V → V)^[s₁ + 0]) (u j) := by
              simpa using heq
            simpa using hcancel s₁ 0 0 heq'
          exact ⟨hu_inj h1, rfl⟩
        · have h1 : ((σ : V → V)^[s₁ - s₂]) (u i) = u j := by
            have heq' : ((σ : V → V)^[s₂ + (s₁ - s₂)]) (u i) = ((σ : V → V)^[s₂ + 0]) (u j) := by
              simpa [Nat.add_sub_of_le hgt.le] using heq
            simpa using hcancel s₂ (s₁ - s₂) 0 heq'
          have hpos : 1 ≤ s₁ - s₂ := by omega
          have hw_eq : w j = ((σ : V → V)^[s₁ - s₂ - 1]) (u i) := by
            apply σ.injective
            rw [hσw j, ← h1, ← Function.iterate_succ_apply' (σ : V → V)]
            simp only [Nat.succ_eq_add_one, Nat.sub_add_cancel hpos]
          exact absurd ⟨j, hw_eq⟩ (hr_min i (s₁ - s₂ - 1) (by omega))
      have hpathV_nodup : ∀ i : Fin n, (pathV i).Nodup := by
        intro i
        rw [List.nodup_iff_injective_getElem]
        intro idx₁ idx₂ hab
        have h1 : idx₁.1 < r i + 1 := by simpa [pathV] using idx₁.2
        have h2 : idx₂.1 < r i + 1 := by simpa [pathV] using idx₂.2
        simp only [pathV, List.getElem_map, List.getElem_range] at hab
        exact Fin.ext (hiter_inj i i idx₁.1 idx₂.1 (by omega) (by omega) hab).2
      have hpathV_disj : ∀ i j : Fin n, i ≠ j →
          Disjoint ((pathV i).map Subtype.val).toFinset ((pathV j).map Subtype.val).toFinset := by
        intro i j hij
        rw [Finset.disjoint_left]
        intro v hvi hvj
        rw [List.mem_toFinset, List.mem_map] at hvi hvj
        rcases hvi with ⟨xi, hxi, rfl⟩
        rcases hvj with ⟨xj, hxj, hval⟩
        have hxeq : xi = xj := Subtype.ext hval.symm
        subst hxeq
        simp only [pathV, List.mem_map, List.mem_range] at hxi hxj
        rcases hxi with ⟨s₁, hs₁, heq₁⟩
        rcases hxj with ⟨s₂, hs₂, heq₂⟩
        exact hij (hiter_inj i j s₁ s₂ (by omega) (by omega) (heq₁.trans heq₂.symm)).1
      have hpath_simple : ∀ i : Fin n,
          IsSimpleGridPath V (1, a i) (m - 1, b (permF i)) ((pathV i).map Subtype.val) := by
        intro i
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · exact (hpathV_nodup i).map Subtype.val_injective
        · simp [pathV, List.range_succ_eq_map, u]
        · have hne : (pathV i).map Subtype.val ≠ [] := by simp [pathV]
          rw [List.getLast?_eq_some_getLast hne, Option.some.injEq, List.getLast_eq_getElem]
          simp only [pathV, List.length_map, List.length_range, Nat.add_sub_cancel,
            List.getElem_map, List.getElem_range, ← hπ_eq i, w]
        · intro v hv
          rw [List.mem_map] at hv
          rcases hv with ⟨x, _, rfl⟩
          exact x.2
        · rw [isChain_iff_getElem_local]
          intro s hs
          simp only [pathV, List.length_map, List.length_range] at hs
          have hs_lt : s < r i := by omega
          simp only [pathV, List.getElem_map, List.getElem_range]
          let x := ((σ : V → V)^[s]) (u i)
          have hnext : ((σ : V → V)^[s + 1]) (u i) = σ x := Function.iterate_succ_apply' _ s (u i)
          change gridAdj x.1 (((σ : V → V)^[s + 1]) (u i)).1
          rw [hnext]
          have hx_not_w : x ∉ Set.range w := hr_min i s hs_lt
          have hMx_ne : M x (σ x) ≠ 0 := hσM x hx_not_w
          have hx_ne : x ≠ σ x := by
            intro hfix
            have hstay : ∀ k : ℕ, ((σ : V → V)^[s + k]) (u i) = x := by
              intro k
              induction k with
              | zero => rfl
              | succ k ih =>
                rw [Nat.add_succ, Function.iterate_succ_apply', ih]
                exact hfix.symm
            have hhit : ((σ : V → V)^[r i]) (u i) = x := by
              simpa [Nat.add_sub_of_le hs_lt.le] using hstay (r i - s)
            rw [← hhit] at hx_not_w
            exact hx_not_w (hr_spec i)
          simp only [M, latticeOp, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
            hx_ne, ↓reduceIte, smul_zero, zero_sub, gridAdjMatrix, Matrix.of_apply, neg_ne_zero] at hMx_ne
          by_contra hnot_adj
          simp [hnot_adj] at hMx_ne
      -- Planar non-crossing forces permF = id!
      have hπ_inj : Function.Injective permF := by
        intro i j hij
        have heq : ((σ : V → V)^[r i]) (u i) = ((σ : V → V)^[r j]) (u j) := by
          rw [← hπ_eq i, ← hπ_eq j, hij]
        exact (hiter_inj i j (r i) (r j) le_rfl le_rfl heq).1
      have hπ_id : ∀ i : Fin n, permF i = i := by
        refine strictMono_bijective_fin_id permF hπ_inj fun i j hij => ?_
        by_contra hgt
        push Not at hgt
        exact planar_paths_not_disjoint_of_inversion hm hV
          (ha hij) (hb hgt) (hpath_simple i) (hpath_simple j) (hpathV_disj i j hij.ne)
      -- Assemble L ∈ pathSystemsFinset V m a b
      let Lfun : Fin n → List GridVertex := fun i => (pathV i).map Subtype.val
      have hL_mem : Lfun ∈ pathSystemsFinset V m a b := by
        rw [mem_pathSystemsFinset]
        refine ⟨fun i => ?_, hpathV_disj⟩
        have h := hpath_simple i
        rwa [hπ_id i] at h
      let Lsub : ↥(pathSystemsFinset V m a b) := ⟨Lfun, hL_mem⟩
      -- Show σ maps pathSysVerts Lfun onto itself, hence restricts to V \ pathSysVerts Lfun
      have hlift_eq_pathV : ∀ i : Fin n,
          liftPath (Lsub.1 i) ((mem_pathSystemsFinset.mp Lsub.2).1 i).2.2.2.1 = pathV i := by
        intro i
        refine List.ext_getElem (by simp [liftPath_length, Lsub, Lfun]) fun s hs1 hs2 => ?_
        apply Subtype.ext
        rw [liftPath_getElem_val (Lsub.1 i) ((mem_pathSystemsFinset.mp Lsub.2).1 i).2.2.2.1 s hs1]
        simp only [Lsub, Lfun, List.getElem_map]
      have hσ_on_pathV : ∀ (i : Fin n) (x : V), x ∈ suppOf Lsub i →
          σ x = cycOf Lsub i x ∧ σ x ∈ suppOf Lsub i := by
        intro i x hx
        have hl_eq := hlift_eq_pathV i
        simp only [suppOf, cycOf, hl_eq] at hx ⊢
        rw [List.mem_toFinset] at hx
        obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hx
        have hs_len : s < r i + 1 := by simpa [pathV] using hs
        have hget : (pathV i)[s] = ((σ : V → V)^[s]) (u i) := by
          simp only [pathV, List.getElem_map, List.getElem_range]
        by_cases hslt : s < r i
        · have hlt' : s + 1 < (pathV i).length := by simp [pathV]; omega
          rw [List.formPerm_apply_lt_getElem (pathV i) (hpathV_nodup i) s hlt']
          have h1 : σ (pathV i)[s] = (pathV i)[s + 1] := by
            simp only [pathV, List.getElem_map, List.getElem_range, Function.iterate_succ_apply']
          exact ⟨h1, by rw [h1]; exact List.mem_toFinset.mpr (List.getElem_mem _)⟩
        · have hseq : s = r i := by omega
          have hlast_eq : (pathV i)[s] = w i := by
            rw [hget]; subst hseq
            have h := hπ_eq i; rw [hπ_id i] at h; exact h.symm
          have hform : (pathV i).formPerm (pathV i)[s] = u i := by
            have hpos_p : 0 < (pathV i).length := by simp [pathV]
            have h0 : (pathV i)[0]'hpos_p = u i := by
              simp only [pathV, List.getElem_map, List.getElem_range, Function.iterate_zero_apply]
            have hidx_eq : s = (pathV i).length - 1 := by simp [pathV, hseq]
            have h1 := formPerm_apply_last_getElem (pathV i) hpos_p
            have hlast_elem : (pathV i)[s] =
                (pathV i)[(pathV i).length - 1]'(Nat.sub_lt hpos_p Nat.zero_lt_one) := by
              congr 1
            rw [hlast_elem, h1, h0]
          rw [hform, hlast_eq, hσw i]
          have hu_in : u i ∈ (pathV i).toFinset := by
            have hpos_p : 0 < (pathV i).length := by simp [pathV]
            have h0 : (pathV i)[0]'hpos_p = u i := by
              simp only [pathV, List.getElem_map, List.getElem_range, Function.iterate_zero_apply]
            rw [← h0]; exact List.mem_toFinset.mpr (List.getElem_mem _)
          exact ⟨rfl, hu_in⟩
      have hW_inv : ∀ x : V, memRest Lsub x ↔ memRest Lsub (σ x) := by
        intro x
        rw [hmemRest_iff, hmemRest_iff]
        constructor
        · intro hx i hσx
          -- Since σ maps Finset.univ.biUnion (suppOf Lsub) into itself, it is surjective on it
          let Pset : Finset V := Finset.univ.biUnion (suppOf Lsub)
          have hmaps : ∀ y ∈ Pset, σ y ∈ Pset := by
            intro y hy
            rw [Finset.mem_biUnion] at hy ⊢
            rcases hy with ⟨j, _, hyj⟩
            exact ⟨j, Finset.mem_univ j, (hσ_on_pathV j y hyj).2⟩
          have himg : Pset.image σ = Pset :=
            Finset.eq_of_subset_of_card_le
              (fun z hz => by rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩; exact hmaps y hy)
              (by rw [Finset.card_image_of_injective _ σ.injective])
          have hσx_in : σ x ∈ Pset.image σ := by
            rw [himg]; exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hσx⟩
          rcases Finset.mem_image.mp hσx_in with ⟨y, hy, hy_eq⟩
          have hxy : y = x := σ.injective hy_eq
          subst hxy
          rcases Finset.mem_biUnion.mp hy with ⟨j, _, hxj⟩
          exact hx j hxj
        · intro hσx i hxi
          exact hσx i (hσ_on_pathV i x hxi).2
      let τ : Equiv.Perm ↥(V \ pathSysVerts Lsub.1) :=
        { toFun := fun y =>
            let x : V := ⟨y.1, Finset.sdiff_subset y.2⟩
            ⟨(σ x).1, (hW_inv x).mp y.2⟩
          invFun := fun y =>
            let x : V := ⟨y.1, Finset.sdiff_subset y.2⟩
            ⟨(σ.symm x).1, by
              have h := (hW_inv (σ.symm x)).mpr
              rw [σ.apply_symm_apply] at h
              exact h y.2⟩
          left_inv := fun y => by apply Subtype.ext; simp
          right_inv := fun y => by apply Subtype.ext; simp }
      refine ⟨⟨Lsub, τ⟩, ?_⟩
      ext1 x
      by_cases hx : memRest Lsub x
      · rw [hφ_on_rest Lsub τ x hx]
        rfl
      · rw [hmemRest_iff] at hx
        push Not at hx
        rcases hx with ⟨i, hxi⟩
        rw [hφ_on_path Lsub τ i x hxi, (hσ_on_pathV i x hxi).1]
    -- Conclude N.det = ∑ L, det M_{V \ W(L)}
    rw [det_eq_sum_perm_col N]
    let allPairs : Finset SigmaType :=
      Finset.univ.sigma (fun L : ↥(pathSystemsFinset V m a b) =>
        (Finset.univ : Finset (Equiv.Perm ↥(V \ pathSysVerts L.1))))
    have hsum_image :
        (∑ σ : Equiv.Perm V, (Equiv.Perm.sign σ : ℝ) * ∏ x : V, N x (σ x)) =
        ∑ σ ∈ allPairs.map ⟨φ, hφ_inj⟩, (Equiv.Perm.sign σ : ℝ) * ∏ x : V, N x (σ x) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun σ _ hnot => ?_
      by_contra hne
      have hprod_ne : (∏ x : V, N x (σ x)) ≠ 0 := fun h0 => hne (by rw [h0, mul_zero])
      obtain ⟨p, rfl⟩ := hφ_surj_nonzero σ hprod_ne
      refine hnot (Finset.mem_map.mpr ⟨p, ?_, rfl⟩)
      simp [allPairs]
    rw [hsum_image, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, hφ_term]
    dsimp only [allPairs]
    rw [Finset.sum_sigma]
    have huniv_eq : (Finset.univ : Finset ↥(pathSystemsFinset V m a b)) =
        (pathSystemsFinset V m a b).attach := rfl
    rw [huniv_eq, ← Finset.sum_attach (pathSystemsFinset V m a b)]
    refine Finset.sum_congr rfl fun L _ => ?_
    rw [det_eq_sum_perm_col (latticeOp (V \ pathSysVerts L.1) d)]
  · -- At least one endpoint is missing from V: both sides vanish
    push Not at hend
    rcases hend with ⟨i, hi⟩
    have hpath_empty : pathSystemsFinset V m a b = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro L hL
      rw [mem_pathSystemsFinset] at hL
      rcases (hL.1 i) with ⟨_, hhead, hlast, hPV, _⟩
      obtain ⟨h0, h0_eq⟩ := getElem_zero_of_head? hhead
      obtain ⟨_, hlast_eq⟩ := getElem_last_of_getLast? hlast
      have ha_in : (1, a i) ∈ V := by
        rw [← h0_eq]; exact hPV _ (List.getElem_mem _)
      have hb_in : (m - 1, b i) ∈ V := by
        rw [← hlast_eq]; exact hPV _ (List.getElem_mem _)
      exact hi ha_in hb_in
    rw [hpath_empty, Finset.sum_empty]
    by_cases hai : (1, a i) ∈ V
    · have hbi : (m - 1, b i) ∉ V := hi hai
      refine Matrix.det_eq_zero_of_column_eq_zero i fun k => ?_
      simp [extLatticeInv, hbi]
    · refine Matrix.det_eq_zero_of_row_eq_zero i fun k => ?_
      simp [extLatticeInv, hai]

/-! ### Step B: Log-series ratio, nonnegativity, monotonicity, and log-convexity (`IsGoodFn`) -/

private def IsGoodFn (R : ℝ) (φ : ℝ → ℝ) : Prop :=
  (∀ d > R, 0 ≤ φ d) ∧
  (∀ d₀ d₁, R < d₁ → d₁ ≤ d₀ → φ d₀ ≤ φ d₁) ∧
  (∀ d₀ > R, ∀ d₁ > R, ∀ θ : ℝ, 0 < θ → θ < 1 →
    φ ((1 - θ) * d₀ + θ * d₁) ≤ (φ d₀) ^ (1 - θ) * (φ d₁) ^ θ)

private lemma rpow_sub_one_mul_rpow_self_lgv {a θ : ℝ} (ha : 0 ≤ a) (hθ1 : θ < 1) :
    a ^ (1 - θ) * a ^ θ = a := by
  rcases eq_or_lt_of_le ha with rfl | ha'
  · rw [Real.zero_rpow (by linarith), zero_mul]
  · rw [← Real.rpow_add ha', sub_add_cancel, Real.rpow_one]

private lemma isGoodFn_const {R c : ℝ} (hc : 0 ≤ c) : IsGoodFn R (fun _ => c) :=
  ⟨fun _ _ => hc, fun _ _ _ _ => le_rfl,
   fun _ _ _ _ θ _ hθ1 => by rw [rpow_sub_one_mul_rpow_self_lgv hc hθ1]⟩

private lemma isGoodFn_inv {R : ℝ} (hR : 0 ≤ R) : IsGoodFn R (fun d => d⁻¹) := by
  refine ⟨fun d hd => inv_nonneg.mpr (by linarith),
    fun d₀ d₁ hd₁ hle => inv_anti₀ (by linarith) hle, ?_⟩
  intro d₀ hd₀ d₁ hd₁ θ hθ0 hθ1
  have hd₀_pos : 0 < d₀ := lt_of_le_of_lt hR hd₀
  have hd₁_pos : 0 < d₁ := lt_of_le_of_lt hR hd₁
  have hamgm : d₀ ^ (1 - θ) * d₁ ^ θ ≤ (1 - θ) * d₀ + θ * d₁ :=
    Real.geom_mean_le_arith_mean2_weighted (by linarith) (by linarith) hd₀_pos.le hd₁_pos.le
      (sub_add_cancel 1 θ)
  have hgm_pos : 0 < d₀ ^ (1 - θ) * d₁ ^ θ :=
    mul_pos (Real.rpow_pos_of_pos hd₀_pos _) (Real.rpow_pos_of_pos hd₁_pos _)
  calc ((1 - θ) * d₀ + θ * d₁)⁻¹
      ≤ (d₀ ^ (1 - θ) * d₁ ^ θ)⁻¹ := inv_anti₀ hgm_pos hamgm
    _ = (d₀⁻¹) ^ (1 - θ) * (d₁⁻¹) ^ θ := by
        rw [mul_inv, Real.inv_rpow hd₀_pos.le, Real.inv_rpow hd₁_pos.le]

private lemma IsGoodFn.mul {R : ℝ} {φ ψ : ℝ → ℝ}
    (hφ : IsGoodFn R φ) (hψ : IsGoodFn R ψ) : IsGoodFn R (fun d => φ d * ψ d) := by
  refine ⟨fun d hd => mul_nonneg (hφ.1 d hd) (hψ.1 d hd),
    fun d₀ d₁ hd₁ hle => mul_le_mul (hφ.2.1 d₀ d₁ hd₁ hle) (hψ.2.1 d₀ d₁ hd₁ hle)
      (hψ.1 d₀ (lt_of_lt_of_le hd₁ hle)) (hφ.1 d₁ hd₁), ?_⟩
  intro d₀ hd₀ d₁ hd₁ θ hθ0 hθ1
  have hdθ : R < (1 - θ) * d₀ + θ * d₁ := by nlinarith
  calc φ ((1 - θ) * d₀ + θ * d₁) * ψ ((1 - θ) * d₀ + θ * d₁)
      ≤ ((φ d₀) ^ (1 - θ) * (φ d₁) ^ θ) * ((ψ d₀) ^ (1 - θ) * (ψ d₁) ^ θ) :=
        mul_le_mul (hφ.2.2 d₀ hd₀ d₁ hd₁ θ hθ0 hθ1) (hψ.2.2 d₀ hd₀ d₁ hd₁ θ hθ0 hθ1)
          (hψ.1 _ hdθ)
          (mul_nonneg (Real.rpow_nonneg (hφ.1 d₀ hd₀) _) (Real.rpow_nonneg (hφ.1 d₁ hd₁) _))
    _ = (φ d₀ * ψ d₀) ^ (1 - θ) * (φ d₁ * ψ d₁) ^ θ := by
        rw [Real.mul_rpow (hφ.1 d₀ hd₀) (hψ.1 d₀ hd₀),
          Real.mul_rpow (hφ.1 d₁ hd₁) (hψ.1 d₁ hd₁)]
        ring

private lemma IsGoodFn.pow {R : ℝ} {φ : ℝ → ℝ} (hφ : IsGoodFn R φ) :
    ∀ k : ℕ, IsGoodFn R (fun d => (φ d) ^ k)
  | 0 => by simpa using isGoodFn_const (R := R) zero_le_one
  | k + 1 => by
    simp only [pow_succ]
    exact (hφ.pow k).mul hφ

private lemma holder_two_nonneg {a₀ a₁ b₀ b₁ θ : ℝ}
    (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁) (hb₀ : 0 ≤ b₀) (hb₁ : 0 ≤ b₁)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    a₀ ^ (1 - θ) * a₁ ^ θ + b₀ ^ (1 - θ) * b₁ ^ θ ≤
      (a₀ + b₀) ^ (1 - θ) * (a₁ + b₁) ^ θ := by
  let f : Fin 2 → ℝ := ![a₀ ^ (1 - θ), b₀ ^ (1 - θ)]
  let g : Fin 2 → ℝ := ![a₁ ^ θ, b₁ ^ θ]
  have hpq : (1 / (1 - θ)).HolderConjugate (1 / θ) := by
    rw [Real.holderConjugate_iff]
    refine ⟨?_, by simp⟩
    rw [lt_div_iff₀ (by linarith)]
    linarith
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg (Finset.univ : Finset (Fin 2))
    (f := f) (g := g) hpq
    (fun i _ => by fin_cases i <;> dsimp [f] <;> positivity)
    (fun i _ => by fin_cases i <;> dsimp [g] <;> positivity)
  have hf0 : (a₀ ^ (1 - θ)) ^ ((1 - θ)⁻¹) = a₀ := by
    rw [← Real.rpow_mul ha₀, mul_inv_cancel₀ (by linarith), Real.rpow_one]
  have hb0' : (b₀ ^ (1 - θ)) ^ ((1 - θ)⁻¹) = b₀ := by
    rw [← Real.rpow_mul hb₀, mul_inv_cancel₀ (by linarith), Real.rpow_one]
  have hf1 : (a₁ ^ θ) ^ (θ⁻¹) = a₁ := by
    rw [← Real.rpow_mul ha₁, mul_inv_cancel₀ (by linarith), Real.rpow_one]
  have hb1' : (b₁ ^ θ) ^ (θ⁻¹) = b₁ := by
    rw [← Real.rpow_mul hb₁, mul_inv_cancel₀ (by linarith), Real.rpow_one]
  simpa [Fin.sum_univ_two, f, g, one_div, hf0, hb0', hf1, hb1'] using h

private lemma IsGoodFn.add {R : ℝ} {φ ψ : ℝ → ℝ}
    (hφ : IsGoodFn R φ) (hψ : IsGoodFn R ψ) : IsGoodFn R (fun d => φ d + ψ d) := by
  refine ⟨fun d hd => add_nonneg (hφ.1 d hd) (hψ.1 d hd),
    fun d₀ d₁ hd₁ hle => add_le_add (hφ.2.1 d₀ d₁ hd₁ hle) (hψ.2.1 d₀ d₁ hd₁ hle), ?_⟩
  intro d₀ hd₀ d₁ hd₁ θ hθ0 hθ1
  calc φ ((1 - θ) * d₀ + θ * d₁) + ψ ((1 - θ) * d₀ + θ * d₁)
      ≤ (φ d₀) ^ (1 - θ) * (φ d₁) ^ θ + (ψ d₀) ^ (1 - θ) * (ψ d₁) ^ θ :=
        add_le_add (hφ.2.2 d₀ hd₀ d₁ hd₁ θ hθ0 hθ1) (hψ.2.2 d₀ hd₀ d₁ hd₁ θ hθ0 hθ1)
    _ ≤ (φ d₀ + ψ d₀) ^ (1 - θ) * (φ d₁ + ψ d₁) ^ θ :=
        holder_two_nonneg (hφ.1 d₀ hd₀) (hφ.1 d₁ hd₁) (hψ.1 d₀ hd₀) (hψ.1 d₁ hd₁) hθ0 hθ1

private lemma IsGoodFn.finset_sum {ι : Type*} {R : ℝ} (s : Finset ι) {φ : ι → ℝ → ℝ}
    (hφ : ∀ i ∈ s, IsGoodFn R (φ i)) : IsGoodFn R (fun d => ∑ i ∈ s, φ i d) := by
  induction s using Finset.cons_induction with
  | empty => simpa using isGoodFn_const (R := R) le_rfl
  | cons a s ha ih =>
    simp_rw [Finset.sum_cons]
    exact (hφ a (Finset.mem_cons_self a s)).add
      (ih fun i hi => hφ i (Finset.mem_cons_of_mem hi))

private lemma IsGoodFn.tsum {R : ℝ} {φ : ℕ → ℝ → ℝ}
    (hφ : ∀ n : ℕ, IsGoodFn R (φ n))
    (hsum : ∀ d > R, Summable (fun n => φ n d)) :
    IsGoodFn R (fun d => ∑' n : ℕ, φ n d) := by
  have hpart : ∀ N : ℕ, IsGoodFn R (fun d => ∑ n ∈ Finset.range N, φ n d) :=
    fun N => IsGoodFn.finset_sum (Finset.range N) (fun n _ => hφ n)
  have htend : ∀ d > R,
      Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, φ n d) atTop (𝓝 (∑' n : ℕ, φ n d)) :=
    fun d hd => (hsum d hd).hasSum.tendsto_sum_nat
  refine ⟨fun d hd => tsum_nonneg fun n => (hφ n).1 d hd,
    fun d₀ d₁ hd₁ hle =>
      le_of_tendsto_of_tendsto (htend d₀ (lt_of_lt_of_le hd₁ hle)) (htend d₁ hd₁)
        (Filter.Eventually.of_forall fun N => (hpart N).2.1 d₀ d₁ hd₁ hle), ?_⟩
  intro d₀ hd₀ d₁ hd₁ θ hθ0 hθ1
  have hdθ : R < (1 - θ) * d₀ + θ * d₁ := by nlinarith
  have hrhs_tend :
      Tendsto (fun N : ℕ =>
        (∑ n ∈ Finset.range N, φ n d₀) ^ (1 - θ) * (∑ n ∈ Finset.range N, φ n d₁) ^ θ)
        atTop (𝓝 ((∑' n : ℕ, φ n d₀) ^ (1 - θ) * (∑' n : ℕ, φ n d₁) ^ θ)) := by
    refine Tendsto.mul ?_ ?_
    · exact (Real.continuous_rpow_const (by linarith : 0 ≤ 1 - θ)).continuousAt.tendsto.comp
        (htend d₀ hd₀)
    · exact (Real.continuous_rpow_const hθ0.le).continuousAt.tendsto.comp (htend d₁ hd₁)
  exact le_of_tendsto_of_tendsto (htend _ hdθ) hrhs_tend
    (Filter.Eventually.of_forall fun N => (hpart N).2.2 d₀ hd₀ d₁ hd₁ θ hθ0 hθ1)

private lemma real_exp_eq_tsum_div (x : ℝ) :
    Real.exp x = ∑' n : ℕ, ((n.factorial : ℝ)⁻¹) * x ^ n := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
  refine tsum_congr fun n => by simp [smul_eq_mul]

private lemma real_summable_pow_div_factorial (x : ℝ) :
    Summable (fun n : ℕ => ((n.factorial : ℝ)⁻¹) * x ^ n) := by
  simpa [smul_eq_mul] using NormedSpace.expSeries_summable' (𝕂 := ℝ) (𝔸 := ℝ) x

private lemma IsGoodFn.exp {R : ℝ} {g : ℝ → ℝ} (hg : IsGoodFn R g) :
    IsGoodFn R (fun d => Real.exp (g d)) := by
  have heq : (fun d => Real.exp (g d)) =
      (fun d => ∑' n : ℕ, ((n.factorial : ℝ)⁻¹) * (g d) ^ n) := by
    ext d
    exact real_exp_eq_tsum_div (g d)
  rw [heq]
  refine IsGoodFn.tsum (fun n => (isGoodFn_const (by positivity)).mul (hg.pow n)) fun d _ => ?_
  exact real_summable_pow_div_factorial (g d)

private lemma IsGoodFn.exp_sub_one {R : ℝ} {h : ℝ → ℝ} (hh : IsGoodFn R h) :
    IsGoodFn R (fun d => Real.exp (h d) - 1) := by
  have heq : (fun d => Real.exp (h d) - 1) =
      (fun d => ∑' n : ℕ, (((n + 1).factorial : ℝ)⁻¹) * (h d) ^ (n + 1)) := by
    ext d
    have hs := real_summable_pow_div_factorial (h d)
    rw [real_exp_eq_tsum_div, hs.tsum_eq_zero_add]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, mul_one, add_sub_cancel_left]
  rw [heq]
  refine IsGoodFn.tsum (fun n => (isGoodFn_const (by positivity)).mul (hh.pow (n + 1))) fun d _ => ?_
  exact (summable_nat_add_iff 1).mpr (real_summable_pow_div_factorial (h d))

/-! ### Trace difference monotonicity via ambient vertex set `V'` -/

private def ambientAdj (V' S : Finset GridVertex) : Matrix V' V' ℝ :=
  Matrix.of fun u v => if u.1 ∈ S ∧ v.1 ∈ S ∧ gridAdj u.1 v.1 then 1 else 0

private lemma ambientAdj_pow_trace (V' S : Finset GridVertex) (hS : S ⊆ V')
    (k : ℕ) (hk : 1 ≤ k) :
    Matrix.trace ((gridAdjMatrix S) ^ k) = Matrix.trace ((ambientAdj V' S) ^ k) := by
  let emb : S ↪ V' := ⟨fun w => ⟨w.1, hS w.2⟩, fun a b h => Subtype.ext (Subtype.mk.inj h)⟩
  have hmem_map : ∀ z : V', z ∈ (Finset.univ : Finset S).map emb ↔ z.1 ∈ S := by
    intro z
    simp only [Finset.mem_map, Finset.mem_univ, true_and, emb]
    constructor
    · rintro ⟨w, hw⟩; rw [← hw]; exact w.2
    · intro hz; exact ⟨⟨z.1, hz⟩, Subtype.ext rfl⟩
  have hpow : ∀ (r : ℕ), 1 ≤ r → ∀ u v : V',
      ((ambientAdj V' S) ^ r) u v =
        if hu : u.1 ∈ S then
          if hv : v.1 ∈ S then ((gridAdjMatrix S) ^ r) ⟨u.1, hu⟩ ⟨v.1, hv⟩ else 0
        else 0 := by
    intro r hr
    induction r with
    | zero => omega
    | succ r ih =>
      cases r with
      | zero =>
        intro u v
        simp only [Nat.zero_add, pow_one, ambientAdj, gridAdjMatrix, Matrix.of_apply]
        by_cases hu : u.1 ∈ S <;> by_cases hv : v.1 ∈ S <;> simp [hu, hv]
      | succ r =>
        intro u v
        let P_amb := (ambientAdj V' S) ^ (r + 1)
        let P_sub := (gridAdjMatrix S) ^ (r + 1)
        have ihr : ∀ x y : V', P_amb x y =
            if hx : x.1 ∈ S then if hy : y.1 ∈ S then P_sub ⟨x.1, hx⟩ ⟨y.1, hy⟩ else 0 else 0 :=
          ih (Nat.succ_pos r)
        change (P_amb * ambientAdj V' S) u v =
          if hu : u.1 ∈ S then if hv : v.1 ∈ S then (P_sub * gridAdjMatrix S) ⟨u.1, hu⟩ ⟨v.1, hv⟩ else 0 else 0
        rw [Matrix.mul_apply]
        by_cases hu : u.1 ∈ S
        · by_cases hv : v.1 ∈ S
          · simp only [hu, hv, ↓reduceDIte]
            have hsub_sum :
                (∑ z : V', P_amb u z * ambientAdj V' S z v) =
                ∑ z ∈ (Finset.univ : Finset S).map emb, P_amb u z * ambientAdj V' S z v := by
              symm
              refine Finset.sum_subset (Finset.subset_univ _) fun z _ hznot => ?_
              rw [hmem_map] at hznot
              simp [ambientAdj, hznot]
            rw [hsub_sum, Finset.sum_map, Matrix.mul_apply]
            refine Finset.sum_congr rfl fun w _ => ?_
            have hwS : (emb w).1 ∈ S := w.2
            rw [ihr u (emb w)]
            simp only [hu, hwS, ↓reduceDIte]
            have hamb_eq : ambientAdj V' S (emb w) v = gridAdjMatrix S w ⟨v.1, hv⟩ := by
              have hemb_val : (emb w).1 = w.1 := rfl
              simp [ambientAdj, gridAdjMatrix, hemb_val, w.2, hv]
            rw [hamb_eq]
            rfl
          · simp only [hu, hv, ↓reduceDIte]
            refine Finset.sum_eq_zero fun z _ => ?_
            simp [ambientAdj, hv]
        · simp only [hu, ↓reduceDIte]
          refine Finset.sum_eq_zero fun z _ => ?_
          rw [ihr u z]
          simp [hu]
  simp only [Matrix.trace, Matrix.diag]
  have hsub_tr :
      (∑ z : V', ((ambientAdj V' S) ^ k) z z) =
      ∑ z ∈ (Finset.univ : Finset S).map emb, ((ambientAdj V' S) ^ k) z z := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun z _ hznot => ?_
    rw [hmem_map] at hznot
    rw [hpow k hk z z]
    simp [hznot]
  rw [hsub_tr, Finset.sum_map]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [hpow k hk (emb w) (emb w)]
  have hwS : (emb w).1 ∈ S := w.2
  simp only [hwS, ↓reduceDIte]
  rfl

private lemma trace_diff_nonneg_and_mono {V V' W : Finset GridVertex} (hVV' : V ⊆ V')
    (k : ℕ) (hk : 1 ≤ k) :
    0 ≤ Matrix.trace ((gridAdjMatrix V) ^ k) - Matrix.trace ((gridAdjMatrix (V \ W)) ^ k) ∧
    Matrix.trace ((gridAdjMatrix V) ^ k) - Matrix.trace ((gridAdjMatrix (V \ W)) ^ k) ≤
      Matrix.trace ((gridAdjMatrix V') ^ k) - Matrix.trace ((gridAdjMatrix (V' \ W)) ^ k) := by
  let A := ambientAdj V' V
  let C := ambientAdj V' (V \ W)
  let A' := ambientAdj V' V'
  let C' := ambientAdj V' (V' \ W)
  have hbase : ∀ x y : V',
      (0 ≤ C x y ∧ C x y ≤ C' x y) ∧
      (0 ≤ A x y ∧ A x y ≤ A' x y) ∧
      (0 ≤ (A - C) x y ∧ (A - C) x y ≤ (A' - C') x y) := by
    intro x y
    simp only [A, C, A', C', ambientAdj, Matrix.sub_apply, Matrix.of_apply, Finset.mem_sdiff]
    by_cases hadj : gridAdj x.1 y.1
    · by_cases hxV : x.1 ∈ V <;> by_cases hyV : y.1 ∈ V <;>
        by_cases hxW : x.1 ∈ W <;> by_cases hyW : y.1 ∈ W
      all_goals
        try have hxV' : x.1 ∈ V' := hVV' hxV
        try have hyV' : y.1 ∈ V' := hVV' hyV
      all_goals
        simp [hadj, hxV, hyV, hxW, hyW, x.2, y.2]
    · simp [hadj]
  have hind : ∀ r : ℕ, 1 ≤ r → ∀ x y : V',
      (0 ≤ (C ^ r) x y ∧ (C ^ r) x y ≤ (C' ^ r) x y) ∧
      (0 ≤ (A ^ r) x y ∧ (A ^ r) x y ≤ (A' ^ r) x y) ∧
      (0 ≤ (A ^ r - C ^ r) x y ∧ (A ^ r - C ^ r) x y ≤ (A' ^ r - C' ^ r) x y) := by
    intro r hr
    induction r with
    | zero => omega
    | succ r ih =>
      cases r with
      | zero =>
        intro x y
        simpa only [Nat.zero_add, pow_one] using hbase x y
      | succ r =>
        intro x y
        have ihr := ih (Nat.succ_pos r)
        have hmul_mono : ∀ (P P' Q Q' : Matrix V' V' ℝ),
            (∀ u v, 0 ≤ P u v ∧ P u v ≤ P' u v) →
            (∀ u v, 0 ≤ Q u v ∧ Q u v ≤ Q' u v) →
            0 ≤ (P * Q) x y ∧ (P * Q) x y ≤ (P' * Q') x y := by
          intro P P' Q Q' hP hQ
          simp only [Matrix.mul_apply]
          refine ⟨Finset.sum_nonneg fun z _ => mul_nonneg (hP x z).1 (hQ z y).1,
            Finset.sum_le_sum fun z _ =>
              mul_le_mul (hP x z).2 (hQ z y).2 (hQ z y).1 ((hP x z).1.trans (hP x z).2)⟩
        have hC_step := hmul_mono (C ^ (r + 1)) (C' ^ (r + 1)) C C'
          (fun u v => (ihr u v).1) (fun u v => (hbase u v).1)
        have hA_step := hmul_mono (A ^ (r + 1)) (A' ^ (r + 1)) A A'
          (fun u v => (ihr u v).2.1) (fun u v => (hbase u v).2.1)
        have hD1 := hmul_mono (A ^ (r + 1) - C ^ (r + 1)) (A' ^ (r + 1) - C' ^ (r + 1)) A A'
          (fun u v => (ihr u v).2.2) (fun u v => (hbase u v).2.1)
        have hD2 := hmul_mono (C ^ (r + 1)) (C' ^ (r + 1)) (A - C) (A' - C')
          (fun u v => (ihr u v).1) (fun u v => (hbase u v).2.2)
        have hid1 : A ^ (r + 1 + 1) - C ^ (r + 1 + 1) =
            (A ^ (r + 1) - C ^ (r + 1)) * A + C ^ (r + 1) * (A - C) := by
          simp only [pow_succ, Matrix.sub_mul, Matrix.mul_sub]
          abel
        have hid2 : A' ^ (r + 1 + 1) - C' ^ (r + 1 + 1) =
            (A' ^ (r + 1) - C' ^ (r + 1)) * A' + C' ^ (r + 1) * (A' - C') := by
          simp only [pow_succ, Matrix.sub_mul, Matrix.mul_sub]
          abel
        refine ⟨by simpa only [pow_succ] using hC_step,
          by simpa only [pow_succ] using hA_step, ?_⟩
        rw [hid1, hid2, Matrix.add_apply, Matrix.add_apply]
        exact ⟨add_nonneg hD1.1 hD2.1, add_le_add hD1.2 hD2.2⟩
  rw [ambientAdj_pow_trace V' V hVV' k hk,
    ambientAdj_pow_trace V' (V \ W) (Finset.sdiff_subset.trans hVV') k hk,
    ambientAdj_pow_trace V' V' Finset.Subset.rfl k hk,
    ambientAdj_pow_trace V' (V' \ W) Finset.sdiff_subset k hk]
  change 0 ≤ Matrix.trace (A ^ k) - Matrix.trace (C ^ k) ∧
    Matrix.trace (A ^ k) - Matrix.trace (C ^ k) ≤ Matrix.trace (A' ^ k) - Matrix.trace (C' ^ k)
  simp only [Matrix.trace, Matrix.diag, ← Finset.sum_sub_distrib]
  exact ⟨Finset.sum_nonneg fun x _ => (hind k hk x x).2.2.1,
    Finset.sum_le_sum fun x _ => (hind k hk x x).2.2.2⟩

private lemma trace_pow_abs_le {S : Finset GridVertex} {R : ℝ} (_hR : 0 ≤ R)
    (hnorm : ‖(Matrix.toEuclideanLin (gridAdjMatrix S)).toContinuousLinearMap‖ ≤ R)
    (r : ℕ) :
    |Matrix.trace ((gridAdjMatrix S) ^ r)| ≤ (S.card : ℝ) * R ^ r := by
  obtain ⟨μ, _, _, _, _, hμ_le, _, _, htrace⟩ := exists_orth_diag S
  rw [htrace r]
  calc |∑ w : S, (μ w) ^ r|
      ≤ ∑ w : S, |(μ w) ^ r| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ w : S, |μ w| ^ r := Finset.sum_congr rfl fun w _ => abs_pow (μ w) r
    _ ≤ ∑ _w : S, R ^ r :=
        Finset.sum_le_sum fun w _ => pow_le_pow_left₀ (abs_nonneg _) ((hμ_le w).trans hnorm) r
    _ = (S.card : ℝ) * R ^ r := by simp

private lemma det_eq_pow_mul_exp_neg_trace_tsum {S : Finset GridVertex} {R d : ℝ}
    (hR : 0 ≤ R)
    (hnorm : ‖(Matrix.toEuclideanLin (gridAdjMatrix S)).toContinuousLinearMap‖ ≤ R)
    (hd : R < d) :
    HasSum
      (fun j : ℕ =>
        (Matrix.trace ((gridAdjMatrix S) ^ (j + 1)) / ((j : ℝ) + 1)) * (d⁻¹) ^ (j + 1))
      (∑' j : ℕ,
        (Matrix.trace ((gridAdjMatrix S) ^ (j + 1)) / ((j : ℝ) + 1)) * (d⁻¹) ^ (j + 1)) ∧
    (latticeOp S d).det =
      d ^ S.card * Real.exp
        (-(∑' j : ℕ,
          (Matrix.trace ((gridAdjMatrix S) ^ (j + 1)) / ((j : ℝ) + 1)) * (d⁻¹) ^ (j + 1))) := by
  have hd_pos : 0 < d := lt_of_le_of_lt hR hd
  obtain ⟨μ, _, _, _, _, hμ_le, _, hdet, htrace⟩ := exists_orth_diag S
  have hμ_div_lt : ∀ w : S, |μ w / d| < 1 := by
    intro w
    rw [abs_div, abs_of_pos hd_pos, div_lt_one hd_pos]
    exact ((hμ_le w).trans hnorm).trans_lt hd
  have hhas_each : ∀ w : S,
      HasSum (fun j : ℕ => (μ w / d) ^ (j + 1) / ((j : ℝ) + 1)) (-Real.log (1 - μ w / d)) :=
    fun w => Real.hasSum_pow_div_log_of_abs_lt_one (hμ_div_lt w)
  have hhas_sum :
      HasSum
        (fun j : ℕ => ∑ w : S, (μ w / d) ^ (j + 1) / ((j : ℝ) + 1))
        (∑ w : S, (-Real.log (1 - μ w / d))) :=
    hasSum_sum fun w _ => hhas_each w
  have hterm_eq : ∀ j : ℕ,
      (∑ w : S, (μ w / d) ^ (j + 1) / ((j : ℝ) + 1)) =
      (Matrix.trace ((gridAdjMatrix S) ^ (j + 1)) / ((j : ℝ) + 1)) * (d⁻¹) ^ (j + 1) := by
    intro j
    rw [htrace (j + 1), Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [div_eq_mul_inv (μ w) d, mul_pow]
    ring
  simp_rw [hterm_eq] at hhas_sum
  refine ⟨hhas_sum.tsum_eq ▸ hhas_sum, ?_⟩
  rw [hhas_sum.tsum_eq, hdet d]
  have hfactor : ∀ w : S, d - μ w = d * (1 - μ w / d) := by
    intro w; have := hd_pos.ne'; field_simp
  simp_rw [hfactor]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  congr 1
  have h1m_pos : ∀ w : S, 0 < 1 - μ w / d := by
    intro w
    have h := (abs_lt.mp (hμ_div_lt w)).2
    linarith
  have hexp_log : ∏ w : S, (1 - μ w / d) = Real.exp (∑ w : S, Real.log (1 - μ w / d)) := by
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun w _ => (Real.exp_log (h1m_pos w)).symm
  rw [hexp_log]
  congr 1
  simp [Finset.sum_neg_distrib]

/-- Section 6 lattice minor identity (`eq:walkminor`) and monotonicity/log-convexity in `V` and `d`:
for strictly left-to-right ordered lists `a` in row `1` and `b` in row `m - 1`,
`det ((M_V⁻¹)_{a_i, b_j})` is:
1. nonnegative for `V ⊆ V'`,
2. nondecreasing under domain enlargement `V ⊆ V'` (`det((M_V⁻¹)_{a,b}) ≤ det((M_{V'}⁻¹)_{a,b})`),
3. nonincreasing and log-convex in `d = 4 - E h²` (hence nondecreasing and log-convex in `E`),
   and its increment `det((M_{V'}⁻¹)_{a,b}) - det((M_V⁻¹)_{a,b})` is likewise nonnegative,
   nondecreasing in `E`, and log-convex in `E`. -/
theorem lattice_minor_mono_and_logConvex {m n : ℕ} (hm : 3 ≤ m)
    {V V' : Finset GridVertex} (hVV' : V ⊆ V')
    (hV' : ∀ v ∈ V', 1 ≤ v.1 ∧ v.1 ≤ m - 1)
    (a b : Fin n → ℤ) (ha : StrictMono a) (hb : StrictMono b)
    (d₀ d₁ : ℝ) (hd₀ : 2 + 2 * Real.cos (Real.pi / (m : ℝ)) < d₀)
    (hd₁ : 2 + 2 * Real.cos (Real.pi / (m : ℝ)) < d₁) :
    let minor (W : Finset GridVertex) (d : ℝ) : ℝ :=
      (Matrix.of fun i j : Fin n => extLatticeInv W d (1, a i) (m - 1, b j)).det
    0 ≤ minor V d₀ ∧
    minor V d₀ ≤ minor V' d₀ ∧
    (d₁ ≤ d₀ → minor V d₀ ≤ minor V d₁ ∧
      minor V' d₀ - minor V d₀ ≤ minor V' d₁ - minor V d₁) ∧
    (∀ θ : ℝ, 0 < θ → θ < 1 →
      minor V ((1 - θ) * d₀ + θ * d₁) ≤ (minor V d₀) ^ (1 - θ) * (minor V d₁) ^ θ ∧
      minor V' ((1 - θ) * d₀ + θ * d₁) - minor V ((1 - θ) * d₀ + θ * d₁) ≤
        (minor V' d₀ - minor V d₀) ^ (1 - θ) * (minor V' d₁ - minor V d₁) ^ θ) := by
  intro minor
  let R : ℝ := 2 + 2 * Real.cos (Real.pi / (m : ℝ))
  have hR_nn : 0 ≤ R := by
    dsimp [R]; linarith [Real.neg_one_le_cos (Real.pi / (m : ℝ))]
  have hV : ∀ v ∈ V, 1 ≤ v.1 ∧ v.1 ≤ m - 1 := fun v hv => hV' v (hVV' hv)
  -- For any subset S ⊆ V' and W ⊆ S, define the log-exponent series fExp S W d
  let coeff (S W : Finset GridVertex) (j : ℕ) : ℝ :=
    (Matrix.trace ((gridAdjMatrix S) ^ (j + 1)) -
      Matrix.trace ((gridAdjMatrix (S \ W)) ^ (j + 1))) / ((j : ℝ) + 1)
  let fExp (S W : Finset GridVertex) (d : ℝ) : ℝ :=
    ∑' j : ℕ, coeff S W j * (d⁻¹) ^ (j + 1)
  have hsummable_trace : ∀ (S : Finset GridVertex), S ⊆ V' → ∀ d > R,
      Summable (fun j : ℕ =>
        (Matrix.trace ((gridAdjMatrix S) ^ (j + 1)) / ((j : ℝ) + 1)) * (d⁻¹) ^ (j + 1)) := by
    intro S hSV' d hd
    have hnormS : ‖(Matrix.toEuclideanLin (gridAdjMatrix S)).toContinuousLinearMap‖ ≤ R :=
      opNorm_gridAdjMatrix_le hm S (fun v hv => hV' v (hSV' hv))
    exact (det_eq_pow_mul_exp_neg_trace_tsum hR_nn hnormS hd).1.summable
  have hsummable_coeff : ∀ (S W : Finset GridVertex), S ⊆ V' → ∀ d > R,
      Summable (fun j : ℕ => coeff S W j * (d⁻¹) ^ (j + 1)) := by
    intro S W hSV' d hd
    have hs1 := hsummable_trace S hSV' d hd
    have hs2 := hsummable_trace (S \ W) (Finset.sdiff_subset.trans hSV') d hd
    exact (hs1.sub hs2).congr fun j => by dsimp [coeff]; ring
  have hratio_eq : ∀ (S W : Finset GridVertex), S ⊆ V' → W ⊆ S → ∀ d > R,
      (latticeOp (S \ W) d).det / (latticeOp S d).det =
        (d⁻¹) ^ W.card * Real.exp (fExp S W d) := by
    intro S W hSV' hWS d hd
    have hd_pos : 0 < d := lt_of_le_of_lt hR_nn hd
    have hnormS := opNorm_gridAdjMatrix_le hm S (fun v hv => hV' v (hSV' hv))
    have hnormSW := opNorm_gridAdjMatrix_le hm (S \ W)
      (fun v hv => hV' v (hSV' (Finset.sdiff_subset hv)))
    have hdetS := (det_eq_pow_mul_exp_neg_trace_tsum hR_nn hnormS hd).2
    have hdetSW := (det_eq_pow_mul_exp_neg_trace_tsum hR_nn hnormSW hd).2
    rw [hdetSW, hdetS]
    have hcard : S.card = (S \ W).card + W.card := by
      have := Finset.card_sdiff_add_card_eq_card hWS
      omega
    have hpow_ratio : d ^ (S \ W).card / d ^ S.card = (d⁻¹) ^ W.card := by
      rw [hcard, pow_add, inv_pow]
      have hd1 : d ^ (S \ W).card ≠ 0 := pow_ne_zero _ hd_pos.ne'
      field_simp
    have hexp_ratio :
        Real.exp (-(∑' j : ℕ, (Matrix.trace ((gridAdjMatrix (S \ W)) ^ (j + 1)) / ((j : ℝ) + 1)) * (d⁻¹) ^ (j + 1))) /
        Real.exp (-(∑' j : ℕ, (Matrix.trace ((gridAdjMatrix S) ^ (j + 1)) / ((j : ℝ) + 1)) * (d⁻¹) ^ (j + 1))) =
        Real.exp (fExp S W d) := by
      rw [← Real.exp_sub]
      congr 1
      have hs1 := hsummable_trace S hSV' d hd
      have hs2 := hsummable_trace (S \ W) (Finset.sdiff_subset.trans hSV') d hd
      have hsub : -∑' j : ℕ, (Matrix.trace ((gridAdjMatrix (S \ W)) ^ (j + 1)) / ((j : ℝ) + 1)) * (d⁻¹) ^ (j + 1) -
          -∑' j : ℕ, (Matrix.trace ((gridAdjMatrix S) ^ (j + 1)) / ((j : ℝ) + 1)) * (d⁻¹) ^ (j + 1) =
          (∑' j : ℕ, (Matrix.trace ((gridAdjMatrix S) ^ (j + 1)) / ((j : ℝ) + 1)) * (d⁻¹) ^ (j + 1)) -
          (∑' j : ℕ, (Matrix.trace ((gridAdjMatrix (S \ W)) ^ (j + 1)) / ((j : ℝ) + 1)) * (d⁻¹) ^ (j + 1)) := by ring
      rw [hsub, ← hs1.tsum_sub hs2]
      dsimp [fExp, coeff]
      exact tsum_congr fun j => by ring
    calc (d ^ (S \ W).card * Real.exp _) / (d ^ S.card * Real.exp _)
        = (d ^ (S \ W).card / d ^ S.card) * (Real.exp _ / Real.exp _) :=
          (div_mul_div_comm _ _ _ _).symm
      _ = (d⁻¹) ^ W.card * Real.exp (fExp S W d) := by rw [hpow_ratio, hexp_ratio]
  -- GoodFn properties for fExp S W and fExp V' W - fExp V W
  have hgood_fExp : ∀ (S W : Finset GridVertex), S ⊆ V' → IsGoodFn R (fExp S W) := by
    intro S W hSV'
    refine IsGoodFn.tsum (fun j => ?_) (hsummable_coeff S W hSV')
    have hc_nn : 0 ≤ coeff S W j := by
      dsimp [coeff]
      exact div_nonneg
        (trace_diff_nonneg_and_mono (V := S) (V' := S) (W := W) Finset.Subset.rfl (j + 1)
          (Nat.succ_pos j)).1
        (by positivity)
    exact (isGoodFn_const hc_nn).mul ((isGoodFn_inv hR_nn).pow (j + 1))
  have hgood_fExp_diff : ∀ (W : Finset GridVertex),
      IsGoodFn R (fun d => fExp V' W d - fExp V W d) := by
    intro W
    let diffTerm (j : ℕ) (d : ℝ) : ℝ := (coeff V' W j - coeff V W j) * (d⁻¹) ^ (j + 1)
    have hgood_sum : IsGoodFn R (fun d => ∑' j : ℕ, diffTerm j d) := by
      refine IsGoodFn.tsum (fun j => ?_) (fun d hd => ?_)
      · have hdiff_nn : 0 ≤ coeff V' W j - coeff V W j := by
          dsimp [coeff]
          rw [← sub_div]
          refine div_nonneg ?_ (by positivity)
          linarith [(trace_diff_nonneg_and_mono (W := W) hVV' (j + 1) (Nat.succ_pos j)).2]
        exact (isGoodFn_const hdiff_nn).mul ((isGoodFn_inv hR_nn).pow (j + 1))
      · exact ((hsummable_coeff V' W Finset.Subset.rfl d hd).sub
          (hsummable_coeff V W hVV' d hd)).congr fun j => by dsimp [diffTerm]; ring
    refine ⟨fun d hd => ?_, fun d₀ d₁ hd₁ hle => ?_, fun d₀ hd₀ d₁ hd₁ θ hθ0 hθ1 => ?_⟩
    · dsimp only
      have heq : fExp V' W d - fExp V W d = ∑' j : ℕ, diffTerm j d := by
        rw [← (hsummable_coeff V' W Finset.Subset.rfl d hd).tsum_sub
          (hsummable_coeff V W hVV' d hd)]
        exact tsum_congr fun j => by dsimp [diffTerm]; ring
      rw [heq]; exact hgood_sum.1 d hd
    · dsimp only
      have hd₀ : R < d₀ := lt_of_lt_of_le hd₁ hle
      have heq0 : fExp V' W d₀ - fExp V W d₀ = ∑' j : ℕ, diffTerm j d₀ := by
        rw [← (hsummable_coeff V' W Finset.Subset.rfl d₀ hd₀).tsum_sub
          (hsummable_coeff V W hVV' d₀ hd₀)]
        exact tsum_congr fun j => by dsimp [diffTerm]; ring
      have heq1 : fExp V' W d₁ - fExp V W d₁ = ∑' j : ℕ, diffTerm j d₁ := by
        rw [← (hsummable_coeff V' W Finset.Subset.rfl d₁ hd₁).tsum_sub
          (hsummable_coeff V W hVV' d₁ hd₁)]
        exact tsum_congr fun j => by dsimp [diffTerm]; ring
      rw [heq0, heq1]; exact hgood_sum.2.1 d₀ d₁ hd₁ hle
    · dsimp only
      have hdθ : R < (1 - θ) * d₀ + θ * d₁ := by nlinarith
      have heqθ : fExp V' W ((1 - θ) * d₀ + θ * d₁) - fExp V W ((1 - θ) * d₀ + θ * d₁) =
          ∑' j : ℕ, diffTerm j ((1 - θ) * d₀ + θ * d₁) := by
        rw [← (hsummable_coeff V' W Finset.Subset.rfl _ hdθ).tsum_sub
          (hsummable_coeff V W hVV' _ hdθ)]
        exact tsum_congr fun j => by dsimp [diffTerm]; ring
      have heq0 : fExp V' W d₀ - fExp V W d₀ = ∑' j : ℕ, diffTerm j d₀ := by
        rw [← (hsummable_coeff V' W Finset.Subset.rfl d₀ hd₀).tsum_sub
          (hsummable_coeff V W hVV' d₀ hd₀)]
        exact tsum_congr fun j => by dsimp [diffTerm]; ring
      have heq1 : fExp V' W d₁ - fExp V W d₁ = ∑' j : ℕ, diffTerm j d₁ := by
        rw [← (hsummable_coeff V' W Finset.Subset.rfl d₁ hd₁).tsum_sub
          (hsummable_coeff V W hVV' d₁ hd₁)]
        exact tsum_congr fun j => by dsimp [diffTerm]; ring
      rw [heqθ, heq0, heq1]
      exact hgood_sum.2.2 d₀ hd₀ d₁ hd₁ θ hθ0 hθ1
  -- Identify minor V d and minor V' d - minor V d on {d > R} with IsGoodFn functions
  let ratioFn (S W : Finset GridVertex) (d : ℝ) : ℝ :=
    (d⁻¹) ^ W.card * Real.exp (fExp S W d)
  let minorGood (S : Finset GridVertex) (d : ℝ) : ℝ :=
    ∑ L ∈ pathSystemsFinset S m a b, ratioFn S (pathSysVerts L) d
  have hminor_eq_good : ∀ (S : Finset GridVertex), S ⊆ V' → ∀ d > R,
      minor S d = minorGood S d := by
    intro S hSV' d hd
    have hnormS := opNorm_gridAdjMatrix_le hm S (fun v hv => hV' v (hSV' hv))
    have hdet_pos : 0 < (latticeOp S d).det := latticeOp_det_pos (hnormS.trans_lt hd)
    dsimp only [minor]
    rw [walk_minor_identity hm S (fun v hv => hV' v (hSV' hv)) a b ha hb d hdet_pos]
    refine Finset.sum_congr rfl fun L hL => ?_
    exact hratio_eq S (pathSysVerts L) hSV' (pathSysVerts_subset (mem_pathSystemsFinset.mp hL)) d hd
  have hgood_minorV : IsGoodFn R (minorGood V) := by
    refine IsGoodFn.finset_sum (pathSystemsFinset V m a b) fun L _ => ?_
    exact ((isGoodFn_inv hR_nn).pow _).mul ((hgood_fExp V (pathSysVerts L) hVV').exp)
  have hpaths_sub : pathSystemsFinset V m a b ⊆ pathSystemsFinset V' m a b := by
    intro L hL
    rw [mem_pathSystemsFinset] at hL ⊢
    refine ⟨fun i => ?_, hL.2⟩
    rcases hL.1 i with ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, h2, h3, fun v hv => hVV' (h4 v hv), h5⟩
  let diffGood (d : ℝ) : ℝ :=
    (∑ L ∈ pathSystemsFinset V m a b,
      (d⁻¹) ^ (pathSysVerts L).card * Real.exp (fExp V (pathSysVerts L) d) *
        (Real.exp (fExp V' (pathSysVerts L) d - fExp V (pathSysVerts L) d) - 1)) +
    (∑ L ∈ pathSystemsFinset V' m a b \ pathSystemsFinset V m a b,
      ratioFn V' (pathSysVerts L) d)
  have hgood_diff : IsGoodFn R diffGood := by
    refine IsGoodFn.add ?_ ?_
    · refine IsGoodFn.finset_sum _ fun L _ => ?_
      exact (((isGoodFn_inv hR_nn).pow _).mul ((hgood_fExp V (pathSysVerts L) hVV').exp)).mul
        ((hgood_fExp_diff (pathSysVerts L)).exp_sub_one)
    · refine IsGoodFn.finset_sum _ fun L _ => ?_
      exact ((isGoodFn_inv hR_nn).pow _).mul ((hgood_fExp V' (pathSysVerts L) Finset.Subset.rfl).exp)
  have hdiff_eq_good : ∀ d > R, minor V' d - minor V d = diffGood d := by
    intro d hd
    rw [hminor_eq_good V' Finset.Subset.rfl d hd, hminor_eq_good V hVV' d hd]
    dsimp only [minorGood, diffGood]
    rw [← Finset.sum_sdiff hpaths_sub]
    have hsplit :
        (∑ L ∈ pathSystemsFinset V' m a b \ pathSystemsFinset V m a b, ratioFn V' (pathSysVerts L) d +
         ∑ L ∈ pathSystemsFinset V m a b, ratioFn V' (pathSysVerts L) d) -
         ∑ L ∈ pathSystemsFinset V m a b, ratioFn V (pathSysVerts L) d =
        (∑ L ∈ pathSystemsFinset V m a b, (ratioFn V' (pathSysVerts L) d - ratioFn V (pathSysVerts L) d)) +
        (∑ L ∈ pathSystemsFinset V' m a b \ pathSystemsFinset V m a b, ratioFn V' (pathSysVerts L) d) := by
      rw [Finset.sum_sub_distrib]
      ring
    rw [hsplit]
    congr 1
    refine Finset.sum_congr rfl fun L _ => ?_
    dsimp only [ratioFn]
    have hexp_add : Real.exp (fExp V' (pathSysVerts L) d) =
        Real.exp (fExp V (pathSysVerts L) d) *
          Real.exp (fExp V' (pathSysVerts L) d - fExp V (pathSysVerts L) d) := by
      rw [← Real.exp_add, add_sub_cancel]
    rw [hexp_add]
    ring
  -- Read off all 4 conclusions from hgood_minorV and hgood_diff!
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hminor_eq_good V hVV' d₀ hd₀]
    exact hgood_minorV.1 d₀ hd₀
  · have hnn : 0 ≤ minor V' d₀ - minor V d₀ := by
      rw [hdiff_eq_good d₀ hd₀]
      exact hgood_diff.1 d₀ hd₀
    linarith
  · intro hle
    refine ⟨?_, ?_⟩
    · rw [hminor_eq_good V hVV' d₀ hd₀, hminor_eq_good V hVV' d₁ hd₁]
      exact hgood_minorV.2.1 d₀ d₁ hd₁ hle
    · rw [hdiff_eq_good d₀ hd₀, hdiff_eq_good d₁ hd₁]
      exact hgood_diff.2.1 d₀ d₁ hd₁ hle
  · intro θ hθ0 hθ1
    have hdθ : R < (1 - θ) * d₀ + θ * d₁ := by nlinarith
    refine ⟨?_, ?_⟩
    · rw [hminor_eq_good V hVV' _ hdθ, hminor_eq_good V hVV' d₀ hd₀, hminor_eq_good V hVV' d₁ hd₁]
      exact hgood_minorV.2.2 d₀ hd₀ d₁ hd₁ θ hθ0 hθ1
    · rw [hdiff_eq_good _ hdθ, hdiff_eq_good d₀ hd₀, hdiff_eq_good d₁ hd₁]
      exact hgood_diff.2.2 d₀ hd₀ d₁ hd₁ θ hθ0 hθ1

/-- Section 6 vertex quadrature error on a right triangle of leg length `h > 0`:
for affine functions `v, w` on the reference right triangle `T_h = {(x, y) : x ≥ 0, y ≥ 0, x + y ≤ h}`,
the difference between the vertex quadrature `(h² / 6) (v(0,0)w(0,0) + v(h,0)w(h,0) + v(0,h)w(0,h))`
and the exact integral `∫_{T_h} v w` is bounded by
`h² * √(∫_{T_h} |∇v|²) * √(∫_{T_h} |∇w|²)`. -/
theorem triangle_vertex_quadrature_error {h : ℝ} (hh : 0 < h)
    (v₀ v₁ v₂ w₀ w₁ w₂ : ℝ) :
    let qVert := (h ^ 2 / 6) * (v₀ * w₀ + v₁ * w₁ + v₂ * w₂)
    let qExact := (h ^ 2 / 24) *
      (2 * v₀ * w₀ + 2 * v₁ * w₁ + 2 * v₂ * w₂ +
        v₀ * w₁ + v₁ * w₀ + v₀ * w₂ + v₂ * w₀ + v₁ * w₂ + v₂ * w₁)
    let gradNormV := Real.sqrt (((v₁ - v₀) ^ 2 + (v₂ - v₀) ^ 2) / 2)
    let gradNormW := Real.sqrt (((w₁ - w₀) ^ 2 + (w₂ - w₀) ^ 2) / 2)
    |qVert - qExact| ≤ h ^ 2 * gradNormV * gradNormW := by
  intro qVert qExact gradNormV gradNormW
  let a₁ := v₁ - v₀
  let a₂ := v₂ - v₀
  let b₁ := w₁ - w₀
  let b₂ := w₂ - w₀
  have hdiff : qVert - qExact = (h ^ 2 / 24) * (2 * a₁ * b₁ + 2 * a₂ * b₂ - a₁ * b₂ - a₂ * b₁) := by
    dsimp [qVert, qExact, a₁, a₂, b₁, b₂]
    ring
  have hrhs_nn : 0 ≤ h ^ 2 * gradNormV * gradNormW := by
    dsimp [gradNormV, gradNormW]; positivity
  have hsq : (qVert - qExact) ^ 2 ≤ (h ^ 2 * gradNormV * gradNormW) ^ 2 := by
    have hV_sq : gradNormV ^ 2 = (a₁ ^ 2 + a₂ ^ 2) / 2 :=
      Real.sq_sqrt (by positivity)
    have hW_sq : gradNormW ^ 2 = (b₁ ^ 2 + b₂ ^ 2) / 2 :=
      Real.sq_sqrt (by positivity)
    have hrhs_sq : (h ^ 2 * gradNormV * gradNormW) ^ 2 =
        (h ^ 4 / 4) * ((a₁ ^ 2 + a₂ ^ 2) * (b₁ ^ 2 + b₂ ^ 2)) := by
      calc (h ^ 2 * gradNormV * gradNormW) ^ 2
          = (h ^ 2) ^ 2 * gradNormV ^ 2 * gradNormW ^ 2 := by ring
        _ = (h ^ 2) ^ 2 * ((a₁ ^ 2 + a₂ ^ 2) / 2) * ((b₁ ^ 2 + b₂ ^ 2) / 2) := by
            rw [hV_sq, hW_sq]
        _ = (h ^ 4 / 4) * ((a₁ ^ 2 + a₂ ^ 2) * (b₁ ^ 2 + b₂ ^ 2)) := by ring
    rw [hdiff, hrhs_sq]
    have hcs : (2 * a₁ * b₁ + 2 * a₂ * b₂ - a₁ * b₂ - a₂ * b₁) ^ 2 ≤
        144 * ((a₁ ^ 2 + a₂ ^ 2) * (b₁ ^ 2 + b₂ ^ 2)) := by
      have h1 : 0 ≤ (a₁ ^ 2 + a₂ ^ 2) * (b₁ ^ 2 + b₂ ^ 2) := by positivity
      have h2 : 0 ≤ (a₁ * b₂ - a₂ * b₁) ^ 2 := sq_nonneg _
      have h3 : 0 ≤ (a₁ * b₁ - a₂ * b₂) ^ 2 := sq_nonneg _
      have h4 : 0 ≤ (a₁ * b₁ + a₂ * b₂ + a₁ * b₂ + a₂ * b₁) ^ 2 := sq_nonneg _
      nlinarith
    have hh4 : 0 ≤ h ^ 4 := by positivity
    nlinarith
  rw [← sq_abs (qVert - qExact)] at hsq
  exact le_of_sq_le_sq hsq hrhs_nn

end SlabTransmission.LatticeLGV
end
