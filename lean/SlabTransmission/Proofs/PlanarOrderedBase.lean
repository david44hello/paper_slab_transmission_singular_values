-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SlabTransmission.Defs.Statements
public import SlabTransmission.Proofs.LatticeLGV
public import SlabTransmission.Proofs.SingularValues
public import SlabTransmission.Proofs.SingularValuesFinDim
public import SlabTransmission.Proofs.Rearrangement
public import SlabTransmission.Proofs.EndOperators
public import SlabTransmission.Proofs.SobolevSlab
public import SlabTransmission.Proofs.SobolevTrace
public import SlabTransmission.Proofs.EndComparison
public import SlabTransmission.Proofs.BoxFreeLimit
public import SlabTransmission.Proofs.FreeSlab
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow

@[expose] public section

open MeasureTheory Set Filter Topology Real Classical
open scoped ENNReal ContDiff RealInnerProductSpace Matrix BigOperators Convolution

noncomputable section

namespace SlabTransmission.PlanarOrdered

open SlabTransmission.SingularValues
open SlabTransmission.SingularValuesFinDim
open SlabTransmission.Rearrangement
open SlabTransmission.EndOperators
open SlabTransmission.SobolevSlab
open SlabTransmission.SobolevTrace
open SlabTransmission.EndComparison
open SlabTransmission.BoxEigenbasis
open SlabTransmission.BoxPairing
open SlabTransmission.BoxFreeLimit
open SlabTransmission.FreeSlab
open SlabTransmission.LatticeLGV

/-! ## Section 0. Auxiliary Helpers: `Euc 1 ≃ ℝ`, `ApproxFinRank`, Exterior Powers, and Rapid Decay of `U` -/

lemma continuous_finset_sum' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    convert h1.add h2 using 1; ext x; simp [Finset.sum_insert ha]

lemma integrable_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact (h1.add h2).congr (.of_forall fun x => by simp [Finset.sum_insert ha])

lemma integral_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := integrable_finset_sum' s (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [heq, integral_add h1 h2, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha]

lemma tendsto_finset_sum' {α ι : Type*} {l : Filter α}
    (s : Finset ι) {f : ι → α → ℝ} {g : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, g i)) := by
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    simpa [Finset.sum_insert ha] using h1.add h2

lemma bessel_sum_sq_le {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (s : Finset ι) {e : ι → H} (he : Orthonormal ℝ e) (v : H) :
    ∑ i ∈ s, ⟪e i, v⟫ ^ 2 ≤ ‖v‖ ^ 2 := by
  have hnn : 0 ≤ ‖v - ∑ i ∈ s, ⟪e i, v⟫ • e i‖ ^ 2 := sq_nonneg _
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_self_eq_norm_sq] at hnn
  have h1 : ⟪v, ∑ i ∈ s, ⟪e i, v⟫ • e i⟫ = ∑ i ∈ s, ⟪e i, v⟫ ^ 2 := by
    rw [inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_right, real_inner_comm, sq]
  have h2 : ⟪∑ i ∈ s, ⟪e i, v⟫ • e i, v⟫ = ∑ i ∈ s, ⟪e i, v⟫ ^ 2 := by
    rw [real_inner_comm, h1]
  have h3 : ⟪∑ i ∈ s, ⟪e i, v⟫ • e i, ∑ i ∈ s, ⟪e i, v⟫ • e i⟫ = ∑ i ∈ s, ⟪e i, v⟫ ^ 2 := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, he.1 i, one_pow, mul_one, sq]
    · intro j _ hji; rw [real_inner_smul_left, real_inner_smul_right, he.2 hji.symm, mul_zero, mul_zero]
    · intro hni; exact absurd hi hni
  linarith

lemma cos_mul_cos' (a b : ℝ) :
    Real.cos a * Real.cos b = (Real.cos (a + b) + Real.cos (a - b)) / 2 := by
  rw [Real.cos_add, Real.cos_sub]; ring

lemma sin_mul_sin' (a b : ℝ) :
    Real.sin a * Real.sin b = (Real.cos (a - b) - Real.cos (a + b)) / 2 := by
  rw [Real.cos_sub, Real.cos_add]; ring

/-- Canonical measurable equivalence `Euc 1 ≃ᵐ ℝ` given by `y ↦ y 0`. -/
def euc1MeasEquiv : Euc 1 ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

lemma euc1MeasEquiv_apply (y : Euc 1) : euc1MeasEquiv y = y 0 := rfl

lemma euc1MeasEquiv_symm_apply (x : ℝ) :
    euc1MeasEquiv.symm x = WithLp.toLp 2 (fun _ : Fin 1 => x) := rfl

lemma volume_preserving_euc1MeasEquiv :
    MeasurePreserving euc1MeasEquiv (volume : Measure (Euc 1)) (volume : Measure ℝ) :=
  (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))

lemma norm_euc1 (y : Euc 1) : ‖y‖ = |y 0| := by
  rw [EuclideanSpace.norm_eq]
  simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

lemma inner_euc1 (x y : Euc 1) : ⟪x, y⟫ = x 0 * y 0 := by
  rw [PiLp.inner_apply]
  simp [RCLike.inner_apply, mul_comm]

lemma euc1_ext {x y : Euc 1} (h : x 0 = y 0) : x = y := by
  ext i
  have hi : i = 0 := Subsingleton.elim i 0
  rw [hi, h]

/-- `ApproxFinRank` is preserved under composition with bounded linear maps. -/
lemma approxFinRank_comp_left {H₁ H₂ H₃ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    [NormedAddCommGroup H₃] [InnerProductSpace ℝ H₃] [CompleteSpace H₃]
    (A : H₂ →L[ℝ] H₃) {B : H₁ →L[ℝ] H₂} (hB : ApproxFinRank B) :
    ApproxFinRank (A.comp B) := by
  intro ε hε
  obtain ⟨F, hF_fd, hF_norm⟩ := hB (ε / (‖A‖ + 1)) (by positivity)
  refine ⟨A.comp F, ?_, ?_⟩
  · have hsub : LinearMap.range (A.comp F).toLinearMap =
        Submodule.map A.toLinearMap (LinearMap.range F.toLinearMap) := by
      ext y; simp [Submodule.mem_map]
    rw [hsub]
    have : FiniteDimensional ℝ (LinearMap.range F.toLinearMap) := hF_fd
    infer_instance
  · have hdiff : A.comp B - A.comp F = A.comp (B - F) := by ext x; simp
    rw [hdiff]
    calc ‖A.comp (B - F)‖ ≤ ‖A‖ * ‖B - F‖ := A.opNorm_comp_le _
      _ ≤ (‖A‖ + 1) * ‖B - F‖ := by nlinarith [norm_nonneg (B - F)]
      _ < (‖A‖ + 1) * (ε / (‖A‖ + 1)) := mul_lt_mul_of_pos_left hF_norm (by positivity)
      _ = ε := by field_simp

lemma approxFinRank_comp_right {H₁ H₂ H₃ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    [NormedAddCommGroup H₃] [InnerProductSpace ℝ H₃] [CompleteSpace H₃]
    {A : H₂ →L[ℝ] H₃} (hA : ApproxFinRank A) (B : H₁ →L[ℝ] H₂) :
    ApproxFinRank (A.comp B) := by
  intro ε hε
  obtain ⟨F, hF_fd, hF_norm⟩ := hA (ε / (‖B‖ + 1)) (by positivity)
  refine ⟨F.comp B, ?_, ?_⟩
  · have hsub : LinearMap.range (F.comp B).toLinearMap ≤ LinearMap.range F.toLinearMap := by
      rintro y ⟨x, rfl⟩; exact ⟨B x, rfl⟩
    have : FiniteDimensional ℝ (LinearMap.range F.toLinearMap) := hF_fd
    exact Submodule.finiteDimensional_of_le hsub
  · have hdiff : A.comp B - F.comp B = (A - F).comp B := by ext x; simp
    rw [hdiff]
    calc ‖(A - F).comp B‖ ≤ ‖A - F‖ * ‖B‖ := (A - F).opNorm_comp_le B
      _ ≤ ‖A - F‖ * (‖B‖ + 1) := by nlinarith [norm_nonneg (A - F)]
      _ < (ε / (‖B‖ + 1)) * (‖B‖ + 1) := mul_lt_mul_of_pos_right hF_norm (by positivity)
      _ = ε := by field_simp

lemma restrictedTransmissionOp_approxFinRank {k : ℕ} (hk : 1 ≤ k) {E l : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) {O O' : Set (SlabPoint k)}
    (hO' : IsBoundedOpenSlab k l O') (hOO' : O ⊆ O') :
    ApproxFinRank (restrictedTransmissionOp k E l O O' hOO') := by
  unfold restrictedTransmissionOp
  exact approxFinRank_comp_left _ (approxFinRank_comp_right (transmissionOp_approxFinRank hk hl hE hO') _)

/-- Any `ApproxFinRank` operator has singular values tending to `0`. -/
lemma tendsto_singularValue_zero_of_approxFinRank {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {T : H₁ →L[ℝ] H₂} (hT : ApproxFinRank T) :
    Tendsto (singularValue T) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨F, hF_fd, hF_norm⟩ := hT ε hε
  refine ⟨Module.finrank ℝ (LinearMap.range F.toLinearMap), fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (singularValue_nonneg T n)]
  exact (SingularValuesBasic.singularValue_le_opNorm_sub hF_fd hn).trans_lt hF_norm

/-- Continuity of `singProd` under operator-norm convergence. -/
lemma tendsto_singProd_of_opNorm_tendsto {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {A : ℕ → H₁ →L[ℝ] H₂} {T : H₁ →L[ℝ] H₂}
    (hA : Tendsto (fun m => ‖A m - T‖) atTop (𝓝 0)) (n : ℕ) :
    Tendsto (fun m => singProd (A m) n) atTop (𝓝 (singProd T n)) := by
  induction n with
  | zero => simp [singProd]
  | succ k ih =>
    have hstep : ∀ m, singProd (A m) (k + 1) = singProd (A m) k * singularValue (A m) k :=
      fun m => Finset.prod_range_succ _ k
    have hstepT : singProd T (k + 1) = singProd T k * singularValue T k :=
      Finset.prod_range_succ _ k
    simp_rw [hstep, hstepT]
    refine ih.mul ?_
    rw [Metric.tendsto_atTop] at hA ⊢
    intro ε hε
    obtain ⟨K, hK⟩ := hA ε hε
    refine ⟨K, fun m hm => ?_⟩
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (abs_singularValue_sub_le (A m) T k)
      (by simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hK m hm)

/-- Continuity of `singularValue` under operator-norm convergence. -/
lemma tendsto_singularValue_of_opNorm_tendsto {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {A : ℕ → H₁ →L[ℝ] H₂} {T : H₁ →L[ℝ] H₂}
    (hA : Tendsto (fun m => ‖A m - T‖) atTop (𝓝 0)) (j : ℕ) :
    Tendsto (fun m => singularValue (A m) j) atTop (𝓝 (singularValue T j)) := by
  rw [Metric.tendsto_atTop] at hA ⊢
  intro ε hε
  obtain ⟨K, hK⟩ := hA ε hε
  refine ⟨K, fun m hm => ?_⟩
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (abs_singularValue_sub_le (A m) T j)
    (by simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hK m hm)

/-- Entry of the `n`-th compound matrix of an `m × p` matrix `A`. -/
def compoundEntry {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℝ) (n : ℕ)
    (i : Fin (Fintype.card (Set.powersetCard (Fin m) n)))
    (j : Fin (Fintype.card (Set.powersetCard (Fin p) n))) : ℝ :=
  let fi : Fin n ↪o Fin m :=
    Set.powersetCard.ofFinEmbEquiv.symm ((Fintype.equivFin (Set.powersetCard (Fin m) n)).symm i)
  let fj : Fin n ↪o Fin p :=
    Set.powersetCard.ofFinEmbEquiv.symm ((Fintype.equivFin (Set.powersetCard (Fin p) n)).symm j)
  (Matrix.of fun r c : Fin n => A (fi r) (fj c)).det

/-- Compound matrix of an `m × p` matrix `A` of order `n`: entries are the ordered `n × n` minors. -/
def compoundMatrix {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℝ) (n : ℕ) :
    Matrix (Fin (Fintype.card (Set.powersetCard (Fin m) n)))
           (Fin (Fintype.card (Set.powersetCard (Fin p) n))) ℝ :=
  Matrix.of (compoundEntry A n)

/-- The `n`-th singular value product of a matrix `A` equals the Euclidean operator norm of its
`n`-th compound matrix `compoundMatrix A n`. -/
theorem singProd_matrix_eq_opNorm_compoundMatrix {m p : ℕ} (A : Matrix (Fin m) (Fin p) ℝ) (n : ℕ) :
    singProd (Matrix.toEuclideanLin A).toContinuousLinearMap n =
      ‖(Matrix.toEuclideanLin (compoundMatrix A n)).toContinuousLinearMap‖ := by
  let L := (Matrix.toEuclideanLin A).toContinuousLinearMap
  rw [← opNorm_exteriorPower_eq_singProd L n]
  let eP_base : OrthonormalBasis (Fin p) ℝ (Euc p) := EuclideanSpace.basisFun (Fin p) ℝ
  let eM_base : OrthonormalBasis (Fin m) ℝ (Euc m) := EuclideanSpace.basisFun (Fin m) ℝ
  let bP := eP_base.exteriorPower n
  let bM := eM_base.exteriorPower n
  let eqP : Set.powersetCard (Fin p) n ≃ Fin (Fintype.card (Set.powersetCard (Fin p) n)) :=
    Fintype.equivFin _
  let eqM : Set.powersetCard (Fin m) n ≃ Fin (Fintype.card (Set.powersetCard (Fin m) n)) :=
    Fintype.equivFin _
  let bP' : OrthonormalBasis (Fin (Fintype.card (Set.powersetCard (Fin p) n))) ℝ (⋀[ℝ]^n (Euc p)) :=
    bP.reindex eqP
  let bM' : OrthonormalBasis (Fin (Fintype.card (Set.powersetCard (Fin m) n))) ℝ (⋀[ℝ]^n (Euc m)) :=
    bM.reindex eqM
  let M : ⋀[ℝ]^n (Euc p) →L[ℝ] ⋀[ℝ]^n (Euc m) := (exteriorPower.map n L.toLinearMap).toContinuousLinearMap
  have hcomp : ∀ x : Euc (Fintype.card (Set.powersetCard (Fin p) n)),
      bM'.repr (M (bP'.repr.symm x)) = (Matrix.toEuclideanLin (compoundMatrix A n)).toContinuousLinearMap x := by
    intro x
    ext i
    rw [OrthonormalBasis.repr_apply_apply]
    have hx : bP'.repr.symm x = ∑ j, x j • bP' j := (bP'.sum_repr' (bP'.repr.symm x)).symm.trans (by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← OrthonormalBasis.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply])
    rw [hx, map_sum, inner_sum]
    change ∑ j, ⟪bM' i, M (x.ofLp j • bP' j)⟫ = (compoundMatrix A n *ᵥ x.ofLp) i
    simp only [Matrix.mulVec, dotProduct, compoundMatrix, Matrix.of_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul]
    have hsmul : ⟪bM' i, x.ofLp j • M (bP' j)⟫ = x.ofLp j * ⟪bM' i, M (bP' j)⟫ :=
      real_inner_smul_right _ _ _
    rw [hsmul, mul_comm]
    congr 1
    have hbM : bM' i = exteriorPower.ιMulti_family ℝ n eM_base (eqM.symm i) := by
      dsimp only [bM']; rw [OrthonormalBasis.reindex_apply]
      change (bM.toBasis : _ → _) (eqM.symm i) = _
      rw [OrthonormalBasis.toBasis_exteriorPower, exteriorPower.coe_basis, OrthonormalBasis.coe_toBasis]
    have hbP : bP' j = exteriorPower.ιMulti_family ℝ n eP_base (eqP.symm j) := by
      dsimp only [bP']; rw [OrthonormalBasis.reindex_apply]
      change (bP.toBasis : _ → _) (eqP.symm j) = _
      rw [OrthonormalBasis.toBasis_exteriorPower, exteriorPower.coe_basis, OrthonormalBasis.coe_toBasis]
    change ⟪bM' i, exteriorPower.map n L.toLinearMap (bP' j)⟫ = _
    rw [hbM, hbP, exteriorPower.map_apply_ιMulti_family]
    simp only [exteriorPower.ιMulti_family, exteriorPower.inner_ιMulti_ιMulti, Function.comp_apply]
    dsimp only [compoundEntry]
    rw [← Matrix.det_transpose]
    congr 1
    ext r c
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    change ⟪eM_base (Set.powersetCard.ofFinEmbEquiv.symm (eqM.symm i) r),
        (Matrix.toEuclideanLin A) (eP_base (Set.powersetCard.ofFinEmbEquiv.symm (eqP.symm j) c))⟫ = _
    have hinner_basis : ∀ (a : Fin m) (b : Fin p),
        ⟪eM_base a, (Matrix.toEuclideanLin A) (eP_base b)⟫ = A a b := by
      intro a b
      rw [PiLp.inner_apply]
      have heM : ∀ k : Fin m, (eM_base a).ofLp k = if k = a then 1 else 0 := fun k => by
        simp [eM_base, EuclideanSpace.basisFun_apply, Pi.single_apply]
      have heP : ∀ k : Fin p, (eP_base b).ofLp k = if k = b then 1 else 0 := fun k => by
        simp [eP_base, EuclideanSpace.basisFun_apply, Pi.single_apply]
      rw [Finset.sum_eq_single a]
      · simp only [RCLike.inner_apply, conj_trivial, heM a, ↓reduceIte, mul_one]
        change (A *ᵥ (eP_base b).ofLp) a = A a b
        simp only [Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single b]
        · simp [heP b]
        · intro k _ hkb; simp [heP k, hkb]
        · intro hb; exact absurd (Finset.mem_univ b) hb
      · intro k _ hka; simp [RCLike.inner_apply, conj_trivial, heM k, hka]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    exact hinner_basis _ _
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound M (norm_nonneg _) fun w => ?_
    have h1 : ‖M w‖ = ‖bM'.repr (M (bP'.repr.symm (bP'.repr w)))‖ := by
      rw [LinearIsometryEquiv.symm_apply_apply, bM'.repr.norm_map]
    rw [h1, hcomp (bP'.repr w)]
    calc ‖(Matrix.toEuclideanLin (compoundMatrix A n)).toContinuousLinearMap (bP'.repr w)‖
        ≤ ‖(Matrix.toEuclideanLin (compoundMatrix A n)).toContinuousLinearMap‖ * ‖bP'.repr w‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖(Matrix.toEuclideanLin (compoundMatrix A n)).toContinuousLinearMap‖ * ‖w‖ := by
          rw [bP'.repr.norm_map]
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun x => ?_
    rw [← hcomp x, bM'.repr.norm_map]
    calc ‖M (bP'.repr.symm x)‖ ≤ ‖M‖ * ‖bP'.repr.symm x‖ := M.le_opNorm _
      _ = ‖M‖ * ‖x‖ := by rw [bP'.repr.symm.norm_map]

/-! ### Bounded continuous kernel operators on `L2Section 1 S₀ →L[ℝ] L2Section 1 Sₗ` -/

def kernelOpFun {S₀ : Set (Euc 1)} (Sₗ : Set (Euc 1)) (K : Euc 1 → Euc 1 → ℝ)
    (f : L2Section 1 S₀) (y : Euc 1) : ℝ :=
  Sₗ.indicator (fun y => ∫ y' : Euc 1, K y y' * (f : Euc 1 → ℝ) y') y

lemma kernelOpFun_integrable_inner {S₀ Sₗ : Set (Euc 1)}
    (hS₀_meas : MeasurableSet S₀) (hS₀_fin : volume S₀ < ⊤)
    (K : Euc 1 → Euc 1 → ℝ) (hK_cont : Continuous (Function.uncurry K))
    (M : ℝ) (hM : 0 ≤ M) (hK_bd : ∀ y ∈ Sₗ, ∀ y' ∈ S₀, |K y y'| ≤ M)
    (f : L2Section 1 S₀) {y : Euc 1} (hy : y ∈ Sₗ) :
    Integrable (fun y' : Euc 1 => K y y' * (f : Euc 1 → ℝ) y') := by
  have hL1_f := integral_abs_le_sqrt_area_mul_norm hS₀_fin hS₀_meas f
  refine (hL1_f.1.const_mul M).mono'
    (((hK_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable (f : L2Plane 1))) ?_
  filter_upwards [f.2] with y' hy'
  by_cases hmem : y' ∈ S₀
  · rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hK_bd y hy y' hmem) (abs_nonneg _)
  · rw [hy' hmem, mul_zero, norm_zero]; positivity

lemma kernelOpFun_pt_le {S₀ Sₗ : Set (Euc 1)}
    (hS₀_meas : MeasurableSet S₀) (hS₀_fin : volume S₀ < ⊤)
    (K : Euc 1 → Euc 1 → ℝ) (hK_cont : Continuous (Function.uncurry K))
    (M : ℝ) (hM : 0 ≤ M) (hK_bd : ∀ y ∈ Sₗ, ∀ y' ∈ S₀, |K y y'| ≤ M)
    (f : L2Section 1 S₀) (y : Euc 1) :
    |kernelOpFun Sₗ K f y| ≤ Sₗ.indicator (fun _ => M * Real.sqrt (volume S₀).toReal * ‖f‖) y := by
  have hL1_f := integral_abs_le_sqrt_area_mul_norm hS₀_fin hS₀_meas f
  by_cases hy : y ∈ Sₗ
  · simp only [kernelOpFun, Set.indicator_of_mem hy]
    calc |∫ y' : Euc 1, K y y' * (f : Euc 1 → ℝ) y'|
        ≤ ∫ y' : Euc 1, |K y y' * (f : Euc 1 → ℝ) y'| := abs_integral_le_integral_abs
      _ ≤ ∫ y' : Euc 1, M * |(f : Euc 1 → ℝ) y'| := by
          refine integral_mono_ae (kernelOpFun_integrable_inner hS₀_meas hS₀_fin K hK_cont M hM hK_bd f hy).norm
            (hL1_f.1.const_mul M) ?_
          filter_upwards [f.2] with y' hy'
          by_cases hmem : y' ∈ S₀
          · rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hK_bd y hy y' hmem) (abs_nonneg _)
          · rw [hy' hmem, mul_zero, abs_zero]; positivity
      _ = M * ∫ y' : Euc 1, |(f : Euc 1 → ℝ) y'| := integral_const_mul _ _
      _ ≤ M * (Real.sqrt (volume S₀).toReal * ‖f‖) := mul_le_mul_of_nonneg_left hL1_f.2 hM
      _ = M * Real.sqrt (volume S₀).toReal * ‖f‖ := by ring
  · simp [kernelOpFun, hy]

lemma kernelOpFun_memLp {S₀ Sₗ : Set (Euc 1)}
    (hS₀_meas : MeasurableSet S₀) (hS₀_fin : volume S₀ < ⊤)
    (hSₗ_meas : MeasurableSet Sₗ) (hSₗ_fin : volume Sₗ < ⊤)
    (K : Euc 1 → Euc 1 → ℝ) (hK_cont : Continuous (Function.uncurry K))
    (M : ℝ) (hM : 0 ≤ M) (hK_bd : ∀ y ∈ Sₗ, ∀ y' ∈ S₀, |K y y'| ≤ M)
    (f : L2Section 1 S₀) : MemLp (kernelOpFun Sₗ K f) 2 volume := by
  have hTf_meas : AEStronglyMeasurable (kernelOpFun Sₗ K f) volume := by
    have hmeas_prod : AEStronglyMeasurable
        (fun p : Euc 1 × Euc 1 => Sₗ.indicator (fun y => K y p.2 * (f : Euc 1 → ℝ) p.2) p.1)
        ((volume : Measure (Euc 1)).prod (volume : Measure (Euc 1))) := by
      have h1 : AEStronglyMeasurable (fun p : Euc 1 × Euc 1 => K p.1 p.2 * (f : Euc 1 → ℝ) p.2)
          ((volume : Measure (Euc 1)).prod (volume : Measure (Euc 1))) :=
        hK_cont.aestronglyMeasurable.mul ((Lp.aestronglyMeasurable (f : L2Plane 1)).comp_snd)
      have hrew : (fun p : Euc 1 × Euc 1 => Sₗ.indicator (fun y => K y p.2 * (f : Euc 1 → ℝ) p.2) p.1) =
          (Sₗ ×ˢ (Set.univ : Set (Euc 1))).indicator (fun p => K p.1 p.2 * (f : Euc 1 → ℝ) p.2) := by
        ext ⟨y, y'⟩; by_cases hy : y ∈ Sₗ <;> simp [hy]
      rw [hrew]
      exact h1.indicator (hSₗ_meas.prod MeasurableSet.univ)
    refine hmeas_prod.integral_prod_right'.congr (Eventually.of_forall fun y => ?_)
    dsimp only [kernelOpFun]; by_cases hy : y ∈ Sₗ <;> simp [hy]
  refine (memLp_indicator_const 2 hSₗ_meas.nullMeasurableSet
    (M * Real.sqrt (volume S₀).toReal * ‖f‖) (Or.inr hSₗ_fin.ne)).mono' hTf_meas ?_
  refine Eventually.of_forall fun y => ?_
  have h2 := kernelOpFun_pt_le hS₀_meas hS₀_fin K hK_cont M hM hK_bd f y
  rw [Real.norm_eq_abs]
  by_cases hy : y ∈ Sₗ
  · simp only [Set.indicator_of_mem hy, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ M * Real.sqrt (volume S₀).toReal * ‖f‖)] at h2 ⊢
    exact h2
  · simp only [Set.indicator_of_notMem hy, norm_zero] at h2 ⊢
    exact h2

/-- Construct a bounded integral operator `L2Section 1 S₀ →L[ℝ] L2Section 1 Sₗ` from a continuous
bounded kernel `K : Euc 1 → Euc 1 → ℝ`, when `S₀, Sₗ` have finite measure. -/
def kernelOpCLM {S₀ Sₗ : Set (Euc 1)}
    (hS₀_meas : MeasurableSet S₀) (hS₀_fin : volume S₀ < ⊤)
    (hSₗ_meas : MeasurableSet Sₗ) (hSₗ_fin : volume Sₗ < ⊤)
    (K : Euc 1 → Euc 1 → ℝ) (hK_cont : Continuous (Function.uncurry K))
    (M : ℝ) (hM : 0 ≤ M) (hK_bd : ∀ y ∈ Sₗ, ∀ y' ∈ S₀, |K y y'| ≤ M) :
    L2Section 1 S₀ →L[ℝ] L2Section 1 Sₗ :=
  let toSec (f : L2Section 1 S₀) : L2Section 1 Sₗ :=
    ⟨(kernelOpFun_memLp hS₀_meas hS₀_fin hSₗ_meas hSₗ_fin K hK_cont M hM hK_bd f).toLp (kernelOpFun Sₗ K f), by
      show ∀ᵐ y ∂volume, y ∉ Sₗ →
        ((kernelOpFun_memLp hS₀_meas hS₀_fin hSₗ_meas hSₗ_fin K hK_cont M hM hK_bd f).toLp (kernelOpFun Sₗ K f) :
          Euc 1 → ℝ) y = 0
      filter_upwards [MemLp.coeFn_toLp (kernelOpFun_memLp hS₀_meas hS₀_fin hSₗ_meas hSₗ_fin K hK_cont M hM hK_bd f)]
        with y hy hyS
      rw [hy]; exact Set.indicator_of_notMem hyS _⟩
  LinearMap.mkContinuous
    { toFun := toSec
      map_add' := fun f₁ f₂ => by
        ext1; apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (kernelOpFun_memLp hS₀_meas hS₀_fin hSₗ_meas hSₗ_fin K hK_cont M hM hK_bd (f₁ + f₂)),
          Lp.coeFn_add (toSec f₁ : L2Plane 1) (toSec f₂ : L2Plane 1),
          MemLp.coeFn_toLp (kernelOpFun_memLp hS₀_meas hS₀_fin hSₗ_meas hSₗ_fin K hK_cont M hM hK_bd f₁),
          MemLp.coeFn_toLp (kernelOpFun_memLp hS₀_meas hS₀_fin hSₗ_meas hSₗ_fin K hK_cont M hM hK_bd f₂)]
          with y h12 hadd h1 h2
        change ((kernelOpFun_memLp hS₀_meas hS₀_fin hSₗ_meas hSₗ_fin K hK_cont M hM hK_bd (f₁ + f₂)).toLp _ :
          Euc 1 → ℝ) y = ((toSec f₁ : L2Plane 1) + (toSec f₂ : L2Plane 1)) y
        rw [h12, hadd, Pi.add_apply, h1, h2]
        by_cases hy : y ∈ Sₗ
        · simp only [kernelOpFun, Set.indicator_of_mem hy]
          rw [← integral_add (kernelOpFun_integrable_inner hS₀_meas hS₀_fin K hK_cont M hM hK_bd f₁ hy)
            (kernelOpFun_integrable_inner hS₀_meas hS₀_fin K hK_cont M hM hK_bd f₂ hy)]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_add (f₁ : L2Plane 1) (f₂ : L2Plane 1)] with y' hy'
          change K y y' * ((f₁ : L2Plane 1) + (f₂ : L2Plane 1)) y' = _
          rw [hy', Pi.add_apply, mul_add]
        · simp [kernelOpFun, hy]
      map_smul' := fun c f => by
        ext1; apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (kernelOpFun_memLp hS₀_meas hS₀_fin hSₗ_meas hSₗ_fin K hK_cont M hM hK_bd (c • f)),
          Lp.coeFn_smul c (toSec f : L2Plane 1),
          MemLp.coeFn_toLp (kernelOpFun_memLp hS₀_meas hS₀_fin hSₗ_meas hSₗ_fin K hK_cont M hM hK_bd f)]
          with y hcf hsmul hf
        change ((kernelOpFun_memLp hS₀_meas hS₀_fin hSₗ_meas hSₗ_fin K hK_cont M hM hK_bd (c • f)).toLp _ :
          Euc 1 → ℝ) y = (c • (toSec f : L2Plane 1)) y
        rw [hcf, hsmul, Pi.smul_apply, smul_eq_mul, hf]
        by_cases hy : y ∈ Sₗ
        · simp only [kernelOpFun, Set.indicator_of_mem hy, ← integral_const_mul]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_smul c (f : L2Plane 1)] with y' hy'
          change K y y' * (c • (f : L2Plane 1)) y' = _
          rw [hy', Pi.smul_apply, smul_eq_mul]; ring
        · simp [kernelOpFun, hy] }
    (M * Real.sqrt ((volume S₀).toReal * (volume Sₗ).toReal))
    (fun f => by
      have hmem := kernelOpFun_memLp hS₀_meas hS₀_fin hSₗ_meas hSₗ_fin K hK_cont M hM hK_bd f
      have hsq : ‖toSec f‖ ^ 2 ≤ (M * Real.sqrt ((volume S₀).toReal * (volume Sₗ).toReal) * ‖f‖) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, inner_L2Section_eq]
        have hae : (fun y : Euc 1 => ((toSec f : L2Section 1 Sₗ) : Euc 1 → ℝ) y *
            ((toSec f : L2Section 1 Sₗ) : Euc 1 → ℝ) y) =ᵐ[volume]
            fun y => (kernelOpFun Sₗ K f y) ^ 2 := by
          filter_upwards [MemLp.coeFn_toLp hmem] with y hy
          change (hmem.toLp (kernelOpFun Sₗ K f) : Euc 1 → ℝ) y *
            (hmem.toLp (kernelOpFun Sₗ K f) : Euc 1 → ℝ) y = _
          rw [hy, sq]
        rw [integral_congr_ae hae]
        have hdom_int : Integrable (Sₗ.indicator fun _ : Euc 1 =>
            (M * Real.sqrt (volume S₀).toReal * ‖f‖) ^ 2) :=
          (integrableOn_const hSₗ_fin.ne).integrable_indicator hSₗ_meas
        have hTf2_int : Integrable (fun y : Euc 1 => (kernelOpFun Sₗ K f y) ^ 2) :=
          (hmem.integrable_mul hmem).congr (Eventually.of_forall fun _ => by simp [Pi.mul_apply, sq])
        calc ∫ y : Euc 1, (kernelOpFun Sₗ K f y) ^ 2
            ≤ ∫ y : Euc 1, Sₗ.indicator (fun _ => (M * Real.sqrt (volume S₀).toReal * ‖f‖) ^ 2) y := by
              refine integral_mono hTf2_int hdom_int fun y => ?_
              have h2 := kernelOpFun_pt_le hS₀_meas hS₀_fin K hK_cont M hM hK_bd f y
              by_cases hy : y ∈ Sₗ
              · simp only [Set.indicator_of_mem hy] at h2 ⊢
                rw [← sq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) h2 2
              · simp [kernelOpFun, hy]
          _ = (volume Sₗ).toReal * (M * Real.sqrt (volume S₀).toReal * ‖f‖) ^ 2 := by
              rw [integral_indicator_const _ hSₗ_meas, smul_eq_mul, Measure.real]
          _ = (M * Real.sqrt ((volume S₀).toReal * (volume Sₗ).toReal) * ‖f‖) ^ 2 := by
              rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg,
                Real.sq_sqrt (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
              ring
      exact le_of_sq_le_sq hsq (by positivity))

lemma kernelOpCLM_coeFn {S₀ Sₗ : Set (Euc 1)}
    (hS₀_meas : MeasurableSet S₀) (hS₀_fin : volume S₀ < ⊤)
    (hSₗ_meas : MeasurableSet Sₗ) (hSₗ_fin : volume Sₗ < ⊤)
    (K : Euc 1 → Euc 1 → ℝ) (hK_cont : Continuous (Function.uncurry K))
    (M : ℝ) (hM : 0 ≤ M) (hK_bd : ∀ y ∈ Sₗ, ∀ y' ∈ S₀, |K y y'| ≤ M)
    (f : L2Section 1 S₀) :
    ((kernelOpCLM hS₀_meas hS₀_fin hSₗ_meas hSₗ_fin K hK_cont M hM hK_bd f :
      L2Section 1 Sₗ) : Euc 1 → ℝ) =ᵐ[volume] kernelOpFun Sₗ K f :=
  MemLp.coeFn_toLp (kernelOpFun_memLp hS₀_meas hS₀_fin hSₗ_meas hSₗ_fin K hK_cont M hM hK_bd f)

lemma kernelOpCLM_inner_eq {S₀ Sₗ : Set (Euc 1)}
    (hS₀_meas : MeasurableSet S₀) (hS₀_fin : volume S₀ < ⊤)
    (hSₗ_meas : MeasurableSet Sₗ) (hSₗ_fin : volume Sₗ < ⊤)
    (K : Euc 1 → Euc 1 → ℝ) (hK_cont : Continuous (Function.uncurry K))
    (M : ℝ) (hM : 0 ≤ M) (hK_bd : ∀ y ∈ Sₗ, ∀ y' ∈ S₀, |K y y'| ≤ M)
    (f : L2Section 1 S₀) (g : L2Section 1 Sₗ) :
    ⟪g, kernelOpCLM hS₀_meas hS₀_fin hSₗ_meas hSₗ_fin K hK_cont M hM hK_bd f⟫ =
      ∫ y : Euc 1, (g : Euc 1 → ℝ) y * ∫ y' : Euc 1, K y y' * (f : Euc 1 → ℝ) y' := by
  rw [inner_L2Section_eq]
  refine integral_congr_ae ?_
  filter_upwards [g.2, kernelOpCLM_coeFn hS₀_meas hS₀_fin hSₗ_meas hSₗ_fin K hK_cont M hM hK_bd f]
    with y hg hT
  rw [hT]; dsimp only [kernelOpFun]
  by_cases hy : y ∈ Sₗ
  · simp [hy]
  · simp [hy, hg hy]

lemma kernelOpCLM_norm_le {S₀ Sₗ : Set (Euc 1)}
    (hS₀_meas : MeasurableSet S₀) (hS₀_fin : volume S₀ < ⊤)
    (hSₗ_meas : MeasurableSet Sₗ) (hSₗ_fin : volume Sₗ < ⊤)
    (K : Euc 1 → Euc 1 → ℝ) (hK_cont : Continuous (Function.uncurry K))
    (M : ℝ) (hM : 0 ≤ M) (hK_bd : ∀ y ∈ Sₗ, ∀ y' ∈ S₀, |K y y'| ≤ M) :
    ‖kernelOpCLM hS₀_meas hS₀_fin hSₗ_meas hSₗ_fin K hK_cont M hM hK_bd‖ ≤
      M * Real.sqrt ((volume S₀).toReal * (volume Sₗ).toReal) := by
  unfold kernelOpCLM
  exact LinearMap.mkContinuous_norm_le _ (by positivity) _

lemma kernelOpCLM_sub {S₀ Sₗ : Set (Euc 1)}
    (hS₀_meas : MeasurableSet S₀) (hS₀_fin : volume S₀ < ⊤)
    (hSₗ_meas : MeasurableSet Sₗ) (hSₗ_fin : volume Sₗ < ⊤)
    (K₁ K₂ : Euc 1 → Euc 1 → ℝ)
    (hK₁ : Continuous (Function.uncurry K₁)) (hK₂ : Continuous (Function.uncurry K₂))
    (M₁ M₂ M₁₂ : ℝ) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hM₁₂ : 0 ≤ M₁₂)
    (hbd₁ : ∀ y ∈ Sₗ, ∀ y' ∈ S₀, |K₁ y y'| ≤ M₁)
    (hbd₂ : ∀ y ∈ Sₗ, ∀ y' ∈ S₀, |K₂ y y'| ≤ M₂)
    (hbd₁₂ : ∀ y ∈ Sₗ, ∀ y' ∈ S₀, |K₁ y y' - K₂ y y'| ≤ M₁₂) :
    ‖kernelOpCLM hS₀_meas hS₀_fin hSₗ_meas hSₗ_fin K₁ hK₁ M₁ hM₁ hbd₁ -
      kernelOpCLM hS₀_meas hS₀_fin hSₗ_meas hSₗ_fin K₂ hK₂ M₂ hM₂ hbd₂‖ ≤
      M₁₂ * Real.sqrt ((volume S₀).toReal * (volume Sₗ).toReal) := by
  let T₁ := kernelOpCLM hS₀_meas hS₀_fin hSₗ_meas hSₗ_fin K₁ hK₁ M₁ hM₁ hbd₁
  let T₂ := kernelOpCLM hS₀_meas hS₀_fin hSₗ_meas hSₗ_fin K₂ hK₂ M₂ hM₂ hbd₂
  let D := kernelOpCLM hS₀_meas hS₀_fin hSₗ_meas hSₗ_fin
    (fun y y' => K₁ y y' - K₂ y y')
    (show Continuous (Function.uncurry fun y y' => K₁ y y' - K₂ y y') from hK₁.sub hK₂)
    M₁₂ hM₁₂ hbd₁₂
  have heq : T₁ - T₂ = D := by
    refine ContinuousLinearMap.ext fun f => ?_
    apply ext_inner_left ℝ
    intro g
    change ⟪g, T₁ f - T₂ f⟫ = ⟪g, D f⟫
    dsimp only [T₁, T₂, D]
    rw [inner_sub_right, kernelOpCLM_inner_eq, kernelOpCLM_inner_eq, kernelOpCLM_inner_eq]
    have hint_out : ∀ (K : Euc 1 → Euc 1 → ℝ) (hK : Continuous (Function.uncurry K)) (M : ℝ)
        (hM : 0 ≤ M) (hbd : ∀ y ∈ Sₗ, ∀ y' ∈ S₀, |K y y'| ≤ M),
        Integrable (fun y : Euc 1 => (g : Euc 1 → ℝ) y * ∫ y' : Euc 1, K y y' * (f : Euc 1 → ℝ) y') := by
      intro K hK M hM hbd
      let hT := kernelOpCLM hS₀_meas hS₀_fin hSₗ_meas hSₗ_fin K hK M hM hbd f
      refine ((Lp.memLp (g : L2Plane 1)).integrable_mul (Lp.memLp (hT : L2Plane 1))).congr ?_
      filter_upwards [g.2, kernelOpCLM_coeFn hS₀_meas hS₀_fin hSₗ_meas hSₗ_fin K hK M hM hbd f] with y hg hTy
      change (g : Euc 1 → ℝ) y * ((kernelOpCLM hS₀_meas hS₀_fin hSₗ_meas hSₗ_fin K hK M hM hbd f : L2Section 1 Sₗ) : Euc 1 → ℝ) y = _
      rw [hTy]; dsimp only [kernelOpFun]
      by_cases hy : y ∈ Sₗ <;> simp [hy, hg]
    rw [← integral_sub (hint_out K₁ hK₁ M₁ hM₁ hbd₁) (hint_out K₂ hK₂ M₂ hM₂ hbd₂)]
    refine integral_congr_ae ?_
    filter_upwards [g.2] with y hg
    by_cases hy : y ∈ Sₗ
    · rw [← mul_sub, ← integral_sub
        (kernelOpFun_integrable_inner hS₀_meas hS₀_fin K₁ hK₁ M₁ hM₁ hbd₁ f hy)
        (kernelOpFun_integrable_inner hS₀_meas hS₀_fin K₂ hK₂ M₂ hM₂ hbd₂ f hy)]
      congr 1; refine integral_congr_ae (Eventually.of_forall fun y' => by ring)
    · simp [hg hy]
  change ‖T₁ - T₂‖ ≤ _
  rw [heq]
  exact kernelOpCLM_norm_le hS₀_meas hS₀_fin hSₗ_meas hSₗ_fin _ _ M₁₂ hM₁₂ hbd₁₂

lemma continuous_uncurry_freeKernel {E l : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) :
    Continuous (Function.uncurry fun y y' : Euc 1 => freeKernel 1 E l (y - y')) :=
  (continuous_freeKernel hl hE).comp (continuous_fst.sub continuous_snd)

/-- `fullSlabRestrictionOp 1 E l O` equals `kernelOpCLM` with `freeKernel 1 E l (y - y')`. -/
lemma fullSlabRestrictionOp_eq_kernelOpCLM {E l : ℝ} (hl : 0 < l) (hE : E < Real.pi ^ 2 / l ^ 2)
    {O : Set (SlabPoint 1)} (hO : IsBoundedOpenSlab 1 l O) :
    let hS0 := sectionAt_isOpen_and_finite hO ⟨le_rfl, hl.le⟩
    let hSl := sectionAt_isOpen_and_finite hO ⟨hl.le, le_rfl⟩
    fullSlabRestrictionOp 1 E l O =
      kernelOpCLM hS0.1.measurableSet hS0.2 hSl.1.measurableSet hSl.2
        (fun y y' => freeKernel 1 E l (y - y'))
        (continuous_uncurry_freeKernel hl hE)
        (freeKernel 1 E l 0) (freeKernel_zero_pos hl hE).le
        (fun y _ y' _ => freeKernel_le_zero hl hE (y - y')) := by
  intro hS0 hSl
  refine clm_ext_on_testFnPlane hS0.1 fun f => ?_
  apply ext_inner_left ℝ
  intro g
  choose gn _ hgn_lim using fun n : ℕ =>
    exists_testFnPlane_approx hSl.1 g (ε := 1 / ((n : ℝ) + 1)) (by positivity)
  have hgn_t : Tendsto (fun n => toL2Section (gn n)) atTop (𝓝 g) := by
    rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun n hn => ?_⟩; rw [dist_eq_norm]
    exact (hgn_lim n).trans (by
      have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
      have h2 : 1 / ε < (N : ℝ) + 1 := lt_trans hN (by linarith)
      exact h1.trans_lt ((div_lt_iff₀ (by positivity)).mpr (by have := (div_lt_iff₀ hε).mp h2; linarith)))
  have hL := Filter.Tendsto.inner (𝕜 := ℝ) hgn_t (tendsto_const_nhds (x := fullSlabRestrictionOp 1 E l O (toL2Section f)))
  have hR := Filter.Tendsto.inner (𝕜 := ℝ) hgn_t (tendsto_const_nhds (x :=
    kernelOpCLM hS0.1.measurableSet hS0.2 hSl.1.measurableSet hSl.2
      (fun y y' => freeKernel 1 E l (y - y'))
      (continuous_uncurry_freeKernel hl hE)
      (freeKernel 1 E l 0) (freeKernel_zero_pos hl hE).le
      (fun y _ y' _ => freeKernel_le_zero hl hE (y - y')) (toL2Section f)))
  refine tendsto_nhds_unique hL (hR.congr fun n => ?_)
  rw [kernelOpCLM_inner_eq]
  simp only [fullSlabRestrictionOp, ContinuousLinearMap.comp_apply]
  rw [ContinuousLinearMap.adjoint_inner_right]
  let fU : TestFnPlane 1 Set.univ := ⟨f.toFun, f.contDiff, f.hasCompactSupport, Set.subset_univ _⟩
  let gU : TestFnPlane 1 Set.univ := ⟨(gn n).toFun, (gn n).contDiff, (gn n).hasCompactSupport, Set.subset_univ _⟩
  have hUeq := fullSlabOp_spec (k := 1) le_rfl hl hE fU gU
  change _ = ⟪MemLp.toLp gU.toFun (gU.contDiff.continuous.memLp_of_hasCompactSupport gU.hasCompactSupport),
    fullSlabOp 1 E l (MemLp.toLp fU.toFun (fU.contDiff.continuous.memLp_of_hasCompactSupport fU.hasCompactSupport))⟫
  rw [hUeq]
  refine integral_congr_ae ?_
  filter_upwards [toL2Section_coeFn (gn n)] with y hy
  rw [hy]; congr 1
  refine integral_congr_ae ?_
  filter_upwards [toL2Section_coeFn f] with y' hy'
  rw [hy']

/-! ### Taylor bound for `cos` and exponential decay of `singularValue (fullSlabRestrictionOp 1 E l O)` -/

lemma abs_cos_sub_taylor_le (N : ℕ) (x : ℝ) :
    |Real.cos x - ∑ r ∈ Finset.range N, (-1 : ℝ) ^ r * x ^ (2 * r) / ((2 * r).factorial : ℝ)| ≤
      |x| ^ (2 * N) / ((2 * N).factorial : ℝ) := by
  have hboth : ∀ n : ℕ, ∀ t : ℝ,
      |Real.cos t - ∑ r ∈ Finset.range n, (-1 : ℝ) ^ r * t ^ (2 * r) / ((2 * r).factorial : ℝ)| ≤
        |t| ^ (2 * n) / ((2 * n).factorial : ℝ) ∧
      |Real.sin t - ∑ r ∈ Finset.range n, (-1 : ℝ) ^ r * t ^ (2 * r + 1) / ((2 * r + 1).factorial : ℝ)| ≤
        |t| ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ) := by
    intro n
    induction n with
    | zero =>
      intro t
      simp only [Finset.range_zero, Finset.sum_empty, sub_zero, mul_zero, pow_zero,
        Nat.factorial_zero, Nat.cast_one, div_one, zero_add, pow_one, Nat.factorial_one]
      exact ⟨Real.abs_cos_le_one t, Real.abs_sin_le_abs⟩
    | succ k ih =>
      have hcos_step : ∀ t : ℝ,
          |Real.cos t - ∑ r ∈ Finset.range (k + 1), (-1 : ℝ) ^ r * t ^ (2 * r) / ((2 * r).factorial : ℝ)| ≤
            |t| ^ (2 * (k + 1)) / ((2 * (k + 1)).factorial : ℝ) := by
        intro t
        let F : ℝ → ℝ := fun u =>
          Real.cos u - ∑ r ∈ Finset.range (k + 1), (-1 : ℝ) ^ r * u ^ (2 * r) / ((2 * r).factorial : ℝ)
        let f : ℝ → ℝ := fun u =>
          -(Real.sin u - ∑ r ∈ Finset.range k, (-1 : ℝ) ^ r * u ^ (2 * r + 1) / ((2 * r + 1).factorial : ℝ))
        have hF0 : F 0 = 0 := by
          dsimp [F]; rw [Finset.sum_range_succ']; simp
        have hF_deriv : ∀ u : ℝ, HasDerivAt F (f u) u := by
          intro u
          have h1 : HasDerivAt Real.cos (-Real.sin u) u := Real.hasDerivAt_cos u
          have hsum_d := HasDerivAt.fun_sum (u := Finset.range (k + 1))
            (A := fun r (v : ℝ) => (-1 : ℝ) ^ r * v ^ (2 * r) / ((2 * r).factorial : ℝ))
            (A' := fun r => (-1 : ℝ) ^ r * ((2 * r : ℕ) * u ^ (2 * r - 1)) / ((2 * r).factorial : ℝ))
            fun r _ => ((hasDerivAt_pow (2 * r) u).const_mul ((-1 : ℝ) ^ r)).div_const _
          convert h1.sub hsum_d using 1
          rw [Finset.sum_range_succ']
          simp only [mul_zero, Nat.cast_zero, zero_mul, zero_div, add_zero]
          dsimp [f]
          have hshift :
              ∑ r ∈ Finset.range k,
                (-1 : ℝ) ^ (r + 1) * ((2 * (r + 1) : ℕ) * u ^ (2 * (r + 1) - 1)) /
                  ((2 * (r + 1)).factorial : ℝ) =
              -(∑ r ∈ Finset.range k,
                (-1 : ℝ) ^ r * u ^ (2 * r + 1) / ((2 * r + 1).factorial : ℝ)) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun r _ => ?_
            have hfac : ((2 * (r + 1)).factorial : ℝ) = (2 * (r + 1) : ℕ) * ((2 * r + 1).factorial : ℝ) := by
              have : 2 * (r + 1) = (2 * r + 1) + 1 := by omega
              rw [this, Nat.factorial_succ]; push_cast; ring
            have hexp : 2 * (r + 1) - 1 = 2 * r + 1 := by omega
            have hne : ((2 * (r + 1) : ℕ) : ℝ) ≠ 0 := by positivity
            rw [hfac, hexp, pow_succ]
            field_simp [hne]
          rw [hshift]; ring
        have hcont_f : Continuous f :=
          (Real.continuous_sin.sub (continuous_finset_sum' _ fun r _ =>
            (continuous_const.mul (continuous_pow _)).div_const _)).neg
        have hFTC : ∫ u in (0 : ℝ)..t, f u = F t := by
          have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hF_deriv u)
            (hcont_f.intervalIntegrable 0 t)
          rwa [hF0, sub_zero] at h
        change |F t| ≤ _
        rw [← hFTC]
        by_cases ht : 0 ≤ t
        · calc |∫ u in (0 : ℝ)..t, f u|
              ≤ ∫ u in (0 : ℝ)..t, |f u| := intervalIntegral.abs_integral_le_integral_abs ht
            _ ≤ ∫ u in (0 : ℝ)..t, u ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) := by
                refine intervalIntegral.integral_mono_on ht (hcont_f.abs.intervalIntegrable 0 t)
                  (((continuous_pow (2 * k + 1)).div_const _).intervalIntegrable 0 t) fun u hu => ?_
                have h1 := (ih u).2
                rw [abs_of_nonneg hu.1] at h1
                dsimp [f]; rw [abs_neg]; exact h1
            _ = t ^ (2 * (k + 1)) / ((2 * (k + 1)).factorial : ℝ) := by
                rw [intervalIntegral.integral_div, integral_pow]
                have hexp : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
                have hfac : ((2 * (k + 1)).factorial : ℝ) = (2 * (k + 1) : ℕ) * ((2 * k + 1).factorial : ℝ) := by
                  have : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
                  rw [this, Nat.factorial_succ]; push_cast; ring
                rw [zero_pow (by omega), sub_zero, hexp, hfac]
                have hne1 : ((2 * (k + 1) : ℕ) : ℝ) ≠ 0 := by positivity
                have hne2 : ((2 * k + 1).factorial : ℝ) ≠ 0 := by positivity
                push_cast at hne1 ⊢; field_simp [hne1, hne2]; ring
            _ = |t| ^ (2 * (k + 1)) / ((2 * (k + 1)).factorial : ℝ) := by rw [abs_of_nonneg ht]
        · push Not at ht
          have hsym : |∫ u in (0 : ℝ)..t, f u| = |∫ u in t..0, f u| := by
            rw [intervalIntegral.integral_symm, abs_neg]
          rw [hsym]
          calc |∫ u in t..0, f u|
              ≤ ∫ u in t..0, |f u| := intervalIntegral.abs_integral_le_integral_abs ht.le
            _ ≤ ∫ u in t..0, (-u) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) := by
                refine intervalIntegral.integral_mono_on ht.le (hcont_f.abs.intervalIntegrable t 0)
                  ((((continuous_neg).pow (2 * k + 1)).div_const _).intervalIntegrable t 0) fun u hu => ?_
                have h1 := (ih u).2
                rw [abs_of_nonpos hu.2] at h1
                dsimp [f]; rw [abs_neg]; exact h1
            _ = (-t) ^ (2 * (k + 1)) / ((2 * (k + 1)).factorial : ℝ) := by
                have hsub : ∫ u in t..0, (-u) ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) =
                    ∫ u in (0 : ℝ)..(-t), u ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) := by
                  simpa using intervalIntegral.integral_comp_neg
                    (fun u => u ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) (a := t) (b := 0)
                rw [hsub, intervalIntegral.integral_div, integral_pow]
                have hexp : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
                have hfac : ((2 * (k + 1)).factorial : ℝ) = (2 * (k + 1) : ℕ) * ((2 * k + 1).factorial : ℝ) := by
                  have : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
                  rw [this, Nat.factorial_succ]; push_cast; ring
                rw [zero_pow (by omega), sub_zero, hexp, hfac]
                have hne1 : ((2 * (k + 1) : ℕ) : ℝ) ≠ 0 := by positivity
                have hne2 : ((2 * k + 1).factorial : ℝ) ≠ 0 := by positivity
                push_cast at hne1 ⊢; field_simp [hne1, hne2]; ring
            _ = |t| ^ (2 * (k + 1)) / ((2 * (k + 1)).factorial : ℝ) := by rw [abs_of_neg ht]
      have hsin_step : ∀ t : ℝ,
          |Real.sin t - ∑ r ∈ Finset.range (k + 1), (-1 : ℝ) ^ r * t ^ (2 * r + 1) / ((2 * r + 1).factorial : ℝ)| ≤
            |t| ^ (2 * (k + 1) + 1) / ((2 * (k + 1) + 1).factorial : ℝ) := by
        intro t
        let G : ℝ → ℝ := fun u =>
          Real.sin u - ∑ r ∈ Finset.range (k + 1), (-1 : ℝ) ^ r * u ^ (2 * r + 1) / ((2 * r + 1).factorial : ℝ)
        let g : ℝ → ℝ := fun u =>
          Real.cos u - ∑ r ∈ Finset.range (k + 1), (-1 : ℝ) ^ r * u ^ (2 * r) / ((2 * r).factorial : ℝ)
        have hG0 : G 0 = 0 := by
          dsimp [G]
          rw [Real.sin_zero, zero_sub, neg_eq_zero]
          exact Finset.sum_eq_zero fun r _ => by simp [zero_pow (by omega : 2 * r + 1 ≠ 0)]
        have hG_deriv : ∀ u : ℝ, HasDerivAt G (g u) u := by
          intro u
          have h1 : HasDerivAt Real.sin (Real.cos u) u := Real.hasDerivAt_sin u
          have hsum_d := HasDerivAt.fun_sum (u := Finset.range (k + 1))
            (A := fun r (v : ℝ) => (-1 : ℝ) ^ r * v ^ (2 * r + 1) / ((2 * r + 1).factorial : ℝ))
            (A' := fun r => (-1 : ℝ) ^ r * ((2 * r + 1 : ℕ) * u ^ (2 * r)) / ((2 * r + 1).factorial : ℝ))
            fun r _ => by
              have hp := hasDerivAt_pow (2 * r + 1) u
              simpa [Nat.add_sub_cancel] using (hp.const_mul ((-1 : ℝ) ^ r)).div_const _
          convert h1.sub hsum_d using 1
          dsimp [g]; congr 1
          refine Finset.sum_congr rfl fun r _ => ?_
          have hfac : ((2 * r + 1).factorial : ℝ) = (2 * r + 1 : ℕ) * ((2 * r).factorial : ℝ) := by
            rw [Nat.factorial_succ]; push_cast; ring
          have hne : ((2 * r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          rw [hfac]; field_simp [hne]
        have hcont_g : Continuous g :=
          Real.continuous_cos.sub (continuous_finset_sum' _ fun r _ =>
            (continuous_const.mul (continuous_pow _)).div_const _)
        have hFTC : ∫ u in (0 : ℝ)..t, g u = G t := by
          have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hG_deriv u)
            (hcont_g.intervalIntegrable 0 t)
          rwa [hG0, sub_zero] at h
        change |G t| ≤ _
        rw [← hFTC]
        by_cases ht : 0 ≤ t
        · calc |∫ u in (0 : ℝ)..t, g u|
              ≤ ∫ u in (0 : ℝ)..t, |g u| := intervalIntegral.abs_integral_le_integral_abs ht
            _ ≤ ∫ u in (0 : ℝ)..t, u ^ (2 * (k + 1)) / ((2 * (k + 1)).factorial : ℝ) := by
                refine intervalIntegral.integral_mono_on ht (hcont_g.abs.intervalIntegrable 0 t)
                  (((continuous_pow (2 * (k + 1))).div_const _).intervalIntegrable 0 t) fun u hu => ?_
                have h1 := hcos_step u
                rw [abs_of_nonneg hu.1] at h1; exact h1
            _ = t ^ (2 * (k + 1) + 1) / ((2 * (k + 1) + 1).factorial : ℝ) := by
                rw [intervalIntegral.integral_div, integral_pow]
                have hfac : ((2 * (k + 1) + 1).factorial : ℝ) =
                    (2 * (k + 1) + 1 : ℕ) * ((2 * (k + 1)).factorial : ℝ) := by
                  rw [Nat.factorial_succ]; push_cast; ring
                rw [zero_pow (by omega), sub_zero, hfac]
                have hne1 : ((2 * (k + 1) + 1 : ℕ) : ℝ) ≠ 0 := by positivity
                have hne2 : ((2 * (k + 1)).factorial : ℝ) ≠ 0 := by positivity
                push_cast at hne1 ⊢; field_simp [hne1, hne2]
            _ = |t| ^ (2 * (k + 1) + 1) / ((2 * (k + 1) + 1).factorial : ℝ) := by rw [abs_of_nonneg ht]
        · push Not at ht
          have hsym : |∫ u in (0 : ℝ)..t, g u| = |∫ u in t..0, g u| := by
            rw [intervalIntegral.integral_symm, abs_neg]
          rw [hsym]
          calc |∫ u in t..0, g u|
              ≤ ∫ u in t..0, |g u| := intervalIntegral.abs_integral_le_integral_abs ht.le
            _ ≤ ∫ u in t..0, (-u) ^ (2 * (k + 1)) / ((2 * (k + 1)).factorial : ℝ) := by
                refine intervalIntegral.integral_mono_on ht.le (hcont_g.abs.intervalIntegrable t 0)
                  ((((continuous_neg).pow (2 * (k + 1))).div_const _).intervalIntegrable t 0) fun u hu => ?_
                have h1 := hcos_step u
                rw [abs_of_nonpos hu.2] at h1; exact h1
            _ = (-t) ^ (2 * (k + 1) + 1) / ((2 * (k + 1) + 1).factorial : ℝ) := by
                have hsub : ∫ u in t..0, (-u) ^ (2 * (k + 1)) / ((2 * (k + 1)).factorial : ℝ) =
                    ∫ u in (0 : ℝ)..(-t), u ^ (2 * (k + 1)) / ((2 * (k + 1)).factorial : ℝ) := by
                  simpa using intervalIntegral.integral_comp_neg
                    (fun u => u ^ (2 * (k + 1)) / ((2 * (k + 1)).factorial : ℝ)) (a := t) (b := 0)
                rw [hsub, intervalIntegral.integral_div, integral_pow]
                have hfac : ((2 * (k + 1) + 1).factorial : ℝ) =
                    (2 * (k + 1) + 1 : ℕ) * ((2 * (k + 1)).factorial : ℝ) := by
                  rw [Nat.factorial_succ]; push_cast; ring
                rw [zero_pow (by omega), sub_zero, hfac]
                have hne1 : ((2 * (k + 1) + 1 : ℕ) : ℝ) ≠ 0 := by positivity
                have hne2 : ((2 * (k + 1)).factorial : ℝ) ≠ 0 := by positivity
                push_cast at hne1 ⊢; field_simp [hne1, hne2]
            _ = |t| ^ (2 * (k + 1) + 1) / ((2 * (k + 1) + 1).factorial : ℝ) := by rw [abs_of_neg ht]
      exact fun t => ⟨hcos_step t, hsin_step t⟩
  exact (hboth N x).1

/-- Elementary Stirling lower bound: `(n / 3)^n ≤ n!` for all `n : ℕ`. -/
lemma div_three_pow_le_factorial (n : ℕ) :
    ((n : ℝ) / 3) ^ n ≤ (n.factorial : ℝ) := by
  have hexp1_le3 : Real.exp 1 ≤ 3 := by
    have hb := Real.exp_bound (x := (1 : ℝ)) (n := 4) (by norm_num) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      one_pow, Nat.factorial, Nat.cast_one, Nat.cast_ofNat, div_one, abs_one] at hb
    linarith [(abs_sub_le_iff.mp hb).1]
  induction n with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => norm_num
    | succ m =>
      have hk_pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
      have hexp : (((m + 1 + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ (m + 1) ≤ 3 := by
        have h1 : ((m + 1 + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) = 1 + 1 / ((m + 1 : ℕ) : ℝ) := by
          push_cast; field_simp [hk_pos.ne']
        rw [h1]
        have hle_e : (1 + 1 / ((m + 1 : ℕ) : ℝ)) ^ (m + 1) ≤ Real.exp 1 := by
          have h2 : 1 + 1 / ((m + 1 : ℕ) : ℝ) ≤ Real.exp (1 / ((m + 1 : ℕ) : ℝ)) := by
            linarith [Real.add_one_le_exp (1 / ((m + 1 : ℕ) : ℝ))]
          calc (1 + 1 / ((m + 1 : ℕ) : ℝ)) ^ (m + 1)
              ≤ (Real.exp (1 / ((m + 1 : ℕ) : ℝ))) ^ (m + 1) :=
                pow_le_pow_left₀ (by positivity) h2 _
            _ = Real.exp (((m + 1 : ℕ) : ℝ) * (1 / ((m + 1 : ℕ) : ℝ))) :=
                (Real.exp_natCast_mul _ _).symm
            _ = Real.exp 1 := by rw [mul_one_div_cancel hk_pos.ne']
        exact hle_e.trans hexp1_le3
      have hpow_split :
          (((m + 1 + 1 : ℕ) : ℝ) / 3) ^ (m + 1 + 1) =
            (((m + 1 + 1 : ℕ) : ℝ) / 3) *
            ((((m + 1 + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ (m + 1)) *
            (((m + 1 : ℕ) : ℝ) / 3) ^ (m + 1) := by
        rw [pow_succ', mul_assoc, ← mul_pow]
        have hsimp : (((m + 1 + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) * (((m + 1 : ℕ) : ℝ) / 3) =
            ((m + 1 + 1 : ℕ) : ℝ) / 3 := by field_simp [hk_pos.ne']
        rw [hsimp]
      rw [hpow_split, Nat.factorial_succ, Nat.cast_mul]
      calc (((m + 1 + 1 : ℕ) : ℝ) / 3) *
              ((((m + 1 + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ (m + 1)) *
              (((m + 1 : ℕ) : ℝ) / 3) ^ (m + 1)
          ≤ (((m + 1 + 1 : ℕ) : ℝ) / 3) * 3 * ((m + 1).factorial : ℝ) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hexp (by positivity)) ih (by positivity) (by positivity)
        _ = ((m + 1 + 1 : ℕ) : ℝ) * ((m + 1).factorial : ℝ) := by ring

/-- Exponential decay of singular values of `fullSlabRestrictionOp 1 E l O`, hence `Summable (s_j^q)`
for every `q > 0`! -/
theorem fullSlabRestrictionOp_summable_rpow {E l : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) {O : Set (SlabPoint 1)} (hO : IsBoundedOpenSlab 1 l O)
    {q : ℝ} (hq : 0 < q) :
    Summable (fun j : ℕ => (singularValue (fullSlabRestrictionOp 1 E l O) j) ^ q) := by
  obtain ⟨hS0_open, hS0_fin⟩ := sectionAt_isOpen_and_finite hO ⟨le_rfl, hl.le⟩
  obtain ⟨hSl_open, hSl_fin⟩ := sectionAt_isOpen_and_finite hO ⟨hl.le, le_rfl⟩
  obtain ⟨R₀, hR₀⟩ := hO.2.subset_closedBall (0 : SlabPoint 1)
  set R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hS_bd : ∀ t ∈ Set.Icc (0 : ℝ) l, ∀ y ∈ sectionAt O t, |y 0| ≤ R := by
    intro t ht y hy
    have hball := hR₀ ⟨hy, ht, trivial⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hball
    have hy_le : ‖y‖ ≤ ‖((t, y) : SlabPoint 1)‖ := le_max_right _ _
    rw [norm_euc1] at hy_le
    exact (hy_le.trans hball).trans (le_max_left _ _)
  obtain ⟨Cg, hCg_pos, hCg⟩ := gFunc_exp_decay hl hE
  set c_exp : ℝ := min (l / (12 * R)) (Real.log 2)
  have hc_pos : 0 < c_exp := lt_min (by positivity) (Real.log_pos (by norm_num))
  have hdecay : ∃ A > 0, ∀ N : ℕ, 1 ≤ N →
      singularValue (fullSlabRestrictionOp 1 E l O) (2 * N) ≤ A * Real.exp (-c_exp * (N : ℝ)) := by
    set I_g : ℝ := ∫ ξ : Euc 1, gFunc E l ‖ξ‖
    have hIg_nn : 0 ≤ I_g := integral_nonneg fun ξ => (gFunc_pos hl hE (norm_nonneg ξ)).le
    set A0 : ℝ := ((2 * Real.pi)⁻¹ * (4 * Cg / l + I_g) + 1) *
      (Real.sqrt ((volume (sectionAt O 0)).toReal * (volume (sectionAt O l)).toReal) + 1)
    refine ⟨A0, by positivity, fun N hN => ?_⟩
    set M : ℝ := (N : ℝ) / (6 * R)
    have hM_pos : 0 < M := by positivity
    let K_N : Euc 1 → Euc 1 → ℝ := fun y y' =>
      (2 * Real.pi)⁻¹ * ∫ ξ in Set.Icc (-M) M,
        (∑ r ∈ Finset.range N, (-1 : ℝ) ^ r * ((y 0 - y' 0) * ξ) ^ (2 * r) / ((2 * r).factorial : ℝ)) *
          gFunc E l (|ξ|)
    have hK_N_cont : Continuous (Function.uncurry K_N) := by
      have hK_N_eq : ∀ p : Euc 1 × Euc 1, K_N p.1 p.2 =
          ∑ r ∈ Finset.range N,
            ((2 * Real.pi)⁻¹ * ((-1 : ℝ) ^ r / ((2 * r).factorial : ℝ)) *
              ∫ ξ in Set.Icc (-M) M, ξ ^ (2 * r) * gFunc E l (|ξ|)) * (p.1 0 - p.2 0) ^ (2 * r) := by
        intro ⟨y, y'⟩
        dsimp only [K_N]
        have hterm_int : ∀ r ∈ Finset.range N,
            IntegrableOn (fun ξ : ℝ =>
              ((-1 : ℝ) ^ r * ((y 0 - y' 0) * ξ) ^ (2 * r) / ((2 * r).factorial : ℝ)) * gFunc E l (|ξ|))
              (Set.Icc (-M) M) := fun r _ =>
          ((((continuous_const.mul ((continuous_const.mul continuous_id).pow (2 * r))).div_const _).mul
            ((continuousOn_gFunc hl hE).comp_continuous continuous_abs fun _ => abs_nonneg _)).continuousOn).integrableOn_Icc
        have hrew : (fun ξ : ℝ =>
            (∑ r ∈ Finset.range N, (-1 : ℝ) ^ r * ((y 0 - y' 0) * ξ) ^ (2 * r) / ((2 * r).factorial : ℝ)) *
              gFunc E l (|ξ|)) =
            fun ξ => ∑ r ∈ Finset.range N,
              ((-1 : ℝ) ^ r * ((y 0 - y' 0) * ξ) ^ (2 * r) / ((2 * r).factorial : ℝ)) * gFunc E l (|ξ|) := by
          ext ξ; rw [Finset.sum_mul]
        rw [hrew, integral_finset_sum' _ hterm_int, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hpull : (fun ξ : ℝ =>
            ((-1 : ℝ) ^ r * ((y 0 - y' 0) * ξ) ^ (2 * r) / ((2 * r).factorial : ℝ)) * gFunc E l (|ξ|)) =
            fun ξ => ((-1 : ℝ) ^ r / ((2 * r).factorial : ℝ) * (y 0 - y' 0) ^ (2 * r)) *
              (ξ ^ (2 * r) * gFunc E l (|ξ|)) := by
          ext ξ; rw [mul_pow]; ring
        rw [hpull, integral_const_mul]; ring
      have heq_fn : Function.uncurry K_N = fun p : Euc 1 × Euc 1 =>
          ∑ r ∈ Finset.range N,
            ((2 * Real.pi)⁻¹ * ((-1 : ℝ) ^ r / ((2 * r).factorial : ℝ)) *
              ∫ ξ in Set.Icc (-M) M, ξ ^ (2 * r) * gFunc E l (|ξ|)) * (p.1 0 - p.2 0) ^ (2 * r) := by
        ext p; exact hK_N_eq p
      rw [heq_fn]
      exact continuous_finset_sum' _ fun r _ =>
        continuous_const.mul (((PiLp.continuous_apply 2 _ 0).comp continuous_fst).sub
          ((PiLp.continuous_apply 2 _ 0).comp continuous_snd) |>.pow _)
    have herr_bd : ∀ y ∈ sectionAt O l, ∀ y' ∈ sectionAt O 0,
        |freeKernel 1 E l (y - y') - K_N y y'| ≤
          (2 * Real.pi)⁻¹ * (4 * Cg / l + I_g) * Real.exp (-c_exp * (N : ℝ)) := by
      intro y hy y' hy'
      have hy_bd : |y 0| ≤ R := hS_bd l ⟨hl.le, le_rfl⟩ y hy
      have hy'_bd : |y' 0| ≤ R := hS_bd 0 ⟨le_rfl, hl.le⟩ y' hy'
      have hdiff_bd : |y 0 - y' 0| ≤ 2 * R := by
        calc |y 0 - y' 0| ≤ |y 0| + |y' 0| := abs_sub _ _
          _ ≤ R + R := add_le_add hy_bd hy'_bd
          _ = 2 * R := by ring
      have hfk_1d : freeKernel 1 E l (y - y') =
          (2 * Real.pi)⁻¹ * ∫ ξ : ℝ, Real.cos ((y 0 - y' 0) * ξ) * gFunc E l (|ξ|) := by
        unfold freeKernel
        have hpref : (2 * Real.pi) ^ (-(1 : ℕ) : ℝ) = (2 * Real.pi)⁻¹ := by
          norm_num [Real.rpow_neg_one]
        rw [hpref]; congr 1
        rw [← volume_preserving_euc1MeasEquiv.integral_comp' (f := euc1MeasEquiv)
          (fun ξ : ℝ => Real.cos ((y 0 - y' 0) * ξ) * gFunc E l (|ξ|))]
        congr 1; ext ξ
        rw [euc1MeasEquiv_apply, inner_euc1, norm_euc1, PiLp.sub_apply]
      have hg1d_int : Integrable (fun ξ : ℝ => gFunc E l (|ξ|)) := by
        refine (volume_preserving_euc1MeasEquiv.integrable_comp_emb
          euc1MeasEquiv.measurableEmbedding (g := fun ξ : ℝ => gFunc E l (|ξ|))).mp ?_
        refine (freeKernel_integrable_gFunc (k := 1) hl hE).congr (Eventually.of_forall fun ξ => ?_)
        change gFunc E l ‖ξ‖ = gFunc E l (|ξ 0|)
        rw [norm_euc1]
      have hIg_1d : ∫ ξ : ℝ, gFunc E l (|ξ|) = I_g := by
        dsimp only [I_g]
        rw [← volume_preserving_euc1MeasEquiv.integral_comp' (f := euc1MeasEquiv)
          (fun ξ : ℝ => gFunc E l (|ξ|))]
        congr 1; ext ξ; rw [euc1MeasEquiv_apply, norm_euc1]
      have hcos_int : Integrable (fun ξ : ℝ => Real.cos ((y 0 - y' 0) * ξ) * gFunc E l (|ξ|)) :=
        hg1d_int.mono'
          ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
            ((continuousOn_gFunc hl hE).comp_continuous continuous_abs fun _ => abs_nonneg _)).aestronglyMeasurable
          (Eventually.of_forall fun ξ => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gFunc_pos hl hE (abs_nonneg _))]
            exact mul_le_of_le_one_left (gFunc_pos hl hE (abs_nonneg _)).le (Real.abs_cos_le_one _))
      have hpoly_int : IntegrableOn (fun ξ : ℝ =>
          (∑ r ∈ Finset.range N, (-1 : ℝ) ^ r * ((y 0 - y' 0) * ξ) ^ (2 * r) / ((2 * r).factorial : ℝ)) *
            gFunc E l (|ξ|)) (Set.Icc (-M) M) :=
        (((continuous_finset_sum' _ fun r _ =>
          (continuous_const.mul ((continuous_const.mul continuous_id).pow _)).div_const _).mul
          ((continuousOn_gFunc hl hE).comp_continuous continuous_abs fun _ => abs_nonneg _)).continuousOn).integrableOn_Icc
      rw [hfk_1d]; dsimp only [K_N]
      rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi)⁻¹), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hsplit : (∫ ξ : ℝ, Real.cos ((y 0 - y' 0) * ξ) * gFunc E l (|ξ|)) -
          ∫ ξ in Set.Icc (-M) M,
            (∑ r ∈ Finset.range N, (-1 : ℝ) ^ r * ((y 0 - y' 0) * ξ) ^ (2 * r) / ((2 * r).factorial : ℝ)) *
              gFunc E l (|ξ|) =
          (∫ ξ in Set.Icc (-M) M,
            (Real.cos ((y 0 - y' 0) * ξ) -
              ∑ r ∈ Finset.range N, (-1 : ℝ) ^ r * ((y 0 - y' 0) * ξ) ^ (2 * r) / ((2 * r).factorial : ℝ)) *
              gFunc E l (|ξ|)) +
          (∫ ξ in (Set.Icc (-M) M)ᶜ, Real.cos ((y 0 - y' 0) * ξ) * gFunc E l (|ξ|)) := by
        rw [← integral_add_compl measurableSet_Icc hcos_int]
        have hsub_in :
            (∫ ξ in Set.Icc (-M) M, Real.cos ((y 0 - y' 0) * ξ) * gFunc E l (|ξ|)) -
            (∫ ξ in Set.Icc (-M) M,
              (∑ r ∈ Finset.range N, (-1 : ℝ) ^ r * ((y 0 - y' 0) * ξ) ^ (2 * r) / ((2 * r).factorial : ℝ)) *
                gFunc E l (|ξ|)) =
            ∫ ξ in Set.Icc (-M) M,
              (Real.cos ((y 0 - y' 0) * ξ) -
                ∑ r ∈ Finset.range N, (-1 : ℝ) ^ r * ((y 0 - y' 0) * ξ) ^ (2 * r) / ((2 * r).factorial : ℝ)) *
                gFunc E l (|ξ|) := by
          rw [← integral_sub hcos_int.integrableOn hpoly_int]
          congr 1; ext ξ; ring
        linarith
      rw [hsplit]
      have h1 : |∫ ξ in Set.Icc (-M) M,
          (Real.cos ((y 0 - y' 0) * ξ) -
            ∑ r ∈ Finset.range N, (-1 : ℝ) ^ r * ((y 0 - y' 0) * ξ) ^ (2 * r) / ((2 * r).factorial : ℝ)) *
            gFunc E l (|ξ|)| ≤ I_g * Real.exp (-c_exp * (N : ℝ)) := by
        have hbd_in : ∀ ξ ∈ Set.Icc (-M) M,
            |(Real.cos ((y 0 - y' 0) * ξ) -
              ∑ r ∈ Finset.range N, (-1 : ℝ) ^ r * ((y 0 - y' 0) * ξ) ^ (2 * r) / ((2 * r).factorial : ℝ)) *
              gFunc E l (|ξ|)| ≤ Real.exp (-c_exp * (N : ℝ)) * gFunc E l (|ξ|) := by
          intro ξ hξ
          rw [abs_mul, abs_of_pos (gFunc_pos hl hE (abs_nonneg _))]
          refine mul_le_mul_of_nonneg_right ?_ (gFunc_pos hl hE (abs_nonneg _)).le
          have harg : |(y 0 - y' 0) * ξ| ≤ (N : ℝ) / 3 := by
            rw [abs_mul]
            have hξ_bd : |ξ| ≤ M := abs_le.mpr hξ
            calc |y 0 - y' 0| * |ξ| ≤ (2 * R) * M := mul_le_mul hdiff_bd hξ_bd (abs_nonneg _) (by positivity)
              _ = (N : ℝ) / 3 := by dsimp [M]; field_simp [hR_pos.ne']; ring
          have hst := div_three_pow_le_factorial (2 * N)
          have hpow_le : |(y 0 - y' 0) * ξ| ^ (2 * N) / ((2 * N).factorial : ℝ) ≤ (1 / 2 : ℝ) ^ (2 * N) := by
            have hnum : |(y 0 - y' 0) * ξ| ^ (2 * N) ≤ ((N : ℝ) / 3) ^ (2 * N) :=
              pow_le_pow_left₀ (abs_nonneg _) harg _
            have hden_pos : (0 : ℝ) < (((2 * N : ℕ) : ℝ) / 3) ^ (2 * N) := by positivity
            calc |(y 0 - y' 0) * ξ| ^ (2 * N) / ((2 * N).factorial : ℝ)
                ≤ ((N : ℝ) / 3) ^ (2 * N) / (((2 * N : ℕ) : ℝ) / 3) ^ (2 * N) :=
                  div_le_div₀ (by positivity) hnum hden_pos hst
              _ = (((N : ℝ) / 3) / (((2 * N : ℕ) : ℝ) / 3)) ^ (2 * N) := (div_pow _ _ _).symm
              _ = (1 / 2 : ℝ) ^ (2 * N) := by
                  congr 1; push_cast
                  have hNne : (N : ℝ) ≠ 0 := by positivity
                  field_simp [hNne]
          have hhalf_exp : (1 / 2 : ℝ) ^ (2 * N) ≤ Real.exp (-c_exp * (N : ℝ)) := by
            have h1 : (1 / 2 : ℝ) ^ (2 * N) = Real.exp (-(2 * Real.log 2) * (N : ℝ)) := by
              rw [show -(2 * Real.log 2) * (N : ℝ) = ((2 * N : ℕ) : ℝ) * Real.log (1 / 2) by
                rw [Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub]; push_cast; ring,
                Real.exp_natCast_mul, Real.exp_log (by norm_num)]
            rw [h1]
            exact Real.exp_le_exp.mpr (by
              have hc2 : c_exp ≤ Real.log 2 := min_le_right _ _
              nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)])
          exact (abs_cos_sub_taylor_le N ((y 0 - y' 0) * ξ)).trans (hpow_le.trans hhalf_exp)
        calc |∫ ξ in Set.Icc (-M) M, _ * gFunc E l (|ξ|)|
            ≤ ∫ ξ in Set.Icc (-M) M, |_ * gFunc E l (|ξ|)| := abs_integral_le_integral_abs
          _ ≤ ∫ ξ in Set.Icc (-M) M, Real.exp (-c_exp * (N : ℝ)) * gFunc E l (|ξ|) :=
              setIntegral_mono_on
                ((hcos_int.integrableOn.sub hpoly_int).congr_fun (fun _ _ => by simp only [Pi.sub_apply]; ring) measurableSet_Icc).norm
                (hg1d_int.integrableOn.const_mul _) measurableSet_Icc hbd_in
          _ = Real.exp (-c_exp * (N : ℝ)) * ∫ ξ in Set.Icc (-M) M, gFunc E l (|ξ|) := integral_const_mul _ _
          _ ≤ Real.exp (-c_exp * (N : ℝ)) * ∫ ξ : ℝ, gFunc E l (|ξ|) :=
              mul_le_mul_of_nonneg_left
                (setIntegral_le_integral hg1d_int (Eventually.of_forall fun _ => (gFunc_pos hl hE (abs_nonneg _)).le))
                (Real.exp_pos _).le
          _ = I_g * Real.exp (-c_exp * (N : ℝ)) := by rw [hIg_1d, mul_comm]
      have h2 : |∫ ξ in (Set.Icc (-M) M)ᶜ, Real.cos ((y 0 - y' 0) * ξ) * gFunc E l (|ξ|)| ≤
          (4 * Cg / l) * Real.exp (-c_exp * (N : ℝ)) := by
        have hcompl : (Set.Icc (-M) M)ᶜ = Set.Iio (-M) ∪ Set.Ioi M := by
          ext ξ; simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le, Set.mem_union,
            Set.mem_Iio, Set.mem_Ioi]
        have hIoi_int : IntegrableOn (fun ξ : ℝ => Cg * Real.exp (-(l / 2) * ξ)) (Set.Ioi M) :=
          (integrableOn_exp_mul_Ioi (by linarith : -(l / 2) < 0) M).const_mul Cg
        have hIoi_val : ∫ ξ in Set.Ioi M, Cg * Real.exp (-(l / 2) * ξ) =
            (2 * Cg / l) * Real.exp (-(l / 2) * M) := by
          rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : -(l / 2) < 0) M]
          field_simp [hl.ne']
        have hIio_int : IntegrableOn (fun ξ : ℝ => Cg * Real.exp ((l / 2) * ξ)) (Set.Iio (-M)) :=
          (integrableOn_exp_mul_Iic (by linarith : 0 < l / 2) (-M)).mono_set Set.Iio_subset_Iic_self |>.const_mul Cg
        have hIio_val : ∫ ξ in Set.Iio (-M), Cg * Real.exp ((l / 2) * ξ) =
            (2 * Cg / l) * Real.exp (-(l / 2) * M) := by
          rw [integral_const_mul, MeasureTheory.setIntegral_congr_set Iio_ae_eq_Iic,
            integral_exp_mul_Iic (by linarith : 0 < l / 2) (-M)]
          have harg : (l / 2) * (-M) = -(l / 2) * M := by ring
          rw [harg]; field_simp [hl.ne']
        have hdisj : Disjoint (Set.Iio (-M)) (Set.Ioi M) := Set.disjoint_left.mpr fun ξ h1 h2 => by
          have : ξ < -M := h1; have : M < ξ := h2; linarith
        calc |∫ ξ in (Set.Icc (-M) M)ᶜ, Real.cos ((y 0 - y' 0) * ξ) * gFunc E l (|ξ|)|
            ≤ ∫ ξ in (Set.Icc (-M) M)ᶜ, |Real.cos ((y 0 - y' 0) * ξ) * gFunc E l (|ξ|)| :=
              abs_integral_le_integral_abs
          _ = (∫ ξ in Set.Iio (-M), |Real.cos ((y 0 - y' 0) * ξ) * gFunc E l (|ξ|)|) +
              (∫ ξ in Set.Ioi M, |Real.cos ((y 0 - y' 0) * ξ) * gFunc E l (|ξ|)|) := by
              rw [hcompl]
              simp_rw [← Real.norm_eq_abs]
              exact setIntegral_union hdisj measurableSet_Ioi
                (hcos_int.norm.integrableOn) (hcos_int.norm.integrableOn)
          _ ≤ (∫ ξ in Set.Iio (-M), Cg * Real.exp ((l / 2) * ξ)) +
              (∫ ξ in Set.Ioi M, Cg * Real.exp (-(l / 2) * ξ)) := by
              refine add_le_add ?_ ?_
              · refine setIntegral_mono_on hcos_int.norm.integrableOn hIio_int measurableSet_Iio fun ξ hξ => ?_
                have hξ_neg : ξ < 0 := lt_trans hξ (by linarith)
                rw [abs_mul, abs_of_pos (gFunc_pos hl hE (abs_nonneg _))]
                calc |Real.cos ((y 0 - y' 0) * ξ)| * gFunc E l (|ξ|)
                    ≤ 1 * gFunc E l (|ξ|) := mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (gFunc_pos hl hE (abs_nonneg _)).le
                  _ = gFunc E l (|ξ|) := one_mul _
                  _ ≤ Cg * Real.exp (-(l / 2) * |ξ|) := hCg (|ξ|) (abs_nonneg _)
                  _ = Cg * Real.exp ((l / 2) * ξ) := by rw [abs_of_neg hξ_neg]; congr 2; ring
              · refine setIntegral_mono_on hcos_int.norm.integrableOn hIoi_int measurableSet_Ioi fun ξ hξ => ?_
                have hξ_pos : 0 < ξ := lt_trans hM_pos hξ
                rw [abs_mul, abs_of_pos (gFunc_pos hl hE (abs_nonneg _))]
                calc |Real.cos ((y 0 - y' 0) * ξ)| * gFunc E l (|ξ|)
                    ≤ 1 * gFunc E l (|ξ|) := mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (gFunc_pos hl hE (abs_nonneg _)).le
                  _ = gFunc E l (|ξ|) := one_mul _
                  _ ≤ Cg * Real.exp (-(l / 2) * |ξ|) := hCg (|ξ|) (abs_nonneg _)
                  _ = Cg * Real.exp (-(l / 2) * ξ) := by rw [abs_of_pos hξ_pos]
          _ = (4 * Cg / l) * Real.exp (-(l / 2) * M) := by rw [hIio_val, hIoi_val]; ring
          _ ≤ (4 * Cg / l) * Real.exp (-c_exp * (N : ℝ)) := by
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
              have hc1 : c_exp ≤ l / (12 * R) := min_le_left _ _
              have hM_eq : (l / 2) * M = (l / (12 * R)) * (N : ℝ) := by dsimp [M]; ring
              rw [neg_mul, hM_eq]; nlinarith
      calc |(∫ ξ in Set.Icc (-M) M, _) + (∫ ξ in (Set.Icc (-M) M)ᶜ, _)|
          ≤ |∫ ξ in Set.Icc (-M) M, _| + |∫ ξ in (Set.Icc (-M) M)ᶜ, _| := abs_add_le _ _
        _ ≤ I_g * Real.exp (-c_exp * (N : ℝ)) + (4 * Cg / l) * Real.exp (-c_exp * (N : ℝ)) :=
            add_le_add h1 h2
        _ = (4 * Cg / l + I_g) * Real.exp (-c_exp * (N : ℝ)) := by ring
    have hK_N_bd : ∃ M_N ≥ 0, ∀ y ∈ sectionAt O l, ∀ y' ∈ sectionAt O 0, |K_N y y'| ≤ M_N := by
      refine ⟨freeKernel 1 E l 0 + (2 * Real.pi)⁻¹ * (4 * Cg / l + I_g) * Real.exp (-c_exp * (N : ℝ)),
        add_nonneg (freeKernel_zero_pos hl hE).le (mul_nonneg (mul_nonneg (by positivity)
          (add_nonneg (by positivity) hIg_nn)) (Real.exp_pos _).le), fun y hy y' hy' => ?_⟩
      have h1 := herr_bd y hy y' hy'
      have h2 := freeKernel_le_zero hl hE (y - y')
      have htri := abs_sub (freeKernel 1 E l (y - y')) (freeKernel 1 E l (y - y') - K_N y y')
      rw [sub_sub_cancel] at htri
      linarith
    obtain ⟨M_N, hMN_nn, hMN_bd⟩ := hK_N_bd
    let F_N : L2Section 1 (sectionAt O 0) →L[ℝ] L2Section 1 (sectionAt O l) :=
      kernelOpCLM hS0_open.measurableSet hS0_fin hSl_open.measurableSet hSl_fin
        K_N hK_N_cont M_N hMN_nn hMN_bd
    let monom (a : Fin (2 * N)) : L2Section 1 (sectionAt O l) :=
      have hmem : MemLp ((sectionAt O l).indicator (fun y : Euc 1 => (y 0) ^ (a : ℕ))) 2 volume := by
        refine (memLp_indicator_const 2 hSl_open.measurableSet.nullMeasurableSet
          (R ^ (a : ℕ)) (Or.inr hSl_fin.ne)).mono'
          (((PiLp.continuous_apply 2 _ 0).pow (a : ℕ)).aestronglyMeasurable.indicator hSl_open.measurableSet) ?_
        refine Eventually.of_forall fun y => ?_
        by_cases hy : y ∈ sectionAt O l
        · simp only [Set.indicator_of_mem hy, Real.norm_eq_abs, abs_pow, abs_of_nonneg (pow_nonneg hR_pos.le _)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hS_bd l ⟨hl.le, le_rfl⟩ y hy) _
        · simp [hy]
      ⟨hmem.toLp _, by
        show ∀ᵐ y ∂volume, y ∉ sectionAt O l → (hmem.toLp _ : Euc 1 → ℝ) y = 0
        filter_upwards [MemLp.coeFn_toLp hmem] with y hy hyS
        rw [hy]; exact Set.indicator_of_notMem hyS _⟩
    have hrange_sub : LinearMap.range F_N.toLinearMap ≤ Submodule.span ℝ (Set.range monom) := by
      rintro _ ⟨f, rfl⟩
      have hexp : ∃ c : Fin (2 * N) → ℝ, F_N f = ∑ a : Fin (2 * N), c a • monom a := by
        let α : Fin N → ℝ := fun r =>
          (2 * Real.pi)⁻¹ * ((-1 : ℝ) ^ (r : ℕ) / (((2 * (r : ℕ)).factorial) : ℝ)) *
            ∫ ξ in Set.Icc (-M) M, ξ ^ (2 * (r : ℕ)) * gFunc E l (|ξ|)
        have hK_N_poly : ∀ y y' : Euc 1, K_N y y' =
            ∑ a : Fin (2 * N), (y 0) ^ (a : ℕ) *
              (∑ r : Fin N, if (a : ℕ) ≤ 2 * (r : ℕ) then
                α r * (Nat.choose (2 * (r : ℕ)) (a : ℕ) : ℝ) * (-(y' 0)) ^ (2 * (r : ℕ) - (a : ℕ)) else 0) := by
          intro y y'
          have h1 : K_N y y' = ∑ r : Fin N, α r * (y 0 - y' 0) ^ (2 * (r : ℕ)) := by
            rw [Fin.sum_univ_eq_sum_range (fun r => ((2 * Real.pi)⁻¹ * ((-1 : ℝ) ^ r / ((2 * r).factorial : ℝ)) *
              ∫ ξ in Set.Icc (-M) M, ξ ^ (2 * r) * gFunc E l (|ξ|)) * (y 0 - y' 0) ^ (2 * r)) N]
            dsimp only [K_N]
            have hterm_int : ∀ r ∈ Finset.range N,
                IntegrableOn (fun ξ : ℝ =>
                  ((-1 : ℝ) ^ r * ((y 0 - y' 0) * ξ) ^ (2 * r) / ((2 * r).factorial : ℝ)) * gFunc E l (|ξ|))
                  (Set.Icc (-M) M) := fun r _ =>
              ((((continuous_const.mul ((continuous_const.mul continuous_id).pow (2 * r))).div_const _).mul
                ((continuousOn_gFunc hl hE).comp_continuous continuous_abs fun _ => abs_nonneg _)).continuousOn).integrableOn_Icc
            have hrew : (fun ξ : ℝ =>
                (∑ r ∈ Finset.range N, (-1 : ℝ) ^ r * ((y 0 - y' 0) * ξ) ^ (2 * r) / ((2 * r).factorial : ℝ)) *
                  gFunc E l (|ξ|)) =
                fun ξ => ∑ r ∈ Finset.range N,
                  ((-1 : ℝ) ^ r * ((y 0 - y' 0) * ξ) ^ (2 * r) / ((2 * r).factorial : ℝ)) * gFunc E l (|ξ|) := by
              ext ξ; rw [Finset.sum_mul]
            rw [hrew, integral_finset_sum' _ hterm_int, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => ?_
            have hpull : (fun ξ : ℝ =>
                ((-1 : ℝ) ^ r * ((y 0 - y' 0) * ξ) ^ (2 * r) / ((2 * r).factorial : ℝ)) * gFunc E l (|ξ|)) =
                fun ξ => ((-1 : ℝ) ^ r / ((2 * r).factorial : ℝ) * (y 0 - y' 0) ^ (2 * r)) *
                  (ξ ^ (2 * r) * gFunc E l (|ξ|)) := by
              ext ξ; rw [mul_pow]; ring
            rw [hpull, integral_const_mul]; ring
          rw [h1]
          have hbinom : ∀ r : Fin N,
              α r * (y 0 - y' 0) ^ (2 * (r : ℕ)) =
                ∑ a : Fin (2 * N), (y 0) ^ (a : ℕ) *
                  (if (a : ℕ) ≤ 2 * (r : ℕ) then
                    α r * (Nat.choose (2 * (r : ℕ)) (a : ℕ) : ℝ) * (-(y' 0)) ^ (2 * (r : ℕ) - (a : ℕ)) else 0) := by
            intro r
            rw [sub_eq_add_neg, add_pow, Finset.mul_sum]
            have hsub_range : Finset.range (2 * (r : ℕ) + 1) ⊆ Finset.range (2 * N) :=
              Finset.range_mono (by omega)
            rw [Fin.sum_univ_eq_sum_range (fun a => (y 0) ^ a *
              (if a ≤ 2 * (r : ℕ) then α r * ((2 * (r : ℕ)).choose a : ℝ) * (-(y' 0)) ^ (2 * (r : ℕ) - a) else 0)) (2 * N)]
            symm
            rw [← Finset.sum_subset hsub_range]
            · refine Finset.sum_congr rfl fun a ha => ?_
              have hle : a ≤ 2 * (r : ℕ) := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
              simp only [hle, ↓reduceIte]; ring
            · intro a _ hna
              have hgt : ¬ a ≤ 2 * (r : ℕ) := fun h => hna (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
              simp [hgt]
          simp_rw [hbinom]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
        let ψ (a : Fin (2 * N)) (y' : Euc 1) : ℝ :=
          ∑ r : Fin N, if (a : ℕ) ≤ 2 * (r : ℕ) then
            α r * (Nat.choose (2 * (r : ℕ)) (a : ℕ) : ℝ) * (-(y' 0)) ^ (2 * (r : ℕ) - (a : ℕ)) else 0
        refine ⟨fun a => ∫ y' : Euc 1, ψ a y' * (f : Euc 1 → ℝ) y', ?_⟩
        apply ext_inner_left ℝ
        intro g
        rw [kernelOpCLM_inner_eq, inner_sum]
        have hψ_int : ∀ a : Fin (2 * N), Integrable (fun y' : Euc 1 => ψ a y' * (f : Euc 1 → ℝ) y') := by
          intro a
          have hcont_ψ : Continuous (ψ a) := continuous_finset_sum' _ fun r _ => by
            split_ifs
            · exact continuous_const.mul (((PiLp.continuous_apply 2 _ 0).neg).pow _)
            · exact continuous_const
          obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : Euc 1) R).bddAbove_image (continuous_abs.comp hcont_ψ).continuousOn
          have hL1_f := integral_abs_le_sqrt_area_mul_norm hS0_fin hS0_open.measurableSet f
          refine (hL1_f.1.const_mul (max B 0)).mono'
            (hcont_ψ.aestronglyMeasurable.mul (Lp.aestronglyMeasurable (f : L2Plane 1))) ?_
          filter_upwards [f.2] with y' hy'
          by_cases hm : y' ∈ sectionAt O 0
          · rw [Real.norm_eq_abs, abs_mul]
            have hy'ball : y' ∈ Metric.closedBall (0 : Euc 1) R := by
              rw [Metric.mem_closedBall, dist_zero_right, norm_euc1]
              exact hS_bd 0 ⟨le_rfl, hl.le⟩ y' hm
            exact mul_le_mul_of_nonneg_right ((hB ⟨y', hy'ball, rfl⟩).trans (le_max_left _ _)) (abs_nonneg _)
          · rw [hy' hm, mul_zero, norm_zero]; positivity
        have hmonom_inner : ∀ a : Fin (2 * N),
            ⟪g, (∫ y' : Euc 1, ψ a y' * (f : Euc 1 → ℝ) y') • monom a⟫ =
              ∫ y : Euc 1, (g : Euc 1 → ℝ) y * ((y 0) ^ (a : ℕ) * ∫ y' : Euc 1, ψ a y' * (f : Euc 1 → ℝ) y') := by
          intro a
          change ⟪(g : L2Plane 1), (∫ y' : Euc 1, ψ a y' * (f : Euc 1 → ℝ) y') • (monom a : L2Plane 1)⟫ = _
          rw [real_inner_smul_right]
          change (∫ y' : Euc 1, ψ a y' * (f : Euc 1 → ℝ) y') * ⟪g, monom a⟫ = _
          rw [inner_L2Section_eq, ← integral_const_mul]
          refine integral_congr_ae ?_
          have hcoe : ((monom a : L2Section 1 (sectionAt O l)) : Euc 1 → ℝ) =ᵐ[volume]
              (sectionAt O l).indicator (fun y : Euc 1 => (y 0) ^ (a : ℕ)) := by
            dsimp only [monom]; exact MemLp.coeFn_toLp _
          filter_upwards [g.2, hcoe] with y hg hm
          rw [hm]
          by_cases hy : y ∈ sectionAt O l
          · rw [Set.indicator_of_mem hy]; ring
          · simp [hy, hg hy]
        simp_rw [hmonom_inner]
        have hterm_g : ∀ a : Fin (2 * N), Integrable (fun y : Euc 1 =>
            (g : Euc 1 → ℝ) y * ((y 0) ^ (a : ℕ) * ∫ y' : Euc 1, ψ a y' * (f : Euc 1 → ℝ) y')) := by
          intro a
          have hL1_g := integral_abs_le_sqrt_area_mul_norm hSl_fin hSl_open.measurableSet g
          refine (hL1_g.1.const_mul (R ^ (a : ℕ) * |∫ y' : Euc 1, ψ a y' * (f : Euc 1 → ℝ) y'|)).mono'
            ((Lp.aestronglyMeasurable (g : L2Plane 1)).mul
              (((PiLp.continuous_apply 2 _ 0).pow _).aestronglyMeasurable.mul aestronglyMeasurable_const)) ?_
          filter_upwards [g.2] with y hg
          by_cases hy : y ∈ sectionAt O l
          · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow]
            have h1 : |y 0| ^ (a : ℕ) ≤ R ^ (a : ℕ) :=
              pow_le_pow_left₀ (abs_nonneg _) (hS_bd l ⟨hl.le, le_rfl⟩ y hy) _
            calc |(g : Euc 1 → ℝ) y| * (|y 0| ^ (a : ℕ) * |∫ y', ψ a y' * (f : Euc 1 → ℝ) y'|)
                ≤ |(g : Euc 1 → ℝ) y| * (R ^ (a : ℕ) * |∫ y', ψ a y' * (f : Euc 1 → ℝ) y'|) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)) (abs_nonneg _)
              _ = _ := by ring
          · rw [hg hy, zero_mul, norm_zero]; positivity
        rw [← integral_finset_sum' _ fun a _ => hterm_g a]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        dsimp only
        rw [← Finset.mul_sum]; congr 1
        have hrew : (fun y' : Euc 1 => K_N y y' * (f : Euc 1 → ℝ) y') =
            fun y' => ∑ a : Fin (2 * N), (y 0) ^ (a : ℕ) * (ψ a y' * (f : Euc 1 → ℝ) y') := by
          ext y'; rw [hK_N_poly y y', Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => by dsimp [ψ]; ring
        rw [hrew, integral_finset_sum' _ fun a _ => (hψ_int a).const_mul _]
        refine Finset.sum_congr rfl fun a _ => integral_const_mul _ _
      obtain ⟨c, hc⟩ := hexp
      change F_N f ∈ _
      rw [hc]
      exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
    have hspan_fd : FiniteDimensional ℝ ↥(Submodule.span ℝ (Set.range monom)) :=
      FiniteDimensional.span_of_finite ℝ (Set.finite_range monom)
    have hF_fd : FiniteDimensional ℝ (LinearMap.range F_N.toLinearMap) :=
      Submodule.finiteDimensional_of_le hrange_sub
    have hF_rank : Module.finrank ℝ (LinearMap.range F_N.toLinearMap) ≤ 2 * N := by
      calc Module.finrank ℝ (LinearMap.range F_N.toLinearMap)
          ≤ Module.finrank ℝ ↥(Submodule.span ℝ (Set.range monom)) := Submodule.finrank_mono hrange_sub
        _ ≤ (Set.range monom).toFinset.card := finrank_span_le_card _
        _ = (Finset.univ.image monom).card := by rw [Set.toFinset_range]
        _ ≤ (Finset.univ : Finset (Fin (2 * N))).card := Finset.card_image_le
        _ = 2 * N := Finset.card_fin _
    have hnorm_diff : ‖fullSlabRestrictionOp 1 E l O - F_N‖ ≤
        A0 * Real.exp (-c_exp * (N : ℝ)) := by
      rw [fullSlabRestrictionOp_eq_kernelOpCLM hl hE hO]
      have h1 := kernelOpCLM_sub hS0_open.measurableSet hS0_fin hSl_open.measurableSet hSl_fin
        (fun y y' => freeKernel 1 E l (y - y')) K_N
        (continuous_uncurry_freeKernel hl hE) hK_N_cont
        (freeKernel 1 E l 0) M_N ((2 * Real.pi)⁻¹ * (4 * Cg / l + I_g) * Real.exp (-c_exp * (N : ℝ)))
        (freeKernel_zero_pos hl hE).le hMN_nn (mul_nonneg (mul_nonneg (by positivity)
          (add_nonneg (by positivity) hIg_nn)) (Real.exp_pos _).le)
        (fun y _ y' _ => freeKernel_le_zero hl hE (y - y')) hMN_bd herr_bd
      refine h1.trans ?_
      dsimp only [A0]
      have hre : ((2 * Real.pi)⁻¹ * (4 * Cg / l + I_g) * Real.exp (-c_exp * (N : ℝ))) *
          Real.sqrt ((volume (sectionAt O 0)).toReal * (volume (sectionAt O l)).toReal) =
          (((2 * Real.pi)⁻¹ * (4 * Cg / l + I_g)) *
            Real.sqrt ((volume (sectionAt O 0)).toReal * (volume (sectionAt O l)).toReal)) *
            Real.exp (-c_exp * (N : ℝ)) := by ring
      rw [hre]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      have hnn1 : 0 ≤ (2 * Real.pi)⁻¹ * (4 * Cg / l + I_g) := by positivity
      have hnn2 : 0 ≤ Real.sqrt ((volume (sectionAt O 0)).toReal * (volume (sectionAt O l)).toReal) :=
        Real.sqrt_nonneg _
      nlinarith
    exact (SingularValuesBasic.singularValue_le_opNorm_sub hF_fd hF_rank).trans hnorm_diff
  obtain ⟨A, hA_pos, hA⟩ := hdecay
  set B : ℝ := max (A * Real.exp c_exp) (‖fullSlabRestrictionOp 1 E l O‖ * Real.exp c_exp)
  have hB_nn : 0 ≤ B := le_trans (by positivity) (le_max_left _ _)
  have hall : ∀ j : ℕ, singularValue (fullSlabRestrictionOp 1 E l O) j ≤
      B * Real.exp (-(c_exp / 2) * (j : ℝ)) := by
    intro j
    by_cases hj : j < 2
    · calc singularValue (fullSlabRestrictionOp 1 E l O) j
          ≤ ‖fullSlabRestrictionOp 1 E l O‖ := SingularValuesBasic.singularValue_le_opNorm _ j
        _ = (‖fullSlabRestrictionOp 1 E l O‖ * Real.exp c_exp) * Real.exp (-c_exp) := by
            rw [mul_assoc, ← Real.exp_add]; simp
        _ ≤ B * Real.exp (-(c_exp / 2) * (j : ℝ)) := by
            refine mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le hB_nn
            have hj_le : (j : ℝ) ≤ 2 := by exact_mod_cast hj.le
            nlinarith
    · push Not at hj
      set N := j / 2
      have hN1 : 1 ≤ N := by omega
      have h2N_le : 2 * N ≤ j := Nat.mul_div_le j 2
      have hj_le : (j : ℝ) ≤ 2 * (N : ℝ) + 1 := by exact_mod_cast (show j ≤ 2 * N + 1 by omega)
      calc singularValue (fullSlabRestrictionOp 1 E l O) j
          ≤ singularValue (fullSlabRestrictionOp 1 E l O) (2 * N) :=
            singularValue_antitone _ h2N_le
        _ ≤ A * Real.exp (-c_exp * (N : ℝ)) := hA N hN1
        _ = (A * Real.exp c_exp) * Real.exp (-c_exp * ((N : ℝ) + 1)) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ B * Real.exp (-(c_exp / 2) * (j : ℝ)) := by
            refine mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le hB_nn
            nlinarith
  set r : ℝ := Real.exp (-(q * (c_exp / 2)))
  have hr_nn : 0 ≤ r := (Real.exp_pos _).le
  have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  refine Summable.of_nonneg_of_le (fun j => Real.rpow_nonneg (singularValue_nonneg _ j) q)
    (fun j => ?_) ((summable_geometric_of_lt_one hr_nn hr_lt1).mul_left (B ^ q))
  calc (singularValue (fullSlabRestrictionOp 1 E l O) j) ^ q
      ≤ (B * Real.exp (-(c_exp / 2) * (j : ℝ))) ^ q :=
        Real.rpow_le_rpow (singularValue_nonneg _ j) (hall j) hq.le
    _ = B ^ q * (Real.exp (-(c_exp / 2) * (j : ℝ))) ^ q :=
        Real.mul_rpow hB_nn (Real.exp_pos _).le
    _ = B ^ q * r ^ j := by
        congr 1
        rw [← Real.exp_mul, ← Real.exp_natCast_mul]
        congr 1; ring

/-! ## Section 1. Sharp End-Area Bound for `U = fullSlabRestrictionOp 1 E l O` for ALL Real `q ≥ 1` -/

def perBasis (R : ℝ) (M : ℕ) (k : Fin (2 * M + 1)) (x : ℝ) : ℝ :=
  if k.1 = 0 then (Real.sqrt (2 * R))⁻¹
  else if k.1 % 2 = 1 then
    (Real.sqrt R)⁻¹ * Real.cos ((((k.1 + 1) / 2 : ℕ) : ℝ) * Real.pi * x / R)
  else
    (Real.sqrt R)⁻¹ * Real.sin (((k.1 / 2 : ℕ) : ℝ) * Real.pi * x / R)

def perWeight (E l R : ℝ) (M : ℕ) (k : Fin (2 * M + 1)) : ℝ :=
  if k.1 = 0 then gFunc E l 0
  else if k.1 % 2 = 1 then gFunc E l ((((k.1 + 1) / 2 : ℕ) : ℝ) * Real.pi / R)
  else gFunc E l (((k.1 / 2 : ℕ) : ℝ) * Real.pi / R)

lemma perWeight_pos {E l R : ℝ} (hl : 0 < l) (hE : E < Real.pi ^ 2 / l ^ 2)
    (hR : 0 < R) (M : ℕ) (k : Fin (2 * M + 1)) : 0 < perWeight E l R M k := by
  unfold perWeight; split_ifs <;> exact gFunc_pos hl hE (by positivity)

lemma perBasis_abs_le {R : ℝ} (hR : 0 < R) (M : ℕ) (k : Fin (2 * M + 1)) (x : ℝ) :
    |perBasis R M k x| ≤ (Real.sqrt R)⁻¹ := by
  unfold perBasis; split_ifs
  · rw [abs_of_pos (by positivity)]
    exact inv_anti₀ (Real.sqrt_pos.mpr hR) (Real.sqrt_le_sqrt (by linarith))
  · rw [abs_mul, abs_of_pos (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  · rw [abs_mul, abs_of_pos (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)

lemma perBasis_continuous (R : ℝ) (M : ℕ) (k : Fin (2 * M + 1)) :
    Continuous (perBasis R M k) := by
  unfold perBasis; split_ifs <;> fun_prop

lemma integral_cos_periodic_zero {R : ℝ} (hR : 0 < R) {k : ℕ} (hk : 1 ≤ k) :
    ∫ x in (-R)..R, Real.cos ((k : ℝ) * Real.pi * x / R) = 0 := by
  set c : ℝ := (k : ℝ) * Real.pi / R
  have hc : c ≠ 0 := by positivity
  have hderiv : ∀ x : ℝ, HasDerivAt (fun t => Real.sin (c * t) / c) (Real.cos (c * x)) x := fun x => by
    have h1 : HasDerivAt (fun t => c * t) c x := by simpa using (hasDerivAt_id x).const_mul c
    have h2 : HasDerivAt (fun t => Real.sin (c * t)) (Real.cos (c * x) * c) x :=
      (Real.hasDerivAt_sin (c * x)).comp x h1
    have h3 : HasDerivAt (fun t => Real.sin (c * t) / c) (Real.cos (c * x) * c / c) x :=
      h2.div_const c
    rwa [mul_div_cancel_right₀ _ hc] at h3
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable (-R) R)
  have heq : (fun x : ℝ => Real.cos ((k : ℝ) * Real.pi * x / R)) = fun x => Real.cos (c * x) := by
    ext x; dsimp [c]; congr 1; ring
  rw [heq, hFTC]
  have hcR : c * R = (k : ℝ) * Real.pi := by dsimp [c]; field_simp [hR.ne']
  have hcMR : c * (-R) = -((k : ℝ) * Real.pi) := by rw [mul_neg, hcR]
  rw [hcR, hcMR, Real.sin_neg, Real.sin_nat_mul_pi]; simp

lemma integral_cos_mul_cos_periodic {R : ℝ} (hR : 0 < R) (m n : ℕ) :
    ∫ x in (-R)..R, Real.cos ((m : ℝ) * Real.pi * x / R) * Real.cos ((n : ℝ) * Real.pi * x / R) =
      if m = n then (if m = 0 then 2 * R else R) else 0 := by
  have hprod : ∀ x : ℝ,
      Real.cos ((m : ℝ) * Real.pi * x / R) * Real.cos ((n : ℝ) * Real.pi * x / R) =
        (Real.cos (((m + n : ℕ) : ℝ) * Real.pi * x / R) +
         Real.cos ((((m : ℤ) - (n : ℤ)) : ℝ) * Real.pi * x / R)) / 2 := by
    intro x
    rw [cos_mul_cos']
    push_cast
    congr 1; congr 1
    · congr 1; ring
    · congr 1; ring
  simp_rw [hprod]
  have hi1 : IntervalIntegrable (fun x : ℝ => Real.cos (((m + n : ℕ) : ℝ) * Real.pi * x / R)) volume (-R) R :=
    (Real.continuous_cos.comp (by fun_prop)).intervalIntegrable (-R) R
  have hi2 : IntervalIntegrable (fun x : ℝ => Real.cos ((((m : ℤ) - (n : ℤ)) : ℝ) * Real.pi * x / R)) volume (-R) R :=
    (Real.continuous_cos.comp (by fun_prop)).intervalIntegrable (-R) R
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add hi1 hi2]
  by_cases hmn : m = n
  · subst hmn
    simp only [↓reduceIte, sub_self, Int.cast_zero, zero_mul, zero_div, Real.cos_zero,
      intervalIntegral.integral_const, smul_eq_mul, mul_one]
    by_cases hm0 : m = 0
    · subst hm0
      simp only [↓reduceIte, Nat.add_zero, Nat.cast_zero, zero_mul, zero_div, Real.cos_zero,
        intervalIntegral.integral_const, smul_eq_mul, mul_one]
      ring
    · rw [if_neg hm0, integral_cos_periodic_zero hR (by omega)]
      ring
  · rw [if_neg hmn, integral_cos_periodic_zero hR (by omega), zero_add]
    set d := Int.natAbs ((m : ℤ) - (n : ℤ))
    have hd : 1 ≤ d := Int.natAbs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hmn))
    have hcos_eq : ∀ x : ℝ,
        Real.cos ((((m : ℤ) - (n : ℤ)) : ℝ) * Real.pi * x / R) =
          Real.cos ((d : ℝ) * Real.pi * x / R) := fun x => by
      rcases Int.natAbs_eq ((m : ℤ) - (n : ℤ)) with h | h
      · have h' : (m : ℤ) - (n : ℤ) = (d : ℤ) := h
        have hd_r : (((m : ℤ) - (n : ℤ)) : ℝ) = (d : ℝ) := by exact_mod_cast h'
        rw [hd_r]
      · have h' : (m : ℤ) - (n : ℤ) = -(d : ℤ) := h
        have hd_r : (((m : ℤ) - (n : ℤ)) : ℝ) = -(d : ℝ) := by exact_mod_cast h'
        rw [hd_r, neg_mul, neg_mul, neg_div, Real.cos_neg]
    simp_rw [hcos_eq]
    rw [integral_cos_periodic_zero hR hd, zero_div]

lemma integral_sin_mul_sin_periodic {R : ℝ} (hR : 0 < R) (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ∫ x in (-R)..R, Real.sin ((m : ℝ) * Real.pi * x / R) * Real.sin ((n : ℝ) * Real.pi * x / R) =
      if m = n then R else 0 := by
  have hprod : ∀ x : ℝ,
      Real.sin ((m : ℝ) * Real.pi * x / R) * Real.sin ((n : ℝ) * Real.pi * x / R) =
        (Real.cos ((((m : ℤ) - (n : ℤ)) : ℝ) * Real.pi * x / R) -
         Real.cos (((m + n : ℕ) : ℝ) * Real.pi * x / R)) / 2 := by
    intro x
    rw [sin_mul_sin']
    push_cast
    congr 1; congr 1
    · congr 1; ring
    · congr 1; ring
  simp_rw [hprod]
  have hi1 : IntervalIntegrable (fun x : ℝ => Real.cos ((((m : ℤ) - (n : ℤ)) : ℝ) * Real.pi * x / R)) volume (-R) R :=
    (Real.continuous_cos.comp (by fun_prop)).intervalIntegrable (-R) R
  have hi2 : IntervalIntegrable (fun x : ℝ => Real.cos (((m + n : ℕ) : ℝ) * Real.pi * x / R)) volume (-R) R :=
    (Real.continuous_cos.comp (by fun_prop)).intervalIntegrable (-R) R
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub hi1 hi2,
    integral_cos_periodic_zero hR (by omega), sub_zero]
  by_cases hmn : m = n
  · subst hmn
    simp only [↓reduceIte, sub_self, Int.cast_zero, zero_mul, zero_div, Real.cos_zero,
      intervalIntegral.integral_const, smul_eq_mul, mul_one]
    ring
  · rw [if_neg hmn]
    set d := Int.natAbs ((m : ℤ) - (n : ℤ))
    have hd : 1 ≤ d := Int.natAbs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hmn))
    have hcos_eq : ∀ x : ℝ,
        Real.cos ((((m : ℤ) - (n : ℤ)) : ℝ) * Real.pi * x / R) =
          Real.cos ((d : ℝ) * Real.pi * x / R) := fun x => by
      rcases Int.natAbs_eq ((m : ℤ) - (n : ℤ)) with h | h
      · have h' : (m : ℤ) - (n : ℤ) = (d : ℤ) := h
        have hd_r : (((m : ℤ) - (n : ℤ)) : ℝ) = (d : ℝ) := by exact_mod_cast h'
        rw [hd_r]
      · have h' : (m : ℤ) - (n : ℤ) = -(d : ℤ) := h
        have hd_r : (((m : ℤ) - (n : ℤ)) : ℝ) = -(d : ℝ) := by exact_mod_cast h'
        rw [hd_r, neg_mul, neg_mul, neg_div, Real.cos_neg]
    simp_rw [hcos_eq]
    rw [integral_cos_periodic_zero hR hd, zero_div]

lemma integral_cos_mul_sin_periodic (R : ℝ) (m n : ℕ) :
    ∫ x in (-R)..R, Real.cos ((m : ℝ) * Real.pi * x / R) * Real.sin ((n : ℝ) * Real.pi * x / R) = 0 := by
  have hcomp := intervalIntegral.integral_comp_neg
    (fun x => Real.cos ((m : ℝ) * Real.pi * x / R) * Real.sin ((n : ℝ) * Real.pi * x / R)) (a := -R) (b := R)
  have hneg : ∀ x : ℝ,
      Real.cos ((m : ℝ) * Real.pi * (-x) / R) * Real.sin ((n : ℝ) * Real.pi * (-x) / R) =
        -(Real.cos ((m : ℝ) * Real.pi * x / R) * Real.sin ((n : ℝ) * Real.pi * x / R)) := fun x => by
    have h1 : (m : ℝ) * Real.pi * (-x) / R = -((m : ℝ) * Real.pi * x / R) := by ring
    have h2 : (n : ℝ) * Real.pi * (-x) / R = -((n : ℝ) * Real.pi * x / R) := by ring
    rw [h1, h2, Real.cos_neg, Real.sin_neg]; ring
  simp_rw [hneg, intervalIntegral.integral_neg] at hcomp
  rw [neg_neg] at hcomp
  linarith

lemma perBasis_orthonormal_interval {R : ℝ} (hR : 0 < R) (M : ℕ)
    (i j : Fin (2 * M + 1)) :
    ∫ x in (-R)..R, perBasis R M i x * perBasis R M j x = if i = j then 1 else 0 := by
  have hsqR : (Real.sqrt R)⁻¹ * (Real.sqrt R)⁻¹ = R⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hR.le]
  unfold perBasis
  by_cases hi0 : i.1 = 0 <;> by_cases hj0 : j.1 = 0
  · have hij : i = j := Fin.ext (by omega)
    simp only [hi0, hj0, hij, ↓reduceIte]
    rw [intervalIntegral.integral_const, smul_eq_mul]
    have hsq : (Real.sqrt (2 * R))⁻¹ * (Real.sqrt (2 * R))⁻¹ = (2 * R)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
    rw [hsq]; field_simp [hR.ne']; ring
  · have hij : i ≠ j := fun h => hj0 (by rw [← h]; exact hi0)
    simp only [hi0, hj0, hij, ↓reduceIte]
    split_ifs with hj1
    · have hpull : (fun x : ℝ => (Real.sqrt (2 * R))⁻¹ *
          ((Real.sqrt R)⁻¹ * Real.cos ((((j.1 + 1) / 2 : ℕ) : ℝ) * Real.pi * x / R))) =
          fun x => ((Real.sqrt (2 * R))⁻¹ * (Real.sqrt R)⁻¹) *
            (Real.cos ((0 : ℕ) * Real.pi * x / R) *
              Real.cos ((((j.1 + 1) / 2 : ℕ) : ℝ) * Real.pi * x / R)) := by
        ext x; simp [mul_assoc]
      rw [hpull, intervalIntegral.integral_const_mul, integral_cos_mul_cos_periodic hR]
      have hne : (0 : ℕ) ≠ (j.1 + 1) / 2 := by omega
      simp [hne]
    · have hpull : (fun x : ℝ => (Real.sqrt (2 * R))⁻¹ *
          ((Real.sqrt R)⁻¹ * Real.sin (((j.1 / 2 : ℕ) : ℝ) * Real.pi * x / R))) =
          fun x => ((Real.sqrt (2 * R))⁻¹ * (Real.sqrt R)⁻¹) *
            (Real.cos ((0 : ℕ) * Real.pi * x / R) *
              Real.sin (((j.1 / 2 : ℕ) : ℝ) * Real.pi * x / R)) := by
        ext x; simp [mul_assoc]
      rw [hpull, intervalIntegral.integral_const_mul, integral_cos_mul_sin_periodic R, mul_zero]
  · have hij : i ≠ j := fun h => hi0 (by rw [h]; exact hj0)
    simp only [hi0, hj0, hij, ↓reduceIte]
    split_ifs with hi1
    · have hpull : (fun x : ℝ => ((Real.sqrt R)⁻¹ *
          Real.cos ((((i.1 + 1) / 2 : ℕ) : ℝ) * Real.pi * x / R)) * (Real.sqrt (2 * R))⁻¹) =
          fun x => ((Real.sqrt R)⁻¹ * (Real.sqrt (2 * R))⁻¹) *
            (Real.cos ((((i.1 + 1) / 2 : ℕ) : ℝ) * Real.pi * x / R) *
              Real.cos ((0 : ℕ) * Real.pi * x / R)) := by
        ext x; simp; ring
      rw [hpull, intervalIntegral.integral_const_mul, integral_cos_mul_cos_periodic hR]
      have hne : (i.1 + 1) / 2 ≠ 0 := by omega
      simp [hne]
    · have hpull : (fun x : ℝ => ((Real.sqrt R)⁻¹ *
          Real.sin (((i.1 / 2 : ℕ) : ℝ) * Real.pi * x / R)) * (Real.sqrt (2 * R))⁻¹) =
          fun x => ((Real.sqrt R)⁻¹ * (Real.sqrt (2 * R))⁻¹) *
            (Real.cos ((0 : ℕ) * Real.pi * x / R) *
              Real.sin (((i.1 / 2 : ℕ) : ℝ) * Real.pi * x / R)) := by
        ext x; simp; ring
      rw [hpull, intervalIntegral.integral_const_mul, integral_cos_mul_sin_periodic R, mul_zero]
  · simp only [hi0, hj0, ↓reduceIte]
    by_cases hi1 : i.1 % 2 = 1 <;> by_cases hj1 : j.1 % 2 = 1
    · simp only [hi1, hj1, ↓reduceIte]
      have hpull : (fun x : ℝ =>
          ((Real.sqrt R)⁻¹ * Real.cos ((((i.1 + 1) / 2 : ℕ) : ℝ) * Real.pi * x / R)) *
          ((Real.sqrt R)⁻¹ * Real.cos ((((j.1 + 1) / 2 : ℕ) : ℝ) * Real.pi * x / R))) =
          fun x => R⁻¹ * (Real.cos ((((i.1 + 1) / 2 : ℕ) : ℝ) * Real.pi * x / R) *
            Real.cos ((((j.1 + 1) / 2 : ℕ) : ℝ) * Real.pi * x / R)) := by
        ext x; rw [← hsqR]; ring
      rw [hpull, intervalIntegral.integral_const_mul, integral_cos_mul_cos_periodic hR]
      by_cases hij : i = j
      · subst hij
        have hne0 : (i.1 + 1) / 2 ≠ 0 := by omega
        simp [hne0, inv_mul_cancel₀ hR.ne']
      · have hne : (i.1 + 1) / 2 ≠ (j.1 + 1) / 2 := by intro h; exact hij (Fin.ext (by omega))
        simp [hij, hne]
    · have hij : i ≠ j := fun h => hj1 (by rw [← h]; exact hi1)
      simp only [hi1, hj1, hij, ↓reduceIte]
      have hpull : (fun x : ℝ =>
          ((Real.sqrt R)⁻¹ * Real.cos ((((i.1 + 1) / 2 : ℕ) : ℝ) * Real.pi * x / R)) *
          ((Real.sqrt R)⁻¹ * Real.sin (((j.1 / 2 : ℕ) : ℝ) * Real.pi * x / R))) =
          fun x => R⁻¹ * (Real.cos ((((i.1 + 1) / 2 : ℕ) : ℝ) * Real.pi * x / R) *
            Real.sin (((j.1 / 2 : ℕ) : ℝ) * Real.pi * x / R)) := by
        ext x; rw [← hsqR]; ring
      rw [hpull, intervalIntegral.integral_const_mul, integral_cos_mul_sin_periodic R, mul_zero]
    · have hij : i ≠ j := fun h => hi1 (by rw [h]; exact hj1)
      simp only [hi1, hj1, hij, ↓reduceIte]
      have hpull : (fun x : ℝ =>
          ((Real.sqrt R)⁻¹ * Real.sin (((i.1 / 2 : ℕ) : ℝ) * Real.pi * x / R)) *
          ((Real.sqrt R)⁻¹ * Real.cos ((((j.1 + 1) / 2 : ℕ) : ℝ) * Real.pi * x / R))) =
          fun x => R⁻¹ * (Real.cos ((((j.1 + 1) / 2 : ℕ) : ℝ) * Real.pi * x / R) *
            Real.sin (((i.1 / 2 : ℕ) : ℝ) * Real.pi * x / R)) := by
        ext x; rw [← hsqR]; ring
      rw [hpull, intervalIntegral.integral_const_mul, integral_cos_mul_sin_periodic R, mul_zero]
    · simp only [hi1, hj1, ↓reduceIte]
      have hpull : (fun x : ℝ =>
          ((Real.sqrt R)⁻¹ * Real.sin (((i.1 / 2 : ℕ) : ℝ) * Real.pi * x / R)) *
          ((Real.sqrt R)⁻¹ * Real.sin (((j.1 / 2 : ℕ) : ℝ) * Real.pi * x / R))) =
          fun x => R⁻¹ * (Real.sin (((i.1 / 2 : ℕ) : ℝ) * Real.pi * x / R) *
            Real.sin (((j.1 / 2 : ℕ) : ℝ) * Real.pi * x / R)) := by
        ext x; rw [← hsqR]; ring
      rw [hpull, intervalIntegral.integral_const_mul,
        integral_sin_mul_sin_periodic hR _ _ (by omega) (by omega)]
      by_cases hij : i = j
      · subst hij; simp [inv_mul_cancel₀ hR.ne']
      · have hne : i.1 / 2 ≠ j.1 / 2 := by intro h; exact hij (Fin.ext (by omega))
        simp [hij, hne]

lemma periodic_riemann_le_freeSchattenConst {E l R q : ℝ}
    (hl : 0 < l) (hE : E < Real.pi ^ 2 / l ^ 2) (hR : 0 < R) (hq : 0 < q) (M : ℕ) :
    R⁻¹ * ∑ n ∈ Finset.range M, (gFunc E l (((n + 1 : ℕ) : ℝ) * Real.pi / R)) ^ q ≤
      freeSchattenConst 1 E l q := by
  set δ : ℝ := Real.pi / R
  have hδ_pos : 0 < δ := div_pos Real.pi_pos hR
  have hgq_int : Integrable (fun x : ℝ => (gFunc E l (|x|)) ^ q) := by
    obtain ⟨Cg, hCg_pos, hCg⟩ := gFunc_exp_decay hl hE
    have h1d : Integrable (fun x : ℝ => Real.exp (-(q * (l / 2)) * |x|)) := by
      have h1 : IntegrableOn (fun x : ℝ => Real.exp (-(q * (l / 2)) * |x|)) (Set.Ioi 0) :=
        (integrableOn_exp_mul_Ioi (by nlinarith : -(q * (l / 2)) < 0) 0).congr_fun
          (fun x hx => by dsimp; rw [abs_of_pos hx]) measurableSet_Ioi
      have h2 : IntegrableOn (fun x : ℝ => Real.exp (-(q * (l / 2)) * |x|)) (Set.Iic 0) :=
        (integrableOn_exp_mul_Iic (by positivity : 0 < q * (l / 2)) 0).congr_fun
          (fun x hx => by dsimp; rw [abs_of_nonpos hx]; ring_nf) measurableSet_Iic
      simpa [Set.Iic_union_Ioi] using h2.union h1
    refine (h1d.const_mul (Cg ^ q)).mono'
      (((continuousOn_gFunc hl hE).comp_continuous continuous_abs fun _ => abs_nonneg _).rpow_const
        (fun _ => Or.inr hq.le)).aestronglyMeasurable ?_
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (gFunc_pos hl hE (abs_nonneg _)).le q)]
    calc (gFunc E l (|x|)) ^ q ≤ (Cg * Real.exp (-(l / 2) * |x|)) ^ q :=
          Real.rpow_le_rpow (gFunc_pos hl hE (abs_nonneg _)).le (hCg (|x|) (abs_nonneg _)) hq.le
      _ = Cg ^ q * Real.exp (-(q * (l / 2)) * |x|) := by
          rw [Real.mul_rpow hCg_pos.le (Real.exp_pos _).le, ← Real.exp_mul]; congr 2; ring
  have hstep_le : ∀ n : ℕ,
      δ * (gFunc E l (((n + 1 : ℕ) : ℝ) * δ)) ^ q ≤
        ∫ x in ((n : ℝ) * δ)..(((n + 1 : ℕ) : ℝ) * δ), (gFunc E l x) ^ q := by
    intro n
    have ha_le : (n : ℝ) * δ ≤ ((n + 1 : ℕ) : ℝ) * δ := by push_cast; nlinarith
    have hlen : ((n + 1 : ℕ) : ℝ) * δ - (n : ℝ) * δ = δ := by push_cast; ring
    calc δ * (gFunc E l (((n + 1 : ℕ) : ℝ) * δ)) ^ q
        = ∫ _x in ((n : ℝ) * δ)..(((n + 1 : ℕ) : ℝ) * δ), (gFunc E l (((n + 1 : ℕ) : ℝ) * δ)) ^ q := by
          rw [intervalIntegral.integral_const, smul_eq_mul, hlen]
      _ ≤ ∫ x in ((n : ℝ) * δ)..(((n + 1 : ℕ) : ℝ) * δ), (gFunc E l x) ^ q := by
          refine intervalIntegral.integral_mono_on ha_le intervalIntegrable_const ?_ fun x hx => ?_
          · exact (((continuousOn_gFunc hl hE).mono (fun x (hx : x ∈ Set.Icc _ _) =>
              le_trans (by positivity) hx.1)).rpow_const
              (fun _ _ => Or.inr hq.le)).intervalIntegrable_of_Icc ha_le
          · exact Real.rpow_le_rpow (gFunc_pos hl hE (by positivity)).le
              (gFunc_antitone hl hE (le_trans (by positivity) hx.1) hx.2) hq.le
  have hsum_le : ∑ n ∈ Finset.range M, δ * (gFunc E l (((n + 1 : ℕ) : ℝ) * δ)) ^ q ≤
      ∫ x in (0 : ℝ)..((M : ℝ) * δ), (gFunc E l x) ^ q := by
    have h1 := Finset.sum_le_sum fun n (_ : n ∈ Finset.range M) => hstep_le n
    refine h1.trans (le_of_eq ?_)
    have htele : ∀ K : ℕ,
        ∑ n ∈ Finset.range K, ∫ x in ((n : ℝ) * δ)..(((n + 1 : ℕ) : ℝ) * δ), (gFunc E l x) ^ q =
          ∫ x in (0 : ℝ)..((K : ℝ) * δ), (gFunc E l x) ^ q := by
      intro K; induction K with
      | zero => simp
      | succ K ih =>
        rw [Finset.sum_range_succ, ih]
        exact intervalIntegral.integral_add_adjacent_intervals
          ((((continuousOn_gFunc hl hE).mono (fun x (hx : x ∈ Set.Icc _ _) => hx.1)).rpow_const
            (fun _ _ => Or.inr hq.le)).intervalIntegrable_of_Icc (by positivity))
          ((((continuousOn_gFunc hl hE).mono (fun x (hx : x ∈ Set.Icc _ _) =>
            le_trans (by positivity) hx.1)).rpow_const
            (fun _ _ => Or.inr hq.le)).intervalIntegrable_of_Icc (by push_cast; nlinarith))
    exact htele M
  have hfree_eq : freeSchattenConst 1 E l q = Real.pi⁻¹ * ∫ x in Set.Ioi (0 : ℝ), (gFunc E l x) ^ q := by
    unfold freeSchattenConst
    have hpref : (2 * Real.pi) ^ (-(1 : ℕ) : ℝ) = (2 * Real.pi)⁻¹ := by norm_num [Real.rpow_neg_one]
    rw [hpref]
    have h1d : ∫ ξ : Euc 1, (gFunc E l ‖ξ‖) ^ q = ∫ x : ℝ, (gFunc E l (|x|)) ^ q := by
      rw [← volume_preserving_euc1MeasEquiv.integral_comp' (f := euc1MeasEquiv)
        (fun x : ℝ => (gFunc E l (|x|)) ^ q)]
      congr 1; ext ξ; rw [euc1MeasEquiv_apply, norm_euc1]
    have hsplit0 : ∫ x : ℝ, (gFunc E l (|x|)) ^ q =
        (∫ x in Set.Iic (0 : ℝ), (gFunc E l (|x|)) ^ q) +
        (∫ x in Set.Ioi (0 : ℝ), (gFunc E l (|x|)) ^ q) := by
      rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
      exact setIntegral_union (Set.disjoint_left.mpr fun x h1 h2 => not_lt.mpr h1 h2)
        measurableSet_Ioi hgq_int.integrableOn hgq_int.integrableOn
    rw [h1d, hsplit0]
    have heven : ∫ x in Set.Iic (0 : ℝ), (gFunc E l (|x|)) ^ q = ∫ x in Set.Ioi (0 : ℝ), (gFunc E l x) ^ q := by
      rw [← MeasureTheory.setIntegral_congr_set Iio_ae_eq_Iic]
      have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
      have h1 := hmp.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
        (fun x : ℝ => (gFunc E l (|x|)) ^ q) (Set.Ioi (0 : ℝ))
      have hpre : Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by ext x; simp
      rw [hpre] at h1
      simp_rw [abs_neg] at h1
      rw [h1]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      rw [abs_of_pos hx]
    have hpos_eq : ∫ x in Set.Ioi (0 : ℝ), (gFunc E l (|x|)) ^ q = ∫ x in Set.Ioi (0 : ℝ), (gFunc E l x) ^ q :=
      setIntegral_congr_fun measurableSet_Ioi fun x hx => by rw [abs_of_pos hx]
    rw [heven, hpos_eq]; ring
  rw [hfree_eq]
  have hrew_lhs : R⁻¹ * ∑ n ∈ Finset.range M, (gFunc E l (((n + 1 : ℕ) : ℝ) * Real.pi / R)) ^ q =
      Real.pi⁻¹ * ∑ n ∈ Finset.range M, δ * (gFunc E l (((n + 1 : ℕ) : ℝ) * δ)) ^ q := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    dsimp [δ]; rw [mul_div_assoc]; field_simp [Real.pi_ne_zero, hR.ne']
  rw [hrew_lhs]
  refine mul_le_mul_of_nonneg_left (hsum_le.trans ?_) (by positivity)
  rw [intervalIntegral.integral_of_le (by positivity)]
  have hsub : Set.Ioc (0 : ℝ) ((M : ℝ) * δ) ⊆ Set.Ioi (0 : ℝ) := fun x hx => hx.1
  exact setIntegral_mono_set
    (hgq_int.integrableOn.congr_fun (fun x hx => by dsimp only; rw [abs_of_pos hx]) measurableSet_Ioi)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx =>
      Real.rpow_nonneg (gFunc_pos hl hE hx.le).le q)
    (Eventually.of_forall fun x hx => hsub hx)

lemma periodic_truncated_bound {E l R q : ℝ}
    (hl : 0 < l) (hE : E < Real.pi ^ 2 / l ^ 2) (hR : 0 < R) (hq : 1 ≤ q)
    {S₀ Sₗ : Set (Euc 1)}
    (hS₀_meas : MeasurableSet S₀) (hS₀_fin : volume S₀ < ⊤)
    (hSₗ_meas : MeasurableSet Sₗ) (hSₗ_fin : volume Sₗ < ⊤)
    (hS₀_sub : S₀ ⊆ {y : Euc 1 | y 0 ∈ Set.Ioo (-R) R})
    (hSₗ_sub : Sₗ ⊆ {y : Euc 1 | y 0 ∈ Set.Ioo (-R) R})
    (M : ℕ) :
    ∃ U_RM : L2Section 1 S₀ →L[ℝ] L2Section 1 Sₗ,
      (∀ f g, ⟪g, U_RM f⟫ =
        ∫ y : Euc 1, (g : Euc 1 → ℝ) y * ∫ y' : Euc 1,
          (∑ k : Fin (2 * M + 1), perWeight E l R M k * perBasis R M k (y 0) * perBasis R M k (y' 0)) *
            (f : Euc 1 → ℝ) y') ∧
      Summable (fun j : ℕ => (singularValue U_RM j) ^ q) ∧
      schattenSum U_RM q ≤
        Real.sqrt ((volume S₀).toReal * (volume Sₗ).toReal) *
          ((2 * R)⁻¹ * (gFunc E l 0) ^ q + freeSchattenConst 1 E l q) := by
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  let I_R : Set (Euc 1) := {y : Euc 1 | y 0 ∈ Set.Ioo (-R) R}
  have hIR_meas : MeasurableSet I_R := (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)).measurableSet
  have hIR_fin : volume I_R < ⊤ := by
    have heq : I_R = euc1MeasEquiv ⁻¹' Set.Ioo (-R) R := rfl
    rw [heq, volume_preserving_euc1MeasEquiv.measure_preimage measurableSet_Ioo.nullMeasurableSet]
    exact measure_Ioo_lt_top
  let φ_memLp (k : Fin (2 * M + 1)) : MemLp (I_R.indicator (fun y : Euc 1 => perBasis R M k (y 0))) 2 volume :=
    (memLp_indicator_const 2 hIR_meas.nullMeasurableSet (Real.sqrt R)⁻¹ (Or.inr hIR_fin.ne)).mono'
      (((perBasis_continuous R M k).comp (PiLp.continuous_apply 2 _ 0)).aestronglyMeasurable.indicator hIR_meas)
      (Eventually.of_forall fun y => by
        by_cases hy : y ∈ I_R
        · simp only [Set.indicator_of_mem hy, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < (Real.sqrt R)⁻¹)]
          exact perBasis_abs_le hR M k (y 0)
        · simp [hy])
  let φ : Fin (2 * M + 1) → L2Plane 1 := fun k => (φ_memLp k).toLp _
  have hφ_orth : Orthonormal ℝ φ := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [L2.inner_def]
    have hae : (fun y : Euc 1 => ⟪(φ i : Euc 1 → ℝ) y, (φ j : Euc 1 → ℝ) y⟫) =ᵐ[volume]
        I_R.indicator (fun y => perBasis R M i (y 0) * perBasis R M j (y 0)) := by
      filter_upwards [MemLp.coeFn_toLp (φ_memLp i), MemLp.coeFn_toLp (φ_memLp j)] with y hi hj
      rw [hi, hj]
      by_cases hy : y ∈ I_R
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, Set.indicator_of_mem hy]
        simp only [RCLike.inner_apply, conj_trivial, mul_comm]
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, inner_zero_left]
    rw [integral_congr_ae hae, integral_indicator hIR_meas]
    have hset : ∫ y in I_R, perBasis R M i (y 0) * perBasis R M j (y 0) =
        ∫ x in (-R)..R, perBasis R M i x * perBasis R M j x := by
      rw [intervalIntegral.integral_of_le (by linarith), ← MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc]
      exact volume_preserving_euc1MeasEquiv.setIntegral_preimage_emb
        euc1MeasEquiv.measurableEmbedding (fun x => perBasis R M i x * perBasis R M j x) (Set.Ioo (-R) R)
    rw [hset, perBasis_orthonormal_interval hR M i j]
  -- Helper: L_S : L2Section 1 S →L[ℝ] Euc (2M + 1) with Jensen + Bessel bound
  have hLS_bound : ∀ {S : Set (Euc 1)}, MeasurableSet S → volume S < ⊤ → S ⊆ I_R →
      ∃ L_S : L2Section 1 S →L[ℝ] Euc (2 * M + 1),
        (∀ f k, (L_S f) k = Real.sqrt (perWeight E l R M k) * ⟪φ k, (f : L2Plane 1)⟫) ∧
        schattenSum L_S (2 * q) ≤
          (volume S).toReal * ((2 * R)⁻¹ * (gFunc E l 0) ^ q + freeSchattenConst 1 E l q) := by
    intro S hS_meas hS_fin hS_sub
    let L_S : L2Section 1 S →L[ℝ] Euc (2 * M + 1) :=
      LinearMap.mkContinuous
        { toFun := fun f => WithLp.toLp 2 fun k => Real.sqrt (perWeight E l R M k) * ⟪φ k, (f : L2Plane 1)⟫
          map_add' := fun f₁ f₂ => by ext k; simp [inner_add_right, mul_add]
          map_smul' := fun c f => by
            ext k
            change Real.sqrt (perWeight E l R M k) * ⟪φ k, c • (f : L2Plane 1)⟫ =
              c * (Real.sqrt (perWeight E l R M k) * ⟪φ k, (f : L2Plane 1)⟫)
            rw [real_inner_smul_right]; ring }
        (Real.sqrt (∑ k : Fin (2 * M + 1), perWeight E l R M k))
        (fun f => by
          have hsq : ‖WithLp.toLp 2 (fun k => Real.sqrt (perWeight E l R M k) * ⟪φ k, (f : L2Plane 1)⟫)‖ ^ 2 ≤
              (Real.sqrt (∑ k : Fin (2 * M + 1), perWeight E l R M k) * ‖f‖) ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq, mul_pow,
              Real.sq_sqrt (Finset.sum_nonneg fun k _ => (perWeight_pos hl hE hR M k).le),
              Finset.sum_mul]
            refine Finset.sum_le_sum fun k _ => ?_
            rw [mul_pow, Real.sq_sqrt (perWeight_pos hl hE hR M k).le]
            have hcs : ⟪φ k, (f : L2Plane 1)⟫ ^ 2 ≤ ‖f‖ ^ 2 := by
              have h1 := abs_real_inner_le_norm (φ k) (f : L2Plane 1)
              rw [hφ_orth.1 k, one_mul] at h1
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
            exact mul_le_mul_of_nonneg_left hcs (perWeight_pos hl hE hR M k).le
          exact le_of_sq_le_sq hsq (by positivity))
    refine ⟨L_S, fun _ _ => rfl, ?_⟩
    have hfd_range : FiniteDimensional ℝ (LinearMap.range L_S.toLinearMap) := inferInstance
    obtain ⟨hV_fd, L_fin, hL_fin_val, _, hL_sing⟩ :=
      exists_finDim_factor_of_finiteRank hfd_range
    have : FiniteDimensional ℝ (LinearMap.range L_S.adjoint.toLinearMap) := hV_fd
    set d := Module.finrank ℝ (LinearMap.range L_S.adjoint.toLinearMap)
    set hSym := L_fin.toLinearMap.isSymmetric_adjoint_comp_self
    set bV : OrthonormalBasis (Fin d) ℝ (LinearMap.range L_S.adjoint.toLinearMap) :=
      hSym.eigenvectorBasis rfl
    have hschatten_eq : schattenSum L_S (2 * q) =
        ∑ i : Fin d, (‖L_S (bV i : L2Section 1 S)‖ ^ 2) ^ q := by
      unfold schattenSum
      rw [tsum_eq_sum (s := Finset.range d)]
      · rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hL_sing i.1, singularValue_eq_linearMap_singularValues]
        have hnorm_sq : ‖L_S (bV i : L2Section 1 S)‖ ^ 2 = (L_fin.toLinearMap.singularValues i.1) ^ 2 := by
          have h1 : ‖L_S (bV i : L2Section 1 S)‖ ^ 2 = ‖L_fin (bV i)‖ ^ 2 := by
            rw [← hL_fin_val (bV i)]; rfl
          rw [h1, ← real_inner_self_eq_norm_sq]
          have h2 : ⟪L_fin (bV i), L_fin (bV i)⟫ = ⟪bV i, (L_fin.toLinearMap.adjoint ∘ₗ L_fin.toLinearMap) (bV i)⟫ := by
            change ⟪L_fin.toLinearMap (bV i), L_fin.toLinearMap (bV i)⟫ = _
            rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right]
          rw [h2, hSym.apply_eigenvectorBasis rfl i, RCLike.ofReal_real_eq_id, id_eq,
            real_inner_smul_right, real_inner_self_eq_norm_sq, bV.orthonormal.1 i, one_pow, mul_one]
          exact (L_fin.toLinearMap.sq_singularValues_of_lt rfl i.2).symm
        rw [hnorm_sq, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (L_fin.toLinearMap.singularValues_nonneg _)]
        congr 1
      · intro j hj
        have hge : d ≤ j := not_lt.mp (Finset.mem_range.not.mp hj)
        rw [hL_sing j, singularValue_eq_linearMap_singularValues,
          L_fin.toLinearMap.singularValues_of_finrank_le hge, Real.zero_rpow (by positivity)]
    rw [hschatten_eq]
    have hjensen_i : ∀ i : Fin d,
        (‖L_S (bV i : L2Section 1 S)‖ ^ 2) ^ q ≤
          ∑ k : Fin (2 * M + 1), ⟪φ k, ((bV i : L2Section 1 S) : L2Plane 1)⟫ ^ 2 * (perWeight E l R M k) ^ q := by
      intro i
      have hnorm_i : ‖L_S (bV i : L2Section 1 S)‖ ^ 2 =
          ∑ k : Fin (2 * M + 1), ⟪φ k, ((bV i : L2Section 1 S) : L2Plane 1)⟫ ^ 2 * perWeight E l R M k := by
        rw [EuclideanSpace.real_norm_sq_eq]
        refine Finset.sum_congr rfl fun k _ => ?_
        change (Real.sqrt (perWeight E l R M k) * ⟪φ k, ((bV i : L2Section 1 S) : L2Plane 1)⟫) ^ 2 = _
        rw [mul_pow, Real.sq_sqrt (perWeight_pos hl hE hR M k).le, mul_comm]
      have hbessel_i : ∑ k : Fin (2 * M + 1), ⟪φ k, ((bV i : L2Section 1 S) : L2Plane 1)⟫ ^ 2 ≤ 1 := by
        have h1 := bessel_sum_sq_le Finset.univ hφ_orth ((bV i : L2Section 1 S) : L2Plane 1)
        have hv1 : ‖((bV i : L2Section 1 S) : L2Plane 1)‖ = 1 := bV.orthonormal.1 i
        simpa [hv1] using h1
      let w : Option (Fin (2 * M + 1)) → ℝ := fun o =>
        match o with
        | some k => ⟪φ k, ((bV i : L2Section 1 S) : L2Plane 1)⟫ ^ 2
        | none => 1 - ∑ k : Fin (2 * M + 1), ⟪φ k, ((bV i : L2Section 1 S) : L2Plane 1)⟫ ^ 2
      let p : Option (Fin (2 * M + 1)) → ℝ := fun o =>
        match o with
        | some k => perWeight E l R M k
        | none => 0
      have hw_nn : ∀ o ∈ (Finset.univ : Finset (Option (Fin (2 * M + 1)))), 0 ≤ w o := by
        intro o _; cases o with
        | none => dsimp [w]; linarith
        | some k => exact sq_nonneg _
      have hw_sum : ∑ o : Option (Fin (2 * M + 1)), w o = 1 := by
        rw [Fintype.sum_option]; dsimp [w]; ring
      have hp_mem : ∀ o ∈ (Finset.univ : Finset (Option (Fin (2 * M + 1)))), p o ∈ Set.Ici (0 : ℝ) := by
        intro o _; cases o with
        | none => exact le_rfl
        | some k => exact (perWeight_pos hl hE hR M k).le
      have hj := (convexOn_rpow hq).map_sum_le hw_nn hw_sum hp_mem
      rw [Fintype.sum_option, Fintype.sum_option] at hj
      simp only [smul_eq_mul, p, w, mul_zero, zero_add, Real.zero_rpow hq_pos.ne'] at hj
      rw [hnorm_i]; exact hj
    have hbessel_k : ∀ k : Fin (2 * M + 1),
        ∑ i : Fin d, ⟪φ k, ((bV i : L2Section 1 S) : L2Plane 1)⟫ ^ 2 ≤
          ∫ y in S, (perBasis R M k (y 0)) ^ 2 := by
      intro k
      have hPk_memLp : MemLp (S.indicator (fun y : Euc 1 => perBasis R M k (y 0))) 2 volume :=
        (memLp_indicator_const 2 hS_meas.nullMeasurableSet (Real.sqrt R)⁻¹ (Or.inr hS_fin.ne)).mono'
          (((perBasis_continuous R M k).comp (PiLp.continuous_apply 2 _ 0)).aestronglyMeasurable.indicator hS_meas)
          (Eventually.of_forall fun y => by
            by_cases hy : y ∈ S
            · simp only [Set.indicator_of_mem hy, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < (Real.sqrt R)⁻¹)]
              exact perBasis_abs_le hR M k (y 0)
            · simp [hy])
      let Pk : L2Section 1 S := ⟨hPk_memLp.toLp _, by
        show ∀ᵐ y ∂volume, y ∉ S → (hPk_memLp.toLp _ : Euc 1 → ℝ) y = 0
        filter_upwards [MemLp.coeFn_toLp hPk_memLp] with y hy hyS
        rw [hy]; exact Set.indicator_of_notMem hyS _⟩
      have hinner_eq : ∀ i : Fin d,
          ⟪φ k, ((bV i : L2Section 1 S) : L2Plane 1)⟫ = ⟪Pk, (bV i : L2Section 1 S)⟫ := by
        intro i
        rw [L2.inner_def, inner_L2Section_eq]
        refine integral_congr_ae ?_
        filter_upwards [MemLp.coeFn_toLp (φ_memLp k), MemLp.coeFn_toLp hPk_memLp, (bV i : L2Section 1 S).2]
          with y hφy hPy hbi
        rw [hφy, hPy]
        by_cases hy : y ∈ S
        · rw [Set.indicator_of_mem (hS_sub hy), Set.indicator_of_mem hy]
          simp only [RCLike.inner_apply, conj_trivial, mul_comm]
        · rw [Set.indicator_of_notMem hy, hbi hy, zero_mul, inner_zero_right]
      have hbV_orth : Orthonormal ℝ (fun i : Fin d => (bV i : L2Section 1 S)) := bV.orthonormal
      have hb := bessel_sum_sq_le Finset.univ hbV_orth Pk
      have hPk_norm_sq : ‖Pk‖ ^ 2 = ∫ y in S, (perBasis R M k (y 0)) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, inner_L2Section_eq, ← integral_indicator hS_meas]
        refine integral_congr_ae ?_
        filter_upwards [MemLp.coeFn_toLp hPk_memLp] with y hPy
        change (hPk_memLp.toLp _ : Euc 1 → ℝ) y * (hPk_memLp.toLp _ : Euc 1 → ℝ) y = _
        rw [hPy]
        by_cases hy : y ∈ S
        · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, sq]
        · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, mul_zero]
      calc ∑ i : Fin d, ⟪φ k, ((bV i : L2Section 1 S) : L2Plane 1)⟫ ^ 2
          = ∑ i : Fin d, ⟪(bV i : L2Section 1 S), Pk⟫ ^ 2 :=
            Finset.sum_congr rfl fun i _ => by rw [hinner_eq i, real_inner_comm]
        _ ≤ ‖Pk‖ ^ 2 := hb
        _ = ∫ y in S, (perBasis R M k (y 0)) ^ 2 := hPk_norm_sq
    have hpair_sum :
        ∑ k : Fin (2 * M + 1), (perWeight E l R M k) ^ q * ∫ y in S, (perBasis R M k (y 0)) ^ 2 =
          (volume S).toReal * ((2 * R)⁻¹ * (gFunc E l 0) ^ q +
            R⁻¹ * ∑ n ∈ Finset.range M, (gFunc E l (((n + 1 : ℕ) : ℝ) * Real.pi / R)) ^ q) := by
      have hsum_int : ∀ y : Euc 1,
          ∑ k : Fin (2 * M + 1), (perWeight E l R M k) ^ q * (perBasis R M k (y 0)) ^ 2 =
            (2 * R)⁻¹ * (gFunc E l 0) ^ q +
            R⁻¹ * ∑ n ∈ Finset.range M, (gFunc E l (((n + 1 : ℕ) : ℝ) * Real.pi / R)) ^ q := by
        intro y
        rw [Fin.sum_univ_succ]
        have h0 : (perWeight E l R M 0) ^ q * (perBasis R M 0 (y 0)) ^ 2 =
            (2 * R)⁻¹ * (gFunc E l 0) ^ q := by
          unfold perWeight perBasis; simp only [Fin.val_zero, ↓reduceIte]
          rw [inv_pow, Real.sq_sqrt (by positivity)]; ring
        rw [h0]; congr 1
        let term (k : ℕ) : ℝ :=
          if hk : k + 1 < 2 * M + 1 then
            (perWeight E l R M ⟨k + 1, hk⟩) ^ q * (perBasis R M ⟨k + 1, hk⟩ (y 0)) ^ 2
          else 0
        have hfin_eq : ∑ k : Fin (2 * M),
            (perWeight E l R M k.succ) ^ q * (perBasis R M k.succ (y 0)) ^ 2 =
            ∑ k ∈ Finset.range (2 * M), term k := by
          rw [← Fin.sum_univ_eq_sum_range (fun k => term k) (2 * M)]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hk : k.1 + 1 < 2 * M + 1 := by omega
          simp [term, hk]; rfl
        rw [hfin_eq]
        have hpair_le : ∀ n, n ≤ M →
            ∑ k ∈ Finset.range (2 * n), term k =
            R⁻¹ * ∑ r ∈ Finset.range n, (gFunc E l (((r + 1 : ℕ) : ℝ) * Real.pi / R)) ^ q := by
          intro n; induction n with
          | zero => intro _; simp
          | succ n ih =>
            intro hn
            rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Finset.sum_range_succ,
              Finset.sum_range_succ, ih (by omega), Finset.sum_range_succ, mul_add, add_assoc]
            congr 1
            have hk1 : 2 * n + 1 < 2 * M + 1 := by omega
            have hk2 : 2 * n + 1 + 1 < 2 * M + 1 := by omega
            have hodd_ne : (2 * n + 1) ≠ 0 := by omega
            have hodd_mod : (2 * n + 1) % 2 = 1 := by omega
            have hodd_div : (2 * n + 1 + 1) / 2 = n + 1 := by omega
            have heven_ne : (2 * n + 1 + 1) ≠ 0 := by omega
            have heven_mod : ¬ (2 * n + 1 + 1) % 2 = 1 := by omega
            have heven_div : (2 * n + 1 + 1) / 2 = n + 1 := by omega
            dsimp only [term]
            simp only [hk1, hk2, ↓reduceDIte]
            unfold perWeight perBasis
            simp only [hodd_ne, hodd_mod, hodd_div, heven_ne, heven_mod, heven_div, ↓reduceIte]
            rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt hR.le]
            have hcs := Real.cos_sq_add_sin_sq (((n + 1 : ℕ) : ℝ) * Real.pi * y 0 / R)
            calc (gFunc E l (((n + 1 : ℕ) : ℝ) * Real.pi / R)) ^ q *
                    (R⁻¹ * Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * y 0 / R) ^ 2) +
                  (gFunc E l (((n + 1 : ℕ) : ℝ) * Real.pi / R)) ^ q *
                    (R⁻¹ * Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * y 0 / R) ^ 2)
                = R⁻¹ * (gFunc E l (((n + 1 : ℕ) : ℝ) * Real.pi / R)) ^ q *
                    (Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * y 0 / R) ^ 2 +
                     Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * y 0 / R) ^ 2) := by ring
              _ = R⁻¹ * (gFunc E l (((n + 1 : ℕ) : ℝ) * Real.pi / R)) ^ q := by rw [hcs, mul_one]
        exact hpair_le M le_rfl
      have hterm_int : ∀ k : Fin (2 * M + 1),
          IntegrableOn (fun y : Euc 1 => (perWeight E l R M k) ^ q * (perBasis R M k (y 0)) ^ 2) S := by
        intro k
        refine (integrableOn_const (C := (perWeight E l R M k) ^ q * R⁻¹) hS_fin.ne).mono'
          (continuous_const.mul (((perBasis_continuous R M k).comp (PiLp.continuous_apply 2 _ 0)).pow 2)).aestronglyMeasurable ?_
        refine Eventually.of_forall fun y => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (perWeight_pos hl hE hR M k).le q),
          abs_of_nonneg (sq_nonneg _)]
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (perWeight_pos hl hE hR M k).le q)
        rw [← sq_abs]
        calc |perBasis R M k (y 0)| ^ 2 ≤ ((Real.sqrt R)⁻¹) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) (perBasis_abs_le hR M k (y 0)) 2
          _ = R⁻¹ := by rw [inv_pow, Real.sq_sqrt hR.le]
      calc ∑ k : Fin (2 * M + 1), (perWeight E l R M k) ^ q * ∫ y in S, (perBasis R M k (y 0)) ^ 2
          = ∑ k : Fin (2 * M + 1), ∫ y in S, (perWeight E l R M k) ^ q * (perBasis R M k (y 0)) ^ 2 :=
            Finset.sum_congr rfl fun k _ => (integral_const_mul _ _).symm
        _ = ∫ y in S, ∑ k : Fin (2 * M + 1), (perWeight E l R M k) ^ q * (perBasis R M k (y 0)) ^ 2 :=
            (integral_finset_sum' _ fun k _ => hterm_int k).symm
        _ = ∫ _y in S, ((2 * R)⁻¹ * (gFunc E l 0) ^ q +
              R⁻¹ * ∑ n ∈ Finset.range M, (gFunc E l (((n + 1 : ℕ) : ℝ) * Real.pi / R)) ^ q) :=
            setIntegral_congr_fun hS_meas fun y _ => hsum_int y
        _ = (volume S).toReal * ((2 * R)⁻¹ * (gFunc E l 0) ^ q +
              R⁻¹ * ∑ n ∈ Finset.range M, (gFunc E l (((n + 1 : ℕ) : ℝ) * Real.pi / R)) ^ q) := by
            rw [setIntegral_const, smul_eq_mul, Measure.real]
    calc ∑ i : Fin d, (‖L_S (bV i : L2Section 1 S)‖ ^ 2) ^ q
        ≤ ∑ i : Fin d, ∑ k : Fin (2 * M + 1),
            ⟪φ k, ((bV i : L2Section 1 S) : L2Plane 1)⟫ ^ 2 * (perWeight E l R M k) ^ q :=
          Finset.sum_le_sum fun i _ => hjensen_i i
      _ = ∑ k : Fin (2 * M + 1), (perWeight E l R M k) ^ q *
            ∑ i : Fin d, ⟪φ k, ((bV i : L2Section 1 S) : L2Plane 1)⟫ ^ 2 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      _ ≤ ∑ k : Fin (2 * M + 1), (perWeight E l R M k) ^ q * ∫ y in S, (perBasis R M k (y 0)) ^ 2 :=
          Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_left (hbessel_k k) (Real.rpow_nonneg (perWeight_pos hl hE hR M k).le q)
      _ = (volume S).toReal * ((2 * R)⁻¹ * (gFunc E l 0) ^ q +
            R⁻¹ * ∑ n ∈ Finset.range M, (gFunc E l (((n + 1 : ℕ) : ℝ) * Real.pi / R)) ^ q) := hpair_sum
      _ ≤ (volume S).toReal * ((2 * R)⁻¹ * (gFunc E l 0) ^ q + freeSchattenConst 1 E l q) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl (periodic_riemann_le_freeSchattenConst hl hE hR hq_pos M))
            ENNReal.toReal_nonneg
  -- Apply hLS_bound to S₀ and Sₗ and form U_RM = B^* ∘ A
  obtain ⟨A_RM, hA_apply, hA_bound⟩ := hLS_bound hS₀_meas hS₀_fin hS₀_sub
  obtain ⟨B_RM, hB_apply, hB_bound⟩ := hLS_bound hSₗ_meas hSₗ_fin hSₗ_sub
  let U_RM : L2Section 1 S₀ →L[ℝ] L2Section 1 Sₗ := B_RM.adjoint.comp A_RM
  refine ⟨U_RM, ?_, ?_⟩
  · intro f g
    simp only [U_RM, ContinuousLinearMap.comp_apply]
    rw [ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply]
    have hsum_inner : ∑ k : Fin (2 * M + 1), ⟪B_RM g k, A_RM f k⟫ =
        ∑ k : Fin (2 * M + 1),
          perWeight E l R M k * (∫ y : Euc 1, (g : Euc 1 → ℝ) y * perBasis R M k (y 0)) *
            (∫ y' : Euc 1, perBasis R M k (y' 0) * (f : Euc 1 → ℝ) y') := by
      refine Finset.sum_congr rfl fun k _ => ?_
      change (A_RM f k) * (B_RM g k) = _
      rw [hA_apply f k, hB_apply g k]
      have hsqrt2 : Real.sqrt (perWeight E l R M k) * Real.sqrt (perWeight E l R M k) = perWeight E l R M k :=
        Real.mul_self_sqrt (perWeight_pos hl hE hR M k).le
      have hφf : ⟪φ k, (f : L2Plane 1)⟫ = ∫ y' : Euc 1, perBasis R M k (y' 0) * (f : Euc 1 → ℝ) y' := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [MemLp.coeFn_toLp (φ_memLp k), f.2] with y' hφ' hf'
        rw [hφ']
        by_cases hm : y' ∈ S₀
        · rw [Set.indicator_of_mem (hS₀_sub hm)]; simp only [RCLike.inner_apply, conj_trivial, mul_comm]
        · rw [hf' hm, mul_zero, inner_zero_right]
      have hφg : ⟪φ k, (g : L2Plane 1)⟫ = ∫ y : Euc 1, (g : Euc 1 → ℝ) y * perBasis R M k (y 0) := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [MemLp.coeFn_toLp (φ_memLp k), g.2] with y hφy hg'
        rw [hφy]
        by_cases hm : y ∈ Sₗ
        · rw [Set.indicator_of_mem (hSₗ_sub hm)]; simp only [RCLike.inner_apply, conj_trivial]
        · rw [hg' hm, zero_mul, inner_zero_right]
      rw [hφf, hφg]
      calc Real.sqrt (perWeight E l R M k) * (∫ y', perBasis R M k (y' 0) * (f : Euc 1 → ℝ) y') *
            (Real.sqrt (perWeight E l R M k) * (∫ y, (g : Euc 1 → ℝ) y * perBasis R M k (y 0)))
          = (Real.sqrt (perWeight E l R M k) * Real.sqrt (perWeight E l R M k)) *
              (∫ y, (g : Euc 1 → ℝ) y * perBasis R M k (y 0)) *
              (∫ y', perBasis R M k (y' 0) * (f : Euc 1 → ℝ) y') := by ring
        _ = _ := by rw [hsqrt2]
    rw [hsum_inner]
    have hL1_f := integral_abs_le_sqrt_area_mul_norm hS₀_fin hS₀_meas f
    have hL1_g := integral_abs_le_sqrt_area_mul_norm hSₗ_fin hSₗ_meas g
    have hint_f : ∀ k, Integrable (fun y' : Euc 1 => perBasis R M k (y' 0) * (f : Euc 1 → ℝ) y') := fun k =>
      (hL1_f.1.const_mul (Real.sqrt R)⁻¹).mono'
        (((perBasis_continuous R M k).comp (PiLp.continuous_apply 2 _ 0)).aestronglyMeasurable.mul
          (Lp.aestronglyMeasurable (f : L2Plane 1)))
        (Eventually.of_forall fun y' => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (perBasis_abs_le hR M k (y' 0)) (abs_nonneg _))
    have hint_g : ∀ k, Integrable (fun y : Euc 1 => (g : Euc 1 → ℝ) y * perBasis R M k (y 0)) := fun k =>
      (hL1_g.1.const_mul (Real.sqrt R)⁻¹).mono'
        ((Lp.aestronglyMeasurable (g : L2Plane 1)).mul
          ((perBasis_continuous R M k).comp (PiLp.continuous_apply 2 _ 0)).aestronglyMeasurable)
        (Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (perBasis_abs_le hR M k (y 0)) (abs_nonneg _))
    symm
    calc ∫ y : Euc 1, (g : Euc 1 → ℝ) y * ∫ y' : Euc 1,
            (∑ k : Fin (2 * M + 1), perWeight E l R M k * perBasis R M k (y 0) * perBasis R M k (y' 0)) *
              (f : Euc 1 → ℝ) y'
        = ∫ y : Euc 1, ∑ k : Fin (2 * M + 1),
            (perWeight E l R M k * ∫ y' : Euc 1, perBasis R M k (y' 0) * (f : Euc 1 → ℝ) y') *
              ((g : Euc 1 → ℝ) y * perBasis R M k (y 0)) := by
          refine integral_congr_ae (Eventually.of_forall fun y => ?_)
          dsimp only
          have hrew : (fun y' : Euc 1 =>
              (∑ k : Fin (2 * M + 1), perWeight E l R M k * perBasis R M k (y 0) * perBasis R M k (y' 0)) *
                (f : Euc 1 → ℝ) y') =
              fun y' => ∑ k : Fin (2 * M + 1),
                (perWeight E l R M k * perBasis R M k (y 0)) * (perBasis R M k (y' 0) * (f : Euc 1 → ℝ) y') := by
            ext y'; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
          rw [hrew, integral_finset_sum' _ fun k _ => (hint_f k).const_mul _, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by rw [integral_const_mul]; ring
      _ = ∑ k : Fin (2 * M + 1),
            (perWeight E l R M k * ∫ y' : Euc 1, perBasis R M k (y' 0) * (f : Euc 1 → ℝ) y') *
              ∫ y : Euc 1, (g : Euc 1 → ℝ) y * perBasis R M k (y 0) := by
          rw [integral_finset_sum' _ fun k _ => (hint_g k).const_mul _]
          refine Finset.sum_congr rfl fun k _ => integral_const_mul _ _
      _ = _ := Finset.sum_congr rfl fun k _ => by ring
  · have hA_fin : ApproxFinRank A_RM := fun ε hε => ⟨A_RM, inferInstance, by simpa using hε⟩
    have hU_fin : ApproxFinRank U_RM := approxFinRank_comp_left _ hA_fin
    let bseq (j : ℕ) : ℝ := singularValue B_RM j * singularValue A_RM j
    have hprod : ∀ n : ℕ, ∏ j ∈ Finset.range n, singularValue U_RM j ≤
        ∏ j ∈ Finset.range n, bseq j := fun n => by
      rw [Finset.prod_mul_distrib]
      have h1 := singProd_comp_le_of_approxFinRank B_RM.adjoint hA_fin n
      have h2 : singProd B_RM.adjoint n = singProd B_RM n :=
        Finset.prod_congr rfl fun j _ => singularValue_adjoint B_RM j
      rw [h2] at h1
      exact h1
    have hA_sum : Summable (fun j : ℕ => (singularValue A_RM j) ^ (2 * q)) := by
      refine summable_of_ne_finset_zero (s := Finset.range (2 * M + 1)) fun j hj => ?_
      have hge : 2 * M + 1 ≤ j := not_lt.mp (Finset.mem_range.not.mp hj)
      have hrank : Module.finrank ℝ (LinearMap.range A_RM.toLinearMap) ≤ j :=
        ((Submodule.finrank_le _).trans (by simp)).trans hge
      have hle0 : singularValue A_RM j ≤ 0 := by
        have h := SingularValuesBasic.singularValue_le_opNorm_sub (T := A_RM) (F := A_RM) inferInstance hrank
        simpa using h
      have h0 : singularValue A_RM j = 0 := le_antisymm hle0 (singularValue_nonneg _ j)
      rw [h0, Real.zero_rpow (by positivity)]
    have hB_sum : Summable (fun j : ℕ => (singularValue B_RM j) ^ (2 * q)) := by
      refine summable_of_ne_finset_zero (s := Finset.range (2 * M + 1)) fun j hj => ?_
      have hge : 2 * M + 1 ≤ j := not_lt.mp (Finset.mem_range.not.mp hj)
      have hrank : Module.finrank ℝ (LinearMap.range B_RM.toLinearMap) ≤ j :=
        ((Submodule.finrank_le _).trans (by simp)).trans hge
      have hle0 : singularValue B_RM j ≤ 0 := by
        have h := SingularValuesBasic.singularValue_le_opNorm_sub (T := B_RM) (F := B_RM) inferInstance hrank
        simpa using h
      have h0 : singularValue B_RM j = 0 := le_antisymm hle0 (singularValue_nonneg _ j)
      rw [h0, Real.zero_rpow (by positivity)]
    have hb_sum : Summable (fun j : ℕ => (bseq j) ^ q) ∧
        ∑' j : ℕ, (bseq j) ^ q ≤
          Real.sqrt (schattenSum B_RM (2 * q)) * Real.sqrt (schattenSum A_RM (2 * q)) := by
      have hfin : ∀ s : Finset ℕ, ∑ j ∈ s, (bseq j) ^ q ≤
          Real.sqrt (schattenSum B_RM (2 * q)) * Real.sqrt (schattenSum A_RM (2 * q)) := by
        intro s
        have hrew : ∀ j, (bseq j) ^ q = (singularValue B_RM j) ^ q * (singularValue A_RM j) ^ q := fun j =>
          Real.mul_rpow (singularValue_nonneg _ j) (singularValue_nonneg _ j)
        simp_rw [hrew]
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq s
          (fun j => (singularValue B_RM j) ^ q) (fun j => (singularValue A_RM j) ^ q)
        have hsqB : ∑ j ∈ s, ((singularValue B_RM j) ^ q) ^ 2 ≤ schattenSum B_RM (2 * q) := by
          have heq : ∀ j, ((singularValue B_RM j) ^ q) ^ 2 = (singularValue B_RM j) ^ (2 * q) := fun j => by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (singularValue_nonneg _ j)]; congr 1; push_cast; ring
          simp_rw [heq]
          exact hB_sum.sum_le_tsum s fun j _ => Real.rpow_nonneg (singularValue_nonneg _ j) _
        have hsqA : ∑ j ∈ s, ((singularValue A_RM j) ^ q) ^ 2 ≤ schattenSum A_RM (2 * q) := by
          have heq : ∀ j, ((singularValue A_RM j) ^ q) ^ 2 = (singularValue A_RM j) ^ (2 * q) := fun j => by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (singularValue_nonneg _ j)]; congr 1; push_cast; ring
          simp_rw [heq]
          exact hA_sum.sum_le_tsum s fun j _ => Real.rpow_nonneg (singularValue_nonneg _ j) _
        have hnn : 0 ≤ ∑ j ∈ s, (singularValue B_RM j) ^ q * (singularValue A_RM j) ^ q :=
          Finset.sum_nonneg fun j _ => mul_nonneg (Real.rpow_nonneg (singularValue_nonneg _ j) q)
            (Real.rpow_nonneg (singularValue_nonneg _ j) q)
        rw [← Real.sqrt_sq hnn]
        calc Real.sqrt ((∑ j ∈ s, (singularValue B_RM j) ^ q * (singularValue A_RM j) ^ q) ^ 2)
            ≤ Real.sqrt ((∑ j ∈ s, ((singularValue B_RM j) ^ q) ^ 2) *
                (∑ j ∈ s, ((singularValue A_RM j) ^ q) ^ 2)) := Real.sqrt_le_sqrt hcs
          _ = Real.sqrt (∑ j ∈ s, ((singularValue B_RM j) ^ q) ^ 2) *
                Real.sqrt (∑ j ∈ s, ((singularValue A_RM j) ^ q) ^ 2) :=
              Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _) _
          _ ≤ Real.sqrt (schattenSum B_RM (2 * q)) * Real.sqrt (schattenSum A_RM (2 * q)) :=
              mul_le_mul (Real.sqrt_le_sqrt hsqB) (Real.sqrt_le_sqrt hsqA)
                (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have hsm := summable_of_sum_le
        (fun j => Real.rpow_nonneg (mul_nonneg (singularValue_nonneg _ j) (singularValue_nonneg _ j)) q) hfin
      exact ⟨hsm, hsm.tsum_le_of_sum_le hfin⟩
    have hU_res := tsum_rpow_le_of_prod_le_discrete hq_pos
      (fun j => singularValue_nonneg U_RM j)
      (fun j => mul_nonneg (singularValue_nonneg B_RM j) (singularValue_nonneg A_RM j))
      (singularValue_antitone U_RM)
      (fun i j hij => mul_le_mul (singularValue_antitone B_RM hij) (singularValue_antitone A_RM hij)
        (singularValue_nonneg A_RM j) (singularValue_nonneg B_RM i))
      (tendsto_singularValue_zero_of_approxFinRank hU_fin)
      hb_sum.1 hprod
    refine ⟨hU_res.1, ?_⟩
    set C_R : ℝ := (2 * R)⁻¹ * (gFunc E l 0) ^ q + freeSchattenConst 1 E l q
    have hCR_nn : 0 ≤ C_R := by
      dsimp [C_R, freeSchattenConst]
      refine add_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (gFunc_pos hl hE le_rfl).le q)) ?_
      exact mul_nonneg (Real.rpow_nonneg (by positivity) _)
        (integral_nonneg fun ξ => Real.rpow_nonneg (gFunc_pos hl hE (norm_nonneg ξ)).le q)
    calc schattenSum U_RM q ≤ ∑' j : ℕ, (bseq j) ^ q := hU_res.2
      _ ≤ Real.sqrt (schattenSum B_RM (2 * q)) * Real.sqrt (schattenSum A_RM (2 * q)) := hb_sum.2
      _ ≤ Real.sqrt ((volume Sₗ).toReal * C_R) * Real.sqrt ((volume S₀).toReal * C_R) :=
          mul_le_mul (Real.sqrt_le_sqrt hB_bound) (Real.sqrt_le_sqrt hA_bound)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = Real.sqrt ((volume S₀).toReal * (volume Sₗ).toReal) * C_R := by
          rw [Real.sqrt_mul ENNReal.toReal_nonneg, Real.sqrt_mul ENNReal.toReal_nonneg,
            Real.sqrt_mul ENNReal.toReal_nonneg]
          have hsqC : Real.sqrt C_R * Real.sqrt C_R = C_R := Real.mul_self_sqrt hCR_nn
          calc Real.sqrt (volume Sₗ).toReal * Real.sqrt C_R * (Real.sqrt (volume S₀).toReal * Real.sqrt C_R)
              = Real.sqrt (volume S₀).toReal * Real.sqrt (volume Sₗ).toReal * (Real.sqrt C_R * Real.sqrt C_R) := by ring
            _ = _ := by rw [hsqC]

lemma periodic_kernel_sum_eq {E l Rn : ℝ} (hRn_pos : 0 < Rn) (Mn : ℕ) (y y' : Euc 1) :
    (∑ k : Fin (2 * Mn + 1), perWeight E l Rn Mn k * perBasis Rn Mn k (y 0) * perBasis Rn Mn k (y' 0)) =
      (2 * Rn)⁻¹ * gFunc E l 0 +
        Rn⁻¹ * ∑ r ∈ Finset.range Mn,
          gFunc E l (((r + 1 : ℕ) : ℝ) * (Real.pi / Rn)) *
            Real.cos (((r + 1 : ℕ) : ℝ) * (Real.pi / Rn) * (y 0 - y' 0)) := by
  set δn : ℝ := Real.pi / Rn
  set d_yy : ℝ := y 0 - y' 0
  rw [Fin.sum_univ_succ]
  have h0 : perWeight E l Rn Mn 0 * perBasis Rn Mn 0 (y 0) * perBasis Rn Mn 0 (y' 0) =
      (2 * Rn)⁻¹ * gFunc E l 0 := by
    unfold perWeight perBasis; simp only [Fin.val_zero, ↓reduceIte]
    have hsq : (Real.sqrt (2 * Rn))⁻¹ * (Real.sqrt (2 * Rn))⁻¹ = (2 * Rn)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
    calc gFunc E l 0 * (Real.sqrt (2 * Rn))⁻¹ * (Real.sqrt (2 * Rn))⁻¹
        = ((Real.sqrt (2 * Rn))⁻¹ * (Real.sqrt (2 * Rn))⁻¹) * gFunc E l 0 := by ring
      _ = _ := by rw [hsq]
  rw [h0]; congr 1
  let term (k : ℕ) : ℝ :=
    if hk : k + 1 < 2 * Mn + 1 then
      perWeight E l Rn Mn ⟨k + 1, hk⟩ *
        perBasis Rn Mn ⟨k + 1, hk⟩ (y 0) *
        perBasis Rn Mn ⟨k + 1, hk⟩ (y' 0)
    else 0
  have hfin_eq : ∑ k : Fin (2 * Mn),
      perWeight E l Rn Mn k.succ * perBasis Rn Mn k.succ (y 0) * perBasis Rn Mn k.succ (y' 0) =
      ∑ k ∈ Finset.range (2 * Mn), term k := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => term k) (2 * Mn)]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [term]; rfl
  rw [hfin_eq]
  have hpair_le : ∀ m, m ≤ Mn →
      ∑ k ∈ Finset.range (2 * m), term k =
      Rn⁻¹ * ∑ r ∈ Finset.range m,
        gFunc E l (((r + 1 : ℕ) : ℝ) * δn) * Real.cos (((r + 1 : ℕ) : ℝ) * δn * d_yy) := by
    intro m; induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, ih (by omega), Finset.sum_range_succ, mul_add, add_assoc]
      congr 1
      have hk1 : 2 * m + 1 < 2 * Mn + 1 := by omega
      have hk2 : 2 * m + 1 + 1 < 2 * Mn + 1 := by omega
      have hodd_ne : (2 * m + 1) ≠ 0 := by omega
      have hodd_mod : (2 * m + 1) % 2 = 1 := by omega
      have hodd_div : (2 * m + 1 + 1) / 2 = m + 1 := by omega
      have heven_ne : (2 * m + 1 + 1) ≠ 0 := by omega
      have heven_mod : ¬ (2 * m + 1 + 1) % 2 = 1 := by omega
      dsimp only [term]
      simp only [hk1, hk2, ↓reduceDIte]
      unfold perWeight perBasis
      simp only [hodd_ne, hodd_mod, hodd_div, heven_ne, heven_mod, ↓reduceIte]
      have hsq : (Real.sqrt Rn)⁻¹ * (Real.sqrt Rn)⁻¹ = Rn⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt hRn_pos.le]
      have harg1 : (((m + 1 : ℕ) : ℝ) * Real.pi * y 0 / Rn) = ((m + 1 : ℕ) : ℝ) * δn * y 0 := by
        dsimp [δn]; ring
      have harg2 : (((m + 1 : ℕ) : ℝ) * Real.pi * y' 0 / Rn) = ((m + 1 : ℕ) : ℝ) * δn * y' 0 := by
        dsimp [δn]; ring
      have harg3 : (((m + 1 : ℕ) : ℝ) * Real.pi / Rn) = ((m + 1 : ℕ) : ℝ) * δn := by
        dsimp [δn]; ring
      rw [harg1, harg2, harg3]
      have hsub_cos : Real.cos (((m + 1 : ℕ) : ℝ) * δn * d_yy) =
          Real.cos (((m + 1 : ℕ) : ℝ) * δn * y 0) * Real.cos (((m + 1 : ℕ) : ℝ) * δn * y' 0) +
          Real.sin (((m + 1 : ℕ) : ℝ) * δn * y 0) * Real.sin (((m + 1 : ℕ) : ℝ) * δn * y' 0) := by
        dsimp [d_yy]; rw [mul_sub, Real.cos_sub]
      rw [hsub_cos]
      calc gFunc E l (((m + 1 : ℕ) : ℝ) * δn) *
            ((Real.sqrt Rn)⁻¹ * Real.cos (((m + 1 : ℕ) : ℝ) * δn * y 0)) *
            ((Real.sqrt Rn)⁻¹ * Real.cos (((m + 1 : ℕ) : ℝ) * δn * y' 0)) +
           gFunc E l (((m + 1 : ℕ) : ℝ) * δn) *
            ((Real.sqrt Rn)⁻¹ * Real.sin (((m + 1 : ℕ) : ℝ) * δn * y 0)) *
            ((Real.sqrt Rn)⁻¹ * Real.sin (((m + 1 : ℕ) : ℝ) * δn * y' 0))
          = ((Real.sqrt Rn)⁻¹ * (Real.sqrt Rn)⁻¹) * gFunc E l (((m + 1 : ℕ) : ℝ) * δn) *
              (Real.cos (((m + 1 : ℕ) : ℝ) * δn * y 0) * Real.cos (((m + 1 : ℕ) : ℝ) * δn * y' 0) +
               Real.sin (((m + 1 : ℕ) : ℝ) * δn * y 0) * Real.sin (((m + 1 : ℕ) : ℝ) * δn * y' 0)) := by ring
        _ = _ := by rw [hsq]; ring
  exact hpair_le Mn le_rfl

lemma freeKernel_eq_pos_halfline {E l : ℝ} (hl : 0 < l) (hE : E < Real.pi ^ 2 / l ^ 2)
    (y y' : Euc 1) :
    freeKernel 1 E l (y - y') =
      Real.pi⁻¹ * ∫ ξ in Set.Ioi (0 : ℝ), gFunc E l ξ * Real.cos (ξ * (y 0 - y' 0)) := by
  set d_yy : ℝ := y 0 - y' 0
  unfold freeKernel
  have hpref : (2 * Real.pi) ^ (-(1 : ℕ) : ℝ) = (2 * Real.pi)⁻¹ := by norm_num [Real.rpow_neg_one]
  rw [hpref]
  have h1d : ∫ ξ : Euc 1, Real.cos ⟪y - y', ξ⟫ * gFunc E l ‖ξ‖ =
      ∫ x : ℝ, gFunc E l (|x|) * Real.cos (x * d_yy) := by
    rw [← volume_preserving_euc1MeasEquiv.integral_comp' (f := euc1MeasEquiv)
      (fun x : ℝ => gFunc E l (|x|) * Real.cos (x * d_yy))]
    congr 1; ext ξ
    rw [euc1MeasEquiv_apply, inner_euc1, norm_euc1, PiLp.sub_apply, mul_comm]
    congr 1; dsimp [d_yy]; ring_nf
  have hint1d : Integrable (fun x : ℝ => gFunc E l (|x|) * Real.cos (x * d_yy)) := by
    have hg1d : Integrable (fun x : ℝ => gFunc E l (|x|)) :=
      (volume_preserving_euc1MeasEquiv.integrable_comp_emb
        euc1MeasEquiv.measurableEmbedding (g := fun x : ℝ => gFunc E l (|x|))).mp
        ((freeKernel_integrable_gFunc (k := 1) hl hE).congr (Eventually.of_forall fun ξ => by
          change gFunc E l ‖ξ‖ = gFunc E l (|ξ 0|); rw [norm_euc1]))
    refine hg1d.mono'
      (((continuousOn_gFunc hl hE).comp_continuous continuous_abs fun _ => abs_nonneg _).mul
        (Real.continuous_cos.comp (continuous_id.mul continuous_const))).aestronglyMeasurable ?_
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gFunc_pos hl hE (abs_nonneg _))]
      exact mul_le_of_le_one_right (gFunc_pos hl hE (abs_nonneg _)).le (Real.abs_cos_le_one _)
  have hsplit0 : ∫ x : ℝ, gFunc E l (|x|) * Real.cos (x * d_yy) =
      (∫ x in Set.Iic (0 : ℝ), gFunc E l (|x|) * Real.cos (x * d_yy)) +
      (∫ x in Set.Ioi (0 : ℝ), gFunc E l (|x|) * Real.cos (x * d_yy)) := by
    rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
    exact setIntegral_union (Set.disjoint_left.mpr fun x h1 h2 => not_lt.mpr h1 h2)
      measurableSet_Ioi hint1d.integrableOn hint1d.integrableOn
  rw [h1d, hsplit0]
  have heven : ∫ x in Set.Iic (0 : ℝ), gFunc E l (|x|) * Real.cos (x * d_yy) =
      ∫ x in Set.Ioi (0 : ℝ), gFunc E l x * Real.cos (x * d_yy) := by
    rw [← MeasureTheory.setIntegral_congr_set Iio_ae_eq_Iic]
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    have h1 := hmp.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
      (fun x : ℝ => gFunc E l (|x|) * Real.cos (x * d_yy)) (Set.Ioi (0 : ℝ))
    have hpre : Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by ext x; simp
    rw [hpre] at h1
    have h1' : ∫ x in Set.Iio (0 : ℝ), gFunc E l (|x|) * Real.cos (x * d_yy) =
        ∫ y in Set.Ioi (0 : ℝ), gFunc E l (|y|) * Real.cos (y * d_yy) := by
      simpa [abs_neg, neg_mul, Real.cos_neg] using h1
    rw [h1']
    exact setIntegral_congr_fun measurableSet_Ioi fun x hx => by rw [abs_of_pos hx]
  have hpos : ∫ x in Set.Ioi (0 : ℝ), gFunc E l (|x|) * Real.cos (x * d_yy) =
      ∫ x in Set.Ioi (0 : ℝ), gFunc E l x * Real.cos (x * d_yy) :=
    setIntegral_congr_fun measurableSet_Ioi fun x hx => by rw [abs_of_pos hx]
  rw [heven, hpos]; ring

lemma periodic_kernel_uniform_approx {E l R_bd η : ℝ}
    (hl : 0 < l) (hE : E < Real.pi ^ 2 / l ^ 2) (hRbd : 0 < R_bd) (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      let Rn : ℝ := R_bd + 2 + (n : ℝ)
      let Mn : ℕ := (n + 1) ^ 2
      ∀ y y' : Euc 1, |y 0| < R_bd + 1 → |y' 0| < R_bd + 1 →
        |(∑ k : Fin (2 * Mn + 1), perWeight E l Rn Mn k * perBasis Rn Mn k (y 0) * perBasis Rn Mn k (y' 0)) -
          freeKernel 1 E l (y - y')| ≤ η := by
  obtain ⟨Cg, hCg_pos, hCg⟩ := gFunc_exp_decay hl hE
  obtain ⟨L, hL_pos, hL_tail⟩ : ∃ L : ℝ, 1 ≤ L ∧ (4 * Cg / l) * Real.exp (-(l / 2) * L) < η * Real.pi / 4 := by
    have hlim : Tendsto (fun t : ℝ => (4 * Cg / l) * Real.exp (-(l / 2) * t)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (Tendsto.const_mul_atTop (by positivity : 0 < l / 2) tendsto_id)).const_mul (4 * Cg / l)
    obtain ⟨t, ht⟩ := Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds (by positivity : 0 < η * Real.pi / 4)))
    exact ⟨max t 1, le_max_right _ _, ht (max t 1) (le_max_left _ _)⟩
  have hg_uc : UniformContinuousOn (fun r => gFunc E l r) (Set.Icc 0 (L + 1)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous ((continuousOn_gFunc hl hE).mono fun _ hx => hx.1)
  set η₁ : ℝ := η * Real.pi / (8 * (L + 1))
  have hη₁_pos : 0 < η₁ := by positivity
  obtain ⟨δg, hδg_pos, hδg⟩ := Metric.uniformContinuousOn_iff.mp hg_uc (η₁ / 2) (by positivity)
  set M_g : ℝ := gFunc E l 0
  have hMg_pos : 0 < M_g := gFunc_pos hl hE le_rfl
  set δ_req : ℝ := min 1 (min δg (η₁ / (4 * (R_bd + 1) * M_g + 1)))
  have hδreq_pos : 0 < δ_req := lt_min one_pos (lt_min hδg_pos (by positivity))
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (Real.pi / δ_req)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt ((L + 1) * (R_bd + 3) / Real.pi + 1)
  obtain ⟨N₃, hN₃⟩ := exists_nat_gt (2 * M_g / η)
  refine ⟨max N₁ (max N₂ N₃), fun n hn => ?_⟩
  dsimp only
  intro y y' hy_lt hy'_lt
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn3 : N₃ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  set Rn : ℝ := R_bd + 2 + (n : ℝ)
  set Mn : ℕ := (n + 1) ^ 2
  have hRn_pos : 0 < Rn := by dsimp [Rn]; positivity
  set δn : ℝ := Real.pi / Rn
  have hδn_pos : 0 < δn := div_pos Real.pi_pos hRn_pos
  have hδn_lt : δn < δ_req := by
    dsimp only [δn]
    rw [div_lt_iff₀ hRn_pos]
    have h1 : Real.pi / δ_req < (N₁ : ℝ) := hN₁
    have h2 : (N₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have h3 : (n : ℝ) < Rn := by dsimp [Rn]; linarith
    have h4 := (div_lt_iff₀ hδreq_pos).mp (h1.trans_le h2 |>.trans h3)
    linarith
  have hMnδ_gt : L + 1 < (Mn : ℝ) * δn := by
    have hRn_le : Rn ≤ (R_bd + 3) * ((n : ℝ) + 1) := by dsimp [Rn]; nlinarith
    have h1 : (L + 1) * (R_bd + 3) / Real.pi < (n : ℝ) + 1 := by
      have h2 : (N₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      linarith
    have h2 : (L + 1) * (R_bd + 3) < ((n : ℝ) + 1) * Real.pi := by
      have := (div_lt_iff₀ Real.pi_pos).mp h1; linarith
    have h3 : (L + 1) * Rn < (Mn : ℝ) * Real.pi := by
      have hMn_eq : (Mn : ℝ) = ((n : ℝ) + 1) * ((n : ℝ) + 1) := by dsimp [Mn]; push_cast; ring
      rw [hMn_eq]
      calc (L + 1) * Rn ≤ (L + 1) * ((R_bd + 3) * ((n : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hRn_le (by positivity)
        _ = ((L + 1) * (R_bd + 3)) * ((n : ℝ) + 1) := by ring
        _ < (((n : ℝ) + 1) * Real.pi) * ((n : ℝ) + 1) :=
            mul_lt_mul_of_pos_right h2 (by positivity)
        _ = ((n : ℝ) + 1) * ((n : ℝ) + 1) * Real.pi := by ring
    dsimp only [δn]; rw [mul_div_assoc', lt_div_iff₀ hRn_pos]; exact h3
  set d_yy : ℝ := y 0 - y' 0
  have hd_bd : |d_yy| ≤ 2 * (R_bd + 1) := by
    calc |y 0 - y' 0| ≤ |y 0| + |y' 0| := abs_sub _ _
      _ ≤ (R_bd + 1) + (R_bd + 1) := add_le_add hy_lt.le hy'_lt.le
      _ = 2 * (R_bd + 1) := by ring
  have hKn_eq := periodic_kernel_sum_eq (E := E) (l := l) hRn_pos Mn y y'
  have hfk_pos := freeKernel_eq_pos_halfline hl hE y y'
  set K_cut : ℕ := Nat.floor (L / δn) + 1
  have hK_cut_ge : L ≤ (K_cut : ℝ) * δn := by
    have h1 := Nat.lt_floor_add_one (L / δn)
    have h2 : L / δn ≤ (K_cut : ℝ) := by dsimp [K_cut]; push_cast; linarith
    exact (div_le_iff₀ hδn_pos).mp h2
  have hK_cut_le : (K_cut : ℝ) * δn ≤ L + 1 := by
    have h1 := Nat.floor_le (div_nonneg (by linarith : 0 ≤ L) hδn_pos.le)
    have h2 : (K_cut : ℝ) * δn ≤ (L / δn + 1) * δn := by dsimp [K_cut]; push_cast; nlinarith
    have hδ1 : δn < 1 := lt_of_lt_of_le hδn_lt (min_le_left _ _)
    calc (K_cut : ℝ) * δn ≤ (L / δn + 1) * δn := h2
      _ = L + δn := by field_simp [hδn_pos.ne']
      _ ≤ L + 1 := by linarith
  have hK_cut_lt_Mn : K_cut < Mn := by
    have : (K_cut : ℝ) * δn < (Mn : ℝ) * δn := hK_cut_le.trans_lt hMnδ_gt
    exact_mod_cast (lt_of_mul_lt_mul_right this hδn_pos.le)
  have hint_gcos_Icc : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b →
      IntervalIntegrable (fun ξ : ℝ => gFunc E l ξ * Real.cos (ξ * d_yy)) volume a b := fun {a b} ha hab =>
    (((continuousOn_gFunc hl hE).mono (fun x (hx : x ∈ Set.Icc a b) => le_trans ha hx.1)).mul
      (Real.continuous_cos.comp (continuous_id.mul continuous_const)).continuousOn).intervalIntegrable_of_Icc hab
  have hKn_split :
      (∑ k : Fin (2 * Mn + 1), perWeight E l Rn Mn k * perBasis Rn Mn k (y 0) * perBasis Rn Mn k (y' 0)) -
        freeKernel 1 E l (y - y') =
      (2 * Rn)⁻¹ * gFunc E l 0 +
      Real.pi⁻¹ * (∑ r ∈ Finset.range K_cut,
        (δn * (gFunc E l (((r + 1 : ℕ) : ℝ) * δn) * Real.cos (((r + 1 : ℕ) : ℝ) * δn * d_yy)) -
         ∫ ξ in ((r : ℝ) * δn)..(((r + 1 : ℕ) : ℝ) * δn), gFunc E l ξ * Real.cos (ξ * d_yy))) +
      Real.pi⁻¹ * (∑ r ∈ Finset.Ico K_cut Mn,
        δn * (gFunc E l (((r + 1 : ℕ) : ℝ) * δn) * Real.cos (((r + 1 : ℕ) : ℝ) * δn * d_yy))) -
      Real.pi⁻¹ * (∫ ξ in Set.Ioi ((K_cut : ℝ) * δn), gFunc E l ξ * Real.cos (ξ * d_yy)) := by
    rw [hKn_eq, hfk_pos]
    have hsum_split :
        Rn⁻¹ * ∑ r ∈ Finset.range Mn,
          gFunc E l (((r + 1 : ℕ) : ℝ) * δn) * Real.cos (((r + 1 : ℕ) : ℝ) * δn * d_yy) =
        Real.pi⁻¹ * (∑ r ∈ Finset.range K_cut,
          δn * (gFunc E l (((r + 1 : ℕ) : ℝ) * δn) * Real.cos (((r + 1 : ℕ) : ℝ) * δn * d_yy))) +
        Real.pi⁻¹ * (∑ r ∈ Finset.Ico K_cut Mn,
          δn * (gFunc E l (((r + 1 : ℕ) : ℝ) * δn) * Real.cos (((r + 1 : ℕ) : ℝ) * δn * d_yy))) := by
      rw [← mul_add, ← Finset.sum_range_add_sum_Ico _ hK_cut_lt_Mn.le, ← Finset.mul_sum, ← Finset.mul_sum,
        ← mul_add, ← mul_assoc]
      congr 1; dsimp [δn]; field_simp [Real.pi_ne_zero, hRn_pos.ne']
    have hint_split :
        ∫ ξ in Set.Ioi (0 : ℝ), gFunc E l ξ * Real.cos (ξ * d_yy) =
          (∑ r ∈ Finset.range K_cut,
            ∫ ξ in ((r : ℝ) * δn)..(((r + 1 : ℕ) : ℝ) * δn), gFunc E l ξ * Real.cos (ξ * d_yy)) +
          ∫ ξ in Set.Ioi ((K_cut : ℝ) * δn), gFunc E l ξ * Real.cos (ξ * d_yy) := by
      have htele : ∀ K : ℕ,
          ∑ r ∈ Finset.range K,
            ∫ ξ in ((r : ℝ) * δn)..(((r + 1 : ℕ) : ℝ) * δn), gFunc E l ξ * Real.cos (ξ * d_yy) =
          ∫ ξ in (0 : ℝ)..((K : ℝ) * δn), gFunc E l ξ * Real.cos (ξ * d_yy) := by
        intro K; induction K with
        | zero => simp
        | succ K ih =>
          rw [Finset.sum_range_succ, ih]
          exact intervalIntegral.integral_add_adjacent_intervals
            (hint_gcos_Icc le_rfl (by positivity))
            (hint_gcos_Icc (by positivity) (by push_cast; nlinarith))
      rw [htele K_cut, intervalIntegral.integral_of_le (by positivity)]
      have hint_Ioi : IntegrableOn (fun ξ : ℝ => gFunc E l ξ * Real.cos (ξ * d_yy)) (Set.Ioi 0) := by
        have hg1d : Integrable (fun x : ℝ => gFunc E l (|x|)) :=
          (volume_preserving_euc1MeasEquiv.integrable_comp_emb
            euc1MeasEquiv.measurableEmbedding (g := fun x : ℝ => gFunc E l (|x|))).mp
            ((freeKernel_integrable_gFunc (k := 1) hl hE).congr (Eventually.of_forall fun ξ => by
              change gFunc E l ‖ξ‖ = gFunc E l (|ξ 0|); rw [norm_euc1]))
        have hm : AEStronglyMeasurable (fun ξ : ℝ => gFunc E l ξ * Real.cos (ξ * d_yy))
            (volume.restrict (Set.Ioi (0 : ℝ))) :=
          (((continuousOn_gFunc hl hE).mono (fun _ (h : _ ∈ Set.Ioi (0 : ℝ)) => h.le)).aestronglyMeasurable
            measurableSet_Ioi).mul
            (Real.continuous_cos.comp (continuous_id.mul continuous_const)).aestronglyMeasurable
        refine hg1d.integrableOn.mono' hm (ae_restrict_of_forall_mem measurableSet_Ioi fun ξ hξ => ?_)
        rw [abs_of_pos hξ, Real.norm_eq_abs, abs_mul, abs_of_pos (gFunc_pos hl hE hξ.le)]
        exact mul_le_of_le_one_right (gFunc_pos hl hE hξ.le).le (Real.abs_cos_le_one _)
      have hdisj : Disjoint (Set.Ioc (0 : ℝ) ((K_cut : ℝ) * δn)) (Set.Ioi ((K_cut : ℝ) * δn)) :=
        Set.disjoint_left.mpr fun x h1 h2 => not_lt.mpr h1.2 h2
      have hunion : Set.Ioc (0 : ℝ) ((K_cut : ℝ) * δn) ∪ Set.Ioi ((K_cut : ℝ) * δn) = Set.Ioi (0 : ℝ) := by
        ext x; simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Ioi]
        constructor
        · rintro (⟨h1, _⟩ | h2); exact h1; exact lt_of_le_of_lt (by positivity) h2
        · intro hx; by_cases h : x ≤ (K_cut : ℝ) * δn; exact Or.inl ⟨hx, h⟩; exact Or.inr (not_le.mp h)
      rw [← setIntegral_union hdisj measurableSet_Ioi
        (hint_Ioi.mono_set (fun x hx => hx.1))
        (hint_Ioi.mono_set (fun x hx => lt_of_le_of_lt (by positivity) hx)), hunion]
    rw [hsum_split, hint_split, Finset.sum_sub_distrib]
    ring
  rw [hKn_split]
  clear hKn_eq hfk_pos hKn_split
  have hp1 : |(2 * Rn)⁻¹ * gFunc E l 0| ≤ η / 4 := by
    rw [abs_of_pos (by positivity)]
    have h1 : 2 * M_g / η < (N₃ : ℝ) := hN₃
    have h2 : (N₃ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    have h3 : (n : ℝ) < Rn := by dsimp [Rn]; linarith
    have h4 := (div_lt_iff₀ hη).mp (h1.trans_le h2 |>.trans h3)
    rw [inv_mul_eq_div, div_le_iff₀ (by positivity)]
    dsimp [M_g] at h4; linarith
  have hp2 : |Real.pi⁻¹ * ∑ r ∈ Finset.range K_cut,
      (δn * (gFunc E l (((r + 1 : ℕ) : ℝ) * δn) * Real.cos (((r + 1 : ℕ) : ℝ) * δn * d_yy)) -
       ∫ ξ in ((r : ℝ) * δn)..(((r + 1 : ℕ) : ℝ) * δn), gFunc E l ξ * Real.cos (ξ * d_yy))| ≤ η / 4 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < Real.pi⁻¹)]
    have hcell : ∀ r ∈ Finset.range K_cut,
        |δn * (gFunc E l (((r + 1 : ℕ) : ℝ) * δn) * Real.cos (((r + 1 : ℕ) : ℝ) * δn * d_yy)) -
         ∫ ξ in ((r : ℝ) * δn)..(((r + 1 : ℕ) : ℝ) * δn), gFunc E l ξ * Real.cos (ξ * d_yy)| ≤
          δn * η₁ := by
      intro r hr
      set b := ((r + 1 : ℕ) : ℝ) * δn
      set a := (r : ℝ) * δn
      have hab : a ≤ b := by dsimp [a, b]; push_cast; nlinarith
      have hba : b - a = δn := by dsimp [a, b]; push_cast; ring
      have hconst : δn * (gFunc E l b * Real.cos (b * d_yy)) =
          ∫ _ξ in a..b, gFunc E l b * Real.cos (b * d_yy) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, hba]
      have hi_ab := hint_gcos_Icc (show 0 ≤ a by dsimp [a]; positivity) hab
      rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const hi_ab]
      calc |∫ ξ in a..b, (gFunc E l b * Real.cos (b * d_yy) - gFunc E l ξ * Real.cos (ξ * d_yy))|
          ≤ ∫ ξ in a..b, |gFunc E l b * Real.cos (b * d_yy) - gFunc E l ξ * Real.cos (ξ * d_yy)| :=
            intervalIntegral.abs_integral_le_integral_abs hab
        _ ≤ ∫ _ξ in a..b, η₁ := by
            refine intervalIntegral.integral_mono_on hab ?_ intervalIntegrable_const fun ξ hξ => ?_
            · exact ((continuousOn_const.sub (((continuousOn_gFunc hl hE).mono
                (fun x (hx : x ∈ Set.Icc a b) => le_trans (by dsimp [a]; positivity) hx.1)).mul
                (Real.continuous_cos.comp (continuous_id.mul continuous_const)).continuousOn)).abs).intervalIntegrable_of_Icc hab
            · have hr_le : r + 1 ≤ K_cut := Nat.succ_le_of_lt (Finset.mem_range.mp hr)
              have hb_le : b ≤ L + 1 :=
                (mul_le_mul_of_nonneg_right (by exact_mod_cast hr_le) hδn_pos.le).trans hK_cut_le
              have hξ_mem : ξ ∈ Set.Icc (0 : ℝ) (L + 1) :=
                ⟨le_trans (by dsimp [a]; positivity) hξ.1, hξ.2.trans hb_le⟩
              have hb_mem : b ∈ Set.Icc (0 : ℝ) (L + 1) := ⟨by positivity, hb_le⟩
              have hdist_ξb : dist b ξ < δg := by
                rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hξ.2)]
                have h1 : b - ξ ≤ δn := by linarith [hξ.1, hba]
                exact h1.trans_lt (lt_of_lt_of_le hδn_lt ((min_le_right _ _).trans (min_le_left _ _)))
              have hg_diff : |gFunc E l b - gFunc E l ξ| < η₁ / 2 := by
                simpa [Real.dist_eq] using hδg b hb_mem ξ hξ_mem hdist_ξb
              have hcos_diff : |Real.cos (b * d_yy) - Real.cos (ξ * d_yy)| ≤ |b - ξ| * |d_yy| := by
                have hlip := Real.lipschitzWith_cos.dist_le_mul (b * d_yy) (ξ * d_yy)
                simpa [Real.dist_eq, ← sub_mul, abs_mul] using hlip
              have h2_bd : |gFunc E l ξ| * |Real.cos (b * d_yy) - Real.cos (ξ * d_yy)| ≤ η₁ / 2 := by
                have hg_le : |gFunc E l ξ| ≤ M_g := by
                  rw [abs_of_pos (gFunc_pos hl hE hξ_mem.1)]
                  exact gFunc_antitone hl hE le_rfl hξ_mem.1
                have hδ_le : |b - ξ| ≤ δn := by
                  rw [abs_of_nonneg (sub_nonneg.mpr hξ.2)]; linarith [hξ.1, hba]
                have hδ_bd : δn < η₁ / (4 * (R_bd + 1) * M_g + 1) :=
                  lt_of_lt_of_le hδn_lt ((min_le_right _ _).trans (min_le_right _ _))
                calc |gFunc E l ξ| * |Real.cos (b * d_yy) - Real.cos (ξ * d_yy)|
                    ≤ M_g * (δn * (2 * (R_bd + 1))) :=
                      mul_le_mul hg_le (hcos_diff.trans (mul_le_mul hδ_le hd_bd (abs_nonneg _) hδn_pos.le))
                        (abs_nonneg _) hMg_pos.le
                  _ = (2 * (R_bd + 1) * M_g) * δn := by ring
                  _ ≤ (4 * (R_bd + 1) * M_g + 1) / 2 * δn := by nlinarith
                  _ ≤ (4 * (R_bd + 1) * M_g + 1) / 2 * (η₁ / (4 * (R_bd + 1) * M_g + 1)) :=
                      mul_le_mul_of_nonneg_left hδ_bd.le (by positivity)
                  _ = η₁ / 2 := by
                      have hne : 4 * (R_bd + 1) * M_g + 1 ≠ 0 := by positivity
                      field_simp [hne]
              have halg : gFunc E l b * Real.cos (b * d_yy) - gFunc E l ξ * Real.cos (ξ * d_yy) =
                  (gFunc E l b - gFunc E l ξ) * Real.cos (b * d_yy) +
                  gFunc E l ξ * (Real.cos (b * d_yy) - Real.cos (ξ * d_yy)) := by ring
              rw [halg]
              calc |(gFunc E l b - gFunc E l ξ) * Real.cos (b * d_yy) +
                    gFunc E l ξ * (Real.cos (b * d_yy) - Real.cos (ξ * d_yy))|
                  ≤ |(gFunc E l b - gFunc E l ξ) * Real.cos (b * d_yy)| +
                    |gFunc E l ξ * (Real.cos (b * d_yy) - Real.cos (ξ * d_yy))| := abs_add_le _ _
                _ ≤ |gFunc E l b - gFunc E l ξ| * 1 + |gFunc E l ξ| * |Real.cos (b * d_yy) - Real.cos (ξ * d_yy)| := by
                    rw [abs_mul, abs_mul]
                    exact add_le_add (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)) le_rfl
                _ ≤ η₁ / 2 + η₁ / 2 := by linarith
                _ = η₁ := by ring
        _ = δn * η₁ := by rw [intervalIntegral.integral_const, smul_eq_mul, hba]
    calc Real.pi⁻¹ * |∑ r ∈ Finset.range K_cut, _|
        ≤ Real.pi⁻¹ * ∑ r ∈ Finset.range K_cut, |_ - _| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ Real.pi⁻¹ * ∑ _r ∈ Finset.range K_cut, (δn * η₁) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcell) (by positivity)
      _ = Real.pi⁻¹ * ((K_cut : ℝ) * δn * η₁) := by simp [mul_assoc]
      _ ≤ Real.pi⁻¹ * ((L + 1) * η₁) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK_cut_le hη₁_pos.le) (by positivity)
      _ = η / 8 := by
          dsimp only [η₁]; have hL1 : L + 1 ≠ 0 := by positivity
          field_simp [Real.pi_ne_zero, hL1]
      _ ≤ η / 4 := by linarith
  have hint_tail_Ioi : IntegrableOn (fun ξ : ℝ => Cg * Real.exp (-(l / 2) * ξ)) (Set.Ioi L) :=
    (integrableOn_exp_mul_Ioi (by linarith : -(l / 2) < 0) L).const_mul Cg
  have htail_val : ∫ ξ in Set.Ioi L, Cg * Real.exp (-(l / 2) * ξ) =
      (2 * Cg / l) * Real.exp (-(l / 2) * L) := by
    rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : -(l / 2) < 0) L]
    field_simp [hl.ne']
  have hp3 : |Real.pi⁻¹ * ∑ r ∈ Finset.Ico K_cut Mn,
      δn * (gFunc E l (((r + 1 : ℕ) : ℝ) * δn) * Real.cos (((r + 1 : ℕ) : ℝ) * δn * d_yy))| ≤ η / 4 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < Real.pi⁻¹)]
    have hstep_tail : ∀ r ∈ Finset.Ico K_cut Mn,
        |δn * (gFunc E l (((r + 1 : ℕ) : ℝ) * δn) * Real.cos (((r + 1 : ℕ) : ℝ) * δn * d_yy))| ≤
          ∫ ξ in ((r : ℝ) * δn)..(((r + 1 : ℕ) : ℝ) * δn), Cg * Real.exp (-(l / 2) * ξ) := by
      intro r _
      have hab : (r : ℝ) * δn ≤ ((r + 1 : ℕ) : ℝ) * δn :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ r) hδn_pos.le
      have hba : ((r + 1 : ℕ) : ℝ) * δn - (r : ℝ) * δn = δn := by push_cast; ring
      have hg_pos_r : 0 < gFunc E l (((r + 1 : ℕ) : ℝ) * δn) := gFunc_pos hl hE (by positivity)
      rw [abs_mul, abs_of_pos hδn_pos, abs_mul, abs_of_pos hg_pos_r]
      calc δn * (gFunc E l (((r + 1 : ℕ) : ℝ) * δn) * |Real.cos (((r + 1 : ℕ) : ℝ) * δn * d_yy)|)
          ≤ δn * gFunc E l (((r + 1 : ℕ) : ℝ) * δn) :=
            mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hg_pos_r.le (Real.abs_cos_le_one _)) hδn_pos.le
        _ ≤ δn * (Cg * Real.exp (-(l / 2) * (((r + 1 : ℕ) : ℝ) * δn))) :=
            mul_le_mul_of_nonneg_left (hCg _ (by positivity)) hδn_pos.le
        _ = ∫ _ξ in ((r : ℝ) * δn)..(((r + 1 : ℕ) : ℝ) * δn), Cg * Real.exp (-(l / 2) * (((r + 1 : ℕ) : ℝ) * δn)) := by
            rw [intervalIntegral.integral_const, smul_eq_mul, hba]
        _ ≤ ∫ ξ in ((r : ℝ) * δn)..(((r + 1 : ℕ) : ℝ) * δn), Cg * Real.exp (-(l / 2) * ξ) :=
            intervalIntegral.integral_mono_on hab intervalIntegrable_const
              ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _)
              fun ξ hξ => mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hξ.2 (by linarith))) hCg_pos.le
    have hsum_Ico_tele :
        ∑ r ∈ Finset.Ico K_cut Mn,
          ∫ ξ in ((r : ℝ) * δn)..(((r + 1 : ℕ) : ℝ) * δn), Cg * Real.exp (-(l / 2) * ξ) =
        ∫ ξ in ((K_cut : ℝ) * δn)..((Mn : ℝ) * δn), Cg * Real.exp (-(l / 2) * ξ) := by
      have htele : ∀ K : ℕ,
          ∑ r ∈ Finset.range K, ∫ ξ in ((r : ℝ) * δn)..(((r + 1 : ℕ) : ℝ) * δn), Cg * Real.exp (-(l / 2) * ξ) =
            ∫ ξ in (0 : ℝ)..((K : ℝ) * δn), Cg * Real.exp (-(l / 2) * ξ) := by
        intro K; induction K with
        | zero => simp
        | succ K ih =>
          rw [Finset.sum_range_succ, ih]
          exact intervalIntegral.integral_add_adjacent_intervals
            ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _)
            ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _)
      have hadd := Finset.sum_range_add_sum_Ico
        (fun r => ∫ ξ in ((r : ℝ) * δn)..(((r + 1 : ℕ) : ℝ) * δn), Cg * Real.exp (-(l / 2) * ξ))
        hK_cut_lt_Mn.le
      rw [htele K_cut, htele Mn] at hadd
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (μ := volume) (f := fun ξ => Cg * Real.exp (-(l / 2) * ξ)) (a := 0) (b := (K_cut : ℝ) * δn) (c := (Mn : ℝ) * δn)
        ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _)
        ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _)
      linarith
    have hIoc_le : ∫ ξ in ((K_cut : ℝ) * δn)..((Mn : ℝ) * δn), Cg * Real.exp (-(l / 2) * ξ) ≤
        ∫ ξ in Set.Ioi L, Cg * Real.exp (-(l / 2) * ξ) := by
      rw [intervalIntegral.integral_of_le (mul_le_mul_of_nonneg_right (by exact_mod_cast hK_cut_lt_Mn.le) hδn_pos.le)]
      refine setIntegral_mono_set hint_tail_Ioi
        (Eventually.of_forall fun _ => by positivity)
        (Eventually.of_forall fun ξ hξ => lt_of_le_of_lt hK_cut_ge hξ.1)
    calc Real.pi⁻¹ * |∑ r ∈ Finset.Ico K_cut Mn, _|
        ≤ Real.pi⁻¹ * ∑ r ∈ Finset.Ico K_cut Mn, |_| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ Real.pi⁻¹ * ∑ r ∈ Finset.Ico K_cut Mn,
            ∫ ξ in ((r : ℝ) * δn)..(((r + 1 : ℕ) : ℝ) * δn), Cg * Real.exp (-(l / 2) * ξ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hstep_tail) (by positivity)
      _ = Real.pi⁻¹ * ∫ ξ in ((K_cut : ℝ) * δn)..((Mn : ℝ) * δn), Cg * Real.exp (-(l / 2) * ξ) := by
          rw [hsum_Ico_tele]
      _ ≤ Real.pi⁻¹ * ((2 * Cg / l) * Real.exp (-(l / 2) * L)) :=
          mul_le_mul_of_nonneg_left (hIoc_le.trans htail_val.le) (by positivity)
      _ ≤ η / 4 := by
          rw [inv_mul_eq_div, div_le_iff₀ Real.pi_pos]
          have hnn : 0 ≤ (2 * Cg / l) * Real.exp (-(l / 2) * L) := by positivity
          have h4eq : 4 * Cg / l * Real.exp (-(l / 2) * L) = 2 * ((2 * Cg / l) * Real.exp (-(l / 2) * L)) := by ring
          linarith
  have hp4 : |Real.pi⁻¹ * ∫ ξ in Set.Ioi ((K_cut : ℝ) * δn), gFunc E l ξ * Real.cos (ξ * d_yy)| ≤ η / 4 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < Real.pi⁻¹)]
    have hint_gcos : IntegrableOn (fun ξ : ℝ => gFunc E l ξ * Real.cos (ξ * d_yy))
        (Set.Ioi ((K_cut : ℝ) * δn)) := by
      refine (hint_tail_Ioi.mono_set (fun ξ hξ => lt_of_le_of_lt hK_cut_ge hξ)).mono' ?_ ?_
      · exact (((continuousOn_gFunc hl hE).mono (fun ξ (hξ : ξ ∈ Set.Ioi ((K_cut : ℝ) * δn)) =>
          le_trans (by positivity) hξ.le)).aestronglyMeasurable measurableSet_Ioi).mul
          (Real.continuous_cos.comp (continuous_id.mul continuous_const)).aestronglyMeasurable
      · refine ae_restrict_of_forall_mem measurableSet_Ioi fun ξ hξ => ?_
        have hξ0 : 0 ≤ ξ := le_trans (by positivity) hξ.le
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gFunc_pos hl hE hξ0)]
        exact (mul_le_of_le_one_right (gFunc_pos hl hE hξ0).le (Real.abs_cos_le_one _)).trans (hCg ξ hξ0)
    calc Real.pi⁻¹ * |∫ ξ in Set.Ioi ((K_cut : ℝ) * δn), gFunc E l ξ * Real.cos (ξ * d_yy)|
        ≤ Real.pi⁻¹ * ∫ ξ in Set.Ioi ((K_cut : ℝ) * δn), |gFunc E l ξ * Real.cos (ξ * d_yy)| :=
          mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (by positivity)
      _ ≤ Real.pi⁻¹ * ∫ ξ in Set.Ioi ((K_cut : ℝ) * δn), Cg * Real.exp (-(l / 2) * ξ) := by
          refine mul_le_mul_of_nonneg_left (setIntegral_mono_on hint_gcos.norm
            (hint_tail_Ioi.mono_set (fun ξ hξ => lt_of_le_of_lt hK_cut_ge hξ)) measurableSet_Ioi
            fun ξ hξ => ?_) (by positivity)
          have hξ0 : 0 ≤ ξ := le_trans (by positivity) hξ.le
          rw [abs_mul, abs_of_pos (gFunc_pos hl hE hξ0)]
          exact (mul_le_of_le_one_right (gFunc_pos hl hE hξ0).le (Real.abs_cos_le_one _)).trans (hCg ξ hξ0)
      _ ≤ Real.pi⁻¹ * ∫ ξ in Set.Ioi L, Cg * Real.exp (-(l / 2) * ξ) :=
          mul_le_mul_of_nonneg_left
            (setIntegral_mono_set hint_tail_Ioi (Eventually.of_forall fun _ => by positivity)
              (Eventually.of_forall fun ξ hξ => lt_of_le_of_lt hK_cut_ge hξ))
            (by positivity)
      _ = Real.pi⁻¹ * ((2 * Cg / l) * Real.exp (-(l / 2) * L)) := by rw [htail_val]
      _ ≤ η / 4 := by
          rw [inv_mul_eq_div, div_le_iff₀ Real.pi_pos]
          have hnn : 0 ≤ (2 * Cg / l) * Real.exp (-(l / 2) * L) := by positivity
          have h4eq : 4 * Cg / l * Real.exp (-(l / 2) * L) = 2 * ((2 * Cg / l) * Real.exp (-(l / 2) * L)) := by ring
          linarith
  have htri1 := abs_sub ((2 * Rn)⁻¹ * gFunc E l 0 +
      Real.pi⁻¹ * (∑ r ∈ Finset.range K_cut,
        (δn * (gFunc E l (((r + 1 : ℕ) : ℝ) * δn) * Real.cos (((r + 1 : ℕ) : ℝ) * δn * d_yy)) -
         ∫ ξ in ((r : ℝ) * δn)..(((r + 1 : ℕ) : ℝ) * δn), gFunc E l ξ * Real.cos (ξ * d_yy))) +
      Real.pi⁻¹ * (∑ r ∈ Finset.Ico K_cut Mn,
        δn * (gFunc E l (((r + 1 : ℕ) : ℝ) * δn) * Real.cos (((r + 1 : ℕ) : ℝ) * δn * d_yy))))
    (Real.pi⁻¹ * (∫ ξ in Set.Ioi ((K_cut : ℝ) * δn), gFunc E l ξ * Real.cos (ξ * d_yy)))
  have htri2 := abs_add_le ((2 * Rn)⁻¹ * gFunc E l 0 +
      Real.pi⁻¹ * (∑ r ∈ Finset.range K_cut,
        (δn * (gFunc E l (((r + 1 : ℕ) : ℝ) * δn) * Real.cos (((r + 1 : ℕ) : ℝ) * δn * d_yy)) -
         ∫ ξ in ((r : ℝ) * δn)..(((r + 1 : ℕ) : ℝ) * δn), gFunc E l ξ * Real.cos (ξ * d_yy))))
    (Real.pi⁻¹ * (∑ r ∈ Finset.Ico K_cut Mn,
      δn * (gFunc E l (((r + 1 : ℕ) : ℝ) * δn) * Real.cos (((r + 1 : ℕ) : ℝ) * δn * d_yy))))
  have htri3 := abs_add_le ((2 * Rn)⁻¹ * gFunc E l 0)
    (Real.pi⁻¹ * (∑ r ∈ Finset.range K_cut,
      (δn * (gFunc E l (((r + 1 : ℕ) : ℝ) * δn) * Real.cos (((r + 1 : ℕ) : ℝ) * δn * d_yy)) -
       ∫ ξ in ((r : ℝ) * δn)..(((r + 1 : ℕ) : ℝ) * δn), gFunc E l ξ * Real.cos (ξ * d_yy))))
  linarith

/-- Sharp end-area bound for `fullSlabRestrictionOp 1 E l O` for EVERY real `q ≥ 1`! -/
theorem fullSlabRestrictionOp_schattenSum_le {E l : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) {O : Set (SlabPoint 1)} (hO : IsBoundedOpenSlab 1 l O)
    {q : ℝ} (hq : 1 ≤ q) :
    schattenSum (fullSlabRestrictionOp 1 E l O) q ≤
      Real.sqrt (sectionArea O 0 * sectionArea O l) * freeSchattenConst 1 E l q := by
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq
  obtain ⟨hS0_open, hS0_fin⟩ := sectionAt_isOpen_and_finite hO ⟨le_rfl, hl.le⟩
  obtain ⟨hSl_open, hSl_fin⟩ := sectionAt_isOpen_and_finite hO ⟨hl.le, le_rfl⟩
  obtain ⟨R₀, hR₀⟩ := hO.2.subset_closedBall (0 : SlabPoint 1)
  set R_bd : ℝ := max R₀ 1
  have hRbd_pos : 0 < R_bd := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hS_bd : ∀ t ∈ Set.Icc (0 : ℝ) l, ∀ y ∈ sectionAt O t, |y 0| < R_bd + 1 := by
    intro t ht y hy
    have hball := hR₀ ⟨hy, ht, trivial⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hball
    have hy_le : ‖y‖ ≤ ‖((t, y) : SlabPoint 1)‖ := le_max_right _ _
    rw [norm_euc1] at hy_le
    linarith [le_max_left R₀ 1]
  let Rseq (n : ℕ) : ℝ := R_bd + 2 + (n : ℝ)
  let Mseq (n : ℕ) : ℕ := (n + 1) ^ 2
  have hRseq_gt : ∀ n, R_bd + 1 < Rseq n := fun n => by dsimp [Rseq]; linarith
  choose Useq hUseq_inner hUseq_sum hUseq_bound using fun n : ℕ =>
    periodic_truncated_bound hl hE (lt_trans (by positivity) (hRseq_gt n)) hq
      hS0_open.measurableSet hS0_fin hSl_open.measurableSet hSl_fin
      (fun y hy => abs_lt.mp (lt_trans (hS_bd 0 ⟨le_rfl, hl.le⟩ y hy) (hRseq_gt n)))
      (fun y hy => abs_lt.mp (lt_trans (hS_bd l ⟨hl.le, le_rfl⟩ y hy) (hRseq_gt n)))
      (Mseq n)
  have hUseq_tendsto : Tendsto (fun n => ‖Useq n - fullSlabRestrictionOp 1 E l O‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set Sfac : ℝ := Real.sqrt ((volume (sectionAt O 0)).toReal * (volume (sectionAt O l)).toReal) + 1
    set η : ℝ := ε / (2 * Sfac)
    have hη_pos : 0 < η := by positivity
    obtain ⟨N₀, hN₀⟩ := periodic_kernel_uniform_approx hl hE hRbd_pos hη_pos
    refine ⟨N₀, fun n hn => ?_⟩
    set Rn := Rseq n
    set Mn := Mseq n
    let Kn (y y' : Euc 1) : ℝ :=
      ∑ k : Fin (2 * Mn + 1), perWeight E l Rn Mn k * perBasis Rn Mn k (y 0) * perBasis Rn Mn k (y' 0)
    have hKn_diff : ∀ y ∈ sectionAt O l, ∀ y' ∈ sectionAt O 0,
        |Kn y y' - freeKernel 1 E l (y - y')| ≤ η := fun y hy y' hy' =>
      hN₀ n hn y y' (hS_bd l ⟨hl.le, le_rfl⟩ y hy) (hS_bd 0 ⟨le_rfl, hl.le⟩ y' hy')
    have hKn_cont : Continuous (Function.uncurry Kn) := by
      have hrew : Function.uncurry Kn = fun p : Euc 1 × Euc 1 =>
          ∑ k : Fin (2 * Mn + 1),
            perWeight E l Rn Mn k * perBasis Rn Mn k (p.1 0) * perBasis Rn Mn k (p.2 0) := rfl
      rw [hrew]
      refine continuous_finset_sum' _ fun k _ => ?_
      have hc := perBasis_continuous Rn Mn k
      exact (continuous_const.mul (hc.comp ((PiLp.continuous_apply 2 _ 0).comp continuous_fst))).mul
        (hc.comp ((PiLp.continuous_apply 2 _ 0).comp continuous_snd))
    have hKn_bd : ∀ y ∈ sectionAt O l, ∀ y' ∈ sectionAt O 0, |Kn y y'| ≤ freeKernel 1 E l 0 + η := by
      intro y hy y' hy'
      have h1 := hKn_diff y hy y' hy'
      have h2 := freeKernel_le_zero hl hE (y - y')
      have htri := abs_add_le (Kn y y' - freeKernel 1 E l (y - y')) (freeKernel 1 E l (y - y'))
      rw [sub_add_cancel] at htri; linarith
    have hUseq_eq : Useq n = kernelOpCLM hS0_open.measurableSet hS0_fin hSl_open.measurableSet hSl_fin
        Kn hKn_cont (freeKernel 1 E l 0 + η) (add_nonneg (freeKernel_zero_pos hl hE).le hη_pos.le) hKn_bd := by
      refine ContinuousLinearMap.ext fun f => ?_
      apply ext_inner_left ℝ; intro g
      rw [hUseq_inner n f g, kernelOpCLM_inner_eq]
    have hnn_u : 0 ≤ ‖Useq n - fullSlabRestrictionOp 1 E l O‖ :=
      ContinuousLinearMap.opNorm_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn_u, hUseq_eq, fullSlabRestrictionOp_eq_kernelOpCLM hl hE hO]
    have hsub := kernelOpCLM_sub hS0_open.measurableSet hS0_fin hSl_open.measurableSet hSl_fin
      Kn (fun y y' => freeKernel 1 E l (y - y')) hKn_cont (continuous_uncurry_freeKernel hl hE)
      (freeKernel 1 E l 0 + η) (freeKernel 1 E l 0) η
      (add_nonneg (freeKernel_zero_pos hl hE).le hη_pos.le) (freeKernel_zero_pos hl hE).le hη_pos.le
      hKn_bd (fun y _ y' _ => freeKernel_le_zero hl hE (y - y')) hKn_diff
    calc ‖_ - _‖ ≤ η * Real.sqrt ((volume (sectionAt O 0)).toReal * (volume (sectionAt O l)).toReal) := hsub
      _ ≤ η * Sfac := mul_le_mul_of_nonneg_left (by dsimp [Sfac]; linarith) hη_pos.le
      _ = ε / 2 := by dsimp [η]; field_simp [show Sfac ≠ 0 by positivity]
      _ < ε := by linarith
  have hU_sum := fullSlabRestrictionOp_summable_rpow hl hE hO hq_pos
  refine hU_sum.tsum_le_of_sum_le fun s => ?_
  have hlim_s : Tendsto (fun n => ∑ j ∈ s, (singularValue (Useq n) j) ^ q) atTop
      (𝓝 (∑ j ∈ s, (singularValue (fullSlabRestrictionOp 1 E l O) j) ^ q)) :=
    tendsto_finset_sum' s fun j _ =>
      (Real.continuous_rpow_const hq_pos.le).continuousAt.tendsto.comp
        (tendsto_singularValue_of_opNorm_tendsto hUseq_tendsto j)
  have hlim_rhs : Tendsto (fun n => Real.sqrt (sectionArea O 0 * sectionArea O l) *
      ((2 * Rseq n)⁻¹ * (gFunc E l 0) ^ q + freeSchattenConst 1 E l q)) atTop
      (𝓝 (Real.sqrt (sectionArea O 0 * sectionArea O l) * freeSchattenConst 1 E l q)) := by
    have hRinv : Tendsto (fun n : ℕ => (2 * Rseq n)⁻¹) atTop (𝓝 0) := by
      have htop : Tendsto (fun n : ℕ => 2 * Rseq n) atTop atTop := by
        dsimp [Rseq]
        exact Tendsto.const_mul_atTop two_pos
          (Filter.tendsto_atTop_add_const_left atTop (R_bd + 2) tendsto_natCast_atTop_atTop)
      exact tendsto_inv_atTop_zero.comp htop
    simpa using tendsto_const_nhds.mul ((hRinv.mul_const _).add tendsto_const_nhds)
  refine le_of_tendsto_of_tendsto hlim_s hlim_rhs (Eventually.of_forall fun n => ?_)
  exact ((hUseq_sum n).sum_le_tsum s fun j _ => Real.rpow_nonneg (singularValue_nonneg _ j) q).trans
    (hUseq_bound n)

/-! ## Section 2. Planar P1 Finite Elements and Continuum Limit of the Mixed Form -/

/-- Canonical measure-preserving equivalence `SlabPoint 1 ≃ᵐ ℝ × ℝ`. -/
def slab1MeasEquiv : SlabPoint 1 ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.refl ℝ).prodCongr euc1MeasEquiv

lemma volume_preserving_slab1MeasEquiv :
    MeasurePreserving slab1MeasEquiv (volume : Measure (SlabPoint 1)) (volume : Measure (ℝ × ℝ)) := by
  change MeasurePreserving (Prod.map id euc1MeasEquiv) (volume.prod volume) (volume.prod volume)
  exact (MeasurePreserving.id volume).prod volume_preserving_euc1MeasEquiv

/-- Standard reference P1 hat function on the square-mesh triangulation with diagonal `u + v = const`:
`hat0 u v = max 0 (1 - max |u| (max |v| |u + v|))`. -/
def hat0 (u v : ℝ) : ℝ :=
  max 0 (1 - max |u| (max |v| |u + v|))

/-- Piecewise-constant `u`-derivative of `hat0` on the 6 incident triangles. -/
def hat0Dt (u v : ℝ) : ℝ :=
  if 0 < u ∧ 0 < v ∧ u + v < 1 then -1
  else if -1 < u ∧ u < 0 ∧ 0 < v ∧ u + v < 0 then 1
  else if 0 < u ∧ u < 1 ∧ -1 < v ∧ v < 0 ∧ 0 < u + v then -1
  else if -1 < u ∧ u < 0 ∧ -1 < v ∧ v < 0 ∧ -1 < u + v then 1
  else 0

/-- Piecewise-constant `v`-derivative of `hat0` (by symmetry `hat0 u v = hat0 v u`). -/
def hat0Dy (u v : ℝ) : ℝ := hat0Dt v u

lemma hat0_symm (u v : ℝ) : hat0 u v = hat0 v u := by
  unfold hat0
  rw [add_comm u v, ← max_assoc, max_comm |u| |v|, max_assoc]

lemma hat0_nonneg (u v : ℝ) : 0 ≤ hat0 u v := le_max_left _ _

lemma hat0_le_one (u v : ℝ) : hat0 u v ≤ 1 := by
  unfold hat0
  refine max_le zero_le_one ?_
  have h1 : 0 ≤ max |u| (max |v| |u + v|) := le_trans (abs_nonneg u) (le_max_left _ _)
  linarith

lemma hat0_zero_of_not_hex {u v : ℝ}
    (h : ¬ (|u| ≤ 1 ∧ |v| ≤ 1 ∧ |u + v| ≤ 1)) : hat0 u v = 0 := by
  unfold hat0
  refine max_eq_left ?_
  have h1 : 1 ≤ max |u| (max |v| |u + v|) := by
    by_contra hlt; push Not at hlt
    exact h ⟨(le_max_left _ _).trans hlt.le,
      ((le_max_left _ _).trans (le_max_right _ _)).trans hlt.le,
      ((le_max_right _ _).trans (le_max_right _ _)).trans hlt.le⟩
  linarith

lemma hat0Dt_zero_of_not_hex {u v : ℝ}
    (h : ¬ (|u| ≤ 1 ∧ |v| ≤ 1 ∧ |u + v| ≤ 1)) : hat0Dt u v = 0 := by
  unfold hat0Dt
  split_ifs with h1 h2 h3 h4
  · exfalso; exact h ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩,
      abs_le.mpr ⟨by linarith, by linarith⟩⟩
  · exfalso; exact h ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩,
      abs_le.mpr ⟨by linarith, by linarith⟩⟩
  · exfalso; exact h ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩,
      abs_le.mpr ⟨by linarith, by linarith⟩⟩
  · exfalso; exact h ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩,
      abs_le.mpr ⟨by linarith, by linarith⟩⟩
  · rfl

lemma hat0Dt_abs_le_one (u v : ℝ) : |hat0Dt u v| ≤ 1 := by
  unfold hat0Dt; split_ifs <;> norm_num

lemma measurable_hat0Dt : Measurable (fun z : ℝ × ℝ => hat0Dt z.1 z.2) := by
  unfold hat0Dt
  have ho1 : IsOpen {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2 ∧ z.1 + z.2 < 1} :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt (continuous_fst.add continuous_snd) continuous_const))
  have ho2 : IsOpen {z : ℝ × ℝ | -1 < z.1 ∧ z.1 < 0 ∧ 0 < z.2 ∧ z.1 + z.2 < 0} :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_const).inter
        ((isOpen_lt continuous_const continuous_snd).inter
          (isOpen_lt (continuous_fst.add continuous_snd) continuous_const)))
  have ho3 : IsOpen {z : ℝ × ℝ | 0 < z.1 ∧ z.1 < 1 ∧ -1 < z.2 ∧ z.2 < 0 ∧ 0 < z.1 + z.2} :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_const).inter
        ((isOpen_lt continuous_const continuous_snd).inter
          ((isOpen_lt continuous_snd continuous_const).inter
            (isOpen_lt continuous_const (continuous_fst.add continuous_snd)))))
  have ho4 : IsOpen {z : ℝ × ℝ | -1 < z.1 ∧ z.1 < 0 ∧ -1 < z.2 ∧ z.2 < 0 ∧ -1 < z.1 + z.2} :=
    (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_const).inter
        ((isOpen_lt continuous_const continuous_snd).inter
          ((isOpen_lt continuous_snd continuous_const).inter
            (isOpen_lt continuous_const (continuous_fst.add continuous_snd)))))
  exact Measurable.ite ho1.measurableSet measurable_const
    (Measurable.ite ho2.measurableSet measurable_const
      (Measurable.ite ho3.measurableSet measurable_const
        (Measurable.ite ho4.measurableSet measurable_const measurable_const)))

lemma hat0_continuous : Continuous (fun p : ℝ × ℝ => hat0 p.1 p.2) := by
  unfold hat0; fun_prop

lemma hat0_lipschitz (u₁ v₁ u₂ v₂ : ℝ) :
    |hat0 u₁ v₁ - hat0 u₂ v₂| ≤ 2 * (|u₁ - u₂| + |v₁ - v₂|) := by
  unfold hat0
  have hmax : ∀ a b : ℝ, |max (0 : ℝ) a - max 0 b| ≤ |a - b| := fun a b => by
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
    · rw [max_eq_right ha, max_eq_right hb]
    · rw [max_eq_right ha, max_eq_left hb, sub_zero, abs_of_nonneg ha, abs_of_nonneg (by linarith)]; linarith
    · rw [max_eq_left ha, max_eq_right hb, zero_sub, abs_neg, abs_of_nonneg hb, abs_of_nonpos (by linarith)]; linarith
    · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]; exact abs_nonneg _
  have hmax2 : ∀ a b c d : ℝ, |max a b - max c d| ≤ max |a - c| |b - d| := fun a b c d => by
    rw [abs_le]; constructor
    · rcases le_total c d with hcd | hcd
      · rw [max_eq_right hcd]
        have h1 : d - max a b ≤ d - b := sub_le_sub_left (le_max_right _ _) d
        have h2 : d - b ≤ |b - d| := by rw [abs_sub_comm]; exact le_abs_self _
        linarith [le_max_right |a - c| |b - d|]
      · rw [max_eq_left hcd]
        have h1 : c - max a b ≤ c - a := sub_le_sub_left (le_max_left _ _) c
        have h2 : c - a ≤ |a - c| := by rw [abs_sub_comm]; exact le_abs_self _
        linarith [le_max_left |a - c| |b - d|]
    · rcases le_total a b with hab | hab
      · rw [max_eq_right hab]
        have h1 : b - max c d ≤ b - d := sub_le_sub_left (le_max_right _ _) b
        linarith [le_abs_self (b - d), le_max_right |a - c| |b - d|]
      · rw [max_eq_left hab]
        have h1 : a - max c d ≤ a - c := sub_le_sub_left (le_max_left _ _) a
        linarith [le_abs_self (a - c), le_max_left |a - c| |b - d|]
  calc |max 0 (1 - max |u₁| (max |v₁| |u₁ + v₁|)) - max 0 (1 - max |u₂| (max |v₂| |u₂ + v₂|))|
      ≤ |(1 - max |u₁| (max |v₁| |u₁ + v₁|)) - (1 - max |u₂| (max |v₂| |u₂ + v₂|))| := hmax _ _
    _ = |max |u₁| (max |v₁| |u₁ + v₁|) - max |u₂| (max |v₂| |u₂ + v₂|)| := by
        rw [show (1 - max |u₁| (max |v₁| |u₁ + v₁|)) - (1 - max |u₂| (max |v₂| |u₂ + v₂|)) =
          -(max |u₁| (max |v₁| |u₁ + v₁|) - max |u₂| (max |v₂| |u₂ + v₂|)) by ring, abs_neg]
    _ ≤ max (|(|u₁|) - (|u₂|)|) (|max (|v₁|) (|u₁ + v₁|) - max (|v₂|) (|u₂ + v₂|)|) := hmax2 _ _ _ _
    _ ≤ max |u₁ - u₂| (max |v₁ - v₂| |(u₁ + v₁) - (u₂ + v₂)|) := by
        refine max_le (le_trans (abs_abs_sub_abs_le u₁ u₂) (le_max_left _ _)) ?_
        refine (hmax2 _ _ _ _).trans (le_trans ?_ (le_max_right _ _))
        exact max_le (le_trans (abs_abs_sub_abs_le v₁ v₂) (le_max_left _ _))
          (le_trans (abs_abs_sub_abs_le (u₁ + v₁) (u₂ + v₂)) (le_max_right _ _))
    _ ≤ 2 * (|u₁ - u₂| + |v₁ - v₂|) := by
        have hsum : |(u₁ + v₁) - (u₂ + v₂)| ≤ |u₁ - u₂| + |v₁ - v₂| := by
          rw [show (u₁ + v₁) - (u₂ + v₂) = (u₁ - u₂) + (v₁ - v₂) by ring]; exact abs_add_le _ _
        refine max_le (by linarith [abs_nonneg (u₁ - u₂), abs_nonneg (v₁ - v₂)]) ?_
        exact max_le (by linarith [abs_nonneg (u₁ - u₂), abs_nonneg (v₁ - v₂)])
          (by linarith [abs_nonneg (u₁ - u₂), abs_nonneg (v₁ - v₂)])

/-- Exact piecewise-affine values of `hat0` on the 6 incident triangles. -/
lemma hat0_eq_pos_pos {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v ≤ 1) :
    hat0 u v = 1 - u - v := by
  unfold hat0
  rw [abs_of_nonneg hu, abs_of_nonneg hv, abs_of_nonneg (by linarith)]
  rw [max_eq_right (by linarith : v ≤ u + v), max_eq_right (by linarith : u ≤ u + v),
    max_eq_right (by linarith)]
  ring

lemma hat0_eq_neg_pos_low {u v : ℝ} (hu1 : -1 ≤ u) (hu2 : u ≤ 0) (hv : 0 ≤ v) (huv : u + v ≤ 0) :
    hat0 u v = 1 + u := by
  unfold hat0
  rw [abs_of_nonpos hu2, abs_of_nonneg hv, abs_of_nonpos huv,
    max_eq_left (max_le (by linarith) (by linarith) : max v (-(u + v)) ≤ -u),
    max_eq_right (by linarith)]
  ring

lemma hat0_eq_neg_pos_high {u v : ℝ} (hu : u ≤ 0) (hv1 : 0 ≤ v) (hv2 : v ≤ 1) (huv : 0 ≤ u + v) :
    hat0 u v = 1 - v := by
  unfold hat0
  rw [abs_of_nonpos hu, abs_of_nonneg hv1, abs_of_nonneg huv]
  have h1 : max v (u + v) = v := max_eq_left (by linarith)
  rw [h1, max_eq_right (by linarith : -u ≤ v), max_eq_right (by linarith)]

lemma hat0_eq_pos_neg_low {u v : ℝ} (hu : 0 ≤ u) (hv1 : -1 ≤ v) (hv2 : v ≤ 0) (huv : u + v ≤ 0) :
    hat0 u v = 1 + v := by
  rw [hat0_symm]; exact hat0_eq_neg_pos_low hv1 hv2 hu (by linarith)

lemma hat0_eq_pos_neg_high {u v : ℝ} (hu1 : 0 ≤ u) (hu2 : u ≤ 1) (hv : v ≤ 0) (huv : 0 ≤ u + v) :
    hat0 u v = 1 - u := by
  rw [hat0_symm]; exact hat0_eq_neg_pos_high hv hu1 hu2 (by linarith)

lemma hat0_eq_neg_neg {u v : ℝ} (hu : u ≤ 0) (hv : v ≤ 0) (huv : -1 ≤ u + v) :
    hat0 u v = 1 + u + v := by
  unfold hat0
  rw [abs_of_nonpos hu, abs_of_nonpos hv, abs_of_nonpos (by linarith)]
  rw [max_eq_right (by linarith : -v ≤ -(u + v)), max_eq_right (by linarith : -u ≤ -(u + v)),
    max_eq_right (by linarith)]
  ring

/-- 1D integration by parts for an affine function `α u + β` against a `C^1` function `ψ` on `[a, b]`. -/
lemma intervalIntegral_ibp_affine {ψ : ℝ → ℝ} (hψ : ContDiff ℝ (1 : WithTop ℕ∞) ψ)
    (a b α β : ℝ) :
    ∫ u in a..b, deriv ψ u * (α * u + β) =
      (ψ b * (α * b + β) - ψ a * (α * a + β)) - ∫ u in a..b, ψ u * α := by
  have hderiv : ∀ u ∈ Set.uIcc a b,
      HasDerivAt (fun t => ψ t * (α * t + β)) (deriv ψ u * (α * u + β) + ψ u * α) u := fun u _ => by
    have h1 : HasDerivAt ψ (deriv ψ u) u := (hψ.differentiable one_ne_zero u).hasDerivAt
    have h2 : HasDerivAt (fun t => α * t + β) α u := by
      simpa using ((hasDerivAt_id u).const_mul α).add_const β
    exact h1.mul h2
  have hi1 : IntervalIntegrable (fun u => deriv ψ u * (α * u + β)) volume a b :=
    ((hψ.continuous_deriv le_rfl).mul ((continuous_const.mul continuous_id).add continuous_const)).intervalIntegrable a b
  have hi2 : IntervalIntegrable (fun u => ψ u * α) volume a b :=
    (hψ.continuous.mul continuous_const).intervalIntegrable a b
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hi1.add hi2)
  rw [intervalIntegral.integral_add hi1 hi2] at hFTC
  linarith

/-- Exact 1D integration by parts for `u ↦ hat0 u v` against any compactly supported `C^1` function `ψ`. -/
lemma integral_ibp_hat0_u {ψ : ℝ → ℝ} (hψ : ContDiff ℝ (1 : WithTop ℕ∞) ψ)
    (v : ℝ) (hv0 : v ≠ 0) :
    ∫ u : ℝ, deriv ψ u * hat0 u v = -(∫ u : ℝ, ψ u * hat0Dt u v) := by
  by_cases hv_out : |v| ≥ 1
  · have h1 : ∀ u, hat0 u v = 0 := fun u => by
      by_cases h : |v| = 1
      · unfold hat0; refine max_eq_left ?_
        have : 1 ≤ max |u| (max |v| |u + v|) := by rw [← h]; exact (le_max_left _ _).trans (le_max_right _ _)
        linarith
      · exact hat0_zero_of_not_hex fun hex => h (le_antisymm hex.2.1 hv_out)
    have h2 : ∀ u, hat0Dt u v = 0 := fun u => by
      unfold hat0Dt
      have hv_or : v ≤ -1 ∨ 1 ≤ v := by
        rcases le_or_gt 0 v with h | h
        · rw [abs_of_nonneg h] at hv_out; exact Or.inr hv_out
        · rw [abs_of_neg h] at hv_out; exact Or.inl (by linarith)
      split_ifs <;> rcases hv_or with h | h <;> linarith
    simp [h1, h2]
  · push Not at hv_out
    obtain ⟨hv_gt, hv_lt⟩ := abs_lt.mp hv_out
    -- Use setIntegral over Ioo (which equals Ioc ae) directly!
    have hfull_eq : ∀ (F : ℝ → ℝ) (a b : ℝ), a ≤ b → (∀ u, u ∉ Set.Ioo a b → F u = 0) →
        ∫ u : ℝ, F u = ∫ u in a..b, F u := fun F a b hab hzero => by
      rw [intervalIntegral.integral_of_le hab, ← MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc]
      symm
      exact setIntegral_eq_integral_of_forall_compl_eq_zero hzero
    rcases lt_or_gt_of_ne hv0 with hv_neg | hv_pos
    · -- Case -1 < v < 0: nonzero on (-1 - v, 1), split at 0 and -v
      have ha1 : -1 - v ≤ 0 := by linarith
      have ha2 : (0 : ℝ) ≤ -v := by linarith
      have ha3 : -v ≤ 1 := by linarith
      have hsupp1 : ∀ u, u ∉ Set.Ioo (-1 - v) 1 → deriv ψ u * hat0 u v = 0 := fun u hu => by
        have h0 : hat0 u v = 0 := by
          unfold hat0; refine max_eq_left ?_
          have : 1 ≤ max |u| (max |v| |u + v|) := by
            by_cases h1 : u ≤ -1 - v
            · have : 1 ≤ |u + v| := by rw [abs_of_nonpos (by linarith)]; linarith
              exact this.trans ((le_max_right _ _).trans (le_max_right _ _))
            · push Not at h1
              have h2 : 1 ≤ u := not_lt.mp fun hlt => hu ⟨h1, hlt⟩
              have : 1 ≤ |u| := by rw [abs_of_nonneg (by linarith)]; exact h2
              exact this.trans (le_max_left _ _)
          linarith
        simp [h0]
      have hsupp2 : ∀ u, u ∉ Set.Ioo (-1 - v) 1 → ψ u * hat0Dt u v = 0 := fun u hu => by
        have h0 : hat0Dt u v = 0 := by
          unfold hat0Dt
          split_ifs with c1 c2 c3 c4 <;> try rfl
          · linarith
          · linarith
          · exfalso; exact hu ⟨by linarith, c3.2.1⟩
          · exfalso; exact hu ⟨by linarith, by linarith⟩
        simp [h0]
      rw [hfull_eq _ (-1 - v) 1 (by linarith) hsupp1, hfull_eq _ (-1 - v) 1 (by linarith) hsupp2]
      -- Split both integrals at 0 and -v
      have hc1 : Continuous (fun u => deriv ψ u * hat0 u v) :=
        (hψ.continuous_deriv le_rfl).mul (hat0_continuous.comp (continuous_id.prodMk continuous_const))
      rw [← intervalIntegral.integral_add_adjacent_intervals (hc1.intervalIntegrable (-1 - v) 0)
            (hc1.intervalIntegrable 0 1),
          ← intervalIntegral.integral_add_adjacent_intervals (hc1.intervalIntegrable 0 (-v))
            (hc1.intervalIntegrable (-v) 1)]
      have hL1 : ∫ u in (-1 - v)..0, deriv ψ u * hat0 u v =
          ∫ u in (-1 - v)..0, deriv ψ u * (1 * u + (1 + v)) := by
        refine intervalIntegral.integral_congr fun u hu => ?_
        rw [Set.uIcc_of_le ha1] at hu
        obtain ⟨hu1, hu2⟩ := hu
        rw [hat0_eq_neg_neg hu2 hv_neg.le (by linarith)]; ring
      have hL2 : ∫ u in (0 : ℝ)..(-v), deriv ψ u * hat0 u v =
          ∫ u in (0 : ℝ)..(-v), deriv ψ u * (0 * u + (1 + v)) := by
        refine intervalIntegral.integral_congr fun u hu => ?_
        rw [Set.uIcc_of_le ha2] at hu
        obtain ⟨hu1, hu2⟩ := hu
        rw [hat0_eq_pos_neg_low hu1 hv_gt.le hv_neg.le (by linarith)]; ring
      have hL3 : ∫ u in (-v)..1, deriv ψ u * hat0 u v =
          ∫ u in (-v)..1, deriv ψ u * ((-1) * u + 1) := by
        refine intervalIntegral.integral_congr fun u hu => ?_
        rw [Set.uIcc_of_le ha3] at hu
        obtain ⟨hu1, hu2⟩ := hu
        rw [hat0_eq_pos_neg_high (by linarith) hu2 hv_neg.le (by linarith)]; ring
      rw [hL1, hL2, hL3, intervalIntegral_ibp_affine hψ (-1 - v) 0 1 (1 + v),
        intervalIntegral_ibp_affine hψ 0 (-v) 0 (1 + v),
        intervalIntegral_ibp_affine hψ (-v) 1 (-1) 1]
      have hR1 : ∫ u in (-1 - v)..0, ψ u * hat0Dt u v = ∫ u in (-1 - v)..0, ψ u * 1 := by
        rw [intervalIntegral.integral_of_le ha1, intervalIntegral.integral_of_le ha1,
          ← MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc,
          ← MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc]
        refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
        obtain ⟨hu1, hu2⟩ := hu
        have hdt : hat0Dt u v = 1 := by
          unfold hat0Dt
          have h1 : ¬ (0 < u ∧ 0 < v ∧ u + v < 1) := by rintro ⟨_, _, _⟩; linarith
          have h2 : ¬ (-1 < u ∧ u < 0 ∧ 0 < v ∧ u + v < 0) := by rintro ⟨_, _, _, _⟩; linarith
          have h3 : ¬ (0 < u ∧ u < 1 ∧ -1 < v ∧ v < 0 ∧ 0 < u + v) := by rintro ⟨_, _, _, _, _⟩; linarith
          have h4 : -1 < u ∧ u < 0 ∧ -1 < v ∧ v < 0 ∧ -1 < u + v := ⟨by linarith, hu2, hv_gt, hv_neg, by linarith⟩
          rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4]
        rw [hdt]
      have hR2 : ∫ u in (0 : ℝ)..(-v), ψ u * hat0Dt u v = ∫ u in (0 : ℝ)..(-v), ψ u * 0 := by
        rw [intervalIntegral.integral_of_le ha2, intervalIntegral.integral_of_le ha2,
          ← MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc,
          ← MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc]
        refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
        obtain ⟨hu1, hu2⟩ := hu
        have hdt : hat0Dt u v = 0 := by
          unfold hat0Dt
          have h1 : ¬ (0 < u ∧ 0 < v ∧ u + v < 1) := by rintro ⟨_, _, _⟩; linarith
          have h2 : ¬ (-1 < u ∧ u < 0 ∧ 0 < v ∧ u + v < 0) := by rintro ⟨_, _, _, _⟩; linarith
          have h3 : ¬ (0 < u ∧ u < 1 ∧ -1 < v ∧ v < 0 ∧ 0 < u + v) := by rintro ⟨_, _, _, _, _⟩; linarith
          have h4 : ¬ (-1 < u ∧ u < 0 ∧ -1 < v ∧ v < 0 ∧ -1 < u + v) := by rintro ⟨_, _, _, _, _⟩; linarith
          rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4]
        rw [hdt]
      have hR3 : ∫ u in (-v)..1, ψ u * hat0Dt u v = ∫ u in (-v)..1, ψ u * (-1) := by
        rw [intervalIntegral.integral_of_le ha3, intervalIntegral.integral_of_le ha3,
          ← MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc,
          ← MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc]
        refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
        obtain ⟨hu1, hu2⟩ := hu
        have hdt : hat0Dt u v = -1 := by
          unfold hat0Dt
          have h1 : ¬ (0 < u ∧ 0 < v ∧ u + v < 1) := by rintro ⟨_, _, _⟩; linarith
          have h2 : ¬ (-1 < u ∧ u < 0 ∧ 0 < v ∧ u + v < 0) := by rintro ⟨_, _, _, _⟩; linarith
          have h3 : 0 < u ∧ u < 1 ∧ -1 < v ∧ v < 0 ∧ 0 < u + v := ⟨by linarith, hu2, hv_gt, hv_neg, by linarith⟩
          rw [if_neg h1, if_neg h2, if_pos h3]
        rw [hdt]
      have hiR : ∀ a b : ℝ, IntervalIntegrable (fun u => ψ u * hat0Dt u v) volume a b := by
        intro a b
        have hmeas : Measurable (fun u => hat0Dt u v) :=
          measurable_hat0Dt.comp (measurable_id.prodMk measurable_const)
        refine (hψ.continuous.abs.intervalIntegrable a b).mono_fun'
          (hψ.continuous.aestronglyMeasurable.mul hmeas.aestronglyMeasurable) ?_
        exact Eventually.of_forall fun u => by
          dsimp only
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (hat0Dt_abs_le_one u v)
      have hRsum : ∫ u in (-1 - v)..1, ψ u * hat0Dt u v =
          (∫ u in (-1 - v)..0, ψ u * 1) + ((∫ u in (0 : ℝ)..(-v), ψ u * 0) + (∫ u in (-v)..1, ψ u * (-1))) := by
        rw [← hR1, ← hR2, ← hR3, intervalIntegral.integral_add_adjacent_intervals (hiR 0 (-v)) (hiR (-v) 1),
          intervalIntegral.integral_add_adjacent_intervals (hiR (-1 - v) 0) (hiR 0 1)]
      rw [hRsum]; ring
    · -- Case 0 < v < 1: nonzero on (-1, 1 - v), split at -v and 0
      have ha1 : (-1 : ℝ) ≤ -v := by linarith
      have ha2 : -v ≤ 0 := by linarith
      have ha3 : (0 : ℝ) ≤ 1 - v := by linarith
      have hsupp1 : ∀ u, u ∉ Set.Ioo (-1) (1 - v) → deriv ψ u * hat0 u v = 0 := fun u hu => by
        have h0 : hat0 u v = 0 := by
          unfold hat0; refine max_eq_left ?_
          have : 1 ≤ max |u| (max |v| |u + v|) := by
            by_cases h1 : u ≤ -1
            · have : 1 ≤ |u| := by rw [abs_of_nonpos (by linarith)]; linarith
              exact this.trans (le_max_left _ _)
            · push Not at h1
              have h2 : 1 - v ≤ u := not_lt.mp fun hlt => hu ⟨h1, hlt⟩
              have : 1 ≤ |u + v| := by rw [abs_of_nonneg (by linarith)]; linarith
              exact this.trans ((le_max_right _ _).trans (le_max_right _ _))
          linarith
        simp [h0]
      have hsupp2 : ∀ u, u ∉ Set.Ioo (-1) (1 - v) → ψ u * hat0Dt u v = 0 := fun u hu => by
        have h0 : hat0Dt u v = 0 := by
          unfold hat0Dt
          split_ifs with c1 c2 c3 c4 <;> try rfl
          · exfalso; exact hu ⟨by linarith, by linarith⟩
          · exfalso; exact hu ⟨c2.1, by linarith⟩
          · linarith
          · linarith
        simp [h0]
      rw [hfull_eq _ (-1) (1 - v) (by linarith) hsupp1, hfull_eq _ (-1) (1 - v) (by linarith) hsupp2]
      have hc1 : Continuous (fun u => deriv ψ u * hat0 u v) :=
        (hψ.continuous_deriv le_rfl).mul (hat0_continuous.comp (continuous_id.prodMk continuous_const))
      rw [← intervalIntegral.integral_add_adjacent_intervals (hc1.intervalIntegrable (-1) (-v))
            (hc1.intervalIntegrable (-v) (1 - v)),
          ← intervalIntegral.integral_add_adjacent_intervals (hc1.intervalIntegrable (-v) 0)
            (hc1.intervalIntegrable 0 (1 - v))]
      have hL1 : ∫ u in (-1 : ℝ)..(-v), deriv ψ u * hat0 u v =
          ∫ u in (-1 : ℝ)..(-v), deriv ψ u * (1 * u + 1) := by
        refine intervalIntegral.integral_congr fun u hu => ?_
        rw [Set.uIcc_of_le ha1] at hu
        obtain ⟨hu1, hu2⟩ := hu
        rw [hat0_eq_neg_pos_low hu1 (by linarith) hv_pos.le (by linarith)]; ring
      have hL2 : ∫ u in (-v)..0, deriv ψ u * hat0 u v =
          ∫ u in (-v)..0, deriv ψ u * (0 * u + (1 - v)) := by
        refine intervalIntegral.integral_congr fun u hu => ?_
        rw [Set.uIcc_of_le ha2] at hu
        obtain ⟨hu1, hu2⟩ := hu
        rw [hat0_eq_neg_pos_high hu2 hv_pos.le hv_lt.le (by linarith)]; ring
      have hL3 : ∫ u in (0 : ℝ)..(1 - v), deriv ψ u * hat0 u v =
          ∫ u in (0 : ℝ)..(1 - v), deriv ψ u * ((-1) * u + (1 - v)) := by
        refine intervalIntegral.integral_congr fun u hu => ?_
        rw [Set.uIcc_of_le ha3] at hu
        obtain ⟨hu1, hu2⟩ := hu
        rw [hat0_eq_pos_pos hu1 hv_pos.le (by linarith)]; ring
      rw [hL1, hL2, hL3, intervalIntegral_ibp_affine hψ (-1) (-v) 1 1,
        intervalIntegral_ibp_affine hψ (-v) 0 0 (1 - v),
        intervalIntegral_ibp_affine hψ 0 (1 - v) (-1) (1 - v)]
      have hR1 : ∫ u in (-1 : ℝ)..(-v), ψ u * hat0Dt u v = ∫ u in (-1 : ℝ)..(-v), ψ u * 1 := by
        rw [intervalIntegral.integral_of_le ha1, intervalIntegral.integral_of_le ha1,
          ← MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc,
          ← MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc]
        refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
        obtain ⟨hu1, hu2⟩ := hu
        have hdt : hat0Dt u v = 1 := by
          unfold hat0Dt
          have h1 : ¬ (0 < u ∧ 0 < v ∧ u + v < 1) := by rintro ⟨_, _, _⟩; linarith
          have h2 : -1 < u ∧ u < 0 ∧ 0 < v ∧ u + v < 0 := ⟨hu1, by linarith, hv_pos, by linarith⟩
          rw [if_neg h1, if_pos h2]
        rw [hdt]
      have hR2 : ∫ u in (-v)..0, ψ u * hat0Dt u v = ∫ u in (-v)..0, ψ u * 0 := by
        rw [intervalIntegral.integral_of_le ha2, intervalIntegral.integral_of_le ha2,
          ← MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc,
          ← MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc]
        refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
        obtain ⟨hu1, hu2⟩ := hu
        have hdt : hat0Dt u v = 0 := by
          unfold hat0Dt
          have h1 : ¬ (0 < u ∧ 0 < v ∧ u + v < 1) := by rintro ⟨_, _, _⟩; linarith
          have h2 : ¬ (-1 < u ∧ u < 0 ∧ 0 < v ∧ u + v < 0) := by rintro ⟨_, _, _, _⟩; linarith
          have h3 : ¬ (0 < u ∧ u < 1 ∧ -1 < v ∧ v < 0 ∧ 0 < u + v) := by rintro ⟨_, _, _, _, _⟩; linarith
          have h4 : ¬ (-1 < u ∧ u < 0 ∧ -1 < v ∧ v < 0 ∧ -1 < u + v) := by rintro ⟨_, _, _, _, _⟩; linarith
          rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4]
        rw [hdt]
      have hR3 : ∫ u in (0 : ℝ)..(1 - v), ψ u * hat0Dt u v = ∫ u in (0 : ℝ)..(1 - v), ψ u * (-1) := by
        rw [intervalIntegral.integral_of_le ha3, intervalIntegral.integral_of_le ha3,
          ← MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc,
          ← MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc]
        refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
        obtain ⟨hu1, hu2⟩ := hu
        have hdt : hat0Dt u v = -1 := by
          unfold hat0Dt
          have h1 : 0 < u ∧ 0 < v ∧ u + v < 1 := ⟨hu1, hv_pos, by linarith⟩
          rw [if_pos h1]
        rw [hdt]
      have hiR : ∀ a b : ℝ, IntervalIntegrable (fun u => ψ u * hat0Dt u v) volume a b := by
        intro a b
        have hmeas : Measurable (fun u => hat0Dt u v) :=
          measurable_hat0Dt.comp (measurable_id.prodMk measurable_const)
        refine (hψ.continuous.abs.intervalIntegrable a b).mono_fun'
          (hψ.continuous.aestronglyMeasurable.mul hmeas.aestronglyMeasurable) ?_
        exact Eventually.of_forall fun u => by
          dsimp only
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (hat0Dt_abs_le_one u v)
      have hRsum : ∫ u in (-1 : ℝ)..(1 - v), ψ u * hat0Dt u v =
          (∫ u in (-1 : ℝ)..(-v), ψ u * 1) + ((∫ u in (-v)..0, ψ u * 0) + (∫ u in (0 : ℝ)..(1 - v), ψ u * (-1))) := by
        rw [← hR1, ← hR2, ← hR3, intervalIntegral.integral_add_adjacent_intervals (hiR (-v) 0) (hiR 0 (1 - v)),
          intervalIntegral.integral_add_adjacent_intervals (hiR (-1) (-v)) (hiR (-v) (1 - v))]
      rw [hRsum]; ring

/-- Closed star of grid vertex `p = (i, j)` at mesh `h`: `tsupport (hatNode h p)`. -/
def nodeStar (h : ℝ) (p : GridVertex) : Set (SlabPoint 1) :=
  {q : SlabPoint 1 |
    |q.1 - (p.1 : ℝ) * h| ≤ h ∧
    |q.2 0 - (p.2 : ℝ) * h| ≤ h ∧
    |(q.1 - (p.1 : ℝ) * h) + (q.2 0 - (p.2 : ℝ) * h)| ≤ h}

/-- Nodal P1 hat function centered at grid vertex `p = (i, j)` with mesh size `h > 0`. -/
def hatNode (h : ℝ) (p : GridVertex) (q : SlabPoint 1) : ℝ :=
  hat0 (q.1 / h - (p.1 : ℝ)) (q.2 0 / h - (p.2 : ℝ))

def hatNodeDt (h : ℝ) (p : GridVertex) (q : SlabPoint 1) : ℝ :=
  h⁻¹ * hat0Dt (q.1 / h - (p.1 : ℝ)) (q.2 0 / h - (p.2 : ℝ))

def hatNodeDy (h : ℝ) (p : GridVertex) (q : SlabPoint 1) : ℝ :=
  h⁻¹ * hat0Dy (q.1 / h - (p.1 : ℝ)) (q.2 0 / h - (p.2 : ℝ))

lemma nodeStar_isCompact {h : ℝ} (hh : 0 < h) (p : GridVertex) :
    IsCompact (nodeStar h p) := by
  have hsub : nodeStar h p ⊆ Set.Icc ((p.1 : ℝ) * h - h) ((p.1 : ℝ) * h + h) ×ˢ
      Metric.closedBall (euc1MeasEquiv.symm ((p.2 : ℝ) * h)) h := by
    rintro ⟨t, y⟩ ⟨h1, h2, _⟩
    refine ⟨⟨by linarith [(abs_le.mp h1).1], by linarith [(abs_le.mp h1).2]⟩, ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm, norm_euc1, PiLp.sub_apply]
    simpa [euc1MeasEquiv_symm_apply] using h2
  have hcl : IsClosed (nodeStar h p) := by
    unfold nodeStar
    have hy0 : Continuous (fun q : SlabPoint 1 => q.2 0) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).comp continuous_snd
    refine (isClosed_le (continuous_abs.comp (continuous_fst.sub continuous_const)) continuous_const).inter
      ((isClosed_le (continuous_abs.comp (hy0.sub continuous_const)) continuous_const).inter
        (isClosed_le (continuous_abs.comp ((continuous_fst.sub continuous_const).add
          (hy0.sub continuous_const))) continuous_const))
  exact (isCompact_Icc.prod (isCompact_closedBall (euc1MeasEquiv.symm ((p.2 : ℝ) * h)) h)).of_isClosed_subset hcl hsub

lemma continuous_slabY0 : Continuous (fun q : SlabPoint 1 => q.2 0) :=
  (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).comp continuous_snd

lemma integrable_sq_of_continuous_cs {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [T2Space X] {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    {f : X → ℝ} (hf : Continuous f) (hcs : HasCompactSupport f) :
    Integrable (fun x => f x ^ 2) μ :=
  ((continuous_pow 2).comp hf).integrable_of_hasCompactSupport
    (hcs.comp_left (g := fun r : ℝ => r ^ 2) (by norm_num))

lemma integrable_sub_sq_of_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf_m : AEStronglyMeasurable f μ) (hg_m : AEStronglyMeasurable g μ)
    (hf : Integrable (fun x => f x ^ 2) μ) (hg : Integrable (fun x => g x ^ 2) μ) :
    Integrable (fun x => (f x - g x) ^ 2) μ := by
  refine ((hf.add hg).const_mul 2).mono' ((hf_m.sub hg_m).pow 2) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  change (f x - g x) ^ 2 ≤ 2 * (f x ^ 2 + g x ^ 2)
  nlinarith [sq_nonneg (f x + g x)]

lemma continuous_hatNode (h : ℝ) (p : GridVertex) : Continuous (hatNode h p) :=
  hat0_continuous.comp (((continuous_fst.div_const h).sub continuous_const).prodMk
    ((continuous_slabY0.div_const h).sub continuous_const))

lemma measurable_hatNodeDt (h : ℝ) (p : GridVertex) : Measurable (hatNodeDt h p) :=
  measurable_const.mul (measurable_hat0Dt.comp
    (((measurable_fst.div_const h).sub measurable_const).prodMk
      ((continuous_slabY0.measurable.div_const h).sub measurable_const)))

lemma measurable_hatNodeDy (h : ℝ) (p : GridVertex) : Measurable (hatNodeDy h p) :=
  measurable_const.mul (measurable_hat0Dt.comp
    (((continuous_slabY0.measurable.div_const h).sub measurable_const).prodMk
      ((measurable_fst.div_const h).sub measurable_const)))

lemma scaled_hex_imp_star {h : ℝ} (hh : 0 < h) (p : GridVertex) (q : SlabPoint 1)
    (hex : |q.1 / h - (p.1 : ℝ)| ≤ 1 ∧ |q.2 0 / h - (p.2 : ℝ)| ≤ 1 ∧
      |(q.1 / h - (p.1 : ℝ)) + (q.2 0 / h - (p.2 : ℝ))| ≤ 1) :
    q ∈ nodeStar h p := by
  have h1 : |q.1 - (p.1 : ℝ) * h| ≤ h := by
    have hm : |q.1 / h - (p.1 : ℝ)| * |h| ≤ h := by
      rw [abs_of_pos hh]; simpa using mul_le_mul_of_nonneg_right hex.1 hh.le
    rw [← abs_mul, show (q.1 / h - (p.1 : ℝ)) * h = q.1 - (p.1 : ℝ) * h by field_simp [hh.ne']] at hm
    exact hm
  have h2 : |q.2 0 - (p.2 : ℝ) * h| ≤ h := by
    have hm : |q.2 0 / h - (p.2 : ℝ)| * |h| ≤ h := by
      rw [abs_of_pos hh]; simpa using mul_le_mul_of_nonneg_right hex.2.1 hh.le
    rw [← abs_mul, show (q.2 0 / h - (p.2 : ℝ)) * h = q.2 0 - (p.2 : ℝ) * h by field_simp [hh.ne']] at hm
    exact hm
  have h3 : |(q.1 - (p.1 : ℝ) * h) + (q.2 0 - (p.2 : ℝ) * h)| ≤ h := by
    have hm : |(q.1 / h - (p.1 : ℝ)) + (q.2 0 / h - (p.2 : ℝ))| * |h| ≤ h := by
      rw [abs_of_pos hh]; simpa using mul_le_mul_of_nonneg_right hex.2.2 hh.le
    rw [← abs_mul, show ((q.1 / h - (p.1 : ℝ)) + (q.2 0 / h - (p.2 : ℝ))) * h =
      (q.1 - (p.1 : ℝ) * h) + (q.2 0 - (p.2 : ℝ) * h) by field_simp [hh.ne']] at hm
    exact hm
  exact ⟨h1, h2, h3⟩

lemma hatNode_zero_outside {h : ℝ} (hh : 0 < h) (p : GridVertex) {q : SlabPoint 1}
    (hq : q ∉ nodeStar h p) : hatNode h p q = 0 :=
  hat0_zero_of_not_hex fun hex => hq (scaled_hex_imp_star hh p q hex)

lemma hatNodeDt_zero_outside {h : ℝ} (hh : 0 < h) (p : GridVertex) {q : SlabPoint 1}
    (hq : q ∉ nodeStar h p) : hatNodeDt h p q = 0 := by
  unfold hatNodeDt
  rw [hat0Dt_zero_of_not_hex fun hex => hq (scaled_hex_imp_star hh p q hex), mul_zero]

lemma hatNodeDy_zero_outside {h : ℝ} (hh : 0 < h) (p : GridVertex) {q : SlabPoint 1}
    (hq : q ∉ nodeStar h p) : hatNodeDy h p q = 0 := by
  unfold hatNodeDy hat0Dy
  rw [hat0Dt_zero_of_not_hex fun hex => hq (scaled_hex_imp_star hh p q ⟨hex.2.1, hex.1, by rw [add_comm]; exact hex.2.2⟩), mul_zero]

lemma hatNode_le_bdry_dist {l : ℝ} (hl : 0 < l) {m : ℕ} (hm : 3 ≤ m)
    {p : GridVertex} (hp1 : 1 ≤ p.1) (hp2 : p.1 ≤ m - 1) (q : SlabPoint 1)
    (ht0 : 0 ≤ q.1) (htl : q.1 ≤ l) :
    hatNode (l / (m : ℝ)) p q ≤ q.1 / (l / (m : ℝ)) ∧
    hatNode (l / (m : ℝ)) p q ≤ (l - q.1) / (l / (m : ℝ)) := by
  set h : ℝ := l / (m : ℝ)
  have hh : 0 < h := by dsimp [h]; positivity
  have hm_eq : (m : ℝ) * h = l := by dsimp [h]; field_simp [show (m : ℝ) ≠ 0 by positivity]
  constructor
  · by_cases h1 : q.1 ≤ h
    · have hu_le : q.1 / h - (p.1 : ℝ) ≤ 0 := by
        have : q.1 / h ≤ 1 := (div_le_one hh).mpr h1
        have : (1 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hp1
        linarith
      unfold hatNode hat0
      refine max_le (div_nonneg ht0 hh.le) ?_
      have hge : -(q.1 / h - (p.1 : ℝ)) ≤ max |q.1 / h - (p.1 : ℝ)|
          (max |q.2 0 / h - (p.2 : ℝ)| |(q.1 / h - (p.1 : ℝ)) + (q.2 0 / h - (p.2 : ℝ))|) := by
        rw [← abs_of_nonpos hu_le]; exact le_max_left _ _
      have hp1_r : (1 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hp1
      linarith
    · push Not at h1
      have : 1 < q.1 / h := (one_lt_div hh).mpr h1
      exact (hat0_le_one _ _).trans this.le
  · by_cases h1 : l - q.1 ≤ h
    · have hu_ge : 0 ≤ q.1 / h - (p.1 : ℝ) := by
        have hpm : (p.1 : ℝ) ≤ (m : ℝ) - 1 := by
          have : (p.1 : ℤ) ≤ (m : ℤ) - 1 := by omega
          exact_mod_cast this
        have hqh : (m : ℝ) - 1 ≤ q.1 / h := by
          rw [le_div_iff₀ hh]; nlinarith [hm_eq]
        linarith
      unfold hatNode hat0
      refine max_le (div_nonneg (by linarith) hh.le) ?_
      have hge : q.1 / h - (p.1 : ℝ) ≤ max |q.1 / h - (p.1 : ℝ)|
          (max |q.2 0 / h - (p.2 : ℝ)| |(q.1 / h - (p.1 : ℝ)) + (q.2 0 / h - (p.2 : ℝ))|) :=
        (le_abs_self _).trans (le_max_left _ _)
      have hpm : (p.1 : ℝ) ≤ (m : ℝ) - 1 := by
        have : (p.1 : ℤ) ≤ (m : ℤ) - 1 := by omega
        exact_mod_cast this
      have hl_div : (l - q.1) / h = (m : ℝ) - q.1 / h := by
        rw [sub_div, ← hm_eq, mul_div_cancel_right₀ _ hh.ne']
      linarith
    · push Not at h1
      have : 1 < (l - q.1) / h := (one_lt_div hh).mpr h1
      exact (hat0_le_one _ _).trans this.le

lemma prod_conv_eq (ρ G : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    (ρ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] G) x = ∫ z : ℝ × ℝ, ρ (x - z) * G z := by
  have : (volume : Measure (ℝ × ℝ)).IsAddLeftInvariant := by rw [Measure.volume_eq_prod]; infer_instance
  have : (volume : Measure (ℝ × ℝ)).IsNegInvariant := by rw [Measure.volume_eq_prod]; infer_instance
  change ∫ t : ℝ × ℝ, ρ t * G (x - t) = ∫ z : ℝ × ℝ, ρ (x - z) * G z
  have hmp := Measure.measurePreserving_sub_left (volume : Measure (ℝ × ℝ)) x
  have h1 := hmp.integral_comp' (f := MeasurableEquiv.subLeft x) (fun z : ℝ × ℝ => ρ (x - z) * G z)
  have h1' : ∫ t : ℝ × ℝ, ρ (x - (x - t)) * G (x - t) = ∫ z : ℝ × ℝ, ρ (x - z) * G z := h1
  simpa [sub_sub_cancel] using h1'

/-- Product-bump 2D mollification convergence in `L²(ℝ × ℝ)` for any bounded compactly supported
measurable function continuous a.e. -/
lemma tendsto_prod_mollify_L2 {G : ℝ × ℝ → ℝ}
    (hG_meas : AEStronglyMeasurable G volume)
    {M_G : ℝ} (hMG_nn : 0 ≤ M_G) (hG_bd : ∀ z, |G z| ≤ M_G)
    {R_G : ℝ} (hRG_pos : 0 < R_G) (hG_supp : ∀ z : ℝ × ℝ, (|z.1| > R_G ∨ |z.2| > R_G) → G z = 0)
    (hG_cont_ae : ∀ᵐ z : ℝ × ℝ ∂volume, ContinuousAt G z)
    {δ0 : ℝ} (hδ0_pos : 0 < δ0) (hδ0_le : δ0 ≤ 1) :
    let φ (n : ℕ) : ContDiffBump (0 : ℝ) :=
      ⟨δ0 / (2 * ((n : ℝ) + 1)), δ0 / ((n : ℝ) + 1), by positivity, by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith⟩
    let conv (n : ℕ) (x : ℝ × ℝ) : ℝ :=
      ∫ z : ℝ × ℝ, ((φ n).normed volume (x.1 - z.1) * (φ n).normed volume (x.2 - z.2)) * G z
    Tendsto (fun n => ∫ x : ℝ × ℝ, (conv n x - G x) ^ 2) atTop (𝓝 0) := by
  intro φ conv
  haveI : (volume : Measure (ℝ × ℝ)).IsAddLeftInvariant := by rw [Measure.volume_eq_prod]; infer_instance
  haveI : (volume : Measure (ℝ × ℝ)).IsNegInvariant := by rw [Measure.volume_eq_prod]; infer_instance
  have hφ_int : ∀ (n : ℕ), ∫ t : ℝ, (φ n).normed volume t = 1 := fun n => (φ n).integral_normed
  have hφ_nn : ∀ (n : ℕ) (t : ℝ), 0 ≤ (φ n).normed volume t := fun n t => (φ n).nonneg_normed t
  have hφ_zero : ∀ (n : ℕ) (t : ℝ), δ0 / ((n : ℝ) + 1) ≤ |t| → (φ n).normed volume t = 0 := by
    intro n t ht
    rw [ContDiffBump.normed_def]
    have h0 : (φ n) t = 0 := (φ n).zero_of_le_dist (by simpa [Real.dist_eq] using ht)
    rw [h0, zero_div]
  have hρ_int1 : ∀ (n : ℕ) (x : ℝ × ℝ),
      ∫ z : ℝ × ℝ, (φ n).normed volume (x.1 - z.1) * (φ n).normed volume (x.2 - z.2) = 1 := by
    intro n x
    rw [Measure.volume_eq_prod,
      integral_prod_mul (f := fun s => (φ n).normed volume (x.1 - s))
        (g := fun s => (φ n).normed volume (x.2 - s))]
    have h1 : ∫ s : ℝ, (φ n).normed volume (x.1 - s) = 1 := by
      have hmp := (Measure.measurePreserving_sub_left (volume : Measure ℝ) x.1).integral_comp'
        (f := MeasurableEquiv.subLeft x.1) ((φ n).normed volume)
      exact hmp.trans (hφ_int n)
    have h2 : ∫ s : ℝ, (φ n).normed volume (x.2 - s) = 1 := by
      have hmp := (Measure.measurePreserving_sub_left (volume : Measure ℝ) x.2).integral_comp'
        (f := MeasurableEquiv.subLeft x.2) ((φ n).normed volume)
      exact hmp.trans (hφ_int n)
    rw [h1, h2, mul_one]
  have hρ_integrable : ∀ n (x : ℝ × ℝ),
      Integrable (fun z : ℝ × ℝ => (φ n).normed volume (x.1 - z.1) * (φ n).normed volume (x.2 - z.2)) := by
    intro n x
    have h1 : Integrable (fun s : ℝ => (φ n).normed volume (x.1 - s)) := by
      have hc : Integrable ((φ n).normed volume) volume :=
        ((φ n).continuous_normed (μ := volume)).integrable_of_hasCompactSupport
          ((φ n).hasCompactSupport_normed (μ := volume))
      exact (Measure.measurePreserving_sub_left volume x.1).integrable_comp_emb
        (MeasurableEquiv.subLeft x.1).measurableEmbedding |>.mpr hc
    have h2 : Integrable (fun s : ℝ => (φ n).normed volume (x.2 - s)) := by
      have hc : Integrable ((φ n).normed volume) volume :=
        ((φ n).continuous_normed (μ := volume)).integrable_of_hasCompactSupport
          ((φ n).hasCompactSupport_normed (μ := volume))
      exact (Measure.measurePreserving_sub_left volume x.2).integrable_comp_emb
        (MeasurableEquiv.subLeft x.2).measurableEmbedding |>.mpr hc
    rw [Measure.volume_eq_prod]
    exact h1.mul_prod h2
  have hconv_bd : ∀ n x, |conv n x| ≤ M_G := by
    intro n x
    dsimp only [conv]
    have hint : Integrable (fun z : ℝ × ℝ =>
        ((φ n).normed volume (x.1 - z.1) * (φ n).normed volume (x.2 - z.2)) * G z) := by
      refine ((hρ_integrable n x).const_mul M_G).mono'
        (((hρ_integrable n x).aestronglyMeasurable).mul hG_meas) (Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (hφ_nn n _) (hφ_nn n _)), mul_comm M_G]
      exact mul_le_mul_of_nonneg_left (hG_bd z) (mul_nonneg (hφ_nn n _) (hφ_nn n _))
    calc |∫ z : ℝ × ℝ, ((φ n).normed volume (x.1 - z.1) * (φ n).normed volume (x.2 - z.2)) * G z|
        ≤ ∫ z : ℝ × ℝ, |((φ n).normed volume (x.1 - z.1) * (φ n).normed volume (x.2 - z.2)) * G z| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ z : ℝ × ℝ, ((φ n).normed volume (x.1 - z.1) * (φ n).normed volume (x.2 - z.2)) * M_G :=
          integral_mono hint.norm ((hρ_integrable n x).mul_const M_G) fun z => by
            rw [abs_mul, abs_of_nonneg (mul_nonneg (hφ_nn n _) (hφ_nn n _))]
            exact mul_le_mul_of_nonneg_left (hG_bd z) (mul_nonneg (hφ_nn n _) (hφ_nn n _))
      _ = M_G := by rw [integral_mul_const, hρ_int1 n x, one_mul]
  let B_dom : Set (ℝ × ℝ) := Set.Icc (-(R_G + 1)) (R_G + 1) ×ˢ Set.Icc (-(R_G + 1)) (R_G + 1)
  have hB_meas : MeasurableSet B_dom := measurableSet_Icc.prod measurableSet_Icc
  have hB_fin : volume B_dom < ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Icc_lt_top measure_Icc_lt_top
  have hconv_zero_out : ∀ n x, x ∉ B_dom → conv n x = 0 := by
    intro n x hx
    dsimp only [conv]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    have hδ_le1 : δ0 / ((n : ℝ) + 1) ≤ 1 :=
      (div_le_one (by positivity)).mpr (hδ0_le.trans (by linarith : (1 : ℝ) ≤ (n : ℝ) + 1))
    by_cases h1 : |x.1 - z.1| ≥ δ0 / ((n : ℝ) + 1)
    · simp [hφ_zero n _ h1]
    · by_cases h2 : |x.2 - z.2| ≥ δ0 / ((n : ℝ) + 1)
      · simp [hφ_zero n _ h2]
      · push Not at h1 h2
        have hz_out : |z.1| > R_G ∨ |z.2| > R_G := by
          by_contra hnot; push Not at hnot
          have hx1 : |x.1| ≤ R_G + 1 := by
            have := abs_add_le (x.1 - z.1) z.1; rw [sub_add_cancel] at this; linarith
          have hx2 : |x.2| ≤ R_G + 1 := by
            have := abs_add_le (x.2 - z.2) z.2; rw [sub_add_cancel] at this; linarith
          exact hx ⟨abs_le.mp hx1, abs_le.mp hx2⟩
        simp [hG_supp z hz_out]
  have h0 : (0 : ℝ) = ∫ _x : ℝ × ℝ, (0 : ℝ) := by simp
  rw [h0]
  refine MeasureTheory.tendsto_integral_of_dominated_convergence
    (B_dom.indicator fun _ => (2 * M_G) ^ 2) ?_
    ((integrableOn_const hB_fin.ne).integrable_indicator hB_meas) ?_ ?_
  · intro n
    let ρ : ℝ × ℝ → ℝ := fun z => (φ n).normed volume z.1 * (φ n).normed volume z.2
    have hρ_cont : Continuous ρ :=
      (((φ n).continuous_normed (μ := volume)).comp continuous_fst).mul
        (((φ n).continuous_normed (μ := volume)).comp continuous_snd)
    have hρ_cs : HasCompactSupport ρ :=
      HasCompactSupport.of_support_subset_isCompact
        (((φ n).hasCompactSupport_normed (μ := volume)).prod ((φ n).hasCompactSupport_normed (μ := volume)))
        fun z hz => ⟨subset_closure fun h0 => hz (by simp [ρ, h0]),
          subset_closure fun h0 => hz (by simp [ρ, h0])⟩
    have hG_int : Integrable G :=
      ((integrableOn_const (C := M_G) hB_fin.ne).integrable_indicator hB_meas).mono' hG_meas
        (Eventually.of_forall fun z => by
          by_cases hz : z ∈ B_dom
          · rw [Set.indicator_of_mem hz, Real.norm_eq_abs]; exact hG_bd z
          · rw [Set.indicator_of_notMem hz, Real.norm_eq_abs]
            have hz_out : |z.1| > R_G ∨ |z.2| > R_G := by
              by_contra hnot; push Not at hnot
              exact hz ⟨abs_le.mp (by linarith [hnot.1]), abs_le.mp (by linarith [hnot.2])⟩
            rw [hG_supp z hz_out, abs_zero])
    have hconv_eq : conv n = (ρ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] G) := by
      ext x; exact (prod_conv_eq ρ G x).symm
    rw [hconv_eq]
    exact ((hρ_cs.continuous_convolution_left (ContinuousLinearMap.mul ℝ ℝ) hρ_cont
      hG_int.locallyIntegrable).aestronglyMeasurable.sub hG_meas).pow 2
  · intro n; refine Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    by_cases hx : x ∈ B_dom
    · rw [Set.indicator_of_mem hx, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (((abs_sub _ _).trans (add_le_add (hconv_bd n x) (hG_bd x))).trans (by linarith)) 2
    · rw [Set.indicator_of_notMem hx, hconv_zero_out n x hx]
      have hx_out : |x.1| > R_G ∨ |x.2| > R_G := by
        by_contra hnot; push Not at hnot
        exact hx ⟨abs_le.mp (by linarith [hnot.1]), abs_le.mp (by linarith [hnot.2])⟩
      rw [hG_supp x hx_out]; simp
  · filter_upwards [hG_cont_ae] with x hx_cont
    suffices hlim : Tendsto (fun n => conv n x) atTop (𝓝 (G x)) by
      simpa using (hlim.sub (tendsto_const_nhds (x := G x))).pow 2
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp hx_cont (ε / 2) (by positivity)
    obtain ⟨N, hN⟩ := exists_nat_gt (δ0 / r)
    refine ⟨N, fun n hn => ?_⟩
    have hδ_lt_r : δ0 / ((n : ℝ) + 1) < r := by
      have h1 : δ0 / r < (n : ℝ) + 1 := lt_of_lt_of_le hN (by exact_mod_cast (show N ≤ n + 1 by omega))
      rw [div_lt_iff₀ (by positivity)]
      have h2 := (div_lt_iff₀ hr_pos).mp h1
      linarith
    rw [Real.dist_eq]
    have hdiff_eq : conv n x - G x =
        ∫ z : ℝ × ℝ, ((φ n).normed volume (x.1 - z.1) * (φ n).normed volume (x.2 - z.2)) * (G z - G x) := by
      dsimp only [conv]
      have hGx : G x = ∫ z : ℝ × ℝ, ((φ n).normed volume (x.1 - z.1) * (φ n).normed volume (x.2 - z.2)) * G x := by
        rw [integral_mul_const, hρ_int1 n x, one_mul]
      conv_lhs => rw [hGx]
      have hint1 : Integrable (fun z : ℝ × ℝ =>
          ((φ n).normed volume (x.1 - z.1) * (φ n).normed volume (x.2 - z.2)) * G z) :=
        ((hρ_integrable n x).const_mul M_G).mono' ((hρ_integrable n x).aestronglyMeasurable.mul hG_meas)
          (Eventually.of_forall fun z => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (hφ_nn n _) (hφ_nn n _)), mul_comm M_G]
            exact mul_le_mul_of_nonneg_left (hG_bd z) (mul_nonneg (hφ_nn n _) (hφ_nn n _)))
      rw [← integral_sub hint1 ((hρ_integrable n x).mul_const (G x))]
      congr 1; ext z; ring
    rw [hdiff_eq]
    have hint_diff : Integrable (fun z : ℝ × ℝ =>
        ((φ n).normed volume (x.1 - z.1) * (φ n).normed volume (x.2 - z.2)) * (G z - G x)) := by
      refine ((hρ_integrable n x).const_mul (2 * M_G)).mono'
        ((hρ_integrable n x).aestronglyMeasurable.mul (hG_meas.sub aestronglyMeasurable_const))
        (Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (hφ_nn n _) (hφ_nn n _)), mul_comm (2 * M_G)]
      exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith [hG_bd z, hG_bd x]))
        (mul_nonneg (hφ_nn n _) (hφ_nn n _))
    calc |∫ z : ℝ × ℝ, ((φ n).normed volume (x.1 - z.1) * (φ n).normed volume (x.2 - z.2)) * (G z - G x)|
        ≤ ∫ z : ℝ × ℝ, |((φ n).normed volume (x.1 - z.1) * (φ n).normed volume (x.2 - z.2)) * (G z - G x)| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ z : ℝ × ℝ, ((φ n).normed volume (x.1 - z.1) * (φ n).normed volume (x.2 - z.2)) * (ε / 2) := by
          refine integral_mono hint_diff.norm ((hρ_integrable n x).mul_const (ε / 2)) fun z => ?_
          by_cases h1 : δ0 / ((n : ℝ) + 1) ≤ |x.1 - z.1|
          · simp [hφ_zero n _ h1]
          · by_cases h2 : δ0 / ((n : ℝ) + 1) ≤ |x.2 - z.2|
            · simp [hφ_zero n _ h2]
            · push Not at h1 h2
              have hdist : dist z x < r := by
                rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_sub_comm z.1, abs_sub_comm z.2]
                exact ⟨h1.trans hδ_lt_r, h2.trans hδ_lt_r⟩
              have hGz : |G z - G x| < ε / 2 := by simpa [Real.dist_eq] using hr hdist
              rw [abs_mul, abs_of_nonneg (mul_nonneg (hφ_nn n _) (hφ_nn n _))]
              exact mul_le_mul_of_nonneg_left hGz.le (mul_nonneg (hφ_nn n _) (hφ_nn n _))
      _ = ε / 2 := by rw [integral_mul_const, hρ_int1 n x, one_mul]
      _ < ε := by linarith

lemma ae_ne_line_fst (c : ℝ) : ∀ᵐ z : ℝ × ℝ ∂volume, z.1 ≠ c := by
  have h0 : volume {z : ℝ × ℝ | z.1 = c} = 0 := by
    have hpre : {z : ℝ × ℝ | z.1 = c} = ({c} : Set ℝ) ×ˢ Set.univ := by ext z; simp
    rw [hpre, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  rw [ae_iff]
  simpa using h0

lemma ae_ne_line_snd (c : ℝ) : ∀ᵐ z : ℝ × ℝ ∂volume, z.2 ≠ c := by
  have h0 : volume {z : ℝ × ℝ | z.2 = c} = 0 := by
    have hpre : {z : ℝ × ℝ | z.2 = c} = Set.univ ×ˢ ({c} : Set ℝ) := by ext z; simp
    rw [hpre, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
  rw [ae_iff]
  simpa using h0

lemma ae_ne_line_add (c : ℝ) : ∀ᵐ z : ℝ × ℝ ∂volume, z.1 + z.2 ≠ c := by
  have h0 : volume {z : ℝ × ℝ | z.1 + z.2 = c} = 0 := by
    have hmeas : MeasurableSet {z : ℝ × ℝ | z.1 + z.2 = c} :=
      (isClosed_eq (continuous_fst.add continuous_snd) continuous_const).measurableSet
    rw [Measure.volume_eq_prod, Measure.prod_apply hmeas]
    have hslice : ∀ x : ℝ, volume (Prod.mk x ⁻¹' {z : ℝ × ℝ | z.1 + z.2 = c}) = 0 := fun x => by
      have hpre : Prod.mk x ⁻¹' {z : ℝ × ℝ | z.1 + z.2 = c} = {c - x} := by
        ext y; simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_singleton_iff]; constructor <;> intro h <;> linarith
      rw [hpre, Real.volume_singleton]
    simp_rw [hslice]
    exact lintegral_zero
  rw [ae_iff]
  simpa using h0

lemma hat0Dt_continuousAt_ae_scaled {h : ℝ} (hh : 0 < h) (a b : ℝ) :
    ∀ᵐ z : ℝ × ℝ ∂volume,
      ContinuousAt (fun w : ℝ × ℝ => hat0Dt (w.1 / h - a) (w.2 / h - b)) z ∧
      ContinuousAt (fun w : ℝ × ℝ => hat0Dy (w.1 / h - a) (w.2 / h - b)) z := by
  filter_upwards [ae_ne_line_fst ((a - 1) * h), ae_ne_line_fst (a * h), ae_ne_line_fst ((a + 1) * h),
    ae_ne_line_snd ((b - 1) * h), ae_ne_line_snd (b * h), ae_ne_line_snd ((b + 1) * h),
    ae_ne_line_add ((a + b - 1) * h), ae_ne_line_add ((a + b) * h), ae_ne_line_add ((a + b + 1) * h)]
    with z hu1 hu2 hu3 hv1 hv2 hv3 ha1 ha2 ha3
  have hne : ∀ (f : ℝ × ℝ → ℝ) (c : ℝ), Continuous f → f z ≠ c →
      ∀ᶠ w in 𝓝 z, (f w < c ↔ f z < c) ∧ (c < f w ↔ c < f z) := fun f c hf hne => by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · filter_upwards [(isOpen_lt hf continuous_const).mem_nhds hlt] with w hw
      exact ⟨⟨fun _ => hlt, fun _ => hw⟩, ⟨fun h => absurd h (not_lt.mpr hw.le), fun h => absurd h (not_lt.mpr hlt.le)⟩⟩
    · filter_upwards [(isOpen_lt continuous_const hf).mem_nhds hgt] with w hw
      exact ⟨⟨fun h => absurd h (not_lt.mpr hw.le), fun h => absurd h (not_lt.mpr hgt.le)⟩, ⟨fun _ => hgt, fun _ => hw⟩⟩
  let ufn : ℝ × ℝ → ℝ := fun w => w.1 / h - a
  let vfn : ℝ × ℝ → ℝ := fun w => w.2 / h - b
  let sfn : ℝ × ℝ → ℝ := fun w => ufn w + vfn w
  have hu_cont : Continuous ufn := (continuous_fst.div_const h).sub continuous_const
  have hv_cont : Continuous vfn := (continuous_snd.div_const h).sub continuous_const
  have hs_cont : Continuous sfn := hu_cont.add hv_cont
  have hneq_div : ∀ (x c : ℝ), x ≠ (a + c) * h → x / h - a ≠ c := fun x c hx h0 =>
    hx (by have := (div_eq_iff hh.ne').mp (sub_eq_iff_eq_add.mp h0); linarith)
  have hneq_div2 : ∀ (x c : ℝ), x ≠ (b + c) * h → x / h - b ≠ c := fun x c hx h0 =>
    hx (by have := (div_eq_iff hh.ne').mp (sub_eq_iff_eq_add.mp h0); linarith)
  have hneq_sum : ∀ (c : ℝ), z.1 + z.2 ≠ (a + b + c) * h → sfn z ≠ c := fun c hx h0 =>
    hx (by
      dsimp [sfn, ufn, vfn] at h0
      have h1 : (z.1 + z.2) / h = a + b + c := by rw [add_div]; linarith
      exact (div_eq_iff hh.ne').mp h1)
  have h_all : ∀ᶠ w in 𝓝 z, hat0Dt (ufn w) (vfn w) = hat0Dt (ufn z) (vfn z) ∧
      hat0Dy (ufn w) (vfn w) = hat0Dy (ufn z) (vfn z) := by
    filter_upwards [hne ufn (-1) hu_cont (hneq_div z.1 (-1) (by simpa [sub_eq_add_neg] using hu1)),
      hne ufn 0 hu_cont (hneq_div z.1 0 (by simpa using hu2)),
      hne ufn 1 hu_cont (hneq_div z.1 1 hu3),
      hne vfn (-1) hv_cont (hneq_div2 z.2 (-1) (by simpa [sub_eq_add_neg] using hv1)),
      hne vfn 0 hv_cont (hneq_div2 z.2 0 (by simpa using hv2)),
      hne vfn 1 hv_cont (hneq_div2 z.2 1 hv3),
      hne sfn (-1) hs_cont (hneq_sum (-1) (by simpa [sub_eq_add_neg] using ha1)),
      hne sfn 0 hs_cont (hneq_sum 0 (by simpa using ha2)),
      hne sfn 1 hs_cont (hneq_sum 1 ha3)] with
      w h1 h2 h3 h4 h5 h6 h7 h8 h9
    constructor
    · unfold hat0Dt
      simp only [h1.2, h2.1, h2.2, h3.1, h4.2, h5.1, h5.2, h7.2, h8.1, h8.2, h9.1, sfn]
    · unfold hat0Dy hat0Dt
      have hadd_comm : ∀ x : ℝ × ℝ, vfn x + ufn x = sfn x := fun x => add_comm _ _
      simp only [hadd_comm, h1.2, h2.1, h2.2, h4.2, h5.1, h5.2, h6.1, h7.2, h8.1, h8.2, h9.1]
  exact ⟨continuousAt_const.congr (h_all.mono fun _ h => h.1.symm),
    continuousAt_const.congr (h_all.mono fun _ h => h.2.symm)⟩

/-- Smooth product-bump mollification of `cutoff1d 0 l ε * hatNode h p` preserves exact weak
derivatives `pdT` and `pdY 0` via 1D integration by parts (`integral_ibp_hat0_u`). -/
lemma prod_mollify_hatNode_cut_derivs {l h ε : ℝ} (hl : 0 < l) (hh : 0 < h) (hε : 0 < ε)
    (p : GridVertex) (φ : ContDiffBump (0 : ℝ)) :
    let F : ℝ × ℝ → ℝ := fun z => cutoff1d 0 l ε z.1 * hat0 (z.1 / h - (p.1 : ℝ)) (z.2 / h - (p.2 : ℝ))
    let Ft : ℝ × ℝ → ℝ := fun z =>
      deriv (cutoff1d 0 l ε) z.1 * hat0 (z.1 / h - (p.1 : ℝ)) (z.2 / h - (p.2 : ℝ)) +
      cutoff1d 0 l ε z.1 * (h⁻¹ * hat0Dt (z.1 / h - (p.1 : ℝ)) (z.2 / h - (p.2 : ℝ)))
    let Fy : ℝ × ℝ → ℝ := fun z =>
      cutoff1d 0 l ε z.1 * (h⁻¹ * hat0Dy (z.1 / h - (p.1 : ℝ)) (z.2 / h - (p.2 : ℝ)))
    let ρ : ℝ × ℝ → ℝ := fun z => φ.normed volume z.1 * φ.normed volume z.2
    let v : SlabPoint 1 → ℝ := fun q => (ρ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] F) (slab1MeasEquiv q)
    ContDiff ℝ (∞ : WithTop ℕ∞) v ∧
    (∀ q : SlabPoint 1, pdT v q = (ρ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] Ft) (slab1MeasEquiv q)) ∧
    (∀ q : SlabPoint 1, pdY 0 v q = (ρ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] Fy) (slab1MeasEquiv q)) := by
  intro F Ft Fy ρ v
  haveI : (volume : Measure (ℝ × ℝ)).IsAddLeftInvariant := by rw [Measure.volume_eq_prod]; infer_instance
  haveI : (volume : Measure (ℝ × ℝ)).IsNegInvariant := by rw [Measure.volume_eq_prod]; infer_instance
  have hφ_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (φ.normed volume) := φ.contDiff_normed
  have hφ_cd1 : ContDiff ℝ (1 : WithTop ℕ∞) (φ.normed volume) :=
    hφ_cd.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)
  have hρ_cd : ContDiff ℝ (∞ : WithTop ℕ∞) ρ :=
    (hφ_cd.comp contDiff_fst).mul (hφ_cd.comp contDiff_snd)
  have hρ_cs : HasCompactSupport ρ :=
    HasCompactSupport.of_support_subset_isCompact
      ((φ.hasCompactSupport_normed (μ := volume)).prod (φ.hasCompactSupport_normed (μ := volume)))
      fun z hz => ⟨subset_closure fun h0 => hz (by simp [ρ, h0]),
        subset_closure fun h0 => hz (by simp [ρ, h0])⟩
  have hF_cont : Continuous F :=
    ((contDiff_cutoff1d 0 l ε).continuous.comp continuous_fst).mul
      (hat0_continuous.comp (((continuous_fst.div_const h).sub continuous_const).prodMk
        ((continuous_snd.div_const h).sub continuous_const)))
  have hconv_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (ρ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] F) :=
    hρ_cs.contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℝ) hρ_cd hF_cont.locallyIntegrable
  have hslab_cd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun q : SlabPoint 1 => slab1MeasEquiv q) :=
    contDiff_fst.prodMk ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp
      (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).toContinuousLinearMap |>.contDiff.comp contDiff_snd)
  have hv_cd : ContDiff ℝ (∞ : WithTop ℕ∞) v := hconv_cd.comp hslab_cd
  -- Helper: 1D rescaled IBP for s ↦ hat0 (s / h - a) b
  have hibp_scaled : ∀ (ψ : ℝ → ℝ), ContDiff ℝ (1 : WithTop ℕ∞) ψ → ∀ (a b : ℝ), b ≠ 0 →
      ∫ s : ℝ, deriv ψ s * hat0 (s / h - a) b =
        -(∫ s : ℝ, ψ s * (h⁻¹ * hat0Dt (s / h - a) b)) := by
    intro ψ hψ a b hb
    let ψ_sc : ℝ → ℝ := fun u => ψ ((u + a) * h)
    have hψsc_cd : ContDiff ℝ (1 : WithTop ℕ∞) ψ_sc :=
      hψ.comp ((contDiff_id.add contDiff_const).mul contDiff_const)
    have hψsc_deriv : ∀ u : ℝ, deriv ψ_sc u = h * deriv ψ ((u + a) * h) := fun u => by
      have h1 : HasDerivAt (fun t => (t + a) * h) h u := by
        simpa using ((hasDerivAt_id u).add_const a).mul_const h
      have h2 := ((hψ.differentiable one_ne_zero _).hasDerivAt).comp u h1
      exact h2.deriv.trans (by ring)
    have hibp := integral_ibp_hat0_u hψsc_cd b hb
    simp_rw [hψsc_deriv] at hibp
    -- Change variables s = (u + a) * h, ds = h du!
    have hchg1 : ∫ s : ℝ, deriv ψ s * hat0 (s / h - a) b =
        ∫ u : ℝ, (h * deriv ψ ((u + a) * h)) * hat0 u b := by
      have h1 := Measure.integral_comp_mul_right (fun s => deriv ψ s * hat0 (s / h - a) b) h
      have h2 := integral_add_right_eq_self (μ := volume) (fun u => h * (deriv ψ (u * h) * hat0 (u * h / h - a) b)) a
      rw [abs_of_pos (inv_pos.mpr hh), smul_eq_mul] at h1
      have h1' : ∫ s : ℝ, deriv ψ s * hat0 (s / h - a) b =
          h * ∫ u : ℝ, deriv ψ (u * h) * hat0 (u * h / h - a) b := by
        have := congrArg (h * ·) h1
        rw [← mul_assoc, mul_inv_cancel₀ hh.ne', one_mul] at this
        exact this.symm
      rw [h1', ← integral_const_mul, ← h2]
      congr 1; ext u
      rw [mul_div_cancel_right₀ _ hh.ne', add_sub_cancel_right]; ring
    have hchg2 : ∫ s : ℝ, ψ s * (h⁻¹ * hat0Dt (s / h - a) b) =
        ∫ u : ℝ, ψ_sc u * hat0Dt u b := by
      have h1 := Measure.integral_comp_mul_right (fun s => ψ s * (h⁻¹ * hat0Dt (s / h - a) b)) h
      have h2 := integral_add_right_eq_self (μ := volume) (fun u => h * (ψ (u * h) * (h⁻¹ * hat0Dt (u * h / h - a) b))) a
      rw [abs_of_pos (inv_pos.mpr hh), smul_eq_mul] at h1
      have h1' : ∫ s : ℝ, ψ s * (h⁻¹ * hat0Dt (s / h - a) b) =
          h * ∫ u : ℝ, ψ (u * h) * (h⁻¹ * hat0Dt (u * h / h - a) b) := by
        have := congrArg (h * ·) h1
        rw [← mul_assoc, mul_inv_cancel₀ hh.ne', one_mul] at this
        exact this.symm
      rw [h1', ← integral_const_mul, ← h2]
      congr 1; ext u
      rw [mul_div_cancel_right₀ _ hh.ne', add_sub_cancel_right]
      dsimp [ψ_sc]; field_simp [hh.ne']
    rw [hchg1, hchg2, hibp]
  -- Helper: differentiate convolution in x₁ or x₂ via hasFDerivAt_convolution_left!
  have hF_cs : HasCompactSupport F := by
    refine HasCompactSupport.of_support_subset_isCompact
      ((isCompact_Icc (a := (p.1 : ℝ) * h - h) (b := (p.1 : ℝ) * h + h)).prod
        (isCompact_Icc (a := (p.2 : ℝ) * h - h) (b := (p.2 : ℝ) * h + h))) ?_
    rintro ⟨s, z⟩ hne
    have hhat_ne : hat0 (s / h - (p.1 : ℝ)) (z / h - (p.2 : ℝ)) ≠ 0 := fun h0 => hne (by simp [F, h0])
    by_contra hnot
    refine hhat_ne (hat0_zero_of_not_hex fun hex => hnot ?_)
    have h1 : |s - (p.1 : ℝ) * h| ≤ h := by
      calc |s - (p.1 : ℝ) * h| = |(s / h - (p.1 : ℝ)) * h| := by congr 1; field_simp [hh.ne']
        _ = |s / h - (p.1 : ℝ)| * h := by rw [abs_mul, abs_of_pos hh]
        _ ≤ 1 * h := mul_le_mul_of_nonneg_right hex.1 hh.le
        _ = h := one_mul h
    have h2 : |z - (p.2 : ℝ) * h| ≤ h := by
      calc |z - (p.2 : ℝ) * h| = |(z / h - (p.2 : ℝ)) * h| := by congr 1; field_simp [hh.ne']
        _ = |z / h - (p.2 : ℝ)| * h := by rw [abs_mul, abs_of_pos hh]
        _ ≤ 1 * h := mul_le_mul_of_nonneg_right hex.2.1 hh.le
        _ = h := one_mul h
    exact ⟨⟨by linarith [(abs_le.mp h1).1], by linarith [(abs_le.mp h1).2]⟩,
      ⟨by linarith [(abs_le.mp h2).1], by linarith [(abs_le.mp h2).2]⟩⟩
  have hF_int : Integrable F := hF_cont.integrable_of_hasCompactSupport hF_cs
  refine ⟨hv_cd, ?_, ?_⟩
  · intro q
    -- pdT v q = deriv (fun t => (ρ ⋆ F) (t, q.2 0)) q.1
    have hpdT_eq : pdT v q = deriv (fun t : ℝ => (ρ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] F) (t, q.2 0)) q.1 := by
      have h1 := ((hv_cd.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).differentiable one_ne_zero q).hasFDerivAt
      have hline : HasDerivAt (fun t : ℝ => ((t, q.2) : SlabPoint 1)) (1, (0 : Euc 1)) q.1 :=
        (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
      exact (h1.comp_hasDerivAt q.1 hline).deriv.symm
    rw [hpdT_eq]
    -- Write (ρ ⋆ F) (t, y) = ∫ s, φ.normed(t - s) * (∫ z, φ.normed(y - z) * F(s, z))
    -- Wait: differentiate directly under ∫_{ℝ × ℝ} ρ(t - z.1, y - z.2) * F(z) using
    -- hasDerivAt_integral_of_dominated_loc_of_deriv_le!
    obtain ⟨M_dφ, hMdφ⟩ : ∃ M ≥ 0, ∀ s : ℝ, |deriv (φ.normed volume) s| ≤ M := by
      obtain ⟨C, hC⟩ := (hφ_cd1.continuous_deriv le_rfl).bounded_above_of_compact_support
        ((φ.hasCompactSupport_normed (μ := volume)).deriv)
      exact ⟨max C 0, le_max_right _ _, fun s => (hC s).trans (le_max_left _ _)⟩
    obtain ⟨M_φ, hMφ⟩ : ∃ M ≥ 0, ∀ s : ℝ, |φ.normed volume s| ≤ M := by
      obtain ⟨C, hC⟩ := (φ.continuous_normed (μ := volume)).bounded_above_of_compact_support
        (φ.hasCompactSupport_normed (μ := volume))
      exact ⟨max C 0, le_max_right _ _, fun s => (hC s).trans (le_max_left _ _)⟩
    have hder_int :
        HasDerivAt (fun t : ℝ => ∫ z : ℝ × ℝ, (φ.normed volume (t - z.1) * φ.normed volume (q.2 0 - z.2)) * F z)
          (∫ z : ℝ × ℝ, (deriv (φ.normed volume) (q.1 - z.1) * φ.normed volume (q.2 0 - z.2)) * F z) q.1 := by
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := fun t (z : ℝ × ℝ) => (φ.normed volume (t - z.1) * φ.normed volume (q.2 0 - z.2)) * F z)
        (F' := fun t (z : ℝ × ℝ) => (deriv (φ.normed volume) (t - z.1) * φ.normed volume (q.2 0 - z.2)) * F z)
        (bound := fun z : ℝ × ℝ => (M_dφ * M_φ) * |F z|)
        (Metric.ball_mem_nhds q.1 one_pos) ?_ ?_ ?_ ?_ (hF_int.norm.const_mul _) ?_).2
      · exact Eventually.of_forall fun t =>
          ((((φ.continuous_normed (μ := volume)).comp (continuous_const.sub continuous_fst)).mul
            ((φ.continuous_normed (μ := volume)).comp (continuous_const.sub continuous_snd))).mul hF_cont).aestronglyMeasurable
      · refine (hF_int.norm.const_mul (M_φ * M_φ)).mono'
          (((((φ.continuous_normed (μ := volume)).comp (continuous_const.sub continuous_fst)).mul
            ((φ.continuous_normed (μ := volume)).comp (continuous_const.sub continuous_snd))).mul hF_cont).aestronglyMeasurable)
          (Eventually.of_forall fun z => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_right (mul_le_mul (hMφ.2 _) (hMφ.2 _) (abs_nonneg _) hMφ.1) (abs_nonneg _)
      · exact ((((hφ_cd1.continuous_deriv le_rfl).comp (continuous_const.sub continuous_fst)).mul
          ((φ.continuous_normed (μ := volume)).comp (continuous_const.sub continuous_snd))).mul hF_cont).aestronglyMeasurable
      · refine Eventually.of_forall fun z t _ => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_right (mul_le_mul (hMdφ.2 _) (hMφ.2 _) (abs_nonneg _) hMdφ.1) (abs_nonneg _)
      · refine Eventually.of_forall fun z t _ => ?_
        have h1 : HasDerivAt (fun s => φ.normed volume (s - z.1)) (deriv (φ.normed volume) (t - z.1)) t := by
          have ha : HasDerivAt (fun s => s - z.1) 1 t := (hasDerivAt_id t).sub_const z.1
          simpa [Function.comp_def] using ((hφ_cd1.differentiable one_ne_zero _).hasDerivAt).comp t ha
        exact (h1.mul_const _).mul_const _
    have hconv_apply : (fun t : ℝ => (ρ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] F) (t, q.2 0)) =
        fun t => ∫ z : ℝ × ℝ, (φ.normed volume (t - z.1) * φ.normed volume (q.2 0 - z.2)) * F z := by
      ext t; exact prod_conv_eq ρ F (t, q.2 0)
    rw [hconv_apply, hder_int.deriv]
    -- Apply Fubini + 1D IBP hibp_scaled in z.1 for a.e. z.2 (z.2 ≠ p.2 * h)!
    have hint_L : Integrable (fun z : ℝ × ℝ =>
        (deriv (φ.normed volume) (q.1 - z.1) * φ.normed volume (q.2 0 - z.2)) * F z) :=
      (hF_int.norm.const_mul (M_dφ * M_φ)).mono'
        (((((hφ_cd1.continuous_deriv le_rfl).comp (continuous_const.sub continuous_fst)).mul
          ((φ.continuous_normed (μ := volume)).comp (continuous_const.sub continuous_snd))).mul hF_cont).aestronglyMeasurable)
        (Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_right (mul_le_mul (hMdφ.2 _) (hMφ.2 _) (abs_nonneg _) hMdφ.1) (abs_nonneg _))
    -- Integrability of RHS integrand (ρ(q - z) * Ft z)
    have hFt_int : Integrable Ft := by
      obtain ⟨M_st, hMst_pos, hMst⟩ := exists_bound_deriv_smoothTransition
      -- Ft is bounded and vanishes outside the compact support of hatNode
      have hmeas_hat0Dt : Measurable (fun w : ℝ × ℝ => hat0Dt w.1 w.2) := measurable_hat0Dt
      have hFt_meas : AEStronglyMeasurable Ft volume := by
        have hc1 : Continuous (fun z : ℝ × ℝ => deriv (cutoff1d 0 l ε) z.1 * hat0 (z.1 / h - (p.1 : ℝ)) (z.2 / h - (p.2 : ℝ))) :=
          (((contDiff_cutoff1d 0 l ε).of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).continuous_deriv le_rfl |>.comp continuous_fst).mul
            (hat0_continuous.comp (((continuous_fst.div_const h).sub continuous_const).prodMk
              ((continuous_snd.div_const h).sub continuous_const)))
        have hm2 : Measurable (fun z : ℝ × ℝ =>
            cutoff1d 0 l ε z.1 * (h⁻¹ * hat0Dt (z.1 / h - (p.1 : ℝ)) (z.2 / h - (p.2 : ℝ)))) :=
          ((contDiff_cutoff1d 0 l ε).continuous.comp continuous_fst).measurable.mul
            (measurable_const.mul (hmeas_hat0Dt.comp
              (((measurable_fst.div_const h).sub measurable_const).prodMk
                ((measurable_snd.div_const h).sub measurable_const))))
        exact hc1.aestronglyMeasurable.add hm2.aestronglyMeasurable
      obtain ⟨M_dc, hMdc⟩ : ∃ M ≥ 0, ∀ t : ℝ, |deriv (cutoff1d 0 l ε) t| ≤ M := by
        obtain ⟨C, hC⟩ := (((contDiff_cutoff1d 0 l ε).of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).continuous_deriv le_rfl).bounded_above_of_compact_support
          (hasCompactSupport_cutoff1d hε).deriv
        exact ⟨max C 0, le_max_right _ _, fun t => (hC t).trans (le_max_left _ _)⟩
      let B_hat : Set (ℝ × ℝ) := Set.Icc ((p.1 : ℝ) * h - h) ((p.1 : ℝ) * h + h) ×ˢ
        Set.Icc ((p.2 : ℝ) * h - h) ((p.2 : ℝ) * h + h)
      have hB_meas : MeasurableSet B_hat := measurableSet_Icc.prod measurableSet_Icc
      have hB_fin : volume B_hat < ⊤ := by
        rw [Measure.volume_eq_prod, Measure.prod_prod]
        exact ENNReal.mul_lt_top measure_Icc_lt_top measure_Icc_lt_top
      refine ((integrableOn_const (C := M_dc + h⁻¹) hB_fin.ne).integrable_indicator hB_meas).mono' hFt_meas
        (Eventually.of_forall fun z => ?_)
      by_cases hz : z ∈ B_hat
      · rw [Set.indicator_of_mem hz, Real.norm_eq_abs]
        dsimp only [Ft]
        have h1 : |deriv (cutoff1d 0 l ε) z.1 * hat0 (z.1 / h - (p.1 : ℝ)) (z.2 / h - (p.2 : ℝ))| ≤ M_dc := by
          rw [abs_mul, abs_of_nonneg (hat0_nonneg _ _)]
          calc |deriv (cutoff1d 0 l ε) z.1| * hat0 _ _ ≤ M_dc * 1 :=
                mul_le_mul (hMdc.2 _) (hat0_le_one _ _) (hat0_nonneg _ _) hMdc.1
            _ = M_dc := mul_one _
        have h2 : |cutoff1d 0 l ε z.1 * (h⁻¹ * hat0Dt (z.1 / h - (p.1 : ℝ)) (z.2 / h - (p.2 : ℝ)))| ≤ h⁻¹ := by
          rw [abs_mul, abs_of_nonneg (cutoff1d_nonneg 0 l ε _), abs_mul, abs_of_pos (inv_pos.mpr hh)]
          calc cutoff1d 0 l ε z.1 * (h⁻¹ * |hat0Dt _ _|) ≤ 1 * (h⁻¹ * 1) :=
                mul_le_mul (cutoff1d_le_one 0 l ε _)
                  (mul_le_mul_of_nonneg_left (hat0Dt_abs_le_one _ _) (inv_nonneg.mpr hh.le))
                  (by positivity) zero_le_one
            _ = h⁻¹ := by ring
        exact (abs_add_le _ _).trans (add_le_add h1 h2)
      · rw [Set.indicator_of_notMem hz, Real.norm_eq_abs]
        have hnot_hex : ¬ (|z.1 / h - (p.1 : ℝ)| ≤ 1 ∧ |z.2 / h - (p.2 : ℝ)| ≤ 1 ∧
            |(z.1 / h - (p.1 : ℝ)) + (z.2 / h - (p.2 : ℝ))| ≤ 1) := by
          intro hex; apply hz
          have h1 : |z.1 - (p.1 : ℝ) * h| ≤ h := by
            calc |z.1 - (p.1 : ℝ) * h| = |(z.1 / h - (p.1 : ℝ)) * h| := by congr 1; field_simp [hh.ne']
              _ = |z.1 / h - (p.1 : ℝ)| * h := by rw [abs_mul, abs_of_pos hh]
              _ ≤ 1 * h := mul_le_mul_of_nonneg_right hex.1 hh.le
              _ = h := one_mul h
          have h2 : |z.2 - (p.2 : ℝ) * h| ≤ h := by
            calc |z.2 - (p.2 : ℝ) * h| = |(z.2 / h - (p.2 : ℝ)) * h| := by congr 1; field_simp [hh.ne']
              _ = |z.2 / h - (p.2 : ℝ)| * h := by rw [abs_mul, abs_of_pos hh]
              _ ≤ 1 * h := mul_le_mul_of_nonneg_right hex.2.1 hh.le
              _ = h := one_mul h
          exact ⟨⟨by linarith [(abs_le.mp h1).1], by linarith [(abs_le.mp h1).2]⟩,
            ⟨by linarith [(abs_le.mp h2).1], by linarith [(abs_le.mp h2).2]⟩⟩
        simp [Ft, hat0_zero_of_not_hex hnot_hex, hat0Dt_zero_of_not_hex hnot_hex]
    have hint_R : Integrable (fun z : ℝ × ℝ =>
        (φ.normed volume (q.1 - z.1) * φ.normed volume (q.2 0 - z.2)) * Ft z) :=
      (hFt_int.norm.const_mul (M_φ * M_φ)).mono'
        (((((φ.continuous_normed (μ := volume)).comp (continuous_const.sub continuous_fst)).mul
          ((φ.continuous_normed (μ := volume)).comp (continuous_const.sub continuous_snd))).aestronglyMeasurable).mul
          hFt_int.aestronglyMeasurable)
        (Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_right (mul_le_mul (hMφ.2 _) (hMφ.2 _) (abs_nonneg _) hMφ.1) (abs_nonneg _))
    rw [prod_conv_eq ρ Ft (slab1MeasEquiv q)]
    change ∫ z : ℝ × ℝ, _ = ∫ z : ℝ × ℝ, (φ.normed volume (q.1 - z.1) * φ.normed volume (q.2 0 - z.2)) * Ft z
    rw [Measure.volume_eq_prod, MeasureTheory.integral_prod_symm _ hint_L,
      MeasureTheory.integral_prod_symm _ hint_R]
    refine integral_congr_ae ?_
    have hae_y : ∀ᵐ y : ℝ ∂volume, y ≠ (p.2 : ℝ) * h := by
      rw [ae_iff]; simpa using Real.volume_singleton (x := (p.2 : ℝ) * h)
    filter_upwards [hae_y] with y hy
    have hy_ne : y / h - (p.2 : ℝ) ≠ 0 := by
      intro h0; apply hy
      have h1 : y / h = (p.2 : ℝ) := sub_eq_zero.mp h0
      exact (div_eq_iff hh.ne').mp h1
    -- Pull φ.normed (q.2 0 - y) outside both s-integrals!
    have hpullL : ∫ s : ℝ, (deriv (φ.normed volume) (q.1 - s) * φ.normed volume (q.2 0 - y)) * F (s, y) =
        φ.normed volume (q.2 0 - y) *
          ∫ s : ℝ, (deriv (φ.normed volume) (q.1 - s) * cutoff1d 0 l ε s) * hat0 (s / h - (p.1 : ℝ)) (y / h - (p.2 : ℝ)) := by
      rw [← integral_const_mul]; congr 1; ext s; dsimp [F]; ring
    have hpullR : ∫ s : ℝ, (φ.normed volume (q.1 - s) * φ.normed volume (q.2 0 - y)) * Ft (s, y) =
        φ.normed volume (q.2 0 - y) *
          ∫ s : ℝ, φ.normed volume (q.1 - s) * Ft (s, y) := by
      rw [← integral_const_mul]; congr 1; ext s; ring
    rw [hpullL, hpullR]; congr 1
    -- Apply hibp_scaled to ψ(s) = φ.normed (q.1 - s) * cutoff1d 0 l ε s!
    let ψ : ℝ → ℝ := fun s => φ.normed volume (q.1 - s) * cutoff1d 0 l ε s
    have hψ_cd1 : ContDiff ℝ (1 : WithTop ℕ∞) ψ :=
      (hφ_cd1.comp (contDiff_const.sub contDiff_id)).mul
        ((contDiff_cutoff1d 0 l ε).of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp))
    have hψ_deriv : ∀ s : ℝ, deriv ψ s =
        -deriv (φ.normed volume) (q.1 - s) * cutoff1d 0 l ε s +
        φ.normed volume (q.1 - s) * deriv (cutoff1d 0 l ε) s := fun s => by
      have h1 : HasDerivAt (fun r => φ.normed volume (q.1 - r)) (-deriv (φ.normed volume) (q.1 - s)) s := by
        have ha : HasDerivAt (fun r => q.1 - r) (-1) s := by simpa using (hasDerivAt_id s).const_sub q.1
        simpa [Function.comp_def] using ((hφ_cd1.differentiable one_ne_zero _).hasDerivAt).comp s ha
      have h2 : HasDerivAt (cutoff1d 0 l ε) (deriv (cutoff1d 0 l ε) s) s :=
        (((contDiff_cutoff1d 0 l ε).of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).differentiable
          one_ne_zero s).hasDerivAt
      exact (h1.mul h2).deriv
    have hibp := hibp_scaled ψ hψ_cd1 (p.1 : ℝ) (y / h - (p.2 : ℝ)) hy_ne
    simp_rw [hψ_deriv] at hibp
    have hiA : Integrable (fun s : ℝ =>
        (-deriv (φ.normed volume) (q.1 - s) * cutoff1d 0 l ε s) * hat0 (s / h - (p.1 : ℝ)) (y / h - (p.2 : ℝ))) :=
      (((hφ_cd1.continuous_deriv le_rfl).comp (continuous_const.sub continuous_id)).neg.mul
        (contDiff_cutoff1d 0 l ε).continuous |>.mul
        (hat0_continuous.comp (((continuous_id.div_const h).sub continuous_const).prodMk continuous_const))).integrable_of_hasCompactSupport
        ((hasCompactSupport_cutoff1d hε).mul_left.mul_right)
    have hiB : Integrable (fun s : ℝ =>
        (φ.normed volume (q.1 - s) * deriv (cutoff1d 0 l ε) s) * hat0 (s / h - (p.1 : ℝ)) (y / h - (p.2 : ℝ))) :=
      (((φ.continuous_normed (μ := volume)).comp (continuous_const.sub continuous_id)).mul
        (((contDiff_cutoff1d 0 l ε).of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).continuous_deriv le_rfl) |>.mul
        (hat0_continuous.comp (((continuous_id.div_const h).sub continuous_const).prodMk continuous_const))).integrable_of_hasCompactSupport
        (((hasCompactSupport_cutoff1d hε).deriv).mul_left.mul_right)
    have hiC : Integrable (fun s : ℝ =>
        ψ s * (h⁻¹ * hat0Dt (s / h - (p.1 : ℝ)) (y / h - (p.2 : ℝ)))) := by
      have hmeas_dt1 : Measurable (fun s : ℝ => hat0Dt (s / h - (p.1 : ℝ)) (y / h - (p.2 : ℝ))) :=
        measurable_hat0Dt.comp (((measurable_id.div_const h).sub measurable_const).prodMk measurable_const)
      have hψ_int : Integrable (fun s => |ψ s| * h⁻¹) :=
        ((hψ_cd1.continuous.abs.integrable_of_hasCompactSupport
          (((hasCompactSupport_cutoff1d hε).mul_left).comp_left abs_zero)).mul_const h⁻¹)
      refine hψ_int.mono' (hψ_cd1.continuous.aestronglyMeasurable.mul (measurable_const.mul hmeas_dt1).aestronglyMeasurable)
        (Eventually.of_forall fun s => ?_)
      rw [Real.norm_eq_abs, abs_mul (ψ s), abs_mul h⁻¹, abs_of_pos (inv_pos.mpr hh)]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (inv_nonneg.mpr hh.le) (hat0Dt_abs_le_one _ _)) (abs_nonneg _)
    have hsplit_lhs : ∫ s : ℝ,
        (-deriv (φ.normed volume) (q.1 - s) * cutoff1d 0 l ε s + φ.normed volume (q.1 - s) * deriv (cutoff1d 0 l ε) s) *
          hat0 (s / h - (p.1 : ℝ)) (y / h - (p.2 : ℝ)) =
        -(∫ s : ℝ, (deriv (φ.normed volume) (q.1 - s) * cutoff1d 0 l ε s) * hat0 (s / h - (p.1 : ℝ)) (y / h - (p.2 : ℝ))) +
        (∫ s : ℝ, (φ.normed volume (q.1 - s) * deriv (cutoff1d 0 l ε) s) * hat0 (s / h - (p.1 : ℝ)) (y / h - (p.2 : ℝ))) := by
      have hrew : (fun s : ℝ =>
          (-deriv (φ.normed volume) (q.1 - s) * cutoff1d 0 l ε s + φ.normed volume (q.1 - s) * deriv (cutoff1d 0 l ε) s) *
            hat0 (s / h - (p.1 : ℝ)) (y / h - (p.2 : ℝ))) =
          fun s => (-deriv (φ.normed volume) (q.1 - s) * cutoff1d 0 l ε s) * hat0 (s / h - (p.1 : ℝ)) (y / h - (p.2 : ℝ)) +
            (φ.normed volume (q.1 - s) * deriv (cutoff1d 0 l ε) s) * hat0 (s / h - (p.1 : ℝ)) (y / h - (p.2 : ℝ)) := by
        ext s; ring
      rw [hrew, integral_add hiA hiB]
      congr 1
      rw [← integral_neg]; congr 1; ext s; ring
    rw [hsplit_lhs] at hibp
    have hsplit_rhs : ∫ s : ℝ, φ.normed volume (q.1 - s) * Ft (s, y) =
        (∫ s : ℝ, (φ.normed volume (q.1 - s) * deriv (cutoff1d 0 l ε) s) * hat0 (s / h - (p.1 : ℝ)) (y / h - (p.2 : ℝ))) +
        (∫ s : ℝ, ψ s * (h⁻¹ * hat0Dt (s / h - (p.1 : ℝ)) (y / h - (p.2 : ℝ)))) := by
      have hrew : (fun s : ℝ => φ.normed volume (q.1 - s) * Ft (s, y)) =
          fun s => (φ.normed volume (q.1 - s) * deriv (cutoff1d 0 l ε) s) * hat0 (s / h - (p.1 : ℝ)) (y / h - (p.2 : ℝ)) +
            ψ s * (h⁻¹ * hat0Dt (s / h - (p.1 : ℝ)) (y / h - (p.2 : ℝ))) := by
        ext s; dsimp [Ft, ψ]; ring
      rw [hrew, integral_add hiB hiC]
    rw [hsplit_rhs]; linarith
  · intro q
    -- pdY 0 v q = deriv (fun y => (ρ ⋆ F) (q.1, y)) (q.2 0)
    have hpdY_eq : pdY 0 v q = deriv (fun y : ℝ => (ρ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] F) (q.1, y)) (q.2 0) := by
      have h1 := ((hv_cd.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).differentiable one_ne_zero q).hasFDerivAt
      have hline2 : HasDerivAt (fun y : ℝ => euc1MeasEquiv.symm y)
          (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) (q.2 0) := by
        have hlin : (fun y : ℝ => euc1MeasEquiv.symm y) = fun y : ℝ => y • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
          ext y i; have hi : i = 0 := Subsingleton.elim i 0; subst hi
          simp [euc1MeasEquiv_symm_apply, EuclideanSpace.single, Pi.single_apply]
        rw [hlin]
        simpa using (hasDerivAt_id (q.2 0)).smul_const (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
      have hline : HasDerivAt (fun y : ℝ => ((q.1, euc1MeasEquiv.symm y) : SlabPoint 1))
          (0, EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) (q.2 0) :=
        (hasDerivAt_const (q.2 0) q.1).prodMk hline2
      have hpt : (q.1, euc1MeasEquiv.symm (q.2 0)) = q := by
        ext
        · rfl
        · exact congrArg (fun x : Euc 1 => x _) (euc1_ext rfl)
      rw [← hpt] at h1
      have hcomp := h1.comp_hasDerivAt (q.2 0) hline
      have hcomp_deriv := hcomp.deriv
      rw [hpt] at hcomp_deriv
      exact hcomp_deriv.symm
    rw [hpdY_eq]
    obtain ⟨M_dφ, hMdφ⟩ : ∃ M ≥ 0, ∀ s : ℝ, |deriv (φ.normed volume) s| ≤ M := by
      obtain ⟨C, hC⟩ := (hφ_cd1.continuous_deriv le_rfl).bounded_above_of_compact_support
        ((φ.hasCompactSupport_normed (μ := volume)).deriv)
      exact ⟨max C 0, le_max_right _ _, fun s => (hC s).trans (le_max_left _ _)⟩
    obtain ⟨M_φ, hMφ⟩ : ∃ M ≥ 0, ∀ s : ℝ, |φ.normed volume s| ≤ M := by
      obtain ⟨C, hC⟩ := (φ.continuous_normed (μ := volume)).bounded_above_of_compact_support
        (φ.hasCompactSupport_normed (μ := volume))
      exact ⟨max C 0, le_max_right _ _, fun s => (hC s).trans (le_max_left _ _)⟩
    have hder_int :
        HasDerivAt (fun y : ℝ => ∫ z : ℝ × ℝ, (φ.normed volume (q.1 - z.1) * φ.normed volume (y - z.2)) * F z)
          (∫ z : ℝ × ℝ, (φ.normed volume (q.1 - z.1) * deriv (φ.normed volume) (q.2 0 - z.2)) * F z) (q.2 0) := by
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := fun y (z : ℝ × ℝ) => (φ.normed volume (q.1 - z.1) * φ.normed volume (y - z.2)) * F z)
        (F' := fun y (z : ℝ × ℝ) => (φ.normed volume (q.1 - z.1) * deriv (φ.normed volume) (y - z.2)) * F z)
        (bound := fun z : ℝ × ℝ => (M_φ * M_dφ) * |F z|)
        (Metric.ball_mem_nhds (q.2 0) one_pos) ?_ ?_ ?_ ?_ (hF_int.norm.const_mul _) ?_).2
      · exact Eventually.of_forall fun y =>
          ((((φ.continuous_normed (μ := volume)).comp (continuous_const.sub continuous_fst)).mul
            ((φ.continuous_normed (μ := volume)).comp (continuous_const.sub continuous_snd))).mul hF_cont).aestronglyMeasurable
      · refine (hF_int.norm.const_mul (M_φ * M_φ)).mono'
          (((((φ.continuous_normed (μ := volume)).comp (continuous_const.sub continuous_fst)).mul
            ((φ.continuous_normed (μ := volume)).comp (continuous_const.sub continuous_snd))).mul hF_cont).aestronglyMeasurable)
          (Eventually.of_forall fun z => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_right (mul_le_mul (hMφ.2 _) (hMφ.2 _) (abs_nonneg _) hMφ.1) (abs_nonneg _)
      · exact ((((φ.continuous_normed (μ := volume)).comp (continuous_const.sub continuous_fst)).mul
          ((hφ_cd1.continuous_deriv le_rfl).comp (continuous_const.sub continuous_snd))).mul hF_cont).aestronglyMeasurable
      · refine Eventually.of_forall fun z y _ => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_right (mul_le_mul (hMφ.2 _) (hMdφ.2 _) (abs_nonneg _) hMφ.1) (abs_nonneg _)
      · refine Eventually.of_forall fun z y _ => ?_
        have h1 : HasDerivAt (fun r => φ.normed volume (r - z.2)) (deriv (φ.normed volume) (y - z.2)) y := by
          have ha : HasDerivAt (fun r => r - z.2) 1 y := (hasDerivAt_id y).sub_const z.2
          simpa [Function.comp_def] using ((hφ_cd1.differentiable one_ne_zero _).hasDerivAt).comp y ha
        exact (h1.const_mul _).mul_const _
    have hconv_apply : (fun y : ℝ => (ρ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] F) (q.1, y)) =
        fun y => ∫ z : ℝ × ℝ, (φ.normed volume (q.1 - z.1) * φ.normed volume (y - z.2)) * F z := by
      ext y; exact prod_conv_eq ρ F (q.1, y)
    rw [hconv_apply, hder_int.deriv]
    have hint_L : Integrable (fun z : ℝ × ℝ =>
        (φ.normed volume (q.1 - z.1) * deriv (φ.normed volume) (q.2 0 - z.2)) * F z) :=
      (hF_int.norm.const_mul (M_φ * M_dφ)).mono'
        (((((φ.continuous_normed (μ := volume)).comp (continuous_const.sub continuous_fst)).mul
          ((hφ_cd1.continuous_deriv le_rfl).comp (continuous_const.sub continuous_snd))).mul hF_cont).aestronglyMeasurable)
        (Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_right (mul_le_mul (hMφ.2 _) (hMdφ.2 _) (abs_nonneg _) hMφ.1) (abs_nonneg _))
    have hFy_int : Integrable Fy := by
      have hmeas_hat0Dt : Measurable (fun w : ℝ × ℝ => hat0Dt w.1 w.2) := measurable_hat0Dt
      have hFy_meas : Measurable Fy :=
        ((contDiff_cutoff1d 0 l ε).continuous.comp continuous_fst).measurable.mul
          (measurable_const.mul (hmeas_hat0Dt.comp
            (((measurable_snd.div_const h).sub measurable_const).prodMk
              ((measurable_fst.div_const h).sub measurable_const))))
      let B_hat : Set (ℝ × ℝ) := Set.Icc ((p.1 : ℝ) * h - h) ((p.1 : ℝ) * h + h) ×ˢ
        Set.Icc ((p.2 : ℝ) * h - h) ((p.2 : ℝ) * h + h)
      have hB_meas : MeasurableSet B_hat := measurableSet_Icc.prod measurableSet_Icc
      have hB_fin : volume B_hat < ⊤ := by
        rw [Measure.volume_eq_prod, Measure.prod_prod]
        exact ENNReal.mul_lt_top measure_Icc_lt_top measure_Icc_lt_top
      refine ((integrableOn_const (C := h⁻¹) hB_fin.ne).integrable_indicator hB_meas).mono' hFy_meas.aestronglyMeasurable
        (Eventually.of_forall fun z => ?_)
      by_cases hz : z ∈ B_hat
      · rw [Set.indicator_of_mem hz, Real.norm_eq_abs]
        dsimp only [Fy, hat0Dy]
        rw [abs_mul, abs_of_nonneg (cutoff1d_nonneg 0 l ε _), abs_mul, abs_of_pos (inv_pos.mpr hh)]
        calc cutoff1d 0 l ε z.1 * (h⁻¹ * |hat0Dt _ _|) ≤ 1 * (h⁻¹ * 1) :=
              mul_le_mul (cutoff1d_le_one 0 l ε _)
                (mul_le_mul_of_nonneg_left (hat0Dt_abs_le_one _ _) (inv_nonneg.mpr hh.le))
                (by positivity) zero_le_one
          _ = h⁻¹ := by ring
      · rw [Set.indicator_of_notMem hz, Real.norm_eq_abs]
        have hnot_hex : ¬ (|z.2 / h - (p.2 : ℝ)| ≤ 1 ∧ |z.1 / h - (p.1 : ℝ)| ≤ 1 ∧
            |(z.2 / h - (p.2 : ℝ)) + (z.1 / h - (p.1 : ℝ))| ≤ 1) := by
          intro hex; apply hz
          have h1 : |z.1 - (p.1 : ℝ) * h| ≤ h := by
            calc |z.1 - (p.1 : ℝ) * h| = |(z.1 / h - (p.1 : ℝ)) * h| := by congr 1; field_simp [hh.ne']
              _ = |z.1 / h - (p.1 : ℝ)| * h := by rw [abs_mul, abs_of_pos hh]
              _ ≤ 1 * h := mul_le_mul_of_nonneg_right hex.2.1 hh.le
              _ = h := one_mul h
          have h2 : |z.2 - (p.2 : ℝ) * h| ≤ h := by
            calc |z.2 - (p.2 : ℝ) * h| = |(z.2 / h - (p.2 : ℝ)) * h| := by congr 1; field_simp [hh.ne']
              _ = |z.2 / h - (p.2 : ℝ)| * h := by rw [abs_mul, abs_of_pos hh]
              _ ≤ 1 * h := mul_le_mul_of_nonneg_right hex.1 hh.le
              _ = h := one_mul h
          exact ⟨⟨by linarith [(abs_le.mp h1).1], by linarith [(abs_le.mp h1).2]⟩,
            ⟨by linarith [(abs_le.mp h2).1], by linarith [(abs_le.mp h2).2]⟩⟩
        simp [Fy, hat0Dy, hat0Dt_zero_of_not_hex hnot_hex]
    have hint_R : Integrable (fun z : ℝ × ℝ =>
        (φ.normed volume (q.1 - z.1) * φ.normed volume (q.2 0 - z.2)) * Fy z) :=
      (hFy_int.norm.const_mul (M_φ * M_φ)).mono'
        (((((φ.continuous_normed (μ := volume)).comp (continuous_const.sub continuous_fst)).mul
          ((φ.continuous_normed (μ := volume)).comp (continuous_const.sub continuous_snd))).aestronglyMeasurable).mul
          hFy_int.aestronglyMeasurable)
        (Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_right (mul_le_mul (hMφ.2 _) (hMφ.2 _) (abs_nonneg _) hMφ.1) (abs_nonneg _))
    rw [prod_conv_eq ρ Fy (slab1MeasEquiv q)]
    change ∫ z : ℝ × ℝ, _ = ∫ z : ℝ × ℝ, (φ.normed volume (q.1 - z.1) * φ.normed volume (q.2 0 - z.2)) * Fy z
    rw [Measure.volume_eq_prod, MeasureTheory.integral_prod _ hint_L,
      MeasureTheory.integral_prod _ hint_R]
    refine integral_congr_ae ?_
    have hae_s : ∀ᵐ s : ℝ ∂volume, s ≠ (p.1 : ℝ) * h := by
      rw [ae_iff]; simpa using Real.volume_singleton (x := (p.1 : ℝ) * h)
    filter_upwards [hae_s] with s hs
    have hs_ne : s / h - (p.1 : ℝ) ≠ 0 := by
      intro h0; apply hs
      exact (div_eq_iff hh.ne').mp (sub_eq_zero.mp h0)
    have hpullL : ∫ z : ℝ, (φ.normed volume (q.1 - s) * deriv (φ.normed volume) (q.2 0 - z)) * F (s, z) =
        (φ.normed volume (q.1 - s) * cutoff1d 0 l ε s) *
          ∫ z : ℝ, deriv (φ.normed volume) (q.2 0 - z) * hat0 (z / h - (p.2 : ℝ)) (s / h - (p.1 : ℝ)) := by
      rw [← integral_const_mul]; congr 1; ext z; dsimp [F]; rw [hat0_symm]; ring
    have hpullR : ∫ z : ℝ, (φ.normed volume (q.1 - s) * φ.normed volume (q.2 0 - z)) * Fy (s, z) =
        (φ.normed volume (q.1 - s) * cutoff1d 0 l ε s) *
          ∫ z : ℝ, φ.normed volume (q.2 0 - z) * (h⁻¹ * hat0Dt (z / h - (p.2 : ℝ)) (s / h - (p.1 : ℝ))) := by
      rw [← integral_const_mul]; congr 1; ext z; dsimp [Fy, hat0Dy]; ring
    rw [hpullL, hpullR]; congr 1
    let ψ : ℝ → ℝ := fun z => φ.normed volume (q.2 0 - z)
    have hψ_cd1 : ContDiff ℝ (1 : WithTop ℕ∞) ψ := hφ_cd1.comp (contDiff_const.sub contDiff_id)
    have hψ_deriv : ∀ z : ℝ, deriv ψ z = -deriv (φ.normed volume) (q.2 0 - z) := fun z => by
      have ha : HasDerivAt (fun r => q.2 0 - r) (-1) z := by simpa using (hasDerivAt_id z).const_sub (q.2 0)
      simpa [Function.comp_def] using (((hφ_cd1.differentiable one_ne_zero _).hasDerivAt).comp z ha).deriv
    have hibp := hibp_scaled ψ hψ_cd1 (p.2 : ℝ) (s / h - (p.1 : ℝ)) hs_ne
    simp_rw [hψ_deriv, neg_mul, integral_neg] at hibp
    linarith

/-- Step 1 of `exists_hatNode_H10`: vertical smooth cutoff `cutoff1d 0 l ε * hatNode h p`
approximates `hatNode h p` and its weak derivatives in `L²` to within `η / 4`. -/
lemma hatNode_cutoff_approx {l : ℝ} (hl : 0 < l) {m : ℕ} (hm : 3 ≤ m)
    {p : GridVertex} (hp1 : 1 ≤ p.1) (hp2 : p.1 ≤ m - 1) {η : ℝ} (hη : 0 < η) :
    let h : ℝ := l / (m : ℝ)
    ∃ ε : ℝ, 0 < ε ∧ ε < min (l / 8) 1 ∧
      (∫ q : SlabPoint 1, (cutoff1d 0 l ε q.1 * hatNode h p q - hatNode h p q) ^ 2) < η / 4 ∧
      (∫ q : SlabPoint 1, (deriv (cutoff1d 0 l ε) q.1 * hatNode h p q +
        cutoff1d 0 l ε q.1 * hatNodeDt h p q - hatNodeDt h p q) ^ 2) < η / 4 ∧
      (∫ q : SlabPoint 1, (cutoff1d 0 l ε q.1 * hatNodeDy h p q - hatNodeDy h p q) ^ 2) < η / 4 := by
  set h : ℝ := l / (m : ℝ)
  have hh : 0 < h := by dsimp [h]; positivity
  obtain ⟨M_st, hMst_pos, hMst⟩ := exists_bound_deriv_smoothTransition
  let ψ_cut (ε : ℝ) (q : SlabPoint 1) : ℝ := cutoff1d 0 l ε q.1 * hatNode h p q
  let ψ_dt (ε : ℝ) (q : SlabPoint 1) : ℝ :=
    deriv (cutoff1d 0 l ε) q.1 * hatNode h p q + cutoff1d 0 l ε q.1 * hatNodeDt h p q
  let ψ_dy (ε : ℝ) (q : SlabPoint 1) : ℝ := cutoff1d 0 l ε q.1 * hatNodeDy h p q
  set C_cut : ℝ := (1 + (4 * M_st / h + h⁻¹) ^ 2 + h⁻¹ ^ 2) * (8 * h + 1) + 1
  have hCcut_pos : 0 < C_cut := by positivity
  set ε : ℝ := min (min (l / 16) (1 / 2)) (η / (8 * C_cut))
  have hε_pos : 0 < ε := lt_min (lt_min (by positivity) (by norm_num)) (by positivity)
  have hε_lt : ε < min (l / 8) 1 := lt_min
    (lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by linarith))
    (lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (by norm_num))
  have hε_l4 : 2 * ε < l / 2 := by
    have : ε ≤ l / 16 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hderiv_cut : ∀ t : ℝ, |deriv (cutoff1d 0 l ε) t| ≤ 2 * M_st / ε := by
    intro t
    have hst_cd1 : ContDiff ℝ (1 : WithTop ℕ∞) Real.smoothTransition :=
      Real.smoothTransition.contDiff (n := (1 : ℕ∞))
    have h1 : HasDerivAt (fun s => Real.smoothTransition ((s - 0) / ε - 1))
        (deriv Real.smoothTransition ((t - 0) / ε - 1) * ε⁻¹) t := by
      have ha : HasDerivAt (fun s => (s - 0) / ε - 1) (1 / ε) t :=
        (((hasDerivAt_id t).sub_const 0).div_const ε).sub_const 1
      have hb := (hst_cd1.differentiable one_ne_zero ((t - 0) / ε - 1)).hasDerivAt
      simpa [one_div, Function.comp_def] using hb.comp t ha
    have h2 : HasDerivAt (fun s => Real.smoothTransition ((l - s) / ε - 1))
        (deriv Real.smoothTransition ((l - t) / ε - 1) * (-ε⁻¹)) t := by
      have ha : HasDerivAt (fun s => (l - s) / ε - 1) (-1 / ε) t := by
        have := (((hasDerivAt_const t l).sub (hasDerivAt_id t)).div_const ε).sub_const 1
        simpa using this
      have hb := (hst_cd1.differentiable one_ne_zero ((l - t) / ε - 1)).hasDerivAt
      simpa [neg_div, one_div, Function.comp_def] using hb.comp t ha
    have hm : HasDerivAt (cutoff1d 0 l ε)
        (deriv Real.smoothTransition ((t - 0) / ε - 1) * ε⁻¹ * Real.smoothTransition ((l - t) / ε - 1) +
         Real.smoothTransition ((t - 0) / ε - 1) * (deriv Real.smoothTransition ((l - t) / ε - 1) * -ε⁻¹)) t :=
      h1.mul h2
    rw [hm.deriv]
    have hb1 := Real.smoothTransition.nonneg ((t - 0) / ε - 1)
    have hb2 := Real.smoothTransition.le_one ((t - 0) / ε - 1)
    have hb3 := Real.smoothTransition.nonneg ((l - t) / ε - 1)
    have hb4 := Real.smoothTransition.le_one ((l - t) / ε - 1)
    calc |deriv Real.smoothTransition ((t - 0) / ε - 1) * ε⁻¹ * Real.smoothTransition ((l - t) / ε - 1) +
          Real.smoothTransition ((t - 0) / ε - 1) * (deriv Real.smoothTransition ((l - t) / ε - 1) * -ε⁻¹)|
        ≤ |deriv Real.smoothTransition ((t - 0) / ε - 1) * ε⁻¹ * Real.smoothTransition ((l - t) / ε - 1)| +
          |Real.smoothTransition ((t - 0) / ε - 1) * (deriv Real.smoothTransition ((l - t) / ε - 1) * -ε⁻¹)| :=
          abs_add_le _ _
      _ ≤ M_st * ε⁻¹ * 1 + 1 * (M_st * ε⁻¹) := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hε_pos),
            abs_of_nonneg hb1, abs_of_nonneg hb3]
          refine add_le_add
            (mul_le_mul (mul_le_mul_of_nonneg_right (hMst _) (inv_nonneg.mpr hε_pos.le)) hb4 hb3 (by positivity))
            (mul_le_mul hb2 (mul_le_mul_of_nonneg_right (hMst _) (inv_nonneg.mpr hε_pos.le)) (by positivity) zero_le_one)
      _ = 2 * M_st / ε := by rw [div_eq_mul_inv]; ring
  let S_bdry : Set (SlabPoint 1) :=
    (Set.Icc 0 (2 * ε) ∪ Set.Icc (l - 2 * ε) l) ×ˢ
      {y : Euc 1 | y 0 ∈ Set.Icc ((p.2 : ℝ) * h - h) ((p.2 : ℝ) * h + h)}
  have hSbdry_meas : MeasurableSet S_bdry :=
    (measurableSet_Icc.union measurableSet_Icc).prod
      (measurableSet_Icc.preimage (PiLp.continuous_apply 2 _ 0).measurable)
  have hSbdry_vol : (volume S_bdry).toReal ≤ 8 * ε * h := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    have hvol_y : volume {y : Euc 1 | y 0 ∈ Set.Icc ((p.2 : ℝ) * h - h) ((p.2 : ℝ) * h + h)} =
        ENNReal.ofReal (2 * h) := by
      have hpre : {y : Euc 1 | y 0 ∈ Set.Icc ((p.2 : ℝ) * h - h) ((p.2 : ℝ) * h + h)} =
          euc1MeasEquiv ⁻¹' Set.Icc ((p.2 : ℝ) * h - h) ((p.2 : ℝ) * h + h) := rfl
      rw [hpre, volume_preserving_euc1MeasEquiv.measure_preimage measurableSet_Icc.nullMeasurableSet,
        Real.volume_Icc]
      congr 1; ring
    have hvol_t : volume (Set.Icc 0 (2 * ε) ∪ Set.Icc (l - 2 * ε) l) ≤ ENNReal.ofReal (4 * ε) := by
      calc volume (Set.Icc 0 (2 * ε) ∪ Set.Icc (l - 2 * ε) l)
          ≤ volume (Set.Icc 0 (2 * ε)) + volume (Set.Icc (l - 2 * ε) l) := measure_union_le _ _
        _ = ENNReal.ofReal (2 * ε) + ENNReal.ofReal (2 * ε) := by
            rw [Real.volume_Icc, Real.volume_Icc, sub_zero, sub_sub_cancel]
        _ = ENNReal.ofReal (4 * ε) := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
    rw [hvol_y, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    have h1 : (volume (Set.Icc 0 (2 * ε) ∪ Set.Icc (l - 2 * ε) l)).toReal ≤ 4 * ε := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_t
      rwa [ENNReal.toReal_ofReal (by positivity)] at this
    nlinarith
  have hSbdry_fin : volume S_bdry < ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    have h1 : volume (Set.Icc 0 (2 * ε) ∪ Set.Icc (l - 2 * ε) l) < ⊤ :=
      lt_of_le_of_lt (measure_union_le _ _) (ENNReal.add_lt_top.mpr ⟨measure_Icc_lt_top, measure_Icc_lt_top⟩)
    have h2 : volume {y : Euc 1 | y 0 ∈ Set.Icc ((p.2 : ℝ) * h - h) ((p.2 : ℝ) * h + h)} < ⊤ := by
      have hpre : {y : Euc 1 | y 0 ∈ Set.Icc ((p.2 : ℝ) * h - h) ((p.2 : ℝ) * h + h)} =
          euc1MeasEquiv ⁻¹' Set.Icc ((p.2 : ℝ) * h - h) ((p.2 : ℝ) * h + h) := rfl
      rw [hpre, volume_preserving_euc1MeasEquiv.measure_preimage measurableSet_Icc.nullMeasurableSet]
      exact measure_Icc_lt_top
    exact ENNReal.mul_lt_top h1 h2
  have hvan_out : ∀ q : SlabPoint 1, q ∉ S_bdry →
      (ψ_cut ε q - hatNode h p q) ^ 2 = 0 ∧
      (ψ_dt ε q - hatNodeDt h p q) ^ 2 = 0 ∧
      (ψ_dy ε q - hatNodeDy h p q) ^ 2 = 0 := by
    intro q hq
    by_cases hmem : q ∈ nodeStar h p
    · have hq_t0 : 0 ≤ q.1 := by
        have h1 := (abs_le.mp hmem.1).1
        have hp1_r : (1 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hp1
        nlinarith
      have hq_tl : q.1 ≤ l := by
        have h1 := (abs_le.mp hmem.1).2
        have hp2_r : (p.1 : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (show p.1 + 1 ≤ m by omega)
        have hm_eq : (m : ℝ) * h = l := by dsimp [h]; field_simp [show (m : ℝ) ≠ 0 by positivity]
        nlinarith
      have hq_y : q.2 0 ∈ Set.Icc ((p.2 : ℝ) * h - h) ((p.2 : ℝ) * h + h) :=
        ⟨by linarith [(abs_le.mp hmem.2.1).1], by linarith [(abs_le.mp hmem.2.1).2]⟩
      have hq_mid : 2 * ε < q.1 ∧ q.1 < l - 2 * ε := by
        constructor
        · by_contra hle; push Not at hle; exact hq ⟨Or.inl ⟨hq_t0, hle⟩, hq_y⟩
        · by_contra hle; push Not at hle; exact hq ⟨Or.inr ⟨hle, hq_tl⟩, hq_y⟩
      have hcut1 : cutoff1d 0 l ε q.1 = 1 :=
        cutoff1d_eq_one_of_mem hε_pos (by linarith) (by linarith)
      have hderiv0 : deriv (cutoff1d 0 l ε) q.1 = 0 := by
        have hopen : IsOpen (Set.Ioo (2 * ε) (l - 2 * ε)) := isOpen_Ioo
        have hev : cutoff1d 0 l ε =ᶠ[𝓝 q.1] fun _ => (1 : ℝ) :=
          Filter.eventuallyEq_of_mem (hopen.mem_nhds hq_mid) fun s hs =>
            cutoff1d_eq_one_of_mem hε_pos (by linarith [hs.1]) (by linarith [hs.2])
        rw [hev.deriv_eq, deriv_const]
      simp [ψ_cut, ψ_dt, ψ_dy, hcut1, hderiv0]
    · simp [ψ_cut, ψ_dt, ψ_dy, hatNode_zero_outside hh p hmem,
        hatNodeDt_zero_outside hh p hmem, hatNodeDy_zero_outside hh p hmem]
  have hpt1 : ∀ q : SlabPoint 1, (ψ_cut ε q - hatNode h p q) ^ 2 ≤ S_bdry.indicator (fun _ => (1 : ℝ)) q := by
    intro q
    by_cases hq : q ∈ S_bdry
    · rw [Set.indicator_of_mem hq]
      have h1 := cutoff1d_nonneg 0 l ε q.1
      have h2 := cutoff1d_le_one 0 l ε q.1
      have h3 := hat0_nonneg (q.1 / h - (p.1 : ℝ)) (q.2 0 / h - (p.2 : ℝ))
      have h4 := hat0_le_one (q.1 / h - (p.1 : ℝ)) (q.2 0 / h - (p.2 : ℝ))
      dsimp only [ψ_cut, hatNode]
      have habs : |(cutoff1d 0 l ε q.1 - 1) * hat0 (q.1 / h - (p.1 : ℝ)) (q.2 0 / h - (p.2 : ℝ))| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg h3]
        exact mul_le_one₀ (abs_le.mpr ⟨by linarith, by linarith⟩) h3 h4
      rw [show cutoff1d 0 l ε q.1 * hat0 (q.1 / h - (p.1 : ℝ)) (q.2 0 / h - (p.2 : ℝ)) -
          hat0 (q.1 / h - (p.1 : ℝ)) (q.2 0 / h - (p.2 : ℝ)) =
          (cutoff1d 0 l ε q.1 - 1) * hat0 (q.1 / h - (p.1 : ℝ)) (q.2 0 / h - (p.2 : ℝ)) by ring, ← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) habs
    · rw [Set.indicator_of_notMem hq, (hvan_out q hq).1]
  have hpt2 : ∀ q : SlabPoint 1,
      (ψ_dt ε q - hatNodeDt h p q) ^ 2 ≤ S_bdry.indicator (fun _ => (4 * M_st / h + h⁻¹) ^ 2) q := by
    intro q
    by_cases hq : q ∈ S_bdry
    · rw [Set.indicator_of_mem hq]
      have hq_t0 : 0 ≤ q.1 := by rcases hq.1 with h1 | h2; exact h1.1; linarith [h2.1, hε_l4]
      have hq_tl : q.1 ≤ l := by rcases hq.1 with h1 | h2; linarith [h1.2, hε_l4]; exact h2.2
      have hhat_bd : hatNode h p q ≤ 2 * ε / h := by
        rcases hq.1 with h1 | h2
        · exact (hatNode_le_bdry_dist hl hm hp1 hp2 q hq_t0 hq_tl).1.trans
            (div_le_div_of_nonneg_right h1.2 hh.le)
        · exact (hatNode_le_bdry_dist hl hm hp1 hp2 q hq_t0 hq_tl).2.trans
            (div_le_div_of_nonneg_right (by linarith [h2.1]) hh.le)
      have hterm1 : |deriv (cutoff1d 0 l ε) q.1 * hatNode h p q| ≤ 4 * M_st / h := by
        rw [abs_mul]; dsimp only [hatNode] at hhat_bd ⊢
        rw [abs_of_nonneg (hat0_nonneg _ _)]
        calc |deriv (cutoff1d 0 l ε) q.1| * hat0 _ _
            ≤ (2 * M_st / ε) * (2 * ε / h) :=
              mul_le_mul (hderiv_cut q.1) hhat_bd (hat0_nonneg _ _) (by positivity)
          _ = 4 * M_st / h := by field_simp [hε_pos.ne', hh.ne']; ring
      have hterm2 : |(cutoff1d 0 l ε q.1 - 1) * hatNodeDt h p q| ≤ h⁻¹ := by
        rw [abs_mul, hatNodeDt, abs_mul, abs_of_pos (inv_pos.mpr hh)]
        have hc_abs : |cutoff1d 0 l ε q.1 - 1| ≤ 1 :=
          abs_le.mpr ⟨by linarith [cutoff1d_nonneg 0 l ε q.1], by linarith [cutoff1d_le_one 0 l ε q.1]⟩
        calc |cutoff1d 0 l ε q.1 - 1| * (h⁻¹ * |hat0Dt _ _|)
            ≤ 1 * (h⁻¹ * 1) := mul_le_mul hc_abs
              (mul_le_mul_of_nonneg_left (hat0Dt_abs_le_one _ _) (inv_nonneg.mpr hh.le))
              (by positivity) zero_le_one
          _ = h⁻¹ := by ring
      have halg : ψ_dt ε q - hatNodeDt h p q =
          deriv (cutoff1d 0 l ε) q.1 * hatNode h p q + (cutoff1d 0 l ε q.1 - 1) * hatNodeDt h p q := by
        dsimp [ψ_dt]; ring
      rw [halg, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_add_le _ _).trans (add_le_add hterm1 hterm2)) 2
    · rw [Set.indicator_of_notMem hq, (hvan_out q hq).2.1]
  have hpt3 : ∀ q : SlabPoint 1,
      (ψ_dy ε q - hatNodeDy h p q) ^ 2 ≤ S_bdry.indicator (fun _ => h⁻¹ ^ 2) q := by
    intro q
    by_cases hq : q ∈ S_bdry
    · rw [Set.indicator_of_mem hq]
      have halg : ψ_dy ε q - hatNodeDy h p q = (cutoff1d 0 l ε q.1 - 1) * hatNodeDy h p q := by
        dsimp [ψ_dy]; ring
      rw [halg, ← sq_abs, abs_mul, hatNodeDy, hat0Dy, abs_mul, abs_of_pos (inv_pos.mpr hh)]
      have hc_abs : |cutoff1d 0 l ε q.1 - 1| ≤ 1 :=
        abs_le.mpr ⟨by linarith [cutoff1d_nonneg 0 l ε q.1], by linarith [cutoff1d_le_one 0 l ε q.1]⟩
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      calc |cutoff1d 0 l ε q.1 - 1| * (h⁻¹ * |hat0Dt _ _|)
          ≤ 1 * (h⁻¹ * 1) := mul_le_mul hc_abs
            (mul_le_mul_of_nonneg_left (hat0Dt_abs_le_one _ _) (inv_nonneg.mpr hh.le))
            (by positivity) zero_le_one
        _ = h⁻¹ := by ring
    · rw [Set.indicator_of_notMem hq, (hvan_out q hq).2.2]
  have hmeas_dt : Measurable (hatNodeDt h p) := measurable_hatNodeDt h p
  have hmeas_dy : Measurable (hatNodeDy h p) := measurable_hatNodeDy h p
  have hmeas_cut : Continuous (fun q : SlabPoint 1 => cutoff1d 0 l ε q.1) :=
    (contDiff_cutoff1d 0 l ε).continuous.comp continuous_fst
  have hmeas_dcut : Continuous (fun q : SlabPoint 1 => deriv (cutoff1d 0 l ε) q.1) :=
    ((contDiff_cutoff1d 0 l ε).of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).continuous_deriv le_rfl |>.comp continuous_fst
  have hcont_hat : Continuous (hatNode h p) := continuous_hatNode h p
  have hint_ind : ∀ C : ℝ, Integrable (S_bdry.indicator (fun _ : SlabPoint 1 => C)) := fun C =>
    (integrableOn_const hSbdry_fin.ne).integrable_indicator hSbdry_meas
  have hI1 : ∫ q : SlabPoint 1, (ψ_cut ε q - hatNode h p q) ^ 2 < η / 4 := by
    have hint : Integrable (fun q : SlabPoint 1 => (ψ_cut ε q - hatNode h p q) ^ 2) :=
      (hint_ind 1).mono' (((hmeas_cut.mul hcont_hat).sub hcont_hat).pow 2).aestronglyMeasurable
        (Eventually.of_forall fun q => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact (hpt1 q).trans (by by_cases hq : q ∈ S_bdry <;> simp [hq]))
    calc ∫ q : SlabPoint 1, (ψ_cut ε q - hatNode h p q) ^ 2
        ≤ ∫ q : SlabPoint 1, S_bdry.indicator (fun _ => (1 : ℝ)) q := integral_mono hint (hint_ind 1) hpt1
      _ = (volume S_bdry).toReal * 1 := by rw [integral_indicator_const _ hSbdry_meas, smul_eq_mul, Measure.real]
      _ ≤ 8 * ε * h := by linarith [hSbdry_vol]
      _ ≤ C_cut * ε := by
          have h1 : 8 * h ≤ C_cut := by dsimp [C_cut]; nlinarith [sq_nonneg (4 * M_st / h + h⁻¹), sq_nonneg (h⁻¹)]
          nlinarith
      _ ≤ η / 8 := by
          have hε_le : ε ≤ η / (8 * C_cut) := min_le_right _ _
          have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * C_cut)).mp hε_le
          linarith
      _ < η / 4 := by linarith
  have hI2 : ∫ q : SlabPoint 1, (ψ_dt ε q - hatNodeDt h p q) ^ 2 < η / 4 := by
    have hint : Integrable (fun q : SlabPoint 1 => (ψ_dt ε q - hatNodeDt h p q) ^ 2) :=
      (hint_ind ((4 * M_st / h + h⁻¹) ^ 2)).mono'
        ((((hmeas_dcut.mul hcont_hat).aestronglyMeasurable.add
          (hmeas_cut.aestronglyMeasurable.mul hmeas_dt.aestronglyMeasurable)).sub
          hmeas_dt.aestronglyMeasurable).pow 2)
        (Eventually.of_forall fun q => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact (hpt2 q).trans (by by_cases hq : q ∈ S_bdry <;> simp [hq, abs_of_nonneg (sq_nonneg (_ : ℝ))]))
    calc ∫ q : SlabPoint 1, (ψ_dt ε q - hatNodeDt h p q) ^ 2
        ≤ ∫ q : SlabPoint 1, S_bdry.indicator (fun _ => (4 * M_st / h + h⁻¹) ^ 2) q :=
          integral_mono hint (hint_ind _) hpt2
      _ = (volume S_bdry).toReal * (4 * M_st / h + h⁻¹) ^ 2 := by
          rw [integral_indicator_const _ hSbdry_meas, smul_eq_mul, Measure.real]
      _ ≤ (8 * ε * h) * (4 * M_st / h + h⁻¹) ^ 2 :=
          mul_le_mul_of_nonneg_right hSbdry_vol (sq_nonneg _)
      _ ≤ C_cut * ε := by
          have h1 : 8 * h * (4 * M_st / h + h⁻¹) ^ 2 ≤ C_cut := by
            dsimp [C_cut]; nlinarith [sq_nonneg (4 * M_st / h + h⁻¹), sq_nonneg (h⁻¹)]
          nlinarith
      _ ≤ η / 8 := by
          have hε_le : ε ≤ η / (8 * C_cut) := min_le_right _ _
          have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * C_cut)).mp hε_le
          linarith
      _ < η / 4 := by linarith
  have hI3 : ∫ q : SlabPoint 1, (ψ_dy ε q - hatNodeDy h p q) ^ 2 < η / 4 := by
    have hint : Integrable (fun q : SlabPoint 1 => (ψ_dy ε q - hatNodeDy h p q) ^ 2) :=
      (hint_ind (h⁻¹ ^ 2)).mono'
        (((hmeas_cut.aestronglyMeasurable.mul hmeas_dy.aestronglyMeasurable).sub
          hmeas_dy.aestronglyMeasurable).pow 2)
        (Eventually.of_forall fun q => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact (hpt3 q).trans (by by_cases hq : q ∈ S_bdry <;> simp [hq, abs_of_nonneg (sq_nonneg (_ : ℝ))]))
    calc ∫ q : SlabPoint 1, (ψ_dy ε q - hatNodeDy h p q) ^ 2
        ≤ ∫ q : SlabPoint 1, S_bdry.indicator (fun _ => h⁻¹ ^ 2) q :=
          integral_mono hint (hint_ind _) hpt3
      _ = (volume S_bdry).toReal * h⁻¹ ^ 2 := by
          rw [integral_indicator_const _ hSbdry_meas, smul_eq_mul, Measure.real]
      _ ≤ (8 * ε * h) * h⁻¹ ^ 2 := mul_le_mul_of_nonneg_right hSbdry_vol (sq_nonneg _)
      _ ≤ C_cut * ε := by
          have h1 : 8 * h * h⁻¹ ^ 2 ≤ C_cut := by
            dsimp [C_cut]; nlinarith [sq_nonneg (4 * M_st / h + h⁻¹), sq_nonneg (h⁻¹)]
          nlinarith
      _ ≤ η / 8 := by
          have hε_le : ε ≤ η / (8 * C_cut) := min_le_right _ _
          have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * C_cut)).mp hε_le
          linarith
      _ < η / 4 := by linarith
  exact ⟨ε, hε_pos, hε_lt, hI1, hI2, hI3⟩

/-- Step 2 of `exists_hatNode_H10`: smooth compactly supported approximation `v : SlabTestFn 1 (slabInterior l O)`
of `hatNode (l / m) p` to within `η` in `L²` for value and both partial derivatives. -/
lemma hatNode_mollify_step {l : ℝ} (hl : 0 < l) {m : ℕ} (hm : 3 ≤ m)
    {O : Set (SlabPoint 1)} (hO : IsOpen O)
    {p : GridVertex} (hp1 : 1 ≤ p.1) (hp2 : p.1 ≤ m - 1)
    (hstar : nodeStar (l / (m : ℝ)) p ⊆ O) {η : ℝ} (hη : 0 < η) :
    let h : ℝ := l / (m : ℝ)
    ∃ v : SlabTestFn 1 (slabInterior l O),
      (∫ q : SlabPoint 1, (v.toFun q - hatNode h p q) ^ 2) < η ∧
      (∫ q : SlabPoint 1, (pdT v.toFun q - hatNodeDt h p q) ^ 2) < η ∧
      (∫ q : SlabPoint 1, (pdY 0 v.toFun q - hatNodeDy h p q) ^ 2) < η := by
  set h : ℝ := l / (m : ℝ)
  have hh : 0 < h := by dsimp [h]; positivity
  have hstar_cpt : IsCompact (nodeStar h p) := nodeStar_isCompact hh p
  obtain ⟨rO, hrO_pos, hrO_sub⟩ : ∃ r > 0, ∀ q ∈ nodeStar h p, ∀ q' : SlabPoint 1,
      |q'.1 - q.1| < r → |q'.2 0 - q.2 0| < r → q' ∈ O := by
    by_cases hOc : Oᶜ.Nonempty
    · have hne : (nodeStar h p).Nonempty := ⟨((p.1 : ℝ) * h, euc1MeasEquiv.symm ((p.2 : ℝ) * h)), by
        simp [nodeStar, euc1MeasEquiv_symm_apply, hh.le]⟩
      obtain ⟨x, hxS, hxmin⟩ := hstar_cpt.exists_isMinOn hne (Metric.continuous_infDist_pt Oᶜ).continuousOn
      have hpos : 0 < Metric.infDist x Oᶜ :=
        (hO.isClosed_compl.notMem_iff_infDist_pos hOc).mp (fun h' => h' (hstar hxS))
      refine ⟨Metric.infDist x Oᶜ / 2, by positivity, fun q hq q' h1 h2 => ?_⟩
      by_contra hnot
      have hle : Metric.infDist x Oᶜ ≤ dist q q' :=
        (hxmin hq).trans (Metric.infDist_le_dist_of_mem hnot)
      have hdist : dist q q' < Metric.infDist x Oᶜ / 2 := by
        rw [Prod.dist_eq, max_lt_iff]
        refine ⟨by rwa [Real.dist_eq, abs_sub_comm], ?_⟩
        rw [dist_eq_norm, norm_euc1, PiLp.sub_apply, abs_sub_comm]; exact h2
      linarith
    · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hOc
      exact ⟨1, one_pos, fun _ _ q' _ _ => hOc ▸ Set.mem_univ q'⟩
  obtain ⟨ε, hε_pos, hε_lt, hcut1, hcut2, hcut3⟩ := hatNode_cutoff_approx hl hm hp1 hp2 hη
  let ψ_cut (q : SlabPoint 1) : ℝ := cutoff1d 0 l ε q.1 * hatNode h p q
  let ψ_dt (q : SlabPoint 1) : ℝ :=
    deriv (cutoff1d 0 l ε) q.1 * hatNode h p q + cutoff1d 0 l ε q.1 * hatNodeDt h p q
  let ψ_dy (q : SlabPoint 1) : ℝ := cutoff1d 0 l ε q.1 * hatNodeDy h p q
  set δ0 : ℝ := min (min (ε / 4) (rO / 4)) 1
  have hδ0_pos : 0 < δ0 := lt_min (lt_min (by positivity) (by positivity)) one_pos
  have hδ0_le : δ0 ≤ 1 := min_le_right _ _
  let φ (n : ℕ) : ContDiffBump (0 : ℝ) :=
    ⟨δ0 / (2 * ((n : ℝ) + 1)), δ0 / ((n : ℝ) + 1), by positivity, by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith⟩
  let F : ℝ × ℝ → ℝ := fun z => cutoff1d 0 l ε z.1 * hat0 (z.1 / h - (p.1 : ℝ)) (z.2 / h - (p.2 : ℝ))
  let Ft : ℝ × ℝ → ℝ := fun z =>
    deriv (cutoff1d 0 l ε) z.1 * hat0 (z.1 / h - (p.1 : ℝ)) (z.2 / h - (p.2 : ℝ)) +
    cutoff1d 0 l ε z.1 * (h⁻¹ * hat0Dt (z.1 / h - (p.1 : ℝ)) (z.2 / h - (p.2 : ℝ)))
  let Fy : ℝ × ℝ → ℝ := fun z =>
    cutoff1d 0 l ε z.1 * (h⁻¹ * hat0Dy (z.1 / h - (p.1 : ℝ)) (z.2 / h - (p.2 : ℝ)))
  set R_G : ℝ := max (|(p.1 : ℝ) * h| + h) (|(p.2 : ℝ) * h| + h) + 1
  have hRG_pos : 0 < R_G := by positivity
  have hhat_supp_RG : ∀ z : ℝ × ℝ, (|z.1| > R_G ∨ |z.2| > R_G) →
      hat0 (z.1 / h - (p.1 : ℝ)) (z.2 / h - (p.2 : ℝ)) = 0 ∧
      hat0Dt (z.1 / h - (p.1 : ℝ)) (z.2 / h - (p.2 : ℝ)) = 0 ∧
      hat0Dy (z.1 / h - (p.1 : ℝ)) (z.2 / h - (p.2 : ℝ)) = 0 := by
    intro z hz
    have hnot : ¬ (|z.1 / h - (p.1 : ℝ)| ≤ 1 ∧ |z.2 / h - (p.2 : ℝ)| ≤ 1 ∧
        |(z.1 / h - (p.1 : ℝ)) + (z.2 / h - (p.2 : ℝ))| ≤ 1) := by
      intro hex
      have h1 : |z.1 - (p.1 : ℝ) * h| ≤ h := by
        calc |z.1 - (p.1 : ℝ) * h| = |(z.1 / h - (p.1 : ℝ)) * h| := by congr 1; field_simp [hh.ne']
          _ = |z.1 / h - (p.1 : ℝ)| * h := by rw [abs_mul, abs_of_pos hh]
          _ ≤ 1 * h := mul_le_mul_of_nonneg_right hex.1 hh.le
          _ = h := one_mul h
      have h2 : |z.2 - (p.2 : ℝ) * h| ≤ h := by
        calc |z.2 - (p.2 : ℝ) * h| = |(z.2 / h - (p.2 : ℝ)) * h| := by congr 1; field_simp [hh.ne']
          _ = |z.2 / h - (p.2 : ℝ)| * h := by rw [abs_mul, abs_of_pos hh]
          _ ≤ 1 * h := mul_le_mul_of_nonneg_right hex.2.1 hh.le
          _ = h := one_mul h
      rcases hz with hz1 | hz2
      · have := abs_add_le (z.1 - (p.1 : ℝ) * h) ((p.1 : ℝ) * h); rw [sub_add_cancel] at this
        have hle : |(p.1 : ℝ) * h| + h < R_G := by dsimp [R_G]; linarith [le_max_left (|(p.1 : ℝ) * h| + h) (|(p.2 : ℝ) * h| + h)]
        linarith
      · have := abs_add_le (z.2 - (p.2 : ℝ) * h) ((p.2 : ℝ) * h); rw [sub_add_cancel] at this
        have hle : |(p.2 : ℝ) * h| + h < R_G := by dsimp [R_G]; linarith [le_max_right (|(p.1 : ℝ) * h| + h) (|(p.2 : ℝ) * h| + h)]
        linarith
    refine ⟨hat0_zero_of_not_hex hnot, hat0Dt_zero_of_not_hex hnot, ?_⟩
    unfold hat0Dy
    exact hat0Dt_zero_of_not_hex fun hex => hnot ⟨hex.2.1, hex.1, by rw [add_comm]; exact hex.2.2⟩
  have hF_cont : Continuous F :=
    ((contDiff_cutoff1d 0 l ε).continuous.comp continuous_fst).mul
      (hat0_continuous.comp (((continuous_fst.div_const h).sub continuous_const).prodMk
        ((continuous_snd.div_const h).sub continuous_const)))
  have hdt_ae_cont : ∀ᵐ z : ℝ × ℝ ∂volume,
      ContinuousAt (fun w : ℝ × ℝ => hat0Dt (w.1 / h - (p.1 : ℝ)) (w.2 / h - (p.2 : ℝ))) z :=
    (hat0Dt_continuousAt_ae_scaled hh (p.1 : ℝ) (p.2 : ℝ)).mono fun _ h => h.1
  have hdy_ae_cont : ∀ᵐ z : ℝ × ℝ ∂volume,
      ContinuousAt (fun w : ℝ × ℝ => hat0Dy (w.1 / h - (p.1 : ℝ)) (w.2 / h - (p.2 : ℝ))) z :=
    (hat0Dt_continuousAt_ae_scaled hh (p.1 : ℝ) (p.2 : ℝ)).mono fun _ h => h.2
  obtain ⟨M_dc, hMdc_nn, hMdc⟩ : ∃ M ≥ 0, ∀ t : ℝ, |deriv (cutoff1d 0 l ε) t| ≤ M := by
    obtain ⟨C, hC⟩ := (((contDiff_cutoff1d 0 l ε).of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).continuous_deriv le_rfl).bounded_above_of_compact_support
      (hasCompactSupport_cutoff1d hε_pos).deriv
    exact ⟨max C 0, le_max_right _ _, fun t => (hC t).trans (le_max_left _ _)⟩
  have hmeas_hat0Dt : Measurable (fun w : ℝ × ℝ => hat0Dt w.1 w.2) := measurable_hat0Dt
  have hlimF := tendsto_prod_mollify_L2 (G := F) hF_cont.aestronglyMeasurable zero_le_one
    (fun z => by
      dsimp [F]; rw [abs_mul, abs_of_nonneg (cutoff1d_nonneg 0 l ε _), abs_of_nonneg (hat0_nonneg _ _)]
      exact mul_le_one₀ (cutoff1d_le_one 0 l ε _) (hat0_nonneg _ _) (hat0_le_one _ _))
    hRG_pos (fun z hz => by dsimp [F]; rw [(hhat_supp_RG z hz).1, mul_zero])
    (Eventually.of_forall fun z => hF_cont.continuousAt) hδ0_pos hδ0_le
  have hlimFt := tendsto_prod_mollify_L2 (G := Ft)
    (by
      have hc1 : Continuous (fun z : ℝ × ℝ => deriv (cutoff1d 0 l ε) z.1 * hat0 (z.1 / h - (p.1 : ℝ)) (z.2 / h - (p.2 : ℝ))) :=
        (((contDiff_cutoff1d 0 l ε).of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).continuous_deriv le_rfl |>.comp continuous_fst).mul
          (hat0_continuous.comp (((continuous_fst.div_const h).sub continuous_const).prodMk
            ((continuous_snd.div_const h).sub continuous_const)))
      have hm2 : Measurable (fun z : ℝ × ℝ =>
          cutoff1d 0 l ε z.1 * (h⁻¹ * hat0Dt (z.1 / h - (p.1 : ℝ)) (z.2 / h - (p.2 : ℝ)))) :=
        ((contDiff_cutoff1d 0 l ε).continuous.comp continuous_fst).measurable.mul
          (measurable_const.mul (hmeas_hat0Dt.comp
            (((measurable_fst.div_const h).sub measurable_const).prodMk
              ((measurable_snd.div_const h).sub measurable_const))))
      exact hc1.aestronglyMeasurable.add hm2.aestronglyMeasurable)
    (by positivity : 0 ≤ M_dc + h⁻¹)
    (fun z => by
      dsimp [Ft]
      have h1 : |deriv (cutoff1d 0 l ε) z.1 * hat0 (z.1 / h - (p.1 : ℝ)) (z.2 / h - (p.2 : ℝ))| ≤ M_dc := by
        rw [abs_mul, abs_of_nonneg (hat0_nonneg _ _)]
        calc |deriv (cutoff1d 0 l ε) z.1| * hat0 _ _ ≤ M_dc * 1 :=
              mul_le_mul (hMdc _) (hat0_le_one _ _) (hat0_nonneg _ _) hMdc_nn
          _ = M_dc := mul_one _
      have h2 : |cutoff1d 0 l ε z.1 * (h⁻¹ * hat0Dt (z.1 / h - (p.1 : ℝ)) (z.2 / h - (p.2 : ℝ)))| ≤ h⁻¹ := by
        rw [abs_mul, abs_of_nonneg (cutoff1d_nonneg 0 l ε _), abs_mul, abs_of_pos (inv_pos.mpr hh)]
        calc cutoff1d 0 l ε z.1 * (h⁻¹ * |hat0Dt _ _|) ≤ 1 * (h⁻¹ * 1) :=
              mul_le_mul (cutoff1d_le_one 0 l ε _)
                (mul_le_mul_of_nonneg_left (hat0Dt_abs_le_one _ _) (inv_nonneg.mpr hh.le))
                (by positivity) zero_le_one
          _ = h⁻¹ := by ring
      exact (abs_add_le _ _).trans (add_le_add h1 h2))
    hRG_pos (fun z hz => by dsimp [Ft]; rw [(hhat_supp_RG z hz).1, (hhat_supp_RG z hz).2.1]; ring)
    (by
      filter_upwards [hdt_ae_cont] with z hz
      have hc1 : Continuous (fun w : ℝ × ℝ => deriv (cutoff1d 0 l ε) w.1 * hat0 (w.1 / h - (p.1 : ℝ)) (w.2 / h - (p.2 : ℝ))) :=
        (((contDiff_cutoff1d 0 l ε).of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).continuous_deriv le_rfl |>.comp continuous_fst).mul
          (hat0_continuous.comp (((continuous_fst.div_const h).sub continuous_const).prodMk
            ((continuous_snd.div_const h).sub continuous_const)))
      exact hc1.continuousAt.add (((contDiff_cutoff1d 0 l ε).continuous.comp continuous_fst).continuousAt.mul
        (continuousAt_const.mul hz)))
    hδ0_pos hδ0_le
  have hlimFy := tendsto_prod_mollify_L2 (G := Fy)
    ((((contDiff_cutoff1d 0 l ε).continuous.comp continuous_fst).measurable.mul
      (measurable_const.mul (hmeas_hat0Dt.comp
        (((measurable_snd.div_const h).sub measurable_const).prodMk
          ((measurable_fst.div_const h).sub measurable_const))))).aestronglyMeasurable)
    (inv_nonneg.mpr hh.le)
    (fun z => by
      dsimp [Fy, hat0Dy]
      rw [abs_mul, abs_of_nonneg (cutoff1d_nonneg 0 l ε _), abs_mul, abs_of_pos (inv_pos.mpr hh)]
      calc cutoff1d 0 l ε z.1 * (h⁻¹ * |hat0Dt _ _|) ≤ 1 * (h⁻¹ * 1) :=
            mul_le_mul (cutoff1d_le_one 0 l ε _)
              (mul_le_mul_of_nonneg_left (hat0Dt_abs_le_one _ _) (inv_nonneg.mpr hh.le))
              (by positivity) zero_le_one
        _ = h⁻¹ := by ring)
    hRG_pos (fun z hz => by dsimp [Fy]; rw [(hhat_supp_RG z hz).2.2]; ring)
    (by
      filter_upwards [hdy_ae_cont] with z hz
      exact ((contDiff_cutoff1d 0 l ε).continuous.comp continuous_fst).continuousAt.mul
        (continuousAt_const.mul hz))
    hδ0_pos hδ0_le
  obtain ⟨n₁, hn₁⟩ := Metric.tendsto_atTop.mp hlimF (η / 4) (by positivity)
  obtain ⟨n₂, hn₂⟩ := Metric.tendsto_atTop.mp hlimFt (η / 4) (by positivity)
  obtain ⟨n₃, hn₃⟩ := Metric.tendsto_atTop.mp hlimFy (η / 4) (by positivity)
  set n := max n₁ (max n₂ n₃)
  let ρn : ℝ × ℝ → ℝ := fun z => (φ n).normed volume z.1 * (φ n).normed volume z.2
  have hm1 : ∫ x : ℝ × ℝ, ((ρn ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] F) x - F x) ^ 2 < η / 4 := by
    have h1 := hn₁ n (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at h1
    convert h1 using 1; congr 1; ext x; rw [prod_conv_eq ρn F x]; rfl
  have hm2 : ∫ x : ℝ × ℝ, ((ρn ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] Ft) x - Ft x) ^ 2 < η / 4 := by
    have h1 := hn₂ n (le_trans (le_max_left _ _) (le_max_right _ _))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at h1
    convert h1 using 1; congr 1; ext x; rw [prod_conv_eq ρn Ft x]; rfl
  have hm3 : ∫ x : ℝ × ℝ, ((ρn ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] Fy) x - Fy x) ^ 2 < η / 4 := by
    have h1 := hn₃ n (le_trans (le_max_right _ _) (le_max_right _ _))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at h1
    convert h1 using 1; congr 1; ext x; rw [prod_conv_eq ρn Fy x]; rfl
  obtain ⟨hv_cd, hv_dt, hv_dy⟩ := prod_mollify_hatNode_cut_derivs hl hh hε_pos p (φ n)
  let vfun : SlabPoint 1 → ℝ := fun q => (ρn ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] F) (slab1MeasEquiv q)
  set δn : ℝ := δ0 / ((n : ℝ) + 1)
  have hδn_le : δn ≤ δ0 := div_le_self hδ0_pos.le (by linarith : (1 : ℝ) ≤ (n : ℝ) + 1)
  have hv_supp_box : Function.support vfun ⊆
      Set.Icc (ε / 2) (l - ε / 2) ×ˢ Metric.closedBall (euc1MeasEquiv.symm ((p.2 : ℝ) * h)) (h + 1) := by
    intro q hq
    by_contra hnot
    apply hq
    show (ρn ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] F) (slab1MeasEquiv q) = 0
    rw [prod_conv_eq ρn F (slab1MeasEquiv q)]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun z => ?_)
    dsimp only [ρn, slab1MeasEquiv, MeasurableEquiv.prodCongr, MeasurableEquiv.refl, euc1MeasEquiv]
    change ((φ n).normed volume (q.1 - z.1) * (φ n).normed volume (q.2 0 - z.2)) * F z = 0
    by_cases h1 : δn ≤ |q.1 - z.1|
    · have h0 : (φ n).normed volume (q.1 - z.1) = 0 := by
        rw [ContDiffBump.normed_def, (φ n).zero_of_le_dist (by simpa [Real.dist_eq] using h1), zero_div]
      rw [h0, zero_mul, zero_mul]
    · by_cases h2 : δn ≤ |q.2 0 - z.2|
      · have h0 : (φ n).normed volume (q.2 0 - z.2) = 0 := by
          rw [ContDiffBump.normed_def, (φ n).zero_of_le_dist (by simpa [Real.dist_eq] using h2), zero_div]
        rw [h0, mul_zero, zero_mul]
      · push Not at h1 h2
        by_cases hFz : F z = 0
        · rw [hFz, mul_zero]
        · exfalso; apply hnot
          have hcut_ne : cutoff1d 0 l ε z.1 ≠ 0 := fun h0 => hFz (by simp [F, h0])
          have hhat_ne : hat0 (z.1 / h - (p.1 : ℝ)) (z.2 / h - (p.2 : ℝ)) ≠ 0 := fun h0 => hFz (by simp [F, h0])
          have hz_t1 : ε < z.1 := by
            by_contra hle; exact hcut_ne (cutoff1d_eq_zero_of_le hε_pos (by linarith))
          have hz_t2 : z.1 < l - ε := by
            by_contra hle; exact hcut_ne (cutoff1d_eq_zero_of_ge hε_pos (by linarith))
          have hδ_lt_ε : δn ≤ ε / 4 := hδn_le.trans ((min_le_left _ _).trans (min_le_left _ _))
          have hq_t : q.1 ∈ Set.Icc (ε / 2) (l - ε / 2) :=
            ⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h1).2]⟩
          have hz_star : (z.1, euc1MeasEquiv.symm z.2) ∈ nodeStar h p := by
            by_contra hns; exact hhat_ne (hatNode_zero_outside hh p hns)
          have hq_y : q.2 ∈ Metric.closedBall (euc1MeasEquiv.symm ((p.2 : ℝ) * h)) (h + 1) := by
            rw [Metric.mem_closedBall, dist_eq_norm, norm_euc1, PiLp.sub_apply]
            have hyz := hz_star.2.1
            simp only [euc1MeasEquiv_symm_apply] at hyz ⊢
            have htri := abs_add_le (q.2 0 - z.2) (z.2 - (p.2 : ℝ) * h)
            rw [sub_add_sub_cancel] at htri
            have hδ1 : δn ≤ 1 := hδn_le.trans hδ0_le
            linarith
          exact ⟨hq_t, hq_y⟩
  have hv_cs : HasCompactSupport vfun :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.prod (isCompact_closedBall _ _)) hv_supp_box
  have hv_tsupp : tsupport vfun ⊆ slabInterior l O := by
    have hv_O : tsupport vfun ⊆ {q : SlabPoint 1 | ∃ z ∈ nodeStar h p, |q.1 - z.1| ≤ δn ∧ |q.2 0 - z.2 0| ≤ δn} := by
      have hcl : IsClosed {q : SlabPoint 1 | ∃ z ∈ nodeStar h p, |q.1 - z.1| ≤ δn ∧ |q.2 0 - z.2 0| ≤ δn} := by
        let S_off : Set (SlabPoint 1) := Set.Icc (-δn) δn ×ˢ Metric.closedBall (0 : Euc 1) δn
        have hS_cpt : IsCompact S_off := isCompact_Icc.prod (isCompact_closedBall _ _)
        have heq : {q : SlabPoint 1 | ∃ z ∈ nodeStar h p, |q.1 - z.1| ≤ δn ∧ |q.2 0 - z.2 0| ≤ δn} =
            (fun p' : SlabPoint 1 × SlabPoint 1 => p'.1 + p'.2) '' (nodeStar h p ×ˢ S_off) := by
          ext q; constructor
          · rintro ⟨z, hz, h1, h2⟩
            refine ⟨(z, q - z), ⟨hz, ⟨abs_le.mp h1, ?_⟩⟩, add_sub_cancel z q⟩
            rw [Metric.mem_closedBall, dist_zero_right, norm_euc1]; exact h2
          · rintro ⟨⟨z, d⟩, ⟨hz, hd1, hd2⟩, rfl⟩
            refine ⟨z, hz, ?_, ?_⟩
            · simpa [add_sub_cancel_left] using abs_le.mpr hd1
            · rw [Metric.mem_closedBall, dist_zero_right, norm_euc1] at hd2
              simpa [PiLp.add_apply, add_sub_cancel_left] using hd2
        rw [heq]
        exact ((hstar_cpt.prod hS_cpt).image (continuous_fst.add continuous_snd)).isClosed
      refine closure_minimal (fun q hq => ?_) hcl
      by_contra hnot; apply hq
      show (ρn ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] F) (slab1MeasEquiv q) = 0
      rw [prod_conv_eq ρn F (slab1MeasEquiv q)]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun z => ?_)
      change ((φ n).normed volume (q.1 - z.1) * (φ n).normed volume (q.2 0 - z.2)) * F z = 0
      by_cases h1 : δn ≤ |q.1 - z.1|
      · have h0 : (φ n).normed volume (q.1 - z.1) = 0 := by
          rw [ContDiffBump.normed_def, (φ n).zero_of_le_dist (by simpa [Real.dist_eq] using h1), zero_div]
        rw [h0, zero_mul, zero_mul]
      · by_cases h2 : δn ≤ |q.2 0 - z.2|
        · have h0 : (φ n).normed volume (q.2 0 - z.2) = 0 := by
            rw [ContDiffBump.normed_def, (φ n).zero_of_le_dist (by simpa [Real.dist_eq] using h2), zero_div]
          rw [h0, mul_zero, zero_mul]
        · push Not at h1 h2
          have hns : (z.1, euc1MeasEquiv.symm z.2) ∉ nodeStar h p := fun hmem =>
            hnot ⟨(z.1, euc1MeasEquiv.symm z.2), hmem, h1.le, by simpa [euc1MeasEquiv_symm_apply] using h2.le⟩
          have hhat0 : hat0 (z.1 / h - (p.1 : ℝ)) (z.2 / h - (p.2 : ℝ)) = 0 := hatNode_zero_outside hh p hns
          simp [F, hhat0]
    intro q hq
    have hbox := closure_minimal hv_supp_box (isClosed_Icc.prod Metric.isClosed_closedBall) hq
    obtain ⟨z, hz_star, hz1, hz2⟩ := hv_O hq
    have hδ_lt_rO : δn < rO := lt_of_le_of_lt (hδn_le.trans ((min_le_left _ _).trans (min_le_right _ _))) (by linarith)
    refine ⟨hrO_sub z hz_star q (hz1.trans_lt hδ_lt_rO) (hz2.trans_lt hδ_lt_rO),
      ⟨by linarith [hbox.1.1, hε_pos], by linarith [hbox.1.2, hε_pos]⟩, trivial⟩
  let v : SlabTestFn 1 (slabInterior l O) := ⟨vfun, hv_cd, hv_cs, hv_tsupp⟩
  have hmeas_dt_slab : Measurable (hatNodeDt h p) := measurable_hatNodeDt h p
  have hmeas_dy_slab : Measurable (hatNodeDy h p) := measurable_hatNodeDy h p
  have hcont_hat_slab : Continuous (hatNode h p) := continuous_hatNode h p
  refine ⟨v, ?_, ?_, ?_⟩
  · have hm1' : ∫ q : SlabPoint 1, (v.toFun q - ψ_cut q) ^ 2 < η / 4 := by
      have hcomp := volume_preserving_slab1MeasEquiv.integral_comp' (f := slab1MeasEquiv)
        (fun x : ℝ × ℝ => ((ρn ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] F) x - F x) ^ 2)
      have heq : (fun q : SlabPoint 1 => (v.toFun q - ψ_cut q) ^ 2) =
          fun q => ((ρn ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] F) (slab1MeasEquiv q) - F (slab1MeasEquiv q)) ^ 2 := by
        ext q; rfl
      rw [heq, hcomp]; exact hm1
    have hi1 : Integrable (fun q : SlabPoint 1 => (v.toFun q - ψ_cut q) ^ 2) := by
      have hcs2 : HasCompactSupport ψ_cut :=
        HasCompactSupport.of_support_subset_isCompact hstar_cpt fun q hq => by
          by_contra hns; exact hq (by simp [ψ_cut, hatNode_zero_outside hh p hns])
      exact integrable_sq_of_continuous_cs
        (v.contDiff.continuous.sub (((contDiff_cutoff1d 0 l ε).continuous.comp continuous_fst).mul hcont_hat_slab))
        (v.hasCompactSupport.sub hcs2)
    have hi2 : Integrable (fun q : SlabPoint 1 => (ψ_cut q - hatNode h p q) ^ 2) := by
      have hcs2 : HasCompactSupport (fun q : SlabPoint 1 => ψ_cut q - hatNode h p q) :=
        HasCompactSupport.of_support_subset_isCompact hstar_cpt fun q hq => by
          by_contra hns; exact hq (by simp [ψ_cut, hatNode_zero_outside hh p hns])
      exact integrable_sq_of_continuous_cs
        ((((contDiff_cutoff1d 0 l ε).continuous.comp continuous_fst).mul hcont_hat_slab).sub hcont_hat_slab) hcs2
    have hiAC : Integrable (fun q : SlabPoint 1 => (v.toFun q - hatNode h p q) ^ 2) :=
      integrable_sub_sq_of_sq v.contDiff.continuous.aestronglyMeasurable hcont_hat_slab.aestronglyMeasurable
        (integrable_sq_of_continuous_cs v.contDiff.continuous v.hasCompactSupport)
        (integrable_sq_of_continuous_cs hcont_hat_slab
          (HasCompactSupport.of_support_subset_isCompact hstar_cpt fun q hq => by
            by_contra hns; exact hq (by simp [hatNode_zero_outside hh p hns])))
    calc ∫ q : SlabPoint 1, (v.toFun q - hatNode h p q) ^ 2
        ≤ ∫ q : SlabPoint 1, 2 * ((v.toFun q - ψ_cut q) ^ 2 + (ψ_cut q - hatNode h p q) ^ 2) :=
          integral_mono hiAC ((hi1.add hi2).const_mul 2) fun q => by
            nlinarith [sq_nonneg ((v.toFun q - ψ_cut q) - (ψ_cut q - hatNode h p q))]
      _ = 2 * ((∫ q, (v.toFun q - ψ_cut q) ^ 2) + (∫ q, (ψ_cut q - hatNode h p q) ^ 2)) := by
          rw [integral_const_mul, integral_add hi1 hi2]
      _ < η := by linarith
  · have hm2' : ∫ q : SlabPoint 1, (pdT v.toFun q - ψ_dt q) ^ 2 < η / 4 := by
      have hcomp := volume_preserving_slab1MeasEquiv.integral_comp' (f := slab1MeasEquiv)
        (fun x : ℝ × ℝ => ((ρn ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] Ft) x - Ft x) ^ 2)
      have heq : (fun q : SlabPoint 1 => (pdT v.toFun q - ψ_dt q) ^ 2) =
          fun q => ((ρn ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] Ft) (slab1MeasEquiv q) - Ft (slab1MeasEquiv q)) ^ 2 := by
        ext q; rw [hv_dt q]; rfl
      rw [heq, hcomp]; exact hm2
    have hpdT_cont : Continuous (pdT v.toFun) :=
      ((v.contDiff.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hpdT_cs : HasCompactSupport (pdT v.toFun) :=
      HasCompactSupport.comp_left (v.hasCompactSupport.fderiv ℝ)
        (g := fun L : SlabPoint 1 →L[ℝ] ℝ => L (1, 0)) rfl
    have hhatDt_int : Integrable (fun q : SlabPoint 1 => (hatNodeDt h p q) ^ 2) := by
      refine ((integrableOn_const (C := h⁻¹ ^ 2) hstar_cpt.measure_lt_top.ne).integrable_indicator
        hstar_cpt.isClosed.measurableSet).mono' (hmeas_dt_slab.pow_const 2).aestronglyMeasurable
        (Eventually.of_forall fun q => ?_)
      by_cases hq : q ∈ nodeStar h p
      · rw [Set.indicator_of_mem hq, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        unfold hatNodeDt; rw [mul_pow]
        have h1 : hat0Dt (q.1 / h - (p.1 : ℝ)) (q.2 0 / h - (p.2 : ℝ)) ^ 2 ≤ 1 := by
          rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hat0Dt_abs_le_one _ _)
        nlinarith [sq_nonneg (h⁻¹)]
      · rw [Set.indicator_of_notMem hq, hatNodeDt_zero_outside hh p hq]; simp
    have hψdt_int : Integrable (fun q : SlabPoint 1 => (ψ_dt q) ^ 2) := by
      have hm_ψ : Measurable ψ_dt :=
        ((((contDiff_cutoff1d 0 l ε).of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).continuous_deriv le_rfl |>.comp continuous_fst).mul
          hcont_hat_slab).measurable.add
          (((contDiff_cutoff1d 0 l ε).continuous.comp continuous_fst).measurable.mul hmeas_dt_slab)
      refine ((integrableOn_const (C := (M_dc + h⁻¹) ^ 2) hstar_cpt.measure_lt_top.ne).integrable_indicator
        hstar_cpt.isClosed.measurableSet).mono' (hm_ψ.pow_const 2).aestronglyMeasurable
        (Eventually.of_forall fun q => ?_)
      by_cases hq : q ∈ nodeStar h p
      · rw [Set.indicator_of_mem hq, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        dsimp [ψ_dt]
        have h1 : |deriv (cutoff1d 0 l ε) q.1 * hatNode h p q| ≤ M_dc := by
          rw [abs_mul]; dsimp only [hatNode]; rw [abs_of_nonneg (hat0_nonneg _ _)]
          calc |deriv (cutoff1d 0 l ε) q.1| * hat0 _ _ ≤ M_dc * 1 :=
                mul_le_mul (hMdc _) (hat0_le_one _ _) (hat0_nonneg _ _) hMdc_nn
            _ = M_dc := mul_one _
        have h2 : |cutoff1d 0 l ε q.1 * hatNodeDt h p q| ≤ h⁻¹ := by
          rw [abs_mul, abs_of_nonneg (cutoff1d_nonneg 0 l ε _), hatNodeDt, abs_mul, abs_of_pos (inv_pos.mpr hh)]
          calc cutoff1d 0 l ε q.1 * (h⁻¹ * |hat0Dt _ _|) ≤ 1 * (h⁻¹ * 1) :=
                mul_le_mul (cutoff1d_le_one 0 l ε _)
                  (mul_le_mul_of_nonneg_left (hat0Dt_abs_le_one _ _) (inv_nonneg.mpr hh.le))
                  (by positivity) zero_le_one
            _ = h⁻¹ := by ring
        exact (abs_add_le _ _).trans (add_le_add h1 h2)
      · rw [Set.indicator_of_notMem hq]; simp [ψ_dt, hatNode_zero_outside hh p hq, hatNodeDt_zero_outside hh p hq]
    have hpdT2_int : Integrable (fun q : SlabPoint 1 => (pdT v.toFun q) ^ 2) :=
      integrable_sq_of_continuous_cs hpdT_cont hpdT_cs
    have hψdt_meas : AEStronglyMeasurable ψ_dt volume :=
      ((((((contDiff_cutoff1d 0 l ε).of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).continuous_deriv le_rfl |>.comp continuous_fst).mul
        hcont_hat_slab).aestronglyMeasurable).add
        (((contDiff_cutoff1d 0 l ε).continuous.comp continuous_fst).aestronglyMeasurable.mul
          hmeas_dt_slab.aestronglyMeasurable))
    have hi1 : Integrable (fun q : SlabPoint 1 => (pdT v.toFun q - ψ_dt q) ^ 2) :=
      integrable_sub_sq_of_sq hpdT_cont.aestronglyMeasurable hψdt_meas hpdT2_int hψdt_int
    have hi2 : Integrable (fun q : SlabPoint 1 => (ψ_dt q - hatNodeDt h p q) ^ 2) :=
      integrable_sub_sq_of_sq hψdt_meas hmeas_dt_slab.aestronglyMeasurable hψdt_int hhatDt_int
    have hiAC : Integrable (fun q : SlabPoint 1 => (pdT v.toFun q - hatNodeDt h p q) ^ 2) :=
      integrable_sub_sq_of_sq hpdT_cont.aestronglyMeasurable hmeas_dt_slab.aestronglyMeasurable hpdT2_int hhatDt_int
    calc ∫ q : SlabPoint 1, (pdT v.toFun q - hatNodeDt h p q) ^ 2
        ≤ ∫ q : SlabPoint 1, 2 * ((pdT v.toFun q - ψ_dt q) ^ 2 + (ψ_dt q - hatNodeDt h p q) ^ 2) :=
          integral_mono hiAC ((hi1.add hi2).const_mul 2) fun q => by
            nlinarith [sq_nonneg ((pdT v.toFun q - ψ_dt q) - (ψ_dt q - hatNodeDt h p q))]
      _ = 2 * ((∫ q, (pdT v.toFun q - ψ_dt q) ^ 2) + (∫ q, (ψ_dt q - hatNodeDt h p q) ^ 2)) := by
          rw [integral_const_mul, integral_add hi1 hi2]
      _ < η := by linarith
  · have hm3' : ∫ q : SlabPoint 1, (pdY 0 v.toFun q - ψ_dy q) ^ 2 < η / 4 := by
      have hcomp := volume_preserving_slab1MeasEquiv.integral_comp' (f := slab1MeasEquiv)
        (fun x : ℝ × ℝ => ((ρn ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] Fy) x - Fy x) ^ 2)
      have heq : (fun q : SlabPoint 1 => (pdY 0 v.toFun q - ψ_dy q) ^ 2) =
          fun q => ((ρn ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] Fy) (slab1MeasEquiv q) - Fy (slab1MeasEquiv q)) ^ 2 := by
        ext q; rw [hv_dy q]; rfl
      rw [heq, hcomp]; exact hm3
    have hpdY_cont : Continuous (pdY 0 v.toFun) :=
      ((v.contDiff.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hpdY_cs : HasCompactSupport (pdY 0 v.toFun) :=
      HasCompactSupport.comp_left (v.hasCompactSupport.fderiv ℝ)
        (g := fun L : SlabPoint 1 →L[ℝ] ℝ => L (0, EuclideanSpace.single 0 1)) rfl
    have hhatDy_int : Integrable (fun q : SlabPoint 1 => (hatNodeDy h p q) ^ 2) := by
      refine ((integrableOn_const (C := h⁻¹ ^ 2) hstar_cpt.measure_lt_top.ne).integrable_indicator
        hstar_cpt.isClosed.measurableSet).mono' (hmeas_dy_slab.pow_const 2).aestronglyMeasurable
        (Eventually.of_forall fun q => ?_)
      by_cases hq : q ∈ nodeStar h p
      · rw [Set.indicator_of_mem hq, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        unfold hatNodeDy hat0Dy; rw [mul_pow]
        have h1 : hat0Dt (q.2 0 / h - (p.2 : ℝ)) (q.1 / h - (p.1 : ℝ)) ^ 2 ≤ 1 := by
          rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hat0Dt_abs_le_one _ _)
        nlinarith [sq_nonneg (h⁻¹)]
      · rw [Set.indicator_of_notMem hq, hatNodeDy_zero_outside hh p hq]; simp
    have hψdy_int : Integrable (fun q : SlabPoint 1 => (ψ_dy q) ^ 2) :=
      hhatDy_int.mono'
        ((((contDiff_cutoff1d 0 l ε).continuous.comp continuous_fst).aestronglyMeasurable.mul
          hmeas_dy_slab.aestronglyMeasurable).pow 2)
        (Eventually.of_forall fun q => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          dsimp [ψ_dy]; rw [mul_pow]
          have hc2 : cutoff1d 0 l ε q.1 ^ 2 ≤ 1 := by
            nlinarith [cutoff1d_nonneg 0 l ε q.1, cutoff1d_le_one 0 l ε q.1]
          nlinarith [sq_nonneg (hatNodeDy h p q)])
    have hpdY2_int : Integrable (fun q : SlabPoint 1 => (pdY 0 v.toFun q) ^ 2) :=
      integrable_sq_of_continuous_cs hpdY_cont hpdY_cs
    have hψdy_meas : AEStronglyMeasurable ψ_dy volume :=
      ((contDiff_cutoff1d 0 l ε).continuous.comp continuous_fst).aestronglyMeasurable.mul
        hmeas_dy_slab.aestronglyMeasurable
    have hi1 : Integrable (fun q : SlabPoint 1 => (pdY 0 v.toFun q - ψ_dy q) ^ 2) :=
      integrable_sub_sq_of_sq hpdY_cont.aestronglyMeasurable hψdy_meas hpdY2_int hψdy_int
    have hi2 : Integrable (fun q : SlabPoint 1 => (ψ_dy q - hatNodeDy h p q) ^ 2) :=
      integrable_sub_sq_of_sq hψdy_meas hmeas_dy_slab.aestronglyMeasurable hψdy_int hhatDy_int
    have hiAC : Integrable (fun q : SlabPoint 1 => (pdY 0 v.toFun q - hatNodeDy h p q) ^ 2) :=
      integrable_sub_sq_of_sq hpdY_cont.aestronglyMeasurable hmeas_dy_slab.aestronglyMeasurable hpdY2_int hhatDy_int
    calc ∫ q : SlabPoint 1, (pdY 0 v.toFun q - hatNodeDy h p q) ^ 2
        ≤ ∫ q : SlabPoint 1, 2 * ((pdY 0 v.toFun q - ψ_dy q) ^ 2 + (ψ_dy q - hatNodeDy h p q) ^ 2) :=
          integral_mono hiAC ((hi1.add hi2).const_mul 2) fun q => by
            nlinarith [sq_nonneg ((pdY 0 v.toFun q - ψ_dy q) - (ψ_dy q - hatNodeDy h p q))]
      _ = 2 * ((∫ q, (pdY 0 v.toFun q - ψ_dy q) ^ 2) + (∫ q, (ψ_dy q - hatNodeDy h p q) ^ 2)) := by
          rw [integral_const_mul, integral_add hi1 hi2]
      _ < η := by linarith

/-- Any interior hat function `hatNode (l / m) p` with `1 ≤ p.1 ≤ m - 1` and `nodeStar (l / m) p ⊆ O`
defines an element `u ∈ H10Space 1 l O` approximated in `H¹` by `SlabTestFn 1 (slabInterior l O)`. -/
lemma exists_hatNode_H10 {l : ℝ} (hl : 0 < l) {m : ℕ} (hm : 3 ≤ m)
    {O : Set (SlabPoint 1)} (hO : IsOpen O)
    {p : GridVertex} (hp1 : 1 ≤ p.1) (hp2 : p.1 ≤ m - 1)
    (hstar : nodeStar (l / (m : ℝ)) p ⊆ O) :
    ∃ u : H10Space 1 l O, ∃ seq : ℕ → SlabTestFn 1 (slabInterior l O),
      Tendsto (fun k => toH10 (seq k)) atTop (𝓝 u) ∧
      Tendsto (fun k => ∫ q : SlabPoint 1, ((seq k).toFun q - hatNode (l / (m : ℝ)) p q) ^ 2) atTop (𝓝 0) ∧
      Tendsto (fun k => ∫ q : SlabPoint 1, (pdT (seq k).toFun q - hatNodeDt (l / (m : ℝ)) p q) ^ 2) atTop (𝓝 0) ∧
      Tendsto (fun k => ∫ q : SlabPoint 1, (pdY 0 (seq k).toFun q - hatNodeDy (l / (m : ℝ)) p q) ^ 2) atTop (𝓝 0) := by
  set h : ℝ := l / (m : ℝ)
  have hh : 0 < h := by dsimp [h]; positivity
  have hstar_cpt : IsCompact (nodeStar h p) := nodeStar_isCompact hh p
  choose seq hseq1 hseq2 hseq3 using fun k : ℕ =>
    hatNode_mollify_step hl hm hO hp1 hp2 hstar (show (0 : ℝ) < 1 / (3 * ((k : ℝ) + 1) ^ 2) by positivity)
  have hcauchy : CauchySeq (fun k => toH10 (seq k)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt (2 / ε)
    refine ⟨K, fun a ha b hb => ?_⟩
    rw [dist_eq_norm]
    unfold toH10
    rw [← UniformSpace.Completion.coe_sub, UniformSpace.Completion.norm_coe]
    have hsq : ‖seq a - seq b‖ ^ 2 < ε ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      change h1Inner (seq a - seq b).toFun (seq a - seq b).toFun < ε ^ 2
      unfold h1Inner gradInner
      have hpt : ∀ q : SlabPoint 1,
          (pdT (seq a - seq b).toFun q * pdT (seq a - seq b).toFun q +
            ∑ i : Fin 1, pdY i (seq a - seq b).toFun q * pdY i (seq a - seq b).toFun q) +
          (seq a - seq b).toFun q * (seq a - seq b).toFun q ≤
          2 * ((pdT (seq a).toFun q - hatNodeDt h p q) ^ 2 + (pdT (seq b).toFun q - hatNodeDt h p q) ^ 2 +
               (pdY 0 (seq a).toFun q - hatNodeDy h p q) ^ 2 + (pdY 0 (seq b).toFun q - hatNodeDy h p q) ^ 2 +
               ((seq a).toFun q - hatNode h p q) ^ 2 + ((seq b).toFun q - hatNode h p q) ^ 2) := by
        intro q
        have hda : DifferentiableAt ℝ (seq a).toFun q :=
          ((seq a).contDiff.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).differentiable one_ne_zero q
        have hdb : DifferentiableAt ℝ (seq b).toFun q :=
          ((seq b).contDiff.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).differentiable one_ne_zero q
        have hdt : pdT (seq a - seq b).toFun q = pdT (seq a).toFun q - pdT (seq b).toFun q := by
          change fderiv ℝ ((seq a).toFun + -(seq b).toFun) q (1, 0) = _
          rw [fderiv_add hda hdb.neg, fderiv_neg]; rfl
        have hdy : pdY 0 (seq a - seq b).toFun q = pdY 0 (seq a).toFun q - pdY 0 (seq b).toFun q := by
          change fderiv ℝ ((seq a).toFun + -(seq b).toFun) q (0, EuclideanSpace.single 0 1) = _
          rw [fderiv_add hda hdb.neg, fderiv_neg]; rfl
        have hval : (seq a - seq b).toFun q = (seq a).toFun q - (seq b).toFun q := by
          change (seq a).toFun q + -(seq b).toFun q = _; ring
        rw [Fin.sum_univ_one, hdt, hdy, hval]
        nlinarith [sq_nonneg ((pdT (seq a).toFun q - hatNodeDt h p q) + (pdT (seq b).toFun q - hatNodeDt h p q)),
          sq_nonneg ((pdY 0 (seq a).toFun q - hatNodeDy h p q) + (pdY 0 (seq b).toFun q - hatNodeDy h p q)),
          sq_nonneg (((seq a).toFun q - hatNode h p q) + ((seq b).toFun q - hatNode h p q))]
      -- Integrate hpt and bound by 2 * (1/(a+1)^2 + 1/(b+1)^2) < ε^2
      have hmeas_hat0Dt : Measurable (fun w : ℝ × ℝ => hat0Dt w.1 w.2) := measurable_hat0Dt
      have hint_diff_all : ∀ k : ℕ,
          Integrable (fun q : SlabPoint 1 => (pdT (seq k).toFun q - hatNodeDt h p q) ^ 2) ∧
          Integrable (fun q : SlabPoint 1 => (pdY 0 (seq k).toFun q - hatNodeDy h p q) ^ 2) ∧
          Integrable (fun q : SlabPoint 1 => ((seq k).toFun q - hatNode h p q) ^ 2) := by
        intro k
        have hcd1 : ContDiff ℝ (1 : WithTop ℕ∞) (seq k).toFun :=
          (seq k).contDiff.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)
        have hpdT2 : Integrable (fun q : SlabPoint 1 => (pdT (seq k).toFun q) ^ 2) :=
          integrable_sq_of_continuous_cs
            ((hcd1.continuous_fderiv one_ne_zero).clm_apply continuous_const)
            (HasCompactSupport.comp_left ((seq k).hasCompactSupport.fderiv ℝ)
              (g := fun L : SlabPoint 1 →L[ℝ] ℝ => L (1, 0)) rfl)
        have hpdY2 : Integrable (fun q : SlabPoint 1 => (pdY 0 (seq k).toFun q) ^ 2) :=
          integrable_sq_of_continuous_cs
            ((hcd1.continuous_fderiv one_ne_zero).clm_apply continuous_const)
            (HasCompactSupport.comp_left ((seq k).hasCompactSupport.fderiv ℝ)
              (g := fun L : SlabPoint 1 →L[ℝ] ℝ => L (0, EuclideanSpace.single 0 1)) rfl)
        have hv2 : Integrable (fun q : SlabPoint 1 => ((seq k).toFun q) ^ 2) :=
          integrable_sq_of_continuous_cs (seq k).contDiff.continuous (seq k).hasCompactSupport
        have hm_dt : Measurable (hatNodeDt h p) := measurable_hatNodeDt h p
        have hm_dy : Measurable (hatNodeDy h p) := measurable_hatNodeDy h p
        have hhat2 : Integrable (fun q : SlabPoint 1 => (hatNode h p q) ^ 2) :=
          integrable_sq_of_continuous_cs (continuous_hatNode h p)
            (HasCompactSupport.of_support_subset_isCompact hstar_cpt fun q hq => by
              by_contra hns; exact hq (by simp [hatNode_zero_outside hh p hns]))
        have hhatDt2 : Integrable (fun q : SlabPoint 1 => (hatNodeDt h p q) ^ 2) :=
          ((integrableOn_const (C := h⁻¹ ^ 2) hstar_cpt.measure_lt_top.ne).integrable_indicator
            hstar_cpt.isClosed.measurableSet).mono' (hm_dt.pow_const 2).aestronglyMeasurable
            (Eventually.of_forall fun q => by
              by_cases hq : q ∈ nodeStar h p
              · rw [Set.indicator_of_mem hq, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
                unfold hatNodeDt; rw [mul_pow]
                have h1 : hat0Dt (q.1 / h - (p.1 : ℝ)) (q.2 0 / h - (p.2 : ℝ)) ^ 2 ≤ 1 := by
                  rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hat0Dt_abs_le_one _ _)
                nlinarith [sq_nonneg (h⁻¹)]
              · rw [Set.indicator_of_notMem hq, hatNodeDt_zero_outside hh p hq]; simp)
        have hhatDy2 : Integrable (fun q : SlabPoint 1 => (hatNodeDy h p q) ^ 2) :=
          ((integrableOn_const (C := h⁻¹ ^ 2) hstar_cpt.measure_lt_top.ne).integrable_indicator
            hstar_cpt.isClosed.measurableSet).mono' (hm_dy.pow_const 2).aestronglyMeasurable
            (Eventually.of_forall fun q => by
              by_cases hq : q ∈ nodeStar h p
              · rw [Set.indicator_of_mem hq, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
                unfold hatNodeDy hat0Dy; rw [mul_pow]
                have h1 : hat0Dt (q.2 0 / h - (p.2 : ℝ)) (q.1 / h - (p.1 : ℝ)) ^ 2 ≤ 1 := by
                  rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hat0Dt_abs_le_one _ _)
                nlinarith [sq_nonneg (h⁻¹)]
              · rw [Set.indicator_of_notMem hq, hatNodeDy_zero_outside hh p hq]; simp)
        exact ⟨integrable_sub_sq_of_sq
            ((hcd1.continuous_fderiv one_ne_zero).clm_apply continuous_const).aestronglyMeasurable
            hm_dt.aestronglyMeasurable hpdT2 hhatDt2,
          integrable_sub_sq_of_sq
            ((hcd1.continuous_fderiv one_ne_zero).clm_apply continuous_const).aestronglyMeasurable
            hm_dy.aestronglyMeasurable hpdY2 hhatDy2,
          integrable_sub_sq_of_sq
            (seq k).contDiff.continuous.aestronglyMeasurable
            (continuous_hatNode h p).aestronglyMeasurable hv2 hhat2⟩
      obtain ⟨ha1, ha2, ha3⟩ := hint_diff_all a
      obtain ⟨hb1, hb2, hb3⟩ := hint_diff_all b
      have hLHS_int : Integrable (fun q : SlabPoint 1 =>
          (pdT (seq a - seq b).toFun q * pdT (seq a - seq b).toFun q +
            ∑ i : Fin 1, pdY i (seq a - seq b).toFun q * pdY i (seq a - seq b).toFun q) +
          (seq a - seq b).toFun q * (seq a - seq b).toFun q) := by
        have hcd1 := (seq a - seq b).contDiff.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)
        have h1 : Integrable (fun q => pdT (seq a - seq b).toFun q * pdT (seq a - seq b).toFun q) :=
          (((hcd1.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
            ((hcd1.continuous_fderiv one_ne_zero).clm_apply continuous_const)).integrable_of_hasCompactSupport
            (HasCompactSupport.comp_left ((seq a - seq b).hasCompactSupport.fderiv ℝ)
              (g := fun L : SlabPoint 1 →L[ℝ] ℝ => L (1, 0)) rfl).mul_right
        have h2 : Integrable (fun q => ∑ i : Fin 1, pdY i (seq a - seq b).toFun q * pdY i (seq a - seq b).toFun q) := by
          simp_rw [Fin.sum_univ_one]
          exact (((hcd1.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
            ((hcd1.continuous_fderiv one_ne_zero).clm_apply continuous_const)).integrable_of_hasCompactSupport
            (HasCompactSupport.comp_left ((seq a - seq b).hasCompactSupport.fderiv ℝ)
              (g := fun L : SlabPoint 1 →L[ℝ] ℝ => L (0, EuclideanSpace.single 0 1)) rfl).mul_right
        have h3 : Integrable (fun q => (seq a - seq b).toFun q * (seq a - seq b).toFun q) :=
          ((seq a - seq b).contDiff.continuous.mul (seq a - seq b).contDiff.continuous).integrable_of_hasCompactSupport
            (seq a - seq b).hasCompactSupport.mul_right
        exact (h1.add h2).add h3
      have hRHS_int : Integrable (fun q : SlabPoint 1 =>
          2 * ((pdT (seq a).toFun q - hatNodeDt h p q) ^ 2 + (pdT (seq b).toFun q - hatNodeDt h p q) ^ 2 +
               (pdY 0 (seq a).toFun q - hatNodeDy h p q) ^ 2 + (pdY 0 (seq b).toFun q - hatNodeDy h p q) ^ 2 +
               ((seq a).toFun q - hatNode h p q) ^ 2 + ((seq b).toFun q - hatNode h p q) ^ 2)) :=
        (((((ha1.add hb1).add ha2).add hb2).add ha3).add hb3).const_mul 2
      have hbound_a : 1 / ((a : ℝ) + 1) ^ 2 < ε ^ 2 / 4 := by
        have h1 : 2 / ε < (a : ℝ) + 1 := lt_of_lt_of_le hK (by exact_mod_cast (show K ≤ a + 1 by omega))
        have h2 : 4 / ε ^ 2 < ((a : ℝ) + 1) ^ 2 := by
          have := pow_lt_pow_left₀ h1 (by positivity) two_ne_zero
          rwa [div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] at this
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        have h3 := (div_lt_iff₀ (sq_pos_of_pos hε)).mp h2
        linarith
      have hbound_b : 1 / ((b : ℝ) + 1) ^ 2 < ε ^ 2 / 4 := by
        have h1 : 2 / ε < (b : ℝ) + 1 := lt_of_lt_of_le hK (by exact_mod_cast (show K ≤ b + 1 by omega))
        have h2 : 4 / ε ^ 2 < ((b : ℝ) + 1) ^ 2 := by
          have := pow_lt_pow_left₀ h1 (by positivity) two_ne_zero
          rwa [div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] at this
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        have h3 := (div_lt_iff₀ (sq_pos_of_pos hε)).mp h2
        linarith
      calc ∫ q : SlabPoint 1,
              (pdT (seq a - seq b).toFun q * pdT (seq a - seq b).toFun q +
                ∑ i : Fin 1, pdY i (seq a - seq b).toFun q * pdY i (seq a - seq b).toFun q) +
              (seq a - seq b).toFun q * (seq a - seq b).toFun q
          ≤ ∫ q : SlabPoint 1,
              2 * ((pdT (seq a).toFun q - hatNodeDt h p q) ^ 2 + (pdT (seq b).toFun q - hatNodeDt h p q) ^ 2 +
                   (pdY 0 (seq a).toFun q - hatNodeDy h p q) ^ 2 + (pdY 0 (seq b).toFun q - hatNodeDy h p q) ^ 2 +
                   ((seq a).toFun q - hatNode h p q) ^ 2 + ((seq b).toFun q - hatNode h p q) ^ 2) :=
            integral_mono hLHS_int hRHS_int hpt
        _ = 2 * ((∫ q, (pdT (seq a).toFun q - hatNodeDt h p q) ^ 2) +
                 (∫ q, (pdT (seq b).toFun q - hatNodeDt h p q) ^ 2) +
                 (∫ q, (pdY 0 (seq a).toFun q - hatNodeDy h p q) ^ 2) +
                 (∫ q, (pdY 0 (seq b).toFun q - hatNodeDy h p q) ^ 2) +
                 (∫ q, ((seq a).toFun q - hatNode h p q) ^ 2) +
                 (∫ q, ((seq b).toFun q - hatNode h p q) ^ 2)) := by
            have hs1 : Integrable (fun q => (pdT (seq a).toFun q - hatNodeDt h p q) ^ 2 +
                (pdT (seq b).toFun q - hatNodeDt h p q) ^ 2) := ha1.add hb1
            have hs2 : Integrable (fun q => (pdT (seq a).toFun q - hatNodeDt h p q) ^ 2 +
                (pdT (seq b).toFun q - hatNodeDt h p q) ^ 2 +
                (pdY 0 (seq a).toFun q - hatNodeDy h p q) ^ 2) := hs1.add ha2
            have hs3 : Integrable (fun q => (pdT (seq a).toFun q - hatNodeDt h p q) ^ 2 +
                (pdT (seq b).toFun q - hatNodeDt h p q) ^ 2 +
                (pdY 0 (seq a).toFun q - hatNodeDy h p q) ^ 2 +
                (pdY 0 (seq b).toFun q - hatNodeDy h p q) ^ 2) := hs2.add hb2
            have hs4 : Integrable (fun q => (pdT (seq a).toFun q - hatNodeDt h p q) ^ 2 +
                (pdT (seq b).toFun q - hatNodeDt h p q) ^ 2 +
                (pdY 0 (seq a).toFun q - hatNodeDy h p q) ^ 2 +
                (pdY 0 (seq b).toFun q - hatNodeDy h p q) ^ 2 +
                ((seq a).toFun q - hatNode h p q) ^ 2) := hs3.add ha3
            rw [integral_const_mul, integral_add hs4 hb3, integral_add hs3 ha3,
              integral_add hs2 hb2, integral_add hs1 ha2, integral_add ha1 hb1]
        _ < 2 * (1 / ((a : ℝ) + 1) ^ 2 + 1 / ((b : ℝ) + 1) ^ 2) := by
            have ha := hseq1 a; have ha' := hseq2 a; have ha'' := hseq3 a
            have hb := hseq1 b; have hb' := hseq2 b; have hb'' := hseq3 b
            have h3a : 1 / (3 * ((a : ℝ) + 1) ^ 2) + 1 / (3 * ((a : ℝ) + 1) ^ 2) + 1 / (3 * ((a : ℝ) + 1) ^ 2) =
                1 / ((a : ℝ) + 1) ^ 2 := by field_simp; ring
            have h3b : 1 / (3 * ((b : ℝ) + 1) ^ 2) + 1 / (3 * ((b : ℝ) + 1) ^ 2) + 1 / (3 * ((b : ℝ) + 1) ^ 2) =
                1 / ((b : ℝ) + 1) ^ 2 := by field_simp; ring
            linarith
        _ < ε ^ 2 := by linarith
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨u, seq, hu, ?_, ?_, ?_⟩
  all_goals
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / Real.sqrt (3 * ε))
    refine ⟨K, fun k hk => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
    have hlt : 1 / (3 * ((k : ℝ) + 1) ^ 2) < ε := by
      have h1 : 1 / Real.sqrt (3 * ε) < (k : ℝ) + 1 := lt_of_lt_of_le hK (by exact_mod_cast (show K ≤ k + 1 by omega))
      have h2 : 1 / (3 * ε) < ((k : ℝ) + 1) ^ 2 := by
        have := pow_lt_pow_left₀ h1 (by positivity) two_ne_zero
        rwa [div_pow, one_pow, Real.sq_sqrt (by positivity)] at this
      rw [div_lt_iff₀ (by positivity)]
      have h3 := (div_lt_iff₀ (by positivity : (0 : ℝ) < 3 * ε)).mp h2
      linarith
    first | exact (hseq1 k).trans hlt | exact (hseq2 k).trans hlt | exact (hseq3 k).trans hlt


end SlabTransmission.PlanarOrdered
end
