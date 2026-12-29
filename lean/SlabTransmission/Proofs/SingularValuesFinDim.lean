-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SlabTransmission.Proofs.SingularValues
public import SlabTransmission.Proofs.SingularValuesBasic
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section

open MeasureTheory Set Filter Topology Real Classical
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace SlabTransmission.SingularValuesFinDim

open SlabTransmission.SingularValues

private lemma inner_orthonormal_self {I E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {v : I → E} (hv : Orthonormal ℝ v) (i : I) :
    ⟪v i, v i⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, hv.1 i, one_pow]

/-! ## 1. Finite-dimensional Gram determinant identities -/

section FinDim

variable {H₁ H₂ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [FiniteDimensional ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [FiniteDimensional ℝ H₂]

private lemma inner_apply_eigenvectorBasis (T : H₁ →L[ℝ] H₂)
    (i j : Fin (Module.finrank ℝ H₁)) :
    ⟪T (T.toLinearMap.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl i),
      T (T.toLinearMap.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl j)⟫ =
      if i = j then T.toLinearMap.isSymmetric_adjoint_comp_self.eigenvalues rfl i else 0 := by
  set hS := T.toLinearMap.isSymmetric_adjoint_comp_self
  set b := hS.eigenvectorBasis rfl
  have h1 : ⟪T (b i), T (b j)⟫ = ⟪b i, (T.toLinearMap.adjoint ∘ₗ T.toLinearMap) (b j)⟫ := by
    change ⟪T.toLinearMap (b i), T.toLinearMap (b j)⟫ =
      ⟪b i, T.toLinearMap.adjoint (T.toLinearMap (b j))⟫
    rw [LinearMap.adjoint_inner_right]
  rw [h1, hS.apply_eigenvectorBasis rfl j, real_inner_smul_right]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, RCLike.ofReal_real_eq_id, id_eq]
    rw [inner_orthonormal_self b.orthonormal i, mul_one]
  · simp only [hij, ↓reduceIte, RCLike.ofReal_real_eq_id, id_eq]
    rw [b.orthonormal.2 hij, mul_zero]

/-- **Gram determinant bound in finite dimensions**:
for any orthonormal `N`-tuple `f : Fin N → H₁`, `√(det Gram(T f)) ≤ singProd T N`. -/
theorem sqrt_det_gram_le_singProd_finDim (T : H₁ →L[ℝ] H₂) {N : ℕ}
    (f : Fin N → H₁) (hf : Orthonormal ℝ f) :
    Real.sqrt (Matrix.det (Matrix.of fun i j : Fin N => ⟪T (f i), T (f j)⟫)) ≤ singProd T N := by
  set M : ⋀[ℝ]^N H₁ →L[ℝ] ⋀[ℝ]^N H₂ := (exteriorPower.map N T.toLinearMap).toContinuousLinearMap
  have hnorm_v : ‖exteriorPower.ιMulti ℝ N f‖ = 1 := by
    have hsq : ‖exteriorPower.ιMulti ℝ N f‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, exteriorPower.inner_ιMulti_self]
      rw [Matrix.gram_eq_one_iff_orthonormal.mpr hf, Matrix.det_one]
    nlinarith [norm_nonneg (exteriorPower.ιMulti ℝ N f)]
  have hMv : ‖M (exteriorPower.ιMulti ℝ N f)‖ ^ 2 =
      Matrix.det (Matrix.of fun i j : Fin N => ⟪T (f i), T (f j)⟫) := by
    rw [← real_inner_self_eq_norm_sq]
    have hm : M (exteriorPower.ιMulti ℝ N f) = exteriorPower.ιMulti ℝ N (fun i => T (f i)) := by
      simp [M, Function.comp_def]
    rw [hm, exteriorPower.inner_ιMulti_self]
    rfl
  have hsqrt : Real.sqrt (Matrix.det (Matrix.of fun i j : Fin N => ⟪T (f i), T (f j)⟫)) =
      ‖M (exteriorPower.ιMulti ℝ N f)‖ := by
    rw [← hMv, Real.sqrt_sq (norm_nonneg _)]
  rw [hsqrt, ← opNorm_exteriorPower_eq_singProd T N]
  calc ‖M (exteriorPower.ιMulti ℝ N f)‖
      ≤ ‖M‖ * ‖exteriorPower.ιMulti ℝ N f‖ := M.le_opNorm _
    _ = ‖M‖ := by rw [hnorm_v, mul_one]

/-- In finite dimensions, if `N ≤ finrank H₁`, the first `N` right singular vectors achieve
`√(det Gram(T f)) = singProd T N`. -/
theorem exists_orthonormal_sqrt_det_gram_eq_singProd_finDim (T : H₁ →L[ℝ] H₂) {N : ℕ}
    (hN : N ≤ Module.finrank ℝ H₁) :
    ∃ f : Fin N → H₁, Orthonormal ℝ f ∧
      Real.sqrt (Matrix.det (Matrix.of fun i j : Fin N => ⟪T (f i), T (f j)⟫)) = singProd T N := by
  set hS := T.toLinearMap.isSymmetric_adjoint_comp_self
  set b := hS.eigenvectorBasis rfl
  let f : Fin N → H₁ := fun i => b ⟨i.1, lt_of_lt_of_le i.2 hN⟩
  refine ⟨f, b.orthonormal.comp _ (fun i j h => Fin.ext (by simpa using congrArg Fin.val h)), ?_⟩
  have hdiag : (Matrix.of fun i j : Fin N => ⟪T (f i), T (f j)⟫) =
      Matrix.diagonal (fun i : Fin N => hS.eigenvalues rfl ⟨i.1, lt_of_lt_of_le i.2 hN⟩) := by
    ext i j
    rw [Matrix.of_apply, Matrix.diagonal_apply]
    dsimp only [f]
    rw [inner_apply_eigenvectorBasis]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : (⟨i.1, lt_of_lt_of_le i.2 hN⟩ : Fin (Module.finrank ℝ H₁)) ≠
          ⟨j.1, lt_of_lt_of_le j.2 hN⟩ := fun h => hij (Fin.ext (by simpa using congrArg Fin.val h))
      simp [hne, hij]
  rw [hdiag, Matrix.det_diagonal]
  have hprod : ∏ i : Fin N, hS.eigenvalues rfl ⟨i.1, lt_of_lt_of_le i.2 hN⟩ = (singProd T N) ^ 2 := by
    simp only [singProd, ← Finset.prod_pow]
    rw [← Fin.prod_univ_eq_prod_range (fun m => (singularValue T m) ^ 2)]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [singularValue_eq_linearMap_singularValues]
    exact (T.toLinearMap.sq_singularValues_of_lt rfl (lt_of_lt_of_le i.2 hN)).symm
  have hsp_nn : 0 ≤ singProd T N := Finset.prod_nonneg fun j _ => singularValue_nonneg T j
  rw [hprod, Real.sqrt_sq hsp_nn]

end FinDim

/-! ## 2. Transfer to general Hilbert spaces: compactness, adjoints, Gram bound, Horn, HS -/

section HilbertGeneral

variable {H₁ H₂ H₃ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
  [NormedAddCommGroup H₃] [InnerProductSpace ℝ H₃] [CompleteSpace H₃]

/-- `T` is a norm limit of finite-rank continuous linear maps. -/
def ApproxFinRank (T : H₁ →L[ℝ] H₂) : Prop :=
  ∀ ε > 0, ∃ F : H₁ →L[ℝ] H₂,
    FiniteDimensional ℝ (LinearMap.range F.toLinearMap) ∧ ‖T - F‖ < ε

omit [CompleteSpace H₁] [CompleteSpace H₂] in
private lemma isCompactOperator_of_finRank {F : H₁ →L[ℝ] H₂}
    (hF : FiniteDimensional ℝ (LinearMap.range F.toLinearMap)) :
    IsCompactOperator F := by
  set W : Submodule ℝ H₂ := LinearMap.range F.toLinearMap
  have : FiniteDimensional ℝ W := hF
  let F_to_W : H₁ →L[ℝ] W :=
    LinearMap.mkContinuous
      { toFun := fun x => ⟨F x, ⟨x, rfl⟩⟩
        map_add' := fun x y => Subtype.ext (map_add F x y)
        map_smul' := fun c x => Subtype.ext (map_smul F c x) }
      ‖F‖
      (fun x => F.le_opNorm x)
  have hid : IsCompactOperator (id : W → W) :=
    (isCompactOperator_id_iff_finiteDimensional).mpr hF
  have h1 : IsCompactOperator (fun x : H₁ => (F_to_W x : H₂)) :=
    (hid.comp_clm F_to_W).clm_comp W.subtypeL
  exact h1

/-- Any norm limit of finite-rank operators is compact (`IsCompactOperator`). -/
theorem isCompactOperator_of_approxFinRank {T : H₁ →L[ℝ] H₂} (hT : ApproxFinRank T) :
    IsCompactOperator T := by
  choose F hF_fd hF_norm using fun n : ℕ => hT (1 / ((n : ℝ) + 1)) (by positivity)
  refine isCompactOperator_of_tendsto (l := atTop) (F := F) (f := T) ?_
    (Eventually.of_forall fun n => isCompactOperator_of_finRank (hF_fd n))
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_comm, dist_eq_norm]
  calc ‖T - F n‖ < 1 / ((n : ℝ) + 1) := hF_norm n
    _ ≤ 1 / ((N : ℝ) + 1) := by gcongr
    _ < ε := by
        have hN1 : 1 / ε < (N : ℝ) + 1 := lt_trans hN (by linarith)
        exact (div_lt_iff₀ (by positivity)).mpr (by
          have := (div_lt_iff₀ hε).mp hN1; linarith)

/-- For any finite-rank operator `F : H₁ →L[ℝ] H₂`, `F.adjoint` also has finite-dimensional range
with `finrank (range F^*) ≤ finrank (range F)`. -/
lemma finiteDimensional_range_adjoint {F : H₁ →L[ℝ] H₂}
    (hF : FiniteDimensional ℝ (LinearMap.range F.toLinearMap)) :
    FiniteDimensional ℝ (LinearMap.range F.adjoint.toLinearMap) ∧
    Module.finrank ℝ (LinearMap.range F.adjoint.toLinearMap) ≤
      Module.finrank ℝ (LinearMap.range F.toLinearMap) := by
  have : FiniteDimensional ℝ (LinearMap.range F.toLinearMap) := hF
  set W : Submodule ℝ H₂ := LinearMap.range F.toLinearMap
  have : W.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace W
  let restr : W →ₗ[ℝ] H₁ := F.adjoint.toLinearMap.comp W.subtype
  have hrange : LinearMap.range F.adjoint.toLinearMap ≤ LinearMap.range restr := by
    rintro x ⟨y, rfl⟩
    let w : W := W.orthogonalProjectionOnto y
    refine ⟨w, ?_⟩
    have hy_eq : F.adjoint y = F.adjoint (w : H₂) := by
      apply ext_inner_right ℝ
      intro z
      rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
      have hFz : F z ∈ W := ⟨z, rfl⟩
      have horth : y - (w : H₂) ∈ Wᗮ := W.sub_starProjection_mem_orthogonal y
      have h0 : ⟪y - (w : H₂), F z⟫ = 0 := by
        rw [real_inner_comm]; exact horth (F z) hFz
      rw [inner_sub_left] at h0
      linarith
    exact hy_eq.symm
  have : FiniteDimensional ℝ (LinearMap.range restr) :=
    LinearMap.finiteDimensional_range restr
  have hfd : FiniteDimensional ℝ (LinearMap.range F.adjoint.toLinearMap) :=
    Submodule.finiteDimensional_of_le hrange
  refine ⟨hfd, ?_⟩
  calc Module.finrank ℝ (LinearMap.range F.adjoint.toLinearMap)
      ≤ Module.finrank ℝ (LinearMap.range restr) := Submodule.finrank_mono hrange
    _ ≤ Module.finrank ℝ W := LinearMap.finrank_range_le restr

private lemma singularValue_adjoint_le (A : H₁ →L[ℝ] H₂) (n : ℕ) :
    singularValue A.adjoint n ≤ singularValue A n := by
  refine le_csInf ?_ ?_
  · refine ⟨‖A‖, 0, ?_, ?_, by simp⟩
    · change FiniteDimensional ℝ (LinearMap.range (0 : H₁ →ₗ[ℝ] H₂))
      rw [LinearMap.range_zero]; infer_instance
    · change Module.finrank ℝ (LinearMap.range (0 : H₁ →ₗ[ℝ] H₂)) ≤ n
      rw [LinearMap.range_zero, finrank_bot]; exact Nat.zero_le _
  · rintro r ⟨G, hG_fd, hG_rank, hGr⟩
    obtain ⟨hGa_fd, hGa_rank⟩ := finiteDimensional_range_adjoint hG_fd
    refine (SingularValuesBasic.singularValue_le_opNorm_sub
      (F := G.adjoint) hGa_fd (hGa_rank.trans hG_rank)).trans ?_
    have hsub : A.adjoint - G.adjoint = (A - G).adjoint :=
      (ContinuousLinearMap.adjoint.map_sub A G).symm
    rw [hsub, ContinuousLinearMap.adjoint.norm_map]
    exact hGr

/-- **Adjoint preserves all singular values**: `singularValue T.adjoint n = singularValue T n`. -/
theorem singularValue_adjoint (T : H₁ →L[ℝ] H₂) (n : ℕ) :
    singularValue T.adjoint n = singularValue T n := by
  exact le_antisymm (singularValue_adjoint_le T n)
    (by simpa [ContinuousLinearMap.adjoint_adjoint] using singularValue_adjoint_le T.adjoint n)

/-- Any finite-rank operator `F : H₁ →L[ℝ] H₂` factors through `V = range F^*` and `W = range F`
with identical singular values. -/
lemma exists_finDim_factor_of_finiteRank {F : H₁ →L[ℝ] H₂}
    (hF : FiniteDimensional ℝ (LinearMap.range F.toLinearMap)) :
    FiniteDimensional ℝ (LinearMap.range F.adjoint.toLinearMap) ∧
    ∃ F_fin : (LinearMap.range F.adjoint.toLinearMap) →L[ℝ] (LinearMap.range F.toLinearMap),
      (∀ v, (F_fin v : H₂) = F (v : H₁)) ∧
      (∀ x : H₁, ∃ v : LinearMap.range F.adjoint.toLinearMap,
        ‖v‖ ≤ ‖x‖ ∧ F x = (F_fin v : H₂)) ∧
      (∀ n : ℕ, singularValue F n = singularValue F_fin n) := by
  set V : Submodule ℝ H₁ := LinearMap.range F.adjoint.toLinearMap
  set W : Submodule ℝ H₂ := LinearMap.range F.toLinearMap
  have : FiniteDimensional ℝ W := hF
  have hV_fd : FiniteDimensional ℝ V := (finiteDimensional_range_adjoint hF).1
  have : FiniteDimensional ℝ V := hV_fd
  have : V.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace V
  have : W.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace W
  let F_fin : V →L[ℝ] W :=
    LinearMap.mkContinuous
      { toFun := fun v => ⟨F (v : H₁), ⟨v, rfl⟩⟩
        map_add' := fun u v => Subtype.ext (map_add F _ _)
        map_smul' := fun c u => Subtype.ext (map_smul F c _) }
      ‖F‖
      (fun v => F.le_opNorm (v : H₁))
  have hfactor_pt : ∀ x : H₁, F x = (F_fin (V.orthogonalProjectionOnto x) : H₂) := by
    intro x
    change F x = F (V.orthogonalProjectionOnto x : H₁)
    have hker : x - (V.orthogonalProjectionOnto x : H₁) ∈ Vᗮ :=
      V.sub_starProjection_mem_orthogonal x
    have hdiff : F (x - (V.orthogonalProjectionOnto x : H₁)) = 0 := by
      apply ext_inner_left ℝ
      intro y
      rw [inner_zero_right, ← ContinuousLinearMap.adjoint_inner_left]
      exact hker (F.adjoint y) ⟨y, rfl⟩
    rw [map_sub, sub_eq_zero] at hdiff
    exact hdiff
  refine ⟨hV_fd, F_fin, fun _ => rfl,
    fun x => ⟨V.orthogonalProjectionOnto x, V.norm_orthogonalProjectionOnto_apply_le x, hfactor_pt x⟩, ?_⟩
  intro n
  have hfactor1 : F = W.subtypeL.comp (F_fin.comp V.orthogonalProjectionOnto) := by
    ext x; exact hfactor_pt x
  have hfactor2 : F_fin = W.orthogonalProjectionOnto.comp (F.comp V.subtypeL) := by
    ext v
    have hmem : F (v : H₁) ∈ W := ⟨v, rfl⟩
    have hself := W.orthogonalProjectionOnto_mem_subspace_eq_self ⟨F (v : H₁), hmem⟩
    exact (congrArg Subtype.val hself).symm
  have hle1 : singularValue F n ≤ singularValue F_fin n := by
    rw [hfactor1]
    have h1 : ‖W.subtypeL‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by simp
    have h2 : ‖V.orthogonalProjectionOnto‖ ≤ 1 := V.orthogonalProjectionOnto_norm_le
    calc singularValue (W.subtypeL.comp (F_fin.comp V.orthogonalProjectionOnto)) n
        ≤ ‖W.subtypeL‖ * singularValue (F_fin.comp V.orthogonalProjectionOnto) n :=
          singularValue_ideal_le _ _ _
      _ ≤ 1 * (singularValue F_fin n * ‖V.orthogonalProjectionOnto‖) :=
          mul_le_mul h1 (singularValue_comp_right_le _ _ _)
            (singularValue_nonneg _ _) zero_le_one
      _ ≤ singularValue F_fin n := by
          nlinarith [singularValue_nonneg F_fin n]
  have hle2 : singularValue F_fin n ≤ singularValue F n := by
    rw [hfactor2]
    have h1 : ‖W.orthogonalProjectionOnto‖ ≤ 1 := W.orthogonalProjectionOnto_norm_le
    have h2 : ‖V.subtypeL‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp
    calc singularValue (W.orthogonalProjectionOnto.comp (F.comp V.subtypeL)) n
        ≤ ‖W.orthogonalProjectionOnto‖ * singularValue (F.comp V.subtypeL) n :=
          singularValue_ideal_le _ _ _
      _ ≤ 1 * (singularValue F n * ‖V.subtypeL‖) :=
          mul_le_mul h1 (singularValue_comp_right_le _ _ _)
            (singularValue_nonneg _ _) zero_le_one
      _ ≤ singularValue F n := by
          nlinarith [singularValue_nonneg F n]
  exact le_antisymm hle1 hle2

private lemma finset_prod_le_prod {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

private lemma prod_lip_range (n : ℕ) (a b : ℕ → ℝ) (C δ : ℝ)
    (hC : 0 ≤ C) (ha : ∀ j < n, 0 ≤ a j ∧ a j ≤ C) (hb : ∀ j < n, 0 ≤ b j ∧ b j ≤ C)
    (hδ : ∀ j < n, |a j - b j| ≤ δ) :
    |∏ j ∈ Finset.range n, a j - ∏ j ∈ Finset.range n, b j| ≤
      (n : ℝ) * C ^ (n - 1) * δ := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    have h1 : (∏ j ∈ Finset.range k, a j) * a k - (∏ j ∈ Finset.range k, b j) * b k =
        (∏ j ∈ Finset.range k, a j - ∏ j ∈ Finset.range k, b j) * a k +
        (∏ j ∈ Finset.range k, b j) * (a k - b k) := by ring
    rw [h1]
    have hpa := ih (fun j hj => ha j (Nat.lt_succ_of_lt hj))
      (fun j hj => hb j (Nat.lt_succ_of_lt hj))
      (fun j hj => hδ j (Nat.lt_succ_of_lt hj))
    have hpb : ∏ j ∈ Finset.range k, b j ≤ C ^ k := by
      calc ∏ j ∈ Finset.range k, b j
          ≤ ∏ _j ∈ Finset.range k, C :=
            finset_prod_le_prod _
              (fun j hj => (hb j (Nat.lt_succ_of_lt (Finset.mem_range.mp hj))).1)
              (fun j hj => (hb j (Nat.lt_succ_of_lt (Finset.mem_range.mp hj))).2)
        _ = C ^ k := by simp
    have hpb_nn : 0 ≤ ∏ j ∈ Finset.range k, b j :=
      Finset.prod_nonneg fun j hj => (hb j (Nat.lt_succ_of_lt (Finset.mem_range.mp hj))).1
    have hak := ha k (Nat.lt_succ_self k)
    have hδk := hδ k (Nat.lt_succ_self k)
    have hδ_nn : 0 ≤ δ := le_trans (abs_nonneg _) hδk
    calc |(∏ j ∈ Finset.range k, a j - ∏ j ∈ Finset.range k, b j) * a k +
          (∏ j ∈ Finset.range k, b j) * (a k - b k)|
        ≤ |(∏ j ∈ Finset.range k, a j - ∏ j ∈ Finset.range k, b j) * a k| +
          |(∏ j ∈ Finset.range k, b j) * (a k - b k)| := abs_add_le _ _
      _ = |∏ j ∈ Finset.range k, a j - ∏ j ∈ Finset.range k, b j| * a k +
          (∏ j ∈ Finset.range k, b j) * |a k - b k| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hak.1, abs_of_nonneg hpb_nn]
      _ ≤ ((k : ℝ) * C ^ (k - 1) * δ) * C + C ^ k * δ := by
          have hterm1 : |∏ j ∈ Finset.range k, a j - ∏ j ∈ Finset.range k, b j| * a k ≤
              ((k : ℝ) * C ^ (k - 1) * δ) * C :=
            mul_le_mul hpa hak.2 hak.1 (by positivity)
          have hterm2 : (∏ j ∈ Finset.range k, b j) * |a k - b k| ≤ C ^ k * δ :=
            mul_le_mul hpb hδk (abs_nonneg _) (pow_nonneg hC k)
          linarith
      _ ≤ ((k : ℝ) + 1) * C ^ k * δ := by
          cases k with
          | zero => simp
          | succ m =>
            have hpow : C ^ m * C = C ^ (m + 1) := by rw [pow_succ]
            push_cast
            have hC_pow : ((m : ℝ) + 1) * C ^ m * δ * C = ((m : ℝ) + 1) * C ^ (m + 1) * δ := by
              rw [← hpow]; ring
            nlinarith [hC_pow]
      _ = ((k + 1 : ℕ) : ℝ) * C ^ ((k + 1) - 1) * δ := by push_cast; simp

private lemma tendsto_singProd_of_tendsto {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {A : ℕ → E →L[ℝ] F} {T : E →L[ℝ] F} (hA : Tendsto A atTop (nhds T)) (n : ℕ) :
    Tendsto (fun m => singProd (A m) n) atTop (nhds (singProd T n)) := by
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
      (by simpa [dist_eq_norm] using hK m hm)

private lemma tendsto_sum_sq_singularValue_of_tendsto {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {A : ℕ → E →L[ℝ] F} {T : E →L[ℝ] F} (hA : Tendsto A atTop (nhds T)) (n : ℕ) :
    Tendsto (fun m => ∑ j ∈ Finset.range n, (singularValue (A m) j) ^ 2) atTop
      (nhds (∑ j ∈ Finset.range n, (singularValue T j) ^ 2)) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hstep : ∀ m, ∑ j ∈ Finset.range (k + 1), (singularValue (A m) j) ^ 2 =
        (∑ j ∈ Finset.range k, (singularValue (A m) j) ^ 2) + (singularValue (A m) k) ^ 2 :=
      fun m => Finset.sum_range_succ _ k
    have hstepT : ∑ j ∈ Finset.range (k + 1), (singularValue T j) ^ 2 =
        (∑ j ∈ Finset.range k, (singularValue T j) ^ 2) + (singularValue T k) ^ 2 :=
      Finset.sum_range_succ _ k
    simp_rw [hstep, hstepT]
    refine ih.add (Tendsto.pow ?_ 2)
    rw [Metric.tendsto_atTop] at hA ⊢
    intro ε hε
    obtain ⟨K, hK⟩ := hA ε hε
    refine ⟨K, fun m hm => ?_⟩
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (abs_singularValue_sub_le (A m) T k)
      (by simpa [dist_eq_norm] using hK m hm)

private def isomOfOrthonormal {N : ℕ} (f : Fin N → H₁) (hf : Orthonormal ℝ f) :
    Euc N →L[ℝ] H₁ :=
  LinearMap.mkContinuous
    { toFun := fun c : Euc N => ∑ i : Fin N, c i • f i
      map_add' := fun a b => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r a => by simp [smul_smul, Finset.smul_sum] }
    1
    (fun c => by
      rw [one_mul]
      have hsq : ‖∑ i : Fin N, c i • f i‖ ^ 2 = ‖c‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
        simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
          Real.norm_eq_abs, sq_abs]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single i]
        · rw [inner_orthonormal_self hf i]; ring
        · intro j _ hji
          rw [hf.2 hji]; ring
        · intro hi; exact absurd (Finset.mem_univ i) hi
      change ‖∑ i : Fin N, c i • f i‖ ≤ ‖c‖
      have h1 : 0 ≤ ‖∑ i : Fin N, c i • f i‖ := norm_nonneg _
      have h2 : 0 ≤ ‖c‖ := norm_nonneg _
      nlinarith)

omit [CompleteSpace H₁] [CompleteSpace H₂] in
private lemma singProd_comp_isomOfOrthonormal (S : H₁ →L[ℝ] H₂) {N : ℕ}
    (f : Fin N → H₁) (hf : Orthonormal ℝ f) :
    singProd (S.comp (isomOfOrthonormal f hf)) N =
      Real.sqrt (Matrix.det (Matrix.of fun i j : Fin N => ⟪S (f i), S (f j)⟫)) := by
  let U := isomOfOrthonormal f hf
  let SU := S.comp U
  set W : Submodule ℝ H₂ := LinearMap.range SU.toLinearMap
  have : FiniteDimensional ℝ W := LinearMap.finiteDimensional_range SU.toLinearMap
  have : W.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace W
  let SU_fin : Euc N →L[ℝ] W :=
    LinearMap.mkContinuous
      { toFun := fun c => ⟨SU c, ⟨c, rfl⟩⟩
        map_add' := fun a b => Subtype.ext (map_add SU a b)
        map_smul' := fun r a => Subtype.ext (map_smul SU r a) }
      ‖SU‖
      (fun c => SU.le_opNorm c)
  have hsing_eq : ∀ j, singularValue SU j = singularValue SU_fin j := by
    intro j
    have h1 : SU = W.subtypeL.comp SU_fin := by ext c; rfl
    have h2 : SU_fin = W.orthogonalProjectionOnto.comp SU := by
      ext c
      have hself := W.orthogonalProjectionOnto_mem_subspace_eq_self ⟨SU c, ⟨c, rfl⟩⟩
      exact (congrArg Subtype.val hself).symm
    refine le_antisymm ?_ ?_
    · rw [h1]
      have hn : ‖W.subtypeL‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by simp
      exact (singularValue_ideal_le _ _ _).trans (by nlinarith [singularValue_nonneg SU_fin j])
    · rw [h2]
      have hn : ‖W.orthogonalProjectionOnto‖ ≤ 1 := W.orthogonalProjectionOnto_norm_le
      exact (singularValue_ideal_le _ _ _).trans (by nlinarith [singularValue_nonneg SU j])
  have hsp_eq : singProd SU N = singProd SU_fin N := by
    unfold singProd; exact Finset.prod_congr rfl fun j _ => hsing_eq j
  change singProd SU N = _
  rw [hsp_eq]
  have hfinN : Module.finrank ℝ (Euc N) = N := by simp
  let e : OrthonormalBasis (Fin N) ℝ (Euc N) := EuclideanSpace.basisFun (Fin N) ℝ
  have hUe : ∀ i : Fin N, U (e i) = f i := by
    intro i
    change ∑ j : Fin N, (e i) j • f j = f i
    rw [Finset.sum_eq_single i]
    · simp [e, EuclideanSpace.basisFun_apply]
    · intro j _ hji
      simp [e, EuclideanSpace.basisFun_apply, hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hinner_e : ∀ k l : Fin N, ⟪SU_fin (e k), SU_fin (e l)⟫ = ⟪S (f k), S (f l)⟫ := by
    intro k l
    change ⟪S (U (e k)), S (U (e l))⟫ = _
    rw [hUe k, hUe l]
  have hle_gram : Real.sqrt (Matrix.det (Matrix.of fun i j : Fin N => ⟪S (f i), S (f j)⟫)) ≤
      singProd SU_fin N := by
    have h := sqrt_det_gram_le_singProd_finDim SU_fin (fun i => e i) e.orthonormal
    have hmat : (Matrix.of fun i j : Fin N => ⟪SU_fin (e i), SU_fin (e j)⟫) =
        Matrix.of fun i j : Fin N => ⟪S (f i), S (f j)⟫ := by
      ext i j; simp [hinner_e]
    rwa [hmat] at h
  have hge_gram : singProd SU_fin N ≤
      Real.sqrt (Matrix.det (Matrix.of fun i j : Fin N => ⟪S (f i), S (f j)⟫)) := by
    obtain ⟨g, hg_orth, hg_eq⟩ :=
      exists_orthonormal_sqrt_det_gram_eq_singProd_finDim SU_fin (le_of_eq hfinN.symm)
    rw [← hg_eq]
    let Q : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i k => ⟪e k, g i⟫
    have hQ_orth : Q * Q.transpose = 1 := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Q, Matrix.of_apply]
      have h1 : ⟪g i, g j⟫ = ∑ k : Fin N, ⟪e k, g i⟫ * ⟪e k, g j⟫ := by
        have hg1 : g i = ∑ k, ⟪e k, g i⟫ • e k := by
          simpa [OrthonormalBasis.repr_apply_apply] using (e.sum_repr' (g i)).symm
        conv_lhs => rw [hg1]
        simp only [sum_inner, real_inner_smul_left]
      rw [← h1]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]; exact inner_orthonormal_self hg_orth i
      · simp only [hij, ↓reduceIte]; exact hg_orth.2 hij
    have hdetQ : (Matrix.det Q) ^ 2 = 1 := by
      calc (Matrix.det Q) ^ 2 = Matrix.det Q * Matrix.det Q.transpose := by
            rw [Matrix.det_transpose, sq]
        _ = Matrix.det (Q * Q.transpose) := (Matrix.det_mul Q Q.transpose).symm
        _ = 1 := by rw [hQ_orth, Matrix.det_one]
    have hG_eq : (Matrix.of fun i j : Fin N => ⟪SU_fin (g i), SU_fin (g j)⟫) =
        Q * (Matrix.of fun k l : Fin N => ⟪S (f k), S (f l)⟫) * Q.transpose := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Q]
      have hgi : SU_fin (g i) = ∑ k : Fin N, ⟪e k, g i⟫ • SU_fin (e k) := by
        conv_lhs => rw [← e.sum_repr' (g i)]
        simp [map_sum, map_smul]
      have hgj : SU_fin (g j) = ∑ l : Fin N, ⟪e l, g j⟫ • SU_fin (e l) := by
        conv_lhs => rw [← e.sum_repr' (g j)]
        simp [map_sum, map_smul]
      rw [hgi, hgj, sum_inner]
      simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hinner_e k l]; ring
    rw [hG_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    have hmul : Matrix.det Q * Matrix.det (Matrix.of fun k l => ⟪S (f k), S (f l)⟫) * Matrix.det Q =
        (Matrix.det Q) ^ 2 * Matrix.det (Matrix.of fun k l => ⟪S (f k), S (f l)⟫) := by ring
    rw [hmul, hdetQ, one_mul]
  exact le_antisymm hge_gram hle_gram

/-- **Gram determinant bound for norm-limits of finite-rank operators**:
if `T` is a norm-limit of finite-rank operators and `√(det Gram(T f)) ≤ M` for every orthonormal
`N`-tuple `f : Fin N → H₁`, then `singProd T N ≤ M`! -/
theorem singProd_le_of_gram_det_le {T : H₁ →L[ℝ] H₂} (hT : ApproxFinRank T) {N : ℕ} {M : ℝ}
    (hM : 0 ≤ M)
    (hgram : ∀ f : Fin N → H₁, Orthonormal ℝ f →
      Real.sqrt (Matrix.det (Matrix.of fun i j : Fin N => ⟪T (f i), T (f j)⟫)) ≤ M) :
    singProd T N ≤ M := by
  by_cases hN0 : N = 0
  · subst hN0
    have h0 := hgram Fin.elim0 ⟨fun i => i.elim0, fun i => i.elim0⟩
    simpa [singProd] using h0
  choose F hF_fd hF_norm using fun m : ℕ => hT (1 / ((m : ℝ) + 1)) (by positivity)
  have hF_lim : Tendsto F atTop (nhds T) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
    refine ⟨K, fun m hm => ?_⟩
    rw [dist_comm, dist_eq_norm]
    calc ‖T - F m‖ < 1 / ((m : ℝ) + 1) := hF_norm m
      _ ≤ 1 / ((K : ℝ) + 1) := by gcongr
      _ < ε := by
          have h1 : 1 / ε < (K : ℝ) + 1 := lt_trans hK (by linarith)
          exact (div_lt_iff₀ (by positivity)).mpr (by
            have := (div_lt_iff₀ hε).mp h1; linarith)
  suffices hbound : ∀ ε > 0, singProd T N ≤ M + ε by
    by_contra hlt
    push Not at hlt
    have := hbound ((singProd T N - M) / 2) (by linarith)
    linarith
  intro ε hε
  set C0 : ℝ := (N : ℝ) * (‖T‖ + 1) ^ (N - 1) + 1
  have hC0_pos : 0 < C0 := by positivity
  obtain ⟨m, hm1, hm2⟩ : ∃ m : ℕ, ‖T - F m‖ < 1 ∧ C0 * ‖T - F m‖ < ε / 2 := by
    have hδ : 0 < min 1 (ε / (2 * C0)) := lt_min one_pos (by positivity)
    rw [Metric.tendsto_atTop] at hF_lim
    obtain ⟨m, hm⟩ := hF_lim (min 1 (ε / (2 * C0))) hδ
    have hdist : ‖T - F m‖ < min 1 (ε / (2 * C0)) := by
      simpa [dist_comm, dist_eq_norm] using hm m le_rfl
    refine ⟨m, lt_of_lt_of_le hdist (min_le_left _ _), ?_⟩
    have h2 : ‖T - F m‖ < ε / (2 * C0) := lt_of_lt_of_le hdist (min_le_right _ _)
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * C0)).mp h2
    linarith
  have hFm_norm : ‖F m‖ ≤ ‖T‖ + 1 := by
    have h1 : ‖F m‖ - ‖T‖ ≤ ‖F m - T‖ := norm_sub_norm_le _ _
    rw [norm_sub_rev] at h1
    linarith
  have hdiff1 : |singProd T N - singProd (F m) N| < ε / 2 := by
    have hstep := prod_lip_range N (singularValue T) (singularValue (F m)) (‖T‖ + 1) ‖T - F m‖
      (by positivity)
      (fun j _ => ⟨singularValue_nonneg T j,
        (SingularValuesBasic.singularValue_le_opNorm T j).trans (by linarith)⟩)
      (fun j _ => ⟨singularValue_nonneg (F m) j,
        (SingularValuesBasic.singularValue_le_opNorm (F m) j).trans hFm_norm⟩)
      (fun j _ => abs_singularValue_sub_le T (F m) j)
    have hstep' : |singProd T N - singProd (F m) N| ≤ C0 * ‖T - F m‖ :=
      hstep.trans (by nlinarith [norm_nonneg (T - F m)])
    exact lt_of_le_of_lt hstep' hm2
  obtain ⟨hV_fd, F_fin, hF_fin_val, _, hF_fin_sing⟩ :=
    exists_finDim_factor_of_finiteRank (hF_fd m)
  have : FiniteDimensional ℝ (LinearMap.range (F m).adjoint.toLinearMap) := hV_fd
  have : FiniteDimensional ℝ (LinearMap.range (F m).toLinearMap) := hF_fd m
  have hsp_Fm : singProd (F m) N = singProd F_fin N := by
    unfold singProd; exact Finset.prod_congr rfl fun j _ => hF_fin_sing j
  by_cases hNV : N ≤ Module.finrank ℝ (LinearMap.range (F m).adjoint.toLinearMap)
  · obtain ⟨fV, hfV_orth, hfV_eq⟩ := exists_orthonormal_sqrt_det_gram_eq_singProd_finDim F_fin hNV
    let f : Fin N → H₁ := fun i => (fV i : H₁)
    have hf_orth : Orthonormal ℝ f := hfV_orth
    let U := isomOfOrthonormal f hf_orth
    have hU_norm : ‖U‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
    have hsp_FU : singProd ((F m).comp U) N = singProd (F m) N := by
      rw [singProd_comp_isomOfOrthonormal (F m) f hf_orth, hsp_Fm, ← hfV_eq]
      congr 2; ext i j
      simp only [Matrix.of_apply, f, ← hF_fin_val]
      rfl
    have hsp_TU : singProd (T.comp U) N ≤ M := by
      rw [singProd_comp_isomOfOrthonormal T f hf_orth]
      exact hgram f hf_orth
    have hdiff2 : |singProd ((F m).comp U) N - singProd (T.comp U) N| < ε / 2 := by
      have hFU_norm : ‖(F m).comp U‖ ≤ ‖T‖ + 1 :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans (by nlinarith [norm_nonneg (F m)])
      have hTU_norm : ‖T.comp U‖ ≤ ‖T‖ + 1 :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans (by nlinarith [norm_nonneg T])
      have hsubU : ‖(F m).comp U - T.comp U‖ ≤ ‖T - F m‖ := by
        have heq : (F m).comp U - T.comp U = (F m - T).comp U := by ext c; simp
        rw [heq]
        calc ‖(F m - T).comp U‖ ≤ ‖F m - T‖ * ‖U‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ ‖F m - T‖ * 1 := mul_le_mul_of_nonneg_left hU_norm (norm_nonneg _)
          _ = ‖T - F m‖ := by rw [mul_one, norm_sub_rev]
      have hstep := prod_lip_range N (singularValue ((F m).comp U)) (singularValue (T.comp U))
        (‖T‖ + 1) ‖T - F m‖ (by positivity)
        (fun j _ => ⟨singularValue_nonneg _ j,
          (SingularValuesBasic.singularValue_le_opNorm _ j).trans hFU_norm⟩)
        (fun j _ => ⟨singularValue_nonneg _ j,
          (SingularValuesBasic.singularValue_le_opNorm _ j).trans hTU_norm⟩)
        (fun j _ => (abs_singularValue_sub_le _ _ j).trans hsubU)
      have hstep' : |singProd ((F m).comp U) N - singProd (T.comp U) N| ≤
          C0 * ‖T - F m‖ := hstep.trans (by nlinarith [norm_nonneg (T - F m)])
      exact lt_of_le_of_lt hstep' hm2
    have h1 := (abs_lt.mp hdiff1).2
    have h2 := (abs_lt.mp hdiff2).2
    linarith
  · have hzero : singProd (F m) N = 0 := by
      rw [hsp_Fm]
      unfold singProd
      refine Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.lt_of_not_le hNV)) ?_
      rw [singularValue_eq_linearMap_singularValues,
        F_fin.toLinearMap.singularValues_of_finrank_le le_rfl]
    have h1 := (abs_lt.mp hdiff1).2
    linarith

omit [CompleteSpace H₃] in
/-- **Horn product inequality for compositions with a norm-limit of finite-rank operators**:
`singProd (A.comp B) n ≤ singProd A n * singProd B n` whenever `ApproxFinRank B`. -/
theorem singProd_comp_le_of_approxFinRank (A : H₂ →L[ℝ] H₃) {B : H₁ →L[ℝ] H₂}
    (hB : ApproxFinRank B) (n : ℕ) :
    singProd (A.comp B) n ≤ singProd A n * singProd B n := by
  have hfin : ∀ (F : H₁ →L[ℝ] H₂), FiniteDimensional ℝ (LinearMap.range F.toLinearMap) →
      singProd (A.comp F) n ≤ singProd A n * singProd F n := by
    intro F hF
    let V := LinearMap.range F.adjoint.toLinearMap
    let W := LinearMap.range F.toLinearMap
    obtain ⟨hV_fd, F_fin, hF_fin_val, _, hF_sing⟩ :=
      exists_finDim_factor_of_finiteRank hF
    have : FiniteDimensional ℝ V := hV_fd
    have : FiniteDimensional ℝ W := hF
    have : V.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace V
    have : W.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace W
    set Z : Submodule ℝ H₃ := LinearMap.range (A.comp W.subtypeL).toLinearMap
    have : FiniteDimensional ℝ Z := LinearMap.finiteDimensional_range (A.comp W.subtypeL).toLinearMap
    have : Z.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace Z
    let A_fin : W →L[ℝ] Z :=
      LinearMap.mkContinuous
        { toFun := fun w => ⟨A (w : H₂), ⟨w, rfl⟩⟩
          map_add' := fun u v => Subtype.ext (map_add A _ _)
          map_smul' := fun c u => Subtype.ext (map_smul A c _) }
        ‖A‖
        (fun w => A.le_opNorm (w : H₂))
    have hF_proj : ∀ x : H₁, F x = (F_fin (V.orthogonalProjectionOnto x) : H₂) := by
      intro x
      rw [hF_fin_val]
      have hker : x - (V.orthogonalProjectionOnto x : H₁) ∈ Vᗮ :=
        V.sub_starProjection_mem_orthogonal x
      have hdiff : F (x - (V.orthogonalProjectionOnto x : H₁)) = 0 := by
        apply ext_inner_left ℝ
        intro y
        rw [inner_zero_right, ← ContinuousLinearMap.adjoint_inner_left]
        exact hker (F.adjoint y) ⟨y, rfl⟩
      rw [map_sub, sub_eq_zero] at hdiff
      exact hdiff
    have hAF_eq : ∀ j, singularValue (A.comp F) j ≤ singularValue (A_fin.comp F_fin) j := by
      intro j
      have hfact : A.comp F = Z.subtypeL.comp ((A_fin.comp F_fin).comp V.orthogonalProjectionOnto) := by
        ext x
        change A (F x) = A (F_fin (V.orthogonalProjectionOnto x) : H₂)
        rw [← hF_proj x]
      rw [hfact]
      have h1 : ‖Z.subtypeL‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by simp
      have h2 : ‖V.orthogonalProjectionOnto‖ ≤ 1 := V.orthogonalProjectionOnto_norm_le
      calc singularValue (Z.subtypeL.comp ((A_fin.comp F_fin).comp V.orthogonalProjectionOnto)) j
          ≤ ‖Z.subtypeL‖ * singularValue ((A_fin.comp F_fin).comp V.orthogonalProjectionOnto) j :=
            singularValue_ideal_le _ _ _
        _ ≤ 1 * (singularValue (A_fin.comp F_fin) j * ‖V.orthogonalProjectionOnto‖) :=
            mul_le_mul h1 (singularValue_comp_right_le _ _ _) (singularValue_nonneg _ _) zero_le_one
        _ ≤ singularValue (A_fin.comp F_fin) j := by
            nlinarith [singularValue_nonneg (A_fin.comp F_fin) j]
    have hA_le : ∀ j, singularValue A_fin j ≤ singularValue A j := by
      intro j
      have hfact : A_fin = Z.orthogonalProjectionOnto.comp (A.comp W.subtypeL) := by
        ext w
        have hself := Z.orthogonalProjectionOnto_mem_subspace_eq_self ⟨A (w : H₂), ⟨w, rfl⟩⟩
        exact (congrArg Subtype.val hself).symm
      rw [hfact]
      have h1 : ‖Z.orthogonalProjectionOnto‖ ≤ 1 := Z.orthogonalProjectionOnto_norm_le
      have h2 : ‖W.subtypeL‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by simp
      calc singularValue (Z.orthogonalProjectionOnto.comp (A.comp W.subtypeL)) j
          ≤ ‖Z.orthogonalProjectionOnto‖ * singularValue (A.comp W.subtypeL) j :=
            singularValue_ideal_le _ _ _
        _ ≤ 1 * (singularValue A j * ‖W.subtypeL‖) :=
            mul_le_mul h1 (singularValue_comp_right_le _ _ _) (singularValue_nonneg _ _) zero_le_one
        _ ≤ singularValue A j := by nlinarith [singularValue_nonneg A j]
    calc singProd (A.comp F) n
        ≤ singProd (A_fin.comp F_fin) n :=
          finset_prod_le_prod _ (fun j _ => singularValue_nonneg _ j) (fun j _ => hAF_eq j)
      _ ≤ singProd A_fin n * singProd F_fin n := singProd_comp_le_finDim A_fin F_fin n
      _ ≤ singProd A n * singProd F n := by
          have h1 : singProd A_fin n ≤ singProd A n :=
            finset_prod_le_prod _ (fun j _ => singularValue_nonneg _ j) (fun j _ => hA_le j)
          have h2 : singProd F_fin n = singProd F n := by
            unfold singProd; exact Finset.prod_congr rfl fun j _ => (hF_sing j).symm
          rw [h2]
          exact mul_le_mul_of_nonneg_right h1
            (Finset.prod_nonneg fun j _ => singularValue_nonneg _ j)
  choose F hF_fd hF_norm using fun m : ℕ => hB (1 / ((m : ℝ) + 1)) (by positivity)
  have hF_lim : Tendsto F atTop (nhds B) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
    refine ⟨K, fun m hm => ?_⟩
    rw [dist_comm, dist_eq_norm]
    calc ‖B - F m‖ < 1 / ((m : ℝ) + 1) := hF_norm m
      _ ≤ 1 / ((K : ℝ) + 1) := by gcongr
      _ < ε := by
          have h1 : 1 / ε < (K : ℝ) + 1 := lt_trans hK (by linarith)
          exact (div_lt_iff₀ (by positivity)).mpr (by
            have := (div_lt_iff₀ hε).mp h1; linarith)
  have hAF_lim : Tendsto (fun m => A.comp (F m)) atTop (nhds (A.comp B)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    rw [Metric.tendsto_atTop] at hF_lim
    obtain ⟨K, hK⟩ := hF_lim (ε / (‖A‖ + 1)) (by positivity)
    refine ⟨K, fun m hm => ?_⟩
    rw [dist_eq_norm]
    have heq : A.comp (F m) - A.comp B = A.comp (F m - B) := by ext x; simp
    rw [heq]
    calc ‖A.comp (F m - B)‖ ≤ ‖A‖ * ‖F m - B‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (‖A‖ + 1) * ‖F m - B‖ := by nlinarith [norm_nonneg (F m - B)]
      _ < (‖A‖ + 1) * (ε / (‖A‖ + 1)) := by
          have h1 : ‖F m - B‖ < ε / (‖A‖ + 1) := by simpa [dist_eq_norm] using hK m hm
          exact mul_lt_mul_of_pos_left h1 (by positivity)
      _ = ε := by field_simp
  exact le_of_tendsto_of_tendsto (tendsto_singProd_of_tendsto hAF_lim n)
    (tendsto_const_nhds.mul (tendsto_singProd_of_tendsto hF_lim n))
    (Eventually.of_forall fun m => hfin (F m) (hF_fd m))

/-- **Hilbert–Schmidt Chebyshev bound**: if for every finite orthonormal family `f : Fin m → H₁`,
`∑ i, ‖T (f i)‖² ≤ M²` (with `0 ≤ M`), and `ApproxFinRank T`, then for every `n : ℕ`:
`singularValue T n ≤ M / √(n + 1)` and `∑ j < m, (singularValue T j)² ≤ M²`. -/
theorem sum_sq_singularValue_le_of_hs {T : H₁ →L[ℝ] H₂} (hT : ApproxFinRank T) {M : ℝ}
    (hM : 0 ≤ M)
    (hhs : ∀ (m : ℕ) (f : Fin m → H₁), Orthonormal ℝ f → ∑ i : Fin m, ‖T (f i)‖ ^ 2 ≤ M ^ 2) :
    (∀ m : ℕ, ∑ j ∈ Finset.range m, (singularValue T j) ^ 2 ≤ M ^ 2) ∧
    (∀ n : ℕ, singularValue T n ≤ M / Real.sqrt ((n : ℝ) + 1)) := by
  have hsum : ∀ m : ℕ, ∑ j ∈ Finset.range m, (singularValue T j) ^ 2 ≤ M ^ 2 := by
    intro m
    choose F hF_fd hF_norm using fun k : ℕ => hT (1 / ((k : ℝ) + 1)) (by positivity)
    have hF_lim : Tendsto F atTop (nhds T) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
      refine ⟨K, fun k hk => ?_⟩
      rw [dist_comm, dist_eq_norm]
      calc ‖T - F k‖ < 1 / ((k : ℝ) + 1) := hF_norm k
        _ ≤ 1 / ((K : ℝ) + 1) := by gcongr
        _ < ε := by
            have h1 : 1 / ε < (K : ℝ) + 1 := lt_trans hK (by linarith)
            exact (div_lt_iff₀ (by positivity)).mpr (by
              have := (div_lt_iff₀ hε).mp h1; linarith)
    have hlim_sum := tendsto_sum_sq_singularValue_of_tendsto hF_lim m
    have hfin_m : ∀ k : ℕ,
        ∑ j ∈ Finset.range m, (singularValue (F k) j) ^ 2 ≤
          (M + Real.sqrt m * ‖T - F k‖) ^ 2 := by
      intro k
      obtain ⟨hV_fd, F_fin, hF_fin_val, _, hF_sing⟩ :=
        exists_finDim_factor_of_finiteRank (hF_fd k)
      have : FiniteDimensional ℝ (LinearMap.range (F k).adjoint.toLinearMap) := hV_fd
      have : FiniteDimensional ℝ (LinearMap.range (F k).toLinearMap) := hF_fd k
      set d := Module.finrank ℝ (LinearMap.range (F k).adjoint.toLinearMap)
      set r := min m d
      set hS := F_fin.toLinearMap.isSymmetric_adjoint_comp_self
      set b := hS.eigenvectorBasis rfl
      let f : Fin r → H₁ := fun i => (b ⟨i.1, lt_of_lt_of_le i.2 (min_le_right m d)⟩ : H₁)
      have hf_orth : Orthonormal ℝ f :=
        b.orthonormal.comp (fun i : Fin r => ⟨i.1, lt_of_lt_of_le i.2 (min_le_right m d)⟩)
          (fun i j h => Fin.ext (by simpa using congrArg Fin.val h))
      have hsum_eq : ∑ j ∈ Finset.range m, (singularValue (F k) j) ^ 2 =
          ∑ i : Fin r, ‖F k (f i)‖ ^ 2 := by
        have hsplit : Finset.range m = Finset.range r ∪ ((Finset.range m) \ Finset.range r) := by
          ext j; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_sdiff]
          constructor
          · intro hj; by_cases hjr : j < r; exact Or.inl hjr; exact Or.inr ⟨hj, hjr⟩
          · rintro (hjr | ⟨hj, _⟩); exact lt_of_lt_of_le hjr (min_le_left m d); exact hj
        rw [hsplit, Finset.sum_union Finset.disjoint_sdiff]
        have htail : ∑ j ∈ (Finset.range m) \ Finset.range r, (singularValue (F k) j) ^ 2 = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hj
          have hge_d : d ≤ j := by omega
          rw [hF_sing j, singularValue_eq_linearMap_singularValues,
            F_fin.toLinearMap.singularValues_of_finrank_le hge_d, zero_pow two_ne_zero]
        rw [htail, add_zero, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hi_lt : i.1 < d := lt_of_lt_of_le i.2 (min_le_right m d)
        rw [hF_sing i.1, singularValue_eq_linearMap_singularValues,
          F_fin.toLinearMap.sq_singularValues_of_lt rfl hi_lt]
        have h1 : ‖F_fin (b ⟨i.1, hi_lt⟩)‖ ^ 2 = hS.eigenvalues rfl ⟨i.1, hi_lt⟩ := by
          rw [← real_inner_self_eq_norm_sq, inner_apply_eigenvectorBasis]; simp
        rw [← h1]
        change ‖(F_fin (b ⟨i.1, hi_lt⟩) : H₂)‖ ^ 2 = _
        rw [hF_fin_val]
      rw [hsum_eq]
      have htri : ∀ i : Fin r, ‖F k (f i)‖ ≤ ‖T (f i)‖ + ‖T - F k‖ := fun i => by
        calc ‖F k (f i)‖ = ‖T (f i) - (T - F k) (f i)‖ := by simp
          _ ≤ ‖T (f i)‖ + ‖(T - F k) (f i)‖ := norm_sub_le _ _
          _ ≤ ‖T (f i)‖ + ‖T - F k‖ * ‖f i‖ := by gcongr; exact (T - F k).le_opNorm _
          _ = ‖T (f i)‖ + ‖T - F k‖ := by rw [hf_orth.1 i, mul_one]
      have hcs : ∑ i : Fin r, ‖T (f i)‖ * ‖T - F k‖ ≤
          Real.sqrt (∑ i : Fin r, ‖T (f i)‖ ^ 2) * Real.sqrt (∑ _i : Fin r, ‖T - F k‖ ^ 2) := by
        have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin r))
          (fun i => ‖T (f i)‖) (fun _ => ‖T - F k‖)
        have hnn : 0 ≤ ∑ i : Fin r, ‖T (f i)‖ * ‖T - F k‖ :=
          Finset.sum_nonneg fun i _ => by positivity
        rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _), ← Real.sqrt_sq hnn]
        exact Real.sqrt_le_sqrt h1
      have hTf : ∑ i : Fin r, ‖T (f i)‖ ^ 2 ≤ M ^ 2 := hhs r f hf_orth
      have hTf_sqrt : Real.sqrt (∑ i : Fin r, ‖T (f i)‖ ^ 2) ≤ M := by
        rw [← Real.sqrt_sq hM]; exact Real.sqrt_le_sqrt hTf
      have hr_le : (r : ℝ) ≤ (m : ℝ) := by exact_mod_cast min_le_left m d
      have herr_sum : ∑ _i : Fin r, ‖T - F k‖ ^ 2 ≤ (m : ℝ) * ‖T - F k‖ ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hr_le (sq_nonneg _)
      have herr_sqrt : Real.sqrt (∑ _i : Fin r, ‖T - F k‖ ^ 2) ≤ Real.sqrt m * ‖T - F k‖ := by
        calc Real.sqrt (∑ _i : Fin r, ‖T - F k‖ ^ 2)
            ≤ Real.sqrt ((m : ℝ) * ‖T - F k‖ ^ 2) := Real.sqrt_le_sqrt herr_sum
          _ = Real.sqrt m * Real.sqrt (‖T - F k‖ ^ 2) := Real.sqrt_mul (Nat.cast_nonneg m) _
          _ = Real.sqrt m * ‖T - F k‖ := by rw [Real.sqrt_sq (norm_nonneg _)]
      have hsq_exp : ∑ i : Fin r, ‖F k (f i)‖ ^ 2 ≤
          (∑ i : Fin r, ‖T (f i)‖ ^ 2) + 2 * (∑ i : Fin r, ‖T (f i)‖ * ‖T - F k‖) +
            ∑ _i : Fin r, ‖T - F k‖ ^ 2 := by
        have hstep : ∀ i : Fin r, ‖F k (f i)‖ ^ 2 ≤
            ‖T (f i)‖ ^ 2 + 2 * (‖T (f i)‖ * ‖T - F k‖) + ‖T - F k‖ ^ 2 := fun i => by
          have h1 := htri i
          nlinarith [norm_nonneg (F k (f i)), norm_nonneg (T (f i)), norm_nonneg (T - F k)]
        calc ∑ i : Fin r, ‖F k (f i)‖ ^ 2
            ≤ ∑ i : Fin r, (‖T (f i)‖ ^ 2 + 2 * (‖T (f i)‖ * ‖T - F k‖) + ‖T - F k‖ ^ 2) :=
              Finset.sum_le_sum fun i _ => hstep i
          _ = (∑ i : Fin r, ‖T (f i)‖ ^ 2) + 2 * (∑ i : Fin r, ‖T (f i)‖ * ‖T - F k‖) +
                ∑ _i : Fin r, ‖T - F k‖ ^ 2 := by
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hmul_cs : Real.sqrt (∑ i : Fin r, ‖T (f i)‖ ^ 2) *
            Real.sqrt (∑ _i : Fin r, ‖T - F k‖ ^ 2) ≤ M * (Real.sqrt m * ‖T - F k‖) :=
        mul_le_mul hTf_sqrt herr_sqrt (Real.sqrt_nonneg _) hM
      have hmsq : (Real.sqrt m * ‖T - F k‖) ^ 2 = (m : ℝ) * ‖T - F k‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
      nlinarith
    have hrhs_lim : Tendsto (fun k => (M + Real.sqrt m * ‖T - F k‖) ^ 2) atTop (nhds (M ^ 2)) := by
      have hnorm0 : Tendsto (fun k => ‖T - F k‖) atTop (nhds 0) := by
        have hsub : Tendsto (fun k => T - F k) atTop (nhds (T - T)) :=
          tendsto_const_nhds.sub hF_lim
        simpa using hsub.norm
      simpa using (tendsto_const_nhds.add (tendsto_const_nhds.mul hnorm0)).pow 2
    exact le_of_tendsto_of_tendsto hlim_sum hrhs_lim (Eventually.of_forall hfin_m)
  refine ⟨hsum, fun n => ?_⟩
  have h1 := hsum (n + 1)
  have hlow : ((n : ℝ) + 1) * (singularValue T n) ^ 2 ≤
      ∑ j ∈ Finset.range (n + 1), (singularValue T j) ^ 2 := by
    calc ((n : ℝ) + 1) * (singularValue T n) ^ 2
        = ∑ _j ∈ Finset.range (n + 1), (singularValue T n) ^ 2 := by
          simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.range (n + 1), (singularValue T j) ^ 2 := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hanti : singularValue T n ≤ singularValue T j := singularValue_antitone T hle
          exact pow_le_pow_left₀ (singularValue_nonneg T n) hanti 2
  have hsq_le : (singularValue T n) ^ 2 ≤ M ^ 2 / ((n : ℝ) + 1) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hsqrt_le := Real.sqrt_le_sqrt hsq_le
  rw [Real.sqrt_sq (singularValue_nonneg T n), Real.sqrt_div (sq_nonneg M), Real.sqrt_sq hM] at hsqrt_le
  exact hsqrt_le

end HilbertGeneral

end SlabTransmission.SingularValuesFinDim
end
