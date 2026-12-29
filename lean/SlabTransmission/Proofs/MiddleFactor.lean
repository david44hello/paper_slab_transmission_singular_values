-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SlabTransmission.Defs.Statements
public import SlabTransmission.Proofs.EndOperators
public import SlabTransmission.Proofs.Rearrangement

@[expose] public section

open MeasureTheory Set Filter Topology Real Classical
open scoped ENNReal ContDiff RealInnerProductSpace

noncomputable section

namespace SlabTransmission.MiddleFactor

open SlabTransmission.SingularValuesBasic
open SlabTransmission.SingularValuesFinDim
open SlabTransmission.EndComparison
open SlabTransmission.EndPositivity
open SlabTransmission.EndOperators
open SlabTransmission.BoxEigenbasis
open SlabTransmission.BoxPairing
open SlabTransmission.BoxFreeLimit
open SlabTransmission.FreeSlab
open SlabTransmission.Rearrangement

private lemma l2Section_inner_smul_left {k : ℕ} {S : Set (Euc k)} (r : ℝ) (x y : L2Section k S) :
    ⟪r • x, y⟫ = r * ⟪x, y⟫ := real_inner_smul_left x y r

private lemma l2Section_inner_smul_right {k : ℕ} {S : Set (Euc k)} (r : ℝ) (x y : L2Section k S) :
    ⟪x, r • y⟫ = r * ⟪x, y⟫ := real_inner_smul_right x y r

/-! ## Section 1: Singular values of `Y^* Y`, powers `B^q`, and Hilbert–Schmidt projection bounds -/

section OperatorLemmas

variable {H H₁ H₂ H₃ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
  [NormedAddCommGroup H₃] [InnerProductSpace ℝ H₃]

/-- In finite dimensions, a self-adjoint positive semidefinite operator `S` satisfies
`singularValue (S ^ q) n = if h : n < finrank H then (μ ⟨n, h⟩) ^ q else 0`. -/
lemma singularValue_pow_eq_eigenvalue_finDim [FiniteDimensional ℝ H]
    (S : H →L[ℝ] H) (hS_sa : S.adjoint = S) (hS_pos : ∀ x : H, 0 ≤ ⟪x, S x⟫)
    (q : ℕ) (_hq : 1 ≤ q) (n : ℕ) :
    let hSym : S.toLinearMap.IsSymmetric := fun x y => by
      change ⟪S x, y⟫ = ⟪x, S y⟫
      rw [← ContinuousLinearMap.adjoint_inner_right, hS_sa]
    singularValue (S ^ q) n =
      if h : n < Module.finrank ℝ H then (hSym.eigenvalues rfl ⟨n, h⟩) ^ q else 0 := by
  intro hSym
  set d := Module.finrank ℝ H
  let e : OrthonormalBasis (Fin d) ℝ H := hSym.eigenvectorBasis rfl
  let μ : Fin d → ℝ := hSym.eigenvalues rfl
  have hμ_nn : ∀ i : Fin d, 0 ≤ μ i := fun i => by
    have h1 := hS_pos (e i)
    have h2 : S (e i) = (μ i) • e i := hSym.apply_eigenvectorBasis rfl i
    rw [h2, real_inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 i, one_pow, mul_one] at h1
    exact h1
  have hpow_eig : ∀ (m : ℕ) (i : Fin d), (S ^ m) (e i) = (μ i ^ m) • e i := by
    intro m i
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ']
      change S ((S ^ m) (e i)) = _
      rw [ih, map_smul]
      have h2 : S (e i) = (μ i) • e i := hSym.apply_eigenvectorBasis rfl i
      rw [h2, smul_smul, pow_succ']
      congr 1; ring
  have hnorm_sq : ∀ x : H, ‖(S ^ q) x‖ ^ 2 = ∑ i : Fin d, (e.repr x i) ^ 2 * (μ i ^ q) ^ 2 := by
    intro x
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => rw [← e.sum_repr x]
    simp only [map_sum, map_smul, hpow_eig, smul_smul, sum_inner, inner_sum,
      real_inner_smul_left, real_inner_smul_right]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · rw [real_inner_self_eq_norm_sq, e.orthonormal.1 i, one_pow, mul_one]; ring
    · intro j _ hji
      rw [e.orthonormal.2 hji, mul_zero, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  by_cases hnd : n < d
  · rw [dif_pos hnd]
    have hval_nn : 0 ≤ (μ ⟨n, hnd⟩) ^ q := pow_nonneg (hμ_nn _) q
    apply le_antisymm
    · let P_lin : H →ₗ[ℝ] H :=
        { toFun := fun x => ∑ i : Fin d, (if (i : ℕ) < n then e.repr x i else 0) • e i
          map_add' := fun x y => by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            split_ifs <;> simp [add_smul]
          map_smul' := fun c x => by
            simp only [RingHom.id_apply, Finset.smul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            split_ifs <;> simp [mul_smul] }
      let F : H →L[ℝ] H := ((S ^ q).toLinearMap ∘ₗ P_lin).toContinuousLinearMap
      let fGen : Fin n → H := fun j => (S ^ q) (e ⟨j.1, j.2.trans hnd⟩)
      have hsub : LinearMap.range F.toLinearMap ≤ Submodule.span ℝ (Set.range fGen) := by
        rintro _ ⟨x, rfl⟩
        change (S ^ q) (∑ i : Fin d, (if (i : ℕ) < n then e.repr x i else 0) • e i) ∈ _
        rw [map_sum]
        refine Submodule.sum_mem _ fun i _ => ?_
        split_ifs with hi
        · rw [map_smul]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i.1, hi⟩, rfl⟩)
        · simp
      have hrankF : Module.finrank ℝ (LinearMap.range F.toLinearMap) ≤ n := by
        calc Module.finrank ℝ (LinearMap.range F.toLinearMap)
            ≤ Module.finrank ℝ ↥(Submodule.span ℝ (Set.range fGen)) := Submodule.finrank_mono hsub
          _ ≤ (Set.range fGen).toFinset.card := finrank_span_le_card _
          _ = (Finset.univ.image fGen).card := by rw [Set.toFinset_range]
          _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
          _ = n := Finset.card_fin n
      refine (singularValue_le_opNorm_sub inferInstance hrankF).trans ?_
      refine ContinuousLinearMap.opNorm_le_bound _ hval_nn fun x => ?_
      let y : H := ∑ i : Fin d, (if n ≤ (i : ℕ) then e.repr x i else 0) • e i
      have hxy : x - P_lin x = y := by
        have hx_sum : x = ∑ i : Fin d, (e.repr x i) • e i := (e.sum_repr x).symm
        calc x - P_lin x
            = (∑ i : Fin d, (e.repr x i) • e i) -
              (∑ i : Fin d, (if (i : ℕ) < n then e.repr x i else 0) • e i) := by rw [← hx_sum]; rfl
          _ = y := by
              dsimp only [y]; rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              by_cases hi : (i : ℕ) < n
              · simp [hi, Nat.not_le.mpr hi]
              · simp [hi, Nat.not_lt.mp hi]
      have hTFx : (S ^ q - F) x = (S ^ q) y := by
        change (S ^ q) x - (S ^ q) (P_lin x) = (S ^ q) y; rw [← map_sub, hxy]
      have hy_repr : ∀ i : Fin d, e.repr y i = if n ≤ (i : ℕ) then e.repr x i else 0 := fun i => by
        have h1 : y = e.repr.symm (WithLp.toLp 2 fun j : Fin d =>
            if n ≤ (j : ℕ) then e.repr x j else 0) := by
          rw [← OrthonormalBasis.sum_repr_symm]
        rw [h1, LinearIsometryEquiv.apply_symm_apply]
      have hsq : ‖(S ^ q - F) x‖ ^ 2 ≤ ((μ ⟨n, hnd⟩) ^ q * ‖x‖) ^ 2 := by
        rw [hTFx, hnorm_sq y, mul_pow]
        have hx_norm : ‖x‖ ^ 2 = ∑ i : Fin d, (e.repr x i) ^ 2 := by
          have := e.repr.norm_map x
          rw [← this, EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
        rw [hx_norm, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [hy_repr i]
        split_ifs with hni
        · have hle : μ i ≤ μ ⟨n, hnd⟩ := hSym.eigenvalues_antitone rfl (Fin.mk_le_mk.mpr hni)
          have hpow_le : (μ i ^ q) ^ 2 ≤ ((μ ⟨n, hnd⟩) ^ q) ^ 2 :=
            pow_le_pow_left₀ (pow_nonneg (hμ_nn i) q) (pow_le_pow_left₀ (hμ_nn i) hle q) 2
          nlinarith [sq_nonneg (e.repr x i)]
        · simp only [zero_pow two_ne_zero, zero_mul]
          positivity
      nlinarith [norm_nonneg ((S ^ q - F) x), mul_nonneg hval_nn (norm_nonneg x)]
    · refine le_csInf ⟨‖S ^ q‖, 0,
          by rw [show LinearMap.range (0 : H →L[ℝ] H).toLinearMap = ⊥ by ext; simp]; infer_instance,
          by rw [show LinearMap.range (0 : H →L[ℝ] H).toLinearMap = ⊥ by ext; simp]; simp, by simp⟩ ?_
      rintro r ⟨F, _, hrankF, hFr⟩
      let U : Submodule ℝ H := Submodule.span ℝ (Set.range fun j : Fin (n + 1) => e ⟨j.1, by omega⟩)
      have hU_dim : Module.finrank ℝ U = n + 1 := by
        have hli : LinearIndependent ℝ (fun j : Fin (n + 1) => e ⟨j.1, by omega⟩) :=
          e.orthonormal.linearIndependent.comp _ (fun i j h => Fin.ext (by simpa using congrArg Fin.val h))
        rw [finrank_span_eq_card hli, Fintype.card_fin]
      let restrictF : U →ₗ[ℝ] LinearMap.range F.toLinearMap :=
        { toFun := fun u => ⟨F u.1, ⟨u.1, rfl⟩⟩
          map_add' := fun a b => Subtype.ext (map_add F _ _)
          map_smul' := fun c a => Subtype.ext (map_smul F c _) }
      have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker restrictF) := by
        have h := LinearMap.finrank_range_add_finrank_ker restrictF
        have hr1 : Module.finrank ℝ (LinearMap.range restrictF) ≤ n :=
          (Submodule.finrank_le _).trans hrankF
        omega
      have hker_ne : LinearMap.ker restrictF ≠ ⊥ := fun hbot => by
        rw [hbot, finrank_bot] at hker_pos; omega
      obtain ⟨u, hu_ker, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
      have hx_ne : (u : H) ≠ 0 := fun h => hu_ne (Subtype.ext h)
      have hFx0 : F (u : H) = 0 := congrArg Subtype.val hu_ker
      have hu_repr : ∀ i : Fin d, n < (i : ℕ) → e.repr (u : H) i = 0 := by
        have hmem : (u : H) ∈ U := u.2
        refine Submodule.span_induction (p := fun z _ => ∀ i : Fin d, n < (i : ℕ) → e.repr z i = 0)
          ?_ ?_ ?_ ?_ hmem
        · rintro _ ⟨j, rfl⟩ i hi
          rw [e.repr_apply_apply]
          have hne : i ≠ ⟨j.1, by omega⟩ := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          exact e.orthonormal.2 hne
        · intro i _; simp
        · intro a b _ _ ha hb i hi; rw [map_add, PiLp.add_apply, ha i hi, hb i hi, add_zero]
        · intro c a _ ha i hi; rw [map_smul, PiLp.smul_apply, ha i hi, smul_zero]
      have hsq : ((μ ⟨n, hnd⟩) ^ q * ‖(u : H)‖) ^ 2 ≤ ‖(S ^ q) (u : H)‖ ^ 2 := by
        rw [hnorm_sq (u : H), mul_pow]
        have hu_norm : ‖(u : H)‖ ^ 2 = ∑ i : Fin d, (e.repr (u : H) i) ^ 2 := by
          have := e.repr.norm_map (u : H)
          rw [← this, EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
        rw [hu_norm, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases hi : (i : ℕ) ≤ n
        · have hge : μ ⟨n, hnd⟩ ≤ μ i := hSym.eigenvalues_antitone rfl (Fin.mk_le_mk.mpr hi)
          have hpow_ge : ((μ ⟨n, hnd⟩) ^ q) ^ 2 ≤ (μ i ^ q) ^ 2 :=
            pow_le_pow_left₀ (pow_nonneg (hμ_nn _) q) (pow_le_pow_left₀ (hμ_nn _) hge q) 2
          nlinarith [sq_nonneg (e.repr (u : H) i)]
        · rw [hu_repr i (Nat.lt_of_not_ge hi)]; simp
      have hle_u : (μ ⟨n, hnd⟩) ^ q * ‖(u : H)‖ ≤ ‖(S ^ q - F) (u : H)‖ := by
        have h1 : (S ^ q - F) (u : H) = (S ^ q) (u : H) := by simp [hFx0]
        rw [h1]
        nlinarith [norm_nonneg ((S ^ q) (u : H)), mul_nonneg hval_nn (norm_nonneg (u : H))]
      have hpos_u : 0 < ‖(u : H)‖ := norm_pos_iff.mpr hx_ne
      have hle_op : (μ ⟨n, hnd⟩) ^ q ≤ ‖S ^ q - F‖ :=
        le_of_mul_le_mul_right (hle_u.trans ((S ^ q - F).le_opNorm (u : H))) hpos_u
      exact hle_op.trans hFr
  · rw [dif_neg hnd]
    push Not at hnd
    apply le_antisymm _ (singularValue_nonneg _ n)
    have hrank : Module.finrank ℝ (LinearMap.range (S ^ q).toLinearMap) ≤ n :=
      (LinearMap.finrank_range_le _).trans hnd
    simpa using singularValue_le_opNorm_sub (T := S ^ q) (F := S ^ q) inferInstance hrank

lemma singularValue_pow_finDim [FiniteDimensional ℝ H]
    (S : H →L[ℝ] H) (hS_sa : S.adjoint = S) (hS_pos : ∀ x : H, 0 ≤ ⟪x, S x⟫)
    (q : ℕ) (hq : 1 ≤ q) (n : ℕ) :
    singularValue (S ^ q) n = (singularValue S n) ^ q := by
  have h1 := singularValue_pow_eq_eigenvalue_finDim S hS_sa hS_pos 1 le_rfl n
  have hq' := singularValue_pow_eq_eigenvalue_finDim S hS_sa hS_pos q hq n
  simp only [pow_one] at h1
  rw [hq', h1]
  split_ifs
  · rfl
  · exact (zero_pow (by omega : q ≠ 0)).symm

lemma singularValue_adjoint_comp_self_finDim [FiniteDimensional ℝ H₁] [FiniteDimensional ℝ H₂]
    (T : H₁ →L[ℝ] H₂) (n : ℕ) :
    singularValue (T.adjoint.comp T) n = (singularValue T n) ^ 2 := by
  let S : H₁ →L[ℝ] H₁ := T.adjoint.comp T
  have hS_sa : S.adjoint = S := by
    simp [S, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  have hS_pos : ∀ x : H₁, 0 ≤ ⟪x, S x⟫ := fun x => by
    change 0 ≤ ⟪x, T.adjoint (T x)⟫
    rw [ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  have h1 := singularValue_pow_eq_eigenvalue_finDim S hS_sa hS_pos 1 le_rfl n
  simp only [pow_one] at h1
  change singularValue S n = _
  rw [h1, SingularValues.singularValue_eq_linearMap_singularValues]
  split_ifs with hnd
  · have hEq : S.toLinearMap = T.toLinearMap.adjoint ∘ₗ T.toLinearMap := by
      ext x
      apply ext_inner_left ℝ; intro y
      change ⟪y, T.adjoint (T x)⟫ = ⟪y, T.toLinearMap.adjoint (T.toLinearMap x)⟫
      rw [ContinuousLinearMap.adjoint_inner_right, LinearMap.adjoint_inner_right]; rfl
    have heig := T.toLinearMap.sq_singularValues_of_lt rfl hnd
    rw [heig]
    have hSymEq : (show S.toLinearMap.IsSymmetric from fun x y => by
        change ⟪S x, y⟫ = ⟪x, S y⟫
        rw [← ContinuousLinearMap.adjoint_inner_right, hS_sa]).eigenvalues rfl ⟨n, hnd⟩ =
        T.toLinearMap.isSymmetric_adjoint_comp_self.eigenvalues rfl ⟨n, hnd⟩ := by
      congr 1
    exact hSymEq
  · push Not at hnd
    rw [T.toLinearMap.singularValues_of_finrank_le hnd, zero_pow two_ne_zero]

/-- If `Y^* Y` is a norm limit of finite-rank operators, then so is `Y`. -/
theorem approxFinRank_of_adjoint_comp_self [CompleteSpace H₁] [CompleteSpace H₂]
    {Y : H₁ →L[ℝ] H₂} (hB : ApproxFinRank (Y.adjoint.comp Y)) :
    ApproxFinRank Y := by
  intro ε hε
  obtain ⟨F, hF_fd, hF_norm⟩ := hB (ε ^ 2) (sq_pos_of_pos hε)
  set W : Submodule ℝ H₁ := LinearMap.range F.adjoint.toLinearMap
  have hW_fd : FiniteDimensional ℝ W := (finiteDimensional_range_adjoint hF_fd).1
  have : FiniteDimensional ℝ W := hW_fd
  have : W.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace W
  let P : H₁ →L[ℝ] H₁ := W.subtypeL.comp W.orthogonalProjectionOnto
  let G : H₁ →L[ℝ] H₂ := Y.comp P
  have hG_fd : FiniteDimensional ℝ (LinearMap.range G.toLinearMap) := by
    have hsub : LinearMap.range G.toLinearMap ≤ Submodule.map Y.toLinearMap W := by
      rintro _ ⟨x, rfl⟩
      exact ⟨(W.orthogonalProjectionOnto x : H₁), (W.orthogonalProjectionOnto x).2, rfl⟩
    exact Submodule.finiteDimensional_of_le hsub
  refine ⟨G, hG_fd, ?_⟩
  have hle : ‖Y - G‖ ≤ Real.sqrt ‖Y.adjoint.comp Y - F‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
    set z : H₁ := x - P x
    have hz_orth : z ∈ Wᗮ := W.sub_starProjection_mem_orthogonal x
    have hFz : F z = 0 := by
      apply ext_inner_left ℝ
      intro y
      rw [inner_zero_right, ← ContinuousLinearMap.adjoint_inner_left]
      exact hz_orth (F.adjoint y) ⟨y, rfl⟩
    have hz_norm : ‖z‖ ≤ ‖x‖ := by
      have hpyth : ‖x‖ ^ 2 = ‖P x‖ ^ 2 + ‖z‖ ^ 2 := by
        have hsum : x = P x + z := by simp [z]
        have horth0 : ⟪P x, z⟫ = 0 := hz_orth (P x) (W.orthogonalProjectionOnto x).2
        have horth1 : ⟪z, P x⟫ = 0 := by rw [real_inner_comm]; exact horth0
        conv_lhs => rw [hsum]
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
          inner_add_left, inner_add_right, inner_add_right, horth0, horth1]
        ring
      nlinarith [norm_nonneg z, norm_nonneg x, sq_nonneg ‖P x‖]
    have hYGx : (Y - G) x = Y z := by
      change Y x - Y (P x) = Y (x - P x); rw [map_sub]
    have hsq : ‖(Y - G) x‖ ^ 2 ≤ (Real.sqrt ‖Y.adjoint.comp Y - F‖ * ‖x‖) ^ 2 := by
      rw [hYGx, ← real_inner_self_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_right]
      have h1 : ⟪z, Y.adjoint (Y z)⟫ = ⟪z, (Y.adjoint.comp Y - F) z⟫ := by
        simp [hFz]
      rw [h1, mul_pow, Real.sq_sqrt (norm_nonneg _)]
      calc ⟪z, (Y.adjoint.comp Y - F) z⟫
          ≤ ‖z‖ * ‖(Y.adjoint.comp Y - F) z‖ := real_inner_le_norm _ _
        _ ≤ ‖z‖ * (‖Y.adjoint.comp Y - F‖ * ‖z‖) :=
            mul_le_mul_of_nonneg_left ((Y.adjoint.comp Y - F).le_opNorm z) (norm_nonneg z)
        _ = ‖Y.adjoint.comp Y - F‖ * ‖z‖ ^ 2 := by ring
        _ ≤ ‖Y.adjoint.comp Y - F‖ * ‖x‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz_norm 2) (norm_nonneg _)
    nlinarith [norm_nonneg ((Y - G) x), mul_nonneg (Real.sqrt_nonneg ‖Y.adjoint.comp Y - F‖) (norm_nonneg x)]
  calc ‖Y - G‖ ≤ Real.sqrt ‖Y.adjoint.comp Y - F‖ := hle
    _ < Real.sqrt (ε ^ 2) := Real.sqrt_lt_sqrt (norm_nonneg _) hF_norm
    _ = ε := Real.sqrt_sq hε.le

lemma approxFinRank_comp_left {A : H₂ →L[ℝ] H₃} {B : H₁ →L[ℝ] H₂} (hB : ApproxFinRank B) :
    ApproxFinRank (A.comp B) := by
  intro ε hε
  obtain ⟨F, hF_fd, hF_norm⟩ := hB (ε / (‖A‖ + 1)) (by positivity)
  have : FiniteDimensional ℝ (LinearMap.range F.toLinearMap) := hF_fd
  have hAF_fd : FiniteDimensional ℝ (LinearMap.range (A.comp F).toLinearMap) := by
    have hmap : LinearMap.range (A.comp F).toLinearMap =
        Submodule.map A.toLinearMap (LinearMap.range F.toLinearMap) := by
      ext y; simp [Submodule.mem_map]
    rw [hmap]; infer_instance
  refine ⟨A.comp F, hAF_fd, ?_⟩
  rw [← ContinuousLinearMap.comp_sub]
  calc ‖A.comp (B - F)‖ ≤ ‖A‖ * ‖B - F‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (‖A‖ + 1) * ‖B - F‖ := by nlinarith [norm_nonneg (B - F)]
    _ < (‖A‖ + 1) * (ε / (‖A‖ + 1)) := mul_lt_mul_of_pos_left hF_norm (by positivity)
    _ = ε := by field_simp

lemma approxFinRank_comp_right {A : H₂ →L[ℝ] H₃} (hA : ApproxFinRank A) (B : H₁ →L[ℝ] H₂) :
    ApproxFinRank (A.comp B) := by
  intro ε hε
  obtain ⟨F, hF_fd, hF_norm⟩ := hA (ε / (‖B‖ + 1)) (by positivity)
  have : FiniteDimensional ℝ (LinearMap.range F.toLinearMap) := hF_fd
  have hFB_fd : FiniteDimensional ℝ (LinearMap.range (F.comp B).toLinearMap) := by
    have hsub : LinearMap.range (F.comp B).toLinearMap ≤ LinearMap.range F.toLinearMap := by
      rintro y ⟨x, rfl⟩; exact ⟨B x, rfl⟩
    exact Submodule.finiteDimensional_of_le hsub
  refine ⟨F.comp B, hFB_fd, ?_⟩
  rw [← ContinuousLinearMap.sub_comp]
  calc ‖(A - F).comp B‖ ≤ ‖A - F‖ * ‖B‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖A - F‖ * (‖B‖ + 1) := by nlinarith [norm_nonneg (A - F)]
    _ < (ε / (‖B‖ + 1)) * (‖B‖ + 1) := mul_lt_mul_of_pos_right hF_norm (by positivity)
    _ = ε := by field_simp

lemma approxFinRank_pow {B : H →L[ℝ] H} (hB : ApproxFinRank B) {q : ℕ} (hq : 1 ≤ q) :
    ApproxFinRank (B ^ q) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hq
  rw [pow_succ']
  exact approxFinRank_comp_right hB (B ^ m)

/-- Helper: compressing an operator to a finite-dimensional closed subspace via orthogonal
projection preserves singular values when it factors through that subspace. -/
private lemma singularValue_factor_orthProj [CompleteSpace H₁]
    (V : Submodule ℝ H₁) [V.HasOrthogonalProjection]
    (A : H₁ →L[ℝ] H₁) (A_fin : V →L[ℝ] V)
    (h1 : A = V.subtypeL.comp (A_fin.comp V.orthogonalProjectionOnto))
    (h2 : A_fin = V.orthogonalProjectionOnto.comp (A.comp V.subtypeL))
    (n : ℕ) :
    singularValue A n = singularValue A_fin n := by
  have hn1 : ‖V.subtypeL‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ => by simp
  have hn2 : ‖V.orthogonalProjectionOnto‖ ≤ 1 := V.orthogonalProjectionOnto_norm_le
  apply le_antisymm
  · rw [h1]
    calc singularValue (V.subtypeL.comp (A_fin.comp V.orthogonalProjectionOnto)) n
        ≤ ‖V.subtypeL‖ * singularValue (A_fin.comp V.orthogonalProjectionOnto) n :=
          singularValue_ideal_le _ _ _
      _ ≤ 1 * (singularValue A_fin n * ‖V.orthogonalProjectionOnto‖) :=
          mul_le_mul hn1 (singularValue_comp_right_le _ _ _) (singularValue_nonneg _ _) zero_le_one
      _ ≤ singularValue A_fin n := by nlinarith [singularValue_nonneg A_fin n]
  · rw [h2]
    calc singularValue (V.orthogonalProjectionOnto.comp (A.comp V.subtypeL)) n
        ≤ ‖V.orthogonalProjectionOnto‖ * singularValue (A.comp V.subtypeL) n :=
          singularValue_ideal_le _ _ _
      _ ≤ 1 * (singularValue A n * ‖V.subtypeL‖) :=
          mul_le_mul hn2 (singularValue_comp_right_le _ _ _) (singularValue_nonneg _ _) zero_le_one
      _ ≤ singularValue A n := by nlinarith [singularValue_nonneg A n]

/-- For any `ApproxFinRank` operator `Y : H₁ →L[ℝ] H₂`,
`singularValue (Y^* Y) n = (singularValue Y n) ^ 2`. -/
theorem singularValue_adjoint_comp_self [CompleteSpace H₁] [CompleteSpace H₂]
    {Y : H₁ →L[ℝ] H₂} (hY : ApproxFinRank Y) (n : ℕ) :
    singularValue (Y.adjoint.comp Y) n = (singularValue Y n) ^ 2 := by
  choose F hF_fd hF_norm using fun m : ℕ => hY (1 / ((m : ℝ) + 1)) (by positivity)
  have hF_lim : Tendsto F atTop (nhds Y) := by
    rw [Metric.tendsto_atTop]
    intro ε hε; obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
    refine ⟨K, fun m hm => ?_⟩
    rw [dist_comm, dist_eq_norm]
    calc ‖Y - F m‖ < 1 / ((m : ℝ) + 1) := hF_norm m
      _ ≤ 1 / ((K : ℝ) + 1) := by gcongr
      _ < ε := (div_lt_iff₀ (by positivity)).mpr (by
          have : 1 / ε < (K : ℝ) + 1 := lt_trans hK (by linarith)
          have := (div_lt_iff₀ hε).mp this; linarith)
  have hFF_lim : Tendsto (fun m => (F m).adjoint.comp (F m)) atTop (nhds (Y.adjoint.comp Y)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hlim_zero : Tendsto (fun m => (‖F m‖ + ‖Y‖) * ‖F m - Y‖) atTop (nhds 0) := by
      have h1 : Tendsto (fun m => ‖F m - Y‖) atTop (nhds 0) := by
        simpa [sub_self] using (hF_lim.sub (tendsto_const_nhds (x := Y))).norm
      simpa using (hF_lim.norm.add tendsto_const_nhds).mul h1
    rw [Metric.tendsto_atTop] at hlim_zero
    obtain ⟨K, hK⟩ := hlim_zero ε hε
    refine ⟨K, fun m hm => ?_⟩
    rw [dist_eq_norm]
    have hsplit : (F m).adjoint.comp (F m) - Y.adjoint.comp Y =
        (F m).adjoint.comp (F m - Y) + ((F m - Y).adjoint).comp Y := by
      ext x; simp [sub_eq_add_neg]
    rw [hsplit]
    calc ‖(F m).adjoint.comp (F m - Y) + ((F m - Y).adjoint).comp Y‖
        ≤ ‖(F m).adjoint.comp (F m - Y)‖ + ‖((F m - Y).adjoint).comp Y‖ := norm_add_le _ _
      _ ≤ ‖(F m).adjoint‖ * ‖F m - Y‖ + ‖(F m - Y).adjoint‖ * ‖Y‖ :=
          add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) (ContinuousLinearMap.opNorm_comp_le _ _)
      _ = (‖F m‖ + ‖Y‖) * ‖F m - Y‖ := by
          rw [ContinuousLinearMap.adjoint.norm_map, ContinuousLinearMap.adjoint.norm_map]; ring
      _ < ε := by
          have h1 := hK m hm
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1; exact h1
  have hfin_eq : ∀ m : ℕ, singularValue ((F m).adjoint.comp (F m)) n = (singularValue (F m) n) ^ 2 := by
    intro m
    set V := LinearMap.range (F m).adjoint.toLinearMap
    set W := LinearMap.range (F m).toLinearMap
    obtain ⟨hV_fd, F_fin, hF_val, _, hF_sing⟩ := exists_finDim_factor_of_finiteRank (hF_fd m)
    have : FiniteDimensional ℝ V := hV_fd
    have : FiniteDimensional ℝ W := hF_fd m
    have : V.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace V
    have : W.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace W
    have hF_proj : ∀ x : H₁, F m x = (F_fin (V.orthogonalProjectionOnto x) : H₂) := by
      intro x; rw [hF_val]
      have hker : x - (V.orthogonalProjectionOnto x : H₁) ∈ Vᗮ := V.sub_starProjection_mem_orthogonal x
      have hdiff : F m (x - (V.orthogonalProjectionOnto x : H₁)) = 0 := by
        apply ext_inner_left ℝ; intro y
        rw [inner_zero_right, ← ContinuousLinearMap.adjoint_inner_left]
        exact hker ((F m).adjoint y) ⟨y, rfl⟩
      rw [map_sub, sub_eq_zero] at hdiff; exact hdiff
    have hy_orth : ∀ (y : H₁) (u : V), ⟪y, (u : H₁)⟫ = ⟪V.orthogonalProjectionOnto y, u⟫ := by
      intro y u
      have h0 : ⟪y - (V.orthogonalProjectionOnto y : H₁), (u : H₁)⟫ = 0 := by
        rw [real_inner_comm]; exact V.sub_starProjection_mem_orthogonal y (u : H₁) u.2
      rw [inner_sub_left, sub_eq_zero] at h0; exact h0
    have hFF_fact1 : (F m).adjoint.comp (F m) =
        V.subtypeL.comp ((F_fin.adjoint.comp F_fin).comp V.orthogonalProjectionOnto) := by
      ext x; apply ext_inner_left ℝ; intro y
      change ⟪y, (F m).adjoint (F m x)⟫ = ⟪y, (F_fin.adjoint (F_fin (V.orthogonalProjectionOnto x)) : H₁)⟫
      rw [ContinuousLinearMap.adjoint_inner_right, hF_proj x, hF_proj y,
        hy_orth y (F_fin.adjoint (F_fin (V.orthogonalProjectionOnto x))),
        ContinuousLinearMap.adjoint_inner_right]; rfl
    have hFF_fact2 : F_fin.adjoint.comp F_fin =
        V.orthogonalProjectionOnto.comp (((F m).adjoint.comp (F m)).comp V.subtypeL) := by
      ext v
      have hself := V.orthogonalProjectionOnto_mem_subspace_eq_self
        ⟨(F m).adjoint (F m (v : H₁)), ⟨F m (v : H₁), rfl⟩⟩
      change (F_fin.adjoint (F_fin v) : H₁) = (V.orthogonalProjectionOnto ((F m).adjoint (F m (v : H₁))) : H₁)
      rw [congrArg Subtype.val hself]
      apply ext_inner_left ℝ; intro y
      rw [hy_orth y (F_fin.adjoint (F_fin v)), ContinuousLinearMap.adjoint_inner_right,
        ContinuousLinearMap.adjoint_inner_right, hF_proj y]
      change ⟪(F_fin (V.orthogonalProjectionOnto y) : H₂), (F_fin v : H₂)⟫ = _
      rw [hF_val v]
    rw [singularValue_factor_orthProj V _ _ hFF_fact1 hFF_fact2 n,
      singularValue_adjoint_comp_self_finDim, hF_sing n]
  have hlim1 : Tendsto (fun m => singularValue ((F m).adjoint.comp (F m)) n) atTop
      (nhds (singularValue (Y.adjoint.comp Y) n)) := by
    rw [Metric.tendsto_atTop] at hFF_lim ⊢
    intro ε hε; obtain ⟨K, hK⟩ := hFF_lim ε hε
    refine ⟨K, fun m hm => ?_⟩
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (abs_singularValue_sub_le _ _ n) (by simpa [dist_eq_norm] using hK m hm)
  have hlim2 : Tendsto (fun m => (singularValue (F m) n) ^ 2) atTop
      (nhds ((singularValue Y n) ^ 2)) := by
    refine Tendsto.pow ?_ 2
    rw [Metric.tendsto_atTop] at hF_lim ⊢
    intro ε hε; obtain ⟨K, hK⟩ := hF_lim ε hε
    refine ⟨K, fun m hm => ?_⟩
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (abs_singularValue_sub_le _ _ n) (by simpa [dist_eq_norm] using hK m hm)
  exact tendsto_nhds_unique hlim1 (hlim2.congr fun m => (hfin_eq m).symm)

/-- For any self-adjoint positive semidefinite `ApproxFinRank` operator `B : H →L[ℝ] H` and
integer `q ≥ 1`, `singularValue (B ^ q) n = (singularValue B n) ^ q`. -/
theorem singularValue_pow_of_pos_symm [CompleteSpace H]
    {B : H →L[ℝ] H} (hB_sa : B.adjoint = B) (hB_pos : ∀ x : H, 0 ≤ ⟪x, B x⟫)
    (hB_approx : ApproxFinRank B) {q : ℕ} (hq : 1 ≤ q) (n : ℕ) :
    singularValue (B ^ q) n = (singularValue B n) ^ q := by
  choose F hF_fd hF_norm using fun m : ℕ => hB_approx (1 / ((m : ℝ) + 1)) (by positivity)
  let Fs : ℕ → H →L[ℝ] H := fun m => (1 / 2 : ℝ) • (F m + (F m).adjoint)
  have hFs_sa : ∀ m, (Fs m).adjoint = Fs m := fun m => by
    dsimp [Fs]
    rw [map_smul, map_add, ContinuousLinearMap.adjoint_adjoint, add_comm]
  have hFs_fd : ∀ m, FiniteDimensional ℝ (LinearMap.range (Fs m).toLinearMap) := fun m => by
    have : FiniteDimensional ℝ (LinearMap.range (F m).toLinearMap) := hF_fd m
    have : FiniteDimensional ℝ (LinearMap.range (F m).adjoint.toLinearMap) :=
      (finiteDimensional_range_adjoint (hF_fd m)).1
    have hsub : LinearMap.range (Fs m).toLinearMap ≤
        LinearMap.range (F m).toLinearMap ⊔ LinearMap.range (F m).adjoint.toLinearMap := by
      rintro _ ⟨x, rfl⟩
      exact Submodule.smul_mem _ _ (Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩)
    exact Submodule.finiteDimensional_of_le hsub
  have hFs_norm : ∀ m, ‖B - Fs m‖ < 1 / ((m : ℝ) + 1) := fun m => by
    have heq : B - Fs m = (1 / 2 : ℝ) • ((B - F m) + (B - F m).adjoint) := by
      dsimp [Fs]
      rw [ContinuousLinearMap.adjoint.map_sub, hB_sa]
      ext x; simp [smul_add]; module
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
    calc (1 / 2 : ℝ) * ‖(B - F m) + (B - F m).adjoint‖
        ≤ (1 / 2 : ℝ) * (‖B - F m‖ + ‖(B - F m).adjoint‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
      _ = ‖B - F m‖ := by rw [ContinuousLinearMap.adjoint.norm_map]; ring
      _ < 1 / ((m : ℝ) + 1) := hF_norm m
  let V : ℕ → Submodule ℝ H := fun m => LinearMap.range (Fs m).toLinearMap
  have hV_fd : ∀ m, FiniteDimensional ℝ (V m) := hFs_fd
  have hV_proj : ∀ m, (V m).HasOrthogonalProjection := fun m => by
    have : FiniteDimensional ℝ (V m) := hV_fd m
    exact Submodule.HasOrthogonalProjection.ofCompleteSpace (V m)
  let Bm_fin : ∀ m, (V m) →L[ℝ] (V m) := fun m =>
    have := hV_proj m
    (V m).orthogonalProjectionOnto.comp (B.comp (V m).subtypeL)
  let Bm : ℕ → H →L[ℝ] H := fun m =>
    have := hV_proj m
    (V m).subtypeL.comp ((Bm_fin m).comp (V m).orthogonalProjectionOnto)
  have hBm_lim : Tendsto Bm atTop (nhds B) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt (2 / ε)
    refine ⟨K, fun m hm => ?_⟩
    rw [dist_comm, dist_eq_norm]
    have := hV_proj m
    let P : H →L[ℝ] H := (V m).subtypeL.comp (V m).orthogonalProjectionOnto
    have hP_norm : ‖P‖ ≤ 1 :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
        have h1 : ‖(V m).subtypeL‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ => by simp
        have h2 : ‖(V m).orthogonalProjectionOnto‖ ≤ 1 := (V m).orthogonalProjectionOnto_norm_le
        nlinarith [norm_nonneg (V m).subtypeL, norm_nonneg (V m).orthogonalProjectionOnto])
    have hP_sa : P.adjoint = P := by
      ext x; apply ext_inner_left ℝ; intro y
      rw [ContinuousLinearMap.adjoint_inner_right]
      have h1 : ⟪y - P y, P x⟫ = 0 := by
        rw [real_inner_comm]
        exact (V m).sub_starProjection_mem_orthogonal y (P x) ((V m).orthogonalProjectionOnto x).2
      have h2 : ⟪P y, x - P x⟫ = 0 :=
        (V m).sub_starProjection_mem_orthogonal x (P y) ((V m).orthogonalProjectionOnto y).2
      rw [inner_sub_left] at h1; rw [inner_sub_right] at h2; linarith
    have hBm_eq : Bm m = P.comp (B.comp P) := by ext x; rfl
    have hIsubP : ‖ContinuousLinearMap.id ℝ H - P‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
      rw [one_mul]
      have hpyth : ‖x‖ ^ 2 = ‖P x‖ ^ 2 + ‖x - P x‖ ^ 2 := by
        have hsum : x = P x + (x - P x) := by abel
        have horth : ⟪P x, x - P x⟫ = 0 :=
          (V m).sub_starProjection_mem_orthogonal x (P x) ((V m).orthogonalProjectionOnto x).2
        have horth' : ⟪x - P x, P x⟫ = 0 := by rw [real_inner_comm]; exact horth
        conv_lhs => rw [hsum]
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
          inner_add_left, inner_add_right, inner_add_right, horth, horth']
        ring
      change ‖x - P x‖ ≤ ‖x‖
      nlinarith [norm_nonneg (x - P x), norm_nonneg x, sq_nonneg ‖P x‖]
    have hFs_ker : (Fs m).comp (ContinuousLinearMap.id ℝ H - P) = 0 := by
      ext x
      change Fs m (x - P x) = 0
      apply ext_inner_left ℝ; intro y
      rw [inner_zero_right, ← ContinuousLinearMap.adjoint_inner_left, hFs_sa m]
      exact (V m).sub_starProjection_mem_orthogonal x (Fs m y) ⟨y, rfl⟩
    have hB_right : ‖B.comp (ContinuousLinearMap.id ℝ H - P)‖ ≤ ‖B - Fs m‖ := by
      have heq : B.comp (ContinuousLinearMap.id ℝ H - P) = (B - Fs m).comp (ContinuousLinearMap.id ℝ H - P) := by
        rw [ContinuousLinearMap.sub_comp, hFs_ker, sub_zero]
      rw [heq]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by nlinarith [norm_nonneg (B - Fs m)])
    have hB_left : ‖(ContinuousLinearMap.id ℝ H - P).comp B‖ ≤ ‖B - Fs m‖ := by
      have hadj : ((ContinuousLinearMap.id ℝ H - P).comp B).adjoint =
          B.comp (ContinuousLinearMap.id ℝ H - P) := by
        rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint.map_sub,
          ContinuousLinearMap.adjoint_id, hP_sa, hB_sa]
      rw [← ContinuousLinearMap.adjoint.norm_map, hadj]; exact hB_right
    have hsplit : B - Bm m =
        B.comp (ContinuousLinearMap.id ℝ H - P) + ((ContinuousLinearMap.id ℝ H - P).comp B).comp P := by
      rw [hBm_eq]; ext x; simp
    rw [hsplit]
    calc ‖B.comp (ContinuousLinearMap.id ℝ H - P) + ((ContinuousLinearMap.id ℝ H - P).comp B).comp P‖
        ≤ ‖B.comp (ContinuousLinearMap.id ℝ H - P)‖ + ‖((ContinuousLinearMap.id ℝ H - P).comp B).comp P‖ :=
          norm_add_le _ _
      _ ≤ ‖B - Fs m‖ + ‖(ContinuousLinearMap.id ℝ H - P).comp B‖ * ‖P‖ :=
          add_le_add hB_right (ContinuousLinearMap.opNorm_comp_le _ _)
      _ ≤ ‖B - Fs m‖ + ‖B - Fs m‖ * 1 := by gcongr
      _ = 2 * ‖B - Fs m‖ := by ring
      _ < 2 * (1 / ((m : ℝ) + 1)) := by linarith [hFs_norm m]
      _ ≤ 2 / ((K : ℝ) + 1) := by rw [mul_one_div]; gcongr
      _ < ε := (div_lt_iff₀ (by positivity)).mpr (by
          have : 2 / ε < (K : ℝ) + 1 := lt_trans hK (by linarith)
          have := (div_lt_iff₀ hε).mp this; linarith)
  have hBm_pow_lim : Tendsto (fun m => (Bm m) ^ q) atTop (nhds (B ^ q)) := hBm_lim.pow q
  have hfin_pow : ∀ m : ℕ, singularValue ((Bm m) ^ q) n = (singularValue (Bm m) n) ^ q := by
    intro m
    have : FiniteDimensional ℝ (V m) := hV_fd m
    have := hV_proj m
    have hproj_in : ∀ (a : V m) (z : H), ⟪a, (V m).orthogonalProjectionOnto z⟫ = ⟪(a : H), z⟫ := by
      intro a z
      have h0 : ⟪(a : H), z - ((V m).orthogonalProjectionOnto z : H)⟫ = 0 :=
        (V m).sub_starProjection_mem_orthogonal z (a : H) a.2
      rw [inner_sub_right, sub_eq_zero] at h0; exact h0.symm
    have hfin_sa : (Bm_fin m).adjoint = Bm_fin m := by
      ext v
      apply ext_inner_left ℝ; intro y
      have hy1 : ⟪y, ((Bm_fin m).adjoint v : H)⟫ =
          ⟪(V m).orthogonalProjectionOnto y, (Bm_fin m).adjoint v⟫ := by
        rw [real_inner_comm, ← hproj_in _ y, real_inner_comm]
      have hy2 : ⟪y, (Bm_fin m v : H)⟫ = ⟪(V m).orthogonalProjectionOnto y, Bm_fin m v⟫ := by
        rw [real_inner_comm, ← hproj_in _ y, real_inner_comm]
      rw [hy1, hy2, ContinuousLinearMap.adjoint_inner_right]
      change ⟪(V m).orthogonalProjectionOnto (B ((V m).orthogonalProjectionOnto y : H)), v⟫ =
        ⟪(V m).orthogonalProjectionOnto y, (V m).orthogonalProjectionOnto (B (v : H))⟫
      calc ⟪(V m).orthogonalProjectionOnto (B ((V m).orthogonalProjectionOnto y : H)), v⟫
          = ⟪v, (V m).orthogonalProjectionOnto (B ((V m).orthogonalProjectionOnto y : H))⟫ := real_inner_comm _ _
        _ = ⟪(v : H), B ((V m).orthogonalProjectionOnto y : H)⟫ := hproj_in v _
        _ = ⟪B ((V m).orthogonalProjectionOnto y : H), (v : H)⟫ := real_inner_comm _ _
        _ = ⟪((V m).orthogonalProjectionOnto y : H), B (v : H)⟫ := by
            rw [← ContinuousLinearMap.adjoint_inner_right, hB_sa]
        _ = ⟪(V m).orthogonalProjectionOnto y, (V m).orthogonalProjectionOnto (B (v : H))⟫ :=
            (hproj_in _ _).symm
    have hfin_pos : ∀ v : V m, 0 ≤ ⟪v, Bm_fin m v⟫ := fun v => by
      change 0 ≤ ⟪v, (V m).orthogonalProjectionOnto (B (v : H))⟫
      rw [hproj_in v (B (v : H))]; exact hB_pos (v : H)
    have hpow_fact : ∀ r : ℕ, 1 ≤ r →
        (Bm m) ^ r = (V m).subtypeL.comp (((Bm_fin m) ^ r).comp (V m).orthogonalProjectionOnto) := by
      intro r hr
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hr
      induction t with
      | zero => simp [Bm]
      | succ t ih =>
        have hih := ih (by omega)
        have hstep1 : (Bm m) ^ (t + 1 + 1) = (Bm m).comp ((Bm m) ^ (t + 1)) := by
          rw [pow_succ']; rfl
        have hstep2 : (Bm_fin m) ^ (t + 1 + 1) = (Bm_fin m).comp ((Bm_fin m) ^ (t + 1)) := by
          rw [pow_succ']; rfl
        rw [hstep1, hih, hstep2]
        ext x
        set u : V m := ((Bm_fin m) ^ (t + 1)) ((V m).orthogonalProjectionOnto x)
        change (Bm_fin m ((V m).orthogonalProjectionOnto (u : H)) : H) = (Bm_fin m u : H)
        rw [(V m).orthogonalProjectionOnto_mem_subspace_eq_self u]
    have hsing_r : ∀ r : ℕ, 1 ≤ r → singularValue ((Bm m) ^ r) n = singularValue ((Bm_fin m) ^ r) n := by
      intro r hr
      have h1 := hpow_fact r hr
      have h2 : (Bm_fin m) ^ r = (V m).orthogonalProjectionOnto.comp (((Bm m) ^ r).comp (V m).subtypeL) := by
        rw [h1]; ext v
        have hself1 := (V m).orthogonalProjectionOnto_mem_subspace_eq_self v
        have hself2 := (V m).orthogonalProjectionOnto_mem_subspace_eq_self (((Bm_fin m) ^ r) v)
        change (((Bm_fin m) ^ r) v : H) =
          (((V m).orthogonalProjectionOnto ((((Bm_fin m) ^ r) ((V m).orthogonalProjectionOnto (v : H)) : V m) : H) : V m) : H)
        rw [hself1, hself2]
      exact singularValue_factor_orthProj (V m) ((Bm m) ^ r) ((Bm_fin m) ^ r) h1 h2 n
    rw [hsing_r q hq, singularValue_pow_finDim (Bm_fin m) hfin_sa hfin_pos q hq n]
    simpa [pow_one] using congrArg (· ^ q) (hsing_r 1 le_rfl).symm
  have hlim1 : Tendsto (fun m => singularValue ((Bm m) ^ q) n) atTop (nhds (singularValue (B ^ q) n)) := by
    rw [Metric.tendsto_atTop] at hBm_pow_lim ⊢
    intro ε hε; obtain ⟨K, hK⟩ := hBm_pow_lim ε hε
    refine ⟨K, fun m hm => ?_⟩
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (abs_singularValue_sub_le _ _ n) (by simpa [dist_eq_norm] using hK m hm)
  have hlim2 : Tendsto (fun m => (singularValue (Bm m) n) ^ q) atTop (nhds ((singularValue B n) ^ q)) := by
    refine Tendsto.pow ?_ q
    rw [Metric.tendsto_atTop] at hBm_lim ⊢
    intro ε hε; obtain ⟨K, hK⟩ := hBm_lim ε hε
    refine ⟨K, fun m hm => ?_⟩
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (abs_singularValue_sub_le _ _ n) (by simpa [dist_eq_norm] using hK m hm)
  exact tendsto_nhds_unique hlim1 (hlim2.congr fun m => (hfin_pow m).symm)

/-- Cauchy–Schwarz for nonnegative `tsum`s. -/
lemma tsum_mul_le_sqrt_mul_sqrt {a b : ℕ → ℝ}
    (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j)
    (ha2 : Summable (fun j => (a j) ^ 2)) (hb2 : Summable (fun j => (b j) ^ 2)) :
    Summable (fun j => a j * b j) ∧
      ∑' j : ℕ, a j * b j ≤ Real.sqrt (∑' j : ℕ, (a j) ^ 2) * Real.sqrt (∑' j : ℕ, (b j) ^ 2) := by
  have hsum : Summable (fun j => a j * b j) :=
    Summable.of_nonneg_of_le (fun j => mul_nonneg (ha j) (hb j))
      (fun j => by nlinarith [sq_nonneg (a j - b j)])
      ((ha2.add hb2).mul_left (1 / 2))
  refine ⟨hsum, hsum.tsum_le_of_sum_le fun s => ?_⟩
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s a b
  have hA := ha2.sum_le_tsum s (fun j _ => sq_nonneg (a j))
  have hB := hb2.sum_le_tsum s (fun j _ => sq_nonneg (b j))
  have hsq : (∑ j ∈ s, a j * b j) ^ 2 ≤
      (Real.sqrt (∑' j : ℕ, (a j) ^ 2) * Real.sqrt (∑' j : ℕ, (b j) ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _),
      Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)]
    exact hcs.trans (mul_le_mul hA hB (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (tsum_nonneg fun _ => sq_nonneg _))
  have hnn_s : 0 ≤ ∑ j ∈ s, a j * b j := Finset.sum_nonneg fun j _ => mul_nonneg (ha j) (hb j)
  nlinarith [hnn_s,
    mul_nonneg (Real.sqrt_nonneg (∑' j : ℕ, (a j) ^ 2)) (Real.sqrt_nonneg (∑' j : ℕ, (b j) ^ 2))]

/-- Finite-rank projection Hilbert–Schmidt bound. -/
lemma bessel_comp_proj_le [CompleteSpace H₁] [CompleteSpace H₂]
    {ι : Type*} (s : Finset ι) (u : ι → H₁)
    (hu_norm : ∀ a ∈ s, ‖u a‖ = 1) (hu_orth : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ⟪u a, u b⟫ = 0)
    (A : H₁ →L[ℝ] H₂) {r : ℕ} (e : Fin r → H₁) (he : Orthonormal ℝ e) :
    let P : H₁ →L[ℝ] H₁ := ∑ a ∈ s, (InnerProductSpace.toDual ℝ H₁ (u a)).smulRight (u a)
    ∑ j : Fin r, ‖A (P (e j))‖ ^ 2 ≤ ∑ a ∈ s, ‖A (u a)‖ ^ 2 := by
  intro P
  have hP_apply : ∀ x : H₁, P x = ∑ a ∈ s, ⟪u a, x⟫ • u a := by
    intro x
    dsimp only [P]
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      change ⟪u a, x⟫ • u a + (∑ b ∈ t, (InnerProductSpace.toDual ℝ H₁ (u b)).smulRight (u b)) x = _
      rw [ih (fun b hb => hu_norm b (Finset.mem_insert_of_mem hb))
          (fun b hb c hc => hu_orth b (Finset.mem_insert_of_mem hb) c (Finset.mem_insert_of_mem hc))]
  have hP_norm_sq : ∀ x : H₁, ‖P x‖ ^ 2 = ∑ a ∈ s, ⟪u a, x⟫ ^ 2 := by
    intro x
    rw [hP_apply x, ← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [inner_sum, Finset.sum_eq_single a]
    · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hu_norm a ha,
        one_pow, mul_one, sq]
    · intro b hb hba
      rw [real_inner_smul_left, real_inner_smul_right, hu_orth a ha b hb hba.symm, mul_zero, mul_zero]
    · intro hna; exact absurd ha hna
  have hP_sa : P.adjoint = P := by
    ext x; apply ext_inner_left ℝ; intro y
    rw [ContinuousLinearMap.adjoint_inner_right, hP_apply x, hP_apply y, sum_inner, inner_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm (u a) y, mul_comm]
  set Z : Submodule ℝ H₂ := LinearMap.range (A.comp P).toLinearMap
  have hZ_fd : FiniteDimensional ℝ Z := by
    have hsub : Z ≤ Submodule.span ℝ (Finset.image (fun a => A (u a)) s : Set H₂) := by
      rintro _ ⟨x, rfl⟩
      change A (P x) ∈ _
      rw [hP_apply x, map_sum]
      refine Submodule.sum_mem _ fun a ha => ?_
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ha)))
    exact Submodule.finiteDimensional_of_le hsub
  have : FiniteDimensional ℝ Z := hZ_fd
  let w : OrthonormalBasis (Fin (Module.finrank ℝ Z)) ℝ Z := stdOrthonormalBasis ℝ Z
  have hZ_parseval : ∀ z : Z, ‖(z : H₂)‖ ^ 2 = ∑ b, ⟪(w b : H₂), (z : H₂)⟫ ^ 2 := fun z => by
    have h1 := w.repr.norm_map z
    change ‖z‖ ^ 2 = _
    rw [← h1, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun b _ => by
      rw [Real.norm_eq_abs, sq_abs, w.repr_apply_apply]; rfl
  have hP_u : ∀ a ∈ s, P (u a) = u a := fun a ha => by
    rw [hP_apply (u a), Finset.sum_eq_single a]
    · rw [real_inner_self_eq_norm_sq, hu_norm a ha, one_pow, one_smul]
    · intro b hb hba; rw [hu_orth b hb a ha hba, zero_smul]
    · intro hna; exact absurd ha hna
  have hBessel_e : ∀ v : H₁, ∑ j : Fin r, ⟪v, e j⟫ ^ 2 ≤ ‖v‖ ^ 2 := fun v => by
    have hnn : 0 ≤ ‖v - ∑ j : Fin r, ⟪v, e j⟫ • e j‖ ^ 2 := sq_nonneg _
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq] at hnn
    have h1 : ⟪v, ∑ j : Fin r, ⟪v, e j⟫ • e j⟫ = ∑ j : Fin r, ⟪v, e j⟫ ^ 2 := by
      rw [inner_sum]; refine Finset.sum_congr rfl fun j _ => by rw [real_inner_smul_right, sq]
    have h1' : ⟪∑ j : Fin r, ⟪v, e j⟫ • e j, v⟫ = ∑ j : Fin r, ⟪v, e j⟫ ^ 2 := by
      rw [real_inner_comm]; exact h1
    have h2 : ⟪∑ j : Fin r, ⟪v, e j⟫ • e j, ∑ j : Fin r, ⟪v, e j⟫ • e j⟫ = ∑ j : Fin r, ⟪v, e j⟫ ^ 2 := by
      rw [sum_inner]; refine Finset.sum_congr rfl fun j _ => ?_
      rw [inner_sum, Finset.sum_eq_single j]
      · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, he.1 j,
          one_pow, mul_one, sq]
      · intro i _ hij; rw [real_inner_smul_left, real_inner_smul_right, he.2 hij.symm, mul_zero, mul_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [h1, h1', h2] at hnn
    linarith
  calc ∑ j : Fin r, ‖A (P (e j))‖ ^ 2
      = ∑ j : Fin r, ∑ b, ⟪(w b : H₂), A (P (e j))⟫ ^ 2 :=
        Finset.sum_congr rfl fun j _ => hZ_parseval ⟨A (P (e j)), ⟨e j, rfl⟩⟩
    _ = ∑ b, ∑ j : Fin r, ⟪(A.comp P).adjoint (w b : H₂), e j⟫ ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => ?_
        rw [ContinuousLinearMap.adjoint_inner_left]; rfl
    _ ≤ ∑ b, ‖(A.comp P).adjoint (w b : H₂)‖ ^ 2 :=
        Finset.sum_le_sum fun b _ => hBessel_e _
    _ = ∑ b, ∑ a ∈ s, ⟪u a, A.adjoint (w b : H₂)⟫ ^ 2 := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [ContinuousLinearMap.adjoint_comp, hP_sa]
        exact hP_norm_sq (A.adjoint (w b : H₂))
    _ = ∑ a ∈ s, ∑ b, ⟪(w b : H₂), A (u a)⟫ ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
    _ = ∑ a ∈ s, ‖A (u a)‖ ^ 2 := by
        refine Finset.sum_congr rfl fun a ha => ?_
        have hmem : A (u a) ∈ Z := ⟨u a, by change A (P (u a)) = A (u a); rw [hP_u a ha]⟩
        exact (hZ_parseval ⟨A (u a), hmem⟩).symm

end OperatorLemmas

/-! ## Section 2: Energy Hilbert space `EnergyH10`, symmetric doubles, and half-slab factorization -/

section MiddleFactorization

/-- Wrapper type carrying the coercive energy inner product `Q(u, v) = energyForm k E l O u v`
on `H10Space k l O`. -/
@[ext]
structure EnergyH10 (k : ℕ) (E l : ℝ) (_hl : 0 < l) (_hE : E < Real.pi ^ 2 / l ^ 2)
    (O : Set (SlabPoint k)) where
  val : H10Space k l O

section EnergyInstances

variable {k : ℕ} {E l : ℝ} {hl : 0 < l} {hE : E < Real.pi ^ 2 / l ^ 2} {O : Set (SlabPoint k)}

instance : Zero (EnergyH10 k E l hl hE O) := ⟨⟨0⟩⟩
instance : Add (EnergyH10 k E l hl hE O) := ⟨fun u v => ⟨u.val + v.val⟩⟩
instance : Neg (EnergyH10 k E l hl hE O) := ⟨fun u => ⟨-u.val⟩⟩
instance : Sub (EnergyH10 k E l hl hE O) := ⟨fun u v => ⟨u.val - v.val⟩⟩
instance : SMul ℝ (EnergyH10 k E l hl hE O) := ⟨fun c u => ⟨c • u.val⟩⟩

instance : AddCommGroup (EnergyH10 k E l hl hE O) where
  add_assoc a b c := by ext; exact add_assoc _ _ _
  zero_add a := by ext; exact zero_add _
  add_zero a := by ext; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext; exact neg_add_cancel _
  add_comm a b := by ext; exact add_comm _ _
  sub_eq_add_neg a b := by ext; exact sub_eq_add_neg _ _

instance : Module ℝ (EnergyH10 k E l hl hE O) where
  one_smul a := by ext; exact one_smul _ _
  mul_smul c d a := by ext; exact mul_smul _ _ _
  smul_zero c := by ext; exact smul_zero _
  smul_add c a b := by ext; exact smul_add _ _ _
  add_smul c d a := by ext; exact add_smul _ _ _
  zero_smul a := by ext; exact zero_smul _ _

@[instance_reducible]
def energyH10Core (k : ℕ) (E l : ℝ) (hl : 0 < l) (hE : E < Real.pi ^ 2 / l ^ 2)
    (O : Set (SlabPoint k)) : InnerProductSpace.Core ℝ (EnergyH10 k E l hl hE O) where
  inner u v := energyForm k E l O u.val v.val
  conj_inner_symm u v := by
    simp only [RCLike.conj_to_real]
    exact SobolevSlab.energyForm_symm v.val u.val
  re_inner_nonneg u := by
    simp only [RCLike.re_to_real]
    obtain ⟨c, hc, hcoer⟩ := SobolevSlab.energyForm_isCoercive (k := k) (O := O) hl hE
    exact (by positivity : 0 ≤ c * ‖u.val‖ * ‖u.val‖).trans (hcoer u.val)
  definite u hu := by
    obtain ⟨c, hc, hcoer⟩ := SobolevSlab.energyForm_isCoercive (k := k) (O := O) hl hE
    have hle : c * ‖u.val‖ * ‖u.val‖ ≤ 0 := hu ▸ hcoer u.val
    have hnorm0 : ‖u.val‖ = 0 := by
      by_contra hne
      have hpos : 0 < ‖u.val‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
      nlinarith [mul_pos hc hpos]
    exact EnergyH10.ext (norm_eq_zero.mp hnorm0)
  add_left u v w := by
    change energyForm k E l O (u.val + v.val) w.val = _
    simp
  smul_left u v c := by
    simp only [RCLike.conj_to_real]
    change energyForm k E l O (c • u.val) v.val = _
    simp

instance energyH10NormedAddCommGroup (k : ℕ) (E l : ℝ) (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) (O : Set (SlabPoint k)) :
    NormedAddCommGroup (EnergyH10 k E l hl hE O) :=
  (energyH10Core k E l hl hE O).toNormedAddCommGroup

instance energyH10InnerProductSpace (k : ℕ) (E l : ℝ) (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) (O : Set (SlabPoint k)) :
    InnerProductSpace ℝ (EnergyH10 k E l hl hE O) :=
  InnerProductSpace.ofCore (energyH10Core k E l hl hE O).toCore

lemma energyH10_inner_eq (u v : EnergyH10 k E l hl hE O) :
    ⟪u, v⟫ = energyForm k E l O u.val v.val := rfl

lemma energyH10_norm_le_h1 (u : H10Space k l O) :
    ‖(⟨u⟩ : EnergyH10 k E l hl hE O)‖ ≤ Real.sqrt (1 + |E|) * ‖u‖ := by
  have hbound : energyForm k E l O u u ≤ (1 + |E|) * ‖u‖ * ‖u‖ := by
    induction u using UniformSpace.Completion.induction_on with
    | hp =>
      exact isClosed_le
        ((energyForm k E l O).continuous₂.comp (continuous_id.prodMk continuous_id))
        ((continuous_const.mul continuous_norm).mul continuous_norm)
    | ih a =>
      change energyForm k E l O (toH10 a) (toH10 a) ≤
        (1 + |E|) * ‖(a : H10Space k l O)‖ * ‖(a : H10Space k l O)‖
      rw [SobolevSlab.energyForm_toH10, UniformSpace.Completion.norm_coe]
      have h1 := EndComparison.abs_slabForm_le_general E a
        (a.contDiff.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)) a.hasCompactSupport
      have ha_norm : Real.sqrt (∫ p : SlabPoint k, (gradInner a.toFun a.toFun p + a.toFun p * a.toFun p)) = ‖a‖ := by
        have hsq : ∫ p : SlabPoint k, (gradInner a.toFun a.toFun p + a.toFun p * a.toFun p) = ‖a‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq]; rfl
        rw [hsq, Real.sqrt_sq (norm_nonneg a)]
      rw [ha_norm] at h1
      exact (le_abs_self _).trans h1
  have hsq : ‖(⟨u⟩ : EnergyH10 k E l hl hE O)‖ ^ 2 ≤ (Real.sqrt (1 + |E|) * ‖u‖) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, energyH10_inner_eq, mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith
  nlinarith [norm_nonneg (⟨u⟩ : EnergyH10 k E l hl hE O),
    mul_nonneg (Real.sqrt_nonneg (1 + |E|)) (norm_nonneg u)]

lemma h1_norm_le_energyH10 :
    ∃ C > 0, ∀ u : EnergyH10 k E l hl hE O, ‖u.val‖ ≤ C * ‖u‖ := by
  obtain ⟨c, hc, hcoer⟩ := SobolevSlab.energyForm_isCoercive (k := k) (O := O) hl hE
  refine ⟨1 / Real.sqrt c, by positivity, fun u => ?_⟩
  have h1 : c * ‖u.val‖ * ‖u.val‖ ≤ ‖u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, energyH10_inner_eq]; exact hcoer u.val
  have hsq : ‖u.val‖ ^ 2 ≤ ((1 / Real.sqrt c) * ‖u‖) ^ 2 := by
    rw [mul_pow, div_pow, one_pow, Real.sq_sqrt hc.le, one_div_mul_eq_div]
    exact (le_div_iff₀ hc).mpr (by nlinarith)
  nlinarith [norm_nonneg u.val, mul_nonneg (show 0 ≤ 1 / Real.sqrt c by positivity) (norm_nonneg u)]

instance energyH10CompleteSpace (k : ℕ) (E l : ℝ) (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) (O : Set (SlabPoint k)) :
    CompleteSpace (EnergyH10 k E l hl hE O) := by
  refine Metric.complete_of_cauchySeq_tendsto fun seq hseq => ?_
  obtain ⟨C, hC_pos, hC⟩ := h1_norm_le_energyH10 (k := k) (E := E) (l := l) (hl := hl) (hE := hE) (O := O)
  have hseq_h1 : CauchySeq (fun n => (seq n).val) := by
    rw [Metric.cauchySeq_iff] at hseq ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hseq (ε / C) (div_pos hε hC_pos)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    have h1 := hC (seq m - seq n)
    have h2 : ‖seq m - seq n‖ < ε / C := by simpa [dist_eq_norm] using hN m hm n hn
    calc ‖(seq m).val - (seq n).val‖ ≤ C * ‖seq m - seq n‖ := h1
      _ < C * (ε / C) := mul_lt_mul_of_pos_left h2 hC_pos
      _ = ε := mul_div_cancel₀ ε hC_pos.ne'
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete hseq_h1
  refine ⟨⟨u⟩, ?_⟩
  rw [Metric.tendsto_atTop] at hu ⊢
  intro ε hε
  set M := Real.sqrt (1 + |E|) + 1
  have hM : 0 < M := by positivity
  obtain ⟨N, hN⟩ := hu (ε / M) (div_pos hε hM)
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm]
  have h1 := energyH10_norm_le_h1 (k := k) (E := E) (l := l) (hl := hl) (hE := hE) (O := O) ((seq n).val - u)
  have h2 : ‖(seq n).val - u‖ < ε / M := by simpa [dist_eq_norm] using hN n hn
  calc ‖seq n - ⟨u⟩‖ ≤ Real.sqrt (1 + |E|) * ‖(seq n).val - u‖ := h1
    _ ≤ M * ‖(seq n).val - u‖ := by nlinarith [norm_nonneg ((seq n).val - u)]
    _ < M * (ε / M) := mul_lt_mul_of_pos_left h2 hM
    _ = ε := mul_div_cancel₀ ε hM.ne'

/-- Canonical bounded linear map `H10Space →L[ℝ] EnergyH10`. -/
def toEnergyCLM (k : ℕ) (E l : ℝ) (hl : 0 < l) (hE : E < Real.pi ^ 2 / l ^ 2)
    (O : Set (SlabPoint k)) : H10Space k l O →L[ℝ] EnergyH10 k E l hl hE O :=
  LinearMap.mkContinuous
    { toFun := fun u => ⟨u⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    (Real.sqrt (1 + |E|))
    (fun u => energyH10_norm_le_h1 u)

/-- Vertical reflection as an isometric CLM on `EnergyH10`. -/
def reflectEnergyCLM (k : ℕ) (E l : ℝ) (hl : 0 < l) (hE : E < Real.pi ^ 2 / l ^ 2)
    (O : Set (SlabPoint k)) :
    EnergyH10 k E l hl hE O →L[ℝ] EnergyH10 k E l hl hE (reflectSlab l O) :=
  LinearMap.mkContinuous
    { toFun := fun u => ⟨LiftingAndSymmetry.reflectH10CLM l O u.val⟩
      map_add' := fun u v => EnergyH10.ext (map_add _ u.val v.val)
      map_smul' := fun c u => EnergyH10.ext (map_smul _ c u.val) }
    1
    (fun u => by
      rw [one_mul]
      have hsq : ‖(⟨LiftingAndSymmetry.reflectH10CLM l O u.val⟩ :
          EnergyH10 k E l hl hE (reflectSlab l O))‖ ^ 2 = ‖u‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
          energyH10_inner_eq, energyH10_inner_eq]
        exact LiftingAndSymmetry.energyForm_reflectH10 E l O u.val u.val
      change ‖(⟨LiftingAndSymmetry.reflectH10CLM l O u.val⟩ :
        EnergyH10 k E l hl hE (reflectSlab l O))‖ ≤ ‖u‖
      nlinarith [norm_nonneg (⟨LiftingAndSymmetry.reflectH10CLM l O u.val⟩ :
        EnergyH10 k E l hl hE (reflectSlab l O)), norm_nonneg u])

lemma inner_reflectEnergyCLM (u v : EnergyH10 k E l hl hE O) :
    ⟪reflectEnergyCLM k E l hl hE O u, reflectEnergyCLM k E l hl hE O v⟫ = ⟪u, v⟫ :=
  LiftingAndSymmetry.energyForm_reflectH10 E l O u.val v.val

end EnergyInstances

/-! ### Symmetric doubles `doubleLower`, `doubleUpper`, and half-slab embedding -/

/-- Lower-half symmetric double `O^{(0)} = {(t, y) : (min(t, l - t), y) ∈ O}`. -/
def doubleLower {k : ℕ} (l : ℝ) (O : Set (SlabPoint k)) : Set (SlabPoint k) :=
  {p : SlabPoint k | (min p.1 (l - p.1), p.2) ∈ O}

/-- Upper-half symmetric double `O^{(l)} = doubleLower l (reflectSlab l O)`. -/
abbrev doubleUpper {k : ℕ} (l : ℝ) (O : Set (SlabPoint k)) : Set (SlabPoint k) :=
  doubleLower l (reflectSlab l O)

lemma reflectSlab_doubleLower {k : ℕ} (l : ℝ) (O : Set (SlabPoint k)) :
    reflectSlab l (doubleLower l O) = doubleLower l O := by
  ext ⟨t, y⟩
  simp only [reflectSlab, doubleLower, Set.mem_setOf_eq, sub_sub_cancel, min_comm]

lemma sectionAt_doubleLower_zero {k : ℕ} {l : ℝ} (hl : 0 < l) (O : Set (SlabPoint k)) :
    sectionAt (doubleLower l O) 0 = sectionAt O 0 := by
  ext y
  simp [sectionAt, doubleLower, min_eq_left hl.le]

lemma sectionAt_doubleLower_top {k : ℕ} {l : ℝ} (hl : 0 < l) (O : Set (SlabPoint k)) :
    sectionAt (doubleLower l O) l = sectionAt O 0 := by
  ext y
  simp [sectionAt, doubleLower, min_eq_right hl.le]

lemma sectionAt_reflect_zero {k : ℕ} (l : ℝ) (O : Set (SlabPoint k)) :
    sectionAt (reflectSlab l O) 0 = sectionAt O l := by
  ext y; simp [sectionAt, reflectSlab]

lemma sectionAt_reflect_top {k : ℕ} (l : ℝ) (O : Set (SlabPoint k)) :
    sectionAt (reflectSlab l O) l = sectionAt O 0 := by
  ext y; simp [sectionAt, reflectSlab]

lemma isBoundedOpenSlab_doubleLower {k : ℕ} {l : ℝ} (hl : 0 < l) {O : Set (SlabPoint k)}
    (hO : IsBoundedOpenSlab k l O) : IsBoundedOpenSlab k l (doubleLower l O) := by
  refine ⟨hO.1.preimage ((continuous_fst.min (continuous_const.sub continuous_fst)).prodMk continuous_snd), ?_⟩
  obtain ⟨R, hR⟩ := hO.2.subset_closedBall ((0 : ℝ), (0 : Euc k))
  refine (Metric.isBounded_closedBall (x := ((0 : ℝ), (0 : Euc k))) (r := max l R)).subset ?_
  rintro ⟨t, y⟩ ⟨hpO, ht, _⟩
  have hmin_mem : (min t (l - t), y) ∈ O ∩ (Set.Icc 0 l ×ˢ (Set.univ : Set (Euc k))) :=
    ⟨hpO, ⟨le_min ht.1 (by linarith [ht.2]), (min_le_left _ _).trans ht.2⟩, Set.mem_univ _⟩
  have h1 : ‖((min t (l - t), y) : SlabPoint k)‖ ≤ R := by
    simpa [Metric.mem_closedBall, show ((0 : ℝ), (0 : Euc k)) = (0 : SlabPoint k) from rfl,
      dist_zero_right] using hR hmin_mem
  rw [Metric.mem_closedBall, show ((0 : ℝ), (0 : Euc k)) = (0 : SlabPoint k) from rfl,
    dist_zero_right, Prod.norm_def]
  rw [Prod.norm_def] at h1
  refine max_le ?_ ((le_max_right _ _).trans (h1.trans (le_max_right l R)))
  rw [Real.norm_eq_abs, abs_of_nonneg ht.1]
  exact ht.2.trans (le_max_left l R)

lemma energy_lt_half {E l : ℝ} (hl : 0 < l) (hE : E < Real.pi ^ 2 / l ^ 2) :
    E < Real.pi ^ 2 / (l / 2) ^ 2 := by
  have hlt : Real.pi ^ 2 / l ^ 2 < Real.pi ^ 2 / (l / 2) ^ 2 := by
    have h1 : (l / 2) ^ 2 < l ^ 2 := by nlinarith
    exact div_lt_div_of_pos_left (sq_pos_of_pos Real.pi_pos) (by positivity) h1
  exact hE.trans hlt

/-- Zero-extension of test functions from the lower half-slab `(0, l/2)` to `(0, l)`. -/
def embedHalfTest {k : ℕ} {l : ℝ} (hl : 0 < l) (O : Set (SlabPoint k))
    (u : SlabTestFn k (slabInterior (l / 2) O)) : SlabTestFn k (slabInterior l O) :=
  ⟨u.toFun, u.contDiff, u.hasCompactSupport, fun p hp =>
    let hG := u.tsupport_subset hp
    ⟨hG.1, ⟨hG.2.1.1, by linarith [hG.2.1.2]⟩, Set.mem_univ _⟩⟩

/-- Isometric zero-extension `H¹₀(G_{l/2}) →L[ℝ] H¹₀(G_l)`. -/
def embedHalfCLM {k : ℕ} {l : ℝ} (hl : 0 < l) (O : Set (SlabPoint k)) :
    H10Space k (l / 2) O →L[ℝ] H10Space k l O :=
  let onTest : SlabTestFn k (slabInterior (l / 2) O) →L[ℝ] H10Space k l O :=
    LinearMap.mkContinuous
      { toFun := fun u => toH10 (embedHalfTest hl O u)
        map_add' := fun u v => by
          have heq : embedHalfTest hl O (u + v) = embedHalfTest hl O u + embedHalfTest hl O v := by ext; rfl
          rw [heq]; exact UniformSpace.Completion.coe_add _ _
        map_smul' := fun c u => by
          have heq : embedHalfTest hl O (c • u) = c • embedHalfTest hl O u := by ext; rfl
          rw [heq]; exact UniformSpace.Completion.coe_smul c _ }
      1
      (fun u => by
        rw [one_mul]
        change ‖(embedHalfTest hl O u : H10Space k l O)‖ ≤ ‖u‖
        rw [UniformSpace.Completion.norm_coe]
        have hsq : ‖embedHalfTest hl O u‖ ^ 2 = ‖u‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]; rfl
        nlinarith [norm_nonneg (embedHalfTest hl O u), norm_nonneg u])
  extendToCompletion onTest

lemma embedHalfCLM_toH10 {k : ℕ} {l : ℝ} (hl : 0 < l) (O : Set (SlabPoint k))
    (u : SlabTestFn k (slabInterior (l / 2) O)) :
    embedHalfCLM hl O (toH10 u) = toH10 (embedHalfTest hl O u) := by
  change UniformSpace.Completion.extension _ (u : H10Space k (l / 2) O) = _
  rw [UniformSpace.Completion.extension_coe (ContinuousLinearMap.uniformContinuous _)]
  rfl

lemma energyForm_embedHalfCLM {k : ℕ} {E l : ℝ} (hl : 0 < l) (O : Set (SlabPoint k))
    (u v : H10Space k (l / 2) O) :
    energyForm k E l O (embedHalfCLM hl O u) (embedHalfCLM hl O v) =
      energyForm k E (l / 2) O u v := by
  induction u, v using UniformSpace.Completion.induction_on₂ with
  | hp =>
    exact isClosed_eq
      ((energyForm k E l O).continuous₂.comp
        (((embedHalfCLM hl O).continuous.comp continuous_fst).prodMk
          ((embedHalfCLM hl O).continuous.comp continuous_snd)))
      (energyForm k E (l / 2) O).continuous₂
  | ih a b =>
    change energyForm k E l O (embedHalfCLM hl O (toH10 a)) (embedHalfCLM hl O (toH10 b)) =
      energyForm k E (l / 2) O (toH10 a) (toH10 b)
    rw [embedHalfCLM_toH10, embedHalfCLM_toH10, SobolevSlab.energyForm_toH10,
      SobolevSlab.energyForm_toH10]; rfl

/-! ### Smooth even reflection approximation `τ_ε(t) = l/2 - √((t - l/2)² + ε²)` -/

def smoothFold (l ε t : ℝ) : ℝ :=
  l / 2 - Real.sqrt ((t - l / 2) ^ 2 + ε ^ 2)

private lemma smoothFold_symm (l ε t : ℝ) : smoothFold l ε (l - t) = smoothFold l ε t := by
  unfold smoothFold
  have h : (l - t - l / 2) ^ 2 = (t - l / 2) ^ 2 := by ring
  rw [h]

lemma smoothFold_bounds (l : ℝ) {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    min t (l - t) - ε ≤ smoothFold l ε t ∧ smoothFold l ε t ≤ min t (l - t) := by
  have hmin : min t (l - t) = l / 2 - |t - l / 2| := by
    by_cases h : t ≤ l / 2
    · rw [min_eq_left (by linarith), abs_of_nonpos (by linarith)]; ring
    · push Not at h; rw [min_eq_right (by linarith), abs_of_pos (by linarith)]; ring
  rw [hmin, smoothFold]
  have h1 : |t - l / 2| ≤ Real.sqrt ((t - l / 2) ^ 2 + ε ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
  have h2 : Real.sqrt ((t - l / 2) ^ 2 + ε ^ 2) ≤ |t - l / 2| + ε := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ |t - l / 2| + ε)]
    exact Real.sqrt_le_sqrt (by rw [add_sq, sq_abs]; nlinarith [abs_nonneg (t - l / 2)])
  constructor <;> linarith

lemma contDiff_smoothFold (l : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (smoothFold l ε) := by
  unfold smoothFold
  have hsq : ContDiff ℝ (∞ : WithTop ℕ∞) (fun t : ℝ => (t - l / 2) ^ 2 + ε ^ 2) :=
    ((contDiff_id.sub contDiff_const).pow 2).add contDiff_const
  have hsqrt : ContDiff ℝ (∞ : WithTop ℕ∞) (fun t : ℝ => Real.sqrt ((t - l / 2) ^ 2 + ε ^ 2)) :=
    hsq.sqrt fun t => by positivity
  exact contDiff_const.sub hsqrt

private lemma hasDerivAt_smoothFold (l : ℝ) {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    HasDerivAt (smoothFold l ε) (-(t - l / 2) / Real.sqrt ((t - l / 2) ^ 2 + ε ^ 2)) t := by
  unfold smoothFold
  have hpos : 0 < (t - l / 2) ^ 2 + ε ^ 2 := by positivity
  have h1 : HasDerivAt (fun s : ℝ => (s - l / 2) ^ 2 + ε ^ 2) (2 * (t - l / 2)) t := by
    have ha : HasDerivAt (fun s : ℝ => s - l / 2) 1 t := (hasDerivAt_id t).sub_const (l / 2)
    have hb := ha.pow 2
    simpa [pow_one] using hb.add_const (ε ^ 2)
  have h2 : HasDerivAt (fun s : ℝ => Real.sqrt ((s - l / 2) ^ 2 + ε ^ 2))
      (2 * (t - l / 2) / (2 * Real.sqrt ((t - l / 2) ^ 2 + ε ^ 2))) t :=
    h1.sqrt hpos.ne'
  have h3 := (hasDerivAt_const t (l / 2)).sub h2
  convert h3 using 1
  have hsne : Real.sqrt ((t - l / 2) ^ 2 + ε ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  rw [zero_sub]
  field_simp [hsne]

private lemma abs_deriv_smoothFold_le (l : ℝ) {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    |deriv (smoothFold l ε) t| ≤ 1 := by
  rw [(hasDerivAt_smoothFold l hε t).deriv, abs_div, abs_neg,
    abs_of_pos (Real.sqrt_pos.mpr (by positivity : 0 < (t - l / 2) ^ 2 + ε ^ 2)),
    div_le_one (Real.sqrt_pos.mpr (by positivity))]
  rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])

private lemma tendsto_smoothFold (l t : ℝ) :
    Tendsto (fun ε : ℝ => smoothFold l ε t) (𝓝[>] 0) (𝓝 (min t (l - t))) := by
  have hmin : min t (l - t) = l / 2 - |t - l / 2| := by
    by_cases h : t ≤ l / 2
    · rw [min_eq_left (by linarith), abs_of_nonpos (by linarith)]; ring
    · push Not at h; rw [min_eq_right (by linarith), abs_of_pos (by linarith)]; ring
  rw [hmin]
  have hcont : Continuous (fun ε : ℝ => l / 2 - Real.sqrt ((t - l / 2) ^ 2 + ε ^ 2)) := by fun_prop
  have h0 := hcont.continuousAt (x := (0 : ℝ))
  simpa [smoothFold, Real.sqrt_sq_eq_abs] using h0.tendsto.mono_left nhdsWithin_le_nhds

private lemma tendsto_deriv_smoothFold (l : ℝ) {t : ℝ} (ht : t ≠ l / 2) :
    Tendsto (fun ε : ℝ => deriv (smoothFold l ε) t) (𝓝[>] 0)
      (𝓝 (if t < l / 2 then (1 : ℝ) else -1)) := by
  have hpos : 0 < |t - l / 2| := abs_pos.mpr (sub_ne_zero.mpr ht)
  have hval : -(t - l / 2) / |t - l / 2| = if t < l / 2 then (1 : ℝ) else -1 := by
    have hne : t - l / 2 ≠ 0 := sub_ne_zero.mpr ht
    split_ifs with hlt
    · rw [abs_of_neg (sub_neg.mpr hlt), div_self (neg_ne_zero.mpr hne)]
    · have hgt : l / 2 < t := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm ht)
      rw [abs_of_pos (sub_pos.mpr hgt), neg_div, div_self hne]
  rw [← hval]
  have hcont : ContinuousAt (fun ε : ℝ => -(t - l / 2) / Real.sqrt ((t - l / 2) ^ 2 + ε ^ 2)) 0 := by
    refine ContinuousAt.div continuousAt_const (by fun_prop) ?_
    simpa [Real.sqrt_sq_eq_abs] using hpos.ne'
  have hlim : Tendsto (fun ε : ℝ => -(t - l / 2) / Real.sqrt ((t - l / 2) ^ 2 + ε ^ 2)) (𝓝[>] 0)
      (𝓝 (-(t - l / 2) / |t - l / 2|)) := by
    simpa [Real.sqrt_sq_eq_abs] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) => ?_)
  exact (hasDerivAt_smoothFold l hε t).deriv.symm

/-- Tube thickening for a compact subset `K` of an open set `U ⊆ SlabPoint k`. -/
private lemma exists_radius_slab_subset {k : ℕ} {K U : Set (SlabPoint k)}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ r > 0, ∀ p ∈ K, Metric.ball p r ⊆ U := by
  by_cases hUc : Uᶜ.Nonempty
  · by_cases hKne : K.Nonempty
    · obtain ⟨x, hxK, hxmin⟩ := hK.exists_isMinOn hKne
        (Metric.continuous_infDist_pt Uᶜ).continuousOn
      have hpos : 0 < Metric.infDist x Uᶜ :=
        (hU.isClosed_compl.notMem_iff_infDist_pos hUc).mp (fun h => h (hKU hxK))
      refine ⟨Metric.infDist x Uᶜ / 2, by positivity, fun p hp q hq => ?_⟩
      by_contra hqUc
      have h1 : Metric.infDist x Uᶜ ≤ Metric.infDist p Uᶜ := hxmin hp
      have h2 : Metric.infDist p Uᶜ ≤ dist p q := Metric.infDist_le_dist_of_mem hqUc
      rw [Metric.mem_ball, dist_comm] at hq
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hKne; subst hKne
      exact ⟨1, one_pos, fun _ h => h.elim⟩
  · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hUc; subst hUc
    exact ⟨1, one_pos, fun _ _ => Set.subset_univ _⟩

private lemma integrable_finset_sum_slab {k : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → SlabPoint k → ℝ) (hF : ∀ i ∈ s, Integrable (F i) (volume : Measure (SlabPoint k))) :
    Integrable (fun p : SlabPoint k => ∑ i ∈ s, F i p) (volume : Measure (SlabPoint k)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := hF a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hF i (Finset.mem_insert_of_mem hi))
    exact (h1.add h2).congr (.of_forall fun p => by simp [Finset.sum_insert ha])

private lemma integral_finset_sum_slab {k : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → SlabPoint k → ℝ) (hF : ∀ i ∈ s, Integrable (F i) (volume : Measure (SlabPoint k))) :
    ∫ p : SlabPoint k, (∑ i ∈ s, F i p) = ∑ i ∈ s, ∫ p : SlabPoint k, F i p := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := hF a (Finset.mem_insert_self a s)
    have h2 := integrable_finset_sum_slab s F (fun i hi => hF i (Finset.mem_insert_of_mem hi))
    have heq : (fun p => ∑ i ∈ insert a s, F i p) = fun p => F a p + ∑ i ∈ s, F i p := by
      ext p; exact Finset.sum_insert ha
    rw [heq, integral_add h1 h2, ih (fun i hi => hF i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha]

private lemma continuous_finset_sum_loc {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    convert h1.add h2 using 1; ext x; simp [Finset.sum_insert ha]

private lemma tendsto_finset_sum_loc {α ι : Type*} {l : Filter α}
    (s : Finset ι) (f : ι → α → ℝ) (g : ι → ℝ) (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, g i)) := by
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    simpa [Finset.sum_insert ha] using h1.add h2

/-- For a test function `u ∈ C_c^∞(G)` and small `ε > 0`, `p ↦ u(τ_ε(p.1), p.2)` is a smooth
compactly supported test function in `slabInterior l (doubleLower l O)`. -/
def foldedTestFn {k : ℕ} {l : ℝ} (_hl : 0 < l) {O : Set (SlabPoint k)}
    (u : SlabTestFn k (slabInterior l O)) {ε : ℝ} (hε : 0 < ε)
    (hε_ball : ∀ p ∈ tsupport u.toFun, Metric.ball p (2 * ε) ⊆ slabInterior l O) :
    SlabTestFn k (slabInterior l (doubleLower l O)) where
  toFun p := u.toFun (smoothFold l ε p.1, p.2)
  contDiff := u.contDiff.comp (((contDiff_smoothFold l hε).comp contDiff_fst).prodMk contDiff_snd)
  hasCompactSupport := by
    have hK : IsCompact (Set.Icc (0 : ℝ) l ×ˢ (Prod.snd '' tsupport u.toFun)) :=
      isCompact_Icc.prod (u.hasCompactSupport.image continuous_snd)
    refine HasCompactSupport.of_support_subset_isCompact hK fun p hp => ?_
    have hmem : (smoothFold l ε p.1, p.2) ∈ tsupport u.toFun :=
      subset_tsupport u.toFun (Function.mem_support.mp hp)
    have hG := u.tsupport_subset hmem
    have hle := (smoothFold_bounds l hε p.1).2
    have h0lt : 0 < min p.1 (l - p.1) := lt_of_lt_of_le hG.2.1.1 hle
    exact ⟨⟨(lt_of_lt_of_le h0lt (min_le_left _ _)).le,
      by linarith [lt_of_lt_of_le h0lt (min_le_right _ _)]⟩, ⟨_, hmem, rfl⟩⟩
  tsupport_subset := by
    intro p hp
    have hpre : (smoothFold l ε p.1, p.2) ∈ tsupport u.toFun := by
      have hsub : Function.support (fun q : SlabPoint k => u.toFun (smoothFold l ε q.1, q.2)) ⊆
          (fun q : SlabPoint k => (smoothFold l ε q.1, q.2)) ⁻¹' Function.support u.toFun := fun _ h => h
      exact closure_minimal (hsub.trans (preimage_mono subset_closure))
        ((isClosed_tsupport u.toFun).preimage
          (((contDiff_smoothFold l hε).continuous.comp continuous_fst).prodMk continuous_snd)) hp
    have hG := u.tsupport_subset hpre
    have hbd := smoothFold_bounds l hε p.1
    have h0lt : 0 < min p.1 (l - p.1) := lt_of_lt_of_le hG.2.1.1 hbd.2
    have hdist : dist ((min p.1 (l - p.1), p.2) : SlabPoint k) (smoothFold l ε p.1, p.2) < 2 * ε := by
      rw [Prod.dist_eq, dist_self, max_eq_left (by positivity : (0 : ℝ) ≤ dist (min p.1 (l - p.1)) (smoothFold l ε p.1)),
        Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hbd.2)]
      linarith [hbd.1]
    have hmin_in : (min p.1 (l - p.1), p.2) ∈ slabInterior l O := hε_ball _ hpre hdist
    exact ⟨hmin_in.1, ⟨lt_of_lt_of_le h0lt (min_le_left _ _),
      by linarith [lt_of_lt_of_le h0lt (min_le_right _ _)]⟩, Set.mem_univ _⟩

private lemma fderiv_foldedTestFn {k : ℕ} {l : ℝ} (hl : 0 < l) {O : Set (SlabPoint k)}
    (u : SlabTestFn k (slabInterior l O)) {ε : ℝ} (hε : 0 < ε)
    (hε_ball : ∀ p ∈ tsupport u.toFun, Metric.ball p (2 * ε) ⊆ slabInterior l O)
    (p v : SlabPoint k) :
    fderiv ℝ (foldedTestFn hl u hε hε_ball).toFun p v =
      fderiv ℝ u.toFun (smoothFold l ε p.1, p.2) (deriv (smoothFold l ε) p.1 * v.1, v.2) := by
  let φ : SlabPoint k → SlabPoint k := fun q => (smoothFold l ε q.1, q.2)
  have hu1 : HasFDerivAt u.toFun (fderiv ℝ u.toFun (φ p)) (φ p) :=
    ((u.contDiff.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).differentiable one_ne_zero (φ p)).hasFDerivAt
  have h1 : HasDerivAt (smoothFold l ε) (deriv (smoothFold l ε) p.1) p.1 :=
    (hasDerivAt_smoothFold l hε p.1).deriv ▸ hasDerivAt_smoothFold l hε p.1
  have hφ1 : HasFDerivAt (fun q : SlabPoint k => smoothFold l ε q.1)
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv (smoothFold l ε) p.1)).comp
        (ContinuousLinearMap.fst ℝ ℝ (Euc k))) p :=
    h1.hasFDerivAt.comp p (ContinuousLinearMap.fst ℝ ℝ (Euc k)).hasFDerivAt
  have hφ : HasFDerivAt φ
      (((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv (smoothFold l ε) p.1)).comp
        (ContinuousLinearMap.fst ℝ ℝ (Euc k))).prod (ContinuousLinearMap.snd ℝ ℝ (Euc k))) p :=
    hφ1.prodMk (ContinuousLinearMap.snd ℝ ℝ (Euc k)).hasFDerivAt
  have hcomp := hu1.comp p hφ
  change fderiv ℝ (u.toFun ∘ φ) p v = _
  rw [hcomp.fderiv]
  simp [φ, mul_comm]

private lemma pdT_foldedTestFn {k : ℕ} {l : ℝ} (hl : 0 < l) {O : Set (SlabPoint k)}
    (u : SlabTestFn k (slabInterior l O)) {ε : ℝ} (hε : 0 < ε)
    (hε_ball : ∀ p ∈ tsupport u.toFun, Metric.ball p (2 * ε) ⊆ slabInterior l O)
    (p : SlabPoint k) :
    pdT (foldedTestFn hl u hε hε_ball).toFun p =
      deriv (smoothFold l ε) p.1 * pdT u.toFun (smoothFold l ε p.1, p.2) := by
  unfold pdT
  rw [fderiv_foldedTestFn]
  have hvec : (deriv (smoothFold l ε) p.1 * (1 : ℝ), (0 : Euc k)) =
      deriv (smoothFold l ε) p.1 • ((1 : ℝ), (0 : Euc k)) := by ext <;> simp
  rw [hvec, map_smul]; rfl

private lemma pdY_foldedTestFn {k : ℕ} {l : ℝ} (hl : 0 < l) {O : Set (SlabPoint k)}
    (u : SlabTestFn k (slabInterior l O)) {ε : ℝ} (hε : 0 < ε)
    (hε_ball : ∀ p ∈ tsupport u.toFun, Metric.ball p (2 * ε) ⊆ slabInterior l O)
    (i : Fin k) (p : SlabPoint k) :
    pdY i (foldedTestFn hl u hε hε_ball).toFun p =
      pdY i u.toFun (smoothFold l ε p.1, p.2) := by
  unfold pdY
  rw [fderiv_foldedTestFn]
  simp

/-- Measure zero of the horizontal hyperplane `{p : SlabPoint k | p.1 = c}`. -/
private lemma ae_fst_ne {k : ℕ} (c : ℝ) :
    ∀ᵐ p : SlabPoint k ∂volume, p.1 ≠ c := by
  rw [ae_iff]
  have hset : {p : SlabPoint k | ¬ p.1 ≠ c} = ({c} : Set ℝ) ×ˢ (Set.univ : Set (Euc k)) := by
    ext ⟨t, y⟩; simp
  rw [hset, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]

/-- Lower-half even reflection of a test function `u ∈ C_c^∞(G)` as an element of
`H¹₀(G^{(0)})`, together with its exact `H¹` norm formula. -/
lemma exists_evenReflect0_test {k : ℕ} {l : ℝ} (hl : 0 < l)
    {O : Set (SlabPoint k)} (hO : IsOpen O)
    (u : SlabTestFn k (slabInterior l O)) :
    ∃ w : H10Space k l (doubleLower l O),
      (∃ (r₀ : ℝ) (_hr₀ : 0 < r₀)
        (hball : ∀ p ∈ tsupport u.toFun, Metric.ball p r₀ ⊆ slabInterior l O),
        Tendsto (fun n : ℕ =>
          toH10 (foldedTestFn hl u (ε := r₀ / (4 * ((n : ℝ) + 1))) (by positivity)
            (fun p hp => (Metric.ball_subset_ball (by
              have : 2 * (r₀ / (4 * ((n : ℝ) + 1))) ≤ r₀ := by
                have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
                rw [mul_div, div_le_iff₀ (by positivity)]
                nlinarith
              exact this)).trans (hball p hp))))
          atTop (nhds w)) ∧
      ‖w‖ ^ 2 = 2 * ∫ p in {p : SlabPoint k | p.1 < l / 2}, (gradInner u.toFun u.toFun p + u.toFun p * u.toFun p) := by
  have hG_open : IsOpen (slabInterior l O) := hO.inter (isOpen_Ioo.prod isOpen_univ)
  obtain ⟨r₀, hr₀, hball⟩ := exists_radius_slab_subset u.hasCompactSupport hG_open u.tsupport_subset
  let ε : ℕ → ℝ := fun n => r₀ / (4 * ((n : ℝ) + 1))
  have hε_pos : ∀ n, 0 < ε n := fun n => by dsimp [ε]; positivity
  have hε_ball : ∀ n, ∀ p ∈ tsupport u.toFun, Metric.ball p (2 * ε n) ⊆ slabInterior l O := fun n p hp =>
    (Metric.ball_subset_ball (by
      dsimp [ε]
      have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
      rw [mul_div, div_le_iff₀ (by positivity)]; nlinarith)).trans (hball p hp)
  have hε_lim : Tendsto ε atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall hε_pos)
    have h1 : Tendsto (fun n : ℕ => (r₀ / 4) * (((n + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 ((r₀ / 4) * 0)) :=
      tendsto_const_nhds.mul (tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1))
    rw [mul_zero] at h1
    refine h1.congr fun n => ?_
    dsimp [ε]; push_cast; field_simp
  let seq : ℕ → SlabTestFn k (slabInterior l (doubleLower l O)) :=
    fun n => foldedTestFn hl u (hε_pos n) (hε_ball n)
  -- Explicit a.e. limit components on the compact box Kbox = [0, l] × (snd '' tsupport u)
  set Kbox : Set (SlabPoint k) := Set.Icc (0 : ℝ) l ×ˢ (Prod.snd '' tsupport u.toFun)
  have hKbox_cpt : IsCompact Kbox := isCompact_Icc.prod (u.hasCompactSupport.image continuous_snd)
  have hKbox_meas : MeasurableSet Kbox := hKbox_cpt.isClosed.measurableSet
  have hseq_supp : ∀ n p, p ∉ Kbox →
      (seq n).toFun p = 0 ∧ pdT (seq n).toFun p = 0 ∧ ∀ i, pdY i (seq n).toFun p = 0 := by
    intro n p hp
    have hnot : p ∉ tsupport (seq n).toFun := by
      intro hmem
      have hsub : Function.support (seq n).toFun ⊆ Kbox := fun q hq => by
        have hm : (smoothFold l (ε n) q.1, q.2) ∈ tsupport u.toFun :=
          subset_tsupport u.toFun (Function.mem_support.mp hq)
        have hG := u.tsupport_subset hm
        have hle := (smoothFold_bounds l (hε_pos n) q.1).2
        have h0lt : 0 < min q.1 (l - q.1) := lt_of_lt_of_le hG.2.1.1 hle
        exact ⟨⟨(lt_of_lt_of_le h0lt (min_le_left _ _)).le,
          by linarith [lt_of_lt_of_le h0lt (min_le_right _ _)]⟩, ⟨_, hm, rfl⟩⟩
      exact hp (closure_minimal hsub hKbox_cpt.isClosed hmem)
    have hev : (seq n).toFun =ᶠ[𝓝 p] fun _ => (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp hnot
    have hfd : fderiv ℝ (seq n).toFun p = 0 := by rw [hev.fderiv_eq, fderiv_const_apply]
    exact ⟨hev.eq_of_nhds, by simp [pdT, hfd], fun i => by simp [pdY, hfd]⟩
  -- Uniform bounds on u, pdT u, pdY u
  have hu1 : ContDiff ℝ (1 : WithTop ℕ∞) u.toFun := u.contDiff.of_le (by simp)
  have hpdT_cont : Continuous (pdT u.toFun) := (hu1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hpdT_cs : HasCompactSupport (pdT u.toFun) :=
    HasCompactSupport.comp_left (u.hasCompactSupport.fderiv ℝ) (g := fun L : SlabPoint k →L[ℝ] ℝ => L (1, 0)) rfl
  obtain ⟨M0, hM0_nn, hM0⟩ : ∃ M ≥ 0, ∀ p, |u.toFun p| ≤ M := by
    obtain ⟨C, hC⟩ := u.contDiff.continuous.bounded_above_of_compact_support u.hasCompactSupport
    exact ⟨max C 0, le_max_right _ _, fun p => (hC p).trans (le_max_left _ _)⟩
  obtain ⟨MT, hMT_nn, hMT⟩ : ∃ M ≥ 0, ∀ p, |pdT u.toFun p| ≤ M := by
    obtain ⟨C, hC⟩ := hpdT_cont.bounded_above_of_compact_support hpdT_cs
    exact ⟨max C 0, le_max_right _ _, fun p => (hC p).trans (le_max_left _ _)⟩
  have hMY_ex : ∀ i : Fin k, ∃ M ≥ 0, ∀ p, |pdY i u.toFun p| ≤ M := fun i => by
    have hc : Continuous (pdY i u.toFun) := (hu1.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hcs : HasCompactSupport (pdY i u.toFun) :=
      HasCompactSupport.comp_left (u.hasCompactSupport.fderiv ℝ)
        (g := fun L : SlabPoint k →L[ℝ] ℝ => L (0, EuclideanSpace.single i 1)) rfl
    obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hcs
    exact ⟨max C 0, le_max_right _ _, fun p => (hC p).trans (le_max_left _ _)⟩
  choose MY hMY_nn hMY using hMY_ex
  -- Define pointwise limits
  let valLim : SlabPoint k → ℝ := fun p => u.toFun (min p.1 (l - p.1), p.2)
  let pdTLim : SlabPoint k → ℝ := fun p => (if p.1 < l / 2 then (1 : ℝ) else -1) * pdT u.toFun (min p.1 (l - p.1), p.2)
  let pdYLim : Fin k → SlabPoint k → ℝ := fun i p => pdY i u.toFun (min p.1 (l - p.1), p.2)
  have hlim_supp : ∀ p, p ∉ Kbox → valLim p = 0 ∧ pdTLim p = 0 ∧ ∀ i, pdYLim i p = 0 := by
    intro p hp
    have hnot : (min p.1 (l - p.1), p.2) ∉ tsupport u.toFun := fun hmem => by
      have hG := u.tsupport_subset hmem
      have h0lt : 0 < min p.1 (l - p.1) := hG.2.1.1
      exact hp ⟨⟨(lt_of_lt_of_le h0lt (min_le_left _ _)).le,
        by linarith [lt_of_lt_of_le h0lt (min_le_right _ _)]⟩, ⟨_, hmem, rfl⟩⟩
    have hev : u.toFun =ᶠ[𝓝 (min p.1 (l - p.1), p.2)] fun _ => (0 : ℝ) :=
      notMem_tsupport_iff_eventuallyEq.mp hnot
    have hfd : fderiv ℝ u.toFun (min p.1 (l - p.1), p.2) = 0 := by rw [hev.fderiv_eq, fderiv_const_apply]
    exact ⟨hev.eq_of_nhds, by simp [pdTLim, pdT, hfd], fun i => by simp [pdYLim, pdY, hfd]⟩
  -- DCT: ∫ ((pdT seq_n - pdTLim)^2 + ∑ (pdY seq_n - pdYLim)^2 + (seq_n - valLim)^2) → 0
  let diffInt : ℕ → SlabPoint k → ℝ := fun n p =>
    (pdT (seq n).toFun p - pdTLim p) ^ 2 +
    (∑ i : Fin k, (pdY i (seq n).toFun p - pdYLim i p) ^ 2) +
    ((seq n).toFun p - valLim p) ^ 2
  set Cdom : ℝ := (2 * MT) ^ 2 + (∑ i : Fin k, (2 * MY i) ^ 2) + (2 * M0) ^ 2
  have hdiff_lim : Tendsto (fun n => ∫ p : SlabPoint k, diffInt n p) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _p : SlabPoint k, (0 : ℝ) := by simp
    rw [h0]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (Kbox.indicator fun _ => Cdom) ?_
      ((integrableOn_const (C := Cdom) hKbox_cpt.measure_lt_top.ne).integrable_indicator hKbox_meas) ?_ ?_
    · intro n
      have hc_seq := (seq n).contDiff.continuous
      have hseq1 : ContDiff ℝ (1 : WithTop ℕ∞) (seq n).toFun := (seq n).contDiff.of_le (by simp)
      have hc_T : Continuous (pdT (seq n).toFun) := (hseq1.continuous_fderiv one_ne_zero).clm_apply continuous_const
      have hm_min : Measurable (fun p : SlabPoint k => (min p.1 (l - p.1), p.2)) :=
        ((continuous_fst.min (continuous_const.sub continuous_fst)).prodMk continuous_snd).measurable
      have hm_val : Measurable valLim := u.contDiff.continuous.measurable.comp hm_min
      have hm_T : Measurable pdTLim :=
        (Measurable.ite (measurableSet_lt measurable_fst measurable_const) measurable_const measurable_const).mul
          (hpdT_cont.measurable.comp hm_min)
      have hm_Y : ∀ i : Fin k, Measurable (fun p => (pdY i (seq n).toFun p - pdYLim i p) ^ 2) := fun i => by
        have hc_Yi : Continuous (pdY i (seq n).toFun) := (hseq1.continuous_fderiv one_ne_zero).clm_apply continuous_const
        have hc_Yu : Continuous (pdY i u.toFun) := (hu1.continuous_fderiv one_ne_zero).clm_apply continuous_const
        exact (hc_Yi.measurable.sub (hc_Yu.measurable.comp hm_min)).pow_const 2
      exact ((((hc_T.measurable.sub hm_T).pow_const 2).add (Finset.measurable_sum Finset.univ fun i _ => hm_Y i)).add
        ((hc_seq.measurable.sub hm_val).pow_const 2)).aestronglyMeasurable
    · intro n
      refine Eventually.of_forall fun p => ?_
      have hnn : 0 ≤ diffInt n p :=
        add_nonneg (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (sq_nonneg _)
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      by_cases hp : p ∈ Kbox
      · rw [Set.indicator_of_mem hp]
        have h1 : (pdT (seq n).toFun p - pdTLim p) ^ 2 ≤ (2 * MT) ^ 2 := by
          rw [← sq_abs]; refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
          calc |pdT (seq n).toFun p - pdTLim p| ≤ |pdT (seq n).toFun p| + |pdTLim p| := abs_sub _ _
            _ ≤ MT + MT := by
                refine add_le_add ?_ ?_
                · rw [pdT_foldedTestFn, abs_mul]
                  calc |deriv (smoothFold l (ε n)) p.1| * |pdT u.toFun (smoothFold l (ε n) p.1, p.2)|
                      ≤ 1 * MT := mul_le_mul (abs_deriv_smoothFold_le l (hε_pos n) p.1) (hMT _) (abs_nonneg _) zero_le_one
                    _ = MT := one_mul MT
                · dsimp [pdTLim]; rw [abs_mul]; split_ifs <;> simp [hMT]
            _ = 2 * MT := by ring
        have h2 : ∑ i : Fin k, (pdY i (seq n).toFun p - pdYLim i p) ^ 2 ≤ ∑ i : Fin k, (2 * MY i) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [← sq_abs]; refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
          rw [pdY_foldedTestFn]
          calc |pdY i u.toFun (smoothFold l (ε n) p.1, p.2) - pdY i u.toFun (min p.1 (l - p.1), p.2)|
              ≤ |pdY i u.toFun (smoothFold l (ε n) p.1, p.2)| + |pdY i u.toFun (min p.1 (l - p.1), p.2)| := abs_sub _ _
            _ ≤ MY i + MY i := add_le_add (hMY i _) (hMY i _)
            _ = 2 * MY i := by ring
        have h3 : ((seq n).toFun p - valLim p) ^ 2 ≤ (2 * M0) ^ 2 := by
          rw [← sq_abs]; refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
          calc |u.toFun (smoothFold l (ε n) p.1, p.2) - u.toFun (min p.1 (l - p.1), p.2)|
              ≤ |u.toFun (smoothFold l (ε n) p.1, p.2)| + |u.toFun (min p.1 (l - p.1), p.2)| := abs_sub _ _
            _ ≤ M0 + M0 := add_le_add (hM0 _) (hM0 _)
            _ = 2 * M0 := by ring
        dsimp [diffInt, Cdom]; linarith
      · rw [Set.indicator_of_notMem hp]
        obtain ⟨hs0, hsT, hsY⟩ := hseq_supp n p hp
        obtain ⟨hl0, hlT, hlY⟩ := hlim_supp p hp
        simp [diffInt, hs0, hsT, hsY, hl0, hlT, hlY]
    · filter_upwards [ae_fst_ne (k := k) (l / 2)] with p hp
      have hfold_lim : Tendsto (fun n => (smoothFold l (ε n) p.1, p.2)) atTop (𝓝 (min p.1 (l - p.1), p.2)) :=
        ((tendsto_smoothFold l p.1).comp hε_lim).prodMk_nhds tendsto_const_nhds
      have hT_lim : Tendsto (fun n => pdT (seq n).toFun p) atTop (𝓝 (pdTLim p)) := by
        have h1 := ((tendsto_deriv_smoothFold l hp).comp hε_lim).mul
          (hpdT_cont.continuousAt.tendsto.comp hfold_lim)
        refine h1.congr fun n => (pdT_foldedTestFn hl u (hε_pos n) (hε_ball n) p).symm
      have hY_lim : ∀ i : Fin k, Tendsto (fun n => (pdY i (seq n).toFun p - pdYLim i p) ^ 2) atTop (𝓝 0) := fun i => by
        have hc : Continuous (pdY i u.toFun) := (hu1.continuous_fderiv one_ne_zero).clm_apply continuous_const
        have h1 : Tendsto (fun n => pdY i (seq n).toFun p) atTop (𝓝 (pdYLim i p)) :=
          (hc.continuousAt.tendsto.comp hfold_lim).congr fun n =>
            (pdY_foldedTestFn hl u (hε_pos n) (hε_ball n) i p).symm
        simpa [sub_self] using (h1.sub (tendsto_const_nhds (x := pdYLim i p))).pow 2
      have hv_lim : Tendsto (fun n => ((seq n).toFun p - valLim p) ^ 2) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n => (seq n).toFun p) atTop (𝓝 (valLim p)) :=
          u.contDiff.continuous.continuousAt.tendsto.comp hfold_lim
        simpa [sub_self] using (h1.sub (tendsto_const_nhds (x := valLim p))).pow 2
      have hT2 : Tendsto (fun n => (pdT (seq n).toFun p - pdTLim p) ^ 2) atTop (𝓝 0) := by
        simpa [sub_self] using (hT_lim.sub (tendsto_const_nhds (x := pdTLim p))).pow 2
      have hsumY : Tendsto (fun n => ∑ i : Fin k, (pdY i (seq n).toFun p - pdYLim i p) ^ 2) atTop (𝓝 0) := by
        have h0' : (0 : ℝ) = ∑ _i : Fin k, (0 : ℝ) := by simp
        rw [h0']
        exact tendsto_finset_sum_loc Finset.univ _ _ fun i _ => hY_lim i
      simpa [diffInt] using (hT2.add hsumY).add hv_lim
  -- Deduce CauchySeq (fun n => toH10 (seq n))
  have hcauchy : CauchySeq (fun n => toH10 (seq n)) := by
    rw [Metric.cauchySeq_iff]
    intro δ hδ
    rw [Metric.tendsto_atTop] at hdiff_lim
    obtain ⟨N, hN⟩ := hdiff_lim (δ ^ 2 / 4) (by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    have hsq : ‖toH10 (seq m) - toH10 (seq n)‖ ^ 2 ≤
        (2 * ∫ p : SlabPoint k, diffInt m p) + (2 * ∫ p : SlabPoint k, diffInt n p) := by
      have hcoe : ‖toH10 (seq m) - toH10 (seq n)‖ ^ 2 = h1Inner (seq m - seq n).toFun (seq m - seq n).toFun := by
        rw [toH10, toH10, ← UniformSpace.Completion.coe_sub, UniformSpace.Completion.norm_coe,
          ← real_inner_self_eq_norm_sq]; rfl
      rw [hcoe, h1Inner]
      have hpt : ∀ p : SlabPoint k,
          gradInner (seq m - seq n).toFun (seq m - seq n).toFun p +
            (seq m - seq n).toFun p * (seq m - seq n).toFun p ≤
          2 * diffInt m p + 2 * diffInt n p := by
        intro p
        have hdm : DifferentiableAt ℝ (seq m).toFun p := ((seq m).contDiff.of_le (by simp)).differentiable one_ne_zero p
        have hdn : DifferentiableAt ℝ (seq n).toFun p := ((seq n).contDiff.of_le (by simp)).differentiable one_ne_zero p
        have hfun_sub : (seq m - seq n).toFun = fun q => (seq m).toFun q - (seq n).toFun q := by
          ext q; change (seq m).toFun q + -(seq n).toFun q = _; ring
        have hT : pdT (seq m - seq n).toFun p = pdT (seq m).toFun p - pdT (seq n).toFun p := by
          rw [pdT, hfun_sub, fderiv_fun_sub hdm hdn]; rfl
        have hY : ∀ i, pdY i (seq m - seq n).toFun p = pdY i (seq m).toFun p - pdY i (seq n).toFun p := fun i => by
          rw [pdY, hfun_sub, fderiv_fun_sub hdm hdn]; rfl
        have hval : (seq m - seq n).toFun p = (seq m).toFun p - (seq n).toFun p := by
          change (seq m).toFun p + -(seq n).toFun p = _; ring
        have h1 : (pdT (seq m).toFun p - pdT (seq n).toFun p) ^ 2 ≤
            2 * (pdT (seq m).toFun p - pdTLim p) ^ 2 + 2 * (pdT (seq n).toFun p - pdTLim p) ^ 2 := by
          nlinarith [sq_nonneg ((pdT (seq m).toFun p - pdTLim p) + (pdT (seq n).toFun p - pdTLim p))]
        have h2 : ∑ i : Fin k, (pdY i (seq m).toFun p - pdY i (seq n).toFun p) ^ 2 ≤
            2 * (∑ i : Fin k, (pdY i (seq m).toFun p - pdYLim i p) ^ 2) +
            2 * (∑ i : Fin k, (pdY i (seq n).toFun p - pdYLim i p) ^ 2) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun i _ => ?_
          nlinarith [sq_nonneg ((pdY i (seq m).toFun p - pdYLim i p) + (pdY i (seq n).toFun p - pdYLim i p))]
        have h3 : ((seq m).toFun p - (seq n).toFun p) ^ 2 ≤
            2 * ((seq m).toFun p - valLim p) ^ 2 + 2 * ((seq n).toFun p - valLim p) ^ 2 := by
          nlinarith [sq_nonneg (((seq m).toFun p - valLim p) + ((seq n).toFun p - valLim p))]
        simp only [gradInner, hT, hY, hval, diffInt, ← sq]
        linarith
      have hint_diff : ∀ r : ℕ, Integrable (diffInt r) (volume : Measure (SlabPoint k)) := fun r => by
        refine ((integrableOn_const (C := Cdom) hKbox_cpt.measure_lt_top.ne).integrable_indicator hKbox_meas).mono' ?_ ?_
        · have hc_seq := (seq r).contDiff.continuous
          have hseq1 : ContDiff ℝ (1 : WithTop ℕ∞) (seq r).toFun := (seq r).contDiff.of_le (by simp)
          have hc_T : Continuous (pdT (seq r).toFun) := (hseq1.continuous_fderiv one_ne_zero).clm_apply continuous_const
          have hm_min : Measurable (fun p : SlabPoint k => (min p.1 (l - p.1), p.2)) :=
            ((continuous_fst.min (continuous_const.sub continuous_fst)).prodMk continuous_snd).measurable
          have hm_val : Measurable valLim := u.contDiff.continuous.measurable.comp hm_min
          have hm_T : Measurable pdTLim :=
            (Measurable.ite (measurableSet_lt measurable_fst measurable_const) measurable_const measurable_const).mul
              (hpdT_cont.measurable.comp hm_min)
          have hm_Y : ∀ i : Fin k, Measurable (fun p => (pdY i (seq r).toFun p - pdYLim i p) ^ 2) := fun i => by
            have hc_Yi : Continuous (pdY i (seq r).toFun) := (hseq1.continuous_fderiv one_ne_zero).clm_apply continuous_const
            have hc_Yu : Continuous (pdY i u.toFun) := (hu1.continuous_fderiv one_ne_zero).clm_apply continuous_const
            exact (hc_Yi.measurable.sub (hc_Yu.measurable.comp hm_min)).pow_const 2
          exact ((((hc_T.measurable.sub hm_T).pow_const 2).add (Finset.measurable_sum Finset.univ fun i _ => hm_Y i)).add
            ((hc_seq.measurable.sub hm_val).pow_const 2)).aestronglyMeasurable
        · refine Eventually.of_forall fun p => ?_
          have hnn : 0 ≤ diffInt r p :=
            add_nonneg (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (sq_nonneg _)
          rw [Real.norm_eq_abs, abs_of_nonneg hnn]
          by_cases hp : p ∈ Kbox
          · rw [Set.indicator_of_mem hp]
            have h1 : (pdT (seq r).toFun p - pdTLim p) ^ 2 ≤ (2 * MT) ^ 2 := by
              rw [← sq_abs]; refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
              calc |pdT (seq r).toFun p - pdTLim p| ≤ |pdT (seq r).toFun p| + |pdTLim p| := abs_sub _ _
                _ ≤ MT + MT := by
                    refine add_le_add ?_ ?_
                    · rw [pdT_foldedTestFn, abs_mul]
                      calc |deriv (smoothFold l (ε r)) p.1| * |pdT u.toFun (smoothFold l (ε r) p.1, p.2)|
                          ≤ 1 * MT := mul_le_mul (abs_deriv_smoothFold_le l (hε_pos r) p.1) (hMT _) (abs_nonneg _) zero_le_one
                        _ = MT := one_mul MT
                    · dsimp [pdTLim]; rw [abs_mul]; split_ifs <;> simp [hMT]
                _ = 2 * MT := by ring
            have h2 : ∑ i : Fin k, (pdY i (seq r).toFun p - pdYLim i p) ^ 2 ≤ ∑ i : Fin k, (2 * MY i) ^ 2 := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [← sq_abs]; refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
              rw [pdY_foldedTestFn]
              calc |pdY i u.toFun (smoothFold l (ε r) p.1, p.2) - pdY i u.toFun (min p.1 (l - p.1), p.2)|
                  ≤ |pdY i u.toFun (smoothFold l (ε r) p.1, p.2)| + |pdY i u.toFun (min p.1 (l - p.1), p.2)| := abs_sub _ _
                _ ≤ MY i + MY i := add_le_add (hMY i _) (hMY i _)
                _ = 2 * MY i := by ring
            have h3 : ((seq r).toFun p - valLim p) ^ 2 ≤ (2 * M0) ^ 2 := by
              rw [← sq_abs]; refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
              calc |u.toFun (smoothFold l (ε r) p.1, p.2) - u.toFun (min p.1 (l - p.1), p.2)|
                  ≤ |u.toFun (smoothFold l (ε r) p.1, p.2)| + |u.toFun (min p.1 (l - p.1), p.2)| := abs_sub _ _
                _ ≤ M0 + M0 := add_le_add (hM0 _) (hM0 _)
                _ = 2 * M0 := by ring
            dsimp [diffInt, Cdom]; linarith
          · rw [Set.indicator_of_notMem hp]
            obtain ⟨hs0, hsT, hsY⟩ := hseq_supp r p hp
            obtain ⟨hl0, hlT, hlY⟩ := hlim_supp p hp
            simp [diffInt, hs0, hsT, hsY, hl0, hlT, hlY]
      have hint_lhs : Integrable (fun p =>
          gradInner (seq m - seq n).toFun (seq m - seq n).toFun p +
            (seq m - seq n).toFun p * (seq m - seq n).toFun p) := by
        have h1 := ((seq m - seq n).contDiff.of_le (by simp)).continuous_fderiv one_ne_zero
        have hT : Integrable (fun p => pdT (seq m - seq n).toFun p * pdT (seq m - seq n).toFun p) :=
          ((h1.clm_apply continuous_const).mul (h1.clm_apply continuous_const)).integrable_of_hasCompactSupport
            (HasCompactSupport.comp_left ((seq m - seq n).hasCompactSupport.fderiv ℝ)
              (g := fun L : SlabPoint k →L[ℝ] ℝ => L (1, 0)) rfl).mul_right
        have hY : Integrable (fun p => ∑ i : Fin k, pdY i (seq m - seq n).toFun p * pdY i (seq m - seq n).toFun p) :=
          integrable_finset_sum_slab Finset.univ _ fun i _ =>
            ((h1.clm_apply continuous_const).mul (h1.clm_apply continuous_const)).integrable_of_hasCompactSupport
              (HasCompactSupport.comp_left ((seq m - seq n).hasCompactSupport.fderiv ℝ)
                (g := fun L : SlabPoint k →L[ℝ] ℝ => L (0, EuclideanSpace.single i 1)) rfl).mul_right
        have hv : Integrable (fun p => (seq m - seq n).toFun p * (seq m - seq n).toFun p) :=
          ((seq m - seq n).contDiff.continuous.mul (seq m - seq n).contDiff.continuous).integrable_of_hasCompactSupport
            (seq m - seq n).hasCompactSupport.mul_right
        exact (hT.add hY).add hv
      calc ∫ p : SlabPoint k, (gradInner (seq m - seq n).toFun (seq m - seq n).toFun p +
              (seq m - seq n).toFun p * (seq m - seq n).toFun p)
          ≤ ∫ p : SlabPoint k, (2 * diffInt m p + 2 * diffInt n p) :=
            integral_mono hint_lhs (((hint_diff m).const_mul 2).add ((hint_diff n).const_mul 2)) hpt
        _ = (2 * ∫ p : SlabPoint k, diffInt m p) + (2 * ∫ p : SlabPoint k, diffInt n p) := by
            rw [integral_add ((hint_diff m).const_mul 2) ((hint_diff n).const_mul 2),
              integral_const_mul, integral_const_mul]
    have hm' := hN m hm
    have hn' := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ =>
      add_nonneg (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (sq_nonneg _))] at hm' hn'
    have hlt : ‖toH10 (seq m) - toH10 (seq n)‖ ^ 2 < δ ^ 2 := by linarith
    nlinarith [norm_nonneg (toH10 (seq m) - toH10 (seq n))]
  obtain ⟨w, hw_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨w, ⟨r₀, hr₀, hball, hw_lim⟩, ?_⟩
  · have hnorm_lim : Tendsto (fun n => ‖toH10 (seq n)‖ ^ 2) atTop (nhds (‖w‖ ^ 2)) :=
      (hw_lim.norm).pow 2
    have hseq_norm : ∀ n, ‖toH10 (seq n)‖ ^ 2 =
        ∫ p : SlabPoint k, (gradInner (seq n).toFun (seq n).toFun p + (seq n).toFun p * (seq n).toFun p) := fun n => by
      change ‖(seq n : H10Space k l (doubleLower l O))‖ ^ 2 = _
      rw [UniformSpace.Completion.norm_coe, ← real_inner_self_eq_norm_sq]; rfl
    set C2 : ℝ := MT ^ 2 + (∑ i : Fin k, (MY i) ^ 2) + M0 ^ 2
    have hlim_int : Tendsto (fun n => ∫ p : SlabPoint k,
          (gradInner (seq n).toFun (seq n).toFun p + (seq n).toFun p * (seq n).toFun p))
        atTop (𝓝 (∫ p : SlabPoint k,
          ((pdTLim p) ^ 2 + (∑ i : Fin k, (pdYLim i p) ^ 2) + (valLim p) ^ 2))) := by
      refine MeasureTheory.tendsto_integral_of_dominated_convergence
        (Kbox.indicator fun _ => C2) ?_
        ((integrableOn_const (C := C2) hKbox_cpt.measure_lt_top.ne).integrable_indicator hKbox_meas) ?_ ?_
      · intro n
        have hseq1 : ContDiff ℝ (1 : WithTop ℕ∞) (seq n).toFun := (seq n).contDiff.of_le (by simp)
        have hcT : Continuous (pdT (seq n).toFun) := (hseq1.continuous_fderiv one_ne_zero).clm_apply continuous_const
        have hcY : ∀ i, Continuous (pdY i (seq n).toFun) := fun i => (hseq1.continuous_fderiv one_ne_zero).clm_apply continuous_const
        exact (((hcT.mul hcT).add (continuous_finset_sum_loc Finset.univ _ fun i _ => (hcY i).mul (hcY i))).add
          ((seq n).contDiff.continuous.mul (seq n).contDiff.continuous)).aestronglyMeasurable
      · intro n; refine Eventually.of_forall fun p => ?_
        have hnn : 0 ≤ gradInner (seq n).toFun (seq n).toFun p + (seq n).toFun p * (seq n).toFun p :=
          add_nonneg (add_nonneg (mul_self_nonneg _) (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)) (mul_self_nonneg _)
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        by_cases hp : p ∈ Kbox
        · rw [Set.indicator_of_mem hp]
          have h1 : pdT (seq n).toFun p * pdT (seq n).toFun p ≤ MT ^ 2 := by
            rw [← sq, ← sq_abs, pdT_foldedTestFn, abs_mul]
            exact pow_le_pow_left₀ (by positivity)
              ((mul_le_mul (abs_deriv_smoothFold_le l (hε_pos n) p.1) (hMT _) (abs_nonneg _) zero_le_one).trans (by rw [one_mul])) 2
          have h2 : ∑ i : Fin k, pdY i (seq n).toFun p * pdY i (seq n).toFun p ≤ ∑ i : Fin k, (MY i) ^ 2 :=
            Finset.sum_le_sum fun i _ => by
              rw [← sq, ← sq_abs, pdY_foldedTestFn]; exact pow_le_pow_left₀ (abs_nonneg _) (hMY i _) 2
          have h3 : (seq n).toFun p * (seq n).toFun p ≤ M0 ^ 2 := by
            rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM0 _) 2
          unfold gradInner C2; linarith
        · rw [Set.indicator_of_notMem hp]
          obtain ⟨hs0, hsT, hsY⟩ := hseq_supp n p hp
          simp [gradInner, hs0, hsT, hsY]
      · filter_upwards [ae_fst_ne (k := k) (l / 2)] with p hp
        have hfold_lim : Tendsto (fun n => (smoothFold l (ε n) p.1, p.2)) atTop (𝓝 (min p.1 (l - p.1), p.2)) :=
          ((tendsto_smoothFold l p.1).comp hε_lim).prodMk_nhds tendsto_const_nhds
        have hT_lim : Tendsto (fun n => pdT (seq n).toFun p) atTop (𝓝 (pdTLim p)) :=
          (((tendsto_deriv_smoothFold l hp).comp hε_lim).mul
            (hpdT_cont.continuousAt.tendsto.comp hfold_lim)).congr fun n =>
              (pdT_foldedTestFn hl u (hε_pos n) (hε_ball n) p).symm
        have hY_lim : ∀ i : Fin k, Tendsto (fun n => pdY i (seq n).toFun p * pdY i (seq n).toFun p)
            atTop (𝓝 ((pdYLim i p) ^ 2)) := fun i => by
          have hc : Continuous (pdY i u.toFun) := (hu1.continuous_fderiv one_ne_zero).clm_apply continuous_const
          have h1 : Tendsto (fun n => pdY i (seq n).toFun p) atTop (𝓝 (pdYLim i p)) :=
            (hc.continuousAt.tendsto.comp hfold_lim).congr fun n =>
              (pdY_foldedTestFn hl u (hε_pos n) (hε_ball n) i p).symm
          simpa [sq] using h1.mul h1
        have hv_lim : Tendsto (fun n => (seq n).toFun p * (seq n).toFun p) atTop (𝓝 ((valLim p) ^ 2)) := by
          have h1 : Tendsto (fun n => (seq n).toFun p) atTop (𝓝 (valLim p)) :=
            u.contDiff.continuous.continuousAt.tendsto.comp hfold_lim
          simpa [sq] using h1.mul h1
        have hT2 : Tendsto (fun n => pdT (seq n).toFun p * pdT (seq n).toFun p) atTop (𝓝 ((pdTLim p) ^ 2)) := by
          simpa [sq] using hT_lim.mul hT_lim
        exact (hT2.add (tendsto_finset_sum_loc Finset.univ _ _ fun i _ => hY_lim i)).add hv_lim
    have heq_w : ‖w‖ ^ 2 = ∫ p : SlabPoint k, ((pdTLim p) ^ 2 + (∑ i : Fin k, (pdYLim i p) ^ 2) + (valLim p) ^ 2) :=
      tendsto_nhds_unique hnorm_lim (hlim_int.congr fun n => (hseq_norm n).symm)
    rw [heq_w]
    let G : SlabPoint k → ℝ := fun p => gradInner u.toFun u.toFun p + u.toFun p * u.toFun p
    let Gfold : SlabPoint k → ℝ := fun p => (pdTLim p) ^ 2 + (∑ i : Fin k, (pdYLim i p) ^ 2) + (valLim p) ^ 2
    have hGfold_eq : ∀ p : SlabPoint k, Gfold p = G (min p.1 (l - p.1), p.2) := fun p => by
      dsimp only [Gfold, G, gradInner, pdTLim, pdYLim, valLim]
      have hsq1 : (if p.1 < l / 2 then (1 : ℝ) else -1) ^ 2 = 1 := by split_ifs <;> norm_num
      rw [mul_pow, hsq1, one_mul, sq, sq]; simp_rw [sq]
    have hGfold_int : Integrable Gfold (volume : Measure (SlabPoint k)) := by
      refine ((integrableOn_const (C := C2) hKbox_cpt.measure_lt_top.ne).integrable_indicator hKbox_meas).mono' ?_ ?_
      · have hm_min : Measurable (fun p : SlabPoint k => (min p.1 (l - p.1), p.2)) :=
          ((continuous_fst.min (continuous_const.sub continuous_fst)).prodMk continuous_snd).measurable
        have hGc : Continuous G := by
          have hcY : ∀ i, Continuous (pdY i u.toFun) := fun i => (hu1.continuous_fderiv one_ne_zero).clm_apply continuous_const
          exact ((hpdT_cont.mul hpdT_cont).add (continuous_finset_sum_loc Finset.univ _ fun i _ => (hcY i).mul (hcY i))).add
            (u.contDiff.continuous.mul u.contDiff.continuous)
        exact (hGc.measurable.comp hm_min).aestronglyMeasurable.congr (Eventually.of_forall fun p => (hGfold_eq p).symm)
      · refine Eventually.of_forall fun p => ?_
        have hnn : 0 ≤ Gfold p :=
          add_nonneg (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (sq_nonneg _)
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        by_cases hp : p ∈ Kbox
        · rw [Set.indicator_of_mem hp]
          have h1 : (pdTLim p) ^ 2 ≤ MT ^ 2 := by
            rw [← sq_abs]; refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
            dsimp [pdTLim]; rw [abs_mul]; split_ifs <;> simp [hMT]
          have h2 : ∑ i : Fin k, (pdYLim i p) ^ 2 ≤ ∑ i : Fin k, (MY i) ^ 2 :=
            Finset.sum_le_sum fun i _ => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hMY i _) 2
          have h3 : (valLim p) ^ 2 ≤ M0 ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM0 _) 2
          dsimp [Gfold, C2]; linarith
        · rw [Set.indicator_of_notMem hp]
          obtain ⟨hl0, hlT, hlY⟩ := hlim_supp p hp
          simp [Gfold, hl0, hlT, hlY]
    have hsplit : ∫ p : SlabPoint k, Gfold p =
        (∫ p in {p : SlabPoint k | p.1 < l / 2}, Gfold p) +
        (∫ p in {p : SlabPoint k | l / 2 < p.1}, Gfold p) := by
      have hm1 : MeasurableSet {p : SlabPoint k | p.1 < l / 2} := (isOpen_lt continuous_fst continuous_const).measurableSet
      have hm2 : MeasurableSet {p : SlabPoint k | l / 2 < p.1} := (isOpen_lt continuous_const continuous_fst).measurableSet
      rw [← integral_indicator hm1, ← integral_indicator hm2,
        ← integral_add (hGfold_int.indicator hm1) (hGfold_int.indicator hm2)]
      refine integral_congr_ae ?_
      filter_upwards [ae_fst_ne (k := k) (l / 2)] with p hp
      rcases lt_or_gt_of_ne hp with hlt | hgt
      · rw [Set.indicator_of_mem (s := {q : SlabPoint k | q.1 < l / 2}) hlt,
          Set.indicator_of_notMem (s := {q : SlabPoint k | l / 2 < q.1}) (not_lt.mpr hlt.le), add_zero]
      · rw [Set.indicator_of_notMem (s := {q : SlabPoint k | q.1 < l / 2}) (not_lt.mpr hgt.le),
          Set.indicator_of_mem (s := {q : SlabPoint k | l / 2 < q.1}) hgt, zero_add]
    have hlow : ∫ p in {p : SlabPoint k | p.1 < l / 2}, Gfold p =
        ∫ p in {p : SlabPoint k | p.1 < l / 2}, G p := by
      refine setIntegral_congr_fun (isOpen_lt continuous_fst continuous_const).measurableSet fun p hp => ?_
      rw [hGfold_eq, min_eq_left (by linarith [show p.1 < l / 2 from hp])]
    have hhi : ∫ p in {p : SlabPoint k | l / 2 < p.1}, Gfold p =
        ∫ p in {p : SlabPoint k | p.1 < l / 2}, G p := by
      have hmp : MeasurePreserving (fun p : SlabPoint k => (l - p.1, p.2)) volume volume :=
        (Measure.measurePreserving_sub_left volume l).prod (MeasurePreserving.id volume)
      let e : SlabPoint k ≃ᵐ SlabPoint k :=
        (MeasurableEquiv.subLeft l).prodCongr (MeasurableEquiv.refl (Euc k))
      have hm1 : MeasurableSet {p : SlabPoint k | p.1 < l / 2} := (isOpen_lt continuous_fst continuous_const).measurableSet
      have hm2 : MeasurableSet {p : SlabPoint k | l / 2 < p.1} := (isOpen_lt continuous_const continuous_fst).measurableSet
      rw [← integral_indicator hm2, ← integral_indicator hm1, ← hmp.integral_comp' (f := e)]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      change ({q : SlabPoint k | l / 2 < q.1}).indicator Gfold (l - p.1, p.2) = _
      by_cases hp : p.1 < l / 2
      · have hp' : l / 2 < l - p.1 := by linarith
        rw [Set.indicator_of_mem (s := {q : SlabPoint k | l / 2 < q.1}) hp',
          Set.indicator_of_mem (s := {q : SlabPoint k | q.1 < l / 2}) hp, hGfold_eq]
        simp [min_eq_right (by linarith : p.1 ≤ l - p.1)]
      · have hp' : ¬ (l / 2 < l - p.1) := by linarith
        rw [Set.indicator_of_notMem (s := {q : SlabPoint k | l / 2 < q.1}) hp',
          Set.indicator_of_notMem (s := {q : SlabPoint k | q.1 < l / 2}) hp]
    change ∫ p : SlabPoint k, Gfold p = 2 * ∫ p in {p : SlabPoint k | p.1 < l / 2}, G p
    rw [hsplit, hlow, hhi]; ring

/-- Helper: any two folded sequences for the same test function `u` have the same `H¹` limit. -/
private lemma foldedTestFn_diff_tendsto_zero {k : ℕ} {l : ℝ} (hl : 0 < l)
    {O : Set (SlabPoint k)} (u : SlabTestFn k (slabInterior l O))
    {ε₁ ε₂ : ℕ → ℝ} (hε₁ : ∀ n, 0 < ε₁ n) (hε₂ : ∀ n, 0 < ε₂ n)
    (hlim₁ : Tendsto ε₁ atTop (𝓝[>] 0)) (hlim₂ : Tendsto ε₂ atTop (𝓝[>] 0))
    (hb₁ : ∀ n, ∀ p ∈ tsupport u.toFun, Metric.ball p (2 * ε₁ n) ⊆ slabInterior l O)
    (hb₂ : ∀ n, ∀ p ∈ tsupport u.toFun, Metric.ball p (2 * ε₂ n) ⊆ slabInterior l O) :
    Tendsto (fun n : ℕ =>
      ‖toH10 (foldedTestFn hl u (hε₁ n) (hb₁ n)) - toH10 (foldedTestFn hl u (hε₂ n) (hb₂ n))‖ ^ 2)
      atTop (𝓝 0) := by
  let s1 : ℕ → SlabTestFn k (slabInterior l (doubleLower l O)) :=
    fun n => foldedTestFn hl u (hε₁ n) (hb₁ n)
  let s2 : ℕ → SlabTestFn k (slabInterior l (doubleLower l O)) :=
    fun n => foldedTestFn hl u (hε₂ n) (hb₂ n)
  set Kbox : Set (SlabPoint k) := Set.Icc (0 : ℝ) l ×ˢ (Prod.snd '' tsupport u.toFun)
  have hKbox_cpt : IsCompact Kbox := isCompact_Icc.prod (u.hasCompactSupport.image continuous_snd)
  have hKbox_meas : MeasurableSet Kbox := hKbox_cpt.isClosed.measurableSet
  have hu1 : ContDiff ℝ (1 : WithTop ℕ∞) u.toFun := u.contDiff.of_le (by simp)
  have hpdT_cont : Continuous (pdT u.toFun) := (hu1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hpdT_cs : HasCompactSupport (pdT u.toFun) :=
    HasCompactSupport.comp_left (u.hasCompactSupport.fderiv ℝ) (g := fun L : SlabPoint k →L[ℝ] ℝ => L (1, 0)) rfl
  obtain ⟨M0, _, hM0⟩ : ∃ M ≥ 0, ∀ p, |u.toFun p| ≤ M := by
    obtain ⟨C, hC⟩ := u.contDiff.continuous.bounded_above_of_compact_support u.hasCompactSupport
    exact ⟨max C 0, le_max_right _ _, fun p => (hC p).trans (le_max_left _ _)⟩
  obtain ⟨MT, _, hMT⟩ : ∃ M ≥ 0, ∀ p, |pdT u.toFun p| ≤ M := by
    obtain ⟨C, hC⟩ := hpdT_cont.bounded_above_of_compact_support hpdT_cs
    exact ⟨max C 0, le_max_right _ _, fun p => (hC p).trans (le_max_left _ _)⟩
  have hMY_ex : ∀ i : Fin k, ∃ M ≥ 0, ∀ p, |pdY i u.toFun p| ≤ M := fun i => by
    have hc : Continuous (pdY i u.toFun) := (hu1.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hcs : HasCompactSupport (pdY i u.toFun) :=
      HasCompactSupport.comp_left (u.hasCompactSupport.fderiv ℝ)
        (g := fun L : SlabPoint k →L[ℝ] ℝ => L (0, EuclideanSpace.single i 1)) rfl
    obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hcs
    exact ⟨max C 0, le_max_right _ _, fun p => (hC p).trans (le_max_left _ _)⟩
  choose MY _ hMY using hMY_ex
  have hsupp_gen : ∀ (e : ℝ) (he : 0 < e) (hb : ∀ p ∈ tsupport u.toFun, Metric.ball p (2 * e) ⊆ slabInterior l O)
      (p : SlabPoint k), p ∉ Kbox →
      (foldedTestFn hl u he hb).toFun p = 0 ∧ pdT (foldedTestFn hl u he hb).toFun p = 0 ∧
        ∀ i, pdY i (foldedTestFn hl u he hb).toFun p = 0 := by
    intro e he hb p hp
    have hnot : p ∉ tsupport (foldedTestFn hl u he hb).toFun := by
      intro hmem
      have hsub : Function.support (foldedTestFn hl u he hb).toFun ⊆ Kbox := fun q hq => by
        have hm : (smoothFold l e q.1, q.2) ∈ tsupport u.toFun :=
          subset_tsupport u.toFun (Function.mem_support.mp hq)
        have hG := u.tsupport_subset hm
        have hle := (smoothFold_bounds l he q.1).2
        have h0lt : 0 < min q.1 (l - q.1) := lt_of_lt_of_le hG.2.1.1 hle
        exact ⟨⟨(lt_of_lt_of_le h0lt (min_le_left _ _)).le,
          by linarith [lt_of_lt_of_le h0lt (min_le_right _ _)]⟩, ⟨_, hm, rfl⟩⟩
      exact hp (closure_minimal hsub hKbox_cpt.isClosed hmem)
    have hev : (foldedTestFn hl u he hb).toFun =ᶠ[𝓝 p] fun _ => (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp hnot
    have hfd : fderiv ℝ (foldedTestFn hl u he hb).toFun p = 0 := by rw [hev.fderiv_eq, fderiv_const_apply]
    exact ⟨hev.eq_of_nhds, by simp [pdT, hfd], fun i => by simp [pdY, hfd]⟩
  have hcoe : ∀ n, ‖toH10 (s1 n) - toH10 (s2 n)‖ ^ 2 =
      ∫ p : SlabPoint k, ((pdT (s1 n).toFun p - pdT (s2 n).toFun p) ^ 2 +
        (∑ i : Fin k, (pdY i (s1 n).toFun p - pdY i (s2 n).toFun p) ^ 2) +
        ((s1 n).toFun p - (s2 n).toFun p) ^ 2) := fun n => by
    rw [toH10, toH10, ← UniformSpace.Completion.coe_sub, UniformSpace.Completion.norm_coe,
      ← real_inner_self_eq_norm_sq]
    change h1Inner (s1 n - s2 n).toFun (s1 n - s2 n).toFun = _
    unfold h1Inner
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    have hd1 : DifferentiableAt ℝ (s1 n).toFun p := ((s1 n).contDiff.of_le (by simp)).differentiable one_ne_zero p
    have hd2 : DifferentiableAt ℝ (s2 n).toFun p := ((s2 n).contDiff.of_le (by simp)).differentiable one_ne_zero p
    have hfun : (s1 n - s2 n).toFun = fun q => (s1 n).toFun q - (s2 n).toFun q := by
      ext q; change (s1 n).toFun q + -(s2 n).toFun q = _; ring
    have hT : pdT (s1 n - s2 n).toFun p = pdT (s1 n).toFun p - pdT (s2 n).toFun p := by
      rw [pdT, hfun, fderiv_fun_sub hd1 hd2]; rfl
    have hY : ∀ i, pdY i (s1 n - s2 n).toFun p = pdY i (s1 n).toFun p - pdY i (s2 n).toFun p := fun i => by
      rw [pdY, hfun, fderiv_fun_sub hd1 hd2]; rfl
    have hv : (s1 n - s2 n).toFun p = (s1 n).toFun p - (s2 n).toFun p := congrFun hfun p
    dsimp only [gradInner]
    rw [hT, hv, ← sq, ← sq]
    congr 1; congr 1
    refine Finset.sum_congr rfl fun i _ => by rw [hY i, ← sq]
  change Tendsto (fun n => ‖toH10 (s1 n) - toH10 (s2 n)‖ ^ 2) atTop (𝓝 0)
  simp_rw [hcoe]
  set Cdom : ℝ := (2 * MT) ^ 2 + (∑ i : Fin k, (2 * MY i) ^ 2) + (2 * M0) ^ 2
  have h0 : (0 : ℝ) = ∫ _p : SlabPoint k, (0 : ℝ) := by simp
  rw [h0]
  refine MeasureTheory.tendsto_integral_of_dominated_convergence
    (Kbox.indicator fun _ => Cdom) ?_
    ((integrableOn_const (C := Cdom) hKbox_cpt.measure_lt_top.ne).integrable_indicator hKbox_meas) ?_ ?_
  · intro n
    have h1 := ((s1 n).contDiff.of_le (by simp)).continuous_fderiv one_ne_zero
    have h2 := ((s2 n).contDiff.of_le (by simp)).continuous_fderiv one_ne_zero
    have hcT : Continuous (fun p => (pdT (s1 n).toFun p - pdT (s2 n).toFun p) ^ 2) :=
      ((h1.clm_apply continuous_const).sub (h2.clm_apply continuous_const)).pow 2
    have hcY : Continuous (fun p => ∑ i : Fin k, (pdY i (s1 n).toFun p - pdY i (s2 n).toFun p) ^ 2) :=
      continuous_finset_sum_loc Finset.univ _ fun i _ =>
        ((h1.clm_apply continuous_const).sub (h2.clm_apply continuous_const)).pow 2
    have hcv : Continuous (fun p => ((s1 n).toFun p - (s2 n).toFun p) ^ 2) :=
      ((s1 n).contDiff.continuous.sub (s2 n).contDiff.continuous).pow 2
    exact ((hcT.add hcY).add hcv).aestronglyMeasurable
  · intro n; refine Eventually.of_forall fun p => ?_
    have hnn : 0 ≤ (pdT (s1 n).toFun p - pdT (s2 n).toFun p) ^ 2 +
        (∑ i : Fin k, (pdY i (s1 n).toFun p - pdY i (s2 n).toFun p) ^ 2) +
        ((s1 n).toFun p - (s2 n).toFun p) ^ 2 :=
      add_nonneg (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (sq_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    by_cases hp : p ∈ Kbox
    · rw [Set.indicator_of_mem hp]
      have h1 : (pdT (s1 n).toFun p - pdT (s2 n).toFun p) ^ 2 ≤ (2 * MT) ^ 2 := by
        rw [← sq_abs]; refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        calc |pdT (s1 n).toFun p - pdT (s2 n).toFun p| ≤ |pdT (s1 n).toFun p| + |pdT (s2 n).toFun p| := abs_sub _ _
          _ ≤ MT + MT := add_le_add
              (by rw [pdT_foldedTestFn, abs_mul]; exact (mul_le_mul (abs_deriv_smoothFold_le l (hε₁ n) p.1) (hMT _) (abs_nonneg _) zero_le_one).trans (by rw [one_mul]))
              (by rw [pdT_foldedTestFn, abs_mul]; exact (mul_le_mul (abs_deriv_smoothFold_le l (hε₂ n) p.1) (hMT _) (abs_nonneg _) zero_le_one).trans (by rw [one_mul]))
          _ = 2 * MT := by ring
      have h2 : ∑ i : Fin k, (pdY i (s1 n).toFun p - pdY i (s2 n).toFun p) ^ 2 ≤ ∑ i : Fin k, (2 * MY i) ^ 2 :=
        Finset.sum_le_sum fun i _ => by
          rw [← sq_abs]; refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
          rw [pdY_foldedTestFn, pdY_foldedTestFn]
          calc |pdY i u.toFun (smoothFold l (ε₁ n) p.1, p.2) - pdY i u.toFun (smoothFold l (ε₂ n) p.1, p.2)|
              ≤ |pdY i u.toFun (smoothFold l (ε₁ n) p.1, p.2)| + |pdY i u.toFun (smoothFold l (ε₂ n) p.1, p.2)| := abs_sub _ _
            _ ≤ MY i + MY i := add_le_add (hMY i _) (hMY i _)
            _ = 2 * MY i := by ring
      have h3 : ((s1 n).toFun p - (s2 n).toFun p) ^ 2 ≤ (2 * M0) ^ 2 := by
        rw [← sq_abs]; refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        calc |u.toFun (smoothFold l (ε₁ n) p.1, p.2) - u.toFun (smoothFold l (ε₂ n) p.1, p.2)|
            ≤ |u.toFun (smoothFold l (ε₁ n) p.1, p.2)| + |u.toFun (smoothFold l (ε₂ n) p.1, p.2)| := abs_sub _ _
          _ ≤ M0 + M0 := add_le_add (hM0 _) (hM0 _)
          _ = 2 * M0 := by ring
      dsimp [Cdom]; linarith
    · rw [Set.indicator_of_notMem hp]
      obtain ⟨ha0, haT, haY⟩ := hsupp_gen (ε₁ n) (hε₁ n) (hb₁ n) p hp
      obtain ⟨hb0, hbT, hbY⟩ := hsupp_gen (ε₂ n) (hε₂ n) (hb₂ n) p hp
      simp [s1, s2, ha0, haT, haY, hb0, hbT, hbY]
  · filter_upwards [ae_fst_ne (k := k) (l / 2)] with p hp
    have hf1 : Tendsto (fun n => (smoothFold l (ε₁ n) p.1, p.2)) atTop (𝓝 (min p.1 (l - p.1), p.2)) :=
      ((tendsto_smoothFold l p.1).comp hlim₁).prodMk_nhds tendsto_const_nhds
    have hf2 : Tendsto (fun n => (smoothFold l (ε₂ n) p.1, p.2)) atTop (𝓝 (min p.1 (l - p.1), p.2)) :=
      ((tendsto_smoothFold l p.1).comp hlim₂).prodMk_nhds tendsto_const_nhds
    have hT1 : Tendsto (fun n => pdT (s1 n).toFun p) atTop (𝓝 ((if p.1 < l / 2 then (1 : ℝ) else -1) * pdT u.toFun (min p.1 (l - p.1), p.2))) :=
      (((tendsto_deriv_smoothFold l hp).comp hlim₁).mul (hpdT_cont.continuousAt.tendsto.comp hf1)).congr fun n =>
        (pdT_foldedTestFn hl u (hε₁ n) (hb₁ n) p).symm
    have hT2 : Tendsto (fun n => pdT (s2 n).toFun p) atTop (𝓝 ((if p.1 < l / 2 then (1 : ℝ) else -1) * pdT u.toFun (min p.1 (l - p.1), p.2))) :=
      (((tendsto_deriv_smoothFold l hp).comp hlim₂).mul (hpdT_cont.continuousAt.tendsto.comp hf2)).congr fun n =>
        (pdT_foldedTestFn hl u (hε₂ n) (hb₂ n) p).symm
    have hTsub : Tendsto (fun n => (pdT (s1 n).toFun p - pdT (s2 n).toFun p) ^ 2) atTop (𝓝 0) := by
      simpa [sub_self] using (hT1.sub hT2).pow 2
    have hYsub : ∀ i : Fin k, Tendsto (fun n => (pdY i (s1 n).toFun p - pdY i (s2 n).toFun p) ^ 2) atTop (𝓝 0) := fun i => by
      have hc : Continuous (pdY i u.toFun) := (hu1.continuous_fderiv one_ne_zero).clm_apply continuous_const
      have h1 : Tendsto (fun n => pdY i (s1 n).toFun p) atTop (𝓝 (pdY i u.toFun (min p.1 (l - p.1), p.2))) :=
        (hc.continuousAt.tendsto.comp hf1).congr fun n => (pdY_foldedTestFn hl u (hε₁ n) (hb₁ n) i p).symm
      have h2 : Tendsto (fun n => pdY i (s2 n).toFun p) atTop (𝓝 (pdY i u.toFun (min p.1 (l - p.1), p.2))) :=
        (hc.continuousAt.tendsto.comp hf2).congr fun n => (pdY_foldedTestFn hl u (hε₂ n) (hb₂ n) i p).symm
      simpa [sub_self] using (h1.sub h2).pow 2
    have hvsub : Tendsto (fun n => ((s1 n).toFun p - (s2 n).toFun p) ^ 2) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => (s1 n).toFun p) atTop (𝓝 (u.toFun (min p.1 (l - p.1), p.2))) :=
        u.contDiff.continuous.continuousAt.tendsto.comp hf1
      have h2 : Tendsto (fun n => (s2 n).toFun p) atTop (𝓝 (u.toFun (min p.1 (l - p.1), p.2))) :=
        u.contDiff.continuous.continuousAt.tendsto.comp hf2
      simpa [sub_self] using (h1.sub h2).pow 2
    have hsumY : Tendsto (fun n => ∑ i : Fin k, (pdY i (s1 n).toFun p - pdY i (s2 n).toFun p) ^ 2) atTop (𝓝 0) := by
      have h0' : (0 : ℝ) = ∑ _i : Fin k, (0 : ℝ) := by simp
      rw [h0']
      exact tendsto_finset_sum_loc Finset.univ _ _ fun i _ => hYsub i
    simpa using (hTsub.add hsumY).add hvsub

/-- Canonical lower-half even reflection on test functions `C_c^∞(G) → H¹₀(G^{(0)})`. -/
def evenReflect0Test {k : ℕ} {l : ℝ} (hl : 0 < l)
    {O : Set (SlabPoint k)} (hO : IsOpen O) (u : SlabTestFn k (slabInterior l O)) :
    H10Space k l (doubleLower l O) :=
  Classical.choose (exists_evenReflect0_test hl hO u)

/-- Any valid folded sequence for `u` converges in `H¹₀(G^{(0)})` to `evenReflect0Test hl hO u`. -/
private lemma tendsto_evenReflect0Test_of_seq {k : ℕ} {l : ℝ} (hl : 0 < l)
    {O : Set (SlabPoint k)} (hO : IsOpen O) (u : SlabTestFn k (slabInterior l O))
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hlim : Tendsto ε atTop (𝓝[>] 0))
    (hb : ∀ n, ∀ p ∈ tsupport u.toFun, Metric.ball p (2 * ε n) ⊆ slabInterior l O) :
    Tendsto (fun n => toH10 (foldedTestFn hl u (hε n) (hb n))) atTop
      (nhds (evenReflect0Test hl hO u)) := by
  obtain ⟨⟨r₀, hr₀, hball, hw_lim⟩, _⟩ := Classical.choose_spec (exists_evenReflect0_test hl hO u)
  let ε₀ : ℕ → ℝ := fun n => r₀ / (4 * ((n : ℝ) + 1))
  have hε₀ : ∀ n, 0 < ε₀ n := fun n => by dsimp [ε₀]; positivity
  have hε₀_lim : Tendsto ε₀ atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ (Eventually.of_forall hε₀)
    have h1 : Tendsto (fun n : ℕ => (r₀ / 4) * (((n + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 ((r₀ / 4) * 0)) :=
      tendsto_const_nhds.mul (tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1))
    rw [mul_zero] at h1
    exact h1.congr fun n => by dsimp [ε₀]; push_cast; field_simp
  have hb₀ : ∀ n, ∀ p ∈ tsupport u.toFun, Metric.ball p (2 * ε₀ n) ⊆ slabInterior l O := fun n p hp =>
    (Metric.ball_subset_ball (by
      dsimp [ε₀]; have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
      rw [mul_div, div_le_iff₀ (by positivity)]; nlinarith)).trans (hball p hp)
  have hdiff := foldedTestFn_diff_tendsto_zero hl u hε hε₀ hlim hε₀_lim hb hb₀
  have hdiff_norm : Tendsto (fun n =>
      toH10 (foldedTestFn hl u (hε n) (hb n)) - toH10 (foldedTestFn hl u (hε₀ n) (hb₀ n)))
      atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsqrt := hdiff.sqrt
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun n => Real.sqrt_sq (norm_nonneg _)
  have hadd := hdiff_norm.add hw_lim
  rw [zero_add] at hadd
  exact hadd.congr fun n => sub_add_cancel _ _

lemma evenReflect0Test_add {k : ℕ} {l : ℝ} (hl : 0 < l)
    {O : Set (SlabPoint k)} (hO : IsOpen O) (u v : SlabTestFn k (slabInterior l O)) :
    evenReflect0Test hl hO (u + v) = evenReflect0Test hl hO u + evenReflect0Test hl hO v := by
  have hG_open : IsOpen (slabInterior l O) := hO.inter (isOpen_Ioo.prod isOpen_univ)
  obtain ⟨ru, hru, hbu⟩ := exists_radius_slab_subset u.hasCompactSupport hG_open u.tsupport_subset
  obtain ⟨rv, hrv, hbv⟩ := exists_radius_slab_subset v.hasCompactSupport hG_open v.tsupport_subset
  set r := min ru rv
  have hr : 0 < r := lt_min hru hrv
  let ε : ℕ → ℝ := fun n => r / (4 * ((n : ℝ) + 1))
  have hε : ∀ n, 0 < ε n := fun n => by dsimp [ε]; positivity
  have hε_lim : Tendsto ε atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ (Eventually.of_forall hε)
    have h1 : Tendsto (fun n : ℕ => (r / 4) * (((n + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 ((r / 4) * 0)) :=
      tendsto_const_nhds.mul (tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1))
    rw [mul_zero] at h1
    exact h1.congr fun n => by dsimp [ε]; push_cast; field_simp
  have h2ε_le : ∀ n, 2 * ε n ≤ r := fun n => by
    dsimp [ε]; have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
    rw [mul_div, div_le_iff₀ (by positivity)]; nlinarith
  have hbu' : ∀ n, ∀ p ∈ tsupport u.toFun, Metric.ball p (2 * ε n) ⊆ slabInterior l O := fun n p hp =>
    (Metric.ball_subset_ball ((h2ε_le n).trans (min_le_left _ _))).trans (hbu p hp)
  have hbv' : ∀ n, ∀ p ∈ tsupport v.toFun, Metric.ball p (2 * ε n) ⊆ slabInterior l O := fun n p hp =>
    (Metric.ball_subset_ball ((h2ε_le n).trans (min_le_right _ _))).trans (hbv p hp)
  have hbuv' : ∀ n, ∀ p ∈ tsupport (u + v).toFun, Metric.ball p (2 * ε n) ⊆ slabInterior l O := fun n p hp => by
    rcases tsupport_add u.toFun v.toFun hp with h1 | h2
    · exact hbu' n p h1
    · exact hbv' n p h2
  have hlu := tendsto_evenReflect0Test_of_seq hl hO u hε hε_lim hbu'
  have hlv := tendsto_evenReflect0Test_of_seq hl hO v hε hε_lim hbv'
  have hluv := tendsto_evenReflect0Test_of_seq hl hO (u + v) hε hε_lim hbuv'
  have heq : ∀ n, toH10 (foldedTestFn hl (u + v) (hε n) (hbuv' n)) =
      toH10 (foldedTestFn hl u (hε n) (hbu' n)) + toH10 (foldedTestFn hl v (hε n) (hbv' n)) := fun n => by
    rw [toH10, toH10, toH10, ← UniformSpace.Completion.coe_add]
    congr 1
  exact tendsto_nhds_unique (hluv.congr heq) (hlu.add hlv)

lemma evenReflect0Test_smul {k : ℕ} {l : ℝ} (hl : 0 < l)
    {O : Set (SlabPoint k)} (hO : IsOpen O) (c : ℝ) (u : SlabTestFn k (slabInterior l O)) :
    evenReflect0Test hl hO (c • u) = c • evenReflect0Test hl hO u := by
  have hG_open : IsOpen (slabInterior l O) := hO.inter (isOpen_Ioo.prod isOpen_univ)
  obtain ⟨r, hr, hb⟩ := exists_radius_slab_subset u.hasCompactSupport hG_open u.tsupport_subset
  let ε : ℕ → ℝ := fun n => r / (4 * ((n : ℝ) + 1))
  have hε : ∀ n, 0 < ε n := fun n => by dsimp [ε]; positivity
  have hε_lim : Tendsto ε atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ (Eventually.of_forall hε)
    have h1 : Tendsto (fun n : ℕ => (r / 4) * (((n + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 ((r / 4) * 0)) :=
      tendsto_const_nhds.mul (tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1))
    rw [mul_zero] at h1
    exact h1.congr fun n => by dsimp [ε]; push_cast; field_simp
  have hbu' : ∀ n, ∀ p ∈ tsupport u.toFun, Metric.ball p (2 * ε n) ⊆ slabInterior l O := fun n p hp =>
    (Metric.ball_subset_ball (by
      dsimp [ε]; have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
      rw [mul_div, div_le_iff₀ (by positivity)]; nlinarith)).trans (hb p hp)
  have hbcu' : ∀ n, ∀ p ∈ tsupport (c • u).toFun, Metric.ball p (2 * ε n) ⊆ slabInterior l O := fun n p hp =>
    hbu' n p (tsupport_smul_subset_right (fun _ => c) u.toFun hp)
  have hlu := tendsto_evenReflect0Test_of_seq hl hO u hε hε_lim hbu'
  have hlcu := tendsto_evenReflect0Test_of_seq hl hO (c • u) hε hε_lim hbcu'
  have heq : ∀ n, toH10 (foldedTestFn hl (c • u) (hε n) (hbcu' n)) =
      c • toH10 (foldedTestFn hl u (hε n) (hbu' n)) := fun n => by
    rw [toH10, toH10, ← UniformSpace.Completion.coe_smul]
    congr 1
  exact tendsto_nhds_unique (hlcu.congr heq) (hlu.const_smul c)

/-- Continuous lower-half even reflection `H¹₀(G) →L[ℝ] H¹₀(G^{(0)})` (operator norm `≤ √2`). -/
def evenReflect0H10 {k : ℕ} {l : ℝ} (hl : 0 < l) {O : Set (SlabPoint k)} (hO : IsOpen O) :
    H10Space k l O →L[ℝ] H10Space k l (doubleLower l O) :=
  let onTest : SlabTestFn k (slabInterior l O) →L[ℝ] H10Space k l (doubleLower l O) :=
    LinearMap.mkContinuous
      { toFun := evenReflect0Test hl hO
        map_add' := evenReflect0Test_add hl hO
        map_smul' := evenReflect0Test_smul hl hO }
      (Real.sqrt 2)
      (fun u => by
        have hspec := (Classical.choose_spec (exists_evenReflect0_test hl hO u)).2
        have hle : ∫ p in {p : SlabPoint k | p.1 < l / 2},
            (gradInner u.toFun u.toFun p + u.toFun p * u.toFun p) ≤ ‖u‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq]
          change ∫ p in {p : SlabPoint k | p.1 < l / 2}, _ ≤ h1Inner u.toFun u.toFun
          have hu1 : ContDiff ℝ (1 : WithTop ℕ∞) u.toFun := u.contDiff.of_le (by simp)
          have hInt : Integrable (fun p => gradInner u.toFun u.toFun p + u.toFun p * u.toFun p) := by
            have h1 := hu1.continuous_fderiv one_ne_zero
            have hT : Integrable (fun p => pdT u.toFun p * pdT u.toFun p) :=
              ((h1.clm_apply continuous_const).mul (h1.clm_apply continuous_const)).integrable_of_hasCompactSupport
                (HasCompactSupport.comp_left (u.hasCompactSupport.fderiv ℝ)
                  (g := fun L : SlabPoint k →L[ℝ] ℝ => L (1, 0)) rfl).mul_right
            have hY : Integrable (fun p => ∑ i : Fin k, pdY i u.toFun p * pdY i u.toFun p) :=
              integrable_finset_sum_slab Finset.univ _ fun i _ =>
                ((h1.clm_apply continuous_const).mul (h1.clm_apply continuous_const)).integrable_of_hasCompactSupport
                  (HasCompactSupport.comp_left (u.hasCompactSupport.fderiv ℝ)
                    (g := fun L : SlabPoint k →L[ℝ] ℝ => L (0, EuclideanSpace.single i 1)) rfl).mul_right
            have hv : Integrable (fun p => u.toFun p * u.toFun p) :=
              (u.contDiff.continuous.mul u.contDiff.continuous).integrable_of_hasCompactSupport
                u.hasCompactSupport.mul_right
            exact (hT.add hY).add hv
          exact setIntegral_le_integral hInt (Eventually.of_forall fun p =>
            add_nonneg (add_nonneg (mul_self_nonneg _) (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)) (mul_self_nonneg _))
        have hsq : ‖evenReflect0Test hl hO u‖ ^ 2 ≤ (Real.sqrt 2 * ‖u‖) ^ 2 := by
          unfold evenReflect0Test
          rw [hspec, mul_pow, Real.sq_sqrt zero_le_two]
          linarith
        change ‖evenReflect0Test hl hO u‖ ≤ Real.sqrt 2 * ‖u‖
        nlinarith [norm_nonneg (evenReflect0Test hl hO u), mul_nonneg (Real.sqrt_nonneg 2) (norm_nonneg u)])
  extendToCompletion onTest

lemma evenReflect0H10_toH10 {k : ℕ} {l : ℝ} (hl : 0 < l) {O : Set (SlabPoint k)} (hO : IsOpen O)
    (u : SlabTestFn k (slabInterior l O)) :
    evenReflect0H10 hl hO (toH10 u) = evenReflect0Test hl hO u := by
  change UniformSpace.Completion.extension _ (u : H10Space k l O) = _
  rw [UniformSpace.Completion.extension_coe (ContinuousLinearMap.uniformContinuous _)]
  rfl

/-- Exact energy formula for `evenReflect0H10` on test functions:
`Q^{(0)}(evenReflect0 u, evenReflect0 u) = 2 * ∫_{p.1 < l/2} (|∇u|² - E u²)`. -/
lemma energyForm_evenReflect0H10_self {k : ℕ} {E l : ℝ} (hl : 0 < l)
    {O : Set (SlabPoint k)} (hO : IsOpen O) (u : SlabTestFn k (slabInterior l O)) :
    energyForm k E l (doubleLower l O) (evenReflect0H10 hl hO (toH10 u)) (evenReflect0H10 hl hO (toH10 u)) =
      2 * ∫ p in {p : SlabPoint k | p.1 < l / 2}, (gradInner u.toFun u.toFun p - E * (u.toFun p * u.toFun p)) := by
  rw [evenReflect0H10_toH10]
  obtain ⟨⟨r₀, hr₀, hball, hw_lim⟩, _⟩ := Classical.choose_spec (exists_evenReflect0_test hl hO u)
  let ε : ℕ → ℝ := fun n => r₀ / (4 * ((n : ℝ) + 1))
  have hε_pos : ∀ n, 0 < ε n := fun n => by dsimp [ε]; positivity
  have hε_lim : Tendsto ε atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ (Eventually.of_forall hε_pos)
    have h1 : Tendsto (fun n : ℕ => (r₀ / 4) * (((n + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 ((r₀ / 4) * 0)) :=
      tendsto_const_nhds.mul (tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1))
    rw [mul_zero] at h1
    exact h1.congr fun n => by dsimp [ε]; push_cast; field_simp
  have hε_ball : ∀ n, ∀ p ∈ tsupport u.toFun, Metric.ball p (2 * ε n) ⊆ slabInterior l O := fun n p hp =>
    (Metric.ball_subset_ball (by
      dsimp [ε]; have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
      rw [mul_div, div_le_iff₀ (by positivity)]; nlinarith)).trans (hball p hp)
  let seq : ℕ → SlabTestFn k (slabInterior l (doubleLower l O)) := fun n => foldedTestFn hl u (hε_pos n) (hε_ball n)
  have hQ_lim : Tendsto (fun n => energyForm k E l (doubleLower l O) (toH10 (seq n)) (toH10 (seq n)))
      atTop (𝓝 (energyForm k E l (doubleLower l O) (evenReflect0Test hl hO u) (evenReflect0Test hl hO u))) :=
    ((energyForm k E l (doubleLower l O)).continuous₂.tendsto
      (evenReflect0Test hl hO u, evenReflect0Test hl hO u)).comp (hw_lim.prodMk_nhds hw_lim)
  have hQ_seq : ∀ n, energyForm k E l (doubleLower l O) (toH10 (seq n)) (toH10 (seq n)) =
      slabForm E (seq n).toFun (seq n).toFun := fun n => SobolevSlab.energyForm_toH10 (seq n) (seq n)
  set Kbox : Set (SlabPoint k) := Set.Icc (0 : ℝ) l ×ˢ (Prod.snd '' tsupport u.toFun)
  have hKbox_cpt : IsCompact Kbox := isCompact_Icc.prod (u.hasCompactSupport.image continuous_snd)
  have hKbox_meas : MeasurableSet Kbox := hKbox_cpt.isClosed.measurableSet
  have hu1 : ContDiff ℝ (1 : WithTop ℕ∞) u.toFun := u.contDiff.of_le (by simp)
  have hpdT_cont : Continuous (pdT u.toFun) := (hu1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hpdT_cs : HasCompactSupport (pdT u.toFun) :=
    HasCompactSupport.comp_left (u.hasCompactSupport.fderiv ℝ) (g := fun L : SlabPoint k →L[ℝ] ℝ => L (1, 0)) rfl
  obtain ⟨M0, _, hM0⟩ : ∃ M ≥ 0, ∀ p, |u.toFun p| ≤ M := by
    obtain ⟨C, hC⟩ := u.contDiff.continuous.bounded_above_of_compact_support u.hasCompactSupport
    exact ⟨max C 0, le_max_right _ _, fun p => (hC p).trans (le_max_left _ _)⟩
  obtain ⟨MT, _, hMT⟩ : ∃ M ≥ 0, ∀ p, |pdT u.toFun p| ≤ M := by
    obtain ⟨C, hC⟩ := hpdT_cont.bounded_above_of_compact_support hpdT_cs
    exact ⟨max C 0, le_max_right _ _, fun p => (hC p).trans (le_max_left _ _)⟩
  have hMY_ex : ∀ i : Fin k, ∃ M ≥ 0, ∀ p, |pdY i u.toFun p| ≤ M := fun i => by
    have hc : Continuous (pdY i u.toFun) := (hu1.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hcs : HasCompactSupport (pdY i u.toFun) :=
      HasCompactSupport.comp_left (u.hasCompactSupport.fderiv ℝ)
        (g := fun L : SlabPoint k →L[ℝ] ℝ => L (0, EuclideanSpace.single i 1)) rfl
    obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hcs
    exact ⟨max C 0, le_max_right _ _, fun p => (hC p).trans (le_max_left _ _)⟩
  choose MY _ hMY using hMY_ex
  let G : SlabPoint k → ℝ := fun p => gradInner u.toFun u.toFun p - E * (u.toFun p * u.toFun p)
  let Gfold : SlabPoint k → ℝ := fun p => G (min p.1 (l - p.1), p.2)
  set C2 : ℝ := MT ^ 2 + (∑ i : Fin k, (MY i) ^ 2) + |E| * M0 ^ 2
  have hseq_supp : ∀ n p, p ∉ Kbox →
      (seq n).toFun p = 0 ∧ pdT (seq n).toFun p = 0 ∧ ∀ i, pdY i (seq n).toFun p = 0 := by
    intro n p hp
    have hnot : p ∉ tsupport (seq n).toFun := by
      intro hmem
      have hsub : Function.support (seq n).toFun ⊆ Kbox := fun q hq => by
        have hm : (smoothFold l (ε n) q.1, q.2) ∈ tsupport u.toFun :=
          subset_tsupport u.toFun (Function.mem_support.mp hq)
        have hG := u.tsupport_subset hm
        have hle := (smoothFold_bounds l (hε_pos n) q.1).2
        have h0lt : 0 < min q.1 (l - q.1) := lt_of_lt_of_le hG.2.1.1 hle
        exact ⟨⟨(lt_of_lt_of_le h0lt (min_le_left _ _)).le,
          by linarith [lt_of_lt_of_le h0lt (min_le_right _ _)]⟩, ⟨_, hm, rfl⟩⟩
      exact hp (closure_minimal hsub hKbox_cpt.isClosed hmem)
    have hev : (seq n).toFun =ᶠ[𝓝 p] fun _ => (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp hnot
    have hfd : fderiv ℝ (seq n).toFun p = 0 := by rw [hev.fderiv_eq, fderiv_const_apply]
    exact ⟨hev.eq_of_nhds, by simp [pdT, hfd], fun i => by simp [pdY, hfd]⟩
  have hlim_int : Tendsto (fun n => slabForm E (seq n).toFun (seq n).toFun) atTop
      (𝓝 (∫ p : SlabPoint k, Gfold p)) := by
    unfold slabForm
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (Kbox.indicator fun _ => C2) ?_
      ((integrableOn_const (C := C2) hKbox_cpt.measure_lt_top.ne).integrable_indicator hKbox_meas) ?_ ?_
    · intro n
      have h1 := ((seq n).contDiff.of_le (by simp)).continuous_fderiv one_ne_zero
      have hcT : Continuous (pdT (seq n).toFun) := h1.clm_apply continuous_const
      have hcY : ∀ i, Continuous (pdY i (seq n).toFun) := fun i => h1.clm_apply continuous_const
      exact (((hcT.mul hcT).add (continuous_finset_sum_loc Finset.univ _ fun i _ => (hcY i).mul (hcY i))).sub
        (continuous_const.mul ((seq n).contDiff.continuous.mul (seq n).contDiff.continuous))).aestronglyMeasurable
    · intro n; refine Eventually.of_forall fun p => ?_
      rw [Real.norm_eq_abs]
      by_cases hp : p ∈ Kbox
      · rw [Set.indicator_of_mem hp]
        have h1 : pdT (seq n).toFun p * pdT (seq n).toFun p ≤ MT ^ 2 := by
          rw [← sq, ← sq_abs, pdT_foldedTestFn, abs_mul]
          exact pow_le_pow_left₀ (by positivity)
            ((mul_le_mul (abs_deriv_smoothFold_le l (hε_pos n) p.1) (hMT _) (abs_nonneg _) zero_le_one).trans (by rw [one_mul])) 2
        have h2 : ∑ i : Fin k, pdY i (seq n).toFun p * pdY i (seq n).toFun p ≤ ∑ i : Fin k, (MY i) ^ 2 :=
          Finset.sum_le_sum fun i _ => by
            rw [← sq, ← sq_abs, pdY_foldedTestFn]; exact pow_le_pow_left₀ (abs_nonneg _) (hMY i _) 2
        have h3 : (seq n).toFun p * (seq n).toFun p ≤ M0 ^ 2 := by
          rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM0 _) 2
        have hgnn : 0 ≤ gradInner (seq n).toFun (seq n).toFun p :=
          add_nonneg (mul_self_nonneg _) (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
        calc |gradInner (seq n).toFun (seq n).toFun p - E * ((seq n).toFun p * (seq n).toFun p)|
            ≤ |gradInner (seq n).toFun (seq n).toFun p| + |E * ((seq n).toFun p * (seq n).toFun p)| := abs_sub _ _
          _ = gradInner (seq n).toFun (seq n).toFun p + |E| * ((seq n).toFun p * (seq n).toFun p) := by
              rw [abs_of_nonneg hgnn, abs_mul, abs_of_nonneg (mul_self_nonneg ((seq n).toFun p))]
          _ ≤ MT ^ 2 + (∑ i : Fin k, (MY i) ^ 2) + |E| * M0 ^ 2 := by
              have : |E| * ((seq n).toFun p * (seq n).toFun p) ≤ |E| * M0 ^ 2 :=
                mul_le_mul_of_nonneg_left h3 (abs_nonneg E)
              unfold gradInner; linarith
      · rw [Set.indicator_of_notMem hp]
        obtain ⟨hs0, hsT, hsY⟩ := hseq_supp n p hp
        simp [gradInner, hs0, hsT, hsY]
    · filter_upwards [ae_fst_ne (k := k) (l / 2)] with p hp
      have hfold_lim : Tendsto (fun n => (smoothFold l (ε n) p.1, p.2)) atTop (𝓝 (min p.1 (l - p.1), p.2)) :=
        ((tendsto_smoothFold l p.1).comp hε_lim).prodMk_nhds tendsto_const_nhds
      have hT_lim : Tendsto (fun n => pdT (seq n).toFun p * pdT (seq n).toFun p) atTop
          (𝓝 (pdT u.toFun (min p.1 (l - p.1), p.2) * pdT u.toFun (min p.1 (l - p.1), p.2))) := by
        have h1 : Tendsto (fun n => pdT (seq n).toFun p) atTop
            (𝓝 ((if p.1 < l / 2 then (1 : ℝ) else -1) * pdT u.toFun (min p.1 (l - p.1), p.2))) :=
          (((tendsto_deriv_smoothFold l hp).comp hε_lim).mul
            (hpdT_cont.continuousAt.tendsto.comp hfold_lim)).congr fun n =>
              (pdT_foldedTestFn hl u (hε_pos n) (hε_ball n) p).symm
        have h2 := h1.mul h1
        have hsq1 : (if p.1 < l / 2 then (1 : ℝ) else -1) * (if p.1 < l / 2 then (1 : ℝ) else -1) = 1 := by
          split_ifs <;> norm_num
        convert h2 using 2; rw [← mul_assoc, mul_comm ((if p.1 < l / 2 then (1 : ℝ) else -1) * _),
          ← mul_assoc, mul_comm (pdT u.toFun _), mul_assoc, ← mul_assoc, hsq1, one_mul]
      have hY_lim : ∀ i : Fin k, Tendsto (fun n => pdY i (seq n).toFun p * pdY i (seq n).toFun p) atTop
          (𝓝 (pdY i u.toFun (min p.1 (l - p.1), p.2) * pdY i u.toFun (min p.1 (l - p.1), p.2))) := fun i => by
        have hc : Continuous (pdY i u.toFun) := (hu1.continuous_fderiv one_ne_zero).clm_apply continuous_const
        have h1 : Tendsto (fun n => pdY i (seq n).toFun p) atTop (𝓝 (pdY i u.toFun (min p.1 (l - p.1), p.2))) :=
          (hc.continuousAt.tendsto.comp hfold_lim).congr fun n =>
            (pdY_foldedTestFn hl u (hε_pos n) (hε_ball n) i p).symm
        exact h1.mul h1
      have hv_lim : Tendsto (fun n => E * ((seq n).toFun p * (seq n).toFun p)) atTop
          (𝓝 (E * (u.toFun (min p.1 (l - p.1), p.2) * u.toFun (min p.1 (l - p.1), p.2)))) := by
        have h1 : Tendsto (fun n => (seq n).toFun p) atTop (𝓝 (u.toFun (min p.1 (l - p.1), p.2))) :=
          u.contDiff.continuous.continuousAt.tendsto.comp hfold_lim
        exact (h1.mul h1).const_mul E
      exact (hT_lim.add (tendsto_finset_sum_loc Finset.univ _ _ fun i _ => hY_lim i)).sub hv_lim
  have heq : energyForm k E l (doubleLower l O) (evenReflect0Test hl hO u) (evenReflect0Test hl hO u) =
      ∫ p : SlabPoint k, Gfold p :=
    tendsto_nhds_unique hQ_lim (hlim_int.congr fun n => (hQ_seq n).symm)
  rw [heq]
  have hGfold_int : Integrable Gfold (volume : Measure (SlabPoint k)) := by
    refine ((integrableOn_const (C := C2) hKbox_cpt.measure_lt_top.ne).integrable_indicator hKbox_meas).mono' ?_ ?_
    · have hm_min : Measurable (fun p : SlabPoint k => (min p.1 (l - p.1), p.2)) :=
        ((continuous_fst.min (continuous_const.sub continuous_fst)).prodMk continuous_snd).measurable
      have hGc : Continuous G := by
        have hcY : ∀ i, Continuous (pdY i u.toFun) := fun i => (hu1.continuous_fderiv one_ne_zero).clm_apply continuous_const
        exact ((hpdT_cont.mul hpdT_cont).add (continuous_finset_sum_loc Finset.univ _ fun i _ => (hcY i).mul (hcY i))).sub
          (continuous_const.mul (u.contDiff.continuous.mul u.contDiff.continuous))
      exact (hGc.measurable.comp hm_min).aestronglyMeasurable
    · refine Eventually.of_forall fun p => ?_
      rw [Real.norm_eq_abs]
      by_cases hp : p ∈ Kbox
      · rw [Set.indicator_of_mem hp]
        set q : SlabPoint k := (min p.1 (l - p.1), p.2)
        have h1 : pdT u.toFun q * pdT u.toFun q ≤ MT ^ 2 := by
          rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hMT q) 2
        have h2 : ∑ i : Fin k, pdY i u.toFun q * pdY i u.toFun q ≤ ∑ i : Fin k, (MY i) ^ 2 :=
          Finset.sum_le_sum fun i _ => by rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hMY i q) 2
        have h3 : u.toFun q * u.toFun q ≤ M0 ^ 2 := by
          rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM0 q) 2
        have hgnn : 0 ≤ gradInner u.toFun u.toFun q :=
          add_nonneg (mul_self_nonneg _) (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
        calc |gradInner u.toFun u.toFun q - E * (u.toFun q * u.toFun q)|
            ≤ |gradInner u.toFun u.toFun q| + |E * (u.toFun q * u.toFun q)| := abs_sub _ _
          _ = gradInner u.toFun u.toFun q + |E| * (u.toFun q * u.toFun q) := by
              rw [abs_of_nonneg hgnn, abs_mul, abs_of_nonneg (mul_self_nonneg (u.toFun q))]
          _ ≤ MT ^ 2 + (∑ i : Fin k, (MY i) ^ 2) + |E| * M0 ^ 2 := by
              have : |E| * (u.toFun q * u.toFun q) ≤ |E| * M0 ^ 2 := mul_le_mul_of_nonneg_left h3 (abs_nonneg E)
              unfold gradInner; linarith
      · rw [Set.indicator_of_notMem hp]
        have hnot : (min p.1 (l - p.1), p.2) ∉ tsupport u.toFun := fun hmem => by
          have hG := u.tsupport_subset hmem
          have h0lt : 0 < min p.1 (l - p.1) := hG.2.1.1
          exact hp ⟨⟨(lt_of_lt_of_le h0lt (min_le_left _ _)).le,
            by linarith [lt_of_lt_of_le h0lt (min_le_right _ _)]⟩, ⟨_, hmem, rfl⟩⟩
        have hev : u.toFun =ᶠ[𝓝 (min p.1 (l - p.1), p.2)] fun _ => (0 : ℝ) :=
          notMem_tsupport_iff_eventuallyEq.mp hnot
        have hfd : fderiv ℝ u.toFun (min p.1 (l - p.1), p.2) = 0 := by rw [hev.fderiv_eq, fderiv_const_apply]
        simp [Gfold, G, gradInner, pdT, pdY, hev.eq_of_nhds, hfd]
  have hm1 : MeasurableSet {p : SlabPoint k | p.1 < l / 2} := (isOpen_lt continuous_fst continuous_const).measurableSet
  have hm2 : MeasurableSet {p : SlabPoint k | l / 2 < p.1} := (isOpen_lt continuous_const continuous_fst).measurableSet
  have hsplit : ∫ p : SlabPoint k, Gfold p =
      (∫ p in {p : SlabPoint k | p.1 < l / 2}, Gfold p) +
      (∫ p in {p : SlabPoint k | l / 2 < p.1}, Gfold p) := by
    rw [← integral_indicator hm1, ← integral_indicator hm2,
      ← integral_add (hGfold_int.indicator hm1) (hGfold_int.indicator hm2)]
    refine integral_congr_ae ?_
    filter_upwards [ae_fst_ne (k := k) (l / 2)] with p hp
    rcases lt_or_gt_of_ne hp with hlt | hgt
    · rw [Set.indicator_of_mem (s := {q : SlabPoint k | q.1 < l / 2}) hlt,
        Set.indicator_of_notMem (s := {q : SlabPoint k | l / 2 < q.1}) (not_lt.mpr hlt.le), add_zero]
    · rw [Set.indicator_of_notMem (s := {q : SlabPoint k | q.1 < l / 2}) (not_lt.mpr hgt.le),
        Set.indicator_of_mem (s := {q : SlabPoint k | l / 2 < q.1}) hgt, zero_add]
  have hlow : ∫ p in {p : SlabPoint k | p.1 < l / 2}, Gfold p =
      ∫ p in {p : SlabPoint k | p.1 < l / 2}, G p :=
    setIntegral_congr_fun hm1 fun p hp => by
      have hp' : p.1 < l / 2 := hp
      dsimp only [Gfold]; rw [min_eq_left (by linarith)]
  have hhi : ∫ p in {p : SlabPoint k | l / 2 < p.1}, Gfold p =
      ∫ p in {p : SlabPoint k | p.1 < l / 2}, G p := by
    have hmp : MeasurePreserving (fun p : SlabPoint k => (l - p.1, p.2)) volume volume :=
      (Measure.measurePreserving_sub_left volume l).prod (MeasurePreserving.id volume)
    let e : SlabPoint k ≃ᵐ SlabPoint k :=
      (MeasurableEquiv.subLeft l).prodCongr (MeasurableEquiv.refl (Euc k))
    rw [← integral_indicator hm2, ← integral_indicator hm1, ← hmp.integral_comp' (f := e)]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    change ({q : SlabPoint k | l / 2 < q.1}).indicator Gfold (l - p.1, p.2) = _
    by_cases hp : p.1 < l / 2
    · have hp' : l / 2 < l - p.1 := by linarith
      rw [Set.indicator_of_mem (s := {q : SlabPoint k | l / 2 < q.1}) hp',
        Set.indicator_of_mem (s := {q : SlabPoint k | q.1 < l / 2}) hp]
      simp [Gfold, min_eq_right (by linarith : p.1 ≤ l - p.1)]
    · have hp' : ¬ (l / 2 < l - p.1) := by linarith
      rw [Set.indicator_of_notMem (s := {q : SlabPoint k | l / 2 < q.1}) hp',
        Set.indicator_of_notMem (s := {q : SlabPoint k | q.1 < l / 2}) hp]
  rw [hsplit, hlow, hhi]; ring

/-- Pairing a folded sequence against any smooth compactly supported `η` supported in `{p.1 < l/2}`
converges to `slabForm E u η`. -/
private lemma tendsto_slabForm_folded_of_lower {k : ℕ} {E l : ℝ} (hl : 0 < l)
    {O : Set (SlabPoint k)} (u : SlabTestFn k (slabInterior l O))
    {ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hlim : Tendsto ε atTop (𝓝[>] 0))
    (hb : ∀ n, ∀ p ∈ tsupport u.toFun, Metric.ball p (2 * ε n) ⊆ slabInterior l O)
    {η : SlabPoint k → ℝ} (hη_cd : ContDiff ℝ (1 : WithTop ℕ∞) η) (hη_cs : HasCompactSupport η)
    (hη_low : ∀ p ∈ tsupport η, p.1 < l / 2) :
    Tendsto (fun n => slabForm E (foldedTestFn hl u (hε n) (hb n)).toFun η) atTop
      (𝓝 (slabForm E u.toFun η)) := by
  let seq : ℕ → SlabTestFn k (slabInterior l (doubleLower l O)) := fun n => foldedTestFn hl u (hε n) (hb n)
  have hu1 : ContDiff ℝ (1 : WithTop ℕ∞) u.toFun := u.contDiff.of_le (by simp)
  have hpdT_u : Continuous (pdT u.toFun) := (hu1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hpdT_u_cs : HasCompactSupport (pdT u.toFun) :=
    HasCompactSupport.comp_left (u.hasCompactSupport.fderiv ℝ) (g := fun L : SlabPoint k →L[ℝ] ℝ => L (1, 0)) rfl
  obtain ⟨M0, _, hM0⟩ : ∃ M ≥ 0, ∀ p, |u.toFun p| ≤ M := by
    obtain ⟨C, hC⟩ := u.contDiff.continuous.bounded_above_of_compact_support u.hasCompactSupport
    exact ⟨max C 0, le_max_right _ _, fun p => (hC p).trans (le_max_left _ _)⟩
  obtain ⟨MT, _, hMT⟩ : ∃ M ≥ 0, ∀ p, |pdT u.toFun p| ≤ M := by
    obtain ⟨C, hC⟩ := hpdT_u.bounded_above_of_compact_support hpdT_u_cs
    exact ⟨max C 0, le_max_right _ _, fun p => (hC p).trans (le_max_left _ _)⟩
  have hMY_ex : ∀ i : Fin k, ∃ M ≥ 0, ∀ p, |pdY i u.toFun p| ≤ M := fun i => by
    have hc : Continuous (pdY i u.toFun) := (hu1.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hcs : HasCompactSupport (pdY i u.toFun) :=
      HasCompactSupport.comp_left (u.hasCompactSupport.fderiv ℝ)
        (g := fun L : SlabPoint k →L[ℝ] ℝ => L (0, EuclideanSpace.single i 1)) rfl
    obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hcs
    exact ⟨max C 0, le_max_right _ _, fun p => (hC p).trans (le_max_left _ _)⟩
  choose MY _ hMY using hMY_ex
  have hη_fderiv : Continuous (fderiv ℝ η) := hη_cd.continuous_fderiv one_ne_zero
  have hbound_int : Integrable (fun p : SlabPoint k =>
      MT * |pdT η p| + (∑ i : Fin k, MY i * |pdY i η p|) + |E| * (M0 * |η p|)) := by
    have h1 : Integrable (fun p => MT * |pdT η p|) :=
      ((hη_fderiv.clm_apply continuous_const).abs.integrable_of_hasCompactSupport
        ((HasCompactSupport.comp_left (hη_cs.fderiv ℝ)
          (g := fun L : SlabPoint k →L[ℝ] ℝ => L (1, 0)) rfl).comp_left abs_zero)).const_mul MT
    have h2 : Integrable (fun p => ∑ i : Fin k, MY i * |pdY i η p|) :=
      integrable_finset_sum_slab Finset.univ _ fun i _ =>
        ((hη_fderiv.clm_apply continuous_const).abs.integrable_of_hasCompactSupport
          ((HasCompactSupport.comp_left (hη_cs.fderiv ℝ)
            (g := fun L : SlabPoint k →L[ℝ] ℝ => L (0, EuclideanSpace.single i 1)) rfl).comp_left abs_zero)).const_mul (MY i)
    have h3 : Integrable (fun p => |E| * (M0 * |η p|)) :=
      ((hη_cd.continuous.abs.integrable_of_hasCompactSupport (hη_cs.comp_left abs_zero)).const_mul M0).const_mul |E|
    exact (h1.add h2).add h3
  unfold slabForm
  refine MeasureTheory.tendsto_integral_of_dominated_convergence _ ?_ hbound_int ?_ ?_
  · intro n
    have h1 := ((seq n).contDiff.of_le (by simp)).continuous_fderiv one_ne_zero
    exact ((((h1.clm_apply continuous_const).mul (hη_fderiv.clm_apply continuous_const)).add
      (continuous_finset_sum_loc Finset.univ _ fun i _ =>
        (h1.clm_apply continuous_const).mul (hη_fderiv.clm_apply continuous_const))).sub
      (continuous_const.mul ((seq n).contDiff.continuous.mul hη_cd.continuous))).aestronglyMeasurable
  · intro n; refine Eventually.of_forall fun p => ?_
    rw [Real.norm_eq_abs]
    have hT : |pdT (seq n).toFun p * pdT η p| ≤ MT * |pdT η p| := by
      rw [abs_mul, pdT_foldedTestFn, abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      exact (mul_le_mul (abs_deriv_smoothFold_le l (hε n) p.1) (hMT _) (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
    have hY : |∑ i : Fin k, pdY i (seq n).toFun p * pdY i η p| ≤ ∑ i : Fin k, MY i * |pdY i η p| :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by
        rw [abs_mul, pdY_foldedTestFn]; exact mul_le_mul_of_nonneg_right (hMY i _) (abs_nonneg _))
    have hv : |E * ((seq n).toFun p * η p)| ≤ |E| * (M0 * |η p|) := by
      rw [abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hM0 _) (abs_nonneg _)) (abs_nonneg E)
    calc |gradInner (seq n).toFun η p - E * ((seq n).toFun p * η p)|
        ≤ |gradInner (seq n).toFun η p| + |E * ((seq n).toFun p * η p)| := abs_sub _ _
      _ ≤ |pdT (seq n).toFun p * pdT η p| + |∑ i : Fin k, pdY i (seq n).toFun p * pdY i η p| +
            |E * ((seq n).toFun p * η p)| := by unfold gradInner; linarith [abs_add_le (pdT (seq n).toFun p * pdT η p) (∑ i : Fin k, pdY i (seq n).toFun p * pdY i η p)]
      _ ≤ MT * |pdT η p| + (∑ i : Fin k, MY i * |pdY i η p|) + |E| * (M0 * |η p|) := by linarith
  · refine Eventually.of_forall fun p => ?_
    by_cases hp : p ∈ tsupport η
    · have hlt : p.1 < l / 2 := hη_low p hp
      have hmin : min p.1 (l - p.1) = p.1 := min_eq_left (by linarith)
      have hfold : Tendsto (fun n => (smoothFold l (ε n) p.1, p.2)) atTop (𝓝 p) := by
        have h1 := ((tendsto_smoothFold l p.1).comp hlim).prodMk_nhds (tendsto_const_nhds (x := p.2))
        simpa [hmin] using h1
      have hT : Tendsto (fun n => pdT (seq n).toFun p * pdT η p) atTop (𝓝 (pdT u.toFun p * pdT η p)) := by
        have h1 := (((tendsto_deriv_smoothFold l hlt.ne).comp hlim).mul
          (hpdT_u.continuousAt.tendsto.comp hfold)).mul_const (pdT η p)
        simp only [hlt, ↓reduceIte, one_mul] at h1
        exact h1.congr fun n => by rw [pdT_foldedTestFn]; rfl
      have hY : ∀ i : Fin k, Tendsto (fun n => pdY i (seq n).toFun p * pdY i η p) atTop (𝓝 (pdY i u.toFun p * pdY i η p)) := fun i => by
        have hc : Continuous (pdY i u.toFun) := (hu1.continuous_fderiv one_ne_zero).clm_apply continuous_const
        exact ((hc.continuousAt.tendsto.comp hfold).mul_const (pdY i η p)).congr fun n => by rw [pdY_foldedTestFn]; rfl
      have hv : Tendsto (fun n => E * ((seq n).toFun p * η p)) atTop (𝓝 (E * (u.toFun p * η p))) :=
        ((u.contDiff.continuous.continuousAt.tendsto.comp hfold).mul_const (η p)).const_mul E
      exact (hT.add (tendsto_finset_sum_loc Finset.univ _ _ fun i _ => hY i)).sub hv
    · have hev : η =ᶠ[𝓝 p] fun _ => (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp hp
      have hval : η p = 0 := hev.eq_of_nhds
      have hfd : fderiv ℝ η p = 0 := by rw [hev.fderiv_eq, fderiv_const_apply]
      simp [gradInner, pdT, pdY, hval, hfd, tendsto_const_nhds]

/-- Energy-norm version of `evenReflect0H10`, scaled by `1 / √2`: `J₀ : EnergyH10 O →L[ℝ] EnergyH10 (doubleLower l O)`. -/
def J0CLM {k : ℕ} {E l : ℝ} (hl : 0 < l) (hE : E < Real.pi ^ 2 / l ^ 2)
    {O : Set (SlabPoint k)} (hO : IsOpen O) :
    EnergyH10 k E l hl hE O →L[ℝ] EnergyH10 k E l hl hE (doubleLower l O) :=
  let raw : H10Space k l O →L[ℝ] EnergyH10 k E l hl hE (doubleLower l O) :=
    (toEnergyCLM k E l hl hE (doubleLower l O)).comp (evenReflect0H10 hl hO)
  let C : ℝ := Classical.choose (h1_norm_le_energyH10 (k := k) (E := E) (l := l) (hl := hl) (hE := hE) (O := O))
  have hC : 0 < C ∧ ∀ u : EnergyH10 k E l hl hE O, ‖u.val‖ ≤ C * ‖u‖ :=
    Classical.choose_spec (h1_norm_le_energyH10 (k := k) (E := E) (l := l) (hl := hl) (hE := hE) (O := O))
  (1 / Real.sqrt 2) • LinearMap.mkContinuous
    { toFun := fun u => raw u.val
      map_add' := fun u v => map_add raw u.val v.val
      map_smul' := fun c u => map_smul raw c u.val }
    (‖raw‖ * C)
    (fun u => by
      calc ‖raw u.val‖ ≤ ‖raw‖ * ‖u.val‖ := raw.le_opNorm u.val
        _ ≤ ‖raw‖ * (C * ‖u‖) := mul_le_mul_of_nonneg_left (hC.2 u) (norm_nonneg raw)
        _ = ‖raw‖ * C * ‖u‖ := by ring)

/-- Upper-half reflection map `Jₗ : EnergyH10 O →L[ℝ] EnergyH10 (doubleUpper l O)`. -/
def JlCLM {k : ℕ} {E l : ℝ} (hl : 0 < l) (hE : E < Real.pi ^ 2 / l ^ 2)
    {O : Set (SlabPoint k)} (hO : IsOpen O) :
    EnergyH10 k E l hl hE O →L[ℝ] EnergyH10 k E l hl hE (doubleUpper l O) :=
  have hO_rev : IsOpen (reflectSlab l O) :=
    hO.preimage ((continuous_const.sub continuous_fst).prodMk continuous_snd)
  (J0CLM hl hE hO_rev).comp (reflectEnergyCLM k E l hl hE O)

/-- Energy isometry identity: `‖J₀ x‖² + ‖Jₗ x‖² = ‖x‖²` for all `x : EnergyH10 O`. -/
lemma norm_sq_J0_add_Jl {k : ℕ} {E l : ℝ} (hl : 0 < l) (hE : E < Real.pi ^ 2 / l ^ 2)
    {O : Set (SlabPoint k)} (hO : IsOpen O) (x : EnergyH10 k E l hl hE O) :
    ‖J0CLM hl hE hO x‖ ^ 2 + ‖JlCLM hl hE hO x‖ ^ 2 = ‖x‖ ^ 2 := by
  have hO_rev : IsOpen (reflectSlab l O) :=
    hO.preimage ((continuous_const.sub continuous_fst).prodMk continuous_snd)
  rcases x with ⟨u⟩
  induction u using UniformSpace.Completion.induction_on with
  | hp =>
    have hc : Continuous (fun v : H10Space k l O => (⟨v⟩ : EnergyH10 k E l hl hE O)) :=
      (toEnergyCLM k E l hl hE O).continuous
    exact isClosed_eq
      (((continuous_norm.comp ((J0CLM hl hE hO).continuous.comp hc)).pow 2).add
        ((continuous_norm.comp ((JlCLM hl hE hO).continuous.comp hc)).pow 2))
      ((continuous_norm.comp hc).pow 2)
  | ih a =>
    change ‖J0CLM hl hE hO ⟨toH10 a⟩‖ ^ 2 + ‖JlCLM hl hE hO ⟨toH10 a⟩‖ ^ 2 =
      ‖(⟨toH10 a⟩ : EnergyH10 k E l hl hE O)‖ ^ 2
    have hJ0_sq : ‖J0CLM hl hE hO ⟨toH10 a⟩‖ ^ 2 =
        ∫ p in {p : SlabPoint k | p.1 < l / 2}, (gradInner a.toFun a.toFun p - E * (a.toFun p * a.toFun p)) := by
      have h1 : ‖J0CLM hl hE hO ⟨toH10 a⟩‖ ^ 2 =
          (1 / 2) * energyForm k E l (doubleLower l O) (evenReflect0H10 hl hO (toH10 a))
            (evenReflect0H10 hl hO (toH10 a)) := by
        change ‖(1 / Real.sqrt 2 : ℝ) • (⟨evenReflect0H10 hl hO (toH10 a)⟩ :
            EnergyH10 k E l hl hE (doubleLower l O))‖ ^ 2 = _
        rw [norm_smul, mul_pow, Real.norm_eq_abs, abs_of_pos (by positivity),
          div_pow, one_pow, Real.sq_sqrt zero_le_two, ← real_inner_self_eq_norm_sq, energyH10_inner_eq]
      rw [h1, energyForm_evenReflect0H10_self hl hO a]; ring
    have hJl_sq : ‖JlCLM hl hE hO ⟨toH10 a⟩‖ ^ 2 =
        ∫ p in {p : SlabPoint k | l / 2 < p.1}, (gradInner a.toFun a.toFun p - E * (a.toFun p * a.toFun p)) := by
      let ar := SobolevTrace.reflectTestFn l O a
      have hrefl_a : reflectEnergyCLM k E l hl hE O ⟨toH10 a⟩ = ⟨toH10 ar⟩ := by
        ext; exact LiftingAndSymmetry.reflectH10CLM_toH10 l O a
      have h1 : ‖JlCLM hl hE hO ⟨toH10 a⟩‖ ^ 2 =
          ∫ p in {p : SlabPoint k | p.1 < l / 2}, (gradInner ar.toFun ar.toFun p - E * (ar.toFun p * ar.toFun p)) := by
        change ‖J0CLM hl hE hO_rev (reflectEnergyCLM k E l hl hE O ⟨toH10 a⟩)‖ ^ 2 = _
        rw [hrefl_a]
        have h2 : ‖J0CLM hl hE hO_rev ⟨toH10 ar⟩‖ ^ 2 =
            (1 / 2) * energyForm k E l (doubleLower l (reflectSlab l O))
              (evenReflect0H10 hl hO_rev (toH10 ar)) (evenReflect0H10 hl hO_rev (toH10 ar)) := by
          change ‖(1 / Real.sqrt 2 : ℝ) • (⟨evenReflect0H10 hl hO_rev (toH10 ar)⟩ :
              EnergyH10 k E l hl hE (doubleLower l (reflectSlab l O)))‖ ^ 2 = _
          rw [norm_smul, mul_pow, Real.norm_eq_abs, abs_of_pos (by positivity),
            div_pow, one_pow, Real.sq_sqrt zero_le_two, ← real_inner_self_eq_norm_sq, energyH10_inner_eq]
        rw [h2, energyForm_evenReflect0H10_self hl hO_rev ar]; ring
      rw [h1]
      have hmp : MeasurePreserving (fun p : SlabPoint k => (l - p.1, p.2)) volume volume :=
        (Measure.measurePreserving_sub_left volume l).prod (MeasurePreserving.id volume)
      let e : SlabPoint k ≃ᵐ SlabPoint k :=
        (MeasurableEquiv.subLeft l).prodCongr (MeasurableEquiv.refl (Euc k))
      have hm1 : MeasurableSet {p : SlabPoint k | p.1 < l / 2} := (isOpen_lt continuous_fst continuous_const).measurableSet
      have hm2 : MeasurableSet {p : SlabPoint k | l / 2 < p.1} := (isOpen_lt continuous_const continuous_fst).measurableSet
      rw [← integral_indicator hm1, ← integral_indicator hm2, ← hmp.integral_comp' (f := e)]
      have ha_diff : Differentiable ℝ a.toFun := (a.contDiff.of_le (by simp)).differentiable one_ne_zero
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      change ({q : SlabPoint k | q.1 < l / 2}).indicator
        (fun q => gradInner ar.toFun ar.toFun q - E * (ar.toFun q * ar.toFun q)) (l - p.1, p.2) = _
      by_cases hp : l / 2 < p.1
      · have hp' : l - p.1 < l / 2 := by linarith
        rw [Set.indicator_of_mem (s := {q : SlabPoint k | q.1 < l / 2}) hp',
          Set.indicator_of_mem (s := {q : SlabPoint k | l / 2 < q.1}) hp]
        -- Compute derivatives of ar at (l - p.1, p.2)
        have hφ : HasFDerivAt (fun q : SlabPoint k => (l - q.1, q.2))
            ((0 - ContinuousLinearMap.fst ℝ ℝ (Euc k)).prod (ContinuousLinearMap.snd ℝ ℝ (Euc k))) (l - p.1, p.2) :=
          ((hasFDerivAt_const l _).sub (hasFDerivAt_fst (𝕜 := ℝ))).prodMk (hasFDerivAt_snd (𝕜 := ℝ))
        have hp_eq : (l - (l - p.1, p.2).1, (l - p.1, p.2).2) = p := by simp
        have hcomp := (hp_eq.symm ▸ (ha_diff p).hasFDerivAt).comp (l - p.1, p.2) hφ
        have hT : pdT ar.toFun (l - p.1, p.2) = -pdT a.toFun p := by
          change fderiv ℝ (a.toFun ∘ fun q : SlabPoint k => (l - q.1, q.2)) (l - p.1, p.2) (1, 0) = _
          rw [hcomp.fderiv]
          have hvec : ((0 - ContinuousLinearMap.fst ℝ ℝ (Euc k)).prod (ContinuousLinearMap.snd ℝ ℝ (Euc k))) ((1 : ℝ), (0 : Euc k)) =
              -((1 : ℝ), (0 : Euc k)) := by
            ext <;> simp
          change fderiv ℝ a.toFun (l - (l - p.1, p.2).1, (l - p.1, p.2).2)
            (((0 - ContinuousLinearMap.fst ℝ ℝ (Euc k)).prod (ContinuousLinearMap.snd ℝ ℝ (Euc k))) ((1 : ℝ), (0 : Euc k))) = _
          rw [hvec, hp_eq, map_neg]; rfl
        have hY : ∀ i, pdY i ar.toFun (l - p.1, p.2) = pdY i a.toFun p := fun i => by
          change fderiv ℝ (a.toFun ∘ fun q : SlabPoint k => (l - q.1, q.2)) (l - p.1, p.2) (0, EuclideanSpace.single i 1) = _
          rw [hcomp.fderiv]
          simp [pdY, hp_eq]
        have hv : ar.toFun (l - p.1, p.2) = a.toFun p := by simp [ar, SobolevTrace.reflectTestFn]
        simp only [gradInner, hT, hY, hv, neg_mul_neg]
      · have hp' : ¬ (l - p.1 < l / 2) := by linarith
        rw [Set.indicator_of_notMem (s := {q : SlabPoint k | q.1 < l / 2}) hp',
          Set.indicator_of_notMem (s := {q : SlabPoint k | l / 2 < q.1}) hp]
    rw [hJ0_sq, hJl_sq, ← real_inner_self_eq_norm_sq, energyH10_inner_eq, SobolevSlab.energyForm_toH10]
    unfold slabForm
    have hm1 : MeasurableSet {p : SlabPoint k | p.1 < l / 2} := (isOpen_lt continuous_fst continuous_const).measurableSet
    have hm2 : MeasurableSet {p : SlabPoint k | l / 2 < p.1} := (isOpen_lt continuous_const continuous_fst).measurableSet
    have hInt : Integrable (fun p : SlabPoint k => gradInner a.toFun a.toFun p - E * (a.toFun p * a.toFun p)) := by
      have ha1 : ContDiff ℝ (1 : WithTop ℕ∞) a.toFun := a.contDiff.of_le (by simp)
      have h1 := ha1.continuous_fderiv one_ne_zero
      have hT : Integrable (fun p => pdT a.toFun p * pdT a.toFun p) :=
        ((h1.clm_apply continuous_const).mul (h1.clm_apply continuous_const)).integrable_of_hasCompactSupport
          (HasCompactSupport.comp_left (a.hasCompactSupport.fderiv ℝ)
            (g := fun L : SlabPoint k →L[ℝ] ℝ => L (1, 0)) rfl).mul_right
      have hY : Integrable (fun p => ∑ i : Fin k, pdY i a.toFun p * pdY i a.toFun p) :=
        integrable_finset_sum_slab Finset.univ _ fun i _ =>
          ((h1.clm_apply continuous_const).mul (h1.clm_apply continuous_const)).integrable_of_hasCompactSupport
            (HasCompactSupport.comp_left (a.hasCompactSupport.fderiv ℝ)
              (g := fun L : SlabPoint k →L[ℝ] ℝ => L (0, EuclideanSpace.single i 1)) rfl).mul_right
      have hv : Integrable (fun p => E * (a.toFun p * a.toFun p)) :=
        ((a.contDiff.continuous.mul a.contDiff.continuous).integrable_of_hasCompactSupport
          a.hasCompactSupport.mul_right).const_mul E
      exact (hT.add hY).sub hv
    rw [← integral_indicator hm1, ← integral_indicator hm2,
      ← integral_add (hInt.indicator hm1) (hInt.indicator hm2)]
    refine integral_congr_ae ?_
    filter_upwards [ae_fst_ne (k := k) (l / 2)] with p hp
    rcases lt_or_gt_of_ne hp with hlt | hgt
    · rw [Set.indicator_of_mem (s := {q : SlabPoint k | q.1 < l / 2}) hlt,
        Set.indicator_of_notMem (s := {q : SlabPoint k | l / 2 < q.1}) (not_lt.mpr hlt.le), add_zero]
    · rw [Set.indicator_of_notMem (s := {q : SlabPoint k | q.1 < l / 2}) (not_lt.mpr hgt.le),
        Set.indicator_of_mem (s := {q : SlabPoint k | l / 2 < q.1}) hgt, zero_add]

/-- The off-diagonal middle coupling operator `W = 2 Jₗ J₀^*` is a contraction (`‖W‖ ≤ 1`). -/
def middleCouplingCLM {k : ℕ} {E l : ℝ} (hl : 0 < l) (hE : E < Real.pi ^ 2 / l ^ 2)
    {O : Set (SlabPoint k)} (hO : IsOpen O) :
    EnergyH10 k E l hl hE (doubleLower l O) →L[ℝ] EnergyH10 k E l hl hE (doubleUpper l O) :=
  (2 : ℝ) • ((JlCLM hl hE hO).comp (J0CLM hl hE hO).adjoint)

lemma norm_middleCouplingCLM_le_one {k : ℕ} {E l : ℝ} (hl : 0 < l) (hE : E < Real.pi ^ 2 / l ^ 2)
    {O : Set (SlabPoint k)} (hO : IsOpen O) :
    ‖middleCouplingCLM hl hE hO‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  set h := (J0CLM hl hE hO).adjoint x
  have hiso := norm_sq_J0_add_Jl hl hE hO h
  have h1 : ‖(2 : ℝ) • J0CLM hl hE hO h - x‖ ^ 2 =
      4 * ‖J0CLM hl hE hO h‖ ^ 2 - 4 * ‖h‖ ^ 2 + ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    have hinner : ⟪J0CLM hl hE hO h, x⟫ = ‖h‖ ^ 2 := by
      rw [← ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
    have hinner' : ⟪x, J0CLM hl hE hO h⟫ = ‖h‖ ^ 2 := by rw [real_inner_comm]; exact hinner
    rw [hinner, hinner']; ring
  have hW_sq : ‖middleCouplingCLM hl hE hO x‖ ^ 2 = 4 * ‖JlCLM hl hE hO h‖ ^ 2 := by
    change ‖(2 : ℝ) • JlCLM hl hE hO h‖ ^ 2 = _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos zero_lt_two, mul_pow]; norm_num
  have hsum : ‖middleCouplingCLM hl hE hO x‖ ^ 2 + ‖(2 : ℝ) • J0CLM hl hE hO h - x‖ ^ 2 = ‖x‖ ^ 2 := by
    linarith
  nlinarith [norm_nonneg (middleCouplingCLM hl hE hO x), norm_nonneg x,
    sq_nonneg ‖(2 : ℝ) • J0CLM hl hE hO h - x‖]

/-! ### Evenness of `y₀ = u₀ - embedHalf v₀` on a symmetric slab, `Y₀_symm`, and mirror factorization -/

/-- For a test function `ψ ∈ C_c^∞(G)` vanishing on the middle plane `t = l/2`,
`Q(ψ, u₀ - embedHalf v₀) = 0` whenever `η₀` is supported in `{|t| < l/6}`. -/
private lemma energyForm_vanish_mid_halfDiff {k : ℕ} {E l : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) {O : Set (SlabPoint k)}
    (η₀ : SlabTestFn k O) (hη₀_supp : ∀ p ∈ tsupport η₀.toFun, |p.1| < l / 6)
    (ψ : SlabTestFn k (slabInterior l O)) (hψ_mid : ∀ y : Euc k, ψ.toFun (l / 2, y) = 0) :
    let u₀ := SobolevTrace.dirichletCorrOf hl hE η₀
    let v₀ := SobolevTrace.dirichletCorrOf (half_pos hl) (energy_lt_half hl hE) η₀
    energyForm k E l O (toH10 ψ) (u₀ - embedHalfCLM hl O v₀) = 0 := by
  intro u₀ v₀
  have hu₀ : IsDirichletCorrection k E l O η₀.toFun u₀ := SobolevTrace.dirichletCorrOf_spec hl hE η₀
  have hv₀ : IsDirichletCorrection k E (l / 2) O η₀.toFun v₀ :=
    SobolevTrace.dirichletCorrOf_spec (half_pos hl) (energy_lt_half hl hE) η₀
  set y₀ : H10Space k l O := u₀ - embedHalfCLM hl O v₀
  have hψ1 : ContDiff ℝ (1 : WithTop ℕ∞) ψ.toFun := ψ.contDiff.of_le (by simp)
  have hK_y_cpt : IsCompact (Prod.snd '' tsupport ψ.toFun) := ψ.hasCompactSupport.image continuous_snd
  obtain ⟨M0, _, hM0⟩ : ∃ M ≥ 0, ∀ p, |ψ.toFun p| ≤ M := by
    obtain ⟨C, hC⟩ := ψ.contDiff.continuous.bounded_above_of_compact_support ψ.hasCompactSupport
    exact ⟨max C 0, le_max_right _ _, fun p => (hC p).trans (le_max_left _ _)⟩
  have hpdT_cont : Continuous (pdT ψ.toFun) := (hψ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hpdT_cs : HasCompactSupport (pdT ψ.toFun) :=
    HasCompactSupport.comp_left (ψ.hasCompactSupport.fderiv ℝ) (g := fun L : SlabPoint k →L[ℝ] ℝ => L (1, 0)) rfl
  obtain ⟨M1, hM1_nn, hM1⟩ : ∃ M ≥ 0, ∀ p, |pdT ψ.toFun p| ≤ M := by
    obtain ⟨C, hC⟩ := hpdT_cont.bounded_above_of_compact_support hpdT_cs
    exact ⟨max C 0, le_max_right _ _, fun p => (hC p).trans (le_max_left _ _)⟩
  obtain ⟨My, _, hMy⟩ : ∃ M ≥ 0, ∀ p, ∑ i : Fin k, (pdY i ψ.toFun p) ^ 2 ≤ M := by
    have hMY_ex : ∀ i : Fin k, ∃ M ≥ 0, ∀ p, |pdY i ψ.toFun p| ≤ M := fun i => by
      have hc : Continuous (pdY i ψ.toFun) := (hψ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
      have hcs : HasCompactSupport (pdY i ψ.toFun) :=
        HasCompactSupport.comp_left (ψ.hasCompactSupport.fderiv ℝ)
          (g := fun L : SlabPoint k →L[ℝ] ℝ => L (0, EuclideanSpace.single i 1)) rfl
      obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hcs
      exact ⟨max C 0, le_max_right _ _, fun p => (hC p).trans (le_max_left _ _)⟩
    choose MY _ hMY using hMY_ex
    exact ⟨∑ i : Fin k, (MY i) ^ 2, Finset.sum_nonneg fun _ _ => sq_nonneg _, fun p =>
      Finset.sum_le_sum fun i _ => by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hMY i p) 2⟩
  obtain ⟨Mχ, hMχ_pos, hMχ⟩ := BoxPairing.exists_bound_deriv_smoothTransition
  have hMVT : ∀ t : ℝ, ∀ y : Euc k, |ψ.toFun (t, y)| ≤ M1 * |t - l / 2| := by
    intro t y
    let g1 : ℝ → ℝ := fun s => ψ.toFun (s, y)
    have hg1_deriv : ∀ s : ℝ, HasDerivAt g1 (pdT ψ.toFun (s, y)) s := fun s =>
      ((hψ1.differentiable one_ne_zero (s, y)).hasFDerivAt).comp_hasDerivAt s
        ((hasDerivAt_id s).prodMk (hasDerivAt_const s y))
    have hlip : LipschitzWith ⟨M1, hM1_nn⟩ g1 :=
      lipschitzWith_of_nnNorm_deriv_le (fun s => (hg1_deriv s).differentiableAt) fun s => by
        change ‖deriv g1 s‖ ≤ M1
        rw [Real.norm_eq_abs, (hg1_deriv s).deriv]; exact hM1 (s, y)
    have hdist : dist (g1 t) (g1 (l / 2)) ≤ (⟨M1, hM1_nn⟩ : NNReal) * dist t (l / 2) :=
      hlip.dist_le_mul t (l / 2)
    simpa [g1, hψ_mid y, Real.dist_eq] using hdist
  set Ky := Prod.snd '' tsupport ψ.toFun
  set Cval : ℝ := (4 * Mχ * M1 + M1) ^ 2 + My + M0 ^ 2
  have hQ_bound : ∀ u v : H10Space k l O, |energyForm k E l O u v| ≤ (1 + |E|) * ‖u‖ * ‖v‖ := fun u v => by
    have h1 := abs_real_inner_le_norm (⟨u⟩ : EnergyH10 k E l hl hE O) (⟨v⟩ : EnergyH10 k E l hl hE O)
    have h2 := energyH10_norm_le_h1 (k := k) (E := E) (l := l) (hl := hl) (hE := hE) (O := O) u
    have h3 := energyH10_norm_le_h1 (k := k) (E := E) (l := l) (hl := hl) (hE := hE) (O := O) v
    have h4 : Real.sqrt (1 + |E|) * ‖u‖ * (Real.sqrt (1 + |E|) * ‖v‖) = (1 + |E|) * ‖u‖ * ‖v‖ := by
      have hsq : Real.sqrt (1 + |E|) * Real.sqrt (1 + |E|) = 1 + |E| := Real.mul_self_sqrt (by positivity)
      calc _ = (Real.sqrt (1 + |E|) * Real.sqrt (1 + |E|)) * ‖u‖ * ‖v‖ := by ring
        _ = (1 + |E|) * ‖u‖ * ‖v‖ := by rw [hsq]
    exact h1.trans ((mul_le_mul h2 h3 (norm_nonneg _) (by positivity)).trans h4.le)
  have hsmall : ∀ ε > 0, ε < l / 12 →
      |energyForm k E l O (toH10 ψ) y₀| ≤
        (1 + |E|) * ‖y₀‖ * Real.sqrt (Cval * (4 * ε * (volume Ky).toReal)) := by
    intro ε hε hεl
    let χm : ℝ → ℝ := fun t => Real.smoothTransition ((l / 2 - t) / ε - 1)
    let χp : ℝ → ℝ := fun t => Real.smoothTransition ((t - l / 2) / ε - 1)
    have hχm_cd : ContDiff ℝ (∞ : WithTop ℕ∞) χm :=
      contDiff_smoothTransition_infty.comp (((contDiff_const.sub contDiff_id).div_const ε).sub contDiff_const)
    have hχp_cd : ContDiff ℝ (∞ : WithTop ℕ∞) χp :=
      contDiff_smoothTransition_infty.comp (((contDiff_id.sub contDiff_const).div_const ε).sub contDiff_const)
    let ψm : SlabTestFn k (slabInterior (l / 2) O) :=
      { toFun := fun p => χm p.1 * ψ.toFun p
        contDiff := (hχm_cd.comp contDiff_fst).mul ψ.contDiff
        hasCompactSupport := ψ.hasCompactSupport.mul_left
        tsupport_subset := by
          intro p hp
          have hpψ := tsupport_mul_subset_right (f := fun q : SlabPoint k => χm q.1) (g := ψ.toFun) hp
          have hG := ψ.tsupport_subset hpψ
          refine ⟨hG.1, ⟨hG.2.1.1, ?_⟩, Set.mem_univ _⟩
          by_contra hge; push Not at hge
          have hopen : IsOpen {q : SlabPoint k | l / 2 - ε < q.1} := isOpen_lt continuous_const continuous_fst
          have hvan : ∀ q ∈ {q : SlabPoint k | l / 2 - ε < q.1}, χm q.1 * ψ.toFun q = 0 := fun q hq => by
            have hq1 : (l / 2 - q.1) / ε - 1 ≤ 0 := by
              have : l / 2 - q.1 < ε := by linarith [show l / 2 - ε < q.1 from hq]
              linarith [(div_lt_one hε).mpr this]
            rw [show χm q.1 = 0 from Real.smoothTransition.zero_of_nonpos hq1, zero_mul]
          exact (notMem_tsupport_iff_eventuallyEq.mpr
            (Filter.eventuallyEq_of_mem (hopen.mem_nhds (show l / 2 - ε < p.1 by linarith)) hvan)) hp }
    let ψp : SlabTestFn k (slabInterior l O) :=
      { toFun := fun p => χp p.1 * ψ.toFun p
        contDiff := (hχp_cd.comp contDiff_fst).mul ψ.contDiff
        hasCompactSupport := ψ.hasCompactSupport.mul_left
        tsupport_subset := (tsupport_mul_subset_right (f := fun q : SlabPoint k => χp q.1) (g := ψ.toFun)).trans ψ.tsupport_subset }
    have hψm_zero : energyForm k E l O (toH10 (embedHalfTest hl O ψm)) y₀ = 0 := by
      dsimp only [y₀]
      rw [map_sub, hu₀ (embedHalfTest hl O ψm), ← embedHalfCLM_toH10 hl O ψm,
        energyForm_embedHalfCLM, hv₀ ψm]; simp [embedHalfTest]
    have hψp_zero : energyForm k E l O (toH10 ψp) y₀ = 0 := by
      dsimp only [y₀]
      have h1 : energyForm k E l O (toH10 ψp) u₀ = 0 := by
        rw [hu₀ ψp]
        suffices h0 : slabForm E ψp.toFun η₀.toFun = 0 by rw [h0, neg_zero]
        unfold slabForm
        refine integral_eq_zero_of_ae (Eventually.of_forall fun p => ?_)
        by_cases hp : p.1 < l / 2
        · have hnot : p ∉ tsupport ψp.toFun := by
            intro hmem
            have hopen : IsOpen {q : SlabPoint k | q.1 < l / 2 + ε} := isOpen_lt continuous_fst continuous_const
            have hvan : ∀ q ∈ {q : SlabPoint k | q.1 < l / 2 + ε}, χp q.1 * ψ.toFun q = 0 := fun q hq => by
              have hq1 : (q.1 - l / 2) / ε - 1 ≤ 0 := by
                have : q.1 - l / 2 < ε := by linarith [show q.1 < l / 2 + ε from hq]
                linarith [(div_lt_one hε).mpr this]
              rw [show χp q.1 = 0 from Real.smoothTransition.zero_of_nonpos hq1, zero_mul]
            exact (notMem_tsupport_iff_eventuallyEq.mpr
              (Filter.eventuallyEq_of_mem (hopen.mem_nhds (show p.1 < l / 2 + ε by linarith)) hvan)) hmem
          have hev : ψp.toFun =ᶠ[𝓝 p] fun _ => (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp hnot
          have hfd : fderiv ℝ ψp.toFun p = 0 := by rw [hev.fderiv_eq, fderiv_const_apply]
          simp [gradInner, pdT, pdY, hev.eq_of_nhds, hfd]
        · push Not at hp
          have hnot : p ∉ tsupport η₀.toFun := fun h => by
            linarith [(abs_lt.mp (hη₀_supp p h)).2]
          have hev : η₀.toFun =ᶠ[𝓝 p] fun _ => (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp hnot
          have hfd : fderiv ℝ η₀.toFun p = 0 := by rw [hev.fderiv_eq, fderiv_const_apply]
          simp [gradInner, pdT, pdY, hev.eq_of_nhds, hfd]
      have h2 : energyForm k E l O (toH10 ψp) (embedHalfCLM hl O v₀) = 0 := by
        induction v₀ using UniformSpace.Completion.induction_on with
        | hp =>
          exact isClosed_eq
            ((energyForm k E l O (toH10 ψp)).continuous.comp (embedHalfCLM hl O).continuous)
            continuous_const
        | ih w =>
          change energyForm k E l O (toH10 ψp) (embedHalfCLM hl O (toH10 w)) = 0
          rw [embedHalfCLM_toH10, SobolevSlab.energyForm_toH10]
          unfold slabForm
          refine integral_eq_zero_of_ae (Eventually.of_forall fun p => ?_)
          by_cases hp : p.1 < l / 2
          · have hnot : p ∉ tsupport ψp.toFun := by
              intro hmem
              have hopen : IsOpen {q : SlabPoint k | q.1 < l / 2 + ε} := isOpen_lt continuous_fst continuous_const
              have hvan : ∀ q ∈ {q : SlabPoint k | q.1 < l / 2 + ε}, χp q.1 * ψ.toFun q = 0 := fun q hq => by
                have hq1 : (q.1 - l / 2) / ε - 1 ≤ 0 := by
                  have : q.1 - l / 2 < ε := by linarith [show q.1 < l / 2 + ε from hq]
                  linarith [(div_lt_one hε).mpr this]
                rw [show χp q.1 = 0 from Real.smoothTransition.zero_of_nonpos hq1, zero_mul]
              exact (notMem_tsupport_iff_eventuallyEq.mpr
                (Filter.eventuallyEq_of_mem (hopen.mem_nhds (show p.1 < l / 2 + ε by linarith)) hvan)) hmem
            have hev : ψp.toFun =ᶠ[𝓝 p] fun _ => (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp hnot
            have hfd : fderiv ℝ ψp.toFun p = 0 := by rw [hev.fderiv_eq, fderiv_const_apply]
            simp [gradInner, pdT, pdY, hev.eq_of_nhds, hfd]
          · push Not at hp
            have hnot : p ∉ tsupport (embedHalfTest hl O w).toFun := fun h => by
              linarith [(w.tsupport_subset h).2.1.2]
            have hev : (embedHalfTest hl O w).toFun =ᶠ[𝓝 p] fun _ => (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp hnot
            have hfd : fderiv ℝ (embedHalfTest hl O w).toFun p = 0 := by rw [hev.fderiv_eq, fderiv_const_apply]
            simp [gradInner, pdT, pdY, hev.eq_of_nhds, hfd]
      rw [map_sub, h1, h2, sub_self]
    let r : SlabTestFn k (slabInterior l O) := ψ - embedHalfTest hl O ψm - ψp
    have hr_form : energyForm k E l O (toH10 ψ) y₀ = energyForm k E l O (toH10 r) y₀ := by
      have heq : toH10 r = toH10 ψ - toH10 (embedHalfTest hl O ψm) - toH10 ψp := by
        simp [r, toH10, UniformSpace.Completion.coe_sub]
      rw [heq]
      have h1 : energyForm k E l O (toH10 ψ - toH10 (embedHalfTest hl O ψm) - toH10 ψp) =
          energyForm k E l O (toH10 ψ) - energyForm k E l O (toH10 (embedHalfTest hl O ψm)) -
          energyForm k E l O (toH10 ψp) := by rw [map_sub, map_sub]
      rw [h1]
      change energyForm k E l O (toH10 ψ) y₀ =
        energyForm k E l O (toH10 ψ) y₀ - energyForm k E l O (toH10 (embedHalfTest hl O ψm)) y₀ -
          energyForm k E l O (toH10 ψp) y₀
      rw [hψm_zero, hψp_zero]; ring
    let β : ℝ → ℝ := fun t => 1 - χm t - χp t
    have hβ_cd : ContDiff ℝ (∞ : WithTop ℕ∞) β := (contDiff_const.sub hχm_cd).sub hχp_cd
    have hr_fun : r.toFun = fun p => β p.1 * ψ.toFun p := by
      ext p; change (ψ.toFun p + -(χm p.1 * ψ.toFun p)) + -(χp p.1 * ψ.toFun p) = (1 - χm p.1 - χp p.1) * ψ.toFun p
      ring
    have hβ_bd : ∀ t : ℝ, |β t| ≤ 1 := fun t => by
      by_cases ht : t ≤ l / 2
      · have h0 : χp t = 0 := Real.smoothTransition.zero_of_nonpos (by
          have : (t - l / 2) / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le
          linarith)
        simp only [β, h0, sub_zero]
        rw [abs_of_nonneg (by linarith [Real.smoothTransition.le_one ((l / 2 - t) / ε - 1)])]
        linarith [Real.smoothTransition.nonneg ((l / 2 - t) / ε - 1)]
      · push Not at ht
        have h0 : χm t = 0 := Real.smoothTransition.zero_of_nonpos (by
          have : (l / 2 - t) / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le
          linarith)
        simp only [β, h0, sub_zero]
        rw [abs_of_nonneg (by linarith [Real.smoothTransition.le_one ((t - l / 2) / ε - 1)])]
        linarith [Real.smoothTransition.nonneg ((t - l / 2) / ε - 1)]
    have hβ_deriv : ∀ t : ℝ, |deriv β t| ≤ 2 * Mχ / ε := fun t => by
      have hm_d : HasDerivAt χm (deriv Real.smoothTransition ((l / 2 - t) / ε - 1) * (-ε⁻¹)) t := by
        have h1 : HasDerivAt (fun s => (l / 2 - s) / ε - 1) (-ε⁻¹) t := by
          have ha : HasDerivAt (fun s => l / 2 - s) (-1) t := by simpa using (hasDerivAt_id t).const_sub (l / 2)
          simpa [div_eq_mul_inv] using (ha.div_const ε).sub_const 1
        have h2 := ((contDiff_smoothTransition_infty.of_le (by simp)).differentiable one_ne_zero
          ((l / 2 - t) / ε - 1)).hasDerivAt
        exact h2.comp t h1
      have hp_d : HasDerivAt χp (deriv Real.smoothTransition ((t - l / 2) / ε - 1) * ε⁻¹) t := by
        have h1 : HasDerivAt (fun s => (s - l / 2) / ε - 1) ε⁻¹ t := by
          have ha : HasDerivAt (fun s => s - l / 2) 1 t := (hasDerivAt_id t).sub_const (l / 2)
          simpa [div_eq_mul_inv] using (ha.div_const ε).sub_const 1
        have h2 := ((contDiff_smoothTransition_infty.of_le (by simp)).differentiable one_ne_zero
          ((t - l / 2) / ε - 1)).hasDerivAt
        exact h2.comp t h1
      have hβd : HasDerivAt β
          (0 - deriv Real.smoothTransition ((l / 2 - t) / ε - 1) * -ε⁻¹ -
            deriv Real.smoothTransition ((t - l / 2) / ε - 1) * ε⁻¹) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub hm_d).sub hp_d
      rw [hβd.deriv]
      calc |0 - deriv Real.smoothTransition ((l / 2 - t) / ε - 1) * -ε⁻¹ -
              deriv Real.smoothTransition ((t - l / 2) / ε - 1) * ε⁻¹|
          = |deriv Real.smoothTransition ((l / 2 - t) / ε - 1) * ε⁻¹ -
              deriv Real.smoothTransition ((t - l / 2) / ε - 1) * ε⁻¹| := by congr 1; ring
        _ ≤ |deriv Real.smoothTransition ((l / 2 - t) / ε - 1) * ε⁻¹| +
              |deriv Real.smoothTransition ((t - l / 2) / ε - 1) * ε⁻¹| := abs_sub _ _
        _ = (|deriv Real.smoothTransition ((l / 2 - t) / ε - 1)| +
              |deriv Real.smoothTransition ((t - l / 2) / ε - 1)|) * ε⁻¹ := by
              rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hε)]; ring
        _ ≤ (Mχ + Mχ) * ε⁻¹ := mul_le_mul_of_nonneg_right (add_le_add (hMχ _) (hMχ _)) (inv_nonneg.mpr hε.le)
        _ = 2 * Mχ / ε := by rw [div_eq_mul_inv]; ring
    have hr_norm_sq : ‖toH10 r‖ ^ 2 ≤ Cval * (4 * ε * (volume Ky).toReal) := by
      rw [toH10, UniformSpace.Completion.norm_coe, ← real_inner_self_eq_norm_sq]
      change ∫ p : SlabPoint k, (gradInner r.toFun r.toFun p + r.toFun p * r.toFun p) ≤ _
      have hpt : ∀ p : SlabPoint k,
          gradInner r.toFun r.toFun p + r.toFun p * r.toFun p ≤
            (Set.Icc (l / 2 - 2 * ε) (l / 2 + 2 * ε) ×ˢ Ky).indicator (fun _ => Cval) p := by
        intro p
        by_cases hmem : p ∈ Set.Icc (l / 2 - 2 * ε) (l / 2 + 2 * ε) ×ˢ Ky
        · rw [Set.indicator_of_mem hmem]
          have habs_t : |p.1 - l / 2| ≤ 2 * ε := abs_le.mpr ⟨by linarith [hmem.1.1], by linarith [hmem.1.2]⟩
          have hψ_bd : |ψ.toFun p| ≤ 2 * M1 * ε := (hMVT p.1 p.2).trans (by nlinarith [hM1_nn])
          have hr_fderiv : fderiv ℝ r.toFun p =
              β p.1 • fderiv ℝ ψ.toFun p + ψ.toFun p • ((deriv β p.1) • ContinuousLinearMap.fst ℝ ℝ (Euc k)) := by
            rw [hr_fun]
            have hβ_diff : DifferentiableAt ℝ (fun q : SlabPoint k => β q.1) p :=
              (((hβ_cd.of_le (by simp)).differentiable one_ne_zero p.1).comp p differentiableAt_fst)
            have hψ_diff : DifferentiableAt ℝ ψ.toFun p := hψ1.differentiable one_ne_zero p
            have hmul : fderiv ℝ (fun q : SlabPoint k => β q.1 * ψ.toFun q) p =
                β p.1 • fderiv ℝ ψ.toFun p + ψ.toFun p • fderiv ℝ (fun q : SlabPoint k => β q.1) p := by
              rw [fderiv_fun_mul hβ_diff hψ_diff, add_comm]
            have hfst_d : fderiv ℝ (fun q : SlabPoint k => β q.1) p =
                (deriv β p.1) • ContinuousLinearMap.fst ℝ ℝ (Euc k) := by
              have h1 : HasDerivAt β (deriv β p.1) p.1 :=
                ((hβ_cd.of_le (by simp)).differentiable one_ne_zero p.1).hasDerivAt
              have h2 : HasFDerivAt (fun q : SlabPoint k => β q.1)
                  ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv β p.1)).comp
                    (ContinuousLinearMap.fst ℝ ℝ (Euc k))) p :=
                h1.hasFDerivAt.comp p (ContinuousLinearMap.fst ℝ ℝ (Euc k)).hasFDerivAt
              rw [h2.fderiv]
              apply ContinuousLinearMap.ext; intro ⟨t, y⟩; simp [mul_comm]
            rw [hmul, hfst_d]
          have hpdT_r : pdT r.toFun p = deriv β p.1 * ψ.toFun p + β p.1 * pdT ψ.toFun p := by
            simp [pdT, hr_fderiv]; ring
          have hpdY_r : ∀ i, pdY i r.toFun p = β p.1 * pdY i ψ.toFun p := fun i => by simp [pdY, hr_fderiv]
          have hpdT_bd : |pdT r.toFun p| ≤ 4 * Mχ * M1 + M1 := by
            rw [hpdT_r]
            calc |deriv β p.1 * ψ.toFun p + β p.1 * pdT ψ.toFun p|
                ≤ |deriv β p.1| * |ψ.toFun p| + |β p.1| * |pdT ψ.toFun p| := by
                  simpa [abs_mul] using abs_add_le (deriv β p.1 * ψ.toFun p) (β p.1 * pdT ψ.toFun p)
              _ ≤ (2 * Mχ / ε) * (2 * M1 * ε) + 1 * M1 :=
                  add_le_add (mul_le_mul (hβ_deriv p.1) hψ_bd (abs_nonneg _) (by positivity))
                    (mul_le_mul (hβ_bd p.1) (hM1 p) (abs_nonneg _) zero_le_one)
              _ = 4 * Mχ * M1 + M1 := by field_simp; ring
          have h1 : pdT r.toFun p * pdT r.toFun p ≤ (4 * Mχ * M1 + M1) ^ 2 := by
            rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hpdT_bd 2
          have h2 : ∑ i : Fin k, pdY i r.toFun p * pdY i r.toFun p ≤ My := by
            have heq : ∑ i : Fin k, pdY i r.toFun p * pdY i r.toFun p =
                (β p.1) ^ 2 * ∑ i : Fin k, (pdY i ψ.toFun p) ^ 2 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by rw [hpdY_r i]; ring
            rw [heq]
            have hβ2 : (β p.1) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [hβ_bd p.1, abs_nonneg (β p.1)]
            exact (mul_le_mul hβ2 (hMy p) (Finset.sum_nonneg fun _ _ => sq_nonneg _) zero_le_one).trans (by rw [one_mul])
          have h3 : r.toFun p * r.toFun p ≤ M0 ^ 2 := by
            rw [← sq, ← sq_abs, hr_fun, abs_mul]
            exact pow_le_pow_left₀ (by positivity)
              ((mul_le_mul (hβ_bd p.1) (hM0 p) (abs_nonneg _) zero_le_one).trans (by rw [one_mul])) 2
          unfold gradInner Cval; linarith
        · rw [Set.indicator_of_notMem hmem]
          have hev : r.toFun =ᶠ[𝓝 p] fun _ => (0 : ℝ) := by
            by_cases ht1 : p.1 < l / 2 - 2 * ε
            · have hopen : IsOpen {q : SlabPoint k | q.1 < l / 2 - 2 * ε} := isOpen_lt continuous_fst continuous_const
              filter_upwards [hopen.mem_nhds ht1] with q hq
              have hq1 : 1 ≤ (l / 2 - q.1) / ε - 1 := by
                have : 2 < (l / 2 - q.1) / ε := (lt_div_iff₀ hε).mpr (by linarith [show q.1 < l / 2 - 2 * ε from hq])
                linarith
              have hq2 : (q.1 - l / 2) / ε - 1 ≤ 0 := by
                have : (q.1 - l / 2) / ε < 0 := div_neg_of_neg_of_pos (by linarith [show q.1 < l / 2 - 2 * ε from hq]) hε
                linarith
              rw [hr_fun]; simp [β, χm, χp, Real.smoothTransition.one_of_one_le hq1,
                Real.smoothTransition.zero_of_nonpos hq2]
            · by_cases ht2 : l / 2 + 2 * ε < p.1
              · have hopen : IsOpen {q : SlabPoint k | l / 2 + 2 * ε < q.1} := isOpen_lt continuous_const continuous_fst
                filter_upwards [hopen.mem_nhds ht2] with q hq
                have hq1 : 1 ≤ (q.1 - l / 2) / ε - 1 := by
                  have : 2 < (q.1 - l / 2) / ε := (lt_div_iff₀ hε).mpr (by linarith [show l / 2 + 2 * ε < q.1 from hq])
                  linarith
                have hq2 : (l / 2 - q.1) / ε - 1 ≤ 0 := by
                  have : (l / 2 - q.1) / ε < 0 := div_neg_of_neg_of_pos (by linarith [show l / 2 + 2 * ε < q.1 from hq]) hε
                  linarith
                rw [hr_fun]; simp [β, χm, χp, Real.smoothTransition.one_of_one_le hq1,
                  Real.smoothTransition.zero_of_nonpos hq2]
              · have hy : p.2 ∉ Ky := fun hy' => hmem ⟨⟨not_lt.mp ht1, not_lt.mp ht2⟩, hy'⟩
                have hopen : IsOpen {q : SlabPoint k | q.2 ∉ Ky} :=
                  (hK_y_cpt.isClosed.isOpen_compl).preimage continuous_snd
                filter_upwards [hopen.mem_nhds hy] with q hq
                have hq_not : q ∉ tsupport ψ.toFun := fun h => hq ⟨q, h, rfl⟩
                rw [hr_fun]; dsimp only; rw [image_eq_zero_of_notMem_tsupport hq_not, mul_zero]
          have hfd : fderiv ℝ r.toFun p = 0 := by rw [hev.fderiv_eq, fderiv_const_apply]
          simp [gradInner, pdT, pdY, hev.eq_of_nhds, hfd]
      have hset_meas : MeasurableSet (Set.Icc (l / 2 - 2 * ε) (l / 2 + 2 * ε) ×ˢ Ky) :=
        measurableSet_Icc.prod hK_y_cpt.isClosed.measurableSet
      have hset_fin : volume (Set.Icc (l / 2 - 2 * ε) (l / 2 + 2 * ε) ×ˢ Ky) < ⊤ := by
        rw [Measure.volume_eq_prod, Measure.prod_prod]
        exact ENNReal.mul_lt_top measure_Icc_lt_top hK_y_cpt.measure_lt_top
      have hint_r : Integrable (fun p => gradInner r.toFun r.toFun p + r.toFun p * r.toFun p) := by
        have hr1 := (r.contDiff.of_le (by simp)).continuous_fderiv one_ne_zero
        have hT : Integrable (fun p => pdT r.toFun p * pdT r.toFun p) :=
          ((hr1.clm_apply continuous_const).mul (hr1.clm_apply continuous_const)).integrable_of_hasCompactSupport
            (HasCompactSupport.comp_left (r.hasCompactSupport.fderiv ℝ)
              (g := fun L : SlabPoint k →L[ℝ] ℝ => L (1, 0)) rfl).mul_right
        have hY : Integrable (fun p => ∑ i : Fin k, pdY i r.toFun p * pdY i r.toFun p) :=
          integrable_finset_sum_slab Finset.univ _ fun i _ =>
            ((hr1.clm_apply continuous_const).mul (hr1.clm_apply continuous_const)).integrable_of_hasCompactSupport
              (HasCompactSupport.comp_left (r.hasCompactSupport.fderiv ℝ)
                (g := fun L : SlabPoint k →L[ℝ] ℝ => L (0, EuclideanSpace.single i 1)) rfl).mul_right
        have hv : Integrable (fun p => r.toFun p * r.toFun p) :=
          (r.contDiff.continuous.mul r.contDiff.continuous).integrable_of_hasCompactSupport r.hasCompactSupport.mul_right
        exact (hT.add hY).add hv
      calc ∫ p : SlabPoint k, (gradInner r.toFun r.toFun p + r.toFun p * r.toFun p)
          ≤ ∫ p : SlabPoint k, (Set.Icc (l / 2 - 2 * ε) (l / 2 + 2 * ε) ×ˢ Ky).indicator (fun _ => Cval) p :=
            integral_mono hint_r ((integrableOn_const (C := Cval) hset_fin.ne).integrable_indicator hset_meas) hpt
        _ = (volume (Set.Icc (l / 2 - 2 * ε) (l / 2 + 2 * ε) ×ˢ Ky)).toReal * Cval := by
            rw [integral_indicator_const _ hset_meas, smul_eq_mul, Measure.real]
        _ = Cval * (4 * ε * (volume Ky).toReal) := by
            rw [Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul, Real.volume_Icc,
              ENNReal.toReal_ofReal (by linarith)]; ring
    rw [hr_form]
    calc |energyForm k E l O (toH10 r) y₀|
        ≤ (1 + |E|) * ‖toH10 r‖ * ‖y₀‖ := hQ_bound (toH10 r) y₀
      _ = (1 + |E|) * ‖y₀‖ * ‖toH10 r‖ := by ring
      _ ≤ (1 + |E|) * ‖y₀‖ * Real.sqrt (Cval * (4 * ε * (volume Ky).toReal)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← Real.sqrt_sq (norm_nonneg (toH10 r))]
          exact Real.sqrt_le_sqrt hr_norm_sq
  by_contra hne
  set δ := |energyForm k E l O (toH10 ψ) y₀|
  have hδ : 0 < δ := abs_pos.mpr hne
  set K := (1 + |E|) * ‖y₀‖ + 1
  set A := Cval * (4 * (volume Ky).toReal) + 1
  have hK : 0 < K := by positivity
  have hA : 0 < A := by positivity
  set ε := min (l / 24) ((δ / (2 * K)) ^ 2 / A)
  have hε : 0 < ε := lt_min (by linarith) (by positivity)
  have hεl : ε < l / 12 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hbound := hsmall ε hε hεl
  have hsq : Cval * (4 * ε * (volume Ky).toReal) ≤ (δ / (2 * K)) ^ 2 := by
    have h1 : Cval * (4 * ε * (volume Ky).toReal) ≤ A * ε := by
      have : Cval * (4 * ε * (volume Ky).toReal) = (Cval * (4 * (volume Ky).toReal)) * ε := by ring
      rw [this]; nlinarith
    have h2 : A * ε ≤ (δ / (2 * K)) ^ 2 := by
      have := (le_div_iff₀' hA).mp (min_le_right (l / 24) ((δ / (2 * K)) ^ 2 / A))
      linarith
    exact h1.trans h2
  have hsqrt : Real.sqrt (Cval * (4 * ε * (volume Ky).toReal)) ≤ δ / (2 * K) :=
    (Real.sqrt_le_sqrt hsq).trans (by rw [Real.sqrt_sq (by positivity)])
  have hfinal : δ ≤ K * (δ / (2 * K)) := by
    have h1 : (1 + |E|) * ‖y₀‖ ≤ K := by dsimp [K]; linarith
    exact hbound.trans (mul_le_mul h1 hsqrt (Real.sqrt_nonneg _) hK.le)
  have hhalf : K * (δ / (2 * K)) = δ / 2 := by field_simp [hK.ne']
  linarith

/-- Cast equivalence `L2Section k S₁ ≃ₗᵢ[ℝ] L2Section k S₂` along a set equality `S₁ = S₂`. -/
def castL2Section {k : ℕ} {S₁ S₂ : Set (Euc k)} (h : S₁ = S₂) :
    L2Section k S₁ ≃ₗᵢ[ℝ] L2Section k S₂ :=
  h ▸ LinearIsometryEquiv.refl ℝ (L2Section k S₁)

/-- Continuous linear map of `castL2Section`. -/
def castL2SectionCLM {k : ℕ} {S₁ S₂ : Set (Euc k)} (h : S₁ = S₂) :
    L2Section k S₁ →L[ℝ] L2Section k S₂ :=
  (castL2Section h).toLinearIsometry.toContinuousLinearMap

lemma castL2Section_toL2Section {k : ℕ} {S₁ S₂ : Set (Euc k)} (h : S₁ = S₂)
    (f : TestFnPlane k S₁) :
    castL2Section h (toL2Section f) =
      toL2Section (⟨f.toFun, f.contDiff, f.hasCompactSupport, h ▸ f.tsupport_subset⟩ : TestFnPlane k S₂) := by
  subst h; rfl

lemma norm_linearIsometryEquiv_clm_le_one {A B : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    (e : A ≃ₗᵢ[ℝ] B) : ‖e.toLinearIsometry.toContinuousLinearMap‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp

/-- Symmetric transmission operator `T^{(0)} : L²(S_0) →L[ℝ] L²(S_0)` of `doubleLower l O`,
cast canonically to have both domain and codomain equal to `L2Section k (sectionAt O 0)`. -/
def symmDoubleOp {k : ℕ} (E l : ℝ) (hl : 0 < l) (O : Set (SlabPoint k)) :
    L2Section k (sectionAt O 0) →L[ℝ] L2Section k (sectionAt O 0) :=
  (castL2SectionCLM (sectionAt_doubleLower_top hl O)).comp
    ((transmissionOp k E l (doubleLower l O)).comp
      (castL2SectionCLM (sectionAt_doubleLower_zero hl O).symm))

lemma singularValue_symmDoubleOp {k : ℕ} (E l : ℝ) (hl : 0 < l) (O : Set (SlabPoint k)) (n : ℕ) :
    singularValue (symmDoubleOp E l hl O) n =
      singularValue (transmissionOp k E l (doubleLower l O)) n := by
  let e1 := castL2Section (sectionAt_doubleLower_top hl O)
  let e0 := castL2Section (sectionAt_doubleLower_zero hl O).symm
  have h1 : symmDoubleOp E l hl O =
      e1.toLinearIsometry.toContinuousLinearMap.comp
        ((transmissionOp k E l (doubleLower l O)).comp e0.toLinearIsometry.toContinuousLinearMap) := rfl
  have h2 : transmissionOp k E l (doubleLower l O) =
      e1.symm.toLinearIsometry.toContinuousLinearMap.comp
        ((symmDoubleOp E l hl O).comp e0.symm.toLinearIsometry.toContinuousLinearMap) := by
    apply ContinuousLinearMap.ext; intro x
    change transmissionOp k E l (doubleLower l O) x =
      e1.symm (e1 (transmissionOp k E l (doubleLower l O) (e0 (e0.symm x))))
    simp
  apply le_antisymm
  · rw [h1]
    calc singularValue (e1.toLinearIsometry.toContinuousLinearMap.comp
            ((transmissionOp k E l (doubleLower l O)).comp e0.toLinearIsometry.toContinuousLinearMap)) n
        ≤ ‖e1.toLinearIsometry.toContinuousLinearMap‖ *
            singularValue ((transmissionOp k E l (doubleLower l O)).comp e0.toLinearIsometry.toContinuousLinearMap) n :=
          singularValue_ideal_le _ _ _
      _ ≤ 1 * (singularValue (transmissionOp k E l (doubleLower l O)) n * ‖e0.toLinearIsometry.toContinuousLinearMap‖) :=
          mul_le_mul (norm_linearIsometryEquiv_clm_le_one e1) (singularValue_comp_right_le _ _ _)
            (singularValue_nonneg _ _) zero_le_one
      _ ≤ singularValue (transmissionOp k E l (doubleLower l O)) n := by
          have := norm_linearIsometryEquiv_clm_le_one e0
          nlinarith [singularValue_nonneg (transmissionOp k E l (doubleLower l O)) n]
  · rw [h2]
    calc singularValue (e1.symm.toLinearIsometry.toContinuousLinearMap.comp
            ((symmDoubleOp E l hl O).comp e0.symm.toLinearIsometry.toContinuousLinearMap)) n
        ≤ ‖e1.symm.toLinearIsometry.toContinuousLinearMap‖ *
            singularValue ((symmDoubleOp E l hl O).comp e0.symm.toLinearIsometry.toContinuousLinearMap) n :=
          singularValue_ideal_le _ _ _
      _ ≤ 1 * (singularValue (symmDoubleOp E l hl O) n * ‖e0.symm.toLinearIsometry.toContinuousLinearMap‖) :=
          mul_le_mul (norm_linearIsometryEquiv_clm_le_one e1.symm) (singularValue_comp_right_le _ _ _)
            (singularValue_nonneg _ _) zero_le_one
      _ ≤ singularValue (symmDoubleOp E l hl O) n := by
          have := norm_linearIsometryEquiv_clm_le_one e0.symm
          nlinarith [singularValue_nonneg (symmDoubleOp E l hl O) n]

/-- Isometric identification of `H10Space k a O₁ →L[ℝ] H10Space k a O₂` whenever
`slabInterior a O₁ ⊆ slabInterior a O₂`. -/
def embedInteriorH10 {k : ℕ} {a : ℝ} {O₁ O₂ : Set (SlabPoint k)}
    (h : slabInterior a O₁ ⊆ slabInterior a O₂) :
    H10Space k a O₁ →L[ℝ] H10Space k a O₂ :=
  let onTest : SlabTestFn k (slabInterior a O₁) →L[ℝ] H10Space k a O₂ :=
    LinearMap.mkContinuous
      { toFun := fun u => toH10 ⟨u.toFun, u.contDiff, u.hasCompactSupport, u.tsupport_subset.trans h⟩
        map_add' := fun u v => by
          have heq : (⟨(u + v).toFun, (u + v).contDiff, (u + v).hasCompactSupport,
              (u + v).tsupport_subset.trans h⟩ : SlabTestFn k (slabInterior a O₂)) =
              ⟨u.toFun, u.contDiff, u.hasCompactSupport, u.tsupport_subset.trans h⟩ +
              ⟨v.toFun, v.contDiff, v.hasCompactSupport, v.tsupport_subset.trans h⟩ := by ext; rfl
          rw [heq]; exact UniformSpace.Completion.coe_add _ _
        map_smul' := fun c u => by
          have heq : (⟨(c • u).toFun, (c • u).contDiff, (c • u).hasCompactSupport,
              (c • u).tsupport_subset.trans h⟩ : SlabTestFn k (slabInterior a O₂)) =
              c • ⟨u.toFun, u.contDiff, u.hasCompactSupport, u.tsupport_subset.trans h⟩ := by ext; rfl
          rw [heq]; exact UniformSpace.Completion.coe_smul c _ }
      1
      (fun u => by
        rw [one_mul]
        change ‖((⟨u.toFun, u.contDiff, u.hasCompactSupport, u.tsupport_subset.trans h⟩ :
          SlabTestFn k (slabInterior a O₂)) : H10Space k a O₂)‖ ≤ ‖u‖
        rw [UniformSpace.Completion.norm_coe]
        have hsq : ‖(⟨u.toFun, u.contDiff, u.hasCompactSupport, u.tsupport_subset.trans h⟩ :
            SlabTestFn k (slabInterior a O₂))‖ ^ 2 = ‖u‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]; rfl
        nlinarith [norm_nonneg (⟨u.toFun, u.contDiff, u.hasCompactSupport, u.tsupport_subset.trans h⟩ :
          SlabTestFn k (slabInterior a O₂)), norm_nonneg u])
  extendToCompletion onTest

lemma embedInteriorH10_toH10 {k : ℕ} {a : ℝ} {O₁ O₂ : Set (SlabPoint k)}
    (h : slabInterior a O₁ ⊆ slabInterior a O₂) (u : SlabTestFn k (slabInterior a O₁)) :
    embedInteriorH10 h (toH10 u) = toH10 ⟨u.toFun, u.contDiff, u.hasCompactSupport, u.tsupport_subset.trans h⟩ := by
  change UniformSpace.Completion.extension _ (u : H10Space k a O₁) = _
  rw [UniformSpace.Completion.extension_coe (ContinuousLinearMap.uniformContinuous _)]
  rfl

lemma energyForm_embedInteriorH10 {k : ℕ} {E a : ℝ} {O₁ O₂ : Set (SlabPoint k)}
    (h : slabInterior a O₁ ⊆ slabInterior a O₂) (u v : H10Space k a O₁) :
    energyForm k E a O₂ (embedInteriorH10 h u) (embedInteriorH10 h v) = energyForm k E a O₁ u v := by
  induction u, v using UniformSpace.Completion.induction_on₂ with
  | hp =>
    exact isClosed_eq
      ((energyForm k E a O₂).continuous₂.comp
        (((embedInteriorH10 h).continuous.comp continuous_fst).prodMk
          ((embedInteriorH10 h).continuous.comp continuous_snd)))
      (energyForm k E a O₁).continuous₂
  | ih x y =>
    change energyForm k E a O₂ (embedInteriorH10 h (toH10 x)) (embedInteriorH10 h (toH10 y)) =
      energyForm k E a O₁ (toH10 x) (toH10 y)
    rw [embedInteriorH10_toH10, embedInteriorH10_toH10, SobolevSlab.energyForm_toH10,
      SobolevSlab.energyForm_toH10]

private lemma slabForm_eq_zero_of_disjoint_tsupport {k : ℕ} (E : ℝ) (f g : SlabPoint k → ℝ)
    (hdisj : ∀ p : SlabPoint k, p ∉ tsupport f ∨ p ∉ tsupport g) :
    slabForm E f g = 0 := by
  unfold slabForm
  refine integral_eq_zero_of_ae (Eventually.of_forall fun p => ?_)
  rcases hdisj p with hf | hg
  · have hev : f =ᶠ[𝓝 p] fun _ => (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp hf
    have hfd : fderiv ℝ f p = 0 := by rw [hev.fderiv_eq, fderiv_const_apply]
    simp [gradInner, pdT, pdY, hev.eq_of_nhds, hfd]
  · have hev : g =ᶠ[𝓝 p] fun _ => (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp hg
    have hfd : fderiv ℝ g p = 0 := by rw [hev.fderiv_eq, fderiv_const_apply]
    simp [gradInner, pdT, pdY, hev.eq_of_nhds, hfd]

private lemma finset_prod_le_prod_loc {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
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
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

/-- **Factorization of the symmetric double operator**:
there exists a bounded linear map `Y₀ : L²(S_0) →L[ℝ] EnergyH10 (doubleLower l O)` such that:
1. `Y₀^* Y₀ = symmDoubleOp E l hl O`,
2. for every `f : TestFnPlane k (sectionAt O 0)` and lifting `η₀` of `f` supported in `{|t| < l/6}`,
   `Y₀ (toL2Section f) = ⟨u₀ - embedHalfCLM v₀⟩`! -/
theorem exists_symmDouble_factor {k : ℕ} (hk : 1 ≤ k) {E l : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) {O : Set (SlabPoint k)} (hO : IsBoundedOpenSlab k l O) :
    ∃ Y₀ : L2Section k (sectionAt O 0) →L[ℝ] EnergyH10 k E l hl hE (doubleLower l O),
      Y₀.adjoint.comp Y₀ = symmDoubleOp E l hl O ∧
      ∀ (f : TestFnPlane k (sectionAt O 0)) (η₀ : SlabTestFn k (doubleLower l O)),
        IsEndLifting k l (doubleLower l O) 0 f.toFun η₀.toFun →
        (∀ p ∈ tsupport η₀.toFun, |p.1| < l / 6) →
        Y₀ (toL2Section f) =
          ⟨SobolevTrace.dirichletCorrOf hl hE η₀ -
            embedHalfCLM hl (doubleLower l O) (SobolevTrace.dirichletCorrOf (half_pos hl) (energy_lt_half hl hE) η₀)⟩ := by
  set Os := doubleLower l O
  have hOs : IsBoundedOpenSlab k l Os := isBoundedOpenSlab_doubleLower hl hO
  have hOs_sym : reflectSlab l Os = Os := reflectSlab_doubleLower l O
  have hOs_sub : reflectSlab l Os ⊆ Os := hOs_sym.le
  have hS0_open : IsOpen (sectionAt O 0) := (sectionAt_isOpen_and_finite hO ⟨le_rfl, hl.le⟩).1
  have hS0_eq : sectionAt Os 0 = sectionAt O 0 := sectionAt_doubleLower_zero hl O
  have hSl_eq : sectionAt Os l = sectionAt O 0 := sectionAt_doubleLower_top hl O
  let Tsym := symmDoubleOp E l hl O
  -- Self-reflection CLM on H10Space k l Os with zero casts!
  let R_Os : H10Space k l Os →L[ℝ] H10Space k l Os :=
    (embedH10CLM hOs_sub).comp (LiftingAndSymmetry.reflectH10CLM l Os)
  have hR_toH10 : ∀ φ : SlabTestFn k (slabInterior l Os),
      R_Os (toH10 φ) = toH10 (embedTestFn hOs_sub (SobolevTrace.reflectTestFn l Os φ)) := fun φ => by
    change embedH10CLM hOs_sub (LiftingAndSymmetry.reflectH10CLM l Os (toH10 φ)) = _
    rw [LiftingAndSymmetry.reflectH10CLM_toH10, embedH10CLM_toH10]
  have hR_energy : ∀ u v : H10Space k l Os, energyForm k E l Os (R_Os u) (R_Os v) = energyForm k E l Os u v := fun u v => by
    change energyForm k E l Os (embedH10CLM hOs_sub (LiftingAndSymmetry.reflectH10CLM l Os u))
      (embedH10CLM hOs_sub (LiftingAndSymmetry.reflectH10CLM l Os v)) = _
    rw [energyForm_embedH10CLM, LiftingAndSymmetry.energyForm_reflectH10]
  have hR_invol : ∀ u : H10Space k l Os, R_Os (R_Os u) = u := by
    intro u
    induction u using UniformSpace.Completion.induction_on with
    | hp => exact isClosed_eq (R_Os.continuous.comp R_Os.continuous) continuous_id
    | ih φ =>
      change R_Os (R_Os (toH10 φ)) = toH10 φ
      rw [hR_toH10, hR_toH10]
      congr 1; ext ⟨t, y⟩
      simp [embedTestFn, SobolevTrace.reflectTestFn]
  have hpair : ∀ (f g : TestFnPlane k (sectionAt O 0)) (ηf ηg : SlabTestFn k Os),
      IsEndLifting k l Os 0 f.toFun ηf.toFun →
      IsEndLifting k l Os 0 g.toFun ηg.toFun →
      (∀ p ∈ tsupport ηf.toFun, |p.1| < l / 6) →
      (∀ p ∈ tsupport ηg.toFun, |p.1| < l / 6) →
      energyForm k E l Os
        (SobolevTrace.dirichletCorrOf hl hE ηg -
          embedHalfCLM hl Os (SobolevTrace.dirichletCorrOf (half_pos hl) (energy_lt_half hl hE) ηg))
        (SobolevTrace.dirichletCorrOf hl hE ηf -
          embedHalfCLM hl Os (SobolevTrace.dirichletCorrOf (half_pos hl) (energy_lt_half hl hE) ηf)) =
      ⟪toL2Section g, Tsym (toL2Section f)⟫ := by
    intro f g ηf ηg hηf hηg hηf_s hηg_s
    set uf := SobolevTrace.dirichletCorrOf hl hE ηf
    set vf := SobolevTrace.dirichletCorrOf (half_pos hl) (energy_lt_half hl hE) ηf
    set ug := SobolevTrace.dirichletCorrOf hl hE ηg
    set vg := SobolevTrace.dirichletCorrOf (half_pos hl) (energy_lt_half hl hE) ηg
    set yf : H10Space k l Os := uf - embedHalfCLM hl Os vf
    set yg : H10Space k l Os := ug - embedHalfCLM hl Os vg
    -- Step 1: Show R_Os yg = yg
    have hyg_even : R_Os yg = yg := by
      have horth : ∀ φ : SlabTestFn k (slabInterior l Os),
          energyForm k E l Os (toH10 φ) (R_Os yg - yg) = 0 := by
        intro φ
        let φr : SlabTestFn k (slabInterior l Os) := embedTestFn hOs_sub (SobolevTrace.reflectTestFn l Os φ)
        have h1 : energyForm k E l Os (toH10 φ) (R_Os yg) = energyForm k E l Os (toH10 φr) yg := by
          rw [← hR_energy (toH10 φr) yg, ← hR_toH10 φ, hR_invol]
        rw [map_sub, h1]
        have h2 : energyForm k E l Os (toH10 φr) yg - energyForm k E l Os (toH10 φ) yg =
            energyForm k E l Os (toH10 (φr - φ)) yg := by
          have hsub : toH10 (φr - φ) = toH10 φr - toH10 φ := UniformSpace.Completion.coe_sub φr φ
          rw [hsub]
          have h3 : energyForm k E l Os (toH10 φr - toH10 φ) =
              energyForm k E l Os (toH10 φr) - energyForm k E l Os (toH10 φ) := map_sub _ _ _
          rw [h3]; rfl
        rw [h2]
        refine energyForm_vanish_mid_halfDiff hl hE ηg hηg_s (φr - φ) fun y => ?_
        change φ.toFun (l - l / 2, y) + -(φ.toFun (l / 2, y)) = 0
        rw [show l - l / 2 = l / 2 by ring]; ring
      have horth_all : ∀ x : H10Space k l Os, energyForm k E l Os x (R_Os yg - yg) = 0 := by
        intro x
        induction x using UniformSpace.Completion.induction_on with
        | hp => exact isClosed_eq (by fun_prop) continuous_const
        | ih φ => exact horth φ
      obtain ⟨c, hc, hcoer⟩ := SobolevSlab.energyForm_isCoercive (k := k) (O := Os) hl hE
      have h0 := horth_all (R_Os yg - yg)
      have hle := hcoer (R_Os yg - yg)
      rw [h0] at hle
      have hn : ‖R_Os yg - yg‖ = 0 := by
        by_contra hne
        have hpos : 0 < ‖R_Os yg - yg‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
        nlinarith [mul_pos hc hpos]
      exact sub_eq_zero.mp (norm_eq_zero.mp hn)
    -- Step 2: Replace yg by R_Os yg = R_Os ug - R_Os (embedHalf vg) and expand!
    rw [← hyg_even]
    have hyg_split : R_Os yg = R_Os ug - R_Os (embedHalfCLM hl Os vg) := map_sub R_Os _ _
    rw [hyg_split]
    let ηg_rev : SlabPoint k → ℝ := fun p => ηg.toFun (l - p.1, p.2)
    have hηg_rev : IsEndLifting k l Os l g.toFun ηg_rev := by
      have h1 := LiftingAndSymmetry.isEndLifting_reflect_zero hηg
      rwa [hOs_sym] at h1
    have hug_refl_corr : IsDirichletCorrection k E l Os ηg_rev (R_Os ug) := by
      intro v
      let vr : SlabTestFn k (slabInterior l (reflectSlab l Os)) :=
        embedTestFn hOs_sym.symm.le v
      have hv_eq : toH10 v = embedH10CLM hOs_sub (toH10 vr) := by
        rw [embedH10CLM_toH10]; congr 1
      change energyForm k E l Os (toH10 v) (embedH10CLM hOs_sub (LiftingAndSymmetry.reflectH10CLM l Os ug)) = _
      rw [hv_eq, energyForm_embedH10CLM]
      exact LiftingAndSymmetry.isDirichletCorrection_reflect ηg.contDiff
        (SobolevTrace.dirichletCorrOf_spec hl hE ηg) vr
    have hcross1 : energyForm k E l Os (R_Os ug) (embedHalfCLM hl Os vf) = 0 := by
      induction vf using UniformSpace.Completion.induction_on with
      | hp =>
        exact isClosed_eq ((energyForm k E l Os (R_Os ug)).continuous.comp (embedHalfCLM hl Os).continuous)
          continuous_const
      | ih w =>
        change energyForm k E l Os (R_Os ug) (embedHalfCLM hl Os (toH10 w)) = 0
        rw [embedHalfCLM_toH10, SobolevSlab.energyForm_symm, hug_refl_corr (embedHalfTest hl Os w)]
        rw [slabForm_eq_zero_of_disjoint_tsupport E _ _ fun p => ?_, neg_zero]
        by_cases hp : p.1 < l / 2
        · refine Or.inr fun hmem => ?_
          have hpre : (l - p.1, p.2) ∈ tsupport ηg.toFun := by
            have hsub : Function.support ηg_rev ⊆ (fun q : SlabPoint k => (l - q.1, q.2)) ⁻¹' Function.support ηg.toFun := fun _ h => h
            exact closure_minimal (hsub.trans (preimage_mono subset_closure))
              ((isClosed_tsupport ηg.toFun).preimage ((continuous_const.sub continuous_fst).prodMk continuous_snd)) hmem
          linarith [(abs_lt.mp (hηg_s _ hpre)).2]
        · push Not at hp
          exact Or.inl fun h => by linarith [(w.tsupport_subset h).2.1.2]
    have hcross2 : energyForm k E l Os (R_Os (embedHalfCLM hl Os vg)) uf = 0 := by
      induction vg using UniformSpace.Completion.induction_on with
      | hp =>
        exact isClosed_eq
          ((energyForm k E l Os).continuous₂.comp
            ((R_Os.continuous.comp (embedHalfCLM hl Os).continuous).prodMk continuous_const))
          continuous_const
      | ih w =>
        let wr : SlabTestFn k (slabInterior l Os) :=
          embedTestFn hOs_sub (SobolevTrace.reflectTestFn l Os (embedHalfTest hl Os w))
        change energyForm k E l Os (R_Os (embedHalfCLM hl Os (toH10 w))) uf = 0
        rw [embedHalfCLM_toH10, hR_toH10, SobolevTrace.dirichletCorrOf_spec hl hE ηf wr]
        rw [slabForm_eq_zero_of_disjoint_tsupport E _ _ fun p => ?_, neg_zero]
        by_cases hp : p.1 < l / 2
        · refine Or.inl fun hmem => ?_
          have hpre : (l - p.1, p.2) ∈ tsupport w.toFun := by
            have hsub : Function.support wr.toFun ⊆ (fun q : SlabPoint k => (l - q.1, q.2)) ⁻¹' Function.support w.toFun := fun _ h => h
            exact closure_minimal (hsub.trans (preimage_mono subset_closure))
              ((isClosed_tsupport w.toFun).preimage ((continuous_const.sub continuous_fst).prodMk continuous_snd)) hmem
          linarith [(w.tsupport_subset hpre).2.1.2]
        · push Not at hp
          exact Or.inr fun h => by linarith [(abs_lt.mp (hηf_s p h)).2]
    have hcross3 : energyForm k E l Os (R_Os (embedHalfCLM hl Os vg)) (embedHalfCLM hl Os vf) = 0 := by
      induction vg, vf using UniformSpace.Completion.induction_on₂ with
      | hp =>
        exact isClosed_eq
          ((energyForm k E l Os).continuous₂.comp
            (((R_Os.continuous.comp (embedHalfCLM hl Os).continuous).comp continuous_fst).prodMk
              ((embedHalfCLM hl Os).continuous.comp continuous_snd)))
          continuous_const
      | ih w1 w2 =>
        let wr1 : SlabTestFn k (slabInterior l Os) :=
          embedTestFn hOs_sub (SobolevTrace.reflectTestFn l Os (embedHalfTest hl Os w1))
        change energyForm k E l Os (R_Os (embedHalfCLM hl Os (toH10 w1))) (embedHalfCLM hl Os (toH10 w2)) = 0
        rw [embedHalfCLM_toH10, embedHalfCLM_toH10, hR_toH10, SobolevSlab.energyForm_toH10]
        refine slabForm_eq_zero_of_disjoint_tsupport E _ _ fun p => ?_
        by_cases hp : p.1 < l / 2
        · refine Or.inl fun hmem => ?_
          have hpre : (l - p.1, p.2) ∈ tsupport w1.toFun := by
            have hsub : Function.support wr1.toFun ⊆ (fun q : SlabPoint k => (l - q.1, q.2)) ⁻¹' Function.support w1.toFun := fun _ h => h
            exact closure_minimal (hsub.trans (preimage_mono subset_closure))
              ((isClosed_tsupport w1.toFun).preimage ((continuous_const.sub continuous_fst).prodMk continuous_snd)) hmem
          linarith [(w1.tsupport_subset hpre).2.1.2]
        · push Not at hp
          exact Or.inr fun h => by linarith [(w2.tsupport_subset h).2.1.2]
    have hexp : energyForm k E l Os (R_Os ug - R_Os (embedHalfCLM hl Os vg)) (uf - embedHalfCLM hl Os vf) =
        energyForm k E l Os (R_Os ug) uf := by
      have h1 : energyForm k E l Os (R_Os ug - R_Os (embedHalfCLM hl Os vg)) =
          energyForm k E l Os (R_Os ug) - energyForm k E l Os (R_Os (embedHalfCLM hl Os vg)) := map_sub _ _ _
      rw [h1]
      change energyForm k E l Os (R_Os ug) (uf - embedHalfCLM hl Os vf) -
          energyForm k E l Os (R_Os (embedHalfCLM hl Os vg)) (uf - embedHalfCLM hl Os vf) = _
      rw [map_sub, map_sub, hcross1, hcross2, hcross3]; ring
    rw [hexp]
    let fOs : TestFnPlane k (sectionAt Os 0) :=
      ⟨f.toFun, f.contDiff, f.hasCompactSupport, hS0_eq.symm ▸ f.tsupport_subset⟩
    let gOs : TestFnPlane k (sectionAt Os l) :=
      ⟨g.toFun, g.contDiff, g.hasCompactSupport, hSl_eq.symm ▸ g.tsupport_subset⟩
    have hT := transmissionOp_spec hk hl hE hOs fOs gOs ηf.toFun ηg_rev uf (R_Os ug)
      hηf hηg_rev (SobolevTrace.dirichletCorrOf_spec hl hE ηf) hug_refl_corr
    rw [← hT]
    change ⟪toL2Section gOs, transmissionOp k E l Os (toL2Section fOs)⟫ =
      ⟪toL2Section g, castL2SectionCLM hSl_eq
        (transmissionOp k E l Os (castL2SectionCLM hS0_eq.symm (toL2Section f)))⟫
    rw [show castL2SectionCLM hS0_eq.symm (toL2Section f) = toL2Section fOs from
        castL2Section_toL2Section hS0_eq.symm f]
    have hg_cast : toL2Section g = castL2Section hSl_eq (toL2Section gOs) := by
      rw [castL2Section_toL2Section]
    conv_rhs => rw [hg_cast]
    exact ((castL2Section hSl_eq).inner_map_map (toL2Section gOs) _).symm
  -- Step 3: Build Y₀ on the dense submodule of smooth compactly supported functions in L²(S_0)
  have hlift_ex : ∀ f : TestFnPlane k (sectionAt O 0),
      ∃ η : SlabTestFn k Os, IsEndLifting k l Os 0 f.toFun η.toFun ∧ ∀ p ∈ tsupport η.toFun, |p.1| < l / 6 := by
    intro f
    let fOs : TestFnPlane k (sectionAt Os 0) :=
      ⟨f.toFun, f.contDiff, f.hasCompactSupport, hS0_eq.symm ▸ f.tsupport_subset⟩
    obtain ⟨η, hη⟩ := SobolevTrace.exists_endLifting (half_pos hl) (Or.inl rfl) hOs.1 fOs
    refine ⟨⟨η, hη.1, hη.2.1, hη.2.2.1⟩, ⟨hη.1, hη.2.1, hη.2.2.1, hη.2.2.2.1, ?_, ?_⟩, ?_⟩
    · intro y
      by_contra hne
      have hne' : η (l, y) ≠ 0 := by simpa using hne
      have hdist := hη.2.2.2.2.2 (l, y) (subset_tsupport η hne')
      rw [sub_zero, abs_of_pos hl] at hdist; linarith
    · intro p hp
      have hdist := hη.2.2.2.2.2 p hp
      rw [sub_zero] at hdist ⊢; linarith
    · intro p hp
      have hdist := hη.2.2.2.2.2 p hp
      rw [sub_zero] at hdist; linarith
  let rawY : TestFnPlane k (sectionAt O 0) → EnergyH10 k E l hl hE Os := fun f =>
    let η := Classical.choose (hlift_ex f)
    ⟨SobolevTrace.dirichletCorrOf hl hE η -
      embedHalfCLM hl Os (SobolevTrace.dirichletCorrOf (half_pos hl) (energy_lt_half hl hE) η)⟩
  have hrawY_inner : ∀ f g : TestFnPlane k (sectionAt O 0),
      ⟪rawY g, rawY f⟫ = ⟪toL2Section g, Tsym (toL2Section f)⟫ := fun f g =>
    hpair f g _ _ (Classical.choose_spec (hlift_ex f)).1 (Classical.choose_spec (hlift_ex g)).1
      (Classical.choose_spec (hlift_ex f)).2 (Classical.choose_spec (hlift_ex g)).2
  have hrawY_indep : ∀ (f : TestFnPlane k (sectionAt O 0)) (η : SlabTestFn k Os),
      IsEndLifting k l Os 0 f.toFun η.toFun →
      (∀ p ∈ tsupport η.toFun, |p.1| < l / 6) →
      rawY f = ⟨SobolevTrace.dirichletCorrOf hl hE η -
        embedHalfCLM hl Os (SobolevTrace.dirichletCorrOf (half_pos hl) (energy_lt_half hl hE) η)⟩ := by
    intro f η hη hηs
    let w : EnergyH10 k E l hl hE Os := ⟨SobolevTrace.dirichletCorrOf hl hE η -
      embedHalfCLM hl Os (SobolevTrace.dirichletCorrOf (half_pos hl) (energy_lt_half hl hE) η)⟩
    have hsq : ‖rawY f - w‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right]
      have h1 : ⟪rawY f, rawY f⟫ = ⟪toL2Section f, Tsym (toL2Section f)⟫ := hrawY_inner f f
      have h2 : ⟪rawY f, w⟫ = ⟪toL2Section f, Tsym (toL2Section f)⟫ :=
        hpair f f η _ hη (Classical.choose_spec (hlift_ex f)).1 hηs (Classical.choose_spec (hlift_ex f)).2
      have h3 : ⟪w, rawY f⟫ = ⟪toL2Section f, Tsym (toL2Section f)⟫ :=
        hpair f f _ η (Classical.choose_spec (hlift_ex f)).1 hη (Classical.choose_spec (hlift_ex f)).2 hηs
      have h4 : ⟪w, w⟫ = ⟪toL2Section f, Tsym (toL2Section f)⟫ := hpair f f η η hη hη hηs hηs
      linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (rawY f - w)]))
  have hrawY_norm : ∀ f : TestFnPlane k (sectionAt O 0),
      ‖rawY f‖ ≤ Real.sqrt ‖Tsym‖ * ‖toL2Section f‖ := fun f => by
    have hsq : ‖rawY f‖ ^ 2 ≤ (Real.sqrt ‖Tsym‖ * ‖toL2Section f‖) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, hrawY_inner f f, mul_pow, Real.sq_sqrt (norm_nonneg Tsym)]
      calc ⟪toL2Section f, Tsym (toL2Section f)⟫
          ≤ ‖toL2Section f‖ * ‖Tsym (toL2Section f)‖ := real_inner_le_norm _ _
        _ ≤ ‖toL2Section f‖ * (‖Tsym‖ * ‖toL2Section f‖) :=
            mul_le_mul_of_nonneg_left (Tsym.le_opNorm _) (norm_nonneg _)
        _ = ‖Tsym‖ * ‖toL2Section f‖ ^ 2 := by ring
    nlinarith [norm_nonneg (rawY f), mul_nonneg (Real.sqrt_nonneg ‖Tsym‖) (norm_nonneg (toL2Section f))]
  have htoL2_add : ∀ f₁ f₂ : TestFnPlane k (sectionAt O 0),
      toL2Section (testFnAdd f₁ f₂) = toL2Section f₁ + toL2Section f₂ := fun f₁ f₂ => by
    apply Subtype.ext; apply Lp.ext
    filter_upwards [toL2Section_coeFn (testFnAdd f₁ f₂),
      Lp.coeFn_add (toL2Section f₁ : L2Plane k) (toL2Section f₂ : L2Plane k),
      toL2Section_coeFn f₁, toL2Section_coeFn f₂] with y h1 h2 h3 h4
    change ((toL2Section (testFnAdd f₁ f₂) : L2Plane k) : Euc k → ℝ) y =
      (((toL2Section f₁ : L2Plane k) + (toL2Section f₂ : L2Plane k) : L2Plane k) : Euc k → ℝ) y
    rw [h1, h2, Pi.add_apply, h3, h4]; rfl
  have htoL2_smul : ∀ (c : ℝ) (f : TestFnPlane k (sectionAt O 0)),
      toL2Section (testFnSmul c f) = c • toL2Section f := fun c f => by
    apply Subtype.ext; apply Lp.ext
    filter_upwards [toL2Section_coeFn (testFnSmul c f),
      Lp.coeFn_smul c (toL2Section f : L2Plane k), toL2Section_coeFn f] with y h1 h2 h3
    change ((toL2Section (testFnSmul c f) : L2Plane k) : Euc k → ℝ) y =
      ((c • (toL2Section f : L2Plane k) : L2Plane k) : Euc k → ℝ) y
    rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3]; rfl
  have hrawY_add : ∀ f₁ f₂ : TestFnPlane k (sectionAt O 0),
      rawY (testFnAdd f₁ f₂) = rawY f₁ + rawY f₂ := fun f₁ f₂ => by
    have hsq : ‖rawY (testFnAdd f₁ f₂) - (rawY f₁ + rawY f₂)‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
        hrawY_inner, htoL2_add, map_add]
      ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (rawY (testFnAdd f₁ f₂) - (rawY f₁ + rawY f₂))]))
  have hrawY_smul : ∀ (c : ℝ) (f : TestFnPlane k (sectionAt O 0)),
      rawY (testFnSmul c f) = c • rawY f := fun c f => by
    have hsq : ‖rawY (testFnSmul c f) - c • rawY f‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
        hrawY_inner, htoL2_smul, map_smul, l2Section_inner_smul_left, l2Section_inner_smul_right]
      ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (rawY (testFnSmul c f) - c • rawY f)]))
  -- Direct Cauchy extension from dense TestFnPlane k (sectionAt O 0) to L2Section k (sectionAt O 0)
  have hrawY_lip : ∀ f₁ f₂ : TestFnPlane k (sectionAt O 0),
      ‖rawY f₁ - rawY f₂‖ ≤ Real.sqrt ‖Tsym‖ * ‖toL2Section f₁ - toL2Section f₂‖ := fun f₁ f₂ => by
    let df := testFnAdd f₁ (testFnSmul (-1) f₂)
    have hdf_L2 : toL2Section df = toL2Section f₁ - toL2Section f₂ := by
      dsimp [df]; rw [htoL2_add, htoL2_smul]; module
    have hdf_Y : rawY df = rawY f₁ - rawY f₂ := by
      dsimp [df]; rw [hrawY_add, hrawY_smul]; module
    rw [← hdf_L2, ← hdf_Y]; exact hrawY_norm df
  have hex_lim : ∀ x : L2Section k (sectionAt O 0),
      ∃ y : EnergyH10 k E l hl hE Os,
        ∀ fn : ℕ → TestFnPlane k (sectionAt O 0),
          Tendsto (fun n => toL2Section (fn n)) atTop (nhds x) →
          Tendsto (fun n => rawY (fn n)) atTop (nhds y) := by
    intro x
    choose gn _ hgn using fun n : ℕ =>
      exists_testFnPlane_approx hS0_open x (ε := 1 / ((n : ℝ) + 1)) (by positivity)
    have hgn_t : Tendsto (fun n => toL2Section (gn n)) atTop (nhds x) := by
      rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      refine ⟨N, fun n hn => ?_⟩; rw [dist_eq_norm]
      exact (hgn n).trans (by
        have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
        have h2 : 1 / ε < (N : ℝ) + 1 := lt_trans hN (by linarith)
        exact h1.trans_lt ((div_lt_iff₀ (by positivity)).mpr (by have := (div_lt_iff₀ hε).mp h2; linarith)))
    have hcauchy : CauchySeq (fun n => rawY (gn n)) := by
      rw [Metric.cauchySeq_iff]; intro ε hε
      set M := Real.sqrt ‖Tsym‖ + 1
      have hM : 0 < M := by positivity
      have hc := Metric.cauchySeq_iff.mp hgn_t.cauchySeq (ε / M) (div_pos hε hM)
      obtain ⟨N, hN⟩ := hc
      refine ⟨N, fun m hm n hn => ?_⟩
      rw [dist_eq_norm]
      have h1 := hrawY_lip (gn m) (gn n)
      have h2 : ‖toL2Section (gn m) - toL2Section (gn n)‖ < ε / M := by simpa [dist_eq_norm] using hN m hm n hn
      calc ‖rawY (gn m) - rawY (gn n)‖ ≤ Real.sqrt ‖Tsym‖ * ‖toL2Section (gn m) - toL2Section (gn n)‖ := h1
        _ ≤ M * ‖toL2Section (gn m) - toL2Section (gn n)‖ := by nlinarith [norm_nonneg (toL2Section (gn m) - toL2Section (gn n))]
        _ < M * (ε / M) := mul_lt_mul_of_pos_left h2 hM
        _ = ε := mul_div_cancel₀ ε hM.ne'
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcauchy
    refine ⟨y, fun fn hfn => ?_⟩
    have hdiff : Tendsto (fun n => rawY (fn n) - rawY (gn n)) atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hsub : Tendsto (fun n => Real.sqrt ‖Tsym‖ * ‖toL2Section (fn n) - toL2Section (gn n)‖) atTop (nhds 0) := by
        simpa [sub_self] using tendsto_const_nhds.mul (hfn.sub hgn_t).norm
      exact squeeze_zero (fun _ => norm_nonneg _) (fun n => hrawY_lip (fn n) (gn n)) hsub
    simpa using hdiff.add hy
  let Y₀_fun : L2Section k (sectionAt O 0) → EnergyH10 k E l hl hE Os :=
    fun x => Classical.choose (hex_lim x)
  have hY₀_lim : ∀ (x : L2Section k (sectionAt O 0)) (fn : ℕ → TestFnPlane k (sectionAt O 0)),
      Tendsto (fun n => toL2Section (fn n)) atTop (nhds x) →
      Tendsto (fun n => rawY (fn n)) atTop (nhds (Y₀_fun x)) :=
    fun x => Classical.choose_spec (hex_lim x)
  have hY₀_test_fun : ∀ f : TestFnPlane k (sectionAt O 0), Y₀_fun (toL2Section f) = rawY f := fun f =>
    tendsto_nhds_unique (hY₀_lim (toL2Section f) (fun _ => f) tendsto_const_nhds) tendsto_const_nhds
  have hex_seq : ∀ x : L2Section k (sectionAt O 0),
      ∃ fn : ℕ → TestFnPlane k (sectionAt O 0), Tendsto (fun n => toL2Section (fn n)) atTop (nhds x) := by
    intro x
    choose fn _ hfn using fun n : ℕ =>
      exists_testFnPlane_approx hS0_open x (ε := 1 / ((n : ℝ) + 1)) (by positivity)
    refine ⟨fn, ?_⟩
    rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun n hn => ?_⟩; rw [dist_eq_norm]
    exact (hfn n).trans (by
      have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
      have h2 : 1 / ε < (N : ℝ) + 1 := lt_trans hN (by linarith)
      exact h1.trans_lt ((div_lt_iff₀ (by positivity)).mpr (by have := (div_lt_iff₀ hε).mp h2; linarith)))
  let Y₀ : L2Section k (sectionAt O 0) →L[ℝ] EnergyH10 k E l hl hE Os :=
    LinearMap.mkContinuous
      { toFun := Y₀_fun
        map_add' := fun x₁ x₂ => by
          obtain ⟨f1, hf1⟩ := hex_seq x₁
          obtain ⟨f2, hf2⟩ := hex_seq x₂
          have h12 : Tendsto (fun n => toL2Section (testFnAdd (f1 n) (f2 n))) atTop (nhds (x₁ + x₂)) :=
            (hf1.add hf2).congr fun n => (htoL2_add (f1 n) (f2 n)).symm
          have hL := hY₀_lim (x₁ + x₂) (fun n => testFnAdd (f1 n) (f2 n)) h12
          have hR := ((hY₀_lim x₁ f1 hf1).add (hY₀_lim x₂ f2 hf2)).congr fun n => (hrawY_add (f1 n) (f2 n)).symm
          exact tendsto_nhds_unique hL hR
        map_smul' := fun c x => by
          obtain ⟨fn, hfn⟩ := hex_seq x
          have hcx : Tendsto (fun n => toL2Section (testFnSmul c (fn n))) atTop (nhds (c • x)) :=
            (hfn.const_smul c).congr fun n => (htoL2_smul c (fn n)).symm
          have hL := hY₀_lim (c • x) (fun n => testFnSmul c (fn n)) hcx
          have hR := ((hY₀_lim x fn hfn).const_smul c).congr fun n => (hrawY_smul c (fn n)).symm
          exact tendsto_nhds_unique hL hR }
      (Real.sqrt ‖Tsym‖)
      (fun x => by
        obtain ⟨fn, hfn⟩ := hex_seq x
        exact le_of_tendsto_of_tendsto (hY₀_lim x fn hfn).norm
          (tendsto_const_nhds.mul hfn.norm) (Eventually.of_forall fun n => hrawY_norm (fn n)))
  have hY₀_test : ∀ f : TestFnPlane k (sectionAt O 0), Y₀ (toL2Section f) = rawY f := hY₀_test_fun
  refine ⟨Y₀, ?_, fun f η hη hηs => (hY₀_test f).trans (hrawY_indep f η hη hηs)⟩
  refine clm_ext_on_testFnPlane hS0_open fun f => ?_
  apply ext_inner_left ℝ
  intro y
  by_contra hne
  set diff := |⟪y, (Y₀.adjoint.comp Y₀) (toL2Section f)⟫ - ⟪y, Tsym (toL2Section f)⟫|
  have hdiff : 0 < diff := abs_pos.mpr (sub_ne_zero.mpr hne)
  set K := ‖(Y₀.adjoint.comp Y₀) (toL2Section f) - Tsym (toL2Section f)‖ + 1
  have hK : 0 < K := by positivity
  obtain ⟨g, _, hg⟩ := exists_testFnPlane_approx hS0_open y (ε := diff / (2 * K)) (by positivity)
  have hg_eq : ⟪toL2Section g, (Y₀.adjoint.comp Y₀) (toL2Section f)⟫ =
      ⟪toL2Section g, Tsym (toL2Section f)⟫ := by
    change ⟪toL2Section g, Y₀.adjoint (Y₀ (toL2Section f))⟫ = _
    rw [ContinuousLinearMap.adjoint_inner_right, hY₀_test f, hY₀_test g, hrawY_inner f g]
  have hle : diff ≤ ‖toL2Section g - y‖ * ‖(Y₀.adjoint.comp Y₀) (toL2Section f) - Tsym (toL2Section f)‖ := by
    have h1 : ⟪y, (Y₀.adjoint.comp Y₀) (toL2Section f)⟫ - ⟪y, Tsym (toL2Section f)⟫ =
        -⟪toL2Section g - y, (Y₀.adjoint.comp Y₀) (toL2Section f) - Tsym (toL2Section f)⟫ := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, hg_eq]; ring
    show |⟪y, (Y₀.adjoint.comp Y₀) (toL2Section f)⟫ - ⟪y, Tsym (toL2Section f)⟫| ≤ _
    rw [h1, abs_neg]; exact abs_real_inner_le_norm _ _
  have hlt : ‖toL2Section g - y‖ * ‖(Y₀.adjoint.comp Y₀) (toL2Section f) - Tsym (toL2Section f)‖ < diff / 2 := by
    calc ‖toL2Section g - y‖ * ‖(Y₀.adjoint.comp Y₀) (toL2Section f) - Tsym (toL2Section f)‖
        ≤ ‖toL2Section g - y‖ * K := mul_le_mul_of_nonneg_left (by dsimp [K]; linarith) (norm_nonneg _)
      _ < (diff / (2 * K)) * K := mul_lt_mul_of_pos_right hg hK
      _ = diff / 2 := by field_simp [hK.ne']
  linarith

/-- Standalone adjoint identity: `√2 • J₀^* (Y₀ f) = ⟨u₀ - embedHalf v₀⟩` in `EnergyH10 O`. -/
private lemma J0CLM_adjoint_symmDouble {k : ℕ} {E l : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) {O : Set (SlabPoint k)} (hO : IsBoundedOpenSlab k l O)
    (Y₀ : L2Section k (sectionAt O 0) →L[ℝ] EnergyH10 k E l hl hE (doubleLower l O))
    (hY₀_val : ∀ (f : TestFnPlane k (sectionAt O 0)) (η₀ : SlabTestFn k (doubleLower l O)),
      IsEndLifting k l (doubleLower l O) 0 f.toFun η₀.toFun →
      (∀ p ∈ tsupport η₀.toFun, |p.1| < l / 6) →
      Y₀ (toL2Section f) =
        ⟨SobolevTrace.dirichletCorrOf hl hE η₀ -
          embedHalfCLM hl (doubleLower l O) (SobolevTrace.dirichletCorrOf (half_pos hl) (energy_lt_half hl hE) η₀)⟩)
    (f : TestFnPlane k (sectionAt O 0)) (η₀ : SlabTestFn k O)
    (hη₀ : IsEndLifting k l O 0 f.toFun η₀.toFun) (hη₀_s : ∀ p ∈ tsupport η₀.toFun, |p.1| < l / 6) :
    Real.sqrt 2 • (J0CLM hl hE hO.1).adjoint (Y₀ (toL2Section f)) =
      ⟨SobolevTrace.dirichletCorrOf hl hE η₀ -
        embedHalfCLM hl O (SobolevTrace.dirichletCorrOf (half_pos hl) (energy_lt_half hl hE) η₀)⟩ := by
  have hη₀_dl_supp : tsupport η₀.toFun ⊆ doubleLower l O := fun p hp => by
    have hlt : p.1 < l / 2 := by linarith [(abs_lt.mp (hη₀_s p hp)).2]
    change (min p.1 (l - p.1), p.2) ∈ O
    rw [min_eq_left (by linarith)]
    exact η₀.tsupport_subset hp
  let η₀_dl : SlabTestFn k (doubleLower l O) :=
    ⟨η₀.toFun, η₀.contDiff, η₀.hasCompactSupport, hη₀_dl_supp⟩
  have hη₀_dl : IsEndLifting k l (doubleLower l O) 0 f.toFun η₀_dl.toFun :=
    ⟨hη₀.1, hη₀.2.1, hη₀_dl_supp, hη₀.2.2.2.1, hη₀.2.2.2.2.1, hη₀.2.2.2.2.2⟩
  have hY₀f := hY₀_val f η₀_dl hη₀_dl hη₀_s
  set u₀ := SobolevTrace.dirichletCorrOf hl hE η₀
  set v₀ := SobolevTrace.dirichletCorrOf (half_pos hl) (energy_lt_half hl hE) η₀
  set u₀_dl := SobolevTrace.dirichletCorrOf hl hE η₀_dl
  set v₀_dl := SobolevTrace.dirichletCorrOf (half_pos hl) (energy_lt_half hl hE) η₀_dl
  have hhalf_sub1 : slabInterior (l / 2) O ⊆ slabInterior (l / 2) (doubleLower l O) := by
    rintro ⟨t, y⟩ ⟨h1, ⟨ht1, ht2⟩, _⟩
    refine ⟨?_, ⟨ht1, ht2⟩, Set.mem_univ _⟩
    change (min t (l - t), y) ∈ O
    rw [min_eq_left (by linarith)]; exact h1
  have hhalf_sub2 : slabInterior (l / 2) (doubleLower l O) ⊆ slabInterior (l / 2) O := by
    rintro ⟨t, y⟩ ⟨h1, ⟨ht1, ht2⟩, _⟩
    refine ⟨?_, ⟨ht1, ht2⟩, Set.mem_univ _⟩
    have h1' : (min t (l - t), y) ∈ O := h1
    rwa [min_eq_left (by linarith)] at h1'
  have hv0_match : v₀_dl = embedInteriorH10 hhalf_sub1 v₀ := by
    symm
    refine SobolevTrace.dirichletCorrOf_eq (half_pos hl) (energy_lt_half hl hE) ?_
    intro t_dl
    let t : SlabTestFn k (slabInterior (l / 2) O) :=
      ⟨t_dl.toFun, t_dl.contDiff, t_dl.hasCompactSupport, t_dl.tsupport_subset.trans hhalf_sub2⟩
    have ht_eq : toH10 t_dl = embedInteriorH10 hhalf_sub1 (toH10 t) := by
      rw [embedInteriorH10_toH10]
    rw [ht_eq, energyForm_embedInteriorH10]
    exact SobolevTrace.dirichletCorrOf_spec (half_pos hl) (energy_lt_half hl hE) η₀ t
  apply ext_inner_left ℝ
  rintro ⟨x⟩
  induction x using UniformSpace.Completion.induction_on with
  | hp =>
    have hc : Continuous (fun v : H10Space k l O => (⟨v⟩ : EnergyH10 k E l hl hE O)) :=
      (toEnergyCLM k E l hl hE O).continuous
    exact isClosed_eq (hc.inner continuous_const) (hc.inner continuous_const)
  | ih ψ =>
    change ⟪(⟨toH10 ψ⟩ : EnergyH10 k E l hl hE O), Real.sqrt 2 • (J0CLM hl hE hO.1).adjoint (Y₀ (toL2Section f))⟫ =
      ⟪(⟨toH10 ψ⟩ : EnergyH10 k E l hl hE O), ⟨u₀ - embedHalfCLM hl O v₀⟩⟫
    rw [real_inner_smul_right, ContinuousLinearMap.adjoint_inner_right]
    have hJ0ψ : Real.sqrt 2 • J0CLM hl hE hO.1 ⟨toH10 ψ⟩ = ⟨evenReflect0H10 hl hO.1 (toH10 ψ)⟩ := by
      change Real.sqrt 2 • ((1 / Real.sqrt 2 : ℝ) • (⟨evenReflect0H10 hl hO.1 (toH10 ψ)⟩ :
        EnergyH10 k E l hl hE (doubleLower l O))) = _
      rw [smul_smul, mul_one_div_cancel (Real.sqrt_pos.mpr zero_lt_two).ne', one_smul]
    rw [← real_inner_smul_left, hJ0ψ, hY₀f, energyH10_inner_eq, energyH10_inner_eq,
      evenReflect0H10_toH10]
    obtain ⟨⟨r₀, hr₀, hball, hw_lim⟩, _⟩ := Classical.choose_spec (exists_evenReflect0_test hl hO.1 ψ)
    let ε : ℕ → ℝ := fun n => r₀ / (4 * ((n : ℝ) + 1))
    have hε : ∀ n, 0 < ε n := fun n => by dsimp [ε]; positivity
    have hε_lim : Tendsto ε atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ (Eventually.of_forall hε)
      have h1 : Tendsto (fun n : ℕ => (r₀ / 4) * (((n + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 ((r₀ / 4) * 0)) :=
        tendsto_const_nhds.mul (tendsto_inv_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1))
      rw [mul_zero] at h1
      exact h1.congr fun n => by dsimp [ε]; push_cast; field_simp
    have hb : ∀ n, ∀ p ∈ tsupport ψ.toFun, Metric.ball p (2 * ε n) ⊆ slabInterior l O := fun n p hp =>
      (Metric.ball_subset_ball (by
        dsimp [ε]; have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
        rw [mul_div, div_le_iff₀ (by positivity)]; nlinarith)).trans (hball p hp)
    have hA : energyForm k E l (doubleLower l O) (evenReflect0Test hl hO.1 ψ) u₀_dl =
        energyForm k E l O (toH10 ψ) u₀ := by
      have hlim1 : Tendsto (fun n => energyForm k E l (doubleLower l O)
            (toH10 (foldedTestFn hl ψ (hε n) (hb n))) u₀_dl) atTop
          (𝓝 (energyForm k E l (doubleLower l O) (evenReflect0Test hl hO.1 ψ) u₀_dl)) :=
        ((energyForm k E l (doubleLower l O)).continuous₂.tendsto
          (evenReflect0Test hl hO.1 ψ, u₀_dl)).comp (hw_lim.prodMk_nhds tendsto_const_nhds)
      have hlim2 := (tendsto_slabForm_folded_of_lower (E := E) hl ψ hε hε_lim hb
        (η₀.contDiff.of_le (by simp)) η₀.hasCompactSupport
        (fun p hp => by linarith [(abs_lt.mp (hη₀_s p hp)).2])).neg
      have heq_n : ∀ n, energyForm k E l (doubleLower l O) (toH10 (foldedTestFn hl ψ (hε n) (hb n))) u₀_dl =
          -slabForm E (foldedTestFn hl ψ (hε n) (hb n)).toFun η₀.toFun := fun n =>
        SobolevTrace.dirichletCorrOf_spec hl hE η₀_dl (foldedTestFn hl ψ (hε n) (hb n))
      rw [SobolevTrace.dirichletCorrOf_spec hl hE η₀ ψ]
      exact tendsto_nhds_unique (hlim1.congr heq_n) hlim2
    have hB : energyForm k E l (doubleLower l O) (evenReflect0Test hl hO.1 ψ) (embedHalfCLM hl (doubleLower l O) v₀_dl) =
        energyForm k E l O (toH10 ψ) (embedHalfCLM hl O v₀) := by
      rw [hv0_match]
      induction v₀ using UniformSpace.Completion.induction_on with
      | hp =>
        exact isClosed_eq
          ((energyForm k E l (doubleLower l O) (evenReflect0Test hl hO.1 ψ)).continuous.comp
            ((embedHalfCLM hl (doubleLower l O)).continuous.comp (embedInteriorH10 hhalf_sub1).continuous))
          ((energyForm k E l O (toH10 ψ)).continuous.comp (embedHalfCLM hl O).continuous)
      | ih t =>
        change energyForm k E l (doubleLower l O) (evenReflect0Test hl hO.1 ψ)
          (embedHalfCLM hl (doubleLower l O) (embedInteriorH10 hhalf_sub1 (toH10 t))) =
          energyForm k E l O (toH10 ψ) (embedHalfCLM hl O (toH10 t))
        rw [embedInteriorH10_toH10, embedHalfCLM_toH10, embedHalfCLM_toH10, SobolevSlab.energyForm_toH10]
        set t_dl : SlabTestFn k (slabInterior (l / 2) (doubleLower l O)) :=
          ⟨t.toFun, t.contDiff, t.hasCompactSupport, t.tsupport_subset.trans hhalf_sub1⟩
        have hlim1 : Tendsto (fun n => energyForm k E l (doubleLower l O)
              (toH10 (foldedTestFn hl ψ (hε n) (hb n))) (toH10 (embedHalfTest hl (doubleLower l O) t_dl))) atTop
            (𝓝 (energyForm k E l (doubleLower l O) (evenReflect0Test hl hO.1 ψ)
              (toH10 (embedHalfTest hl (doubleLower l O) t_dl)))) :=
          ((energyForm k E l (doubleLower l O)).continuous₂.tendsto
            (evenReflect0Test hl hO.1 ψ, toH10 (embedHalfTest hl (doubleLower l O) t_dl))).comp
            (hw_lim.prodMk_nhds tendsto_const_nhds)
        have hlim2 := tendsto_slabForm_folded_of_lower (E := E) hl ψ hε hε_lim hb
          (t.contDiff.of_le (by simp)) t.hasCompactSupport (fun p hp => (t.tsupport_subset hp).2.1.2)
        have heq_n : ∀ n, energyForm k E l (doubleLower l O)
            (toH10 (foldedTestFn hl ψ (hε n) (hb n))) (toH10 (embedHalfTest hl (doubleLower l O) t_dl)) =
            slabForm E (foldedTestFn hl ψ (hε n) (hb n)).toFun t.toFun := fun n =>
          SobolevSlab.energyForm_toH10 _ _
        exact tendsto_nhds_unique (hlim1.congr heq_n) hlim2
    rw [map_sub, map_sub, hA, hB]

/-- **Mirror factorization of `transmissionOp`** and **product singular value bound (`eq:mirror`)**:
`singProd (transmissionOp k E l O) n ≤ √(singProd (transmissionOp k E l (doubleLower l O)) n * singProd (transmissionOp k E l (doubleUpper l O)) n)`. -/
theorem singProd_transmissionOp_le_mirror {k : ℕ} (hk : 1 ≤ k) {E l : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) {O : Set (SlabPoint k)} (hO : IsBoundedOpenSlab k l O)
    (n : ℕ) :
    singProd (transmissionOp k E l O) n ≤
      Real.sqrt (singProd (transmissionOp k E l (doubleLower l O)) n *
        singProd (transmissionOp k E l (doubleUpper l O)) n) := by
  have hO_rev : IsBoundedOpenSlab k l (reflectSlab l O) := isBoundedOpenSlab_reflect hO
  obtain ⟨Y₀, hY₀_sq, hY₀_val⟩ := exists_symmDouble_factor hk hl hE hO
  obtain ⟨Yₗ_raw, hYₗ_sq, hYₗ_val⟩ := exists_symmDouble_factor hk hl hE hO_rev
  let e_rev : L2Section k (sectionAt O l) ≃ₗᵢ[ℝ] L2Section k (sectionAt (reflectSlab l O) 0) :=
    castL2Section (sectionAt_reflect_zero l O).symm
  let Yₗ : L2Section k (sectionAt O l) →L[ℝ] EnergyH10 k E l hl hE (doubleUpper l O) :=
    Yₗ_raw.comp e_rev.toLinearIsometry.toContinuousLinearMap
  let W := middleCouplingCLM hl hE hO.1
  have hS0_open : IsOpen (sectionAt O 0) := (sectionAt_isOpen_and_finite hO ⟨le_rfl, hl.le⟩).1
  have hSl_open : IsOpen (sectionAt O l) := (sectionAt_isOpen_and_finite hO ⟨hl.le, le_rfl⟩).1
  have hfactor : transmissionOp k E l O = Yₗ.adjoint.comp (W.comp Y₀) := by
    refine clm_ext_on_testFnPlane hS0_open fun f => ?_
    apply ext_inner_left ℝ; intro y
    by_contra hne
    set diff := |⟪y, transmissionOp k E l O (toL2Section f)⟫ - ⟪y, (Yₗ.adjoint.comp (W.comp Y₀)) (toL2Section f)⟫|
    have hdiff : 0 < diff := abs_pos.mpr (sub_ne_zero.mpr hne)
    set K := ‖transmissionOp k E l O (toL2Section f) - (Yₗ.adjoint.comp (W.comp Y₀)) (toL2Section f)‖ + 1
    have hK : 0 < K := by positivity
    obtain ⟨g, _, hg⟩ := exists_testFnPlane_approx hSl_open y (ε := diff / (2 * K)) (by positivity)
    have hfg : ⟪toL2Section g, transmissionOp k E l O (toL2Section f)⟫ =
        ⟪toL2Section g, (Yₗ.adjoint.comp (W.comp Y₀)) (toL2Section f)⟫ := by
      obtain ⟨η₀_raw, hη₀_raw⟩ := SobolevTrace.exists_endLifting (half_pos hl) (Or.inl rfl) hO.1 f
      let η₀ : SlabTestFn k O := ⟨η₀_raw, hη₀_raw.1, hη₀_raw.2.1, hη₀_raw.2.2.1⟩
      have hη₀_s : ∀ p ∈ tsupport η₀.toFun, |p.1| < l / 6 := fun p hp => by
        have := hη₀_raw.2.2.2.2.2 p hp; rw [sub_zero] at this; linarith
      have hη₀ : IsEndLifting k l O 0 f.toFun η₀.toFun :=
        ⟨hη₀_raw.1, hη₀_raw.2.1, hη₀_raw.2.2.1, hη₀_raw.2.2.2.1,
          fun y => by by_contra hne; have hne' : η₀.toFun (l, y) ≠ 0 := by simpa using hne
                      have := hη₀_s (l, y) (subset_tsupport _ hne'); rw [abs_of_pos hl] at this; linarith,
          fun p hp => by have := hη₀_s p hp; rw [sub_zero]; linarith⟩
      let g_rev : TestFnPlane k (sectionAt (reflectSlab l O) 0) :=
        ⟨g.toFun, g.contDiff, g.hasCompactSupport, (sectionAt_reflect_zero l O).symm ▸ g.tsupport_subset⟩
      obtain ⟨ηg_raw, hηg_raw⟩ := SobolevTrace.exists_endLifting (half_pos hl) (Or.inl rfl) hO_rev.1 g_rev
      let ηg : SlabTestFn k (reflectSlab l O) := ⟨ηg_raw, hηg_raw.1, hηg_raw.2.1, hηg_raw.2.2.1⟩
      have hηg_s : ∀ p ∈ tsupport ηg.toFun, |p.1| < l / 6 := fun p hp => by
        have := hηg_raw.2.2.2.2.2 p hp; rw [sub_zero] at this; linarith
      have hηg : IsEndLifting k l (reflectSlab l O) 0 g_rev.toFun ηg.toFun :=
        ⟨hηg_raw.1, hηg_raw.2.1, hηg_raw.2.2.1, hηg_raw.2.2.2.1,
          fun y => by by_contra hne; have hne' : ηg.toFun (l, y) ≠ 0 := by simpa using hne
                      have := hηg_s (l, y) (subset_tsupport _ hne'); rw [abs_of_pos hl] at this; linarith,
          fun p hp => by have := hηg_s p hp; rw [sub_zero]; linarith⟩
      have hY0_J0 := J0CLM_adjoint_symmDouble hl hE hO Y₀ hY₀_val f η₀ hη₀ hη₀_s
      have hYl_J0 : Real.sqrt 2 • (J0CLM hl hE hO_rev.1).adjoint (Yₗ (toL2Section g)) =
          ⟨SobolevTrace.dirichletCorrOf hl hE ηg -
            embedHalfCLM hl (reflectSlab l O) (SobolevTrace.dirichletCorrOf (half_pos hl) (energy_lt_half hl hE) ηg)⟩ := by
        have hg_cast : Yₗ (toL2Section g) = Yₗ_raw (toL2Section g_rev) := by
          change Yₗ_raw (castL2Section (sectionAt_reflect_zero l O).symm (toL2Section g)) = _
          rw [castL2Section_toL2Section]
        rw [hg_cast]
        exact J0CLM_adjoint_symmDouble hl hE hO_rev Yₗ_raw hYₗ_val g_rev ηg hηg hηg_s
      have hRHS_eq : ⟪toL2Section g, (Yₗ.adjoint.comp (W.comp Y₀)) (toL2Section f)⟫ =
          ⟪Real.sqrt 2 • (J0CLM hl hE hO_rev.1).adjoint (Yₗ (toL2Section g)),
            reflectEnergyCLM k E l hl hE O (Real.sqrt 2 • (J0CLM hl hE hO.1).adjoint (Y₀ (toL2Section f)))⟫ := by
        change ⟪toL2Section g, Yₗ.adjoint (W (Y₀ (toL2Section f)))⟫ = _
        rw [ContinuousLinearMap.adjoint_inner_right]
        change ⟪Yₗ (toL2Section g), (2 : ℝ) • J0CLM hl hE hO_rev.1
          (reflectEnergyCLM k E l hl hE O ((J0CLM hl hE hO.1).adjoint (Y₀ (toL2Section f))))⟫ = _
        rw [map_smul, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
          ← mul_assoc, Real.mul_self_sqrt zero_le_two, ContinuousLinearMap.adjoint_inner_left]
      rw [hRHS_eq, hY0_J0, hYl_J0]
      set u₀ := SobolevTrace.dirichletCorrOf hl hE η₀
      set v₀ := SobolevTrace.dirichletCorrOf (half_pos hl) (energy_lt_half hl hE) η₀
      set ug := SobolevTrace.dirichletCorrOf hl hE ηg
      set vg := SobolevTrace.dirichletCorrOf (half_pos hl) (energy_lt_half hl hE) ηg
      change ⟪toL2Section g, transmissionOp k E l O (toL2Section f)⟫ =
        energyForm k E l (reflectSlab l O) (ug - embedHalfCLM hl (reflectSlab l O) vg)
          (LiftingAndSymmetry.reflectH10CLM l O (u₀ - embedHalfCLM hl O v₀))
      rw [map_sub (LiftingAndSymmetry.reflectH10CLM l O)]
      have hc1 : energyForm k E l (reflectSlab l O) ug
          (LiftingAndSymmetry.reflectH10CLM l O (embedHalfCLM hl O v₀)) = 0 := by
        induction v₀ using UniformSpace.Completion.induction_on with
        | hp =>
          exact isClosed_eq
            ((energyForm k E l (reflectSlab l O) ug).continuous.comp
              ((LiftingAndSymmetry.reflectH10CLM l O).continuous.comp (embedHalfCLM hl O).continuous))
            continuous_const
        | ih w =>
          change energyForm k E l (reflectSlab l O) ug
            (LiftingAndSymmetry.reflectH10CLM l O (embedHalfCLM hl O (toH10 w))) = 0
          rw [embedHalfCLM_toH10, LiftingAndSymmetry.reflectH10CLM_toH10,
            SobolevSlab.energyForm_symm, SobolevTrace.dirichletCorrOf_spec hl hE ηg]
          rw [slabForm_eq_zero_of_disjoint_tsupport E _ _ fun p => ?_, neg_zero]
          by_cases hp : p.1 < l / 2
          · refine Or.inl fun hmem => ?_
            have hpre : (l - p.1, p.2) ∈ tsupport w.toFun := by
              have hsub : Function.support (fun q : SlabPoint k => w.toFun (l - q.1, q.2)) ⊆
                  (fun q : SlabPoint k => (l - q.1, q.2)) ⁻¹' Function.support w.toFun := fun _ h => h
              exact closure_minimal (hsub.trans (preimage_mono subset_closure))
                ((isClosed_tsupport w.toFun).preimage ((continuous_const.sub continuous_fst).prodMk continuous_snd)) hmem
            linarith [(w.tsupport_subset hpre).2.1.2]
          · push Not at hp
            exact Or.inr fun h => by linarith [(abs_lt.mp (hηg_s p h)).2]
      have hη₀_rev_corr : IsDirichletCorrection k E l (reflectSlab l O)
          (fun p => η₀.toFun (l - p.1, p.2)) (LiftingAndSymmetry.reflectH10CLM l O u₀) :=
        LiftingAndSymmetry.isDirichletCorrection_reflect η₀.contDiff (SobolevTrace.dirichletCorrOf_spec hl hE η₀)
      have hc2 : energyForm k E l (reflectSlab l O) (embedHalfCLM hl (reflectSlab l O) vg)
          (LiftingAndSymmetry.reflectH10CLM l O u₀) = 0 := by
        induction vg using UniformSpace.Completion.induction_on with
        | hp =>
          exact isClosed_eq
            ((energyForm k E l (reflectSlab l O)).continuous₂.comp
              ((embedHalfCLM hl (reflectSlab l O)).continuous.prodMk continuous_const)) continuous_const
        | ih w =>
          change energyForm k E l (reflectSlab l O) (embedHalfCLM hl (reflectSlab l O) (toH10 w))
            (LiftingAndSymmetry.reflectH10CLM l O u₀) = 0
          rw [embedHalfCLM_toH10, hη₀_rev_corr]
          rw [slabForm_eq_zero_of_disjoint_tsupport E _ _ fun p => ?_, neg_zero]
          by_cases hp : p.1 < l / 2
          · refine Or.inr fun hmem => ?_
            have hpre : (l - p.1, p.2) ∈ tsupport η₀.toFun := by
              have hsub : Function.support (fun q : SlabPoint k => η₀.toFun (l - q.1, q.2)) ⊆
                  (fun q : SlabPoint k => (l - q.1, q.2)) ⁻¹' Function.support η₀.toFun := fun _ h => h
              exact closure_minimal (hsub.trans (preimage_mono subset_closure))
                ((isClosed_tsupport η₀.toFun).preimage ((continuous_const.sub continuous_fst).prodMk continuous_snd)) hmem
            linarith [(abs_lt.mp (hη₀_s _ hpre)).2]
          · push Not at hp
            exact Or.inl fun h => by linarith [(w.tsupport_subset h).2.1.2]
      have hc3 : energyForm k E l (reflectSlab l O) (embedHalfCLM hl (reflectSlab l O) vg)
          (LiftingAndSymmetry.reflectH10CLM l O (embedHalfCLM hl O v₀)) = 0 := by
        induction vg, v₀ using UniformSpace.Completion.induction_on₂ with
        | hp =>
          exact isClosed_eq
            ((energyForm k E l (reflectSlab l O)).continuous₂.comp
              (((embedHalfCLM hl (reflectSlab l O)).continuous.comp continuous_fst).prodMk
                (((LiftingAndSymmetry.reflectH10CLM l O).continuous.comp (embedHalfCLM hl O).continuous).comp continuous_snd)))
            continuous_const
        | ih w1 w2 =>
          change energyForm k E l (reflectSlab l O) (embedHalfCLM hl (reflectSlab l O) (toH10 w1))
            (LiftingAndSymmetry.reflectH10CLM l O (embedHalfCLM hl O (toH10 w2))) = 0
          rw [embedHalfCLM_toH10, embedHalfCLM_toH10, LiftingAndSymmetry.reflectH10CLM_toH10,
            SobolevSlab.energyForm_toH10]
          refine slabForm_eq_zero_of_disjoint_tsupport E _ _ fun p => ?_
          by_cases hp : p.1 < l / 2
          · refine Or.inr fun hmem => ?_
            have hpre : (l - p.1, p.2) ∈ tsupport w2.toFun := by
              have hsub : Function.support (fun q : SlabPoint k => w2.toFun (l - q.1, q.2)) ⊆
                  (fun q : SlabPoint k => (l - q.1, q.2)) ⁻¹' Function.support w2.toFun := fun _ h => h
              exact closure_minimal (hsub.trans (preimage_mono subset_closure))
                ((isClosed_tsupport w2.toFun).preimage ((continuous_const.sub continuous_fst).prodMk continuous_snd)) hmem
            linarith [(w2.tsupport_subset hpre).2.1.2]
          · push Not at hp
            exact Or.inl fun h => by linarith [(w1.tsupport_subset h).2.1.2]
      have hsplit : energyForm k E l (reflectSlab l O) (ug - embedHalfCLM hl (reflectSlab l O) vg)
          (LiftingAndSymmetry.reflectH10CLM l O u₀ - LiftingAndSymmetry.reflectH10CLM l O (embedHalfCLM hl O v₀)) =
          energyForm k E l (reflectSlab l O) (LiftingAndSymmetry.reflectH10CLM l O u₀) ug := by
        have h1 : energyForm k E l (reflectSlab l O) (ug - embedHalfCLM hl (reflectSlab l O) vg) =
            energyForm k E l (reflectSlab l O) ug -
            energyForm k E l (reflectSlab l O) (embedHalfCLM hl (reflectSlab l O) vg) := map_sub _ _ _
        rw [h1]
        change energyForm k E l (reflectSlab l O) ug
            (LiftingAndSymmetry.reflectH10CLM l O u₀ - LiftingAndSymmetry.reflectH10CLM l O (embedHalfCLM hl O v₀)) -
          energyForm k E l (reflectSlab l O) (embedHalfCLM hl (reflectSlab l O) vg)
            (LiftingAndSymmetry.reflectH10CLM l O u₀ - LiftingAndSymmetry.reflectH10CLM l O (embedHalfCLM hl O v₀)) = _
        rw [map_sub, map_sub, hc1, hc2, hc3, SobolevSlab.energyForm_symm]; ring
      rw [hsplit]
      let f_rev : TestFnPlane k (sectionAt (reflectSlab l O) l) :=
        ⟨f.toFun, f.contDiff, f.hasCompactSupport, (sectionAt_reflect_top l O).symm ▸ f.tsupport_subset⟩
      have hT_rev := transmissionOp_spec hk hl hE hO_rev g_rev f_rev ηg.toFun (fun p => η₀.toFun (l - p.1, p.2))
        ug (LiftingAndSymmetry.reflectH10CLM l O u₀)
        hηg (LiftingAndSymmetry.isEndLifting_reflect_zero hη₀)
        (SobolevTrace.dirichletCorrOf_spec hl hE ηg) hη₀_rev_corr
      rw [← hT_rev]
      exact LiftingAndSymmetry.transmission_adjoint_pairing hl hE hO.1
        (transmissionOp_spec hk hl hE hO) (transmissionOp_spec hk hl hE hO_rev) f g
    have hle : diff ≤ ‖toL2Section g - y‖ *
        ‖transmissionOp k E l O (toL2Section f) - (Yₗ.adjoint.comp (W.comp Y₀)) (toL2Section f)‖ := by
      have h1 : ⟪y, transmissionOp k E l O (toL2Section f)⟫ - ⟪y, (Yₗ.adjoint.comp (W.comp Y₀)) (toL2Section f)⟫ =
          -⟪toL2Section g - y, transmissionOp k E l O (toL2Section f) - (Yₗ.adjoint.comp (W.comp Y₀)) (toL2Section f)⟫ := by
        rw [inner_sub_left, inner_sub_right, inner_sub_right, hfg]; ring
      show |⟪y, transmissionOp k E l O (toL2Section f)⟫ - ⟪y, (Yₗ.adjoint.comp (W.comp Y₀)) (toL2Section f)⟫| ≤ _
      rw [h1, abs_neg]; exact abs_real_inner_le_norm _ _
    have hlt : ‖toL2Section g - y‖ *
        ‖transmissionOp k E l O (toL2Section f) - (Yₗ.adjoint.comp (W.comp Y₀)) (toL2Section f)‖ < diff / 2 := by
      calc _ ≤ ‖toL2Section g - y‖ * K := mul_le_mul_of_nonneg_left (by dsimp [K]; linarith) (norm_nonneg _)
        _ < (diff / (2 * K)) * K := mul_lt_mul_of_pos_right hg hK
        _ = diff / 2 := by field_simp [hK.ne']
    linarith
  have hY₀_approx : ApproxFinRank Y₀ := by
    refine approxFinRank_of_adjoint_comp_self ?_
    rw [hY₀_sq]
    exact approxFinRank_comp_left (approxFinRank_comp_right
      (transmissionOp_approxFinRank hk hl hE (isBoundedOpenSlab_doubleLower hl hO)) _)
  have hYₗ_approx : ApproxFinRank Yₗ := by
    refine approxFinRank_comp_right (approxFinRank_of_adjoint_comp_self ?_) _
    rw [hYₗ_sq]
    exact approxFinRank_comp_left (approxFinRank_comp_right
      (transmissionOp_approxFinRank hk hl hE (isBoundedOpenSlab_doubleLower hl hO_rev)) _)
  have hW_norm : ‖W‖ ≤ 1 := norm_middleCouplingCLM_le_one hl hE hO.1
  have hsing_Y0 : ∀ j : ℕ, (singularValue Y₀ j) ^ 2 = singularValue (transmissionOp k E l (doubleLower l O)) j := fun j => by
    rw [← singularValue_adjoint_comp_self hY₀_approx j, hY₀_sq, singularValue_symmDoubleOp]
  have hsing_Yl : ∀ j : ℕ, (singularValue Yₗ j) ^ 2 = singularValue (transmissionOp k E l (doubleUpper l O)) j := fun j => by
    have h1 : Yₗ.adjoint.comp Yₗ =
        e_rev.symm.toLinearIsometry.toContinuousLinearMap.comp
          ((symmDoubleOp E l hl (reflectSlab l O)).comp e_rev.toLinearIsometry.toContinuousLinearMap) := by
      apply ContinuousLinearMap.ext; intro x
      apply ext_inner_left ℝ; intro y
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
      change ⟪Yₗ_raw (e_rev y), Yₗ_raw (e_rev x)⟫ =
        ⟪y, e_rev.symm (symmDoubleOp E l hl (reflectSlab l O) (e_rev x))⟫
      rw [← ContinuousLinearMap.adjoint_inner_right]
      have hsq' : Yₗ_raw.adjoint (Yₗ_raw (e_rev x)) = symmDoubleOp E l hl (reflectSlab l O) (e_rev x) := by
        change (Yₗ_raw.adjoint.comp Yₗ_raw) (e_rev x) = _; rw [hYₗ_sq]
      rw [hsq']
      have := e_rev.inner_map_map y (e_rev.symm (symmDoubleOp E l hl (reflectSlab l O) (e_rev x)))
      simpa using this
    have hsing_eq : singularValue (Yₗ.adjoint.comp Yₗ) j = singularValue (symmDoubleOp E l hl (reflectSlab l O)) j := by
      have h2 : symmDoubleOp E l hl (reflectSlab l O) =
          e_rev.toLinearIsometry.toContinuousLinearMap.comp
            ((Yₗ.adjoint.comp Yₗ).comp e_rev.symm.toLinearIsometry.toContinuousLinearMap) := by
        rw [h1]; apply ContinuousLinearMap.ext; intro x
        change symmDoubleOp E l hl (reflectSlab l O) x =
          e_rev (e_rev.symm (symmDoubleOp E l hl (reflectSlab l O) (e_rev (e_rev.symm x))))
        simp
      apply le_antisymm
      · rw [h1]
        calc singularValue _ j
            ≤ ‖e_rev.symm.toLinearIsometry.toContinuousLinearMap‖ *
                singularValue ((symmDoubleOp E l hl (reflectSlab l O)).comp e_rev.toLinearIsometry.toContinuousLinearMap) j :=
              singularValue_ideal_le _ _ _
          _ ≤ 1 * (singularValue (symmDoubleOp E l hl (reflectSlab l O)) j * ‖e_rev.toLinearIsometry.toContinuousLinearMap‖) :=
              mul_le_mul (norm_linearIsometryEquiv_clm_le_one e_rev.symm) (singularValue_comp_right_le _ _ _)
                (singularValue_nonneg _ _) zero_le_one
          _ ≤ singularValue (symmDoubleOp E l hl (reflectSlab l O)) j := by
              have := norm_linearIsometryEquiv_clm_le_one e_rev
              nlinarith [singularValue_nonneg (symmDoubleOp E l hl (reflectSlab l O)) j]
      · rw [h2]
        calc singularValue _ j
            ≤ ‖e_rev.toLinearIsometry.toContinuousLinearMap‖ *
                singularValue ((Yₗ.adjoint.comp Yₗ).comp e_rev.symm.toLinearIsometry.toContinuousLinearMap) j :=
              singularValue_ideal_le _ _ _
          _ ≤ 1 * (singularValue (Yₗ.adjoint.comp Yₗ) j * ‖e_rev.symm.toLinearIsometry.toContinuousLinearMap‖) :=
              mul_le_mul (norm_linearIsometryEquiv_clm_le_one e_rev) (singularValue_comp_right_le _ _ _)
                (singularValue_nonneg _ _) zero_le_one
          _ ≤ singularValue (Yₗ.adjoint.comp Yₗ) j := by
              have := norm_linearIsometryEquiv_clm_le_one e_rev.symm
              nlinarith [singularValue_nonneg (Yₗ.adjoint.comp Yₗ) j]
    rw [← singularValue_adjoint_comp_self hYₗ_approx j, hsing_eq, singularValue_symmDoubleOp]
  have hhorn : singProd (transmissionOp k E l O) n ≤ singProd Yₗ n * singProd Y₀ n := by
    rw [hfactor]
    have hcomp_eq : Yₗ.adjoint.comp (W.comp Y₀) = (Yₗ.adjoint.comp W).comp Y₀ := rfl
    rw [hcomp_eq]
    have h1 := singProd_comp_le_of_approxFinRank (Yₗ.adjoint.comp W) hY₀_approx n
    have h2 : singProd (Yₗ.adjoint.comp W) n ≤ singProd Yₗ n := by
      unfold singProd
      refine finset_prod_le_prod_loc (Finset.range n) (fun j _ => singularValue_nonneg _ j) fun j _ => ?_
      calc singularValue (Yₗ.adjoint.comp W) j
          ≤ singularValue Yₗ.adjoint j * ‖W‖ := singularValue_comp_right_le _ _ _
        _ ≤ singularValue Yₗ.adjoint j * 1 := mul_le_mul_of_nonneg_left hW_norm (singularValue_nonneg _ _)
        _ = singularValue Yₗ j := by rw [mul_one, singularValue_adjoint]
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (Finset.prod_nonneg fun j _ => singularValue_nonneg _ j))
  have hprod_sq : (singProd Yₗ n * singProd Y₀ n) ^ 2 =
      singProd (transmissionOp k E l (doubleLower l O)) n *
        singProd (transmissionOp k E l (doubleUpper l O)) n := by
    rw [mul_pow, mul_comm ((singProd Yₗ n) ^ 2)]
    congr 1
    · unfold singProd; rw [← Finset.prod_pow]; exact Finset.prod_congr rfl fun j _ => hsing_Y0 j
    · unfold singProd; rw [← Finset.prod_pow]; exact Finset.prod_congr rfl fun j _ => hsing_Yl j
  have hnn : 0 ≤ singProd Yₗ n * singProd Y₀ n :=
    mul_nonneg (Finset.prod_nonneg fun j _ => singularValue_nonneg _ j)
      (Finset.prod_nonneg fun j _ => singularValue_nonneg _ j)
  rw [← hprod_sq, Real.sqrt_sq hnn]
  exact hhorn

end MiddleFactorization

/-! ## Section 3: Dyadic projections, iterated kernels, and Schatten bounds on symmetric doubles -/

section DyadicAndIteratedKernels

/-- Dyadic cell of side `2^{-n}` inside `[-M, M)^k ∩ S`. -/
def dyadicCell {k : ℕ} (M n : ℕ) (a : Fin k → Fin (2 * M * 2 ^ n)) (S : Set (Euc k)) : Set (Euc k) :=
  {y : Euc k | y ∈ S ∧ ∀ i : Fin k,
    -(M : ℝ) + (a i : ℝ) / (2 : ℝ) ^ n ≤ y i ∧ y i < -(M : ℝ) + ((a i : ℝ) + 1) / (2 : ℝ) ^ n}

lemma measurableSet_dyadicCell {k : ℕ} (M n : ℕ) (a : Fin k → Fin (2 * M * 2 ^ n))
    {S : Set (Euc k)} (hS : MeasurableSet S) : MeasurableSet (dyadicCell M n a S) := by
  have heq : dyadicCell M n a S =
      S ∩ ⋂ i : Fin k, (fun y : Euc k => y i) ⁻¹'
        Set.Ico (-(M : ℝ) + (a i : ℝ) / (2 : ℝ) ^ n) (-(M : ℝ) + ((a i : ℝ) + 1) / (2 : ℝ) ^ n) := by
    ext y; simp [dyadicCell]
  rw [heq]
  exact hS.inter (MeasurableSet.iInter fun i =>
    measurableSet_Ico.preimage (EuclideanSpace.proj i).continuous.measurable)

lemma dyadicCell_disjoint {k : ℕ} (M n : ℕ) {a b : Fin k → Fin (2 * M * 2 ^ n)} (hab : a ≠ b)
    (S : Set (Euc k)) : Disjoint (dyadicCell M n a S) (dyadicCell M n b S) := by
  rw [Set.disjoint_left]
  intro y hya hyb
  have hex : ∃ i : Fin k, a i ≠ b i := by
    by_contra hall; push Not at hall; exact hab (funext hall)
  obtain ⟨i, hi⟩ := hex
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hya_i := hya.2 i
  have hyb_i := hyb.2 i
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi) with hlt | hgt
  · have hle : ((a i : ℕ) : ℝ) + 1 ≤ ((b i : ℕ) : ℝ) := by exact_mod_cast hlt
    have hdiv : ((a i : ℝ) + 1) / (2 : ℝ) ^ n ≤ (b i : ℝ) / (2 : ℝ) ^ n :=
      div_le_div_of_nonneg_right hle h2pos.le
    linarith
  · have hle : ((b i : ℕ) : ℝ) + 1 ≤ ((a i : ℕ) : ℝ) := by exact_mod_cast hgt
    have hdiv : ((b i : ℝ) + 1) / (2 : ℝ) ^ n ≤ (a i : ℝ) / (2 : ℝ) ^ n :=
      div_le_div_of_nonneg_right hle h2pos.le
    linarith

lemma dyadicCell_cover {k : ℕ} {M : ℕ} (n : ℕ) {S : Set (Euc k)}
    (hSM : ∀ y ∈ S, ∀ i : Fin k, -(M : ℝ) ≤ y i ∧ y i < (M : ℝ)) (y : Euc k) (hy : y ∈ S) :
    ∃ a : Fin k → Fin (2 * M * 2 ^ n), y ∈ dyadicCell M n a S := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hcoord : ∀ i : Fin k, ∃ m : Fin (2 * M * 2 ^ n),
      -(M : ℝ) + (m : ℝ) / (2 : ℝ) ^ n ≤ y i ∧ y i < -(M : ℝ) + ((m : ℝ) + 1) / (2 : ℝ) ^ n := by
    intro i
    have hyi := hSM y hy i
    set x : ℝ := (y i + (M : ℝ)) * (2 : ℝ) ^ n
    have hx_nn : 0 ≤ x := mul_nonneg (by linarith) h2pos.le
    have hx_lt : x < (2 * M * 2 ^ n : ℕ) := by
      push_cast
      have : y i + (M : ℝ) < 2 * (M : ℝ) := by linarith
      nlinarith
    have hfl_lt : Nat.floor x < 2 * M * 2 ^ n := (Nat.floor_lt hx_nn).mpr hx_lt
    refine ⟨⟨Nat.floor x, hfl_lt⟩, ?_, ?_⟩
    · have h1 : (Nat.floor x : ℝ) ≤ x := Nat.floor_le hx_nn
      have h2 : (Nat.floor x : ℝ) / (2 : ℝ) ^ n ≤ y i + (M : ℝ) :=
        (div_le_iff₀ h2pos).mpr h1
      linarith
    · have h1 : x < (Nat.floor x : ℝ) + 1 := Nat.lt_floor_add_one x
      have h2 : y i + (M : ℝ) < ((Nat.floor x : ℝ) + 1) / (2 : ℝ) ^ n :=
        (lt_div_iff₀ h2pos).mpr h1
      linarith
  choose a ha using hcoord
  exact ⟨a, hy, ha⟩

lemma dyadicCell_diam {k : ℕ} (M n : ℕ) (a : Fin k → Fin (2 * M * 2 ^ n)) (S : Set (Euc k))
    {y z : Euc k} (hy : y ∈ dyadicCell M n a S) (hz : z ∈ dyadicCell M n a S) :
    dist y z ≤ Real.sqrt k / (2 : ℝ) ^ n := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hcoord : ∀ i : Fin k, ‖(y - z) i‖ ^ 2 ≤ (1 / (2 : ℝ) ^ n) ^ 2 := fun i => by
    rw [PiLp.sub_apply, Real.norm_eq_abs]
    have hyi := hy.2 i
    have hzi := hz.2 i
    have habs : |y i - z i| ≤ 1 / (2 : ℝ) ^ n := by
      rw [abs_le]
      have hadd : ((a i : ℝ) + 1) / (2 : ℝ) ^ n = (a i : ℝ) / (2 : ℝ) ^ n + 1 / (2 : ℝ) ^ n := add_div _ _ _
      rw [hadd] at hyi hzi
      constructor <;> linarith
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  calc Real.sqrt (∑ i : Fin k, ‖(y - z) i‖ ^ 2)
      ≤ Real.sqrt (∑ _i : Fin k, (1 / (2 : ℝ) ^ n) ^ 2) :=
        Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => hcoord i)
    _ = Real.sqrt ((k : ℝ) * (1 / (2 : ℝ) ^ n) ^ 2) := by simp
    _ = Real.sqrt k / (2 : ℝ) ^ n := by
        rw [Real.sqrt_mul (Nat.cast_nonneg k), Real.sqrt_sq (by positivity), mul_one_div]

/-- Dyadic positive-measure cell index set. -/
def dyadicPosIdx {k : ℕ} (M n : ℕ) (S : Set (Euc k)) : Finset (Fin k → Fin (2 * M * 2 ^ n)) :=
  Finset.univ.filter fun a => 0 < (volume (dyadicCell M n a S)).toReal

private lemma integrable_finset_sum_loc {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using integrable_zero α ℝ μ
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_loc {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_loc s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma stronglyMeasurable_setIntegral_right {α : Type*} [MeasurableSpace α]
    {k : ℕ} {S : Set (Euc k)} (hS : MeasurableSet S) {F : α → Euc k → ℝ}
    (hF : Measurable (Function.uncurry F)) :
    StronglyMeasurable (fun x : α => ∫ z in S, F x z) := by
  let H : α → Euc k → ℝ := fun x z => S.indicator (F x) z
  have hH_meas : Measurable (Function.uncurry H) := by
    have heq : Function.uncurry H = ({p : α × Euc k | p.2 ∈ S}).indicator (Function.uncurry F) := by
      ext ⟨x, z⟩; by_cases hz : z ∈ S <;> simp [H, hz]
    rw [heq]; exact hF.indicator (hS.preimage measurable_snd)
  have heq_int : (fun x : α => ∫ z : Euc k, H x z) = fun x => ∫ z in S, F x z := by
    ext x; exact integral_indicator hS
  rw [← heq_int]
  exact hH_meas.stronglyMeasurable.integral_prod_right

/-- Normalized indicator `|Q_a|^{-1/2} 1_{Q_a}` in `L2Section k S`. -/
def dyadicUnit {k : ℕ} (M n : ℕ) {S : Set (Euc k)} (hS : MeasurableSet S) (hS_fin : volume S < ⊤)
    (a : Fin k → Fin (2 * M * 2 ^ n)) : L2Section k S :=
  let Q := dyadicCell M n a S
  have hQ_meas : MeasurableSet Q := measurableSet_dyadicCell M n a hS
  have hQ_fin : volume Q < ⊤ := lt_of_le_of_lt (measure_mono fun _ (h : _ ∈ Q) => h.1) hS_fin
  let c : ℝ := (Real.sqrt (volume Q).toReal)⁻¹
  let hmem : MemLp (Q.indicator fun _ : Euc k => c) 2 (volume : Measure (Euc k)) :=
    memLp_indicator_const 2 hQ_meas.nullMeasurableSet c (Or.inr hQ_fin.ne)
  ⟨hmem.toLp _, by
    show ∀ᵐ y ∂volume, y ∉ S → (hmem.toLp _ : Euc k → ℝ) y = 0
    filter_upwards [MemLp.coeFn_toLp hmem] with y hy hyS
    rw [hy]; exact Set.indicator_of_notMem (fun (h : y ∈ Q) => hyS h.1) _⟩

lemma dyadicUnit_coeFn {k : ℕ} (M n : ℕ) {S : Set (Euc k)} (hS : MeasurableSet S) (hS_fin : volume S < ⊤)
    (a : Fin k → Fin (2 * M * 2 ^ n)) :
    ((dyadicUnit M n hS hS_fin a : L2Section k S) : Euc k → ℝ) =ᵐ[volume]
      (dyadicCell M n a S).indicator fun _ => (Real.sqrt (volume (dyadicCell M n a S)).toReal)⁻¹ :=
  MemLp.coeFn_toLp (memLp_indicator_const 2 (measurableSet_dyadicCell M n a hS).nullMeasurableSet
    (Real.sqrt (volume (dyadicCell M n a S)).toReal)⁻¹
    (Or.inr (lt_of_le_of_lt (measure_mono fun _ (h : _ ∈ dyadicCell M n a S) => h.1) hS_fin).ne))

lemma dyadicUnit_orthonormal {k : ℕ} (M n : ℕ) {S : Set (Euc k)} (hS : MeasurableSet S)
    (hS_fin : volume S < ⊤) :
    (∀ a ∈ dyadicPosIdx M n S, ‖dyadicUnit M n hS hS_fin a‖ = 1) ∧
    (∀ a ∈ dyadicPosIdx M n S, ∀ b ∈ dyadicPosIdx M n S, a ≠ b →
      ⟪dyadicUnit M n hS hS_fin a, dyadicUnit M n hS hS_fin b⟫ = 0) := by
  constructor
  · intro a ha
    have hpos : 0 < (volume (dyadicCell M n a S)).toReal := (Finset.mem_filter.mp ha).2
    have hsq : ‖dyadicUnit M n hS hS_fin a‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, inner_L2Section_eq]
      have hae : (fun y : Euc k => ((dyadicUnit M n hS hS_fin a : L2Section k S) : Euc k → ℝ) y *
          ((dyadicUnit M n hS hS_fin a : L2Section k S) : Euc k → ℝ) y) =ᵐ[volume]
          (dyadicCell M n a S).indicator fun _ => ((volume (dyadicCell M n a S)).toReal)⁻¹ := by
        filter_upwards [dyadicUnit_coeFn M n hS hS_fin a] with y hy
        rw [hy]
        by_cases hmem : y ∈ dyadicCell M n a S
        · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, ← sq, inv_pow, Real.sq_sqrt hpos.le]
        · simp [hmem]
      rw [integral_congr_ae hae, integral_indicator_const _ (measurableSet_dyadicCell M n a hS),
        smul_eq_mul, Measure.real, mul_inv_cancel₀ hpos.ne']
    nlinarith [norm_nonneg (dyadicUnit M n hS hS_fin a)]
  · intro a _ b _ hab
    rw [inner_L2Section_eq]
    have hdisj := dyadicCell_disjoint M n hab S
    refine integral_eq_zero_of_ae ?_
    filter_upwards [dyadicUnit_coeFn M n hS hS_fin a, dyadicUnit_coeFn M n hS hS_fin b] with y h1 h2
    rw [h1, h2]
    by_cases hma : y ∈ dyadicCell M n a S
    · have hmb : y ∉ dyadicCell M n b S := Set.disjoint_left.mp hdisj hma
      simp [hma, hmb]
    · simp [hma]

/-- Dyadic orthogonal projection `P_n` onto piecewise-constant functions on dyadic cells of scale `2^{-n}`. -/
def dyadicProj {k : ℕ} (M n : ℕ) {S : Set (Euc k)} (hS : MeasurableSet S) (hS_fin : volume S < ⊤) :
    L2Section k S →L[ℝ] L2Section k S :=
  ∑ a ∈ dyadicPosIdx M n S,
    (InnerProductSpace.toDual ℝ (L2Section k S) (dyadicUnit M n hS hS_fin a)).smulRight
      (dyadicUnit M n hS hS_fin a)

lemma dyadicProj_apply {k : ℕ} (M n : ℕ) {S : Set (Euc k)} (hS : MeasurableSet S)
    (hS_fin : volume S < ⊤) (x : L2Section k S) :
    dyadicProj M n hS hS_fin x =
      ∑ a ∈ dyadicPosIdx M n S, ⟪dyadicUnit M n hS hS_fin a, x⟫ • dyadicUnit M n hS hS_fin a := by
  have hsum : ∀ (t : Finset (Fin k → Fin (2 * M * 2 ^ n))),
      (∑ a ∈ t, (InnerProductSpace.toDual ℝ (L2Section k S) (dyadicUnit M n hS hS_fin a)).smulRight
        (dyadicUnit M n hS hS_fin a)) x =
      ∑ a ∈ t, ⟪dyadicUnit M n hS hS_fin a, x⟫ • dyadicUnit M n hS hS_fin a := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      change ((InnerProductSpace.toDual ℝ (L2Section k S) (dyadicUnit M n hS hS_fin a)).smulRight
        (dyadicUnit M n hS hS_fin a)) x +
        (∑ b ∈ t, (InnerProductSpace.toDual ℝ (L2Section k S) (dyadicUnit M n hS hS_fin b)).smulRight
          (dyadicUnit M n hS hS_fin b)) x = _
      rw [ih]; rfl
  exact hsum (dyadicPosIdx M n S)

lemma norm_dyadicProj_le {k : ℕ} (M n : ℕ) {S : Set (Euc k)} (hS : MeasurableSet S)
    (hS_fin : volume S < ⊤) (x : L2Section k S) :
    ‖dyadicProj M n hS hS_fin x‖ ≤ ‖x‖ := by
  obtain ⟨hu_n, hu_o⟩ := dyadicUnit_orthonormal M n hS hS_fin
  have hnn : 0 ≤ ‖x - dyadicProj M n hS hS_fin x‖ ^ 2 := sq_nonneg _
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hnn
  have h1 : ⟪x, dyadicProj M n hS hS_fin x⟫ = ∑ a ∈ dyadicPosIdx M n S, ⟪dyadicUnit M n hS hS_fin a, x⟫ ^ 2 := by
    rw [dyadicProj_apply, inner_sum]
    refine Finset.sum_congr rfl fun a _ => by rw [l2Section_inner_smul_right, real_inner_comm x, sq]
  have h1' : ⟪dyadicProj M n hS hS_fin x, x⟫ = ∑ a ∈ dyadicPosIdx M n S, ⟪dyadicUnit M n hS hS_fin a, x⟫ ^ 2 := by
    rw [real_inner_comm]; exact h1
  have h2 : ‖dyadicProj M n hS hS_fin x‖ ^ 2 = ∑ a ∈ dyadicPosIdx M n S, ⟪dyadicUnit M n hS hS_fin a, x⟫ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, dyadicProj_apply, sum_inner]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [inner_sum, Finset.sum_eq_single a]
    · rw [l2Section_inner_smul_left, l2Section_inner_smul_right, real_inner_self_eq_norm_sq, hu_n a ha,
        one_pow, mul_one, sq]
    · intro b hb hba; rw [l2Section_inner_smul_left, l2Section_inner_smul_right, hu_o a ha b hb hba.symm, mul_zero, mul_zero]
    · intro hna; exact absurd ha hna
  rw [h1, h1', ← h2] at hnn
  nlinarith [norm_nonneg (dyadicProj M n hS hS_fin x), norm_nonneg x]

/-- Strong convergence `dyadicProj M n S x → x` in `L²(S)` as `n → ∞` for every `x ∈ L²(S)`. -/
theorem tendsto_dyadicProj {k : ℕ} {M : ℕ} {S : Set (Euc k)} (hS_open : IsOpen S)
    (hS_fin : volume S < ⊤) (hSM : ∀ y ∈ S, ∀ i : Fin k, -(M : ℝ) ≤ y i ∧ y i < (M : ℝ))
    (x : L2Section k S) :
    Tendsto (fun n => dyadicProj M n hS_open.measurableSet hS_fin x) atTop (nhds x) := by
  -- Step 1: Convergence on smooth compactly supported test functions
  have htest : ∀ f : TestFnPlane k S,
      Tendsto (fun n => dyadicProj M n hS_open.measurableSet hS_fin (toL2Section f)) atTop (nhds (toL2Section f)) := by
    intro f
    rw [Metric.tendsto_atTop]
    intro ε hε
    set η : ℝ := ε / (Real.sqrt (volume S).toReal + 1)
    have hη : 0 < η := by positivity
    have huc : UniformContinuous f.toFun := f.hasCompactSupport.uniformContinuous_of_continuous f.contDiff.continuous
    obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuous_iff.mp huc η hη
    obtain ⟨N, hN⟩ := exists_nat_gt (Real.sqrt k / δ)
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm]
    have hdiam_lt : Real.sqrt k / (2 : ℝ) ^ n < δ := by
      have h2n : (N : ℝ) ≤ (2 : ℝ) ^ n := by
        have h1 : N ≤ n := hn
        have h2 : n < 2 ^ n := Nat.lt_two_pow_self
        exact_mod_cast (h1.trans h2.le)
      have hN_pos : Real.sqrt k / δ < (2 : ℝ) ^ n := lt_of_lt_of_le hN h2n
      exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)).mpr (by
        have := (div_lt_iff₀ hδ).mp hN_pos; linarith)
    -- Pointwise a.e. bound |(P_n f) y - f y| ≤ η on S, = 0 outside S
    have hP_ae : ((dyadicProj M n hS_open.measurableSet hS_fin (toL2Section f) : L2Section k S) : Euc k → ℝ) =ᵐ[volume]
        fun y => ∑ a ∈ dyadicPosIdx M n S, ⟪dyadicUnit M n hS_open.measurableSet hS_fin a, toL2Section f⟫ *
          (dyadicCell M n a S).indicator (fun _ => (Real.sqrt (volume (dyadicCell M n a S)).toReal)⁻¹) y := by
      rw [dyadicProj_apply]
      have hfin : ∀ t : Finset (Fin k → Fin (2 * M * 2 ^ n)),
          ((∑ a ∈ t, ⟪dyadicUnit M n hS_open.measurableSet hS_fin a, toL2Section f⟫ •
              dyadicUnit M n hS_open.measurableSet hS_fin a : L2Section k S) : Euc k → ℝ) =ᵐ[volume]
          fun y => ∑ a ∈ t, ⟪dyadicUnit M n hS_open.measurableSet hS_fin a, toL2Section f⟫ *
            (dyadicCell M n a S).indicator (fun _ => (Real.sqrt (volume (dyadicCell M n a S)).toReal)⁻¹) y := by
        intro t
        induction t using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty]
          exact Lp.coeFn_zero ℝ 2 (volume : Measure (Euc k))
        | @insert a t ha ih =>
          simp_rw [Finset.sum_insert ha]
          have hadd := Lp.coeFn_add
            ((⟪dyadicUnit M n hS_open.measurableSet hS_fin a, toL2Section f⟫ •
              dyadicUnit M n hS_open.measurableSet hS_fin a : L2Section k S) : L2Plane k)
            ((∑ b ∈ t, ⟪dyadicUnit M n hS_open.measurableSet hS_fin b, toL2Section f⟫ •
              dyadicUnit M n hS_open.measurableSet hS_fin b : L2Section k S) : L2Plane k)
          have hsmul := Lp.coeFn_smul ⟪dyadicUnit M n hS_open.measurableSet hS_fin a, toL2Section f⟫
            (dyadicUnit M n hS_open.measurableSet hS_fin a : L2Plane k)
          filter_upwards [hadd, hsmul, dyadicUnit_coeFn M n hS_open.measurableSet hS_fin a, ih]
            with y h1 h2 h3 h4
          change (((⟪dyadicUnit M n hS_open.measurableSet hS_fin a, toL2Section f⟫ •
              dyadicUnit M n hS_open.measurableSet hS_fin a : L2Section k S) : L2Plane k) +
            ((∑ b ∈ t, ⟪dyadicUnit M n hS_open.measurableSet hS_fin b, toL2Section f⟫ •
              dyadicUnit M n hS_open.measurableSet hS_fin b : L2Section k S) : L2Plane k)) y = _
          rw [h1, Pi.add_apply, Submodule.coe_smul, h2, Pi.smul_apply, smul_eq_mul, h3, h4]
      exact hfin (dyadicPosIdx M n S)
    -- Null set of zero-measure dyadic cells
    have hzero_cells : ∀ᵐ y ∂volume, ∀ a : Fin k → Fin (2 * M * 2 ^ n),
        a ∉ dyadicPosIdx M n S → y ∉ dyadicCell M n a S := by
      refine ae_all_iff.mpr fun a => ?_
      by_cases ha : a ∈ dyadicPosIdx M n S
      · exact Eventually.of_forall fun _ h => (h ha).elim
      · have hvol0 : volume (dyadicCell M n a S) = 0 := by
          have hle : (volume (dyadicCell M n a S)).toReal ≤ 0 := by
            simpa [dyadicPosIdx] using ha
          have hfin_a : volume (dyadicCell M n a S) ≠ ⊤ :=
            (lt_of_le_of_lt (measure_mono fun _ (h : _ ∈ dyadicCell M n a S) => h.1) hS_fin).ne
          exact (ENNReal.toReal_eq_zero_iff _).mp (le_antisymm hle ENNReal.toReal_nonneg) |>.resolve_right hfin_a
        have hae : ∀ᵐ y ∂volume, y ∉ dyadicCell M n a S := by rw [ae_iff]; simpa using hvol0
        filter_upwards [hae] with y hy _; exact hy
    have hsq : ‖dyadicProj M n hS_open.measurableSet hS_fin (toL2Section f) - toL2Section f‖ ^ 2 ≤
        (volume S).toReal * η ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_L2Section_eq]
      have hdom_int : Integrable (S.indicator fun _ : Euc k => η ^ 2) :=
        (integrableOn_const (C := η ^ 2) hS_fin.ne).integrable_indicator hS_open.measurableSet
      have hlhs_int : Integrable (fun y : Euc k =>
          ((dyadicProj M n hS_open.measurableSet hS_fin (toL2Section f) - toL2Section f : L2Section k S) : Euc k → ℝ) y *
          ((dyadicProj M n hS_open.measurableSet hS_fin (toL2Section f) - toL2Section f : L2Section k S) : Euc k → ℝ) y) :=
        (Lp.memLp _).integrable_mul (Lp.memLp _)
      calc ∫ y : Euc k,
            ((dyadicProj M n hS_open.measurableSet hS_fin (toL2Section f) - toL2Section f : L2Section k S) : Euc k → ℝ) y *
            ((dyadicProj M n hS_open.measurableSet hS_fin (toL2Section f) - toL2Section f : L2Section k S) : Euc k → ℝ) y
          ≤ ∫ y : Euc k, S.indicator (fun _ => η ^ 2) y := by
            refine integral_mono_ae hlhs_int hdom_int ?_
            filter_upwards [Lp.coeFn_sub
                (dyadicProj M n hS_open.measurableSet hS_fin (toL2Section f) : L2Plane k)
                (toL2Section f : L2Plane k),
              hP_ae, toL2Section_coeFn f, hzero_cells] with y hsub hPy hfy hz
            change ((dyadicProj M n hS_open.measurableSet hS_fin (toL2Section f) : L2Plane k) -
                (toL2Section f : L2Plane k)) y *
              ((dyadicProj M n hS_open.measurableSet hS_fin (toL2Section f) : L2Plane k) -
                (toL2Section f : L2Plane k)) y ≤ _
            rw [hsub, Pi.sub_apply, hPy, hfy]
            by_cases hyS : y ∈ S
            · rw [Set.indicator_of_mem hyS, ← sq, ← sq_abs]
              refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
              obtain ⟨a, hya⟩ := dyadicCell_cover n hSM y hyS
              have ha_pos : a ∈ dyadicPosIdx M n S := by
                by_contra hnot; exact hz a hnot hya
              have hvol_pos : 0 < (volume (dyadicCell M n a S)).toReal := (Finset.mem_filter.mp ha_pos).2
              have hsum_single : ∑ b ∈ dyadicPosIdx M n S,
                  ⟪dyadicUnit M n hS_open.measurableSet hS_fin b, toL2Section f⟫ *
                    (dyadicCell M n b S).indicator (fun _ => (Real.sqrt (volume (dyadicCell M n b S)).toReal)⁻¹) y =
                  ((volume (dyadicCell M n a S)).toReal)⁻¹ * ∫ z in dyadicCell M n a S, f.toFun z := by
                rw [Finset.sum_eq_single a]
                · rw [Set.indicator_of_mem hya, inner_L2Section_eq]
                  have hae_a : (fun z : Euc k =>
                      ((dyadicUnit M n hS_open.measurableSet hS_fin a : L2Section k S) : Euc k → ℝ) z *
                        ((toL2Section f : L2Section k S) : Euc k → ℝ) z) =ᵐ[volume]
                      (dyadicCell M n a S).indicator (fun z => (Real.sqrt (volume (dyadicCell M n a S)).toReal)⁻¹ * f.toFun z) := by
                    filter_upwards [dyadicUnit_coeFn M n hS_open.measurableSet hS_fin a, toL2Section_coeFn f] with z h1 h2
                    rw [h1, h2]
                    by_cases hmz : z ∈ dyadicCell M n a S <;> simp [hmz]
                  rw [integral_congr_ae hae_a, integral_indicator (measurableSet_dyadicCell M n a hS_open.measurableSet),
                    integral_const_mul]
                  have hsqinv : (Real.sqrt (volume (dyadicCell M n a S)).toReal)⁻¹ *
                      (Real.sqrt (volume (dyadicCell M n a S)).toReal)⁻¹ =
                      ((volume (dyadicCell M n a S)).toReal)⁻¹ := by
                    rw [← sq, inv_pow, Real.sq_sqrt hvol_pos.le]
                  calc ((Real.sqrt (volume (dyadicCell M n a S)).toReal)⁻¹ * ∫ z in dyadicCell M n a S, f.toFun z) *
                        (Real.sqrt (volume (dyadicCell M n a S)).toReal)⁻¹
                      = ((Real.sqrt (volume (dyadicCell M n a S)).toReal)⁻¹ *
                          (Real.sqrt (volume (dyadicCell M n a S)).toReal)⁻¹) * ∫ z in dyadicCell M n a S, f.toFun z := by ring
                    _ = _ := by rw [hsqinv]
                · intro b _ hba
                  have hnb : y ∉ dyadicCell M n b S := Set.disjoint_left.mp (dyadicCell_disjoint M n hba.symm S) hya
                  simp [hnb]
                · intro hna; exact absurd ha_pos hna
              rw [hsum_single]
              have hQ_meas := measurableSet_dyadicCell M n a hS_open.measurableSet
              have hQ_fin : volume (dyadicCell M n a S) < ⊤ :=
                lt_of_le_of_lt (measure_mono fun _ h => h.1) hS_fin
              have hfy_avg : f.toFun y = ((volume (dyadicCell M n a S)).toReal)⁻¹ *
                  ∫ _z in dyadicCell M n a S, f.toFun y := by
                rw [setIntegral_const, smul_eq_mul, Measure.real, ← mul_assoc,
                  inv_mul_cancel₀ hvol_pos.ne', one_mul]
              rw [hfy_avg, ← mul_sub, ← integral_sub
                (f.contDiff.continuous.integrable_of_hasCompactSupport f.hasCompactSupport).integrableOn
                (integrableOn_const (C := f.toFun y) hQ_fin.ne),
                abs_mul, abs_of_pos (inv_pos.mpr hvol_pos)]
              calc ((volume (dyadicCell M n a S)).toReal)⁻¹ * |∫ z in dyadicCell M n a S, (f.toFun z - f.toFun y)|
                  ≤ ((volume (dyadicCell M n a S)).toReal)⁻¹ * ∫ z in dyadicCell M n a S, |f.toFun z - f.toFun y| :=
                    mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (inv_nonneg.mpr hvol_pos.le)
                _ ≤ ((volume (dyadicCell M n a S)).toReal)⁻¹ * ∫ _z in dyadicCell M n a S, η := by
                    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hvol_pos.le)
                    refine setIntegral_mono_on
                      ((f.contDiff.continuous.integrable_of_hasCompactSupport f.hasCompactSupport).integrableOn.sub
                        (integrableOn_const (C := f.toFun y) hQ_fin.ne)).norm
                      (integrableOn_const (C := η) hQ_fin.ne) hQ_meas fun z hz => ?_
                    have hdist : dist z y < δ := (dyadicCell_diam M n a S hz hya).trans_lt hdiam_lt
                    exact (by simpa [Real.dist_eq] using hδ_uc hdist : |f.toFun z - f.toFun y| < η).le
                _ = η := by
                    rw [setIntegral_const, smul_eq_mul, Measure.real, ← mul_assoc,
                      inv_mul_cancel₀ hvol_pos.ne', one_mul]
            · rw [Set.indicator_of_notMem hyS]
              have hf0 : f.toFun y = 0 := by
                by_contra hne; exact hyS (f.tsupport_subset (subset_tsupport _ hne))
              have hsum0 : ∑ a ∈ dyadicPosIdx M n S, ⟪dyadicUnit M n hS_open.measurableSet hS_fin a, toL2Section f⟫ *
                  (dyadicCell M n a S).indicator (fun _ => (Real.sqrt (volume (dyadicCell M n a S)).toReal)⁻¹) y = 0 :=
                Finset.sum_eq_zero fun a _ => by
                  have hnot : y ∉ dyadicCell M n a S := fun h => hyS h.1
                  simp [hnot]
              rw [hf0, hsum0]; norm_num
        _ = (volume S).toReal * η ^ 2 := by
            rw [integral_indicator_const _ hS_open.measurableSet, smul_eq_mul, Measure.real]
    have hlt : (volume S).toReal * η ^ 2 < ε ^ 2 := by
      have hsq_le : (volume S).toReal < (Real.sqrt (volume S).toReal + 1) ^ 2 := by
        rw [add_sq, Real.sq_sqrt ENNReal.toReal_nonneg]; linarith [Real.sqrt_nonneg (volume S).toReal]
      have hη_sq : (Real.sqrt (volume S).toReal + 1) ^ 2 * η ^ 2 = ε ^ 2 := by
        dsimp [η]; field_simp [(by positivity : (0 : ℝ) < Real.sqrt (volume S).toReal + 1).ne']
      nlinarith [sq_pos_of_pos hη]
    nlinarith [norm_nonneg (dyadicProj M n hS_open.measurableSet hS_fin (toL2Section f) - toL2Section f)]
  -- Step 2: Density upgrade from TestFnPlane to all x : L2Section k S
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨f, _, hf⟩ := exists_testFnPlane_approx hS_open x (ε := ε / 3) (by positivity)
  have htf := Metric.tendsto_atTop.mp (htest f) (ε / 3) (by positivity)
  obtain ⟨N, hN⟩ := htf
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm]
  have htri : ‖dyadicProj M n hS_open.measurableSet hS_fin x - x‖ ≤
      ‖dyadicProj M n hS_open.measurableSet hS_fin (x - toL2Section f)‖ +
      ‖dyadicProj M n hS_open.measurableSet hS_fin (toL2Section f) - toL2Section f‖ +
      ‖toL2Section f - x‖ := by
    have heq : dyadicProj M n hS_open.measurableSet hS_fin x - x =
        dyadicProj M n hS_open.measurableSet hS_fin (x - toL2Section f) +
        ((dyadicProj M n hS_open.measurableSet hS_fin (toL2Section f) - toL2Section f) +
          (toL2Section f - x)) := by rw [map_sub]; abel
    rw [heq]
    linarith [norm_add_le (dyadicProj M n hS_open.measurableSet hS_fin (x - toL2Section f))
        ((dyadicProj M n hS_open.measurableSet hS_fin (toL2Section f) - toL2Section f) + (toL2Section f - x)),
      norm_add_le (dyadicProj M n hS_open.measurableSet hS_fin (toL2Section f) - toL2Section f) (toL2Section f - x)]
  have h1 : ‖dyadicProj M n hS_open.measurableSet hS_fin (x - toL2Section f)‖ ≤ ‖toL2Section f - x‖ := by
    rw [norm_sub_rev (toL2Section f) x]; exact norm_dyadicProj_le M n hS_open.measurableSet hS_fin _
  have h2 : ‖dyadicProj M n hS_open.measurableSet hS_fin (toL2Section f) - toL2Section f‖ < ε / 3 := by
    simpa [dist_eq_norm] using hN n hn
  linarith

/-! ### Iterated kernel `iterKernelOn` and Schatten bounds for symmetric double operators -/

/-- Recursively iterated kernel integral on a set `S`:
`iterKernelOn S G 0 y y' = G y y'`,
`iterKernelOn S G (m + 1) y y' = ∫ z in S, G y z * iterKernelOn S G m z y'`. -/
def iterKernelOn {k : ℕ} (S : Set (Euc k)) (G : Euc k → Euc k → ℝ) : ℕ → Euc k → Euc k → ℝ
  | 0, y, y' => G y y'
  | m + 1, y, y' => ∫ z in S, G y z * iterKernelOn S G m z y'

lemma iterKernelOn_props {k : ℕ} {S : Set (Euc k)} (hS : MeasurableSet S) (hS_fin : volume S < ⊤)
    {G : Euc k → Euc k → ℝ} (hG_meas : Measurable (Function.uncurry G))
    {C : ℝ} (hC : 0 ≤ C) (hG_nn : ∀ y y', 0 ≤ G y y') (hG_le : ∀ y y', G y y' ≤ C) :
    ∀ m : ℕ,
      Measurable (Function.uncurry (iterKernelOn S G m)) ∧
      (∀ y y', 0 ≤ iterKernelOn S G m y y') ∧
      (∀ y y', iterKernelOn S G m y y' ≤ C ^ (m + 1) * (volume S).toReal ^ m) := by
  intro m
  induction m with
  | zero =>
    refine ⟨hG_meas, hG_nn, fun y y' => by simpa [iterKernelOn] using hG_le y y'⟩
  | succ m ih =>
    obtain ⟨hm_meas, hm_nn, hm_le⟩ := ih
    have hmeas : Measurable (Function.uncurry (iterKernelOn S G (m + 1))) :=
      (stronglyMeasurable_setIntegral_right hS
        (F := fun (p : Euc k × Euc k) z => G p.1 z * iterKernelOn S G m z p.2)
        ((hG_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
          (hm_meas.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))))).measurable
    refine ⟨hmeas, fun y y' => ?_, fun y y' => ?_⟩
    · exact setIntegral_nonneg hS fun z _ => mul_nonneg (hG_nn y z) (hm_nn z y')
    · have hInt : IntegrableOn (fun z => G y z * iterKernelOn S G m z y') S := by
        refine (integrableOn_const (C := C * (C ^ (m + 1) * (volume S).toReal ^ m)) hS_fin.ne).mono' ?_ ?_
        · exact ((hG_meas.comp (measurable_const.prodMk measurable_id)).mul
            (hm_meas.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
        · exact Eventually.of_forall fun z => by
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hG_nn y z) (hm_nn z y'))]
            exact mul_le_mul (hG_le y z) (hm_le z y') (hm_nn z y') hC
      calc ∫ z in S, G y z * iterKernelOn S G m z y'
          ≤ ∫ _z in S, C * (C ^ (m + 1) * (volume S).toReal ^ m) :=
            setIntegral_mono_on hInt (integrableOn_const hS_fin.ne) hS fun z _ =>
              mul_le_mul (hG_le y z) (hm_le z y') (hm_nn z y') hC
        _ = (volume S).toReal * (C * (C ^ (m + 1) * (volume S).toReal ^ m)) := by
            rw [setIntegral_const, smul_eq_mul, Measure.real]
        _ = C ^ (m + 1 + 1) * (volume S).toReal ^ (m + 1) := by ring

lemma iterKernelOn_mono {k : ℕ} {S : Set (Euc k)} (hS : MeasurableSet S) (hS_fin : volume S < ⊤)
    {G₁ G₂ : Euc k → Euc k → ℝ}
    (h1_meas : Measurable (Function.uncurry G₁)) (h2_meas : Measurable (Function.uncurry G₂))
    {C : ℝ} (hC : 0 ≤ C)
    (h1_nn : ∀ y y', 0 ≤ G₁ y y') (h2_nn : ∀ y y', 0 ≤ G₂ y y')
    (h2_le : ∀ y y', G₂ y y' ≤ C) (h12 : ∀ y y', G₁ y y' ≤ G₂ y y') :
    ∀ m y y', iterKernelOn S G₁ m y y' ≤ iterKernelOn S G₂ m y y' := by
  have h1_le : ∀ y y', G₁ y y' ≤ C := fun y y' => (h12 y y').trans (h2_le y y')
  intro m
  induction m with
  | zero => exact h12
  | succ m ih =>
    intro y y'
    obtain ⟨hm1_meas, hm1_nn, hm1_le⟩ := iterKernelOn_props hS hS_fin h1_meas hC h1_nn h1_le m
    obtain ⟨hm2_meas, hm2_nn, hm2_le⟩ := iterKernelOn_props hS hS_fin h2_meas hC h2_nn h2_le m
    have hInt1 : IntegrableOn (fun z => G₁ y z * iterKernelOn S G₁ m z y') S :=
      (integrableOn_const (C := C * (C ^ (m + 1) * (volume S).toReal ^ m)) hS_fin.ne).mono'
        ((h1_meas.comp (measurable_const.prodMk measurable_id)).mul
          (hm1_meas.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
        (Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (h1_nn y z) (hm1_nn z y'))]
          exact mul_le_mul (h1_le y z) (hm1_le z y') (hm1_nn z y') hC)
    have hInt2 : IntegrableOn (fun z => G₂ y z * iterKernelOn S G₂ m z y') S :=
      (integrableOn_const (C := C * (C ^ (m + 1) * (volume S).toReal ^ m)) hS_fin.ne).mono'
        ((h2_meas.comp (measurable_const.prodMk measurable_id)).mul
          (hm2_meas.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
        (Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (h2_nn y z) (hm2_nn z y'))]
          exact mul_le_mul (h2_le y z) (hm2_le z y') (hm2_nn z y') hC)
    exact setIntegral_mono_on hInt1 hInt2 hS fun z _ =>
      mul_le_mul (h12 y z) (ih z y') (hm1_nn z y') (h2_nn y z)

lemma iterKernelOn_assoc {k : ℕ} {S : Set (Euc k)} (hS : MeasurableSet S) (hS_fin : volume S < ⊤)
    {G : Euc k → Euc k → ℝ} (hG_meas : Measurable (Function.uncurry G))
    {C : ℝ} (hC : 0 ≤ C) (hG_nn : ∀ y y', 0 ≤ G y y') (hG_le : ∀ y y', G y y' ≤ C) :
    ∀ a b y y', ∫ z in S, iterKernelOn S G a y z * iterKernelOn S G b z y' =
      iterKernelOn S G (a + b + 1) y y' := by
  intro a
  induction a with
  | zero =>
    intro b y y'
    simp [iterKernelOn]
  | succ a ih =>
    intro b y y'
    obtain ⟨ha_meas, ha_nn, ha_le⟩ := iterKernelOn_props hS hS_fin hG_meas hC hG_nn hG_le a
    obtain ⟨hb_meas, hb_nn, hb_le⟩ := iterKernelOn_props hS hS_fin hG_meas hC hG_nn hG_le b
    have hFub : Integrable (fun p : Euc k × Euc k =>
        G y p.2 * (iterKernelOn S G a p.2 p.1 * iterKernelOn S G b p.1 y'))
        ((volume.restrict S).prod (volume.restrict S)) := by
      have hfin_prod : ((volume.restrict S).prod (volume.restrict S)) Set.univ < ⊤ := by
        rw [← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ]
        exact ENNReal.mul_lt_top hS_fin hS_fin
      haveI : IsFiniteMeasure ((volume.restrict S).prod (volume.restrict S)) := ⟨hfin_prod⟩
      refine (integrable_const (c := C * (C ^ (a + 1) * (volume S).toReal ^ a * (C ^ (b + 1) * (volume S).toReal ^ b)))).mono' ?_ ?_
      · exact ((hG_meas.comp (measurable_const.prodMk measurable_snd)).mul
          ((ha_meas.comp (measurable_snd.prodMk measurable_fst)).mul
            (hb_meas.comp (measurable_fst.prodMk measurable_const)))).aestronglyMeasurable
      · exact Eventually.of_forall fun p => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hG_nn y p.2) (mul_nonneg (ha_nn p.2 p.1) (hb_nn p.1 y')))]
          exact mul_le_mul (hG_le y p.2) (mul_le_mul (ha_le p.2 p.1) (hb_le p.1 y') (hb_nn p.1 y') (by positivity))
            (mul_nonneg (ha_nn p.2 p.1) (hb_nn p.1 y')) hC
    have hrew1 : ∀ z : Euc k, iterKernelOn S G (a + 1) y z * iterKernelOn S G b z y' =
        ∫ w in S, G y w * (iterKernelOn S G a w z * iterKernelOn S G b z y') := fun z => by
      dsimp only [iterKernelOn]
      rw [← integral_mul_const]
      congr 1; ext w; ring
    simp_rw [hrew1]
    rw [MeasureTheory.integral_integral_swap hFub]
    have hrew2 : ∀ w : Euc k,
        (∫ z in S, G y w * (iterKernelOn S G a w z * iterKernelOn S G b z y')) =
        G y w * iterKernelOn S G (a + b + 1) w y' := fun w => by
      rw [integral_const_mul, ih b w y']
    simp_rw [hrew2]
    have heq_idx : a + 1 + b + 1 = (a + b + 1) + 1 := by omega
    rw [heq_idx]; rfl

lemma iterKernelOn_symm {k : ℕ} {S : Set (Euc k)} (hS : MeasurableSet S) (hS_fin : volume S < ⊤)
    {G : Euc k → Euc k → ℝ} (hG_meas : Measurable (Function.uncurry G))
    {C : ℝ} (hC : 0 ≤ C) (hG_nn : ∀ y y', 0 ≤ G y y') (hG_le : ∀ y y', G y y' ≤ C)
    (hG_sym : ∀ y y', G y y' = G y' y) :
    ∀ m y y', iterKernelOn S G m y y' = iterKernelOn S G m y' y := by
  intro m
  induction m with
  | zero => exact hG_sym
  | succ m ih =>
    intro y y'
    have h1 := (iterKernelOn_assoc hS hS_fin hG_meas hC hG_nn hG_le m 0 y' y).symm
    have hidx : m + 0 + 1 = m + 1 := by omega
    rw [hidx] at h1
    rw [h1]
    dsimp only [iterKernelOn]
    refine setIntegral_congr_fun hS fun z _ => ?_
    rw [hG_sym y z, ih z y', mul_comm]

/-- Helper: measurable kernel representation and full `L²` / iterated-power action for
`B = symmDoubleOp E l hl O`. -/
private lemma symmDoubleOp_kernel_action {k : ℕ} (hk : 1 ≤ k) {E l : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) {O : Set (SlabPoint k)} (hO : IsBoundedOpenSlab k l O) :
    let S := sectionAt O 0
    let G := fun y y' : Euc k => freeKernel k E l (y - y')
    let B := symmDoubleOp E l hl O
    ∃ K : Euc k → Euc k → ℝ,
      Measurable (Function.uncurry K) ∧
      (∀ y y', 0 ≤ K y y') ∧
      (∀ y y', K y y' ≤ G y y') ∧
      (∀ f : L2Section k S, ((B f : L2Section k S) : Euc k → ℝ) =ᵐ[volume]
        fun y => ∫ y' in S, K y y' * (f : Euc k → ℝ) y') ∧
      (∀ (m : ℕ) (f : L2Section k S), (((B ^ (m + 1)) f : L2Section k S) : Euc k → ℝ) =ᵐ[volume]
        fun y => ∫ y' in S, iterKernelOn S K m y y' * (f : Euc k → ℝ) y') := by
  intro S G B
  have hOs : IsBoundedOpenSlab k l (doubleLower l O) := isBoundedOpenSlab_doubleLower hl hO
  obtain ⟨hS_open, hS_fin⟩ := sectionAt_isOpen_and_finite hO ⟨le_rfl, hl.le⟩
  have hS_meas : MeasurableSet S := hS_open.measurableSet
  obtain ⟨K0, hK0_meas, hK0_bd, hK0_pair⟩ := exists_transmissionOp_kernel hk hl hE hOs
  let K : Euc k → Euc k → ℝ := fun y y' => if y ∈ S ∧ y' ∈ S then K0 y y' else 0
  have hK_meas : Measurable (Function.uncurry K) :=
    Measurable.ite (hS_meas.prod hS_meas) hK0_meas measurable_const
  have hK_nn : ∀ y y', 0 ≤ K y y' := fun y y' => by
    dsimp [K]; split_ifs
    · exact (hK0_bd y y').1
    · exact le_rfl
  have hK_le_G : ∀ y y', K y y' ≤ G y y' := fun y y' => by
    dsimp [K, G]; split_ifs
    · exact (hK0_bd y y').2
    · exact freeKernel_nonneg hk hl hE (y - y')
  have hG_le : ∀ y y', G y y' ≤ freeKernel k E l 0 := fun y y' =>
    (le_abs_self _).trans (freeKernel_le_zero hl hE (y - y'))
  have hK_le_C : ∀ y y', K y y' ≤ freeKernel k E l 0 := fun y y' => (hK_le_G y y').trans (hG_le y y')
  have hC0 : 0 ≤ freeKernel k E l 0 := (freeKernel_zero_pos hl hE).le
  have hK_zero_out : ∀ y y', y ∉ S ∨ y' ∉ S → K y y' = 0 := fun y y' h => by
    dsimp [K]; split_ifs with h1
    · rcases h with h | h <;> exact (h (by tauto)).elim
    · rfl
  have hB_apply_ae : ∀ f : L2Section k S,
      ((B f : L2Section k S) : Euc k → ℝ) =ᵐ[volume]
        fun y => ∫ y' in S, K y y' * (f : Euc k → ℝ) y' := by
    intro f
    -- First show ⟪g, B f⟫ = ∫ y in S, g y * ∫ y' in S, K y y' * f y' for all f, g : L2Section k S!
    let hf_out : Euc k → ℝ := fun y => ∫ y' in S, K y y' * (f : Euc k → ℝ) y'
    have hhf_meas : StronglyMeasurable hf_out := by
      let fm : Euc k → ℝ := (Lp.aestronglyMeasurable (f : L2Plane k)).mk (f : Euc k → ℝ)
      have hfm_meas : Measurable fm := (Lp.aestronglyMeasurable (f : L2Plane k)).stronglyMeasurable_mk.measurable
      have hfm_ae : (f : Euc k → ℝ) =ᵐ[volume] fm := (Lp.aestronglyMeasurable (f : L2Plane k)).ae_eq_mk
      have hsm : StronglyMeasurable (fun y : Euc k => ∫ z in S, K y z * fm z) :=
        stronglyMeasurable_setIntegral_right hS_meas (hK_meas.mul (hfm_meas.comp measurable_snd))
      have heq_f : (fun y : Euc k => ∫ z in S, K y z * fm z) = hf_out := by
        ext y; dsimp [hf_out]
        refine setIntegral_congr_ae hS_meas ?_
        filter_upwards [hfm_ae] with z hz _; rw [hz]
      rw [← heq_f]; exact hsm
    have hhf_bd : ∀ y : Euc k, |hf_out y| ≤ freeKernel k E l 0 * Real.sqrt (volume S).toReal * ‖f‖ := fun y => by
      dsimp [hf_out]
      have hL1 := integral_abs_le_sqrt_area_mul_norm hS_fin hS_meas f
      have hint1 : IntegrableOn (fun y' => K y y' * (f : Euc k → ℝ) y') S :=
        (hL1.1.const_mul (freeKernel k E l 0)).integrableOn.mono'
          ((hK_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable.mul
            (Lp.aestronglyMeasurable (f : L2Plane k)).restrict)
          (Eventually.of_forall fun y' => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nn y y')]
            exact mul_le_mul_of_nonneg_right (hK_le_C y y') (abs_nonneg _))
      calc |∫ y' in S, K y y' * (f : Euc k → ℝ) y'|
          ≤ ∫ y' in S, |K y y' * (f : Euc k → ℝ) y'| := abs_integral_le_integral_abs
        _ ≤ ∫ y' in S, freeKernel k E l 0 * |(f : Euc k → ℝ) y'| :=
            setIntegral_mono_on hint1.norm (hL1.1.const_mul (freeKernel k E l 0)).integrableOn hS_meas fun y' _ => by
              rw [abs_mul, abs_of_nonneg (hK_nn y y')]
              exact mul_le_mul_of_nonneg_right (hK_le_C y y') (abs_nonneg _)
        _ ≤ ∫ y' : Euc k, freeKernel k E l 0 * |(f : Euc k → ℝ) y'| :=
            setIntegral_le_integral (hL1.1.const_mul _) (Eventually.of_forall fun _ => by positivity)
        _ = freeKernel k E l 0 * ∫ y' : Euc k, |(f : Euc k → ℝ) y'| := integral_const_mul _ _
        _ ≤ freeKernel k E l 0 * (Real.sqrt (volume S).toReal * ‖f‖) :=
            mul_le_mul_of_nonneg_left hL1.2 hC0
        _ = freeKernel k E l 0 * Real.sqrt (volume S).toReal * ‖f‖ := by ring
    have hhf_zero : ∀ y ∉ S, hf_out y = 0 := fun y hy => by
      dsimp [hf_out]; refine setIntegral_eq_zero_of_forall_eq_zero fun y' _ => by
        rw [hK_zero_out y y' (Or.inl hy), zero_mul]
    have hhf_memLp : MemLp hf_out 2 (volume : Measure (Euc k)) := by
      refine (memLp_indicator_const 2 hS_meas.nullMeasurableSet
        (freeKernel k E l 0 * Real.sqrt (volume S).toReal * ‖f‖) (Or.inr hS_fin.ne)).mono'
        hhf_meas.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs]
      by_cases hy : y ∈ S
      · rw [Set.indicator_of_mem hy]; exact hhf_bd y
      · rw [Set.indicator_of_notMem hy, hhf_zero y hy, abs_zero]
    let outSec : L2Section k S := ⟨hhf_memLp.toLp hf_out, by
      show ∀ᵐ y ∂volume, y ∉ S → (hhf_memLp.toLp hf_out : Euc k → ℝ) y = 0
      filter_upwards [MemLp.coeFn_toLp hhf_memLp] with y hy hyS
      rw [hy, hhf_zero y hyS]⟩
    -- Show B f = outSec by checking ⟪toL2Section g, B f⟫ = ⟪toL2Section g, outSec⟫ for all g : TestFnPlane k S
    -- (and first for f = toL2Section f₀, then by continuity in f!)
    have hpair_test : ∀ (f₀ g₀ : TestFnPlane k S),
        ⟪toL2Section g₀, B (toL2Section f₀)⟫ =
          ∫ y : Euc k, g₀.toFun y * ∫ y' in S, K y y' * f₀.toFun y' := by
      intro f₀ g₀
      have hS0_eq : sectionAt (doubleLower l O) 0 = S := sectionAt_doubleLower_zero hl O
      have hSl_eq : sectionAt (doubleLower l O) l = S := sectionAt_doubleLower_top hl O
      let fOs : TestFnPlane k (sectionAt (doubleLower l O) 0) :=
        ⟨f₀.toFun, f₀.contDiff, f₀.hasCompactSupport, hS0_eq.symm ▸ f₀.tsupport_subset⟩
      let gOs : TestFnPlane k (sectionAt (doubleLower l O) l) :=
        ⟨g₀.toFun, g₀.contDiff, g₀.hasCompactSupport, hSl_eq.symm ▸ g₀.tsupport_subset⟩
      have h1 : ⟪toL2Section g₀, B (toL2Section f₀)⟫ =
          ⟪toL2Section gOs, transmissionOp k E l (doubleLower l O) (toL2Section fOs)⟫ := by
        change ⟪toL2Section g₀, castL2SectionCLM hSl_eq
          (transmissionOp k E l (doubleLower l O) (castL2SectionCLM hS0_eq.symm (toL2Section f₀)))⟫ = _
        rw [show castL2SectionCLM hS0_eq.symm (toL2Section f₀) = toL2Section fOs from
            castL2Section_toL2Section hS0_eq.symm f₀]
        have hg_c : toL2Section g₀ = castL2Section hSl_eq (toL2Section gOs) := by
          rw [castL2Section_toL2Section]
        conv_lhs => rw [hg_c]
        exact (castL2Section hSl_eq).inner_map_map (toL2Section gOs) _
      rw [h1, hK0_pair fOs gOs]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only
      by_cases hy : y ∈ S
      · change g₀.toFun y * _ = g₀.toFun y * _
        congr 1
        rw [← integral_indicator hS_meas]
        refine integral_congr_ae (Eventually.of_forall fun y' => ?_)
        by_cases hy' : y' ∈ S
        · rw [Set.indicator_of_mem hy']; dsimp only [fOs]; simp [K, hy, hy']
        · rw [Set.indicator_of_notMem hy']
          have hf0 : f₀.toFun y' = 0 := by by_contra hne; exact hy' (f₀.tsupport_subset (subset_tsupport _ hne))
          dsimp only [fOs]; simp [hf0]
      · have hg0 : g₀.toFun y = 0 := by by_contra hne; exact hy (g₀.tsupport_subset (subset_tsupport _ hne))
        change g₀.toFun y * _ = g₀.toFun y * _
        simp [hg0]
    -- Show B f = outSec
    have hBeq : B f = outSec := by
      -- Build the CLM K_op : f ↦ outSec and apply clm_ext_on_testFnPlane!
      -- Even simpler: prove ⟪toL2Section g₀, B f⟫ = ⟪toL2Section g₀, outSec⟫ by approximating f!
      apply ext_inner_left ℝ
      intro y
      have htest_g : ∀ g₀ : TestFnPlane k S, ⟪toL2Section g₀, B f⟫ = ⟪toL2Section g₀, outSec⟫ := by
        intro g₀
        choose fn _ hfn using fun n : ℕ => exists_testFnPlane_approx hS_open f (ε := 1 / ((n : ℝ) + 1)) (by positivity)
        have hfn_t : Tendsto (fun n => toL2Section (fn n)) atTop (nhds f) := by
          rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / ε)
          refine ⟨N₀, fun n hn => ?_⟩; rw [dist_eq_norm]
          exact (hfn n).trans (by
            have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N₀ : ℝ) + 1) := by gcongr
            have h2 : 1 / ε < (N₀ : ℝ) + 1 := lt_trans hN₀ (by linarith)
            exact h1.trans_lt ((div_lt_iff₀ (by positivity)).mpr (by have := (div_lt_iff₀ hε).mp h2; linarith)))
        have hlimL : Tendsto (fun n => ⟪toL2Section g₀, B (toL2Section (fn n))⟫) atTop (nhds ⟪toL2Section g₀, B f⟫) :=
          Filter.Tendsto.inner (𝕜 := ℝ) tendsto_const_nhds ((B.continuous.tendsto f).comp hfn_t)
        have hlimR : Tendsto (fun n => ∫ y : Euc k, g₀.toFun y * ∫ y' in S, K y y' * (fn n).toFun y')
            atTop (nhds ⟪toL2Section g₀, outSec⟫) := by
          have hout_eq : ⟪toL2Section g₀, outSec⟫ = ∫ y : Euc k, g₀.toFun y * hf_out y := by
            rw [inner_L2Section_eq]
            refine integral_congr_ae ?_
            filter_upwards [toL2Section_coeFn g₀, MemLp.coeFn_toLp hhf_memLp] with z h1 h2
            rw [h1, h2]
          rw [hout_eq]
          rw [Metric.tendsto_atTop]; intro ε hε
          set M := (freeKernel k E l 0 * Real.sqrt (volume S).toReal * ∫ z : Euc k, |g₀.toFun z|) + 1
          have hM : 0 < M := by positivity
          obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hfn_t (ε / M) (div_pos hε hM)
          refine ⟨N₀, fun n hn => ?_⟩
          rw [Real.dist_eq]
          have hdiff_pt : ∀ z : Euc k,
              |(∫ y' in S, K z y' * (fn n).toFun y') - hf_out z| ≤
                freeKernel k E l 0 * Real.sqrt (volume S).toReal * ‖toL2Section (fn n) - f‖ := fun z => by
            have h1 : (∫ y' in S, K z y' * (fn n).toFun y') - hf_out z =
                ∫ y' in S, K z y' * ((toL2Section (fn n) - f : L2Section k S) : Euc k → ℝ) y' := by
              have hfn_ae : ∫ y' in S, K z y' * (fn n).toFun y' =
                  ∫ y' in S, K z y' * ((toL2Section (fn n) : L2Section k S) : Euc k → ℝ) y' :=
                setIntegral_congr_ae hS_meas ((toL2Section_coeFn (fn n)).mono fun _ h _ => by rw [h])
              have hI1 : IntegrableOn (fun y' => K z y' * ((toL2Section (fn n) : L2Section k S) : Euc k → ℝ) y') S :=
                ((integral_abs_le_sqrt_area_mul_norm hS_fin hS_meas _).1.const_mul (freeKernel k E l 0)).integrableOn.mono'
                  ((hK_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable.mul
                    (Lp.aestronglyMeasurable (toL2Section (fn n) : L2Plane k)).restrict)
                  (Eventually.of_forall fun y' => by
                    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nn z y')]
                    exact mul_le_mul_of_nonneg_right (hK_le_C z y') (abs_nonneg _))
              have hI2 : IntegrableOn (fun y' => K z y' * (f : Euc k → ℝ) y') S :=
                ((integral_abs_le_sqrt_area_mul_norm hS_fin hS_meas _).1.const_mul (freeKernel k E l 0)).integrableOn.mono'
                  ((hK_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable.mul
                    (Lp.aestronglyMeasurable (f : L2Plane k)).restrict)
                  (Eventually.of_forall fun y' => by
                    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nn z y')]
                    exact mul_le_mul_of_nonneg_right (hK_le_C z y') (abs_nonneg _))
              rw [hfn_ae]; dsimp [hf_out]
              rw [← integral_sub hI1 hI2]
              refine setIntegral_congr_ae hS_meas ?_
              filter_upwards [Lp.coeFn_sub (toL2Section (fn n) : L2Plane k) (f : L2Plane k)] with y' hy' _
              change K z y' * ((toL2Section (fn n) : L2Plane k) y') - K z y' * ((f : L2Plane k) y') =
                K z y' * (((toL2Section (fn n) : L2Plane k) - (f : L2Plane k)) y')
              rw [hy', Pi.sub_apply]; ring
            rw [h1]
            have hL1 := integral_abs_le_sqrt_area_mul_norm hS_fin hS_meas (toL2Section (fn n) - f)
            have hId : IntegrableOn (fun y' => K z y' * ((toL2Section (fn n) - f : L2Section k S) : Euc k → ℝ) y') S :=
              (hL1.1.const_mul (freeKernel k E l 0)).integrableOn.mono'
                ((hK_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable.mul
                  (Lp.aestronglyMeasurable ((toL2Section (fn n) - f : L2Section k S) : L2Plane k)).restrict)
                (Eventually.of_forall fun y' => by
                  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nn z y')]
                  exact mul_le_mul_of_nonneg_right (hK_le_C z y') (abs_nonneg _))
            calc |∫ y' in S, K z y' * ((toL2Section (fn n) - f : L2Section k S) : Euc k → ℝ) y'|
                ≤ ∫ y' in S, |K z y' * ((toL2Section (fn n) - f : L2Section k S) : Euc k → ℝ) y'| :=
                  abs_integral_le_integral_abs
              _ ≤ ∫ y' in S, freeKernel k E l 0 * |((toL2Section (fn n) - f : L2Section k S) : Euc k → ℝ) y'| :=
                  setIntegral_mono_on hId.norm (hL1.1.const_mul _).integrableOn hS_meas fun y' _ => by
                    rw [abs_mul, abs_of_nonneg (hK_nn z y')]
                    exact mul_le_mul_of_nonneg_right (hK_le_C z y') (abs_nonneg _)
              _ ≤ ∫ y' : Euc k, freeKernel k E l 0 * |((toL2Section (fn n) - f : L2Section k S) : Euc k → ℝ) y'| :=
                  setIntegral_le_integral (hL1.1.const_mul _) (Eventually.of_forall fun _ => by positivity)
              _ = freeKernel k E l 0 * ∫ y' : Euc k, |((toL2Section (fn n) - f : L2Section k S) : Euc k → ℝ) y'| :=
                  integral_const_mul _ _
              _ ≤ freeKernel k E l 0 * (Real.sqrt (volume S).toReal * ‖toL2Section (fn n) - f‖) :=
                  mul_le_mul_of_nonneg_left hL1.2 hC0
              _ = _ := by ring
          have hg_abs_int : Integrable (fun z : Euc k => |g₀.toFun z|) :=
            g₀.contDiff.continuous.abs.integrable_of_hasCompactSupport (g₀.hasCompactSupport.comp_left abs_zero)
          have hI_fn : Integrable (fun z : Euc k => g₀.toFun z * ∫ y' in S, K z y' * (fn n).toFun y') := by
            have hsm_fn : StronglyMeasurable (fun z : Euc k => ∫ y' in S, K z y' * (fn n).toFun y') :=
              stronglyMeasurable_setIntegral_right hS_meas
                (hK_meas.mul ((fn n).contDiff.continuous.measurable.comp measurable_snd))
            refine (hg_abs_int.const_mul (freeKernel k E l 0 * ∫ y' : Euc k, |(fn n).toFun y'|)).mono'
              (g₀.contDiff.continuous.aestronglyMeasurable.mul hsm_fn.aestronglyMeasurable) (Eventually.of_forall fun z => ?_)
            rw [Real.norm_eq_abs, abs_mul, mul_comm (freeKernel k E l 0 * _)]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have hfni : Integrable (fun y' : Euc k => |(fn n).toFun y'|) volume :=
              (fn n).contDiff.continuous.abs.integrable_of_hasCompactSupport ((fn n).hasCompactSupport.comp_left abs_zero)
            have hIn : IntegrableOn (fun y' => K z y' * (fn n).toFun y') S :=
              (hfni.const_mul (freeKernel k E l 0)).integrableOn.mono'
                ((hK_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable.mul
                  (fn n).contDiff.continuous.aestronglyMeasurable)
                (Eventually.of_forall fun y' => by
                  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nn z y')]
                  exact mul_le_mul_of_nonneg_right (hK_le_C z y') (abs_nonneg _))
            calc |∫ y' in S, K z y' * (fn n).toFun y'|
                ≤ ∫ y' in S, |K z y' * (fn n).toFun y'| := abs_integral_le_integral_abs
              _ ≤ ∫ y' in S, freeKernel k E l 0 * |(fn n).toFun y'| :=
                  setIntegral_mono_on hIn.norm (hfni.const_mul _).integrableOn hS_meas fun y' _ => by
                    rw [abs_mul, abs_of_nonneg (hK_nn z y')]
                    exact mul_le_mul_of_nonneg_right (hK_le_C z y') (abs_nonneg _)
              _ ≤ ∫ y' : Euc k, freeKernel k E l 0 * |(fn n).toFun y'| :=
                  setIntegral_le_integral (hfni.const_mul _) (Eventually.of_forall fun _ => by positivity)
              _ = freeKernel k E l 0 * ∫ y' : Euc k, |(fn n).toFun y'| := integral_const_mul _ _
          have hI_f : Integrable (fun z : Euc k => g₀.toFun z * hf_out z) :=
            (hg_abs_int.const_mul (freeKernel k E l 0 * Real.sqrt (volume S).toReal * ‖f‖)).mono'
              (g₀.contDiff.continuous.aestronglyMeasurable.mul hhf_meas.aestronglyMeasurable)
              (Eventually.of_forall fun z => by
                rw [Real.norm_eq_abs, abs_mul, mul_comm (_ * ‖f‖)]
                exact mul_le_mul_of_nonneg_left (hhf_bd z) (abs_nonneg _))
          rw [← integral_sub hI_fn hI_f]
          calc |∫ z : Euc k, (g₀.toFun z * (∫ y' in S, K z y' * (fn n).toFun y') - g₀.toFun z * hf_out z)|
              ≤ ∫ z : Euc k, |g₀.toFun z * ((∫ y' in S, K z y' * (fn n).toFun y') - hf_out z)| := by
                have hrew : (fun z : Euc k => g₀.toFun z * (∫ y' in S, K z y' * (fn n).toFun y') - g₀.toFun z * hf_out z) =
                    fun z => g₀.toFun z * ((∫ y' in S, K z y' * (fn n).toFun y') - hf_out z) := by ext z; ring
                rw [hrew]; exact abs_integral_le_integral_abs
            _ ≤ ∫ z : Euc k, |g₀.toFun z| * (freeKernel k E l 0 * Real.sqrt (volume S).toReal * ‖toL2Section (fn n) - f‖) := by
                refine integral_mono ?_ (hg_abs_int.mul_const _) fun z => ?_
                · exact ((hI_fn.sub hI_f).congr (Eventually.of_forall fun z => by
                    change g₀.toFun z * (∫ y' in S, K z y' * (fn n).toFun y') - g₀.toFun z * hf_out z = _
                    ring)).norm
                · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hdiff_pt z) (abs_nonneg _)
            _ = (freeKernel k E l 0 * Real.sqrt (volume S).toReal * ∫ z : Euc k, |g₀.toFun z|) *
                  ‖toL2Section (fn n) - f‖ := by rw [integral_mul_const]; ring
            _ ≤ M * ‖toL2Section (fn n) - f‖ := by nlinarith [norm_nonneg (toL2Section (fn n) - f)]
            _ < M * (ε / M) := mul_lt_mul_of_pos_left (by simpa [dist_eq_norm] using hN₀ n hn) hM
            _ = ε := mul_div_cancel₀ ε hM.ne'
        exact tendsto_nhds_unique hlimL (hlimR.congr fun n => (hpair_test (fn n) g₀).symm)
      by_contra hne
      set diff := |⟪y, B f⟫ - ⟪y, outSec⟫|
      have hdiff : 0 < diff := abs_pos.mpr (sub_ne_zero.mpr hne)
      set Kbd := ‖B f - outSec‖ + 1
      have hKbd : 0 < Kbd := by positivity
      obtain ⟨g₀, _, hg₀⟩ := exists_testFnPlane_approx hS_open y (ε := diff / (2 * Kbd)) (by positivity)
      have h1 : ⟪y, B f⟫ - ⟪y, outSec⟫ = -⟪toL2Section g₀ - y, B f - outSec⟫ := by
        rw [inner_sub_left, inner_sub_right, inner_sub_right, htest_g g₀]; ring
      have hle : diff ≤ ‖toL2Section g₀ - y‖ * ‖B f - outSec‖ := by
        show |⟪y, B f⟫ - ⟪y, outSec⟫| ≤ _; rw [h1, abs_neg]; exact abs_real_inner_le_norm _ _
      have hlt : ‖toL2Section g₀ - y‖ * ‖B f - outSec‖ < diff / 2 := by
        calc _ ≤ ‖toL2Section g₀ - y‖ * Kbd := mul_le_mul_of_nonneg_left (by dsimp [Kbd]; linarith) (norm_nonneg _)
          _ < (diff / (2 * Kbd)) * Kbd := mul_lt_mul_of_pos_right hg₀ hKbd
          _ = diff / 2 := by field_simp [hKbd.ne']
      linarith
    rw [hBeq]
    exact MemLp.coeFn_toLp hhf_memLp
  -- Action of B ^ (m + 1) via iterKernelOn S K m
  have hB_pow_ae : ∀ (m : ℕ) (f : L2Section k S),
      (((B ^ (m + 1)) f : L2Section k S) : Euc k → ℝ) =ᵐ[volume]
        fun y => ∫ y' in S, iterKernelOn S K m y y' * (f : Euc k → ℝ) y' := by
    intro m
    induction m with
    | zero => simpa [pow_one, iterKernelOn] using hB_apply_ae
    | succ m ih =>
      intro f
      have hstep : (B ^ (m + 2)) f = B ((B ^ (m + 1)) f) := by rw [pow_succ']; rfl
      rw [hstep]
      filter_upwards [hB_apply_ae ((B ^ (m + 1)) f)] with y hy
      rw [hy]
      have hsub_ae : ∫ z in S, K y z * (((B ^ (m + 1)) f : L2Section k S) : Euc k → ℝ) z =
          ∫ z in S, K y z * ∫ y' in S, iterKernelOn S K m z y' * (f : Euc k → ℝ) y' :=
        setIntegral_congr_ae hS_meas ((ih f).mono fun z hz _ => by rw [hz])
      rw [hsub_ae]
      obtain ⟨hm_meas, hm_nn, hm_le⟩ := iterKernelOn_props hS_meas hS_fin hK_meas hC0 hK_nn hK_le_C m
      have hFub : Integrable (fun p : Euc k × Euc k =>
          K y p.1 * (iterKernelOn S K m p.1 p.2 * (f : Euc k → ℝ) p.2))
          ((volume.restrict S).prod (volume.restrict S)) := by
        have hfL1 := (integral_abs_le_sqrt_area_mul_norm hS_fin hS_meas f).1.integrableOn (s := S)
        have hdom : Integrable (fun p : Euc k × Euc k =>
            (freeKernel k E l 0 * ((freeKernel k E l 0) ^ (m + 1) * (volume S).toReal ^ m)) *
              |(f : Euc k → ℝ) p.2|) ((volume.restrict S).prod (volume.restrict S)) := by
          have hconst : Integrable (fun _ : Euc k =>
              freeKernel k E l 0 * ((freeKernel k E l 0) ^ (m + 1) * (volume S).toReal ^ m)) (volume.restrict S) :=
            integrableOn_const hS_fin.ne
          exact hconst.mul_prod hfL1
        refine hdom.mono' ?_ (Eventually.of_forall fun p => ?_)
        · exact ((hK_meas.comp (measurable_const.prodMk measurable_fst)).aestronglyMeasurable.mul
            (hm_meas.aestronglyMeasurable.mul
              (((Lp.aestronglyMeasurable (f : L2Plane k)).restrict).comp_quasiMeasurePreserving
                Measure.quasiMeasurePreserving_snd)))
        · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hK_nn y p.1), abs_of_nonneg (hm_nn p.1 p.2), ← mul_assoc]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (hK_le_C y p.1) (hm_le p.1 p.2) (hm_nn p.1 p.2) hC0) (abs_nonneg _)
      have hrew1 : ∀ z : Euc k, K y z * ∫ y' in S, iterKernelOn S K m z y' * (f : Euc k → ℝ) y' =
          ∫ y' in S, K y z * (iterKernelOn S K m z y' * (f : Euc k → ℝ) y') := fun z =>
        (integral_const_mul _ _).symm
      simp_rw [hrew1]
      rw [MeasureTheory.integral_integral_swap hFub]
      refine setIntegral_congr_fun hS_meas fun y' _ => ?_
      dsimp only [iterKernelOn]
      rw [← integral_mul_const]
      congr 1; ext z; ring
  exact ⟨K, hK_meas, hK_nn, hK_le_G, hB_apply_ae, hB_pow_ae⟩

private lemma exists_dyadic_box_sectionAt {k : ℕ} {l : ℝ} (hl : 0 < l)
    {O : Set (SlabPoint k)} (hO : IsBoundedOpenSlab k l O) :
    ∃ M : ℕ, ∀ y ∈ sectionAt O 0, ∀ i : Fin k, -(M : ℝ) ≤ y i ∧ y i < (M : ℝ) := by
  have hS_bdd : Bornology.IsBounded (sectionAt O 0) := by
    obtain ⟨R, hR⟩ := hO.2.subset_closedBall ((0 : ℝ), (0 : Euc k))
    refine (Metric.isBounded_closedBall (x := (0 : Euc k)) (r := R)).subset fun y hy => ?_
    have hmem : ((0 : ℝ), y) ∈ O ∩ (Set.Icc 0 l ×ˢ (Set.univ : Set (Euc k))) :=
      ⟨hy, ⟨le_rfl, hl.le⟩, Set.mem_univ _⟩
    have h1 := hR hmem
    rw [Metric.mem_closedBall, show ((0 : ℝ), (0 : Euc k)) = (0 : SlabPoint k) from rfl,
      dist_zero_right, Prod.norm_def] at h1
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (le_max_right _ _).trans h1
  obtain ⟨R_S, hR_S⟩ := hS_bdd.subset_closedBall (0 : Euc k)
  obtain ⟨M, hM_gt⟩ := exists_nat_gt (max R_S 0 + 1)
  refine ⟨M, fun y hy i => ?_⟩
  have h1 : ‖y‖ ≤ R_S := by simpa [Metric.mem_closedBall, dist_zero_right] using hR_S hy
  have h2 : |y i| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y i
  have h3 : |y i| < (M : ℝ) := (h2.trans h1).trans_lt (by linarith [le_max_left R_S 0])
  have := abs_lt.mp h3
  exact ⟨this.1.le, this.2⟩

private lemma sum_singularValue_symmDouble_q1 {k : ℕ} (hk : 1 ≤ k) {E l : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) {O : Set (SlabPoint k)} (hO : IsBoundedOpenSlab k l O) (N : ℕ) :
    ∑ j ∈ Finset.range N, singularValue (symmDoubleOp E l hl O) j ≤
      sectionArea O 0 * freeKernel k E l 0 := by
  let S := sectionAt O 0
  let B := symmDoubleOp E l hl O
  have hOs : IsBoundedOpenSlab k l (doubleLower l O) := isBoundedOpenSlab_doubleLower hl hO
  obtain ⟨hS_open, hS_fin⟩ := sectionAt_isOpen_and_finite hO ⟨le_rfl, hl.le⟩
  have hS_meas : MeasurableSet S := hS_open.measurableSet
  obtain ⟨Y₀, hY₀_sq, _⟩ := exists_symmDouble_factor hk hl hE hO
  have hB_approx : ApproxFinRank B :=
    approxFinRank_comp_left (approxFinRank_comp_right (transmissionOp_approxFinRank hk hl hE hOs) _)
  have hY₀_approx : ApproxFinRank Y₀ := approxFinRank_of_adjoint_comp_self (hY₀_sq ▸ hB_approx)
  obtain ⟨K, hK_meas, hK_nn, hK_le_G, hB_apply_ae, _⟩ := symmDoubleOp_kernel_action hk hl hE hO
  have hK_le_C : ∀ y y', K y y' ≤ freeKernel k E l 0 := fun y y' =>
    (hK_le_G y y').trans ((le_abs_self _).trans (freeKernel_le_zero hl hE (y - y')))
  have hC0 : 0 ≤ freeKernel k E l 0 := (freeKernel_zero_pos hl hE).le
  obtain ⟨M, hSM⟩ := exists_dyadic_box_sectionAt hl hO
  have harea_nn : 0 ≤ sectionArea O 0 := ENNReal.toReal_nonneg
  have hhs_Y0 : ∀ (r : ℕ) (e : Fin r → L2Section k S), Orthonormal ℝ e →
      ∑ i : Fin r, ‖Y₀ (e i)‖ ^ 2 ≤ (Real.sqrt (sectionArea O 0 * freeKernel k E l 0)) ^ 2 := by
    intro r e he
    rw [Real.sq_sqrt (mul_nonneg harea_nn hC0)]
    have hlim : Tendsto (fun n => ∑ i : Fin r, ‖Y₀ (dyadicProj M n hS_meas hS_fin (e i))‖ ^ 2)
        atTop (nhds (∑ i : Fin r, ‖Y₀ (e i)‖ ^ 2)) :=
      tendsto_finset_sum_loc Finset.univ _ _ fun i _ =>
        ((Y₀.continuous.tendsto (e i)).comp (tendsto_dyadicProj hS_open hS_fin hSM (e i))).norm.pow 2
    refine le_of_tendsto hlim (Eventually.of_forall fun n => ?_)
    obtain ⟨hu_n, hu_o⟩ := dyadicUnit_orthonormal M n hS_meas hS_fin
    dsimp only [dyadicProj]
    have hbessel := bessel_comp_proj_le (dyadicPosIdx M n S) (dyadicUnit M n hS_meas hS_fin) hu_n hu_o Y₀ e he
    refine hbessel.trans ?_
    have hterm : ∀ a ∈ dyadicPosIdx M n S,
        ‖Y₀ (dyadicUnit M n hS_meas hS_fin a)‖ ^ 2 ≤ (volume (dyadicCell M n a S)).toReal * freeKernel k E l 0 := by
      intro a ha
      have hpos : 0 < (volume (dyadicCell M n a S)).toReal := (Finset.mem_filter.mp ha).2
      have hQ_meas := measurableSet_dyadicCell M n a hS_meas
      have hQ_fin : volume (dyadicCell M n a S) < ⊤ :=
        lt_of_le_of_lt (measure_mono fun _ (h : _ ∈ dyadicCell M n a S) => h.1) hS_fin
      have h1 : ‖Y₀ (dyadicUnit M n hS_meas hS_fin a)‖ ^ 2 =
          ⟪dyadicUnit M n hS_meas hS_fin a, B (dyadicUnit M n hS_meas hS_fin a)⟫ := by
        rw [← real_inner_self_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_right]
        change ⟪_, (Y₀.adjoint.comp Y₀) _⟫ = _; rw [hY₀_sq]
      rw [h1, inner_L2Section_eq]
      have hae : (fun y : Euc k => ((dyadicUnit M n hS_meas hS_fin a : L2Section k S) : Euc k → ℝ) y *
          ((B (dyadicUnit M n hS_meas hS_fin a) : L2Section k S) : Euc k → ℝ) y) =ᵐ[volume]
          (dyadicCell M n a S).indicator (fun y =>
            ((volume (dyadicCell M n a S)).toReal)⁻¹ * ∫ y' in dyadicCell M n a S, K y y') := by
        filter_upwards [dyadicUnit_coeFn M n hS_meas hS_fin a, hB_apply_ae (dyadicUnit M n hS_meas hS_fin a)]
          with y h1' h2'
        rw [h1', h2']
        by_cases hy : y ∈ dyadicCell M n a S
        · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
          have hin : ∫ y' in S, K y y' * ((dyadicUnit M n hS_meas hS_fin a : L2Section k S) : Euc k → ℝ) y' =
              (Real.sqrt (volume (dyadicCell M n a S)).toReal)⁻¹ * ∫ y' in dyadicCell M n a S, K y y' := by
            rw [← integral_indicator hS_meas, ← integral_indicator hQ_meas, ← integral_const_mul]
            refine integral_congr_ae ?_
            filter_upwards [dyadicUnit_coeFn M n hS_meas hS_fin a] with y' hy'
            by_cases hy'Q : y' ∈ dyadicCell M n a S
            · rw [Set.indicator_of_mem hy'Q.1, Set.indicator_of_mem hy'Q, hy', Set.indicator_of_mem hy'Q]; ring
            · by_cases hy'S : y' ∈ S
              · rw [Set.indicator_of_mem hy'S, Set.indicator_of_notMem hy'Q, hy', Set.indicator_of_notMem hy'Q]; ring
              · rw [Set.indicator_of_notMem hy'S, Set.indicator_of_notMem hy'Q]; ring
          rw [hin, ← mul_assoc, ← sq, inv_pow, Real.sq_sqrt hpos.le]
        · simp [hy]
      rw [integral_congr_ae hae, integral_indicator hQ_meas, integral_const_mul]
      have hinner_le : ∀ y ∈ dyadicCell M n a S, ∫ y' in dyadicCell M n a S, K y y' ≤
          (volume (dyadicCell M n a S)).toReal * freeKernel k E l 0 := fun y _ => by
        have hIntK : IntegrableOn (fun y' => K y y') (dyadicCell M n a S) :=
          (integrableOn_const (C := freeKernel k E l 0) hQ_fin.ne).mono'
            (hK_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
            (Eventually.of_forall fun y' => by rw [Real.norm_eq_abs, abs_of_nonneg (hK_nn y y')]; exact hK_le_C y y')
        calc ∫ y' in dyadicCell M n a S, K y y'
            ≤ ∫ _y' in dyadicCell M n a S, freeKernel k E l 0 :=
              setIntegral_mono_on hIntK (integrableOn_const hQ_fin.ne) hQ_meas fun y' _ => hK_le_C y y'
          _ = (volume (dyadicCell M n a S)).toReal * freeKernel k E l 0 := by
              rw [setIntegral_const, smul_eq_mul, Measure.real]
      have hInt_out : IntegrableOn (fun y => ∫ y' in dyadicCell M n a S, K y y') (dyadicCell M n a S) := by
        have hsm : StronglyMeasurable (fun y => ∫ y' in dyadicCell M n a S, K y y') :=
          stronglyMeasurable_setIntegral_right hQ_meas hK_meas
        refine (integrableOn_const (C := (volume (dyadicCell M n a S)).toReal * freeKernel k E l 0) hQ_fin.ne).mono'
          hsm.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem hQ_meas] with y hy
        rw [Real.norm_eq_abs, abs_of_nonneg (setIntegral_nonneg hQ_meas fun y' _ => hK_nn y y')]
        exact hinner_le y hy
      calc ((volume (dyadicCell M n a S)).toReal)⁻¹ * ∫ y in dyadicCell M n a S, ∫ y' in dyadicCell M n a S, K y y'
          ≤ ((volume (dyadicCell M n a S)).toReal)⁻¹ *
              ∫ _y in dyadicCell M n a S, (volume (dyadicCell M n a S)).toReal * freeKernel k E l 0 :=
            mul_le_mul_of_nonneg_left
              (setIntegral_mono_on hInt_out (integrableOn_const hQ_fin.ne) hQ_meas hinner_le)
              (inv_nonneg.mpr hpos.le)
        _ = (volume (dyadicCell M n a S)).toReal * freeKernel k E l 0 := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, ← mul_assoc, ← mul_assoc,
              inv_mul_cancel₀ hpos.ne', one_mul]
    calc ∑ a ∈ dyadicPosIdx M n S, ‖Y₀ (dyadicUnit M n hS_meas hS_fin a)‖ ^ 2
        ≤ ∑ a ∈ dyadicPosIdx M n S, (volume (dyadicCell M n a S)).toReal * freeKernel k E l 0 :=
          Finset.sum_le_sum hterm
      _ = (∑ a ∈ dyadicPosIdx M n S, (volume (dyadicCell M n a S)).toReal) * freeKernel k E l 0 :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ sectionArea O 0 * freeKernel k E l 0 := by
          refine mul_le_mul_of_nonneg_right ?_ hC0
          have hvol_sum : (∑ a ∈ dyadicPosIdx M n S, (volume (dyadicCell M n a S)).toReal) =
              (volume (⋃ a ∈ dyadicPosIdx M n S, dyadicCell M n a S)).toReal := by
            rw [measure_biUnion_finset (fun a _ b _ hab => dyadicCell_disjoint M n hab S)
              (fun a _ => measurableSet_dyadicCell M n a hS_meas),
              ENNReal.toReal_sum (fun a _ => (lt_of_le_of_lt (measure_mono fun _ (h : _ ∈ dyadicCell M n a S) => h.1) hS_fin).ne)]
          rw [hvol_sum]
          exact ENNReal.toReal_mono hS_fin.ne (measure_mono fun y hy => by
            rcases Set.mem_iUnion₂.mp hy with ⟨_, _, hya⟩; exact hya.1)
  have hsum := (sum_sq_singularValue_le_of_hs hY₀_approx (Real.sqrt_nonneg _) hhs_Y0).1 N
  rw [Real.sq_sqrt (mul_nonneg harea_nn hC0)] at hsum
  refine (le_of_eq ?_).trans hsum
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← singularValue_adjoint_comp_self hY₀_approx j, hY₀_sq]

private lemma sum_pow_singularValue_symmDouble_even {k : ℕ} (hk : 1 ≤ k) {E l : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) {O : Set (SlabPoint k)} (hO : IsBoundedOpenSlab k l O)
    (m N : ℕ) :
    let S := sectionAt O 0
    let G := fun y y' : Euc k => freeKernel k E l (y - y')
    ∑ j ∈ Finset.range N, (singularValue (symmDoubleOp E l hl O) j) ^ (2 * (m + 1)) ≤
      ∫ y in S, iterKernelOn S G (2 * (m + 1) - 1) y y := by
  intro S G
  let B := symmDoubleOp E l hl O
  have hOs : IsBoundedOpenSlab k l (doubleLower l O) := isBoundedOpenSlab_doubleLower hl hO
  obtain ⟨hS_open, hS_fin⟩ := sectionAt_isOpen_and_finite hO ⟨le_rfl, hl.le⟩
  have hS_meas : MeasurableSet S := hS_open.measurableSet
  obtain ⟨Y₀, hY₀_sq, _⟩ := exists_symmDouble_factor hk hl hE hO
  have hB_sa : B.adjoint = B := by
    dsimp only [B]; rw [← hY₀_sq, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  have hB_pos : ∀ x : L2Section k S, 0 ≤ ⟪x, B x⟫ := fun x => by
    dsimp only [B]; rw [← hY₀_sq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  have hB_approx : ApproxFinRank B :=
    approxFinRank_comp_left (approxFinRank_comp_right (transmissionOp_approxFinRank hk hl hE hOs) _)
  obtain ⟨K, hK_meas, hK_nn, hK_le_G, _, hB_pow_ae⟩ := symmDoubleOp_kernel_action hk hl hE hO
  have hG_meas : Measurable (Function.uncurry G) :=
    (continuous_freeKernel hl hE).measurable.comp (measurable_fst.sub measurable_snd)
  have hG_nn : ∀ y y', 0 ≤ G y y' := fun y y' => freeKernel_nonneg hk hl hE (y - y')
  have hG_le : ∀ y y', G y y' ≤ freeKernel k E l 0 := fun y y' =>
    (le_abs_self _).trans (freeKernel_le_zero hl hE (y - y'))
  have hK_le_C : ∀ y y', K y y' ≤ freeKernel k E l 0 := fun y y' => (hK_le_G y y').trans (hG_le y y')
  have hC0 : 0 ≤ freeKernel k E l 0 := (freeKernel_zero_pos hl hE).le
  have hG_sym : ∀ y y', G y y' = G y' y := fun y y' => by
    dsimp [G]; rw [← freeKernel_neg E l (y - y'), neg_sub]
  set q : ℕ := 2 * (m + 1)
  have ht : q = (m + 1) + (m + 1) := by omega
  set Km := iterKernelOn S K m
  obtain ⟨hKm_meas, hKm_nn, hKm_le⟩ := iterKernelOn_props hS_meas hS_fin hK_meas hC0 hK_nn hK_le_C m
  set Cm := (freeKernel k E l 0) ^ (m + 1) * (volume S).toReal ^ m
  set Ival : ℝ := ∫ y in S, ∫ z in S, (Km y z) ^ 2
  have hIval_nn : 0 ≤ Ival := setIntegral_nonneg hS_meas fun y _ => setIntegral_nonneg hS_meas fun z _ => sq_nonneg _
  have hhs_Bm : ∀ (r : ℕ) (e : Fin r → L2Section k S), Orthonormal ℝ e →
      ∑ i : Fin r, ‖(B ^ (m + 1)) (e i)‖ ^ 2 ≤ (Real.sqrt Ival) ^ 2 := by
    intro r e he
    rw [Real.sq_sqrt hIval_nn]
    have hsum_int : ∑ i : Fin r, ‖(B ^ (m + 1)) (e i)‖ ^ 2 =
        ∫ y in S, ∑ i : Fin r, (∫ z in S, Km y z * (e i : Euc k → ℝ) z) ^ 2 := by
      have hterm_i : ∀ i : Fin r, ‖(B ^ (m + 1)) (e i)‖ ^ 2 =
          ∫ y in S, (∫ z in S, Km y z * (e i : Euc k → ℝ) z) ^ 2 := fun i => by
        rw [← real_inner_self_eq_norm_sq, inner_L2Section_eq, ← integral_indicator hS_meas]
        refine integral_congr_ae ?_
        filter_upwards [hB_pow_ae m (e i), ((B ^ (m + 1)) (e i)).2] with y hy hz
        by_cases hyS : y ∈ S
        · rw [Set.indicator_of_mem hyS, hy, sq]
        · rw [Set.indicator_of_notMem hyS, hz hyS, zero_mul]
      simp_rw [hterm_i]
      have hInt_i : ∀ i : Fin r, IntegrableOn (fun y => (∫ z in S, Km y z * (e i : Euc k → ℝ) z) ^ 2) S := fun i => by
        have h1 := ((Lp.memLp (((B ^ (m + 1)) (e i) : L2Section k S) : L2Plane k)).integrable_mul
          (Lp.memLp (((B ^ (m + 1)) (e i) : L2Section k S) : L2Plane k))).integrableOn (s := S)
        refine h1.congr_fun_ae ?_
        filter_upwards [ae_restrict_of_ae (hB_pow_ae m (e i))] with y hy
        dsimp only [B, S, Km]
        simp [Pi.mul_apply, hy, sq]
      symm; exact integral_finset_sum_loc Finset.univ fun i _ => hInt_i i
    rw [hsum_int]
    have hInt_rhs : IntegrableOn (fun y => ∫ z in S, (Km y z) ^ 2) S := by
      have hsm : StronglyMeasurable (fun y => ∫ z in S, (Km y z) ^ 2) :=
        stronglyMeasurable_setIntegral_right hS_meas (hKm_meas.pow_const 2)
      refine (integrableOn_const (C := (volume S).toReal * Cm ^ 2) hS_fin.ne).mono' hsm.aestronglyMeasurable
        (Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (setIntegral_nonneg hS_meas fun _ _ => sq_nonneg _)]
      have hIn : IntegrableOn (fun z => (Km y z) ^ 2) S :=
        (integrableOn_const (C := Cm ^ 2) hS_fin.ne).mono'
          ((hKm_meas.comp (measurable_const.prodMk measurable_id)).pow_const 2).aestronglyMeasurable
          (Eventually.of_forall fun z => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            exact pow_le_pow_left₀ (hKm_nn y z) (hKm_le y z) 2)
      calc ∫ z in S, (Km y z) ^ 2 ≤ ∫ _z in S, Cm ^ 2 :=
            setIntegral_mono_on hIn (integrableOn_const hS_fin.ne) hS_meas fun z _ =>
              pow_le_pow_left₀ (hKm_nn y z) (hKm_le y z) 2
        _ = (volume S).toReal * Cm ^ 2 := by rw [setIntegral_const, smul_eq_mul, Measure.real]
    have hInt_lhs : IntegrableOn (fun y => ∑ i : Fin r, (∫ z in S, Km y z * (e i : Euc k → ℝ) z) ^ 2) S :=
      integrable_finset_sum_loc Finset.univ fun i _ => by
        have h1 := ((Lp.memLp (((B ^ (m + 1)) (e i) : L2Section k S) : L2Plane k)).integrable_mul
          (Lp.memLp (((B ^ (m + 1)) (e i) : L2Section k S) : L2Plane k))).integrableOn (s := S)
        exact h1.congr_fun_ae ((ae_restrict_of_ae (hB_pow_ae m (e i))).mono fun y hy => by
          dsimp only [B, S, Km]; simp [Pi.mul_apply, hy, sq])
    refine setIntegral_mono_on hInt_lhs hInt_rhs hS_meas fun y _ => ?_
    -- Bessel inequality in L2Section k S for f_y(z) = S.indicator (Km y) z!
    have hfy_memLp : MemLp (S.indicator (Km y)) 2 (volume : Measure (Euc k)) :=
      (memLp_indicator_const 2 hS_meas.nullMeasurableSet Cm (Or.inr hS_fin.ne)).mono'
        ((hKm_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable.indicator hS_meas)
        (Eventually.of_forall fun z => by
          by_cases hz : z ∈ S
          · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, Real.norm_eq_abs,
              abs_of_nonneg (hKm_nn y z)]; exact hKm_le y z
          · simp [hz])
    let fy : L2Section k S := ⟨hfy_memLp.toLp _, by
      show ∀ᵐ z ∂volume, z ∉ S → (hfy_memLp.toLp _ : Euc k → ℝ) z = 0
      filter_upwards [MemLp.coeFn_toLp hfy_memLp] with z hz hzS
      rw [hz, Set.indicator_of_notMem hzS]⟩
    have hfy_inner : ∀ i : Fin r, ⟪fy, e i⟫ = ∫ z in S, Km y z * (e i : Euc k → ℝ) z := fun i => by
      rw [inner_L2Section_eq, ← integral_indicator hS_meas]
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp hfy_memLp] with z hz
      change (hfy_memLp.toLp _ : Euc k → ℝ) z * (e i : Euc k → ℝ) z = _
      rw [hz]; by_cases hmz : z ∈ S <;> simp [hmz]
    have hfy_norm : ‖fy‖ ^ 2 = ∫ z in S, (Km y z) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_L2Section_eq, ← integral_indicator hS_meas]
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp hfy_memLp] with z hz
      change (hfy_memLp.toLp _ : Euc k → ℝ) z * (hfy_memLp.toLp _ : Euc k → ℝ) z = _
      rw [hz]; by_cases hmz : z ∈ S <;> simp [hmz, sq]
    have hBessel : ∑ i : Fin r, ⟪fy, e i⟫ ^ 2 ≤ ‖fy‖ ^ 2 := by
      have hnn : 0 ≤ ‖fy - ∑ i : Fin r, ⟪fy, e i⟫ • e i‖ ^ 2 := sq_nonneg _
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq] at hnn
      have h1 : ⟪fy, ∑ i : Fin r, ⟪fy, e i⟫ • e i⟫ = ∑ i : Fin r, ⟪fy, e i⟫ ^ 2 := by
        rw [inner_sum]; refine Finset.sum_congr rfl fun i _ => by rw [l2Section_inner_smul_right, sq]
      have h1' : ⟪∑ i : Fin r, ⟪fy, e i⟫ • e i, fy⟫ = ∑ i : Fin r, ⟪fy, e i⟫ ^ 2 := by rw [real_inner_comm]; exact h1
      have h2 : ⟪∑ i : Fin r, ⟪fy, e i⟫ • e i, ∑ i : Fin r, ⟪fy, e i⟫ • e i⟫ = ∑ i : Fin r, ⟪fy, e i⟫ ^ 2 := by
        rw [sum_inner]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [inner_sum, Finset.sum_eq_single i]
        · rw [l2Section_inner_smul_left, l2Section_inner_smul_right, real_inner_self_eq_norm_sq, he.1 i, one_pow, mul_one, sq]
        · intro j _ hji; rw [l2Section_inner_smul_left, l2Section_inner_smul_right, he.2 hji.symm, mul_zero, mul_zero]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [h1, h1', h2] at hnn; linarith
    simp_rw [hfy_inner] at hBessel
    rwa [hfy_norm] at hBessel
  have hsum_Bm := (sum_sq_singularValue_le_of_hs (approxFinRank_pow hB_approx (by omega))
    (Real.sqrt_nonneg Ival) hhs_Bm).1 N
  rw [Real.sq_sqrt hIval_nn] at hsum_Bm
  have hLHS_eq : ∑ j ∈ Finset.range N, (singularValue B j) ^ q =
      ∑ j ∈ Finset.range N, (singularValue (B ^ (m + 1)) j) ^ 2 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [singularValue_pow_of_pos_symm hB_sa hB_pos hB_approx (by omega) j, ← pow_mul, ht]; ring_nf
  rw [hLHS_eq]
  refine hsum_Bm.trans ?_
  -- Compare Ival = ∫_S ∫_S (Km y z)^2 ≤ ∫_S iterKernelOn S G (q - 1) y y!
  have hG_m := iterKernelOn_props hS_meas hS_fin hG_meas hC0 hG_nn hG_le m
  have hG_q := iterKernelOn_props hS_meas hS_fin hG_meas hC0 hG_nn hG_le (q - 1)
  have hInt_I : IntegrableOn (fun y => ∫ z in S, (Km y z) ^ 2) S := by
    have hsm : StronglyMeasurable (fun y => ∫ z in S, (Km y z) ^ 2) :=
      stronglyMeasurable_setIntegral_right hS_meas (hKm_meas.pow_const 2)
    refine (integrableOn_const (C := (volume S).toReal * Cm ^ 2) hS_fin.ne).mono' hsm.aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (setIntegral_nonneg hS_meas fun _ _ => sq_nonneg _)]
    have hIn : IntegrableOn (fun z => (Km y z) ^ 2) S :=
      (integrableOn_const (C := Cm ^ 2) hS_fin.ne).mono'
        ((hKm_meas.comp (measurable_const.prodMk measurable_id)).pow_const 2).aestronglyMeasurable
        (Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (hKm_nn y z) (hKm_le y z) 2)
    calc ∫ z in S, (Km y z) ^ 2 ≤ ∫ _z in S, Cm ^ 2 :=
          setIntegral_mono_on hIn (integrableOn_const hS_fin.ne) hS_meas fun z _ =>
            pow_le_pow_left₀ (hKm_nn y z) (hKm_le y z) 2
      _ = (volume S).toReal * Cm ^ 2 := by rw [setIntegral_const, smul_eq_mul, Measure.real]
  have hInt_G : IntegrableOn (fun y => iterKernelOn S G (q - 1) y y) S :=
    (integrableOn_const (C := (freeKernel k E l 0) ^ (q - 1 + 1) * (volume S).toReal ^ (q - 1)) hS_fin.ne).mono'
      (hG_q.1.comp (measurable_id.prodMk measurable_id)).aestronglyMeasurable
      (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hG_q.2.1 y y)]; exact hG_q.2.2 y y)
  refine setIntegral_mono_on hInt_I hInt_G hS_meas fun y _ => ?_
  have hidx : q - 1 = m + m + 1 := by omega
  rw [hidx, ← iterKernelOn_assoc hS_meas hS_fin hG_meas hC0 hG_nn hG_le m m y y]
  have hI1 : IntegrableOn (fun z => (Km y z) ^ 2) S :=
    (integrableOn_const (C := Cm ^ 2) hS_fin.ne).mono'
      ((hKm_meas.comp (measurable_const.prodMk measurable_id)).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (hKm_nn y z) (hKm_le y z) 2)
  have hI2 : IntegrableOn (fun z => iterKernelOn S G m y z * iterKernelOn S G m z y) S :=
    (integrableOn_const (C := Cm ^ 2) hS_fin.ne).mono'
      ((hG_m.1.comp (measurable_const.prodMk measurable_id)).mul (hG_m.1.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hG_m.2.1 y z) (hG_m.2.1 z y)), sq]
        exact mul_le_mul (hG_m.2.2 y z) (hG_m.2.2 z y) (hG_m.2.1 z y) (by positivity))
  refine setIntegral_mono_on hI1 hI2 hS_meas fun z _ => ?_
  have hKm_le_Gm := iterKernelOn_mono hS_meas hS_fin hK_meas hG_meas hC0 hK_nn hG_nn hG_le hK_le_G m y z
  rw [sq, iterKernelOn_symm hS_meas hS_fin hG_meas hC0 hG_nn hG_le hG_sym m z y]
  exact mul_le_mul hKm_le_Gm hKm_le_Gm (hKm_nn y z) (hG_m.2.1 y z)

private lemma restrict_prod_eq_prod_restrict_loc {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {s : Set α} {t : Set β} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hs_fin : μ s < ⊤) (ht_fin : ν t < ⊤) :
    (μ.prod ν).restrict (s ×ˢ t) = (μ.restrict s).prod (ν.restrict t) := by
  have : IsFiniteMeasure ((μ.prod ν).restrict (s ×ˢ t)) :=
    ⟨by rw [Measure.restrict_apply_univ, Measure.prod_prod]; exact ENNReal.mul_lt_top hs_fin ht_fin⟩
  have : IsFiniteMeasure ((μ.restrict s).prod (ν.restrict t)) :=
    ⟨by rw [← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ, Measure.restrict_apply_univ]
        exact ENNReal.mul_lt_top hs_fin ht_fin⟩
  refine Measure.ext_prod fun {u v} hu hv => ?_
  rw [Measure.restrict_apply (hu.prod hv), Set.prod_inter_prod, Measure.prod_prod,
    Measure.prod_prod, Measure.restrict_apply hu, Measure.restrict_apply hv]

private lemma sum_pow_singularValue_symmDouble_odd {k : ℕ} (hk : 1 ≤ k) {E l : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) {O : Set (SlabPoint k)} (hO : IsBoundedOpenSlab k l O)
    (m N : ℕ) :
    let S := sectionAt O 0
    let G := fun y y' : Euc k => freeKernel k E l (y - y')
    ∑ j ∈ Finset.range N, (singularValue (symmDoubleOp E l hl O) j) ^ (2 * (m + 1) + 1) ≤
      ∫ y in S, iterKernelOn S G (2 * (m + 1)) y y := by
  intro S G
  let B := symmDoubleOp E l hl O
  have hOs : IsBoundedOpenSlab k l (doubleLower l O) := isBoundedOpenSlab_doubleLower hl hO
  obtain ⟨hS_open, hS_fin⟩ := sectionAt_isOpen_and_finite hO ⟨le_rfl, hl.le⟩
  have hS_meas : MeasurableSet S := hS_open.measurableSet
  obtain ⟨Y₀, hY₀_sq, _⟩ := exists_symmDouble_factor hk hl hE hO
  have hB_sa : B.adjoint = B := by
    dsimp only [B]; rw [← hY₀_sq, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  have hB_pos : ∀ x : L2Section k S, 0 ≤ ⟪x, B x⟫ := fun x => by
    dsimp only [B]; rw [← hY₀_sq, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  have hB_approx : ApproxFinRank B :=
    approxFinRank_comp_left (approxFinRank_comp_right (transmissionOp_approxFinRank hk hl hE hOs) _)
  obtain ⟨K, hK_meas, hK_nn, hK_le_G, hB_apply_ae, hB_pow_ae⟩ := symmDoubleOp_kernel_action hk hl hE hO
  have hG_meas : Measurable (Function.uncurry G) :=
    (continuous_freeKernel hl hE).measurable.comp (measurable_fst.sub measurable_snd)
  have hG_nn : ∀ y y', 0 ≤ G y y' := fun y y' => freeKernel_nonneg hk hl hE (y - y')
  have hG_le : ∀ y y', G y y' ≤ freeKernel k E l 0 := fun y y' =>
    (le_abs_self _).trans (freeKernel_le_zero hl hE (y - y'))
  have hK_le_C : ∀ y y', K y y' ≤ freeKernel k E l 0 := fun y y' => (hK_le_G y y').trans (hG_le y y')
  have hC0 : 0 ≤ freeKernel k E l 0 := (freeKernel_zero_pos hl hE).le
  have hG_sym : ∀ y y', G y y' = G y' y := fun y y' => by
    dsimp [G]; rw [← freeKernel_neg E l (y - y'), neg_sub]
  obtain ⟨M, hSM⟩ := exists_dyadic_box_sectionAt hl hO
  set q : ℕ := 2 * (m + 1) + 1
  have hq : 1 ≤ q := by omega
  have ht : q = 2 * (m + 1) + 1 := rfl
  let A : L2Section k S →L[ℝ] EnergyH10 k E l hl hE (doubleLower l O) := Y₀.comp (B ^ (m + 1))
  have hA_approx : ApproxFinRank A := approxFinRank_comp_left (approxFinRank_pow hB_approx (by omega))
  have hA_sq : A.adjoint.comp A = B ^ q := by
    have hB_pow_sa : (B ^ (m + 1)).adjoint = B ^ (m + 1) := by
      have h1 : ∀ r : ℕ, (B ^ r).adjoint = B ^ r := by
        intro r; induction r with
        | zero => exact ContinuousLinearMap.adjoint_id
        | succ r ih =>
          have hmul : B ^ (r + 1) = B.comp (B ^ r) := pow_succ' B r
          conv_lhs => rw [hmul]
          rw [ContinuousLinearMap.adjoint_comp, hB_sa, ih]
          exact (pow_succ B r).symm
      exact h1 (m + 1)
    calc A.adjoint.comp A
        = ((B ^ (m + 1)).adjoint.comp Y₀.adjoint).comp (Y₀.comp (B ^ (m + 1))) := by
          dsimp [A]; rw [ContinuousLinearMap.adjoint_comp]
      _ = (B ^ (m + 1)).comp ((Y₀.adjoint.comp Y₀).comp (B ^ (m + 1))) := by rw [hB_pow_sa]; rfl
      _ = (B ^ (m + 1)) * (B * (B ^ (m + 1))) := by dsimp only [B]; rw [hY₀_sq]; rfl
      _ = B ^ q := by rw [← pow_succ', ← pow_add, ht]; congr 1; omega
  set Km := iterKernelOn S K m
  obtain ⟨hKm_meas, hKm_nn, hKm_le⟩ := iterKernelOn_props hS_meas hS_fin hK_meas hC0 hK_nn hK_le_C m
  set Cm := (freeKernel k E l 0) ^ (m + 1) * (volume S).toReal ^ m
  -- Build the L2Section element fy(y) := S.indicator (Km y)
  have hfyOf_memLp : ∀ y : Euc k, MemLp (S.indicator (Km y)) 2 (volume : Measure (Euc k)) := fun y =>
    (memLp_indicator_const 2 hS_meas.nullMeasurableSet Cm (Or.inr hS_fin.ne)).mono'
      ((hKm_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable.indicator hS_meas)
      (Eventually.of_forall fun z => by
        by_cases hz : z ∈ S
        · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, Real.norm_eq_abs,
            abs_of_nonneg (hKm_nn y z)]; exact hKm_le y z
        · simp [hz])
  let fyOf : Euc k → L2Section k S := fun y =>
    ⟨(hfyOf_memLp y).toLp _, by
      show ∀ᵐ z ∂volume, z ∉ S → ((hfyOf_memLp y).toLp _ : Euc k → ℝ) z = 0
      filter_upwards [MemLp.coeFn_toLp (hfyOf_memLp y)] with z hz hzS
      rw [hz, Set.indicator_of_notMem hzS]⟩
  have hfyOf_inner : ∀ (y : Euc k) (u : L2Section k S),
      ⟪fyOf y, u⟫ = ∫ z in S, Km y z * (u : Euc k → ℝ) z := fun y u => by
    rw [inner_L2Section_eq, ← integral_indicator hS_meas]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (hfyOf_memLp y)] with z hz
    change (fyOf y : Euc k → ℝ) z * (u : Euc k → ℝ) z = _
    have hz' : (fyOf y : Euc k → ℝ) z = S.indicator (Km y) z := hz
    rw [hz']; by_cases hmz : z ∈ S <;> simp [hmz]
  have hfyOf_inner2 : ∀ y y' : Euc k, ⟪fyOf y, fyOf y'⟫ = ∫ z in S, Km y z * Km y' z := fun y y' => by
    rw [hfyOf_inner y (fyOf y')]
    refine setIntegral_congr_ae hS_meas ?_
    filter_upwards [MemLp.coeFn_toLp (hfyOf_memLp y')] with z hz hzS
    have hz' : (fyOf y' : Euc k → ℝ) z = S.indicator (Km y') z := hz
    rw [hz', Set.indicator_of_mem hzS]
  have hfyOf_norm_le : ∀ y : Euc k, ‖fyOf y‖ ≤ Real.sqrt (volume S).toReal * Cm := fun y => by
    have hsq : ‖fyOf y‖ ^ 2 ≤ (Real.sqrt (volume S).toReal * Cm) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, hfyOf_inner2 y y, mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
      have hIn : IntegrableOn (fun z => Km y z * Km y z) S :=
        (integrableOn_const (C := Cm ^ 2) hS_fin.ne).mono'
          ((hKm_meas.comp (measurable_const.prodMk measurable_id)).mul
            (hKm_meas.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
          (Eventually.of_forall fun z => by
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_self_nonneg _), sq]
            exact mul_le_mul (hKm_le y z) (hKm_le y z) (hKm_nn y z) (by positivity))
      calc ∫ z in S, Km y z * Km y z ≤ ∫ _z in S, Cm ^ 2 :=
            setIntegral_mono_on hIn (integrableOn_const hS_fin.ne) hS_meas fun z _ => by
              rw [sq]; exact mul_le_mul (hKm_le y z) (hKm_le y z) (hKm_nn y z) (by positivity)
        _ = (volume S).toReal * Cm ^ 2 := by rw [setIntegral_const, smul_eq_mul, Measure.real]
    nlinarith [norm_nonneg (fyOf y), mul_nonneg (Real.sqrt_nonneg (volume S).toReal) (show 0 ≤ Cm by positivity)]
  set Ival : ℝ := ∫ p : Euc k × Euc k in S ×ˢ S, K p.1 p.2 * ⟪fyOf p.1, fyOf p.2⟫
  have hIval_nn : 0 ≤ Ival := by
    refine setIntegral_nonneg (hS_meas.prod hS_meas) fun p _ => ?_
    rw [hfyOf_inner2]
    exact mul_nonneg (hK_nn p.1 p.2) (setIntegral_nonneg hS_meas fun z _ => mul_nonneg (hKm_nn p.1 z) (hKm_nn p.2 z))
  have hhs_A : ∀ (r : ℕ) (e : Fin r → L2Section k S), Orthonormal ℝ e →
      ∑ i : Fin r, ‖A (e i)‖ ^ 2 ≤ (Real.sqrt Ival) ^ 2 := by
    intro r e he
    rw [Real.sq_sqrt hIval_nn]
    have hlim_lhs : Tendsto (fun n => ∑ i : Fin r, ‖A (dyadicProj M n hS_meas hS_fin (e i))‖ ^ 2)
        atTop (nhds (∑ i : Fin r, ‖A (e i)‖ ^ 2)) :=
      tendsto_finset_sum_loc Finset.univ _ _ fun i _ =>
        ((A.continuous.tendsto (e i)).comp (tendsto_dyadicProj hS_open hS_fin hSM (e i))).norm.pow 2
    -- Compute ∑ a ∈ posIdx, ‖A (dyadicUnit a)‖² = ∫_{S×S} K(y, y') * ⟪P_n (fyOf y), P_n (fyOf y')⟫
    have hproj_sum : ∀ n : ℕ,
        ∑ a ∈ dyadicPosIdx M n S, ‖A (dyadicUnit M n hS_meas hS_fin a)‖ ^ 2 =
        ∫ p : Euc k × Euc k in S ×ˢ S,
          K p.1 p.2 * ⟪dyadicProj M n hS_meas hS_fin (fyOf p.1), dyadicProj M n hS_meas hS_fin (fyOf p.2)⟫ := by
      intro n
      obtain ⟨hu_n, hu_o⟩ := dyadicUnit_orthonormal M n hS_meas hS_fin
      have hP_inner : ∀ y y' : Euc k,
          ⟪dyadicProj M n hS_meas hS_fin (fyOf y), dyadicProj M n hS_meas hS_fin (fyOf y')⟫ =
          ∑ a ∈ dyadicPosIdx M n S,
            ⟪fyOf y, dyadicUnit M n hS_meas hS_fin a⟫ * ⟪fyOf y', dyadicUnit M n hS_meas hS_fin a⟫ := fun y y' => by
        rw [dyadicProj_apply, dyadicProj_apply, sum_inner]
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [inner_sum, Finset.sum_eq_single a]
        · rw [l2Section_inner_smul_left, l2Section_inner_smul_right, real_inner_self_eq_norm_sq, hu_n a ha,
            one_pow, mul_one, real_inner_comm (fyOf y), real_inner_comm (fyOf y')]
        · intro b hb hba
          rw [l2Section_inner_smul_left, l2Section_inner_smul_right, hu_o a ha b hb hba.symm, mul_zero, mul_zero]
        · intro hna; exact absurd ha hna
      have hterm_a : ∀ a ∈ dyadicPosIdx M n S,
          ‖A (dyadicUnit M n hS_meas hS_fin a)‖ ^ 2 =
          ∫ p : Euc k × Euc k in S ×ˢ S,
            K p.1 p.2 * (⟪fyOf p.1, dyadicUnit M n hS_meas hS_fin a⟫ *
              ⟪fyOf p.2, dyadicUnit M n hS_meas hS_fin a⟫) := by
        intro a _
        set u := dyadicUnit M n hS_meas hS_fin a
        have h1 : ‖A u‖ ^ 2 = ⟪(B ^ (m + 1)) u, B ((B ^ (m + 1)) u)⟫ := by
          change ‖Y₀ ((B ^ (m + 1)) u)‖ ^ 2 = _
          rw [← real_inner_self_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_right]
          change ⟪(B ^ (m + 1)) u, (Y₀.adjoint.comp Y₀) ((B ^ (m + 1)) u)⟫ = _
          rw [hY₀_sq]
        rw [h1, inner_L2Section_eq]
        have hstep1 : ∫ y : Euc k, (((B ^ (m + 1)) u : L2Section k S) : Euc k → ℝ) y *
              ((B ((B ^ (m + 1)) u) : L2Section k S) : Euc k → ℝ) y =
            ∫ y in S, ⟪fyOf y, u⟫ * ∫ y' in S, K y y' * ⟪fyOf y', u⟫ := by
          rw [← integral_indicator hS_meas]
          refine integral_congr_ae ?_
          filter_upwards [hB_pow_ae m u, hB_apply_ae ((B ^ (m + 1)) u), ((B ^ (m + 1)) u).2] with y hy1 hy2 hz
          by_cases hyS : y ∈ S
          · rw [Set.indicator_of_mem hyS, hy1, hy2, hfyOf_inner y u]
            congr 1
            refine setIntegral_congr_ae hS_meas ?_
            filter_upwards [hB_pow_ae m u] with y' hy' _
            rw [hy', hfyOf_inner y' u]
          · rw [Set.indicator_of_notMem hyS, hz hyS, zero_mul]
        rw [hstep1, Measure.volume_eq_prod, restrict_prod_eq_prod_restrict_loc hS_meas hS_meas hS_fin hS_fin]
        have hFub : Integrable (fun p : Euc k × Euc k =>
            K p.1 p.2 * (⟪fyOf p.1, u⟫ * ⟪fyOf p.2, u⟫))
            ((volume.restrict S).prod (volume.restrict S)) := by
          have hfin_p : ((volume.restrict S).prod (volume.restrict S)) Set.univ < ⊤ := by
            rw [← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ]
            exact ENNReal.mul_lt_top hS_fin hS_fin
          haveI : IsFiniteMeasure ((volume.restrict S).prod (volume.restrict S)) := ⟨hfin_p⟩
          have hmeas_u : Measurable (fun y : Euc k => ⟪fyOf y, u⟫) := by
            let um : Euc k → ℝ := (Lp.aestronglyMeasurable (u : L2Plane k)).mk (u : Euc k → ℝ)
            have hum_m : Measurable um := (Lp.aestronglyMeasurable (u : L2Plane k)).stronglyMeasurable_mk.measurable
            have hum_ae : (u : Euc k → ℝ) =ᵐ[volume] um := (Lp.aestronglyMeasurable (u : L2Plane k)).ae_eq_mk
            have heq_u : (fun y : Euc k => ∫ z in S, Km y z * um z) = fun y => ⟪fyOf y, u⟫ := by
              ext y; rw [hfyOf_inner y u]
              exact setIntegral_congr_ae hS_meas (hum_ae.mono fun z hz _ => by rw [hz])
            rw [← heq_u]
            exact (stronglyMeasurable_setIntegral_right hS_meas (hKm_meas.mul (hum_m.comp measurable_snd))).measurable
          refine (integrable_const (c := freeKernel k E l 0 * ((Real.sqrt (volume S).toReal * Cm * ‖u‖) ^ 2))).mono'
            (hK_meas.mul ((hmeas_u.comp measurable_fst).mul (hmeas_u.comp measurable_snd))).aestronglyMeasurable
            (Eventually.of_forall fun p => ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hK_nn p.1 p.2), sq]
          have hbd1 : |⟪fyOf p.1, u⟫| ≤ Real.sqrt (volume S).toReal * Cm * ‖u‖ :=
            (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hfyOf_norm_le p.1) (norm_nonneg u))
          have hbd2 : |⟪fyOf p.2, u⟫| ≤ Real.sqrt (volume S).toReal * Cm * ‖u‖ :=
            (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hfyOf_norm_le p.2) (norm_nonneg u))
          exact mul_le_mul (hK_le_C p.1 p.2)
            (mul_le_mul hbd1 hbd2 (abs_nonneg _) (by positivity)) (by positivity) hC0
        rw [MeasureTheory.integral_prod _ hFub]
        refine setIntegral_congr_fun hS_meas fun y _ => ?_
        rw [← integral_const_mul]
        refine setIntegral_congr_fun hS_meas fun y' _ => by ring
      rw [Finset.sum_congr rfl hterm_a]
      have hInt_term : ∀ a ∈ dyadicPosIdx M n S,
          IntegrableOn (fun p : Euc k × Euc k =>
            K p.1 p.2 * (⟪fyOf p.1, dyadicUnit M n hS_meas hS_fin a⟫ *
              ⟪fyOf p.2, dyadicUnit M n hS_meas hS_fin a⟫)) (S ×ˢ S) := by
        intro a _
        set u := dyadicUnit M n hS_meas hS_fin a
        have hS2_fin : volume (S ×ˢ S) < ⊤ := by
          rw [Measure.volume_eq_prod, Measure.prod_prod]; exact ENNReal.mul_lt_top hS_fin hS_fin
        have hmeas_u : Measurable (fun y : Euc k => ⟪fyOf y, u⟫) := by
          let um : Euc k → ℝ := (Lp.aestronglyMeasurable (u : L2Plane k)).mk (u : Euc k → ℝ)
          have hum_m : Measurable um := (Lp.aestronglyMeasurable (u : L2Plane k)).stronglyMeasurable_mk.measurable
          have hum_ae : (u : Euc k → ℝ) =ᵐ[volume] um := (Lp.aestronglyMeasurable (u : L2Plane k)).ae_eq_mk
          have heq_u : (fun y : Euc k => ∫ z in S, Km y z * um z) = fun y => ⟪fyOf y, u⟫ := by
            ext y; rw [hfyOf_inner y u]
            exact setIntegral_congr_ae hS_meas (hum_ae.mono fun z hz _ => by rw [hz])
          rw [← heq_u]
          exact (stronglyMeasurable_setIntegral_right hS_meas (hKm_meas.mul (hum_m.comp measurable_snd))).measurable
        refine (integrableOn_const (C := freeKernel k E l 0 * ((Real.sqrt (volume S).toReal * Cm * ‖u‖) ^ 2)) hS2_fin.ne).mono'
          (hK_meas.mul ((hmeas_u.comp measurable_fst).mul (hmeas_u.comp measurable_snd))).aestronglyMeasurable
          (Eventually.of_forall fun p => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hK_nn p.1 p.2), sq]
        have hbd1 : |⟪fyOf p.1, u⟫| ≤ Real.sqrt (volume S).toReal * Cm * ‖u‖ :=
          (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hfyOf_norm_le p.1) (norm_nonneg u))
        have hbd2 : |⟪fyOf p.2, u⟫| ≤ Real.sqrt (volume S).toReal * Cm * ‖u‖ :=
          (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hfyOf_norm_le p.2) (norm_nonneg u))
        exact mul_le_mul (hK_le_C p.1 p.2) (mul_le_mul hbd1 hbd2 (abs_nonneg _) (by positivity)) (by positivity) hC0
      rw [← integral_finset_sum_loc _ hInt_term]
      refine setIntegral_congr_fun (hS_meas.prod hS_meas) fun p _ => ?_
      rw [hP_inner p.1 p.2, Finset.mul_sum]
    have hlim_rhs : Tendsto (fun n => ∑ a ∈ dyadicPosIdx M n S, ‖A (dyadicUnit M n hS_meas hS_fin a)‖ ^ 2)
        atTop (nhds Ival) := by
      simp_rw [hproj_sum]
      have hS2_fin : volume (S ×ˢ S) < ⊤ := by
        rw [Measure.volume_eq_prod, Measure.prod_prod]; exact ENNReal.mul_lt_top hS_fin hS_fin
      refine MeasureTheory.tendsto_integral_of_dominated_convergence
        (fun _ : Euc k × Euc k => freeKernel k E l 0 * (Real.sqrt (volume S).toReal * Cm) ^ 2)
        ?_ (integrableOn_const hS2_fin.ne) ?_ ?_
      · intro n
        obtain ⟨hu_n, hu_o⟩ := dyadicUnit_orthonormal M n hS_meas hS_fin
        have hP_eq : ∀ p : Euc k × Euc k,
            K p.1 p.2 * ⟪dyadicProj M n hS_meas hS_fin (fyOf p.1), dyadicProj M n hS_meas hS_fin (fyOf p.2)⟫ =
            K p.1 p.2 * ∑ a ∈ dyadicPosIdx M n S,
              ⟪fyOf p.1, dyadicUnit M n hS_meas hS_fin a⟫ * ⟪fyOf p.2, dyadicUnit M n hS_meas hS_fin a⟫ := fun p => by
          congr 1; rw [dyadicProj_apply, dyadicProj_apply, sum_inner]
          refine Finset.sum_congr rfl fun a ha => ?_
          rw [inner_sum, Finset.sum_eq_single a]
          · rw [l2Section_inner_smul_left, l2Section_inner_smul_right, real_inner_self_eq_norm_sq, hu_n a ha,
              one_pow, mul_one, real_inner_comm (fyOf p.1), real_inner_comm (fyOf p.2)]
          · intro b hb hba; rw [l2Section_inner_smul_left, l2Section_inner_smul_right, hu_o a ha b hb hba.symm, mul_zero, mul_zero]
          · intro hna; exact absurd ha hna
        have hmeas_sum : Measurable (fun p : Euc k × Euc k =>
            K p.1 p.2 * ∑ a ∈ dyadicPosIdx M n S,
              ⟪fyOf p.1, dyadicUnit M n hS_meas hS_fin a⟫ * ⟪fyOf p.2, dyadicUnit M n hS_meas hS_fin a⟫) := by
          refine hK_meas.mul (Finset.measurable_sum _ fun a _ => ?_)
          set u := dyadicUnit M n hS_meas hS_fin a
          have hmeas_u : Measurable (fun y : Euc k => ⟪fyOf y, u⟫) := by
            let um : Euc k → ℝ := (Lp.aestronglyMeasurable (u : L2Plane k)).mk (u : Euc k → ℝ)
            have hum_m : Measurable um := (Lp.aestronglyMeasurable (u : L2Plane k)).stronglyMeasurable_mk.measurable
            have hum_ae : (u : Euc k → ℝ) =ᵐ[volume] um := (Lp.aestronglyMeasurable (u : L2Plane k)).ae_eq_mk
            have heq_u : (fun y : Euc k => ∫ z in S, Km y z * um z) = fun y => ⟪fyOf y, u⟫ := by
              ext y; rw [hfyOf_inner y u]
              exact setIntegral_congr_ae hS_meas (hum_ae.mono fun z hz _ => by rw [hz])
            rw [← heq_u]
            exact (stronglyMeasurable_setIntegral_right hS_meas (hKm_meas.mul (hum_m.comp measurable_snd))).measurable
          exact (hmeas_u.comp measurable_fst).mul (hmeas_u.comp measurable_snd)
        exact hmeas_sum.aestronglyMeasurable.congr (Eventually.of_forall fun p => (hP_eq p).symm)
      · intro n; refine Eventually.of_forall fun p => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nn p.1 p.2), sq]
        refine mul_le_mul (hK_le_C p.1 p.2) ?_ (abs_nonneg _) hC0
        calc |⟪dyadicProj M n hS_meas hS_fin (fyOf p.1), dyadicProj M n hS_meas hS_fin (fyOf p.2)⟫|
            ≤ ‖dyadicProj M n hS_meas hS_fin (fyOf p.1)‖ * ‖dyadicProj M n hS_meas hS_fin (fyOf p.2)‖ :=
              abs_real_inner_le_norm _ _
          _ ≤ ‖fyOf p.1‖ * ‖fyOf p.2‖ :=
              mul_le_mul (norm_dyadicProj_le M n hS_meas hS_fin _) (norm_dyadicProj_le M n hS_meas hS_fin _)
                (norm_nonneg _) (norm_nonneg _)
          _ ≤ (Real.sqrt (volume S).toReal * Cm) * (Real.sqrt (volume S).toReal * Cm) :=
              mul_le_mul (hfyOf_norm_le p.1) (hfyOf_norm_le p.2) (norm_nonneg _) (by positivity)
      · refine Eventually.of_forall fun p => ?_
        exact tendsto_const_nhds.mul (Filter.Tendsto.inner (𝕜 := ℝ)
          (tendsto_dyadicProj hS_open hS_fin hSM (fyOf p.1))
          (tendsto_dyadicProj hS_open hS_fin hSM (fyOf p.2)))
    refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (Eventually.of_forall fun n => ?_)
    obtain ⟨hu_n, hu_o⟩ := dyadicUnit_orthonormal M n hS_meas hS_fin
    dsimp only [dyadicProj]
    exact bessel_comp_proj_le (dyadicPosIdx M n S) (dyadicUnit M n hS_meas hS_fin) hu_n hu_o A e he
  have hsum_A := (sum_sq_singularValue_le_of_hs hA_approx (Real.sqrt_nonneg Ival) hhs_A).1 N
  rw [Real.sq_sqrt hIval_nn] at hsum_A
  have hLHS_eq : ∑ j ∈ Finset.range N, (singularValue B j) ^ q =
      ∑ j ∈ Finset.range N, (singularValue A j) ^ 2 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← singularValue_adjoint_comp_self hA_approx j, hA_sq,
      singularValue_pow_of_pos_symm hB_sa hB_pos hB_approx hq j]
  rw [hLHS_eq]
  refine hsum_A.trans ?_
  -- Compare Ival = ∫_{S×S} K(y, y') ∫_S Km(y, z) Km(y', z) dz ≤ ∫_S iterKernelOn S G (q - 1) y y!
  have hG_m := iterKernelOn_props hS_meas hS_fin hG_meas hC0 hG_nn hG_le m
  have hG_2m1 := iterKernelOn_props hS_meas hS_fin hG_meas hC0 hG_nn hG_le (m + m + 1)
  have hS2_fin : volume (S ×ˢ S) < ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]; exact ENNReal.mul_lt_top hS_fin hS_fin
  have hI_le : Ival ≤ ∫ p : Euc k × Euc k in S ×ˢ S,
      G p.1 p.2 * iterKernelOn S G (m + m + 1) p.2 p.1 := by
    have hInt1 : IntegrableOn (fun p : Euc k × Euc k => K p.1 p.2 * ⟪fyOf p.1, fyOf p.2⟫) (S ×ˢ S) := by
      have hsm : StronglyMeasurable (fun p : Euc k × Euc k => ∫ z in S, Km p.1 z * Km p.2 z) :=
        stronglyMeasurable_setIntegral_right hS_meas
          (F := fun (p : Euc k × Euc k) z => Km p.1 z * Km p.2 z)
          ((hKm_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
            (hKm_meas.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
      refine (integrableOn_const (C := freeKernel k E l 0 * (Real.sqrt (volume S).toReal * Cm) ^ 2) hS2_fin.ne).mono'
        (hK_meas.aestronglyMeasurable.mul (hsm.aestronglyMeasurable.congr (Eventually.of_forall fun p => (hfyOf_inner2 p.1 p.2).symm)))
        (Eventually.of_forall fun p => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nn p.1 p.2), sq]
      exact mul_le_mul (hK_le_C p.1 p.2)
        ((abs_real_inner_le_norm _ _).trans (mul_le_mul (hfyOf_norm_le p.1) (hfyOf_norm_le p.2) (norm_nonneg _) (by positivity)))
        (abs_nonneg _) hC0
    have hInt2 : IntegrableOn (fun p : Euc k × Euc k => G p.1 p.2 * iterKernelOn S G (m + m + 1) p.2 p.1) (S ×ˢ S) :=
      (integrableOn_const (C := freeKernel k E l 0 * ((freeKernel k E l 0) ^ (m + m + 1 + 1) * (volume S).toReal ^ (m + m + 1))) hS2_fin.ne).mono'
        (hG_meas.mul (hG_2m1.1.comp (measurable_snd.prodMk measurable_fst))).aestronglyMeasurable
        (Eventually.of_forall fun p => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hG_nn p.1 p.2) (hG_2m1.2.1 p.2 p.1))]
          exact mul_le_mul (hG_le p.1 p.2) (hG_2m1.2.2 p.2 p.1) (hG_2m1.2.1 p.2 p.1) hC0)
    refine setIntegral_mono_on hInt1 hInt2 (hS_meas.prod hS_meas) fun p _ => ?_
    rw [hfyOf_inner2 p.1 p.2, ← iterKernelOn_assoc hS_meas hS_fin hG_meas hC0 hG_nn hG_le m m p.2 p.1]
    have hinner : ∫ z in S, Km p.1 z * Km p.2 z ≤
        ∫ z in S, iterKernelOn S G m p.2 z * iterKernelOn S G m z p.1 := by
      have hIa : IntegrableOn (fun z => Km p.1 z * Km p.2 z) S :=
        (integrableOn_const (C := Cm ^ 2) hS_fin.ne).mono'
          ((hKm_meas.comp (measurable_const.prodMk measurable_id)).mul
            (hKm_meas.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
          (Eventually.of_forall fun z => by
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hKm_nn p.1 z) (hKm_nn p.2 z)), sq]
            exact mul_le_mul (hKm_le p.1 z) (hKm_le p.2 z) (hKm_nn p.2 z) (by positivity))
      have hIb : IntegrableOn (fun z => iterKernelOn S G m p.2 z * iterKernelOn S G m z p.1) S :=
        (integrableOn_const (C := Cm ^ 2) hS_fin.ne).mono'
          ((hG_m.1.comp (measurable_const.prodMk measurable_id)).mul
            (hG_m.1.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
          (Eventually.of_forall fun z => by
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hG_m.2.1 p.2 z) (hG_m.2.1 z p.1)), sq]
            exact mul_le_mul (hG_m.2.2 p.2 z) (hG_m.2.2 z p.1) (hG_m.2.1 z p.1) (by positivity))
      refine setIntegral_mono_on hIa hIb hS_meas fun z _ => ?_
      have h1 := iterKernelOn_mono hS_meas hS_fin hK_meas hG_meas hC0 hK_nn hG_nn hG_le hK_le_G m p.1 z
      have h2 := iterKernelOn_mono hS_meas hS_fin hK_meas hG_meas hC0 hK_nn hG_nn hG_le hK_le_G m p.2 z
      rw [iterKernelOn_symm hS_meas hS_fin hG_meas hC0 hG_nn hG_le hG_sym m z p.1, mul_comm (Km p.1 z)]
      exact mul_le_mul h2 h1 (hKm_nn p.1 z) (hG_m.2.1 p.2 z)
    exact mul_le_mul (hK_le_G p.1 p.2) hinner
      (setIntegral_nonneg hS_meas fun z _ => mul_nonneg (hKm_nn p.1 z) (hKm_nn p.2 z)) (hG_nn p.1 p.2)
  refine hI_le.trans (le_of_eq ?_)
  rw [Measure.volume_eq_prod, restrict_prod_eq_prod_restrict_loc hS_meas hS_meas hS_fin hS_fin]
  have hFubG : Integrable (fun p : Euc k × Euc k => G p.1 p.2 * iterKernelOn S G (m + m + 1) p.2 p.1)
      ((volume.restrict S).prod (volume.restrict S)) := by
    have hInt2 : IntegrableOn (fun p : Euc k × Euc k => G p.1 p.2 * iterKernelOn S G (m + m + 1) p.2 p.1) (S ×ˢ S) :=
      (integrableOn_const (C := freeKernel k E l 0 * ((freeKernel k E l 0) ^ (m + m + 1 + 1) * (volume S).toReal ^ (m + m + 1))) hS2_fin.ne).mono'
        (hG_meas.mul (hG_2m1.1.comp (measurable_snd.prodMk measurable_fst))).aestronglyMeasurable
        (Eventually.of_forall fun p => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hG_nn p.1 p.2) (hG_2m1.2.1 p.2 p.1))]
          exact mul_le_mul (hG_le p.1 p.2) (hG_2m1.2.2 p.2 p.1) (hG_2m1.2.1 p.2 p.1) hC0)
    simpa [IntegrableOn, Measure.volume_eq_prod, restrict_prod_eq_prod_restrict_loc hS_meas hS_meas hS_fin hS_fin] using hInt2
  rw [MeasureTheory.integral_prod _ hFubG]
  have hidx : 2 * (m + 1) = (m + m + 1) + 1 := by omega
  rw [hidx]; rfl

/-- Schatten `q`-th power partial-sum bound for the symmetric double operator
`B = symmDoubleOp E l hl O` for every integer `q ≥ 1` in terms of the cyclic `freeKernel` integral! -/
theorem sum_pow_singularValue_symmDouble_le {k : ℕ} (hk : 1 ≤ k) {E l : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) {O : Set (SlabPoint k)} (hO : IsBoundedOpenSlab k l O)
    {q : ℕ} (hq : 1 ≤ q) :
    let S := sectionAt O 0
    let G := fun y y' : Euc k => freeKernel k E l (y - y')
    ∀ N : ℕ, ∑ j ∈ Finset.range N, (singularValue (transmissionOp k E l (doubleLower l O)) j) ^ q ≤
      if q = 1 then sectionArea O 0 * freeKernel k E l 0
      else ∫ y in S, iterKernelOn S G (q - 1) y y := by
  intro S G N
  have hsing_B : ∀ j, singularValue (transmissionOp k E l (doubleLower l O)) j =
      singularValue (symmDoubleOp E l hl O) j :=
    fun j => (singularValue_symmDoubleOp E l hl O j).symm
  simp_rw [hsing_B]
  by_cases hq1 : q = 1
  · subst hq1
    rw [ite_eq_left rfl]
    simpa only [pow_one] using sum_singularValue_symmDouble_q1 hk hl hE hO N
  · rw [ite_eq_right hq1]
    rcases Nat.even_or_odd q with ⟨t, ht⟩ | ⟨t, ht⟩
    · have ht1 : 1 ≤ t := by omega
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht1
      have hq_eq : q = 2 * (m + 1) := by omega
      rw [hq_eq]
      exact sum_pow_singularValue_symmDouble_even hk hl hE hO m N
    · have ht1 : 1 ≤ t := by omega
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht1
      have hq_eq : q = 2 * (m + 1) + 1 := by omega
      rw [hq_eq, Nat.add_sub_cancel]
      exact sum_pow_singularValue_symmDouble_odd hk hl hE hO m N

end DyadicAndIteratedKernels

/-! ## Section 4: Box-kernel cyclic integral bound `∫_S K_l^{*q}(y, y) ≤ |S| * freeSchattenConst k E l q` -/

section BoxKernelCyclicBound

private lemma summable_pi_prod_loc {k : ℕ} {f : Fin k → ℕ → ℝ}
    (hnn : ∀ i n, 0 ≤ f i n) (hsum : ∀ i, Summable (f i)) :
    Summable (fun j : Fin k → ℕ => ∏ i : Fin k, f i (j i)) ∧
      ∑' j : Fin k → ℕ, ∏ i : Fin k, f i (j i) = ∏ i : Fin k, ∑' n : ℕ, f i n := by
  induction k with
  | zero => exact ⟨Summable.of_finite, by rw [tsum_fintype]; simp⟩
  | succ k ih =>
    obtain ⟨hsum', htsum'⟩ := ih (f := fun i n => f i.succ n) (fun i n => hnn i.succ n) (fun i => hsum i.succ)
    let e : (ℕ × (Fin k → ℕ)) ≃ (Fin (k + 1) → ℕ) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun g => (g 0, fun i => g i.succ)
        left_inv := fun ⟨a, g⟩ => by ext <;> simp
        right_inv := fun g => by ext i; refine Fin.cases ?_ ?_ i <;> simp }
    have hcomp : ∀ p : ℕ × (Fin k → ℕ),
        (∏ i : Fin (k + 1), f i (e p i)) = f 0 p.1 * ∏ i : Fin k, f i.succ (p.2 i) := fun p => by
      rw [Fin.prod_univ_succ]; simp [e]
    have hmul : Summable (fun p : ℕ × (Fin k → ℕ) => f 0 p.1 * ∏ i : Fin k, f i.succ (p.2 i)) :=
      Summable.mul_of_nonneg (hsum 0) hsum' (fun n => hnn 0 n)
        (fun j => Finset.prod_nonneg fun i _ => hnn i.succ (j i))
    have hsum_e : Summable (fun j : Fin (k + 1) → ℕ => ∏ i : Fin (k + 1), f i (j i)) := by
      rw [← e.summable_iff]; exact hmul.congr fun p => (hcomp p).symm
    refine ⟨hsum_e, ?_⟩
    rw [← e.tsum_eq]; simp_rw [hcomp]
    rw [← tsum_mul_tsum_of_summable_norm (hsum 0).norm hsum'.norm, htsum', Fin.prod_univ_succ]

private lemma geom_1d_bound_loc {α R : ℝ} (hα : 0 < α) (hR : 0 < R) :
    Summable (fun n : ℕ => (1 / R) * Real.exp (-(α / R) * ((n + 1 : ℕ) : ℝ))) ∧
      ∑' n : ℕ, (1 / R) * Real.exp (-(α / R) * ((n + 1 : ℕ) : ℝ)) ≤ 1 / α := by
  set q : ℝ := Real.exp (-(α / R))
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_lt1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (div_pos hα hR))
  have hrew : (fun n : ℕ => (1 / R) * Real.exp (-(α / R) * ((n + 1 : ℕ) : ℝ))) =
      fun n : ℕ => ((1 / R) * q) * q ^ n := by
    ext n; rw [mul_assoc, ← Real.exp_natCast_mul, ← Real.exp_add]; congr 2; push_cast; ring
  rw [hrew]
  have hgeom : Summable (fun n : ℕ => q ^ n) := summable_geometric_of_lt_one hq_pos.le hq_lt1
  refine ⟨hgeom.mul_left _, ?_⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one hq_pos.le hq_lt1]
  have h1mq_pos : 0 < 1 - q := by linarith
  have hexp_sub : α / R ≤ Real.exp (α / R) - 1 := by linarith [Real.add_one_le_exp (α / R)]
  have hmul_eq : q * (Real.exp (α / R) - 1) = 1 - q := by
    dsimp only [q]; rw [mul_sub, mul_one, ← Real.exp_add]; simp
  have hquot : q * (1 - q)⁻¹ = (Real.exp (α / R) - 1)⁻¹ := by
    have hexp_pos : 0 < Real.exp (α / R) - 1 := by linarith [div_pos hα hR]
    field_simp [h1mq_pos.ne', hexp_pos.ne']; linarith
  rw [mul_assoc, hquot]
  have hinv_le : (Real.exp (α / R) - 1)⁻¹ ≤ (α / R)⁻¹ := inv_anti₀ (div_pos hα hR) hexp_sub
  calc (1 / R) * (Real.exp (α / R) - 1)⁻¹ ≤ (1 / R) * (α / R)⁻¹ := mul_le_mul_of_nonneg_left hinv_le (by positivity)
    _ = 1 / α := by field_simp [hR.ne', hα.ne']

/-- Spectral `q`-th power of the finite-box kernel on `(-R, R)^k`. -/
def boxKernelPow {k : ℕ} (E l R : ℝ) (q : ℕ) (y y' : Euc k) : ℝ :=
  ∑' j : Fin k → ℕ,
    (gFunc E l (boxFreq (fun _ => -R) (fun _ => R) j)) ^ q *
      boxSine (fun _ => -R) (fun _ => R) j y *
      boxSine (fun _ => -R) (fun _ => R) j y'

lemma boxKernelPow_one {k : ℕ} (E l R : ℝ) (y y' : Euc k) :
    boxKernelPow E l R 1 y y' = boxKernel E l R y y' := by
  unfold boxKernelPow boxKernel; simp

private lemma abs_boxSine_symm_mul_le_loc {k : ℕ} {R : ℝ} (hR : 0 < R)
    (j : Fin k → ℕ) (y y' : Euc k) :
    |boxSine (fun _ => -R) (fun _ => R) j y * boxSine (fun _ => -R) (fun _ => R) j y'| ≤ (1 / R) ^ k := by
  have h1 := abs_boxSine_le (fun _ : Fin k => -R) (fun _ : Fin k => R) j y
  have h2 := abs_boxSine_le (fun _ : Fin k => -R) (fun _ : Fin k => R) j y'
  have hsimp : ∏ _i : Fin k, Real.sqrt (2 / (R - -R)) = Real.sqrt (1 / R) ^ k := by
    have hdiv : 2 / (R - -R) = 1 / R := by
      have : R - -R = 2 * R := by ring
      rw [this]; field_simp [hR.ne']
    rw [hdiv]; simp
  rw [hsimp] at h1 h2
  rw [abs_mul]
  calc |boxSine (fun _ => -R) (fun _ => R) j y| * |boxSine (fun _ => -R) (fun _ => R) j y'|
      ≤ Real.sqrt (1 / R) ^ k * Real.sqrt (1 / R) ^ k := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    _ = (Real.sqrt (1 / R) * Real.sqrt (1 / R)) ^ k := (mul_pow _ _ k).symm
    _ = (1 / R) ^ k := by rw [Real.mul_self_sqrt (by positivity)]

/-- Uniform summability and pointwise bound on `boxKernelPow E l R q` for all `R > 0` and `q ≥ 1`. -/
lemma boxKernelPow_summable_bound {k : ℕ} {E l : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) {q : ℕ} (hq : 1 ≤ q) :
    ∃ M > 0, ∀ {R : ℝ}, 0 < R →
      Summable (fun j : Fin k → ℕ => (1 / R) ^ k * (gFunc E l ‖gridPt R j‖) ^ q) ∧
      (∑' j : Fin k → ℕ, (1 / R) ^ k * (gFunc E l ‖gridPt R j‖) ^ q ≤ M) ∧
      (∀ y y' : Euc k, |boxKernelPow E l R q y y'| ≤ M) := by
  obtain ⟨C, hC_pos, hC⟩ := FreeSlab.gFunc_exp_decay hl hE
  set α : ℝ := (l / 2) * Real.pi / (2 * ((k : ℝ) + 1))
  have hα : 0 < α := by positivity
  set Cq : ℝ := (gFunc E l 0) ^ (q - 1) * C
  have hCq_pos : 0 < Cq := mul_pos (pow_pos (gFunc_pos hl hE le_rfl) _) hC_pos
  refine ⟨Cq * (1 / α) ^ k, mul_pos hCq_pos (by positivity), fun {R} hR => ?_⟩
  let f : Fin k → ℕ → ℝ := fun _ n => (1 / R) * Real.exp (-(α / R) * ((n + 1 : ℕ) : ℝ))
  have hf_1d : ∀ i : Fin k, Summable (f i) ∧ ∑' n : ℕ, f i n ≤ 1 / α := fun _ => geom_1d_bound_loc hα hR
  obtain ⟨hprod_sum, hprod_eq⟩ := summable_pi_prod_loc (fun _ _ => by positivity) fun i => (hf_1d i).1
  have hdom : ∀ j : Fin k → ℕ,
      (1 / R) ^ k * (gFunc E l ‖gridPt R j‖) ^ q ≤ Cq * ∏ i : Fin k, f i (j i) := by
    intro j
    have hg_le1 : (gFunc E l ‖gridPt R j‖) ^ q ≤ Cq * Real.exp (-(l / 2) * ‖gridPt R j‖) := by
      have hpow : (gFunc E l ‖gridPt R j‖) ^ q = (gFunc E l ‖gridPt R j‖) ^ (q - 1) * gFunc E l ‖gridPt R j‖ := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hq; simp [pow_succ]
      rw [hpow]
      have h1 : (gFunc E l ‖gridPt R j‖) ^ (q - 1) ≤ (gFunc E l 0) ^ (q - 1) :=
        pow_le_pow_left₀ (gFunc_pos hl hE (norm_nonneg _)).le (gFunc_antitone hl hE le_rfl (norm_nonneg _)) _
      have h2 := hC ‖gridPt R j‖ (norm_nonneg _)
      calc (gFunc E l ‖gridPt R j‖) ^ (q - 1) * gFunc E l ‖gridPt R j‖
          ≤ (gFunc E l 0) ^ (q - 1) * (C * Real.exp (-(l / 2) * ‖gridPt R j‖)) :=
            mul_le_mul h1 h2 (gFunc_pos hl hE (norm_nonneg _)).le (pow_nonneg (gFunc_pos hl hE le_rfl).le _)
        _ = Cq * Real.exp (-(l / 2) * ‖gridPt R j‖) := by dsimp [Cq]; ring
    have hexp_le : (1 / R) ^ k * Real.exp (-(l / 2) * ‖gridPt R j‖) ≤ ∏ i : Fin k, f i (j i) := by
      have hprod_rew : ∏ i : Fin k, f i (j i) =
          (1 / R) ^ k * Real.exp (-(α / R) * ∑ i : Fin k, ((j i + 1 : ℕ) : ℝ)) := by
        dsimp [f]; rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← Real.exp_sum, ← Finset.mul_sum]
      rw [hprod_rew]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      have hsum_le : (Real.pi / (2 * R)) * ∑ i : Fin k, ((j i + 1 : ℕ) : ℝ) ≤ ((k : ℝ) + 1) * ‖gridPt R j‖ := by
        rw [Finset.mul_sum]
        calc ∑ i : Fin k, (Real.pi / (2 * R)) * ((j i + 1 : ℕ) : ℝ)
            ≤ ∑ _i : Fin k, ‖gridPt R j‖ := Finset.sum_le_sum fun i _ => by
              have h1 := PiLp.norm_apply_le (gridPt R j) i
              rwa [gridPt_apply, Real.norm_eq_abs, abs_of_pos (by positivity)] at h1
          _ = (k : ℝ) * ‖gridPt R j‖ := by simp
          _ ≤ ((k : ℝ) + 1) * ‖gridPt R j‖ := by nlinarith [norm_nonneg (gridPt R j)]
      have hα_eq : α / R = ((l / 2) / ((k : ℝ) + 1)) * (Real.pi / (2 * R)) := by
        dsimp [α]
        have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hk1, hR.ne']
      have hmul := mul_le_mul_of_nonneg_left hsum_le (show 0 ≤ (l / 2) / ((k : ℝ) + 1) by positivity)
      have hsimp : (l / 2) / ((k : ℝ) + 1) * (((k : ℝ) + 1) * ‖gridPt R j‖) = (l / 2) * ‖gridPt R j‖ := by
        have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hk1]
      have hrew_lhs : (α / R) * ∑ i : Fin k, ((j i + 1 : ℕ) : ℝ) =
          (l / 2) / ((k : ℝ) + 1) * ((Real.pi / (2 * R)) * ∑ i : Fin k, ((j i + 1 : ℕ) : ℝ)) := by
        rw [hα_eq]; ring
      linarith
    calc (1 / R) ^ k * (gFunc E l ‖gridPt R j‖) ^ q
        ≤ (1 / R) ^ k * (Cq * Real.exp (-(l / 2) * ‖gridPt R j‖)) := mul_le_mul_of_nonneg_left hg_le1 (by positivity)
      _ = Cq * ((1 / R) ^ k * Real.exp (-(l / 2) * ‖gridPt R j‖)) := by ring
      _ ≤ Cq * ∏ i : Fin k, f i (j i) := mul_le_mul_of_nonneg_left hexp_le hCq_pos.le
  have hsum : Summable (fun j : Fin k → ℕ => (1 / R) ^ k * (gFunc E l ‖gridPt R j‖) ^ q) :=
    Summable.of_nonneg_of_le (fun j => mul_nonneg (by positivity) (pow_nonneg (gFunc_pos hl hE (norm_nonneg _)).le _))
      hdom (hprod_sum.mul_left Cq)
  have hle_M : ∑' j : Fin k → ℕ, (1 / R) ^ k * (gFunc E l ‖gridPt R j‖) ^ q ≤ Cq * (1 / α) ^ k := by
    calc ∑' j : Fin k → ℕ, (1 / R) ^ k * (gFunc E l ‖gridPt R j‖) ^ q
        ≤ ∑' j : Fin k → ℕ, Cq * ∏ i : Fin k, f i (j i) :=
          Summable.tsum_le_tsum hdom hsum (hprod_sum.mul_left Cq)
      _ = Cq * ∏ i : Fin k, ∑' n : ℕ, f i n := by rw [tsum_mul_left, hprod_eq]
      _ ≤ Cq * ∏ _i : Fin k, (1 / α) :=
          mul_le_mul_of_nonneg_left
            (finset_prod_le_prod_loc Finset.univ (fun i _ => tsum_nonneg fun _ => by positivity) fun i _ => (hf_1d i).2)
            hCq_pos.le
      _ = Cq * (1 / α) ^ k := by simp
  refine ⟨hsum, hle_M, fun y y' => ?_⟩
  have hterm_bd : ∀ j : Fin k → ℕ,
      ‖(gFunc E l (boxFreq (fun _ => -R) (fun _ => R) j)) ^ q *
        boxSine (fun _ => -R) (fun _ => R) j y * boxSine (fun _ => -R) (fun _ => R) j y'‖ ≤
      (1 / R) ^ k * (gFunc E l ‖gridPt R j‖) ^ q := fun j => by
    rw [Real.norm_eq_abs, mul_assoc, abs_mul, ← norm_gridPt hR j,
      abs_of_nonneg (pow_nonneg (gFunc_pos hl hE (norm_nonneg _)).le q), mul_comm ((1 / R) ^ k)]
    exact mul_le_mul_of_nonneg_left (abs_boxSine_symm_mul_le_loc hR j y y')
      (pow_nonneg (gFunc_pos hl hE (norm_nonneg _)).le q)
  have hsn : Summable (fun j : Fin k → ℕ =>
      ‖(gFunc E l (boxFreq (fun _ => -R) (fun _ => R) j)) ^ q *
        boxSine (fun _ => -R) (fun _ => R) j y * boxSine (fun _ => -R) (fun _ => R) j y'‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_bd hsum
  unfold boxKernelPow
  calc |∑' j : Fin k → ℕ, (gFunc E l (boxFreq (fun _ => -R) (fun _ => R) j)) ^ q *
          boxSine (fun _ => -R) (fun _ => R) j y * boxSine (fun _ => -R) (fun _ => R) j y'|
      = ‖∑' j : Fin k → ℕ, (gFunc E l (boxFreq (fun _ => -R) (fun _ => R) j)) ^ q *
          boxSine (fun _ => -R) (fun _ => R) j y * boxSine (fun _ => -R) (fun _ => R) j y'‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' j : Fin k → ℕ, ‖(gFunc E l (boxFreq (fun _ => -R) (fun _ => R) j)) ^ q *
          boxSine (fun _ => -R) (fun _ => R) j y * boxSine (fun _ => -R) (fun _ => R) j y'‖ := norm_tsum_le_tsum_norm hsn
    _ ≤ ∑' j : Fin k → ℕ, (1 / R) ^ k * (gFunc E l ‖gridPt R j‖) ^ q := Summable.tsum_le_tsum hterm_bd hsn hsum
    _ ≤ Cq * (1 / α) ^ k := hle_M

/-- Continuity of `boxKernelPow E l R q` on `ℝ^k × ℝ^k`. -/
lemma continuous_boxKernelPow {k : ℕ} {E l R : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) (hR : 0 < R) {q : ℕ} (hq : 1 ≤ q) :
    Continuous (Function.uncurry (boxKernelPow (k := k) E l R q)) := by
  obtain ⟨_, _, hB⟩ := boxKernelPow_summable_bound (k := k) hl hE hq
  obtain ⟨hsum, _, _⟩ := hB hR
  exact continuous_tsum
    (fun j => (continuous_const.mul ((contDiff_boxSine (fun _ => -R) (fun _ => R) j).continuous.comp continuous_fst)).mul
      ((contDiff_boxSine (fun _ => -R) (fun _ => R) j).continuous.comp continuous_snd))
    hsum
    (fun j p => by
      rw [Real.norm_eq_abs, mul_assoc, abs_mul, ← norm_gridPt hR j,
        abs_of_nonneg (pow_nonneg (gFunc_pos hl hE (norm_nonneg _)).le q), mul_comm ((1 / R) ^ k)]
      exact mul_le_mul_of_nonneg_left (abs_boxSine_symm_mul_le_loc hR j p.1 p.2)
        (pow_nonneg (gFunc_pos hl hE (norm_nonneg _)).le q))

private lemma boxKernel_double_integral_eq_tsum {k : ℕ} {E l R : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) (hR : 0 < R)
    (f g : TestFnPlane k (openBox (fun _ : Fin k => -R) (fun _ : Fin k => R))) :
    ∫ y : Euc k, g.toFun y * ∫ y' : Euc k, boxKernel E l R y y' * f.toFun y' =
      ∑' j : Fin k → ℕ, gFunc E l (boxFreq (fun _ => -R) (fun _ => R) j) *
        boxCoeff (fun _ => -R) (fun _ => R) f.toFun j *
        boxCoeff (fun _ => -R) (fun _ => R) g.toFun j := by
  let B_R := openBox (fun _ : Fin k => -R) (fun _ : Fin k => R)
  obtain ⟨_, _, hM⟩ := boxKernelPow_summable_bound (k := k) hl hE (q := 1) le_rfl
  obtain ⟨hsum_dom, _, _⟩ := hM hR
  have hsum1 : Summable (fun j : Fin k → ℕ => (1 / R) ^ k * gFunc E l ‖gridPt R j‖) :=
    hsum_dom.congr fun j => by rw [pow_one]
  have hcoeff_eq : ∀ (h : TestFnPlane k B_R) (j : Fin k → ℕ),
      boxCoeff (fun _ => -R) (fun _ => R) h.toFun j = ∫ z : Euc k, h.toFun z * boxSine (fun _ => -R) (fun _ => R) j z := by
    intro h j; unfold boxCoeff; rw [← integral_indicator (measurableSet_openBox _ _)]
    congr 1; ext z; by_cases hz : z ∈ B_R
    · exact Set.indicator_of_mem hz _
    · rw [Set.indicator_of_notMem hz]
      have h0 : h.toFun z = 0 := by by_contra hne; exact hz (h.tsupport_subset (subset_tsupport _ hne))
      simp [h0]
  have hinner : ∀ y : Euc k, ∫ y' : Euc k, boxKernel E l R y y' * f.toFun y' =
      ∑' j : Fin k → ℕ, (gFunc E l (boxFreq (fun _ => -R) (fun _ => R) j) *
        boxCoeff (fun _ => -R) (fun _ => R) f.toFun j) * boxSine (fun _ => -R) (fun _ => R) j y := by
    intro y
    have hrew : (fun y' => boxKernel E l R y y' * f.toFun y') = fun y' =>
        ∑' j, (gFunc E l (boxFreq (fun _ => -R) (fun _ => R) j) * boxSine (fun _ => -R) (fun _ => R) j y *
          boxSine (fun _ => -R) (fun _ => R) j y') * f.toFun y' := by
      ext y'; unfold boxKernel; exact tsum_mul_right.symm
    rw [hrew, MeasureTheory.integral_tsum]
    · refine tsum_congr fun j => ?_
      have hpull : (fun y' => (gFunc E l (boxFreq (fun _ => -R) (fun _ => R) j) *
          boxSine (fun _ => -R) (fun _ => R) j y * boxSine (fun _ => -R) (fun _ => R) j y') * f.toFun y') =
          fun y' => (gFunc E l (boxFreq (fun _ => -R) (fun _ => R) j) *
            boxSine (fun _ => -R) (fun _ => R) j y) * (f.toFun y' * boxSine (fun _ => -R) (fun _ => R) j y') := by
        ext y'; ring
      rw [hpull, integral_const_mul, ← hcoeff_eq f j]; ring
    · intro j; exact ((continuous_const.mul (contDiff_boxSine _ _ j).continuous).mul f.contDiff.continuous).aestronglyMeasurable
    · have hf_int : Integrable f.toFun volume :=
        f.contDiff.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
      have hle : ∑' j : Fin k → ℕ, ∫⁻ y', ‖(gFunc E l (boxFreq (fun _ => -R) (fun _ => R) j) *
          boxSine (fun _ => -R) (fun _ => R) j y * boxSine (fun _ => -R) (fun _ => R) j y') * f.toFun y'‖ₑ ≤
          (∑' j : Fin k → ℕ, ENNReal.ofReal ((1 / R) ^ k * gFunc E l ‖gridPt R j‖)) * ∫⁻ y', ‖f.toFun y'‖ₑ := by
        rw [← ENNReal.tsum_mul_right]
        refine tsum_le_tsum fun j => ?_
        rw [← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine MeasureTheory.lintegral_mono fun y' => ?_
        rw [eNorm_mul]
        refine mul_le_mul_of_nonneg_right ?_ zero_le
        rw [Real.eNorm_eq_ofReal_abs, mul_assoc, abs_mul, ← norm_gridPt hR j,
          abs_of_pos (gFunc_pos hl hE (norm_nonneg _)), mul_comm ((1 / R) ^ k)]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (abs_boxSine_symm_mul_le_loc hR j y y')
          (gFunc_pos hl hE (norm_nonneg _)).le)
      refine (lt_of_le_of_lt hle (ENNReal.mul_lt_top ?_ hf_int.2)).ne
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg (by positivity) (gFunc_pos hl hE (norm_nonneg _)).le) hsum1]
      exact ENNReal.ofReal_lt_top
  have houter : (fun y => g.toFun y * ∫ y', boxKernel E l R y y' * f.toFun y') = fun y =>
      ∑' j, g.toFun y * ((gFunc E l (boxFreq (fun _ => -R) (fun _ => R) j) *
        boxCoeff (fun _ => -R) (fun _ => R) f.toFun j) * boxSine (fun _ => -R) (fun _ => R) j y) := by
    ext y; rw [hinner y, tsum_mul_left]
  rw [houter, MeasureTheory.integral_tsum]
  · refine tsum_congr fun j => ?_
    have hpull : (fun y => g.toFun y * ((gFunc E l (boxFreq (fun _ => -R) (fun _ => R) j) *
        boxCoeff (fun _ => -R) (fun _ => R) f.toFun j) * boxSine (fun _ => -R) (fun _ => R) j y)) =
        fun y => (gFunc E l (boxFreq (fun _ => -R) (fun _ => R) j) *
          boxCoeff (fun _ => -R) (fun _ => R) f.toFun j) * (g.toFun y * boxSine (fun _ => -R) (fun _ => R) j y) := by
      ext y; ring
    rw [hpull, integral_const_mul, ← hcoeff_eq g j]
  · intro j; exact (g.contDiff.continuous.mul (continuous_const.mul (contDiff_boxSine _ _ j).continuous)).aestronglyMeasurable
  · have hg_int : Integrable g.toFun volume :=
      g.contDiff.continuous.integrable_of_hasCompactSupport g.hasCompactSupport
    have hf_int : Integrable f.toFun volume :=
      f.contDiff.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
    have hle : ∑' j : Fin k → ℕ, ∫⁻ y, ‖g.toFun y * ((gFunc E l (boxFreq (fun _ => -R) (fun _ => R) j) *
        boxCoeff (fun _ => -R) (fun _ => R) f.toFun j) * boxSine (fun _ => -R) (fun _ => R) j y)‖ₑ ≤
        (∑' j : Fin k → ℕ, ENNReal.ofReal (((1 / R) ^ k * gFunc E l ‖gridPt R j‖) * ∫ y', |f.toFun y'|)) * ∫⁻ y, ‖g.toFun y‖ₑ := by
      rw [← ENNReal.tsum_mul_right]
      refine tsum_le_tsum fun j => ?_
      rw [← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine MeasureTheory.lintegral_mono fun y => ?_
      rw [eNorm_mul, mul_comm ‖g.toFun y‖ₑ]
      refine mul_le_mul_of_nonneg_right ?_ zero_le
      rw [Real.eNorm_eq_ofReal_abs]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hcoeff_eq f j]
      have hrew : (gFunc E l (boxFreq (fun _ => -R) (fun _ => R) j) *
          ∫ y', f.toFun y' * boxSine (fun _ => -R) (fun _ => R) j y') * boxSine (fun _ => -R) (fun _ => R) j y =
          ∫ y', (gFunc E l (boxFreq (fun _ => -R) (fun _ => R) j) *
            boxSine (fun _ => -R) (fun _ => R) j y * boxSine (fun _ => -R) (fun _ => R) j y') * f.toFun y' := by
        rw [mul_assoc, mul_comm (∫ y', _), ← mul_assoc, ← integral_const_mul]; congr 1; ext y'; ring
      rw [hrew]
      calc |∫ y', (gFunc E l (boxFreq (fun _ => -R) (fun _ => R) j) *
              boxSine (fun _ => -R) (fun _ => R) j y * boxSine (fun _ => -R) (fun _ => R) j y') * f.toFun y'|
          ≤ ∫ y', |(gFunc E l (boxFreq (fun _ => -R) (fun _ => R) j) *
              boxSine (fun _ => -R) (fun _ => R) j y * boxSine (fun _ => -R) (fun _ => R) j y') * f.toFun y'| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ y', ((1 / R) ^ k * gFunc E l ‖gridPt R j‖) * |f.toFun y'| := by
            refine integral_mono
              (((continuous_const.mul (contDiff_boxSine _ _ j).continuous).mul f.contDiff.continuous).integrable_of_hasCompactSupport
                f.hasCompactSupport.mul_left).norm
              (hf_int.norm.const_mul _) fun y' => ?_
            rw [abs_mul, mul_assoc, abs_mul, ← norm_gridPt hR j,
              abs_of_pos (gFunc_pos hl hE (norm_nonneg _)), mul_comm ((1 / R) ^ k)]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (abs_boxSine_symm_mul_le_loc hR j y y') (gFunc_pos hl hE (norm_nonneg _)).le)
              (abs_nonneg _)
        _ = ((1 / R) ^ k * gFunc E l ‖gridPt R j‖) * ∫ y', |f.toFun y'| := integral_const_mul _ _
    refine (lt_of_le_of_lt hle (ENNReal.mul_lt_top ?_ hg_int.2)).ne
    have hsum_f : Summable (fun j : Fin k → ℕ => ((1 / R) ^ k * gFunc E l ‖gridPt R j‖) * ∫ y', |f.toFun y'|) :=
      hsum1.mul_right (∫ y', |f.toFun y'|)
    have hnn_f : ∀ j : Fin k → ℕ, 0 ≤ ((1 / R) ^ k * gFunc E l ‖gridPt R j‖) * ∫ y', |f.toFun y'| := fun j =>
      mul_nonneg (mul_nonneg (by positivity) (gFunc_pos hl hE (norm_nonneg (gridPt R j))).le)
        (integral_nonneg fun _ => abs_nonneg _)
    rw [← ENNReal.ofReal_tsum_of_nonneg hnn_f hsum_f]
    exact ENNReal.ofReal_lt_top

/-- Nonnegativity of `boxKernel E l R` on `openBox (-R) R × openBox (-R) R`. -/
lemma boxKernel_nonneg {k : ℕ} {E l R : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) (hR : 0 < R)
    {y₀ y₀' : Euc k} (hy₀ : y₀ ∈ openBox (fun _ => -R) (fun _ => R))
    (hy₀' : y₀' ∈ openBox (fun _ => -R) (fun _ => R)) :
    0 ≤ boxKernel E l R y₀ y₀' := by
  by_contra hlt; push Not at hlt
  have hcont : Continuous (Function.uncurry (boxKernel (k := k) E l R)) := by
    have heq : Function.uncurry (boxKernel (k := k) E l R) = Function.uncurry (boxKernelPow (k := k) E l R 1) := by
      ext ⟨y, y'⟩; exact (boxKernelPow_one E l R y y').symm
    rw [heq]; exact continuous_boxKernelPow hl hE hR le_rfl
  let B_R := openBox (fun _ : Fin k => -R) (fun _ : Fin k => R)
  have hopen_U : IsOpen ({p : Euc k × Euc k | boxKernel E l R p.1 p.2 < 0} ∩ (B_R ×ˢ B_R)) :=
    (isOpen_lt hcont continuous_const).inter ((isOpen_openBox _ _).prod (isOpen_openBox _ _))
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hopen_U (y₀, y₀') ⟨hlt, hy₀, hy₀'⟩
  let φg : ContDiffBump y₀ := ⟨r / 4, r / 2, by positivity, by linarith⟩
  let φf : ContDiffBump y₀' := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hsub_g : tsupport (φg : Euc k → ℝ) ⊆ B_R := fun y hy => by
    have hd : dist y y₀ ≤ r / 2 := by simpa [φg.tsupport_eq, Metric.mem_closedBall] using hy
    exact (hball (show (y, y₀') ∈ Metric.ball (y₀, y₀') r by
      simp only [Metric.mem_ball, Prod.dist_eq, dist_self]; exact max_lt (by linarith) hr_pos)).2.1
  have hsub_f : tsupport (φf : Euc k → ℝ) ⊆ B_R := fun y' hy' => by
    have hd : dist y' y₀' ≤ r / 2 := by simpa [φf.tsupport_eq, Metric.mem_closedBall] using hy'
    exact (hball (show (y₀, y') ∈ Metric.ball (y₀, y₀') r by
      simp only [Metric.mem_ball, Prod.dist_eq, dist_self]; exact max_lt hr_pos (by linarith))).2.2
  let g : TestFnPlane k B_R := ⟨φg, φg.contDiff, φg.hasCompactSupport, hsub_g⟩
  let f : TestFnPlane k B_R := ⟨φf, φf.contDiff, φf.hasCompactSupport, hsub_f⟩
  have hab : ∀ _i : Fin k, -R < R := fun _ => by linarith
  obtain ⟨M, _, hM⟩ := boxKernelPow_summable_bound (k := k) hl hE (q := 1) le_rfl
  obtain ⟨_, _, hM_bd⟩ := hM hR
  have hge0 : 0 ≤ ∫ y : Euc k, g.toFun y * ∫ y' : Euc k, boxKernel E l R y y' * f.toFun y' := by
    rw [boxKernel_double_integral_eq_tsum hl hE hR f g, ← box_endPairing_eq_tsum hl hE hab f g]
    exact endPairing_nonneg hl hE (isBoundedOpenSlab_boxSlab hl hab) _ _ (fun _ => φf.nonneg) (fun _ => φg.nonneg)
  -- On the other hand, the integrand is ≤ 0 everywhere and strictly negative at (y₀, y₀')!
  have hneg : ∫ y : Euc k, g.toFun y * ∫ y' : Euc k, boxKernel E l R y y' * f.toFun y' < 0 := by
    have hcont_in : Continuous (fun y : Euc k => ∫ y' : Euc k, boxKernel E l R y y' * f.toFun y') := by
      refine MeasureTheory.continuous_of_dominated (bound := fun y' => M * |f.toFun y'|) ?_ ?_
        ((f.contDiff.continuous.integrable_of_hasCompactSupport f.hasCompactSupport).norm.const_mul M) ?_
      · intro y; exact ((hcont.comp (continuous_const.prodMk continuous_id)).mul f.contDiff.continuous).aestronglyMeasurable
      · intro y; exact Eventually.of_forall fun y' => by
          rw [Real.norm_eq_abs, abs_mul, ← boxKernelPow_one]
          exact mul_le_mul_of_nonneg_right (hM_bd y y') (abs_nonneg _)
      · exact Eventually.of_forall fun y' => (hcont.comp (continuous_id.prodMk continuous_const)).mul continuous_const
    have hcont_out : Continuous (fun y : Euc k => -(g.toFun y * ∫ y' : Euc k, boxKernel E l R y y' * f.toFun y')) :=
      (g.contDiff.continuous.mul hcont_in).neg
    have hint_out : Integrable (fun y : Euc k => -(g.toFun y * ∫ y' : Euc k, boxKernel E l R y y' * f.toFun y')) :=
      hcont_out.integrable_of_hasCompactSupport g.hasCompactSupport.mul_right.neg
    have hnn_out : ∀ y : Euc k, 0 ≤ -(g.toFun y * ∫ y' : Euc k, boxKernel E l R y y' * f.toFun y') := fun y => by
      by_cases hy : y ∈ Metric.ball y₀ (r / 2)
      · rw [neg_nonneg]
        refine mul_nonpos_of_nonneg_of_nonpos φg.nonneg ?_
        refine integral_nonpos_of_ae (Eventually.of_forall fun y' => ?_)
        by_cases hy' : y' ∈ Metric.ball y₀' (r / 2)
        · have hmem : (y, y') ∈ Metric.ball (y₀, y₀') r := by
            rw [Metric.mem_ball, Prod.dist_eq]
            exact max_lt ((Metric.mem_ball.mp hy).trans (by linarith)) ((Metric.mem_ball.mp hy').trans (by linarith))
          exact mul_nonpos_of_nonpos_of_nonneg (hball hmem).1.le φf.nonneg
        · have h0 : f.toFun y' = 0 := by by_contra hne; exact hy' (φf.support_eq ▸ Function.mem_support.mpr hne)
          simp [h0]
      · have h0 : g.toFun y = 0 := by by_contra hne; exact hy (φg.support_eq ▸ Function.mem_support.mpr hne)
        simp [h0]
    have hpos_y0 : -(g.toFun y₀ * ∫ y' : Euc k, boxKernel E l R y₀ y' * f.toFun y') ≠ 0 := by
      have hg0 : g.toFun y₀ = 1 := φg.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
      rw [hg0, one_mul, neg_ne_zero]
      have hc_z : Continuous (fun y' : Euc k => -(boxKernel E l R y₀ y' * f.toFun y')) :=
        ((hcont.comp (continuous_const.prodMk continuous_id)).mul f.contDiff.continuous).neg
      have hi_z : Integrable (fun y' : Euc k => -(boxKernel E l R y₀ y' * f.toFun y')) :=
        hc_z.integrable_of_hasCompactSupport f.hasCompactSupport.mul_left.neg
      have hnn_z : ∀ y' : Euc k, 0 ≤ -(boxKernel E l R y₀ y' * f.toFun y') := fun y' => by
        by_cases hy' : y' ∈ Metric.ball y₀' (r / 2)
        · have hmem : (y₀, y') ∈ Metric.ball (y₀, y₀') r := by
            rw [Metric.mem_ball, Prod.dist_eq, dist_self]
            exact max_lt hr_pos ((Metric.mem_ball.mp hy').trans (by linarith))
          exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (hball hmem).1.le φf.nonneg)
        · have h0 : f.toFun y' = 0 := by by_contra hne; exact hy' (φf.support_eq ▸ Function.mem_support.mpr hne)
          simp [h0]
      have hne0 : -(boxKernel E l R y₀ y₀' * f.toFun y₀') ≠ 0 := by
        have hf0 : f.toFun y₀' = 1 := φf.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
        rw [hf0, mul_one, neg_ne_zero]; exact hlt.ne
      have hpos := integral_pos_of_integrable_nonneg_ne_zero hc_z hi_z hnn_z hne0
      rw [integral_neg] at hpos; linarith
    have hpos := integral_pos_of_integrable_nonneg_ne_zero hcont_out hint_out hnn_out hpos_y0
    rw [integral_neg] at hpos; linarith
  linarith

/-- Exact spectral identity for the iterated box kernel on `B_R = openBox (-R) R`:
`iterKernelOn B_R (boxKernel E l R) m y y' = boxKernelPow E l R (m + 1) y y'`. -/
lemma iterKernelOn_boxKernel_eq_pow {k : ℕ} {E l R : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) (hR : 0 < R) :
    ∀ (m : ℕ) (y y' : Euc k),
      iterKernelOn (openBox (fun _ : Fin k => -R) (fun _ : Fin k => R)) (boxKernel (k := k) E l R) m y y' =
        boxKernelPow (k := k) E l R (m + 1) y y' := by
  let B_R := openBox (fun _ : Fin k => -R) (fun _ : Fin k => R)
  have hab : ∀ _i : Fin k, -R < R := fun _ => by linarith
  have hB_meas : MeasurableSet B_R := measurableSet_openBox _ _
  have hB_fin : volume B_R < ⊤ := by
    have hsub : B_R ⊆ WithLp.toLp 2 '' Set.univ.pi (fun _ : Fin k => Set.Icc (-R) R) :=
      fun y hy => ⟨WithLp.ofLp y, fun i _ => ⟨(hy i).1.le, (hy i).2.le⟩, rfl⟩
    exact lt_of_le_of_lt (measure_mono hsub)
      ((isCompact_univ_pi fun _ => isCompact_Icc).image (PiLp.continuous_toLp 2 (fun _ : Fin k => ℝ))).measure_lt_top
  intro m
  induction m with
  | zero => intro y y'; exact (boxKernelPow_one E l R y y').symm
  | succ m ih =>
    intro y y'
    dsimp only [iterKernelOn]
    simp_rw [ih]
    -- Expand boxKernel E l R y z * boxKernelPow E l R (m + 1) z y' and integrate term by term on B_R!
    obtain ⟨M1, _, hM1⟩ := boxKernelPow_summable_bound (k := k) hl hE (q := 1) le_rfl
    obtain ⟨hsum1, _, _⟩ := hM1 hR
    obtain ⟨Mm, _, hMm⟩ := boxKernelPow_summable_bound (k := k) hl hE (q := m + 1) (by omega)
    obtain ⟨hsumm, _, hMm_bd⟩ := hMm hR
    have hstep1 : ∀ z : Euc k, boxKernel E l R y z * boxKernelPow E l R (m + 1) z y' =
        ∑' j : Fin k → ℕ, (gFunc E l (boxFreq (fun _ => -R) (fun _ => R) j) *
          boxSine (fun _ => -R) (fun _ => R) j y * boxSine (fun _ => -R) (fun _ => R) j z) *
          boxKernelPow E l R (m + 1) z y' := fun z => by
      unfold boxKernel; exact tsum_mul_right.symm
    simp_rw [hstep1]
    rw [MeasureTheory.integral_tsum]
    · -- For each j, integrate boxSine j z * boxKernelPow (m + 1) z y' over B_R!
      have hterm : ∀ j : Fin k → ℕ,
          ∫ z in B_R, (gFunc E l (boxFreq (fun _ => -R) (fun _ => R) j) *
            boxSine (fun _ => -R) (fun _ => R) j y * boxSine (fun _ => -R) (fun _ => R) j z) *
            boxKernelPow E l R (m + 1) z y' =
          (gFunc E l (boxFreq (fun _ => -R) (fun _ => R) j)) ^ (m + 2) *
            boxSine (fun _ => -R) (fun _ => R) j y * boxSine (fun _ => -R) (fun _ => R) j y' := by
        intro j
        have hpull : (fun z => (gFunc E l (boxFreq (fun _ => -R) (fun _ => R) j) *
            boxSine (fun _ => -R) (fun _ => R) j y * boxSine (fun _ => -R) (fun _ => R) j z) *
            boxKernelPow E l R (m + 1) z y') =
            fun z => (gFunc E l (boxFreq (fun _ => -R) (fun _ => R) j) * boxSine (fun _ => -R) (fun _ => R) j y) *
              (boxSine (fun _ => -R) (fun _ => R) j z * boxKernelPow E l R (m + 1) z y') := by
          ext z; ring
        rw [hpull, integral_const_mul]
        have hinner : ∫ z in B_R, boxSine (fun _ => -R) (fun _ => R) j z * boxKernelPow E l R (m + 1) z y' =
            (gFunc E l (boxFreq (fun _ => -R) (fun _ => R) j)) ^ (m + 1) * boxSine (fun _ => -R) (fun _ => R) j y' := by
          have hexp : ∀ z, boxSine (fun _ => -R) (fun _ => R) j z * boxKernelPow E l R (m + 1) z y' =
              ∑' i : Fin k → ℕ, (gFunc E l (boxFreq (fun _ => -R) (fun _ => R) i) ^ (m + 1) *
                boxSine (fun _ => -R) (fun _ => R) i y') *
                (boxSine (fun _ => -R) (fun _ => R) j z * boxSine (fun _ => -R) (fun _ => R) i z) := fun z => by
            unfold boxKernelPow; rw [← tsum_mul_left]; refine tsum_congr fun i => by ring
          simp_rw [hexp]
          rw [MeasureTheory.integral_tsum]
          · have hsimp : ∀ i : Fin k → ℕ,
                ∫ z in B_R, (gFunc E l (boxFreq (fun _ => -R) (fun _ => R) i) ^ (m + 1) *
                  boxSine (fun _ => -R) (fun _ => R) i y') *
                  (boxSine (fun _ => -R) (fun _ => R) j z * boxSine (fun _ => -R) (fun _ => R) i z) =
                if i = j then (gFunc E l (boxFreq (fun _ => -R) (fun _ => R) j)) ^ (m + 1) *
                  boxSine (fun _ => -R) (fun _ => R) j y' else 0 := fun i => by
              rw [integral_const_mul, integral_boxSine_mul hab j i]
              by_cases hij : i = j
              · subst hij; simp
              · have hji : j ≠ i := Ne.symm hij
                simp [hij, hji]
            simp_rw [hsimp, tsum_ite_eq]
          · intro i
            exact (continuous_const.mul
              ((contDiff_boxSine _ _ j).continuous.mul (contDiff_boxSine _ _ i).continuous)).aestronglyMeasurable
          · have hle : ∑' i : Fin k → ℕ, ∫⁻ z in B_R, ‖(gFunc E l (boxFreq (fun _ => -R) (fun _ => R) i) ^ (m + 1) *
                boxSine (fun _ => -R) (fun _ => R) i y') *
                (boxSine (fun _ => -R) (fun _ => R) j z * boxSine (fun _ => -R) (fun _ => R) i z)‖ₑ ≤
                (∑' i : Fin k → ℕ, ENNReal.ofReal ((1 / R) ^ k * (gFunc E l ‖gridPt R i‖) ^ (m + 1))) *
                  (ENNReal.ofReal ((Real.sqrt (1 / R)) ^ k) * volume B_R) := by
              rw [← ENNReal.tsum_mul_right]
              refine tsum_le_tsum fun i => ?_
              have hC_i : ∀ z : Euc k,
                  ‖(gFunc E l (boxFreq (fun _ => -R) (fun _ => R) i) ^ (m + 1) *
                    boxSine (fun _ => -R) (fun _ => R) i y') *
                    (boxSine (fun _ => -R) (fun _ => R) j z * boxSine (fun _ => -R) (fun _ => R) i z)‖ ≤
                  ((1 / R) ^ k * (gFunc E l ‖gridPt R i‖) ^ (m + 1)) * (Real.sqrt (1 / R)) ^ k := fun z => by
                rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, ← norm_gridPt hR i,
                  abs_of_nonneg (pow_nonneg (gFunc_pos hl hE (norm_nonneg _)).le _)]
                have hbj : |boxSine (fun _ => -R) (fun _ => R) j z| ≤ (Real.sqrt (1 / R)) ^ k := by
                  have h1 := abs_boxSine_le (fun _ : Fin k => -R) (fun _ : Fin k => R) j z
                  have hdiv : 2 / (R - -R) = 1 / R := by
                    have hsubR : R - -R = 2 * R := by ring
                    rw [hsubR]; field_simp [hR.ne']
                  rw [hdiv] at h1
                  simpa using h1
                have hbi := abs_boxSine_symm_mul_le_loc hR i y' z
                rw [abs_mul] at hbi
                calc (gFunc E l ‖gridPt R i‖) ^ (m + 1) * |boxSine (fun _ => -R) (fun _ => R) i y'| *
                      (|boxSine (fun _ => -R) (fun _ => R) j z| * |boxSine (fun _ => -R) (fun _ => R) i z|)
                    = (gFunc E l ‖gridPt R i‖) ^ (m + 1) *
                        (|boxSine (fun _ => -R) (fun _ => R) i y'| * |boxSine (fun _ => -R) (fun _ => R) i z|) *
                        |boxSine (fun _ => -R) (fun _ => R) j z| := by ring
                  _ ≤ (gFunc E l ‖gridPt R i‖) ^ (m + 1) * (1 / R) ^ k * (Real.sqrt (1 / R)) ^ k :=
                      mul_le_mul (mul_le_mul_of_nonneg_left hbi (pow_nonneg (gFunc_pos hl hE (norm_nonneg _)).le _))
                        hbj (abs_nonneg _)
                        (mul_nonneg (pow_nonneg (gFunc_pos hl hE (norm_nonneg _)).le _) (by positivity))
                  _ = ((1 / R) ^ k * (gFunc E l ‖gridPt R i‖) ^ (m + 1)) * (Real.sqrt (1 / R)) ^ k := by ring
              calc ∫⁻ z in B_R, ‖_‖ₑ
                  ≤ ∫⁻ _z in B_R, ENNReal.ofReal (((1 / R) ^ k * (gFunc E l ‖gridPt R i‖) ^ (m + 1)) * (Real.sqrt (1 / R)) ^ k) :=
                    MeasureTheory.lintegral_mono fun z => by
                      rw [Real.eNorm_eq_ofReal_abs, ← Real.norm_eq_abs]; exact ENNReal.ofReal_le_ofReal (hC_i z)
                _ = ENNReal.ofReal (((1 / R) ^ k * (gFunc E l ‖gridPt R i‖) ^ (m + 1)) * (Real.sqrt (1 / R)) ^ k) * volume B_R := by
                    rw [MeasureTheory.setLIntegral_const]
                _ = ENNReal.ofReal ((1 / R) ^ k * (gFunc E l ‖gridPt R i‖) ^ (m + 1)) *
                      (ENNReal.ofReal ((Real.sqrt (1 / R)) ^ k) * volume B_R) := by
                    rw [ENNReal.ofReal_mul (mul_nonneg (by positivity) (pow_nonneg (gFunc_pos hl hE (norm_nonneg _)).le _)), mul_assoc]
            refine (lt_of_le_of_lt hle (ENNReal.mul_lt_top ?_ (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB_fin))).ne
            rw [← ENNReal.ofReal_tsum_of_nonneg
              (fun i => mul_nonneg (by positivity) (pow_nonneg (gFunc_pos hl hE (norm_nonneg _)).le _)) hsumm]
            exact ENNReal.ofReal_lt_top
        rw [hinner]; ring
      unfold boxKernelPow
      exact tsum_congr hterm
    · intro j
      exact (((continuous_const.mul (contDiff_boxSine _ _ j).continuous).mul
        ((continuous_boxKernelPow hl hE hR (by omega)).comp (continuous_id.prodMk continuous_const)))).aestronglyMeasurable
    · have hsum1' : Summable (fun j => (1 / R) ^ k * gFunc E l ‖gridPt R j‖) :=
        hsum1.congr fun j => by rw [pow_one]
      have hle : ∑' j : Fin k → ℕ, ∫⁻ z in B_R, ‖(gFunc E l (boxFreq (fun _ => -R) (fun _ => R) j) *
          boxSine (fun _ => -R) (fun _ => R) j y * boxSine (fun _ => -R) (fun _ => R) j z) *
          boxKernelPow E l R (m + 1) z y'‖ₑ ≤
          (∑' j : Fin k → ℕ, ENNReal.ofReal ((1 / R) ^ k * gFunc E l ‖gridPt R j‖)) * (ENNReal.ofReal Mm * volume B_R) := by
        rw [← ENNReal.tsum_mul_right]
        refine tsum_le_tsum fun j => ?_
        have hC_j : ∀ z : Euc k,
            ‖(gFunc E l (boxFreq (fun _ => -R) (fun _ => R) j) *
              boxSine (fun _ => -R) (fun _ => R) j y * boxSine (fun _ => -R) (fun _ => R) j z) *
              boxKernelPow E l R (m + 1) z y'‖ ≤
            ((1 / R) ^ k * gFunc E l ‖gridPt R j‖) * Mm := fun z => by
          rw [Real.norm_eq_abs, abs_mul, mul_assoc, abs_mul, ← norm_gridPt hR j,
            abs_of_pos (gFunc_pos hl hE (norm_nonneg _))]
          calc gFunc E l ‖gridPt R j‖ * |boxSine (fun _ => -R) (fun _ => R) j y * boxSine (fun _ => -R) (fun _ => R) j z| *
                |boxKernelPow E l R (m + 1) z y'|
              ≤ (gFunc E l ‖gridPt R j‖ * (1 / R) ^ k) * Mm :=
                mul_le_mul (mul_le_mul_of_nonneg_left (abs_boxSine_symm_mul_le_loc hR j y z) (gFunc_pos hl hE (norm_nonneg _)).le)
                  (hMm_bd z y') (abs_nonneg _)
                  (mul_nonneg (gFunc_pos hl hE (norm_nonneg _)).le (by positivity))
            _ = ((1 / R) ^ k * gFunc E l ‖gridPt R j‖) * Mm := by ring
        calc ∫⁻ z in B_R, ‖_‖ₑ
            ≤ ∫⁻ _z in B_R, ENNReal.ofReal (((1 / R) ^ k * gFunc E l ‖gridPt R j‖) * Mm) :=
              MeasureTheory.lintegral_mono fun z => by
                rw [Real.eNorm_eq_ofReal_abs, ← Real.norm_eq_abs]; exact ENNReal.ofReal_le_ofReal (hC_j z)
          _ = ENNReal.ofReal (((1 / R) ^ k * gFunc E l ‖gridPt R j‖) * Mm) * volume B_R := by
              rw [MeasureTheory.setLIntegral_const]
          _ = ENNReal.ofReal ((1 / R) ^ k * gFunc E l ‖gridPt R j‖) * (ENNReal.ofReal Mm * volume B_R) := by
              rw [ENNReal.ofReal_mul (mul_nonneg (by positivity) (gFunc_pos hl hE (norm_nonneg _)).le), mul_assoc]
      refine (lt_of_le_of_lt hle (ENNReal.mul_lt_top ?_ (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB_fin))).ne
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg (by positivity) (gFunc_pos hl hE (norm_nonneg _)).le) hsum1']
      exact ENNReal.ofReal_lt_top

/-- Elementary trig pairing bound: `sin²(α) + sin²(α + π/2 + δ) ≤ 1 + 2 |δ|`. -/
private lemma sin_sq_add_sin_sq_shift_le (α δ : ℝ) :
    Real.sin α ^ 2 + Real.sin (α + Real.pi / 2 + δ) ^ 2 ≤ 1 + 2 * |δ| := by
  have hshift : Real.sin (α + Real.pi / 2 + δ) = Real.cos (α + δ) := by
    rw [show α + Real.pi / 2 + δ = (α + δ) + Real.pi / 2 by ring, Real.sin_add_pi_div_two]
  rw [hshift]
  have hlip : |Real.cos (α + δ) - Real.cos α| ≤ |δ| := by
    have h1 := Real.cos_sub_cos (α + δ) α
    rw [h1, show (α + δ - α) / 2 = δ / 2 by ring, abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2)]
    have hs1 : |Real.sin ((α + δ + α) / 2)| ≤ 1 := Real.abs_sin_le_one _
    have hs2 : |Real.sin (δ / 2)| ≤ |δ / 2| := Real.abs_sin_le_abs
    calc 2 * |Real.sin ((α + δ + α) / 2)| * |Real.sin (δ / 2)|
        ≤ 2 * 1 * |δ / 2| := mul_le_mul (mul_le_mul_of_nonneg_left hs1 (by positivity)) hs2 (abs_nonneg _) (by positivity)
      _ = |δ| := by rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2)]; ring
  have hdiff : Real.cos (α + δ) ^ 2 - Real.cos α ^ 2 ≤ 2 * |δ| := by
    have hfac : Real.cos (α + δ) ^ 2 - Real.cos α ^ 2 =
        (Real.cos (α + δ) - Real.cos α) * (Real.cos (α + δ) + Real.cos α) := by ring
    calc Real.cos (α + δ) ^ 2 - Real.cos α ^ 2
        ≤ |Real.cos (α + δ) ^ 2 - Real.cos α ^ 2| := le_abs_self _
      _ = |Real.cos (α + δ) - Real.cos α| * |Real.cos (α + δ) + Real.cos α| := by rw [hfac, abs_mul]
      _ ≤ |δ| * (|Real.cos (α + δ)| + |Real.cos α|) :=
          mul_le_mul hlip (abs_add_le _ _) (abs_nonneg _) (abs_nonneg _)
      _ ≤ |δ| * (1 + 1) := mul_le_mul_of_nonneg_left (add_le_add (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)) (abs_nonneg _)
      _ = 2 * |δ| := by ring
  linarith [Real.sin_sq_add_cos_sq α]

/-- Sign-flip reduction: `freeSchattenConst k E l (q : ℝ) = π^{-k} ∫_{posOrthant} g_l(‖ξ‖)^q dξ`. -/
lemma freeSchattenConst_eq_posOrthant {k : ℕ} {E l : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) {q : ℕ} (hq : 1 ≤ q) :
    freeSchattenConst k E l (q : ℝ) =
      Real.pi⁻¹ ^ k * ∫ ξ in {ξ : Euc k | ∀ i : Fin k, 0 < ξ i}, (gFunc E l ‖ξ‖) ^ q := by
  let F : Euc k → ℝ := fun ξ => (gFunc E l ‖ξ‖) ^ q
  have hF_int : Integrable F := by
    have hcont : Continuous F :=
      ((FreeSlab.continuousOn_gFunc hl hE).comp_continuous continuous_norm fun ξ => norm_nonneg ξ).pow q
    refine ((freeKernel_integrable_gFunc (k := k) hl hE).const_mul ((gFunc E l 0) ^ (q - 1))).mono'
      hcont.aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
    dsimp [F]
    rw [abs_of_nonneg (pow_nonneg (gFunc_pos hl hE (norm_nonneg ξ)).le q)]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hq
    rw [pow_succ, Nat.add_sub_cancel]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (gFunc_pos hl hE (norm_nonneg ξ)).le (gFunc_antitone hl hE le_rfl (norm_nonneg ξ)) m)
      (gFunc_pos hl hE (norm_nonneg ξ)).le
  let flip : (Fin k → Bool) → Euc k ≃ₗᵢ[ℝ] Euc k := fun ε =>
    let f : Euc k →ₗ[ℝ] Euc k :=
      { toFun := fun x => WithLp.toLp 2 fun i => if ε i then x i else -x i
        map_add' := fun x y => by ext i; simp only [PiLp.add_apply]; split_ifs <;> ring
        map_smul' := fun c x => by ext i; simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]; split_ifs <;> ring }
    { toLinearEquiv := LinearEquiv.ofInvolutive f fun x => by
        ext i; change (if ε i then (if ε i then x i else -x i) else -(if ε i then x i else -x i)) = x i
        cases ε i <;> simp
      norm_map' := fun x => by
        simp only [EuclideanSpace.norm_eq]; congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        change ‖if ε i then x i else -x i‖ ^ 2 = ‖x i‖ ^ 2
        cases ε i <;> simp }
  let P := {ξ : Euc k | ∀ i : Fin k, 0 < ξ i}
  have hP_meas : MeasurableSet P := by
    have h : P = ⋂ i : Fin k, (fun ξ : Euc k => ξ i) ⁻¹' Set.Ioi (0 : ℝ) := by ext ξ; simp [P]
    rw [h]; exact (isOpen_iInter_of_finite fun i => isOpen_Ioi.preimage (PiLp.continuous_apply 2 _ i)).measurableSet
  have himg_meas : ∀ ε : Fin k → Bool, MeasurableSet (flip ε '' P) := fun ε =>
    (flip ε).toHomeomorph.measurableEmbedding.measurableSet_image.mpr hP_meas
  have hflip_int : ∀ ε : Fin k → Bool, ∫ ξ in flip ε '' P, F ξ = ∫ ξ in P, F ξ := fun ε => by
    have hmp := (flip ε).measurePreserving
    have hemb := (flip ε).toHomeomorph.measurableEmbedding
    rw [← integral_indicator (himg_meas ε), ← integral_indicator hP_meas,
      ← hmp.integral_comp hemb ((flip ε '' P).indicator F)]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only
    have hmem : flip ε ξ ∈ flip ε '' P ↔ ξ ∈ P := (flip ε).injective.mem_set_image
    by_cases hξ : ξ ∈ P
    · rw [Set.indicator_of_mem (hmem.mpr hξ), Set.indicator_of_mem hξ]; dsimp [F]; rw [(flip ε).norm_map]
    · rw [Set.indicator_of_notMem (mt hmem.mp hξ), Set.indicator_of_notMem hξ]
  -- Partition ℝ^k a.e. into the 2^k disjoint orthants flip ε '' P
  have hdisj : Pairwise fun ε₁ ε₂ : Fin k → Bool => Disjoint (flip ε₁ '' P) (flip ε₂ '' P) := by
    intro ε₁ ε₂ hne
    rw [Set.disjoint_left]
    rintro y ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hEq⟩
    have hex : ∃ i, ε₁ i ≠ ε₂ i := by by_contra hall; push Not at hall; exact hne (funext hall)
    obtain ⟨i, hi⟩ := hex
    have hcoord : (flip ε₁ x₁) i = (flip ε₂ x₂) i := congrArg (fun z : Euc k => z i) hEq.symm
    change (if ε₁ i then x₁ i else -x₁ i) = (if ε₂ i then x₂ i else -x₂ i) at hcoord
    have h1 := hx₁ i; have h2 := hx₂ i
    cases hε1 : ε₁ i <;> cases hε2 : ε₂ i <;> simp_all <;> linarith
  have hae_nonzero : ∀ᵐ ξ : Euc k ∂volume, ∀ i : Fin k, ξ i ≠ 0 := by
    refine ae_all_iff.mpr fun i => ?_
    rw [ae_iff]
    have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin k)
    have hset : {ξ : Euc k | ¬ ξ i ≠ 0} = (MeasurableEquiv.toLp 2 (Fin k → ℝ)).symm ⁻¹'
        Set.univ.pi (fun j : Fin k => if j = i then ({0} : Set ℝ) else Set.univ) := by
      ext ξ
      simp only [Set.mem_ofPred_eq, not_not, Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
      constructor
      · intro h j; split_ifs with hj
        · subst hj; exact h
        · trivial
      · intro h; simpa using h i
    rw [hset, ← Measure.map_apply (MeasurableEquiv.toLp 2 (Fin k → ℝ)).symm.measurable
      (MeasurableSet.univ_pi fun j => by split_ifs; exact measurableSet_singleton 0; exact MeasurableSet.univ),
      hmp.map_eq]
    have hpi := Measure.pi_pi (fun _ : Fin k => (volume : Measure ℝ)) (fun j => if j = i then ({0} : Set ℝ) else Set.univ)
    change (Measure.pi fun _ : Fin k => (volume : Measure ℝ)) _ = 0
    rw [hpi]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hfull : ∫ ξ : Euc k, F ξ = ((2 : ℝ) ^ k) * ∫ ξ in P, F ξ := by
    have hsum_eq : ∑ ε : Fin k → Bool, ∫ ξ in flip ε '' P, F ξ = ((2 : ℝ) ^ k) * ∫ ξ in P, F ξ := by
      simp_rw [hflip_int]
      simp [Finset.sum_const, Fintype.card_pi, Fintype.card_bool, Fintype.card_fin]
    rw [← hsum_eq, ← integral_biUnion_finset Finset.univ
      (fun ε _ => himg_meas ε)
      (fun ε₁ _ ε₂ _ h => hdisj h) (fun ε _ => hF_int.integrableOn),
      ← integral_indicator (MeasurableSet.biUnion (Set.to_countable _) fun ε _ => himg_meas ε)]
    refine integral_congr_ae ?_
    filter_upwards [hae_nonzero] with ξ hξ
    have hmem : ξ ∈ ⋃ ε ∈ (Finset.univ : Finset (Fin k → Bool)), flip ε '' P := by
      refine Set.mem_iUnion₂.mpr ⟨fun i => decide (0 < ξ i), Finset.mem_univ _, ?_⟩
      refine ⟨WithLp.toLp 2 fun i => |ξ i|, fun i => abs_pos.mpr (hξ i), ?_⟩
      ext i; change (if decide (0 < ξ i) then |ξ i| else -|ξ i|) = ξ i
      by_cases hpos : 0 < ξ i
      · simp [hpos, abs_of_pos hpos]
      · have hneg : ξ i < 0 := lt_of_le_of_ne (not_lt.mp hpos) (hξ i)
        simp [hpos, abs_of_neg hneg]
    rw [Set.indicator_of_mem hmem]
  unfold freeSchattenConst
  have hrpow : ∀ ξ : Euc k, (gFunc E l ‖ξ‖) ^ (q : ℝ) = F ξ := fun ξ => Real.rpow_natCast _ q
  simp_rw [hrpow]
  rw [hfull]
  have hpref : (2 * Real.pi) ^ (-(k : ℝ)) * (2 : ℝ) ^ k = Real.pi⁻¹ ^ k := by
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, mul_pow, mul_inv, mul_comm ((2 : ℝ) ^ k)⁻¹,
      mul_assoc, inv_mul_cancel₀ (by positivity), mul_one, inv_pow]
  rw [← mul_assoc, hpref]

private lemma measurable_iterKernelOn {k : ℕ} {S : Set (Euc k)} (hS : MeasurableSet S)
    {G : Euc k → Euc k → ℝ} (hG : Measurable (Function.uncurry G)) :
    ∀ m : ℕ, Measurable (Function.uncurry (iterKernelOn S G m)) := by
  intro m
  induction m with
  | zero => exact hG
  | succ m ih =>
    exact (stronglyMeasurable_setIntegral_right hS
      (F := fun (p : Euc k × Euc k) z => G p.1 z * iterKernelOn S G m z p.2)
      ((hG.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
        (ih.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))))).measurable

/-- Convergence of the iterated finite-box kernel diagonal integral on a bounded open set `S`
to the iterated free-kernel diagonal integral as `R → ∞`. -/
private lemma tendsto_iterKernelOn_boxKernel {k : ℕ} {E l : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) {S : Set (Euc k)} (hS_meas : MeasurableSet S)
    (hS_fin : volume S < ⊤) {q : ℕ} (hq : 2 ≤ q) :
    Tendsto (fun R : ℝ => ∫ y in S, iterKernelOn S (boxKernel (k := k) E l R) (q - 1) y y) atTop
      (nhds (∫ y in S, iterKernelOn S (fun u v => freeKernel k E l (u - v)) (q - 1) y y)) := by
  let G : Euc k → Euc k → ℝ := fun u v => freeKernel k E l (u - v)
  obtain ⟨M_K, hMK_pos, hMK⟩ := boxKernelPow_summable_bound (k := k) hl hE (q := 1) le_rfl
  have hK1_cont : ∀ {R : ℝ}, 0 < R → Continuous (Function.uncurry (boxKernel (k := k) E l R)) := fun {R} hR => by
    have heq : Function.uncurry (boxKernel (k := k) E l R) = Function.uncurry (boxKernelPow (k := k) E l R 1) := by
      ext ⟨a, b⟩; exact (boxKernelPow_one E l R a b).symm
    rw [heq]; exact continuous_boxKernelPow hl hE hR le_rfl
  have hbd_gen : ∀ (r : ℕ) {R : ℝ}, 0 < R → ∀ u v : Euc k,
      |iterKernelOn S (boxKernel (k := k) E l R) r u v| ≤ M_K ^ (r + 1) * (volume S).toReal ^ r := by
    intro r
    induction r with
    | zero => intro R hR u v; simpa [iterKernelOn, boxKernelPow_one] using (hMK hR).2.2 u v
    | succ r ihr =>
      intro R hR u v
      dsimp only [iterKernelOn]
      have hK1_c := hK1_cont hR
      have hmeas_r := measurable_iterKernelOn hS_meas hK1_c.measurable r
      have hInt : IntegrableOn (fun z => boxKernel (k := k) E l R u z * iterKernelOn S (boxKernel (k := k) E l R) r z v) S :=
        (integrableOn_const (C := M_K * (M_K ^ (r + 1) * (volume S).toReal ^ r)) hS_fin.ne).mono'
          ((hK1_c.measurable.comp (measurable_const.prodMk measurable_id)).mul
            (hmeas_r.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
          (Eventually.of_forall fun z => by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul (by simpa [boxKernelPow_one] using (hMK hR).2.2 u z) (ihr hR z v) (abs_nonneg _) hMK_pos.le)
      calc |∫ z in S, boxKernel (k := k) E l R u z * iterKernelOn S (boxKernel (k := k) E l R) r z v|
          ≤ ∫ z in S, |boxKernel (k := k) E l R u z * iterKernelOn S (boxKernel (k := k) E l R) r z v| := abs_integral_le_integral_abs
        _ ≤ ∫ _z in S, M_K * (M_K ^ (r + 1) * (volume S).toReal ^ r) :=
            setIntegral_mono_on hInt.norm (integrableOn_const hS_fin.ne) hS_meas fun z _ => by
              rw [abs_mul]; exact mul_le_mul (by simpa [boxKernelPow_one] using (hMK hR).2.2 u z)
                (ihr hR z v) (abs_nonneg _) hMK_pos.le
        _ = (volume S).toReal * (M_K * (M_K ^ (r + 1) * (volume S).toReal ^ r)) := by
            rw [setIntegral_const, smul_eq_mul, Measure.real]
        _ = M_K ^ (r + 1 + 1) * (volume S).toReal ^ (r + 1) := by ring
  have hiter_lim : ∀ (m : ℕ) (y y' : Euc k),
      Tendsto (fun R : ℝ => iterKernelOn S (boxKernel (k := k) E l R) m y y') atTop
        (nhds (iterKernelOn S G m y y')) := by
    intro m
    induction m with
    | zero => intro y y'; exact tendsto_boxKernel hl hE y y'
    | succ m ih =>
      intro y y'
      dsimp only [iterKernelOn]
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (fun _ => M_K * (M_K ^ (m + 1) * (volume S).toReal ^ m)) ?_ ?_ (integrableOn_const hS_fin.ne) ?_
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
        have hK1_c := hK1_cont hR
        have hmeas_m := measurable_iterKernelOn hS_meas hK1_c.measurable m
        exact ((hK1_c.measurable.comp (measurable_const.prodMk measurable_id)).mul
          (hmeas_m.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
        exact Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (by simpa [boxKernelPow_one] using (hMK hR).2.2 y z) (hbd_gen m hR z y') (abs_nonneg _) hMK_pos.le
      · exact Eventually.of_forall fun z => (tendsto_boxKernel hl hE y z).mul (ih z y')
  have hqeq : q - 1 + 1 = q := by omega
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun _ => M_K ^ q * (volume S).toReal ^ (q - 1)) ?_ ?_ (integrableOn_const hS_fin.ne) ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have hmeas_q := measurable_iterKernelOn hS_meas (hK1_cont hR).measurable (q - 1)
    exact (hmeas_q.comp (measurable_id.prodMk measurable_id)).aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    exact Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs]; simpa [hqeq] using hbd_gen (q - 1) hR y y
  · exact Eventually.of_forall fun y => hiter_lim (q - 1) y y

/-- Adjacent-mode pairing bound for the diagonal of `boxKernelPow E l R q`. -/
private lemma boxKernelPow_diag_le_evenSum {k : ℕ} {E l R M_S : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) (hR : 0 < R) (hMS_pos : 0 < M_S)
    {q : ℕ} (hq : 1 ≤ q) {y : Euc k} (hy : ‖y‖ ≤ M_S) :
    boxKernelPow (k := k) E l R q y y ≤
      (1 + Real.pi * M_S / R) ^ k *
        ∑' m : Fin k → ℕ, (1 / R) ^ k * (gFunc E l ‖gridPt R (fun i => 2 * m i)‖) ^ q := by
  let evenGrid : (Fin k → ℕ) → (Fin k → ℕ) := fun m i => 2 * m i
  obtain ⟨_, _, hMq⟩ := boxKernelPow_summable_bound (k := k) hl hE hq
  have hsum_even : Summable (fun m : Fin k → ℕ => (1 / R) ^ k * (gFunc E l ‖gridPt R (evenGrid m)‖) ^ q) := by
    have hinj : Function.Injective evenGrid := fun m1 m2 h => funext fun i => by
      have := congrFun h i; dsimp [evenGrid] at this; omega
    exact (hMq hR).1.comp_injective hinj
  let e_pair : ((Fin k → ℕ) × (Fin k → Bool)) ≃ (Fin k → ℕ) :=
    { toFun := fun p i => 2 * p.1 i + if p.2 i then 1 else 0
      invFun := fun j => (fun i => j i / 2, fun i => decide (j i % 2 = 1))
      left_inv := fun ⟨m, ε⟩ => by
        ext i
        · change (2 * m i + if ε i then 1 else 0) / 2 = m i; cases ε i <;> simp <;> omega
        · change decide ((2 * m i + if ε i then 1 else 0) % 2 = 1) = ε i; cases ε i <;> simp <;> omega
      right_inv := fun j => by
        ext i; change 2 * (j i / 2) + (if decide (j i % 2 = 1) then 1 else 0) = j i
        by_cases hmod : j i % 2 = 1 <;> simp [hmod] <;> omega }
  have hterm_sum : Summable (fun j : Fin k → ℕ =>
      (gFunc E l (boxFreq (fun _ => -R) (fun _ => R) j)) ^ q *
        boxSine (fun _ => -R) (fun _ => R) j y * boxSine (fun _ => -R) (fun _ => R) j y) := by
    refine Summable.of_nonneg_of_le (fun j => by
      rw [mul_assoc]; exact mul_nonneg (pow_nonneg (gFunc_pos hl hE (boxFreq_nonneg _ _ j)).le q) (mul_self_nonneg _))
      (fun j => by
        rw [mul_assoc, ← norm_gridPt hR j, mul_comm ((1 / R) ^ k)]
        exact mul_le_mul_of_nonneg_left
          ((le_abs_self _).trans (abs_boxSine_symm_mul_le_loc hR j y y))
          (pow_nonneg (gFunc_pos hl hE (norm_nonneg _)).le q))
      (hMq hR).1
  unfold boxKernelPow
  rw [← e_pair.tsum_eq]
  have hprod_sum : Summable (fun p : (Fin k → ℕ) × (Fin k → Bool) =>
      (gFunc E l (boxFreq (fun _ => -R) (fun _ => R) (e_pair p))) ^ q *
        boxSine (fun _ => -R) (fun _ => R) (e_pair p) y *
        boxSine (fun _ => -R) (fun _ => R) (e_pair p) y) := e_pair.summable_iff.mpr hterm_sum
  rw [hprod_sum.tsum_prod' (fun _ => Summable.of_finite)]
  have hinner_m : ∀ m : Fin k → ℕ,
      (∑' ε : Fin k → Bool,
        (gFunc E l (boxFreq (fun _ => -R) (fun _ => R) (e_pair (m, ε)))) ^ q *
          boxSine (fun _ => -R) (fun _ => R) (e_pair (m, ε)) y *
          boxSine (fun _ => -R) (fun _ => R) (e_pair (m, ε)) y) ≤
      (1 + Real.pi * M_S / R) ^ k * ((1 / R) ^ k * (gFunc E l ‖gridPt R (evenGrid m)‖) ^ q) := by
    intro m
    rw [tsum_fintype]
    have hg_anti : ∀ ε : Fin k → Bool,
        (gFunc E l (boxFreq (fun _ => -R) (fun _ => R) (e_pair (m, ε)))) ^ q ≤
          (gFunc E l ‖gridPt R (evenGrid m)‖) ^ q := fun ε => by
      rw [← norm_gridPt hR (e_pair (m, ε))]
      refine pow_le_pow_left₀ (gFunc_pos hl hE (norm_nonneg _)).le
        (gFunc_antitone hl hE (norm_nonneg _) ?_) q
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
      rw [gridPt_apply, gridPt_apply, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (by positivity), abs_of_pos (by positivity)]
      refine pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ?_ (by positivity)) 2
      change ((2 * m i + 1 : ℕ) : ℝ) ≤ ((2 * m i + (if ε i then 1 else 0) + 1 : ℕ) : ℝ)
      exact_mod_cast (by cases ε i <;> omega)
    have hstep1 : ∑ ε : Fin k → Bool,
        (gFunc E l (boxFreq (fun _ => -R) (fun _ => R) (e_pair (m, ε)))) ^ q *
          boxSine (fun _ => -R) (fun _ => R) (e_pair (m, ε)) y *
          boxSine (fun _ => -R) (fun _ => R) (e_pair (m, ε)) y ≤
        (gFunc E l ‖gridPt R (evenGrid m)‖) ^ q *
          ∑ ε : Fin k → Bool, (boxSine (fun _ => -R) (fun _ => R) (e_pair (m, ε)) y) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ε _ => ?_
      rw [mul_assoc, ← sq]
      exact mul_le_mul_of_nonneg_right (hg_anti ε) (sq_nonneg _)
    have hsum_sin : ∑ ε : Fin k → Bool, (boxSine (fun _ => -R) (fun _ => R) (e_pair (m, ε)) y) ^ 2 =
        ∏ i : Fin k, (sine1d (-R) R (2 * m i) (y i) ^ 2 + sine1d (-R) R (2 * m i + 1) (y i) ^ 2) := by
      have hrew : ∀ ε : Fin k → Bool,
          (boxSine (fun _ => -R) (fun _ => R) (e_pair (m, ε)) y) ^ 2 =
          ∏ i : Fin k, (sine1d (-R) R (2 * m i + if ε i then 1 else 0) (y i)) ^ 2 := fun ε => by
        rw [boxSine_eq_prod_sine1d, Finset.prod_pow]; rfl
      simp_rw [hrew]
      rw [← Fintype.prod_sum (fun i (b : Bool) => sine1d (-R) R (2 * m i + if b then 1 else 0) (y i) ^ 2)]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Fintype.sum_bool, add_comm]; simp
    have hcoord_bd : ∀ i : Fin k,
        sine1d (-R) R (2 * m i) (y i) ^ 2 + sine1d (-R) R (2 * m i + 1) (y i) ^ 2 ≤
          (1 + Real.pi * M_S / R) * (1 / R) := by
      intro i
      unfold sine1d
      have h2R : 2 / (R - -R) = 1 / R := by
        have hsubR : R - -R = 2 * R := by ring
        rw [hsubR]; field_simp [hR.ne']
      rw [h2R, mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← mul_add]
      have harg : Real.pi * ((2 * m i + 1 + 1 : ℕ) : ℝ) * (y i - -R) / (R - -R) =
          Real.pi * ((2 * m i + 1 : ℕ) : ℝ) * (y i - -R) / (R - -R) + Real.pi / 2 + Real.pi * y i / (2 * R) := by
        push_cast; field_simp [hR.ne']; ring
      rw [harg]
      have htrig := sin_sq_add_sin_sq_shift_le
        (Real.pi * ((2 * m i + 1 : ℕ) : ℝ) * (y i - -R) / (R - -R))
        (Real.pi * y i / (2 * R))
      have hδ_le : 2 * |Real.pi * y i / (2 * R)| ≤ Real.pi * M_S / R := by
        rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by positivity : (0 : ℝ) < 2 * R)]
        have hyi : |y i| ≤ M_S := (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y i : |y i| ≤ ‖y‖).trans hy
        have h1 : 2 * (Real.pi * |y i| / (2 * R)) = Real.pi * |y i| / R := by field_simp [hR.ne']
        rw [h1]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hyi Real.pi_pos.le) hR.le
      have h1R : 0 ≤ (1 / R : ℝ) := by positivity
      calc (1 / R) * _ ≤ (1 / R) * (1 + Real.pi * M_S / R) := mul_le_mul_of_nonneg_left (by linarith) h1R
        _ = (1 + Real.pi * M_S / R) * (1 / R) := mul_comm _ _
    have hprod_bd : ∑ ε : Fin k → Bool, (boxSine (fun _ => -R) (fun _ => R) (e_pair (m, ε)) y) ^ 2 ≤
        (1 + Real.pi * M_S / R) ^ k * (1 / R) ^ k := by
      rw [hsum_sin]
      calc ∏ i : Fin k, (sine1d (-R) R (2 * m i) (y i) ^ 2 + sine1d (-R) R (2 * m i + 1) (y i) ^ 2)
          ≤ ∏ _i : Fin k, ((1 + Real.pi * M_S / R) * (1 / R)) :=
            finset_prod_le_prod_loc Finset.univ (fun i _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
              fun i _ => hcoord_bd i
        _ = (1 + Real.pi * M_S / R) ^ k * (1 / R) ^ k := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow]
    calc _ ≤ (gFunc E l ‖gridPt R (evenGrid m)‖) ^ q *
            ((1 + Real.pi * M_S / R) ^ k * (1 / R) ^ k) :=
          hstep1.trans (mul_le_mul_of_nonneg_left hprod_bd (pow_nonneg (gFunc_pos hl hE (norm_nonneg _)).le q))
      _ = (1 + Real.pi * M_S / R) ^ k * ((1 / R) ^ k * (gFunc E l ‖gridPt R (evenGrid m)‖) ^ q) := by ring
  have hsum_lhs : Summable (fun m : Fin k → ℕ =>
      ∑' ε : Fin k → Bool,
        (gFunc E l (boxFreq (fun _ => -R) (fun _ => R) (e_pair (m, ε)))) ^ q *
          boxSine (fun _ => -R) (fun _ => R) (e_pair (m, ε)) y *
          boxSine (fun _ => -R) (fun _ => R) (e_pair (m, ε)) y) :=
    Summable.of_nonneg_of_le
      (fun m => tsum_nonneg fun ε => by
        rw [mul_assoc]; exact mul_nonneg (pow_nonneg (gFunc_pos hl hE (boxFreq_nonneg _ _ _)).le q) (mul_self_nonneg _))
      hinner_m (hsum_even.mul_left _)
  calc _ ≤ ∑' m : Fin k → ℕ, (1 + Real.pi * M_S / R) ^ k * ((1 / R) ^ k * (gFunc E l ‖gridPt R (evenGrid m)‖) ^ q) :=
        Summable.tsum_le_tsum hinner_m hsum_lhs (hsum_even.mul_left _)
    _ = (1 + Real.pi * M_S / R) ^ k * ∑' m : Fin k → ℕ, (1 / R) ^ k * (gFunc E l ‖gridPt R (evenGrid m)‖) ^ q :=
        tsum_mul_left

/-- Interior-cubes + boundary-tail Riemann-sum bound for the even-grid sum. -/
private lemma evenSum_le_freeSchattenConst_add {k : ℕ} (hk : 1 ≤ k) {E l : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) {q : ℕ} (hq : 1 ≤ q) :
    ∃ C_bd : ℝ, ∀ {R : ℝ}, 1 ≤ R →
      ∑' m : Fin k → ℕ, (1 / R) ^ k * (gFunc E l ‖gridPt R (fun i => 2 * m i)‖) ^ q ≤
        freeSchattenConst k E l (q : ℝ) + C_bd / R := by
  obtain ⟨C_dec, hCdec_pos, hCdec⟩ := FreeSlab.gFunc_exp_decay hl hE
  set c_exp : ℝ := (l / 2) * Real.pi / ((k : ℝ) + 1)
  have hcexp_pos : 0 < c_exp := by positivity
  set C_bd : ℝ := (k : ℝ) * ((gFunc E l 0) ^ (q - 1) * C_dec) * (1 + 1 / c_exp) ^ (k - 1)
  refine ⟨C_bd, fun {R} hR1 => ?_⟩
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  let evenGrid : (Fin k → ℕ) → (Fin k → ℕ) := fun m i => 2 * m i
  obtain ⟨_, _, hMq⟩ := boxKernelPow_summable_bound (k := k) hl hE hq
  have hsum_even : Summable (fun m : Fin k → ℕ => (1 / R) ^ k * (gFunc E l ‖gridPt R (evenGrid m)‖) ^ q) := by
    have hinj : Function.Injective evenGrid := fun m1 m2 h => funext fun i => by
      have := congrFun h i; dsimp [evenGrid] at this; omega
    exact (hMq hR).1.comp_injective hinj
  let term : (Fin k → ℕ) → ℝ := fun m => (1 / R) ^ k * (gFunc E l ‖gridPt R (evenGrid m)‖) ^ q
  have hterm_nn : ∀ m, 0 ≤ term m := fun m => mul_nonneg (by positivity) (pow_nonneg (gFunc_pos hl hE (norm_nonneg _)).le q)
  let termIn : (Fin k → ℕ) → ℝ := fun m => if ∀ i : Fin k, 1 ≤ m i then term m else 0
  let termBd : (Fin k → ℕ) → ℝ := fun m => if ∀ i : Fin k, 1 ≤ m i then 0 else term m
  have hsplit_t : ∀ m, term m = termIn m + termBd m := fun m => by dsimp [termIn, termBd]; split_ifs <;> ring
  have hsumIn : Summable termIn :=
    Summable.of_nonneg_of_le (fun m => by dsimp [termIn]; split_ifs; exact hterm_nn m; exact le_rfl)
      (fun m => by dsimp [termIn]; split_ifs; exact le_rfl; exact hterm_nn m) hsum_even
  have hsumBd : Summable termBd :=
    Summable.of_nonneg_of_le (fun m => by dsimp [termBd]; split_ifs; exact le_rfl; exact hterm_nn m)
      (fun m => by dsimp [termBd]; split_ifs; exact hterm_nn m; exact le_rfl) hsum_even
  -- Part (i): Interior sum ≤ freeSchattenConst k E l q via disjoint cubes in posOrthant k!
  have hIn_le : ∑' m : Fin k → ℕ, termIn m ≤ freeSchattenConst k E l (q : ℝ) := by
    rw [freeSchattenConst_eq_posOrthant hl hE hq]
    refine le_of_tendsto hsumIn.hasSum (Eventually.of_forall fun s => ?_)
    let P := {ξ : Euc k | ∀ i : Fin k, 0 < ξ i}
    let cube : (Fin k → ℕ) → Set (Euc k) := fun m =>
      openBox (fun i => (Real.pi / R) * ((m i : ℝ) - 1) + Real.pi / (2 * R))
              (fun i => (Real.pi / R) * (m i : ℝ) + Real.pi / (2 * R))
    let sIn := s.filter fun m => ∀ i : Fin k, 1 ≤ m i
    have hsum_sIn : ∑ m ∈ s, termIn m = ∑ m ∈ sIn, term m := by
      rw [Finset.sum_filter]
    rw [hsum_sIn]
    have hcube_vol : ∀ m ∈ sIn, (volume (cube m)).toReal = (Real.pi / R) ^ k := fun m _ => by
      have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin k)
      have hpre : cube m = (MeasurableEquiv.toLp 2 (Fin k → ℝ)).symm ⁻¹'
          Set.univ.pi (fun i : Fin k => Set.Ioo
            ((Real.pi / R) * ((m i : ℝ) - 1) + Real.pi / (2 * R))
            ((Real.pi / R) * (m i : ℝ) + Real.pi / (2 * R))) := by
        ext ξ; simp [cube, openBox, Set.mem_pi]
      rw [hpre, ← Measure.map_apply (MeasurableEquiv.toLp 2 (Fin k → ℝ)).symm.measurable
        (MeasurableSet.univ_pi fun _ => measurableSet_Ioo), hmp.map_eq]
      have hpi := Measure.pi_pi (fun _ : Fin k => (volume : Measure ℝ))
        (fun i : Fin k => Set.Ioo
          ((Real.pi / R) * ((m i : ℝ) - 1) + Real.pi / (2 * R))
          ((Real.pi / R) * (m i : ℝ) + Real.pi / (2 * R)))
      change ((Measure.pi fun _ : Fin k => (volume : Measure ℝ)) _).toReal = _
      rw [hpi]
      simp only [Real.volume_Ioo]
      have hlen : ∀ i : Fin k,
          ((Real.pi / R) * (m i : ℝ) + Real.pi / (2 * R)) -
          ((Real.pi / R) * ((m i : ℝ) - 1) + Real.pi / (2 * R)) = Real.pi / R := fun i => by ring
      simp_rw [hlen, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ Real.pi / R)]
    have hcube_sub : ∀ m ∈ sIn, cube m ⊆ P := fun m hm ξ hξ i => by
      have hmi : (1 : ℝ) ≤ (m i : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hm).2 i
      have h1 : (Real.pi / R) * ((m i : ℝ) - 1) + Real.pi / (2 * R) < ξ i := (hξ i).1
      have h2 : 0 ≤ (Real.pi / R) * ((m i : ℝ) - 1) := mul_nonneg (by positivity) (by linarith)
      linarith [show (0 : ℝ) < Real.pi / (2 * R) by positivity]
    have hcube_disj : ∀ m1 ∈ sIn, ∀ m2 ∈ sIn, m1 ≠ m2 → Disjoint (cube m1) (cube m2) := by
      intro m1 _ m2 _ hne
      rw [Set.disjoint_left]; intro ξ h1 h2
      have hex : ∃ i, m1 i ≠ m2 i := by by_contra hall; push Not at hall; exact hne (funext hall)
      obtain ⟨i, hi⟩ := hex
      have h1i := h1 i; have h2i := h2 i
      rcases lt_or_gt_of_ne hi with hlt | hgt
      · have hle : (m1 i : ℝ) ≤ (m2 i : ℝ) - 1 := by
          have : (m1 i : ℝ) + 1 ≤ (m2 i : ℝ) := by exact_mod_cast hlt
          linarith
        have : (Real.pi / R) * (m1 i : ℝ) ≤ (Real.pi / R) * ((m2 i : ℝ) - 1) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
        linarith
      · have hle : (m2 i : ℝ) ≤ (m1 i : ℝ) - 1 := by
          have : (m2 i : ℝ) + 1 ≤ (m1 i : ℝ) := by exact_mod_cast hgt
          linarith
        have : (Real.pi / R) * (m2 i : ℝ) ≤ (Real.pi / R) * ((m1 i : ℝ) - 1) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
        linarith
    have hF_int : Integrable (fun ξ : Euc k => (gFunc E l ‖ξ‖) ^ q) := by
      have hcont : Continuous (fun ξ : Euc k => (gFunc E l ‖ξ‖) ^ q) :=
        ((FreeSlab.continuousOn_gFunc hl hE).comp_continuous continuous_norm fun ξ => norm_nonneg ξ).pow q
      refine ((freeKernel_integrable_gFunc (k := k) hl hE).const_mul ((gFunc E l 0) ^ (q - 1))).mono'
        hcont.aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (gFunc_pos hl hE (norm_nonneg ξ)).le q)]
      obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hq
      rw [pow_succ, Nat.add_sub_cancel]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (gFunc_pos hl hE (norm_nonneg ξ)).le (gFunc_antitone hl hE le_rfl (norm_nonneg ξ)) m')
        (gFunc_pos hl hE (norm_nonneg ξ)).le
    have hcube_le : ∀ m ∈ sIn, Real.pi ^ k * term m ≤ ∫ ξ in cube m, (gFunc E l ‖ξ‖) ^ q := by
      intro m hm
      have hvol_eq : Real.pi ^ k * term m = (volume (cube m)).toReal * (gFunc E l ‖gridPt R (evenGrid m)‖) ^ q := by
        rw [hcube_vol m hm]; dsimp [term]; rw [div_pow, div_pow, one_pow]; ring
      rw [hvol_eq]
      have hcube_fin : volume (cube m) < ⊤ := by
        have hv := hcube_vol m hm
        by_contra htop; push Not at htop
        have htop' : volume (cube m) = ⊤ := top_unique htop
        rw [htop', ENNReal.toReal_top] at hv
        have : (0 : ℝ) < (Real.pi / R) ^ k := by positivity
        linarith
      have hconst_int : IntegrableOn (fun _ : Euc k => (gFunc E l ‖gridPt R (evenGrid m)‖) ^ q) (cube m) :=
        integrableOn_const hcube_fin.ne
      calc (volume (cube m)).toReal * (gFunc E l ‖gridPt R (evenGrid m)‖) ^ q
          = ∫ _ξ in cube m, (gFunc E l ‖gridPt R (evenGrid m)‖) ^ q := by
            rw [setIntegral_const, smul_eq_mul, Measure.real]
        _ ≤ ∫ ξ in cube m, (gFunc E l ‖ξ‖) ^ q := by
            refine setIntegral_mono_on hconst_int hF_int.integrableOn (measurableSet_openBox _ _) fun ξ hξ => ?_
            refine pow_le_pow_left₀ (gFunc_pos hl hE (norm_nonneg _)).le
              (gFunc_antitone hl hE (norm_nonneg ξ) ?_) q
            rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
            refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
            have hpos_ξ : 0 < ξ i := hcube_sub m hm hξ i
            have hlt_ξ : ξ i < (Real.pi / R) * (m i : ℝ) + Real.pi / (2 * R) := (hξ i).2
            have hgrid_eq : gridPt R (evenGrid m) i = (Real.pi / R) * (m i : ℝ) + Real.pi / (2 * R) := by
              rw [gridPt_apply]; dsimp [evenGrid]; push_cast; field_simp [hR.ne']
            rw [hgrid_eq, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpos_ξ,
              abs_of_pos (by linarith)]
            exact pow_le_pow_left₀ hpos_ξ.le hlt_ξ.le 2
    have hsum_pi : Real.pi ^ k * ∑ m ∈ sIn, term m ≤ ∫ ξ in P, (gFunc E l ‖ξ‖) ^ q := by
      rw [Finset.mul_sum]
      calc ∑ m ∈ sIn, Real.pi ^ k * term m
          ≤ ∑ m ∈ sIn, ∫ ξ in cube m, (gFunc E l ‖ξ‖) ^ q := Finset.sum_le_sum hcube_le
        _ = ∫ ξ in ⋃ m ∈ sIn, cube m, (gFunc E l ‖ξ‖) ^ q :=
            (integral_biUnion_finset sIn (fun m _ => measurableSet_openBox _ _) hcube_disj
              (fun m _ => hF_int.integrableOn)).symm
        _ ≤ ∫ ξ in P, (gFunc E l ‖ξ‖) ^ q :=
            setIntegral_mono_set hF_int.integrableOn
              (Eventually.of_forall fun ξ => pow_nonneg (gFunc_pos hl hE (norm_nonneg _)).le q)
              (Eventually.of_forall fun ξ hξ => by
                rcases Set.mem_iUnion₂.mp hξ with ⟨m, hm, hξm⟩; exact hcube_sub m hm hξm)
    have hpi_pos : (0 : ℝ) < Real.pi ^ k := by positivity
    calc ∑ m ∈ sIn, term m = Real.pi⁻¹ ^ k * (Real.pi ^ k * ∑ m ∈ sIn, term m) := by
          rw [inv_pow, ← mul_assoc, inv_mul_cancel₀ hpi_pos.ne', one_mul]
      _ ≤ Real.pi⁻¹ ^ k * ∫ ξ in P, (gFunc E l ‖ξ‖) ^ q := mul_le_mul_of_nonneg_left hsum_pi (by positivity)
  -- Part (ii): Boundary sum ≤ C_bd / R!
  have hBd_le : ∑' m : Fin k → ℕ, termBd m ≤ C_bd / R := by
    let Cq : ℝ := (gFunc E l 0) ^ (q - 1) * C_dec
    have hCq_pos : 0 < Cq := mul_pos (pow_pos (gFunc_pos hl hE le_rfl) _) hCdec_pos
    let f1d : ℕ → ℝ := fun n => (1 / R) * Real.exp (-(c_exp / R) * (n : ℝ))
    have hf1d_sum : Summable f1d ∧ ∑' n : ℕ, f1d n ≤ 1 + 1 / c_exp := by
      obtain ⟨hs1, hle1⟩ := geom_1d_bound_loc hcexp_pos hR
      have hs_shift : Summable (fun n : ℕ => f1d (n + 1)) := hs1
      have hs0 : Summable f1d := (summable_nat_add_iff 1).mp hs_shift
      refine ⟨hs0, ?_⟩
      rw [hs0.tsum_eq_zero_add]
      have hf0 : f1d 0 = 1 / R := by simp [f1d]
      have h1R_le1 : 1 / R ≤ 1 := by rw [div_le_one hR]; exact hR1
      rw [hf0]; linarith
    have hdom_i0 : ∀ (i₀ : Fin k) (m : Fin k → ℕ),
        (if m i₀ = 0 then term m else 0) ≤
          Cq * (1 / R) * ∏ i : Fin k, if i = i₀ then (if m i = 0 then (1 : ℝ) else 0) else f1d (m i) := by
      intro i₀ m
      by_cases hm0 : m i₀ = 0
      · rw [ite_eq_left hm0]
        have hprod_eq : ∏ i : Fin k, (if i = i₀ then (if m i = 0 then (1 : ℝ) else 0) else f1d (m i)) =
            (1 / R) ^ (k - 1) * Real.exp (-(c_exp / R) * ∑ i ∈ Finset.univ.erase i₀, (m i : ℝ)) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), ite_eq_left rfl, ite_eq_left hm0, one_mul]
          have hcongr : ∏ i ∈ Finset.univ.erase i₀, (if i = i₀ then (if m i = 0 then (1 : ℝ) else 0) else f1d (m i)) =
              ∏ i ∈ Finset.univ.erase i₀, f1d (m i) :=
            Finset.prod_congr rfl fun i hi => ite_eq_right (Finset.ne_of_mem_erase hi)
          rw [hcongr]
          dsimp [f1d]
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
            Finset.card_univ, Fintype.card_fin, ← Real.exp_sum, ← Finset.mul_sum]
        rw [hprod_eq]
        have h1R_pow : (1 / R) * (1 / R) ^ (k - 1) = (1 / R) ^ k := by
          obtain ⟨k', hk'⟩ := Nat.exists_eq_add_of_le' hk
          rw [hk', Nat.add_sub_cancel, pow_succ']
        rw [mul_assoc Cq, ← mul_assoc (1 / R), h1R_pow]
        dsimp [term]
        have hg_le1 : (gFunc E l ‖gridPt R (evenGrid m)‖) ^ q ≤ Cq * Real.exp (-(l / 2) * ‖gridPt R (evenGrid m)‖) := by
          obtain ⟨q', hq'⟩ := Nat.exists_eq_add_of_le' hq
          rw [hq', pow_succ]
          have h1 := pow_le_pow_left₀ (gFunc_pos hl hE (norm_nonneg (gridPt R (evenGrid m)))).le
            (gFunc_antitone hl hE le_rfl (norm_nonneg (gridPt R (evenGrid m)))) q'
          have h2 := hCdec ‖gridPt R (evenGrid m)‖ (norm_nonneg _)
          calc _ ≤ (gFunc E l 0) ^ q' * (C_dec * Real.exp (-(l / 2) * ‖gridPt R (evenGrid m)‖)) :=
                mul_le_mul h1 h2 (gFunc_pos hl hE (norm_nonneg _)).le (pow_nonneg (gFunc_pos hl hE le_rfl).le _)
            _ = Cq * Real.exp (-(l / 2) * ‖gridPt R (evenGrid m)‖) := by dsimp [Cq]; rw [hq', Nat.add_sub_cancel]; ring
        have hexp : Real.exp (-(l / 2) * ‖gridPt R (evenGrid m)‖) ≤
            Real.exp (-(c_exp / R) * ∑ i ∈ Finset.univ.erase i₀, (m i : ℝ)) := by
          refine Real.exp_le_exp.mpr ?_
          have hsum_le : (Real.pi / R) * ∑ i ∈ Finset.univ.erase i₀, (m i : ℝ) ≤ ((k : ℝ) + 1) * ‖gridPt R (evenGrid m)‖ := by
            rw [Finset.mul_sum]
            calc ∑ i ∈ Finset.univ.erase i₀, (Real.pi / R) * (m i : ℝ)
                ≤ ∑ i ∈ Finset.univ.erase i₀, ‖gridPt R (evenGrid m)‖ := Finset.sum_le_sum fun i _ => by
                  have h1 := PiLp.norm_apply_le (gridPt R (evenGrid m)) i
                  rw [gridPt_apply, Real.norm_eq_abs, abs_of_pos (by positivity)] at h1
                  have h2 : (Real.pi / R) * (m i : ℝ) ≤ Real.pi / (2 * R) * ((evenGrid m i + 1 : ℕ) : ℝ) := by
                    dsimp [evenGrid]; push_cast
                    have : (0 : ℝ) < Real.pi / (2 * R) := by positivity
                    have hring : Real.pi / R * (m i : ℝ) = Real.pi / (2 * R) * (2 * (m i : ℝ)) := by field_simp [hR.ne']
                    rw [hring]; nlinarith
                  exact h2.trans h1
              _ ≤ (k : ℝ) * ‖gridPt R (evenGrid m)‖ := by
                  rw [Finset.sum_const, nsmul_eq_mul]
                  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
                  exact_mod_cast (Finset.card_le_univ _).trans (by simp)
              _ ≤ ((k : ℝ) + 1) * ‖gridPt R (evenGrid m)‖ := by nlinarith [norm_nonneg (gridPt R (evenGrid m))]
          have hcexp_eq : c_exp / R = ((l / 2) / ((k : ℝ) + 1)) * (Real.pi / R) := by
            dsimp [c_exp]
            have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
            field_simp [hk1, hR.ne']
          have hmul := mul_le_mul_of_nonneg_left hsum_le (show 0 ≤ (l / 2) / ((k : ℝ) + 1) by positivity)
          have hsimp : (l / 2) / ((k : ℝ) + 1) * (((k : ℝ) + 1) * ‖gridPt R (evenGrid m)‖) = (l / 2) * ‖gridPt R (evenGrid m)‖ := by
            have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
            field_simp [hk1]
          have hrew_l : (c_exp / R) * ∑ i ∈ Finset.univ.erase i₀, (m i : ℝ) =
              (l / 2) / ((k : ℝ) + 1) * ((Real.pi / R) * ∑ i ∈ Finset.univ.erase i₀, (m i : ℝ)) := by rw [hcexp_eq]; ring
          linarith
        calc (1 / R) ^ k * (gFunc E l ‖gridPt R (evenGrid m)‖) ^ q
            ≤ (1 / R) ^ k * (Cq * Real.exp (-(l / 2) * ‖gridPt R (evenGrid m)‖)) := mul_le_mul_of_nonneg_left hg_le1 (by positivity)
          _ ≤ (1 / R) ^ k * (Cq * Real.exp (-(c_exp / R) * ∑ i ∈ Finset.univ.erase i₀, (m i : ℝ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp hCq_pos.le) (by positivity)
          _ = Cq * ((1 / R) ^ k * Real.exp (-(c_exp / R) * ∑ i ∈ Finset.univ.erase i₀, (m i : ℝ))) := by ring
      · rw [ite_eq_right hm0]
        exact mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => by split_ifs <;> positivity)
    have hslice_le : ∀ i₀ : Fin k,
        Summable (fun m : Fin k → ℕ => if m i₀ = 0 then term m else 0) ∧
        ∑' m : Fin k → ℕ, (if m i₀ = 0 then term m else 0) ≤ Cq * (1 / R) * (1 + 1 / c_exp) ^ (k - 1) := by
      intro i₀
      let g : Fin k → ℕ → ℝ := fun i n => if i = i₀ then (if n = 0 then (1 : ℝ) else 0) else f1d n
      have hg_nn : ∀ i n, 0 ≤ g i n := fun i n => by dsimp [g]; split_ifs <;> positivity
      have hg_sum : ∀ i, Summable (g i) := fun i => by
        dsimp [g]; split_ifs
        · exact summable_of_ne_finset_zero (s := {0}) fun n hn => by simp [Finset.mem_singleton.not.mp hn]
        · exact hf1d_sum.1
      obtain ⟨hgp_sum, hgp_eq⟩ := summable_pi_prod_loc hg_nn hg_sum
      have hs_i0 : Summable (fun m : Fin k → ℕ => if m i₀ = 0 then term m else 0) :=
        Summable.of_nonneg_of_le (fun m => by split_ifs; exact hterm_nn m; exact le_rfl)
          (hdom_i0 i₀) (hgp_sum.mul_left _)
      refine ⟨hs_i0, ?_⟩
      calc ∑' m : Fin k → ℕ, (if m i₀ = 0 then term m else 0)
          ≤ ∑' m : Fin k → ℕ, Cq * (1 / R) * ∏ i : Fin k, g i (m i) :=
            Summable.tsum_le_tsum (hdom_i0 i₀) hs_i0 (hgp_sum.mul_left _)
        _ = Cq * (1 / R) * ∏ i : Fin k, ∑' n : ℕ, g i n := by rw [tsum_mul_left, hgp_eq]
        _ ≤ Cq * (1 / R) * (1 + 1 / c_exp) ^ (k - 1) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
            have hi0_val : ∑' n : ℕ, g i₀ n = 1 := by
              have : (fun n : ℕ => g i₀ n) = fun n => if n = 0 then (1 : ℝ) else 0 := by ext n; simp [g]
              rw [this, tsum_ite_eq]
            rw [hi0_val, one_mul]
            calc ∏ i ∈ Finset.univ.erase i₀, ∑' n : ℕ, g i n
                ≤ ∏ _i ∈ Finset.univ.erase i₀, (1 + 1 / c_exp) :=
                  finset_prod_le_prod_loc _ (fun i _ => tsum_nonneg fun n => hg_nn i n) fun i hi => by
                    have : (fun n => g i n) = f1d := by ext n; simp [g, Finset.ne_of_mem_erase hi]
                    rw [this]; exact hf1d_sum.2
              _ = (1 + 1 / c_exp) ^ (k - 1) := by
                  rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
    have hbd_pt : ∀ m : Fin k → ℕ, termBd m ≤ ∑ i₀ : Fin k, if m i₀ = 0 then term m else 0 := by
      intro m
      dsimp [termBd]
      split_ifs with hall
      · exact Finset.sum_nonneg fun i₀ _ => by split_ifs; exact hterm_nn m; exact le_rfl
      · push Not at hall
        obtain ⟨i₀, hi₀⟩ := hall
        have hm0 : m i₀ = 0 := by omega
        have hle := Finset.single_le_sum
          (f := fun i : Fin k => if m i = 0 then term m else 0)
          (fun i _ => by split_ifs; exact hterm_nn m; exact le_rfl)
          (Finset.mem_univ i₀)
        simpa [hm0] using hle
    have hsum_fin : Summable (fun m : Fin k → ℕ => ∑ i₀ : Fin k, if m i₀ = 0 then term m else 0) :=
      summable_sum fun i₀ _ => (hslice_le i₀).1
    calc ∑' m : Fin k → ℕ, termBd m
        ≤ ∑' m : Fin k → ℕ, ∑ i₀ : Fin k, if m i₀ = 0 then term m else 0 :=
          Summable.tsum_le_tsum hbd_pt hsumBd hsum_fin
      _ = ∑ i₀ : Fin k, ∑' m : Fin k → ℕ, if m i₀ = 0 then term m else 0 :=
          Summable.tsum_finsetSum fun i₀ _ => (hslice_le i₀).1
      _ ≤ ∑ _i₀ : Fin k, Cq * (1 / R) * (1 + 1 / c_exp) ^ (k - 1) :=
          Finset.sum_le_sum fun i₀ _ => (hslice_le i₀).2
      _ = C_bd / R := by simp [C_bd, Cq]; ring
  have htsum_split : ∑' m : Fin k → ℕ, term m = (∑' m, termIn m) + (∑' m, termBd m) := by
    rw [← hsumIn.tsum_add hsumBd]; exact tsum_congr hsplit_t
  change ∑' m, term m ≤ _
  rw [htsum_split]; linarith

/-- **Main cyclic free-kernel integral bound**:
for any bounded open `S ⊂ ℝ^k`, `l > 0`, `E < π²/l²`, and integer `q ≥ 2`,
`∫ y in S, iterKernelOn S (fun u v => freeKernel k E l (u - v)) (q - 1) y y ≤ (volume S).toReal * freeSchattenConst k E l q`! -/
theorem cyclic_freeKernel_integral_le {k : ℕ} (hk : 1 ≤ k) {E l : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) {S : Set (Euc k)} (hS_open : IsOpen S)
    (hS_bdd : Bornology.IsBounded S) {q : ℕ} (hq : 2 ≤ q) :
    ∫ y in S, iterKernelOn S (fun u v => freeKernel k E l (u - v)) (q - 1) y y ≤
      (volume S).toReal * freeSchattenConst k E l (q : ℝ) := by
  have hS_meas : MeasurableSet S := hS_open.measurableSet
  obtain ⟨R₀, hR₀⟩ := hS_bdd.subset_closedBall (0 : Euc k)
  set M_S : ℝ := max R₀ 0 + 1
  have hMS_pos : 0 < M_S := by positivity
  have hS_ball : ∀ y ∈ S, ‖y‖ ≤ M_S := fun y hy =>
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ hy : ‖y‖ ≤ R₀).trans (by dsimp [M_S]; linarith [le_max_left R₀ 0])
  have hS_sub_ball : S ⊆ Metric.closedBall (0 : Euc k) M_S := fun y hy => by
    simpa [Metric.mem_closedBall, dist_zero_right] using hS_ball y hy
  have hS_fin : volume S < ⊤ := lt_of_le_of_lt (measure_mono hS_sub_ball) measure_closedBall_lt_top
  obtain ⟨M_K, hMK_pos, hMK⟩ := boxKernelPow_summable_bound (k := k) hl hE (q := 1) le_rfl
  have hK1_cont : ∀ {R : ℝ}, 0 < R → Continuous (Function.uncurry (boxKernel (k := k) E l R)) := fun {R} hR => by
    have heq : Function.uncurry (boxKernel (k := k) E l R) = Function.uncurry (boxKernelPow (k := k) E l R 1) := by
      ext ⟨a, b⟩; exact (boxKernelPow_one E l R a b).symm
    rw [heq]; exact continuous_boxKernelPow hl hE hR le_rfl
  have houter_lim := tendsto_iterKernelOn_boxKernel hl hE hS_meas hS_fin hq
  obtain ⟨C_bd, hC_bd⟩ := evenSum_le_freeSchattenConst_add hk hl hE (by omega : 1 ≤ q)
  have hbound_R : ∀ R : ℝ, max (M_S + 1) 1 ≤ R →
      ∫ y in S, iterKernelOn S (boxKernel (k := k) E l R) (q - 1) y y ≤
        (volume S).toReal * ((1 + Real.pi * M_S / R) ^ k * (freeSchattenConst k E l (q : ℝ) + C_bd / R)) := by
    intro R hR_ge
    have hR : 0 < R := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hR_ge)
    have hR1 : 1 ≤ R := (le_max_right _ _).trans hR_ge
    have hRMS : M_S + 1 ≤ R := (le_max_left _ _).trans hR_ge
    let B_R := openBox (fun _ : Fin k => -R) (fun _ : Fin k => R)
    have hS_sub_B : S ⊆ B_R := fun y hy i => by
      have h1 : |y i| ≤ M_S := (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y i : |y i| ≤ ‖y‖).trans (hS_ball y hy)
      exact abs_lt.mp (h1.trans_lt (by linarith))
    have hB_meas : MeasurableSet B_R := measurableSet_openBox _ _
    have hB_fin : volume B_R < ⊤ := by
      have hsub : B_R ⊆ WithLp.toLp 2 '' Set.univ.pi (fun _ : Fin k => Set.Icc (-R) R) :=
        fun y hy => ⟨WithLp.ofLp y, fun i _ => ⟨(hy i).1.le, (hy i).2.le⟩, rfl⟩
      exact lt_of_le_of_lt (measure_mono hsub)
        ((isCompact_univ_pi fun _ => isCompact_Icc).image (PiLp.continuous_toLp 2 (fun _ : Fin k => ℝ))).measure_lt_top
    have hK1_c := hK1_cont hR
    have hmono_SB : ∀ r : ℕ, ∀ y ∈ B_R, ∀ y' ∈ B_R,
        0 ≤ iterKernelOn S (boxKernel (k := k) E l R) r y y' ∧
        iterKernelOn S (boxKernel (k := k) E l R) r y y' ≤ iterKernelOn B_R (boxKernel (k := k) E l R) r y y' := by
      intro r
      induction r with
      | zero =>
        intro y hy y' hy'
        exact ⟨boxKernel_nonneg hl hE hR hy hy', le_rfl⟩
      | succ r ihr =>
        intro y hy y' hy'
        dsimp only [iterKernelOn]
        constructor
        · exact setIntegral_nonneg hS_meas fun z hz =>
            mul_nonneg (boxKernel_nonneg hl hE hR hy (hS_sub_B hz)) (ihr z (hS_sub_B hz) y' hy').1
        · have hB_eq : ∀ z, iterKernelOn B_R (boxKernel (k := k) E l R) r z y' = boxKernelPow (k := k) E l R (r + 1) z y' :=
            fun z => iterKernelOn_boxKernel_eq_pow hl hE hR r z y'
          obtain ⟨Mr, _, hMr⟩ := boxKernelPow_summable_bound (k := k) hl hE (q := r + 1) (by omega)
          have hInt_B : IntegrableOn (fun z => boxKernel (k := k) E l R y z * iterKernelOn B_R (boxKernel (k := k) E l R) r z y') B_R := by
            simp_rw [hB_eq]
            refine (integrableOn_const (C := M_K * Mr) hB_fin.ne).mono'
              ((hK1_c.comp (continuous_const.prodMk continuous_id)).mul
                ((continuous_boxKernelPow hl hE hR (by omega)).comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable
              (Eventually.of_forall fun z => by
                rw [Real.norm_eq_abs, abs_mul]
                exact mul_le_mul (by simpa [boxKernelPow_one] using (hMK hR).2.2 y z) ((hMr hR).2.2 z y')
                  (abs_nonneg _) hMK_pos.le)
          have hInt_S : IntegrableOn (fun z => boxKernel (k := k) E l R y z * iterKernelOn S (boxKernel (k := k) E l R) r z y') S := by
            refine (hInt_B.mono_set hS_sub_B).mono' ?_ ?_
            · have hmeas_r := measurable_iterKernelOn hS_meas hK1_c.measurable r
              exact ((hK1_c.measurable.comp (measurable_const.prodMk measurable_id)).mul
                (hmeas_r.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
            · filter_upwards [ae_restrict_mem hS_meas] with z hz
              have h1 := ihr z (hS_sub_B hz) y' hy'
              have hk_nn := boxKernel_nonneg hl hE hR hy (hS_sub_B hz)
              rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hk_nn h1.1)]
              exact mul_le_mul_of_nonneg_left h1.2 hk_nn
          calc ∫ z in S, boxKernel (k := k) E l R y z * iterKernelOn S (boxKernel (k := k) E l R) r z y'
              ≤ ∫ z in S, boxKernel (k := k) E l R y z * iterKernelOn B_R (boxKernel (k := k) E l R) r z y' :=
                setIntegral_mono_on hInt_S (hInt_B.mono_set hS_sub_B) hS_meas fun z hz =>
                  mul_le_mul_of_nonneg_left (ihr z (hS_sub_B hz) y' hy').2 (boxKernel_nonneg hl hE hR hy (hS_sub_B hz))
            _ ≤ ∫ z in B_R, boxKernel (k := k) E l R y z * iterKernelOn B_R (boxKernel (k := k) E l R) r z y' :=
                setIntegral_mono_set hInt_B
                  (by filter_upwards [ae_restrict_mem hB_meas] with z hz
                      have h1 := ihr z hz y' hy'
                      exact mul_nonneg (boxKernel_nonneg hl hE hR hy hz) (h1.1.trans h1.2))
                  (Eventually.of_forall hS_sub_B)
    have hpt_S : ∀ y ∈ S, iterKernelOn S (boxKernel (k := k) E l R) (q - 1) y y ≤
        (1 + Real.pi * M_S / R) ^ k * (freeSchattenConst k E l (q : ℝ) + C_bd / R) := fun y hy => by
      have h1 := (hmono_SB (q - 1) y (hS_sub_B hy) y (hS_sub_B hy)).2
      rw [iterKernelOn_boxKernel_eq_pow hl hE hR (q - 1) y y, show q - 1 + 1 = q by omega] at h1
      exact h1.trans ((boxKernelPow_diag_le_evenSum hl hE hR hMS_pos (by omega) (hS_ball y hy)).trans
        (mul_le_mul_of_nonneg_left (hC_bd hR1) (by positivity)))
    have hInt_lhs : IntegrableOn (fun y => iterKernelOn S (boxKernel (k := k) E l R) (q - 1) y y) S := by
      have hmeas_q := measurable_iterKernelOn hS_meas hK1_c.measurable (q - 1)
      refine (integrableOn_const (C := (1 + Real.pi * M_S / R) ^ k * (freeSchattenConst k E l (q : ℝ) + C_bd / R)) hS_fin.ne).mono'
        (hmeas_q.comp (measurable_id.prodMk measurable_id)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem hS_meas] with y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (hmono_SB (q - 1) y (hS_sub_B hy) y (hS_sub_B hy)).1]
      exact hpt_S y hy
    calc ∫ y in S, iterKernelOn S (boxKernel (k := k) E l R) (q - 1) y y
        ≤ ∫ _y in S, (1 + Real.pi * M_S / R) ^ k * (freeSchattenConst k E l (q : ℝ) + C_bd / R) :=
          setIntegral_mono_on hInt_lhs (integrableOn_const hS_fin.ne) hS_meas hpt_S
      _ = (volume S).toReal * ((1 + Real.pi * M_S / R) ^ k * (freeSchattenConst k E l (q : ℝ) + C_bd / R)) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real]
  -- Step 4: Take R → ∞!
  have hrhs_lim : Tendsto (fun R : ℝ =>
      (volume S).toReal * ((1 + Real.pi * M_S / R) ^ k * (freeSchattenConst k E l (q : ℝ) + C_bd / R)))
      atTop (nhds ((volume S).toReal * freeSchattenConst k E l (q : ℝ))) := by
    have h1 : Tendsto (fun R : ℝ => Real.pi * M_S / R) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h2 : Tendsto (fun R : ℝ => C_bd / R) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h3 : Tendsto (fun R : ℝ => (1 + Real.pi * M_S / R) ^ k) atTop (nhds 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add h1).pow k
    have h4 : Tendsto (fun R : ℝ => freeSchattenConst k E l (q : ℝ) + C_bd / R) atTop
        (nhds (freeSchattenConst k E l (q : ℝ))) := by
      simpa using tendsto_const_nhds.add h2
    simpa using tendsto_const_nhds.mul (h3.mul h4)
  exact le_of_tendsto_of_tendsto houter_lim hrhs_lim
    (Filter.eventually_atTop.mpr ⟨max (M_S + 1) 1, hbound_R⟩)

/-- Combined Schatten `q`-power bound for `doubleLower l O` for every integer `q ≥ 1`. -/
theorem schattenSum_doubleLower_le {k : ℕ} (hk : 1 ≤ k) {E l : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) {O : Set (SlabPoint k)} (hO : IsBoundedOpenSlab k l O)
    {q : ℕ} (hq : 1 ≤ q) :
    Summable (fun j : ℕ => (singularValue (transmissionOp k E l (doubleLower l O)) j) ^ q) ∧
    ∑' j : ℕ, (singularValue (transmissionOp k E l (doubleLower l O)) j) ^ q ≤
      sectionArea O 0 * freeSchattenConst k E l (q : ℝ) := by
  have hS_open : IsOpen (sectionAt O 0) := (sectionAt_isOpen_and_finite hO ⟨le_rfl, hl.le⟩).1
  have hS_bdd : Bornology.IsBounded (sectionAt O 0) := by
    obtain ⟨R, hR⟩ := hO.2.subset_closedBall ((0 : ℝ), (0 : Euc k))
    refine (Metric.isBounded_closedBall (x := (0 : Euc k)) (r := R)).subset fun y hy => ?_
    have h1 := hR ⟨hy, ⟨le_rfl, hl.le⟩, Set.mem_univ _⟩
    rw [Metric.mem_closedBall, show ((0 : ℝ), (0 : Euc k)) = (0 : SlabPoint k) from rfl,
      dist_zero_right, Prod.norm_def] at h1
    rw [Metric.mem_closedBall, dist_zero_right]; exact (le_max_right _ _).trans h1
  have hbound : ∀ N : ℕ,
      ∑ j ∈ Finset.range N, (singularValue (transmissionOp k E l (doubleLower l O)) j) ^ q ≤
        sectionArea O 0 * freeSchattenConst k E l (q : ℝ) := by
    intro N
    have h1 := sum_pow_singularValue_symmDouble_le hk hl hE hO hq N
    by_cases hq1 : q = 1
    · subst hq1
      rw [ite_eq_left rfl] at h1
      have hK1 : freeKernel k E l 0 = freeSchattenConst k E l ((1 : ℕ) : ℝ) := by
        unfold freeKernel freeSchattenConst; simp
      rwa [hK1] at h1
    · rw [ite_eq_right hq1] at h1
      exact h1.trans (cyclic_freeKernel_integral_le hk hl hE hS_open hS_bdd (by omega))
  have hsum : Summable (fun j : ℕ => (singularValue (transmissionOp k E l (doubleLower l O)) j) ^ q) := by
    refine summable_of_sum_range_le (fun j => pow_nonneg (singularValue_nonneg _ j) q) hbound
  exact ⟨hsum, le_of_tendsto hsum.hasSum.tendsto_sum_nat (Eventually.of_forall hbound)⟩

end BoxKernelCyclicBound

/-! ## Section 5: Final assembly of Theorem 1 endpoint estimate (`theorem_1_ends`) -/

/-- **Theorem 1 (`eq:ends`)**: For every `k ≥ 1`, `l > 0`, `E < π² / l²`, bounded open slab `O`,
and positive integer `q ≥ 1`,
`schattenSum (transmissionOp k E l O) q ≤ √(sectionArea O 0 * sectionArea O l) * freeSchattenConst k E l q`. -/
theorem theorem_1_ends : SlabTransmission.Statements.Theorem_1_Ends_Prop := by
  intro k hk l E hl hE O hO q hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hO_rev : IsBoundedOpenSlab k l (reflectSlab l O) := isBoundedOpenSlab_reflect hO
  -- Schatten q-power bounds on the two symmetric doubles O^{(0)} and O^{(l)}
  obtain ⟨hsum0, hle0⟩ := schattenSum_doubleLower_le hk hl hE hO hq
  obtain ⟨hsuml, hlel⟩ := schattenSum_doubleLower_le hk hl hE hO_rev hq
  have harea_rev : sectionArea (reflectSlab l O) 0 = sectionArea O l := by
    unfold sectionArea; rw [sectionAt_reflect_zero]
  rw [harea_rev] at hlel
  -- Define a_j = s_j(T) and b_j = √(s_j(T^{(0)}) * s_j(T^{(l)}))
  let T := transmissionOp k E l O
  let T0 := transmissionOp k E l (doubleLower l O)
  let Tl := transmissionOp k E l (doubleUpper l O)
  let a : ℕ → ℝ := fun j => singularValue T j
  let b : ℕ → ℝ := fun j => Real.sqrt (singularValue T0 j * singularValue Tl j)
  have ha_nn : ∀ j, 0 ≤ a j := fun j => singularValue_nonneg T j
  have hb_nn : ∀ j, 0 ≤ b j := fun j => Real.sqrt_nonneg _
  have ha_anti : Antitone a := singularValue_antitone T
  have hb_anti : Antitone b := fun i j hij =>
    Real.sqrt_le_sqrt (mul_le_mul (singularValue_antitone T0 hij) (singularValue_antitone Tl hij)
      (singularValue_nonneg Tl j) (singularValue_nonneg T0 i))
  have hA0_nn : 0 ≤ sectionArea O 0 := ENNReal.toReal_nonneg
  have hAl_nn : 0 ≤ sectionArea O l := ENNReal.toReal_nonneg
  have hsqrt_pow : ∀ {x : ℝ}, 0 ≤ x → ∀ n : ℕ, Real.sqrt x ^ n = Real.sqrt (x ^ n) := fun {x} hx n => by
    induction n with
    | zero => simp
    | succ r ih => rw [pow_succ, pow_succ, ih, ← Real.sqrt_mul (pow_nonneg hx r)]
  have ha_zero : Tendsto a atTop (nhds 0) := by
    obtain ⟨hhs_T, happrox_T⟩ := transmissionOp_hs_and_approxFinRank hk hl hE hO
    set M := Real.sqrt ((freeKernel k E l 0) ^ 2 * sectionArea O 0 * sectionArea O l)
    have hM_nn : 0 ≤ M := Real.sqrt_nonneg _
    have hcheb := (sum_sq_singularValue_le_of_hs happrox_T hM_nn (fun m f hf => by
      have h1 := hhs_T (Fin m) Finset.univ f hf
      rw [Real.sq_sqrt (mul_nonneg (mul_nonneg (sq_nonneg _) hA0_nn) hAl_nn)]
      exact h1)).2
    have hlim : Tendsto (fun n : ℕ => M / Real.sqrt ((n : ℝ) + 1)) atTop (nhds 0) := by
      have hsqrt_top : Tendsto (fun n : ℕ => Real.sqrt ((n : ℝ) + 1)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact tendsto_const_nhds.div_atTop hsqrt_top
    exact squeeze_zero ha_nn hcheb hlim
  have hb_rpow_eq : ∀ j : ℕ, (b j) ^ (q : ℝ) =
      Real.sqrt ((singularValue T0 j) ^ q) * Real.sqrt ((singularValue Tl j) ^ q) := fun j => by
    rw [Real.rpow_natCast]
    dsimp [b]
    rw [Real.sqrt_mul (singularValue_nonneg T0 j), mul_pow,
      hsqrt_pow (singularValue_nonneg T0 j) q, hsqrt_pow (singularValue_nonneg Tl j) q]
  have hb_cs := tsum_mul_le_sqrt_mul_sqrt
    (a := fun j => Real.sqrt ((singularValue T0 j) ^ q))
    (b := fun j => Real.sqrt ((singularValue Tl j) ^ q))
    (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _)
    (hsum0.congr fun j => (Real.sq_sqrt (pow_nonneg (singularValue_nonneg T0 j) q)).symm)
    (hsuml.congr fun j => (Real.sq_sqrt (pow_nonneg (singularValue_nonneg Tl j) q)).symm)
  have hb_sum : Summable (fun j : ℕ => (b j) ^ (q : ℝ)) :=
    hb_cs.1.congr fun j => (hb_rpow_eq j).symm
  have hprod : ∀ n : ℕ, ∏ j ∈ Finset.range n, a j ≤ ∏ j ∈ Finset.range n, b j := by
    intro n
    have hmir := singProd_transmissionOp_le_mirror hk hl hE hO n
    refine hmir.trans (le_of_eq ?_)
    unfold singProd
    rw [← Finset.prod_mul_distrib]
    have hsq_eq : (∏ j ∈ Finset.range n, Real.sqrt (singularValue T0 j * singularValue Tl j)) ^ 2 =
        ∏ j ∈ Finset.range n, (singularValue T0 j * singularValue Tl j) := by
      rw [← Finset.prod_pow]
      exact Finset.prod_congr rfl fun j _ =>
        Real.sq_sqrt (mul_nonneg (singularValue_nonneg T0 j) (singularValue_nonneg Tl j))
    rw [← hsq_eq, Real.sqrt_sq (Finset.prod_nonneg fun j _ => Real.sqrt_nonneg _)]
  have hmaj := (tsum_rpow_le_of_prod_le_discrete hq_pos ha_nn hb_nn ha_anti hb_anti ha_zero hb_sum hprod).2
  have hC_nn : 0 ≤ freeSchattenConst k E l (q : ℝ) := by
    unfold freeSchattenConst
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (integral_nonneg fun ξ => Real.rpow_nonneg (gFunc_pos hl hE (norm_nonneg ξ)).le _)
  unfold schattenSum
  calc ∑' j : ℕ, (singularValue T j) ^ (q : ℝ)
      ≤ ∑' j : ℕ, (b j) ^ (q : ℝ) := hmaj
    _ = ∑' j : ℕ, Real.sqrt ((singularValue T0 j) ^ q) * Real.sqrt ((singularValue Tl j) ^ q) :=
        tsum_congr hb_rpow_eq
    _ ≤ Real.sqrt (∑' j : ℕ, (Real.sqrt ((singularValue T0 j) ^ q)) ^ 2) *
          Real.sqrt (∑' j : ℕ, (Real.sqrt ((singularValue Tl j) ^ q)) ^ 2) := hb_cs.2
    _ = Real.sqrt (∑' j : ℕ, (singularValue T0 j) ^ q) *
          Real.sqrt (∑' j : ℕ, (singularValue Tl j) ^ q) := by
        congr 2
        · exact tsum_congr fun j => Real.sq_sqrt (pow_nonneg (singularValue_nonneg T0 j) q)
        · exact tsum_congr fun j => Real.sq_sqrt (pow_nonneg (singularValue_nonneg Tl j) q)
    _ ≤ Real.sqrt (sectionArea O 0 * freeSchattenConst k E l (q : ℝ)) *
          Real.sqrt (sectionArea O l * freeSchattenConst k E l (q : ℝ)) :=
        mul_le_mul (Real.sqrt_le_sqrt hle0) (Real.sqrt_le_sqrt hlel) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = Real.sqrt (sectionArea O 0 * sectionArea O l) * freeSchattenConst k E l (q : ℝ) := by
        rw [Real.sqrt_mul hA0_nn, Real.sqrt_mul hAl_nn, Real.sqrt_mul hA0_nn]
        have hsqC : Real.sqrt (freeSchattenConst k E l (q : ℝ)) * Real.sqrt (freeSchattenConst k E l (q : ℝ)) =
            freeSchattenConst k E l (q : ℝ) := Real.mul_self_sqrt hC_nn
        calc Real.sqrt (sectionArea O 0) * Real.sqrt (freeSchattenConst k E l (q : ℝ)) *
              (Real.sqrt (sectionArea O l) * Real.sqrt (freeSchattenConst k E l (q : ℝ)))
            = Real.sqrt (sectionArea O 0) * Real.sqrt (sectionArea O l) *
                (Real.sqrt (freeSchattenConst k E l (q : ℝ)) * Real.sqrt (freeSchattenConst k E l (q : ℝ))) := by ring
          _ = _ := by rw [hsqC]

end SlabTransmission.MiddleFactor
end
