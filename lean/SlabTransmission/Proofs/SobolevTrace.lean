-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SlabTransmission.Proofs.SobolevSlab
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Topology.Compactness.Compact

@[expose] public section

open MeasureTheory Set Filter Topology Real Classical
open scoped ENNReal ContDiff RealInnerProductSpace

noncomputable section

namespace SlabTransmission.SobolevTrace

/-! ## 1. Existence of smooth end liftings via the tube lemma and 1D bump functions -/

/-- For any open set `O ⊂ ℝ × ℝ^k`, height `l > 0`, end coordinate `t₀ ∈ {0, l}`, and smooth
compactly supported boundary datum `f ∈ C_c^∞(S_{t₀})`, there exists a smooth lifting
`η ∈ C_c^∞(O)` supported within vertical distance `< l / 3` of `t₀` with `η(t₀, ·) = f`
and `η(l - t₀, ·) = 0`. -/
theorem exists_endLifting {k : ℕ} {l t₀ : ℝ} (hl : 0 < l)
    (ht₀ : t₀ = 0 ∨ t₀ = l) {O : Set (SlabPoint k)} (hO : IsOpen O)
    (f : TestFnPlane k (sectionAt O t₀)) :
    ∃ η : SlabPoint k → ℝ, IsEndLifting k l O t₀ f.toFun η := by
  -- Use generalized tube lemma on {t₀} × tsupport f ⊆ O
  have hcompK : IsCompact (tsupport f.toFun) := f.hasCompactSupport
  have hsubO : ({t₀} : Set ℝ) ×ˢ tsupport f.toFun ⊆ O := by
    rintro ⟨t, y⟩ ⟨ht, hy⟩
    rw [Set.mem_singleton_iff] at ht
    subst ht
    exact f.tsupport_subset hy
  obtain ⟨U, V, hUo, hVo, ht₀U, hKV, hUVO⟩ :=
    generalized_tube_lemma isCompact_singleton hcompK hO hsubO
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hUo t₀ (ht₀U rfl)
  set δ : ℝ := min (r / 2) (l / 4)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_lt_r : δ < r := (min_le_left _ _).trans_lt (by linarith)
  have hδ_lt_l3 : δ < l / 3 := (min_le_right _ _).trans_lt (by linarith)
  let χ : ContDiffBump t₀ := ⟨δ / 2, δ, by positivity, by linarith⟩
  let η : SlabPoint k → ℝ := fun p => χ p.1 * f.toFun p.2
  have hη_cd : ContDiff ℝ (∞ : WithTop ℕ∞) η :=
    (χ.contDiff.comp contDiff_fst).mul (f.contDiff.comp contDiff_snd)
  have hη_supp_prod : tsupport η ⊆ Metric.closedBall t₀ δ ×ˢ tsupport f.toFun := by
    refine closure_minimal ?_ (Metric.isClosed_closedBall.prod (isClosed_tsupport f.toFun))
    intro ⟨t, y⟩ hne
    have h1 : χ t ≠ 0 := fun h => hne (by simp [η, h])
    have h2 : f.toFun y ≠ 0 := fun h => hne (by simp [η, h])
    exact ⟨χ.tsupport_eq ▸ subset_tsupport χ h1, subset_tsupport f.toFun h2⟩
  have hη_cs : HasCompactSupport η :=
    HasCompactSupport.of_support_subset_isCompact
      ((isCompact_closedBall t₀ δ).prod hcompK)
      (subset_closure.trans hη_supp_prod)
  refine ⟨η, hη_cd, hη_cs, ?_, ?_, ?_, ?_⟩
  · intro ⟨t, y⟩ hmem
    have ⟨ht, hy⟩ := hη_supp_prod hmem
    have ht_ball : t ∈ Metric.ball t₀ r :=
      lt_of_le_of_lt (Metric.mem_closedBall.mp ht) hδ_lt_r
    exact hUVO ⟨hr_sub ht_ball, hKV hy⟩
  · intro y
    have h1 : χ t₀ = 1 := χ.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
    simp [η, h1]
  · intro y
    have hdist : δ ≤ dist (l - t₀) t₀ := by
      rw [Real.dist_eq]
      rcases ht₀ with ht0_eq | ht0_eq
      · rw [ht0_eq]; simp [abs_of_pos hl]; linarith [min_le_right (r / 2) (l / 4)]
      · rw [ht0_eq]; simp [abs_of_pos hl]; linarith [min_le_right (r / 2) (l / 4)]
    have h0 : χ (l - t₀) = 0 := χ.zero_of_le_dist hdist
    simp [η, h0]
  · intro ⟨t, y⟩ hmem
    have ⟨ht, _⟩ := hη_supp_prod hmem
    rw [Metric.mem_closedBall, Real.dist_eq] at ht
    exact ht.trans_lt hδ_lt_l3

/-! ## 2. Canonical Dirichlet correction operator and vertical reflection isometry -/

/-- Canonical unique weak Dirichlet correction `u ∈ H¹₀(G)` associated to a smooth compactly
supported lifting `η ∈ C_c^∞(O)` at energy `E < π² / l²`. -/
def dirichletCorrOf {k : ℕ} {E l : ℝ} (hl : 0 < l) (hE : E < Real.pi ^ 2 / l ^ 2)
    {O : Set (SlabPoint k)} (η : SlabTestFn k O) : H10Space k l O :=
  Classical.choose (SobolevSlab.existsUnique_dirichletCorrection hl hE η).exists

theorem dirichletCorrOf_spec {k : ℕ} {E l : ℝ} (hl : 0 < l) (hE : E < Real.pi ^ 2 / l ^ 2)
    {O : Set (SlabPoint k)} (η : SlabTestFn k O) :
    IsDirichletCorrection k E l O η.toFun (dirichletCorrOf hl hE η) :=
  Classical.choose_spec (SobolevSlab.existsUnique_dirichletCorrection hl hE η).exists

theorem dirichletCorrOf_eq {k : ℕ} {E l : ℝ} (hl : 0 < l) (hE : E < Real.pi ^ 2 / l ^ 2)
    {O : Set (SlabPoint k)} {η : SlabTestFn k O} {u : H10Space k l O}
    (hu : IsDirichletCorrection k E l O η.toFun u) :
    u = dirichletCorrOf hl hE η :=
  (SobolevSlab.existsUnique_dirichletCorrection hl hE η).unique hu (dirichletCorrOf_spec hl hE η)

/-- Vertical reflection map on test functions `(t, y) ↦ (l - t, y)`, mapping
`C_c^∞(G)` linearly and isometrically onto `C_c^∞(G_rev)`. -/
def reflectTestFn {k : ℕ} (l : ℝ) (O : Set (SlabPoint k))
    (u : SlabTestFn k (slabInterior l O)) :
    SlabTestFn k (slabInterior l (reflectSlab l O)) where
  toFun p := u.toFun (l - p.1, p.2)
  contDiff := u.contDiff.comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd)
  hasCompactSupport := by
    let φ : SlabPoint k ≃ₜ SlabPoint k :=
      { toFun := fun p => (l - p.1, p.2)
        invFun := fun p => (l - p.1, p.2)
        left_inv := fun ⟨t, y⟩ => by simp
        right_inv := fun ⟨t, y⟩ => by simp
        continuous_toFun := (continuous_const.sub continuous_fst).prodMk continuous_snd
        continuous_invFun := (continuous_const.sub continuous_fst).prodMk continuous_snd }
    exact u.hasCompactSupport.comp_homeomorph φ
  tsupport_subset := by
    intro ⟨t, y⟩ hmem
    have hsub : Function.support (fun p : SlabPoint k => u.toFun (l - p.1, p.2)) ⊆
        (fun p : SlabPoint k => (l - p.1, p.2)) ⁻¹' Function.support u.toFun := fun _ h => h
    have hpre : (l - t, y) ∈ tsupport u.toFun :=
      closure_minimal (hsub.trans (preimage_mono subset_closure))
        ((isClosed_tsupport u.toFun).preimage
          ((continuous_const.sub continuous_fst).prodMk continuous_snd)) hmem
    have hG := u.tsupport_subset hpre
    refine ⟨?_, ⟨by linarith [hG.2.1.2], by linarith [hG.2.1.1]⟩, trivial⟩
    simpa [reflectSlab] using hG.1

private lemma pdT_reflect {k : ℕ} (l : ℝ) {u : SlabPoint k → ℝ}
    (hu : Differentiable ℝ u) (p : SlabPoint k) :
    pdT (fun q : SlabPoint k => u (l - q.1, q.2)) p = -pdT u (l - p.1, p.2) := by
  let φ : SlabPoint k → SlabPoint k := fun q => (l - q.1, q.2)
  have hφ : HasFDerivAt φ
      ((0 - ContinuousLinearMap.fst ℝ ℝ (Euc k)).prod
        (ContinuousLinearMap.snd ℝ ℝ (Euc k))) p :=
    ((hasFDerivAt_const l p).sub (hasFDerivAt_fst (𝕜 := ℝ))).prodMk
      (hasFDerivAt_snd (𝕜 := ℝ))
  have hcomp := (hu (φ p)).hasFDerivAt.comp p hφ
  change fderiv ℝ (u ∘ φ) p (1, 0) = -fderiv ℝ u (φ p) (1, 0)
  rw [hcomp.fderiv]
  change (fderiv ℝ u (φ p)) ((0 - ContinuousLinearMap.fst ℝ ℝ (Euc k)) (1, 0),
    (ContinuousLinearMap.snd ℝ ℝ (Euc k)) (1, 0)) = -fderiv ℝ u (φ p) (1, 0)
  have hneg : ((0 - ContinuousLinearMap.fst ℝ ℝ (Euc k)) (1, 0),
      (ContinuousLinearMap.snd ℝ ℝ (Euc k)) (1, 0)) = -((1 : ℝ), (0 : Euc k)) := by
    simp
  rw [hneg, map_neg]

private lemma pdY_reflect {k : ℕ} (l : ℝ) (i : Fin k) {u : SlabPoint k → ℝ}
    (hu : Differentiable ℝ u) (p : SlabPoint k) :
    pdY i (fun q : SlabPoint k => u (l - q.1, q.2)) p = pdY i u (l - p.1, p.2) := by
  let φ : SlabPoint k → SlabPoint k := fun q => (l - q.1, q.2)
  have hφ : HasFDerivAt φ
      ((0 - ContinuousLinearMap.fst ℝ ℝ (Euc k)).prod
        (ContinuousLinearMap.snd ℝ ℝ (Euc k))) p :=
    ((hasFDerivAt_const l p).sub (hasFDerivAt_fst (𝕜 := ℝ))).prodMk
      (hasFDerivAt_snd (𝕜 := ℝ))
  have hcomp := (hu (φ p)).hasFDerivAt.comp p hφ
  change fderiv ℝ (u ∘ φ) p (0, EuclideanSpace.single i 1) =
    fderiv ℝ u (φ p) (0, EuclideanSpace.single i 1)
  rw [hcomp.fderiv]
  simp

private lemma integral_reflect_slab {k : ℕ} (l : ℝ) (g : SlabPoint k → ℝ) :
    ∫ p : SlabPoint k, g (l - p.1, p.2) = ∫ p : SlabPoint k, g p := by
  have hmp : MeasurePreserving (fun p : SlabPoint k => (l - p.1, p.2)) volume volume :=
    (Measure.measurePreserving_sub_left volume l).prod (MeasurePreserving.id volume)
  let e : SlabPoint k ≃ᵐ SlabPoint k :=
    (MeasurableEquiv.subLeft l).prodCongr (MeasurableEquiv.refl (Euc k))
  exact hmp.integral_comp' (f := e) g

/-- Vertical reflection preserves `slabForm E` on smooth compactly supported functions. -/
theorem slabForm_reflect {k : ℕ} (E l : ℝ) {u v : SlabPoint k → ℝ}
    (hu : Differentiable ℝ u) (hv : Differentiable ℝ v) :
    slabForm E (fun p => u (l - p.1, p.2)) (fun p => v (l - p.1, p.2)) = slabForm E u v := by
  simp only [slabForm, gradInner]
  let G : SlabPoint k → ℝ := fun q => pdT u q * pdT v q +
    (∑ i : Fin k, pdY i u q * pdY i v q) - E * (u q * v q)
  have heq : (fun p : SlabPoint k =>
      pdT (fun q => u (l - q.1, q.2)) p * pdT (fun q => v (l - q.1, q.2)) p +
        (∑ i : Fin k, pdY i (fun q => u (l - q.1, q.2)) p * pdY i (fun q => v (l - q.1, q.2)) p) -
        E * (u (l - p.1, p.2) * v (l - p.1, p.2))) =
      fun p : SlabPoint k => G (l - p.1, p.2) := by
    ext p
    simp only [G, pdT_reflect l hu p, pdT_reflect l hv p, pdY_reflect l _ hu p, pdY_reflect l _ hv p]
    ring
  rw [heq]
  exact integral_reflect_slab l G

/-! ## 3. Horizontal `L²(ℝ^k)` trace map on `H¹₀(G)` and trace norm bound `‖u(t)‖ ≤ √t ‖u‖` -/

/-- Horizontal trace of a smooth compactly supported function `u ∈ C_c^∞(G)` at height `t`,
embedded in `L²(ℝ^k)`. -/
def testTraceAt {k : ℕ} {l : ℝ} {O : Set (SlabPoint k)} (t : ℝ)
    (u : SlabTestFn k (slabInterior l O)) : L2Plane k :=
  have hcd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun y : Euc k => u.toFun (t, y)) :=
    u.contDiff.comp (contDiff_const.prodMk contDiff_id)
  have hcs : HasCompactSupport (fun y : Euc k => u.toFun (t, y)) := by
    have hsub : Function.support (fun y : Euc k => u.toFun (t, y)) ⊆
        Prod.snd '' tsupport u.toFun := fun y hy => ⟨(t, y), subset_tsupport u.toFun hy, rfl⟩
    exact HasCompactSupport.of_support_subset_isCompact
      (u.hasCompactSupport.image continuous_snd) hsub
  MemLp.toLp (fun y : Euc k => u.toFun (t, y)) (hcd.continuous.memLp_of_hasCompactSupport hcs)

/-- 1D trace estimate on `C_c^∞(G)`: for `t ∈ [0, l]`,
`‖u(t, ·)‖_{L²(ℝ^k)}² ≤ t * ∫_G (∂_t u)² ≤ t * ‖u‖_{H¹}²`. -/
theorem norm_testTraceAt_sq_le {k : ℕ} {l : ℝ} (hl : 0 < l) {O : Set (SlabPoint k)}
    {t : ℝ} (ht0 : 0 ≤ t) (htl : t ≤ l) (u : SlabTestFn k (slabInterior l O)) :
    ‖testTraceAt t u‖ ^ 2 ≤ t * ‖u‖ ^ 2 := by
  have hcd1 : ContDiff ℝ (1 : WithTop ℕ∞) u.toFun :=
    u.contDiff.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)
  have hcont_pdT : Continuous (pdT u.toFun) :=
    (hcd1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hcs_pdT : HasCompactSupport (pdT u.toFun) :=
    HasCompactSupport.comp_left (u.hasCompactSupport.fderiv ℝ)
      (g := fun L : SlabPoint k →L[ℝ] ℝ => L (1, 0)) rfl
  have hInt_dt : Integrable (fun p : SlabPoint k => (pdT u.toFun p) ^ 2) :=
    ((hcont_pdT.mul hcont_pdT).integrable_of_hasCompactSupport
      hcs_pdT.mul_right).congr (.of_forall fun p => by simp [Pi.mul_apply, sq])
  -- Pointwise in y: u(t, y)^2 = (∫_0^t ∂_s u(s, y) ds)^2 ≤ t * ∫_0^t (∂_s u(s, y))^2 ds ≤ t * ∫_ℝ (∂_s u(s, y))^2 ds
  have hpt : ∀ y : Euc k, (u.toFun (t, y)) ^ 2 ≤ t * ∫ s : ℝ, (pdT u.toFun (s, y)) ^ 2 := by
    intro y
    let uy : ℝ → ℝ := fun s => u.toFun (s, y)
    have huy0 : uy 0 = 0 := by
      by_contra hne
      have hmem : (0, y) ∈ slabInterior l O := u.tsupport_subset (subset_tsupport u.toFun hne)
      exact lt_irrefl 0 hmem.2.1.1
    have hdu : ∀ s, HasDerivAt uy (pdT u.toFun (s, y)) s := fun s => by
      have hd := (hcd1.differentiable one_ne_zero (s, y)).hasFDerivAt
      exact hd.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s y))
    have hcont_y : Continuous (fun s => pdT u.toFun (s, y)) :=
      hcont_pdT.comp (continuous_id.prodMk continuous_const)
    have hFTC : ∫ s in (0 : ℝ)..t, pdT u.toFun (s, y) = uy t := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hdu s)
        (hcont_y.intervalIntegrable 0 t)
      simpa [huy0] using h
    -- Cauchy-Schwarz on [0, t]: (∫_0^t f)^2 ≤ t * ∫_0^t f^2
    have hCS : (∫ s in (0 : ℝ)..t, pdT u.toFun (s, y)) ^ 2 ≤
        t * ∫ s in (0 : ℝ)..t, (pdT u.toFun (s, y)) ^ 2 := by
      by_cases ht_eq : t = 0
      · subst ht_eq; simp
      · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_eq)
        set m := (∫ s in (0 : ℝ)..t, pdT u.toFun (s, y)) / t
        have hnn : 0 ≤ ∫ s in (0 : ℝ)..t, (pdT u.toFun (s, y) - m) ^ 2 :=
          intervalIntegral.integral_nonneg ht0 fun _ _ => sq_nonneg _
        have hexp : ∫ s in (0 : ℝ)..t, (pdT u.toFun (s, y) - m) ^ 2 =
            (∫ s in (0 : ℝ)..t, (pdT u.toFun (s, y)) ^ 2) -
              2 * m * (∫ s in (0 : ℝ)..t, pdT u.toFun (s, y)) + m ^ 2 * t := by
          have hi1 : IntervalIntegrable (fun s => (pdT u.toFun (s, y)) ^ 2) volume 0 t :=
            (hcont_y.pow 2).intervalIntegrable 0 t
          have hi2 : IntervalIntegrable (fun s => 2 * m * pdT u.toFun (s, y)) volume 0 t :=
            (continuous_const.mul hcont_y).intervalIntegrable 0 t
          have hi3 : IntervalIntegrable (fun _ : ℝ => m ^ 2) volume 0 t :=
            continuous_const.intervalIntegrable 0 t
          have hrew : (fun s => (pdT u.toFun (s, y) - m) ^ 2) =
              fun s => (pdT u.toFun (s, y)) ^ 2 - 2 * m * pdT u.toFun (s, y) + m ^ 2 := by
            ext s; ring
          rw [hrew, intervalIntegral.integral_add (hi1.sub hi2) hi3,
            intervalIntegral.integral_sub hi1 hi2,
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
            sub_zero, smul_eq_mul, mul_comm t (m ^ 2)]
        have hsub : 0 ≤ (∫ s in (0 : ℝ)..t, (pdT u.toFun (s, y)) ^ 2) -
            (∫ s in (0 : ℝ)..t, pdT u.toFun (s, y)) ^ 2 / t := by
          have hsimp : -2 * m * (∫ s in (0 : ℝ)..t, pdT u.toFun (s, y)) + m ^ 2 * t =
              -((∫ s in (0 : ℝ)..t, pdT u.toFun (s, y)) ^ 2 / t) := by
            simp only [m]; field_simp [ht_pos.ne']; ring
          linarith [hnn, hexp, hsimp]
        have hmul := mul_le_mul_of_nonneg_left (sub_nonneg.mp hsub) ht_pos.le
        simpa [mul_div_cancel₀ _ ht_pos.ne'] using hmul
    have hle_full : ∫ s in (0 : ℝ)..t, (pdT u.toFun (s, y)) ^ 2 ≤
        ∫ s : ℝ, (pdT u.toFun (s, y)) ^ 2 := by
      rw [intervalIntegral.integral_of_le ht0]
      have hint_y : Integrable (fun s => (pdT u.toFun (s, y)) ^ 2) := by
        have hcs_y : HasCompactSupport (fun s => pdT u.toFun (s, y)) := by
          have hsub : Function.support (fun s => pdT u.toFun (s, y)) ⊆
              Prod.fst '' tsupport (pdT u.toFun) :=
            fun s hs => ⟨(s, y), subset_tsupport (pdT u.toFun) hs, rfl⟩
          exact HasCompactSupport.of_support_subset_isCompact
            (hcs_pdT.image continuous_fst) hsub
        exact ((hcont_y.mul hcont_y).integrable_of_hasCompactSupport
          hcs_y.mul_right).congr (.of_forall fun s => by simp [Pi.mul_apply, sq])
      exact setIntegral_le_integral hint_y (.of_forall fun _ => sq_nonneg _)
    calc (u.toFun (t, y)) ^ 2 = (∫ s in (0 : ℝ)..t, pdT u.toFun (s, y)) ^ 2 := by rw [hFTC]
      _ ≤ t * ∫ s in (0 : ℝ)..t, (pdT u.toFun (s, y)) ^ 2 := hCS
      _ ≤ t * ∫ s : ℝ, (pdT u.toFun (s, y)) ^ 2 := mul_le_mul_of_nonneg_left hle_full ht0
  -- Integrate hpt over y ∈ ℝ^k
  have hnorm_trace : ‖testTraceAt t u‖ ^ 2 = ∫ y : Euc k, (u.toFun (t, y)) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hcd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun y : Euc k => u.toFun (t, y)) :=
      u.contDiff.comp (contDiff_const.prodMk contDiff_id)
    have hcs : HasCompactSupport (fun y : Euc k => u.toFun (t, y)) := by
      have hsub : Function.support (fun y : Euc k => u.toFun (t, y)) ⊆
          Prod.snd '' tsupport u.toFun := fun y hy => ⟨(t, y), subset_tsupport u.toFun hy, rfl⟩
      exact HasCompactSupport.of_support_subset_isCompact
        (u.hasCompactSupport.image continuous_snd) hsub
    have hae := MemLp.coeFn_toLp (p := 2) (μ := (volume : Measure (Euc k)))
      (hcd.continuous.memLp_of_hasCompactSupport (μ := (volume : Measure (Euc k))) hcs)
    refine integral_congr_ae ?_
    filter_upwards [hae] with y hy
    simp only [testTraceAt, RCLike.inner_apply, conj_trivial, hy, sq]
  have hInt_slice : Integrable (fun y : Euc k => (u.toFun (t, y)) ^ 2) := by
    have hcd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun y : Euc k => u.toFun (t, y)) :=
      u.contDiff.comp (contDiff_const.prodMk contDiff_id)
    have hcs : HasCompactSupport (fun y : Euc k => u.toFun (t, y)) := by
      have hsub : Function.support (fun y : Euc k => u.toFun (t, y)) ⊆
          Prod.snd '' tsupport u.toFun := fun y hy => ⟨(t, y), subset_tsupport u.toFun hy, rfl⟩
      exact HasCompactSupport.of_support_subset_isCompact
        (u.hasCompactSupport.image continuous_snd) hsub
    exact ((hcd.continuous.mul hcd.continuous).integrable_of_hasCompactSupport
      hcs.mul_right).congr (.of_forall fun y => by simp [Pi.mul_apply, sq])
  have hdt_le_H1 : ∫ p : SlabPoint k, (pdT u.toFun p) ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    change ∫ p : SlabPoint k, (pdT u.toFun p) ^ 2 ≤ h1Inner u.toFun u.toFun
    simp only [h1Inner]
    have hInt_h1 : Integrable (fun p => gradInner u.toFun u.toFun p + u.toFun p * u.toFun p) := by
      have hInt_u : Integrable (fun p => u.toFun p * u.toFun p) :=
        (u.contDiff.continuous.mul u.contDiff.continuous).integrable_of_hasCompactSupport
          u.hasCompactSupport.mul_right
      have hInt_g : Integrable (fun p => gradInner u.toFun u.toFun p) := by
        have h1 : Integrable (fun p => pdT u.toFun p * pdT u.toFun p) :=
          (hcont_pdT.mul hcont_pdT).integrable_of_hasCompactSupport hcs_pdT.mul_right
        refine h1.add ?_
        have hsum : ∀ s : Finset (Fin k),
            Integrable (fun p => ∑ i ∈ s, pdY i u.toFun p * pdY i u.toFun p) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
            have hc : Continuous (pdY a u.toFun) :=
              (hcd1.continuous_fderiv one_ne_zero).clm_apply continuous_const
            have hcs' : HasCompactSupport (pdY a u.toFun) :=
              HasCompactSupport.comp_left (u.hasCompactSupport.fderiv ℝ)
                (g := fun L : SlabPoint k →L[ℝ] ℝ => L (0, EuclideanSpace.single a 1)) rfl
            have ht' : Integrable (fun p => pdY a u.toFun p * pdY a u.toFun p) :=
              (hc.mul hc).integrable_of_hasCompactSupport hcs'.mul_right
            exact (ht'.add ih).congr (.of_forall fun p => by simp [Finset.sum_insert ha])
        exact hsum Finset.univ
      exact hInt_g.add hInt_u
    refine integral_mono hInt_dt hInt_h1 fun p => ?_
    simp only [gradInner, sq]
    have h1 : 0 ≤ ∑ i : Fin k, pdY i u.toFun p * pdY i u.toFun p :=
      Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have h2 : 0 ≤ u.toFun p * u.toFun p := mul_self_nonneg _
    linarith
  rw [hnorm_trace]
  calc ∫ y : Euc k, (u.toFun (t, y)) ^ 2
      ≤ ∫ y : Euc k, t * ∫ s : ℝ, (pdT u.toFun (s, y)) ^ 2 :=
        integral_mono hInt_slice (hInt_dt.integral_prod_right.const_mul t) hpt
    _ = t * ∫ y : Euc k, ∫ s : ℝ, (pdT u.toFun (s, y)) ^ 2 := integral_const_mul _ _
    _ = t * ∫ p : SlabPoint k, (pdT u.toFun p) ^ 2 := by
        congr 1; exact (MeasureTheory.integral_prod_symm _ hInt_dt).symm
    _ ≤ t * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_left hdt_le_H1 ht0

/-- Continuous horizontal trace on test functions `C_c^∞(G) →L[ℝ] L²(ℝ^k)` at height `t ∈ [0, l]`. -/
def testTraceCLM {k : ℕ} {l : ℝ} (hl : 0 < l) (O : Set (SlabPoint k))
    {t : ℝ} (ht0 : 0 ≤ t) (htl : t ≤ l) :
    SlabTestFn k (slabInterior l O) →L[ℝ] L2Plane k :=
  LinearMap.mkContinuous
    { toFun := testTraceAt t
      map_add' := fun u v => by
        apply Lp.ext
        have hu := MemLp.coeFn_toLp (f := fun y : Euc k => u.toFun (t, y)) (p := 2) (μ := volume)
          ((u.contDiff.comp (contDiff_const.prodMk contDiff_id)).continuous.memLp_of_hasCompactSupport
            (HasCompactSupport.of_support_subset_isCompact (u.hasCompactSupport.image continuous_snd)
              fun y hy => ⟨(t, y), subset_tsupport u.toFun hy, rfl⟩))
        have hv := MemLp.coeFn_toLp (f := fun y : Euc k => v.toFun (t, y)) (p := 2) (μ := volume)
          ((v.contDiff.comp (contDiff_const.prodMk contDiff_id)).continuous.memLp_of_hasCompactSupport
            (HasCompactSupport.of_support_subset_isCompact (v.hasCompactSupport.image continuous_snd)
              fun y hy => ⟨(t, y), subset_tsupport v.toFun hy, rfl⟩))
        have huv := MemLp.coeFn_toLp (f := fun y : Euc k => (u + v).toFun (t, y)) (p := 2) (μ := volume)
          (((u + v).contDiff.comp (contDiff_const.prodMk contDiff_id)).continuous.memLp_of_hasCompactSupport
            (HasCompactSupport.of_support_subset_isCompact ((u + v).hasCompactSupport.image continuous_snd)
              fun y hy => ⟨(t, y), subset_tsupport (u + v).toFun hy, rfl⟩))
        filter_upwards [huv, Lp.coeFn_add (testTraceAt t u) (testTraceAt t v), hu, hv] with y h1 h2 h3 h4
        rw [h2, Pi.add_apply]
        simp only [testTraceAt] at h1 h3 h4 ⊢
        rw [h1, h3, h4]; rfl
      map_smul' := fun c u => by
        apply Lp.ext
        have hu := MemLp.coeFn_toLp (f := fun y : Euc k => u.toFun (t, y)) (p := 2) (μ := volume)
          ((u.contDiff.comp (contDiff_const.prodMk contDiff_id)).continuous.memLp_of_hasCompactSupport
            (HasCompactSupport.of_support_subset_isCompact (u.hasCompactSupport.image continuous_snd)
              fun y hy => ⟨(t, y), subset_tsupport u.toFun hy, rfl⟩))
        have hcu := MemLp.coeFn_toLp (f := fun y : Euc k => (c • u).toFun (t, y)) (p := 2) (μ := volume)
          (((c • u).contDiff.comp (contDiff_const.prodMk contDiff_id)).continuous.memLp_of_hasCompactSupport
            (HasCompactSupport.of_support_subset_isCompact ((c • u).hasCompactSupport.image continuous_snd)
              fun y hy => ⟨(t, y), subset_tsupport (c • u).toFun hy, rfl⟩))
        filter_upwards [hcu, Lp.coeFn_smul c (testTraceAt t u), hu] with y h1 h2 h3
        rw [RingHom.id_apply, h2, Pi.smul_apply]
        simp only [testTraceAt] at h1 h3 ⊢
        rw [h1, h3]; rfl }
    (Real.sqrt t)
    (fun u => by
      change ‖testTraceAt t u‖ ≤ Real.sqrt t * ‖u‖
      have hsq := norm_testTraceAt_sq_le hl ht0 htl u
      have h1 : ‖testTraceAt t u‖ ^ 2 ≤ (Real.sqrt t * ‖u‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt ht0]; exact hsq
      have hnn1 : 0 ≤ ‖testTraceAt t u‖ := norm_nonneg _
      have hnn2 : 0 ≤ Real.sqrt t * ‖u‖ := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
      nlinarith)

/-- Continuous horizontal trace operator `traceAtCLM : H¹₀(G) →L[ℝ] L²(ℝ^k)` at height `t ∈ [0, l]`,
with operator norm at most `√t`. -/
def traceAtCLM {k : ℕ} {l : ℝ} (hl : 0 < l) (O : Set (SlabPoint k))
    {t : ℝ} (ht0 : 0 ≤ t) (htl : t ≤ l) : H10Space k l O →L[ℝ] L2Plane k :=
  extendToCompletion (testTraceCLM hl O ht0 htl)

/-- For every `u ∈ H¹₀(G)` and `t ∈ [0, l]`, its horizontal trace at height `t` vanishes a.e.
outside the actual section `S_t = sectionAt O t`. -/
theorem traceAtCLM_mem_sectionAt {k : ℕ} {l : ℝ} (hl : 0 < l) (O : Set (SlabPoint k))
    {t : ℝ} (ht0 : 0 ≤ t) (htl : t ≤ l) (u : H10Space k l O) :
    traceAtCLM hl O ht0 htl u ∈ L2SectionSubmodule k (sectionAt O t) := by
  induction u using UniformSpace.Completion.induction_on with
  | hp =>
    exact (isClosed_L2SectionSubmodule k (sectionAt O t)).preimage
      (traceAtCLM hl O ht0 htl).continuous
  | ih w =>
    change UniformSpace.Completion.extension (testTraceCLM hl O ht0 htl) (w : H10Space k l O) ∈ _
    rw [UniformSpace.Completion.extension_coe (testTraceCLM hl O ht0 htl).uniformContinuous]
    show ∀ᵐ y ∂volume, y ∉ sectionAt O t → (testTraceAt t w : Euc k → ℝ) y = 0
    have hae := MemLp.coeFn_toLp (f := fun y : Euc k => w.toFun (t, y)) (p := 2) (μ := volume)
      ((w.contDiff.comp (contDiff_const.prodMk contDiff_id)).continuous.memLp_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (w.hasCompactSupport.image continuous_snd)
          fun y hy => ⟨(t, y), subset_tsupport w.toFun hy, rfl⟩))
    filter_upwards [hae] with y hy hyS
    simp only [testTraceAt] at hy ⊢
    rw [hy]
    by_contra hne
    exact hyS (w.tsupport_subset (subset_tsupport w.toFun hne)).1

end SlabTransmission.SobolevTrace
end
