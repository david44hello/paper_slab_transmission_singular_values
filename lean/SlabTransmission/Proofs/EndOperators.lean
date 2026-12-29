-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SlabTransmission.Defs.Statements
public import SlabTransmission.Proofs.BoxPairing
public import SlabTransmission.Proofs.BoxFreeLimit
public import SlabTransmission.Proofs.SingularValuesFinDim
public import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

@[expose] public section

open MeasureTheory Set Filter Topology Real Classical
open scoped ENNReal ContDiff RealInnerProductSpace Convolution

noncomputable section

namespace SlabTransmission.EndOperators

open SlabTransmission.EndComparison SlabTransmission.EndPositivity
open SlabTransmission.FreeSlab SlabTransmission.BoxEigenbasis
open SlabTransmission.BoxPairing SlabTransmission.BoxFreeLimit
open SlabTransmission.SingularValuesFinDim

private lemma integrable_finset_sum_e {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact (h1.add h2).congr (.of_forall fun x => by simp [Finset.sum_insert ha])

private lemma integral_finset_sum_e {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := integrable_finset_sum_e s (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [heq, integral_add h1 h2, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha]

private lemma tendsto_finset_sum_e {α ι : Type*} {l : Filter α}
    (s : Finset ι) {f : ι → α → ℝ} {g : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, g i)) := by
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    simpa [Finset.sum_insert ha] using h1.add h2

private lemma contDiffBump_eq_zero_of_notMem_ball {k : ℕ} {c : Euc k}
    (φ : ContDiffBump c) {x : Euc k} (hx : x ∉ Metric.ball c φ.rOut) : φ x = 0 := by
  by_contra hne
  exact hx (φ.support_eq ▸ Function.mem_support.mpr hne)

private lemma continuous_finset_sum_e {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    convert h1.add h2 using 1; ext x; simp [Finset.sum_insert ha]

private lemma clm_finset_sum_apply {E F ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : Finset ι) (f : ι → E →L[ℝ] F) (x : E) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; rfl
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change f a x + (∑ i ∈ s, f i) x = f a x + ∑ i ∈ s, f i x
    rw [ih]

private lemma memLp_prod_mul {k : ℕ} {f g : Euc k → ℝ}
    (hf : MemLp f 2 (volume : Measure (Euc k)))
    (hg : MemLp g 2 (volume : Measure (Euc k))) :
    MemLp (fun p : Euc k × Euc k => f p.1 * g p.2) 2 (volume : Measure (Euc k × Euc k)) := by
  rw [Measure.volume_eq_prod]
  have hm : AEStronglyMeasurable (fun p : Euc k × Euc k => f p.1 * g p.2)
      ((volume : Measure (Euc k)).prod (volume : Measure (Euc k))) :=
    hf.aestronglyMeasurable.comp_fst.mul hg.aestronglyMeasurable.comp_snd
  rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num),
    eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) hm]
  simp only [ENNReal.toReal_ofNat]
  rw [lintegral_prod _ (hm.enorm.pow_const _)]
  have hfg_lt : ∫⁻ y : Euc k, ‖f y‖ₑ ^ (2 : ℝ) < ⊤ := by
    have h1 := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) hf.aestronglyMeasurable).mp
      ((memLp_iff_eLpNorm_of_ne_zero (by norm_num)).mp hf)
    simpa only [ENNReal.toReal_ofNat] using h1
  have hgg_lt : ∫⁻ y' : Euc k, ‖g y'‖ₑ ^ (2 : ℝ) < ⊤ := by
    have h1 := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) hg.aestronglyMeasurable).mp
      ((memLp_iff_eLpNorm_of_ne_zero (by norm_num)).mp hg)
    simpa only [ENNReal.toReal_ofNat] using h1
  have hrew : ∀ y : Euc k,
      ∫⁻ y' : Euc k, ‖f y * g y'‖ₑ ^ (2 : ℝ) =
        ‖f y‖ₑ ^ (2 : ℝ) * ∫⁻ y' : Euc k, ‖g y'‖ₑ ^ (2 : ℝ) := fun y => by
    rw [← lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg (by norm_num) enorm_ne_top).ne]
    refine lintegral_congr fun y' => ?_
    rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  simp_rw [hrew]
  rw [lintegral_mul_const' _ _ hgg_lt.ne]
  exact ENNReal.mul_lt_top hfg_lt hgg_lt

private def extendLinFromDenseSubmodule {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (sub : Submodule ℝ E) (f : sub →ₗ[ℝ] F) : E →L[ℝ] F :=
  f.extendOfNorm sub.subtype

private lemma extendLinFromDenseSubmodule_coe {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (sub : Submodule ℝ E) (hdense : DenseRange (sub.subtype : sub → E))
    (f : sub →ₗ[ℝ] F) (C : ℝ) (hC : ∀ x : sub, ‖f x‖ ≤ C * ‖x‖) (a : sub) :
    extendLinFromDenseSubmodule sub f (a : E) = f a :=
  f.extendOfNorm_eq hdense ⟨C, hC⟩ a

private def extendCLMFromDenseSubmodule {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (sub : Submodule ℝ E) (f : sub →L[ℝ] F) : E →L[ℝ] F :=
  f.toLinearMap.extendOfNorm sub.subtype

private lemma extendCLMFromDenseSubmodule_coe {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (sub : Submodule ℝ E) (hdense : DenseRange (sub.subtype : sub → E))
    (f : sub →L[ℝ] F) (a : sub) :
    extendCLMFromDenseSubmodule sub f (a : E) = f a :=
  f.toLinearMap.extendOfNorm_eq hdense ⟨‖f‖, fun x => f.le_opNorm x⟩ a

private lemma extendCLMFromDenseSubmodule_norm_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (sub : Submodule ℝ E) (hdense : DenseRange (sub.subtype : sub → E))
    (f : sub →L[ℝ] F) :
    ‖extendCLMFromDenseSubmodule sub f‖ ≤ ‖f‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg f) fun x => ?_
  refine (isClosed_le (continuous_norm.comp (extendCLMFromDenseSubmodule sub f).continuous)
    (continuous_const.mul continuous_norm)).closure_subset_iff.mpr ?_
    (by rw [hdense.closure_eq]; trivial)
  rintro _ ⟨a, rfl⟩
  change ‖extendCLMFromDenseSubmodule sub f (a : E)‖ ≤ ‖f‖ * ‖(a : E)‖
  rw [extendCLMFromDenseSubmodule_coe sub hdense f a]
  exact f.le_opNorm a

/-! ## 1. Smooth cutoffs and density of `TestFnPlane k S` in `L2Section k S` -/

/-- Auxiliary `L²` inner product equals Bochner integral of pointwise product. -/
lemma inner_L2Section_eq {k : ℕ} {S : Set (Euc k)} (f g : L2Section k S) :
    ⟪f, g⟫ = ∫ y : Euc k, (f : Euc k → ℝ) y * (g : Euc k → ℝ) y := by
  change ⟪(f : L2Plane k), (g : L2Plane k)⟫ = _
  rw [L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp [RCLike.inner_apply, mul_comm]

lemma toL2Section_coeFn {k : ℕ} {S : Set (Euc k)} (f : TestFnPlane k S) :
    ((toL2Section f : L2Section k S) : Euc k → ℝ) =ᵐ[volume] f.toFun :=
  MemLp.coeFn_toLp (f.contDiff.continuous.memLp_of_hasCompactSupport f.hasCompactSupport)

lemma norm_sq_toL2Section {k : ℕ} {S : Set (Euc k)} (f : TestFnPlane k S) :
    ‖toL2Section f‖ ^ 2 = ∫ y : Euc k, (f.toFun y) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_L2Section_eq]
  refine integral_congr_ae ?_
  filter_upwards [toL2Section_coeFn f] with y hy
  rw [hy, sq]

/-- Existence of a positive thickening radius `r > 0` keeping compact `K` inside open `S`. -/
lemma exists_cthickening_subset_of_isCompact_isOpen {k : ℕ} {K S : Set (Euc k)}
    (hK : IsCompact K) (hS : IsOpen S) (hKS : K ⊆ S) :
    ∃ r > 0, Metric.cthickening (3 * r) K ⊆ S := by
  by_cases hSc : Sᶜ.Nonempty
  · by_cases hKne : K.Nonempty
    · obtain ⟨x, hxK, hxmin⟩ := hK.exists_isMinOn hKne
        (Metric.continuous_infDist_pt Sᶜ).continuousOn
      have hxS : x ∈ S := hKS hxK
      have hpos : 0 < Metric.infDist x Sᶜ :=
        (hS.isClosed_compl.notMem_iff_infDist_pos hSc).mp (fun h => h hxS)
      refine ⟨Metric.infDist x Sᶜ / 4, by positivity, fun y hy => ?_⟩
      by_contra hySc
      have hle : Metric.infDist y K ≤ 3 * (Metric.infDist x Sᶜ / 4) := by
        have hed := Metric.mem_cthickening_iff.mp hy
        have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hed
        rw [ENNReal.toReal_ofReal (by positivity)] at h1
        exact h1
      obtain ⟨z, hzK, hzdist⟩ := hK.exists_infDist_eq_dist hKne y
      have hxz : Metric.infDist x Sᶜ ≤ Metric.infDist z Sᶜ := hxmin hzK
      have hzy : Metric.infDist z Sᶜ ≤ dist z y := Metric.infDist_le_dist_of_mem hySc
      rw [dist_comm, ← hzdist] at hzy
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hKne
      subst hKne
      exact ⟨1, one_pos, by simp⟩
  · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hSc
    subst hSc
    exact ⟨1, one_pos, Set.subset_univ _⟩

/-- For any compact `K ⊆ S` with `S ⊆ ℝ^k` open, there exists `χ ∈ TestFnPlane k S`
with `0 ≤ χ ≤ 1` everywhere and `χ = 1` on `K`. -/
lemma exists_smooth_cutoff_on_compact {k : ℕ} {K S : Set (Euc k)}
    (hK : IsCompact K) (hS : IsOpen S) (hKS : K ⊆ S) :
    ∃ χ : TestFnPlane k S, (∀ y, 0 ≤ χ.toFun y ∧ χ.toFun y ≤ 1) ∧ ∀ y ∈ K, χ.toFun y = 1 := by
  by_cases hKne : K.Nonempty
  · obtain ⟨r, hr_pos, hthick⟩ := exists_cthickening_subset_of_isCompact_isOpen hK hS hKS
    let φ : ContDiffBump (0 : Euc k) := ⟨r / 2, r, by positivity, by linarith⟩
    let E : Set (Euc k) := Metric.cthickening (2 * r) K
    have hE_cpt : IsCompact E := hK.cthickening
    let ψ : Euc k → ℝ := E.indicator (fun _ => (1 : ℝ))
    have hψ_meas : StronglyMeasurable ψ :=
      stronglyMeasurable_const.indicator hE_cpt.isClosed.measurableSet
    have hψ_int : Integrable ψ :=
      (integrableOn_const hE_cpt.measure_lt_top.ne).integrable_indicator hE_cpt.isClosed.measurableSet
    let χf : Euc k → ℝ := (φ.normed (volume : Measure (Euc k))) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] ψ
    have hχ_cd : ContDiff ℝ (∞ : WithTop ℕ∞) χf :=
      φ.hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℝ)
        φ.contDiff_normed hψ_int.locallyIntegrable
    have hφ_nn : ∀ z : Euc k, 0 ≤ φ.normed volume z := fun z => by
      rw [ContDiffBump.normed_def]; exact div_nonneg φ.nonneg (integral_nonneg fun _ => φ.nonneg)
    have hφ_int1 : ∫ z : Euc k, φ.normed volume z = 1 := φ.integral_normed (μ := (volume : Measure (Euc k)))
    have hχ_eq : ∀ y : Euc k, χf y = ∫ z : Euc k, φ.normed volume z * ψ (y - z) := fun y => rfl
    have hχ_bounds : ∀ y : Euc k, 0 ≤ χf y ∧ χf y ≤ 1 := by
      intro y
      rw [hχ_eq y]
      have hint_prod : Integrable (fun z : Euc k => φ.normed volume z * ψ (y - z)) := by
        refine ((φ.continuous_normed (μ := volume)).integrable_of_hasCompactSupport
          (φ.hasCompactSupport_normed (μ := volume))).mono'
          ((φ.continuous_normed (μ := volume)).aestronglyMeasurable.mul
            (hψ_meas.aestronglyMeasurable.comp_quasiMeasurePreserving
              (Measure.measurePreserving_sub_left volume y).quasiMeasurePreserving)) ?_
        refine Eventually.of_forall fun z => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ_nn z)]
        have hψ1 : |ψ (y - z)| ≤ 1 := by
          dsimp [ψ]; by_cases h : y - z ∈ E <;> simp [h]
        exact mul_le_of_le_one_right (hφ_nn z) hψ1
      constructor
      · refine integral_nonneg fun z => mul_nonneg (hφ_nn z) ?_
        dsimp [ψ]; by_cases h : y - z ∈ E <;> simp [h]
      · calc ∫ z : Euc k, φ.normed volume z * ψ (y - z)
            ≤ ∫ z : Euc k, φ.normed volume z := by
              refine integral_mono hint_prod
                ((φ.continuous_normed (μ := volume)).integrable_of_hasCompactSupport
                  (φ.hasCompactSupport_normed (μ := volume))) fun z => ?_
              have hψ1 : ψ (y - z) ≤ 1 := by
                dsimp [ψ]; by_cases h : y - z ∈ E <;> simp [h]
              exact mul_le_of_le_one_right (hφ_nn z) hψ1
          _ = 1 := hφ_int1
    have hχ_one : ∀ y ∈ K, χf y = 1 := by
      intro y hyK
      rw [hχ_eq y, ← hφ_int1]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      by_cases hz : ‖z‖ < r
      · have hyz : y - z ∈ E := by
          rw [Metric.mem_cthickening_iff]
          have h1 : Metric.infDist (y - z) K ≤ 2 * r := by
            calc Metric.infDist (y - z) K ≤ dist (y - z) y := Metric.infDist_le_dist_of_mem hyK
              _ = ‖z‖ := by rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
              _ ≤ 2 * r := by linarith
          calc Metric.infEDist (y - z) K ≤ ENNReal.ofReal (Metric.infDist (y - z) K) := by
                rw [Metric.infDist, ENNReal.ofReal_toReal (Metric.infEDist_ne_top hKne)]
            _ ≤ ENNReal.ofReal (2 * r) := ENNReal.ofReal_le_ofReal h1
        simp [ψ, hyz]
      · push Not at hz
        have hnot : z ∉ Metric.ball (0 : Euc k) r := by
          simpa [Metric.mem_ball, dist_zero_right] using hz
        have hφ0 : φ.normed volume z = 0 := by
          rw [ContDiffBump.normed_def, contDiffBump_eq_zero_of_notMem_ball φ hnot, zero_div]
        simp [hφ0]
    have hχ_supp : Function.support χf ⊆ Metric.cthickening (3 * r) K := by
      intro y hy
      by_contra hnot
      have h0 : χf y = 0 := by
        rw [hχ_eq y]
        refine integral_eq_zero_of_ae (Eventually.of_forall fun z => ?_)
        by_cases hz : ‖z‖ < r
        · have hyz_not : y - z ∉ E := by
            intro hyz
            have h1 : Metric.infDist (y - z) K ≤ 2 * r := by
              have hed := Metric.mem_cthickening_iff.mp hyz
              have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hed
              rw [ENNReal.toReal_ofReal (by positivity)] at h'
              exact h'
            have h2 : Metric.infDist y K ≤ Metric.infDist (y - z) K + dist y (y - z) :=
              Metric.infDist_le_infDist_add_dist
            have h3 : dist y (y - z) = ‖z‖ := by rw [dist_eq_norm, sub_sub_cancel]
            have hmem : y ∈ Metric.cthickening (3 * r) K := by
              rw [Metric.mem_cthickening_iff]
              calc Metric.infEDist y K ≤ ENNReal.ofReal (Metric.infDist y K) := by
                    dsimp only [Metric.infDist]; rw [ENNReal.ofReal_toReal (Metric.infEDist_ne_top hKne)]
                _ ≤ ENNReal.ofReal (3 * r) := ENNReal.ofReal_le_ofReal (by linarith)
            exact hnot hmem
          simp [ψ, hyz_not]
        · push Not at hz
          have hnb : z ∉ Metric.ball (0 : Euc k) r := by
            simpa [Metric.mem_ball, dist_zero_right] using hz
          have hφ0 : φ.normed volume z = 0 := by
            rw [ContDiffBump.normed_def, contDiffBump_eq_zero_of_notMem_ball φ hnb, zero_div]
          simp [hφ0]
      exact hy h0
    have htsupp : tsupport χf ⊆ Metric.cthickening (3 * r) K :=
      closure_minimal hχ_supp Metric.isClosed_cthickening
    have hcs : HasCompactSupport χf :=
      HasCompactSupport.of_support_subset_isCompact hK.cthickening hχ_supp
    exact ⟨⟨χf, hχ_cd, hcs, htsupp.trans hthick⟩, hχ_bounds, hχ_one⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    subst hKne
    exact ⟨⟨0, contDiff_const, HasCompactSupport.zero, by simp⟩,
      fun _ => ⟨le_rfl, zero_le_one⟩, fun _ h => h.elim⟩

/-- Smooth mollification of a continuous compactly supported function `f` with `tsupport f ⊆ S`
gives a `TestFnPlane k S` arbitrarily close in `L²(ℝ^k)` (preserving nonnegativity). -/
lemma exists_testFnPlane_close_of_continuous {k : ℕ} {S : Set (Euc k)} (hS : IsOpen S)
    {f : Euc k → ℝ} (hf_cont : Continuous f) (hf_cs : HasCompactSupport f)
    (hf_sub : tsupport f ⊆ S) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : TestFnPlane k S,
      (∀ y, 0 ≤ f y → (∀ z, 0 ≤ f z) → 0 ≤ g.toFun y) ∧
      ((∀ z, 0 ≤ f z) → ∀ y, 0 ≤ g.toFun y) ∧
      ‖toL2Section g - ⟨MemLp.toLp f (hf_cont.memLp_of_hasCompactSupport hf_cs), by
        show ∀ᵐ y ∂volume, y ∉ S →
          (MemLp.toLp f (hf_cont.memLp_of_hasCompactSupport hf_cs) : Euc k → ℝ) y = 0
        filter_upwards [MemLp.coeFn_toLp (hf_cont.memLp_of_hasCompactSupport hf_cs)] with y hy hyS
        rw [hy]; by_contra hne; exact hyS (hf_sub (subset_tsupport f hne))⟩‖ < ε := by
  obtain ⟨r₀, hr₀_pos, hthick⟩ :=
    exists_cthickening_subset_of_isCompact_isOpen hf_cs hS hf_sub
  set K₁ : Set (Euc k) := Metric.cthickening (3 * r₀) (tsupport f)
  have hK₁_cpt : IsCompact K₁ := hf_cs.cthickening
  set V : ℝ := (volume K₁).toReal + 1
  have hV_pos : 0 < V := by positivity
  set η : ℝ := ε / (2 * Real.sqrt V)
  have hη_pos : 0 < η := by positivity
  have hf_uc : UniformContinuous f := hf_cs.uniformContinuous_of_continuous hf_cont
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformContinuous_iff.mp hf_uc η hη_pos
  set δ : ℝ := min r₀ δ₀
  have hδ_pos : 0 < δ := lt_min hr₀_pos hδ₀_pos
  let φ : ContDiffBump (0 : Euc k) := ⟨δ / 2, δ, by positivity, by linarith⟩
  let gfun : Euc k → ℝ := (φ.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f
  have hg_cd : ContDiff ℝ (∞ : WithTop ℕ∞) gfun :=
    φ.hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      φ.contDiff_normed hf_cont.locallyIntegrable
  have hg_dist : ∀ y : Euc k, |gfun y - f y| ≤ η := by
    intro y
    have h := φ.dist_normed_convolution_le (μ := (volume : Measure (Euc k)))
      hf_cont.aestronglyMeasurable (x₀ := y) (ε := η) fun z hz => by
      have hz' : dist z y < δ₀ := lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_right _ _)
      exact (hδ₀ hz').le
    simpa [gfun, Real.dist_eq] using h
  have hg_supp : Function.support gfun ⊆ K₁ := by
    intro y hy
    by_contra hnot
    have h0 : gfun y = 0 := by
      change ∫ z : Euc k, φ.normed volume z * f (y - z) = 0
      refine integral_eq_zero_of_ae (Eventually.of_forall fun z => ?_)
      by_cases hz : ‖z‖ < δ
      · have hyz_not : y - z ∉ tsupport f := by
          intro hyz
          have h1 : Metric.infDist y (tsupport f) ≤ dist y (y - z) :=
            Metric.infDist_le_dist_of_mem hyz
          have h2 : dist y (y - z) = ‖z‖ := by rw [dist_eq_norm, sub_sub_cancel]
          have hmem : y ∈ K₁ := by
            rw [Metric.mem_cthickening_iff]
            have : δ ≤ r₀ := min_le_left _ _
            calc Metric.infEDist y (tsupport f) ≤ ENNReal.ofReal (Metric.infDist y (tsupport f)) := by
                  rw [Metric.infDist, ENNReal.ofReal_toReal (Metric.infEDist_ne_top ⟨y - z, hyz⟩)]
              _ ≤ ENNReal.ofReal (3 * r₀) := ENNReal.ofReal_le_ofReal (by linarith)
          exact hnot hmem
        have hf0 : f (y - z) = 0 := image_eq_zero_of_notMem_tsupport hyz_not
        simp [hf0]
      · push Not at hz
        have hnb : z ∉ Metric.ball (0 : Euc k) δ := by
          simpa [Metric.mem_ball, dist_zero_right] using hz
        have hφ0 : φ.normed volume z = 0 := by
          rw [ContDiffBump.normed_def, contDiffBump_eq_zero_of_notMem_ball φ hnb, zero_div]
        simp [hφ0]
    exact hy h0
  have hg_tsupp : tsupport gfun ⊆ K₁ := closure_minimal hg_supp Metric.isClosed_cthickening
  have hg_cs : HasCompactSupport gfun :=
    HasCompactSupport.of_support_subset_isCompact hK₁_cpt hg_supp
  let g : TestFnPlane k S := ⟨gfun, hg_cd, hg_cs, hg_tsupp.trans hthick⟩
  have hg_nn : (∀ z, 0 ≤ f z) → ∀ y, 0 ≤ g.toFun y := by
    intro hfnn y
    change 0 ≤ ∫ z : Euc k, φ.normed volume z * f (y - z)
    exact integral_nonneg fun z => mul_nonneg (φ.nonneg_normed z) (hfnn _)
  refine ⟨g, fun y _ h => hg_nn h y, hg_nn, ?_⟩
  let fL2 : L2Section k S := ⟨MemLp.toLp f (hf_cont.memLp_of_hasCompactSupport hf_cs), by
    show ∀ᵐ y ∂volume, y ∉ S →
      (MemLp.toLp f (hf_cont.memLp_of_hasCompactSupport hf_cs) : Euc k → ℝ) y = 0
    filter_upwards [MemLp.coeFn_toLp (hf_cont.memLp_of_hasCompactSupport hf_cs)] with y hy hyS
    rw [hy]; by_contra hne; exact hyS (hf_sub (subset_tsupport f hne))⟩
  have hsq : ‖toL2Section g - fL2‖ ^ 2 ≤ η ^ 2 * (volume K₁).toReal := by
    rw [← real_inner_self_eq_norm_sq, inner_L2Section_eq]
    have hae : (fun y : Euc k => ((toL2Section g - fL2 : L2Section k S) : Euc k → ℝ) y *
        ((toL2Section g - fL2 : L2Section k S) : Euc k → ℝ) y) =ᵐ[volume]
        fun y => (gfun y - f y) ^ 2 := by
      filter_upwards [Lp.coeFn_sub (toL2Section g : L2Plane k) (fL2 : L2Plane k),
        toL2Section_coeFn g, MemLp.coeFn_toLp (hf_cont.memLp_of_hasCompactSupport hf_cs)]
        with y hsub hg' hf'
      change ((toL2Section g : L2Plane k) - (fL2 : L2Plane k)) y *
        ((toL2Section g : L2Plane k) - (fL2 : L2Plane k)) y = _
      rw [hsub, Pi.sub_apply, hg', hf', sq]
    rw [integral_congr_ae hae]
    have hdom_int : Integrable (K₁.indicator fun _ : Euc k => η ^ 2) :=
      (integrableOn_const hK₁_cpt.measure_lt_top.ne).integrable_indicator
        hK₁_cpt.isClosed.measurableSet
    have hdiff_int : Integrable (fun y : Euc k => (gfun y - f y) ^ 2) :=
      ((hg_cd.continuous.sub hf_cont).pow 2).integrable_of_hasCompactSupport
        (by simpa [sq] using (hg_cs.sub hf_cs).mul_right)
    calc ∫ y : Euc k, (gfun y - f y) ^ 2
        ≤ ∫ y : Euc k, K₁.indicator (fun _ => η ^ 2) y := by
          refine integral_mono hdiff_int hdom_int fun y => ?_
          by_cases hy : y ∈ K₁
          · rw [Set.indicator_of_mem hy, ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hg_dist y) 2
          · rw [Set.indicator_of_notMem hy]
            have hg0 : gfun y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hy (hg_tsupp h))
            have hf0 : f y = 0 := by
              by_contra hne
              exact hy (Metric.self_subset_cthickening _ (subset_tsupport f hne))
            simp [hg0, hf0]
      _ = (volume K₁).toReal * η ^ 2 := by
          rw [integral_indicator_const _ hK₁_cpt.isClosed.measurableSet, smul_eq_mul, Measure.real]
      _ = η ^ 2 * (volume K₁).toReal := mul_comm _ _
  have hlt : η ^ 2 * (volume K₁).toReal < ε ^ 2 := by
    have hvol_lt : (volume K₁).toReal < V := by dsimp [V]; linarith
    have hη_sq : η ^ 2 * V = ε ^ 2 / 4 := by
      dsimp [η]; rw [div_pow, mul_pow, Real.sq_sqrt hV_pos.le]; field_simp [hV_pos.ne']; ring
    have h1 : η ^ 2 * (volume K₁).toReal ≤ η ^ 2 * V :=
      mul_le_mul_of_nonneg_left hvol_lt.le (sq_nonneg _)
    nlinarith
  nlinarith [norm_nonneg (toL2Section g - fL2)]

/-- Density of `TestFnPlane k S` in `L2Section k S` for any open `S ⊆ ℝ^k`
(with preservation of nonnegativity). -/
theorem exists_testFnPlane_approx {k : ℕ} {S : Set (Euc k)} (hS : IsOpen S)
    (h : L2Section k S) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : TestFnPlane k S,
      ((0 ≤ᵐ[volume] (h : Euc k → ℝ)) → ∀ y, 0 ≤ g.toFun y) ∧
      ‖toL2Section g - h‖ < ε := by
  -- Step 1: Compact exhaustion K_n = {y ∈ S | ‖y‖ ≤ n ∧ infDist y Sᶜ ≥ 1 / (n + 1)} (if Sᶜ nonempty)
  let K : ℕ → Set (Euc k) := fun n =>
    Metric.closedBall (0 : Euc k) (n : ℝ) ∩
      (if Sᶜ.Nonempty then {y : Euc k | (1 : ℝ) / ((n : ℝ) + 1) ≤ Metric.infDist y Sᶜ} else Set.univ)
  have hK_cpt : ∀ n, IsCompact (K n) := fun n => by
    refine (isCompact_closedBall (0 : Euc k) (n : ℝ)).inter_right ?_
    split_ifs
    · exact isClosed_le continuous_const (Metric.continuous_infDist_pt Sᶜ)
    · exact isClosed_univ
  have hK_sub : ∀ n, K n ⊆ S := by
    intro n y hy
    by_cases hSc : Sᶜ.Nonempty
    · have h2 : (1 : ℝ) / ((n : ℝ) + 1) ≤ Metric.infDist y Sᶜ := by simpa [K, hSc] using hy.2
      have hpos : 0 < Metric.infDist y Sᶜ := lt_of_lt_of_le (by positivity) h2
      by_contra hyS
      have h0 : Metric.infDist y Sᶜ = 0 := Metric.infDist_zero_of_mem hyS
      linarith
    · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hSc
      subst hSc; exact Set.mem_univ _
  have hK_union : ∀ y ∈ S, ∃ n, y ∈ K n := by
    intro y hyS
    by_cases hSc : Sᶜ.Nonempty
    · have hpos : 0 < Metric.infDist y Sᶜ :=
        (hS.isClosed_compl.notMem_iff_infDist_pos hSc).mp (fun h => h hyS)
      obtain ⟨n₁, hn₁⟩ := exists_nat_ge ‖y‖
      obtain ⟨n₂, hn₂⟩ := exists_nat_gt (1 / Metric.infDist y Sᶜ)
      refine ⟨max n₁ n₂, ?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right]
        exact hn₁.trans (by exact_mod_cast le_max_left n₁ n₂)
      · simp only [hSc, ↓reduceIte, Set.mem_setOf_eq]
        rw [div_le_iff₀ (by positivity)]
        have hlt : 1 / Metric.infDist y Sᶜ < ((max n₁ n₂ : ℕ) : ℝ) + 1 := by
          have : (n₂ : ℝ) ≤ (max n₁ n₂ : ℕ) := by exact_mod_cast le_max_right n₁ n₂
          linarith
        have := (div_lt_iff₀ hpos).mp hlt
        linarith
    · obtain ⟨n, hn⟩ := exists_nat_ge ‖y‖
      exact ⟨n, by simpa [Metric.mem_closedBall, dist_zero_right] using hn, by simp [hSc]⟩
  -- Dominated convergence: ∫ (h - 1_{K n} h)^2 → 0
  have hlim_K : Tendsto (fun n => ∫ y : Euc k,
      ((h : Euc k → ℝ) y - (K n).indicator (h : Euc k → ℝ) y) ^ 2) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _y : Euc k, (0 : ℝ) := by simp
    rw [h0]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun y : Euc k => ((h : Euc k → ℝ) y) ^ 2) ?_ ?_ ?_ ?_
    · intro n
      have hm := (Lp.aestronglyMeasurable (h : L2Plane k))
      exact ((hm.sub (hm.indicator (hK_cpt n).isClosed.measurableSet)).pow 2)
    · exact ((Lp.memLp (h : L2Plane k)).integrable_mul (Lp.memLp (h : L2Plane k))).congr
        (Eventually.of_forall fun y => by simp [Pi.mul_apply, sq])
    · intro n
      refine Eventually.of_forall fun y => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      by_cases hy : y ∈ K n
      · rw [Set.indicator_of_mem hy, sub_self, zero_pow two_ne_zero]; exact sq_nonneg _
      · rw [Set.indicator_of_notMem hy, sub_zero]
    · filter_upwards [h.2] with y hyS
      by_cases hmem : y ∈ S
      · obtain ⟨N, hN⟩ := hK_union y hmem
        refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
        have hsub_n : K N ⊆ K n := by
          intro z hz
          refine ⟨?_, ?_⟩
          · have hz1 : z ∈ Metric.closedBall (0 : Euc k) (N : ℝ) := hz.1
            rw [Metric.mem_closedBall, dist_zero_right] at hz1 ⊢
            exact hz1.trans (by exact_mod_cast hn)
          · split_ifs with hSc
            · have h2 : (1 : ℝ) / ((N : ℝ) + 1) ≤ Metric.infDist z Sᶜ := by
                simpa [K, hSc] using hz.2
              have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ (1 : ℝ) / ((N : ℝ) + 1) := by
                gcongr
              exact hle.trans h2
            · trivial
        simp [Set.indicator_of_mem (hsub_n hN)]
      · refine tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ => ?_
        have hnot : y ∉ K n := fun hmemK => hmem (hK_sub n hmemK)
        simp [hyS hmem, Set.indicator_of_notMem hnot]
  rw [Metric.tendsto_atTop] at hlim_K
  obtain ⟨N, hN⟩ := hlim_K ((ε / 3) ^ 2) (by positivity)
  have hN_sq : ∫ y : Euc k, ((h : Euc k → ℝ) y - (K N).indicator (h : Euc k → ℝ) y) ^ 2 <
      (ε / 3) ^ 2 := by
    have h1 := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at h1
    exact h1
  -- Step 2: Approximate 1_{K N} h in L²(ℝ^k) by continuous compactly supported f₀
  let hK_fn : Euc k → ℝ := (K N).indicator (h : Euc k → ℝ)
  have hK_memLp : MemLp hK_fn 2 (volume : Measure (Euc k)) :=
    (Lp.memLp (h : L2Plane k)).indicator (hK_cpt N).isClosed.measurableSet.nullMeasurableSet
  have hε3_ne : ENNReal.ofReal (ε / 3) ≠ 0 := by positivity
  obtain ⟨f₀, hf₀_cs, hf₀_eLp, hf₀_cont, hf₀_memLp⟩ :=
    hK_memLp.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num) hε3_ne
  -- Step 3: Cutoff χ ∈ TestFnPlane k S with 0 ≤ χ ≤ 1 and χ = 1 on K N
  obtain ⟨χ, hχ_bd, hχ_one⟩ := exists_smooth_cutoff_on_compact (hK_cpt N) hS (hK_sub N)
  -- If h ≥ 0 a.e., replace f₀ by max f₀ 0 so f := χ * f₁ ≥ 0!
  let f₁ : Euc k → ℝ := if 0 ≤ᵐ[volume] (h : Euc k → ℝ) then fun y => max (f₀ y) 0 else f₀
  have hf₁_cont : Continuous f₁ := by
    dsimp [f₁]; split_ifs
    · exact hf₀_cont.max continuous_const
    · exact hf₀_cont
  have hf₁_cs : HasCompactSupport f₁ := by
    dsimp [f₁]; split_ifs
    · exact hf₀_cs.comp_left (g := fun x : ℝ => max x 0) (by norm_num)
    · exact hf₀_cs
  let f : Euc k → ℝ := fun y => χ.toFun y * f₁ y
  have hf_cont : Continuous f := χ.contDiff.continuous.mul hf₁_cont
  have hf_cs : HasCompactSupport f := χ.hasCompactSupport.mul_right
  have hf_sub : tsupport f ⊆ S :=
    (tsupport_mul_subset_left (f := χ.toFun) (g := f₁)).trans χ.tsupport_subset
  have hf_memLp : MemLp f 2 volume := hf_cont.memLp_of_hasCompactSupport hf_cs
  have hf_L2_le : ‖hf_memLp.toLp f - hK_memLp.toLp hK_fn‖ ≤ ε / 3 := by
    have hpt : ∀ᵐ y ∂volume, |f y - hK_fn y| ≤ |hK_fn y - f₀ y| := by
      have hpos_step : ∀ᵐ y ∂volume, |f₁ y - hK_fn y| ≤ |hK_fn y - f₀ y| := by
        dsimp [f₁]
        split_ifs with hnn
        · filter_upwards [hnn] with y hy
          have hK_nn : 0 ≤ hK_fn y := Set.indicator_nonneg (fun _ _ => hy) y
          by_cases hf0 : 0 ≤ f₀ y
          · rw [max_eq_left hf0, abs_sub_comm]
          · push Not at hf0
            rw [max_eq_right hf0.le, zero_sub, abs_neg, abs_of_nonneg hK_nn,
              abs_of_nonneg (by linarith)]
            linarith
        · exact Eventually.of_forall fun y => by rw [abs_sub_comm]
      filter_upwards [hpos_step] with y hy
      by_cases hyK : y ∈ K N
      · rw [show f y = f₁ y by simp [f, hχ_one y hyK]]
        exact hy
      · have h0 : hK_fn y = 0 := Set.indicator_of_notMem hyK _
        rw [h0, sub_zero] at hy ⊢
        calc |f y| = χ.toFun y * |f₁ y| := by
              simp [f, abs_mul, abs_of_nonneg (hχ_bd y).1]
          _ ≤ 1 * |f₁ y| := mul_le_mul_of_nonneg_right (hχ_bd y).2 (abs_nonneg _)
          _ = |f₁ y| := one_mul _
          _ ≤ |0 - f₀ y| := hy
    have hnorm_f₀ : ‖hK_memLp.toLp hK_fn - hf₀_memLp.toLp f₀‖ ≤ ε / 3 := by
      have hsub_ae : ((hK_memLp.toLp hK_fn - hf₀_memLp.toLp f₀ : L2Plane k) : Euc k → ℝ) =ᵐ[volume]
          hK_fn - f₀ := by
        filter_upwards [Lp.coeFn_sub (hK_memLp.toLp hK_fn) (hf₀_memLp.toLp f₀),
          MemLp.coeFn_toLp hK_memLp, MemLp.coeFn_toLp hf₀_memLp] with y h1 h2 h3
        rw [h1, Pi.sub_apply, h2, h3]; rfl
      rw [Lp.norm_def, eLpNorm_congr_ae hsub_ae]
      have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hf₀_eLp
      rwa [ENNReal.toReal_ofReal (by positivity)] at hle
    have hsq_le : ‖hf_memLp.toLp f - hK_memLp.toLp hK_fn‖ ^ 2 ≤
        ‖hK_memLp.toLp hK_fn - hf₀_memLp.toLp f₀‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
      refine integral_mono_ae ((Lp.memLp _).integrable_mul (Lp.memLp _))
        ((Lp.memLp _).integrable_mul (Lp.memLp _)) ?_
      filter_upwards [hpt, Lp.coeFn_sub (hf_memLp.toLp f) (hK_memLp.toLp hK_fn),
        Lp.coeFn_sub (hK_memLp.toLp hK_fn) (hf₀_memLp.toLp f₀),
        MemLp.coeFn_toLp hf_memLp, MemLp.coeFn_toLp hK_memLp, MemLp.coeFn_toLp hf₀_memLp]
        with y hy hs1 hs2 hf' hk' hf0'
      rw [hs1, hs2, Pi.sub_apply, Pi.sub_apply, hf', hk', hf0']
      simp only [RCLike.inner_apply, conj_trivial]
      rw [← sq, ← sq, ← sq_abs (f y - hK_fn y), ← sq_abs (hK_fn y - f₀ y)]
      exact pow_le_pow_left₀ (abs_nonneg _) hy 2
    nlinarith [norm_nonneg (hf_memLp.toLp f - hK_memLp.toLp hK_fn),
      norm_nonneg (hK_memLp.toLp hK_fn - hf₀_memLp.toLp f₀)]
  -- Step 4: Mollify f to g ∈ TestFnPlane k S
  obtain ⟨g, _, hg_nn, hg_close⟩ :=
    exists_testFnPlane_close_of_continuous hS hf_cont hf_cs hf_sub (ε := ε / 3) (by positivity)
  have hK_close : ‖hK_memLp.toLp hK_fn - (h : L2Plane k)‖ < ε / 3 := by
    have hsq : ‖hK_memLp.toLp hK_fn - (h : L2Plane k)‖ ^ 2 < (ε / 3) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have hae : (fun y => ⟪((hK_memLp.toLp hK_fn - (h : L2Plane k) : L2Plane k) : Euc k → ℝ) y,
          ((hK_memLp.toLp hK_fn - (h : L2Plane k) : L2Plane k) : Euc k → ℝ) y⟫) =ᵐ[volume]
          fun y => ((h : Euc k → ℝ) y - hK_fn y) ^ 2 := by
        filter_upwards [Lp.coeFn_sub (hK_memLp.toLp hK_fn) (h : L2Plane k),
          MemLp.coeFn_toLp hK_memLp] with y h1 h2
        rw [h1, Pi.sub_apply, h2]; simp [RCLike.inner_apply]; ring
      rw [integral_congr_ae hae]
      exact hN_sq
    nlinarith [norm_nonneg (hK_memLp.toLp hK_fn - (h : L2Plane k))]
  refine ⟨g, fun hnn => hg_nn (fun y => mul_nonneg (hχ_bd y).1 (by simp [f₁, hnn])), ?_⟩
  let fL2 : L2Plane k := hf_memLp.toLp f
  have htri1 : ‖(toL2Section g : L2Plane k) - (h : L2Plane k)‖ ≤
      ‖(toL2Section g : L2Plane k) - fL2‖ + ‖fL2 - hK_memLp.toLp hK_fn‖ +
      ‖hK_memLp.toLp hK_fn - (h : L2Plane k)‖ := by
    have h1 := norm_add_le ((toL2Section g : L2Plane k) - fL2)
      ((fL2 - hK_memLp.toLp hK_fn) + (hK_memLp.toLp hK_fn - (h : L2Plane k)))
    have h2 := norm_add_le (fL2 - hK_memLp.toLp hK_fn) (hK_memLp.toLp hK_fn - (h : L2Plane k))
    have heq : ((toL2Section g : L2Plane k) - fL2) +
        ((fL2 - hK_memLp.toLp hK_fn) + (hK_memLp.toLp hK_fn - (h : L2Plane k))) =
        (toL2Section g : L2Plane k) - (h : L2Plane k) := by abel
    rw [heq] at h1; linarith
  change ‖(toL2Section g : L2Plane k) - (h : L2Plane k)‖ < ε
  have hg_close' : ‖(toL2Section g : L2Plane k) - fL2‖ < ε / 3 := hg_close
  linarith

/-- Any two bounded linear maps out of `L2Section k S` (with `S` open) that agree on all
`toL2Section f` (`f : TestFnPlane k S`) are equal. -/
lemma clm_ext_on_testFnPlane {k : ℕ} {S : Set (Euc k)} (hS : IsOpen S)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A B : L2Section k S →L[ℝ] F}
    (hAB : ∀ f : TestFnPlane k S, A (toL2Section f) = B (toL2Section f)) :
    A = B := by
  ext x
  by_contra hne
  have hpos : 0 < ‖A x - B x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  set C := ‖A - B‖ + 1
  have hC : 0 < C := by positivity
  obtain ⟨g, _, hg⟩ := exists_testFnPlane_approx hS x (ε := ‖A x - B x‖ / (2 * C)) (by positivity)
  have hdiff : A x - B x = (A - B) (x - toL2Section g) := by
    simp [map_sub, hAB g]
  have hle : ‖A x - B x‖ ≤ ‖A - B‖ * ‖toL2Section g - x‖ := by
    rw [hdiff, norm_sub_rev (toL2Section g) x]
    exact (A - B).le_opNorm _
  have hlt : ‖A - B‖ * ‖toL2Section g - x‖ < C * (‖A x - B x‖ / (2 * C)) := by
    have hle1 : ‖A - B‖ < C := by dsimp [C]; linarith
    calc ‖A - B‖ * ‖toL2Section g - x‖
        ≤ C * ‖toL2Section g - x‖ := mul_le_mul_of_nonneg_right hle1.le (norm_nonneg _)
      _ < C * (‖A x - B x‖ / (2 * C)) := mul_lt_mul_of_pos_left hg hC
  have hhalf : C * (‖A x - B x‖ / (2 * C)) = ‖A x - B x‖ / 2 := by field_simp [hC.ne']
  linarith

/-! ## 2. Continuity, positivity, and free-kernel domination of `endPairing` -/

/-- `freeKernel k E l` is continuous on `ℝ^k`. -/
theorem continuous_freeKernel {k : ℕ} {E l : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) : Continuous (freeKernel k E l) := by
  unfold freeKernel
  refine continuous_const.mul ?_
  refine MeasureTheory.continuous_of_dominated
    (bound := fun ξ : Euc k => gFunc E l ‖ξ‖) ?_ ?_ (freeKernel_integrable_gFunc hl hE) ?_
  · intro y
    exact ((Real.continuous_cos.comp (continuous_const.inner continuous_id)).mul
      ((FreeSlab.continuousOn_gFunc hl hE).comp_continuous continuous_norm fun _ => norm_nonneg _)).aestronglyMeasurable
  · intro y
    refine Eventually.of_forall fun ξ => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (FreeSlab.gFunc_pos hl hE (norm_nonneg ξ))]
    exact mul_le_of_le_one_left (FreeSlab.gFunc_pos hl hE (norm_nonneg ξ)).le (Real.abs_cos_le_one _)
  · refine Eventually.of_forall fun ξ => ?_
    exact (Real.continuous_cos.comp (continuous_id.inner continuous_const)).mul continuous_const

/-- `freeKernel k E l` is even: `K_l(-y) = K_l(y)`. -/
lemma freeKernel_neg {k : ℕ} (E l : ℝ) (y : Euc k) :
    freeKernel k E l (-y) = freeKernel k E l y := by
  unfold freeKernel
  congr 1; refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  dsimp only; rw [inner_neg_left, Real.cos_neg]

/-- `freeKernel k E l y ≥ 0` everywhere on `ℝ^k` (for `k ≥ 1`, `l > 0`, `E < π² / l²`). -/
theorem freeKernel_nonneg {k : ℕ} (hk : 1 ≤ k) {E l : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) (z : Euc k) :
    0 ≤ freeKernel k E l z := by
  by_contra hlt
  push Not at hlt
  have hopen : IsOpen {w : Euc k | freeKernel k E l w < 0} :=
    isOpen_lt (continuous_freeKernel hl hE) continuous_const
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hopen z hlt
  let φ : ContDiffBump (0 : Euc k) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  let f : TestFnPlane k Set.univ :=
    ⟨φ, φ.contDiff, φ.hasCompactSupport, Set.subset_univ _⟩
  let g : TestFnPlane k Set.univ :=
    ⟨fun y => φ (y - z), φ.contDiff.comp (contDiff_id.sub contDiff_const),
      φ.hasCompactSupport.comp_homeomorph (Homeomorph.subRight z), Set.subset_univ _⟩
  have hf_nn : ∀ y, 0 ≤ f.toFun y := fun _ => φ.nonneg
  have hg_nn : ∀ y, 0 ≤ g.toFun y := fun _ => φ.nonneg
  -- On one hand, ∫ g (K_l * f) ≥ 0 as limit of nonnegative box endPairings
  have hlim := tendsto_box_endPairing_freeKernel hk hl hE f g
  obtain ⟨Rf, hRf⟩ := f.hasCompactSupport.isBounded.subset_closedBall (0 : Euc k)
  obtain ⟨Rg, hRg⟩ := g.hasCompactSupport.isBounded.subset_closedBall (0 : Euc k)
  set R₀ : ℝ := max (max Rf Rg) 0 + 1
  have hge0 : 0 ≤ ∫ y : Euc k, g.toFun y * ∫ y' : Euc k, freeKernel k E l (y - y') * f.toFun y' := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop R₀] with R hR
    have hR_pos : 0 < R := by linarith [le_max_right (max Rf Rg) 0]
    have hab : ∀ _i : Fin k, -R < R := fun _ => by linarith
    have hf_sub : tsupport f.toFun ⊆ openBox (fun _ => -R) (fun _ => R) := fun y hy i => by
      have h1 : ‖y‖ ≤ Rf := by simpa [Metric.mem_closedBall, dist_zero_right] using hRf hy
      have h2 : |y i| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y i
      have h3 : Rf < R := by linarith [le_max_left Rf Rg, le_max_left (max Rf Rg) 0]
      exact abs_lt.mp ((h2.trans h1).trans_lt h3)
    have hg_sub : tsupport g.toFun ⊆ openBox (fun _ => -R) (fun _ => R) := fun y hy i => by
      have h1 : ‖y‖ ≤ Rg := by simpa [Metric.mem_closedBall, dist_zero_right] using hRg hy
      have h2 : |y i| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y i
      have h3 : Rg < R := by linarith [le_max_right Rf Rg, le_max_left (max Rf Rg) 0]
      exact abs_lt.mp ((h2.trans h1).trans_lt h3)
    let fB : TestFnPlane k (openBox (fun _ => -R) (fun _ => R)) :=
      ⟨f.toFun, f.contDiff, f.hasCompactSupport, hf_sub⟩
    let gB : TestFnPlane k (openBox (fun _ => -R) (fun _ => R)) :=
      ⟨g.toFun, g.contDiff, g.hasCompactSupport, hg_sub⟩
    rw [← box_endPairing_eq_tsum hl hE hab fB gB]
    exact endPairing_nonneg hl hE (isBoundedOpenSlab_boxSlab hl hab) _ _ hf_nn hg_nn
  -- On the other hand, ∫ g (K_l * f) < 0 because K_l(y - y') < 0 on supp g × supp f!
  have hneg : ∫ y : Euc k, g.toFun y * ∫ y' : Euc k, freeKernel k E l (y - y') * f.toFun y' < 0 := by
    have hinner_neg : ∀ y : Euc k, g.toFun y * ∫ y' : Euc k, freeKernel k E l (y - y') * f.toFun y' ≤ 0 := by
      intro y
      by_cases hy : y - z ∈ Metric.ball (0 : Euc k) (r / 2)
      · refine mul_nonpos_of_nonneg_of_nonpos (hg_nn y) ?_
        refine integral_nonpos_of_ae (Eventually.of_forall fun y' => ?_)
        by_cases hy' : y' ∈ Metric.ball (0 : Euc k) (r / 2)
        · have hdist : dist (y - y') z < r := by
            rw [dist_eq_norm, show y - y' - z = (y - z) - y' by abel]
            have h1 : ‖y - z‖ < r / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hy
            have h2 : ‖y'‖ < r / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hy'
            calc ‖(y - z) - y'‖ ≤ ‖y - z‖ + ‖y'‖ := norm_sub_le _ _
              _ < r / 2 + r / 2 := add_lt_add h1 h2
              _ = r := by ring
          exact mul_nonpos_of_nonpos_of_nonneg (hball hdist).le (hf_nn y')
        · have h0 : f.toFun y' = 0 := contDiffBump_eq_zero_of_notMem_ball φ hy'
          simp [h0]
      · have h0 : g.toFun y = 0 := contDiffBump_eq_zero_of_notMem_ball φ hy
        simp [h0]
    have hinner_cont : Continuous (fun y : Euc k =>
        ∫ y' : Euc k, freeKernel k E l (y - y') * f.toFun y') := by
      refine MeasureTheory.continuous_of_dominated
        (bound := fun y' : Euc k => freeKernel k E l 0 * |f.toFun y'|) ?_ ?_
        ((f.contDiff.continuous.integrable_of_hasCompactSupport f.hasCompactSupport).norm.const_mul _) ?_
      · intro y
        exact (((continuous_freeKernel hl hE).comp (continuous_const.sub continuous_id)).mul
          f.contDiff.continuous).aestronglyMeasurable
      · intro y
        refine Eventually.of_forall fun y' => ?_
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (freeKernel_le_zero hl hE (y - y')) (abs_nonneg _)
      · refine Eventually.of_forall fun y' => ?_
        exact ((continuous_freeKernel hl hE).comp (continuous_id.sub continuous_const)).mul continuous_const
    have hcont : Continuous (fun y : Euc k =>
        -(g.toFun y * ∫ y' : Euc k, freeKernel k E l (y - y') * f.toFun y')) :=
      (g.contDiff.continuous.mul hinner_cont).neg
    have hint : Integrable (fun y : Euc k =>
        -(g.toFun y * ∫ y' : Euc k, freeKernel k E l (y - y') * f.toFun y')) :=
      hcont.integrable_of_hasCompactSupport g.hasCompactSupport.mul_right.neg
    have hpos_at_z : 0 < -(g.toFun z * ∫ y' : Euc k, freeKernel k E l (z - y') * f.toFun y') := by
      have hgz : g.toFun z = 1 := by
        change φ (z - z) = 1; rw [sub_self]; exact φ.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
      rw [hgz, one_mul, neg_pos]
      have hcont_z : Continuous (fun y' : Euc k => -(freeKernel k E l (z - y') * f.toFun y')) :=
        (((continuous_freeKernel hl hE).comp (continuous_const.sub continuous_id)).mul
          f.contDiff.continuous).neg
      have hint_z : Integrable (fun y' : Euc k => -(freeKernel k E l (z - y') * f.toFun y')) :=
        hcont_z.integrable_of_hasCompactSupport f.hasCompactSupport.mul_left.neg
      have hnn_z : ∀ y' : Euc k, 0 ≤ -(freeKernel k E l (z - y') * f.toFun y') := fun y' => by
        by_cases hy' : y' ∈ Metric.ball (0 : Euc k) (r / 2)
        · have hdist : dist (z - y') z < r := by
            rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
            have : ‖y'‖ < r / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hy'
            linarith
          have : freeKernel k E l (z - y') * f.toFun y' ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (hball hdist).le (hf_nn y')
          linarith
        · have h0 : f.toFun y' = 0 := contDiffBump_eq_zero_of_notMem_ball φ hy'
          simp [h0]
      have hpos0 : -(freeKernel k E l (z - 0) * f.toFun 0) ≠ 0 := by
        have hf0 : f.toFun 0 = 1 := φ.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
        rw [sub_zero, hf0, mul_one, neg_ne_zero]; exact hlt.ne
      have hpos_int := integral_pos_of_integrable_nonneg_ne_zero hcont_z hint_z hnn_z hpos0
      have hneg_z : ∫ y' : Euc k, -(freeKernel k E l (z - y') * f.toFun y') =
          -(∫ y' : Euc k, freeKernel k E l (z - y') * f.toFun y') := integral_neg _
      have hlt_z : ∫ y' : Euc k, freeKernel k E l (z - y') * f.toFun y' < 0 := by linarith
      exact hlt_z
    have hpos_outer := integral_pos_of_integrable_nonneg_ne_zero hcont hint
      (fun y => neg_nonneg.mpr (hinner_neg y)) hpos_at_z.ne'
    have hneg_eq : ∫ y : Euc k, -(g.toFun y * ∫ y' : Euc k, freeKernel k E l (y - y') * f.toFun y') =
        -(∫ y : Euc k, g.toFun y * ∫ y' : Euc k, freeKernel k E l (y - y') * f.toFun y') :=
      integral_neg _
    linarith
  linarith

/-- Bilinearity of `endPairing` in `f` and `g`. -/
lemma endPairing_add_left {k : ℕ} {E l : ℝ} (hl : 0 < l) (hE : E < Real.pi ^ 2 / l ^ 2)
    {O : Set (SlabPoint k)} (hO : IsOpen O)
    (f₁ f₂ : TestFnPlane k (sectionAt O 0)) (g : TestFnPlane k (sectionAt O l)) :
    endPairing hl hE hO
      ⟨f₁.toFun + f₂.toFun, f₁.contDiff.add f₂.contDiff,
        f₁.hasCompactSupport.add f₂.hasCompactSupport,
        (tsupport_add _ _).trans (Set.union_subset f₁.tsupport_subset f₂.tsupport_subset)⟩ g =
      endPairing hl hE hO f₁ g + endPairing hl hE hO f₂ g := by
  obtain ⟨η₁, hη₁⟩ := SobolevTrace.exists_endLifting hl (Or.inl rfl) hO f₁
  obtain ⟨η₂, hη₂⟩ := SobolevTrace.exists_endLifting hl (Or.inl rfl) hO f₂
  obtain ⟨ηₗ, hηₗ⟩ := SobolevTrace.exists_endLifting hl (Or.inr rfl) hO g
  let u₁ := SobolevTrace.dirichletCorrOf hl hE ⟨η₁, hη₁.1, hη₁.2.1, hη₁.2.2.1⟩
  let u₂ := SobolevTrace.dirichletCorrOf hl hE ⟨η₂, hη₂.1, hη₂.2.1, hη₂.2.2.1⟩
  let uₗ := SobolevTrace.dirichletCorrOf hl hE ⟨ηₗ, hηₗ.1, hηₗ.2.1, hηₗ.2.2.1⟩
  have hu₁ := SobolevTrace.dirichletCorrOf_spec hl hE ⟨η₁, hη₁.1, hη₁.2.1, hη₁.2.2.1⟩
  have hu₂ := SobolevTrace.dirichletCorrOf_spec hl hE ⟨η₂, hη₂.1, hη₂.2.1, hη₂.2.2.1⟩
  have huₗ := SobolevTrace.dirichletCorrOf_spec hl hE ⟨ηₗ, hηₗ.1, hηₗ.2.1, hηₗ.2.2.1⟩
  have hη₁₂ : IsEndLifting k l O 0 (f₁.toFun + f₂.toFun) (η₁ + η₂) :=
    ⟨hη₁.1.add hη₂.1, hη₁.2.1.add hη₂.2.1,
      (tsupport_add _ _).trans (Set.union_subset hη₁.2.2.1 hη₂.2.2.1),
      fun y => by simp [hη₁.2.2.2.1 y, hη₂.2.2.2.1 y],
      fun y => by
        have h1 := hη₁.2.2.2.2.1 y; have h2 := hη₂.2.2.2.2.1 y
        simp only [sub_zero, sub_self] at h1 h2; simp [h1, h2],
      fun p hp => by
        rcases tsupport_add _ _ hp with h1 | h2
        · exact hη₁.2.2.2.2.2 p h1
        · exact hη₂.2.2.2.2.2 p h2⟩
  have hu₁₂ : IsDirichletCorrection k E l O (η₁ + η₂) (u₁ + u₂) := fun v => by
    rw [map_add, hu₁ v, hu₂ v]
    have hadd : slabForm E v.toFun (η₁ + η₂) = slabForm E v.toFun η₁ + slabForm E v.toFun η₂ := by
      let η₁s : SlabTestFn k O := ⟨η₁, hη₁.1, hη₁.2.1, hη₁.2.2.1⟩
      let η₂s : SlabTestFn k O := ⟨η₂, hη₂.1, hη₂.2.1, hη₂.2.2.1⟩
      let vs : SlabTestFn k O := ⟨v.toFun, v.contDiff, v.hasCompactSupport,
        v.tsupport_subset.trans Set.inter_subset_left⟩
      exact (slabFormCLM k O E vs).map_add η₁s η₂s
    rw [hadd]; ring
  rw [endPairing_eq hl hE hO _ g hη₁₂ hηₗ hu₁₂ huₗ,
    endPairing_eq hl hE hO f₁ g hη₁ hηₗ hu₁ huₗ,
    endPairing_eq hl hE hO f₂ g hη₂ hηₗ hu₂ huₗ, map_add]

lemma endPairing_smul_left {k : ℕ} {E l : ℝ} (hl : 0 < l) (hE : E < Real.pi ^ 2 / l ^ 2)
    {O : Set (SlabPoint k)} (hO : IsOpen O) (c : ℝ)
    (f : TestFnPlane k (sectionAt O 0)) (g : TestFnPlane k (sectionAt O l)) :
    endPairing hl hE hO
      ⟨c • f.toFun, contDiff_const.smul f.contDiff,
        f.hasCompactSupport.smul_left (f := fun _ => c),
        (tsupport_smul_subset_right (fun _ => c) _).trans f.tsupport_subset⟩ g =
      c * endPairing hl hE hO f g := by
  obtain ⟨η₀, hη₀⟩ := SobolevTrace.exists_endLifting hl (Or.inl rfl) hO f
  obtain ⟨ηₗ, hηₗ⟩ := SobolevTrace.exists_endLifting hl (Or.inr rfl) hO g
  let u₀ := SobolevTrace.dirichletCorrOf hl hE ⟨η₀, hη₀.1, hη₀.2.1, hη₀.2.2.1⟩
  let uₗ := SobolevTrace.dirichletCorrOf hl hE ⟨ηₗ, hηₗ.1, hηₗ.2.1, hηₗ.2.2.1⟩
  have hu₀ := SobolevTrace.dirichletCorrOf_spec hl hE ⟨η₀, hη₀.1, hη₀.2.1, hη₀.2.2.1⟩
  have huₗ := SobolevTrace.dirichletCorrOf_spec hl hE ⟨ηₗ, hηₗ.1, hηₗ.2.1, hηₗ.2.2.1⟩
  have hcη : IsEndLifting k l O 0 (c • f.toFun) (c • η₀) :=
    ⟨contDiff_const.smul hη₀.1, hη₀.2.1.smul_left (f := fun _ => c),
      (tsupport_smul_subset_right (fun _ => c) _).trans hη₀.2.2.1,
      fun y => by simp [hη₀.2.2.2.1 y],
      fun y => by
        have h1 := hη₀.2.2.2.2.1 y; simp only [sub_zero] at h1; simp [h1],
      fun p hp => hη₀.2.2.2.2.2 p (tsupport_smul_subset_right (fun _ => c) _ hp)⟩
  have hcu : IsDirichletCorrection k E l O (c • η₀) (c • u₀) := fun v => by
    rw [map_smul, hu₀ v, smul_eq_mul]
    have hsm : slabForm E v.toFun (c • η₀) = c * slabForm E v.toFun η₀ := by
      let ηs : SlabTestFn k O := ⟨η₀, hη₀.1, hη₀.2.1, hη₀.2.2.1⟩
      let vs : SlabTestFn k O := ⟨v.toFun, v.contDiff, v.hasCompactSupport,
        v.tsupport_subset.trans Set.inter_subset_left⟩
      exact (slabFormCLM k O E vs).map_smul c ηs
    rw [hsm]; ring
  rw [endPairing_eq hl hE hO _ g hcη hηₗ hcu huₗ,
    endPairing_eq hl hE hO f g hη₀ hηₗ hu₀ huₗ, map_smul, smul_eq_mul]

lemma endPairing_add_right {k : ℕ} {E l : ℝ} (hl : 0 < l) (hE : E < Real.pi ^ 2 / l ^ 2)
    {O : Set (SlabPoint k)} (hO : IsOpen O)
    (f : TestFnPlane k (sectionAt O 0)) (g₁ g₂ : TestFnPlane k (sectionAt O l)) :
    endPairing hl hE hO f
      ⟨g₁.toFun + g₂.toFun, g₁.contDiff.add g₂.contDiff,
        g₁.hasCompactSupport.add g₂.hasCompactSupport,
        (tsupport_add _ _).trans (Set.union_subset g₁.tsupport_subset g₂.tsupport_subset)⟩ =
      endPairing hl hE hO f g₁ + endPairing hl hE hO f g₂ := by
  obtain ⟨η₀, hη₀⟩ := SobolevTrace.exists_endLifting hl (Or.inl rfl) hO f
  obtain ⟨η₁, hη₁⟩ := SobolevTrace.exists_endLifting hl (Or.inr rfl) hO g₁
  obtain ⟨η₂, hη₂⟩ := SobolevTrace.exists_endLifting hl (Or.inr rfl) hO g₂
  let u₀ := SobolevTrace.dirichletCorrOf hl hE ⟨η₀, hη₀.1, hη₀.2.1, hη₀.2.2.1⟩
  let u₁ := SobolevTrace.dirichletCorrOf hl hE ⟨η₁, hη₁.1, hη₁.2.1, hη₁.2.2.1⟩
  let u₂ := SobolevTrace.dirichletCorrOf hl hE ⟨η₂, hη₂.1, hη₂.2.1, hη₂.2.2.1⟩
  have hu₀ := SobolevTrace.dirichletCorrOf_spec hl hE ⟨η₀, hη₀.1, hη₀.2.1, hη₀.2.2.1⟩
  have hu₁ := SobolevTrace.dirichletCorrOf_spec hl hE ⟨η₁, hη₁.1, hη₁.2.1, hη₁.2.2.1⟩
  have hu₂ := SobolevTrace.dirichletCorrOf_spec hl hE ⟨η₂, hη₂.1, hη₂.2.1, hη₂.2.2.1⟩
  have hη₁₂ : IsEndLifting k l O l (g₁.toFun + g₂.toFun) (η₁ + η₂) :=
    ⟨hη₁.1.add hη₂.1, hη₁.2.1.add hη₂.2.1,
      (tsupport_add _ _).trans (Set.union_subset hη₁.2.2.1 hη₂.2.2.1),
      fun y => by simp [hη₁.2.2.2.1 y, hη₂.2.2.2.1 y],
      fun y => by
        have h1 := hη₁.2.2.2.2.1 y; have h2 := hη₂.2.2.2.2.1 y
        simp only [sub_zero, sub_self] at h1 h2; simp [h1, h2],
      fun p hp => by
        rcases tsupport_add _ _ hp with h1 | h2
        · exact hη₁.2.2.2.2.2 p h1
        · exact hη₂.2.2.2.2.2 p h2⟩
  have hu₁₂ : IsDirichletCorrection k E l O (η₁ + η₂) (u₁ + u₂) := fun v => by
    rw [map_add, hu₁ v, hu₂ v]
    have hadd : slabForm E v.toFun (η₁ + η₂) = slabForm E v.toFun η₁ + slabForm E v.toFun η₂ := by
      let η₁s : SlabTestFn k O := ⟨η₁, hη₁.1, hη₁.2.1, hη₁.2.2.1⟩
      let η₂s : SlabTestFn k O := ⟨η₂, hη₂.1, hη₂.2.1, hη₂.2.2.1⟩
      let vs : SlabTestFn k O := ⟨v.toFun, v.contDiff, v.hasCompactSupport,
        v.tsupport_subset.trans Set.inter_subset_left⟩
      exact (slabFormCLM k O E vs).map_add η₁s η₂s
    rw [hadd]; ring
  rw [endPairing_eq hl hE hO f _ hη₀ hη₁₂ hu₀ hu₁₂,
    endPairing_eq hl hE hO f g₁ hη₀ hη₁ hu₀ hu₁,
    endPairing_eq hl hE hO f g₂ hη₀ hη₂ hu₀ hu₂]
  simp only [map_add]; rfl

lemma endPairing_smul_right {k : ℕ} {E l : ℝ} (hl : 0 < l) (hE : E < Real.pi ^ 2 / l ^ 2)
    {O : Set (SlabPoint k)} (hO : IsOpen O) (c : ℝ)
    (f : TestFnPlane k (sectionAt O 0)) (g : TestFnPlane k (sectionAt O l)) :
    endPairing hl hE hO f
      ⟨c • g.toFun, contDiff_const.smul g.contDiff,
        g.hasCompactSupport.smul_left (f := fun _ => c),
        (tsupport_smul_subset_right (fun _ => c) _).trans g.tsupport_subset⟩ =
      c * endPairing hl hE hO f g := by
  obtain ⟨η₀, hη₀⟩ := SobolevTrace.exists_endLifting hl (Or.inl rfl) hO f
  obtain ⟨ηₗ, hηₗ⟩ := SobolevTrace.exists_endLifting hl (Or.inr rfl) hO g
  let u₀ := SobolevTrace.dirichletCorrOf hl hE ⟨η₀, hη₀.1, hη₀.2.1, hη₀.2.2.1⟩
  let uₗ := SobolevTrace.dirichletCorrOf hl hE ⟨ηₗ, hηₗ.1, hηₗ.2.1, hηₗ.2.2.1⟩
  have hu₀ := SobolevTrace.dirichletCorrOf_spec hl hE ⟨η₀, hη₀.1, hη₀.2.1, hη₀.2.2.1⟩
  have huₗ := SobolevTrace.dirichletCorrOf_spec hl hE ⟨ηₗ, hηₗ.1, hηₗ.2.1, hηₗ.2.2.1⟩
  have hcη : IsEndLifting k l O l (c • g.toFun) (c • ηₗ) :=
    ⟨contDiff_const.smul hηₗ.1, hηₗ.2.1.smul_left (f := fun _ => c),
      (tsupport_smul_subset_right (fun _ => c) _).trans hηₗ.2.2.1,
      fun y => by simp [hηₗ.2.2.2.1 y],
      fun y => by
        have h1 := hηₗ.2.2.2.2.1 y; simp only [sub_self] at h1; simp [h1],
      fun p hp => hηₗ.2.2.2.2.2 p (tsupport_smul_subset_right (fun _ => c) _ hp)⟩
  have hcu : IsDirichletCorrection k E l O (c • ηₗ) (c • uₗ) := fun v => by
    rw [map_smul, huₗ v, smul_eq_mul]
    have hsm : slabForm E v.toFun (c • ηₗ) = c * slabForm E v.toFun ηₗ := by
      let ηs : SlabTestFn k O := ⟨ηₗ, hηₗ.1, hηₗ.2.1, hηₗ.2.2.1⟩
      let vs : SlabTestFn k O := ⟨v.toFun, v.contDiff, v.hasCompactSupport,
        v.tsupport_subset.trans Set.inter_subset_left⟩
      exact (slabFormCLM k O E vs).map_smul c ηs
    rw [hsm]; ring
  rw [endPairing_eq hl hE hO f _ hη₀ hcη hu₀ hcu,
    endPairing_eq hl hE hO f g hη₀ hηₗ hu₀ huₗ]
  simp only [map_smul]; rfl

/-- Free-kernel domination of `endPairing` for nonnegative smooth compact data on any bounded open slab `O`. -/
theorem endPairing_le_freeKernel_nonneg {k : ℕ} (hk : 1 ≤ k) {E l : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) {O : Set (SlabPoint k)} (hO : IsBoundedOpenSlab k l O)
    (f : TestFnPlane k (sectionAt O 0)) (g : TestFnPlane k (sectionAt O l))
    (hf : ∀ y, 0 ≤ f.toFun y) (hg : ∀ y, 0 ≤ g.toFun y) :
    0 ≤ endPairing hl hE hO.1 f g ∧
    endPairing hl hE hO.1 f g ≤
      ∫ y : Euc k, g.toFun y * ∫ y' : Euc k, freeKernel k E l (y - y') * f.toFun y' := by
  refine ⟨endPairing_nonneg hl hE hO f g hf hg, ?_⟩
  let fU : TestFnPlane k Set.univ := ⟨f.toFun, f.contDiff, f.hasCompactSupport, Set.subset_univ _⟩
  let gU : TestFnPlane k Set.univ := ⟨g.toFun, g.contDiff, g.hasCompactSupport, Set.subset_univ _⟩
  have hlim := tendsto_box_endPairing_freeKernel hk hl hE fU gU
  -- Since O ∩ ([0, l] × ℝ^k) is bounded, for large R we have O ∩ ([0, l] × ℝ^k) ⊆ boxSlab l (-R) R
  obtain ⟨R₀, hR₀⟩ := hO.2.subset_closedBall ((0 : ℝ), (0 : Euc k))
  set R_min : ℝ := max R₀ 0 + 1
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop R_min] with R hR
  have hR_pos : 0 < R := by linarith [le_max_right R₀ 0]
  have hab : ∀ _i : Fin k, -R < R := fun _ => by linarith
  have hO_sub_box : ∀ p ∈ O ∩ (Set.Icc 0 l ×ˢ (Set.univ : Set (Euc k))),
      p ∈ boxSlab l (fun _ => -R) (fun _ => R) := by
    rintro ⟨t, y⟩ ⟨hpO, ht, _⟩
    refine ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, fun i => ?_⟩
    have hnorm : ‖((t, y) : SlabPoint k)‖ ≤ R₀ := by
      have hmem := hR₀ ⟨hpO, ht, Set.mem_univ _⟩
      rw [Metric.mem_closedBall, show ((0 : ℝ), (0 : Euc k)) = (0 : SlabPoint k) from rfl, dist_zero_right] at hmem
      exact hmem
    have hy_le : |y i| ≤ R₀ := by
      have h1 : |y i| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y i
      have h2 : ‖y‖ ≤ ‖((t, y) : SlabPoint k)‖ := le_max_right ‖t‖ ‖y‖
      exact (h1.trans h2).trans hnorm
    have hR₀_lt : R₀ < R := by linarith [le_max_left R₀ 0]
    exact abs_lt.mp (lt_of_le_of_lt hy_le hR₀_lt)
  -- Cap O to Ocap := O ∩ boxSlab l (-R) R, which has the SAME slabInterior and end sections!
  let Ocap : Set (SlabPoint k) := O ∩ boxSlab l (fun _ => -R) (fun _ => R)
  have hOcap_open : IsOpen Ocap := hO.1.inter (isOpen_boxSlab l _ _)
  have hOcap_bdd : IsBoundedOpenSlab k l Ocap :=
    ⟨hOcap_open, hO.2.subset (Set.inter_subset_inter_left _ Set.inter_subset_left)⟩
  have hslab_eq : slabInterior l Ocap = slabInterior l O := by
    ext p; constructor
    · rintro ⟨⟨hpO, _⟩, hpI⟩; exact ⟨hpO, hpI⟩
    · rintro ⟨hpO, hpI⟩
      exact ⟨⟨hpO, hO_sub_box p ⟨hpO, ⟨hpI.1.1.le, hpI.1.2.le⟩, Set.mem_univ _⟩⟩, hpI⟩
  have hf_cap : tsupport f.toFun ⊆ sectionAt Ocap 0 := fun y hy =>
    ⟨f.tsupport_subset hy, hO_sub_box (0, y) ⟨f.tsupport_subset hy, ⟨le_rfl, hl.le⟩, Set.mem_univ _⟩⟩
  have hg_cap : tsupport g.toFun ⊆ sectionAt Ocap l := fun y hy =>
    ⟨g.tsupport_subset hy, hO_sub_box (l, y) ⟨g.tsupport_subset hy, ⟨hl.le, le_rfl⟩, Set.mem_univ _⟩⟩
  let fC : TestFnPlane k (sectionAt Ocap 0) := ⟨f.toFun, f.contDiff, f.hasCompactSupport, hf_cap⟩
  let gC : TestFnPlane k (sectionAt Ocap l) := ⟨g.toFun, g.contDiff, g.hasCompactSupport, hg_cap⟩
  have hfB_sub : tsupport f.toFun ⊆ openBox (fun _ => -R) (fun _ => R) := fun y hy => by
    have := (hf_cap hy).2; simpa [boxSlab] using this.2
  have hgB_sub : tsupport g.toFun ⊆ openBox (fun _ => -R) (fun _ => R) := fun y hy => by
    have := (hg_cap hy).2; simpa [boxSlab] using this.2
  -- Show endPairing O f g = endPairing Ocap fC gC (since slabInterior l Ocap = slabInterior l O!)
  have heq_cap : endPairing hl hE hO.1 f g = endPairing hl hE hOcap_open fC gC := by
    obtain ⟨η₀, hη₀⟩ := SobolevTrace.exists_endLifting hl (Or.inl rfl) hOcap_open fC
    obtain ⟨ηₗ, hηₗ⟩ := SobolevTrace.exists_endLifting hl (Or.inr rfl) hOcap_open gC
    let u₀C := SobolevTrace.dirichletCorrOf hl hE ⟨η₀, hη₀.1, hη₀.2.1, hη₀.2.2.1⟩
    let uₗC := SobolevTrace.dirichletCorrOf hl hE ⟨ηₗ, hηₗ.1, hηₗ.2.1, hηₗ.2.2.1⟩
    have hu₀C := SobolevTrace.dirichletCorrOf_spec hl hE ⟨η₀, hη₀.1, hη₀.2.1, hη₀.2.2.1⟩
    have huₗC := SobolevTrace.dirichletCorrOf_spec hl hE ⟨ηₗ, hηₗ.1, hηₗ.2.1, hηₗ.2.2.1⟩
    have hη₀O : IsEndLifting k l O 0 f.toFun η₀ :=
      ⟨hη₀.1, hη₀.2.1, hη₀.2.2.1.trans Set.inter_subset_left, hη₀.2.2.2.1, hη₀.2.2.2.2.1, hη₀.2.2.2.2.2⟩
    have hηₗO : IsEndLifting k l O l g.toFun ηₗ :=
      ⟨hηₗ.1, hηₗ.2.1, hηₗ.2.2.1.trans Set.inter_subset_left, hηₗ.2.2.2.1, hηₗ.2.2.2.2.1, hηₗ.2.2.2.2.2⟩
    let u₀O := embedH10CLM (Set.inter_subset_left : Ocap ⊆ O) u₀C
    let uₗO := embedH10CLM (Set.inter_subset_left : Ocap ⊆ O) uₗC
    have hu₀O : IsDirichletCorrection k E l O η₀ u₀O := fun v => by
      let vC : SlabTestFn k (slabInterior l Ocap) :=
        ⟨v.toFun, v.contDiff, v.hasCompactSupport, by rw [hslab_eq]; exact v.tsupport_subset⟩
      have hv_eq : toH10 v = embedH10CLM (Set.inter_subset_left : Ocap ⊆ O) (toH10 vC) := by
        rw [embedH10CLM_toH10]; rfl
      rw [hv_eq, energyForm_embedH10CLM, hu₀C vC]
    have huₗO : IsDirichletCorrection k E l O ηₗ uₗO := fun v => by
      let vC : SlabTestFn k (slabInterior l Ocap) :=
        ⟨v.toFun, v.contDiff, v.hasCompactSupport, by rw [hslab_eq]; exact v.tsupport_subset⟩
      have hv_eq : toH10 v = embedH10CLM (Set.inter_subset_left : Ocap ⊆ O) (toH10 vC) := by
        rw [embedH10CLM_toH10]; rfl
      rw [hv_eq, energyForm_embedH10CLM, huₗC vC]
    rw [endPairing_eq hl hE hO.1 f g hη₀O hηₗO hu₀O huₗO,
      endPairing_eq hl hE hOcap_open fC gC hη₀ hηₗ hu₀C huₗC,
      energyForm_embedH10CLM]
  rw [heq_cap]
  have hmono := endPairing_mono hl hE (Set.inter_subset_right : Ocap ⊆ boxSlab l (fun _ => -R) (fun _ => R))
    hOcap_bdd (isBoundedOpenSlab_boxSlab hl hab) fC gC hf hg
  let fB : TestFnPlane k (openBox (fun _ => -R) (fun _ => R)) :=
    ⟨f.toFun, f.contDiff, f.hasCompactSupport, hfB_sub⟩
  let gB : TestFnPlane k (openBox (fun _ => -R) (fun _ => R)) :=
    ⟨g.toFun, g.contDiff, g.hasCompactSupport, hgB_sub⟩
  have hbox_eq := box_endPairing_eq_tsum hl hE hab fB gB
  have heq_rhs :
      endPairing hl hE (isOpen_boxSlab l (fun _ => -R) (fun _ => R))
        ⟨fC.toFun, fC.contDiff, fC.hasCompactSupport, fun _ hy => (fC.tsupport_subset hy).2⟩
        ⟨gC.toFun, gC.contDiff, gC.hasCompactSupport, fun _ hy => (gC.tsupport_subset hy).2⟩ =
      ∑' j : Fin k → ℕ, gFunc E l (boxFreq (fun _ => -R) (fun _ => R) j) *
        boxCoeff (fun _ => -R) (fun _ => R) fU.toFun j *
        boxCoeff (fun _ => -R) (fun _ => R) gU.toFun j := by
    convert hbox_eq using 2
  linarith

/-- Signed free-kernel domination of `endPairing`:
`|endPairing O f g| ≤ ∫ y, |g(y)| * ∫ y', K_l(y - y') * |f(y')|`. -/
theorem abs_endPairing_le_freeKernel {k : ℕ} (hk : 1 ≤ k) {E l : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) {O : Set (SlabPoint k)} (hO : IsBoundedOpenSlab k l O)
    (f : TestFnPlane k (sectionAt O 0)) (g : TestFnPlane k (sectionAt O l)) :
    |endPairing hl hE hO.1 f g| ≤
      ∫ y : Euc k, |g.toFun y| * ∫ y' : Euc k, freeKernel k E l (y - y') * |f.toFun y'| := by
  have hS0_open : IsOpen (sectionAt O 0) :=
    hO.1.preimage (continuous_const.prodMk continuous_id)
  have hSl_open : IsOpen (sectionAt O l) :=
    hO.1.preimage (continuous_const.prodMk continuous_id)
  obtain ⟨χf, hχf_bd, hχf_one⟩ :=
    exists_smooth_cutoff_on_compact f.hasCompactSupport hS0_open f.tsupport_subset
  obtain ⟨χg, hχg_bd, hχg_one⟩ :=
    exists_smooth_cutoff_on_compact g.hasCompactSupport hSl_open g.tsupport_subset
  -- For δ > 0, let a_δ(y) = χf(y) * √(f(y)² + δ²), b_δ(y) = χg(y) * √(g(y)² + δ²)
  have hstep : ∀ δ : ℝ, 0 < δ →
      |endPairing hl hE hO.1 f g| ≤
        ∫ y : Euc k, (χg.toFun y * Real.sqrt ((g.toFun y) ^ 2 + δ ^ 2)) *
          ∫ y' : Euc k, freeKernel k E l (y - y') * (χf.toFun y' * Real.sqrt ((f.toFun y') ^ 2 + δ ^ 2)) := by
    intro δ hδ
    have hcd_sqf : ContDiff ℝ (∞ : WithTop ℕ∞) (fun y => Real.sqrt ((f.toFun y) ^ 2 + δ ^ 2)) :=
      ContDiff.sqrt ((f.contDiff.pow 2).add contDiff_const) (fun y => by positivity)
    have hcd_sqg : ContDiff ℝ (∞ : WithTop ℕ∞) (fun y => Real.sqrt ((g.toFun y) ^ 2 + δ ^ 2)) :=
      ContDiff.sqrt ((g.contDiff.pow 2).add contDiff_const) (fun y => by positivity)
    let af : TestFnPlane k (sectionAt O 0) :=
      ⟨fun y => χf.toFun y * Real.sqrt ((f.toFun y) ^ 2 + δ ^ 2),
        χf.contDiff.mul hcd_sqf, χf.hasCompactSupport.mul_right,
        (tsupport_mul_subset_left (f := χf.toFun)).trans χf.tsupport_subset⟩
    let bg : TestFnPlane k (sectionAt O l) :=
      ⟨fun y => χg.toFun y * Real.sqrt ((g.toFun y) ^ 2 + δ ^ 2),
        χg.contDiff.mul hcd_sqg, χg.hasCompactSupport.mul_right,
        (tsupport_mul_subset_left (f := χg.toFun)).trans χg.tsupport_subset⟩
    have haf_ge : ∀ y, |f.toFun y| ≤ af.toFun y := fun y => by
      by_cases hy : y ∈ tsupport f.toFun
      · simp only [af, hχf_one y hy, one_mul]
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg δ])
      · rw [image_eq_zero_of_notMem_tsupport hy, abs_zero]
        exact mul_nonneg (hχf_bd y).1 (Real.sqrt_nonneg _)
    have hbg_ge : ∀ y, |g.toFun y| ≤ bg.toFun y := fun y => by
      by_cases hy : y ∈ tsupport g.toFun
      · simp only [bg, hχg_one y hy, one_mul]
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg δ])
      · rw [image_eq_zero_of_notMem_tsupport hy, abs_zero]
        exact mul_nonneg (hχg_bd y).1 (Real.sqrt_nonneg _)
    let fp : TestFnPlane k (sectionAt O 0) :=
      ⟨fun y => (1 / 2 : ℝ) * (af.toFun y + f.toFun y),
        contDiff_const.mul (af.contDiff.add f.contDiff),
        (af.hasCompactSupport.add f.hasCompactSupport).mul_left,
        (tsupport_mul_subset_right.trans (tsupport_add _ _)).trans
          (Set.union_subset af.tsupport_subset f.tsupport_subset)⟩
    let fm : TestFnPlane k (sectionAt O 0) :=
      ⟨fun y => (1 / 2 : ℝ) * (af.toFun y - f.toFun y),
        contDiff_const.mul (af.contDiff.sub f.contDiff),
        (af.hasCompactSupport.sub f.hasCompactSupport).mul_left,
        (tsupport_mul_subset_right.trans (tsupport_sub _ _)).trans
          (Set.union_subset af.tsupport_subset f.tsupport_subset)⟩
    let gp : TestFnPlane k (sectionAt O l) :=
      ⟨fun y => (1 / 2 : ℝ) * (bg.toFun y + g.toFun y),
        contDiff_const.mul (bg.contDiff.add g.contDiff),
        (bg.hasCompactSupport.add g.hasCompactSupport).mul_left,
        (tsupport_mul_subset_right.trans (tsupport_add _ _)).trans
          (Set.union_subset bg.tsupport_subset g.tsupport_subset)⟩
    let gm : TestFnPlane k (sectionAt O l) :=
      ⟨fun y => (1 / 2 : ℝ) * (bg.toFun y - g.toFun y),
        contDiff_const.mul (bg.contDiff.sub g.contDiff),
        (bg.hasCompactSupport.sub g.hasCompactSupport).mul_left,
        (tsupport_mul_subset_right.trans (tsupport_sub _ _)).trans
          (Set.union_subset bg.tsupport_subset g.tsupport_subset)⟩
    have hfp_nn : ∀ y, 0 ≤ fp.toFun y := fun y => by
      have := (abs_le.mp (haf_ge y)).1; dsimp [fp]; linarith
    have hfm_nn : ∀ y, 0 ≤ fm.toFun y := fun y => by
      have := (abs_le.mp (haf_ge y)).2; dsimp [fm]; linarith
    have hgp_nn : ∀ y, 0 ≤ gp.toFun y := fun y => by
      have := (abs_le.mp (hbg_ge y)).1; dsimp [gp]; linarith
    have hgm_nn : ∀ y, 0 ≤ gm.toFun y := fun y => by
      have := (abs_le.mp (hbg_ge y)).2; dsimp [gm]; linarith
    have hadd_f : ∀ g' : TestFnPlane k (sectionAt O l),
        endPairing hl hE hO.1 fp g' + endPairing hl hE hO.1 fm g' = endPairing hl hE hO.1 af g' := by
      intro g'
      rw [← endPairing_add_left hl hE hO.1 fp fm g']
      congr 1; ext y; simp [fp, fm]; ring
    have hsub_f : ∀ g' : TestFnPlane k (sectionAt O l),
        endPairing hl hE hO.1 fp g' - endPairing hl hE hO.1 fm g' = endPairing hl hE hO.1 f g' := by
      intro g'
      have h1 : endPairing hl hE hO.1 f g' + endPairing hl hE hO.1 fm g' = endPairing hl hE hO.1 fp g' := by
        rw [← endPairing_add_left hl hE hO.1 f fm g']
        congr 1; ext y; simp [fp, fm]; ring
      linarith
    have hadd_g : ∀ f' : TestFnPlane k (sectionAt O 0),
        endPairing hl hE hO.1 f' gp + endPairing hl hE hO.1 f' gm = endPairing hl hE hO.1 f' bg := by
      intro f'
      rw [← endPairing_add_right hl hE hO.1 f' gp gm]
      congr 1; ext y; simp [gp, gm]; ring
    have hsub_g : ∀ f' : TestFnPlane k (sectionAt O 0),
        endPairing hl hE hO.1 f' gp - endPairing hl hE hO.1 f' gm = endPairing hl hE hO.1 f' g := by
      intro f'
      have h1 : endPairing hl hE hO.1 f' g + endPairing hl hE hO.1 f' gm = endPairing hl hE hO.1 f' gp := by
        rw [← endPairing_add_right hl hE hO.1 f' g gm]
        congr 1; ext y; simp [gp, gm]; ring
      linarith
    have hpp := endPairing_nonneg hl hE hO fp gp hfp_nn hgp_nn
    have hpm := endPairing_nonneg hl hE hO fp gm hfp_nn hgm_nn
    have hmp := endPairing_nonneg hl hE hO fm gp hfm_nn hgp_nn
    have hmm := endPairing_nonneg hl hE hO fm gm hfm_nn hgm_nn
    have hEq_fg : endPairing hl hE hO.1 f g =
        (endPairing hl hE hO.1 fp gp + endPairing hl hE hO.1 fm gm) -
        (endPairing hl hE hO.1 fp gm + endPairing hl hE hO.1 fm gp) := by
      rw [← hsub_g f, ← hsub_f gp, ← hsub_f gm]; ring
    have hEq_ab : endPairing hl hE hO.1 af bg =
        (endPairing hl hE hO.1 fp gp + endPairing hl hE hO.1 fm gm) +
        (endPairing hl hE hO.1 fp gm + endPairing hl hE hO.1 fm gp) := by
      rw [← hadd_g af, ← hadd_f gp, ← hadd_f gm]; ring
    have habs_le : |endPairing hl hE hO.1 f g| ≤ endPairing hl hE hO.1 af bg := by
      rw [hEq_fg, hEq_ab, abs_le]; constructor <;> linarith
    exact habs_le.trans (endPairing_le_freeKernel_nonneg hk hl hE hO af bg
      (fun y => mul_nonneg (hχf_bd y).1 (Real.sqrt_nonneg _))
      (fun y => mul_nonneg (hχg_bd y).1 (Real.sqrt_nonneg _))).2
  -- Let δ → 0⁺ via dominated convergence!
  have hsqrt_le : ∀ (a δ : ℝ), 0 ≤ δ → Real.sqrt (a ^ 2 + δ ^ 2) ≤ |a| + δ := fun a δ hδ => by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ |a| + δ)]
    exact Real.sqrt_le_sqrt (by rw [add_sq, sq_abs]; nlinarith [abs_nonneg a])
  have hlim_in : ∀ y : Euc k,
      Tendsto (fun δ : ℝ => ∫ y' : Euc k, freeKernel k E l (y - y') *
          (χf.toFun y' * Real.sqrt ((f.toFun y') ^ 2 + δ ^ 2)))
        (𝓝[>] 0) (𝓝 (∫ y' : Euc k, freeKernel k E l (y - y') * |f.toFun y'|)) := by
    intro y
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun y' : Euc k => freeKernel k E l 0 * (|f.toFun y'| + χf.toFun y')) ?_ ?_ ?_ ?_
    · refine Eventually.of_forall fun δ => ?_
      exact (((continuous_freeKernel hl hE).comp (continuous_const.sub continuous_id)).mul
        (χf.contDiff.continuous.mul
          (Real.continuous_sqrt.comp ((f.contDiff.continuous.pow 2).add continuous_const)))).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with δ hδ
      refine Eventually.of_forall fun y' => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (hχf_bd y').1, abs_of_nonneg (Real.sqrt_nonneg _)]
      refine mul_le_mul (freeKernel_le_zero hl hE (y - y')) ?_ (mul_nonneg (hχf_bd y').1 (Real.sqrt_nonneg _))
        (freeKernel_zero_pos hl hE).le
      calc χf.toFun y' * Real.sqrt ((f.toFun y') ^ 2 + δ ^ 2)
          ≤ χf.toFun y' * (|f.toFun y'| + δ) :=
            mul_le_mul_of_nonneg_left (hsqrt_le _ _ hδ.1.le) (hχf_bd y').1
        _ = χf.toFun y' * |f.toFun y'| + δ * χf.toFun y' := by ring
        _ ≤ 1 * |f.toFun y'| + 1 * χf.toFun y' :=
            add_le_add (mul_le_mul_of_nonneg_right (hχf_bd y').2 (abs_nonneg _))
              (mul_le_mul_of_nonneg_right hδ.2.le (hχf_bd y').1)
        _ = |f.toFun y'| + χf.toFun y' := by ring
    · exact ((f.contDiff.continuous.abs.integrable_of_hasCompactSupport
        (f.hasCompactSupport.comp_left abs_zero)).add
        (χf.contDiff.continuous.integrable_of_hasCompactSupport χf.hasCompactSupport)).const_mul _
    · refine Eventually.of_forall fun y' => ?_
      have h1 : Tendsto (fun δ : ℝ => χf.toFun y' * Real.sqrt ((f.toFun y') ^ 2 + δ ^ 2))
          (𝓝[>] 0) (𝓝 (χf.toFun y' * Real.sqrt ((f.toFun y') ^ 2 + 0 ^ 2))) :=
        (continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2)))).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hval : χf.toFun y' * Real.sqrt ((f.toFun y') ^ 2 + 0 ^ 2) = |f.toFun y'| := by
        rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]
        by_cases hy' : y' ∈ tsupport f.toFun
        · rw [hχf_one y' hy', one_mul]
        · rw [image_eq_zero_of_notMem_tsupport hy', abs_zero, mul_zero]
      rw [hval] at h1
      exact h1.const_mul _
  set C_f : ℝ := freeKernel k E l 0 * ∫ y' : Euc k, (|f.toFun y'| + χf.toFun y')
  have hlim_out :
      Tendsto (fun δ : ℝ => ∫ y : Euc k, (χg.toFun y * Real.sqrt ((g.toFun y) ^ 2 + δ ^ 2)) *
          ∫ y' : Euc k, freeKernel k E l (y - y') * (χf.toFun y' * Real.sqrt ((f.toFun y') ^ 2 + δ ^ 2)))
        (𝓝[>] 0) (𝓝 (∫ y : Euc k, |g.toFun y| * ∫ y' : Euc k, freeKernel k E l (y - y') * |f.toFun y'|)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun y : Euc k => (|g.toFun y| + χg.toFun y) * C_f) ?_ ?_ ?_ ?_
    · refine Eventually.of_forall fun δ => ?_
      have hcin : Continuous (fun y : Euc k => ∫ y' : Euc k, freeKernel k E l (y - y') *
          (χf.toFun y' * Real.sqrt ((f.toFun y') ^ 2 + δ ^ 2))) := by
        refine MeasureTheory.continuous_of_dominated
          (bound := fun y' : Euc k => freeKernel k E l 0 *
            (χf.toFun y' * Real.sqrt ((f.toFun y') ^ 2 + δ ^ 2))) ?_ ?_ ?_ ?_
        · intro y
          exact (((continuous_freeKernel hl hE).comp (continuous_const.sub continuous_id)).mul
            (χf.contDiff.continuous.mul
              (Real.continuous_sqrt.comp ((f.contDiff.continuous.pow 2).add continuous_const)))).aestronglyMeasurable
        · intro y
          refine Eventually.of_forall fun y' => ?_
          rw [Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (mul_nonneg (hχf_bd y').1 (Real.sqrt_nonneg _))]
          exact mul_le_mul_of_nonneg_right (freeKernel_le_zero hl hE (y - y'))
            (mul_nonneg (hχf_bd y').1 (Real.sqrt_nonneg _))
        · exact ((χf.contDiff.continuous.mul
            (Real.continuous_sqrt.comp ((f.contDiff.continuous.pow 2).add continuous_const))).integrable_of_hasCompactSupport
            χf.hasCompactSupport.mul_right).const_mul _
        · refine Eventually.of_forall fun y' => ?_
          exact ((continuous_freeKernel hl hE).comp (continuous_id.sub continuous_const)).mul continuous_const
      exact ((χg.contDiff.continuous.mul
        (Real.continuous_sqrt.comp ((g.contDiff.continuous.pow 2).add continuous_const))).mul hcin).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with δ hδ
      refine Eventually.of_forall fun y => ?_
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (mul_nonneg (hχg_bd y).1 (Real.sqrt_nonneg _))]
      have h1 : χg.toFun y * Real.sqrt ((g.toFun y) ^ 2 + δ ^ 2) ≤ |g.toFun y| + χg.toFun y := by
        calc χg.toFun y * Real.sqrt ((g.toFun y) ^ 2 + δ ^ 2)
            ≤ χg.toFun y * (|g.toFun y| + δ) :=
              mul_le_mul_of_nonneg_left (hsqrt_le _ _ hδ.1.le) (hχg_bd y).1
          _ = χg.toFun y * |g.toFun y| + δ * χg.toFun y := by ring
          _ ≤ 1 * |g.toFun y| + 1 * χg.toFun y :=
              add_le_add (mul_le_mul_of_nonneg_right (hχg_bd y).2 (abs_nonneg _))
                (mul_le_mul_of_nonneg_right hδ.2.le (hχg_bd y).1)
          _ = |g.toFun y| + χg.toFun y := by ring
      have h2 : |∫ y' : Euc k, freeKernel k E l (y - y') *
          (χf.toFun y' * Real.sqrt ((f.toFun y') ^ 2 + δ ^ 2))| ≤ C_f := by
        calc |∫ y' : Euc k, freeKernel k E l (y - y') *
              (χf.toFun y' * Real.sqrt ((f.toFun y') ^ 2 + δ ^ 2))|
            ≤ ∫ y' : Euc k, |freeKernel k E l (y - y') *
              (χf.toFun y' * Real.sqrt ((f.toFun y') ^ 2 + δ ^ 2))| := abs_integral_le_integral_abs
          _ ≤ ∫ y' : Euc k, freeKernel k E l 0 * (|f.toFun y'| + χf.toFun y') := by
              refine integral_mono
                ((((continuous_freeKernel hl hE).comp (continuous_const.sub continuous_id)).mul
                  (χf.contDiff.continuous.mul
                    (Real.continuous_sqrt.comp ((f.contDiff.continuous.pow 2).add continuous_const)))).integrable_of_hasCompactSupport
                  χf.hasCompactSupport.mul_right.mul_left).norm
                (((f.contDiff.continuous.abs.integrable_of_hasCompactSupport
                  (f.hasCompactSupport.comp_left abs_zero)).add
                  (χf.contDiff.continuous.integrable_of_hasCompactSupport χf.hasCompactSupport)).const_mul _)
                fun y' => ?_
              rw [abs_mul, abs_of_nonneg (mul_nonneg (hχf_bd y').1 (Real.sqrt_nonneg _))]
              refine mul_le_mul (freeKernel_le_zero hl hE (y - y')) ?_
                (mul_nonneg (hχf_bd y').1 (Real.sqrt_nonneg _))
                (freeKernel_zero_pos hl hE).le
              calc χf.toFun y' * Real.sqrt ((f.toFun y') ^ 2 + δ ^ 2)
                  ≤ χf.toFun y' * (|f.toFun y'| + δ) :=
                    mul_le_mul_of_nonneg_left (hsqrt_le _ _ hδ.1.le) (hχf_bd y').1
                _ ≤ 1 * |f.toFun y'| + 1 * χf.toFun y' := by
                    have := mul_le_mul_of_nonneg_right (hχf_bd y').2 (abs_nonneg (f.toFun y'))
                    have := mul_le_mul_of_nonneg_right hδ.2.le (hχf_bd y').1
                    linarith
                _ = |f.toFun y'| + χf.toFun y' := by ring
          _ = C_f := integral_const_mul _ _
      exact mul_le_mul h1 h2 (abs_nonneg _) (add_nonneg (abs_nonneg _) (hχg_bd y).1)
    · exact ((g.contDiff.continuous.abs.integrable_of_hasCompactSupport
        (g.hasCompactSupport.comp_left abs_zero)).add
        (χg.contDiff.continuous.integrable_of_hasCompactSupport χg.hasCompactSupport)).mul_const C_f
    · refine Eventually.of_forall fun y => ?_
      have h1 : Tendsto (fun δ : ℝ => χg.toFun y * Real.sqrt ((g.toFun y) ^ 2 + δ ^ 2))
          (𝓝[>] 0) (𝓝 |g.toFun y|) := by
        have h' : Tendsto (fun δ : ℝ => χg.toFun y * Real.sqrt ((g.toFun y) ^ 2 + δ ^ 2))
            (𝓝[>] 0) (𝓝 (χg.toFun y * Real.sqrt ((g.toFun y) ^ 2 + 0 ^ 2))) :=
          (continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2)))).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have hval : χg.toFun y * Real.sqrt ((g.toFun y) ^ 2 + 0 ^ 2) = |g.toFun y| := by
          rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]
          by_cases hy : y ∈ tsupport g.toFun
          · rw [hχg_one y hy, one_mul]
          · rw [image_eq_zero_of_notMem_tsupport hy, abs_zero, mul_zero]
        rwa [hval] at h'
      exact h1.mul (hlim_in y)
  refine ge_of_tendsto hlim_out ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact hstep δ hδ

/-! ## 3. Existence & uniqueness of `transmissionOp` and `fullSlabOp` -/

lemma sectionAt_isOpen_and_finite {k : ℕ} {l t : ℝ} {O : Set (SlabPoint k)}
    (hO : IsBoundedOpenSlab k l O) (ht : t ∈ Set.Icc (0 : ℝ) l) :
    IsOpen (sectionAt O t) ∧ volume (sectionAt O t) < ⊤ := by
  refine ⟨hO.1.preimage (continuous_const.prodMk continuous_id), ?_⟩
  obtain ⟨R, hR⟩ := hO.2.subset_closedBall ((0 : ℝ), (0 : Euc k))
  have hsub : sectionAt O t ⊆ Metric.closedBall (0 : Euc k) R := fun y hy => by
    have h1 : ‖((t, y) : SlabPoint k)‖ ≤ R := by
      have hmem := hR ⟨hy, ht, Set.mem_univ _⟩
      rw [Metric.mem_closedBall, show ((0 : ℝ), (0 : Euc k)) = (0 : SlabPoint k) from rfl, dist_zero_right] at hmem
      exact hmem
    have h2 : ‖y‖ ≤ ‖((t, y) : SlabPoint k)‖ := le_max_right ‖t‖ ‖y‖
    simpa [Metric.mem_closedBall, dist_zero_right] using h2.trans h1
  exact lt_of_le_of_lt (measure_mono hsub) measure_closedBall_lt_top

/-- Cauchy–Schwarz L¹-by-L² bound on a section of finite measure. -/
lemma integral_abs_le_sqrt_area_mul_norm {k : ℕ} {S : Set (Euc k)}
    (hS_fin : volume S < ⊤) (hS_meas : MeasurableSet S) (f : L2Section k S) :
    Integrable (fun y : Euc k => |(f : Euc k → ℝ) y|) ∧
    ∫ y : Euc k, |(f : Euc k → ℝ) y| ≤ Real.sqrt (volume S).toReal * ‖f‖ := by
  have hind_memLp : MemLp (S.indicator (fun _ : Euc k => (1 : ℝ))) 2 volume :=
    memLp_indicator_const 2 hS_meas.nullMeasurableSet (1 : ℝ) (Or.inr hS_fin.ne)
  have hf_memLp : MemLp (f : Euc k → ℝ) 2 volume := Lp.memLp (f : L2Plane k)
  have hint_abs : Integrable (fun y : Euc k => |(f : Euc k → ℝ) y|) := by
    have h1 := hf_memLp.abs.integrable_mul hind_memLp
    refine h1.congr ?_
    filter_upwards [f.2] with y hy
    by_cases hyS : y ∈ S
    · simp [hyS]
    · simp [hyS, hy hyS]
  refine ⟨hint_abs, ?_⟩
  let g1 : L2Plane k := hind_memLp.toLp (S.indicator fun _ => (1 : ℝ))
  let fa : L2Plane k := hf_memLp.abs.toLp |(f : Euc k → ℝ)|
  have hinner : ∫ y : Euc k, |(f : Euc k → ℝ) y| = ⟪g1, fa⟫ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [f.2, MemLp.coeFn_toLp hind_memLp, MemLp.coeFn_toLp hf_memLp.abs] with y hy hg1 hfa
    rw [hg1, hfa]; simp only [RCLike.inner_apply, conj_trivial, Pi.abs_apply]
    by_cases hyS : y ∈ S
    · simp [hyS]
    · simp [hyS, hy hyS]
  have hg1_norm : ‖g1‖ = Real.sqrt (volume S).toReal := by
    have hsq : ‖g1‖ ^ 2 = (volume S).toReal := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have hae : (fun y => ⟪(g1 : Euc k → ℝ) y, (g1 : Euc k → ℝ) y⟫) =ᵐ[volume]
          S.indicator (fun _ => (1 : ℝ)) := by
        filter_upwards [MemLp.coeFn_toLp hind_memLp] with y hy
        rw [hy]; by_cases hyS : y ∈ S <;> simp [hyS]
      rw [integral_congr_ae hae, integral_indicator_const _ hS_meas, smul_eq_mul, Measure.real, mul_one]
    rw [← Real.sqrt_sq (norm_nonneg g1), hsq]
  have hfa_norm : ‖fa‖ = ‖f‖ := by
    have hsq : ‖fa‖ ^ 2 = ‖f‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, inner_L2Section_eq]
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp hf_memLp.abs] with y hy
      rw [hy]; simp only [RCLike.inner_apply, conj_trivial, Pi.abs_apply, ← sq, sq_abs]
    nlinarith [norm_nonneg fa, norm_nonneg f]
  rw [hinner, ← hg1_norm, ← hfa_norm]
  exact (le_abs_self _).trans (abs_real_inner_le_norm g1 fa)

def testFnAdd {k : ℕ} {S : Set (Euc k)} (a b : TestFnPlane k S) : TestFnPlane k S :=
  ⟨a.toFun + b.toFun, a.contDiff.add b.contDiff,
    a.hasCompactSupport.add b.hasCompactSupport,
    (tsupport_add _ _).trans (Set.union_subset a.tsupport_subset b.tsupport_subset)⟩

def testFnSmul {k : ℕ} {S : Set (Euc k)} (c : ℝ) (a : TestFnPlane k S) : TestFnPlane k S :=
  ⟨c • a.toFun, contDiff_const.smul a.contDiff,
    a.hasCompactSupport.smul_left (f := fun _ => c),
    (tsupport_smul_subset_right (fun _ => c) _).trans a.tsupport_subset⟩

private lemma toL2Section_add_helper {k : ℕ} {S : Set (Euc k)} (a b : TestFnPlane k S) :
    toL2Section (testFnAdd a b) = toL2Section a + toL2Section b := by
  have hval : (toL2Section (testFnAdd a b) : L2Plane k) = (toL2Section a : L2Plane k) + (toL2Section b : L2Plane k) := by
    refine Lp.ext ?_
    filter_upwards [toL2Section_coeFn (testFnAdd a b),
      Lp.coeFn_add (toL2Section a : L2Plane k) (toL2Section b : L2Plane k),
      toL2Section_coeFn a, toL2Section_coeFn b] with y h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, h3, h4]; rfl
  exact Subtype.ext hval

private lemma toL2Section_smul_helper {k : ℕ} {S : Set (Euc k)} (c : ℝ) (a : TestFnPlane k S) :
    toL2Section (testFnSmul c a) = c • toL2Section a := by
  have hval : (toL2Section (testFnSmul c a) : L2Plane k) = c • (toL2Section a : L2Plane k) := by
    refine Lp.ext ?_
    filter_upwards [toL2Section_coeFn (testFnSmul c a),
      Lp.coeFn_smul c (toL2Section a : L2Plane k),
      toL2Section_coeFn a] with y h1 h2 h3
    rw [h1, h2, Pi.smul_apply, h3]; rfl
  exact Subtype.ext hval

private lemma toL2Section_injective {k : ℕ} {S : Set (Euc k)} :
    Function.Injective (toL2Section (k := k) (S := S)) := by
  intro a b h
  have hae : a.toFun =ᵐ[volume] b.toFun :=
    (toL2Section_coeFn a).symm.trans (by rw [h]; exact toL2Section_coeFn b)
  ext y
  exact congr_fun (a.contDiff.continuous.ae_eq_iff_eq volume b.contDiff.continuous |>.mp hae) y

/-- Helper: any bounded bilinear pairing `B` on `TestFnPlane k S₁ × TestFnPlane k S₂`
(`S₁, S₂` open) extends uniquely to a continuous linear operator `T : L2Section k S₁ →L[ℝ] L2Section k S₂`
with `⟪toL2Section g, T (toL2Section f)⟫ = B f g` and `‖T‖ ≤ C`. -/
lemma existsUnique_clm_of_testFnPairing {k : ℕ} {S₁ S₂ : Set (Euc k)}
    (hS₁ : IsOpen S₁) (hS₂ : IsOpen S₂)
    (B : TestFnPlane k S₁ → TestFnPlane k S₂ → ℝ)
    (C : ℝ) (hC : 0 ≤ C)
    (hadd₁ : ∀ f₁ f₂ g, B (testFnAdd f₁ f₂) g = B f₁ g + B f₂ g)
    (hsmul₁ : ∀ c f g, B (testFnSmul c f) g = c * B f g)
    (hadd₂ : ∀ f g₁ g₂, B f (testFnAdd g₁ g₂) = B f g₁ + B f g₂)
    (hsmul₂ : ∀ c f g, B f (testFnSmul c g) = c * B f g)
    (hbound : ∀ f g, |B f g| ≤ C * ‖toL2Section f‖ * ‖toL2Section g‖) :
    ∃! T : L2Section k S₁ →L[ℝ] L2Section k S₂,
      ∀ f g, ⟪toL2Section g, T (toL2Section f)⟫ = B f g := by
  let toL2_add := @toL2Section_add_helper k
  let toL2_smul := @toL2Section_smul_helper k
  let toL2_inj := @toL2Section_injective k
  let mkSub : ∀ (S : Set (Euc k)), Submodule ℝ (L2Section k S) := fun S =>
    { carrier := Set.range (toL2Section (S := S))
      zero_mem' := by
        let z : TestFnPlane k S := ⟨0, contDiff_const, HasCompactSupport.zero, by simp⟩
        refine ⟨z, Subtype.ext (Lp.ext ((toL2Section_coeFn z).trans (Lp.coeFn_zero ℝ 2 volume).symm))⟩
      add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨_, toL2_add a b⟩
      smul_mem' := by rintro c _ ⟨a, rfl⟩; exact ⟨_, toL2_smul c a⟩ }
  let sub₁ := mkSub S₁
  let sub₂ := mkSub S₂
  let un₁ : sub₁ → TestFnPlane k S₁ := fun x => Classical.choose x.2
  let un₂ : sub₂ → TestFnPlane k S₂ := fun y => Classical.choose y.2
  have hun₁ : ∀ x : sub₁, toL2Section (un₁ x) = (x : L2Section k S₁) := fun x => Classical.choose_spec x.2
  have hun₂ : ∀ y : sub₂, toL2Section (un₂ y) = (y : L2Section k S₂) := fun y => Classical.choose_spec y.2
  have hun₁_add : ∀ x₁ x₂ : sub₁, un₁ (x₁ + x₂) = testFnAdd (un₁ x₁) (un₁ x₂) :=
    fun x₁ x₂ => toL2_inj (by rw [hun₁, toL2_add, hun₁, hun₁]; rfl)
  have hun₁_smul : ∀ (c : ℝ) (x : sub₁), un₁ (c • x) = testFnSmul c (un₁ x) :=
    fun c x => toL2_inj (by rw [hun₁, toL2_smul, hun₁]; rfl)
  have hun₂_add : ∀ y₁ y₂ : sub₂, un₂ (y₁ + y₂) = testFnAdd (un₂ y₁) (un₂ y₂) :=
    fun y₁ y₂ => toL2_inj (by rw [hun₂, toL2_add, hun₂, hun₂]; rfl)
  have hun₂_smul : ∀ (c : ℝ) (y : sub₂), un₂ (c • y) = testFnSmul c (un₂ y) :=
    fun c y => toL2_inj (by rw [hun₂, toL2_smul, hun₂]; rfl)
  have hdense₁ : DenseRange (sub₁.subtype : sub₁ → L2Section k S₁) := by
    rw [DenseRange, Metric.dense_iff]
    intro x r hr
    obtain ⟨f, _, hf⟩ := exists_testFnPlane_approx hS₁ x hr
    exact ⟨toL2Section f, by simpa [Metric.mem_ball, dist_eq_norm] using hf, ⟨⟨toL2Section f, ⟨f, rfl⟩⟩, rfl⟩⟩
  have hdense₂ : DenseRange (sub₂.subtype : sub₂ → L2Section k S₂) := by
    rw [DenseRange, Metric.dense_iff]
    intro x r hr
    obtain ⟨g, _, hg⟩ := exists_testFnPlane_approx hS₂ x hr
    exact ⟨toL2Section g, by simpa [Metric.mem_ball, dist_eq_norm] using hg, ⟨⟨toL2Section g, ⟨g, rfl⟩⟩, rfl⟩⟩
  let f_x : sub₁ → (sub₂ →ₗ[ℝ] ℝ) := fun x =>
    { toFun := fun y => B (un₁ x) (un₂ y)
      map_add' := fun y₁ y₂ => by rw [hun₂_add, hadd₂]
      map_smul' := fun c y => by rw [hun₂_smul, hsmul₂]; rfl }
  have hf_x_bound : ∀ (x : sub₁) (y : sub₂), ‖f_x x y‖ ≤ (C * ‖x‖) * ‖y‖ := fun x y => by
    change |B (un₁ x) (un₂ y)| ≤ C * ‖x‖ * ‖y‖
    have h1 := hbound (un₁ x) (un₂ y)
    rwa [hun₁ x, hun₂ y] at h1
  let ext_x : sub₁ → (L2Section k S₂ →L[ℝ] ℝ) := fun x =>
    extendLinFromDenseSubmodule sub₂ (f_x x)
  have hext_coe : ∀ (x : sub₁) (a : sub₂), ext_x x (a : L2Section k S₂) = B (un₁ x) (un₂ a) :=
    fun x a => extendLinFromDenseSubmodule_coe sub₂ hdense₂ (f_x x) (C * ‖x‖) (hf_x_bound x) a
  have hext_norm : ∀ x : sub₁, ‖ext_x x‖ ≤ C * ‖x‖ := fun x => by
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC (norm_nonneg x)) fun y => ?_
    refine (isClosed_le (continuous_norm.comp (ext_x x).continuous)
      (continuous_const.mul continuous_norm)).closure_subset_iff.mpr ?_
      (by rw [hdense₂.closure_eq]; trivial)
    rintro _ ⟨a, rfl⟩
    change ‖ext_x x (a : L2Section k S₂)‖ ≤ (C * ‖x‖) * ‖(a : L2Section k S₂)‖
    rw [hext_coe x a]
    exact hf_x_bound x a
  have hext_add : ∀ x₁ x₂ : sub₁, ext_x (x₁ + x₂) = ext_x x₁ + ext_x x₂ := fun x₁ x₂ => by
    refine clm_ext_on_testFnPlane hS₂ fun g => ?_
    let a : sub₂ := ⟨toL2Section g, ⟨g, rfl⟩⟩
    change ext_x (x₁ + x₂) (a : L2Section k S₂) =
      ext_x x₁ (a : L2Section k S₂) + ext_x x₂ (a : L2Section k S₂)
    rw [hext_coe, hext_coe, hext_coe, hun₁_add, hadd₁]
  have hext_smul : ∀ (c : ℝ) (x : sub₁), ext_x (c • x) = c • ext_x x := fun c x => by
    refine clm_ext_on_testFnPlane hS₂ fun g => ?_
    let a : sub₂ := ⟨toL2Section g, ⟨g, rfl⟩⟩
    change ext_x (c • x) (a : L2Section k S₂) = c * ext_x x (a : L2Section k S₂)
    rw [hext_coe, hext_coe, hun₁_smul, hsmul₁]
  let g_sub : sub₁ →ₗ[ℝ] L2Section k S₂ :=
    { toFun := fun x => (InnerProductSpace.toDual ℝ (L2Section k S₂)).symm (ext_x x)
      map_add' := fun x₁ x₂ => by rw [hext_add, map_add]
      map_smul' := fun c x => by rw [hext_smul, map_smul]; rfl }
  have hg_sub_bound : ∀ x : sub₁, ‖g_sub x‖ ≤ C * ‖x‖ := fun x => by
    change ‖(InnerProductSpace.toDual ℝ (L2Section k S₂)).symm (ext_x x)‖ ≤ C * ‖x‖
    rw [(InnerProductSpace.toDual ℝ (L2Section k S₂)).symm.norm_map]
    exact hext_norm x
  let T : L2Section k S₁ →L[ℝ] L2Section k S₂ :=
    extendLinFromDenseSubmodule sub₁ g_sub
  have hT_coe : ∀ fx : sub₁, T (fx : L2Section k S₁) = g_sub fx :=
    fun fx => extendLinFromDenseSubmodule_coe sub₁ hdense₁ g_sub C hg_sub_bound fx
  refine ⟨T, fun f g => ?_, fun T' hT' => ?_⟩
  · let fx : sub₁ := ⟨toL2Section f, ⟨f, rfl⟩⟩
    let gy : sub₂ := ⟨toL2Section g, ⟨g, rfl⟩⟩
    change ⟪(gy : L2Section k S₂), T (fx : L2Section k S₁)⟫ = B f g
    rw [hT_coe fx]
    have hdual : ⟪(gy : L2Section k S₂), g_sub fx⟫ = (ext_x fx) (gy : L2Section k S₂) := by
      rw [real_inner_comm]
      exact InnerProductSpace.toDual_symm_apply
    rw [hdual, hext_coe fx gy, toL2_inj (hun₁ fx), toL2_inj (hun₂ gy)]
  · refine clm_ext_on_testFnPlane hS₁ fun f => ?_
    apply ext_inner_left ℝ
    intro y
    have hclm := clm_ext_on_testFnPlane hS₂
      (A := InnerProductSpace.toDual ℝ (L2Section k S₂) (T' (toL2Section f)))
      (B := InnerProductSpace.toDual ℝ (L2Section k S₂) (T (toL2Section f)))
      fun g => by
        simp only [InnerProductSpace.toDual_apply_apply]
        rw [real_inner_comm, hT' f g, real_inner_comm]
        let fx : sub₁ := ⟨toL2Section f, ⟨f, rfl⟩⟩
        let gy : sub₂ := ⟨toL2Section g, ⟨g, rfl⟩⟩
        change B f g = ⟪(gy : L2Section k S₂), T (fx : L2Section k S₁)⟫
        rw [hT_coe fx]
        have hdual : ⟪(gy : L2Section k S₂), g_sub fx⟫ = (ext_x fx) (gy : L2Section k S₂) := by
          rw [real_inner_comm]
          exact InnerProductSpace.toDual_symm_apply
        rw [hdual, hext_coe fx gy, toL2_inj (hun₁ fx), toL2_inj (hun₂ gy)]
    have hy := congrArg (fun φ : L2Section k S₂ →L[ℝ] ℝ => φ y) hclm
    simpa [InnerProductSpace.toDual_apply_apply, real_inner_comm] using hy

/-- Existence and uniqueness of the transmission operator `T : L²(S_0) →L[ℝ] L²(S_l)`. -/
theorem existsUnique_isTransmissionOperator {k : ℕ} (hk : 1 ≤ k) {E l : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) {O : Set (SlabPoint k)} (hO : IsBoundedOpenSlab k l O) :
    ∃! T, IsTransmissionOperator k E l O T := by
  obtain ⟨hS0_open, hS0_fin⟩ := sectionAt_isOpen_and_finite hO ⟨le_rfl, hl.le⟩
  obtain ⟨hSl_open, hSl_fin⟩ := sectionAt_isOpen_and_finite hO ⟨hl.le, le_rfl⟩
  set C_op : ℝ := freeKernel k E l 0 * Real.sqrt (sectionArea O 0) * Real.sqrt (sectionArea O l)
  have hCop_nn : 0 ≤ C_op := by
    have := (freeKernel_zero_pos (k := k) hl hE).le; positivity
  have hend_bound : ∀ (f : TestFnPlane k (sectionAt O 0)) (g : TestFnPlane k (sectionAt O l)),
      |endPairing hl hE hO.1 f g| ≤ C_op * ‖toL2Section f‖ * ‖toL2Section g‖ := by
    intro f g
    have h1 := abs_endPairing_le_freeKernel hk hl hE hO f g
    have hf_L1 := (integral_abs_le_sqrt_area_mul_norm hS0_fin hS0_open.measurableSet (toL2Section f)).2
    have hg_L1 := (integral_abs_le_sqrt_area_mul_norm hSl_fin hSl_open.measurableSet (toL2Section g)).2
    have hf_eq : ∫ y' : Euc k, |f.toFun y'| =
        ∫ y' : Euc k, |((toL2Section f : L2Section k (sectionAt O 0)) : Euc k → ℝ) y'| :=
      integral_congr_ae ((toL2Section_coeFn f).mono fun _ h => by dsimp only; rw [h])
    have hg_eq : ∫ y : Euc k, |g.toFun y| =
        ∫ y : Euc k, |((toL2Section g : L2Section k (sectionAt O l)) : Euc k → ℝ) y| :=
      integral_congr_ae ((toL2Section_coeFn g).mono fun _ h => by dsimp only; rw [h])
    have hK0_nn := (freeKernel_zero_pos (k := k) hl hE).le
    have hinner_le : ∀ y : Euc k,
        ∫ y' : Euc k, freeKernel k E l (y - y') * |f.toFun y'| ≤
          freeKernel k E l 0 * Real.sqrt (sectionArea O 0) * ‖toL2Section f‖ := fun y => by
      have hint1 : Integrable (fun y' : Euc k => freeKernel k E l (y - y') * |f.toFun y'|) :=
        (((continuous_freeKernel hl hE).comp (continuous_const.sub continuous_id)).mul
          f.contDiff.continuous.abs).integrable_of_hasCompactSupport
          (f.hasCompactSupport.comp_left abs_zero).mul_left
      have hint2 : Integrable (fun y' : Euc k => freeKernel k E l 0 * |f.toFun y'|) :=
        (f.contDiff.continuous.abs.integrable_of_hasCompactSupport
          (f.hasCompactSupport.comp_left abs_zero)).const_mul _
      calc ∫ y' : Euc k, freeKernel k E l (y - y') * |f.toFun y'|
          ≤ ∫ y' : Euc k, freeKernel k E l 0 * |f.toFun y'| :=
            integral_mono hint1 hint2 fun y' =>
              mul_le_mul_of_nonneg_right ((le_abs_self _).trans (freeKernel_le_zero hl hE (y - y'))) (abs_nonneg _)
        _ = freeKernel k E l 0 * ∫ y' : Euc k, |f.toFun y'| := integral_const_mul _ _
        _ ≤ freeKernel k E l 0 * (Real.sqrt (sectionArea O 0) * ‖toL2Section f‖) := by
            rw [hf_eq]; exact mul_le_mul_of_nonneg_left hf_L1 hK0_nn
        _ = freeKernel k E l 0 * Real.sqrt (sectionArea O 0) * ‖toL2Section f‖ := by ring
    have hint_out1 : Integrable (fun y : Euc k =>
        |g.toFun y| * ∫ y' : Euc k, freeKernel k E l (y - y') * |f.toFun y'|) := by
      have hcin : Continuous (fun y : Euc k => ∫ y' : Euc k, freeKernel k E l (y - y') * |f.toFun y'|) := by
        refine MeasureTheory.continuous_of_dominated
          (bound := fun y' : Euc k => freeKernel k E l 0 * |f.toFun y'|) ?_ ?_
          ((f.contDiff.continuous.abs.integrable_of_hasCompactSupport
            (f.hasCompactSupport.comp_left abs_zero)).const_mul _) ?_
        · intro y
          exact (((continuous_freeKernel hl hE).comp (continuous_const.sub continuous_id)).mul
            f.contDiff.continuous.abs).aestronglyMeasurable
        · intro y
          refine Eventually.of_forall fun y' => ?_
          rw [Real.norm_eq_abs, abs_mul, abs_abs]
          exact mul_le_mul_of_nonneg_right (freeKernel_le_zero hl hE (y - y')) (abs_nonneg _)
        · refine Eventually.of_forall fun y' => ?_
          exact ((continuous_freeKernel hl hE).comp (continuous_id.sub continuous_const)).mul continuous_const
      exact (g.contDiff.continuous.abs.mul hcin).integrable_of_hasCompactSupport
        (g.hasCompactSupport.comp_left abs_zero).mul_right
    have hint_out2 : Integrable (fun y : Euc k =>
        |g.toFun y| * (freeKernel k E l 0 * Real.sqrt (sectionArea O 0) * ‖toL2Section f‖)) :=
      (g.contDiff.continuous.abs.integrable_of_hasCompactSupport
        (g.hasCompactSupport.comp_left abs_zero)).mul_const _
    calc |endPairing hl hE hO.1 f g|
        ≤ ∫ y : Euc k, |g.toFun y| * ∫ y' : Euc k, freeKernel k E l (y - y') * |f.toFun y'| := h1
      _ ≤ ∫ y : Euc k, |g.toFun y| * (freeKernel k E l 0 * Real.sqrt (sectionArea O 0) * ‖toL2Section f‖) :=
          integral_mono hint_out1 hint_out2 fun y =>
            mul_le_mul_of_nonneg_left (hinner_le y) (abs_nonneg _)
      _ = (∫ y : Euc k, |g.toFun y|) * (freeKernel k E l 0 * Real.sqrt (sectionArea O 0) * ‖toL2Section f‖) :=
          integral_mul_const _ _
      _ ≤ (Real.sqrt (sectionArea O l) * ‖toL2Section g‖) *
            (freeKernel k E l 0 * Real.sqrt (sectionArea O 0) * ‖toL2Section f‖) := by
          rw [hg_eq]
          exact mul_le_mul_of_nonneg_right hg_L1 (by positivity)
      _ = C_op * ‖toL2Section f‖ * ‖toL2Section g‖ := by dsimp [C_op]; ring
  obtain ⟨T, hT_pair, hT_uniq⟩ := existsUnique_clm_of_testFnPairing hS0_open hSl_open
    (endPairing hl hE hO.1) C_op hCop_nn
    (endPairing_add_left hl hE hO.1) (endPairing_smul_left hl hE hO.1)
    (endPairing_add_right hl hE hO.1) (endPairing_smul_right hl hE hO.1)
    hend_bound
  have hiff : ∀ T' : L2Section k (sectionAt O 0) →L[ℝ] L2Section k (sectionAt O l),
      IsTransmissionOperator k E l O T' ↔
      ∀ f g, ⟪toL2Section g, T' (toL2Section f)⟫ = endPairing hl hE hO.1 f g := by
    intro T'; constructor
    · intro hT' f g
      obtain ⟨η₀, hη₀⟩ := SobolevTrace.exists_endLifting hl (Or.inl rfl) hO.1 f
      obtain ⟨ηₗ, hηₗ⟩ := SobolevTrace.exists_endLifting hl (Or.inr rfl) hO.1 g
      let u₀ := SobolevTrace.dirichletCorrOf hl hE ⟨η₀, hη₀.1, hη₀.2.1, hη₀.2.2.1⟩
      let uₗ := SobolevTrace.dirichletCorrOf hl hE ⟨ηₗ, hηₗ.1, hηₗ.2.1, hηₗ.2.2.1⟩
      have hu₀ := SobolevTrace.dirichletCorrOf_spec hl hE ⟨η₀, hη₀.1, hη₀.2.1, hη₀.2.2.1⟩
      have huₗ := SobolevTrace.dirichletCorrOf_spec hl hE ⟨ηₗ, hηₗ.1, hηₗ.2.1, hηₗ.2.2.1⟩
      rw [hT' f g η₀ ηₗ u₀ uₗ hη₀ hηₗ hu₀ huₗ, endPairing_eq hl hE hO.1 f g hη₀ hηₗ hu₀ huₗ]
    · intro hT' f g η₀ ηₗ u₀ uₗ hη₀ hηₗ hu₀ huₗ
      rw [hT' f g, endPairing_eq hl hE hO.1 f g hη₀ hηₗ hu₀ huₗ]
  exact ⟨T, (hiff T).mpr hT_pair, fun T' hT' => hT_uniq T' ((hiff T').mp hT')⟩

theorem transmissionOp_spec {k : ℕ} (hk : 1 ≤ k) {E l : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) {O : Set (SlabPoint k)} (hO : IsBoundedOpenSlab k l O) :
    IsTransmissionOperator k E l O (transmissionOp k E l O) := by
  have hex : ∃ T, IsTransmissionOperator k E l O T :=
    let ⟨T, hT, _⟩ := existsUnique_isTransmissionOperator hk hl hE hO; ⟨T, hT⟩
  simp only [transmissionOp, dif_pos hex]
  exact Classical.choose_spec hex

theorem transmissionOp_inner_eq_endPairing {k : ℕ} (hk : 1 ≤ k) {E l : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) {O : Set (SlabPoint k)} (hO : IsBoundedOpenSlab k l O)
    (f : TestFnPlane k (sectionAt O 0)) (g : TestFnPlane k (sectionAt O l)) :
    ⟪toL2Section g, transmissionOp k E l O (toL2Section f)⟫ = endPairing hl hE hO.1 f g := by
  have hT := transmissionOp_spec hk hl hE hO
  obtain ⟨η₀, hη₀⟩ := SobolevTrace.exists_endLifting hl (Or.inl rfl) hO.1 f
  obtain ⟨ηₗ, hηₗ⟩ := SobolevTrace.exists_endLifting hl (Or.inr rfl) hO.1 g
  let u₀ := SobolevTrace.dirichletCorrOf hl hE ⟨η₀, hη₀.1, hη₀.2.1, hη₀.2.2.1⟩
  let uₗ := SobolevTrace.dirichletCorrOf hl hE ⟨ηₗ, hηₗ.1, hηₗ.2.1, hηₗ.2.2.1⟩
  have hu₀ := SobolevTrace.dirichletCorrOf_spec hl hE ⟨η₀, hη₀.1, hη₀.2.1, hη₀.2.2.1⟩
  have huₗ := SobolevTrace.dirichletCorrOf_spec hl hE ⟨ηₗ, hηₗ.1, hηₗ.2.1, hηₗ.2.2.1⟩
  rw [hT f g η₀ ηₗ u₀ uₗ hη₀ hηₗ hu₀ huₗ, endPairing_eq hl hE hO.1 f g hη₀ hηₗ hu₀ huₗ]

/-- Existence and uniqueness of the full-slab convolution operator `fullSlabOp k E l`
with `‖fullSlabOp k E l‖ ≤ gFunc E l 0`. -/
theorem existsUnique_isFullSlabConv {k : ℕ} (hk : 1 ≤ k) {E l : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) :
    ∃! C, IsFullSlabConv k E l C := by
  let B : TestFnPlane k Set.univ → TestFnPlane k Set.univ → ℝ := fun f g =>
    ∫ y : Euc k, g.toFun y * ∫ y' : Euc k, freeKernel k E l (y - y') * f.toFun y'
  have hB_int_in : ∀ (f : TestFnPlane k Set.univ) (y : Euc k),
      Integrable (fun y' : Euc k => freeKernel k E l (y - y') * f.toFun y') := fun f y =>
    (((continuous_freeKernel hl hE).comp (continuous_const.sub continuous_id)).mul
      f.contDiff.continuous).integrable_of_hasCompactSupport f.hasCompactSupport.mul_left
  have hB_cont_in : ∀ (f : TestFnPlane k Set.univ),
      Continuous (fun y : Euc k => ∫ y' : Euc k, freeKernel k E l (y - y') * f.toFun y') := by
    intro f
    refine MeasureTheory.continuous_of_dominated
      (bound := fun y' : Euc k => freeKernel k E l 0 * |f.toFun y'|) ?_ ?_
      ((f.contDiff.continuous.integrable_of_hasCompactSupport f.hasCompactSupport).norm.const_mul _) ?_
    · intro y; exact (hB_int_in f y).aestronglyMeasurable
    · intro y; refine Eventually.of_forall fun y' => ?_
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (freeKernel_le_zero hl hE (y - y')) (abs_nonneg _)
    · refine Eventually.of_forall fun y' => ?_
      exact ((continuous_freeKernel hl hE).comp (continuous_id.sub continuous_const)).mul continuous_const
  have hB_int_out : ∀ (f g : TestFnPlane k Set.univ),
      Integrable (fun y : Euc k => g.toFun y * ∫ y' : Euc k, freeKernel k E l (y - y') * f.toFun y') :=
    fun f g => (g.contDiff.continuous.mul (hB_cont_in f)).integrable_of_hasCompactSupport
      g.hasCompactSupport.mul_right
  -- L² bound |B f g| ≤ gFunc E l 0 * ‖f‖ * ‖g‖ via box Bessel inequality + R → ∞!
  have hB_bound : ∀ f g : TestFnPlane k Set.univ,
      |B f g| ≤ gFunc E l 0 * ‖toL2Section f‖ * ‖toL2Section g‖ := by
    intro f g
    have hlim := (tendsto_box_endPairing_freeKernel hk hl hE f g).abs
    obtain ⟨Rf, hRf⟩ := f.hasCompactSupport.isBounded.subset_closedBall (0 : Euc k)
    obtain ⟨Rg, hRg⟩ := g.hasCompactSupport.isBounded.subset_closedBall (0 : Euc k)
    set R₀ : ℝ := max (max Rf Rg) 0 + 1
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop R₀] with R hR
    have hR_pos : 0 < R := by linarith [le_max_right (max Rf Rg) 0]
    have hab : ∀ _i : Fin k, -R < R := fun _ => by linarith
    have hf_sub : tsupport f.toFun ⊆ openBox (fun _ => -R) (fun _ => R) := fun y hy i => by
      have h1 : ‖y‖ ≤ Rf := by simpa [Metric.mem_closedBall, dist_zero_right] using hRf hy
      have h2 : |y i| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y i
      have h3 : Rf < R := by linarith [le_max_left Rf Rg, le_max_left (max Rf Rg) 0]
      exact abs_lt.mp ((h2.trans h1).trans_lt h3)
    have hg_sub : tsupport g.toFun ⊆ openBox (fun _ => -R) (fun _ => R) := fun y hy i => by
      have h1 : ‖y‖ ≤ Rg := by simpa [Metric.mem_closedBall, dist_zero_right] using hRg hy
      have h2 : |y i| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y i
      have h3 : Rg < R := by linarith [le_max_right Rf Rg, le_max_left (max Rf Rg) 0]
      exact abs_lt.mp ((h2.trans h1).trans_lt h3)
    -- Bessel bound for any finite s : Finset (Fin k → ℕ): ∑ j ∈ s, (boxCoeff f j)^2 ≤ ‖f‖^2
    have hbessel : ∀ (h : TestFnPlane k Set.univ),
        tsupport h.toFun ⊆ openBox (fun _ => -R) (fun _ => R) →
        ∀ s : Finset (Fin k → ℕ),
          ∑ j ∈ s, (boxCoeff (fun _ => -R) (fun _ => R) h.toFun j) ^ 2 ≤ ‖toL2Section h‖ ^ 2 := by
      intro h hh_sub s
      let aR : Fin k → ℝ := fun _ => -R
      let bR : Fin k → ℝ := fun _ => R
      have hphi_orth : ∀ i j : Fin k → ℕ,
          ∫ y in openBox aR bR, boxSine aR bR i y * boxSine aR bR j y = if i = j then 1 else 0 :=
        fun i j => integral_boxSine_mul hab i j
      have hbox_int_h2 : ∫ y in openBox aR bR, (h.toFun y) ^ 2 = ‖toL2Section h‖ ^ 2 := by
        rw [norm_sq_toL2Section, ← integral_indicator (measurableSet_openBox aR bR)]
        congr 1; ext y
        by_cases hy : y ∈ openBox aR bR
        · simp [hy]
        · simp only [Set.indicator_of_notMem hy]
          have h0 : h.toFun y = 0 := by by_contra hne; exact hy (hh_sub (subset_tsupport h.toFun hne))
          simp [h0]
      rw [← hbox_int_h2]
      have hnn : 0 ≤ ∫ y in openBox aR bR,
          (h.toFun y - ∑ j ∈ s, boxCoeff aR bR h.toFun j * boxSine aR bR j y) ^ 2 :=
        setIntegral_nonneg (measurableSet_openBox aR bR) fun _ _ => sq_nonneg _
      have hK_cpt : IsCompact (WithLp.toLp 2 '' Set.univ.pi (fun _ : Fin k => Set.Icc (-R) R)) :=
        (isCompact_univ_pi fun _ => isCompact_Icc).image (PiLp.continuous_toLp 2 (fun _ : Fin k => ℝ))
      have hbox_sub : openBox aR bR ⊆ WithLp.toLp 2 '' Set.univ.pi (fun _ : Fin k => Set.Icc (-R) R) :=
        fun y hy => ⟨WithLp.ofLp y, fun i _ => ⟨(hy i).1.le, (hy i).2.le⟩, rfl⟩
      have hIntB : ∀ F : Euc k → ℝ, Continuous F → IntegrableOn F (openBox aR bR) := fun F hF =>
        (hF.continuousOn.integrableOn_compact hK_cpt).mono_set hbox_sub
      have hcont_sum : Continuous (fun y : Euc k => ∑ j ∈ s, boxCoeff aR bR h.toFun j * boxSine aR bR j y) :=
        continuous_finset_sum_e s fun j _ => continuous_const.mul (contDiff_boxSine aR bR j).continuous
      have hexp : ∫ y in openBox aR bR,
          (h.toFun y - ∑ j ∈ s, boxCoeff aR bR h.toFun j * boxSine aR bR j y) ^ 2 =
          (∫ y in openBox aR bR, (h.toFun y) ^ 2) -
          2 * (∫ y in openBox aR bR, h.toFun y * ∑ j ∈ s, boxCoeff aR bR h.toFun j * boxSine aR bR j y) +
          (∫ y in openBox aR bR, (∑ j ∈ s, boxCoeff aR bR h.toFun j * boxSine aR bR j y) ^ 2) := by
        have hrew : ∀ y : Euc k, (h.toFun y - ∑ j ∈ s, boxCoeff aR bR h.toFun j * boxSine aR bR j y) ^ 2 =
            ((h.toFun y) ^ 2 - 2 * (h.toFun y * ∑ j ∈ s, boxCoeff aR bR h.toFun j * boxSine aR bR j y)) +
              (∑ j ∈ s, boxCoeff aR bR h.toFun j * boxSine aR bR j y) ^ 2 := fun y => by ring
        have hi1 : IntegrableOn (fun y : Euc k => (h.toFun y) ^ 2) (openBox aR bR) :=
          hIntB _ (h.contDiff.continuous.pow 2)
        have hi2 : IntegrableOn (fun y : Euc k => 2 * (h.toFun y * ∑ j ∈ s, boxCoeff aR bR h.toFun j * boxSine aR bR j y)) (openBox aR bR) :=
          (hIntB _ (h.contDiff.continuous.mul hcont_sum)).const_mul 2
        have hi3 : IntegrableOn (fun y : Euc k => (∑ j ∈ s, boxCoeff aR bR h.toFun j * boxSine aR bR j y) ^ 2) (openBox aR bR) :=
          hIntB _ (hcont_sum.pow 2)
        have hi12 : IntegrableOn (fun y : Euc k => (h.toFun y) ^ 2 -
            2 * (h.toFun y * ∑ j ∈ s, boxCoeff aR bR h.toFun j * boxSine aR bR j y)) (openBox aR bR) :=
          hi1.sub hi2
        simp_rw [hrew]
        rw [integral_add
          (f := fun y : Euc k => (h.toFun y) ^ 2 - 2 * (h.toFun y * ∑ j ∈ s, boxCoeff aR bR h.toFun j * boxSine aR bR j y))
          (g := fun y : Euc k => (∑ j ∈ s, boxCoeff aR bR h.toFun j * boxSine aR bR j y) ^ 2)
          hi12 hi3,
          integral_sub (f := fun y : Euc k => (h.toFun y) ^ 2)
            (g := fun y : Euc k => 2 * (h.toFun y * ∑ j ∈ s, boxCoeff aR bR h.toFun j * boxSine aR bR j y))
            hi1 hi2,
          integral_const_mul]
      have hcross : ∫ y in openBox aR bR, h.toFun y * ∑ j ∈ s, boxCoeff aR bR h.toFun j * boxSine aR bR j y =
          ∑ j ∈ s, (boxCoeff aR bR h.toFun j) ^ 2 := by
        have hrew : ∀ y : Euc k, h.toFun y * ∑ j ∈ s, boxCoeff aR bR h.toFun j * boxSine aR bR j y =
            ∑ j ∈ s, boxCoeff aR bR h.toFun j * (h.toFun y * boxSine aR bR j y) := fun y => by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        simp_rw [hrew]
        rw [integral_finset_sum_e s (f := fun j y => boxCoeff aR bR h.toFun j * (h.toFun y * boxSine aR bR j y)) fun j _ =>
          hIntB _ (continuous_const.mul (h.contDiff.continuous.mul (contDiff_boxSine aR bR j).continuous))]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_const_mul]; change boxCoeff aR bR h.toFun j * boxCoeff aR bR h.toFun j = _; rw [sq]
      have hsq_sum : ∫ y in openBox aR bR, (∑ j ∈ s, boxCoeff aR bR h.toFun j * boxSine aR bR j y) ^ 2 =
          ∑ j ∈ s, (boxCoeff aR bR h.toFun j) ^ 2 := by
        have hrew : ∀ y : Euc k, (∑ j ∈ s, boxCoeff aR bR h.toFun j * boxSine aR bR j y) ^ 2 =
            ∑ i ∈ s, ∑ j ∈ s,
              (boxCoeff aR bR h.toFun i * boxCoeff aR bR h.toFun j) * (boxSine aR bR i y * boxSine aR bR j y) := fun y => by
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        simp_rw [hrew]
        rw [integral_finset_sum_e s
          (f := fun i y => ∑ j ∈ s, (boxCoeff aR bR h.toFun i * boxCoeff aR bR h.toFun j) * (boxSine aR bR i y * boxSine aR bR j y))
          fun i _ => hIntB _ (continuous_finset_sum_e s fun j _ =>
            continuous_const.mul ((contDiff_boxSine aR bR i).continuous.mul (contDiff_boxSine aR bR j).continuous))]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [integral_finset_sum_e s
          (f := fun j y => (boxCoeff aR bR h.toFun i * boxCoeff aR bR h.toFun j) * (boxSine aR bR i y * boxSine aR bR j y))
          fun j _ => hIntB _ (continuous_const.mul ((contDiff_boxSine aR bR i).continuous.mul (contDiff_boxSine aR bR j).continuous))]
        rw [Finset.sum_eq_single i]
        · rw [integral_const_mul, hphi_orth i i]; simp [sq]
        · intro j _ hji; rw [integral_const_mul, hphi_orth i j]; simp [Ne.symm hji]
        · intro hni; exact absurd hi hni
      rw [hexp, hcross, hsq_sum] at hnn; linarith
    -- Now bound the tsum by gFunc E l 0 * ‖f‖ * ‖g‖
    let aR : Fin k → ℝ := fun _ => -R
    let bR : Fin k → ℝ := fun _ => R
    have hfB : Summable (fun j : Fin k → ℕ => (boxCoeff aR bR f.toFun j) ^ 2) :=
      summable_of_sum_le (fun _ => sq_nonneg _) (hbessel f hf_sub)
    have hgB : Summable (fun j : Fin k → ℕ => (boxCoeff aR bR g.toFun j) ^ 2) :=
      summable_of_sum_le (fun _ => sq_nonneg _) (hbessel g hg_sub)
    have hsum_abs : Summable (fun j : Fin k → ℕ =>
        |gFunc E l (boxFreq aR bR j) * boxCoeff aR bR f.toFun j * boxCoeff aR bR g.toFun j|) := by
      refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun j => ?_)
        (((hfB.add hgB).mul_left (gFunc E l 0 / 2)))
      have hg_le : gFunc E l (boxFreq aR bR j) ≤ gFunc E l 0 :=
        gFunc_antitone hl hE le_rfl (boxFreq_nonneg aR bR j)
      have hg_nn : 0 ≤ gFunc E l (boxFreq aR bR j) := (gFunc_pos hl hE (boxFreq_nonneg aR bR j)).le
      rw [abs_mul, abs_mul, abs_of_nonneg hg_nn]
      have ham : |boxCoeff aR bR f.toFun j| * |boxCoeff aR bR g.toFun j| ≤
          ((boxCoeff aR bR f.toFun j) ^ 2 + (boxCoeff aR bR g.toFun j) ^ 2) / 2 := by
        have := sq_nonneg (|boxCoeff aR bR f.toFun j| - |boxCoeff aR bR g.toFun j|)
        rw [sub_sq, sq_abs, sq_abs] at this; linarith
      calc gFunc E l (boxFreq aR bR j) * |boxCoeff aR bR f.toFun j| * |boxCoeff aR bR g.toFun j|
          = gFunc E l (boxFreq aR bR j) * (|boxCoeff aR bR f.toFun j| * |boxCoeff aR bR g.toFun j|) := by ring
        _ ≤ gFunc E l 0 * (((boxCoeff aR bR f.toFun j) ^ 2 + (boxCoeff aR bR g.toFun j) ^ 2) / 2) :=
            mul_le_mul hg_le ham (by positivity) (gFunc_pos hl hE le_rfl).le
        _ = gFunc E l 0 / 2 * ((boxCoeff aR bR f.toFun j) ^ 2 + (boxCoeff aR bR g.toFun j) ^ 2) := by ring
    have htsum_le : |∑' j : Fin k → ℕ, gFunc E l (boxFreq aR bR j) *
        boxCoeff aR bR f.toFun j * boxCoeff aR bR g.toFun j| ≤
        gFunc E l 0 * ‖toL2Section f‖ * ‖toL2Section g‖ := by
      have hle_norm : |∑' j, gFunc E l (boxFreq aR bR j) * boxCoeff aR bR f.toFun j * boxCoeff aR bR g.toFun j| ≤
          ∑' j, |gFunc E l (boxFreq aR bR j) * boxCoeff aR bR f.toFun j * boxCoeff aR bR g.toFun j| := by
        have hsn : Summable (fun j : Fin k → ℕ =>
            ‖gFunc E l (boxFreq aR bR j) * boxCoeff aR bR f.toFun j * boxCoeff aR bR g.toFun j‖) := by
          convert hsum_abs using 1
        simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsn
      refine hle_norm.trans (hsum_abs.tsum_le_of_sum_le fun s => ?_)
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq s
        (fun j => |boxCoeff aR bR f.toFun j|) (fun j => |boxCoeff aR bR g.toFun j|)
      have hsum_fg : ∑ j ∈ s, |boxCoeff aR bR f.toFun j| * |boxCoeff aR bR g.toFun j| ≤
          ‖toL2Section f‖ * ‖toL2Section g‖ := by
        have hnn_s : 0 ≤ ∑ j ∈ s, |boxCoeff aR bR f.toFun j| * |boxCoeff aR bR g.toFun j| :=
          Finset.sum_nonneg fun _ _ => by positivity
        have h1 : (∑ j ∈ s, |boxCoeff aR bR f.toFun j| * |boxCoeff aR bR g.toFun j|) ^ 2 ≤
            (‖toL2Section f‖ * ‖toL2Section g‖) ^ 2 := by
          calc (∑ j ∈ s, |boxCoeff aR bR f.toFun j| * |boxCoeff aR bR g.toFun j|) ^ 2
              ≤ (∑ j ∈ s, |boxCoeff aR bR f.toFun j| ^ 2) * (∑ j ∈ s, |boxCoeff aR bR g.toFun j| ^ 2) := hcs
            _ = (∑ j ∈ s, (boxCoeff aR bR f.toFun j) ^ 2) * (∑ j ∈ s, (boxCoeff aR bR g.toFun j) ^ 2) := by
                simp_rw [sq_abs]
            _ ≤ ‖toL2Section f‖ ^ 2 * ‖toL2Section g‖ ^ 2 :=
                mul_le_mul (hbessel f hf_sub s) (hbessel g hg_sub s)
                  (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
            _ = (‖toL2Section f‖ * ‖toL2Section g‖) ^ 2 := by ring
        nlinarith [norm_nonneg (toL2Section f), norm_nonneg (toL2Section g),
          mul_nonneg (norm_nonneg (toL2Section f)) (norm_nonneg (toL2Section g)), hnn_s]
      calc ∑ j ∈ s, |gFunc E l (boxFreq aR bR j) * boxCoeff aR bR f.toFun j * boxCoeff aR bR g.toFun j|
          ≤ ∑ j ∈ s, gFunc E l 0 * (|boxCoeff aR bR f.toFun j| * |boxCoeff aR bR g.toFun j|) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul, abs_mul, abs_of_nonneg (gFunc_pos hl hE (boxFreq_nonneg aR bR j)).le, mul_assoc]
            exact mul_le_mul_of_nonneg_right (gFunc_antitone hl hE le_rfl (boxFreq_nonneg aR bR j)) (by positivity)
        _ = gFunc E l 0 * ∑ j ∈ s, |boxCoeff aR bR f.toFun j| * |boxCoeff aR bR g.toFun j| :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ gFunc E l 0 * (‖toL2Section f‖ * ‖toL2Section g‖) :=
            mul_le_mul_of_nonneg_left hsum_fg (gFunc_pos hl hE le_rfl).le
        _ = gFunc E l 0 * ‖toL2Section f‖ * ‖toL2Section g‖ := by ring
    exact htsum_le
  -- Apply existsUnique_clm_of_testFnPairing on S₁ = S₂ = Set.univ and transport via univ equivalence
  obtain ⟨T_univ, hT_univ, hT_uniq⟩ := existsUnique_clm_of_testFnPairing
    (S₁ := (Set.univ : Set (Euc k))) (S₂ := (Set.univ : Set (Euc k))) isOpen_univ isOpen_univ
    B (gFunc E l 0) (gFunc_pos hl hE le_rfl).le
    (fun f₁ f₂ g => by
      dsimp [B, testFnAdd]
      have hrew : ∀ y : Euc k,
          g.toFun y * ∫ y' : Euc k, freeKernel k E l (y - y') * (f₁.toFun y' + f₂.toFun y') =
          g.toFun y * (∫ y' : Euc k, freeKernel k E l (y - y') * f₁.toFun y') +
          g.toFun y * (∫ y' : Euc k, freeKernel k E l (y - y') * f₂.toFun y') := fun y => by
        have h1 : (fun y' : Euc k => freeKernel k E l (y - y') * (f₁.toFun y' + f₂.toFun y')) =
            fun y' => freeKernel k E l (y - y') * f₁.toFun y' + freeKernel k E l (y - y') * f₂.toFun y' := by
          ext y'; ring
        rw [h1, integral_add (hB_int_in f₁ y) (hB_int_in f₂ y), mul_add]
      change ∫ y : Euc k, g.toFun y * ∫ y' : Euc k, freeKernel k E l (y - y') * (f₁.toFun y' + f₂.toFun y') = _
      simp_rw [hrew]
      exact integral_add (hB_int_out f₁ g) (hB_int_out f₂ g))
    (fun c f g => by
      dsimp [B, testFnSmul]
      have hrew : ∀ y : Euc k,
          g.toFun y * ∫ y' : Euc k, freeKernel k E l (y - y') * (c * f.toFun y') =
          c * (g.toFun y * ∫ y' : Euc k, freeKernel k E l (y - y') * f.toFun y') := fun y => by
        have h1 : (fun y' : Euc k => freeKernel k E l (y - y') * (c * f.toFun y')) =
            fun y' => c * (freeKernel k E l (y - y') * f.toFun y') := by ext y'; ring
        rw [h1, integral_const_mul]; ring
      change ∫ y : Euc k, g.toFun y * ∫ y' : Euc k, freeKernel k E l (y - y') * (c * f.toFun y') = _
      simp_rw [hrew]
      exact integral_const_mul _ _)
    (fun f g₁ g₂ => by
      dsimp [B, testFnAdd]
      have hrew : (fun y : Euc k => (g₁.toFun y + g₂.toFun y) * ∫ y' : Euc k, freeKernel k E l (y - y') * f.toFun y') =
          fun y => g₁.toFun y * (∫ y' : Euc k, freeKernel k E l (y - y') * f.toFun y') +
            g₂.toFun y * (∫ y' : Euc k, freeKernel k E l (y - y') * f.toFun y') := by ext y; ring
      change ∫ y : Euc k, (g₁.toFun y + g₂.toFun y) * ∫ y' : Euc k, freeKernel k E l (y - y') * f.toFun y' = _
      rw [hrew]
      exact integral_add (hB_int_out f g₁) (hB_int_out f g₂))
    (fun c f g => by
      dsimp [B, testFnSmul]
      have hrew : (fun y : Euc k => (c * g.toFun y) * ∫ y' : Euc k, freeKernel k E l (y - y') * f.toFun y') =
          fun y => c * (g.toFun y * ∫ y' : Euc k, freeKernel k E l (y - y') * f.toFun y') := by ext y; ring
      change ∫ y : Euc k, (c * g.toFun y) * ∫ y' : Euc k, freeKernel k E l (y - y') * f.toFun y' = _
      rw [hrew]
      exact integral_const_mul _ _)
    hB_bound
  -- Equivalence L2Section k Set.univ ≃L[ℝ] L2Plane k
  let toSec : L2Plane k →L[ℝ] L2Section k Set.univ :=
    LinearMap.mkContinuous
      { toFun := fun x => ⟨x, show ∀ᵐ y ∂volume, y ∉ Set.univ → (x : Euc k → ℝ) y = 0 from
          Eventually.of_forall fun _ h => (h (Set.mem_univ _)).elim⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      1 (fun _ => by rw [one_mul]; exact le_rfl)
  let C_op : L2Plane k →L[ℝ] L2Plane k := (zeroExtL2 k Set.univ).comp (T_univ.comp toSec)
  refine ⟨C_op, fun f g => ?_, fun C' hC' => ?_⟩
  · exact hT_univ f g
  · let T' : L2Section k Set.univ →L[ℝ] L2Section k Set.univ :=
      toSec.comp (C'.comp (zeroExtL2 k Set.univ))
    have hT'_eq : T' = T_univ := hT_uniq T' fun f g => hC' f g
    refine ContinuousLinearMap.ext fun x => ?_
    exact congrArg (fun S : L2Section k Set.univ →L[ℝ] L2Section k Set.univ => (S (toSec x) : L2Plane k)) hT'_eq

theorem fullSlabOp_spec {k : ℕ} (hk : 1 ≤ k) {E l : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) :
    IsFullSlabConv k E l (fullSlabOp k E l) := by
  have hex : ∃ C, IsFullSlabConv k E l C :=
    let ⟨C, hC, _⟩ := existsUnique_isFullSlabConv hk hl hE; ⟨C, hC⟩
  simp only [fullSlabOp, dif_pos hex]
  exact Classical.choose_spec hex

/-- Nonnegative inner product domination on all of `L2Section`:
for `f ≥ 0` a.e. in `L²(S_0)` and `g ≥ 0` a.e. in `L²(S_l)`:
`0 ≤ ⟪g, T_O f⟫ ≤ ⟪g, fullSlabRestrictionOp O f⟫` and for `O ⊆ O'`,
`⟪g, T_O f⟫ ≤ ⟪g, restrictedTransmissionOp O O' hOO' f⟫`. -/
theorem transmissionOp_mono_nonneg {k : ℕ} (hk : 1 ≤ k) {E l : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) {O O' : Set (SlabPoint k)}
    (hO : IsBoundedOpenSlab k l O) (hO' : IsBoundedOpenSlab k l O') (hOO' : O ⊆ O')
    (f : L2Section k (sectionAt O 0)) (g : L2Section k (sectionAt O l))
    (hf : 0 ≤ᵐ[volume] (f : Euc k → ℝ)) (hg : 0 ≤ᵐ[volume] (g : Euc k → ℝ)) :
    0 ≤ ⟪g, transmissionOp k E l O f⟫ ∧
    ⟪g, transmissionOp k E l O f⟫ ≤ ⟪g, restrictedTransmissionOp k E l O O' hOO' f⟫ ∧
    ⟪g, transmissionOp k E l O f⟫ ≤ ⟪g, fullSlabRestrictionOp k E l O f⟫ := by
  obtain ⟨hS0_open, _⟩ := sectionAt_isOpen_and_finite hO ⟨le_rfl, hl.le⟩
  obtain ⟨hSl_open, _⟩ := sectionAt_isOpen_and_finite hO ⟨hl.le, le_rfl⟩
  choose fn hfn_nn hfn_lim using fun n : ℕ =>
    exists_testFnPlane_approx hS0_open f (ε := 1 / ((n : ℝ) + 1)) (by positivity)
  choose gn hgn_nn hgn_lim using fun n : ℕ =>
    exists_testFnPlane_approx hSl_open g (ε := 1 / ((n : ℝ) + 1)) (by positivity)
  have hfn_t : Tendsto (fun n => toL2Section (fn n)) atTop (𝓝 f) := by
    rw [Metric.tendsto_atTop]
    intro ε hε; obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm]
    exact (hfn_lim n).trans (by
      have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
      have h2 : 1 / ε < (N : ℝ) + 1 := lt_trans hN (by linarith)
      exact h1.trans_lt ((div_lt_iff₀ (by positivity)).mpr (by have := (div_lt_iff₀ hε).mp h2; linarith)))
  have hgn_t : Tendsto (fun n => toL2Section (gn n)) atTop (𝓝 g) := by
    rw [Metric.tendsto_atTop]
    intro ε hε; obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm]
    exact (hgn_lim n).trans (by
      have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
      have h2 : 1 / ε < (N : ℝ) + 1 := lt_trans hN (by linarith)
      exact h1.trans_lt ((div_lt_iff₀ (by positivity)).mpr (by have := (div_lt_iff₀ hε).mp h2; linarith)))
  have hT_lim := Filter.Tendsto.inner (𝕜 := ℝ) hgn_t ((transmissionOp k E l O).continuous.tendsto f |>.comp hfn_t)
  have hR_lim := Filter.Tendsto.inner (𝕜 := ℝ) hgn_t ((restrictedTransmissionOp k E l O O' hOO').continuous.tendsto f |>.comp hfn_t)
  have hU_lim := Filter.Tendsto.inner (𝕜 := ℝ) hgn_t ((fullSlabRestrictionOp k E l O).continuous.tendsto f |>.comp hfn_t)
  refine ⟨?_, ?_, ?_⟩
  · refine ge_of_tendsto hT_lim (Eventually.of_forall fun n => ?_)
    rw [Function.comp_apply, transmissionOp_inner_eq_endPairing hk hl hE hO]
    exact endPairing_nonneg hl hE hO (fn n) (gn n) (hfn_nn n hf) (hgn_nn n hg)
  · refine le_of_tendsto_of_tendsto hT_lim hR_lim (Eventually.of_forall fun n => ?_)
    simp only [Function.comp_apply, restrictedTransmissionOp, ContinuousLinearMap.comp_apply]
    rw [ContinuousLinearMap.adjoint_inner_right]
    let f' : TestFnPlane k (sectionAt O' 0) :=
      ⟨(fn n).toFun, (fn n).contDiff, (fn n).hasCompactSupport, (fn n).tsupport_subset.trans (fun _ hy => hOO' hy)⟩
    let g' : TestFnPlane k (sectionAt O' l) :=
      ⟨(gn n).toFun, (gn n).contDiff, (gn n).hasCompactSupport, (gn n).tsupport_subset.trans (fun _ hy => hOO' hy)⟩
    have hinc0 : inclusionL2 (show sectionAt O 0 ⊆ sectionAt O' 0 from fun _ hy => hOO' hy) (toL2Section (fn n)) =
        toL2Section f' := Subtype.ext rfl
    have hincl : inclusionL2 (show sectionAt O l ⊆ sectionAt O' l from fun _ hy => hOO' hy) (toL2Section (gn n)) =
        toL2Section g' := Subtype.ext rfl
    rw [hinc0, hincl, transmissionOp_inner_eq_endPairing hk hl hE hO,
      transmissionOp_inner_eq_endPairing hk hl hE hO']
    exact endPairing_mono hl hE hOO' hO hO' (fn n) (gn n) (hfn_nn n hf) (hgn_nn n hg)
  · refine le_of_tendsto_of_tendsto hT_lim hU_lim (Eventually.of_forall fun n => ?_)
    simp only [Function.comp_apply, fullSlabRestrictionOp, ContinuousLinearMap.comp_apply]
    rw [ContinuousLinearMap.adjoint_inner_right]
    let fU : TestFnPlane k Set.univ := ⟨(fn n).toFun, (fn n).contDiff, (fn n).hasCompactSupport, Set.subset_univ _⟩
    let gU : TestFnPlane k Set.univ := ⟨(gn n).toFun, (gn n).contDiff, (gn n).hasCompactSupport, Set.subset_univ _⟩
    have hUeq : ⟪zeroExtL2 k (sectionAt O l) (toL2Section (gn n)),
        fullSlabOp k E l (zeroExtL2 k (sectionAt O 0) (toL2Section (fn n)))⟫ =
        ∫ y : Euc k, (gn n).toFun y * ∫ y' : Euc k, freeKernel k E l (y - y') * (fn n).toFun y' :=
      fullSlabOp_spec hk hl hE fU gU
    rw [hUeq, transmissionOp_inner_eq_endPairing hk hl hE hO]
    exact (endPairing_le_freeKernel_nonneg hk hl hE hO (fn n) (gn n) (hfn_nn n hf) (hgn_nn n hg)).2

/-! ## 4. Hilbert–Schmidt bound, `ApproxFinRank`, and compactness -/

/-- General Hilbert–Schmidt + `ApproxFinRank` criterion for any operator `T : L²(S₀) →L[ℝ] L²(S_l)`
dominated in magnitude by `M * ‖f‖ * ∫ |g|`. -/
lemma hs_and_approxFinRank_of_L1_dom {k : ℕ} {S₀ Sₗ : Set (Euc k)}
    (hS₀_meas : MeasurableSet S₀) (hSₗ_meas : MeasurableSet Sₗ)
    (hSₗ_fin : volume Sₗ < ⊤)
    (T : L2Section k S₀ →L[ℝ] L2Section k Sₗ)
    {M : ℝ} (hM : 0 ≤ M)
    (hdom : ∀ (f : L2Section k S₀) (g : L2Section k Sₗ),
      |⟪g, T f⟫| ≤ M * ‖f‖ * ∫ y : Euc k, |(g : Euc k → ℝ) y|) :
    (∀ (ι : Type) (s : Finset ι) (e : ι → L2Section k S₀),
      Orthonormal ℝ e → ∑ i ∈ s, ‖T (e i)‖ ^ 2 ≤ M ^ 2 * (volume Sₗ).toReal) ∧
    ApproxFinRank T := by
  have _ := hS₀_meas
  -- Step 1: For any f : L2Section k S₀, |(T f) y| ≤ M * ‖f‖ for a.e. y ∈ Sₗ
  have hae_bound : ∀ f : L2Section k S₀,
      ∀ᵐ y ∂volume, |((T f : L2Section k Sₗ) : Euc k → ℝ) y| ≤ M * ‖f‖ := by
    intro f
    have hint_tf : Integrable (fun y : Euc k => M * ‖f‖ - |((T f : L2Section k Sₗ) : Euc k → ℝ) y|)
        (volume.restrict Sₗ) := by
      have h1 : IntegrableOn (fun _ : Euc k => M * ‖f‖) Sₗ := integrableOn_const hSₗ_fin.ne
      have h2 : IntegrableOn (fun y : Euc k => |((T f : L2Section k Sₗ) : Euc k → ℝ) y|) Sₗ :=
        (integral_abs_le_sqrt_area_mul_norm hSₗ_fin hSₗ_meas (T f)).1.integrableOn
      exact h1.sub h2
    have hae_on_Sl : 0 ≤ᵐ[volume.restrict Sₗ]
        fun y : Euc k => M * ‖f‖ - |((T f : L2Section k Sₗ) : Euc k → ℝ) y| := by
      refine ae_nonneg_of_forall_setIntegral_nonneg hint_tf fun A hA _ => ?_
      have hASl_meas : MeasurableSet (A ∩ Sₗ) := hA.inter hSₗ_meas
      have hASl_fin : volume (A ∩ Sₗ) < ⊤ := lt_of_le_of_lt (measure_mono Set.inter_subset_right) hSₗ_fin
      -- Test with g = (A ∩ Sₗ).indicator (sign (T f))
      let sgn : Euc k → ℝ := fun y =>
        if 0 ≤ ((T f : L2Section k Sₗ) : Euc k → ℝ) y then 1 else -1
      let gfun : Euc k → ℝ := (A ∩ Sₗ).indicator sgn
      have hsgn_meas : AEStronglyMeasurable sgn volume := by
        have hm := Lp.aestronglyMeasurable (T f : L2Plane k)
        have hmk : Measurable (hm.mk (T f : Euc k → ℝ)) := hm.stronglyMeasurable_mk.measurable
        have hset : MeasurableSet {y : Euc k | (0 : ℝ) ≤ hm.mk (T f : Euc k → ℝ) y} :=
          measurableSet_le (f := fun _ : Euc k => (0 : ℝ)) measurable_const hmk
        have hmeas_ite : Measurable (fun y : Euc k => if (0 : ℝ) ≤ hm.mk (T f : Euc k → ℝ) y then (1 : ℝ) else -1) :=
          Measurable.ite hset measurable_const measurable_const
        refine hmeas_ite.aestronglyMeasurable.congr ?_
        filter_upwards [hm.ae_eq_mk] with y hy
        simp only [sgn, hy]
      have hg_memLp : MemLp gfun 2 volume := by
        refine (memLp_indicator_const 2 hASl_meas.nullMeasurableSet (1 : ℝ) (Or.inr hASl_fin.ne)).mono'
          (hsgn_meas.indicator hASl_meas) (Eventually.of_forall fun y => ?_)
        dsimp [gfun, sgn]
        by_cases hy : y ∈ A ∩ Sₗ
        · simp only [Set.indicator_of_mem hy]; split_ifs <;> simp
        · simp [hy]
      let g : L2Section k Sₗ := ⟨hg_memLp.toLp gfun, by
        show ∀ᵐ y ∂volume, y ∉ Sₗ → (hg_memLp.toLp gfun : Euc k → ℝ) y = 0
        filter_upwards [MemLp.coeFn_toLp hg_memLp] with y hy hyS
        rw [hy]; exact Set.indicator_of_notMem (s := A ∩ Sₗ) (fun h => hyS h.2) _⟩
      have hg_inner : ⟪g, T f⟫ = ∫ y in A ∩ Sₗ, |((T f : L2Section k Sₗ) : Euc k → ℝ) y| := by
        rw [inner_L2Section_eq, ← integral_indicator hASl_meas]
        refine integral_congr_ae ?_
        filter_upwards [MemLp.coeFn_toLp hg_memLp] with y hy
        change (hg_memLp.toLp gfun : Euc k → ℝ) y * ((T f : L2Section k Sₗ) : Euc k → ℝ) y = _
        rw [hy]
        by_cases hmem : y ∈ A ∩ Sₗ
        · simp only [gfun, Set.indicator_of_mem hmem, sgn]
          split_ifs with hnn
          · rw [one_mul, abs_of_nonneg hnn]
          · push Not at hnn; rw [neg_one_mul, abs_of_neg hnn]
        · simp [gfun, hmem]
      have hg_L1 : ∫ y : Euc k, |(g : Euc k → ℝ) y| = (volume (A ∩ Sₗ)).toReal := by
        have hae : (fun y : Euc k => |(g : Euc k → ℝ) y|) =ᵐ[volume]
            (A ∩ Sₗ).indicator (fun _ => (1 : ℝ)) := by
          filter_upwards [MemLp.coeFn_toLp hg_memLp] with y hy
          change |(hg_memLp.toLp gfun : Euc k → ℝ) y| = _
          rw [hy]
          by_cases hmem : y ∈ A ∩ Sₗ
          · simp only [gfun, Set.indicator_of_mem hmem, sgn]; split_ifs <;> simp
          · simp [gfun, hmem]
        rw [integral_congr_ae hae, integral_indicator_const _ hASl_meas, smul_eq_mul, Measure.real, mul_one]
      have hdom_g := hdom f g
      rw [hg_inner, hg_L1, abs_of_nonneg (setIntegral_nonneg hASl_meas fun _ _ => abs_nonneg _)] at hdom_g
      rw [Measure.restrict_restrict hA]
      have hint1 : IntegrableOn (fun _ : Euc k => M * ‖f‖) (A ∩ Sₗ) := integrableOn_const hASl_fin.ne
      have hint2 : IntegrableOn (fun y : Euc k => |((T f : L2Section k Sₗ) : Euc k → ℝ) y|) (A ∩ Sₗ) :=
        (integral_abs_le_sqrt_area_mul_norm hSₗ_fin hSₗ_meas (T f)).1.integrableOn
      have hsub_int : ∫ y in A ∩ Sₗ, (M * ‖f‖ - |((T f : L2Section k Sₗ) : Euc k → ℝ) y|) =
          (∫ _y in A ∩ Sₗ, M * ‖f‖) - ∫ y in A ∩ Sₗ, |((T f : L2Section k Sₗ) : Euc k → ℝ) y| :=
        integral_sub hint1 hint2
      rw [hsub_int, setIntegral_const, smul_eq_mul, Measure.real]
      linarith
    have hae_imp : ∀ᵐ y ∂volume, y ∈ Sₗ → |((T f : L2Section k Sₗ) : Euc k → ℝ) y| ≤ M * ‖f‖ := by
      have hae_on_Sl' : ∀ᵐ y ∂(volume.restrict Sₗ), 0 ≤ M * ‖f‖ - |((T f : L2Section k Sₗ) : Euc k → ℝ) y| := hae_on_Sl
      rw [ae_restrict_iff' hSₗ_meas] at hae_on_Sl'
      filter_upwards [hae_on_Sl'] with y hy hyS
      have : 0 ≤ M * ‖f‖ - |((T f : L2Section k Sₗ) : Euc k → ℝ) y| := hy hyS
      linarith
    filter_upwards [hae_imp, (T f).2] with y hy hzero
    by_cases hyS : y ∈ Sₗ
    · exact hy hyS
    · rw [hzero hyS, abs_zero]; positivity
  -- Step 2: Finite orthonormal sum bound via countable ℚ^s
  have hhs : ∀ (ι : Type) (s : Finset ι) (e : ι → L2Section k S₀),
      Orthonormal ℝ e → ∑ i ∈ s, ‖T (e i)‖ ^ 2 ≤ M ^ 2 * (volume Sₗ).toReal := by
    intro ι s e he
    have hae_rat : ∀ᵐ y ∂volume, ∀ q : s → ℚ,
        |∑ i : s, (q i : ℝ) * ((T (e i.1) : L2Section k Sₗ) : Euc k → ℝ) y| ≤
          M * Real.sqrt (∑ i : s, (q i : ℝ) ^ 2) := by
      have hcount : ∀ q : s → ℚ,
          ∀ᵐ y ∂volume,
            |∑ i : s, (q i : ℝ) * ((T (e i.1) : L2Section k Sₗ) : Euc k → ℝ) y| ≤
              M * Real.sqrt (∑ i : s, (q i : ℝ) ^ 2) := by
        intro q
        let f : L2Section k S₀ := ∑ i : s, (q i : ℝ) • e i.1
        have hf_norm : ‖f‖ = Real.sqrt (∑ i : s, (q i : ℝ) ^ 2) := by
          have hsq : ‖f‖ ^ 2 = ∑ i : s, (q i : ℝ) ^ 2 := by
            rw [← real_inner_self_eq_norm_sq]
            simp only [f, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_eq_single i]
            · have h1 : ⟪(e i.1 : L2Plane k), (e i.1 : L2Plane k)⟫ = 1 := by
                rw [real_inner_self_eq_norm_sq]
                have hn : ‖(e i.1 : L2Plane k)‖ = 1 := he.1 i.1
                rw [hn, one_pow]
              change ⟪(q i : ℝ) • (e i.1 : L2Plane k), (q i : ℝ) • (e i.1 : L2Plane k)⟫ = (q i : ℝ) ^ 2
              rw [real_inner_smul_left, real_inner_smul_right, h1, mul_one, sq]
            · intro j _ hji
              have hne : j.1 ≠ i.1 := fun h => hji (Subtype.ext h)
              have h0 : ⟪(e j.1 : L2Plane k), (e i.1 : L2Plane k)⟫ = 0 := he.2 hne
              change ⟪(q j : ℝ) • (e j.1 : L2Plane k), (q i : ℝ) • (e i.1 : L2Plane k)⟫ = 0
              rw [real_inner_smul_left, real_inner_smul_right, h0, mul_zero, mul_zero]
            · intro hi; exact absurd (Finset.mem_univ i) hi
          rw [← Real.sqrt_sq (norm_nonneg f), hsq]
        have hTf_ae : ((T f : L2Section k Sₗ) : Euc k → ℝ) =ᵐ[volume]
            fun y => ∑ i : s, (q i : ℝ) * ((T (e i.1) : L2Section k Sₗ) : Euc k → ℝ) y := by
          have hTf : (T f : L2Plane k) = ∑ i : s, (q i : ℝ) • (T (e i.1) : L2Plane k) := by
            change zeroExtL2 k Sₗ (T (∑ i : s, (q i : ℝ) • e i.1)) = _
            simp only [map_sum, map_smul]; rfl
          rw [hTf]
          have hfin_ae : ∀ t : Finset s,
              ((∑ i ∈ t, (q i : ℝ) • (T (e i.1) : L2Plane k) : L2Plane k) : Euc k → ℝ) =ᵐ[volume]
              fun y => ∑ i ∈ t, (q i : ℝ) * ((T (e i.1) : L2Section k Sₗ) : Euc k → ℝ) y := by
            intro t
            induction t using Finset.induction_on with
            | empty =>
              simp only [Finset.sum_empty]
              exact Lp.coeFn_zero ℝ 2 volume
            | @insert a t ha ih =>
              simp_rw [Finset.sum_insert ha]
              filter_upwards [Lp.coeFn_add ((q a : ℝ) • (T (e a.1) : L2Plane k)) _,
                Lp.coeFn_smul (q a : ℝ) (T (e a.1) : L2Plane k), ih] with y h1 h2 h3
              rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3]
          exact hfin_ae Finset.univ
        filter_upwards [hae_bound f, hTf_ae] with y hy hyeq
        rw [← hyeq, ← hf_norm]; exact hy
      exact ae_all_iff.mpr hcount
    have hae_pt : ∀ᵐ y ∂volume,
        ∑ i ∈ s, (((T (e i) : L2Section k Sₗ) : Euc k → ℝ) y) ^ 2 ≤ M ^ 2 := by
      filter_upwards [hae_rat] with y hy
      -- By continuity on ℝ^s and density of ℚ^s, the inequality holds for all c : s → ℝ
      have hreal : ∀ c : s → ℝ,
          |∑ i : s, c i * ((T (e i.1) : L2Section k Sₗ) : Euc k → ℝ) y| ≤
            M * Real.sqrt (∑ i : s, (c i) ^ 2) := by
        intro c
        have hseq : ∀ n : ℕ, ∃ q : s → ℚ, ∀ i : s, |(q i : ℝ) - c i| < 1 / ((n : ℝ) + 1) := by
          intro n
          have h1 : ∀ i : s, ∃ r : ℚ, |(r : ℝ) - c i| < 1 / ((n : ℝ) + 1) := fun i => by
            obtain ⟨r, hr⟩ := Rat.denseRange_cast.exists_dist_lt (c i) (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))
            exact ⟨r, by simpa [Real.dist_eq, abs_sub_comm] using hr⟩
          exact Classical.axiomOfChoice h1
        choose q hq using hseq
        have hq_lim : ∀ i : s, Tendsto (fun n => (q n i : ℝ)) atTop (𝓝 (c i)) := fun i => by
          rw [Metric.tendsto_atTop]
          intro ε hε; obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
          refine ⟨N, fun n hn => ?_⟩
          rw [Real.dist_eq]
          exact (hq n i).trans (by
            have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
            have h2 : 1 / ε < (N : ℝ) + 1 := lt_trans hN (by linarith)
            exact h1.trans_lt ((div_lt_iff₀ (by positivity)).mpr (by have := (div_lt_iff₀ hε).mp h2; linarith)))
        have hlhs : Tendsto (fun n => |∑ i : s, (q n i : ℝ) * ((T (e i.1) : L2Section k Sₗ) : Euc k → ℝ) y|)
            atTop (𝓝 |∑ i : s, c i * ((T (e i.1) : L2Section k Sₗ) : Euc k → ℝ) y|) :=
          (tendsto_finset_sum_e Finset.univ fun i _ => (hq_lim i).mul_const _).abs
        have hrhs : Tendsto (fun n => M * Real.sqrt (∑ i : s, (q n i : ℝ) ^ 2))
            atTop (𝓝 (M * Real.sqrt (∑ i : s, (c i) ^ 2))) :=
          tendsto_const_nhds.mul ((tendsto_finset_sum_e Finset.univ fun i _ => (hq_lim i).pow 2).sqrt)
        exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall fun n => hy (q n))
      set v : s → ℝ := fun i => ((T (e i.1) : L2Section k Sₗ) : Euc k → ℝ) y
      have hv := hreal v
      have hsum_eq : ∑ i : s, v i * v i = ∑ i ∈ s, (((T (e i) : L2Section k Sₗ) : Euc k → ℝ) y) ^ 2 := by
        simp_rw [← sq]; exact Finset.sum_coe_sort s (fun i => (((T (e i) : L2Section k Sₗ) : Euc k → ℝ) y) ^ 2)
      have hsq_eq : ∑ i : s, (v i) ^ 2 = ∑ i ∈ s, (((T (e i) : L2Section k Sₗ) : Euc k → ℝ) y) ^ 2 :=
        Finset.sum_coe_sort s (fun i => (((T (e i) : L2Section k Sₗ) : Euc k → ℝ) y) ^ 2)
      rw [hsum_eq, hsq_eq, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hv
      set S := ∑ i ∈ s, (((T (e i) : L2Section k Sₗ) : Euc k → ℝ) y) ^ 2
      have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hsq_S : (Real.sqrt S) ^ 2 = S := Real.sq_sqrt hS_nn
      nlinarith [Real.sqrt_nonneg S]
    have hzero_all : ∀ᵐ y ∂volume, y ∉ Sₗ →
        ∑ i ∈ s, (((T (e i) : L2Section k Sₗ) : Euc k → ℝ) y) ^ 2 = 0 := by
      have h1 : ∀ i : s, ∀ᵐ y ∂volume, y ∉ Sₗ → ((T (e i.1) : L2Section k Sₗ) : Euc k → ℝ) y = 0 :=
        fun i => (T (e i.1)).2
      filter_upwards [ae_all_iff.mpr h1] with y hy hyS
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [hy ⟨i, hi⟩ hyS, zero_pow two_ne_zero]
    have hsum_int : ∑ i ∈ s, ‖T (e i)‖ ^ 2 =
        ∫ y : Euc k, ∑ i ∈ s, (((T (e i) : L2Section k Sₗ) : Euc k → ℝ) y) ^ 2 := by
      rw [integral_finset_sum_e s fun i _ =>
        ((Lp.memLp (T (e i) : L2Plane k)).integrable_mul (Lp.memLp (T (e i) : L2Plane k))).congr
          (Eventually.of_forall fun _ => by simp [Pi.mul_apply, sq])]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← real_inner_self_eq_norm_sq, inner_L2Section_eq]
      refine integral_congr_ae (Eventually.of_forall fun _ => by simp [sq])
    rw [hsum_int]
    have hdom_int : Integrable (Sₗ.indicator (fun _ : Euc k => M ^ 2)) :=
      (integrableOn_const hSₗ_fin.ne).integrable_indicator hSₗ_meas
    calc ∫ y : Euc k, ∑ i ∈ s, (((T (e i) : L2Section k Sₗ) : Euc k → ℝ) y) ^ 2
        ≤ ∫ y : Euc k, Sₗ.indicator (fun _ : Euc k => M ^ 2) y := by
          refine integral_mono_ae
            (integrable_finset_sum_e s fun i _ =>
              ((Lp.memLp (T (e i) : L2Plane k)).integrable_mul (Lp.memLp (T (e i) : L2Plane k))).congr
                (Eventually.of_forall fun _ => by simp [Pi.mul_apply, sq]))
            hdom_int ?_
          filter_upwards [hae_pt, hzero_all] with y hpt hz
          by_cases hy : y ∈ Sₗ
          · rw [Set.indicator_of_mem hy]; exact hpt
          · rw [Set.indicator_of_notMem hy, hz hy]
      _ = (volume Sₗ).toReal * M ^ 2 := by
          rw [integral_indicator_const _ hSₗ_meas, smul_eq_mul, Measure.real]
      _ = M ^ 2 * (volume Sₗ).toReal := mul_comm _ _
  refine ⟨hhs, ?_⟩
  -- Step 3: Deduce ApproxFinRank T from HilbertBasis + Summable ‖T (b i)‖^2!
  intro ε hε
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℝ (L2Section k S₀)
  have hsum_norm : Summable (fun i : ι => ‖T (b i)‖ ^ 2) :=
    summable_of_sum_le (fun _ => sq_nonneg _) (fun s => hhs (ι : Type) s b b.orthonormal)
  have hhasSum : Tendsto (fun t : Finset ι => ∑ i ∈ t, ‖T (b i)‖ ^ 2) atTop (𝓝 (∑' i : ι, ‖T (b i)‖ ^ 2)) :=
    hsum_norm.hasSum
  rw [Metric.tendsto_atTop] at hhasSum
  obtain ⟨s, hs⟩ := hhasSum (ε ^ 2 / 4) (by positivity)
  -- Finite-rank approximant F(x) = ∑ i ∈ s, ⟪b i, x⟫ • T (b i)
  let F : L2Section k S₀ →L[ℝ] L2Section k Sₗ :=
    ∑ i ∈ s, (InnerProductSpace.toDual ℝ (L2Section k S₀) (b i)).smulRight (T (b i))
  have hF_fd : FiniteDimensional ℝ (LinearMap.range F.toLinearMap) := by
    have hsub : LinearMap.range F.toLinearMap ≤ Submodule.span ℝ (Finset.image (fun i => T (b i)) s : Set (L2Section k Sₗ)) := by
      rintro _ ⟨x, rfl⟩
      have hFx : F x = ∑ i ∈ s, ⟪b i, x⟫ • T (b i) := by
        simp only [F, clm_finset_sum_apply, ContinuousLinearMap.smulRight_apply,
          InnerProductSpace.toDual_apply_apply]
      change F x ∈ _
      rw [hFx]
      refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hi))
    exact Submodule.finiteDimensional_of_le hsub
  refine ⟨F, hF_fd, ?_⟩
  -- Bound ‖T - F‖ ≤ ε / 2 < ε via Parseval + Cauchy–Schwarz!
  have htail_le : ∀ t : Finset ι, Disjoint s t →
      ∑ i ∈ t, ‖T (b i)‖ ^ 2 ≤ ε ^ 2 / 4 := by
    intro t hdisj
    have h2 : ∑ i ∈ s, ‖T (b i)‖ ^ 2 + ∑ i ∈ t, ‖T (b i)‖ ^ 2 ≤ ∑' i : ι, ‖T (b i)‖ ^ 2 := by
      rw [← Finset.sum_union hdisj]
      exact hsum_norm.sum_le_tsum (s ∪ t) (fun _ _ => sq_nonneg _)
    have h3 : (∑' i : ι, ‖T (b i)‖ ^ 2) - ∑ i ∈ s, ‖T (b i)‖ ^ 2 < ε ^ 2 / 4 := by
      have hs' := hs s Finset.Subset.rfl
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hsum_norm.sum_le_tsum s fun _ _ => sq_nonneg _))] at hs'
      exact hs'
    linarith
  have hnorm_le : ‖T - F‖ ≤ ε / 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
    have hrepr : HasSum (fun i : ι => (b.repr x i) • b i) x := b.hasSum_repr x
    have hTrepr : HasSum (fun i : ι => (b.repr x i) • T (b i)) (T x) := by
      simpa [Function.comp_def, map_smul] using hrepr.map T T.continuous
    have hFx : F x = ∑ i ∈ s, (b.repr x i) • T (b i) := by
      simp only [F, clm_finset_sum_apply,
        ContinuousLinearMap.smulRight_apply, InnerProductSpace.toDual_apply_apply]
      refine Finset.sum_congr rfl fun i _ => by rw [b.repr_apply_apply]
    have hlim_norm : Tendsto (fun t : Finset ι => ‖(∑ i ∈ t, (b.repr x i) • T (b i)) - F x‖)
        atTop (𝓝 ‖(T - F) x‖) := by
      have h1 : Tendsto (fun t : Finset ι => (∑ i ∈ t, (b.repr x i) • T (b i)) - F x) atTop (𝓝 (T x - F x)) :=
        hTrepr.sub_const (F x)
      exact h1.norm
    refine le_of_tendsto hlim_norm ?_
    filter_upwards [eventually_ge_atTop s] with t ht
    rw [hFx, ← Finset.sum_sdiff ht, add_sub_cancel_right]
    set u := t \ s
    have hdisj : Disjoint s u := Finset.disjoint_sdiff
    calc ‖∑ i ∈ u, (b.repr x i) • T (b i)‖
        ≤ ∑ i ∈ u, ‖(b.repr x i) • T (b i)‖ := norm_sum_le _ _
      _ = ∑ i ∈ u, |b.repr x i| * ‖T (b i)‖ := by
          refine Finset.sum_congr rfl fun i _ => by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ Real.sqrt (∑ i ∈ u, |b.repr x i| ^ 2) * Real.sqrt (∑ i ∈ u, ‖T (b i)‖ ^ 2) := by
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq u (fun i => |b.repr x i|) (fun i => ‖T (b i)‖)
          rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _),
            ← Real.sqrt_sq (Finset.sum_nonneg fun _ _ => by positivity)]
          exact Real.sqrt_le_sqrt hcs
      _ ≤ ‖x‖ * (ε / 2) := by
          have h1 : Real.sqrt (∑ i ∈ u, |b.repr x i| ^ 2) ≤ ‖x‖ := by
            have hparseval : ∑ i ∈ u, |b.repr x i| ^ 2 ≤ ‖x‖ ^ 2 := by
              have hhs_x : HasSum (fun i : ι => ‖b.repr x i‖ ^ 2) (‖x‖ ^ 2) := by
                have := lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (b.repr x)
                simpa [Real.rpow_two, b.repr.norm_map x] using this
              have hle := hhs_x.summable.sum_le_tsum u (fun _ _ => sq_nonneg _)
              rw [hhs_x.tsum_eq] at hle
              simpa [Real.norm_eq_abs] using hle
            rw [← Real.sqrt_sq (norm_nonneg x)]; exact Real.sqrt_le_sqrt hparseval
          have h2 : Real.sqrt (∑ i ∈ u, ‖T (b i)‖ ^ 2) ≤ ε / 2 := by
            rw [← Real.sqrt_sq (by positivity : 0 ≤ ε / 2)]
            exact Real.sqrt_le_sqrt (by linarith [htail_le u hdisj])
          exact mul_le_mul h1 h2 (Real.sqrt_nonneg _) (norm_nonneg x)
      _ = (ε / 2) * ‖x‖ := mul_comm _ _
  linarith

/-- Hilbert–Schmidt bound, `ApproxFinRank`, and compactness of `transmissionOp k E l O`. -/
theorem transmissionOp_hs_and_approxFinRank {k : ℕ} (hk : 1 ≤ k) {E l : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) {O : Set (SlabPoint k)} (hO : IsBoundedOpenSlab k l O) :
    (∀ (ι : Type) (s : Finset ι) (e : ι → L2Section k (sectionAt O 0)),
      Orthonormal ℝ e →
      ∑ i ∈ s, ‖transmissionOp k E l O (e i)‖ ^ 2 ≤
        (freeKernel k E l 0) ^ 2 * sectionArea O 0 * sectionArea O l) ∧
    ApproxFinRank (transmissionOp k E l O) := by
  obtain ⟨hS0_open, hS0_fin⟩ := sectionAt_isOpen_and_finite hO ⟨le_rfl, hl.le⟩
  obtain ⟨hSl_open, hSl_fin⟩ := sectionAt_isOpen_and_finite hO ⟨hl.le, le_rfl⟩
  set M : ℝ := freeKernel k E l 0 * Real.sqrt (sectionArea O 0)
  have hM_nn : 0 ≤ M := mul_nonneg (freeKernel_zero_pos hl hE).le (Real.sqrt_nonneg _)
  have hdom : ∀ (f : L2Section k (sectionAt O 0)) (g : L2Section k (sectionAt O l)),
      |⟪g, transmissionOp k E l O f⟫| ≤ M * ‖f‖ * ∫ y : Euc k, |(g : Euc k → ℝ) y| := by
    intro f g
    choose fn _ hfn_lim using fun n : ℕ =>
      exists_testFnPlane_approx hS0_open f (ε := 1 / ((n : ℝ) + 1)) (by positivity)
    choose gn _ hgn_lim using fun n : ℕ =>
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
    have hL1_g : Tendsto (fun n => ∫ y : Euc k, |((toL2Section (gn n) : L2Section k (sectionAt O l)) : Euc k → ℝ) y|)
        atTop (𝓝 (∫ y : Euc k, |(g : Euc k → ℝ) y|)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      rw [Metric.tendsto_atTop] at hgn_t
      obtain ⟨N, hN⟩ := hgn_t (ε / (Real.sqrt (sectionArea O l) + 1)) (by positivity)
      refine ⟨N, fun n hn => ?_⟩
      rw [Real.dist_eq]
      have hdiff_le : |(∫ y : Euc k, |((toL2Section (gn n) : L2Section k (sectionAt O l)) : Euc k → ℝ) y|) -
          (∫ y : Euc k, |(g : Euc k → ℝ) y|)| ≤
          ∫ y : Euc k, |((toL2Section (gn n) - g : L2Section k (sectionAt O l)) : Euc k → ℝ) y| := by
        rw [← integral_sub
          (integral_abs_le_sqrt_area_mul_norm hSl_fin hSl_open.measurableSet _).1
          (integral_abs_le_sqrt_area_mul_norm hSl_fin hSl_open.measurableSet _).1]
        refine (abs_integral_le_integral_abs).trans (integral_mono_ae
          (((integral_abs_le_sqrt_area_mul_norm hSl_fin hSl_open.measurableSet _).1.sub
            (integral_abs_le_sqrt_area_mul_norm hSl_fin hSl_open.measurableSet _).1).norm)
          (integral_abs_le_sqrt_area_mul_norm hSl_fin hSl_open.measurableSet (toL2Section (gn n) - g)).1 ?_)
        filter_upwards [Lp.coeFn_sub (toL2Section (gn n) : L2Plane k) (g : L2Plane k)] with y hy
        change |(|((toL2Section (gn n) : L2Plane k)) y| - |(g : L2Plane k) y|)| ≤
          |((toL2Section (gn n) : L2Plane k) - (g : L2Plane k)) y|
        rw [hy, Pi.sub_apply]
        exact abs_abs_sub_abs_le _ _
      have hcs := (integral_abs_le_sqrt_area_mul_norm hSl_fin hSl_open.measurableSet (toL2Section (gn n) - g)).2
      have hgn_lt : ‖toL2Section (gn n) - g‖ < ε / (Real.sqrt (sectionArea O l) + 1) := by
        simpa [dist_eq_norm] using hN n hn
      calc |(∫ y, |((toL2Section (gn n) : L2Section k (sectionAt O l)) : Euc k → ℝ) y|) - (∫ y, |(g : Euc k → ℝ) y|)|
          ≤ Real.sqrt (sectionArea O l) * ‖toL2Section (gn n) - g‖ := hdiff_le.trans hcs
        _ ≤ (Real.sqrt (sectionArea O l) + 1) * ‖toL2Section (gn n) - g‖ := by nlinarith [norm_nonneg (toL2Section (gn n) - g)]
        _ < (Real.sqrt (sectionArea O l) + 1) * (ε / (Real.sqrt (sectionArea O l) + 1)) :=
            mul_lt_mul_of_pos_left hgn_lt (by positivity)
        _ = ε := by field_simp
    have hlhs := (Filter.Tendsto.inner (𝕜 := ℝ) hgn_t ((transmissionOp k E l O).continuous.tendsto f |>.comp hfn_t)).abs
    have hrhs := ((tendsto_const_nhds (x := M)).mul hfn_t.norm).mul hL1_g
    refine le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall fun n => ?_)
    dsimp only
    rw [Function.comp_apply, transmissionOp_inner_eq_endPairing hk hl hE hO]
    have h1 := abs_endPairing_le_freeKernel hk hl hE hO (fn n) (gn n)
    have hf_L1 := (integral_abs_le_sqrt_area_mul_norm hS0_fin hS0_open.measurableSet (toL2Section (fn n))).2
    have hf_eq : ∫ y' : Euc k, |(fn n).toFun y'| =
        ∫ y' : Euc k, |((toL2Section (fn n) : L2Section k (sectionAt O 0)) : Euc k → ℝ) y'| :=
      integral_congr_ae ((toL2Section_coeFn (fn n)).mono fun _ h => by dsimp only; rw [h])
    have hg_eq : ∫ y : Euc k, |(gn n).toFun y| =
        ∫ y : Euc k, |((toL2Section (gn n) : L2Section k (sectionAt O l)) : Euc k → ℝ) y| :=
      integral_congr_ae ((toL2Section_coeFn (gn n)).mono fun _ h => by dsimp only; rw [h])
    have hinner_le : ∀ y : Euc k,
        ∫ y' : Euc k, freeKernel k E l (y - y') * |(fn n).toFun y'| ≤ M * ‖toL2Section (fn n)‖ := fun y => by
      have hint1 : Integrable (fun y' : Euc k => freeKernel k E l (y - y') * |(fn n).toFun y'|) :=
        (((continuous_freeKernel hl hE).comp (continuous_const.sub continuous_id)).mul
          (fn n).contDiff.continuous.abs).integrable_of_hasCompactSupport
          ((fn n).hasCompactSupport.comp_left abs_zero).mul_left
      have hint2 : Integrable (fun y' : Euc k => freeKernel k E l 0 * |(fn n).toFun y'|) :=
        ((fn n).contDiff.continuous.abs.integrable_of_hasCompactSupport
          ((fn n).hasCompactSupport.comp_left abs_zero)).const_mul _
      calc ∫ y' : Euc k, freeKernel k E l (y - y') * |(fn n).toFun y'|
          ≤ ∫ y' : Euc k, freeKernel k E l 0 * |(fn n).toFun y'| :=
            integral_mono hint1 hint2 fun y' =>
              mul_le_mul_of_nonneg_right ((le_abs_self _).trans (freeKernel_le_zero hl hE (y - y'))) (abs_nonneg _)
        _ = freeKernel k E l 0 * ∫ y' : Euc k, |(fn n).toFun y'| := integral_const_mul _ _
        _ ≤ freeKernel k E l 0 * (Real.sqrt (sectionArea O 0) * ‖toL2Section (fn n)‖) := by
            rw [hf_eq]; exact mul_le_mul_of_nonneg_left hf_L1 (freeKernel_zero_pos hl hE).le
        _ = M * ‖toL2Section (fn n)‖ := by dsimp [M]; ring
    have hint_out1 : Integrable (fun y : Euc k =>
        |(gn n).toFun y| * ∫ y' : Euc k, freeKernel k E l (y - y') * |(fn n).toFun y'|) := by
      have hcin : Continuous (fun y : Euc k => ∫ y' : Euc k, freeKernel k E l (y - y') * |(fn n).toFun y'|) := by
        refine MeasureTheory.continuous_of_dominated
          (bound := fun y' : Euc k => freeKernel k E l 0 * |(fn n).toFun y'|) ?_ ?_
          (((fn n).contDiff.continuous.abs.integrable_of_hasCompactSupport
            ((fn n).hasCompactSupport.comp_left abs_zero)).const_mul _) ?_
        · intro y
          exact (((continuous_freeKernel hl hE).comp (continuous_const.sub continuous_id)).mul
            (fn n).contDiff.continuous.abs).aestronglyMeasurable
        · intro y; refine Eventually.of_forall fun y' => ?_
          rw [Real.norm_eq_abs, abs_mul, abs_abs]
          exact mul_le_mul_of_nonneg_right (freeKernel_le_zero hl hE (y - y')) (abs_nonneg _)
        · refine Eventually.of_forall fun y' => ?_
          exact ((continuous_freeKernel hl hE).comp (continuous_id.sub continuous_const)).mul continuous_const
      exact ((gn n).contDiff.continuous.abs.mul hcin).integrable_of_hasCompactSupport
        ((gn n).hasCompactSupport.comp_left abs_zero).mul_right
    calc |endPairing hl hE hO.1 (fn n) (gn n)|
        ≤ ∫ y : Euc k, |(gn n).toFun y| * ∫ y' : Euc k, freeKernel k E l (y - y') * |(fn n).toFun y'| := h1
      _ ≤ ∫ y : Euc k, |(gn n).toFun y| * (M * ‖toL2Section (fn n)‖) :=
          integral_mono hint_out1
            (((gn n).contDiff.continuous.abs.integrable_of_hasCompactSupport
              ((gn n).hasCompactSupport.comp_left abs_zero)).mul_const _)
            fun y => mul_le_mul_of_nonneg_left (hinner_le y) (abs_nonneg _)
      _ = (∫ y : Euc k, |(gn n).toFun y|) * (M * ‖toL2Section (fn n)‖) := integral_mul_const _ _
      _ = M * ‖toL2Section (fn n)‖ * ∫ y : Euc k, |((toL2Section (gn n) : L2Section k (sectionAt O l)) : Euc k → ℝ) y| := by
          rw [hg_eq]; ring
  obtain ⟨hhs, happrox⟩ := hs_and_approxFinRank_of_L1_dom
    hS0_open.measurableSet hSl_open.measurableSet hSl_fin (transmissionOp k E l O) hM_nn hdom
  refine ⟨fun ι s e he => ?_, happrox⟩
  have h1 := hhs ι s e he
  have hM2 : M ^ 2 = (freeKernel k E l 0) ^ 2 * sectionArea O 0 := by
    dsimp [M, sectionArea]; rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
  simpa [hM2, sectionArea, mul_assoc] using h1

theorem transmissionOp_approxFinRank {k : ℕ} (hk : 1 ≤ k) {E l : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) {O : Set (SlabPoint k)} (hO : IsBoundedOpenSlab k l O) :
    ApproxFinRank (transmissionOp k E l O) :=
  (transmissionOp_hs_and_approxFinRank hk hl hE hO).2

theorem transmissionOp_isCompact {k : ℕ} (hk : 1 ≤ k) {E l : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) {O : Set (SlabPoint k)} (hO : IsBoundedOpenSlab k l O) :
    IsCompactOperator (transmissionOp k E l O) :=
  isCompactOperator_of_approxFinRank (transmissionOp_approxFinRank hk hl hE hO)

theorem fullSlabRestrictionOp_approxFinRank {k : ℕ} (hk : 1 ≤ k) {E l : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) {O : Set (SlabPoint k)} (hO : IsBoundedOpenSlab k l O) :
    ApproxFinRank (fullSlabRestrictionOp k E l O) := by
  obtain ⟨hS0_open, hS0_fin⟩ := sectionAt_isOpen_and_finite hO ⟨le_rfl, hl.le⟩
  obtain ⟨hSl_open, hSl_fin⟩ := sectionAt_isOpen_and_finite hO ⟨hl.le, le_rfl⟩
  set M : ℝ := freeKernel k E l 0 * Real.sqrt (sectionArea O 0)
  have hM_nn : 0 ≤ M := mul_nonneg (freeKernel_zero_pos hl hE).le (Real.sqrt_nonneg _)
  refine (hs_and_approxFinRank_of_L1_dom hS0_open.measurableSet hSl_open.measurableSet hSl_fin
    (fullSlabRestrictionOp k E l O) hM_nn ?_).2
  intro f g
  choose fn _ hfn_lim using fun n : ℕ =>
    exists_testFnPlane_approx hS0_open f (ε := 1 / ((n : ℝ) + 1)) (by positivity)
  choose gn _ hgn_lim using fun n : ℕ =>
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
  have hL1_g : Tendsto (fun n => ∫ y : Euc k, |((toL2Section (gn n) : L2Section k (sectionAt O l)) : Euc k → ℝ) y|)
      atTop (𝓝 (∫ y : Euc k, |(g : Euc k → ℝ) y|)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    rw [Metric.tendsto_atTop] at hgn_t
    obtain ⟨N, hN⟩ := hgn_t (ε / (Real.sqrt (sectionArea O l) + 1)) (by positivity)
    refine ⟨N, fun n hn => ?_⟩; rw [Real.dist_eq]
    have hdiff_le : |(∫ y : Euc k, |((toL2Section (gn n) : L2Section k (sectionAt O l)) : Euc k → ℝ) y|) -
        (∫ y : Euc k, |(g : Euc k → ℝ) y|)| ≤
        ∫ y : Euc k, |((toL2Section (gn n) - g : L2Section k (sectionAt O l)) : Euc k → ℝ) y| := by
      rw [← integral_sub
        (integral_abs_le_sqrt_area_mul_norm hSl_fin hSl_open.measurableSet _).1
        (integral_abs_le_sqrt_area_mul_norm hSl_fin hSl_open.measurableSet _).1]
      refine (abs_integral_le_integral_abs).trans (integral_mono_ae
        (((integral_abs_le_sqrt_area_mul_norm hSl_fin hSl_open.measurableSet _).1.sub
          (integral_abs_le_sqrt_area_mul_norm hSl_fin hSl_open.measurableSet _).1).norm)
        (integral_abs_le_sqrt_area_mul_norm hSl_fin hSl_open.measurableSet (toL2Section (gn n) - g)).1 ?_)
      filter_upwards [Lp.coeFn_sub (toL2Section (gn n) : L2Plane k) (g : L2Plane k)] with y hy
      change |(|((toL2Section (gn n) : L2Plane k)) y| - |(g : L2Plane k) y|)| ≤
        |((toL2Section (gn n) : L2Plane k) - (g : L2Plane k)) y|
      rw [hy, Pi.sub_apply]; exact abs_abs_sub_abs_le _ _
    have hcs := (integral_abs_le_sqrt_area_mul_norm hSl_fin hSl_open.measurableSet (toL2Section (gn n) - g)).2
    have hgn_lt : ‖toL2Section (gn n) - g‖ < ε / (Real.sqrt (sectionArea O l) + 1) := by
      simpa [dist_eq_norm] using hN n hn
    calc |(∫ y, |((toL2Section (gn n) : L2Section k (sectionAt O l)) : Euc k → ℝ) y|) - (∫ y, |(g : Euc k → ℝ) y|)|
        ≤ Real.sqrt (sectionArea O l) * ‖toL2Section (gn n) - g‖ := hdiff_le.trans hcs
      _ ≤ (Real.sqrt (sectionArea O l) + 1) * ‖toL2Section (gn n) - g‖ := by nlinarith [norm_nonneg (toL2Section (gn n) - g)]
      _ < (Real.sqrt (sectionArea O l) + 1) * (ε / (Real.sqrt (sectionArea O l) + 1)) :=
          mul_lt_mul_of_pos_left hgn_lt (by positivity)
      _ = ε := by field_simp
  have hlhs := (Filter.Tendsto.inner (𝕜 := ℝ) hgn_t ((fullSlabRestrictionOp k E l O).continuous.tendsto f |>.comp hfn_t)).abs
  have hrhs := ((tendsto_const_nhds (x := M)).mul hfn_t.norm).mul hL1_g
  refine le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply, fullSlabRestrictionOp, ContinuousLinearMap.comp_apply]
  rw [ContinuousLinearMap.adjoint_inner_right]
  let fU : TestFnPlane k Set.univ := ⟨(fn n).toFun, (fn n).contDiff, (fn n).hasCompactSupport, Set.subset_univ _⟩
  let gU : TestFnPlane k Set.univ := ⟨(gn n).toFun, (gn n).contDiff, (gn n).hasCompactSupport, Set.subset_univ _⟩
  have hUeq : ⟪zeroExtL2 k (sectionAt O l) (toL2Section (gn n)),
      fullSlabOp k E l (zeroExtL2 k (sectionAt O 0) (toL2Section (fn n)))⟫ =
      ∫ y : Euc k, (gn n).toFun y * ∫ y' : Euc k, freeKernel k E l (y - y') * (fn n).toFun y' :=
    fullSlabOp_spec hk hl hE fU gU
  rw [hUeq]
  have hf_L1 := (integral_abs_le_sqrt_area_mul_norm hS0_fin hS0_open.measurableSet (toL2Section (fn n))).2
  have hf_eq : ∫ y' : Euc k, |(fn n).toFun y'| =
      ∫ y' : Euc k, |((toL2Section (fn n) : L2Section k (sectionAt O 0)) : Euc k → ℝ) y'| :=
    integral_congr_ae ((toL2Section_coeFn (fn n)).mono fun _ h => by dsimp only; rw [h])
  have hg_eq : ∫ y : Euc k, |(gn n).toFun y| =
      ∫ y : Euc k, |((toL2Section (gn n) : L2Section k (sectionAt O l)) : Euc k → ℝ) y| :=
    integral_congr_ae ((toL2Section_coeFn (gn n)).mono fun _ h => by dsimp only; rw [h])
  have hinner_le : ∀ y : Euc k,
      |∫ y' : Euc k, freeKernel k E l (y - y') * (fn n).toFun y'| ≤ M * ‖toL2Section (fn n)‖ := fun y => by
    have hint1 : Integrable (fun y' : Euc k => freeKernel k E l (y - y') * (fn n).toFun y') :=
      (((continuous_freeKernel hl hE).comp (continuous_const.sub continuous_id)).mul
        (fn n).contDiff.continuous).integrable_of_hasCompactSupport (fn n).hasCompactSupport.mul_left
    have hint2 : Integrable (fun y' : Euc k => freeKernel k E l 0 * |(fn n).toFun y'|) :=
      ((fn n).contDiff.continuous.abs.integrable_of_hasCompactSupport
        ((fn n).hasCompactSupport.comp_left abs_zero)).const_mul _
    calc |∫ y' : Euc k, freeKernel k E l (y - y') * (fn n).toFun y'|
        ≤ ∫ y' : Euc k, |freeKernel k E l (y - y') * (fn n).toFun y'| := abs_integral_le_integral_abs
      _ ≤ ∫ y' : Euc k, freeKernel k E l 0 * |(fn n).toFun y'| :=
          integral_mono hint1.norm hint2 fun y' => by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_right (freeKernel_le_zero hl hE (y - y')) (abs_nonneg _)
      _ = freeKernel k E l 0 * ∫ y' : Euc k, |(fn n).toFun y'| := integral_const_mul _ _
      _ ≤ freeKernel k E l 0 * (Real.sqrt (sectionArea O 0) * ‖toL2Section (fn n)‖) := by
          rw [hf_eq]; exact mul_le_mul_of_nonneg_left hf_L1 (freeKernel_zero_pos hl hE).le
      _ = M * ‖toL2Section (fn n)‖ := by dsimp [M]; ring
  have hint_out : Integrable (fun y : Euc k =>
      (gn n).toFun y * ∫ y' : Euc k, freeKernel k E l (y - y') * (fn n).toFun y') := by
    have hcin : Continuous (fun y : Euc k => ∫ y' : Euc k, freeKernel k E l (y - y') * (fn n).toFun y') := by
      refine MeasureTheory.continuous_of_dominated
        (bound := fun y' : Euc k => freeKernel k E l 0 * |(fn n).toFun y'|) ?_ ?_
        (((fn n).contDiff.continuous.abs.integrable_of_hasCompactSupport
          ((fn n).hasCompactSupport.comp_left abs_zero)).const_mul _) ?_
      · intro y
        exact (((continuous_freeKernel hl hE).comp (continuous_const.sub continuous_id)).mul
          (fn n).contDiff.continuous).aestronglyMeasurable
      · intro y; refine Eventually.of_forall fun y' => ?_
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (freeKernel_le_zero hl hE (y - y')) (abs_nonneg _)
      · refine Eventually.of_forall fun y' => ?_
        exact ((continuous_freeKernel hl hE).comp (continuous_id.sub continuous_const)).mul continuous_const
    exact ((gn n).contDiff.continuous.mul hcin).integrable_of_hasCompactSupport (gn n).hasCompactSupport.mul_right
  calc |∫ y : Euc k, (gn n).toFun y * ∫ y' : Euc k, freeKernel k E l (y - y') * (fn n).toFun y'|
      ≤ ∫ y : Euc k, |(gn n).toFun y * ∫ y' : Euc k, freeKernel k E l (y - y') * (fn n).toFun y'| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ y : Euc k, |(gn n).toFun y| * (M * ‖toL2Section (fn n)‖) :=
        integral_mono hint_out.norm
          (((gn n).contDiff.continuous.abs.integrable_of_hasCompactSupport
            ((gn n).hasCompactSupport.comp_left abs_zero)).mul_const _)
          fun y => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hinner_le y) (abs_nonneg _)
    _ = (∫ y : Euc k, |(gn n).toFun y|) * (M * ‖toL2Section (fn n)‖) := integral_mul_const _ _
    _ = M * ‖toL2Section (fn n)‖ * ∫ y : Euc k, |((toL2Section (gn n) : L2Section k (sectionAt O l)) : Euc k → ℝ) y| := by
        rw [hg_eq]; ring

/-! ## 5. Measurable kernel `K` and Lemma 2.1 (`lemma_2_1`) -/

/-- If `F ∈ L¹(Euc k × Euc k)` has `∫_{A ×ˢ B} F ≥ 0` for all measurable `A, B` of finite measure,
then `0 ≤ F` a.e. on `Euc k × Euc k`. -/
lemma ae_nonneg_prod_of_rectangles {k : ℕ} {F : Euc k × Euc k → ℝ}
    (hF_int : Integrable F (volume : Measure (Euc k × Euc k)))
    (hrect : ∀ A B : Set (Euc k), MeasurableSet A → MeasurableSet B →
      volume A < ⊤ → volume B < ⊤ → 0 ≤ ∫ p in A ×ˢ B, F p) :
    0 ≤ᵐ[volume] F := by
  -- Helper: any finite union of bounded measurable rectangles can be written as a finite disjoint
  -- union of bounded measurable rectangles.
  let IsFinDisjRects : Set (Euc k × Euc k) → Prop := fun E =>
    ∃ (n : ℕ) (A B : Fin n → Set (Euc k)),
      (∀ i, MeasurableSet (A i) ∧ volume (A i) < ⊤) ∧
      (∀ i, MeasurableSet (B i) ∧ volume (B i) < ⊤) ∧
      Pairwise (fun i j => Disjoint (A i ×ˢ B i) (A j ×ˢ B j)) ∧
      E = ⋃ i : Fin n, A i ×ˢ B i
  have hdisj_int : ∀ {E}, IsFinDisjRects E → 0 ≤ ∫ p in E, F p := by
    rintro E ⟨n, A, B, hA, hB, hpair, rfl⟩
    have hmeas : ∀ i : Fin n, MeasurableSet (A i ×ˢ B i) := fun i => (hA i).1.prod (hB i).1
    have hsum : ∫ p in ⋃ i : Fin n, A i ×ˢ B i, F p = ∑ i : Fin n, ∫ p in A i ×ˢ B i, F p := by
      have := integral_iUnion_fintype hmeas hpair (fun _ => hF_int.integrableOn)
      simpa using this
    rw [hsum]
    exact Finset.sum_nonneg fun i _ => hrect (A i) (B i) (hA i).1 (hB i).1 (hA i).2 (hB i).2
  have hdiff_rect : ∀ {A₁ B₁ A₂ B₂ : Set (Euc k)},
      MeasurableSet A₁ → volume A₁ < ⊤ → MeasurableSet B₁ → volume B₁ < ⊤ →
      MeasurableSet A₂ → MeasurableSet B₂ →
      IsFinDisjRects ((A₁ ×ˢ B₁) \ (A₂ ×ˢ B₂)) := by
    intro A₁ B₁ A₂ B₂ hA₁ hA₁f hB₁ hB₁f hA₂ hB₂
    refine ⟨2, ![A₁ \ A₂, A₁ ∩ A₂], ![B₁, B₁ \ B₂], ?_, ?_, ?_, ?_⟩
    · intro i; fin_cases i
      · exact ⟨hA₁.diff hA₂, lt_of_le_of_lt (measure_mono Set.diff_subset) hA₁f⟩
      · exact ⟨hA₁.inter hA₂, lt_of_le_of_lt (measure_mono Set.inter_subset_left) hA₁f⟩
    · intro i; fin_cases i
      · exact ⟨hB₁, hB₁f⟩
      · exact ⟨hB₁.diff hB₂, lt_of_le_of_lt (measure_mono Set.diff_subset) hB₁f⟩
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact Set.disjoint_left.mpr fun ⟨x, _⟩ h1 h2 => h1.1.2 h2.1.2
      · exact Set.disjoint_left.mpr fun ⟨x, _⟩ h1 h2 => h2.1.2 h1.1.2
      · exact (hij rfl).elim
    · ext ⟨x, y⟩
      simp only [Set.mem_diff, Set.mem_prod, Set.mem_iUnion, Fin.exists_fin_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Set.mem_inter_iff]
      tauto
  have hdiff_fin : ∀ {E} {A₂ B₂ : Set (Euc k)}, IsFinDisjRects E →
      MeasurableSet A₂ → MeasurableSet B₂ → IsFinDisjRects (E \ (A₂ ×ˢ B₂)) := by
    rintro E A₂ B₂ ⟨n, A, B, hA, hB, hpair, rfl⟩ hA₂ hB₂
    -- Each (A i ×ˢ B i) \ (A₂ ×ˢ B₂) splits into 2 disjoint rectangles; reindex by Fin (n + n)
    refine ⟨n + n,
      fun m => if h : m.1 < n then A ⟨m.1, h⟩ \ A₂ else A ⟨m.1 - n, by omega⟩ ∩ A₂,
      fun m => if h : m.1 < n then B ⟨m.1, h⟩ else B ⟨m.1 - n, by omega⟩ \ B₂,
      ?_, ?_, ?_, ?_⟩
    · intro m; dsimp only; split_ifs with h
      · exact ⟨(hA _).1.diff hA₂, lt_of_le_of_lt (measure_mono Set.diff_subset) (hA _).2⟩
      · exact ⟨(hA _).1.inter hA₂, lt_of_le_of_lt (measure_mono Set.inter_subset_left) (hA _).2⟩
    · intro m; dsimp only; split_ifs with h
      · exact hB _
      · exact ⟨(hB _).1.diff hB₂, lt_of_le_of_lt (measure_mono Set.diff_subset) (hB _).2⟩
    · intro i j hij
      rw [Set.disjoint_left]
      rintro ⟨x, y⟩ h1 h2
      dsimp only at h1 h2
      by_cases hi : i.1 < n <;> by_cases hj : j.1 < n
      · simp only [hi, hj, ↓reduceDIte, Set.mem_prod, Set.mem_diff] at h1 h2
        have hne : (⟨i.1, hi⟩ : Fin n) ≠ ⟨j.1, hj⟩ := fun h => hij (Fin.ext (by simpa using congrArg Fin.val h))
        exact Set.disjoint_left.mp (hpair hne) (Set.mk_mem_prod h1.1.1 h1.2) (Set.mk_mem_prod h2.1.1 h2.2)
      · simp only [hi, hj, ↓reduceDIte, Set.mem_prod, Set.mem_diff, Set.mem_inter_iff] at h1 h2
        exact h1.1.2 h2.1.2
      · simp only [hi, hj, ↓reduceDIte, Set.mem_prod, Set.mem_diff, Set.mem_inter_iff] at h1 h2
        exact h2.1.2 h1.1.2
      · simp only [hi, hj, ↓reduceDIte, Set.mem_prod, Set.mem_diff, Set.mem_inter_iff] at h1 h2
        have hne : (⟨i.1 - n, by omega⟩ : Fin n) ≠ ⟨j.1 - n, by omega⟩ :=
          fun h => hij (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        exact Set.disjoint_left.mp (hpair hne) (Set.mk_mem_prod h1.1.1 h1.2.1) (Set.mk_mem_prod h2.1.1 h2.2.1)
    · ext ⟨x, y⟩
      simp only [Set.mem_diff, Set.mem_iUnion, Set.mem_prod]
      constructor
      · rintro ⟨⟨i, hxi, hyi⟩, hnot⟩
        by_cases hx2 : x ∈ A₂
        · refine ⟨⟨i.1 + n, by omega⟩, ?_⟩
          have hnotlt : ¬ (i.1 + n < n) := by omega
          simp only [hnotlt, ↓reduceDIte, Set.mem_prod, Set.mem_inter_iff, Set.mem_diff]
          have hsub : i.1 + n - n = i.1 := by omega
          refine ⟨⟨by simpa [hsub] using hxi, hx2⟩, by simpa [hsub] using hyi, fun hy2 => hnot ⟨hx2, hy2⟩⟩
        · refine ⟨⟨i.1, by omega⟩, ?_⟩
          simp only [i.2, ↓reduceDIte, Set.mem_prod, Set.mem_diff]
          exact ⟨⟨hxi, hx2⟩, hyi⟩
      · rintro ⟨m, hm⟩
        by_cases h : m.1 < n
        · simp only [h, ↓reduceDIte, Set.mem_prod, Set.mem_diff] at hm
          exact ⟨⟨⟨m.1, h⟩, hm.1.1, hm.2⟩, fun h2 => hm.1.2 h2.1⟩
        · simp only [h, ↓reduceDIte, Set.mem_prod, Set.mem_inter_iff, Set.mem_diff] at hm
          exact ⟨⟨⟨m.1 - n, by omega⟩, hm.1.1, hm.2.1⟩, fun h2 => hm.2.2 h2.2⟩
  have hunion_fin : ∀ {E₁ E₂}, IsFinDisjRects E₁ → IsFinDisjRects E₂ →
      Disjoint E₁ E₂ → IsFinDisjRects (E₁ ∪ E₂) := by
    rintro E₁ E₂ ⟨n₁, A₁, B₁, hA₁, hB₁, hp₁, rfl⟩ ⟨n₂, A₂, B₂, hA₂, hB₂, hp₂, rfl⟩ hdisj
    refine ⟨n₁ + n₂,
      fun m => if h : m.1 < n₁ then A₁ ⟨m.1, h⟩ else A₂ ⟨m.1 - n₁, by omega⟩,
      fun m => if h : m.1 < n₁ then B₁ ⟨m.1, h⟩ else B₂ ⟨m.1 - n₁, by omega⟩,
      ?_, ?_, ?_, ?_⟩
    · intro m; dsimp only; split_ifs with h; exact hA₁ _; exact hA₂ _
    · intro m; dsimp only; split_ifs with h; exact hB₁ _; exact hB₂ _
    · intro i j hij
      dsimp only
      by_cases hi : i.1 < n₁ <;> by_cases hj : j.1 < n₁
      · simp only [hi, hj, ↓reduceDIte]
        exact hp₁ (fun h => hij (Fin.ext (by simpa using congrArg Fin.val h)))
      · simp only [hi, hj, ↓reduceDIte]
        exact hdisj.mono (Set.subset_iUnion (fun a : Fin n₁ => A₁ a ×ˢ B₁ a) ⟨i.1, hi⟩)
          (Set.subset_iUnion (fun b : Fin n₂ => A₂ b ×ˢ B₂ b) ⟨j.1 - n₁, by omega⟩)
      · simp only [hi, hj, ↓reduceDIte]
        exact hdisj.symm.mono (Set.subset_iUnion (fun b : Fin n₂ => A₂ b ×ˢ B₂ b) ⟨i.1 - n₁, by omega⟩)
          (Set.subset_iUnion (fun a : Fin n₁ => A₁ a ×ˢ B₁ a) ⟨j.1, hj⟩)
      · simp only [hi, hj, ↓reduceDIte]
        exact hp₂ (fun h => hij (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
    · ext p
      simp only [Set.mem_union, Set.mem_iUnion]
      constructor
      · rintro (⟨i, hi⟩ | ⟨j, hj⟩)
        · exact ⟨⟨i.1, by omega⟩, by simpa [i.2] using hi⟩
        · refine ⟨⟨j.1 + n₁, by omega⟩, ?_⟩
          have hnot : ¬ (j.1 + n₁ < n₁) := by omega
          have hsub : j.1 + n₁ - n₁ = j.1 := by omega
          simpa [hnot, hsub] using hj
      · rintro ⟨m, hm⟩
        by_cases h : m.1 < n₁
        · exact Or.inl ⟨⟨m.1, h⟩, by simpa [h] using hm⟩
        · exact Or.inr ⟨⟨m.1 - n₁, by omega⟩, by simpa [h] using hm⟩
  -- For any open set U ⊆ Euc k × Euc k, ∫ p in U, F p ≥ 0!
  have hopen_nn : ∀ U : Set (Euc k × Euc k), IsOpen U → 0 ≤ ∫ p in U, F p := by
    intro U hU
    -- U is a countable union of open balls B(x_n, r_n) × B(y_n, r_n) with rational centers & radii!
    let ℬ : Set (Set (Euc k × Euc k)) :=
      {W | ∃ (A B : Set (Euc k)), IsOpen A ∧ volume A < ⊤ ∧ IsOpen B ∧ volume B < ⊤ ∧
        W = A ×ˢ B ∧ W ⊆ U}
    have hU_eq : U = ⋃ W ∈ ℬ, W := by
      ext ⟨x, y⟩; constructor
      · intro hxy
        obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU (x, y) hxy
        refine Set.mem_iUnion₂.mpr ⟨Metric.ball x r ×ˢ Metric.ball y r,
          ⟨Metric.ball x r, Metric.ball y r, Metric.isOpen_ball, measure_ball_lt_top,
            Metric.isOpen_ball, measure_ball_lt_top, rfl, fun p hp =>
            hball (by rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt hp.1 hp.2)⟩,
          Metric.mem_ball_self hr, Metric.mem_ball_self hr⟩
      · rintro hmem
        rcases Set.mem_iUnion₂.mp hmem with ⟨W, ⟨_, _, _, _, _, _, _, hWU⟩, hpW⟩
        exact hWU hpW
    obtain ⟨𝒞, h𝒞_cnt, h𝒞_eq⟩ :=
      TopologicalSpace.isOpen_iUnion_countable (fun W : ℬ => (W : Set (Euc k × Euc k)))
        (fun W => by
          have hWmem : W.1 ∈ ℬ := W.2
          rcases hWmem with ⟨A, B, hAo, _, hBo, _, hW, _⟩
          rw [hW]; exact hAo.prod hBo)
    have hU_cnt : U = ⋃ W ∈ 𝒞, (W : Set (Euc k × Euc k)) := by
      rw [hU_eq]; ext p
      constructor
      · intro hp
        rcases Set.mem_iUnion₂.mp hp with ⟨W, hW, hpW⟩
        have hp1 : p ∈ ⋃ W' : ℬ, (W' : Set (Euc k × Euc k)) := Set.mem_iUnion.mpr ⟨⟨W, hW⟩, hpW⟩
        rw [← h𝒞_eq] at hp1
        exact hp1
      · intro hp
        rw [h𝒞_eq] at hp
        rcases Set.mem_iUnion.mp hp with ⟨W', hpW'⟩
        exact Set.mem_iUnion₂.mpr ⟨W'.1, W'.2, hpW'⟩
    by_cases h𝒞_empty : 𝒞.Nonempty
    · obtain ⟨e, he⟩ := h𝒞_cnt.exists_eq_range h𝒞_empty
      let rect : ℕ → Set (Euc k × Euc k) := fun n => (e n : Set (Euc k × Euc k))
      let rectA : ℕ → Set (Euc k) := fun n => Classical.choose (e n).2
      let rectB : ℕ → Set (Euc k) := fun n => Classical.choose (Classical.choose_spec (e n).2)
      have hrect_spec : ∀ n, MeasurableSet (rectA n) ∧ volume (rectA n) < ⊤ ∧
          MeasurableSet (rectB n) ∧ volume (rectB n) < ⊤ ∧ rect n = rectA n ×ˢ rectB n := fun n => by
        have h := Classical.choose_spec (Classical.choose_spec (e n).2)
        exact ⟨h.1.measurableSet, h.2.1, h.2.2.1.measurableSet, h.2.2.2.1, h.2.2.2.2.1⟩
      let S_part : ℕ → Set (Euc k × Euc k) := fun N => ⋃ n < N, rect n
      have hS_fin : ∀ N, IsFinDisjRects (S_part N) := by
        intro N
        induction N with
        | zero =>
          refine ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, ?_⟩
          simp [S_part]
        | succ N ih =>
          have heq : S_part (N + 1) = S_part N ∪ (rect N \ S_part N) := by
            ext p; simp only [S_part, Set.mem_union, Set.mem_diff, Set.mem_iUnion]
            constructor
            · rintro ⟨n, hn, hp⟩
              by_cases hlt : n < N
              · exact Or.inl ⟨n, hlt, hp⟩
              · have hEq : n = N := by omega
                rw [hEq] at hp
                by_cases hmem : ∃ i, ∃ (_ : i < N), p ∈ rect i
                · exact Or.inl hmem
                · exact Or.inr ⟨hp, hmem⟩
            · rintro (⟨n, hn, hp⟩ | ⟨hp, _⟩)
              · exact ⟨n, Nat.lt_succ_of_lt hn, hp⟩
              · exact ⟨N, Nat.lt_succ_self N, hp⟩
          rw [heq]
          have hbase : IsFinDisjRects (rect N) := by
            refine ⟨1, fun _ => rectA N, fun _ => rectB N,
              fun _ => ⟨(hrect_spec N).1, (hrect_spec N).2.1⟩,
              fun _ => ⟨(hrect_spec N).2.2.1, (hrect_spec N).2.2.2.1⟩,
              fun i j h => (h (Subsingleton.elim i j)).elim, ?_⟩
            rw [(hrect_spec N).2.2.2.2]; ext p; simp
          have hdiff_S : ∀ M, IsFinDisjRects (rect N \ S_part M) := by
            intro M
            induction M with
            | zero => simpa [S_part] using hbase
            | succ M ihM =>
              have hrew : rect N \ S_part (M + 1) = (rect N \ S_part M) \ rect M := by
                ext p; simp only [S_part, Set.mem_diff, Set.mem_iUnion]
                constructor
                · rintro ⟨hpN, hnot⟩
                  exact ⟨⟨hpN, fun ⟨m, hm, hpm⟩ => hnot ⟨m, Nat.lt_succ_of_lt hm, hpm⟩⟩,
                    fun hpM => hnot ⟨M, Nat.lt_succ_self M, hpM⟩⟩
                · rintro ⟨⟨hpN, hnot1⟩, hnot2⟩
                  refine ⟨hpN, fun ⟨m, hm, hpm⟩ => ?_⟩
                  by_cases hlt : m < M
                  · exact hnot1 ⟨m, hlt, hpm⟩
                  · have hEq : m = M := by omega
                    rw [hEq] at hpm; exact hnot2 hpm
              rw [hrew, (hrect_spec M).2.2.2.2]
              exact hdiff_fin ihM (hrect_spec M).1 (hrect_spec M).2.2.1
          exact hunion_fin ih (hdiff_S N) disjoint_sdiff_self_right
      have hU_union : U = ⋃ N : ℕ, S_part N := by
        rw [hU_cnt, he]; ext p
        simp only [Set.mem_iUnion, Set.mem_range, S_part]
        constructor
        · rintro ⟨W, ⟨n, rfl⟩, hp⟩; exact ⟨n + 1, n, Nat.lt_succ_self n, hp⟩
        · rintro ⟨N, n, _, hp⟩; exact ⟨e n, ⟨n, rfl⟩, hp⟩
      have hlim : Tendsto (fun N => ∫ p in S_part N, F p) atTop (𝓝 (∫ p in U, F p)) := by
        have hS_meas : ∀ N, MeasurableSet (S_part N) := fun N =>
          MeasurableSet.biUnion (Set.to_countable _) fun n _ => by
            rw [(hrect_spec n).2.2.2.2]; exact (hrect_spec n).1.prod (hrect_spec n).2.2.1
        have hrew_S : ∀ N, ∫ p in S_part N, F p = ∫ p, (S_part N).indicator F p := fun N =>
          (integral_indicator (hS_meas N)).symm
        simp_rw [hrew_S]
        rw [← integral_indicator hU.measurableSet]
        refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun p => ‖F p‖) ?_ hF_int.norm ?_ ?_
        · intro N; exact hF_int.aestronglyMeasurable.indicator (hS_meas N)
        · intro N; refine Eventually.of_forall fun p => ?_
          by_cases hp : p ∈ S_part N <;> simp [hp]
        · refine Eventually.of_forall fun p => ?_
          by_cases hpU : p ∈ U
          · rw [hU_union] at hpU
            rcases Set.mem_iUnion.mp hpU with ⟨N₀, hN₀⟩
            refine tendsto_atTop_of_eventually_const (i₀ := N₀) fun N hN => ?_
            have hmem : p ∈ S_part N := by
              rcases Set.mem_iUnion₂.mp hN₀ with ⟨n, hn, hpn⟩
              exact Set.mem_iUnion₂.mpr ⟨n, lt_of_lt_of_le hn hN, hpn⟩
            rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (hU_union ▸ Set.mem_iUnion.mpr ⟨N₀, hN₀⟩)]
          · refine tendsto_atTop_of_eventually_const (i₀ := 0) fun N _ => ?_
            have hnot : p ∉ S_part N := fun h => hpU (hU_union ▸ Set.mem_iUnion.mpr ⟨N, h⟩)
            rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hpU]
      exact ge_of_tendsto hlim (Eventually.of_forall fun N => hdisj_int (hS_fin N))
    · rw [Set.not_nonempty_iff_eq_empty] at h𝒞_empty
      rw [hU_cnt, h𝒞_empty]; simp
  -- Outer regularity of volume on Euc k × Euc k upgrades open sets to all measurable sets!
  refine ae_nonneg_of_forall_setIntegral_nonneg hF_int fun E hE hE_fin => ?_
  have hex_U : ∀ n : ℕ, ∃ U : Set (Euc k × Euc k), E ⊆ U ∧ IsOpen U ∧
      volume (U \ E) < ENNReal.ofReal (1 / ((n : ℝ) + 1)) := fun n => by
    obtain ⟨U, hEU, hUo, _, hUvol⟩ :=
      hE.exists_isOpen_diff_lt (hE_fin.ne) (ENNReal.ofReal_pos.mpr (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))).ne'
    exact ⟨U, hEU, hUo, hUvol⟩
  choose U hEU hUo hUvol using hex_U
  -- Intersect successively to get decreasing open sets V_n = ⋂_{m ∈ Iic n} U_m ⊇ E!
  let V : ℕ → Set (Euc k × Euc k) := fun n => ⋂ m ∈ Finset.Iic n, U m
  have hEV : ∀ n, E ⊆ V n := fun n p hp => Set.mem_iInter₂.mpr fun m _ => hEU m hp
  have hVo : ∀ n, IsOpen (V n) := fun n => isOpen_biInter_finset fun m _ => hUo m
  have hV_diff_zero : volume (⋂ n, V n \ E) = 0 := by
    have hle : ∀ n : ℕ, volume (⋂ m, V m \ E) ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) := fun n =>
      (measure_mono ((Set.iInter_subset _ n).trans
        (Set.sdiff_subset_sdiff_left (Set.biInter_subset_of_mem (Finset.mem_Iic.mpr (le_refl n)))))).trans (hUvol n).le
    refine le_antisymm ?_ zero_le
    refine ENNReal.le_of_forall_pos_le_add fun r hr _ => ?_
    rw [zero_add]
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / (r : ℝ))
    have h1 : ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤ (r : ℝ≥0∞) := by
      have hpos : (0 : ℝ) < (r : ℝ) := NNReal.coe_pos.mpr hr
      have hlt : 1 / ((n : ℝ) + 1) < (r : ℝ) :=
        (div_lt_iff₀ (by positivity)).mpr (by
          have : 1 / (r : ℝ) < (n : ℝ) + 1 := lt_trans hn (by linarith)
          have := (div_lt_iff₀ hpos).mp this; linarith)
      exact (ENNReal.ofReal_le_ofReal hlt.le).trans (by simp)
    exact (hle n).trans h1
  have hlim_V : Tendsto (fun n => ∫ p in V n, F p) atTop (𝓝 (∫ p in E, F p)) := by
    have hrew_V : ∀ n, ∫ p in V n, F p = ∫ p, (V n).indicator F p := fun n =>
      (integral_indicator (hVo n).measurableSet).symm
    simp_rw [hrew_V]
    rw [← integral_indicator hE]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun p => ‖F p‖)
      (fun n => hF_int.aestronglyMeasurable.indicator (hVo n).measurableSet)
      hF_int.norm
      (fun n => Eventually.of_forall fun p => by by_cases hp : p ∈ V n <;> simp [hp]) ?_
    have hnull : ∀ᵐ p ∂volume, p ∉ ⋂ n, V n \ E := by
      rw [ae_iff]
      have hset : {a : Euc k × Euc k | ¬a ∉ ⋂ n, V n \ E} = ⋂ n, V n \ E := by ext a; simp
      rw [hset]; exact hV_diff_zero
    filter_upwards [hnull] with p hp
    by_cases hpE : p ∈ E
    · exact tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ => by
        rw [Set.indicator_of_mem (hEV n hpE), Set.indicator_of_mem hpE]
    · simp only [Set.mem_iInter, Set.mem_diff, not_forall, not_and] at hp
      obtain ⟨N, hN⟩ := hp
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
      have hnotV : p ∉ V n := fun hmem =>
        hN (Set.mem_iInter₂.mpr fun m hm => Set.mem_iInter₂.mp hmem m (Finset.mem_Iic.mpr ((Finset.mem_Iic.mp hm).trans hn))) hpE
      rw [Set.indicator_of_notMem hnotV, Set.indicator_of_notMem hpE]
  exact ge_of_tendsto hlim_V (Eventually.of_forall fun n => hopen_nn (V n) (hVo n))

/-- Measurable kernel representation of `transmissionOp k E l O` with `0 ≤ K(y, y') ≤ K_l(y - y')` everywhere. -/
theorem exists_transmissionOp_kernel {k : ℕ} (hk : 1 ≤ k) {E l : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) {O : Set (SlabPoint k)} (hO : IsBoundedOpenSlab k l O) :
    ∃ K : Euc k → Euc k → ℝ,
      Measurable (Function.uncurry K) ∧
      (∀ y y', 0 ≤ K y y' ∧ K y y' ≤ freeKernel k E l (y - y')) ∧
      ∀ (f : TestFnPlane k (sectionAt O 0)) (g : TestFnPlane k (sectionAt O l)),
        ⟪toL2Section g, transmissionOp k E l O (toL2Section f)⟫ =
          ∫ y : Euc k, g.toFun y * (∫ y' : Euc k, K y y' * f.toFun y') := by
  obtain ⟨hS0_open, hS0_fin⟩ := sectionAt_isOpen_and_finite hO ⟨le_rfl, hl.le⟩
  obtain ⟨hSl_open, hSl_fin⟩ := sectionAt_isOpen_and_finite hO ⟨hl.le, le_rfl⟩
  let T := transmissionOp k E l O
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℝ (L2Section k (sectionAt O 0))
  have hsum_norm : Summable (fun i : ι => ‖T (b i)‖ ^ 2) :=
    summable_of_sum_le (fun _ => sq_nonneg _) fun s =>
      (transmissionOp_hs_and_approxFinRank hk hl hE hO).1 ι s b b.orthonormal
  -- Choose increasing sequence of Finsets s_n whose tail sum of ‖T (b i)‖^2 is < 1 / (n + 1)^2
  have hex_s : ∀ n : ℕ, ∃ s : Finset ι,
      (∑' i : ι, ‖T (b i)‖ ^ 2) - ∑ i ∈ s, ‖T (b i)‖ ^ 2 < (1 / ((n : ℝ) + 1)) ^ 2 := by
    intro n
    have hhs : Tendsto (fun t : Finset ι => ∑ i ∈ t, ‖T (b i)‖ ^ 2) atTop (𝓝 (∑' i : ι, ‖T (b i)‖ ^ 2)) :=
      hsum_norm.hasSum
    rw [Metric.tendsto_atTop] at hhs
    obtain ⟨s, hs⟩ := hhs ((1 / ((n : ℝ) + 1)) ^ 2) (by positivity)
    refine ⟨s, ?_⟩
    have h1 := hs s Finset.Subset.rfl
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hsum_norm.sum_le_tsum s fun _ _ => sq_nonneg _))] at h1
    exact h1
  choose s0 hs0 using hex_s
  let sSeq : ℕ → Finset ι := fun n => (Finset.range (n + 1)).biUnion s0
  have hsSeq_mono : Monotone sSeq := fun m n hmn =>
    Finset.biUnion_subset_biUnion_of_subset_left s0 (Finset.range_mono (Nat.add_le_add_right hmn 1))
  have hsSeq_tail : ∀ n : ℕ,
      (∑' i : ι, ‖T (b i)‖ ^ 2) - ∑ i ∈ sSeq n, ‖T (b i)‖ ^ 2 < (1 / ((n : ℝ) + 1)) ^ 2 := by
    intro n
    have hsub : s0 n ⊆ sSeq n := Finset.subset_biUnion_of_mem s0 (Finset.mem_range.mpr (Nat.lt_succ_self n))
    have hle : ∑ i ∈ s0 n, ‖T (b i)‖ ^ 2 ≤ ∑ i ∈ sSeq n, ‖T (b i)‖ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
    linarith [hs0 n]
  -- Define rank-1 product elements in L²(Euc k × Euc k)
  let prodLp : ι → Lp ℝ 2 (volume : Measure (Euc k × Euc k)) := fun i =>
    (memLp_prod_mul (Lp.memLp (T (b i) : L2Plane k)) (Lp.memLp (b i : L2Plane k))).toLp
      (fun p : Euc k × Euc k => (T (b i) : Euc k → ℝ) p.1 * (b i : Euc k → ℝ) p.2)
  have hprod_ae : ∀ r : ι, (prodLp r : Euc k × Euc k → ℝ) =ᵐ[volume]
      fun p : Euc k × Euc k => (T (b r) : Euc k → ℝ) p.1 * (b r : Euc k → ℝ) p.2 :=
    fun r => MemLp.coeFn_toLp (memLp_prod_mul (Lp.memLp (T (b r) : L2Plane k)) (Lp.memLp (b r : L2Plane k)))
  have hprodLp_inner : ∀ i j : ι,
      ⟪prodLp i, prodLp j⟫ = if i = j then ‖T (b i)‖ ^ 2 else 0 := by
    intro i j
    rw [L2.inner_def]
    have hae' : (fun p : Euc k × Euc k => ⟪(prodLp i : Euc k × Euc k → ℝ) p, (prodLp j : Euc k × Euc k → ℝ) p⟫) =ᵐ[volume]
        fun p : Euc k × Euc k =>
          ((T (b i) : Euc k → ℝ) p.1 * (T (b j) : Euc k → ℝ) p.1) *
          ((b i : Euc k → ℝ) p.2 * (b j : Euc k → ℝ) p.2) := by
      filter_upwards [hprod_ae i, hprod_ae j] with p h1 h2
      rw [h1, h2]; simp [RCLike.inner_apply]; ring
    rw [integral_congr_ae hae', Measure.volume_eq_prod,
      integral_prod_mul (f := fun y : Euc k => (T (b i) : Euc k → ℝ) y * (T (b j) : Euc k → ℝ) y)
        (g := fun y' : Euc k => (b i : Euc k → ℝ) y' * (b j : Euc k → ℝ) y')]
    have h1 : ∫ y : Euc k, (T (b i) : Euc k → ℝ) y * (T (b j) : Euc k → ℝ) y = ⟪T (b i), T (b j)⟫ :=
      (inner_L2Section_eq (T (b i)) (T (b j))).symm
    have h2 : ∫ y' : Euc k, (b i : Euc k → ℝ) y' * (b j : Euc k → ℝ) y' = ⟪b i, b j⟫ :=
      (inner_L2Section_eq (b i) (b j)).symm
    rw [h1, h2]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one]
    · rw [if_neg hij, b.orthonormal.2 hij, mul_zero]
  -- Partial sums K_N := ∑ i ∈ sSeq N, prodLp i form a Cauchy sequence in L²(Euc k × Euc k)
  let K_seq : ℕ → Lp ℝ 2 (volume : Measure (Euc k × Euc k)) := fun n => ∑ i ∈ sSeq n, prodLp i
  have hK_cauchy : CauchySeq K_seq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun m hm n hn => ?_⟩
    wlog hmn : m ≤ n generalizing m n
    · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hmn)
    rw [dist_eq_norm]
    have hsub : K_seq n - K_seq m = ∑ i ∈ sSeq n \ sSeq m, prodLp i := by
      dsimp [K_seq]; rw [← Finset.sum_sdiff (hsSeq_mono hmn), add_sub_cancel_right]
    have hsq : ‖K_seq m - K_seq n‖ ^ 2 = ∑ i ∈ sSeq n \ sSeq m, ‖T (b i)‖ ^ 2 := by
      rw [norm_sub_rev, hsub, ← real_inner_self_eq_norm_sq]
      simp only [sum_inner, inner_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.sum_eq_single i]
      · rw [hprodLp_inner i i, if_pos rfl]
      · intro j _ hji; rw [hprodLp_inner j i, if_neg hji]
      · intro hni; exact absurd hi hni
    have hle : ∑ i ∈ sSeq n \ sSeq m, ‖T (b i)‖ ^ 2 ≤
        (∑' i : ι, ‖T (b i)‖ ^ 2) - ∑ i ∈ sSeq m, ‖T (b i)‖ ^ 2 := by
      have h1 := hsum_norm.sum_le_tsum (sSeq n) (fun _ _ => sq_nonneg _)
      rw [← Finset.sum_sdiff (hsSeq_mono hmn)] at h1; linarith
    have hlt : ‖K_seq m - K_seq n‖ ^ 2 < ε ^ 2 := by
      have h1 : (1 / ((m : ℝ) + 1)) ^ 2 ≤ (1 / ((N : ℝ) + 1)) ^ 2 := by gcongr
      have h2 : 1 / ((N : ℝ) + 1) < ε :=
        (div_lt_iff₀ (by positivity)).mpr (by
          have : 1 / ε < (N : ℝ) + 1 := lt_trans hN (by linarith)
          have := (div_lt_iff₀ hε).mp this; linarith)
      have h3 : (1 / ((N : ℝ) + 1)) ^ 2 < ε ^ 2 := pow_lt_pow_left₀ h2 (by positivity) two_ne_zero
      linarith [hsSeq_tail m]
    nlinarith [norm_nonneg (K_seq m - K_seq n)]
  obtain ⟨K_L2, hK_lim⟩ := cauchySeq_tendsto_of_complete hK_cauchy
  -- Pairing formula: for any f ∈ L²(S_0), g ∈ L²(S_l), ⟪g, T f⟫ = ∫ p, (K_L2 p) * (g p.1 * f p.2)
  have hK_pair : ∀ (f : L2Section k (sectionAt O 0)) (g : L2Section k (sectionAt O l)),
      ⟪g, T f⟫ = ∫ p : Euc k × Euc k, (K_L2 : Euc k × Euc k → ℝ) p *
        ((g : Euc k → ℝ) p.1 * (f : Euc k → ℝ) p.2) := by
    intro f g
    have hgf_mem : MemLp (fun p : Euc k × Euc k => (g : Euc k → ℝ) p.1 * (f : Euc k → ℝ) p.2) 2
        (volume : Measure (Euc k × Euc k)) :=
      memLp_prod_mul (Lp.memLp (g : L2Plane k)) (Lp.memLp (f : L2Plane k))
    let gf : Lp ℝ 2 (volume : Measure (Euc k × Euc k)) := hgf_mem.toLp _
    have hinner_K : ⟪K_L2, gf⟫ = ∫ p : Euc k × Euc k, (K_L2 : Euc k × Euc k → ℝ) p *
        ((g : Euc k → ℝ) p.1 * (f : Euc k → ℝ) p.2) := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp hgf_mem] with p hp
      rw [hp]; simp [RCLike.inner_apply, mul_comm]
    rw [← hinner_K]
    have hlim1 : Tendsto (fun n => ⟪K_seq n, gf⟫) atTop (𝓝 ⟪K_L2, gf⟫) :=
      Filter.Tendsto.inner (𝕜 := ℝ) hK_lim tendsto_const_nhds
    have hstep_n : ∀ n, ⟪K_seq n, gf⟫ = ∑ i ∈ sSeq n, ⟪g, T (b i)⟫ * ⟪b i, f⟫ := by
      intro n
      dsimp [K_seq]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [L2.inner_def]
      have hae : (fun p : Euc k × Euc k => ⟪(prodLp i : Euc k × Euc k → ℝ) p, (gf : Euc k × Euc k → ℝ) p⟫) =ᵐ[volume]
          fun p : Euc k × Euc k =>
            ((g : Euc k → ℝ) p.1 * (T (b i) : Euc k → ℝ) p.1) *
            ((b i : Euc k → ℝ) p.2 * (f : Euc k → ℝ) p.2) := by
        filter_upwards [hprod_ae i, MemLp.coeFn_toLp hgf_mem] with p h1 h2
        rw [h1, h2]; simp [RCLike.inner_apply]; ring
      rw [integral_congr_ae hae, Measure.volume_eq_prod,
        integral_prod_mul (f := fun y : Euc k => (g : Euc k → ℝ) y * (T (b i) : Euc k → ℝ) y)
          (g := fun y' : Euc k => (b i : Euc k → ℝ) y' * (f : Euc k → ℝ) y'),
        ← inner_L2Section_eq g (T (b i)), ← inner_L2Section_eq (b i) f]
      rfl
    have hlim2 : Tendsto (fun n => ∑ i ∈ sSeq n, ⟪g, T (b i)⟫ * ⟪b i, f⟫) atTop (𝓝 ⟪g, T f⟫) := by
      have hrepr : HasSum (fun i : ι => (b.repr f i) • b i) f := b.hasSum_repr f
      have hT_hs : HasSum (fun i : ι => ⟪g, T (b i)⟫ * ⟪b i, f⟫) ⟪g, T f⟫ := by
        have h1 := (hrepr.map T T.continuous).map (InnerProductSpace.toDual ℝ _ g)
          (InnerProductSpace.toDual ℝ _ g).continuous
        refine h1.congr_fun fun i => ?_
        symm
        change ⟪(g : L2Plane k), ((T ((b.repr f i) • b i) : L2Section k (sectionAt O l)) : L2Plane k)⟫ =
          ⟪g, T (b i)⟫ * ⟪b i, f⟫
        rw [map_smul]
        change ⟪(g : L2Plane k), (b.repr f i) • (T (b i) : L2Plane k)⟫ = ⟪g, T (b i)⟫ * ⟪b i, f⟫
        rw [real_inner_smul_right, b.repr_apply_apply, mul_comm]; rfl
      have hhs_f : HasSum (fun i : ι => ‖b.repr f i‖ ^ 2) (‖f‖ ^ 2) := by
        have := lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) (b.repr f)
        simpa [Real.rpow_two, b.repr.norm_map f] using this
      rw [Metric.tendsto_atTop]
      intro ε hε
      have htsum_eq := hT_hs.tsum_eq
      rw [← htsum_eq]
      obtain ⟨N, hN⟩ := exists_nat_gt ((‖g‖ * ‖f‖ + 1) / ε)
      refine ⟨N, fun n hn => ?_⟩
      rw [Real.dist_eq]
      have htail : |∑ i ∈ sSeq n, ⟪g, T (b i)⟫ * ⟪b i, f⟫ - ∑' i : ι, ⟪g, T (b i)⟫ * ⟪b i, f⟫| ≤
          ‖g‖ * ‖f‖ * (1 / ((n : ℝ) + 1)) := by
        have hT_t : Tendsto (fun t : Finset ι => ∑ i ∈ t, ⟪g, T (b i)⟫ * ⟪b i, f⟫) atTop
            (𝓝 (∑' i : ι, ⟪g, T (b i)⟫ * ⟪b i, f⟫)) := by
          rw [htsum_eq]; exact hT_hs
        have hdiff_lim : Tendsto (fun t : Finset ι =>
            |∑ i ∈ sSeq n, ⟪g, T (b i)⟫ * ⟪b i, f⟫ - ∑ i ∈ t, ⟪g, T (b i)⟫ * ⟪b i, f⟫|)
            atTop (𝓝 |∑ i ∈ sSeq n, ⟪g, T (b i)⟫ * ⟪b i, f⟫ - ∑' i : ι, ⟪g, T (b i)⟫ * ⟪b i, f⟫|) :=
          (tendsto_const_nhds.sub hT_t).abs
        refine le_of_tendsto hdiff_lim ?_
        filter_upwards [eventually_ge_atTop (sSeq n)] with t ht
        rw [abs_sub_comm, ← Finset.sum_sdiff ht, add_sub_cancel_right]
        set u := t \ sSeq n
        have hsum_u_T : ∑ i ∈ u, ‖T (b i)‖ ^ 2 ≤ (1 / ((n : ℝ) + 1)) ^ 2 := by
          have h1 := hsum_norm.sum_le_tsum t (fun _ _ => sq_nonneg _)
          rw [← Finset.sum_sdiff ht] at h1
          linarith [hsSeq_tail n]
        have hsum_u_f : ∑ i ∈ u, |⟪b i, f⟫| ^ 2 ≤ ‖f‖ ^ 2 := by
          have hle := hhs_f.summable.sum_le_tsum u (fun _ _ => sq_nonneg _)
          rw [hhs_f.tsum_eq] at hle
          simpa [b.repr_apply_apply, Real.norm_eq_abs] using hle
        calc |∑ i ∈ u, ⟪g, T (b i)⟫ * ⟪b i, f⟫|
            ≤ ∑ i ∈ u, |⟪g, T (b i)⟫ * ⟪b i, f⟫| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i ∈ u, (‖g‖ * ‖T (b i)‖) * |⟪b i, f⟫| :=
              Finset.sum_le_sum fun i _ => by
                rw [abs_mul]; exact mul_le_mul_of_nonneg_right (abs_real_inner_le_norm g (T (b i))) (abs_nonneg _)
          _ = ‖g‖ * ∑ i ∈ u, ‖T (b i)‖ * |⟪b i, f⟫| := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
          _ ≤ ‖g‖ * (Real.sqrt (∑ i ∈ u, ‖T (b i)‖ ^ 2) * Real.sqrt (∑ i ∈ u, |⟪b i, f⟫| ^ 2)) := by
              refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg g)
              have hcs := Finset.sum_mul_sq_le_sq_mul_sq u (fun i => ‖T (b i)‖) (fun i => |⟪b i, f⟫|)
              rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _),
                ← Real.sqrt_sq (Finset.sum_nonneg fun _ _ => by positivity)]
              exact Real.sqrt_le_sqrt hcs
          _ ≤ ‖g‖ * ((1 / ((n : ℝ) + 1)) * ‖f‖) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (Real.sqrt_nonneg _) (by positivity)) (norm_nonneg g)
              · rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 / ((n : ℝ) + 1))]; exact Real.sqrt_le_sqrt hsum_u_T
              · rw [← Real.sqrt_sq (norm_nonneg f)]; exact Real.sqrt_le_sqrt hsum_u_f
          _ = ‖g‖ * ‖f‖ * (1 / ((n : ℝ) + 1)) := by ring
      have hlt : ‖g‖ * ‖f‖ * (1 / ((n : ℝ) + 1)) < ε := by
        have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
        have h2 : (‖g‖ * ‖f‖ + 1) / ε < (N : ℝ) + 1 := lt_trans hN (by linarith)
        have h3 := (div_lt_iff₀ hε).mp h2
        have h4 : ‖g‖ * ‖f‖ * (1 / ((N : ℝ) + 1)) < ε := by
          rw [mul_one_div, div_lt_iff₀ (by positivity)]; linarith
        nlinarith [mul_nonneg (norm_nonneg g) (norm_nonneg f)]
      exact htail.trans_lt hlt
    exact tendsto_nhds_unique hlim2 (hlim1.congr (fun n => hstep_n n))
  -- Take a measurable representative K₀ of K_L2 (vanishing a.e. outside S_l × S_0)
  let K₀ : Euc k × Euc k → ℝ := (Lp.aestronglyMeasurable K_L2).mk K_L2
  have hK₀_meas : Measurable K₀ := (Lp.aestronglyMeasurable K_L2).stronglyMeasurable_mk.measurable
  have hK₀_ae : (K_L2 : Euc k × Euc k → ℝ) =ᵐ[volume] K₀ := (Lp.aestronglyMeasurable K_L2).ae_eq_mk
  -- Also K₀ = 0 a.e. outside S_l × S_0, and 0 ≤ K₀(y, y') ≤ freeKernel(y - y') a.e. on S_l × S_0!
  have hK₀_zero_out : ∀ᵐ p : Euc k × Euc k ∂volume, p ∉ sectionAt O l ×ˢ sectionAt O 0 → K₀ p = 0 := by
    have hKseq_out : ∀ n : ℕ, ∀ᵐ p : Euc k × Euc k ∂volume,
        p ∉ sectionAt O l ×ˢ sectionAt O 0 → (K_seq n : Euc k × Euc k → ℝ) p = 0 := by
      intro n
      have h1 : ∀ i ∈ sSeq n, ∀ᵐ p : Euc k × Euc k ∂volume,
          p ∉ sectionAt O l ×ˢ sectionAt O 0 → (prodLp i : Euc k × Euc k → ℝ) p = 0 := by
        intro i _
        have hz1 : ∀ᵐ p : Euc k × Euc k ∂volume, p.1 ∉ sectionAt O l → (T (b i) : Euc k → ℝ) p.1 = 0 := by
          rw [Measure.volume_eq_prod]
          exact Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst (T (b i)).2
        have hz2 : ∀ᵐ p : Euc k × Euc k ∂volume, p.2 ∉ sectionAt O 0 → (b i : Euc k → ℝ) p.2 = 0 := by
          rw [Measure.volume_eq_prod]
          exact Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd (b i).2
        filter_upwards [hprod_ae i, hz1, hz2] with p hp h1' h2' hnot
        rw [hp]
        by_cases h1m : p.1 ∈ sectionAt O l
        · have h2m : p.2 ∉ sectionAt O 0 := fun h => hnot ⟨h1m, h⟩
          rw [h2' h2m, mul_zero]
        · rw [h1' h1m, zero_mul]
      have hsum_ae : ∀ t : Finset ι, (∀ i ∈ t, ∀ᵐ p ∂volume, p ∉ sectionAt O l ×ˢ sectionAt O 0 →
          (prodLp i : Euc k × Euc k → ℝ) p = 0) →
          ∀ᵐ p ∂volume, p ∉ sectionAt O l ×ˢ sectionAt O 0 →
            ((∑ i ∈ t, prodLp i : Lp ℝ 2 (volume : Measure (Euc k × Euc k))) : Euc k × Euc k → ℝ) p = 0 := by
        intro t ht
        induction t using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty]
          filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure (Euc k × Euc k))] with p hp _
          exact hp
        | @insert a t ha ih =>
          simp_rw [Finset.sum_insert ha]
          filter_upwards [Lp.coeFn_add (prodLp a) (∑ i ∈ t, prodLp i),
            ht a (Finset.mem_insert_self a t),
            ih (fun i hi => ht i (Finset.mem_insert_of_mem hi))] with p hadd ha0 ht0 hnot
          rw [hadd, Pi.add_apply, ha0 hnot, ht0 hnot, add_zero]
      exact hsum_ae (sSeq n) h1
    obtain ⟨φ, _, hφ_ae⟩ := MeasureTheory.TendstoInMeasure.exists_seq_tendsto_ae
      (MeasureTheory.tendstoInMeasure_of_tendsto_Lp hK_lim)
    filter_upwards [hK₀_ae, hφ_ae, ae_all_iff.mpr fun n => hKseq_out (φ n)] with p hpK hpφ hpn hnot
    rw [← hpK]
    exact tendsto_nhds_unique hpφ (by simp [hpn _ hnot])
  -- Integrability of K₀ on S_l × S_0 (since it's in L² and supported on finite-measure S_l × S_0!)
  have hS_prod_meas : MeasurableSet (sectionAt O l ×ˢ sectionAt O 0) :=
    hSl_open.measurableSet.prod hS0_open.measurableSet
  have hS_prod_fin : volume (sectionAt O l ×ˢ sectionAt O 0) < ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top hSl_fin hS0_fin
  have hK₀_int : Integrable K₀ (volume : Measure (Euc k × Euc k)) := by
    have hind : MemLp ((sectionAt O l ×ˢ sectionAt O 0).indicator (fun _ : Euc k × Euc k => (1 : ℝ))) 2
        (volume : Measure (Euc k × Euc k)) :=
      memLp_indicator_const 2 hS_prod_meas.nullMeasurableSet (1 : ℝ) (Or.inr hS_prod_fin.ne)
    refine ((Lp.memLp K_L2).integrable_mul hind).congr ?_
    filter_upwards [hK₀_ae, hK₀_zero_out] with p hpK hz
    dsimp only [Pi.mul_apply]
    by_cases hp : p ∈ sectionAt O l ×ˢ sectionAt O 0
    · rw [hpK, Set.indicator_of_mem hp, mul_one]
    · rw [hpK, Set.indicator_of_notMem hp, mul_zero, hz hp]
  -- Rectangle test gives 0 ≤ K₀ a.e. and K₀(y, y') ≤ freeKernel(y - y') a.e.!
  have hK₀_nn_ae : 0 ≤ᵐ[volume] K₀ := by
    refine ae_nonneg_prod_of_rectangles hK₀_int fun A B hA hB hAf hBf => ?_
    have hA' : MeasurableSet (A ∩ sectionAt O l) := hA.inter hSl_open.measurableSet
    have hB' : MeasurableSet (B ∩ sectionAt O 0) := hB.inter hS0_open.measurableSet
    have hA'f : volume (A ∩ sectionAt O l) < ⊤ := lt_of_le_of_lt (measure_mono Set.inter_subset_right) hSl_fin
    have hB'f : volume (B ∩ sectionAt O 0) < ⊤ := lt_of_le_of_lt (measure_mono Set.inter_subset_right) hS0_fin
    let gM : MemLp ((A ∩ sectionAt O l).indicator (fun _ : Euc k => (1 : ℝ))) 2 volume :=
      memLp_indicator_const 2 hA'.nullMeasurableSet (1 : ℝ) (Or.inr hA'f.ne)
    let fM : MemLp ((B ∩ sectionAt O 0).indicator (fun _ : Euc k => (1 : ℝ))) 2 volume :=
      memLp_indicator_const 2 hB'.nullMeasurableSet (1 : ℝ) (Or.inr hB'f.ne)
    let gSec : L2Section k (sectionAt O l) := ⟨gM.toLp _, by
      show ∀ᵐ y ∂volume, y ∉ sectionAt O l → (gM.toLp _ : Euc k → ℝ) y = 0
      filter_upwards [MemLp.coeFn_toLp gM] with y hy hyS
      rw [hy]; exact Set.indicator_of_notMem (s := A ∩ sectionAt O l) (fun h => hyS h.2) _⟩
    let fSec : L2Section k (sectionAt O 0) := ⟨fM.toLp _, by
      show ∀ᵐ y ∂volume, y ∉ sectionAt O 0 → (fM.toLp _ : Euc k → ℝ) y = 0
      filter_upwards [MemLp.coeFn_toLp fM] with y hy hyS
      rw [hy]; exact Set.indicator_of_notMem (s := B ∩ sectionAt O 0) (fun h => hyS h.2) _⟩
    have hf_nn : 0 ≤ᵐ[volume] (fSec : Euc k → ℝ) := by
      filter_upwards [MemLp.coeFn_toLp fM] with y hy
      change 0 ≤ (fM.toLp _ : Euc k → ℝ) y
      rw [hy]; exact Set.indicator_nonneg (fun _ _ => zero_le_one) y
    have hg_nn : 0 ≤ᵐ[volume] (gSec : Euc k → ℝ) := by
      filter_upwards [MemLp.coeFn_toLp gM] with y hy
      change 0 ≤ (gM.toLp _ : Euc k → ℝ) y
      rw [hy]; exact Set.indicator_nonneg (fun _ _ => zero_le_one) y
    have h0le : 0 ≤ ⟪gSec, T fSec⟫ :=
      (transmissionOp_mono_nonneg hk hl hE hO hO Subset.rfl fSec gSec hf_nn hg_nn).1
    rw [hK_pair fSec gSec] at h0le
    have heq : ∫ p : Euc k × Euc k, (K_L2 : Euc k × Euc k → ℝ) p *
        ((gSec : Euc k → ℝ) p.1 * (fSec : Euc k → ℝ) p.2) = ∫ p in A ×ˢ B, K₀ p := by
      rw [← integral_indicator (hA.prod hB)]
      refine integral_congr_ae ?_
      have hg1 : ∀ᵐ p : Euc k × Euc k ∂volume,
          (gSec : Euc k → ℝ) p.1 = (A ∩ sectionAt O l).indicator (fun _ => (1 : ℝ)) p.1 := by
        rw [Measure.volume_eq_prod]
        exact QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst (MemLp.coeFn_toLp gM)
      have hf1 : ∀ᵐ p : Euc k × Euc k ∂volume,
          (fSec : Euc k → ℝ) p.2 = (B ∩ sectionAt O 0).indicator (fun _ => (1 : ℝ)) p.2 := by
        rw [Measure.volume_eq_prod]
        exact QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd (MemLp.coeFn_toLp fM)
      filter_upwards [hK₀_ae, hK₀_zero_out, hg1, hf1] with p hpK hz hgp hfp
      rw [hpK, hgp, hfp]
      by_cases hAB : p ∈ A ×ˢ B
      · rw [Set.indicator_of_mem hAB]
        by_cases hS : p ∈ sectionAt O l ×ˢ sectionAt O 0
        · rw [Set.indicator_of_mem (s := A ∩ sectionAt O l) ⟨hAB.1, hS.1⟩,
            Set.indicator_of_mem (s := B ∩ sectionAt O 0) ⟨hAB.2, hS.2⟩]; ring
        · rw [hz hS]; ring
      · rw [Set.indicator_of_notMem hAB]
        have hnot : p.1 ∉ A ∩ sectionAt O l ∨ p.2 ∉ B ∩ sectionAt O 0 := by
          by_contra h; push Not at h; exact hAB ⟨h.1.1, h.2.1⟩
        rcases hnot with h1 | h2
        · rw [Set.indicator_of_notMem h1]; ring
        · rw [Set.indicator_of_notMem h2]; ring
    linarith
  have hK₀_le_ae : ∀ᵐ p : Euc k × Euc k ∂volume, K₀ p ≤ freeKernel k E l (p.1 - p.2) := by
    let Fdiff : Euc k × Euc k → ℝ :=
      (sectionAt O l ×ˢ sectionAt O 0).indicator (fun p => freeKernel k E l (p.1 - p.2) - K₀ p)
    have hFdiff_int : Integrable Fdiff (volume : Measure (Euc k × Euc k)) := by
      have hK_bd : IntegrableOn (fun p : Euc k × Euc k => freeKernel k E l (p.1 - p.2))
          (sectionAt O l ×ˢ sectionAt O 0) := by
        refine (integrableOn_const (C := freeKernel k E l 0) hS_prod_fin.ne).mono'
          ((continuous_freeKernel hl hE).comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable ?_
        exact Eventually.of_forall fun p => by
          rw [Real.norm_eq_abs]; exact freeKernel_le_zero hl hE (p.1 - p.2)
      exact (hK_bd.sub hK₀_int.integrableOn).integrable_indicator hS_prod_meas
    have hFdiff_nn : 0 ≤ᵐ[volume] Fdiff := by
      refine ae_nonneg_prod_of_rectangles hFdiff_int fun A B hA hB hAf hBf => ?_
      have hA' : MeasurableSet (A ∩ sectionAt O l) := hA.inter hSl_open.measurableSet
      have hB' : MeasurableSet (B ∩ sectionAt O 0) := hB.inter hS0_open.measurableSet
      have hA'f : volume (A ∩ sectionAt O l) < ⊤ := lt_of_le_of_lt (measure_mono Set.inter_subset_right) hSl_fin
      have hB'f : volume (B ∩ sectionAt O 0) < ⊤ := lt_of_le_of_lt (measure_mono Set.inter_subset_right) hS0_fin
      let gM : MemLp ((A ∩ sectionAt O l).indicator (fun _ : Euc k => (1 : ℝ))) 2 volume :=
        memLp_indicator_const 2 hA'.nullMeasurableSet (1 : ℝ) (Or.inr hA'f.ne)
      let fM : MemLp ((B ∩ sectionAt O 0).indicator (fun _ : Euc k => (1 : ℝ))) 2 volume :=
        memLp_indicator_const 2 hB'.nullMeasurableSet (1 : ℝ) (Or.inr hB'f.ne)
      let gSec : L2Section k (sectionAt O l) := ⟨gM.toLp _, by
        show ∀ᵐ y ∂volume, y ∉ sectionAt O l → (gM.toLp _ : Euc k → ℝ) y = 0
        filter_upwards [MemLp.coeFn_toLp gM] with y hy hyS
        rw [hy]; exact Set.indicator_of_notMem (s := A ∩ sectionAt O l) (fun h => hyS h.2) _⟩
      let fSec : L2Section k (sectionAt O 0) := ⟨fM.toLp _, by
        show ∀ᵐ y ∂volume, y ∉ sectionAt O 0 → (fM.toLp _ : Euc k → ℝ) y = 0
        filter_upwards [MemLp.coeFn_toLp fM] with y hy hyS
        rw [hy]; exact Set.indicator_of_notMem (s := B ∩ sectionAt O 0) (fun h => hyS h.2) _⟩
      have hf_nn : 0 ≤ᵐ[volume] (fSec : Euc k → ℝ) := by
        filter_upwards [MemLp.coeFn_toLp fM] with y hy
        change 0 ≤ (fM.toLp _ : Euc k → ℝ) y
        rw [hy]; exact Set.indicator_nonneg (fun _ _ => zero_le_one) y
      have hg_nn : 0 ≤ᵐ[volume] (gSec : Euc k → ℝ) := by
        filter_upwards [MemLp.coeFn_toLp gM] with y hy
        change 0 ≤ (gM.toLp _ : Euc k → ℝ) y
        rw [hy]; exact Set.indicator_nonneg (fun _ _ => zero_le_one) y
      -- Approximate fSec, gSec by nonnegative TestFnPlane to identify ⟪gSec, fullSlabRestrictionOp fSec⟫
      have hU_eq : ⟪gSec, fullSlabRestrictionOp k E l O fSec⟫ =
          ∫ p in (A ∩ sectionAt O l) ×ˢ (B ∩ sectionAt O 0), freeKernel k E l (p.1 - p.2) := by
        choose fn hfn_nn hfn_lim using fun n : ℕ =>
          exists_testFnPlane_approx hS0_open fSec (ε := 1 / ((n : ℝ) + 1)) (by positivity)
        choose gn hgn_nn hgn_lim using fun n : ℕ =>
          exists_testFnPlane_approx hSl_open gSec (ε := 1 / ((n : ℝ) + 1)) (by positivity)
        have hfn_t : Tendsto (fun n => toL2Section (fn n)) atTop (𝓝 fSec) := by
          rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
          refine ⟨N, fun n hn => ?_⟩; rw [dist_eq_norm]
          exact (hfn_lim n).trans (by
            have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
            have h2 : 1 / ε < (N : ℝ) + 1 := lt_trans hN (by linarith)
            exact h1.trans_lt ((div_lt_iff₀ (by positivity)).mpr (by have := (div_lt_iff₀ hε).mp h2; linarith)))
        have hgn_t : Tendsto (fun n => toL2Section (gn n)) atTop (𝓝 gSec) := by
          rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
          refine ⟨N, fun n hn => ?_⟩; rw [dist_eq_norm]
          exact (hgn_lim n).trans (by
            have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
            have h2 : 1 / ε < (N : ℝ) + 1 := lt_trans hN (by linarith)
            exact h1.trans_lt ((div_lt_iff₀ (by positivity)).mpr (by have := (div_lt_iff₀ hε).mp h2; linarith)))
        have hlim_L := Filter.Tendsto.inner (𝕜 := ℝ) hgn_t ((fullSlabRestrictionOp k E l O).continuous.tendsto fSec |>.comp hfn_t)
        -- Also the double integral ∫ g_n(y) f_n(y') K_l(y - y') converges to ∫_{(A∩S_l)×(B∩S_0)} K_l
        have hK_S_memLp : MemLp ((sectionAt O l ×ˢ sectionAt O 0).indicator (fun p : Euc k × Euc k => freeKernel k E l (p.1 - p.2))) 2
            (volume : Measure (Euc k × Euc k)) := by
          refine (memLp_indicator_const 2 hS_prod_meas.nullMeasurableSet (freeKernel k E l 0) (Or.inr hS_prod_fin.ne)).mono'
            (((continuous_freeKernel hl hE).comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable.indicator hS_prod_meas) ?_
          refine Eventually.of_forall fun p => ?_
          by_cases hp : p ∈ sectionAt O l ×ˢ sectionAt O 0
          · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp, Real.norm_eq_abs]
            exact freeKernel_le_zero hl hE (p.1 - p.2)
          · simp [hp]
        let K_S : Lp ℝ 2 (volume : Measure (Euc k × Euc k)) := hK_S_memLp.toLp _
        have hprod_cont : ∀ (u : L2Section k (sectionAt O l)) (v : L2Section k (sectionAt O 0)),
            ∃ uv : Lp ℝ 2 (volume : Measure (Euc k × Euc k)),
              (uv : Euc k × Euc k → ℝ) =ᵐ[volume] (fun p => (u : Euc k → ℝ) p.1 * (v : Euc k → ℝ) p.2) ∧
              ‖uv‖ = ‖u‖ * ‖v‖ := by
          intro u v
          have hm : MemLp (fun p : Euc k × Euc k => (u : Euc k → ℝ) p.1 * (v : Euc k → ℝ) p.2) 2
              (volume : Measure (Euc k × Euc k)) :=
            memLp_prod_mul (Lp.memLp (u : L2Plane k)) (Lp.memLp (v : L2Plane k))
          refine ⟨hm.toLp _, MemLp.coeFn_toLp hm, ?_⟩
          have hsq : ‖hm.toLp _‖ ^ 2 = (‖u‖ * ‖v‖) ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, L2.inner_def]
            have hae : (fun p : Euc k × Euc k => ⟪(hm.toLp _ : Euc k × Euc k → ℝ) p, (hm.toLp _ : Euc k × Euc k → ℝ) p⟫) =ᵐ[volume]
                fun p => ((u : Euc k → ℝ) p.1 * (u : Euc k → ℝ) p.1) * ((v : Euc k → ℝ) p.2 * (v : Euc k → ℝ) p.2) := by
              filter_upwards [MemLp.coeFn_toLp hm] with p hp
              rw [hp]; simp only [RCLike.inner_apply, conj_trivial]; ring
            rw [integral_congr_ae hae, Measure.volume_eq_prod,
              integral_prod_mul (f := fun y : Euc k => (u : Euc k → ℝ) y * (u : Euc k → ℝ) y)
                (g := fun y' : Euc k => (v : Euc k → ℝ) y' * (v : Euc k → ℝ) y'),
              ← inner_L2Section_eq u u, ← inner_L2Section_eq v v,
              real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, mul_pow]
          nlinarith [norm_nonneg (hm.toLp _), mul_nonneg (norm_nonneg u) (norm_nonneg v)]
        obtain ⟨gfL2, hgf_ae, _⟩ := hprod_cont gSec fSec
        have hlim_R : Tendsto (fun n => ∫ y : Euc k, (gn n).toFun y * ∫ y' : Euc k, freeKernel k E l (y - y') * (fn n).toFun y')
            atTop (𝓝 ⟪K_S, gfL2⟫) := by
          rw [Metric.tendsto_atTop]
          intro ε hε
          -- Bound |⟪K_S, g_n ⊗ f_n - g ⊗ f⟫| ≤ ‖K_S‖ * (‖g_n - g‖ ‖f_n‖ + ‖g‖ ‖f_n - f‖)
          have hzero : Tendsto (fun n => ‖K_S‖ * (‖toL2Section (gn n) - gSec‖ * ‖toL2Section (fn n)‖ +
              ‖gSec‖ * ‖toL2Section (fn n) - fSec‖)) atTop (𝓝 0) := by
            have h1 : Tendsto (fun n => ‖toL2Section (gn n) - gSec‖) atTop (𝓝 0) := by
              simpa [sub_self] using (hgn_t.sub (tendsto_const_nhds (x := gSec))).norm
            have h2 : Tendsto (fun n => ‖toL2Section (fn n) - fSec‖) atTop (𝓝 0) := by
              simpa [sub_self] using (hfn_t.sub (tendsto_const_nhds (x := fSec))).norm
            simpa using tendsto_const_nhds.mul ((h1.mul hfn_t.norm).add (tendsto_const_nhds.mul h2))
          rw [Metric.tendsto_atTop] at hzero
          obtain ⟨N, hN⟩ := hzero ε hε
          refine ⟨N, fun n hn => ?_⟩
          obtain ⟨gnfn, hgnfn_ae, _⟩ := hprod_cont (toL2Section (gn n)) (toL2Section (fn n))
          obtain ⟨d1, hd1_ae, hd1_n⟩ := hprod_cont (toL2Section (gn n) - gSec) (toL2Section (fn n))
          obtain ⟨d2, hd2_ae, hd2_n⟩ := hprod_cont gSec (toL2Section (fn n) - fSec)
          have hsub_eq : gnfn - gfL2 = d1 + d2 := by
            ext1
            have hgsub : ∀ᵐ p : Euc k × Euc k ∂volume,
                ((toL2Section (gn n) - gSec : L2Section k (sectionAt O l)) : Euc k → ℝ) p.1 =
                ((toL2Section (gn n) : L2Section k (sectionAt O l)) : Euc k → ℝ) p.1 - (gSec : Euc k → ℝ) p.1 := by
              rw [Measure.volume_eq_prod]
              exact Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
                (Lp.coeFn_sub (toL2Section (gn n) : L2Plane k) (gSec : L2Plane k))
            have hfsub : ∀ᵐ p : Euc k × Euc k ∂volume,
                ((toL2Section (fn n) - fSec : L2Section k (sectionAt O 0)) : Euc k → ℝ) p.2 =
                ((toL2Section (fn n) : L2Section k (sectionAt O 0)) : Euc k → ℝ) p.2 - (fSec : Euc k → ℝ) p.2 := by
              rw [Measure.volume_eq_prod]
              exact Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
                (Lp.coeFn_sub (toL2Section (fn n) : L2Plane k) (fSec : L2Plane k))
            filter_upwards [Lp.coeFn_sub gnfn gfL2, Lp.coeFn_add d1 d2, hgnfn_ae, hgf_ae, hd1_ae, hd2_ae, hgsub, hfsub]
              with p h1 h2 h3 h4 h5 h6 h7 h8
            rw [h1, h2, Pi.sub_apply, Pi.add_apply, h3, h4, h5, h6, h7, h8]; ring
          have hpair_n : ∫ y : Euc k, (gn n).toFun y * ∫ y' : Euc k, freeKernel k E l (y - y') * (fn n).toFun y' =
              ⟪K_S, gnfn⟫ := by
            rw [L2.inner_def]
            have hFub : Integrable (fun p : Euc k × Euc k =>
                freeKernel k E l (p.1 - p.2) * ((gn n).toFun p.1 * (fn n).toFun p.2)) := by
              refine (((continuous_freeKernel hl hE).comp (continuous_fst.sub continuous_snd)).mul
                (((gn n).contDiff.continuous.comp continuous_fst).mul
                  ((fn n).contDiff.continuous.comp continuous_snd))).integrable_of_hasCompactSupport ?_
              refine (HasCompactSupport.of_support_subset_isCompact
                ((gn n).hasCompactSupport.prod (fn n).hasCompactSupport) fun p hp => ?_).mul_left
              rw [Function.mem_support] at hp
              exact ⟨subset_tsupport _ (left_ne_zero_of_mul hp), subset_tsupport _ (right_ne_zero_of_mul hp)⟩
            have hae : (fun p : Euc k × Euc k => ⟪(K_S : Euc k × Euc k → ℝ) p, (gnfn : Euc k × Euc k → ℝ) p⟫) =ᵐ[volume]
                fun p => freeKernel k E l (p.1 - p.2) * ((gn n).toFun p.1 * (fn n).toFun p.2) := by
              have hgn_ae : ∀ᵐ p : Euc k × Euc k ∂volume,
                  ((toL2Section (gn n) : L2Section k (sectionAt O l)) : Euc k → ℝ) p.1 = (gn n).toFun p.1 := by
                rw [Measure.volume_eq_prod]
                exact Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst (toL2Section_coeFn (gn n))
              have hfn_ae : ∀ᵐ p : Euc k × Euc k ∂volume,
                  ((toL2Section (fn n) : L2Section k (sectionAt O 0)) : Euc k → ℝ) p.2 = (fn n).toFun p.2 := by
                rw [Measure.volume_eq_prod]
                exact Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd (toL2Section_coeFn (fn n))
              filter_upwards [MemLp.coeFn_toLp hK_S_memLp, hgnfn_ae, hgn_ae, hfn_ae] with p hpK h1 h2 h3
              have hpK' : (K_S : Euc k × Euc k → ℝ) p =
                  (sectionAt O l ×ˢ sectionAt O 0).indicator (fun q => freeKernel k E l (q.1 - q.2)) p := hpK
              rw [hpK', h1, h2, h3]; simp only [RCLike.inner_apply, conj_trivial]
              by_cases hp : p ∈ sectionAt O l ×ˢ sectionAt O 0
              · rw [Set.indicator_of_mem hp]; ring
              · rw [Set.indicator_of_notMem hp, mul_zero]
                have hnot : p.1 ∉ sectionAt O l ∨ p.2 ∉ sectionAt O 0 := by
                  by_contra h; push Not at h; exact hp ⟨h.1, h.2⟩
                rcases hnot with h1' | h2'
                · have : (gn n).toFun p.1 = 0 := by by_contra hne; exact h1' ((gn n).tsupport_subset (subset_tsupport _ hne))
                  simp [this]
                · have : (fn n).toFun p.2 = 0 := by by_contra hne; exact h2' ((fn n).tsupport_subset (subset_tsupport _ hne))
                  simp [this]
            rw [integral_congr_ae hae, Measure.volume_eq_prod, integral_prod _ hFub]
            refine integral_congr_ae (Eventually.of_forall fun y => ?_)
            dsimp only
            have hrew : (fun y' : Euc k => freeKernel k E l (y - y') * ((gn n).toFun y * (fn n).toFun y')) =
                fun y' => (gn n).toFun y * (freeKernel k E l (y - y') * (fn n).toFun y') := by ext y'; ring
            rw [hrew, integral_const_mul]
          rw [Real.dist_eq, hpair_n, ← inner_sub_right, hsub_eq]
          calc |⟪K_S, d1 + d2⟫| ≤ ‖K_S‖ * ‖d1 + d2‖ := abs_real_inner_le_norm _ _
            _ ≤ ‖K_S‖ * (‖d1‖ + ‖d2‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
            _ = ‖K_S‖ * (‖toL2Section (gn n) - gSec‖ * ‖toL2Section (fn n)‖ +
                  ‖gSec‖ * ‖toL2Section (fn n) - fSec‖) := by rw [hd1_n, hd2_n]
            _ < ε := by
                have h1 := hN n hn
                rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1; exact h1
        have hEq_n : ∀ n, ⟪toL2Section (gn n), fullSlabRestrictionOp k E l O (toL2Section (fn n))⟫ =
            ∫ y : Euc k, (gn n).toFun y * ∫ y' : Euc k, freeKernel k E l (y - y') * (fn n).toFun y' := fun n => by
          simp only [fullSlabRestrictionOp, ContinuousLinearMap.comp_apply]
          rw [ContinuousLinearMap.adjoint_inner_right]
          exact fullSlabOp_spec hk hl hE
            ⟨(fn n).toFun, (fn n).contDiff, (fn n).hasCompactSupport, Set.subset_univ _⟩
            ⟨(gn n).toFun, (gn n).contDiff, (gn n).hasCompactSupport, Set.subset_univ _⟩
        have hEq_lim : ⟪gSec, fullSlabRestrictionOp k E l O fSec⟫ = ⟪K_S, gfL2⟫ :=
          tendsto_nhds_unique hlim_L (hlim_R.congr (fun n => (hEq_n n).symm))
        rw [hEq_lim, L2.inner_def, ← integral_indicator (hA'.prod hB')]
        refine integral_congr_ae ?_
        have hg1 : ∀ᵐ p : Euc k × Euc k ∂volume,
            (gSec : Euc k → ℝ) p.1 = (A ∩ sectionAt O l).indicator (fun _ => (1 : ℝ)) p.1 := by
          rw [Measure.volume_eq_prod]
          exact Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst (MemLp.coeFn_toLp gM)
        have hf1 : ∀ᵐ p : Euc k × Euc k ∂volume,
            (fSec : Euc k → ℝ) p.2 = (B ∩ sectionAt O 0).indicator (fun _ => (1 : ℝ)) p.2 := by
          rw [Measure.volume_eq_prod]
          exact Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd (MemLp.coeFn_toLp fM)
        filter_upwards [MemLp.coeFn_toLp hK_S_memLp, hgf_ae, hg1, hf1] with p hpK h1 h2 h3
        have hpK' : (K_S : Euc k × Euc k → ℝ) p =
            (sectionAt O l ×ˢ sectionAt O 0).indicator (fun q => freeKernel k E l (q.1 - q.2)) p := hpK
        rw [hpK', h1, h2, h3]; simp only [RCLike.inner_apply, conj_trivial]
        by_cases hmem : p ∈ (A ∩ sectionAt O l) ×ˢ (B ∩ sectionAt O 0)
        · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem.1, Set.indicator_of_mem hmem.2,
            Set.indicator_of_mem (show p ∈ sectionAt O l ×ˢ sectionAt O 0 from ⟨hmem.1.2, hmem.2.2⟩)]
          ring
        · rw [Set.indicator_of_notMem hmem]
          have hnot : p.1 ∉ A ∩ sectionAt O l ∨ p.2 ∉ B ∩ sectionAt O 0 := by
            by_contra h; push Not at h; exact hmem ⟨h.1, h.2⟩
          rcases hnot with h1' | h2'
          · rw [Set.indicator_of_notMem h1']; ring
          · rw [Set.indicator_of_notMem h2']; ring
      have hle_TU := (transmissionOp_mono_nonneg hk hl hE hO hO Subset.rfl fSec gSec hf_nn hg_nn).2.2
      rw [hK_pair fSec gSec, hU_eq] at hle_TU
      have hK_eq : ∫ p : Euc k × Euc k, (K_L2 : Euc k × Euc k → ℝ) p *
          ((gSec : Euc k → ℝ) p.1 * (fSec : Euc k → ℝ) p.2) =
          ∫ p in (A ∩ sectionAt O l) ×ˢ (B ∩ sectionAt O 0), K₀ p := by
        rw [← integral_indicator (hA'.prod hB')]
        refine integral_congr_ae ?_
        have hg1 : ∀ᵐ p : Euc k × Euc k ∂volume,
            (gSec : Euc k → ℝ) p.1 = (A ∩ sectionAt O l).indicator (fun _ => (1 : ℝ)) p.1 := by
          rw [Measure.volume_eq_prod]
          exact Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst (MemLp.coeFn_toLp gM)
        have hf1 : ∀ᵐ p : Euc k × Euc k ∂volume,
            (fSec : Euc k → ℝ) p.2 = (B ∩ sectionAt O 0).indicator (fun _ => (1 : ℝ)) p.2 := by
          rw [Measure.volume_eq_prod]
          exact Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd (MemLp.coeFn_toLp fM)
        filter_upwards [hK₀_ae, hg1, hf1] with p hpK hgp hfp
        rw [hpK, hgp, hfp]
        by_cases hmem : p ∈ (A ∩ sectionAt O l) ×ˢ (B ∩ sectionAt O 0)
        · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem.1, Set.indicator_of_mem hmem.2]; ring
        · rw [Set.indicator_of_notMem hmem]
          have hnot : p.1 ∉ A ∩ sectionAt O l ∨ p.2 ∉ B ∩ sectionAt O 0 := by
            by_contra h; push Not at h; exact hmem ⟨h.1, h.2⟩
          rcases hnot with h1 | h2
          · rw [Set.indicator_of_notMem h1]; ring
          · rw [Set.indicator_of_notMem h2]; ring
      rw [hK_eq] at hle_TU
      have hFdiff_eq : ∫ p in A ×ˢ B, Fdiff p =
          (∫ p in (A ∩ sectionAt O l) ×ˢ (B ∩ sectionAt O 0), freeKernel k E l (p.1 - p.2)) -
          ∫ p in (A ∩ sectionAt O l) ×ˢ (B ∩ sectionAt O 0), K₀ p := by
        have hK_bd : IntegrableOn (fun p : Euc k × Euc k => freeKernel k E l (p.1 - p.2))
            ((A ∩ sectionAt O l) ×ˢ (B ∩ sectionAt O 0)) := by
          have hfin : volume ((A ∩ sectionAt O l) ×ˢ (B ∩ sectionAt O 0)) < ⊤ := by
            rw [Measure.volume_eq_prod, Measure.prod_prod]; exact ENNReal.mul_lt_top hA'f hB'f
          refine (integrableOn_const (C := freeKernel k E l 0) hfin.ne).mono'
            ((continuous_freeKernel hl hE).comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable ?_
          exact Eventually.of_forall fun p => by
            rw [Real.norm_eq_abs]; exact freeKernel_le_zero hl hE (p.1 - p.2)
        rw [← integral_sub hK_bd hK₀_int.integrableOn,
          ← integral_indicator (hA.prod hB), ← integral_indicator (hA'.prod hB')]
        congr 1; ext p
        by_cases h1 : p ∈ A ×ˢ B <;> by_cases h2 : p ∈ sectionAt O l ×ˢ sectionAt O 0
        · have h3 : p ∈ (A ∩ sectionAt O l) ×ˢ (B ∩ sectionAt O 0) := ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩
          simp [Fdiff, h1, h2, h3]
        · have h3 : p ∉ (A ∩ sectionAt O l) ×ˢ (B ∩ sectionAt O 0) := fun h => h2 ⟨h.1.2, h.2.2⟩
          simp [Fdiff, h1, h2, h3]
        · have h3 : p ∉ (A ∩ sectionAt O l) ×ˢ (B ∩ sectionAt O 0) := fun h => h1 ⟨h.1.1, h.2.1⟩
          simp [Fdiff, h1, h2, h3]
        · have h3 : p ∉ (A ∩ sectionAt O l) ×ˢ (B ∩ sectionAt O 0) := fun h => h1 ⟨h.1.1, h.2.1⟩
          simp [Fdiff, h1, h2, h3]
      linarith
    filter_upwards [hFdiff_nn, hK₀_zero_out] with p hp hz
    by_cases hS : p ∈ sectionAt O l ×ˢ sectionAt O 0
    · have : 0 ≤ freeKernel k E l (p.1 - p.2) - K₀ p := by simpa [Fdiff, hS] using hp
      linarith
    · rw [hz hS]; exact freeKernel_nonneg hk hl hE (p.1 - p.2)
  -- Clamp K₀ to [0, freeKernel k E l (y - y')] EVERYWHERE!
  let K : Euc k → Euc k → ℝ := fun y y' => min (max (K₀ (y, y')) 0) (freeKernel k E l (y - y'))
  have hK_meas : Measurable (Function.uncurry K) :=
    (hK₀_meas.max measurable_const).min
      ((continuous_freeKernel hl hE).measurable.comp (measurable_fst.sub measurable_snd))
  have hK_bd : ∀ y y', 0 ≤ K y y' ∧ K y y' ≤ freeKernel k E l (y - y') := fun y y' =>
    ⟨le_min (le_max_right _ _) (freeKernel_nonneg hk hl hE (y - y')), min_le_right _ _⟩
  have hK_ae_eq : (K_L2 : Euc k × Euc k → ℝ) =ᵐ[volume] Function.uncurry K := by
    filter_upwards [hK₀_ae, hK₀_nn_ae, hK₀_le_ae] with p hpK hnn hle
    rw [hpK]; change K₀ p = min (max (K₀ p) 0) (freeKernel k E l (p.1 - p.2))
    rw [max_eq_left (show (0 : ℝ) ≤ K₀ p from hnn), min_eq_left hle]
  refine ⟨K, hK_meas, hK_bd, fun f g => ?_⟩
  rw [hK_pair (toL2Section f) (toL2Section g)]
  have hFub : Integrable (fun p : Euc k × Euc k => K p.1 p.2 * (g.toFun p.1 * f.toFun p.2)) := by
    have hprod_int : Integrable (fun p : Euc k × Euc k => |g.toFun p.1| * |f.toFun p.2|) := by
      refine ((g.contDiff.continuous.abs.comp continuous_fst).mul
        (f.contDiff.continuous.abs.comp continuous_snd)).integrable_of_hasCompactSupport ?_
      refine HasCompactSupport.of_support_subset_isCompact
        (g.hasCompactSupport.prod f.hasCompactSupport) fun p hp => ?_
      rw [Function.mem_support] at hp
      exact ⟨subset_tsupport _ (fun h => hp (by simp [h])), subset_tsupport _ (fun h => hp (by simp [h]))⟩
    refine (hprod_int.const_mul (freeKernel k E l 0)).mono'
      (hK_meas.aestronglyMeasurable.mul
        ((g.contDiff.continuous.comp continuous_fst).mul (f.contDiff.continuous.comp continuous_snd)).aestronglyMeasurable) ?_
    refine Eventually.of_forall fun p => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hK_bd p.1 p.2).1]
    exact mul_le_mul_of_nonneg_right
      ((hK_bd p.1 p.2).2.trans ((le_abs_self _).trans (freeKernel_le_zero hl hE (p.1 - p.2)))) (by positivity)
  have hae_fg : (fun p : Euc k × Euc k => (K_L2 : Euc k × Euc k → ℝ) p *
      (((toL2Section g : L2Section k (sectionAt O l)) : Euc k → ℝ) p.1 *
        ((toL2Section f : L2Section k (sectionAt O 0)) : Euc k → ℝ) p.2)) =ᵐ[volume]
      fun p : Euc k × Euc k => K p.1 p.2 * (g.toFun p.1 * f.toFun p.2) := by
    have hg_ae : ∀ᵐ p : Euc k × Euc k ∂volume,
        ((toL2Section g : L2Section k (sectionAt O l)) : Euc k → ℝ) p.1 = g.toFun p.1 := by
      rw [Measure.volume_eq_prod]
      exact Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst (toL2Section_coeFn g)
    have hf_ae : ∀ᵐ p : Euc k × Euc k ∂volume,
        ((toL2Section f : L2Section k (sectionAt O 0)) : Euc k → ℝ) p.2 = f.toFun p.2 := by
      rw [Measure.volume_eq_prod]
      exact Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd (toL2Section_coeFn f)
    filter_upwards [hK_ae_eq, hg_ae, hf_ae] with p hpK hg' hf'
    rw [hpK, hg', hf']; rfl
  rw [integral_congr_ae hae_fg, Measure.volume_eq_prod, integral_prod _ hFub]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  have hrew : (fun y' : Euc k => K y y' * (g.toFun y * f.toFun y')) =
      fun y' => g.toFun y * (K y y' * f.toFun y') := by ext y'; ring
  rw [hrew, integral_const_mul]

/-- `IsBoundedOpenSlab` is preserved under vertical reflection `reflectSlab l O`. -/
lemma isBoundedOpenSlab_reflect {k : ℕ} {l : ℝ} {O : Set (SlabPoint k)}
    (hO : IsBoundedOpenSlab k l O) : IsBoundedOpenSlab k l (reflectSlab l O) := by
  refine ⟨hO.1.preimage ((continuous_const.sub continuous_fst).prodMk continuous_snd), ?_⟩
  obtain ⟨R, hR⟩ := hO.2.subset_closedBall ((0 : ℝ), (0 : Euc k))
  refine (Metric.isBounded_closedBall (x := ((0 : ℝ), (0 : Euc k))) (r := R + |l|)).subset ?_
  rintro ⟨t, y⟩ ⟨hpO, ht, _⟩
  have hmem : (l - t, y) ∈ O ∩ (Set.Icc 0 l ×ˢ (Set.univ : Set (Euc k))) :=
    ⟨hpO, ⟨by linarith [ht.2], by linarith [ht.1]⟩, Set.mem_univ _⟩
  have h1 : ‖((l - t, y) : SlabPoint k)‖ ≤ R := by
    have hmem' := hR hmem
    rw [Metric.mem_closedBall, show ((0 : ℝ), (0 : Euc k)) = (0 : SlabPoint k) from rfl, dist_zero_right] at hmem'
    exact hmem'
  rw [Metric.mem_closedBall, show ((0 : ℝ), (0 : Euc k)) = (0 : SlabPoint k) from rfl,
    dist_zero_right, Prod.norm_def]
  rw [Prod.norm_def] at h1
  refine max_le ?_ ((le_max_right _ _).trans (h1.trans (by linarith [abs_nonneg l])))
  have hlt : |l - t| ≤ R := (le_max_left _ _).trans h1
  rw [Real.norm_eq_abs]
  have : |t| ≤ |l - t| + |l| := by
    have heq : t = l - (l - t) := by ring
    calc |t| = |l - (l - t)| := congrArg abs heq
      _ ≤ |l| + |l - t| := abs_sub _ _
      _ = |l - t| + |l| := add_comm _ _
  linarith

/-- **Proof of Lemma 2.1 (`SlabTransmission.Statements.Lemma_2_1_Prop`)**! -/
theorem lemma_2_1 : SlabTransmission.Statements.Lemma_2_1_Prop := by
  intro k hk l E hl hE O hO
  refine ⟨existsUnique_isTransmissionOperator hk hl hE hO,
    exists_transmissionOp_kernel hk hl hE hO, fun f g => ?_⟩
  exact LiftingAndSymmetry.transmission_adjoint_pairing hl hE hO.1
    (transmissionOp_spec hk hl hE hO)
    (transmissionOp_spec hk hl hE (isBoundedOpenSlab_reflect hO)) f g

end SlabTransmission.EndOperators
end
