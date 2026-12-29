-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SlabTransmission.Proofs.EndComparison
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

@[expose] public section

open MeasureTheory Set Filter Topology Real Classical
open scoped ENNReal ContDiff RealInnerProductSpace

noncomputable section

namespace SlabTransmission.EndPositivity

open SlabTransmission.EndComparison

/-! ## 0. Small local helpers -/

private lemma hasCompactSupport_prod_mul {k : ℕ} {α : ℝ → ℝ} {g : Euc k → ℝ}
    (hα : HasCompactSupport α) (hg : HasCompactSupport g) :
    HasCompactSupport (fun p : SlabPoint k => α p.1 * g p.2) := by
  refine HasCompactSupport.of_support_subset_isCompact (hα.prod hg) ?_
  intro p hp
  rw [Function.mem_support] at hp
  exact ⟨subset_tsupport α (fun h0 => hp (by simp [h0])),
    subset_tsupport g (fun h0 => hp (by simp [h0]))⟩

private lemma integrable_finset_sum_loc {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact (h1.add h2).congr (.of_forall fun x => by simp [Finset.sum_insert ha])

private lemma integral_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := integrable_finset_sum_loc s (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [heq, integral_add h1 h2, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha]

private lemma integrable_slabForm_left {k : ℕ} {U : Set (SlabPoint k)} (E : ℝ)
    (v : SlabTestFn k U) {r : SlabPoint k → ℝ} (hr1 : ContDiff ℝ (1 : WithTop ℕ∞) r) :
    Integrable (fun p : SlabPoint k => gradInner v.toFun r p - E * (v.toFun p * r p))
      (volume : Measure (SlabPoint k)) := by
  have hv1 := v.contDiff.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)
  have h1 : Integrable (fun p => pdT v.toFun p * pdT r p) :=
    (((hv1.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
      ((hr1.continuous_fderiv one_ne_zero).clm_apply continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.comp_left (v.hasCompactSupport.fderiv ℝ)
        (g := fun L : SlabPoint k →L[ℝ] ℝ => L (1, 0)) rfl).mul_right
  have h2 : Integrable (fun p => ∑ i : Fin k, pdY i v.toFun p * pdY i r p) :=
    integrable_finset_sum_loc Finset.univ fun a _ =>
      (((hv1.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
        ((hr1.continuous_fderiv one_ne_zero).clm_apply continuous_const)).integrable_of_hasCompactSupport
        (HasCompactSupport.comp_left (v.hasCompactSupport.fderiv ℝ)
          (g := fun L : SlabPoint k →L[ℝ] ℝ => L (0, EuclideanSpace.single a 1)) rfl).mul_right
  have h3 : Integrable (fun p => v.toFun p * r p) :=
    (v.contDiff.continuous.mul hr1.continuous).integrable_of_hasCompactSupport v.hasCompactSupport.mul_right
  exact (h1.add h2).sub (h3.const_mul E)

private lemma abs_energyForm_le {k : ℕ} {E l : ℝ} {O : Set (SlabPoint k)}
    (u v : H10Space k l O) :
    |energyForm k E l O u v| ≤ (1 + |E|) * ‖u‖ * ‖v‖ := by
  induction u, v using UniformSpace.Completion.induction_on₂ with
  | hp =>
    exact isClosed_le
      (continuous_abs.comp (energyForm k E l O).continuous₂)
      ((continuous_const.mul (continuous_norm.comp continuous_fst)).mul
        (continuous_norm.comp continuous_snd))
  | ih a b =>
    change |energyForm k E l O (toH10 a) (toH10 b)| ≤
      (1 + |E|) * ‖(a : H10Space k l O)‖ * ‖(b : H10Space k l O)‖
    rw [SobolevSlab.energyForm_toH10, UniformSpace.Completion.norm_coe,
      UniformSpace.Completion.norm_coe]
    have h1 := EndComparison.abs_slabForm_le_general E a
      (b.contDiff.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)) b.hasCompactSupport
    have hb_norm : Real.sqrt (∫ p : SlabPoint k, (gradInner b.toFun b.toFun p + b.toFun p * b.toFun p)) = ‖b‖ := by
      have hsq : ∫ p : SlabPoint k, (gradInner b.toFun b.toFun p + b.toFun p * b.toFun p) = ‖b‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]; rfl
      rw [hsq, Real.sqrt_sq (norm_nonneg b)]
    rwa [hb_norm] at h1

private lemma lp_norm_le_of_ae_abs {k : ℕ} (f g : L2Slab k)
    (hle : ∀ᵐ p ∂(volume : Measure (SlabPoint k)), |(f : SlabPoint k → ℝ) p| ≤ |(g : SlabPoint k → ℝ) p|) :
    ‖f‖ ≤ ‖g‖ := by
  have hsq : ‖f‖ ^ 2 ≤ ‖g‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
    refine integral_mono_ae ((Lp.memLp f).integrable_mul (Lp.memLp f))
      ((Lp.memLp g).integrable_mul (Lp.memLp g)) ?_
    filter_upwards [hle] with p hp
    simp only [RCLike.inner_apply, conj_trivial]
    rw [← sq, ← sq, ← sq_abs ((f : SlabPoint k → ℝ) p), ← sq_abs ((g : SlabPoint k → ℝ) p)]
    exact pow_le_pow_left₀ (abs_nonneg _) hp 2
  nlinarith [norm_nonneg f, norm_nonneg g]

private lemma lp_abs_norm_eq {k : ℕ} (a : L2Slab k) :
    ‖((Lp.memLp a).abs).toLp |(a : SlabPoint k → ℝ)|‖ = ‖a‖ := by
  have hsq : ‖((Lp.memLp a).abs).toLp |(a : SlabPoint k → ℝ)|‖ ^ 2 = ‖a‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (Lp.memLp a).abs] with p hp
    rw [hp]; simp only [Pi.abs_apply, RCLike.inner_apply, conj_trivial, ← sq, sq_abs]
  nlinarith [norm_nonneg (((Lp.memLp a).abs).toLp |(a : SlabPoint k → ℝ)|), norm_nonneg a]

private lemma lp_norm_le_sum3 {k : ℕ} (f a b c : L2Slab k)
    (hle : ∀ᵐ p ∂(volume : Measure (SlabPoint k)),
      |(f : SlabPoint k → ℝ) p| ≤ |(a : SlabPoint k → ℝ) p| + |(b : SlabPoint k → ℝ) p| +
        |(c : SlabPoint k → ℝ) p|) :
    ‖f‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := by
  let a' : L2Slab k := (Lp.memLp a).abs.toLp |(a : SlabPoint k → ℝ)|
  let b' : L2Slab k := (Lp.memLp b).abs.toLp |(b : SlabPoint k → ℝ)|
  let c' : L2Slab k := (Lp.memLp c).abs.toLp |(c : SlabPoint k → ℝ)|
  have h1 : ‖f‖ ≤ ‖a' + b' + c'‖ := by
    refine lp_norm_le_of_ae_abs f (a' + b' + c') ?_
    filter_upwards [hle, Lp.coeFn_add (a' + b') c', Lp.coeFn_add a' b',
      MemLp.coeFn_toLp (Lp.memLp a).abs, MemLp.coeFn_toLp (Lp.memLp b).abs,
      MemLp.coeFn_toLp (Lp.memLp c).abs] with p hp h12 h1' ha hb hc
    rw [h12, Pi.add_apply, h1', Pi.add_apply, ha, hb, hc]
    simp only [Pi.abs_apply, abs_of_nonneg (by positivity : 0 ≤ |(a : SlabPoint k → ℝ) p| +
      |(b : SlabPoint k → ℝ) p| + |(c : SlabPoint k → ℝ) p|)]
    exact hp
  have ht1 := norm_add_le (a' + b') c'
  have ht2 := norm_add_le a' b'
  have hae : ‖a'‖ = ‖a‖ := lp_abs_norm_eq a
  have hbe : ‖b'‖ = ‖b‖ := lp_abs_norm_eq b
  have hce : ‖c'‖ = ‖c‖ := lp_abs_norm_eq c
  linarith

private lemma lp_norm_le_sum5 {k : ℕ} (f a b c d1 d2 : L2Slab k)
    (hle : ∀ᵐ p ∂(volume : Measure (SlabPoint k)),
      |(f : SlabPoint k → ℝ) p| ≤
        |(a : SlabPoint k → ℝ) p| + |(b : SlabPoint k → ℝ) p| + |(c : SlabPoint k → ℝ) p| +
        |(d1 : SlabPoint k → ℝ) p| + |(d2 : SlabPoint k → ℝ) p|) :
    ‖f‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d1‖ + ‖d2‖ := by
  let a' : L2Slab k := (Lp.memLp a).abs.toLp |(a : SlabPoint k → ℝ)|
  let b' : L2Slab k := (Lp.memLp b).abs.toLp |(b : SlabPoint k → ℝ)|
  let c' : L2Slab k := (Lp.memLp c).abs.toLp |(c : SlabPoint k → ℝ)|
  let d1' : L2Slab k := (Lp.memLp d1).abs.toLp |(d1 : SlabPoint k → ℝ)|
  let d2' : L2Slab k := (Lp.memLp d2).abs.toLp |(d2 : SlabPoint k → ℝ)|
  have h1 : ‖f‖ ≤ ‖a' + b' + c' + d1' + d2'‖ := by
    refine lp_norm_le_of_ae_abs f (a' + b' + c' + d1' + d2') ?_
    filter_upwards [hle, Lp.coeFn_add (a' + b' + c' + d1') d2', Lp.coeFn_add (a' + b' + c') d1',
      Lp.coeFn_add (a' + b') c', Lp.coeFn_add a' b',
      MemLp.coeFn_toLp (Lp.memLp a).abs, MemLp.coeFn_toLp (Lp.memLp b).abs,
      MemLp.coeFn_toLp (Lp.memLp c).abs, MemLp.coeFn_toLp (Lp.memLp d1).abs,
      MemLp.coeFn_toLp (Lp.memLp d2).abs] with p hp h5 h4 h3 h2 ha hb hc hd1 hd2
    rw [h5, Pi.add_apply, h4, Pi.add_apply, h3, Pi.add_apply, h2, Pi.add_apply, ha, hb, hc, hd1, hd2]
    simp only [Pi.abs_apply, abs_of_nonneg (by positivity : 0 ≤ |(a : SlabPoint k → ℝ) p| +
      |(b : SlabPoint k → ℝ) p| + |(c : SlabPoint k → ℝ) p| +
      |(d1 : SlabPoint k → ℝ) p| + |(d2 : SlabPoint k → ℝ) p|)]
    exact hp
  have ht1 := norm_add_le (a' + b' + c' + d1') d2'
  have ht2 := norm_add_le (a' + b' + c') d1'
  have ht3 := norm_add_le (a' + b') c'
  have ht4 := norm_add_le a' b'
  have hae : ‖a'‖ = ‖a‖ := lp_abs_norm_eq a
  have hbe : ‖b'‖ = ‖b‖ := lp_abs_norm_eq b
  have hce : ‖c'‖ = ‖c‖ := lp_abs_norm_eq c
  have hd1e : ‖d1'‖ = ‖d1‖ := lp_abs_norm_eq d1
  have hd2e : ‖d2'‖ = ‖d2‖ := lp_abs_norm_eq d2
  linarith

/-! ## 1. Nonnegative end liftings -/

/-- Tube lemma helper: find `δ ∈ (0, l/3)` such that `|t - t₀| ≤ δ` and `y ∈ tsupport f` imply `(t, y) ∈ O`. -/
private lemma exists_tube_radius {k : ℕ} {l t₀ : ℝ} (hl : 0 < l)
    {O : Set (SlabPoint k)} (hO : IsOpen O) (f : TestFnPlane k (sectionAt O t₀)) :
    ∃ δ : ℝ, 0 < δ ∧ δ < l / 3 ∧
      ∀ t : ℝ, |t - t₀| ≤ δ → ∀ y ∈ tsupport f.toFun, (t, y) ∈ O := by
  have hK : IsCompact (tsupport f.toFun) := f.hasCompactSupport
  have hcover : ∀ y ∈ tsupport f.toFun, ∃ r > 0, Metric.ball t₀ r ×ˢ Metric.ball y r ⊆ O := by
    intro y hy
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hO (t₀, y) (f.tsupport_subset hy)
    exact ⟨r, hr, fun p hp => hball (by rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt hp.1 hp.2)⟩
  choose r hr hball using hcover
  obtain ⟨tfin, _, htfin⟩ := hK.elim_nhds_subcover (fun y => if hy : y ∈ tsupport f.toFun then
    Metric.ball y (r y hy) else ∅) (fun y hy => by rw [dif_pos hy]; exact Metric.ball_mem_nhds y (hr y hy))
  by_cases hemp : tfin = ∅
  · exact ⟨l / 6, by linarith, by linarith, fun _ _ y hy => by have := htfin hy; simp [hemp] at this⟩
  · have hne : tfin.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
    let rf : Euc k → ℝ := fun y => if hy : y ∈ tsupport f.toFun then r y hy else 1
    let rmin : ℝ := tfin.inf' hne rf
    have hrmin_pos : 0 < rmin := by
      rw [Finset.lt_inf'_iff]
      intro y _
      dsimp [rf]
      split_ifs with hy
      · exact hr y hy
      · exact one_pos
    refine ⟨min (rmin / 2) (l / 6), lt_min (by linarith) (by linarith),
      lt_of_le_of_lt (min_le_right _ _) (by linarith), fun t ht y hy => ?_⟩
    have hy_cov := htfin hy
    simp only [Set.mem_iUnion] at hy_cov
    rcases hy_cov with ⟨y₀, hy₀_mem, hy_in⟩
    split_ifs at hy_in with hy₀_supp
    · refine hball y₀ hy₀_supp ⟨?_, hy_in⟩
      rw [Metric.mem_ball, Real.dist_eq]
      have hle1 : |t - t₀| ≤ rmin / 2 := ht.trans (min_le_left _ _)
      have hle2 : rmin ≤ r y₀ hy₀_supp := by
        have := Finset.inf'_le rf hy₀_mem
        simpa [rf, hy₀_supp] using this
      linarith [hr y₀ hy₀_supp]
    · exact absurd hy_in (Set.notMem_empty y)

/-- For a nonnegative smooth compact test function `f` on `S_0`, there exists a nonnegative
end lifting `η₀ ≥ 0` supported in `O`. -/
theorem exists_endLifting_nonneg {k : ℕ} {l : ℝ} (hl : 0 < l)
    {O : Set (SlabPoint k)} (hO : IsOpen O)
    (f : TestFnPlane k (sectionAt O 0)) (hf : ∀ y, 0 ≤ f.toFun y) :
    ∃ η : SlabPoint k → ℝ, IsEndLifting k l O 0 f.toFun η ∧ ∀ p, 0 ≤ η p := by
  obtain ⟨δ, hδ_pos, hδ_lt, hδ_sub⟩ := exists_tube_radius hl hO f
  let χ : ContDiffBump (0 : ℝ) := ⟨δ / 2, δ, by linarith, by linarith⟩
  let η : SlabPoint k → ℝ := fun p => χ p.1 * f.toFun p.2
  have hsub_tsupp : tsupport η ⊆ tsupport (fun t : ℝ => (χ t : ℝ)) ×ˢ tsupport f.toFun := by
    have h1 : Function.support η ⊆ Function.support (fun t : ℝ => (χ t : ℝ)) ×ˢ Function.support f.toFun := by
      intro q hq; rw [Function.mem_support] at hq
      exact ⟨fun h0 => hq (by simp [η, h0]), fun h0 => hq (by simp [η, h0])⟩
    exact closure_minimal (h1.trans (Set.prod_mono subset_closure subset_closure))
      ((isClosed_tsupport _).prod (isClosed_tsupport _))
  refine ⟨η, ⟨(χ.contDiff.comp contDiff_fst).mul (f.contDiff.comp contDiff_snd), ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact hasCompactSupport_prod_mul χ.hasCompactSupport f.hasCompactSupport
  · intro p hp
    rcases hsub_tsupp hp with ⟨hp1, hp2⟩
    have hmem_ball : p.1 ∈ Metric.closedBall (0 : ℝ) δ := χ.tsupport_eq ▸ hp1
    have ht_le : |p.1 - 0| ≤ δ := by simpa [Metric.mem_closedBall, Real.dist_eq] using hmem_ball
    exact hδ_sub p.1 ht_le p.2 hp2
  · intro y; simp [η, χ.one_of_mem_closedBall (Metric.mem_closedBall_self (by linarith : (0 : ℝ) ≤ δ / 2))]
  · intro y
    have hnot : l ∉ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hl]; linarith
    have h0 : χ l = 0 := by
      by_contra hne; exact hnot (χ.support_eq ▸ Function.mem_support.mpr hne)
    simp [η, h0]
  · intro p hp
    have hp1 : p.1 ∈ Metric.closedBall (0 : ℝ) δ := χ.tsupport_eq ▸ (hsub_tsupp hp).1
    have ht_le : |p.1| ≤ δ := by simpa [Metric.mem_closedBall, Real.dist_eq] using hp1
    simpa using lt_of_le_of_lt ht_le hδ_lt
  · intro p; exact mul_nonneg χ.nonneg (hf p.2)

/-! ## 2. Canonical convex-second-derivative cutoff `etaCutoff` -/

/-- Smooth nonnegative bump supported in `[1/3, 1]`, strictly positive at `1/2`. -/
def etaBump (s : ℝ) : ℝ :=
  Real.smoothTransition (3 * s - 1) * (1 - Real.smoothTransition (3 * s - 2))

lemma contDiff_etaBump : ContDiff ℝ (∞ : WithTop ℕ∞) etaBump :=
  (contDiff_smoothTransition_infty.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
    (contDiff_const.sub
      (contDiff_smoothTransition_infty.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)))

lemma etaBump_nonneg (s : ℝ) : 0 ≤ etaBump s :=
  mul_nonneg (Real.smoothTransition.nonneg _) (by linarith [Real.smoothTransition.le_one (3 * s - 2)])

lemma etaBump_zero_of_le (s : ℝ) (hs : s ≤ 1 / 3) : etaBump s = 0 := by
  simp [etaBump, Real.smoothTransition.zero_of_nonpos (by linarith : 3 * s - 1 ≤ 0)]

lemma etaBump_zero_of_ge (s : ℝ) (hs : 1 ≤ s) : etaBump s = 0 := by
  have h1 : 1 ≤ 3 * s - 2 := by linarith
  simp [etaBump, Real.smoothTransition.one_of_one_le h1]

/-- Positive normalization constant `∫_0^1 r * etaBump r dr > 0`. -/
def etaNormConst : ℝ := ∫ r in (0 : ℝ)..1, r * etaBump r

lemma etaNormConst_pos : 0 < etaNormConst := by
  unfold etaNormConst
  rw [intervalIntegral.integral_of_le zero_le_one]
  have hcont : Continuous (fun r : ℝ => r * etaBump r) :=
    continuous_id.mul contDiff_etaBump.continuous
  have hpos_half : 0 < (1 / 2 : ℝ) * etaBump (1 / 2) := by
    have h1 : 0 < Real.smoothTransition (3 * (1 / 2 : ℝ) - 1) :=
      Real.smoothTransition.pos_of_pos (by norm_num)
    have h2 : Real.smoothTransition (3 * (1 / 2 : ℝ) - 2) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by norm_num)
    unfold etaBump; rw [h2, sub_zero, mul_one]; positivity
  have hopen : IsOpen {r : ℝ | 0 < r * etaBump r} := isOpen_lt continuous_const hcont
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hopen (1 / 2) hpos_half
  set a := max (1 / 4 : ℝ) (1 / 2 - δ / 2)
  set b := min (3 / 4 : ℝ) (1 / 2 + δ / 2)
  have hab : a < b := by
    simp only [a, b, lt_min_iff, max_lt_iff]
    constructor <;> constructor <;> linarith
  have hsub : Set.Icc a b ⊆ Set.Ioc 0 1 := fun r hr =>
    ⟨by have := le_trans (le_max_left _ _) hr.1; linarith,
     by have := le_trans hr.2 (min_le_left _ _); linarith⟩
  obtain ⟨r₀, hr₀_mem, hr₀_min⟩ := isCompact_Icc.exists_isMinOn ⟨a, le_rfl, hab.le⟩ hcont.continuousOn
  have hr₀_ball : r₀ ∈ Metric.ball (1 / 2 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have h1 : 1 / 2 - δ / 2 ≤ r₀ := le_trans (le_max_right _ _) hr₀_mem.1
    have h2 : r₀ ≤ 1 / 2 + δ / 2 := le_trans hr₀_mem.2 (min_le_right _ _)
    constructor <;> linarith
  set m := r₀ * etaBump r₀
  have hm_pos : 0 < m := hball hr₀_ball
  have hint_Ioc : IntegrableOn (fun r : ℝ => r * etaBump r) (Set.Ioc 0 1) := hcont.integrableOn_Ioc
  have hint_Icc : IntegrableOn (fun r : ℝ => r * etaBump r) (Set.Icc a b) := hcont.integrableOn_Icc
  have hnn_ae : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 1)] fun r : ℝ => r * etaBump r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact mul_nonneg hr.1.le (etaBump_nonneg r)
  calc (0 : ℝ) < m * (b - a) := mul_pos hm_pos (sub_pos.mpr hab)
    _ = ∫ _r in Set.Icc a b, m := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le), mul_comm]
    _ ≤ ∫ r in Set.Icc a b, r * etaBump r :=
        setIntegral_mono_on (integrableOn_const measure_Icc_lt_top.ne) hint_Icc measurableSet_Icc
          (fun r hr => hr₀_min hr)
    _ ≤ ∫ r in Set.Ioc 0 1, r * etaBump r :=
        setIntegral_mono_set hint_Ioc hnn_ae (Eventually.of_forall hsub)

/-- First antiderivative `∫_u^1 etaBump r dr`. -/
def etaTail1 (u : ℝ) : ℝ := ∫ r in u..1, etaBump r

/-- Second antiderivative `(1 / etaNormConst) * ∫_s^1 etaTail1 u du`. -/
def etaTail2 (s : ℝ) : ℝ := (1 / etaNormConst) * ∫ u in s..1, etaTail1 u

/-- Canonical smooth cutoff `etaCutoff`: equals `1` at `0`, `0` outside `(-1, 1)`,
and has `etaCutoff''(s) = (1 / etaNormConst) * etaBump s ≥ 0` on `(0, ∞)`. -/
def etaCutoff (s : ℝ) : ℝ := Real.smoothTransition (s + 1) * etaTail2 s

lemma hasDerivAt_etaTail1 (u : ℝ) : HasDerivAt etaTail1 (-etaBump u) u := by
  have hcont := contDiff_etaBump.continuous
  exact intervalIntegral.integral_hasDerivAt_left (hcont.intervalIntegrable u 1)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 u)) hcont.continuousAt

lemma contDiff_etaTail1 : ContDiff ℝ (∞ : WithTop ℕ∞) etaTail1 := by
  rw [contDiff_infty]
  intro n
  cases n with
  | zero =>
    change ContDiff ℝ (0 : WithTop ℕ∞) etaTail1
    rw [contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun u => (hasDerivAt_etaTail1 u).continuousAt
  | succ k =>
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun u => (hasDerivAt_etaTail1 u).differentiableAt, by simp, ?_⟩
    have hfun : deriv etaTail1 = fun u => -etaBump u := by ext u; exact (hasDerivAt_etaTail1 u).deriv
    rw [hfun]; exact (contDiff_etaBump.of_le (by simp)).neg

lemma hasDerivAt_etaTail2 (s : ℝ) :
    HasDerivAt etaTail2 (-(1 / etaNormConst) * etaTail1 s) s := by
  have hcont := contDiff_etaTail1.continuous
  have h1 := intervalIntegral.integral_hasDerivAt_left (hcont.intervalIntegrable s 1)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 s)) hcont.continuousAt
  have h2 := h1.const_mul (1 / etaNormConst)
  have hval : (1 / etaNormConst) * (-etaTail1 s) = -(1 / etaNormConst) * etaTail1 s := by ring
  rw [hval] at h2; exact h2

lemma contDiff_etaTail2 : ContDiff ℝ (∞ : WithTop ℕ∞) etaTail2 := by
  rw [contDiff_infty]
  intro n
  cases n with
  | zero =>
    change ContDiff ℝ (0 : WithTop ℕ∞) etaTail2
    rw [contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun s => (hasDerivAt_etaTail2 s).continuousAt
  | succ k =>
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun s => (hasDerivAt_etaTail2 s).differentiableAt, by simp, ?_⟩
    have hfun : deriv etaTail2 = fun s => -(1 / etaNormConst) * etaTail1 s := by
      ext s; exact (hasDerivAt_etaTail2 s).deriv
    rw [hfun]; exact contDiff_const.mul (contDiff_etaTail1.of_le (by simp))

lemma contDiff_etaCutoff : ContDiff ℝ (∞ : WithTop ℕ∞) etaCutoff :=
  (contDiff_smoothTransition_infty.comp (contDiff_id.add contDiff_const)).mul contDiff_etaTail2

lemma etaTail2_zero : etaTail2 0 = 1 := by
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x => x * etaTail1 x) (etaTail1 u - u * etaBump u) u := fun u _ => by
    have h1 := (hasDerivAt_id u).fun_mul (hasDerivAt_etaTail1 u)
    have hval : 1 * etaTail1 u + id u * -etaBump u = etaTail1 u - u * etaBump u := by simp; ring
    rw [hval] at h1; exact h1
  have hint1 : IntervalIntegrable (fun u => etaTail1 u - u * etaBump u) volume 0 1 :=
    (contDiff_etaTail1.continuous.sub (continuous_id.mul contDiff_etaBump.continuous)).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint1
  have htail1 : etaTail1 1 = 0 := by simp [etaTail1]
  rw [htail1, mul_zero, zero_mul, sub_zero] at hftc
  have hsub := intervalIntegral.integral_sub (f := etaTail1) (g := fun u => u * etaBump u)
    (contDiff_etaTail1.continuous.intervalIntegrable (μ := volume) 0 1)
    ((continuous_id.mul contDiff_etaBump.continuous).intervalIntegrable (μ := volume) 0 1)
  rw [hsub] at hftc
  have heq : ∫ u in (0 : ℝ)..1, etaTail1 u = etaNormConst := by unfold etaNormConst; linarith
  unfold etaTail2; rw [heq]
  have hne : etaNormConst ≠ 0 := etaNormConst_pos.ne'
  field_simp

lemma etaCutoff_zero : etaCutoff 0 = 1 := by
  simp [etaCutoff, Real.smoothTransition.one_of_one_le (by norm_num : (1 : ℝ) ≤ 0 + 1), etaTail2_zero]

lemma etaCutoff_eq_zero_of_ge {s : ℝ} (hs : 1 ≤ s) : etaCutoff s = 0 := by
  have htail1_zero : ∀ u ∈ Set.uIcc s 1, etaTail1 u = 0 := by
    intro u hu
    rw [Set.uIcc_of_ge hs] at hu
    unfold etaTail1
    have h0 : ∫ r in u..1, etaBump r = ∫ _r in u..1, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [Set.uIcc_of_ge hu.1] at hr
      exact etaBump_zero_of_ge r hr.1
    rw [h0, intervalIntegral.integral_zero]
  have htail2_zero : etaTail2 s = 0 := by
    unfold etaTail2
    have h0 : ∫ u in s..1, etaTail1 u = ∫ _u in s..1, (0 : ℝ) :=
      intervalIntegral.integral_congr htail1_zero
    rw [h0, intervalIntegral.integral_zero, mul_zero]
  simp [etaCutoff, htail2_zero]

lemma etaCutoff_eq_zero_of_le {s : ℝ} (hs : s ≤ -1) : etaCutoff s = 0 := by
  simp [etaCutoff, Real.smoothTransition.zero_of_nonpos (by linarith : s + 1 ≤ 0)]

lemma hasCompactSupport_etaCutoff : HasCompactSupport etaCutoff := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) ?_
  intro s hs
  rw [Function.mem_support] at hs
  constructor
  · by_contra hlt; push Not at hlt; exact hs (etaCutoff_eq_zero_of_le hlt.le)
  · by_contra hgt; push Not at hgt; exact hs (etaCutoff_eq_zero_of_ge hgt.le)

lemma deriv_deriv_etaCutoff_of_pos {s : ℝ} (hs : 0 < s) :
    deriv (deriv etaCutoff) s = (1 / etaNormConst) * etaBump s := by
  have hev : etaCutoff =ᶠ[𝓝 s] etaTail2 := by
    filter_upwards [Ioi_mem_nhds hs] with r hr
    have hr0 : 0 < r := hr
    simp [etaCutoff, Real.smoothTransition.one_of_one_le (by linarith : (1 : ℝ) ≤ r + 1)]
  have hev1 : deriv etaCutoff =ᶠ[𝓝 s] deriv etaTail2 := hev.deriv
  rw [hev1.deriv_eq]
  have hfun : deriv etaTail2 = fun r => -(1 / etaNormConst) * etaTail1 r := by
    ext r; exact (hasDerivAt_etaTail2 r).deriv
  rw [hfun]
  have hd : HasDerivAt (fun r => -(1 / etaNormConst) * etaTail1 r)
      ((1 / etaNormConst) * etaBump s) s := by
    have h1 := (hasDerivAt_etaTail1 s).const_mul (-(1 / etaNormConst))
    have hval : -(1 / etaNormConst) * -etaBump s = (1 / etaNormConst) * etaBump s := by ring
    rw [hval] at h1; exact h1
  exact hd.deriv

lemma deriv_deriv_etaCutoff_nonneg_of_pos {s : ℝ} (hs : 0 < s) :
    0 ≤ deriv (deriv etaCutoff) s := by
  rw [deriv_deriv_etaCutoff_of_pos hs]
  exact mul_nonneg (by positivity [etaNormConst_pos]) (etaBump_nonneg s)

lemma integral_mul_deriv_deriv_etaCutoff :
    ∫ s in (0 : ℝ)..1, s * deriv (deriv etaCutoff) s = 1 := by
  rw [intervalIntegral.integral_of_le zero_le_one]
  have hae : (fun s : ℝ => s * deriv (deriv etaCutoff) s) =ᵐ[volume.restrict (Set.Ioc 0 1)]
      fun s => (1 / etaNormConst) * (s * etaBump s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [deriv_deriv_etaCutoff_of_pos hs.1]; ring
  rw [integral_congr_ae hae, integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one]
  change (1 / etaNormConst) * etaNormConst = 1
  have hne : etaNormConst ≠ 0 := etaNormConst_pos.ne'
  field_simp

/-! ## 3. Integration by parts on `ℝ × ℝ^k` via translation invariance -/

/-- Directional integration by parts on `SlabPoint k = ℝ × ℝ^k`:
for `C¹` functions `v, w` with `v` compactly supported and any direction `d`,
`∫ (fderiv v p d) * w p = -∫ v p * (fderiv w p d)`. -/
theorem ibp_slabPoint_dir {k : ℕ} {v w : SlabPoint k → ℝ}
    (hv : ContDiff ℝ (1 : WithTop ℕ∞) v) (hv_cs : HasCompactSupport v)
    (hw : ContDiff ℝ (1 : WithTop ℕ∞) w) (d : SlabPoint k) :
    ∫ p : SlabPoint k, (fderiv ℝ v p d) * w p =
      -(∫ p : SlabPoint k, v p * (fderiv ℝ w p d)) := by
  let F₁ : ℝ → SlabPoint k → ℝ := fun s p => v (p + s • d) * w p
  let F₂ : ℝ → SlabPoint k → ℝ := fun s p => v p * w (p - s • d)
  let F₁' : ℝ → SlabPoint k → ℝ := fun s p => fderiv ℝ v (p + s • d) d * w p
  let F₂' : ℝ → SlabPoint k → ℝ := fun s p => -(v p * fderiv ℝ w (p - s • d) d)
  have heq_int : ∀ s : ℝ, ∫ p : SlabPoint k, F₁ s p = ∫ p : SlabPoint k, F₂ s p := by
    intro s
    have hshift : ∫ p : SlabPoint k, F₁ s (p + -(s • d)) = ∫ p : SlabPoint k, F₁ s p := by
      rw [Measure.volume_eq_prod]
      exact MeasureTheory.integral_add_right_eq_self (μ := (volume : Measure ℝ).prod (volume : Measure (Euc k)))
        (f := F₁ s) (-(s • d))
    rw [← hshift]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp [F₁, F₂, sub_eq_add_neg]
  let K : Set (SlabPoint k) := tsupport v
  have hK_cpt : IsCompact K := hv_cs
  let K₁ : Set (SlabPoint k) := (fun q : SlabPoint k × ℝ => q.1 - q.2 • d) '' (K ×ˢ Set.Icc (-1 : ℝ) 1)
  have hK₁_cpt : IsCompact K₁ :=
    (hK_cpt.prod isCompact_Icc).image (continuous_fst.sub (continuous_snd.smul continuous_const))
  have hdv_cont : Continuous (fun p => fderiv ℝ v p d) := (hv.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdw_cont : Continuous (fun p => fderiv ℝ w p d) := (hw.continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨M₁, _, hM₁⟩ : ∃ M ≥ 0, ∀ p ∈ K₁, ∀ s ∈ Set.Icc (-1 : ℝ) 1, |F₁' s p| ≤ M := by
    have hc : Continuous (fun q : SlabPoint k × ℝ => |F₁' q.2 q.1|) :=
      continuous_abs.comp ((hdv_cont.comp (continuous_fst.add (continuous_snd.smul continuous_const))).mul
        (hw.continuous.comp continuous_fst))
    obtain ⟨C, hC⟩ := ((hK₁_cpt.prod isCompact_Icc).image hc).bddAbove
    exact ⟨max C 0, le_max_right _ _, fun p hp s hs => (hC ⟨(p, s), ⟨hp, hs⟩, rfl⟩).trans (le_max_left _ _)⟩
  obtain ⟨M₂, _, hM₂⟩ : ∃ M ≥ 0, ∀ p ∈ K, ∀ s ∈ Set.Icc (-1 : ℝ) 1, |F₂' s p| ≤ M := by
    have hc : Continuous (fun q : SlabPoint k × ℝ => |F₂' q.2 q.1|) :=
      continuous_abs.comp (((hv.continuous.comp continuous_fst).mul
        (hdw_cont.comp (continuous_fst.sub (continuous_snd.smul continuous_const)))).neg)
    obtain ⟨C, hC⟩ := ((hK_cpt.prod isCompact_Icc).image hc).bddAbove
    exact ⟨max C 0, le_max_right _ _, fun p hp s hs => (hC ⟨(p, s), ⟨hp, hs⟩, rfl⟩).trans (le_max_left _ _)⟩
  have hd1 : HasDerivAt (fun s => ∫ p, F₁ s p) (∫ p, F₁' 0 p) 0 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := K₁.indicator fun _ => M₁)
      (Metric.ball_mem_nhds (0 : ℝ) one_pos) ?_ ?_ ?_ ?_ ?_ ?_).2
    · exact Eventually.of_forall fun s =>
        ((hv.continuous.comp ((continuous_id : Continuous (id : SlabPoint k → SlabPoint k)).add continuous_const)).mul hw.continuous).aestronglyMeasurable
    · have hF10 : F₁ 0 = fun p => v p * w p := by ext p; simp [F₁]
      rw [hF10]
      exact (hv.continuous.mul hw.continuous).integrable_of_hasCompactSupport hv_cs.mul_right
    · have hF1'0 : F₁' 0 = fun p => fderiv ℝ v p d * w p := by ext p; simp [F₁']
      rw [hF1'0]
      exact (hdv_cont.mul hw.continuous).aestronglyMeasurable
    · refine Eventually.of_forall fun p s hs => ?_
      have hs_icc : s ∈ Set.Icc (-1 : ℝ) 1 := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hs; exact ⟨hs.1.le, hs.2.le⟩
      by_cases hp : p ∈ K₁
      · rw [Set.indicator_of_mem hp, Real.norm_eq_abs]; exact hM₁ p hp s hs_icc
      · rw [Set.indicator_of_notMem hp, Real.norm_eq_abs]
        have hnot : p + s • d ∉ K := fun hmem => hp ⟨(p + s • d, s), ⟨hmem, hs_icc⟩, by simp⟩
        have hev : v =ᶠ[𝓝 (p + s • d)] fun _ => (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp hnot
        have hfd0 : fderiv ℝ v (p + s • d) = 0 := by rw [hev.fderiv_eq, fderiv_const_apply]
        simp [F₁', hfd0]
    · exact (integrableOn_const hK₁_cpt.measure_lt_top.ne).integrable_indicator hK₁_cpt.isClosed.measurableSet
    · refine Eventually.of_forall fun p s _ => ?_
      have hline : HasDerivAt (fun r : ℝ => p + r • d) d s := by
        simpa using ((hasDerivAt_id s).smul_const d).const_add p
      have hf : HasFDerivAt v (fderiv ℝ v (p + s • d)) (p + s • d) :=
        (hv.differentiable one_ne_zero (p + s • d)).hasFDerivAt
      exact (hf.comp_hasDerivAt s hline).mul_const (w p)
  have hd2 : HasDerivAt (fun s => ∫ p, F₂ s p) (∫ p, F₂' 0 p) 0 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := K.indicator fun _ => M₂)
      (Metric.ball_mem_nhds (0 : ℝ) one_pos) ?_ ?_ ?_ ?_ ?_ ?_).2
    · exact Eventually.of_forall fun s =>
        (hv.continuous.mul (hw.continuous.comp ((continuous_id : Continuous (id : SlabPoint k → SlabPoint k)).sub continuous_const))).aestronglyMeasurable
    · have hF20 : F₂ 0 = fun p => v p * w p := by ext p; simp [F₂]
      rw [hF20]
      exact (hv.continuous.mul hw.continuous).integrable_of_hasCompactSupport hv_cs.mul_right
    · have hF2'0 : F₂' 0 = fun p => -(v p * fderiv ℝ w p d) := by ext p; simp [F₂']
      rw [hF2'0]
      exact (hv.continuous.mul hdw_cont).neg.aestronglyMeasurable
    · refine Eventually.of_forall fun p s hs => ?_
      have hs_icc : s ∈ Set.Icc (-1 : ℝ) 1 := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hs; exact ⟨hs.1.le, hs.2.le⟩
      by_cases hp : p ∈ K
      · rw [Set.indicator_of_mem hp, Real.norm_eq_abs]; exact hM₂ p hp s hs_icc
      · rw [Set.indicator_of_notMem hp, Real.norm_eq_abs]
        have hv0 : v p = 0 := image_eq_zero_of_notMem_tsupport hp
        simp [F₂', hv0]
    · exact (integrableOn_const hK_cpt.measure_lt_top.ne).integrable_indicator hK_cpt.isClosed.measurableSet
    · refine Eventually.of_forall fun p s _ => ?_
      have hline : HasDerivAt (fun r : ℝ => p - r • d) (-d) s := by
        simpa [sub_eq_add_neg] using (((hasDerivAt_id s).smul_const d).neg).const_add p
      have hf : HasFDerivAt w (fderiv ℝ w (p - s • d)) (p - s • d) :=
        (hw.differentiable one_ne_zero (p - s • d)).hasFDerivAt
      have hc := (hf.comp_hasDerivAt s hline).const_mul (v p)
      simpa [F₂', map_neg, mul_neg] using hc
  have hfun_eq : (fun s => ∫ p, F₁ s p) = (fun s => ∫ p, F₂ s p) := funext heq_int
  rw [hfun_eq] at hd1
  have huniq := hd1.unique hd2
  simpa [F₁', F₂', integral_neg] using huniq

/-- Horizontal Laplacian `Δ_y g(y) = ∑_i ∂_{y_i}² g(y)` on `ℝ^k`. -/
def lapPlane {k : ℕ} (g : Euc k → ℝ) (y : Euc k) : ℝ :=
  ∑ i : Fin k, fderiv ℝ (fun z => fderiv ℝ g z (EuclideanSpace.single i (1 : ℝ))) y
    (EuclideanSpace.single i (1 : ℝ))

private lemma fderiv_comp_fst_apply {k : ℕ} {α : ℝ → ℝ} (hα : ContDiff ℝ (1 : WithTop ℕ∞) α)
    (p v : SlabPoint k) :
    fderiv ℝ (fun q : SlabPoint k => α q.1) p v = v.1 * deriv α p.1 := by
  have ha : HasDerivAt α (deriv α p.1) p.1 := (hα.differentiable one_ne_zero p.1).hasDerivAt
  have hcomp : HasFDerivAt (fun q : SlabPoint k => α q.1)
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv α p.1)).comp
        (ContinuousLinearMap.fst ℝ ℝ (Euc k))) p :=
    ha.hasFDerivAt.comp p (ContinuousLinearMap.fst ℝ ℝ (Euc k)).hasFDerivAt
  rw [hcomp.fderiv]; simp

private lemma fderiv_comp_snd_apply {k : ℕ} {g : Euc k → ℝ} (hg : ContDiff ℝ (1 : WithTop ℕ∞) g)
    (p v : SlabPoint k) :
    fderiv ℝ (fun q : SlabPoint k => g q.2) p v = fderiv ℝ g p.2 v.2 := by
  have hg' : HasFDerivAt g (fderiv ℝ g p.2) p.2 := (hg.differentiable one_ne_zero p.2).hasFDerivAt
  have hcomp : HasFDerivAt (fun q : SlabPoint k => g q.2)
      ((fderiv ℝ g p.2).comp (ContinuousLinearMap.snd ℝ ℝ (Euc k))) p :=
    hg'.comp p (ContinuousLinearMap.snd ℝ ℝ (Euc k)).hasFDerivAt
  rw [hcomp.fderiv]; simp

/-- Exact integration-by-parts formula for `-slabForm E v (α(t) * g(y))` on `SlabTestFn`. -/
theorem neg_slabForm_prod_eq {k : ℕ} {U : Set (SlabPoint k)} (E : ℝ)
    (v : SlabTestFn k U) {α : ℝ → ℝ} (hα : ContDiff ℝ (∞ : WithTop ℕ∞) α)
    {S : Set (Euc k)} (g : TestFnPlane k S) :
    -(slabForm E v.toFun (fun p => α p.1 * g.toFun p.2)) =
      ∫ p : SlabPoint k,
        v.toFun p * (deriv (deriv α) p.1 * g.toFun p.2 +
          α p.1 * (lapPlane g.toFun p.2 + E * g.toFun p.2)) := by
  let η : SlabPoint k → ℝ := fun p => α p.1 * g.toFun p.2
  have hη_cd : ContDiff ℝ (∞ : WithTop ℕ∞) η := (hα.comp contDiff_fst).mul (g.contDiff.comp contDiff_snd)
  have hv_cd1 : ContDiff ℝ (1 : WithTop ℕ∞) v.toFun := v.contDiff.of_le (by simp)
  have hα_cd1 : ContDiff ℝ (1 : WithTop ℕ∞) α := hα.of_le (by simp)
  have hg_cd1 : ContDiff ℝ (1 : WithTop ℕ∞) g.toFun := g.contDiff.of_le (by simp)
  have hα'_cd1 : ContDiff ℝ (1 : WithTop ℕ∞) (deriv α) := by
    have h2 : ContDiff ℝ (2 : WithTop ℕ∞) α := hα.of_le (by simp)
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv] at h2
    exact h2.2.2
  have hpdT_η : pdT η = fun p => deriv α p.1 * g.toFun p.2 := by
    ext p
    have hd1 : DifferentiableAt ℝ (fun q : SlabPoint k => α q.1) p :=
      (hα_cd1.differentiable one_ne_zero p.1).comp p differentiableAt_fst
    have hd2 : DifferentiableAt ℝ (fun q : SlabPoint k => g.toFun q.2) p :=
      (hg_cd1.differentiable one_ne_zero p.2).comp p differentiableAt_snd
    have hmul : fderiv ℝ η p = α p.1 • fderiv ℝ (fun q : SlabPoint k => g.toFun q.2) p +
        g.toFun p.2 • fderiv ℝ (fun q : SlabPoint k => α q.1) p := by
      change fderiv ℝ (fun q : SlabPoint k => α q.1 * g.toFun q.2) p = _
      rw [fderiv_fun_mul hd1 hd2, add_comm]
    simp [pdT, hmul, fderiv_comp_fst_apply hα_cd1, fderiv_comp_snd_apply hg_cd1, mul_comm]
  have hpdY_η : ∀ i : Fin k, pdY i η = fun p => α p.1 * fderiv ℝ g.toFun p.2 (EuclideanSpace.single i 1) := by
    intro i; ext p
    have hd1 : DifferentiableAt ℝ (fun q : SlabPoint k => α q.1) p :=
      (hα_cd1.differentiable one_ne_zero p.1).comp p differentiableAt_fst
    have hd2 : DifferentiableAt ℝ (fun q : SlabPoint k => g.toFun q.2) p :=
      (hg_cd1.differentiable one_ne_zero p.2).comp p differentiableAt_snd
    have hmul : fderiv ℝ η p = α p.1 • fderiv ℝ (fun q : SlabPoint k => g.toFun q.2) p +
        g.toFun p.2 • fderiv ℝ (fun q : SlabPoint k => α q.1) p := by
      change fderiv ℝ (fun q : SlabPoint k => α q.1 * g.toFun q.2) p = _
      rw [fderiv_fun_mul hd1 hd2, add_comm]
    simp [pdY, hmul, fderiv_comp_fst_apply hα_cd1, fderiv_comp_snd_apply hg_cd1]
  have hIBP_T : -(∫ p : SlabPoint k, pdT v.toFun p * pdT η p) =
      ∫ p : SlabPoint k, v.toFun p * (deriv (deriv α) p.1 * g.toFun p.2) := by
    have hw_cd1 : ContDiff ℝ (1 : WithTop ℕ∞) (pdT η) := by
      rw [hpdT_η]; exact (hα'_cd1.comp contDiff_fst).mul (hg_cd1.comp contDiff_snd)
    have h1 := ibp_slabPoint_dir hv_cd1 v.hasCompactSupport hw_cd1 (1, 0)
    have hneg : -(∫ p, pdT v.toFun p * pdT η p) = ∫ p, v.toFun p * fderiv ℝ (pdT η) p (1, 0) := by
      change -(∫ p, fderiv ℝ v.toFun p (1, 0) * pdT η p) = _; linarith
    rw [hneg]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    congr 1; rw [hpdT_η]
    have hd1 : DifferentiableAt ℝ (fun q : SlabPoint k => deriv α q.1) p :=
      (hα'_cd1.differentiable one_ne_zero p.1).comp p differentiableAt_fst
    have hd2 : DifferentiableAt ℝ (fun q : SlabPoint k => g.toFun q.2) p :=
      (hg_cd1.differentiable one_ne_zero p.2).comp p differentiableAt_snd
    have hmul : fderiv ℝ (fun q : SlabPoint k => deriv α q.1 * g.toFun q.2) p =
        deriv α p.1 • fderiv ℝ (fun q : SlabPoint k => g.toFun q.2) p +
        g.toFun p.2 • fderiv ℝ (fun q : SlabPoint k => deriv α q.1) p := by
      rw [fderiv_fun_mul hd1 hd2, add_comm]
    simp [hmul, fderiv_comp_fst_apply hα'_cd1, fderiv_comp_snd_apply hg_cd1, mul_comm]
  have hIBP_Y : ∀ i : Fin k,
      -(∫ p : SlabPoint k, pdY i v.toFun p * pdY i η p) =
      ∫ p : SlabPoint k, v.toFun p *
        (α p.1 * fderiv ℝ (fun z => fderiv ℝ g.toFun z (EuclideanSpace.single i 1)) p.2
          (EuclideanSpace.single i 1)) := by
    intro i
    have hg'_cd1 : ContDiff ℝ (1 : WithTop ℕ∞) (fun z : Euc k => fderiv ℝ g.toFun z (EuclideanSpace.single i 1)) := by
      have hg2 : ContDiff ℝ (2 : WithTop ℕ∞) g.toFun := g.contDiff.of_le (by simp)
      exact (hg2.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const
    have hw_cd1 : ContDiff ℝ (1 : WithTop ℕ∞) (pdY i η) := by
      rw [hpdY_η i]; exact (hα_cd1.comp contDiff_fst).mul (hg'_cd1.comp contDiff_snd)
    have h1 := ibp_slabPoint_dir hv_cd1 v.hasCompactSupport hw_cd1 (0, EuclideanSpace.single i 1)
    have hneg : -(∫ p, pdY i v.toFun p * pdY i η p) =
        ∫ p, v.toFun p * fderiv ℝ (pdY i η) p (0, EuclideanSpace.single i 1) := by
      change -(∫ p, fderiv ℝ v.toFun p (0, EuclideanSpace.single i 1) * pdY i η p) = _; linarith
    rw [hneg]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    congr 1; rw [hpdY_η i]
    have hd1 : DifferentiableAt ℝ (fun q : SlabPoint k => α q.1) p :=
      (hα_cd1.differentiable one_ne_zero p.1).comp p differentiableAt_fst
    have hd2 : DifferentiableAt ℝ (fun q : SlabPoint k => fderiv ℝ g.toFun q.2 (EuclideanSpace.single i 1)) p :=
      (hg'_cd1.differentiable one_ne_zero p.2).comp p differentiableAt_snd
    have hmul : fderiv ℝ (fun q : SlabPoint k => α q.1 * fderiv ℝ g.toFun q.2 (EuclideanSpace.single i 1)) p =
        α p.1 • fderiv ℝ (fun q : SlabPoint k => fderiv ℝ g.toFun q.2 (EuclideanSpace.single i 1)) p +
        fderiv ℝ g.toFun p.2 (EuclideanSpace.single i 1) • fderiv ℝ (fun q : SlabPoint k => α q.1) p := by
      rw [fderiv_fun_mul hd1 hd2, add_comm]
    simp [hmul, fderiv_comp_fst_apply hα_cd1, fderiv_comp_snd_apply hg'_cd1]
  have hI_T : Integrable (fun p => pdT v.toFun p * pdT η p) :=
    (((hv_cd1.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
      (((hη_cd.of_le (by simp)).continuous_fderiv one_ne_zero).clm_apply continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.comp_left (v.hasCompactSupport.fderiv ℝ)
        (g := fun L : SlabPoint k →L[ℝ] ℝ => L (1, 0)) rfl).mul_right
  have hI_Yi : ∀ i : Fin k, Integrable (fun p => pdY i v.toFun p * pdY i η p) := fun i =>
    (((hv_cd1.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
      (((hη_cd.of_le (by simp)).continuous_fderiv one_ne_zero).clm_apply continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.comp_left (v.hasCompactSupport.fderiv ℝ)
        (g := fun L : SlabPoint k →L[ℝ] ℝ => L (0, EuclideanSpace.single i 1)) rfl).mul_right
  have hI_Y : Integrable (fun p => ∑ i : Fin k, pdY i v.toFun p * pdY i η p) :=
    integrable_finset_sum_loc Finset.univ fun i _ => hI_Yi i
  have hI_TY : Integrable (fun p => pdT v.toFun p * pdT η p + ∑ i : Fin k, pdY i v.toFun p * pdY i η p) :=
    hI_T.add hI_Y
  have hI_M : Integrable (fun p => E * (v.toFun p * η p)) :=
    ((v.contDiff.continuous.mul hη_cd.continuous).integrable_of_hasCompactSupport
      v.hasCompactSupport.mul_right).const_mul E
  have hI_R_T : Integrable (fun p => v.toFun p * (deriv (deriv α) p.1 * g.toFun p.2)) :=
    (v.contDiff.continuous.mul (((hα'_cd1.continuous_deriv le_rfl).comp continuous_fst).mul
      (g.contDiff.continuous.comp continuous_snd))).integrable_of_hasCompactSupport
      v.hasCompactSupport.mul_right
  have hI_R_Yi : ∀ i : Fin k, Integrable (fun p => v.toFun p *
      (α p.1 * fderiv ℝ (fun z => fderiv ℝ g.toFun z (EuclideanSpace.single i 1)) p.2 (EuclideanSpace.single i 1))) := by
    intro i
    have hg2 : ContDiff ℝ (2 : WithTop ℕ∞) g.toFun := g.contDiff.of_le (by simp)
    have hf1 : ContDiff ℝ (1 : WithTop ℕ∞) (fun z : Euc k => fderiv ℝ g.toFun z (EuclideanSpace.single i 1)) :=
      (hg2.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const
    have hc2 : Continuous (fun z : Euc k => fderiv ℝ (fun z' => fderiv ℝ g.toFun z' (EuclideanSpace.single i 1)) z
        (EuclideanSpace.single i 1)) := (hf1.continuous_fderiv one_ne_zero).clm_apply continuous_const
    exact (v.contDiff.continuous.mul ((hα.continuous.comp continuous_fst).mul (hc2.comp continuous_snd))).integrable_of_hasCompactSupport
      v.hasCompactSupport.mul_right
  have hI_R_Y : Integrable (fun p => ∑ i : Fin k, v.toFun p *
      (α p.1 * fderiv ℝ (fun z => fderiv ℝ g.toFun z (EuclideanSpace.single i 1)) p.2 (EuclideanSpace.single i 1))) :=
    integrable_finset_sum_loc Finset.univ fun i _ => hI_R_Yi i
  have hI_R_TY : Integrable (fun p => v.toFun p * (deriv (deriv α) p.1 * g.toFun p.2) +
      ∑ i : Fin k, v.toFun p *
        (α p.1 * fderiv ℝ (fun z => fderiv ℝ g.toFun z (EuclideanSpace.single i 1)) p.2 (EuclideanSpace.single i 1))) :=
    hI_R_T.add hI_R_Y
  have hsum_int_Y := integral_finset_sum' Finset.univ fun i _ => hI_Yi i
  have hsum_int_RY := integral_finset_sum' Finset.univ fun i _ => hI_R_Yi i
  unfold slabForm gradInner
  rw [integral_sub hI_TY hI_M, integral_add hI_T hI_Y, hsum_int_Y]
  have hLHS : -((∫ p, pdT v.toFun p * pdT η p) + (∑ i : Fin k, ∫ p, pdY i v.toFun p * pdY i η p) -
      ∫ p, E * (v.toFun p * η p)) =
      -(∫ p, pdT v.toFun p * pdT η p) + (∑ i : Fin k, -(∫ p, pdY i v.toFun p * pdY i η p)) +
      ∫ p, E * (v.toFun p * η p) := by
    rw [Finset.sum_neg_distrib]; ring
  rw [hLHS, hIBP_T]
  simp_rw [hIBP_Y]
  rw [← hsum_int_RY]
  have hRHS : (∫ p, v.toFun p * (deriv (deriv α) p.1 * g.toFun p.2)) +
      (∫ p, ∑ i : Fin k, v.toFun p *
        (α p.1 * fderiv ℝ (fun z => fderiv ℝ g.toFun z (EuclideanSpace.single i 1)) p.2 (EuclideanSpace.single i 1))) +
      (∫ p, E * (v.toFun p * η p)) =
      ∫ p, (v.toFun p * (deriv (deriv α) p.1 * g.toFun p.2) +
        (∑ i : Fin k, v.toFun p *
          (α p.1 * fderiv ℝ (fun z => fderiv ℝ g.toFun z (EuclideanSpace.single i 1)) p.2 (EuclideanSpace.single i 1))) +
        E * (v.toFun p * η p)) := by
    symm
    rw [integral_add hI_R_TY hI_M, integral_add hI_R_T hI_R_Y]
  rw [hRHS]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [lapPlane, η, mul_add, Finset.mul_sum]
  ring

private lemma continuous_lapPlane {k : ℕ} {S : Set (Euc k)} (g : TestFnPlane k S) :
    Continuous (lapPlane g.toFun) := by
  have hg2 : ContDiff ℝ (2 : WithTop ℕ∞) g.toFun := g.contDiff.of_le (by simp)
  have h : ∀ s : Finset (Fin k), Continuous (fun y => ∑ i ∈ s,
      fderiv ℝ (fun z => fderiv ℝ g.toFun z (EuclideanSpace.single i 1)) y (EuclideanSpace.single i 1)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [continuous_const]
    | @insert a s ha ih =>
      have hf1 : ContDiff ℝ (1 : WithTop ℕ∞) (fun z : Euc k => fderiv ℝ g.toFun z (EuclideanSpace.single a 1)) :=
        (hg2.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const
      have hc : Continuous (fun y : Euc k => fderiv ℝ (fun z => fderiv ℝ g.toFun z (EuclideanSpace.single a 1)) y
          (EuclideanSpace.single a 1)) := (hf1.continuous_fderiv one_ne_zero).clm_apply continuous_const
      convert hc.add ih using 1; ext y; simp [Finset.sum_insert ha]
  exact h Finset.univ

private lemma hasCompactSupport_lapPlane {k : ℕ} {S : Set (Euc k)} (g : TestFnPlane k S) :
    HasCompactSupport (lapPlane g.toFun) := by
  have h : ∀ s : Finset (Fin k), HasCompactSupport (fun y : Euc k => ∑ i ∈ s,
      fderiv ℝ (fun z => fderiv ℝ g.toFun z (EuclideanSpace.single i 1)) y (EuclideanSpace.single i 1)) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have h0 : (fun y : Euc k => ∑ i ∈ (∅ : Finset (Fin k)),
          fderiv ℝ (fun z => fderiv ℝ g.toFun z (EuclideanSpace.single i 1)) y (EuclideanSpace.single i 1)) = 0 := by
        ext; simp
      rw [h0]; exact HasCompactSupport.zero
    | @insert a s ha ih =>
      have hcs1 : HasCompactSupport (fun z : Euc k => fderiv ℝ g.toFun z (EuclideanSpace.single a 1)) :=
        HasCompactSupport.comp_left (g.hasCompactSupport.fderiv ℝ)
          (g := fun L : Euc k →L[ℝ] ℝ => L (EuclideanSpace.single a 1)) rfl
      have hcs2 : HasCompactSupport (fun y : Euc k =>
          fderiv ℝ (fun z => fderiv ℝ g.toFun z (EuclideanSpace.single a 1)) y (EuclideanSpace.single a 1)) :=
        HasCompactSupport.comp_left (hcs1.fderiv ℝ)
          (g := fun L : Euc k →L[ℝ] ℝ => L (EuclideanSpace.single a 1)) rfl
      have heq : (fun y : Euc k => ∑ i ∈ insert a s,
          fderiv ℝ (fun z => fderiv ℝ g.toFun z (EuclideanSpace.single i 1)) y (EuclideanSpace.single i 1)) =
          (fun y => fderiv ℝ (fun z => fderiv ℝ g.toFun z (EuclideanSpace.single a 1)) y (EuclideanSpace.single a 1)) +
          (fun y => ∑ i ∈ s, fderiv ℝ (fun z => fderiv ℝ g.toFun z (EuclideanSpace.single i 1)) y (EuclideanSpace.single i 1)) := by
        ext y; simp [Finset.sum_insert ha]
      rw [heq]; exact hcs2.add ih
  exact h Finset.univ

/-- Extension of the IBP formula to ALL `u₀ ∈ H¹₀(G)` (by density of `toH10 v`). -/
theorem energyForm_eq_integral_laplacian {k : ℕ} {E l : ℝ} {O : Set (SlabPoint k)}
    {α : ℝ → ℝ} (hα : ContDiff ℝ (∞ : WithTop ℕ∞) α) (hα_cs : HasCompactSupport α)
    {S : Set (Euc k)} (g : TestFnPlane k S)
    {uₗ : H10Space k l O} (huₗ : IsDirichletCorrection k E l O (fun p => α p.1 * g.toFun p.2) uₗ)
    (u₀ : H10Space k l O) :
    energyForm k E l O uₗ u₀ =
      ∫ p : SlabPoint k, (toL2SlabCLM k l O u₀ : SlabPoint k → ℝ) p *
        (deriv (deriv α) p.1 * g.toFun p.2 + α p.1 * (lapPlane g.toFun p.2 + E * g.toFun p.2)) := by
  let W : SlabPoint k → ℝ := fun p =>
    deriv (deriv α) p.1 * g.toFun p.2 + α p.1 * (lapPlane g.toFun p.2 + E * g.toFun p.2)
  have hW_cont : Continuous W := by
    have hα2 : ContDiff ℝ (2 : WithTop ℕ∞) α := hα.of_le (by simp)
    have hα'' : Continuous (deriv (deriv α)) := by
      rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv] at hα2
      exact hα2.2.2.continuous_deriv le_rfl
    exact ((hα''.comp continuous_fst).mul (g.contDiff.continuous.comp continuous_snd)).add
      ((hα.continuous.comp continuous_fst).mul
        (((continuous_lapPlane g).comp continuous_snd).add (continuous_const.mul (g.contDiff.continuous.comp continuous_snd))))
  have hW_cs : HasCompactSupport W :=
    (hasCompactSupport_prod_mul hα_cs.deriv.deriv g.hasCompactSupport).add
      (hasCompactSupport_prod_mul hα_cs ((hasCompactSupport_lapPlane g).add (g.hasCompactSupport.smul_left (f := fun _ => E))))
  let W_L2 : L2Slab k := MemLp.toLp W (hW_cont.memLp_of_hasCompactSupport hW_cs)
  have hinner_eq : ∀ u : H10Space k l O,
      ⟪W_L2, toL2SlabCLM k l O u⟫ =
        ∫ p : SlabPoint k, (toL2SlabCLM k l O u : SlabPoint k → ℝ) p * W p := fun u => by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (hW_cont.memLp_of_hasCompactSupport hW_cs)] with p hp
    rw [hp, RCLike.inner_apply, conj_trivial]
  rw [← hinner_eq u₀]
  induction u₀ using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_eq (energyForm k E l O uₗ).continuous
      ((innerSL ℝ W_L2).continuous.comp (toL2SlabCLM k l O).continuous)
  | ih v =>
    change energyForm k E l O uₗ (toH10 v) = ⟪W_L2, toL2SlabCLM k l O (toH10 v)⟫
    rw [SobolevSlab.energyForm_symm, huₗ v, neg_slabForm_prod_eq E v hα g, hinner_eq]
    refine integral_congr_ae ?_
    filter_upwards [toL2SlabCLM_toH10 v] with p hp; rw [hp]

/-- **Convex-cutoff limit formula for `endPairing`**:
as `ε → 0⁺`, `∫ u₀(p) * (ε⁻² * etaCutoff''((l - p.1)/ε) * g(p.2)) → endPairing f g`! -/
theorem tendsto_endPairing_etaCutoff {k : ℕ} {E l : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) {O : Set (SlabPoint k)} (hO : IsOpen O)
    (f : TestFnPlane k (sectionAt O 0)) (g : TestFnPlane k (sectionAt O l))
    {η₀ : SlabPoint k → ℝ} {u₀ : H10Space k l O}
    (hη₀ : IsEndLifting k l O 0 f.toFun η₀)
    (hu₀ : IsDirichletCorrection k E l O η₀ u₀) :
    Tendsto
      (fun ε : ℝ =>
        ∫ p : SlabPoint k, (toL2SlabCLM k l O u₀ : SlabPoint k → ℝ) p *
          (ε⁻¹ ^ 2 * deriv (deriv etaCutoff) ((l - p.1) / ε) * g.toFun p.2))
      (𝓝[>] 0) (𝓝 (endPairing hl hE hO f g)) := by
  obtain ⟨δ, hδ_pos, hδ_lt, hδ_sub⟩ := exists_tube_radius hl hO g
  obtain ⟨Mη, hMη_nn, hMη⟩ : ∃ M ≥ 0, ∀ s, |etaCutoff s| ≤ M := by
    obtain ⟨C, hC⟩ := contDiff_etaCutoff.continuous.bounded_above_of_compact_support hasCompactSupport_etaCutoff
    exact ⟨max C 0, le_max_right _ _, fun s => (hC s).trans (le_max_left _ _)⟩
  let H : Euc k → ℝ := fun y => lapPlane g.toFun y + E * g.toFun y
  have hH_cont : Continuous H := (continuous_lapPlane g).add (continuous_const.mul g.contDiff.continuous)
  have hH_cs : HasCompactSupport H := (hasCompactSupport_lapPlane g).add (g.hasCompactSupport.smul_left (f := fun _ => E))
  set CH := Real.sqrt (∫ y : Euc k, H y ^ 2)
  have hbound : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      |(∫ p : SlabPoint k, (toL2SlabCLM k l O u₀ : SlabPoint k → ℝ) p *
          (ε⁻¹ ^ 2 * deriv (deriv etaCutoff) ((l - p.1) / ε) * g.toFun p.2)) -
        endPairing hl hE hO f g| ≤
      ‖toL2SlabCLM k l O u₀‖ * (Mη * Real.sqrt (2 * ε) * CH) := by
    filter_upwards [Ioo_mem_nhdsGT hδ_pos] with ε hε
    have hε_pos : 0 < ε := hε.1
    have hε_lt : ε < δ := hε.2
    let α : ℝ → ℝ := fun t => etaCutoff ((l - t) / ε)
    have hα_cd : ContDiff ℝ (∞ : WithTop ℕ∞) α :=
      contDiff_etaCutoff.comp ((contDiff_const.sub contDiff_id).div_const ε)
    have hα_supp : Function.support α ⊆ Set.Icc (l - ε) (l + ε) := by
      intro t ht; rw [Function.mem_support] at ht; constructor
      · by_contra hlt; push Not at hlt
        exact ht (etaCutoff_eq_zero_of_ge ((one_le_div hε_pos).mpr (by linarith)))
      · by_contra hgt; push Not at hgt
        exact ht (etaCutoff_eq_zero_of_le ((div_le_iff₀ hε_pos).mpr (by linarith)))
    have hα_cs : HasCompactSupport α := HasCompactSupport.of_support_subset_isCompact isCompact_Icc hα_supp
    have hα_tsupp : tsupport α ⊆ Set.Icc (l - ε) (l + ε) := closure_minimal hα_supp isClosed_Icc
    let ηₗ : SlabPoint k → ℝ := fun p => α p.1 * g.toFun p.2
    have hsub_tsupp : tsupport ηₗ ⊆ tsupport α ×ˢ tsupport g.toFun := by
      have h1 : Function.support ηₗ ⊆ Function.support α ×ˢ Function.support g.toFun := by
        intro q hq; rw [Function.mem_support] at hq
        exact ⟨fun h0 => hq (by simp [ηₗ, h0]), fun h0 => hq (by simp [ηₗ, h0])⟩
      exact closure_minimal (h1.trans (Set.prod_mono subset_closure subset_closure))
        ((isClosed_tsupport _).prod (isClosed_tsupport _))
    have hηₗ_lift : IsEndLifting k l O l g.toFun ηₗ := by
      refine ⟨(hα_cd.comp contDiff_fst).mul (g.contDiff.comp contDiff_snd),
        hasCompactSupport_prod_mul hα_cs g.hasCompactSupport, ?_, ?_, ?_, ?_⟩
      · intro p hp
        rcases hsub_tsupp hp with ⟨hp1, hp2⟩
        have ht := hα_tsupp hp1
        exact hδ_sub p.1 (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩) p.2 hp2
      · intro y; simp [ηₗ, α, etaCutoff_zero]
      · intro y
        have hge : 1 ≤ l / ε := (one_le_div hε_pos).mpr (by linarith)
        simp [ηₗ, α, etaCutoff_eq_zero_of_ge hge]
      · intro p hp
        have ht := hα_tsupp (hsub_tsupp hp).1
        rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]
    let uₗ := SobolevTrace.dirichletCorrOf hl hE ⟨ηₗ, hηₗ_lift.1, hηₗ_lift.2.1, hηₗ_lift.2.2.1⟩
    have huₗ : IsDirichletCorrection k E l O ηₗ uₗ :=
      SobolevTrace.dirichletCorrOf_spec hl hE ⟨ηₗ, hηₗ_lift.1, hηₗ_lift.2.1, hηₗ_lift.2.2.1⟩
    rw [endPairing_eq hl hE hO f g hη₀ hηₗ_lift hu₀ huₗ,
      energyForm_eq_integral_laplacian hα_cd hα_cs g huₗ u₀]
    have hα'' : ∀ t : ℝ, deriv (deriv α) t = ε⁻¹ ^ 2 * deriv (deriv etaCutoff) ((l - t) / ε) := by
      intro t
      have hlin : ∀ s, HasDerivAt (fun r : ℝ => (l - r) / ε) (-ε⁻¹) s := fun s => by
        have h1 := ((hasDerivAt_id s).const_sub l).div_const ε
        have hval : -1 / ε = -ε⁻¹ := by rw [neg_div, one_div]
        rw [hval] at h1; exact h1
      have h1 : ∀ s : ℝ, deriv α s = -ε⁻¹ * deriv etaCutoff ((l - s) / ε) := fun s => by
        have hc := ((contDiff_etaCutoff.of_le (by simp)).differentiable one_ne_zero ((l - s) / ε)).hasDerivAt
        have hcomp := hc.comp s (hlin s)
        have hval := hcomp.deriv
        change deriv α s = _
        rw [show α = etaCutoff ∘ (fun r => (l - r) / ε) from rfl, hval]; ring
      rw [show deriv α = fun s => -ε⁻¹ * deriv etaCutoff ((l - s) / ε) from funext h1]
      have hc2 : ContDiff ℝ (2 : WithTop ℕ∞) etaCutoff := contDiff_etaCutoff.of_le (by simp)
      have hc1 : ContDiff ℝ (1 : WithTop ℕ∞) (deriv etaCutoff) := by
        rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv] at hc2; exact hc2.2.2
      have hd := (hc1.differentiable one_ne_zero ((l - t) / ε)).hasDerivAt
      have htot : HasDerivAt (fun s => -ε⁻¹ * deriv etaCutoff ((l - s) / ε))
          (-ε⁻¹ * (deriv (deriv etaCutoff) ((l - t) / ε) * -ε⁻¹)) t :=
        (hd.comp t (hlin t)).const_mul (-ε⁻¹)
      rw [htot.deriv]; ring
    simp_rw [hα'']
    let T1 : SlabPoint k → ℝ := fun p => ε⁻¹ ^ 2 * deriv (deriv etaCutoff) ((l - p.1) / ε) * g.toFun p.2
    let T2 : SlabPoint k → ℝ := fun p => α p.1 * H p.2
    have hT1_cont : Continuous T1 := by
      have hc2 : ContDiff ℝ (2 : WithTop ℕ∞) etaCutoff := contDiff_etaCutoff.of_le (by simp)
      have hc'' : Continuous (deriv (deriv etaCutoff)) := by
        rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv] at hc2
        exact hc2.2.2.continuous_deriv le_rfl
      exact (continuous_const.mul (hc''.comp ((continuous_const.sub continuous_fst).div_const ε))).mul
        (g.contDiff.continuous.comp continuous_snd)
    have hT1_cs : HasCompactSupport T1 := by
      have hcs1 : HasCompactSupport (fun t => ε⁻¹ ^ 2 * deriv (deriv etaCutoff) ((l - t) / ε)) := by
        rw [show (fun t => ε⁻¹ ^ 2 * deriv (deriv etaCutoff) ((l - t) / ε)) = deriv (deriv α) from (funext hα'').symm]
        exact hα_cs.deriv.deriv
      exact hasCompactSupport_prod_mul hcs1 g.hasCompactSupport
    have hT2_cont : Continuous T2 := (hα_cd.continuous.comp continuous_fst).mul (hH_cont.comp continuous_snd)
    have hT2_cs : HasCompactSupport T2 := hasCompactSupport_prod_mul hα_cs hH_cs
    have hT1_memLp : MemLp T1 2 (volume : Measure (SlabPoint k)) := hT1_cont.memLp_of_hasCompactSupport hT1_cs
    have hT2_memLp : MemLp T2 2 (volume : Measure (SlabPoint k)) := hT2_cont.memLp_of_hasCompactSupport hT2_cs
    have hInt1 : Integrable (fun p => (toL2SlabCLM k l O u₀ : SlabPoint k → ℝ) p * T1 p) :=
      (Lp.memLp _).integrable_mul hT1_memLp
    have hInt2 : Integrable (fun p => (toL2SlabCLM k l O u₀ : SlabPoint k → ℝ) p * T2 p) :=
      (Lp.memLp _).integrable_mul hT2_memLp
    have hsplit : (∫ p, (toL2SlabCLM k l O u₀ : SlabPoint k → ℝ) p * (T1 p + T2 p)) =
        (∫ p, (toL2SlabCLM k l O u₀ : SlabPoint k → ℝ) p * T1 p) +
        (∫ p, (toL2SlabCLM k l O u₀ : SlabPoint k → ℝ) p * T2 p) := by
      rw [← integral_add hInt1 hInt2]
      exact integral_congr_ae (Eventually.of_forall fun p => by ring)
    change |(∫ p, (toL2SlabCLM k l O u₀ : SlabPoint k → ℝ) p * T1 p) -
        (∫ p, (toL2SlabCLM k l O u₀ : SlabPoint k → ℝ) p * (T1 p + T2 p))| ≤ _
    rw [hsplit, sub_add_cancel_left, abs_neg]
    let T2_L2 : L2Slab k := hT2_memLp.toLp T2
    have hinner2 : ∫ p, (toL2SlabCLM k l O u₀ : SlabPoint k → ℝ) p * T2 p = ⟪T2_L2, toL2SlabCLM k l O u₀⟫ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp hT2_memLp] with p hp
      rw [hp, RCLike.inner_apply, conj_trivial]
    rw [hinner2]
    have hT2_norm : ‖T2_L2‖ ≤ Mη * Real.sqrt (2 * ε) * CH := by
      have hsq : ‖T2_L2‖ ^ 2 ≤ (Mη * Real.sqrt (2 * ε) * CH) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        have heq : (fun p => ⟪(T2_L2 : SlabPoint k → ℝ) p, (T2_L2 : SlabPoint k → ℝ) p⟫) =ᵐ[volume]
            fun p => α p.1 ^ 2 * H p.2 ^ 2 := by
          filter_upwards [MemLp.coeFn_toLp hT2_memLp] with p hp
          rw [hp, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]; simp [T2, mul_pow]
        rw [integral_congr_ae heq, Measure.volume_eq_prod]
        rw [MeasureTheory.integral_prod_mul (f := fun t => α t ^ 2) (g := fun y => H y ^ 2)]
        have hα_int : ∫ t : ℝ, α t ^ 2 ≤ Mη ^ 2 * (2 * ε) := by
          have hint_α : Integrable (fun t => α t ^ 2) := by
            have h1 : Integrable (fun t => α t * α t) :=
              (hα_cd.continuous.mul hα_cd.continuous).integrable_of_hasCompactSupport hα_cs.mul_right
            exact h1.congr (.of_forall fun t => (sq (α t)).symm)
          have hint_ind : Integrable ((Set.Icc (l - ε) (l + ε)).indicator (fun _ => Mη ^ 2)) :=
            (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
          calc ∫ t : ℝ, α t ^ 2
              ≤ ∫ t : ℝ, (Set.Icc (l - ε) (l + ε)).indicator (fun _ => Mη ^ 2) t := by
                refine integral_mono hint_α hint_ind fun t => ?_
                by_cases ht : t ∈ Set.Icc (l - ε) (l + ε)
                · rw [Set.indicator_of_mem ht, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hMη _) 2
                · rw [Set.indicator_of_notMem ht]
                  have h0 : α t = 0 := by by_contra hne; exact ht (hα_tsupp (subset_tsupport α hne))
                  rw [h0, zero_pow two_ne_zero]
            _ = (volume (Set.Icc (l - ε) (l + ε))).toReal * Mη ^ 2 := by
                rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul, Measure.real]
            _ = Mη ^ 2 * (2 * ε) := by rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
        have hCH_sq : CH ^ 2 = ∫ y : Euc k, H y ^ 2 := Real.sq_sqrt (integral_nonneg fun y => sq_nonneg _)
        have hmul_sq : (Mη * Real.sqrt (2 * ε) * CH) ^ 2 = Mη ^ 2 * (2 * ε) * ∫ y : Euc k, H y ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), hCH_sq]
        rw [hmul_sq]
        exact mul_le_mul_of_nonneg_right hα_int (integral_nonneg fun y => sq_nonneg _)
      have h1 : 0 ≤ ‖T2_L2‖ := norm_nonneg _
      have h2 : 0 ≤ Mη * Real.sqrt (2 * ε) * CH := by positivity
      nlinarith
    calc |⟪T2_L2, toL2SlabCLM k l O u₀⟫|
        ≤ ‖T2_L2‖ * ‖toL2SlabCLM k l O u₀‖ := abs_real_inner_le_norm T2_L2 (toL2SlabCLM k l O u₀)
      _ ≤ (Mη * Real.sqrt (2 * ε) * CH) * ‖toL2SlabCLM k l O u₀‖ :=
          mul_le_mul_of_nonneg_right hT2_norm (norm_nonneg _)
      _ = ‖toL2SlabCLM k l O u₀‖ * (Mη * Real.sqrt (2 * ε) * CH) := mul_comm _ _
  rw [Metric.tendsto_nhds]
  intro η hη
  have hlim0 : Tendsto (fun ε : ℝ => ‖toL2SlabCLM k l O u₀‖ * (Mη * Real.sqrt (2 * ε) * CH))
      (𝓝[>] 0) (𝓝 0) := by
    have hsqrt : Tendsto (fun ε : ℝ => Real.sqrt (2 * ε)) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Continuous (fun ε : ℝ => Real.sqrt (2 * ε)) :=
        Real.continuous_sqrt.comp (continuous_const.mul continuous_id)
      have h2 : Tendsto (fun ε : ℝ => Real.sqrt (2 * ε)) (𝓝 (0 : ℝ)) (𝓝 (Real.sqrt (2 * 0))) :=
        h1.continuousAt.tendsto
      simpa using h2.mono_left nhdsWithin_le_nhds
    simpa using tendsto_const_nhds.mul ((tendsto_const_nhds.mul hsqrt).mul tendsto_const_nhds)
  filter_upwards [hbound, (Metric.tendsto_nhds.mp hlim0) η hη] with ε hε1 hε2
  rw [Real.dist_eq] at hε2 ⊢
  rw [sub_zero, abs_of_nonneg (by positivity)] at hε2
  exact lt_of_le_of_lt hε1 hε2

/-! ## 4. Stampacchia nonnegativity & domain monotonicity -/

private lemma smoothPosPart_comp_testFn {k : ℕ} {l : ℝ} {O : Set (SlabPoint k)}
    {δ : ℝ} (hδ : 0 < δ) {w : SlabPoint k → ℝ}
    (hw_cd : ContDiff ℝ (∞ : WithTop ℕ∞) w) (hw_cs : HasCompactSupport w)
    (hw_supp : ∀ p ∉ slabInterior l O, ∃ U ∈ 𝓝 p, ∀ q ∈ U, w q ≤ 0) :
    ∃ v : SlabTestFn k (slabInterior l O), v.toFun = fun p => smoothPosPart δ (w p) := by
  refine ⟨⟨fun p => smoothPosPart δ (w p), (contDiff_smoothPosPart δ).comp hw_cd, ?_, ?_⟩, rfl⟩
  · refine HasCompactSupport.of_support_subset_isCompact hw_cs ?_
    intro p hp; rw [Function.mem_support] at hp
    by_contra hnot
    exact hp (by simp [image_eq_zero_of_notMem_tsupport hnot, smoothPosPart_eq_zero_of_nonpos hδ le_rfl])
  · intro p hp
    by_contra hnot
    obtain ⟨U, hU, hwU⟩ := hw_supp p hnot
    have hev : (fun q => smoothPosPart δ (w q)) =ᶠ[𝓝 p] 0 := by
      filter_upwards [hU] with q hq; exact smoothPosPart_eq_zero_of_nonpos hδ (hwU q hq)
    exact (notMem_tsupport_iff_eventuallyEq.mpr hev) hp

private lemma slabForm_smoothPosPart_le {k : ℕ} {l : ℝ} {O : Set (SlabPoint k)}
    (E : ℝ) {δ : ℝ} (hδ : 0 < δ) {c_shift : ℝ} (hc : 0 ≤ c_shift)
    {w : SlabPoint k → ℝ} (hw_cd : ContDiff ℝ (∞ : WithTop ℕ∞) w)
    (v : SlabTestFn k (slabInterior l O))
    (hv_eq : v.toFun = fun p => smoothPosPart δ (w p - c_shift))
    (hG_fin : volume (slabInterior l O) < ⊤) :
    slabForm E v.toFun v.toFun - slabForm E v.toFun w ≤
      |E| * (δ + c_shift) * Real.sqrt (volume (slabInterior l O)).toReal * ‖v‖ := by
  have hw1 : ContDiff ℝ (1 : WithTop ℕ∞) w := hw_cd.of_le (by simp)
  have hv_fd : ∀ p : SlabPoint k,
      fderiv ℝ v.toFun p = Real.smoothTransition ((w p - c_shift) / δ) • fderiv ℝ w p := fun p => by
    have h1 := hasDerivAt_smoothPosPart δ (w p - c_shift)
    have h2 : HasFDerivAt (fun q => w q - c_shift) (fderiv ℝ w p) p :=
      ((hw1.differentiable one_ne_zero p).hasFDerivAt).sub_const c_shift
    have hcomp := h1.comp_hasFDerivAt p h2
    rw [hv_eq]
    exact hcomp.fderiv
  have hgrad_le : ∀ p : SlabPoint k, gradInner v.toFun v.toFun p - gradInner v.toFun w p ≤ 0 := fun p => by
    set s := Real.smoothTransition ((w p - c_shift) / δ)
    have hs0 : 0 ≤ s := Real.smoothTransition.nonneg _
    have hs1 : s ≤ 1 := Real.smoothTransition.le_one _
    have hpdT : pdT v.toFun p = s * pdT w p := by rw [pdT, hv_fd p]; simp [pdT, s]
    have hpdY : ∀ i, pdY i v.toFun p = s * pdY i w p := fun i => by rw [pdY, hv_fd p]; simp [pdY, s]
    have heq : gradInner v.toFun v.toFun p - gradInner v.toFun w p = (s ^ 2 - s) * gradInner w w p := by
      simp only [gradInner, hpdT, hpdY]
      have hsum : ∑ i : Fin k, s * pdY i w p * (s * pdY i w p) = s ^ 2 * ∑ i : Fin k, pdY i w p * pdY i w p := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      have hsum2 : ∑ i : Fin k, s * pdY i w p * pdY i w p = s * ∑ i : Fin k, pdY i w p * pdY i w p := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [hsum, hsum2]; ring
    rw [heq]
    have hgnn : 0 ≤ gradInner w w p := add_nonneg (mul_self_nonneg _) (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
    exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith) hgnn
  have hmass_le : ∀ p : SlabPoint k, |v.toFun p * (v.toFun p - w p)| ≤ (δ + c_shift) * v.toFun p := fun p => by
    have hv_nn : 0 ≤ v.toFun p := by rw [hv_eq]; exact smoothPosPart_nonneg hδ _
    by_cases hpos : 0 < w p - c_shift
    · have hle1 : v.toFun p ≤ w p - c_shift := by rw [hv_eq]; exact smoothPosPart_le_self hδ hpos.le
      have hle2 : (w p - c_shift) - v.toFun p ≤ δ := by rw [hv_eq]; exact self_sub_smoothPosPart_le hδ hpos.le
      have habs : |v.toFun p - w p| ≤ δ + c_shift := abs_le.mpr ⟨by linarith, by linarith⟩
      rw [abs_mul, abs_of_nonneg hv_nn]
      exact (mul_le_mul_of_nonneg_left habs hv_nn).trans (le_of_eq (mul_comm _ _))
    · push Not at hpos
      have hv0 : v.toFun p = 0 := by rw [hv_eq]; exact smoothPosPart_eq_zero_of_nonpos hδ hpos
      simp [hv0]
  have hpt : ∀ p : SlabPoint k,
      (gradInner v.toFun v.toFun p - E * (v.toFun p * v.toFun p)) -
      (gradInner v.toFun w p - E * (v.toFun p * w p)) ≤ |E| * (δ + c_shift) * v.toFun p := fun p => by
    have h1 := hgrad_le p
    have h2 : -E * (v.toFun p * (v.toFun p - w p)) ≤ |E| * (δ + c_shift) * v.toFun p := by
      calc -E * (v.toFun p * (v.toFun p - w p))
          ≤ |-E * (v.toFun p * (v.toFun p - w p))| := le_abs_self _
        _ = |E| * |v.toFun p * (v.toFun p - w p)| := by rw [abs_mul, abs_neg]
        _ ≤ |E| * ((δ + c_shift) * v.toFun p) := mul_le_mul_of_nonneg_left (hmass_le p) (abs_nonneg E)
        _ = |E| * (δ + c_shift) * v.toFun p := by ring
    have hring : (gradInner v.toFun v.toFun p - E * (v.toFun p * v.toFun p)) -
        (gradInner v.toFun w p - E * (v.toFun p * w p)) =
        (gradInner v.toFun v.toFun p - gradInner v.toFun w p) + (-E * (v.toFun p * (v.toFun p - w p))) := by ring
    linarith
  have hint_vv := integrable_slabForm_left E v (v.contDiff.of_le (by simp))
  have hint_vw := integrable_slabForm_left E v hw1
  have hint_v : Integrable v.toFun := v.contDiff.continuous.integrable_of_hasCompactSupport v.hasCompactSupport
  have hCS_v : ∫ p : SlabPoint k, v.toFun p ≤ Real.sqrt (volume (slabInterior l O)).toReal * ‖v‖ := by
    have hK_meas : MeasurableSet (tsupport v.toFun) := (isClosed_tsupport _).measurableSet
    have h1_memLp : MemLp ((tsupport v.toFun).indicator (fun _ => (1 : ℝ))) 2 (volume : Measure (SlabPoint k)) :=
      memLp_indicator_const 2 hK_meas.nullMeasurableSet (1 : ℝ) (Or.inr v.hasCompactSupport.measure_lt_top.ne)
    let indL2 : L2Slab k := h1_memLp.toLp _
    let vL2 : L2Slab k := toL2SlabOnTest k l O v
    have hinner_eq : ∫ p : SlabPoint k, v.toFun p = ⟪indL2, vL2⟫ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      have hv_ae : (vL2 : SlabPoint k → ℝ) =ᵐ[volume] v.toFun :=
        MemLp.coeFn_toLp (v.contDiff.continuous.memLp_of_hasCompactSupport v.hasCompactSupport)
      filter_upwards [MemLp.coeFn_toLp h1_memLp, hv_ae] with p hp1 hp2
      rw [hp1, hp2, RCLike.inner_apply, conj_trivial]
      by_cases hmem : p ∈ tsupport v.toFun
      · rw [Set.indicator_of_mem hmem, mul_one]
      · rw [Set.indicator_of_notMem hmem, mul_zero, image_eq_zero_of_notMem_tsupport hmem]
    have hind_norm : ‖indL2‖ ≤ Real.sqrt (volume (slabInterior l O)).toReal := by
      have hsq : ‖indL2‖ ^ 2 ≤ (volume (slabInterior l O)).toReal := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        have heq : (fun p => ⟪(indL2 : SlabPoint k → ℝ) p, (indL2 : SlabPoint k → ℝ) p⟫) =ᵐ[volume]
            (tsupport v.toFun).indicator (fun _ => (1 : ℝ)) := by
          filter_upwards [MemLp.coeFn_toLp h1_memLp] with p hp
          rw [hp, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
          by_cases hmem : p ∈ tsupport v.toFun <;> simp [hmem]
        rw [integral_congr_ae heq, integral_indicator_const _ hK_meas, smul_eq_mul, mul_one, Measure.real]
        exact ENNReal.toReal_mono hG_fin.ne (measure_mono v.tsupport_subset)
      have h2 := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _)] at h2
    have hv_norm : ‖vL2‖ ≤ ‖v‖ := by
      have hle : ‖toL2SlabOnTest k l O‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
      exact ((toL2SlabOnTest k l O).le_opNorm v).trans (by nlinarith [norm_nonneg v])
    rw [hinner_eq]
    calc ⟪indL2, vL2⟫ ≤ |⟪indL2, vL2⟫| := le_abs_self _
      _ ≤ ‖indL2‖ * ‖vL2‖ := abs_real_inner_le_norm indL2 vL2
      _ ≤ Real.sqrt (volume (slabInterior l O)).toReal * ‖v‖ :=
          mul_le_mul hind_norm hv_norm (norm_nonneg _) (Real.sqrt_nonneg _)
  calc slabForm E v.toFun v.toFun - slabForm E v.toFun w
      = ∫ p, ((gradInner v.toFun v.toFun p - E * (v.toFun p * v.toFun p)) -
          (gradInner v.toFun w p - E * (v.toFun p * w p))) := (integral_sub hint_vv hint_vw).symm
    _ ≤ ∫ p, |E| * (δ + c_shift) * v.toFun p := integral_mono (hint_vv.sub hint_vw) (hint_v.const_mul _) hpt
    _ = |E| * (δ + c_shift) * ∫ p, v.toFun p := integral_const_mul _ _
    _ ≤ |E| * (δ + c_shift) * (Real.sqrt (volume (slabInterior l O)).toReal * ‖v‖) :=
        mul_le_mul_of_nonneg_left hCS_v (by positivity)
    _ = |E| * (δ + c_shift) * Real.sqrt (volume (slabInterior l O)).toReal * ‖v‖ := by ring

lemma volume_slabInterior_lt_top {k : ℕ} {l : ℝ} {O : Set (SlabPoint k)}
    (hO : IsBoundedOpenSlab k l O) : volume (slabInterior l O) < ⊤ := by
  have hsub : slabInterior l O ⊆ O ∩ (Set.Icc 0 l ×ˢ (Set.univ : Set (Euc k))) :=
    Set.inter_subset_inter_right O (Set.prod_mono Set.Ioo_subset_Icc_self Subset.rfl)
  exact lt_of_le_of_lt (measure_mono hsub) hO.2.measure_lt_top

/-- Core Stampacchia negative-part norm bound for a single smooth approximant `u ∈ C_c^∞(G)`. -/
private lemma stampacchia_negPart_bound {k : ℕ} {E l : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) {O : Set (SlabPoint k)} (hO : IsBoundedOpenSlab k l O)
    {η₀ : SlabPoint k → ℝ} (hη₀_cd : ContDiff ℝ (∞ : WithTop ℕ∞) η₀)
    (hη₀_cs : HasCompactSupport η₀) (hη₀_nn : ∀ p, 0 ≤ η₀ p)
    {u₀ : H10Space k l O} (hu₀ : IsDirichletCorrection k E l O η₀ u₀)
    {c_coer : ℝ} (hc_pos : 0 < c_coer)
    (hcoer : ∀ u : H10Space k l O, c_coer * ‖u‖ * ‖u‖ ≤ energyForm k E l O u u)
    {δ : ℝ} (hδ : 0 < δ) (u : SlabTestFn k (slabInterior l O)) :
    ∃ v : SlabTestFn k (slabInterior l O),
      v.toFun = (fun p => smoothPosPart δ (-(η₀ p + u.toFun p))) ∧
      c_coer * ‖v‖ ≤ (1 + |E|) * ‖u₀ - toH10 u‖ + |E| * δ * Real.sqrt (volume (slabInterior l O)).toReal := by
  have hG_fin : volume (slabInterior l O) < ⊤ := volume_slabInterior_lt_top hO
  let w : SlabPoint k → ℝ := fun p => -(η₀ p + u.toFun p)
  have hw_cd : ContDiff ℝ (∞ : WithTop ℕ∞) w := (hη₀_cd.add u.contDiff).neg
  have hw_cs : HasCompactSupport w := (hη₀_cs.add u.hasCompactSupport).neg
  have hw_supp : ∀ p ∉ slabInterior l O, ∃ U ∈ 𝓝 p, ∀ q ∈ U, w q ≤ 0 := by
    intro p hp
    refine ⟨{q | u.toFun q = 0}, notMem_tsupport_iff_eventuallyEq.mp (fun h => hp (u.tsupport_subset h)),
      fun q hq => by simp only [w, Set.mem_setOf_eq] at hq ⊢; linarith [hη₀_nn q]⟩
  obtain ⟨v, hv_eq⟩ := smoothPosPart_comp_testFn hδ hw_cd hw_cs hw_supp
  refine ⟨v, hv_eq, ?_⟩
  have hv_eq' : v.toFun = fun p => smoothPosPart δ (w p - 0) := by rw [hv_eq]; ext p; simp [w]
  have hsf := slabForm_smoothPosPart_le E hδ le_rfl hw_cd v hv_eq' hG_fin
  have hsf_eq : slabForm E v.toFun v.toFun - slabForm E v.toFun w =
      energyForm k E l O (toH10 v) (toH10 v) - energyForm k E l O (toH10 v) (u₀ - toH10 u) := by
    rw [SobolevSlab.energyForm_toH10, map_sub, hu₀ v, SobolevSlab.energyForm_toH10]
    have hpt : ∀ p, (gradInner v.toFun w p - E * (v.toFun p * w p)) =
        -((gradInner v.toFun η₀ p - E * (v.toFun p * η₀ p)) +
          (gradInner v.toFun u.toFun p - E * (v.toFun p * u.toFun p))) := by
      intro p
      have h1 := (hη₀_cd.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).differentiable one_ne_zero p
      have h2 := (u.contDiff.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).differentiable one_ne_zero p
      have hfd : fderiv ℝ w p = -(fderiv ℝ η₀ p + fderiv ℝ u.toFun p) := by
        change fderiv ℝ (fun q => -(η₀ q + u.toFun q)) p = _
        rw [fderiv_fun_neg, fderiv_fun_add h1 h2]
      have hT : pdT w p = -(pdT η₀ p + pdT u.toFun p) := by simp [pdT, hfd]
      have hY : ∀ i, pdY i w p = -(pdY i η₀ p + pdY i u.toFun p) := fun i => by simp [pdY, hfd]
      simp only [gradInner, hT, hY, w, mul_neg, mul_add, Finset.sum_neg_distrib, Finset.sum_add_distrib]; ring
    unfold slabForm
    rw [integral_congr_ae (Eventually.of_forall hpt), integral_neg,
      integral_add (integrable_slabForm_left E v (hη₀_cd.of_le (by simp)))
        (integrable_slabForm_left E v (u.contDiff.of_le (by simp)))]
    ring
  have hnorm_v : ‖toH10 v‖ = ‖v‖ := UniformSpace.Completion.norm_coe v
  have hpair_le : energyForm k E l O (toH10 v) (u₀ - toH10 u) ≤ (1 + |E|) * ‖v‖ * ‖u₀ - toH10 u‖ := by
    have h1 := (le_abs_self (energyForm k E l O (toH10 v) (u₀ - toH10 u))).trans
      (abs_energyForm_le (toH10 v) (u₀ - toH10 u))
    rwa [hnorm_v] at h1
  have hco := hcoer (toH10 v)
  rw [hnorm_v] at hco
  rw [add_zero] at hsf
  by_cases hv0 : ‖v‖ = 0
  · rw [hv0, mul_zero]; positivity
  · have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0)
    have hmul : c_coer * ‖v‖ * ‖v‖ ≤ ((1 + |E|) * ‖u₀ - toH10 u‖ +
        |E| * δ * Real.sqrt (volume (slabInterior l O)).toReal) * ‖v‖ := by
      have hring : ((1 + |E|) * ‖u₀ - toH10 u‖ + |E| * δ * Real.sqrt (volume (slabInterior l O)).toReal) * ‖v‖ =
          (1 + |E|) * ‖v‖ * ‖u₀ - toH10 u‖ + |E| * δ * Real.sqrt (volume (slabInterior l O)).toReal * ‖v‖ := by ring
      linarith
    exact le_of_mul_le_mul_right hmul hv_pos

/-- **Stampacchia nonnegativity**: for a nonnegative lifting `η₀ ≥ 0`, the solution
`η₀ + u₀` is nonnegative a.e. on `slabInterior l O`. -/
theorem solution_nonneg_ae {k : ℕ} {E l : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) {O : Set (SlabPoint k)} (hO : IsBoundedOpenSlab k l O)
    {η₀ : SlabPoint k → ℝ} (hη₀_cd : ContDiff ℝ (∞ : WithTop ℕ∞) η₀)
    (hη₀_cs : HasCompactSupport η₀) (hη₀_nn : ∀ p, 0 ≤ η₀ p)
    {u₀ : H10Space k l O} (hu₀ : IsDirichletCorrection k E l O η₀ u₀) :
    ∀ᵐ p ∂(volume : Measure (SlabPoint k)), p ∈ slabInterior l O →
      0 ≤ η₀ p + (toL2SlabCLM k l O u₀ : SlabPoint k → ℝ) p := by
  obtain ⟨c_coer, hc_pos, hcoer⟩ := SobolevSlab.energyForm_isCoercive (k := k) (O := O) hl hE
  have hG_fin : volume (slabInterior l O) < ⊤ := volume_slabInterior_lt_top hO
  have hG_open : IsOpen (slabInterior l O) := hO.1.inter (isOpen_Ioo.prod isOpen_univ)
  let negPart : SlabPoint k → ℝ := fun p =>
    (slabInterior l O).indicator (fun q => max (-(η₀ q + (toL2SlabCLM k l O u₀ : SlabPoint k → ℝ) q)) 0) p
  have hneg_ae_zero : negPart =ᵐ[volume] 0 := by
    have hneg_meas : AEStronglyMeasurable negPart volume :=
      (((hη₀_cd.continuous.aestronglyMeasurable.add (Lp.aestronglyMeasurable _)).neg).sup
        aestronglyMeasurable_const).indicator hG_open.measurableSet
    have hneg_memLp : MemLp negPart 2 (volume : Measure (SlabPoint k)) := by
      have hbound : MemLp (fun q => |η₀ q| + |(toL2SlabCLM k l O u₀ : SlabPoint k → ℝ) q|) 2 volume :=
        (hη₀_cd.continuous.memLp_of_hasCompactSupport hη₀_cs).abs.add (Lp.memLp _).abs
      refine hbound.mono' hneg_meas (Eventually.of_forall fun p => ?_)
      by_cases hp : p ∈ slabInterior l O
      · simp only [negPart, Set.indicator_of_mem hp, Real.norm_eq_abs]
        rw [abs_of_nonneg (le_max_right _ _)]
        exact max_le ((neg_le_abs _).trans (abs_add_le _ _)) (by positivity)
      · simp only [negPart, Set.indicator_of_notMem hp, Real.norm_eq_abs, abs_zero]; positivity
    have hnorm_le : ∀ δ > 0, ‖hneg_memLp.toLp negPart‖ ≤
        (|E| / c_coer + 1) * Real.sqrt (volume (slabInterior l O)).toReal * δ := by
      intro δ hδ
      suffices hε : ∀ ε > 0, ‖hneg_memLp.toLp negPart‖ ≤
          (|E| / c_coer + 1) * Real.sqrt (volume (slabInterior l O)).toReal * δ + ε by
        by_contra hlt; push Not at hlt
        linarith [hε ((‖hneg_memLp.toLp negPart‖ - (|E| / c_coer + 1) * Real.sqrt (volume (slabInterior l O)).toReal * δ) / 2)
          (by linarith)]
      intro ε hε
      have hdense := UniformSpace.Completion.denseRange_coe u₀
      rw [Metric.mem_closure_iff] at hdense
      set M_Q : ℝ := 1 + |E|
      set η := ε / (M_Q / c_coer + 2)
      obtain ⟨_, ⟨u, rfl⟩, hu_dist⟩ := hdense η (by positivity)
      have hu_norm : ‖u₀ - toH10 u‖ < η := by rw [dist_eq_norm] at hu_dist; exact hu_dist
      obtain ⟨v, hv_eq, hv_bd⟩ := stampacchia_negPart_bound hl hE hO hη₀_cd hη₀_cs hη₀_nn hu₀ hc_pos hcoer hδ u
      have hdiff_L2 : ‖toL2SlabCLM k l O u₀ - toL2SlabOnTest k l O u‖ ≤ ‖u₀ - toH10 u‖ := by
        have heq : toL2SlabOnTest k l O u = toL2SlabCLM k l O (toH10 u) := by
          change _ = UniformSpace.Completion.extension (toL2SlabOnTest k l O) (u : H10Space k l O)
          rw [UniformSpace.Completion.extension_coe (toL2SlabOnTest k l O).uniformContinuous]
        rw [heq, ← map_sub]; exact toL2SlabCLM_norm_le _
      let indG_memLp : MemLp ((slabInterior l O).indicator (fun _ => δ)) 2 (volume : Measure (SlabPoint k)) :=
        memLp_indicator_const 2 hG_open.measurableSet.nullMeasurableSet δ (Or.inr hG_fin.ne)
      have hv_ae : (toL2SlabOnTest k l O v : SlabPoint k → ℝ) =ᵐ[volume] v.toFun :=
        MemLp.coeFn_toLp (v.contDiff.continuous.memLp_of_hasCompactSupport v.hasCompactSupport)
      have hu_ae : (toL2SlabOnTest k l O u : SlabPoint k → ℝ) =ᵐ[volume] u.toFun :=
        MemLp.coeFn_toLp (u.contDiff.continuous.memLp_of_hasCompactSupport u.hasCompactSupport)
      have hL2_mono := lp_norm_le_sum3 (hneg_memLp.toLp negPart) (toL2SlabOnTest k l O v) (indG_memLp.toLp _)
        (toL2SlabCLM k l O u₀ - toL2SlabOnTest k l O u) (by
          filter_upwards [MemLp.coeFn_toLp hneg_memLp, hv_ae, MemLp.coeFn_toLp indG_memLp,
            Lp.coeFn_sub (toL2SlabCLM k l O u₀) (toL2SlabOnTest k l O u), hu_ae]
            with p hnp hvp hind hsub hup
          rw [hnp, hvp, hind, hsub, Pi.sub_apply, hup]
          by_cases hp : p ∈ slabInterior l O
          · simp only [negPart, Set.indicator_of_mem hp]
            rw [abs_of_nonneg (le_max_right _ _), abs_of_nonneg hδ.le]
            have hv_nn : 0 ≤ v.toFun p := by rw [hv_eq]; exact smoothPosPart_nonneg hδ _
            rw [abs_of_nonneg hv_nn]; refine max_le ?_ (by positivity)
            set a := -(η₀ p + (toL2SlabCLM k l O u₀ : SlabPoint k → ℝ) p)
            set b := -(η₀ p + u.toFun p)
            have h1 : a ≤ b + |(toL2SlabCLM k l O u₀ : SlabPoint k → ℝ) p - u.toFun p| := by
              have hsub_eq : a - b = -((toL2SlabCLM k l O u₀ : SlabPoint k → ℝ) p - u.toFun p) := by dsimp [a, b]; ring
              have habs : |a - b| = |(toL2SlabCLM k l O u₀ : SlabPoint k → ℝ) p - u.toFun p| := by
                rw [hsub_eq, abs_neg]
              linarith [le_abs_self (a - b)]
            have h2 : b ≤ smoothPosPart δ b + δ := by
              by_cases hb : 0 ≤ b
              · linarith [self_sub_smoothPosPart_le hδ hb]
              · linarith [smoothPosPart_nonneg hδ b]
            rw [hv_eq]; linarith
          · simp only [negPart, Set.indicator_of_notMem hp, abs_zero]; positivity)
      have hv_L2 : ‖toL2SlabOnTest k l O v‖ ≤ ‖v‖ := by
        have h1 : ‖toL2SlabOnTest k l O‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
        exact ((toL2SlabOnTest k l O).le_opNorm v).trans (by nlinarith [norm_nonneg v])
      have hv_norm_le : ‖v‖ ≤ (M_Q / c_coer) * ‖u₀ - toH10 u‖ +
          (|E| / c_coer) * δ * Real.sqrt (volume (slabInterior l O)).toReal := by
        have h1 := (le_div_iff₀' hc_pos).mpr hv_bd
        linarith [show ((M_Q * ‖u₀ - toH10 u‖ + |E| * δ * Real.sqrt (volume (slabInterior l O)).toReal) / c_coer) =
          (M_Q / c_coer) * ‖u₀ - toH10 u‖ + (|E| / c_coer) * δ * Real.sqrt (volume (slabInterior l O)).toReal by ring]
      have hind_norm : ‖indG_memLp.toLp _‖ = δ * Real.sqrt (volume (slabInterior l O)).toReal := by
        have hsq : ‖indG_memLp.toLp _‖ ^ 2 = (δ * Real.sqrt (volume (slabInterior l O)).toReal) ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          have heq : (fun p => ⟪(indG_memLp.toLp _ : SlabPoint k → ℝ) p, (indG_memLp.toLp _ : SlabPoint k → ℝ) p⟫) =ᵐ[volume]
              (slabInterior l O).indicator (fun _ => δ ^ 2) := by
            filter_upwards [MemLp.coeFn_toLp indG_memLp] with p hp
            rw [hp, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
            by_cases hmem : p ∈ slabInterior l O <;> simp [hmem]
          rw [integral_congr_ae heq, integral_indicator_const _ hG_open.measurableSet, smul_eq_mul,
            Measure.real, mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg, mul_comm]
        nlinarith [norm_nonneg (indG_memLp.toLp _), mul_nonneg hδ.le (Real.sqrt_nonneg (volume (slabInterior l O)).toReal)]
      have hη_bound : (M_Q / c_coer + 1) * ‖u₀ - toH10 u‖ ≤ ε := by
        have hden : 0 < M_Q / c_coer + 2 := by dsimp [M_Q]; positivity
        have h1 : (M_Q / c_coer + 1) * ‖u₀ - toH10 u‖ ≤ (M_Q / c_coer + 2) * η :=
          mul_le_mul (by linarith) hu_norm.le (norm_nonneg _) hden.le
        have h2 : (M_Q / c_coer + 2) * η = ε := by dsimp [η]; exact mul_div_cancel₀ ε hden.ne'
        linarith
      have hring_δ : (|E| / c_coer + 1) * Real.sqrt (volume (slabInterior l O)).toReal * δ =
          (|E| / c_coer) * δ * Real.sqrt (volume (slabInterior l O)).toReal +
          δ * Real.sqrt (volume (slabInterior l O)).toReal := by ring
      have hring_u : (M_Q / c_coer + 1) * ‖u₀ - toH10 u‖ = (M_Q / c_coer) * ‖u₀ - toH10 u‖ + ‖u₀ - toH10 u‖ := by ring
      linarith
    have hnorm0 : ‖hneg_memLp.toLp negPart‖ = 0 := by
      by_contra hne
      have hpos : 0 < ‖hneg_memLp.toLp negPart‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
      set K := (|E| / c_coer + 1) * Real.sqrt (volume (slabInterior l O)).toReal + 1
      have hK_pos : 0 < K := by positivity
      have h1 := hnorm_le (‖hneg_memLp.toLp negPart‖ / (2 * K)) (by positivity)
      have h2 : (|E| / c_coer + 1) * Real.sqrt (volume (slabInterior l O)).toReal *
          (‖hneg_memLp.toLp negPart‖ / (2 * K)) ≤ K * (‖hneg_memLp.toLp negPart‖ / (2 * K)) := by
        gcongr; dsimp [K]; linarith
      have h3 : K * (‖hneg_memLp.toLp negPart‖ / (2 * K)) = ‖hneg_memLp.toLp negPart‖ / 2 := by field_simp
      linarith
    have hlp0 : hneg_memLp.toLp negPart = 0 := norm_eq_zero.mp hnorm0
    filter_upwards [MemLp.coeFn_toLp hneg_memLp, Lp.coeFn_zero ℝ 2 (volume : Measure (SlabPoint k))] with p hp h0
    rw [hlp0] at hp; rw [← hp, h0]
  filter_upwards [hneg_ae_zero] with p hp hpG
  simp only [negPart, Set.indicator_of_mem hpG, Pi.zero_apply] at hp
  linarith [le_max_left (-(η₀ p + (toL2SlabCLM k l O u₀ : SlabPoint k → ℝ) p)) 0]

/-- **Nonnegativity of `endPairing`**: for `f ≥ 0` and `g ≥ 0`, `0 ≤ endPairing f g`! -/
theorem endPairing_nonneg {k : ℕ} {E l : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) {O : Set (SlabPoint k)} (hO : IsBoundedOpenSlab k l O)
    (f : TestFnPlane k (sectionAt O 0)) (g : TestFnPlane k (sectionAt O l))
    (hf : ∀ y, 0 ≤ f.toFun y) (hg : ∀ y, 0 ≤ g.toFun y) :
    0 ≤ endPairing hl hE hO.1 f g := by
  obtain ⟨η₀, hη₀, hη₀_nn⟩ := exists_endLifting_nonneg hl hO.1 f hf
  let u₀ := SobolevTrace.dirichletCorrOf hl hE ⟨η₀, hη₀.1, hη₀.2.1, hη₀.2.2.1⟩
  have hu₀ : IsDirichletCorrection k E l O η₀ u₀ :=
    SobolevTrace.dirichletCorrOf_spec hl hE ⟨η₀, hη₀.1, hη₀.2.1, hη₀.2.2.1⟩
  have hlim := tendsto_endPairing_etaCutoff hl hE hO.1 f g hη₀ hu₀
  have hsol_nn := solution_nonneg_ae hl hE hO hη₀.1 hη₀.2.1 hη₀_nn hu₀
  have hzero_out := toL2SlabCLM_zero_outside u₀
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < l / 3 by linarith)] with ε hε
  refine integral_nonneg_of_ae ?_
  filter_upwards [hsol_nn, hzero_out] with p hp_nn hp_out
  by_cases hpG : p ∈ slabInterior l O
  · by_cases hlt : p.1 < l - ε
    · have hge : 1 < (l - p.1) / ε := (one_lt_div hε.1).mpr (by linarith)
      have h0 : deriv (deriv etaCutoff) ((l - p.1) / ε) = 0 := by
        rw [deriv_deriv_etaCutoff_of_pos (by linarith [hge]), etaBump_zero_of_ge _ hge.le, mul_zero]
      simp [h0]
    · push Not at hlt
      have hη0_zero : η₀ p = 0 := by
        by_contra hne
        have hdist := hη₀.2.2.2.2.2 p (subset_tsupport η₀ hne)
        rw [sub_zero, abs_lt] at hdist
        linarith [hε.2]
      have hu0_nn : 0 ≤ (toL2SlabCLM k l O u₀ : SlabPoint k → ℝ) p := by
        have := hp_nn hpG; rwa [hη0_zero, zero_add] at this
      have hpos_arg : 0 < (l - p.1) / ε := div_pos (sub_pos.mpr hpG.2.1.2) hε.1
      exact mul_nonneg hu0_nn (mul_nonneg (mul_nonneg (sq_nonneg _)
        (deriv_deriv_etaCutoff_nonneg_of_pos hpos_arg)) (hg p.2))
  · rw [hp_out hpG, zero_mul]
    exact le_rfl

/-- Core Stampacchia comparison step for a single pair of smooth approximants `u ∈ C_c^∞(G)`, `u' ∈ C_c^∞(G')`. -/
private lemma stampacchia_mono_bound {k : ℕ} {E l : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) {O O' : Set (SlabPoint k)} (hOO' : O ⊆ O')
    (hO : IsBoundedOpenSlab k l O) (hO' : IsBoundedOpenSlab k l O')
    {η₀ : SlabPoint k → ℝ} (hη₀_cd : ContDiff ℝ (∞ : WithTop ℕ∞) η₀)
    (hη₀_cs : HasCompactSupport η₀) (hη₀_supp : tsupport η₀ ⊆ O) (hη₀_nn : ∀ p, 0 ≤ η₀ p)
    {u₀ : H10Space k l O} (hu₀ : IsDirichletCorrection k E l O η₀ u₀)
    {u₀' : H10Space k l O'} (hu₀' : IsDirichletCorrection k E l O' η₀ u₀')
    {c_coer c_coer' : ℝ} (hc_pos : 0 < c_coer) (hc_pos' : 0 < c_coer')
    (hcoer : ∀ u : H10Space k l O, c_coer * ‖u‖ * ‖u‖ ≤ energyForm k E l O u u)
    (hcoer' : ∀ u : H10Space k l O', c_coer' * ‖u‖ * ‖u‖ ≤ energyForm k E l O' u u)
    {δ : ℝ} (hδ : 0 < δ)
    (u : SlabTestFn k (slabInterior l O)) (u' : SlabTestFn k (slabInterior l O')) :
    ∃ (r' : SlabTestFn k (slabInterior l O')) (v : SlabTestFn k (slabInterior l O)),
      r'.toFun = (fun p => smoothPosPart δ (-(η₀ p + u'.toFun p))) ∧
      v.toFun = (fun p => smoothPosPart δ (u.toFun p - (u'.toFun p + r'.toFun p) - 2 * δ)) ∧
      c_coer' * ‖r'‖ ≤ (1 + |E|) * ‖u₀' - toH10 u'‖ + |E| * δ * Real.sqrt (volume (slabInterior l O')).toReal ∧
      c_coer * ‖v‖ ≤ (1 + |E|) * (‖u₀ - toH10 u‖ + ‖u₀' - toH10 u'‖ + ‖r'‖) +
        |E| * (3 * δ) * Real.sqrt (volume (slabInterior l O)).toReal := by
  have hG_fin : volume (slabInterior l O) < ⊤ := volume_slabInterior_lt_top hO
  obtain ⟨r', hr'_eq, hr'_bd⟩ :=
    stampacchia_negPart_bound hl hE hO' hη₀_cd hη₀_cs hη₀_nn hu₀' hc_pos' hcoer' hδ u'
  let u'' : SlabTestFn k (slabInterior l O') := u' + r'
  let w : SlabPoint k → ℝ := fun p => u.toFun p - u''.toFun p - 2 * δ
  have hw_cd : ContDiff ℝ (∞ : WithTop ℕ∞) w := (u.contDiff.sub u''.contDiff).sub contDiff_const
  have hv_supp_sub : ∀ p ∉ slabInterior l O, ∃ U ∈ 𝓝 p, ∀ q ∈ U, w q ≤ 0 := by
    intro p hp
    have hev_u : u.toFun =ᶠ[𝓝 p] 0 := notMem_tsupport_iff_eventuallyEq.mp (fun h => hp (u.tsupport_subset h))
    by_cases hp_in_O : p ∈ O
    · have hp_not_G' : p ∉ slabInterior l O' := fun h => hp ⟨hp_in_O, h.2⟩
      have hev_u'' : u''.toFun =ᶠ[𝓝 p] 0 := notMem_tsupport_iff_eventuallyEq.mp (fun h => hp_not_G' (u''.tsupport_subset h))
      refine ⟨{q | u.toFun q = 0 ∧ u''.toFun q = 0}, hev_u.and hev_u'', fun q hq => ?_⟩
      simp only [w, Set.mem_setOf_eq] at hq ⊢; linarith
    · have hev_η : η₀ =ᶠ[𝓝 p] 0 := notMem_tsupport_iff_eventuallyEq.mp (fun h => hp_in_O (hη₀_supp h))
      refine ⟨{q | u.toFun q = 0 ∧ η₀ q = 0}, hev_u.and hev_η, fun q hq => ?_⟩
      simp only [w, u'', slabTestFn_toFun_add, Pi.add_apply, hr'_eq, Set.mem_setOf_eq] at hq ⊢
      rw [hq.1, hq.2, zero_add]
      have hge : -δ ≤ u'.toFun q + smoothPosPart δ (-u'.toFun q) := by
        by_cases hq' : 0 ≤ u'.toFun q
        · linarith [smoothPosPart_nonneg hδ (-u'.toFun q)]
        · push Not at hq'
          linarith [self_sub_smoothPosPart_le hδ (show 0 ≤ -u'.toFun q by linarith)]
      linarith
  let v_fun : SlabPoint k → ℝ := fun p => smoothPosPart δ (w p)
  have hv_cs : HasCompactSupport v_fun := by
    refine HasCompactSupport.of_support_subset_isCompact (u.hasCompactSupport.union u''.hasCompactSupport) ?_
    intro p hp; rw [Function.mem_support] at hp
    by_contra hnot
    have h1 : u.toFun p = 0 := image_eq_zero_of_notMem_tsupport (fun h => hnot (Or.inl h))
    have h2 : u''.toFun p = 0 := image_eq_zero_of_notMem_tsupport (fun h => hnot (Or.inr h))
    exact hp (smoothPosPart_eq_zero_of_nonpos hδ (by simp only [w, h1, h2]; linarith))
  have hv_tsupp : tsupport v_fun ⊆ slabInterior l O := by
    intro p hp; by_contra hnot
    obtain ⟨U, hU, hwU⟩ := hv_supp_sub p hnot
    exact (notMem_tsupport_iff_eventuallyEq.mpr (by
      filter_upwards [hU] with q hq; exact smoothPosPart_eq_zero_of_nonpos hδ (hwU q hq))) hp
  let v : SlabTestFn k (slabInterior l O) := ⟨v_fun, (contDiff_smoothPosPart δ).comp hw_cd, hv_cs, hv_tsupp⟩
  refine ⟨r', v, hr'_eq, rfl, hr'_bd, ?_⟩
  let w_base : SlabPoint k → ℝ := fun p => u.toFun p - u''.toFun p
  have hsf := slabForm_smoothPosPart_le E hδ (show 0 ≤ 2 * δ by linarith) (u.contDiff.sub u''.contDiff) v rfl hG_fin
  have hv_eq_u0 : energyForm k E l O (toH10 v) u₀ =
      energyForm k E l O' (embedH10CLM hOO' (toH10 v)) u₀' := by
    rw [embedH10CLM_toH10, hu₀ v, hu₀' (embedTestFn hOO' v)]; rfl
  have hwb : slabForm E v.toFun w_base =
      slabForm E v.toFun u.toFun - (slabForm E (embedTestFn hOO' v).toFun u'.toFun +
        slabForm E (embedTestFn hOO' v).toFun r'.toFun) := by
    have hpt : ∀ p, (gradInner v.toFun w_base p - E * (v.toFun p * w_base p)) =
        (gradInner v.toFun u.toFun p - E * (v.toFun p * u.toFun p)) -
        ((gradInner v.toFun u'.toFun p - E * (v.toFun p * u'.toFun p)) +
         (gradInner v.toFun r'.toFun p - E * (v.toFun p * r'.toFun p))) := by
      intro p
      have h1 := (u.contDiff.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).differentiable one_ne_zero p
      have h2 := (u'.contDiff.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).differentiable one_ne_zero p
      have h3 := (r'.contDiff.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).differentiable one_ne_zero p
      have hfd : fderiv ℝ w_base p = fderiv ℝ u.toFun p - (fderiv ℝ u'.toFun p + fderiv ℝ r'.toFun p) := by
        have heq_wb : w_base = fun q => u.toFun q - (u'.toFun q + r'.toFun q) := rfl
        rw [heq_wb, fderiv_fun_sub h1 (h2.fun_add h3), fderiv_fun_add h2 h3]
      have hT : pdT w_base p = pdT u.toFun p - (pdT u'.toFun p + pdT r'.toFun p) := by
        rw [pdT, hfd]; simp [pdT]
      have hY : ∀ i, pdY i w_base p = pdY i u.toFun p - (pdY i u'.toFun p + pdY i r'.toFun p) := fun i => by
        rw [pdY, hfd]; simp [pdY]
      have hgrad_eq : gradInner v.toFun w_base p =
          gradInner v.toFun u.toFun p - (gradInner v.toFun u'.toFun p + gradInner v.toFun r'.toFun p) := by
        simp only [gradInner, hT, hY, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        ring
      rw [hgrad_eq]
      change _ = _
      simp only [w_base, u'', slabTestFn_toFun_add, Pi.add_apply]; ring
    have hI_u := integrable_slabForm_left E v (u.contDiff.of_le (by simp))
    have hI_u' := integrable_slabForm_left E v (u'.contDiff.of_le (by simp))
    have hI_r' := integrable_slabForm_left E v (r'.contDiff.of_le (by simp))
    have hI_ur : Integrable (fun p => (gradInner v.toFun u'.toFun p - E * (v.toFun p * u'.toFun p)) +
        (gradInner v.toFun r'.toFun p - E * (v.toFun p * r'.toFun p))) := hI_u'.add hI_r'
    unfold slabForm
    rw [integral_congr_ae (Eventually.of_forall hpt), integral_sub hI_u hI_ur, integral_add hI_u' hI_r']
    rfl
  have hsf_eq : slabForm E v.toFun v.toFun - slabForm E v.toFun w_base =
      energyForm k E l O (toH10 v) (toH10 v) +
      energyForm k E l O (toH10 v) (u₀ - toH10 u) -
      energyForm k E l O' (embedH10CLM hOO' (toH10 v)) (u₀' - toH10 u') +
      energyForm k E l O' (embedH10CLM hOO' (toH10 v)) (toH10 r') := by
    rw [SobolevSlab.energyForm_toH10, map_sub, map_sub, hv_eq_u0,
      embedH10CLM_toH10, SobolevSlab.energyForm_toH10, SobolevSlab.energyForm_toH10,
      SobolevSlab.energyForm_toH10, hwb]; ring
  have hv_emb_norm : ‖embedTestFn hOO' v‖ = ‖v‖ := by
    have hsq : ‖embedTestFn hOO' v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]; rfl
    nlinarith [norm_nonneg (embedTestFn hOO' v), norm_nonneg v]
  have hnorm_v : ‖toH10 v‖ = ‖v‖ := UniformSpace.Completion.norm_coe v
  have hnorm_v' : ‖toH10 (embedTestFn hOO' v)‖ = ‖v‖ := by
    rw [toH10, UniformSpace.Completion.norm_coe, hv_emb_norm]
  have hnorm_r' : ‖toH10 r'‖ = ‖r'‖ := UniformSpace.Completion.norm_coe r'
  have hb1 : -((1 + |E|) * ‖v‖ * ‖u₀ - toH10 u‖) ≤ energyForm k E l O (toH10 v) (u₀ - toH10 u) := by
    have := neg_le_of_abs_le (abs_energyForm_le (E := E) (toH10 v) (u₀ - toH10 u))
    rwa [hnorm_v] at this
  have hb2 : energyForm k E l O' (embedH10CLM hOO' (toH10 v)) (u₀' - toH10 u') ≤
      (1 + |E|) * ‖v‖ * ‖u₀' - toH10 u'‖ := by
    rw [embedH10CLM_toH10]
    have := le_of_abs_le (abs_energyForm_le (E := E) (toH10 (embedTestFn hOO' v)) (u₀' - toH10 u'))
    rwa [hnorm_v'] at this
  have hb3 : -((1 + |E|) * ‖v‖ * ‖r'‖) ≤ energyForm k E l O' (embedH10CLM hOO' (toH10 v)) (toH10 r') := by
    rw [embedH10CLM_toH10]
    have := neg_le_of_abs_le (abs_energyForm_le (E := E) (toH10 (embedTestFn hOO' v)) (toH10 r'))
    rwa [hnorm_v', hnorm_r'] at this
  have hco := hcoer (toH10 v)
  rw [hnorm_v] at hco
  have h3δ : δ + 2 * δ = 3 * δ := by ring
  rw [h3δ] at hsf
  by_cases hv0 : ‖v‖ = 0
  · rw [hv0, mul_zero]; positivity
  · have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0)
    have hmul : c_coer * ‖v‖ * ‖v‖ ≤ ((1 + |E|) *
        (‖u₀ - toH10 u‖ + ‖u₀' - toH10 u'‖ + ‖r'‖) +
        |E| * (3 * δ) * Real.sqrt (volume (slabInterior l O)).toReal) * ‖v‖ := by
      have hring : ((1 + |E|) *
          (‖u₀ - toH10 u‖ + ‖u₀' - toH10 u'‖ + ‖r'‖) +
          |E| * (3 * δ) * Real.sqrt (volume (slabInterior l O)).toReal) * ‖v‖ =
          (1 + |E|) * ‖v‖ * ‖u₀ - toH10 u‖ +
          (1 + |E|) * ‖v‖ * ‖u₀' - toH10 u'‖ +
          (1 + |E|) * ‖v‖ * ‖r'‖ +
          |E| * (3 * δ) * Real.sqrt (volume (slabInterior l O)).toReal * ‖v‖ := by ring
      linarith
    exact le_of_mul_le_mul_right hmul hv_pos

/-- **Stampacchia domain monotonicity**: for `O ⊆ O'` and nonnegative lifting `η₀ ≥ 0` in `O`,
the Dirichlet corrections satisfy `u₀^O ≤ u₀^{O'}` a.e. on `slabInterior l O`. -/
theorem solution_mono_ae {k : ℕ} {E l : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) {O O' : Set (SlabPoint k)} (hOO' : O ⊆ O')
    (hO : IsBoundedOpenSlab k l O) (hO' : IsBoundedOpenSlab k l O')
    {η₀ : SlabPoint k → ℝ} (hη₀_cd : ContDiff ℝ (∞ : WithTop ℕ∞) η₀)
    (hη₀_cs : HasCompactSupport η₀) (hη₀_supp : tsupport η₀ ⊆ O) (hη₀_nn : ∀ p, 0 ≤ η₀ p)
    {u₀ : H10Space k l O} (hu₀ : IsDirichletCorrection k E l O η₀ u₀)
    {u₀' : H10Space k l O'} (hu₀' : IsDirichletCorrection k E l O' η₀ u₀') :
    ∀ᵐ p ∂(volume : Measure (SlabPoint k)), p ∈ slabInterior l O →
      (toL2SlabCLM k l O u₀ : SlabPoint k → ℝ) p ≤ (toL2SlabCLM k l O' u₀' : SlabPoint k → ℝ) p := by
  obtain ⟨c_coer, hc_pos, hcoer⟩ := SobolevSlab.energyForm_isCoercive (k := k) (O := O) hl hE
  obtain ⟨c_coer', hc_pos', hcoer'⟩ := SobolevSlab.energyForm_isCoercive (k := k) (O := O') hl hE
  have hG_fin : volume (slabInterior l O) < ⊤ := volume_slabInterior_lt_top hO
  have hG_open : IsOpen (slabInterior l O) := hO.1.inter (isOpen_Ioo.prod isOpen_univ)
  let posPart : SlabPoint k → ℝ := fun p =>
    (slabInterior l O).indicator (fun q =>
      max ((toL2SlabCLM k l O u₀ : SlabPoint k → ℝ) q - (toL2SlabCLM k l O' u₀' : SlabPoint k → ℝ) q) 0) p
  have hpos_ae_zero : posPart =ᵐ[volume] 0 := by
    have hpos_meas : AEStronglyMeasurable posPart volume :=
      (((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _)).sup aestronglyMeasurable_const).indicator
        hG_open.measurableSet
    have hpos_memLp : MemLp posPart 2 (volume : Measure (SlabPoint k)) := by
      have hbound : MemLp (fun q =>
          |(toL2SlabCLM k l O u₀ : SlabPoint k → ℝ) q| + |(toL2SlabCLM k l O' u₀' : SlabPoint k → ℝ) q|) 2 volume :=
        (Lp.memLp _).abs.add (Lp.memLp _).abs
      refine hbound.mono' hpos_meas (Eventually.of_forall fun p => ?_)
      by_cases hp : p ∈ slabInterior l O
      · simp only [posPart, Set.indicator_of_mem hp, Real.norm_eq_abs]
        rw [abs_of_nonneg (le_max_right _ _)]
        exact max_le ((le_abs_self _).trans (abs_sub _ _)) (by positivity)
      · simp only [posPart, Set.indicator_of_notMem hp, Real.norm_eq_abs, abs_zero]; positivity
    set MQ : ℝ := 1 + |E|
    set MQ' : ℝ := 1 + |E|
    set Ctot : ℝ := MQ / c_coer * (|E| / c_coer') * Real.sqrt (volume (slabInterior l O')).toReal +
        (3 * |E| / c_coer + 3) * Real.sqrt (volume (slabInterior l O)).toReal +
        (|E| / c_coer') * Real.sqrt (volume (slabInterior l O')).toReal
    have hnorm_le : ∀ δ > 0, ‖hpos_memLp.toLp posPart‖ ≤ Ctot * δ := by
      intro δ hδ
      suffices hε : ∀ ε > 0, ‖hpos_memLp.toLp posPart‖ ≤ Ctot * δ + ε by
        by_contra hlt; push Not at hlt
        linarith [hε ((‖hpos_memLp.toLp posPart‖ - Ctot * δ) / 2) (by linarith)]
      intro ε hε
      set Kη : ℝ := MQ / c_coer * (2 + MQ' / c_coer') + MQ' / c_coer' + 3
      set η := ε / Kη
      have hdense1 := UniformSpace.Completion.denseRange_coe u₀
      have hdense2 := UniformSpace.Completion.denseRange_coe u₀'
      rw [Metric.mem_closure_iff] at hdense1 hdense2
      obtain ⟨_, ⟨u, rfl⟩, hu_dist⟩ := hdense1 η (by positivity)
      obtain ⟨_, ⟨u', rfl⟩, hu'_dist⟩ := hdense2 η (by positivity)
      have hu_norm : ‖u₀ - toH10 u‖ < η := by rw [dist_eq_norm] at hu_dist; exact hu_dist
      have hu'_norm : ‖u₀' - toH10 u'‖ < η := by rw [dist_eq_norm] at hu'_dist; exact hu'_dist
      obtain ⟨r', v, _, hv_eq, hr'_bd, hv_bd⟩ :=
        stampacchia_mono_bound hl hE hOO' hO hO' hη₀_cd hη₀_cs hη₀_supp hη₀_nn hu₀ hu₀'
          hc_pos hc_pos' hcoer hcoer' hδ u u'
      let indG_memLp : MemLp ((slabInterior l O).indicator (fun _ => 3 * δ)) 2 (volume : Measure (SlabPoint k)) :=
        memLp_indicator_const 2 hG_open.measurableSet.nullMeasurableSet (3 * δ) (Or.inr hG_fin.ne)
      let a := toL2SlabOnTest k l O v
      let b := indG_memLp.toLp _
      let c := toL2SlabOnTest k l O' r'
      let d1 := toL2SlabCLM k l O u₀ - toL2SlabOnTest k l O u
      let d2 := toL2SlabCLM k l O' u₀' - toL2SlabOnTest k l O' u'
      have hv_ae : (a : SlabPoint k → ℝ) =ᵐ[volume] v.toFun :=
        MemLp.coeFn_toLp (v.contDiff.continuous.memLp_of_hasCompactSupport v.hasCompactSupport)
      have hr'_ae : (c : SlabPoint k → ℝ) =ᵐ[volume] r'.toFun :=
        MemLp.coeFn_toLp (r'.contDiff.continuous.memLp_of_hasCompactSupport r'.hasCompactSupport)
      have hu_ae : (toL2SlabOnTest k l O u : SlabPoint k → ℝ) =ᵐ[volume] u.toFun :=
        MemLp.coeFn_toLp (u.contDiff.continuous.memLp_of_hasCompactSupport u.hasCompactSupport)
      have hu'_ae : (toL2SlabOnTest k l O' u' : SlabPoint k → ℝ) =ᵐ[volume] u'.toFun :=
        MemLp.coeFn_toLp (u'.contDiff.continuous.memLp_of_hasCompactSupport u'.hasCompactSupport)
      have hL2_mono := lp_norm_le_sum5 (hpos_memLp.toLp posPart) a b c d1 d2 (by
        filter_upwards [MemLp.coeFn_toLp hpos_memLp, hv_ae, MemLp.coeFn_toLp indG_memLp, hr'_ae,
          Lp.coeFn_sub (toL2SlabCLM k l O u₀) (toL2SlabOnTest k l O u),
          Lp.coeFn_sub (toL2SlabCLM k l O' u₀') (toL2SlabOnTest k l O' u'), hu_ae, hu'_ae]
          with p hpp hvp hind hrp hd1 hd2 hup hu'p
        rw [hpp, hvp, hind, hrp, hd1, hd2, Pi.sub_apply, Pi.sub_apply, hup, hu'p]
        by_cases hp : p ∈ slabInterior l O
        · simp only [posPart, Set.indicator_of_mem hp]
          rw [abs_of_nonneg (le_max_right _ _), abs_of_nonneg (by linarith : 0 ≤ 3 * δ)]
          have hv_nn : 0 ≤ v.toFun p := by rw [hv_eq]; exact smoothPosPart_nonneg hδ _
          rw [abs_of_nonneg hv_nn]; refine max_le ?_ (by positivity)
          set s := u.toFun p - (u'.toFun p + r'.toFun p) - 2 * δ
          have hs_le : s ≤ smoothPosPart δ s + δ := by
            by_cases hs : 0 ≤ s
            · linarith [self_sub_smoothPosPart_le hδ hs]
            · linarith [smoothPosPart_nonneg hδ s]
          have h1 := le_abs_self ((toL2SlabCLM k l O u₀ : SlabPoint k → ℝ) p - u.toFun p)
          have h2 := neg_le_abs ((toL2SlabCLM k l O' u₀' : SlabPoint k → ℝ) p - u'.toFun p)
          have h3 := le_abs_self (r'.toFun p)
          rw [hv_eq]; linarith
        · simp only [posPart, Set.indicator_of_notMem hp, abs_zero]; positivity)
      have ha_le : ‖a‖ ≤ ‖v‖ := by
        have h1 : ‖toL2SlabOnTest k l O‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
        exact ((toL2SlabOnTest k l O).le_opNorm v).trans (by nlinarith [norm_nonneg v])
      have hc_le : ‖c‖ ≤ ‖r'‖ := by
        have h1 : ‖toL2SlabOnTest k l O'‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
        exact ((toL2SlabOnTest k l O').le_opNorm r').trans (by nlinarith [norm_nonneg r'])
      have hd1_le : ‖d1‖ ≤ ‖u₀ - toH10 u‖ := by
        have heq : toL2SlabOnTest k l O u = toL2SlabCLM k l O (toH10 u) := by
          change _ = UniformSpace.Completion.extension (toL2SlabOnTest k l O) (u : H10Space k l O)
          rw [UniformSpace.Completion.extension_coe (toL2SlabOnTest k l O).uniformContinuous]
        dsimp [d1]; rw [heq, ← map_sub]; exact toL2SlabCLM_norm_le _
      have hd2_le : ‖d2‖ ≤ ‖u₀' - toH10 u'‖ := by
        have heq : toL2SlabOnTest k l O' u' = toL2SlabCLM k l O' (toH10 u') := by
          change _ = UniformSpace.Completion.extension (toL2SlabOnTest k l O') (u' : H10Space k l O')
          rw [UniformSpace.Completion.extension_coe (toL2SlabOnTest k l O').uniformContinuous]
        dsimp [d2]; rw [heq, ← map_sub]; exact toL2SlabCLM_norm_le _
      have hb_eq : ‖b‖ = 3 * δ * Real.sqrt (volume (slabInterior l O)).toReal := by
        have hsq : ‖b‖ ^ 2 = (3 * δ * Real.sqrt (volume (slabInterior l O)).toReal) ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          have heq : (fun p => ⟪(b : SlabPoint k → ℝ) p, (b : SlabPoint k → ℝ) p⟫) =ᵐ[volume]
              (slabInterior l O).indicator (fun _ => (3 * δ) ^ 2) := by
            filter_upwards [MemLp.coeFn_toLp indG_memLp] with p hp
            rw [hp, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
            by_cases hmem : p ∈ slabInterior l O <;> simp [hmem]
          rw [integral_congr_ae heq, integral_indicator_const _ hG_open.measurableSet, smul_eq_mul,
            Measure.real, mul_pow, mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
          ring
        nlinarith [norm_nonneg b, mul_nonneg (show 0 ≤ 3 * δ by linarith)
          (Real.sqrt_nonneg (volume (slabInterior l O)).toReal)]
      have hr'_le : ‖r'‖ ≤ (MQ' / c_coer') * η + (|E| / c_coer') * δ * Real.sqrt (volume (slabInterior l O')).toReal := by
        have h1 := (le_div_iff₀' hc_pos').mpr hr'_bd
        have h2 : MQ' * ‖u₀' - toH10 u'‖ ≤ MQ' * η :=
          mul_le_mul_of_nonneg_left hu'_norm.le (by positivity)
        have h3 : ((MQ' * η + |E| * δ * Real.sqrt (volume (slabInterior l O')).toReal) / c_coer') =
            (MQ' / c_coer') * η + (|E| / c_coer') * δ * Real.sqrt (volume (slabInterior l O')).toReal := by ring
        have h4 : (MQ' * ‖u₀' - toH10 u'‖ + |E| * δ * Real.sqrt (volume (slabInterior l O')).toReal) / c_coer' ≤
            (MQ' * η + |E| * δ * Real.sqrt (volume (slabInterior l O')).toReal) / c_coer' := by gcongr
        linarith
      have hv_le : ‖v‖ ≤ (MQ / c_coer) * (2 * η) + (MQ / c_coer) * ‖r'‖ +
          (3 * |E| / c_coer) * δ * Real.sqrt (volume (slabInterior l O)).toReal := by
        have h1 := (le_div_iff₀' hc_pos).mpr hv_bd
        have h2 : MQ * (‖u₀ - toH10 u‖ + ‖u₀' - toH10 u'‖ + ‖r'‖) ≤ MQ * (2 * η + ‖r'‖) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have h3 : ((MQ * (2 * η + ‖r'‖) + |E| * (3 * δ) * Real.sqrt (volume (slabInterior l O)).toReal) / c_coer) =
            (MQ / c_coer) * (2 * η) + (MQ / c_coer) * ‖r'‖ +
              (3 * |E| / c_coer) * δ * Real.sqrt (volume (slabInterior l O)).toReal := by ring
        have h4 : (MQ * (‖u₀ - toH10 u‖ + ‖u₀' - toH10 u'‖ + ‖r'‖) +
            |E| * (3 * δ) * Real.sqrt (volume (slabInterior l O)).toReal) / c_coer ≤
            (MQ * (2 * η + ‖r'‖) + |E| * (3 * δ) * Real.sqrt (volume (slabInterior l O)).toReal) / c_coer := by gcongr
        linarith
      have hKη_pos : 0 < Kη := by positivity
      have hη_eq : Kη * η = ε := by dsimp [η]; field_simp
      have hmul : (MQ / c_coer) * ‖r'‖ ≤
          (MQ / c_coer) * ((MQ' / c_coer') * η) +
          (MQ / c_coer) * ((|E| / c_coer') * δ * Real.sqrt (volume (slabInterior l O')).toReal) := by
        have := mul_le_mul_of_nonneg_left hr'_le (by positivity : 0 ≤ MQ / c_coer)
        linarith [mul_add (MQ / c_coer) ((MQ' / c_coer') * η)
          ((|E| / c_coer') * δ * Real.sqrt (volume (slabInterior l O')).toReal)]
      have hring_rhs : Ctot * δ + Kη * η =
          (MQ / c_coer) * ((|E| / c_coer') * δ * Real.sqrt (volume (slabInterior l O')).toReal) +
          (3 * |E| / c_coer) * δ * Real.sqrt (volume (slabInterior l O)).toReal +
          3 * δ * Real.sqrt (volume (slabInterior l O)).toReal +
          (|E| / c_coer') * δ * Real.sqrt (volume (slabInterior l O')).toReal +
          (MQ / c_coer) * (2 * η) +
          (MQ / c_coer) * ((MQ' / c_coer') * η) +
          (MQ' / c_coer') * η + 3 * η := by dsimp [Ctot, Kη]; ring
      have hη_nn : 0 ≤ η := by positivity
      linarith
    have hnorm0 : ‖hpos_memLp.toLp posPart‖ = 0 := by
      by_contra hne
      have hpos : 0 < ‖hpos_memLp.toLp posPart‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
      set K := Ctot + 1
      have hK_pos : 0 < K := by positivity
      have h1 := hnorm_le (‖hpos_memLp.toLp posPart‖ / (2 * K)) (by positivity)
      have h2 : Ctot * (‖hpos_memLp.toLp posPart‖ / (2 * K)) ≤ K * (‖hpos_memLp.toLp posPart‖ / (2 * K)) := by
        gcongr; dsimp [K]; linarith
      have h3 : K * (‖hpos_memLp.toLp posPart‖ / (2 * K)) = ‖hpos_memLp.toLp posPart‖ / 2 := by field_simp
      linarith
    have hlp0 : hpos_memLp.toLp posPart = 0 := norm_eq_zero.mp hnorm0
    filter_upwards [MemLp.coeFn_toLp hpos_memLp, Lp.coeFn_zero ℝ 2 (volume : Measure (SlabPoint k))] with p hp h0
    rw [hlp0] at hp; rw [← hp, h0]
  filter_upwards [hpos_ae_zero] with p hp hpG
  simp only [posPart, Set.indicator_of_mem hpG, Pi.zero_apply] at hp
  linarith [le_max_left ((toL2SlabCLM k l O u₀ : SlabPoint k → ℝ) p - (toL2SlabCLM k l O' u₀' : SlabPoint k → ℝ) p) 0]

/-- **Domain monotonicity of `endPairing`**: for `O ⊆ O'` and nonnegative smooth `f, g`,
`endPairing_O f g ≤ endPairing_{O'} f g`! -/
theorem endPairing_mono {k : ℕ} {E l : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) {O O' : Set (SlabPoint k)} (hOO' : O ⊆ O')
    (hO : IsBoundedOpenSlab k l O) (hO' : IsBoundedOpenSlab k l O')
    (f : TestFnPlane k (sectionAt O 0)) (g : TestFnPlane k (sectionAt O l))
    (hf : ∀ y, 0 ≤ f.toFun y) (hg : ∀ y, 0 ≤ g.toFun y) :
    endPairing hl hE hO.1 f g ≤
      endPairing hl hE hO'.1
        ⟨f.toFun, f.contDiff, f.hasCompactSupport, f.tsupport_subset.trans (fun _ hy => hOO' hy)⟩
        ⟨g.toFun, g.contDiff, g.hasCompactSupport, g.tsupport_subset.trans (fun _ hy => hOO' hy)⟩ := by
  let f' : TestFnPlane k (sectionAt O' 0) :=
    ⟨f.toFun, f.contDiff, f.hasCompactSupport, f.tsupport_subset.trans (fun _ hy => hOO' hy)⟩
  let g' : TestFnPlane k (sectionAt O' l) :=
    ⟨g.toFun, g.contDiff, g.hasCompactSupport, g.tsupport_subset.trans (fun _ hy => hOO' hy)⟩
  obtain ⟨η₀, hη₀, hη₀_nn⟩ := exists_endLifting_nonneg hl hO.1 f hf
  have hη₀' : IsEndLifting k l O' 0 f'.toFun η₀ :=
    ⟨hη₀.1, hη₀.2.1, hη₀.2.2.1.trans hOO', hη₀.2.2.2.1, hη₀.2.2.2.2.1, hη₀.2.2.2.2.2⟩
  let u₀ := SobolevTrace.dirichletCorrOf hl hE ⟨η₀, hη₀.1, hη₀.2.1, hη₀.2.2.1⟩
  let u₀' := SobolevTrace.dirichletCorrOf hl hE ⟨η₀, hη₀'.1, hη₀'.2.1, hη₀'.2.2.1⟩
  have hu₀ : IsDirichletCorrection k E l O η₀ u₀ :=
    SobolevTrace.dirichletCorrOf_spec hl hE ⟨η₀, hη₀.1, hη₀.2.1, hη₀.2.2.1⟩
  have hu₀' : IsDirichletCorrection k E l O' η₀ u₀' :=
    SobolevTrace.dirichletCorrOf_spec hl hE ⟨η₀, hη₀'.1, hη₀'.2.1, hη₀'.2.2.1⟩
  have hlim1 := tendsto_endPairing_etaCutoff hl hE hO.1 f g hη₀ hu₀
  have hlim2 := tendsto_endPairing_etaCutoff hl hE hO'.1 f' g' hη₀' hu₀'
  have hmono := solution_mono_ae hl hE hOO' hO hO' hη₀.1 hη₀.2.1 hη₀.2.2.1 hη₀_nn hu₀ hu₀'
  have hnn' := solution_nonneg_ae hl hE hO' hη₀'.1 hη₀'.2.1 hη₀_nn hu₀'
  have hzero1 := toL2SlabCLM_zero_outside u₀
  have hzero2 := toL2SlabCLM_zero_outside u₀'
  refine le_of_tendsto_of_tendsto hlim1 hlim2 ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < l / 3 by linarith)] with ε hε
  let W : SlabPoint k → ℝ := fun p =>
    ε⁻¹ ^ 2 * deriv (deriv etaCutoff) ((l - p.1) / ε) * g.toFun p.2
  have hW_cont : Continuous W := by
    have hc2 : ContDiff ℝ (2 : WithTop ℕ∞) etaCutoff := contDiff_etaCutoff.of_le (by simp)
    have hc'' : Continuous (deriv (deriv etaCutoff)) := by
      rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv] at hc2
      exact hc2.2.2.continuous_deriv le_rfl
    exact (continuous_const.mul (hc''.comp ((continuous_const.sub continuous_fst).div_const ε))).mul
      (g.contDiff.continuous.comp continuous_snd)
  have hW_cs : HasCompactSupport W := by
    have hcs1 : HasCompactSupport (fun t : ℝ => ε⁻¹ ^ 2 * deriv (deriv etaCutoff) ((l - t) / ε)) := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := l - ε) (b := l + ε)) ?_
      intro t ht; rw [Function.mem_support] at ht; constructor
      · by_contra hlt; push Not at hlt
        have hpos : 0 < (l - t) / ε := div_pos (by linarith [hε.1]) hε.1
        have hge : 1 < (l - t) / ε := (one_lt_div hε.1).mpr (by linarith)
        exact ht (by rw [deriv_deriv_etaCutoff_of_pos hpos, etaBump_zero_of_ge _ hge.le]; simp)
      · by_contra hgt; push Not at hgt
        have hlt_neg : (l - t) / ε < -1 := (div_lt_iff₀ hε.1).mpr (by linarith)
        have hev : etaCutoff =ᶠ[𝓝 ((l - t) / ε)] 0 := by
          filter_upwards [Iio_mem_nhds hlt_neg] with s hs
          exact etaCutoff_eq_zero_of_le hs.le
        have h0 : deriv (deriv etaCutoff) ((l - t) / ε) = 0 := by
          have hev1 : deriv etaCutoff =ᶠ[𝓝 ((l - t) / ε)] fun _ => (0 : ℝ) := by
            filter_upwards [hev.eventuallyEq_nhds] with s hs
            rw [hs.deriv_eq]; exact deriv_const _ _
          rw [hev1.deriv_eq, deriv_const]
        exact ht (by simp [h0])
    exact hasCompactSupport_prod_mul hcs1 g.hasCompactSupport
  have hW_memLp : MemLp W 2 (volume : Measure (SlabPoint k)) := hW_cont.memLp_of_hasCompactSupport hW_cs
  refine integral_mono_ae ((Lp.memLp _).integrable_mul hW_memLp) ((Lp.memLp _).integrable_mul hW_memLp) ?_
  filter_upwards [hmono, hnn', hzero1, hzero2] with p hp_mono hp_nn' hp_z1 hp_z2
  by_cases hpG : p ∈ slabInterior l O
  · have hpos_arg : 0 < (l - p.1) / ε := div_pos (sub_pos.mpr hpG.2.1.2) hε.1
    have hW_nn : 0 ≤ W p := mul_nonneg (mul_nonneg (sq_nonneg _)
      (deriv_deriv_etaCutoff_nonneg_of_pos hpos_arg)) (hg p.2)
    exact mul_le_mul_of_nonneg_right (hp_mono hpG) hW_nn
  · rw [hp_z1 hpG, zero_mul]
    by_cases hpG' : p ∈ slabInterior l O'
    · by_cases hlt : p.1 < l - ε
      · have hge : 1 < (l - p.1) / ε := (one_lt_div hε.1).mpr (by linarith)
        have h0 : deriv (deriv etaCutoff) ((l - p.1) / ε) = 0 := by
          rw [deriv_deriv_etaCutoff_of_pos (by linarith), etaBump_zero_of_ge _ hge.le, mul_zero]
        simp [h0]
      · push Not at hlt
        have hη0_zero : η₀ p = 0 := by
          by_contra hne
          have hdist := hη₀.2.2.2.2.2 p (subset_tsupport η₀ hne)
          rw [sub_zero, abs_lt] at hdist
          linarith [hε.2]
        have hu0'_nn : 0 ≤ (toL2SlabCLM k l O' u₀' : SlabPoint k → ℝ) p := by
          have := hp_nn' hpG'; rwa [hη0_zero, zero_add] at this
        have hpos_arg : 0 < (l - p.1) / ε := div_pos (sub_pos.mpr hpG'.2.1.2) hε.1
        have hW_nn : 0 ≤ W p := mul_nonneg (mul_nonneg (sq_nonneg _)
          (deriv_deriv_etaCutoff_nonneg_of_pos hpos_arg)) (hg p.2)
        exact mul_nonneg hu0'_nn hW_nn
    · rw [hp_z2 hpG', zero_mul]

end SlabTransmission.EndPositivity
end
