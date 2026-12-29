-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SlabTransmission.Defs.Statements
public import SlabTransmission.Proofs.PlanarOrderedBase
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


/-! ### Section 2B. Interior Mesh, P1 Embedding, Exact Triangle Integrals, Quadrature, and Interpolation -/

lemma exists_slab_y_bound {l : ℝ} {O : Set (SlabPoint 1)} (hO : IsBoundedOpenSlab 1 l O) :
    ∃ R : ℝ, 0 < R ∧ ∀ q ∈ O, 0 ≤ q.1 → q.1 ≤ l → |q.2 0| ≤ R := by
  obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall (0 : SlabPoint 1)).mp hO.2
  refine ⟨max C 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun q hq ht0 htl => ?_⟩
  have hmem : q ∈ Metric.closedBall (0 : SlabPoint 1) C := hC ⟨hq, ⟨ht0, htl⟩, trivial⟩
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def] at hmem
  have h1 : ‖q.2‖ ≤ C := (le_max_right _ _).trans hmem
  rw [norm_euc1] at h1
  exact h1.trans (le_max_left _ _)

/-- Finite set of interior mesh vertices `p = (i, j) : ℕ × ℤ` with `1 ≤ i ≤ m - 1` and `nodeStar (l / m) p ⊆ O`. -/
def interiorNodes (l : ℝ) (O : Set (SlabPoint 1)) (hO : IsBoundedOpenSlab 1 l O) (m : ℕ) :
    Finset GridVertex :=
  let R : ℝ := Classical.choose (exists_slab_y_bound hO)
  let J : ℤ := (Nat.ceil (R / (l / (m : ℝ))) : ℤ) + 2
  (Finset.Icc (1 : ℕ) (m - 1) ×ˢ Finset.Icc (-J) J).filter
    (fun p => nodeStar (l / (m : ℝ)) p ⊆ O)

private lemma mem_interiorNodes {l : ℝ} (hl : 0 < l) {m : ℕ} (hm : 3 ≤ m)
    {O : Set (SlabPoint 1)} (hO : IsBoundedOpenSlab 1 l O) (p : GridVertex) :
    p ∈ interiorNodes l O hO m ↔
      1 ≤ p.1 ∧ p.1 ≤ m - 1 ∧ nodeStar (l / (m : ℝ)) p ⊆ O := by
  unfold interiorNodes
  set R : ℝ := Classical.choose (exists_slab_y_bound hO)
  have hR : 0 < R ∧ ∀ q ∈ O, 0 ≤ q.1 → q.1 ≤ l → |q.2 0| ≤ R :=
    Classical.choose_spec (exists_slab_y_bound hO)
  set h : ℝ := l / (m : ℝ)
  have hh : 0 < h := by dsimp [h]; positivity
  set J : ℤ := (Nat.ceil (R / h) : ℤ) + 2
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, _⟩, hsub⟩; exact ⟨h1, h2, hsub⟩
  · rintro ⟨h1, h2, hsub⟩
    refine ⟨⟨⟨h1, h2⟩, ?_⟩, hsub⟩
    let q₀ : SlabPoint 1 := ((p.1 : ℝ) * h, euc1MeasEquiv.symm ((p.2 : ℝ) * h))
    have hq₀_star : q₀ ∈ nodeStar h p := by
      simp [q₀, nodeStar, euc1MeasEquiv_symm_apply, hh.le]
    have hq₀_O : q₀ ∈ O := hsub hq₀_star
    have ht0 : 0 ≤ q₀.1 := by dsimp [q₀]; positivity
    have htl : q₀.1 ≤ l := by
      have hp2_r : (p.1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show p.1 ≤ m by omega)
      have hm_eq : (m : ℝ) * h = l := by dsimp [h]; field_simp [show (m : ℝ) ≠ 0 by positivity]
      dsimp [q₀]; nlinarith
    have hy_bd : |(p.2 : ℝ) * h| ≤ R := by
      have := hR.2 q₀ hq₀_O ht0 htl
      simpa [q₀, euc1MeasEquiv_symm_apply] using this
    rw [abs_mul, abs_of_pos hh] at hy_bd
    have hp2_abs : |(p.2 : ℝ)| ≤ R / h := (le_div_iff₀ hh).mpr hy_bd
    have hceil : R / h ≤ (Nat.ceil (R / h) : ℝ) := Nat.le_ceil _
    have hJ_r : |(p.2 : ℝ)| ≤ (J : ℝ) := by
      have : (Nat.ceil (R / h) : ℝ) ≤ (J : ℝ) := by dsimp [J]; push_cast; linarith
      exact hp2_abs.trans (hceil.trans this)
    have hJ_int : |p.2| ≤ J := by
      have : (|p.2| : ℝ) ≤ (J : ℝ) := by simpa [Int.cast_abs] using hJ_r
      exact_mod_cast this
    exact abs_le.mp hJ_int

private lemma interiorNodes_mono {l : ℝ} (hl : 0 < l) {m : ℕ} (hm : 3 ≤ m)
    {O O' : Set (SlabPoint 1)} (hO : IsBoundedOpenSlab 1 l O) (hO' : IsBoundedOpenSlab 1 l O')
    (hOO' : O ⊆ O') :
    interiorNodes l O hO m ⊆ interiorNodes l O' hO' m := fun p hp => by
  rw [mem_interiorNodes hl hm hO']
  rw [mem_interiorNodes hl hm hO] at hp
  exact ⟨hp.1, hp.2.1, hp.2.2.trans hOO'⟩

private lemma interiorNodes_bounds {l : ℝ} (hl : 0 < l) {m : ℕ} (hm : 3 ≤ m)
    {O : Set (SlabPoint 1)} (hO : IsBoundedOpenSlab 1 l O) :
    ∀ p ∈ interiorNodes l O hO m, 1 ≤ p.1 ∧ p.1 ≤ m - 1 := fun p hp => by
  have := (mem_interiorNodes hl hm hO p).mp hp
  exact ⟨this.1, this.2.1⟩

/-- Piecewise-linear P1 function `∑ p ∈ S, c p * hatNode h p` and its weak derivatives. -/
def p1Val (h : ℝ) (S : Finset GridVertex) (c : GridVertex → ℝ) (q : SlabPoint 1) : ℝ :=
  ∑ p ∈ S, c p * hatNode h p q

def p1Dt (h : ℝ) (S : Finset GridVertex) (c : GridVertex → ℝ) (q : SlabPoint 1) : ℝ :=
  ∑ p ∈ S, c p * hatNodeDt h p q

def p1Dy (h : ℝ) (S : Finset GridVertex) (c : GridVertex → ℝ) (q : SlabPoint 1) : ℝ :=
  ∑ p ∈ S, c p * hatNodeDy h p q

private lemma integrable_mul_of_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf_m : AEStronglyMeasurable f μ) (hg_m : AEStronglyMeasurable g μ)
    (hf : Integrable (fun x => f x ^ 2) μ) (hg : Integrable (fun x => g x ^ 2) μ) :
    Integrable (fun x => f x * g x) μ ∧
    |∫ x, f x * g x ∂μ| ≤ Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  have hint : Integrable (fun x => f x * g x) μ := by
    refine ((hf.add hg).const_mul (1 / 2)).mono' (hf_m.mul hg_m) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    change |f x| * |g x| ≤ 1 / 2 * (f x ^ 2 + g x ^ 2)
    nlinarith [sq_nonneg (|f x| - |g x|), sq_abs (f x), sq_abs (g x)]
  refine ⟨hint, ?_⟩
  set A : ℝ := ∫ x, f x ^ 2 ∂μ
  set B : ℝ := ∫ x, g x ^ 2 ∂μ
  set C : ℝ := ∫ x, f x * g x ∂μ
  have hA : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  have hB : 0 ≤ B := integral_nonneg fun _ => sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A + 2 * t * C + B := by
    intro t
    have h1 : 0 ≤ ∫ x, (t * f x + g x) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    have hexp : (fun x => (t * f x + g x) ^ 2) =
        fun x => (t ^ 2 * f x ^ 2 + 2 * t * (f x * g x)) + g x ^ 2 := by ext x; ring
    have ha : Integrable (fun x => t ^ 2 * f x ^ 2) μ := hf.const_mul (t ^ 2)
    have hb : Integrable (fun x => 2 * t * (f x * g x)) μ := hint.const_mul (2 * t)
    have hab : Integrable (fun x => t ^ 2 * f x ^ 2 + 2 * t * (f x * g x)) μ := ha.add hb
    rw [hexp, integral_add hab hg, integral_add ha hb,
      integral_const_mul, integral_const_mul] at h1
    exact h1
  have hCsq : C ^ 2 ≤ A * B := by
    by_cases hA0 : A = 0
    · rw [hA0, zero_mul]
      by_contra hpos; push Not at hpos
      have hCne : C ≠ 0 := fun h0 => by rw [h0] at hpos; norm_num at hpos
      have := hquad (-(B + 1) / (2 * C))
      rw [hA0] at this
      have halg : (-(B + 1) / (2 * C)) ^ 2 * 0 + 2 * (-(B + 1) / (2 * C)) * C + B = -1 := by
        field_simp [hCne]; ring
      linarith
    · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have := hquad (-C / A)
      have halg : (-C / A) ^ 2 * A + 2 * (-C / A) * C + B = B - C ^ 2 / A := by
        field_simp [hApos.ne']; ring
      rw [halg] at this
      have h1 : C ^ 2 / A ≤ B := by linarith
      rw [mul_comm]; exact (div_le_iff₀ hApos).mp h1
  calc |C| = Real.sqrt (C ^ 2) := (Real.sqrt_sq_eq_abs C).symm
    _ ≤ Real.sqrt (A * B) := Real.sqrt_le_sqrt hCsq
    _ = Real.sqrt A * Real.sqrt B := Real.sqrt_mul hA B

private lemma tendsto_integral_mul_of_L2 {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {fn gn : ℕ → X → ℝ} {f g : X → ℝ}
    (hfn_m : ∀ k, AEStronglyMeasurable (fn k) μ) (hgn_m : ∀ k, AEStronglyMeasurable (gn k) μ)
    (hf_m : AEStronglyMeasurable f μ) (hg_m : AEStronglyMeasurable g μ)
    (hfn2 : ∀ k, Integrable (fun x => fn k x ^ 2) μ)
    (hgn2 : ∀ k, Integrable (fun x => gn k x ^ 2) μ)
    (hf2 : Integrable (fun x => f x ^ 2) μ) (hg2 : Integrable (fun x => g x ^ 2) μ)
    (hlim_f : Tendsto (fun k => ∫ x, (fn k x - f x) ^ 2 ∂μ) atTop (𝓝 0))
    (hlim_g : Tendsto (fun k => ∫ x, (gn k x - g x) ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun k => ∫ x, fn k x * gn k x ∂μ) atTop (𝓝 (∫ x, f x * g x ∂μ)) := by
  have hdiff_bound : ∀ k, |∫ x, fn k x * gn k x ∂μ - ∫ x, f x * g x ∂μ| ≤
      Real.sqrt (∫ x, (fn k x - f x) ^ 2 ∂μ) * Real.sqrt (∫ x, gn k x ^ 2 ∂μ) +
      Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, (gn k x - g x) ^ 2 ∂μ) := by
    intro k
    have hi1 := (integrable_mul_of_sq (hfn_m k) (hgn_m k) (hfn2 k) (hgn2 k)).1
    have hi2 := (integrable_mul_of_sq hf_m hg_m hf2 hg2).1
    have hsub_f := integrable_sub_sq_of_sq (hfn_m k) hf_m (hfn2 k) hf2
    have hsub_g := integrable_sub_sq_of_sq (hgn_m k) hg_m (hgn2 k) hg2
    have hp1 := integrable_mul_of_sq ((hfn_m k).sub hf_m) (hgn_m k) hsub_f (hgn2 k)
    have hp2 := integrable_mul_of_sq hf_m ((hgn_m k).sub hg_m) hf2 hsub_g
    have hp1_int : Integrable (fun x => (fn k x - f x) * gn k x) μ := hp1.1
    have hp2_int : Integrable (fun x => f x * (gn k x - g x)) μ := hp2.1
    have hrew : (∫ x, fn k x * gn k x ∂μ) - (∫ x, f x * g x ∂μ) =
        (∫ x, (fn k x - f x) * gn k x ∂μ) + (∫ x, f x * (gn k x - g x) ∂μ) := by
      rw [← integral_sub hi1 hi2, ← integral_add hp1_int hp2_int]
      congr 1; ext x; ring
    rw [hrew]
    exact (abs_add_le _ _).trans (add_le_add hp1.2 hp2.2)
  have hgn_bd : ∀ k, ∫ x, gn k x ^ 2 ∂μ ≤ 2 * (∫ x, (gn k x - g x) ^ 2 ∂μ) + 2 * (∫ x, g x ^ 2 ∂μ) := by
    intro k
    have hsub_g := integrable_sub_sq_of_sq (hgn_m k) hg_m (hgn2 k) hg2
    have ha : Integrable (fun x => 2 * (gn k x - g x) ^ 2) μ := hsub_g.const_mul 2
    have hb : Integrable (fun x => 2 * g x ^ 2) μ := hg2.const_mul 2
    have hab : Integrable (fun x => 2 * (gn k x - g x) ^ 2 + 2 * g x ^ 2) μ := ha.add hb
    have hmono := integral_mono (hgn2 k) hab fun x => by
      nlinarith [sq_nonneg (gn k x - 2 * g x)]
    rwa [integral_add ha hb, integral_const_mul, integral_const_mul] at hmono
  have hlim_rhs : Tendsto (fun k =>
      Real.sqrt (∫ x, (fn k x - f x) ^ 2 ∂μ) *
        Real.sqrt (2 * (∫ x, (gn k x - g x) ^ 2 ∂μ) + 2 * (∫ x, g x ^ 2 ∂μ)) +
      Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, (gn k x - g x) ^ 2 ∂μ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k => Real.sqrt (∫ x, (fn k x - f x) ^ 2 ∂μ)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (Real.continuous_sqrt.continuousAt.tendsto.comp hlim_f)
    have h2 : Tendsto (fun k => Real.sqrt (∫ x, (gn k x - g x) ^ 2 ∂μ)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (Real.continuous_sqrt.continuousAt.tendsto.comp hlim_g)
    have h3 : Tendsto (fun k => Real.sqrt (2 * (∫ x, (gn k x - g x) ^ 2 ∂μ) + 2 * (∫ x, g x ^ 2 ∂μ)))
        atTop (𝓝 (Real.sqrt (2 * (∫ x, g x ^ 2 ∂μ)))) := by
      have h3' := ((hlim_g.const_mul 2).add (tendsto_const_nhds (x := 2 * ∫ x, g x ^ 2 ∂μ)))
      have h3'' := Real.continuous_sqrt.continuousAt.tendsto.comp h3'
      simpa [Function.comp_def, mul_zero, zero_add] using h3''
    simpa using (h1.mul h3).add (tendsto_const_nhds.mul h2)
  rw [Metric.tendsto_atTop] at hlim_rhs ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hlim_rhs ε hε
  refine ⟨N, fun k hk => ?_⟩
  have h1 := hN k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
  rw [Real.dist_eq]
  exact (hdiff_bound k).trans_lt (lt_of_le_of_lt (add_le_add
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hgn_bd k)) (Real.sqrt_nonneg _)) le_rfl) h1)

private lemma integrable_p1_components {h : ℝ} (hh : 0 < h) (S : Finset GridVertex)
    (c : GridVertex → ℝ) :
    Continuous (p1Val h S c) ∧ Measurable (p1Dt h S c) ∧ Measurable (p1Dy h S c) ∧
    Integrable (fun q => p1Val h S c q ^ 2) ∧
    Integrable (fun q => p1Dt h S c q ^ 2) ∧
    Integrable (fun q => p1Dy h S c q ^ 2) := by
  have hcont : Continuous (p1Val h S c) :=
    continuous_finset_sum' S fun p _ => continuous_const.mul (continuous_hatNode h p)
  have hmdt : Measurable (p1Dt h S c) :=
    Finset.measurable_sum S fun p _ => measurable_const.mul (measurable_hatNodeDt h p)
  have hmdy : Measurable (p1Dy h S c) :=
    Finset.measurable_sum S fun p _ => measurable_const.mul (measurable_hatNodeDy h p)
  -- Helper: (∑ p ∈ S, a p q)^2 ≤ S.card * ∑ p ∈ S, (a p q)^2
  have hcs_sum : ∀ (a : GridVertex → ℝ), (∑ p ∈ S, a p) ^ 2 ≤ (S.card : ℝ) * ∑ p ∈ S, a p ^ 2 := fun a => by
    have := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) a
    simpa using this
  have hterm_val : ∀ p ∈ S, Integrable (fun q => (c p * hatNode h p q) ^ 2) := fun p _ =>
    integrable_sq_of_continuous_cs (continuous_const.mul (continuous_hatNode h p))
      (HasCompactSupport.of_support_subset_isCompact (nodeStar_isCompact hh p) fun q hq => by
        by_contra hns; exact hq (by simp [hatNode_zero_outside hh p hns]))
  have hterm_dt : ∀ p ∈ S, Integrable (fun q => (c p * hatNodeDt h p q) ^ 2) := fun p _ => by
    refine ((integrableOn_const (C := (c p * h⁻¹) ^ 2) (nodeStar_isCompact hh p).measure_lt_top.ne).integrable_indicator
      (nodeStar_isCompact hh p).isClosed.measurableSet).mono'
      ((measurable_const.mul (measurable_hatNodeDt h p)).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun q => ?_)
    by_cases hq : q ∈ nodeStar h p
    · rw [Set.indicator_of_mem hq, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      unfold hatNodeDt; rw [mul_pow, mul_pow, mul_pow]
      have h1 : hat0Dt (q.1 / h - (p.1 : ℝ)) (q.2 0 / h - (p.2 : ℝ)) ^ 2 ≤ 1 := by
        rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hat0Dt_abs_le_one _ _)
      calc c p ^ 2 * (h⁻¹ ^ 2 * hat0Dt (q.1 / h - (p.1 : ℝ)) (q.2 0 / h - (p.2 : ℝ)) ^ 2)
          ≤ c p ^ 2 * (h⁻¹ ^ 2 * 1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)) (sq_nonneg _)
        _ = c p ^ 2 * h⁻¹ ^ 2 := by ring
    · rw [Set.indicator_of_notMem hq, hatNodeDt_zero_outside hh p hq]; simp
  have hterm_dy : ∀ p ∈ S, Integrable (fun q => (c p * hatNodeDy h p q) ^ 2) := fun p _ => by
    refine ((integrableOn_const (C := (c p * h⁻¹) ^ 2) (nodeStar_isCompact hh p).measure_lt_top.ne).integrable_indicator
      (nodeStar_isCompact hh p).isClosed.measurableSet).mono'
      ((measurable_const.mul (measurable_hatNodeDy h p)).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun q => ?_)
    by_cases hq : q ∈ nodeStar h p
    · rw [Set.indicator_of_mem hq, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      unfold hatNodeDy hat0Dy; rw [mul_pow, mul_pow, mul_pow]
      have h1 : hat0Dt (q.2 0 / h - (p.2 : ℝ)) (q.1 / h - (p.1 : ℝ)) ^ 2 ≤ 1 := by
        rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hat0Dt_abs_le_one _ _)
      calc c p ^ 2 * (h⁻¹ ^ 2 * hat0Dt (q.2 0 / h - (p.2 : ℝ)) (q.1 / h - (p.1 : ℝ)) ^ 2)
          ≤ c p ^ 2 * (h⁻¹ ^ 2 * 1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)) (sq_nonneg _)
        _ = c p ^ 2 * h⁻¹ ^ 2 := by ring
    · rw [Set.indicator_of_notMem hq, hatNodeDy_zero_outside hh p hq]; simp
  refine ⟨hcont, hmdt, hmdy, ?_, ?_, ?_⟩
  · refine ((integrable_finset_sum' S hterm_val).const_mul (S.card : ℝ)).mono'
      (hcont.pow 2).aestronglyMeasurable (Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hcs_sum (fun p => c p * hatNode h p q)
  · refine ((integrable_finset_sum' S hterm_dt).const_mul (S.card : ℝ)).mono'
      (hmdt.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hcs_sum (fun p => c p * hatNodeDt h p q)
  · refine ((integrable_finset_sum' S hterm_dy).const_mul (S.card : ℝ)).mono'
      (hmdy.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hcs_sum (fun p => c p * hatNodeDy h p q)

/-- Canonical `H10Space 1 l O` element for an interior mesh node `p ∈ interiorNodes l O hO m`. -/
private def hatH10 {l : ℝ} (hl : 0 < l) {m : ℕ} (hm : 3 ≤ m)
    {O : Set (SlabPoint 1)} (hO : IsBoundedOpenSlab 1 l O)
    (p : GridVertex) (hp : p ∈ interiorNodes l O hO m) : H10Space 1 l O :=
  let hmem := (mem_interiorNodes hl hm hO p).mp hp
  Classical.choose (exists_hatNode_H10 hl hm hO.1 hmem.1 hmem.2.1 hmem.2.2)

private lemma hatH10_spec {l : ℝ} (hl : 0 < l) {m : ℕ} (hm : 3 ≤ m)
    {O : Set (SlabPoint 1)} (hO : IsBoundedOpenSlab 1 l O)
    (p : GridVertex) (hp : p ∈ interiorNodes l O hO m) :
    ∃ seq : ℕ → SlabTestFn 1 (slabInterior l O),
      Tendsto (fun k => toH10 (seq k)) atTop (𝓝 (hatH10 hl hm hO p hp)) ∧
      Tendsto (fun k => ∫ q : SlabPoint 1, ((seq k).toFun q - hatNode (l / (m : ℝ)) p q) ^ 2) atTop (𝓝 0) ∧
      Tendsto (fun k => ∫ q : SlabPoint 1, (pdT (seq k).toFun q - hatNodeDt (l / (m : ℝ)) p q) ^ 2) atTop (𝓝 0) ∧
      Tendsto (fun k => ∫ q : SlabPoint 1, (pdY 0 (seq k).toFun q - hatNodeDy (l / (m : ℝ)) p q) ^ 2) atTop (𝓝 0) :=
  Classical.choose_spec (exists_hatNode_H10 hl hm hO.1
    ((mem_interiorNodes hl hm hO p).mp hp).1
    ((mem_interiorNodes hl hm hO p).mp hp).2.1
    ((mem_interiorNodes hl hm hO p).mp hp).2.2)

/-- P1 finite-element embedding `ℝ^V → H10Space 1 l O`. -/
private def p1Embed {l : ℝ} (hl : 0 < l) {m : ℕ} (hm : 3 ≤ m)
    {O : Set (SlabPoint 1)} (hO : IsBoundedOpenSlab 1 l O)
    (c : GridVertex → ℝ) : H10Space 1 l O :=
  ∑ p ∈ (interiorNodes l O hO m).attach, c p.1 • hatH10 hl hm hO p.1 p.2

private lemma p1Embed_approx {l : ℝ} (hl : 0 < l) {m : ℕ} (hm : 3 ≤ m)
    {O : Set (SlabPoint 1)} (hO : IsBoundedOpenSlab 1 l O)
    (c : GridVertex → ℝ) :
    let h : ℝ := l / (m : ℝ)
    let V := interiorNodes l O hO m
    ∃ seq : ℕ → SlabTestFn 1 (slabInterior l O),
      Tendsto (fun k => toH10 (seq k)) atTop (𝓝 (p1Embed hl hm hO c)) ∧
      Tendsto (fun k => ∫ q : SlabPoint 1, ((seq k).toFun q - p1Val h V c q) ^ 2) atTop (𝓝 0) ∧
      Tendsto (fun k => ∫ q : SlabPoint 1, (pdT (seq k).toFun q - p1Dt h V c q) ^ 2) atTop (𝓝 0) ∧
      Tendsto (fun k => ∫ q : SlabPoint 1, (pdY 0 (seq k).toFun q - p1Dy h V c q) ^ 2) atTop (𝓝 0) := by
  set h : ℝ := l / (m : ℝ)
  have hh : 0 < h := by dsimp [h]; positivity
  set V := interiorNodes l O hO m
  choose seqP hseqP_H10 hseqP_val hseqP_dt hseqP_dy using
    fun p : {p // p ∈ V} => hatH10_spec hl hm hO p.1 p.2
  let seq (k : ℕ) : SlabTestFn 1 (slabInterior l O) := ∑ p ∈ V.attach, c p.1 • seqP p k
  -- Helper: toH10 is linear (preserves finset sums & smul)
  have htoH10_add : ∀ u v : SlabTestFn 1 (slabInterior l O), toH10 (u + v) = toH10 u + toH10 v :=
    fun _ _ => UniformSpace.Completion.coe_add _ _
  have htoH10_smul : ∀ (a : ℝ) (u : SlabTestFn 1 (slabInterior l O)), toH10 (a • u) = a • toH10 u :=
    fun _ _ => UniformSpace.Completion.coe_smul _ _
  have htoH10_sum : ∀ (s : Finset {p // p ∈ V}) (f : {p // p ∈ V} → SlabTestFn 1 (slabInterior l O)),
      toH10 (∑ p ∈ s, f p) = ∑ p ∈ s, toH10 (f p) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp [toH10]
    | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, htoH10_add, ih]
  have hlim_H10 : Tendsto (fun k => toH10 (seq k)) atTop (𝓝 (p1Embed hl hm hO c)) := by
    have heq : (fun k => toH10 (seq k)) = fun k => ∑ p ∈ V.attach, c p.1 • toH10 (seqP p k) := by
      ext k; dsimp [seq]; rw [htoH10_sum]; refine Finset.sum_congr rfl fun p _ => htoH10_smul _ _
    rw [heq]; unfold p1Embed
    have htend : ∀ (s : Finset {p // p ∈ V}),
        Tendsto (fun k => ∑ p ∈ s, c p.1 • toH10 (seqP p k)) atTop
          (𝓝 (∑ p ∈ s, c p.1 • hatH10 hl hm hO p.1 p.2)) := by
      intro s; induction s using Finset.induction_on with
      | empty => simp [tendsto_const_nhds]
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact ((hseqP_H10 a).const_smul (c a.1)).add ih
    exact htend V.attach
  -- Helper: pointwise toFun, pdT, pdY 0 of finite sum of SlabTestFn
  have hfun_sum : ∀ (s : Finset {p // p ∈ V}) (f : {p // p ∈ V} → SlabTestFn 1 (slabInterior l O)) (q : SlabPoint 1),
      (∑ p ∈ s, f p).toFun q = ∑ p ∈ s, (f p).toFun q ∧
      pdT (∑ p ∈ s, f p).toFun q = ∑ p ∈ s, pdT (f p).toFun q ∧
      pdY 0 (∑ p ∈ s, f p).toFun q = ∑ p ∈ s, pdY 0 (f p).toFun q := by
    intro s f q
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨by simp, ?_, ?_⟩
      · change fderiv ℝ (0 : SlabPoint 1 → ℝ) q (1, 0) = 0; simp
      · change fderiv ℝ (0 : SlabPoint 1 → ℝ) q (0, EuclideanSpace.single 0 1) = 0; simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
      have hda : DifferentiableAt ℝ (f a).toFun q :=
        ((f a).contDiff.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).differentiable one_ne_zero q
      have hds : DifferentiableAt ℝ (∑ p ∈ s, f p).toFun q :=
        (((∑ p ∈ s, f p).contDiff).of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).differentiable one_ne_zero q
      refine ⟨by simp [ih.1], ?_, ?_⟩
      · change fderiv ℝ ((f a).toFun + (∑ p ∈ s, f p).toFun) q (1, 0) = _
        rw [fderiv_add hda hds]; exact congrArg (pdT (f a).toFun q + ·) ih.2.1
      · change fderiv ℝ ((f a).toFun + (∑ p ∈ s, f p).toFun) q (0, EuclideanSpace.single 0 1) = _
        rw [fderiv_add hda hds]; exact congrArg (pdY 0 (f a).toFun q + ·) ih.2.2
  have hsmul_derivs : ∀ (a : ℝ) (u : SlabTestFn 1 (slabInterior l O)) (q : SlabPoint 1),
      (a • u).toFun q = a * u.toFun q ∧
      pdT (a • u).toFun q = a * pdT u.toFun q ∧
      pdY 0 (a • u).toFun q = a * pdY 0 u.toFun q := fun a u q => by
    have hdu : DifferentiableAt ℝ u.toFun q :=
      (u.contDiff.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).differentiable one_ne_zero q
    refine ⟨rfl, ?_, ?_⟩
    · change fderiv ℝ (a • u.toFun) q (1, 0) = _; rw [fderiv_const_smul hdu]; rfl
    · change fderiv ℝ (a • u.toFun) q (0, EuclideanSpace.single 0 1) = _; rw [fderiv_const_smul hdu]; rfl
  -- Generic L² squeeze for a finite sum of converging terms!
  have hL2_sum : ∀ (A : {p // p ∈ V} → ℕ → SlabPoint 1 → ℝ) (B : {p // p ∈ V} → SlabPoint 1 → ℝ),
      (∀ p k, AEStronglyMeasurable (A p k) volume) → (∀ p, AEStronglyMeasurable (B p) volume) →
      (∀ p k, Integrable (fun q => (A p k q) ^ 2)) → (∀ p, Integrable (fun q => (B p q) ^ 2)) →
      (∀ p, Tendsto (fun k => ∫ q, (A p k q - B p q) ^ 2) atTop (𝓝 0)) →
      Tendsto (fun k => ∫ q, ((∑ p ∈ V.attach, c p.1 * A p k q) - ∑ p ∈ V.attach, c p.1 * B p q) ^ 2)
        atTop (𝓝 0) := by
    intro A B hAm hBm hA2 hB2 hlim
    have hterm_int : ∀ p k, Integrable (fun q => (c p.1 * (A p k q - B p q)) ^ 2) := fun p k => by
      have h1 := integrable_sub_sq_of_sq (hAm p k) (hBm p) (hA2 p k) (hB2 p)
      simpa [mul_pow] using h1.const_mul (c p.1 ^ 2)
    have hlim_rhs : Tendsto (fun k => (V.attach.card : ℝ) *
        ∑ p ∈ V.attach, c p.1 ^ 2 * ∫ q, (A p k q - B p q) ^ 2) atTop (𝓝 0) := by
      have hs : Tendsto (fun k => ∑ p ∈ V.attach, c p.1 ^ 2 * ∫ q, (A p k q - B p q) ^ 2) atTop (𝓝 0) := by
        simpa using tendsto_finset_sum' V.attach fun p _ => (hlim p).const_mul (c p.1 ^ 2)
      simpa using hs.const_mul (V.attach.card : ℝ)
    refine squeeze_zero (fun k => integral_nonneg fun _ => sq_nonneg _) (fun k => ?_) hlim_rhs
    have hpt : ∀ q, ((∑ p ∈ V.attach, c p.1 * A p k q) - ∑ p ∈ V.attach, c p.1 * B p q) ^ 2 ≤
        (V.attach.card : ℝ) * ∑ p ∈ V.attach, (c p.1 * (A p k q - B p q)) ^ 2 := fun q => by
      have hsub : (∑ p ∈ V.attach, c p.1 * A p k q) - ∑ p ∈ V.attach, c p.1 * B p q =
          ∑ p ∈ V.attach, c p.1 * (A p k q - B p q) := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun p _ => by ring
      rw [hsub]
      simpa using Finset.sum_mul_sq_le_sq_mul_sq V.attach (fun _ => (1 : ℝ)) (fun p => c p.1 * (A p k q - B p q))
    have hmeas_lhs : AEStronglyMeasurable (fun q =>
        ((∑ p ∈ V.attach, c p.1 * A p k q) - ∑ p ∈ V.attach, c p.1 * B p q) ^ 2) volume := by
      have h1 : AEStronglyMeasurable (fun q => ∑ p ∈ V.attach, c p.1 * A p k q) volume :=
        Finset.aestronglyMeasurable_fun_sum V.attach fun p _ => aestronglyMeasurable_const.mul (hAm p k)
      have h2 : AEStronglyMeasurable (fun q => ∑ p ∈ V.attach, c p.1 * B p q) volume :=
        Finset.aestronglyMeasurable_fun_sum V.attach fun p _ => aestronglyMeasurable_const.mul (hBm p)
      exact (h1.sub h2).pow 2
    have hrhs_int : Integrable (fun q => (V.attach.card : ℝ) * ∑ p ∈ V.attach, (c p.1 * (A p k q - B p q)) ^ 2) :=
      (integrable_finset_sum' V.attach fun p _ => hterm_int p k).const_mul _
    have hlhs_int : Integrable (fun q =>
        ((∑ p ∈ V.attach, c p.1 * A p k q) - ∑ p ∈ V.attach, c p.1 * B p q) ^ 2) :=
      hrhs_int.mono' hmeas_lhs (Eventually.of_forall fun q => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt q)
    calc ∫ q, ((∑ p ∈ V.attach, c p.1 * A p k q) - ∑ p ∈ V.attach, c p.1 * B p q) ^ 2
        ≤ ∫ q, (V.attach.card : ℝ) * ∑ p ∈ V.attach, (c p.1 * (A p k q - B p q)) ^ 2 :=
          integral_mono hlhs_int hrhs_int hpt
      _ = (V.attach.card : ℝ) * ∑ p ∈ V.attach, c p.1 ^ 2 * ∫ q, (A p k q - B p q) ^ 2 := by
          rw [integral_const_mul, integral_finset_sum' V.attach fun p _ => hterm_int p k]
          congr 1; refine Finset.sum_congr rfl fun p _ => ?_
          simp_rw [mul_pow, integral_const_mul]
  -- Apply hL2_sum to value, pdT, pdY 0!
  have hrew_val : ∀ k q, (seq k).toFun q = ∑ p ∈ V.attach, c p.1 * (seqP p k).toFun q := fun k q => by
    rw [(hfun_sum V.attach (fun p => c p.1 • seqP p k) q).1]
    exact Finset.sum_congr rfl fun p _ => (hsmul_derivs _ _ _).1
  have hrew_dt : ∀ k q, pdT (seq k).toFun q = ∑ p ∈ V.attach, c p.1 * pdT (seqP p k).toFun q := fun k q => by
    rw [(hfun_sum V.attach (fun p => c p.1 • seqP p k) q).2.1]
    exact Finset.sum_congr rfl fun p _ => (hsmul_derivs _ _ _).2.1
  have hrew_dy : ∀ k q, pdY 0 (seq k).toFun q = ∑ p ∈ V.attach, c p.1 * pdY 0 (seqP p k).toFun q := fun k q => by
    rw [(hfun_sum V.attach (fun p => c p.1 • seqP p k) q).2.2]
    exact Finset.sum_congr rfl fun p _ => (hsmul_derivs _ _ _).2.2
  have hp1_attach_val : ∀ q, p1Val h V c q = ∑ p ∈ V.attach, c p.1 * hatNode h p.1 q := fun q =>
    (Finset.sum_attach V (fun p => c p * hatNode h p q)).symm
  have hp1_attach_dt : ∀ q, p1Dt h V c q = ∑ p ∈ V.attach, c p.1 * hatNodeDt h p.1 q := fun q =>
    (Finset.sum_attach V (fun p => c p * hatNodeDt h p q)).symm
  have hp1_attach_dy : ∀ q, p1Dy h V c q = ∑ p ∈ V.attach, c p.1 * hatNodeDy h p.1 q := fun q =>
    (Finset.sum_attach V (fun p => c p * hatNodeDy h p q)).symm
  refine ⟨seq, hlim_H10, ?_, ?_, ?_⟩
  · simp_rw [hrew_val, hp1_attach_val]
    exact hL2_sum (fun p k => (seqP p k).toFun) (fun p => hatNode h p.1)
      (fun p k => (seqP p k).contDiff.continuous.aestronglyMeasurable)
      (fun p => (continuous_hatNode h p.1).aestronglyMeasurable)
      (fun p k => integrable_sq_of_continuous_cs (seqP p k).contDiff.continuous (seqP p k).hasCompactSupport)
      (fun p => integrable_sq_of_continuous_cs (continuous_hatNode h p.1)
        (HasCompactSupport.of_support_subset_isCompact (nodeStar_isCompact hh p.1) fun q hq => by
          by_contra hns; exact hq (by simp [hatNode_zero_outside hh p.1 hns])))
      hseqP_val
  · simp_rw [hrew_dt, hp1_attach_dt]
    exact hL2_sum (fun p k => pdT (seqP p k).toFun) (fun p => hatNodeDt h p.1)
      (fun p k => (((seqP p k).contDiff.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).continuous_fderiv one_ne_zero |>.clm_apply continuous_const).aestronglyMeasurable)
      (fun p => (measurable_hatNodeDt h p.1).aestronglyMeasurable)
      (fun p k => integrable_sq_of_continuous_cs
        (((seqP p k).contDiff.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).continuous_fderiv one_ne_zero |>.clm_apply continuous_const)
        (HasCompactSupport.comp_left ((seqP p k).hasCompactSupport.fderiv ℝ)
          (g := fun L : SlabPoint 1 →L[ℝ] ℝ => L (1, 0)) rfl))
      (fun p => by
        refine ((integrableOn_const (C := h⁻¹ ^ 2) (nodeStar_isCompact hh p.1).measure_lt_top.ne).integrable_indicator
          (nodeStar_isCompact hh p.1).isClosed.measurableSet).mono'
          ((measurable_hatNodeDt h p.1).pow_const 2).aestronglyMeasurable (Eventually.of_forall fun q => ?_)
        by_cases hq : q ∈ nodeStar h p.1
        · rw [Set.indicator_of_mem hq, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          unfold hatNodeDt; rw [mul_pow]
          have h1 : hat0Dt (q.1 / h - (p.1.1 : ℝ)) (q.2 0 / h - (p.1.2 : ℝ)) ^ 2 ≤ 1 := by
            rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hat0Dt_abs_le_one _ _)
          nlinarith [sq_nonneg (h⁻¹)]
        · rw [Set.indicator_of_notMem hq, hatNodeDt_zero_outside hh p.1 hq]; simp)
      hseqP_dt
  · simp_rw [hrew_dy, hp1_attach_dy]
    exact hL2_sum (fun p k => pdY 0 (seqP p k).toFun) (fun p => hatNodeDy h p.1)
      (fun p k => (((seqP p k).contDiff.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).continuous_fderiv one_ne_zero |>.clm_apply continuous_const).aestronglyMeasurable)
      (fun p => (measurable_hatNodeDy h p.1).aestronglyMeasurable)
      (fun p k => integrable_sq_of_continuous_cs
        (((seqP p k).contDiff.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).continuous_fderiv one_ne_zero |>.clm_apply continuous_const)
        (HasCompactSupport.comp_left ((seqP p k).hasCompactSupport.fderiv ℝ)
          (g := fun L : SlabPoint 1 →L[ℝ] ℝ => L (0, EuclideanSpace.single 0 1)) rfl))
      (fun p => by
        refine ((integrableOn_const (C := h⁻¹ ^ 2) (nodeStar_isCompact hh p.1).measure_lt_top.ne).integrable_indicator
          (nodeStar_isCompact hh p.1).isClosed.measurableSet).mono'
          ((measurable_hatNodeDy h p.1).pow_const 2).aestronglyMeasurable (Eventually.of_forall fun q => ?_)
        by_cases hq : q ∈ nodeStar h p.1
        · rw [Set.indicator_of_mem hq, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          unfold hatNodeDy hat0Dy; rw [mul_pow]
          have h1 : hat0Dt (q.2 0 / h - (p.1.2 : ℝ)) (q.1 / h - (p.1.1 : ℝ)) ^ 2 ≤ 1 := by
            rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hat0Dt_abs_le_one _ _)
          nlinarith [sq_nonneg (h⁻¹)]
        · rw [Set.indicator_of_notMem hq, hatNodeDy_zero_outside hh p.1 hq]; simp)
      hseqP_dy

private lemma energyForm_p1Embed {E l : ℝ} (hl : 0 < l) {m : ℕ} (hm : 3 ≤ m)
    {O : Set (SlabPoint 1)} (hO : IsBoundedOpenSlab 1 l O) (c₁ c₂ : GridVertex → ℝ) :
    let h : ℝ := l / (m : ℝ)
    let V := interiorNodes l O hO m
    energyForm 1 E l O (p1Embed hl hm hO c₁) (p1Embed hl hm hO c₂) =
      (∫ q : SlabPoint 1, (p1Dt h V c₁ q * p1Dt h V c₂ q + p1Dy h V c₁ q * p1Dy h V c₂ q)) -
      E * ∫ q : SlabPoint 1, p1Val h V c₁ q * p1Val h V c₂ q := by
  set h : ℝ := l / (m : ℝ)
  have hh : 0 < h := by dsimp [h]; positivity
  set V := interiorNodes l O hO m
  obtain ⟨s₁, hs₁_H, hs₁_v, hs₁_t, hs₁_y⟩ := p1Embed_approx hl hm hO c₁
  obtain ⟨s₂, hs₂_H, hs₂_v, hs₂_t, hs₂_y⟩ := p1Embed_approx hl hm hO c₂
  obtain ⟨hcv1, hmt1, hmy1, hiv1, hit1, hiy1⟩ := integrable_p1_components hh V c₁
  obtain ⟨hcv2, hmt2, hmy2, hiv2, hit2, hiy2⟩ := integrable_p1_components hh V c₂
  have hlim_L : Tendsto (fun k => energyForm 1 E l O (toH10 (s₁ k)) (toH10 (s₂ k))) atTop
      (𝓝 (energyForm 1 E l O (p1Embed hl hm hO c₁) (p1Embed hl hm hO c₂))) := by
    have hcont : Continuous (fun p : H10Space 1 l O × H10Space 1 l O => energyForm 1 E l O p.1 p.2) :=
      (energyForm 1 E l O).continuous₂
    exact hcont.continuousAt.tendsto.comp (hs₁_H.prodMk_nhds hs₂_H)
  have hs_sq : ∀ (s : ℕ → SlabTestFn 1 (slabInterior l O)) (k : ℕ),
      Integrable (fun q => (s k).toFun q ^ 2) ∧
      Integrable (fun q => pdT (s k).toFun q ^ 2) ∧
      Integrable (fun q => pdY 0 (s k).toFun q ^ 2) ∧
      Continuous (pdT (s k).toFun) ∧ Continuous (pdY 0 (s k).toFun) := fun s k => by
    have hcd1 := (s k).contDiff.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)
    have hct : Continuous (pdT (s k).toFun) := (hcd1.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hcy : Continuous (pdY 0 (s k).toFun) := (hcd1.continuous_fderiv one_ne_zero).clm_apply continuous_const
    exact ⟨integrable_sq_of_continuous_cs (s k).contDiff.continuous (s k).hasCompactSupport,
      integrable_sq_of_continuous_cs hct (HasCompactSupport.comp_left ((s k).hasCompactSupport.fderiv ℝ)
        (g := fun L : SlabPoint 1 →L[ℝ] ℝ => L (1, 0)) rfl),
      integrable_sq_of_continuous_cs hcy (HasCompactSupport.comp_left ((s k).hasCompactSupport.fderiv ℝ)
        (g := fun L : SlabPoint 1 →L[ℝ] ℝ => L (0, EuclideanSpace.single 0 1)) rfl),
      hct, hcy⟩
  have hlim_t := tendsto_integral_mul_of_L2 (fun k => (hs_sq s₁ k).2.2.2.1.aestronglyMeasurable)
    (fun k => (hs_sq s₂ k).2.2.2.1.aestronglyMeasurable) hmt1.aestronglyMeasurable hmt2.aestronglyMeasurable
    (fun k => (hs_sq s₁ k).2.1) (fun k => (hs_sq s₂ k).2.1) hit1 hit2 hs₁_t hs₂_t
  have hlim_y := tendsto_integral_mul_of_L2 (fun k => (hs_sq s₁ k).2.2.2.2.aestronglyMeasurable)
    (fun k => (hs_sq s₂ k).2.2.2.2.aestronglyMeasurable) hmy1.aestronglyMeasurable hmy2.aestronglyMeasurable
    (fun k => (hs_sq s₁ k).2.2.1) (fun k => (hs_sq s₂ k).2.2.1) hiy1 hiy2 hs₁_y hs₂_y
  have hlim_v := tendsto_integral_mul_of_L2 (fun k => (s₁ k).contDiff.continuous.aestronglyMeasurable)
    (fun k => (s₂ k).contDiff.continuous.aestronglyMeasurable) hcv1.aestronglyMeasurable hcv2.aestronglyMeasurable
    (fun k => (hs_sq s₁ k).1) (fun k => (hs_sq s₂ k).1) hiv1 hiv2 hs₁_v hs₂_v
  have hlim_R : Tendsto (fun k => energyForm 1 E l O (toH10 (s₁ k)) (toH10 (s₂ k))) atTop
      (𝓝 ((∫ q, (p1Dt h V c₁ q * p1Dt h V c₂ q + p1Dy h V c₁ q * p1Dy h V c₂ q)) -
          E * ∫ q, p1Val h V c₁ q * p1Val h V c₂ q)) := by
    have heq : ∀ k, energyForm 1 E l O (toH10 (s₁ k)) (toH10 (s₂ k)) =
        (∫ q, pdT (s₁ k).toFun q * pdT (s₂ k).toFun q) +
        (∫ q, pdY 0 (s₁ k).toFun q * pdY 0 (s₂ k).toFun q) -
        E * ∫ q, (s₁ k).toFun q * (s₂ k).toFun q := fun k => by
      rw [energyForm_toH10]; unfold slabForm gradInner
      simp_rw [Fin.sum_univ_one]
      have ht := (integrable_mul_of_sq (hs_sq s₁ k).2.2.2.1.aestronglyMeasurable
        (hs_sq s₂ k).2.2.2.1.aestronglyMeasurable (hs_sq s₁ k).2.1 (hs_sq s₂ k).2.1).1
      have hy := (integrable_mul_of_sq (hs_sq s₁ k).2.2.2.2.aestronglyMeasurable
        (hs_sq s₂ k).2.2.2.2.aestronglyMeasurable (hs_sq s₁ k).2.2.1 (hs_sq s₂ k).2.2.1).1
      have hv := (integrable_mul_of_sq (s₁ k).contDiff.continuous.aestronglyMeasurable
        (s₂ k).contDiff.continuous.aestronglyMeasurable (hs_sq s₁ k).1 (hs_sq s₂ k).1).1
      have hty : Integrable (fun q => pdT (s₁ k).toFun q * pdT (s₂ k).toFun q +
          pdY 0 (s₁ k).toFun q * pdY 0 (s₂ k).toFun q) := ht.add hy
      rw [integral_sub hty (hv.const_mul E), integral_add ht hy, integral_const_mul]
    simp_rw [heq]
    have hsplit := integral_add
      (integrable_mul_of_sq hmt1.aestronglyMeasurable hmt2.aestronglyMeasurable hit1 hit2).1
      (integrable_mul_of_sq hmy1.aestronglyMeasurable hmy2.aestronglyMeasurable hiy1 hiy2).1
    rw [hsplit]
    exact (hlim_t.add hlim_y).sub (hlim_v.const_mul E)
  exact tendsto_nhds_unique hlim_L hlim_R

private lemma abs_energyForm_le {E l : ℝ} {O : Set (SlabPoint 1)} (u v : H10Space 1 l O) :
    |energyForm 1 E l O u v| ≤ (1 + |E|) * ‖u‖ * ‖v‖ := by
  induction u, v using UniformSpace.Completion.induction_on₂ with
  | hp =>
    have hc1 : Continuous (fun p : H10Space 1 l O × H10Space 1 l O => |energyForm 1 E l O p.1 p.2|) :=
      continuous_abs.comp (energyForm 1 E l O).continuous₂
    have hc2 : Continuous (fun p : H10Space 1 l O × H10Space 1 l O => (1 + |E|) * ‖p.1‖ * ‖p.2‖) :=
      ((continuous_const.mul (continuous_norm.comp continuous_fst)).mul (continuous_norm.comp continuous_snd))
    exact isClosed_le hc1 hc2
  | ih a b =>
    change |energyForm 1 E l O (toH10 a) (toH10 b)| ≤
      (1 + |E|) * ‖(a : H10Space 1 l O)‖ * ‖(b : H10Space 1 l O)‖
    rw [energyForm_toH10, UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe]
    have hnorm_sq : ∀ w : SlabTestFn 1 (slabInterior l O),
        ‖w‖ ^ 2 = (∫ q, pdT w.toFun q ^ 2) + (∫ q, pdY 0 w.toFun q ^ 2) + (∫ q, w.toFun q ^ 2) := fun w => by
      rw [← real_inner_self_eq_norm_sq]
      change h1Inner w.toFun w.toFun = _
      unfold h1Inner gradInner; simp_rw [Fin.sum_univ_one, ← sq]
      have hcd1 := w.contDiff.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)
      have ht : Integrable (fun q => pdT w.toFun q ^ 2) volume :=
        integrable_sq_of_continuous_cs ((hcd1.continuous_fderiv one_ne_zero).clm_apply continuous_const)
          (HasCompactSupport.comp_left (w.hasCompactSupport.fderiv ℝ) (g := fun L : SlabPoint 1 →L[ℝ] ℝ => L (1, 0)) rfl)
      have hy : Integrable (fun q => pdY 0 w.toFun q ^ 2) volume :=
        integrable_sq_of_continuous_cs ((hcd1.continuous_fderiv one_ne_zero).clm_apply continuous_const)
          (HasCompactSupport.comp_left (w.hasCompactSupport.fderiv ℝ) (g := fun L : SlabPoint 1 →L[ℝ] ℝ => L (0, EuclideanSpace.single 0 1)) rfl)
      have hv : Integrable (fun q => w.toFun q ^ 2) volume :=
        integrable_sq_of_continuous_cs w.contDiff.continuous w.hasCompactSupport
      have hty : Integrable (fun q => pdT w.toFun q ^ 2 + pdY 0 w.toFun q ^ 2) := ht.add hy
      rw [integral_add hty hv, integral_add ht hy]
    have hcd_a := a.contDiff.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)
    have hcd_b := b.contDiff.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)
    have hta_c : Continuous (pdT a.toFun) := (hcd_a.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have htb_c : Continuous (pdT b.toFun) := (hcd_b.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hya_c : Continuous (pdY 0 a.toFun) := (hcd_a.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hyb_c : Continuous (pdY 0 b.toFun) := (hcd_b.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hta2 : Integrable (fun q => pdT a.toFun q ^ 2) volume := integrable_sq_of_continuous_cs hta_c (HasCompactSupport.comp_left (a.hasCompactSupport.fderiv ℝ) (g := fun L : SlabPoint 1 →L[ℝ] ℝ => L (1, 0)) rfl)
    have htb2 : Integrable (fun q => pdT b.toFun q ^ 2) volume := integrable_sq_of_continuous_cs htb_c (HasCompactSupport.comp_left (b.hasCompactSupport.fderiv ℝ) (g := fun L : SlabPoint 1 →L[ℝ] ℝ => L (1, 0)) rfl)
    have hya2 : Integrable (fun q => pdY 0 a.toFun q ^ 2) volume := integrable_sq_of_continuous_cs hya_c (HasCompactSupport.comp_left (a.hasCompactSupport.fderiv ℝ) (g := fun L : SlabPoint 1 →L[ℝ] ℝ => L (0, EuclideanSpace.single 0 1)) rfl)
    have hyb2 : Integrable (fun q => pdY 0 b.toFun q ^ 2) volume := integrable_sq_of_continuous_cs hyb_c (HasCompactSupport.comp_left (b.hasCompactSupport.fderiv ℝ) (g := fun L : SlabPoint 1 →L[ℝ] ℝ => L (0, EuclideanSpace.single 0 1)) rfl)
    have hva2 : Integrable (fun q => a.toFun q ^ 2) volume := integrable_sq_of_continuous_cs a.contDiff.continuous a.hasCompactSupport
    have hvb2 : Integrable (fun q => b.toFun q ^ 2) volume := integrable_sq_of_continuous_cs b.contDiff.continuous b.hasCompactSupport
    have hpt := integrable_mul_of_sq hta_c.aestronglyMeasurable htb_c.aestronglyMeasurable hta2 htb2
    have hpy := integrable_mul_of_sq hya_c.aestronglyMeasurable hyb_c.aestronglyMeasurable hya2 hyb2
    have hpv := integrable_mul_of_sq a.contDiff.continuous.aestronglyMeasurable b.contDiff.continuous.aestronglyMeasurable hva2 hvb2
    have hty_i : Integrable (fun q => pdT a.toFun q * pdT b.toFun q + pdY 0 a.toFun q * pdY 0 b.toFun q) := hpt.1.add hpy.1
    unfold slabForm gradInner; simp_rw [Fin.sum_univ_one]
    rw [integral_sub hty_i (hpv.1.const_mul E), integral_add hpt.1 hpy.1, integral_const_mul]
    set At := ∫ q, pdT a.toFun q ^ 2; set Ay := ∫ q, pdY 0 a.toFun q ^ 2; set Av := ∫ q, a.toFun q ^ 2
    set Bt := ∫ q, pdT b.toFun q ^ 2; set By := ∫ q, pdY 0 b.toFun q ^ 2; set Bv := ∫ q, b.toFun q ^ 2
    have hAt : 0 ≤ At := integral_nonneg fun _ => sq_nonneg _
    have hAy : 0 ≤ Ay := integral_nonneg fun _ => sq_nonneg _
    have hAv : 0 ≤ Av := integral_nonneg fun _ => sq_nonneg _
    have hBt : 0 ≤ Bt := integral_nonneg fun _ => sq_nonneg _
    have hBy : 0 ≤ By := integral_nonneg fun _ => sq_nonneg _
    have hBv : 0 ≤ Bv := integral_nonneg fun _ => sq_nonneg _
    have hgrad_cs : Real.sqrt At * Real.sqrt Bt + Real.sqrt Ay * Real.sqrt By ≤ ‖a‖ * ‖b‖ := by
      have hsq : (Real.sqrt At * Real.sqrt Bt + Real.sqrt Ay * Real.sqrt By) ^ 2 ≤ ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
        rw [hnorm_sq a, hnorm_sq b]
        have hcross : 2 * (Real.sqrt At * Real.sqrt Bt) * (Real.sqrt Ay * Real.sqrt By) ≤ At * By + Ay * Bt := by
          have := sq_nonneg (Real.sqrt At * Real.sqrt By - Real.sqrt Ay * Real.sqrt Bt)
          have s1 : (Real.sqrt At * Real.sqrt By) ^ 2 = At * By := by rw [mul_pow, Real.sq_sqrt hAt, Real.sq_sqrt hBy]
          have s2 : (Real.sqrt Ay * Real.sqrt Bt) ^ 2 = Ay * Bt := by rw [mul_pow, Real.sq_sqrt hAy, Real.sq_sqrt hBt]
          nlinarith
        have s1 : (Real.sqrt At * Real.sqrt Bt) ^ 2 = At * Bt := by rw [mul_pow, Real.sq_sqrt hAt, Real.sq_sqrt hBt]
        have s2 : (Real.sqrt Ay * Real.sqrt By) ^ 2 = Ay * By := by rw [mul_pow, Real.sq_sqrt hAy, Real.sq_sqrt hBy]
        have hexp : (Real.sqrt At * Real.sqrt Bt + Real.sqrt Ay * Real.sqrt By) ^ 2 =
            At * Bt + Ay * By + 2 * (Real.sqrt At * Real.sqrt Bt) * (Real.sqrt Ay * Real.sqrt By) := by
          linarith [show (Real.sqrt At * Real.sqrt Bt + Real.sqrt Ay * Real.sqrt By) ^ 2 =
            (Real.sqrt At * Real.sqrt Bt) ^ 2 + (Real.sqrt Ay * Real.sqrt By) ^ 2 +
            2 * (Real.sqrt At * Real.sqrt Bt) * (Real.sqrt Ay * Real.sqrt By) by ring]
        nlinarith [mul_nonneg hAt hBv, mul_nonneg hAy hBv, mul_nonneg hAv hBt, mul_nonneg hAv hBy, mul_nonneg hAv hBv]
      exact le_of_sq_le_sq (hsq.trans_eq (mul_pow _ _ 2).symm) (mul_nonneg (norm_nonneg a) (norm_nonneg b))
    have hval_cs : Real.sqrt Av * Real.sqrt Bv ≤ ‖a‖ * ‖b‖ := by
      have ha_le : Real.sqrt Av ≤ ‖a‖ :=
        (Real.sqrt_le_sqrt (by rw [hnorm_sq a]; linarith)).trans_eq (Real.sqrt_sq (norm_nonneg a))
      have hb_le : Real.sqrt Bv ≤ ‖b‖ :=
        (Real.sqrt_le_sqrt (by rw [hnorm_sq b]; linarith)).trans_eq (Real.sqrt_sq (norm_nonneg b))
      exact mul_le_mul ha_le hb_le (Real.sqrt_nonneg _) (norm_nonneg a)
    calc |(∫ q, pdT a.toFun q * pdT b.toFun q) + (∫ q, pdY 0 a.toFun q * pdY 0 b.toFun q) -
            E * ∫ q, a.toFun q * b.toFun q|
        ≤ |(∫ q, pdT a.toFun q * pdT b.toFun q) + (∫ q, pdY 0 a.toFun q * pdY 0 b.toFun q)| +
          |E * ∫ q, a.toFun q * b.toFun q| := abs_sub _ _
      _ ≤ (Real.sqrt At * Real.sqrt Bt + Real.sqrt Ay * Real.sqrt By) + |E| * (Real.sqrt Av * Real.sqrt Bv) := by
          rw [abs_mul]
          exact add_le_add ((abs_add_le _ _).trans (add_le_add hpt.2 hpy.2))
            (mul_le_mul_of_nonneg_left hpv.2 (abs_nonneg E))
      _ ≤ ‖a‖ * ‖b‖ + |E| * (‖a‖ * ‖b‖) :=
          add_le_add hgrad_cs (mul_le_mul_of_nonneg_left hval_cs (abs_nonneg E))
      _ = (1 + |E|) * ‖a‖ * ‖b‖ := by ring

private lemma norm_sq_p1Embed {l : ℝ} (hl : 0 < l) {m : ℕ} (hm : 3 ≤ m)
    {O : Set (SlabPoint 1)} (hO : IsBoundedOpenSlab 1 l O) (c : GridVertex → ℝ) :
    ‖p1Embed hl hm hO c‖ ^ 2 =
      (∫ q : SlabPoint 1, (p1Dt (l / (m : ℝ)) (interiorNodes l O hO m) c q ^ 2 +
        p1Dy (l / (m : ℝ)) (interiorNodes l O hO m) c q ^ 2)) +
      ∫ q : SlabPoint 1, p1Val (l / (m : ℝ)) (interiorNodes l O hO m) c q ^ 2 := by
  have h1 := energyForm_p1Embed (E := -1) hl hm hO c c
  dsimp only at h1
  have heq : ∀ u : H10Space 1 l O, energyForm 1 (-1) l O u u = ‖u‖ ^ 2 := by
    intro u
    induction u using UniformSpace.Completion.induction_on with
    | hp =>
      exact isClosed_eq ((energyForm 1 (-1) l O).continuous₂.comp (continuous_id.prodMk continuous_id))
        (continuous_norm.pow 2)
    | ih a =>
      change energyForm 1 (-1) l O (toH10 a) (toH10 a) = ‖(a : H10Space 1 l O)‖ ^ 2
      rw [energyForm_toH10, UniformSpace.Completion.norm_coe, ← real_inner_self_eq_norm_sq]
      change slabForm (-1) a.toFun a.toFun = h1Inner a.toFun a.toFun
      unfold slabForm h1Inner; congr 1; ext q; ring
  rw [← heq (p1Embed hl hm hO c), h1]
  simp only [neg_mul, one_mul, sub_neg_eq_add]
  simp_rw [← sq]

private lemma energyForm_p1Embed_dirichletCorr {E l : ℝ} (hl : 0 < l) {m : ℕ} (hm : 3 ≤ m)
    {O : Set (SlabPoint 1)} (hO : IsBoundedOpenSlab 1 l O)
    {η : SlabPoint 1 → ℝ} (hη_cd : ContDiff ℝ (∞ : WithTop ℕ∞) η) (hη_cs : HasCompactSupport η)
    {u : H10Space 1 l O} (hu : IsDirichletCorrection 1 E l O η u) (c : GridVertex → ℝ) :
    let h : ℝ := l / (m : ℝ)
    let V := interiorNodes l O hO m
    energyForm 1 E l O (p1Embed hl hm hO c) u =
      -((∫ q : SlabPoint 1, p1Dt h V c q * pdT η q) +
        (∫ q : SlabPoint 1, p1Dy h V c q * pdY 0 η q) -
        E * ∫ q : SlabPoint 1, p1Val h V c q * η q) := by
  set h : ℝ := l / (m : ℝ)
  have hh : 0 < h := by dsimp [h]; positivity
  set V := interiorNodes l O hO m
  obtain ⟨s, hsH, hs_v, hs_t, hs_y⟩ := p1Embed_approx hl hm hO c
  obtain ⟨hcv, hmt, hmy, hiv, hit, hiy⟩ := integrable_p1_components hh V c
  have hη_cd1 := hη_cd.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)
  have hηt_cont : Continuous (pdT η) := (hη_cd1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hηy_cont : Continuous (pdY 0 η) := (hη_cd1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hη2 : Integrable (fun q => η q ^ 2) := integrable_sq_of_continuous_cs hη_cd.continuous hη_cs
  have hηt2 : Integrable (fun q => pdT η q ^ 2) := integrable_sq_of_continuous_cs hηt_cont
    (HasCompactSupport.comp_left (hη_cs.fderiv ℝ) (g := fun L : SlabPoint 1 →L[ℝ] ℝ => L (1, 0)) rfl)
  have hηy2 : Integrable (fun q => pdY 0 η q ^ 2) := integrable_sq_of_continuous_cs hηy_cont
    (HasCompactSupport.comp_left (hη_cs.fderiv ℝ) (g := fun L : SlabPoint 1 →L[ℝ] ℝ => L (0, EuclideanSpace.single 0 1)) rfl)
  have hL : Tendsto (fun k => energyForm 1 E l O (toH10 (s k)) u) atTop
      (𝓝 (energyForm 1 E l O (p1Embed hl hm hO c) u)) :=
    ((energyForm 1 E l O).continuous₂.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto.comp hsH
  have hs_sq : ∀ k, Integrable (fun q => (s k).toFun q ^ 2) ∧
      Integrable (fun q => pdT (s k).toFun q ^ 2) ∧ Integrable (fun q => pdY 0 (s k).toFun q ^ 2) ∧
      Continuous (pdT (s k).toFun) ∧ Continuous (pdY 0 (s k).toFun) := fun k => by
    have hcd1 := (s k).contDiff.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)
    have hct : Continuous (pdT (s k).toFun) := (hcd1.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hcy : Continuous (pdY 0 (s k).toFun) := (hcd1.continuous_fderiv one_ne_zero).clm_apply continuous_const
    exact ⟨integrable_sq_of_continuous_cs (s k).contDiff.continuous (s k).hasCompactSupport,
      integrable_sq_of_continuous_cs hct (HasCompactSupport.comp_left ((s k).hasCompactSupport.fderiv ℝ)
        (g := fun L : SlabPoint 1 →L[ℝ] ℝ => L (1, 0)) rfl),
      integrable_sq_of_continuous_cs hcy (HasCompactSupport.comp_left ((s k).hasCompactSupport.fderiv ℝ)
        (g := fun L : SlabPoint 1 →L[ℝ] ℝ => L (0, EuclideanSpace.single 0 1)) rfl),
      hct, hcy⟩
  have hlim_t := tendsto_integral_mul_of_L2 (fun k => (hs_sq k).2.2.2.1.aestronglyMeasurable)
    (fun _ => hηt_cont.aestronglyMeasurable) hmt.aestronglyMeasurable hηt_cont.aestronglyMeasurable
    (fun k => (hs_sq k).2.1) (fun _ => hηt2) hit hηt2 hs_t (by simp [tendsto_const_nhds])
  have hlim_y := tendsto_integral_mul_of_L2 (fun k => (hs_sq k).2.2.2.2.aestronglyMeasurable)
    (fun _ => hηy_cont.aestronglyMeasurable) hmy.aestronglyMeasurable hηy_cont.aestronglyMeasurable
    (fun k => (hs_sq k).2.2.1) (fun _ => hηy2) hiy hηy2 hs_y (by simp [tendsto_const_nhds])
  have hlim_v := tendsto_integral_mul_of_L2 (fun k => (s k).contDiff.continuous.aestronglyMeasurable)
    (fun _ => hη_cd.continuous.aestronglyMeasurable) hcv.aestronglyMeasurable hη_cd.continuous.aestronglyMeasurable
    (fun k => (hs_sq k).1) (fun _ => hη2) hiv hη2 hs_v (by simp [tendsto_const_nhds])
  have hR : Tendsto (fun k => energyForm 1 E l O (toH10 (s k)) u) atTop
      (𝓝 (-((∫ q, p1Dt h V c q * pdT η q) + (∫ q, p1Dy h V c q * pdY 0 η q) -
          E * ∫ q, p1Val h V c q * η q))) := by
    have heq : ∀ k, energyForm 1 E l O (toH10 (s k)) u =
        -((∫ q, pdT (s k).toFun q * pdT η q) + (∫ q, pdY 0 (s k).toFun q * pdY 0 η q) -
          E * ∫ q, (s k).toFun q * η q) := fun k => by
      rw [hu (s k)]; congr 1; unfold slabForm gradInner; simp_rw [Fin.sum_univ_one]
      have ht := (integrable_mul_of_sq (hs_sq k).2.2.2.1.aestronglyMeasurable hηt_cont.aestronglyMeasurable
        (hs_sq k).2.1 hηt2).1
      have hy := (integrable_mul_of_sq (hs_sq k).2.2.2.2.aestronglyMeasurable hηy_cont.aestronglyMeasurable
        (hs_sq k).2.2.1 hηy2).1
      have hv := (integrable_mul_of_sq (s k).contDiff.continuous.aestronglyMeasurable hη_cd.continuous.aestronglyMeasurable
        (hs_sq k).1 hη2).1
      have hty : Integrable (fun q => pdT (s k).toFun q * pdT η q + pdY 0 (s k).toFun q * pdY 0 η q) := ht.add hy
      rw [integral_sub hty (hv.const_mul E), integral_add ht hy, integral_const_mul]
    simp_rw [heq]
    exact ((hlim_t.add hlim_y).sub (hlim_v.const_mul E)).neg
  exact tendsto_nhds_unique hL hR

private lemma norm_sq_p1Embed_sub_toH10 {l : ℝ} (hl : 0 < l) {m : ℕ} (hm : 3 ≤ m)
    {O : Set (SlabPoint 1)} (hO : IsBoundedOpenSlab 1 l O)
    (c : GridVertex → ℝ) (φ : SlabTestFn 1 (slabInterior l O)) :
    let h : ℝ := l / (m : ℝ)
    let V := interiorNodes l O hO m
    ‖p1Embed hl hm hO c - toH10 φ‖ ^ 2 =
      (∫ q : SlabPoint 1, (p1Dt h V c q - pdT φ.toFun q) ^ 2) +
      (∫ q : SlabPoint 1, (p1Dy h V c q - pdY 0 φ.toFun q) ^ 2) +
      ∫ q : SlabPoint 1, (p1Val h V c q - φ.toFun q) ^ 2 := by
  set h : ℝ := l / (m : ℝ)
  have hh : 0 < h := by dsimp [h]; positivity
  set V := interiorNodes l O hO m
  obtain ⟨s, hsH, hs_v, hs_t, hs_y⟩ := p1Embed_approx hl hm hO c
  obtain ⟨hcv, hmt, hmy, hiv, hit, hiy⟩ := integrable_p1_components hh V c
  have hφ_cd1 := φ.contDiff.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)
  have hφt_cont : Continuous (pdT φ.toFun) := (hφ_cd1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hφy_cont : Continuous (pdY 0 φ.toFun) := (hφ_cd1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hφ2 : Integrable (fun q => φ.toFun q ^ 2) := integrable_sq_of_continuous_cs φ.contDiff.continuous φ.hasCompactSupport
  have hφt2 : Integrable (fun q => pdT φ.toFun q ^ 2) := integrable_sq_of_continuous_cs hφt_cont
    (HasCompactSupport.comp_left (φ.hasCompactSupport.fderiv ℝ) (g := fun L : SlabPoint 1 →L[ℝ] ℝ => L (1, 0)) rfl)
  have hφy2 : Integrable (fun q => pdY 0 φ.toFun q ^ 2) := integrable_sq_of_continuous_cs hφy_cont
    (HasCompactSupport.comp_left (φ.hasCompactSupport.fderiv ℝ) (g := fun L : SlabPoint 1 →L[ℝ] ℝ => L (0, EuclideanSpace.single 0 1)) rfl)
  have hL : Tendsto (fun k => ‖toH10 (s k) - toH10 φ‖ ^ 2) atTop
      (𝓝 (‖p1Embed hl hm hO c - toH10 φ‖ ^ 2)) :=
    ((hsH.sub tendsto_const_nhds).norm).pow 2
  have hs_sq : ∀ k, Integrable (fun q => (s k).toFun q ^ 2) ∧
      Integrable (fun q => pdT (s k).toFun q ^ 2) ∧ Integrable (fun q => pdY 0 (s k).toFun q ^ 2) ∧
      Continuous (pdT (s k).toFun) ∧ Continuous (pdY 0 (s k).toFun) := fun k => by
    have hcd1 := (s k).contDiff.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)
    have hct : Continuous (pdT (s k).toFun) := (hcd1.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hcy : Continuous (pdY 0 (s k).toFun) := (hcd1.continuous_fderiv one_ne_zero).clm_apply continuous_const
    exact ⟨integrable_sq_of_continuous_cs (s k).contDiff.continuous (s k).hasCompactSupport,
      integrable_sq_of_continuous_cs hct (HasCompactSupport.comp_left ((s k).hasCompactSupport.fderiv ℝ)
        (g := fun L : SlabPoint 1 →L[ℝ] ℝ => L (1, 0)) rfl),
      integrable_sq_of_continuous_cs hcy (HasCompactSupport.comp_left ((s k).hasCompactSupport.fderiv ℝ)
        (g := fun L : SlabPoint 1 →L[ℝ] ℝ => L (0, EuclideanSpace.single 0 1)) rfl),
      hct, hcy⟩
  have hR : Tendsto (fun k => ‖toH10 (s k) - toH10 φ‖ ^ 2) atTop
      (𝓝 ((∫ q, (p1Dt h V c q - pdT φ.toFun q) ^ 2) +
          (∫ q, (p1Dy h V c q - pdY 0 φ.toFun q) ^ 2) +
          ∫ q, (p1Val h V c q - φ.toFun q) ^ 2)) := by
    have heq : ∀ k, ‖toH10 (s k) - toH10 φ‖ ^ 2 =
        (∫ q, (pdT (s k).toFun q - pdT φ.toFun q) ^ 2) +
        (∫ q, (pdY 0 (s k).toFun q - pdY 0 φ.toFun q) ^ 2) +
        ∫ q, ((s k).toFun q - φ.toFun q) ^ 2 := fun k => by
      unfold toH10; rw [← UniformSpace.Completion.coe_sub, UniformSpace.Completion.norm_coe,
        ← real_inner_self_eq_norm_sq]
      change h1Inner (s k - φ).toFun (s k - φ).toFun = _
      unfold h1Inner gradInner; simp_rw [Fin.sum_univ_one]
      have hsub_t : ∀ q, pdT (s k - φ).toFun q = pdT (s k).toFun q - pdT φ.toFun q := fun q => by
        have hd1 := ((s k).contDiff.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).differentiable one_ne_zero q
        have hd2 := hφ_cd1.differentiable one_ne_zero q
        change fderiv ℝ ((s k).toFun + -φ.toFun) q (1, 0) = _
        rw [fderiv_add hd1 hd2.neg, fderiv_neg]; rfl
      have hsub_y : ∀ q, pdY 0 (s k - φ).toFun q = pdY 0 (s k).toFun q - pdY 0 φ.toFun q := fun q => by
        have hd1 := ((s k).contDiff.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).differentiable one_ne_zero q
        have hd2 := hφ_cd1.differentiable one_ne_zero q
        change fderiv ℝ ((s k).toFun + -φ.toFun) q (0, EuclideanSpace.single 0 1) = _
        rw [fderiv_add hd1 hd2.neg, fderiv_neg]; rfl
      have hsub_v : ∀ q, (s k - φ).toFun q = (s k).toFun q - φ.toFun q := fun q => by
        change (s k).toFun q + -φ.toFun q = _; ring
      simp_rw [hsub_t, hsub_y, hsub_v, ← sq]
      have ht := integrable_sub_sq_of_sq (hs_sq k).2.2.2.1.aestronglyMeasurable hφt_cont.aestronglyMeasurable (hs_sq k).2.1 hφt2
      have hy := integrable_sub_sq_of_sq (hs_sq k).2.2.2.2.aestronglyMeasurable hφy_cont.aestronglyMeasurable (hs_sq k).2.2.1 hφy2
      have hv := integrable_sub_sq_of_sq (s k).contDiff.continuous.aestronglyMeasurable φ.contDiff.continuous.aestronglyMeasurable (hs_sq k).1 hφ2
      have hty : Integrable (fun q => (pdT (s k).toFun q - pdT φ.toFun q) ^ 2 +
          (pdY 0 (s k).toFun q - pdY 0 φ.toFun q) ^ 2) := ht.add hy
      rw [integral_add hty hv, integral_add ht hy]
    simp_rw [heq]
    have hlim_t := tendsto_integral_mul_of_L2
      (fun k => (hs_sq k).2.2.2.1.aestronglyMeasurable.sub hφt_cont.aestronglyMeasurable)
      (fun k => (hs_sq k).2.2.2.1.aestronglyMeasurable.sub hφt_cont.aestronglyMeasurable)
      (hmt.aestronglyMeasurable.sub hφt_cont.aestronglyMeasurable)
      (hmt.aestronglyMeasurable.sub hφt_cont.aestronglyMeasurable)
      (fun k => integrable_sub_sq_of_sq (hs_sq k).2.2.2.1.aestronglyMeasurable hφt_cont.aestronglyMeasurable (hs_sq k).2.1 hφt2)
      (fun k => integrable_sub_sq_of_sq (hs_sq k).2.2.2.1.aestronglyMeasurable hφt_cont.aestronglyMeasurable (hs_sq k).2.1 hφt2)
      (integrable_sub_sq_of_sq hmt.aestronglyMeasurable hφt_cont.aestronglyMeasurable hit hφt2)
      (integrable_sub_sq_of_sq hmt.aestronglyMeasurable hφt_cont.aestronglyMeasurable hit hφt2)
      (by simpa [sub_sub_sub_cancel_right] using hs_t) (by simpa [sub_sub_sub_cancel_right] using hs_t)
    have hlim_y := tendsto_integral_mul_of_L2
      (fun k => (hs_sq k).2.2.2.2.aestronglyMeasurable.sub hφy_cont.aestronglyMeasurable)
      (fun k => (hs_sq k).2.2.2.2.aestronglyMeasurable.sub hφy_cont.aestronglyMeasurable)
      (hmy.aestronglyMeasurable.sub hφy_cont.aestronglyMeasurable)
      (hmy.aestronglyMeasurable.sub hφy_cont.aestronglyMeasurable)
      (fun k => integrable_sub_sq_of_sq (hs_sq k).2.2.2.2.aestronglyMeasurable hφy_cont.aestronglyMeasurable (hs_sq k).2.2.1 hφy2)
      (fun k => integrable_sub_sq_of_sq (hs_sq k).2.2.2.2.aestronglyMeasurable hφy_cont.aestronglyMeasurable (hs_sq k).2.2.1 hφy2)
      (integrable_sub_sq_of_sq hmy.aestronglyMeasurable hφy_cont.aestronglyMeasurable hiy hφy2)
      (integrable_sub_sq_of_sq hmy.aestronglyMeasurable hφy_cont.aestronglyMeasurable hiy hφy2)
      (by simpa [sub_sub_sub_cancel_right] using hs_y) (by simpa [sub_sub_sub_cancel_right] using hs_y)
    have hlim_v := tendsto_integral_mul_of_L2
      (fun k => (s k).contDiff.continuous.aestronglyMeasurable.sub φ.contDiff.continuous.aestronglyMeasurable)
      (fun k => (s k).contDiff.continuous.aestronglyMeasurable.sub φ.contDiff.continuous.aestronglyMeasurable)
      (hcv.aestronglyMeasurable.sub φ.contDiff.continuous.aestronglyMeasurable)
      (hcv.aestronglyMeasurable.sub φ.contDiff.continuous.aestronglyMeasurable)
      (fun k => integrable_sub_sq_of_sq (s k).contDiff.continuous.aestronglyMeasurable φ.contDiff.continuous.aestronglyMeasurable (hs_sq k).1 hφ2)
      (fun k => integrable_sub_sq_of_sq (s k).contDiff.continuous.aestronglyMeasurable φ.contDiff.continuous.aestronglyMeasurable (hs_sq k).1 hφ2)
      (integrable_sub_sq_of_sq hcv.aestronglyMeasurable φ.contDiff.continuous.aestronglyMeasurable hiv hφ2)
      (integrable_sub_sq_of_sq hcv.aestronglyMeasurable φ.contDiff.continuous.aestronglyMeasurable hiv hφ2)
      (by simpa [sub_sub_sub_cancel_right] using hs_v) (by simpa [sub_sub_sub_cancel_right] using hs_v)
    simp_rw [← sq] at hlim_t hlim_y hlim_v
    exact (hlim_t.add hlim_y).add hlim_v
  exact tendsto_nhds_unique hL hR

/-! ### Exact Triangle Integrals and Discrete Bilinear Forms -/

private def unitTri : Set (ℝ × ℝ) := {z : ℝ × ℝ | 0 < z.1 ∧ 0 < z.2 ∧ z.1 + z.2 < 1}

private lemma measurableSet_unitTri : MeasurableSet unitTri :=
  ((isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt (continuous_fst.add continuous_snd) continuous_const))).measurableSet

private lemma setIntegral_unitTri {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    ∫ z in unitTri, f z = ∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..(1 - u), f (u, v) := by
  have hsub : unitTri ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
    rintro ⟨u, v⟩ ⟨hu, hv, huv⟩
    exact ⟨⟨hu.le, by linarith⟩, ⟨hv.le, by linarith⟩⟩
  have hI_cpt : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hint_ind : Integrable (unitTri.indicator f) :=
    ((hf.continuousOn.integrableOn_compact hI_cpt).mono_set hsub).integrable_indicator measurableSet_unitTri
  rw [← integral_indicator measurableSet_unitTri, Measure.volume_eq_prod, integral_prod _ hint_ind]
  have houter : ∫ u : ℝ, ∫ v : ℝ, unitTri.indicator f (u, v) =
      ∫ u in Set.Ioo (0 : ℝ) 1, ∫ v : ℝ, unitTri.indicator f (u, v) := by
    symm; refine setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => ?_
    refine integral_eq_zero_of_ae (Eventually.of_forall fun v => ?_)
    have hnot : (u, v) ∉ unitTri := fun ⟨h1, h2, h3⟩ => hu ⟨h1, by linarith⟩
    simp [Set.indicator_of_notMem hnot]
  rw [houter, MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu => ?_)
  rw [Set.uIoc_of_le zero_le_one] at hu
  have hinner : ∫ v : ℝ, unitTri.indicator f (u, v) = ∫ v in Set.Ioo (0 : ℝ) (1 - u), f (u, v) := by
    have h1 : ∀ v : ℝ, unitTri.indicator f (u, v) = (Set.Ioo (0 : ℝ) (1 - u)).indicator (fun v => f (u, v)) v := fun v => by
      by_cases hv : v ∈ Set.Ioo (0 : ℝ) (1 - u)
      · have hmem : (u, v) ∈ unitTri := ⟨hu.1, hv.1, by linarith [hv.2]⟩
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hv]
      · have hnot : (u, v) ∉ unitTri := fun ⟨_, h2, h3⟩ => hv ⟨h2, by linarith⟩
        rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hv]
    simp_rw [h1]
    exact integral_indicator measurableSet_Ioo
  rw [hinner, MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [hu.2] : (0 : ℝ) ≤ 1 - u)]

private lemma integral_unitTri_const (c : ℝ) : ∫ _z in unitTri, c = c / 2 := by
  rw [setIntegral_unitTri continuous_const]
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have h1 : ∫ u in (0 : ℝ)..1, (1 - u) * c = c * ∫ u in (0 : ℝ)..1, (1 - u) := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; ext u; ring
  have hid : IntervalIntegrable (fun u : ℝ => u) volume 0 1 := continuous_id.intervalIntegrable 0 1
  rw [h1, intervalIntegral.integral_sub intervalIntegrable_const hid]
  simp [integral_id]; ring

private lemma integral_unitTri_affine_mul (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) :
    ∫ z in unitTri,
      (a₀ * (1 - z.1 - z.2) + a₁ * z.1 + a₂ * z.2) *
      (b₀ * (1 - z.1 - z.2) + b₁ * z.1 + b₂ * z.2) =
    (2 * a₀ * b₀ + 2 * a₁ * b₁ + 2 * a₂ * b₂ +
      a₀ * b₁ + a₁ * b₀ + a₀ * b₂ + a₂ * b₀ + a₁ * b₂ + a₂ * b₁) / 24 := by
  have hcont : Continuous (fun z : ℝ × ℝ =>
      (a₀ * (1 - z.1 - z.2) + a₁ * z.1 + a₂ * z.2) *
      (b₀ * (1 - z.1 - z.2) + b₁ * z.1 + b₂ * z.2)) := by fun_prop
  rw [setIntegral_unitTri hcont]
  -- Evaluate inner integral in v from 0 to 1 - u for each u
  have hinner : ∀ u : ℝ,
      ∫ v in (0 : ℝ)..(1 - u),
        (a₀ * (1 - u - v) + a₁ * u + a₂ * v) * (b₀ * (1 - u - v) + b₁ * u + b₂ * v) =
      let A := a₀ * (1 - u) + a₁ * u
      let B := b₀ * (1 - u) + b₁ * u
      let P := a₂ - a₀
      let Q := b₂ - b₀
      A * B * (1 - u) + (A * Q + B * P) * (1 - u) ^ 2 / 2 + P * Q * (1 - u) ^ 3 / 3 := by
    intro u
    set A := a₀ * (1 - u) + a₁ * u
    set B := b₀ * (1 - u) + b₁ * u
    set P := a₂ - a₀
    set Q := b₂ - b₀
    have hexp : (fun v : ℝ => (a₀ * (1 - u - v) + a₁ * u + a₂ * v) * (b₀ * (1 - u - v) + b₁ * u + b₂ * v)) =
        fun v => (A * B + (A * Q + B * P) * v) + (P * Q) * v ^ 2 := by
      ext v; dsimp [A, B, P, Q]; ring
    rw [hexp]
    have hi0 : IntervalIntegrable (fun _ : ℝ => A * B) volume 0 (1 - u) := intervalIntegrable_const
    have hi1 : IntervalIntegrable (fun v : ℝ => (A * Q + B * P) * v) volume 0 (1 - u) :=
      (continuous_id.intervalIntegrable _ _).const_mul _
    have hi2 : IntervalIntegrable (fun v : ℝ => (P * Q) * v ^ 2) volume 0 (1 - u) :=
      ((continuous_pow 2).intervalIntegrable _ _).const_mul _
    rw [intervalIntegral.integral_add (hi0.add hi1) hi2, intervalIntegral.integral_add hi0 hi1,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_id, integral_pow]
    simp only [smul_eq_mul, sub_zero, zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 3 ≠ 0)]
    ring
  simp_rw [hinner]
  -- Integrate polynomial in u from 0 to 1 using FTC (antiderivative)!
  let poly (u : ℝ) : ℝ :=
    (a₀ * (1 - u) + a₁ * u) * (b₀ * (1 - u) + b₁ * u) * (1 - u) +
    ((a₀ * (1 - u) + a₁ * u) * (b₂ - b₀) + (b₀ * (1 - u) + b₁ * u) * (a₂ - a₀)) * (1 - u) ^ 2 / 2 +
    (a₂ - a₀) * (b₂ - b₀) * (1 - u) ^ 3 / 3
  -- Expand poly u = c0 + c1 * u + c2 * u^2 + c3 * u^3!
  set c0 : ℝ := a₀ * b₀ + (a₀ * (b₂ - b₀) + b₀ * (a₂ - a₀)) / 2 + (a₂ - a₀) * (b₂ - b₀) / 3
  set c1 : ℝ := (a₁ - a₀) * b₀ + a₀ * (b₁ - b₀) - a₀ * b₀ +
    ((a₁ - a₀) * (b₂ - b₀) + (b₁ - b₀) * (a₂ - a₀)) / 2 - (a₀ * (b₂ - b₀) + b₀ * (a₂ - a₀)) -
    (a₂ - a₀) * (b₂ - b₀)
  set c2 : ℝ := (a₁ - a₀) * (b₁ - b₀) - ((a₁ - a₀) * b₀ + a₀ * (b₁ - b₀)) -
    ((a₁ - a₀) * (b₂ - b₀) + (b₁ - b₀) * (a₂ - a₀)) + (a₀ * (b₂ - b₀) + b₀ * (a₂ - a₀)) / 2 +
    (a₂ - a₀) * (b₂ - b₀)
  set c3 : ℝ := -((a₁ - a₀) * (b₁ - b₀)) + ((a₁ - a₀) * (b₂ - b₀) + (b₁ - b₀) * (a₂ - a₀)) / 2 -
    (a₂ - a₀) * (b₂ - b₀) / 3
  have hpoly_eq : ∀ u : ℝ, poly u = ((c0 + c1 * u) + c2 * u ^ 2) + c3 * u ^ 3 := fun u => by
    dsimp [poly, c0, c1, c2, c3]; ring
  change ∫ u in (0 : ℝ)..1, poly u = _
  simp_rw [hpoly_eq]
  have hj0 : IntervalIntegrable (fun _ : ℝ => c0) volume 0 1 := intervalIntegrable_const
  have hj1 : IntervalIntegrable (fun u : ℝ => c1 * u) volume 0 1 := (continuous_id.intervalIntegrable _ _).const_mul _
  have hj2 : IntervalIntegrable (fun u : ℝ => c2 * u ^ 2) volume 0 1 := ((continuous_pow 2).intervalIntegrable _ _).const_mul _
  have hj3 : IntervalIntegrable (fun u : ℝ => c3 * u ^ 3) volume 0 1 := ((continuous_pow 3).intervalIntegrable _ _).const_mul _
  rw [intervalIntegral.integral_add ((hj0.add hj1).add hj2) hj3,
    intervalIntegral.integral_add (hj0.add hj1) hj2, intervalIntegral.integral_add hj0 hj1,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_id, integral_pow, integral_pow]
  dsimp [c0, c1, c2, c3]
  norm_num; ring

/-- Extension of a grid function `c : GridVertex → ℝ` (`ℕ × ℤ → ℝ`) to `ℤ × ℤ` by `0` for `i < 0`. -/
private def gridExt (c : GridVertex → ℝ) (e : ℤ × ℤ) : ℝ :=
  if 0 ≤ e.1 then c (e.1.toNat, e.2) else 0

private lemma gridExt_of_nat (c : GridVertex → ℝ) (p : GridVertex) :
    gridExt c ((p.1 : ℤ), p.2) = c p := by
  unfold gridExt
  rw [if_pos (Int.natCast_nonneg p.1), Int.toNat_natCast]

private lemma gridExt_neg (c : GridVertex → ℝ) {i j : ℤ} (hi : i < 0) :
    gridExt c (i, j) = 0 := by
  unfold gridExt; rw [if_neg (not_le.mpr hi)]

/-- Open lower-left and upper-right triangles in mesh cell `e : ℤ × ℤ` at step `h`. -/
private def triLow (h : ℝ) (e : ℤ × ℤ) : Set (ℝ × ℝ) :=
  {z : ℝ × ℝ | 0 < z.1 / h - (e.1 : ℝ) ∧ 0 < z.2 / h - (e.2 : ℝ) ∧
    (z.1 / h - (e.1 : ℝ)) + (z.2 / h - (e.2 : ℝ)) < 1}

private def triHigh (h : ℝ) (e : ℤ × ℤ) : Set (ℝ × ℝ) :=
  {z : ℝ × ℝ | 0 < ((e.1 : ℝ) + 1) - z.1 / h ∧ 0 < ((e.2 : ℝ) + 1) - z.2 / h ∧
    (((e.1 : ℝ) + 1) - z.1 / h) + (((e.2 : ℝ) + 1) - z.2 / h) < 1}

private lemma measurableSet_triLow (h : ℝ) (e : ℤ × ℤ) : MeasurableSet (triLow h e) :=
  ((isOpen_lt continuous_const ((continuous_fst.div_const h).sub continuous_const)).inter
    ((isOpen_lt continuous_const ((continuous_snd.div_const h).sub continuous_const)).inter
      (isOpen_lt (((continuous_fst.div_const h).sub continuous_const).add
        ((continuous_snd.div_const h).sub continuous_const)) continuous_const))).measurableSet

private lemma measurableSet_triHigh (h : ℝ) (e : ℤ × ℤ) : MeasurableSet (triHigh h e) :=
  ((isOpen_lt continuous_const (continuous_const.sub (continuous_fst.div_const h))).inter
    ((isOpen_lt continuous_const (continuous_const.sub (continuous_snd.div_const h))).inter
      (isOpen_lt ((continuous_const.sub (continuous_fst.div_const h)).add
        (continuous_const.sub (continuous_snd.div_const h))) continuous_const))).measurableSet

/-- Exact evaluation of `hat0`, `hat0Dt`, `hat0Dy` on `triLow h e` for any `p : ℤ × ℤ`. -/
private lemma hat_on_triLow {h : ℝ} (_hh : 0 < h) (e p : ℤ × ℤ) {z : ℝ × ℝ} (hz : z ∈ triLow h e) :
    let u := z.1 / h - (e.1 : ℝ)
    let v := z.2 / h - (e.2 : ℝ)
    hat0 (z.1 / h - (p.1 : ℝ)) (z.2 / h - (p.2 : ℝ)) =
      (if p = e then 1 - u - v else if p = (e.1 + 1, e.2) then u else if p = (e.1, e.2 + 1) then v else 0) ∧
    hat0Dt (z.1 / h - (p.1 : ℝ)) (z.2 / h - (p.2 : ℝ)) =
      (if p = e then -1 else if p = (e.1 + 1, e.2) then 1 else 0) ∧
    hat0Dy (z.1 / h - (p.1 : ℝ)) (z.2 / h - (p.2 : ℝ)) =
      (if p = e then -1 else if p = (e.1, e.2 + 1) then 1 else 0) := by
  intro u v
  obtain ⟨hu, hv, huv⟩ := hz
  set du : ℤ := p.1 - e.1
  set dv : ℤ := p.2 - e.2
  have h1 : z.1 / h - (p.1 : ℝ) = u - (du : ℝ) := by dsimp [u, du]; push_cast; ring
  have h2 : z.2 / h - (p.2 : ℝ) = v - (dv : ℝ) := by dsimp [v, dv]; push_cast; ring
  rw [h1, h2]
  by_cases hpe : p = e
  · subst hpe
    have hdu : du = 0 := sub_self _
    have hdv : dv = 0 := sub_self _
    rw [hdu, hdv]; simp only [Int.cast_zero, sub_zero, ↓reduceIte]
    refine ⟨hat0_eq_pos_pos hu.le hv.le huv.le, ?_, ?_⟩
    · unfold hat0Dt; rw [if_pos ⟨hu, hv, huv⟩]
    · unfold hat0Dy hat0Dt; rw [if_pos ⟨hv, hu, by linarith⟩]
  · by_cases hp1 : p = (e.1 + 1, e.2)
    · subst hp1
      have hdu : du = 1 := by dsimp [du]; omega
      have hdv : dv = 0 := by dsimp [dv]; omega
      rw [hdu, hdv]; simp only [Int.cast_one, Int.cast_zero, sub_zero, hpe, ↓reduceIte]
      have hne2 : ¬ ((e.1 + 1, e.2) = (e.1, e.2 + 1)) := by intro h0; have := congrArg Prod.fst h0; dsimp at this; omega
      simp only [hne2, ↓reduceIte]
      refine ⟨by simpa using hat0_eq_neg_pos_low (u := u - 1) (v := v) (by linarith) (by linarith) hv.le (by linarith), ?_, ?_⟩
      · unfold hat0Dt
        have c1 : ¬ (0 < u - 1 ∧ 0 < v ∧ u - 1 + v < 1) := by rintro ⟨_, _, _⟩; linarith
        have c2 : -1 < u - 1 ∧ u - 1 < 0 ∧ 0 < v ∧ u - 1 + v < 0 := ⟨by linarith, by linarith, hv, by linarith⟩
        rw [if_neg c1, if_pos c2]
      · unfold hat0Dy hat0Dt
        have c1 : ¬ (0 < v ∧ 0 < u - 1 ∧ v + (u - 1) < 1) := by rintro ⟨_, _, _⟩; linarith
        have c2 : ¬ (-1 < v ∧ v < 0 ∧ 0 < u - 1 ∧ v + (u - 1) < 0) := by rintro ⟨_, _, _, _⟩; linarith
        have c3 : ¬ (0 < v ∧ v < 1 ∧ -1 < u - 1 ∧ u - 1 < 0 ∧ 0 < v + (u - 1)) := by rintro ⟨_, _, _, _, _⟩; linarith
        have c4 : ¬ (-1 < v ∧ v < 0 ∧ -1 < u - 1 ∧ u - 1 < 0 ∧ -1 < v + (u - 1)) := by rintro ⟨_, _, _, _, _⟩; linarith
        rw [if_neg c1, if_neg c2, if_neg c3, if_neg c4]
    · by_cases hp2 : p = (e.1, e.2 + 1)
      · subst hp2
        have hdu : du = 0 := by dsimp [du]; omega
        have hdv : dv = 1 := by dsimp [dv]; omega
        rw [hdu, hdv]; simp only [Int.cast_zero, Int.cast_one, sub_zero, hpe, hp1, ↓reduceIte]
        refine ⟨by simpa using hat0_eq_pos_neg_low (u := u) (v := v - 1) hu.le (by linarith) (by linarith) (by linarith), ?_, ?_⟩
        · unfold hat0Dt
          have c1 : ¬ (0 < u ∧ 0 < v - 1 ∧ u + (v - 1) < 1) := by rintro ⟨_, _, _⟩; linarith
          have c2 : ¬ (-1 < u ∧ u < 0 ∧ 0 < v - 1 ∧ u + (v - 1) < 0) := by rintro ⟨_, _, _, _⟩; linarith
          have c3 : ¬ (0 < u ∧ u < 1 ∧ -1 < v - 1 ∧ v - 1 < 0 ∧ 0 < u + (v - 1)) := by rintro ⟨_, _, _, _, _⟩; linarith
          have c4 : ¬ (-1 < u ∧ u < 0 ∧ -1 < v - 1 ∧ v - 1 < 0 ∧ -1 < u + (v - 1)) := by rintro ⟨_, _, _, _, _⟩; linarith
          rw [if_neg c1, if_neg c2, if_neg c3, if_neg c4]
        · unfold hat0Dy hat0Dt
          have c1 : ¬ (0 < v - 1 ∧ 0 < u ∧ v - 1 + u < 1) := by rintro ⟨_, _, _⟩; linarith
          have c2 : -1 < v - 1 ∧ v - 1 < 0 ∧ 0 < u ∧ v - 1 + u < 0 := ⟨by linarith, by linarith, hu, by linarith⟩
          rw [if_neg c1, if_pos c2]
      · simp only [hpe, hp1, hp2, ↓reduceIte]
        have hnot_open : ¬ (|u - (du : ℝ)| < 1 ∧ |v - (dv : ℝ)| < 1 ∧ |(u - (du : ℝ)) + (v - (dv : ℝ))| < 1) := by
          rintro ⟨h_a, h_b, h_c⟩
          obtain ⟨ha1, ha2⟩ := abs_lt.mp h_a
          obtain ⟨hb1, hb2⟩ := abs_lt.mp h_b
          obtain ⟨hc1, hc2⟩ := abs_lt.mp h_c
          have hdu_i : du = 0 ∨ du = 1 := by
            have h1' : (-1 : ℤ) < du := by exact_mod_cast (by linarith : (-1 : ℝ) < (du : ℝ))
            have h2' : du < 2 := by exact_mod_cast (by linarith : (du : ℝ) < 2)
            omega
          have hdv_i : dv = 0 ∨ dv = 1 := by
            have h1' : (-1 : ℤ) < dv := by exact_mod_cast (by linarith : (-1 : ℝ) < (dv : ℝ))
            have h2' : dv < 2 := by exact_mod_cast (by linarith : (dv : ℝ) < 2)
            omega
          rcases hdu_i with hdu0 | hdu1 <;> rcases hdv_i with hdv0 | hdv1
          · exact hpe (Prod.ext (by omega) (by omega))
          · exact hp2 (Prod.ext (by omega) (by omega))
          · exact hp1 (Prod.ext (by omega) (by omega))
          · rw [hdu1, hdv1] at hc1; push_cast at hc1; linarith
        refine ⟨?_, ?_, ?_⟩
        · unfold hat0; refine max_eq_left ?_
          have h1 : 1 ≤ max |u - (du : ℝ)| (max |v - (dv : ℝ)| |(u - (du : ℝ)) + (v - (dv : ℝ))|) := by
            by_contra hlt; push Not at hlt
            exact hnot_open ⟨(le_max_left _ _).trans_lt hlt,
              ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hlt,
              ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hlt⟩
          linarith
        · unfold hat0Dt
          split_ifs with c1 c2 c3 c4 <;> try rfl
          · exfalso; exact hnot_open ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
          · exfalso; exact hnot_open ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
          · exfalso; exact hnot_open ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
          · exfalso; exact hnot_open ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
        · unfold hat0Dy hat0Dt
          split_ifs with c1 c2 c3 c4 <;> try rfl
          · exfalso; exact hnot_open ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
          · exfalso; exact hnot_open ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
          · exfalso; exact hnot_open ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
          · exfalso; exact hnot_open ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

/-- Exact evaluation of `hat0`, `hat0Dt`, `hat0Dy` on `triHigh h e` for any `p : ℤ × ℤ`. -/
private lemma hat_on_triHigh {h : ℝ} (_hh : 0 < h) (e p : ℤ × ℤ) {z : ℝ × ℝ} (hz : z ∈ triHigh h e) :
    let u := ((e.1 : ℝ) + 1) - z.1 / h
    let v := ((e.2 : ℝ) + 1) - z.2 / h
    hat0 (z.1 / h - (p.1 : ℝ)) (z.2 / h - (p.2 : ℝ)) =
      (if p = (e.1 + 1, e.2 + 1) then 1 - u - v else if p = (e.1, e.2 + 1) then u else if p = (e.1 + 1, e.2) then v else 0) ∧
    hat0Dt (z.1 / h - (p.1 : ℝ)) (z.2 / h - (p.2 : ℝ)) =
      (if p = (e.1 + 1, e.2 + 1) then 1 else if p = (e.1, e.2 + 1) then -1 else 0) ∧
    hat0Dy (z.1 / h - (p.1 : ℝ)) (z.2 / h - (p.2 : ℝ)) =
      (if p = (e.1 + 1, e.2 + 1) then 1 else if p = (e.1 + 1, e.2) then -1 else 0) := by
  intro u v
  obtain ⟨hu, hv, huv⟩ := hz
  set du : ℤ := (e.1 + 1) - p.1
  set dv : ℤ := (e.2 + 1) - p.2
  have h1 : z.1 / h - (p.1 : ℝ) = (du : ℝ) - u := by dsimp [u, du]; push_cast; ring
  have h2 : z.2 / h - (p.2 : ℝ) = (dv : ℝ) - v := by dsimp [v, dv]; push_cast; ring
  rw [h1, h2]
  by_cases hpe : p = (e.1 + 1, e.2 + 1)
  · subst hpe
    have hdu : du = 0 := sub_self _
    have hdv : dv = 0 := sub_self _
    rw [hdu, hdv]; simp only [Int.cast_zero, zero_sub, ↓reduceIte]
    refine ⟨by simpa [sub_eq_add_neg, add_assoc] using hat0_eq_neg_neg (by linarith) (by linarith) (by linarith : -1 ≤ -u + -v), ?_, ?_⟩
    · unfold hat0Dt
      have c1 : ¬ (0 < -u ∧ 0 < -v ∧ -u + -v < 1) := by rintro ⟨_, _, _⟩; linarith
      have c2 : ¬ (-1 < -u ∧ -u < 0 ∧ 0 < -v ∧ -u + -v < 0) := by rintro ⟨_, _, _, _⟩; linarith
      have c3 : ¬ (0 < -u ∧ -u < 1 ∧ -1 < -v ∧ -v < 0 ∧ 0 < -u + -v) := by rintro ⟨_, _, _, _, _⟩; linarith
      have c4 : -1 < -u ∧ -u < 0 ∧ -1 < -v ∧ -v < 0 ∧ -1 < -u + -v := ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
      rw [if_neg c1, if_neg c2, if_neg c3, if_pos c4]
    · unfold hat0Dy hat0Dt
      have c1 : ¬ (0 < -v ∧ 0 < -u ∧ -v + -u < 1) := by rintro ⟨_, _, _⟩; linarith
      have c2 : ¬ (-1 < -v ∧ -v < 0 ∧ 0 < -u ∧ -v + -u < 0) := by rintro ⟨_, _, _, _⟩; linarith
      have c3 : ¬ (0 < -v ∧ -v < 1 ∧ -1 < -u ∧ -u < 0 ∧ 0 < -v + -u) := by rintro ⟨_, _, _, _, _⟩; linarith
      have c4 : -1 < -v ∧ -v < 0 ∧ -1 < -u ∧ -u < 0 ∧ -1 < -v + -u := ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
      rw [if_neg c1, if_neg c2, if_neg c3, if_pos c4]
  · by_cases hp1 : p = (e.1, e.2 + 1)
    · subst hp1
      have hdu : du = 1 := by dsimp [du]; omega
      have hdv : dv = 0 := by dsimp [dv]; omega
      rw [hdu, hdv]; simp only [Int.cast_one, Int.cast_zero, zero_sub, hpe, ↓reduceIte]
      have hne2 : ¬ ((e.1, e.2 + 1) = (e.1 + 1, e.2)) := by intro h0; have := congrArg Prod.fst h0; dsimp at this; omega
      simp only [hne2, ↓reduceIte]
      refine ⟨by simpa using hat0_eq_pos_neg_high (by linarith) (by linarith) (by linarith) (by linarith : 0 ≤ (1 - u) + -v), ?_, ?_⟩
      · unfold hat0Dt
        have c1 : ¬ (0 < 1 - u ∧ 0 < -v ∧ 1 - u + -v < 1) := by rintro ⟨_, _, _⟩; linarith
        have c2 : ¬ (-1 < 1 - u ∧ 1 - u < 0 ∧ 0 < -v ∧ 1 - u + -v < 0) := by rintro ⟨_, _, _, _⟩; linarith
        have c3 : 0 < 1 - u ∧ 1 - u < 1 ∧ -1 < -v ∧ -v < 0 ∧ 0 < 1 - u + -v := ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
        rw [if_neg c1, if_neg c2, if_pos c3]
      · unfold hat0Dy hat0Dt
        have c1 : ¬ (0 < -v ∧ 0 < 1 - u ∧ -v + (1 - u) < 1) := by rintro ⟨_, _, _⟩; linarith
        have c2 : ¬ (-1 < -v ∧ -v < 0 ∧ 0 < 1 - u ∧ -v + (1 - u) < 0) := by rintro ⟨_, _, _, _⟩; linarith
        have c3 : ¬ (0 < -v ∧ -v < 1 ∧ -1 < 1 - u ∧ 1 - u < 0 ∧ 0 < -v + (1 - u)) := by rintro ⟨_, _, _, _, _⟩; linarith
        have c4 : ¬ (-1 < -v ∧ -v < 0 ∧ -1 < 1 - u ∧ 1 - u < 0 ∧ -1 < -v + (1 - u)) := by rintro ⟨_, _, _, _, _⟩; linarith
        rw [if_neg c1, if_neg c2, if_neg c3, if_neg c4]
    · by_cases hp2 : p = (e.1 + 1, e.2)
      · subst hp2
        have hdu : du = 0 := by dsimp [du]; omega
        have hdv : dv = 1 := by dsimp [dv]; omega
        rw [hdu, hdv]; simp only [Int.cast_zero, Int.cast_one, zero_sub, hpe, hp1, ↓reduceIte]
        refine ⟨by simpa using hat0_eq_neg_pos_high (by linarith) (by linarith) (by linarith) (by linarith : 0 ≤ -u + (1 - v)), ?_, ?_⟩
        · unfold hat0Dt
          have c1 : ¬ (0 < -u ∧ 0 < 1 - v ∧ -u + (1 - v) < 1) := by rintro ⟨_, _, _⟩; linarith
          have c2 : ¬ (-1 < -u ∧ -u < 0 ∧ 0 < 1 - v ∧ -u + (1 - v) < 0) := by rintro ⟨_, _, _, _⟩; linarith
          have c3 : ¬ (0 < -u ∧ -u < 1 ∧ -1 < 1 - v ∧ 1 - v < 0 ∧ 0 < -u + (1 - v)) := by rintro ⟨_, _, _, _, _⟩; linarith
          have c4 : ¬ (-1 < -u ∧ -u < 0 ∧ -1 < 1 - v ∧ 1 - v < 0 ∧ -1 < -u + (1 - v)) := by rintro ⟨_, _, _, _, _⟩; linarith
          rw [if_neg c1, if_neg c2, if_neg c3, if_neg c4]
        · unfold hat0Dy hat0Dt
          have c1 : ¬ (0 < 1 - v ∧ 0 < -u ∧ 1 - v + -u < 1) := by rintro ⟨_, _, _⟩; linarith
          have c2 : ¬ (-1 < 1 - v ∧ 1 - v < 0 ∧ 0 < -u ∧ 1 - v + -u < 0) := by rintro ⟨_, _, _, _⟩; linarith
          have c3 : 0 < 1 - v ∧ 1 - v < 1 ∧ -1 < -u ∧ -u < 0 ∧ 0 < 1 - v + -u := ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
          rw [if_neg c1, if_neg c2, if_pos c3]
      · simp only [hpe, hp1, hp2, ↓reduceIte]
        have hnot_open : ¬ (|(du : ℝ) - u| < 1 ∧ |(dv : ℝ) - v| < 1 ∧ |((du : ℝ) - u) + ((dv : ℝ) - v)| < 1) := by
          rintro ⟨h_a, h_b, h_c⟩
          obtain ⟨ha1, ha2⟩ := abs_lt.mp h_a
          obtain ⟨hb1, hb2⟩ := abs_lt.mp h_b
          obtain ⟨hc1, hc2⟩ := abs_lt.mp h_c
          have hdu_i : du = 0 ∨ du = 1 := by
            have h1' : (-1 : ℤ) < du := by exact_mod_cast (by linarith : (-1 : ℝ) < (du : ℝ))
            have h2' : du < 2 := by exact_mod_cast (by linarith : (du : ℝ) < 2)
            omega
          have hdv_i : dv = 0 ∨ dv = 1 := by
            have h1' : (-1 : ℤ) < dv := by exact_mod_cast (by linarith : (-1 : ℝ) < (dv : ℝ))
            have h2' : dv < 2 := by exact_mod_cast (by linarith : (dv : ℝ) < 2)
            omega
          rcases hdu_i with hdu0 | hdu1 <;> rcases hdv_i with hdv0 | hdv1
          · exact hpe (Prod.ext (by omega) (by omega))
          · exact hp2 (Prod.ext (by omega) (by omega))
          · exact hp1 (Prod.ext (by omega) (by omega))
          · rw [hdu1, hdv1] at hc2; push_cast at hc2; linarith
        refine ⟨?_, ?_, ?_⟩
        · unfold hat0; refine max_eq_left ?_
          have h1 : 1 ≤ max |(du : ℝ) - u| (max |(dv : ℝ) - v| |((du : ℝ) - u) + ((dv : ℝ) - v)|) := by
            by_contra hlt; push Not at hlt
            exact hnot_open ⟨(le_max_left _ _).trans_lt hlt,
              ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hlt,
              ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hlt⟩
          linarith
        · unfold hat0Dt
          split_ifs with c1 c2 c3 c4 <;> try rfl
          · exfalso; exact hnot_open ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
          · exfalso; exact hnot_open ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
          · exfalso; exact hnot_open ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
          · exfalso; exact hnot_open ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
        · unfold hat0Dy hat0Dt
          split_ifs with c1 c2 c3 c4 <;> try rfl
          · exfalso; exact hnot_open ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
          · exfalso; exact hnot_open ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
          · exfalso; exact hnot_open ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
          · exfalso; exact hnot_open ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

/-- Change of variables from `triLow h e` to `unitTri` (Jacobian `h²`) for continuous `f`. -/
private lemma setIntegral_triLow {h : ℝ} (hh : 0 < h) (e : ℤ × ℤ) {f : ℝ × ℝ → ℝ}
    (hf : Continuous f) :
    ∫ z in triLow h e, f z =
      h ^ 2 * ∫ w in unitTri, f ((w.1 + (e.1 : ℝ)) * h, (w.2 + (e.2 : ℝ)) * h) := by
  have h1d : ∀ (φ : ℝ → ℝ) (a : ℝ), ∫ t : ℝ, φ t = h * ∫ u : ℝ, φ ((u + a) * h) := fun φ a => by
    have hmul := Measure.integral_comp_mul_right φ h
    rw [abs_of_pos (inv_pos.mpr hh), smul_eq_mul] at hmul
    have h1 : ∫ t : ℝ, φ t = h * ∫ u : ℝ, φ (u * h) := by
      have := congrArg (h * ·) hmul
      rw [← mul_assoc, mul_inv_cancel₀ hh.ne', one_mul] at this
      exact this.symm
    rw [h1, ← integral_add_right_eq_self (μ := volume) (fun u => φ (u * h)) a]
  have htri_sub : triLow h e ⊆
      Set.Icc ((e.1 : ℝ) * h) (((e.1 : ℝ) + 1) * h) ×ˢ Set.Icc ((e.2 : ℝ) * h) (((e.2 : ℝ) + 1) * h) := by
    rintro ⟨t, y⟩ ⟨h1, h2, h3⟩
    have ht1 : (e.1 : ℝ) * h ≤ t := by have := (lt_div_iff₀ hh).mp (by linarith : (e.1 : ℝ) < t / h); linarith
    have ht2 : t ≤ ((e.1 : ℝ) + 1) * h := by have := (div_lt_iff₀ hh).mp (by linarith : t / h < (e.1 : ℝ) + 1); linarith
    have hy1 : (e.2 : ℝ) * h ≤ y := by have := (lt_div_iff₀ hh).mp (by linarith : (e.2 : ℝ) < y / h); linarith
    have hy2 : y ≤ ((e.2 : ℝ) + 1) * h := by have := (div_lt_iff₀ hh).mp (by linarith : y / h < (e.2 : ℝ) + 1); linarith
    exact ⟨⟨ht1, ht2⟩, ⟨hy1, hy2⟩⟩
  have hunit_sub : unitTri ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
    rintro ⟨u, v⟩ ⟨h1, h2, h3⟩; exact ⟨⟨h1.le, by linarith⟩, ⟨h2.le, by linarith⟩⟩
  have hint_ind : Integrable ((triLow h e).indicator f) :=
    ((hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set htri_sub).integrable_indicator
      (measurableSet_triLow h e)
  have hf_comp : Continuous (fun w : ℝ × ℝ => f ((w.1 + (e.1 : ℝ)) * h, (w.2 + (e.2 : ℝ)) * h)) :=
    hf.comp (((continuous_fst.add continuous_const).mul continuous_const).prodMk
      ((continuous_snd.add continuous_const).mul continuous_const))
  have hint_unit : Integrable (unitTri.indicator fun w : ℝ × ℝ =>
      f ((w.1 + (e.1 : ℝ)) * h, (w.2 + (e.2 : ℝ)) * h)) :=
    ((hf_comp.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hunit_sub).integrable_indicator
      measurableSet_unitTri
  have hind_mem : ∀ u v : ℝ,
      ((u + (e.1 : ℝ)) * h, (v + (e.2 : ℝ)) * h) ∈ triLow h e ↔ (u, v) ∈ unitTri := fun u v => by
    simp only [triLow, unitTri, Set.mem_setOf_eq, mul_div_cancel_right₀ _ hh.ne', add_sub_cancel_right]
  rw [← integral_indicator (measurableSet_triLow h e), ← integral_indicator measurableSet_unitTri,
    Measure.volume_eq_prod, integral_prod _ hint_ind, integral_prod _ hint_unit]
  rw [h1d (fun t => ∫ y : ℝ, (triLow h e).indicator f (t, y)) (e.1 : ℝ)]
  have hinner : ∀ u : ℝ, ∫ y : ℝ, (triLow h e).indicator f ((u + (e.1 : ℝ)) * h, y) =
      h * ∫ v : ℝ, unitTri.indicator (fun w : ℝ × ℝ => f ((w.1 + (e.1 : ℝ)) * h, (w.2 + (e.2 : ℝ)) * h)) (u, v) := fun u => by
    rw [h1d (fun y => (triLow h e).indicator f ((u + (e.1 : ℝ)) * h, y)) (e.2 : ℝ)]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    dsimp only
    by_cases hmem : (u, v) ∈ unitTri
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem ((hind_mem u v).mpr hmem)]
    · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem (fun h' => hmem ((hind_mem u v).mp h'))]
  simp_rw [hinner, integral_const_mul]
  ring

/-- Change of variables from `triHigh h e` to `unitTri` (Jacobian `h²`) for continuous `f`. -/
private lemma setIntegral_triHigh {h : ℝ} (hh : 0 < h) (e : ℤ × ℤ) {f : ℝ × ℝ → ℝ}
    (hf : Continuous f) :
    ∫ z in triHigh h e, f z =
      h ^ 2 * ∫ w in unitTri, f ((((e.1 : ℝ) + 1) - w.1) * h, (((e.2 : ℝ) + 1) - w.2) * h) := by
  have h1d : ∀ (φ : ℝ → ℝ) (a : ℝ), ∫ t : ℝ, φ t = h * ∫ u : ℝ, φ ((a - u) * h) := fun φ a => by
    have hmul := Measure.integral_comp_mul_right φ h
    rw [abs_of_pos (inv_pos.mpr hh), smul_eq_mul] at hmul
    have h1 : ∫ t : ℝ, φ t = h * ∫ u : ℝ, φ (u * h) := by
      have := congrArg (h * ·) hmul
      rw [← mul_assoc, mul_inv_cancel₀ hh.ne', one_mul] at this
      exact this.symm
    have hsub := (Measure.measurePreserving_sub_left (volume : Measure ℝ) a).integral_comp'
      (f := MeasurableEquiv.subLeft a) (fun u => φ (u * h))
    rw [h1, ← hsub]; rfl
  have htri_sub : triHigh h e ⊆
      Set.Icc ((e.1 : ℝ) * h) (((e.1 : ℝ) + 1) * h) ×ˢ Set.Icc ((e.2 : ℝ) * h) (((e.2 : ℝ) + 1) * h) := by
    rintro ⟨t, y⟩ ⟨h1, h2, h3⟩
    have ht1 : (e.1 : ℝ) * h ≤ t := by have := (lt_div_iff₀ hh).mp (by linarith : (e.1 : ℝ) < t / h); linarith
    have ht2 : t ≤ ((e.1 : ℝ) + 1) * h := by have := (div_lt_iff₀ hh).mp (by linarith : t / h < (e.1 : ℝ) + 1); linarith
    have hy1 : (e.2 : ℝ) * h ≤ y := by have := (lt_div_iff₀ hh).mp (by linarith : (e.2 : ℝ) < y / h); linarith
    have hy2 : y ≤ ((e.2 : ℝ) + 1) * h := by have := (div_lt_iff₀ hh).mp (by linarith : y / h < (e.2 : ℝ) + 1); linarith
    exact ⟨⟨ht1, ht2⟩, ⟨hy1, hy2⟩⟩
  have hunit_sub : unitTri ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
    rintro ⟨u, v⟩ ⟨h1, h2, h3⟩; exact ⟨⟨h1.le, by linarith⟩, ⟨h2.le, by linarith⟩⟩
  have hint_ind : Integrable ((triHigh h e).indicator f) :=
    ((hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set htri_sub).integrable_indicator
      (measurableSet_triHigh h e)
  have hf_comp : Continuous (fun w : ℝ × ℝ => f ((((e.1 : ℝ) + 1) - w.1) * h, (((e.2 : ℝ) + 1) - w.2) * h)) :=
    hf.comp (((continuous_const.sub continuous_fst).mul continuous_const).prodMk
      ((continuous_const.sub continuous_snd).mul continuous_const))
  have hint_unit : Integrable (unitTri.indicator fun w : ℝ × ℝ =>
      f ((((e.1 : ℝ) + 1) - w.1) * h, (((e.2 : ℝ) + 1) - w.2) * h)) :=
    ((hf_comp.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hunit_sub).integrable_indicator
      measurableSet_unitTri
  have hind_mem : ∀ u v : ℝ,
      ((((e.1 : ℝ) + 1) - u) * h, (((e.2 : ℝ) + 1) - v) * h) ∈ triHigh h e ↔ (u, v) ∈ unitTri := fun u v => by
    simp only [triHigh, unitTri, Set.mem_setOf_eq, mul_div_cancel_right₀ _ hh.ne', sub_sub_cancel]
  rw [← integral_indicator (measurableSet_triHigh h e), ← integral_indicator measurableSet_unitTri,
    Measure.volume_eq_prod, integral_prod _ hint_ind, integral_prod _ hint_unit]
  rw [h1d (fun t => ∫ y : ℝ, (triHigh h e).indicator f (t, y)) ((e.1 : ℝ) + 1)]
  have hinner : ∀ u : ℝ, ∫ y : ℝ, (triHigh h e).indicator f ((((e.1 : ℝ) + 1) - u) * h, y) =
      h * ∫ v : ℝ, unitTri.indicator (fun w : ℝ × ℝ => f ((((e.1 : ℝ) + 1) - w.1) * h, (((e.2 : ℝ) + 1) - w.2) * h)) (u, v) := fun u => by
    rw [h1d (fun y => (triHigh h e).indicator f ((((e.1 : ℝ) + 1) - u) * h, y)) ((e.2 : ℝ) + 1)]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    dsimp only
    by_cases hmem : (u, v) ∈ unitTri
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem ((hind_mem u v).mpr hmem)]
    · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem (fun h' => hmem ((hind_mem u v).mp h'))]
  simp_rw [hinner, integral_const_mul]
  ring

/-- Decomposition of an integral on `ℝ × ℝ` supported inside `[-M h, (M+1) h]²` into the disjoint
open triangles `triLow h e` and `triHigh h e` for `e ∈ Icc (-M) M ×ˢ Icc (-M) M`. -/
private lemma integral_eq_sum_mesh_triangles {h : ℝ} (hh : 0 < h) (M : ℕ) {F : ℝ × ℝ → ℝ}
    (hF : Integrable F)
    (hsupp : ∀ z : ℝ × ℝ, (z.1 < -(M : ℝ) * h ∨ ((M : ℝ) + 1) * h < z.1 ∨
        z.2 < -(M : ℝ) * h ∨ ((M : ℝ) + 1) * h < z.2) → F z = 0) :
    ∫ z : ℝ × ℝ, F z =
      ∑ e ∈ (Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ)),
        ((∫ z in triLow h e, F z) + (∫ z in triHigh h e, F z)) := by
  let B := Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ)
  -- Almost every point z ∈ ℝ × ℝ avoids all grid lines z.1 = k h, z.2 = k h, z.1 + z.2 = k h!
  have hae_x : ∀ᵐ z : ℝ × ℝ ∂volume, ∀ i ∈ Finset.Icc (-(M : ℤ)) ((M : ℤ) + 1), z.1 ≠ (i : ℝ) * h :=
    (Finset.eventually_all _).mpr fun i _ => ae_ne_line_fst ((i : ℝ) * h)
  have hae_y : ∀ᵐ z : ℝ × ℝ ∂volume, ∀ j ∈ Finset.Icc (-(M : ℤ)) ((M : ℤ) + 1), z.2 ≠ (j : ℝ) * h :=
    (Finset.eventually_all _).mpr fun j _ => ae_ne_line_snd ((j : ℝ) * h)
  have hae_d : ∀ᵐ z : ℝ × ℝ ∂volume, ∀ k ∈ Finset.Icc (-2 * (M : ℤ) - 2) (2 * (M : ℤ) + 2),
      z.1 + z.2 ≠ (k : ℝ) * h :=
    (Finset.eventually_all _).mpr fun k _ => ae_ne_line_add ((k : ℝ) * h)
  have hae_eq : ∀ᵐ z : ℝ × ℝ ∂volume,
      F z = ∑ e ∈ B, ((triLow h e).indicator F z + (triHigh h e).indicator F z) := by
    filter_upwards [hae_x, hae_y, hae_d] with z hzx hzy hzd
    -- Check if z lies in the box [-(M)h, (M+1)h]^2
    by_cases hbox : -(M : ℝ) * h ≤ z.1 ∧ z.1 ≤ ((M : ℝ) + 1) * h ∧
        -(M : ℝ) * h ≤ z.2 ∧ z.2 ≤ ((M : ℝ) + 1) * h
    · set i : ℤ := ⌊z.1 / h⌋
      set j : ℤ := ⌊z.2 / h⌋
      have hi_lo : -(M : ℤ) ≤ i := Int.le_floor.mpr (by rw [le_div_iff₀ hh]; push_cast; linarith [hbox.1])
      have hi_hi : i ≤ (M : ℤ) := by
        have hlt : z.1 / h < ((M : ℤ) + 1 : ℤ) := by
          have hne := hzx ((M : ℤ) + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
          have hlt' : z.1 < (((M : ℤ) + 1 : ℤ) : ℝ) * h := lt_of_le_of_ne (by push_cast; exact hbox.2.1) hne
          exact (div_lt_iff₀ hh).mpr hlt'
        have := Int.floor_lt.mpr hlt; omega
      have hj_lo : -(M : ℤ) ≤ j := Int.le_floor.mpr (by rw [le_div_iff₀ hh]; push_cast; linarith [hbox.2.2.1])
      have hj_hi : j ≤ (M : ℤ) := by
        have hlt : z.2 / h < ((M : ℤ) + 1 : ℤ) := by
          have hne := hzy ((M : ℤ) + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
          have hlt' : z.2 < (((M : ℤ) + 1 : ℤ) : ℝ) * h := lt_of_le_of_ne (by push_cast; exact hbox.2.2.2) hne
          exact (div_lt_iff₀ hh).mpr hlt'
        have := Int.floor_lt.mpr hlt; omega
      have he_mem : (i, j) ∈ B := Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hi_lo, hi_hi⟩, Finset.mem_Icc.mpr ⟨hj_lo, hj_hi⟩⟩
      have hu_pos : 0 < z.1 / h - (i : ℝ) := by
        have hle : (i : ℝ) ≤ z.1 / h := Int.floor_le _
        have hne : z.1 / h ≠ (i : ℝ) := fun h0 => hzx i (Finset.mem_Icc.mpr ⟨hi_lo, by omega⟩) ((div_eq_iff hh.ne').mp h0)
        exact lt_of_le_of_ne (by linarith) (by intro h0; exact hne (by linarith))
      have hu_lt1 : z.1 / h - (i : ℝ) < 1 := by linarith [Int.lt_floor_add_one (z.1 / h)]
      have hv_pos : 0 < z.2 / h - (j : ℝ) := by
        have hle : (j : ℝ) ≤ z.2 / h := Int.floor_le _
        have hne : z.2 / h ≠ (j : ℝ) := fun h0 => hzy j (Finset.mem_Icc.mpr ⟨hj_lo, by omega⟩) ((div_eq_iff hh.ne').mp h0)
        exact lt_of_le_of_ne (by linarith) (by intro h0; exact hne (by linarith))
      have hv_lt1 : z.2 / h - (j : ℝ) < 1 := by linarith [Int.lt_floor_add_one (z.2 / h)]
      have hdiag_ne : (z.1 / h - (i : ℝ)) + (z.2 / h - (j : ℝ)) ≠ 1 := by
        intro h0
        have h1 : z.1 + z.2 = (((i + j + 1 : ℤ) : ℝ)) * h := by
          have : (z.1 + z.2) / h = ((i + j + 1 : ℤ) : ℝ) := by rw [add_div]; push_cast; linarith
          exact (div_eq_iff hh.ne').mp this
        exact hzd (i + j + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) h1
      -- For every e ≠ (i, j), z ∉ triLow h e and z ∉ triHigh h e!
      have hother : ∀ e ∈ B, e ≠ (i, j) → z ∉ triLow h e ∧ z ∉ triHigh h e := by
        intro e _ hne
        have hcell : ∀ (h1 : (e.1 : ℝ) < z.1 / h ∧ z.1 / h < (e.1 : ℝ) + 1)
            (h2 : (e.2 : ℝ) < z.2 / h ∧ z.2 / h < (e.2 : ℝ) + 1), False := by
          intro h1 h2
          have hi_eq : e.1 = i := (Int.floor_eq_iff.mpr ⟨h1.1.le, h1.2⟩).symm
          have hj_eq : e.2 = j := (Int.floor_eq_iff.mpr ⟨h2.1.le, h2.2⟩).symm
          exact hne (Prod.ext hi_eq hj_eq)
        exact ⟨fun ⟨a, b, c⟩ => hcell ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩,
          fun ⟨a, b, c⟩ => hcell ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩⟩
      rw [Finset.sum_eq_single (i, j)
        (fun e he hne => by
          rw [Set.indicator_of_notMem (hother e he hne).1, Set.indicator_of_notMem (hother e he hne).2, add_zero])
        (fun h => absurd he_mem h)]
      rcases lt_or_gt_of_ne hdiag_ne with hlt | hgt
      · have hL : z ∈ triLow h (i, j) := ⟨hu_pos, hv_pos, hlt⟩
        have hH : z ∉ triHigh h (i, j) := fun ⟨_, _, h3⟩ => by linarith
        rw [Set.indicator_of_mem hL, Set.indicator_of_notMem hH, add_zero]
      · have hL : z ∉ triLow h (i, j) := fun ⟨_, _, h3⟩ => by linarith
        have hH : z ∈ triHigh h (i, j) := ⟨by linarith, by linarith, by linarith⟩
        rw [Set.indicator_of_notMem hL, Set.indicator_of_mem hH, zero_add]
    · have hout : z.1 < -(M : ℝ) * h ∨ ((M : ℝ) + 1) * h < z.1 ∨
          z.2 < -(M : ℝ) * h ∨ ((M : ℝ) + 1) * h < z.2 := by
        by_contra hnot; push Not at hnot; exact hbox ⟨hnot.1, hnot.2.1, hnot.2.2.1, hnot.2.2.2⟩
      have hFz0 : F z = 0 := hsupp z hout
      rw [hFz0]; symm; refine Finset.sum_eq_zero fun e _ => ?_
      by_cases h1 : z ∈ triLow h e <;> by_cases h2 : z ∈ triHigh h e <;> simp [h1, h2, hFz0]
  have hint_e : ∀ e ∈ B, Integrable (fun z => (triLow h e).indicator F z + (triHigh h e).indicator F z) := fun e _ =>
    (hF.integrableOn.integrable_indicator (measurableSet_triLow h e)).add
      (hF.integrableOn.integrable_indicator (measurableSet_triHigh h e))
  rw [integral_congr_ae hae_eq, integral_finset_sum' B hint_e]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [integral_add (hF.integrableOn.integrable_indicator (measurableSet_triLow h e))
      (hF.integrableOn.integrable_indicator (measurableSet_triHigh h e)),
    integral_indicator (measurableSet_triLow h e), integral_indicator (measurableSet_triHigh h e)]

/-- Exact stiffness, exact mass, and vertex-lumped mass bilinear forms for P1 functions. -/
def p1Stiff (h : ℝ) (S : Finset GridVertex) (c₁ c₂ : GridVertex → ℝ) : ℝ :=
  ∫ q : SlabPoint 1, (p1Dt h S c₁ q * p1Dt h S c₂ q + p1Dy h S c₁ q * p1Dy h S c₂ q)

def p1MassEx (h : ℝ) (S : Finset GridVertex) (c₁ c₂ : GridVertex → ℝ) : ℝ :=
  ∫ q : SlabPoint 1, p1Val h S c₁ q * p1Val h S c₂ q

def p1MassVert (h : ℝ) (S : Finset GridVertex) (c₁ c₂ : GridVertex → ℝ) : ℝ :=
  h ^ 2 * ∑ p ∈ S, c₁ p * c₂ p

/-- Exact evaluation of `p1Stiff`, `p1MassEx`, and `p1MassVert` over a covering cell box `B_M`
for coefficient vectors `c₁, c₂ : GridVertex → ℝ` vanishing outside `S`, using `gridExt`. -/
private lemma p1_forms_cell_decomp {h : ℝ} (hh : 0 < h) (S : Finset GridVertex)
    (M : ℕ) (hSM : ∀ p ∈ S, (p.1 : ℤ) ≤ (M : ℤ) - 1 ∧
      -(M : ℤ) + 1 ≤ p.2 ∧ p.2 ≤ (M : ℤ) - 1)
    (c₁ c₂ : GridVertex → ℝ) (hc₁ : ∀ p, p ∉ S → c₁ p = 0) (hc₂ : ∀ p, p ∉ S → c₂ p = 0) :
    let B := Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ)
    let g₁ := gridExt c₁
    let g₂ := gridExt c₂
    p1Stiff h S c₁ c₂ = ∑ e ∈ B,
      (((g₁ (e.1 + 1, e.2) - g₁ e) * (g₂ (e.1 + 1, e.2) - g₂ e) +
        (g₁ (e.1, e.2 + 1) - g₁ e) * (g₂ (e.1, e.2 + 1) - g₂ e)) / 2 +
       ((g₁ (e.1 + 1, e.2 + 1) - g₁ (e.1, e.2 + 1)) * (g₂ (e.1 + 1, e.2 + 1) - g₂ (e.1, e.2 + 1)) +
        (g₁ (e.1 + 1, e.2 + 1) - g₁ (e.1 + 1, e.2)) * (g₂ (e.1 + 1, e.2 + 1) - g₂ (e.1 + 1, e.2))) / 2) ∧
    p1MassEx h S c₁ c₂ = ∑ e ∈ B,
      ((h ^ 2 / 24) * (2 * g₁ e * g₂ e + 2 * g₁ (e.1 + 1, e.2) * g₂ (e.1 + 1, e.2) +
          2 * g₁ (e.1, e.2 + 1) * g₂ (e.1, e.2 + 1) +
          g₁ e * g₂ (e.1 + 1, e.2) + g₁ (e.1 + 1, e.2) * g₂ e +
          g₁ e * g₂ (e.1, e.2 + 1) + g₁ (e.1, e.2 + 1) * g₂ e +
          g₁ (e.1 + 1, e.2) * g₂ (e.1, e.2 + 1) + g₁ (e.1, e.2 + 1) * g₂ (e.1 + 1, e.2)) +
       (h ^ 2 / 24) * (2 * g₁ (e.1 + 1, e.2 + 1) * g₂ (e.1 + 1, e.2 + 1) +
          2 * g₁ (e.1, e.2 + 1) * g₂ (e.1, e.2 + 1) +
          2 * g₁ (e.1 + 1, e.2) * g₂ (e.1 + 1, e.2) +
          g₁ (e.1 + 1, e.2 + 1) * g₂ (e.1, e.2 + 1) + g₁ (e.1, e.2 + 1) * g₂ (e.1 + 1, e.2 + 1) +
          g₁ (e.1 + 1, e.2 + 1) * g₂ (e.1 + 1, e.2) + g₁ (e.1 + 1, e.2) * g₂ (e.1 + 1, e.2 + 1) +
          g₁ (e.1, e.2 + 1) * g₂ (e.1 + 1, e.2) + g₁ (e.1 + 1, e.2) * g₂ (e.1, e.2 + 1))) ∧
    p1MassVert h S c₁ c₂ = ∑ e ∈ B,
      ((h ^ 2 / 6) * (g₁ e * g₂ e + g₁ (e.1 + 1, e.2) * g₂ (e.1 + 1, e.2) +
          g₁ (e.1, e.2 + 1) * g₂ (e.1, e.2 + 1)) +
       (h ^ 2 / 6) * (g₁ (e.1 + 1, e.2 + 1) * g₂ (e.1 + 1, e.2 + 1) +
          g₁ (e.1, e.2 + 1) * g₂ (e.1, e.2 + 1) +
          g₁ (e.1 + 1, e.2) * g₂ (e.1 + 1, e.2))) := by
  intro B g₁ g₂
  let emb : GridVertex → ℤ × ℤ := fun p => ((p.1 : ℤ), p.2)
  have hemb_inj : Function.Injective emb := fun p q h0 => by
    have hf := congrArg Prod.fst h0; have hs := congrArg Prod.snd h0
    dsimp [emb] at hf hs; exact Prod.ext (by exact_mod_cast hf) hs
  let SZ : Finset (ℤ × ℤ) := S.image emb
  have hSZ_sum : ∀ (c : GridVertex → ℝ) (f : ℤ × ℤ → ℝ),
      ∑ p ∈ S, c p * f (emb p) = ∑ p ∈ SZ, gridExt c p * f p := fun c f => by
    rw [Finset.sum_image (fun p _ q _ h0 => hemb_inj h0)]
    refine Finset.sum_congr rfl fun p _ => by rw [gridExt_of_nat]
  have hSZ_supp : ∀ (c : GridVertex → ℝ), (∀ p, p ∉ S → c p = 0) →
      ∀ p : ℤ × ℤ, p ∉ SZ → gridExt c p = 0 := fun c hc p hp => by
    unfold gridExt; split_ifs with h0
    · apply hc (p.1.toNat, p.2); intro hmem; apply hp
      exact Finset.mem_image.mpr ⟨(p.1.toNat, p.2), hmem, Prod.ext (Int.toNat_of_nonneg h0) rfl⟩
    · rfl
  have hval_low : ∀ (c : GridVertex → ℝ), (∀ p, p ∉ S → c p = 0) → ∀ (e : ℤ × ℤ) z, z ∈ triLow h e →
      let u := z.1 / h - (e.1 : ℝ)
      let v := z.2 / h - (e.2 : ℝ)
      (∑ p ∈ S, c p * hat0 (z.1 / h - (p.1 : ℝ)) (z.2 / h - (p.2 : ℝ))) =
        gridExt c e * (1 - u - v) + gridExt c (e.1 + 1, e.2) * u + gridExt c (e.1, e.2 + 1) * v ∧
      (∑ p ∈ S, c p * (h⁻¹ * hat0Dt (z.1 / h - (p.1 : ℝ)) (z.2 / h - (p.2 : ℝ)))) =
        h⁻¹ * (gridExt c (e.1 + 1, e.2) - gridExt c e) ∧
      (∑ p ∈ S, c p * (h⁻¹ * hat0Dy (z.1 / h - (p.1 : ℝ)) (z.2 / h - (p.2 : ℝ)))) =
        h⁻¹ * (gridExt c (e.1, e.2 + 1) - gridExt c e) := by
    intro c hc e z hz u v
    have hsum3 : ∀ (f : ℤ × ℤ → ℝ),
        (∀ p : ℤ × ℤ, p ≠ e → p ≠ (e.1 + 1, e.2) → p ≠ (e.1, e.2 + 1) → f p = 0) →
        ∑ p ∈ S, c p * f (emb p) = gridExt c e * f e + gridExt c (e.1 + 1, e.2) * f (e.1 + 1, e.2) +
          gridExt c (e.1, e.2 + 1) * f (e.1, e.2 + 1) := by
      intro f hf
      rw [hSZ_sum c f]
      let T3 : Finset (ℤ × ℤ) := {e, (e.1 + 1, e.2), (e.1, e.2 + 1)}
      have hsub : ∑ p ∈ SZ, gridExt c p * f p = ∑ p ∈ SZ ∪ T3, gridExt c p * f p :=
        Finset.sum_subset Finset.subset_union_left fun p _ hp => by rw [hSZ_supp c hc p hp, zero_mul]
      rw [hsub]
      have hsub2 : ∑ p ∈ SZ ∪ T3, gridExt c p * f p = ∑ p ∈ T3, gridExt c p * f p := by
        symm; refine Finset.sum_subset Finset.subset_union_right fun p _ hp => ?_
        rw [hf p (fun h0 => hp (by simp [T3, h0])) (fun h0 => hp (by simp [T3, h0]))
          (fun h0 => hp (by simp [T3, h0])), mul_zero]
      rw [hsub2]
      have hne1 : e ≠ (e.1 + 1, e.2) := fun h0 => by have := congrArg Prod.fst h0; dsimp at this; omega
      have hne2 : e ≠ (e.1, e.2 + 1) := fun h0 => by have := congrArg Prod.snd h0; dsimp at this; omega
      have hne3 : (e.1 + 1, e.2) ≠ (e.1, e.2 + 1) := fun h0 => by have := congrArg Prod.fst h0; dsimp at this; omega
      simp [T3, hne1, hne2, hne3]; ring
    refine ⟨?_, ?_, ?_⟩
    · have h0 := hsum3 (fun p => hat0 (z.1 / h - (p.1 : ℝ)) (z.2 / h - (p.2 : ℝ)))
        (fun p h1 h2 h3 => by rw [(hat_on_triLow hh e p hz).1]; simp [h1, h2, h3])
      have hrew : ∑ p ∈ S, c p * hat0 (z.1 / h - (p.1 : ℝ)) (z.2 / h - (p.2 : ℝ)) =
          ∑ p ∈ S, c p * hat0 (z.1 / h - ((emb p).1 : ℝ)) (z.2 / h - ((emb p).2 : ℝ)) := by
        refine Finset.sum_congr rfl fun p _ => by simp [emb]
      rw [hrew, h0]
      have ha := (hat_on_triLow hh e e hz).1
      have hb := (hat_on_triLow hh e (e.1 + 1, e.2) hz).1
      have hc' := (hat_on_triLow hh e (e.1, e.2 + 1) hz).1
      have hne1 : (e.1 + 1, e.2) ≠ e := fun h0 => by have := congrArg Prod.fst h0; dsimp at this; omega
      have hne2 : (e.1, e.2 + 1) ≠ e := fun h0 => by have := congrArg Prod.snd h0; dsimp at this; omega
      have hne3 : (e.1, e.2 + 1) ≠ (e.1 + 1, e.2) := fun h0 => by have := congrArg Prod.fst h0; dsimp at this; omega
      simp only [↓reduceIte, hne1, hne2, hne3] at ha hb hc'
      rw [ha, hb, hc']
    · have h0 := hsum3 (fun p => h⁻¹ * hat0Dt (z.1 / h - (p.1 : ℝ)) (z.2 / h - (p.2 : ℝ)))
        (fun p h1 h2 _ => by rw [(hat_on_triLow hh e p hz).2.1]; simp [h1, h2])
      have hrew : ∑ p ∈ S, c p * (h⁻¹ * hat0Dt (z.1 / h - (p.1 : ℝ)) (z.2 / h - (p.2 : ℝ))) =
          ∑ p ∈ S, c p * (h⁻¹ * hat0Dt (z.1 / h - ((emb p).1 : ℝ)) (z.2 / h - ((emb p).2 : ℝ))) := by
        refine Finset.sum_congr rfl fun p _ => by simp [emb]
      rw [hrew, h0]
      have ha := (hat_on_triLow hh e e hz).2.1
      have hb := (hat_on_triLow hh e (e.1 + 1, e.2) hz).2.1
      have hc' := (hat_on_triLow hh e (e.1, e.2 + 1) hz).2.1
      have hne1 : (e.1 + 1, e.2) ≠ e := fun h0 => by have := congrArg Prod.fst h0; dsimp at this; omega
      have hne2 : (e.1, e.2 + 1) ≠ e := fun h0 => by have := congrArg Prod.snd h0; dsimp at this; omega
      have hne3 : (e.1, e.2 + 1) ≠ (e.1 + 1, e.2) := fun h0 => by have := congrArg Prod.fst h0; dsimp at this; omega
      simp only [↓reduceIte, hne1, hne2, hne3] at ha hb hc'
      rw [ha, hb, hc']; ring
    · have h0 := hsum3 (fun p => h⁻¹ * hat0Dy (z.1 / h - (p.1 : ℝ)) (z.2 / h - (p.2 : ℝ)))
        (fun p h1 _ h3 => by rw [(hat_on_triLow hh e p hz).2.2]; simp [h1, h3])
      have hrew : ∑ p ∈ S, c p * (h⁻¹ * hat0Dy (z.1 / h - (p.1 : ℝ)) (z.2 / h - (p.2 : ℝ))) =
          ∑ p ∈ S, c p * (h⁻¹ * hat0Dy (z.1 / h - ((emb p).1 : ℝ)) (z.2 / h - ((emb p).2 : ℝ))) := by
        refine Finset.sum_congr rfl fun p _ => by simp [emb]
      rw [hrew, h0]
      have ha := (hat_on_triLow hh e e hz).2.2
      have hb := (hat_on_triLow hh e (e.1 + 1, e.2) hz).2.2
      have hc' := (hat_on_triLow hh e (e.1, e.2 + 1) hz).2.2
      have hne1 : (e.1 + 1, e.2) ≠ e := fun h0 => by have := congrArg Prod.fst h0; dsimp at this; omega
      have hne2 : (e.1, e.2 + 1) ≠ e := fun h0 => by have := congrArg Prod.snd h0; dsimp at this; omega
      have hne3 : (e.1 + 1, e.2) ≠ (e.1, e.2 + 1) := fun h0 => by have := congrArg Prod.fst h0; dsimp at this; omega
      simp only [↓reduceIte, hne1, hne2, hne3] at ha hb hc'
      rw [ha, hb, hc']; ring
  have hval_high : ∀ (c : GridVertex → ℝ), (∀ p, p ∉ S → c p = 0) → ∀ (e : ℤ × ℤ) z, z ∈ triHigh h e →
      let u := ((e.1 : ℝ) + 1) - z.1 / h
      let v := ((e.2 : ℝ) + 1) - z.2 / h
      (∑ p ∈ S, c p * hat0 (z.1 / h - (p.1 : ℝ)) (z.2 / h - (p.2 : ℝ))) =
        gridExt c (e.1 + 1, e.2 + 1) * (1 - u - v) + gridExt c (e.1, e.2 + 1) * u + gridExt c (e.1 + 1, e.2) * v ∧
      (∑ p ∈ S, c p * (h⁻¹ * hat0Dt (z.1 / h - (p.1 : ℝ)) (z.2 / h - (p.2 : ℝ)))) =
        h⁻¹ * (gridExt c (e.1 + 1, e.2 + 1) - gridExt c (e.1, e.2 + 1)) ∧
      (∑ p ∈ S, c p * (h⁻¹ * hat0Dy (z.1 / h - (p.1 : ℝ)) (z.2 / h - (p.2 : ℝ)))) =
        h⁻¹ * (gridExt c (e.1 + 1, e.2 + 1) - gridExt c (e.1 + 1, e.2)) := by
    intro c hc e z hz u v
    have hsum3 : ∀ (f : ℤ × ℤ → ℝ),
        (∀ p : ℤ × ℤ, p ≠ (e.1 + 1, e.2 + 1) → p ≠ (e.1, e.2 + 1) → p ≠ (e.1 + 1, e.2) → f p = 0) →
        ∑ p ∈ S, c p * f (emb p) = gridExt c (e.1 + 1, e.2 + 1) * f (e.1 + 1, e.2 + 1) +
          gridExt c (e.1, e.2 + 1) * f (e.1, e.2 + 1) + gridExt c (e.1 + 1, e.2) * f (e.1 + 1, e.2) := by
      intro f hf
      rw [hSZ_sum c f]
      let T3 : Finset (ℤ × ℤ) := {(e.1 + 1, e.2 + 1), (e.1, e.2 + 1), (e.1 + 1, e.2)}
      have hsub : ∑ p ∈ SZ, gridExt c p * f p = ∑ p ∈ SZ ∪ T3, gridExt c p * f p :=
        Finset.sum_subset Finset.subset_union_left fun p _ hp => by rw [hSZ_supp c hc p hp, zero_mul]
      rw [hsub]
      have hsub2 : ∑ p ∈ SZ ∪ T3, gridExt c p * f p = ∑ p ∈ T3, gridExt c p * f p := by
        symm; refine Finset.sum_subset Finset.subset_union_right fun p _ hp => ?_
        rw [hf p (fun h0 => hp (by simp [T3, h0])) (fun h0 => hp (by simp [T3, h0]))
          (fun h0 => hp (by simp [T3, h0])), mul_zero]
      rw [hsub2]
      have hne1 : (e.1 + 1, e.2 + 1) ≠ (e.1, e.2 + 1) := fun h0 => by have := congrArg Prod.fst h0; dsimp at this; omega
      have hne2 : (e.1 + 1, e.2 + 1) ≠ (e.1 + 1, e.2) := fun h0 => by have := congrArg Prod.snd h0; dsimp at this; omega
      have hne3 : (e.1, e.2 + 1) ≠ (e.1 + 1, e.2) := fun h0 => by have := congrArg Prod.fst h0; dsimp at this; omega
      simp [T3, hne1, hne2, hne3]; ring
    refine ⟨?_, ?_, ?_⟩
    · have h0 := hsum3 (fun p => hat0 (z.1 / h - (p.1 : ℝ)) (z.2 / h - (p.2 : ℝ)))
        (fun p h1 h2 h3 => by rw [(hat_on_triHigh hh e p hz).1]; simp [h1, h2, h3])
      have hrew : ∑ p ∈ S, c p * hat0 (z.1 / h - (p.1 : ℝ)) (z.2 / h - (p.2 : ℝ)) =
          ∑ p ∈ S, c p * hat0 (z.1 / h - ((emb p).1 : ℝ)) (z.2 / h - ((emb p).2 : ℝ)) := by
        refine Finset.sum_congr rfl fun p _ => by simp [emb]
      rw [hrew, h0]
      have ha := (hat_on_triHigh hh e (e.1 + 1, e.2 + 1) hz).1
      have hb := (hat_on_triHigh hh e (e.1, e.2 + 1) hz).1
      have hc' := (hat_on_triHigh hh e (e.1 + 1, e.2) hz).1
      have hne1 : (e.1, e.2 + 1) ≠ (e.1 + 1, e.2 + 1) := fun h0 => by have := congrArg Prod.fst h0; dsimp at this; omega
      have hne2 : (e.1 + 1, e.2) ≠ (e.1 + 1, e.2 + 1) := fun h0 => by have := congrArg Prod.snd h0; dsimp at this; omega
      have hne3 : (e.1 + 1, e.2) ≠ (e.1, e.2 + 1) := fun h0 => by have := congrArg Prod.fst h0; dsimp at this; omega
      simp only [↓reduceIte, hne1, hne2, hne3] at ha hb hc'
      rw [ha, hb, hc']
    · have h0 := hsum3 (fun p => h⁻¹ * hat0Dt (z.1 / h - (p.1 : ℝ)) (z.2 / h - (p.2 : ℝ)))
        (fun p h1 h2 _ => by rw [(hat_on_triHigh hh e p hz).2.1]; simp [h1, h2])
      have hrew : ∑ p ∈ S, c p * (h⁻¹ * hat0Dt (z.1 / h - (p.1 : ℝ)) (z.2 / h - (p.2 : ℝ))) =
          ∑ p ∈ S, c p * (h⁻¹ * hat0Dt (z.1 / h - ((emb p).1 : ℝ)) (z.2 / h - ((emb p).2 : ℝ))) := by
        refine Finset.sum_congr rfl fun p _ => by simp [emb]
      rw [hrew, h0]
      have ha := (hat_on_triHigh hh e (e.1 + 1, e.2 + 1) hz).2.1
      have hb := (hat_on_triHigh hh e (e.1, e.2 + 1) hz).2.1
      have hc' := (hat_on_triHigh hh e (e.1 + 1, e.2) hz).2.1
      have hne1 : (e.1, e.2 + 1) ≠ (e.1 + 1, e.2 + 1) := fun h0 => by have := congrArg Prod.fst h0; dsimp at this; omega
      have hne2 : (e.1 + 1, e.2) ≠ (e.1 + 1, e.2 + 1) := fun h0 => by have := congrArg Prod.snd h0; dsimp at this; omega
      have hne3 : (e.1 + 1, e.2) ≠ (e.1, e.2 + 1) := fun h0 => by have := congrArg Prod.fst h0; dsimp at this; omega
      simp only [↓reduceIte, hne1, hne2, hne3] at ha hb hc'
      rw [ha, hb, hc']; ring
    · have h0 := hsum3 (fun p => h⁻¹ * hat0Dy (z.1 / h - (p.1 : ℝ)) (z.2 / h - (p.2 : ℝ)))
        (fun p h1 _ h3 => by rw [(hat_on_triHigh hh e p hz).2.2]; simp [h1, h3])
      have hrew : ∑ p ∈ S, c p * (h⁻¹ * hat0Dy (z.1 / h - (p.1 : ℝ)) (z.2 / h - (p.2 : ℝ))) =
          ∑ p ∈ S, c p * (h⁻¹ * hat0Dy (z.1 / h - ((emb p).1 : ℝ)) (z.2 / h - ((emb p).2 : ℝ))) := by
        refine Finset.sum_congr rfl fun p _ => by simp [emb]
      rw [hrew, h0]
      have ha := (hat_on_triHigh hh e (e.1 + 1, e.2 + 1) hz).2.2
      have hb := (hat_on_triHigh hh e (e.1, e.2 + 1) hz).2.2
      have hc' := (hat_on_triHigh hh e (e.1 + 1, e.2) hz).2.2
      have hne1 : (e.1, e.2 + 1) ≠ (e.1 + 1, e.2 + 1) := fun h0 => by have := congrArg Prod.fst h0; dsimp at this; omega
      have hne2 : (e.1 + 1, e.2) ≠ (e.1 + 1, e.2 + 1) := fun h0 => by have := congrArg Prod.snd h0; dsimp at this; omega
      have hne3 : (e.1, e.2 + 1) ≠ (e.1 + 1, e.2) := fun h0 => by have := congrArg Prod.fst h0; dsimp at this; omega
      simp only [↓reduceIte, hne1, hne2, hne3] at ha hb hc'
      rw [ha, hb, hc']; ring
  have hsupp_hat : ∀ p ∈ S, ∀ z : ℝ × ℝ,
      (z.1 < -(M : ℝ) * h ∨ ((M : ℝ) + 1) * h < z.1 ∨ z.2 < -(M : ℝ) * h ∨ ((M : ℝ) + 1) * h < z.2) →
      hat0 (z.1 / h - (p.1 : ℝ)) (z.2 / h - (p.2 : ℝ)) = 0 ∧
      hat0Dt (z.1 / h - (p.1 : ℝ)) (z.2 / h - (p.2 : ℝ)) = 0 ∧
      hat0Dy (z.1 / h - (p.1 : ℝ)) (z.2 / h - (p.2 : ℝ)) = 0 := by
    intro p hp z hz
    obtain ⟨hp2, hp3, hp4⟩ := hSM p hp
    have hM_pos : 1 ≤ M := by omega
    have hp1' : -(M : ℝ) + 1 ≤ (p.1 : ℝ) := by
      have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
      have : (0 : ℝ) ≤ (p.1 : ℝ) := Nat.cast_nonneg p.1
      linarith
    have hp2' : (p.1 : ℝ) ≤ (M : ℝ) - 1 := by exact_mod_cast hp2
    have hp3' : -(M : ℝ) + 1 ≤ (p.2 : ℝ) := by exact_mod_cast hp3
    have hp4' : (p.2 : ℝ) ≤ (M : ℝ) - 1 := by exact_mod_cast hp4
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
      obtain ⟨ha1, ha2⟩ := abs_le.mp h1
      obtain ⟨hb1, hb2⟩ := abs_le.mp h2
      rcases hz with hz1 | hz2 | hz3 | hz4 <;> nlinarith
    refine ⟨hat0_zero_of_not_hex hnot, hat0Dt_zero_of_not_hex hnot, ?_⟩
    unfold hat0Dy
    exact hat0Dt_zero_of_not_hex fun hex => hnot ⟨hex.2.1, hex.1, by rw [add_comm]; exact hex.2.2⟩
  obtain ⟨hcv1, hmt1, hmy1, hiv1, hit1, hiy1⟩ := integrable_p1_components hh S c₁
  obtain ⟨hcv2, hmt2, hmy2, hiv2, hit2, hiy2⟩ := integrable_p1_components hh S c₂
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: p1Stiff
    let F : ℝ × ℝ → ℝ := fun z =>
      (∑ p ∈ S, c₁ p * (h⁻¹ * hat0Dt (z.1 / h - (p.1 : ℝ)) (z.2 / h - (p.2 : ℝ)))) *
      (∑ p ∈ S, c₂ p * (h⁻¹ * hat0Dt (z.1 / h - (p.1 : ℝ)) (z.2 / h - (p.2 : ℝ)))) +
      (∑ p ∈ S, c₁ p * (h⁻¹ * hat0Dy (z.1 / h - (p.1 : ℝ)) (z.2 / h - (p.2 : ℝ)))) *
      (∑ p ∈ S, c₂ p * (h⁻¹ * hat0Dy (z.1 / h - (p.1 : ℝ)) (z.2 / h - (p.2 : ℝ))))
    have hF_slab : p1Stiff h S c₁ c₂ = ∫ z : ℝ × ℝ, F z := by
      unfold p1Stiff
      exact volume_preserving_slab1MeasEquiv.integral_comp' (f := slab1MeasEquiv) F
    have hF_int : Integrable F := by
      have hi_slab : Integrable (fun q : SlabPoint 1 => F (slab1MeasEquiv q)) :=
        (integrable_mul_of_sq hmt1.aestronglyMeasurable hmt2.aestronglyMeasurable hit1 hit2).1.add
          (integrable_mul_of_sq hmy1.aestronglyMeasurable hmy2.aestronglyMeasurable hiy1 hiy2).1
      exact (volume_preserving_slab1MeasEquiv.integrable_comp_emb slab1MeasEquiv.measurableEmbedding).mp hi_slab
    rw [hF_slab, integral_eq_sum_mesh_triangles hh M hF_int (fun z hz => by
      dsimp only [F]
      have hs1 : ∑ p ∈ S, c₁ p * (h⁻¹ * hat0Dt (z.1 / h - (p.1 : ℝ)) (z.2 / h - (p.2 : ℝ))) = 0 :=
        Finset.sum_eq_zero fun p hp => by rw [(hsupp_hat p hp z hz).2.1, mul_zero, mul_zero]
      have hs2 : ∑ p ∈ S, c₁ p * (h⁻¹ * hat0Dy (z.1 / h - (p.1 : ℝ)) (z.2 / h - (p.2 : ℝ))) = 0 :=
        Finset.sum_eq_zero fun p hp => by rw [(hsupp_hat p hp z hz).2.2, mul_zero, mul_zero]
      rw [hs1, hs2]; ring)]
    refine Finset.sum_congr rfl fun e _ => ?_
    congr 1
    · have hcongr : ∫ z in triLow h e, F z = ∫ _z in triLow h e,
          (h⁻¹ * (g₁ (e.1 + 1, e.2) - g₁ e)) * (h⁻¹ * (g₂ (e.1 + 1, e.2) - g₂ e)) +
          (h⁻¹ * (g₁ (e.1, e.2 + 1) - g₁ e)) * (h⁻¹ * (g₂ (e.1, e.2 + 1) - g₂ e)) :=
        setIntegral_congr_fun (measurableSet_triLow h e) fun z hz => by
          dsimp only [F]; rw [(hval_low c₁ hc₁ e z hz).2.1, (hval_low c₂ hc₂ e z hz).2.1,
            (hval_low c₁ hc₁ e z hz).2.2, (hval_low c₂ hc₂ e z hz).2.2]
      rw [hcongr, setIntegral_triLow hh e continuous_const, integral_unitTri_const]
      field_simp [hh.ne']
    · have hcongr : ∫ z in triHigh h e, F z = ∫ _z in triHigh h e,
          (h⁻¹ * (g₁ (e.1 + 1, e.2 + 1) - g₁ (e.1, e.2 + 1))) * (h⁻¹ * (g₂ (e.1 + 1, e.2 + 1) - g₂ (e.1, e.2 + 1))) +
          (h⁻¹ * (g₁ (e.1 + 1, e.2 + 1) - g₁ (e.1 + 1, e.2))) * (h⁻¹ * (g₂ (e.1 + 1, e.2 + 1) - g₂ (e.1 + 1, e.2))) :=
        setIntegral_congr_fun (measurableSet_triHigh h e) fun z hz => by
          dsimp only [F]; rw [(hval_high c₁ hc₁ e z hz).2.1, (hval_high c₂ hc₂ e z hz).2.1,
            (hval_high c₁ hc₁ e z hz).2.2, (hval_high c₂ hc₂ e z hz).2.2]
      rw [hcongr, setIntegral_triHigh hh e continuous_const, integral_unitTri_const]
      field_simp [hh.ne']
  · -- Part 2: p1MassEx
    let F : ℝ × ℝ → ℝ := fun z =>
      (∑ p ∈ S, c₁ p * hat0 (z.1 / h - (p.1 : ℝ)) (z.2 / h - (p.2 : ℝ))) *
      (∑ p ∈ S, c₂ p * hat0 (z.1 / h - (p.1 : ℝ)) (z.2 / h - (p.2 : ℝ)))
    have hF_cont : Continuous F :=
      (continuous_finset_sum' S fun p _ => continuous_const.mul (hat0_continuous.comp
        (((continuous_fst.div_const h).sub continuous_const).prodMk
          ((continuous_snd.div_const h).sub continuous_const)))).mul
      (continuous_finset_sum' S fun p _ => continuous_const.mul (hat0_continuous.comp
        (((continuous_fst.div_const h).sub continuous_const).prodMk
          ((continuous_snd.div_const h).sub continuous_const))))
    have hF_slab : p1MassEx h S c₁ c₂ = ∫ z : ℝ × ℝ, F z := by
      unfold p1MassEx
      exact volume_preserving_slab1MeasEquiv.integral_comp' (f := slab1MeasEquiv) F
    have hF_int : Integrable F := by
      have hi_slab : Integrable (fun q : SlabPoint 1 => F (slab1MeasEquiv q)) :=
        (integrable_mul_of_sq hcv1.aestronglyMeasurable hcv2.aestronglyMeasurable hiv1 hiv2).1
      exact (volume_preserving_slab1MeasEquiv.integrable_comp_emb slab1MeasEquiv.measurableEmbedding).mp hi_slab
    rw [hF_slab, integral_eq_sum_mesh_triangles hh M hF_int (fun z hz => by
      dsimp only [F]
      have hs1 : ∑ p ∈ S, c₁ p * hat0 (z.1 / h - (p.1 : ℝ)) (z.2 / h - (p.2 : ℝ)) = 0 :=
        Finset.sum_eq_zero fun p hp => by rw [(hsupp_hat p hp z hz).1, mul_zero]
      rw [hs1, zero_mul])]
    refine Finset.sum_congr rfl fun e _ => ?_
    congr 1
    · rw [setIntegral_triLow hh e hF_cont]
      have hcongr : ∫ w in unitTri, F ((w.1 + (e.1 : ℝ)) * h, (w.2 + (e.2 : ℝ)) * h) =
          ∫ w in unitTri, (g₁ e * (1 - w.1 - w.2) + g₁ (e.1 + 1, e.2) * w.1 + g₁ (e.1, e.2 + 1) * w.2) *
            (g₂ e * (1 - w.1 - w.2) + g₂ (e.1 + 1, e.2) * w.1 + g₂ (e.1, e.2 + 1) * w.2) :=
        setIntegral_congr_fun measurableSet_unitTri fun w hw => by
          have hz : ((w.1 + (e.1 : ℝ)) * h, (w.2 + (e.2 : ℝ)) * h) ∈ triLow h e := by
            simp only [triLow, Set.mem_setOf_eq, mul_div_cancel_right₀ _ hh.ne', add_sub_cancel_right]
            exact hw
          dsimp only [F, g₁, g₂]
          rw [(hval_low c₁ hc₁ e _ hz).1, (hval_low c₂ hc₂ e _ hz).1]
          simp only [mul_div_cancel_right₀ _ hh.ne', add_sub_cancel_right]
      rw [hcongr, integral_unitTri_affine_mul]; ring
    · rw [setIntegral_triHigh hh e hF_cont]
      have hcongr : ∫ w in unitTri, F ((((e.1 : ℝ) + 1) - w.1) * h, (((e.2 : ℝ) + 1) - w.2) * h) =
          ∫ w in unitTri, (g₁ (e.1 + 1, e.2 + 1) * (1 - w.1 - w.2) + g₁ (e.1, e.2 + 1) * w.1 + g₁ (e.1 + 1, e.2) * w.2) *
            (g₂ (e.1 + 1, e.2 + 1) * (1 - w.1 - w.2) + g₂ (e.1, e.2 + 1) * w.1 + g₂ (e.1 + 1, e.2) * w.2) :=
        setIntegral_congr_fun measurableSet_unitTri fun w hw => by
          have hz : ((((e.1 : ℝ) + 1) - w.1) * h, (((e.2 : ℝ) + 1) - w.2) * h) ∈ triHigh h e := by
            simp only [triHigh, Set.mem_setOf_eq, mul_div_cancel_right₀ _ hh.ne', sub_sub_cancel]
            exact hw
          dsimp only [F, g₁, g₂]
          rw [(hval_high c₁ hc₁ e _ hz).1, (hval_high c₂ hc₂ e _ hz).1]
          simp only [mul_div_cancel_right₀ _ hh.ne', sub_sub_cancel]
      rw [hcongr, integral_unitTri_affine_mul]; ring
  · -- Part 3: p1MassVert
    unfold p1MassVert
    have hshift : ∀ (dx dy : ℤ), (dx = 0 ∨ dx = 1) → (dy = 0 ∨ dy = 1) →
        ∑ e ∈ B, g₁ (e.1 + dx, e.2 + dy) * g₂ (e.1 + dx, e.2 + dy) = ∑ p ∈ S, c₁ p * c₂ p := by
      intro dx dy hdx hdy
      let f : ℤ × ℤ → ℝ := fun p => g₁ p * g₂ p
      have hf0 : ∀ p, p ∉ SZ → f p = 0 := fun p hp => by dsimp [f, g₁, g₂]; rw [hSZ_supp c₁ hc₁ p hp, zero_mul]
      have hinj : ∀ e₁ ∈ B, ∀ e₂ ∈ B, (e₁.1 + dx, e₁.2 + dy) = (e₂.1 + dx, e₂.2 + dy) → e₁ = e₂ := by
        intro e₁ _ e₂ _ heq; ext <;> (have := congrArg Prod.fst heq; have := congrArg Prod.snd heq; dsimp at *; omega)
      have hsub : SZ ⊆ B.image (fun e : ℤ × ℤ => (e.1 + dx, e.2 + dy)) := by
        intro p hp
        obtain ⟨q, hqS, rfl⟩ := Finset.mem_image.mp hp
        obtain ⟨hq2, hq3, hq4⟩ := hSM q hqS
        have hM_pos : 1 ≤ M := by omega
        refine Finset.mem_image.mpr ⟨((q.1 : ℤ) - dx, q.2 - dy), ?_, by ext <;> simp [emb]⟩
        refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩ <;>
          rcases hdx with rfl | rfl <;> rcases hdy with rfl | rfl <;> omega
      rw [← Finset.sum_image (f := f) hinj]
      have h1 : ∑ p ∈ B.image (fun e : ℤ × ℤ => (e.1 + dx, e.2 + dy)), f p = ∑ p ∈ SZ, f p :=
        (Finset.sum_subset hsub fun p _ hp => hf0 p hp).symm
      rw [h1, Finset.sum_image (fun p _ q _ h0 => hemb_inj h0)]
      refine Finset.sum_congr rfl fun p _ => by simp [f, g₁, g₂, emb, gridExt_of_nat]
    have h00 := hshift 0 0 (Or.inl rfl) (Or.inl rfl)
    have h10 := hshift 1 0 (Or.inr rfl) (Or.inl rfl)
    have h01 := hshift 0 1 (Or.inl rfl) (Or.inr rfl)
    have h11 := hshift 1 1 (Or.inr rfl) (Or.inr rfl)
    simp only [add_zero] at h00 h10 h01
    have hsplit : ∑ e ∈ B,
        ((h ^ 2 / 6) * (g₁ e * g₂ e + g₁ (e.1 + 1, e.2) * g₂ (e.1 + 1, e.2) +
            g₁ (e.1, e.2 + 1) * g₂ (e.1, e.2 + 1)) +
         (h ^ 2 / 6) * (g₁ (e.1 + 1, e.2 + 1) * g₂ (e.1 + 1, e.2 + 1) +
            g₁ (e.1, e.2 + 1) * g₂ (e.1, e.2 + 1) +
            g₁ (e.1 + 1, e.2) * g₂ (e.1 + 1, e.2))) =
        (h ^ 2 / 6) * ((∑ e ∈ B, g₁ e * g₂ e) + 2 * (∑ e ∈ B, g₁ (e.1 + 1, e.2) * g₂ (e.1 + 1, e.2)) +
          2 * (∑ e ∈ B, g₁ (e.1, e.2 + 1) * g₂ (e.1, e.2 + 1)) +
          (∑ e ∈ B, g₁ (e.1 + 1, e.2 + 1) * g₂ (e.1 + 1, e.2 + 1))) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => by ring
    rw [hsplit, h00, h10, h01, h11]; ring

/-- Global vertex-lumping quadrature bound:
`|p1MassVert h S c₁ c₂ - p1MassEx h S c₁ c₂| ≤ h² * √(p1Stiff h S c₁ c₁) * √(p1Stiff h S c₂ c₂)`. -/
private lemma abs_p1MassVert_sub_p1MassEx_le {h : ℝ} (hh : 0 < h) (S : Finset GridVertex)
    (c₁ c₂ : GridVertex → ℝ) (hc₁ : ∀ p, p ∉ S → c₁ p = 0) (hc₂ : ∀ p, p ∉ S → c₂ p = 0) :
    |p1MassVert h S c₁ c₂ - p1MassEx h S c₁ c₂| ≤
      h ^ 2 * Real.sqrt (p1Stiff h S c₁ c₁) * Real.sqrt (p1Stiff h S c₂ c₂) := by
  obtain ⟨M, hSM⟩ : ∃ M : ℕ, ∀ p ∈ S, (p.1 : ℤ) ≤ (M : ℤ) - 1 ∧
      -(M : ℤ) + 1 ≤ p.2 ∧ p.2 ≤ (M : ℤ) - 1 := by
    refine ⟨(S.sup fun p => max p.1 p.2.natAbs) + 2, fun p hp => ?_⟩
    have hle : max p.1 p.2.natAbs ≤ S.sup fun p => max p.1 p.2.natAbs :=
      Finset.le_sup (f := fun p : GridVertex => max p.1 p.2.natAbs) hp
    have h1 : p.1 ≤ S.sup fun p => max p.1 p.2.natAbs := (le_max_left _ _).trans hle
    have h2 : p.2.natAbs ≤ S.sup fun p => max p.1 p.2.natAbs := (le_max_right _ _).trans hle
    omega
  set B := Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ)
  let g₁ := gridExt c₁
  let g₂ := gridExt c₂
  obtain ⟨_, hMex, hMvert⟩ := p1_forms_cell_decomp hh S M hSM c₁ c₂ hc₁ hc₂
  let gL (c : GridVertex → ℝ) (e : ℤ × ℤ) : ℝ :=
    Real.sqrt (((gridExt c (e.1 + 1, e.2) - gridExt c e) ^ 2 + (gridExt c (e.1, e.2 + 1) - gridExt c e) ^ 2) / 2)
  let gH (c : GridVertex → ℝ) (e : ℤ × ℤ) : ℝ :=
    Real.sqrt (((gridExt c (e.1, e.2 + 1) - gridExt c (e.1 + 1, e.2 + 1)) ^ 2 +
      (gridExt c (e.1 + 1, e.2) - gridExt c (e.1 + 1, e.2 + 1)) ^ 2) / 2)
  have hS_eq : ∀ (c : GridVertex → ℝ), (∀ p, p ∉ S → c p = 0) →
      p1Stiff h S c c = ∑ e ∈ B, (gL c e ^ 2 + gH c e ^ 2) := fun c hc => by
    rw [(p1_forms_cell_decomp hh S M hSM c c hc hc).1]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring
  rw [hMvert, hMex, ← Finset.sum_sub_distrib]
  calc |∑ e ∈ B, _|
      ≤ ∑ e ∈ B, |((h ^ 2 / 6) * (g₁ e * g₂ e + g₁ (e.1 + 1, e.2) * g₂ (e.1 + 1, e.2) +
            g₁ (e.1, e.2 + 1) * g₂ (e.1, e.2 + 1)) -
          (h ^ 2 / 24) * (2 * g₁ e * g₂ e + 2 * g₁ (e.1 + 1, e.2) * g₂ (e.1 + 1, e.2) +
            2 * g₁ (e.1, e.2 + 1) * g₂ (e.1, e.2 + 1) +
            g₁ e * g₂ (e.1 + 1, e.2) + g₁ (e.1 + 1, e.2) * g₂ e +
            g₁ e * g₂ (e.1, e.2 + 1) + g₁ (e.1, e.2 + 1) * g₂ e +
            g₁ (e.1 + 1, e.2) * g₂ (e.1, e.2 + 1) + g₁ (e.1, e.2 + 1) * g₂ (e.1 + 1, e.2))) +
         ((h ^ 2 / 6) * (g₁ (e.1 + 1, e.2 + 1) * g₂ (e.1 + 1, e.2 + 1) +
            g₁ (e.1, e.2 + 1) * g₂ (e.1, e.2 + 1) +
            g₁ (e.1 + 1, e.2) * g₂ (e.1 + 1, e.2)) -
          (h ^ 2 / 24) * (2 * g₁ (e.1 + 1, e.2 + 1) * g₂ (e.1 + 1, e.2 + 1) +
            2 * g₁ (e.1, e.2 + 1) * g₂ (e.1, e.2 + 1) +
            2 * g₁ (e.1 + 1, e.2) * g₂ (e.1 + 1, e.2) +
            g₁ (e.1 + 1, e.2 + 1) * g₂ (e.1, e.2 + 1) + g₁ (e.1, e.2 + 1) * g₂ (e.1 + 1, e.2 + 1) +
            g₁ (e.1 + 1, e.2 + 1) * g₂ (e.1 + 1, e.2) + g₁ (e.1 + 1, e.2) * g₂ (e.1 + 1, e.2 + 1) +
            g₁ (e.1, e.2 + 1) * g₂ (e.1 + 1, e.2) + g₁ (e.1 + 1, e.2) * g₂ (e.1, e.2 + 1)))| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun e _ => by congr 1; ring))
    _ ≤ ∑ e ∈ B, (h ^ 2 * gL c₁ e * gL c₂ e + h ^ 2 * gH c₁ e * gH c₂ e) := by
        refine Finset.sum_le_sum fun e _ => (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · exact triangle_vertex_quadrature_error hh (g₁ e) (g₁ (e.1 + 1, e.2)) (g₁ (e.1, e.2 + 1))
            (g₂ e) (g₂ (e.1 + 1, e.2)) (g₂ (e.1, e.2 + 1))
        · exact triangle_vertex_quadrature_error hh (g₁ (e.1 + 1, e.2 + 1)) (g₁ (e.1, e.2 + 1)) (g₁ (e.1 + 1, e.2))
            (g₂ (e.1 + 1, e.2 + 1)) (g₂ (e.1, e.2 + 1)) (g₂ (e.1 + 1, e.2))
    _ = h ^ 2 * ((∑ e ∈ B, gL c₁ e * gL c₂ e) + (∑ e ∈ B, gH c₁ e * gH c₂ e)) := by
        rw [Finset.sum_add_distrib, mul_add, Finset.mul_sum, Finset.mul_sum]
        congr 1 <;> refine Finset.sum_congr rfl fun e _ => by ring
    _ ≤ h ^ 2 * (Real.sqrt (p1Stiff h S c₁ c₁) * Real.sqrt (p1Stiff h S c₂ c₂)) := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg h)
        have hcs : ((∑ e ∈ B, gL c₁ e * gL c₂ e) + (∑ e ∈ B, gH c₁ e * gH c₂ e)) ^ 2 ≤
            (∑ e ∈ B, (gL c₁ e ^ 2 + gH c₁ e ^ 2)) * (∑ e ∈ B, (gL c₂ e ^ 2 + gH c₂ e ^ 2)) := by
          have h1 := Finset.sum_mul_sq_le_sq_mul_sq B (gL c₁) (gL c₂)
          have h2 := Finset.sum_mul_sq_le_sq_mul_sq B (gH c₁) (gH c₂)
          set A₁ := ∑ e ∈ B, gL c₁ e ^ 2
          set A₂ := ∑ e ∈ B, gH c₁ e ^ 2
          set B₁ := ∑ e ∈ B, gL c₂ e ^ 2
          set B₂ := ∑ e ∈ B, gH c₂ e ^ 2
          set P₁ := ∑ e ∈ B, gL c₁ e * gL c₂ e
          set P₂ := ∑ e ∈ B, gH c₁ e * gH c₂ e
          have hA₁ : 0 ≤ A₁ := Finset.sum_nonneg fun _ _ => sq_nonneg _
          have hA₂ : 0 ≤ A₂ := Finset.sum_nonneg fun _ _ => sq_nonneg _
          have hB₁ : 0 ≤ B₁ := Finset.sum_nonneg fun _ _ => sq_nonneg _
          have hB₂ : 0 ≤ B₂ := Finset.sum_nonneg fun _ _ => sq_nonneg _
          have hP₁ : 0 ≤ P₁ := Finset.sum_nonneg fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          have hP₂ : 0 ≤ P₂ := Finset.sum_nonneg fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          have hp1_le : P₁ ≤ Real.sqrt A₁ * Real.sqrt B₁ := by
            rw [← Real.sqrt_mul hA₁ B₁]; exact (Real.sqrt_sq hP₁).symm.trans_le (Real.sqrt_le_sqrt h1)
          have hp2_le : P₂ ≤ Real.sqrt A₂ * Real.sqrt B₂ := by
            rw [← Real.sqrt_mul hA₂ B₂]; exact (Real.sqrt_sq hP₂).symm.trans_le (Real.sqrt_le_sqrt h2)
          have hsum_A : ∑ e ∈ B, (gL c₁ e ^ 2 + gH c₁ e ^ 2) = A₁ + A₂ := Finset.sum_add_distrib
          have hsum_B : ∑ e ∈ B, (gL c₂ e ^ 2 + gH c₂ e ^ 2) = B₁ + B₂ := Finset.sum_add_distrib
          rw [hsum_A, hsum_B]
          have hcross : 2 * (Real.sqrt A₁ * Real.sqrt B₁) * (Real.sqrt A₂ * Real.sqrt B₂) ≤ A₁ * B₂ + A₂ * B₁ := by
            have := sq_nonneg (Real.sqrt A₁ * Real.sqrt B₂ - Real.sqrt A₂ * Real.sqrt B₁)
            have hs1 : (Real.sqrt A₁ * Real.sqrt B₂) ^ 2 = A₁ * B₂ := by rw [mul_pow, Real.sq_sqrt hA₁, Real.sq_sqrt hB₂]
            have hs2 : (Real.sqrt A₂ * Real.sqrt B₁) ^ 2 = A₂ * B₁ := by rw [mul_pow, Real.sq_sqrt hA₂, Real.sq_sqrt hB₁]
            nlinarith
          have hP_le : P₁ + P₂ ≤ Real.sqrt A₁ * Real.sqrt B₁ + Real.sqrt A₂ * Real.sqrt B₂ := add_le_add hp1_le hp2_le
          have hsq_le : (P₁ + P₂) ^ 2 ≤ (Real.sqrt A₁ * Real.sqrt B₁ + Real.sqrt A₂ * Real.sqrt B₂) ^ 2 :=
            pow_le_pow_left₀ (add_nonneg hP₁ hP₂) hP_le 2
          have hexp : (Real.sqrt A₁ * Real.sqrt B₁ + Real.sqrt A₂ * Real.sqrt B₂) ^ 2 =
              A₁ * B₁ + A₂ * B₂ + 2 * (Real.sqrt A₁ * Real.sqrt B₁) * (Real.sqrt A₂ * Real.sqrt B₂) := by
            have hs1 : (Real.sqrt A₁ * Real.sqrt B₁) ^ 2 = A₁ * B₁ := by rw [mul_pow, Real.sq_sqrt hA₁, Real.sq_sqrt hB₁]
            have hs2 : (Real.sqrt A₂ * Real.sqrt B₂) ^ 2 = A₂ * B₂ := by rw [mul_pow, Real.sq_sqrt hA₂, Real.sq_sqrt hB₂]
            linarith [show (Real.sqrt A₁ * Real.sqrt B₁ + Real.sqrt A₂ * Real.sqrt B₂) ^ 2 =
              (Real.sqrt A₁ * Real.sqrt B₁) ^ 2 + (Real.sqrt A₂ * Real.sqrt B₂) ^ 2 +
              2 * (Real.sqrt A₁ * Real.sqrt B₁) * (Real.sqrt A₂ * Real.sqrt B₂) by ring]
          nlinarith
        rw [hS_eq c₁ hc₁, hS_eq c₂ hc₂, ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))]
        exact (Real.sqrt_sq (add_nonneg (Finset.sum_nonneg fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
          (Finset.sum_nonneg fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))).symm.trans_le
          (Real.sqrt_le_sqrt hcs)
    _ = h ^ 2 * Real.sqrt (p1Stiff h S c₁ c₁) * Real.sqrt (p1Stiff h S c₂ c₂) := by ring

/-- Exact 5-point discrete Laplacian formula for `p1Stiff` on `GridVertex = ℕ × ℤ`. -/
private lemma p1Stiff_eq_fivePoint {h : ℝ} (hh : 0 < h) (S : Finset GridVertex)
    (c₁ c₂ : GridVertex → ℝ) (hc₁ : ∀ p, p ∉ S → c₁ p = 0) (hc₂ : ∀ p, p ∉ S → c₂ p = 0) :
    p1Stiff h S c₁ c₂ = ∑ p ∈ S,
      c₁ p * (4 * c₂ p - c₂ (p.1 + 1, p.2) - (if 1 ≤ p.1 then c₂ (p.1 - 1, p.2) else 0) -
        c₂ (p.1, p.2 + 1) - c₂ (p.1, p.2 - 1)) := by
  obtain ⟨M, hSM⟩ : ∃ M : ℕ, ∀ p ∈ S, (p.1 : ℤ) ≤ (M : ℤ) - 1 ∧
      -(M : ℤ) + 1 ≤ p.2 ∧ p.2 ≤ (M : ℤ) - 1 := by
    refine ⟨(S.sup fun p => max p.1 p.2.natAbs) + 2, fun p hp => ?_⟩
    have hle : max p.1 p.2.natAbs ≤ S.sup fun p => max p.1 p.2.natAbs :=
      Finset.le_sup (f := fun p : GridVertex => max p.1 p.2.natAbs) hp
    have h1 : p.1 ≤ S.sup fun p => max p.1 p.2.natAbs := (le_max_left _ _).trans hle
    have h2 : p.2.natAbs ≤ S.sup fun p => max p.1 p.2.natAbs := (le_max_right _ _).trans hle
    omega
  set B := Finset.Icc (-(M : ℤ)) (M : ℤ) ×ˢ Finset.Icc (-(M : ℤ)) (M : ℤ)
  let g₁ := gridExt c₁
  let g₂ := gridExt c₂
  let emb : GridVertex → ℤ × ℤ := fun p => ((p.1 : ℤ), p.2)
  have hemb_inj : Function.Injective emb := fun p q h0 => by
    have hf := congrArg Prod.fst h0; have hs := congrArg Prod.snd h0
    dsimp [emb] at hf hs; exact Prod.ext (by exact_mod_cast hf) hs
  let SZ : Finset (ℤ × ℤ) := S.image emb
  have hSZ_supp : ∀ p : ℤ × ℤ, p ∉ SZ → g₁ p = 0 := fun p hp => by
    unfold g₁ gridExt; split_ifs with h0
    · apply hc₁ (p.1.toNat, p.2); intro hmem; apply hp
      exact Finset.mem_image.mpr ⟨(p.1.toNat, p.2), hmem, Prod.ext (Int.toNat_of_nonneg h0) rfl⟩
    · rfl
  rw [(p1_forms_cell_decomp hh S M hSM c₁ c₂ hc₁ hc₂).1]
  have hshift : ∀ (dx dy : ℤ) (f : ℤ × ℤ → ℝ), (dx = 0 ∨ dx = 1) → (dy = 0 ∨ dy = 1) →
      (∀ p, p ∉ SZ → f p = 0) →
      ∑ e ∈ B, f (e.1 + dx, e.2 + dy) = ∑ p ∈ S, f (emb p) := by
    intro dx dy f hdx hdy hf0
    have hinj : ∀ e₁ ∈ B, ∀ e₂ ∈ B, (e₁.1 + dx, e₁.2 + dy) = (e₂.1 + dx, e₂.2 + dy) → e₁ = e₂ := by
      intro e₁ _ e₂ _ heq; ext <;> (have := congrArg Prod.fst heq; have := congrArg Prod.snd heq; dsimp at *; omega)
    have hsub : SZ ⊆ B.image (fun e : ℤ × ℤ => (e.1 + dx, e.2 + dy)) := by
      intro p hp; obtain ⟨q, hqS, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨hq2, hq3, hq4⟩ := hSM q hqS
      have hM_pos : 1 ≤ M := by omega
      refine Finset.mem_image.mpr ⟨((q.1 : ℤ) - dx, q.2 - dy), ?_, by ext <;> simp [emb]⟩
      refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩ <;>
        rcases hdx with rfl | rfl <;> rcases hdy with rfl | rfl <;> omega
    rw [← Finset.sum_image (f := f) hinj]
    have h1 : ∑ p ∈ B.image (fun e : ℤ × ℤ => (e.1 + dx, e.2 + dy)), f p = ∑ p ∈ SZ, f p :=
      (Finset.sum_subset hsub fun p _ hp => hf0 p hp).symm
    rw [h1, Finset.sum_image (fun p _ q _ h0 => hemb_inj h0)]
  have hexp : ∀ e : ℤ × ℤ,
      (((g₁ (e.1 + 1, e.2) - g₁ e) * (g₂ (e.1 + 1, e.2) - g₂ e) +
        (g₁ (e.1, e.2 + 1) - g₁ e) * (g₂ (e.1, e.2 + 1) - g₂ e)) / 2 +
       ((g₁ (e.1 + 1, e.2 + 1) - g₁ (e.1, e.2 + 1)) * (g₂ (e.1 + 1, e.2 + 1) - g₂ (e.1, e.2 + 1)) +
        (g₁ (e.1 + 1, e.2 + 1) - g₁ (e.1 + 1, e.2)) * (g₂ (e.1 + 1, e.2 + 1) - g₂ (e.1 + 1, e.2))) / 2) =
      (g₁ e * (2 * g₂ e - g₂ (e.1 + 1, e.2) - g₂ (e.1, e.2 + 1)) +
       g₁ (e.1 + 1, e.2) * (2 * g₂ (e.1 + 1, e.2) - g₂ e - g₂ (e.1 + 1, e.2 + 1)) +
       g₁ (e.1, e.2 + 1) * (2 * g₂ (e.1, e.2 + 1) - g₂ e - g₂ (e.1 + 1, e.2 + 1)) +
       g₁ (e.1 + 1, e.2 + 1) * (2 * g₂ (e.1 + 1, e.2 + 1) - g₂ (e.1, e.2 + 1) - g₂ (e.1 + 1, e.2))) / 2 := fun e => by ring
  have hsum_exp : ∑ e ∈ B,
      (((g₁ (e.1 + 1, e.2) - g₁ e) * (g₂ (e.1 + 1, e.2) - g₂ e) +
        (g₁ (e.1, e.2 + 1) - g₁ e) * (g₂ (e.1, e.2 + 1) - g₂ e)) / 2 +
       ((g₁ (e.1 + 1, e.2 + 1) - g₁ (e.1, e.2 + 1)) * (g₂ (e.1 + 1, e.2 + 1) - g₂ (e.1, e.2 + 1)) +
        (g₁ (e.1 + 1, e.2 + 1) - g₁ (e.1 + 1, e.2)) * (g₂ (e.1 + 1, e.2 + 1) - g₂ (e.1 + 1, e.2))) / 2) =
      ∑ e ∈ B, (g₁ e * (2 * g₂ e - g₂ (e.1 + 1, e.2) - g₂ (e.1, e.2 + 1)) +
       g₁ (e.1 + 1, e.2) * (2 * g₂ (e.1 + 1, e.2) - g₂ e - g₂ (e.1 + 1, e.2 + 1)) +
       g₁ (e.1, e.2 + 1) * (2 * g₂ (e.1, e.2 + 1) - g₂ e - g₂ (e.1 + 1, e.2 + 1)) +
       g₁ (e.1 + 1, e.2 + 1) * (2 * g₂ (e.1 + 1, e.2 + 1) - g₂ (e.1, e.2 + 1) - g₂ (e.1 + 1, e.2))) / 2 :=
    Finset.sum_congr rfl fun e _ => hexp e
  change ∑ e ∈ B,
      (((g₁ (e.1 + 1, e.2) - g₁ e) * (g₂ (e.1 + 1, e.2) - g₂ e) +
        (g₁ (e.1, e.2 + 1) - g₁ e) * (g₂ (e.1, e.2 + 1) - g₂ e)) / 2 +
       ((g₁ (e.1 + 1, e.2 + 1) - g₁ (e.1, e.2 + 1)) * (g₂ (e.1 + 1, e.2 + 1) - g₂ (e.1, e.2 + 1)) +
        (g₁ (e.1 + 1, e.2 + 1) - g₁ (e.1 + 1, e.2)) * (g₂ (e.1 + 1, e.2 + 1) - g₂ (e.1 + 1, e.2))) / 2) = _
  rw [hsum_exp, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have h00 := hshift 0 0 (fun p => g₁ p * (2 * g₂ p - g₂ (p.1 + 1, p.2) - g₂ (p.1, p.2 + 1)))
    (Or.inl rfl) (Or.inl rfl) (fun p hp => by rw [hSZ_supp p hp, zero_mul])
  have h10 := hshift 1 0 (fun p => g₁ p * (2 * g₂ p - g₂ (p.1 - 1, p.2) - g₂ (p.1, p.2 + 1)))
    (Or.inr rfl) (Or.inl rfl) (fun p hp => by rw [hSZ_supp p hp, zero_mul])
  have h01 := hshift 0 1 (fun p => g₁ p * (2 * g₂ p - g₂ (p.1, p.2 - 1) - g₂ (p.1 + 1, p.2)))
    (Or.inl rfl) (Or.inr rfl) (fun p hp => by rw [hSZ_supp p hp, zero_mul])
  have h11 := hshift 1 1 (fun p => g₁ p * (2 * g₂ p - g₂ (p.1 - 1, p.2) - g₂ (p.1, p.2 - 1)))
    (Or.inr rfl) (Or.inr rfl) (fun p hp => by rw [hSZ_supp p hp, zero_mul])
  simp only [add_zero, Prod.mk.eta] at h00
  dsimp only at h10 h01 h11
  simp only [add_zero, add_sub_cancel_right] at h10 h01
  simp only [add_sub_cancel_right] at h11
  rw [h00, h10, h01, h11, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hg1 : g₁ (emb p) = c₁ p := gridExt_of_nat c₁ p
  have hg2 : g₂ (emb p) = c₂ p := gridExt_of_nat c₂ p
  have hg2p1 : g₂ ((emb p).1 + 1, (emb p).2) = c₂ (p.1 + 1, p.2) := by
    have : (((p.1 + 1 : ℕ) : ℤ), p.2) = ((emb p).1 + 1, (emb p).2) := by simp [emb]
    rw [← this]; exact gridExt_of_nat c₂ (p.1 + 1, p.2)
  have hg2m1 : g₂ ((emb p).1 - 1, (emb p).2) = if 1 ≤ p.1 then c₂ (p.1 - 1, p.2) else 0 := by
    by_cases hp1 : 1 ≤ p.1
    · rw [if_pos hp1]
      have : (((p.1 - 1 : ℕ) : ℤ), p.2) = ((emb p).1 - 1, (emb p).2) := by simp [emb]; omega
      rw [← this]; exact gridExt_of_nat c₂ (p.1 - 1, p.2)
    · rw [if_neg hp1]
      have hp0 : p.1 = 0 := by omega
      exact gridExt_neg c₂ (by simp [emb, hp0])
  have hg2u : g₂ ((emb p).1, (emb p).2 + 1) = c₂ (p.1, p.2 + 1) := gridExt_of_nat c₂ (p.1, p.2 + 1)
  have hg2d : g₂ ((emb p).1, (emb p).2 - 1) = c₂ (p.1, p.2 - 1) := gridExt_of_nat c₂ (p.1, p.2 - 1)
  rw [hg1, hg2, hg2p1, hg2m1, hg2u, hg2d]; ring

/-- Exact identification of the discrete vertex-lumped bilinear form with `LatticeLGV.latticeOp V (4 - E * h²)`
for interior vertex sets `V` with `1 ≤ p.1`. -/
private lemma p1DiscForm_eq_latticeOp {E h : ℝ} (hh : 0 < h) (V : Finset GridVertex)
    (hV1 : ∀ p ∈ V, 1 ≤ p.1)
    (c₁ c₂ : GridVertex → ℝ) (hc₁ : ∀ p, p ∉ V → c₁ p = 0) (hc₂ : ∀ p, p ∉ V → c₂ p = 0) :
    p1Stiff h V c₁ c₂ - E * p1MassVert h V c₁ c₂ =
      dotProduct (fun v : V => c₁ v.1) (latticeOp V (4 - E * h ^ 2) *ᵥ (fun v : V => c₂ v.1)) := by
  rw [p1Stiff_eq_fivePoint hh V c₁ c₂ hc₁ hc₂, p1MassVert, ← mul_assoc, Finset.mul_sum, ← Finset.sum_sub_distrib]
  unfold dotProduct Matrix.mulVec dotProduct
  rw [← Finset.sum_attach V]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hv1 : 1 ≤ v.1.1 := hV1 v.1 v.2
  rw [if_pos hv1]
  have hrhs : ∑ w : V, latticeOp V (4 - E * h ^ 2) v w * c₂ w.1 =
      (4 - E * h ^ 2) * c₂ v.1 -
        (c₂ (v.1.1 + 1, v.1.2) + c₂ (v.1.1 - 1, v.1.2) + c₂ (v.1.1, v.1.2 + 1) + c₂ (v.1.1, v.1.2 - 1)) := by
    have hsplit : ∑ w : V, latticeOp V (4 - E * h ^ 2) v w * c₂ w.1 =
        (4 - E * h ^ 2) * c₂ v.1 - ∑ w : V, gridAdjMatrix V v w * c₂ w.1 := by
      simp only [latticeOp, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        sub_mul, Finset.sum_sub_distrib]
      congr 1
      rw [Finset.sum_eq_single v]
      · simp
      · intro w _ hw; simp [Ne.symm hw]
      · intro h; exact absurd (Finset.mem_univ v) h
    rw [hsplit]; congr 1
    let nbrs : Finset GridVertex := {(v.1.1 + 1, v.1.2), (v.1.1 - 1, v.1.2), (v.1.1, v.1.2 + 1), (v.1.1, v.1.2 - 1)}
    have hadj_iff : ∀ p : GridVertex, gridAdj v.1 p ↔ p ∈ nbrs := fun p => by
      unfold gridAdj nbrs
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2 | h2⟩)
        · rcases Int.natAbs_eq (v.1.2 - p.2) with hpos | hneg
          · right; right; right; ext <;> omega
          · right; right; left; ext <;> omega
        · left; ext <;> omega
        · right; left; ext <;> omega
      · rintro (rfl | rfl | rfl | rfl)
        · exact Or.inr ⟨rfl, Or.inl rfl⟩
        · exact Or.inr ⟨rfl, Or.inr (by omega)⟩
        · exact Or.inl ⟨rfl, by rw [sub_add_cancel_left]; norm_num⟩
        · exact Or.inl ⟨rfl, by rw [sub_sub_cancel]; norm_num⟩
    have hsum_adj : ∑ w : V, gridAdjMatrix V v w * c₂ w.1 = ∑ p ∈ V, if gridAdj v.1 p then c₂ p else 0 := by
      rw [← Finset.sum_attach V]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases h : gridAdj v.1 w.1 <;> simp [gridAdjMatrix, h]
    rw [hsum_adj]
    simp_rw [hadj_iff]
    rw [← Finset.sum_filter]
    have hsub : ∑ p ∈ V.filter (· ∈ nbrs), c₂ p = ∑ p ∈ nbrs, c₂ p := by
      refine Finset.sum_subset (fun p hp => (Finset.mem_filter.mp hp).2) fun p hp hnot => ?_
      apply hc₂ p; intro hpV; exact hnot (Finset.mem_filter.mpr ⟨hpV, hp⟩)
    rw [hsub]
    have h12 : (v.1.1 + 1, v.1.2) ≠ (v.1.1 - 1, v.1.2) := fun h => by have := congrArg Prod.fst h; dsimp at this; omega
    have h13 : (v.1.1 + 1, v.1.2) ≠ (v.1.1, v.1.2 + 1) := fun h => by have := congrArg Prod.fst h; dsimp at this; omega
    have h14 : (v.1.1 + 1, v.1.2) ≠ (v.1.1, v.1.2 - 1) := fun h => by have := congrArg Prod.fst h; dsimp at this; omega
    have h23 : (v.1.1 - 1, v.1.2) ≠ (v.1.1, v.1.2 + 1) := fun h => by have := congrArg Prod.fst h; dsimp at this; omega
    have h24 : (v.1.1 - 1, v.1.2) ≠ (v.1.1, v.1.2 - 1) := fun h => by have := congrArg Prod.fst h; dsimp at this; omega
    have h34 : (v.1.1, v.1.2 + 1) ≠ (v.1.1, v.1.2 - 1) := fun h => by have := congrArg Prod.snd h; dsimp at this; omega
    simp [nbrs, h12, h13, h14, h23, h24, h34]; ring
  rw [hrhs]; ring

/-- Boundary coupling of an interior vector `v` (supported in `V` with `1 ≤ p.1 ≤ m - 1`)
with a left-boundary vector `w₀` (supported on `{0} × ℤ`) or right-boundary vector `wₗ` (supported on `{m} × ℤ`). -/
private lemma p1DiscForm_bdry_left {E h : ℝ} (hh : 0 < h) {m : ℕ} (_hm : 3 ≤ m)
    {V B₀ : Finset GridVertex} (hV : ∀ p ∈ V, 1 ≤ p.1 ∧ p.1 ≤ m - 1)
    (hB₀ : ∀ p ∈ B₀, p.1 = 0)
    (v w₀ : GridVertex → ℝ) (hv : ∀ p, p ∉ V → v p = 0) (hw₀ : ∀ p, p ∉ B₀ → w₀ p = 0) :
    p1Stiff h (V ∪ B₀) v w₀ - E * p1MassVert h (V ∪ B₀) v w₀ =
      -(∑ p ∈ V, if p.1 = 1 then v p * w₀ (0, p.2) else 0) := by
  have hv' : ∀ p, p ∉ V ∪ B₀ → v p = 0 := fun p hp => hv p fun h' => hp (Finset.mem_union_left _ h')
  have hw' : ∀ p, p ∉ V ∪ B₀ → w₀ p = 0 := fun p hp => hw₀ p fun h' => hp (Finset.mem_union_right _ h')
  rw [p1Stiff_eq_fivePoint hh (V ∪ B₀) v w₀ hv' hw', p1MassVert]
  have hmass0 : ∑ p ∈ V ∪ B₀, v p * w₀ p = 0 := Finset.sum_eq_zero fun p _ => by
    by_cases hpV : p ∈ V
    · have hpB : p ∉ B₀ := fun h' => by have := (hV p hpV).1; have := hB₀ p h'; omega
      rw [hw₀ p hpB, mul_zero]
    · rw [hv p hpV, zero_mul]
  rw [hmass0, mul_zero, mul_zero, sub_zero]
  have hsub : ∑ p ∈ V ∪ B₀, v p * (4 * w₀ p - w₀ (p.1 + 1, p.2) -
      (if 1 ≤ p.1 then w₀ (p.1 - 1, p.2) else 0) - w₀ (p.1, p.2 + 1) - w₀ (p.1, p.2 - 1)) =
      ∑ p ∈ V, v p * (4 * w₀ p - w₀ (p.1 + 1, p.2) -
      (if 1 ≤ p.1 then w₀ (p.1 - 1, p.2) else 0) - w₀ (p.1, p.2 + 1) - w₀ (p.1, p.2 - 1)) := by
    symm; refine Finset.sum_subset Finset.subset_union_left fun p _ hp => by rw [hv p hp, zero_mul]
  rw [hsub, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp1 := (hV p hp).1
  rw [if_pos hp1]
  have h0 : w₀ p = 0 := hw₀ p fun h' => by have := hB₀ p h'; omega
  have h1 : w₀ (p.1 + 1, p.2) = 0 := hw₀ _ fun h' => by have := hB₀ _ h'; dsimp at this; omega
  have h3 : w₀ (p.1, p.2 + 1) = 0 := hw₀ _ fun h' => by have := hB₀ _ h'; dsimp at this; omega
  have h4 : w₀ (p.1, p.2 - 1) = 0 := hw₀ _ fun h' => by have := hB₀ _ h'; dsimp at this; omega
  rw [h0, h1, h3, h4]
  by_cases hp_eq : p.1 = 1
  · rw [if_pos hp_eq, hp_eq]; norm_num
  · rw [if_neg hp_eq]
    have h2 : w₀ (p.1 - 1, p.2) = 0 := hw₀ _ fun h' => by have := hB₀ _ h'; dsimp at this; omega
    rw [h2]; ring

private lemma p1DiscForm_bdry_right {E h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 3 ≤ m)
    {V Bₗ : Finset GridVertex} (hV : ∀ p ∈ V, 1 ≤ p.1 ∧ p.1 ≤ m - 1)
    (hBₗ : ∀ p ∈ Bₗ, p.1 = m)
    (v wₗ : GridVertex → ℝ) (hv : ∀ p, p ∉ V → v p = 0) (hwₗ : ∀ p, p ∉ Bₗ → wₗ p = 0) :
    p1Stiff h (V ∪ Bₗ) v wₗ - E * p1MassVert h (V ∪ Bₗ) v wₗ =
      -(∑ p ∈ V, if p.1 = m - 1 then v p * wₗ (m, p.2) else 0) := by
  have hv' : ∀ p, p ∉ V ∪ Bₗ → v p = 0 := fun p hp => hv p fun h' => hp (Finset.mem_union_left _ h')
  have hw' : ∀ p, p ∉ V ∪ Bₗ → wₗ p = 0 := fun p hp => hwₗ p fun h' => hp (Finset.mem_union_right _ h')
  rw [p1Stiff_eq_fivePoint hh (V ∪ Bₗ) v wₗ hv' hw', p1MassVert]
  have hmass0 : ∑ p ∈ V ∪ Bₗ, v p * wₗ p = 0 := Finset.sum_eq_zero fun p _ => by
    by_cases hpV : p ∈ V
    · have hpB : p ∉ Bₗ := fun h' => by have := (hV p hpV).2; have := hBₗ p h'; omega
      rw [hwₗ p hpB, mul_zero]
    · rw [hv p hpV, zero_mul]
  rw [hmass0, mul_zero, mul_zero, sub_zero]
  have hsub : ∑ p ∈ V ∪ Bₗ, v p * (4 * wₗ p - wₗ (p.1 + 1, p.2) -
      (if 1 ≤ p.1 then wₗ (p.1 - 1, p.2) else 0) - wₗ (p.1, p.2 + 1) - wₗ (p.1, p.2 - 1)) =
      ∑ p ∈ V, v p * (4 * wₗ p - wₗ (p.1 + 1, p.2) -
      (if 1 ≤ p.1 then wₗ (p.1 - 1, p.2) else 0) - wₗ (p.1, p.2 + 1) - wₗ (p.1, p.2 - 1)) := by
    symm; refine Finset.sum_subset Finset.subset_union_left fun p _ hp => by rw [hv p hp, zero_mul]
  rw [hsub, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp1 := (hV p hp).1
  have hp2 := (hV p hp).2
  rw [if_pos hp1]
  have h0 : wₗ p = 0 := hwₗ p fun h' => by have := hBₗ p h'; omega
  have h2 : wₗ (p.1 - 1, p.2) = 0 := hwₗ _ fun h' => by have := hBₗ _ h'; dsimp at this; omega
  have h3 : wₗ (p.1, p.2 + 1) = 0 := hwₗ _ fun h' => by have := hBₗ _ h'; dsimp at this; omega
  have h4 : wₗ (p.1, p.2 - 1) = 0 := hwₗ _ fun h' => by have := hBₗ _ h'; dsimp at this; omega
  rw [h0, h2, h3, h4]
  by_cases hp_eq : p.1 = m - 1
  · rw [if_pos hp_eq, show p.1 + 1 = m by omega]; ring
  · rw [if_neg hp_eq]
    have h1 : wₗ (p.1 + 1, p.2) = 0 := hwₗ _ fun h' => by have := hBₗ _ h'; dsimp at this; omega
    rw [h1]; ring

/-- P1 nodal interpolation `H¹`-convergence on `[0, l] × ℝ` for any smooth compactly supported `ψ`:
if `c_m(p) = ψ(p.1 * h, p.2 * h)` on all grid vertices `p` with `0 ≤ p.1 ≤ m` (and `0` outside),
then `(p1Val, p1Dt, p1Dy)` converges to `(ψ, pdT ψ, pdY 0 ψ)` in `L²([0, l] × ℝ)` as `m → ∞`. -/
private lemma tendsto_p1_nodal_interp_H1 {l : ℝ} (hl : 0 < l) {ψ : SlabPoint 1 → ℝ}
    (hψ_cd : ContDiff ℝ (∞ : WithTop ℕ∞) ψ) (hψ_cs : HasCompactSupport ψ) :
    ∃ R : ℝ, 0 < R ∧ (∀ q : SlabPoint 1, |q.2 0| > R → ψ q = 0) ∧
    ∀ (S : ℕ → Finset GridVertex),
      (∀ m, 3 ≤ m → ∀ p : GridVertex, p.1 ≤ m →
        ψ ((p.1 : ℝ) * (l / (m : ℝ)), euc1MeasEquiv.symm ((p.2 : ℝ) * (l / (m : ℝ)))) ≠ 0 → p ∈ S m) →
      let c (m : ℕ) (p : GridVertex) : ℝ :=
        if p.1 ≤ m then
          ψ ((p.1 : ℝ) * (l / (m : ℝ)), euc1MeasEquiv.symm ((p.2 : ℝ) * (l / (m : ℝ))))
        else 0
      Tendsto (fun m : ℕ => ∫ q in (Set.Ioo (0 : ℝ) l ×ˢ (Set.univ : Set (Euc 1))),
        (p1Val (l / (m : ℝ)) (S m) (c m) q - ψ q) ^ 2) atTop (𝓝 0) ∧
      Tendsto (fun m : ℕ => ∫ q in (Set.Ioo (0 : ℝ) l ×ˢ (Set.univ : Set (Euc 1))),
        (p1Dt (l / (m : ℝ)) (S m) (c m) q - pdT ψ q) ^ 2) atTop (𝓝 0) ∧
      Tendsto (fun m : ℕ => ∫ q in (Set.Ioo (0 : ℝ) l ×ˢ (Set.univ : Set (Euc 1))),
        (p1Dy (l / (m : ℝ)) (S m) (c m) q - pdY 0 ψ q) ^ 2) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall (0 : SlabPoint 1)).mp hψ_cs.isBounded
  set R : ℝ := max C 0 + 1
  have hR_pos : 0 < R := by positivity
  have hψ_supp : ∀ q : SlabPoint 1, |q.2 0| > R → ψ q = 0 := fun q hq => by
    by_contra hne
    have hmem : q ∈ Metric.closedBall (0 : SlabPoint 1) C := hC (subset_closure hne)
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def] at hmem
    have h1 : |q.2 0| ≤ C := by rw [← norm_euc1]; exact (le_max_right _ _).trans hmem
    linarith [le_max_left C 0]
  refine ⟨R, hR_pos, hψ_supp, ?_⟩
  intro S hS c
  have hψ_cd1 := hψ_cd.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)
  have hψt_cont : Continuous (pdT ψ) := (hψ_cd1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hψy_cont : Continuous (pdY 0 ψ) := (hψ_cd1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hψt_cs : HasCompactSupport (pdT ψ) :=
    HasCompactSupport.comp_left (hψ_cs.fderiv ℝ) (g := fun L : SlabPoint 1 →L[ℝ] ℝ => L (1, 0)) rfl
  have hψy_cs : HasCompactSupport (pdY 0 ψ) :=
    HasCompactSupport.comp_left (hψ_cs.fderiv ℝ) (g := fun L : SlabPoint 1 →L[ℝ] ℝ => L (0, EuclideanSpace.single 0 1)) rfl
  -- Compactly supported continuous functions are uniformly continuous!
  have hψ_uc : UniformContinuous ψ := hψ_cs.uniformContinuous_of_continuous hψ_cd.continuous
  have hψt_uc : UniformContinuous (pdT ψ) := hψt_cs.uniformContinuous_of_continuous hψt_cont
  have hψy_uc : UniformContinuous (pdY 0 ψ) := hψy_cs.uniformContinuous_of_continuous hψy_cont
  -- Support of pdT ψ and pdY 0 ψ is inside |q.2 0| ≤ R
  have hψ_deriv_supp : ∀ q : SlabPoint 1, |q.2 0| > R → pdT ψ q = 0 ∧ pdY 0 ψ q = 0 := fun q hq => by
    have hopen : IsOpen {q' : SlabPoint 1 | |q'.2 0| > R} :=
      isOpen_lt continuous_const (continuous_abs.comp continuous_slabY0)
    have hev : ψ =ᶠ[𝓝 q] 0 := Filter.eventuallyEq_of_mem (hopen.mem_nhds hq) fun q' hq' => hψ_supp q' hq'
    have hfd : fderiv ℝ ψ q = 0 := by rw [hev.fderiv_eq]; simp
    exact ⟨by unfold pdT; rw [hfd]; rfl, by unfold pdY; rw [hfd]; rfl⟩
  set volBox : ℝ := l * (2 * (R + 2))
  have hvolBox_pos : 0 < volBox := by positivity
  have hpt_small : ∀ η > 0, ∃ M₀ : ℕ, 3 ≤ M₀ ∧ ∀ m ≥ M₀,
      let h := l / (m : ℝ)
      (∀ q : SlabPoint 1, 0 < q.1 → q.1 < l → |q.2 0| > R + 2 →
        p1Val h (S m) (c m) q = 0 ∧ p1Dt h (S m) (c m) q = 0 ∧ p1Dy h (S m) (c m) q = 0) ∧
      (∀ᵐ q : SlabPoint 1 ∂volume, 0 < q.1 → q.1 < l →
        |p1Val h (S m) (c m) q - ψ q| ≤ η ∧
        |p1Dt h (S m) (c m) q - pdT ψ q| ≤ η ∧
        |p1Dy h (S m) (c m) q - pdY 0 ψ q| ≤ η) := by
    intro η hη
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuous_iff.mp hψ_uc (η / 3) (by positivity)
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.uniformContinuous_iff.mp hψt_uc (η / 2) (by positivity)
    obtain ⟨δ₃, hδ₃_pos, hδ₃⟩ := Metric.uniformContinuous_iff.mp hψy_uc (η / 2) (by positivity)
    set δ := min (min δ₁ (min δ₂ δ₃)) 1
    have hδ_pos : 0 < δ := lt_min (lt_min hδ₁_pos (lt_min hδ₂_pos hδ₃_pos)) one_pos
    obtain ⟨M₀, hM₀⟩ := exists_nat_gt (2 * l / δ)
    refine ⟨max M₀ 3, le_max_right _ _, fun m hm => ?_⟩
    have hm3 : 3 ≤ m := (le_max_right M₀ 3).trans hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    set h : ℝ := l / (m : ℝ)
    have hh : 0 < h := by dsimp [h]; positivity
    have hh_lt : 2 * h < δ := by
      have hm_gt : 2 * l / δ < (m : ℝ) := lt_of_lt_of_le hM₀ (by exact_mod_cast (le_max_left M₀ 3).trans hm)
      have h1 := (div_lt_iff₀ hδ_pos).mp hm_gt
      have h2 : 2 * h = 2 * l / (m : ℝ) := by dsimp [h]; ring
      rw [h2, div_lt_iff₀ hm_pos]; linarith
    have hh_le1 : h ≤ 1 := by
      have : δ ≤ 1 := min_le_right _ _; linarith
    constructor
    · intro q _ _ hq
      have hzero_p : ∀ p ∈ S m, c m p * hatNode h p q = 0 ∧ c m p * hatNodeDt h p q = 0 ∧ c m p * hatNodeDy h p q = 0 := by
        intro p _
        by_cases hmem : q ∈ nodeStar h p
        · have hy : |(p.2 : ℝ) * h| > R := by
            have := abs_add_le (q.2 0 - (p.2 : ℝ) * h) ((p.2 : ℝ) * h)
            rw [sub_add_cancel] at this
            have := hmem.2.1; linarith
          have hc0 : c m p = 0 := by
            dsimp [c]; split_ifs
            · exact hψ_supp _ (by simpa [euc1MeasEquiv_symm_apply] using hy)
            · rfl
          simp [hc0]
        · simp [hatNode_zero_outside hh p hmem, hatNodeDt_zero_outside hh p hmem, hatNodeDy_zero_outside hh p hmem]
      exact ⟨Finset.sum_eq_zero fun p hp => (hzero_p p hp).1,
        Finset.sum_eq_zero fun p hp => (hzero_p p hp).2.1,
        Finset.sum_eq_zero fun p hp => (hzero_p p hp).2.2⟩
    · have hae_x : ∀ᵐ z : ℝ × ℝ ∂volume, ∀ i ∈ Finset.Icc (0 : ℤ) (m : ℤ), z.1 ≠ (i : ℝ) * h :=
        (Finset.eventually_all _).mpr fun i _ => ae_ne_line_fst ((i : ℝ) * h)
      have hae_y : ∀ᵐ z : ℝ × ℝ ∂volume, ∀ j : ℤ, z.2 ≠ (j : ℝ) * h :=
        ae_all_iff.mpr fun j => ae_ne_line_snd ((j : ℝ) * h)
      have hae_d : ∀ᵐ z : ℝ × ℝ ∂volume, ∀ k : ℤ, z.1 + z.2 ≠ (k : ℝ) * h :=
        ae_all_iff.mpr fun k => ae_ne_line_add ((k : ℝ) * h)
      have hae_prod : ∀ᵐ z : ℝ × ℝ ∂volume,
          (∀ i ∈ Finset.Icc (0 : ℤ) (m : ℤ), z.1 ≠ (i : ℝ) * h) ∧
          (∀ j : ℤ, z.2 ≠ (j : ℝ) * h) ∧ (∀ k : ℤ, z.1 + z.2 ≠ (k : ℝ) * h) := by
        filter_upwards [hae_x, hae_y, hae_d] with z h1 h2 h3; exact ⟨h1, h2, h3⟩
      filter_upwards [volume_preserving_slab1MeasEquiv.quasiMeasurePreserving.ae hae_prod] with q ⟨hqx, hqy, hqd⟩ ht0 htl
      have hm_eq : (m : ℝ) * h = l := by dsimp [h]; field_simp [hm_pos.ne']
      set iz : ℤ := ⌊q.1 / h⌋
      set i : ℕ := iz.toNat
      set j : ℤ := ⌊q.2 0 / h⌋
      have hi0 : 0 ≤ iz := Int.le_floor.mpr (by rw [Int.cast_zero]; positivity)
      have hiz_eq : (i : ℤ) = iz := Int.toNat_of_nonneg hi0
      have hi_r : (i : ℝ) = (iz : ℝ) := by exact_mod_cast hiz_eq
      have hi_lt : i ≤ m - 1 := by
        have hlt : q.1 / h < (m : ℝ) := (div_lt_iff₀ hh).mpr (by linarith [hm_eq])
        have h1 : iz < (m : ℤ) := Int.floor_lt.mpr (by exact_mod_cast hlt : q.1 / h < ((m : ℤ) : ℝ))
        omega
      have hu_pos : 0 < q.1 / h - (i : ℝ) := by
        have hle : (i : ℝ) ≤ q.1 / h := by rw [hi_r]; exact Int.floor_le (q.1 / h)
        have hne : q.1 / h ≠ (i : ℝ) := fun h0 => by
          have h1 := hqx (i : ℤ) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          simp only [Int.cast_natCast] at h1
          exact h1 ((div_eq_iff hh.ne').mp h0)
        exact lt_of_le_of_ne (by linarith) (fun h0 => hne (by linarith))
      have hu_lt1 : q.1 / h - (i : ℝ) < 1 := by rw [hi_r]; linarith [Int.lt_floor_add_one (q.1 / h)]
      have hv_pos : 0 < q.2 0 / h - (j : ℝ) := by
        have hle := Int.floor_le (q.2 0 / h)
        have hne : q.2 0 / h ≠ (j : ℝ) := fun h0 => hqy j ((div_eq_iff hh.ne').mp h0)
        exact lt_of_le_of_ne (by linarith) (fun h0 => hne (by linarith))
      have hv_lt1 : q.2 0 / h - (j : ℝ) < 1 := by linarith [Int.lt_floor_add_one (q.2 0 / h)]
      have hdiag_ne : (q.1 / h - (i : ℝ)) + (q.2 0 / h - (j : ℝ)) ≠ 1 := fun h0 => by
        have : (q.1 + q.2 0) / h = (((i : ℤ) + j + 1 : ℤ) : ℝ) := by rw [add_div]; push_cast; linarith
        exact hqd ((i : ℤ) + j + 1) ((div_eq_iff hh.ne').mp this)
      -- Helper: c m vanishes outside S m!
      have hc_supp : ∀ p, p ∉ S m → c m p = 0 := fun p hp => by
        dsimp [c]; split_ifs with h1
        · by_contra hne; exact hp (hS m (by omega) p h1 hne)
        · rfl
      -- Helper: 1D MVT for horizontal and vertical edges!
      have hmvt_t : ∀ (a : ℕ) (b : ℤ), ∃ ξ ∈ Set.Ioo ((a : ℝ) * h) (((a : ℝ) + 1) * h),
          h⁻¹ * (ψ ((((a : ℝ) + 1) * h), euc1MeasEquiv.symm ((b : ℝ) * h)) -
            ψ ((a : ℝ) * h, euc1MeasEquiv.symm ((b : ℝ) * h))) =
          pdT ψ (ξ, euc1MeasEquiv.symm ((b : ℝ) * h)) := by
        intro a b
        let φt : ℝ → ℝ := fun t => ψ (t, euc1MeasEquiv.symm ((b : ℝ) * h))
        have hφt_der : ∀ t : ℝ, HasDerivAt φt (pdT ψ (t, euc1MeasEquiv.symm ((b : ℝ) * h))) t := fun t => by
          have h1 := (hψ_cd1.differentiable one_ne_zero (t, euc1MeasEquiv.symm ((b : ℝ) * h))).hasFDerivAt
          have hline : HasDerivAt (fun s : ℝ => ((s, euc1MeasEquiv.symm ((b : ℝ) * h)) : SlabPoint 1)) (1, (0 : Euc 1)) t :=
            (hasDerivAt_id t).prodMk (hasDerivAt_const t _)
          exact h1.comp_hasDerivAt t hline
        obtain ⟨ξ, hξ, hmvt⟩ := exists_hasDerivAt_eq_slope φt (fun t => pdT ψ (t, euc1MeasEquiv.symm ((b : ℝ) * h)))
          (by linarith : (a : ℝ) * h < ((a : ℝ) + 1) * h)
          (fun t _ => (hφt_der t).continuousAt.continuousWithinAt)
          (fun t _ => hφt_der t)
        refine ⟨ξ, hξ, ?_⟩
        rw [hmvt, show ((a : ℝ) + 1) * h - (a : ℝ) * h = h by ring, div_eq_inv_mul]
      have hmvt_y : ∀ (a : ℕ) (b : ℤ), ∃ ζ ∈ Set.Ioo ((b : ℝ) * h) (((b : ℝ) + 1) * h),
          h⁻¹ * (ψ ((a : ℝ) * h, euc1MeasEquiv.symm (((b : ℝ) + 1) * h)) -
            ψ ((a : ℝ) * h, euc1MeasEquiv.symm ((b : ℝ) * h))) =
          pdY 0 ψ ((a : ℝ) * h, euc1MeasEquiv.symm ζ) := by
        intro a b
        let φy : ℝ → ℝ := fun y => ψ ((a : ℝ) * h, euc1MeasEquiv.symm y)
        have hφy_der : ∀ y : ℝ, HasDerivAt φy (pdY 0 ψ ((a : ℝ) * h, euc1MeasEquiv.symm y)) y := fun y => by
          have h1 := (hψ_cd1.differentiable one_ne_zero ((a : ℝ) * h, euc1MeasEquiv.symm y)).hasFDerivAt
          have hline2 : HasDerivAt (fun r : ℝ => euc1MeasEquiv.symm r) (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) y := by
            have hlin : (fun r : ℝ => euc1MeasEquiv.symm r) = fun r : ℝ => r • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
              ext r k; have hk : k = 0 := Subsingleton.elim k 0; subst hk
              simp [euc1MeasEquiv_symm_apply, EuclideanSpace.single]
            rw [hlin]; simpa using (hasDerivAt_id y).smul_const (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
          exact h1.comp_hasDerivAt y ((hasDerivAt_const y _).prodMk hline2)
        obtain ⟨ζ, hζ, hmvt⟩ := exists_hasDerivAt_eq_slope φy (fun y => pdY 0 ψ ((a : ℝ) * h, euc1MeasEquiv.symm y))
          (by linarith : (b : ℝ) * h < ((b : ℝ) + 1) * h)
          (fun y _ => (hφy_der y).continuousAt.continuousWithinAt)
          (fun y _ => hφy_der y)
        refine ⟨ζ, hζ, ?_⟩
        rw [hmvt, show ((b : ℝ) + 1) * h - (b : ℝ) * h = h by ring, div_eq_inv_mul]
      have hdist_box : ∀ (t' y' : ℝ), (i : ℝ) * h ≤ t' → t' ≤ ((i : ℝ) + 1) * h →
          (j : ℝ) * h ≤ y' → y' ≤ ((j : ℝ) + 1) * h →
          dist ((t', euc1MeasEquiv.symm y') : SlabPoint 1) q < δ := fun t' y' ht1 ht2 hy1 hy2 => by
        rw [Prod.dist_eq, max_lt_iff]
        have hqt1 : (i : ℝ) * h < q.1 := (lt_div_iff₀ hh).mp (by linarith : (i : ℝ) < q.1 / h)
        have hqt2 : q.1 < ((i : ℝ) + 1) * h := (div_lt_iff₀ hh).mp (by linarith : q.1 / h < (i : ℝ) + 1)
        have hqy1 : (j : ℝ) * h < q.2 0 := (lt_div_iff₀ hh).mp (by linarith : (j : ℝ) < q.2 0 / h)
        have hqy2 : q.2 0 < ((j : ℝ) + 1) * h := (div_lt_iff₀ hh).mp (by linarith : q.2 0 / h < (j : ℝ) + 1)
        constructor
        · rw [Real.dist_eq, abs_lt]; constructor <;> linarith
        · rw [dist_eq_norm, norm_euc1, PiLp.sub_apply, euc1MeasEquiv_symm_apply, abs_lt]
          constructor <;> linarith
      have hc00 : c m (i, j) = ψ ((i : ℝ) * h, euc1MeasEquiv.symm ((j : ℝ) * h)) := by
        dsimp [c]; rw [if_pos (by omega)]
      have hc10 : c m (i + 1, j) = ψ ((((i : ℝ) + 1) * h), euc1MeasEquiv.symm ((j : ℝ) * h)) := by
        dsimp [c]; rw [if_pos (by omega)]; push_cast; rfl
      have hc01 : c m (i, j + 1) = ψ ((i : ℝ) * h, euc1MeasEquiv.symm ((((j : ℝ) + 1) * h))) := by
        dsimp [c]; rw [if_pos (by omega)]; push_cast; rfl
      have hc11 : c m (i + 1, j + 1) = ψ ((((i : ℝ) + 1) * h), euc1MeasEquiv.symm ((((j : ℝ) + 1) * h))) := by
        dsimp [c]; rw [if_pos (by omega)]; push_cast; rfl
      have hprod_ne : ∀ (p : GridVertex) (a : ℕ) (b : ℤ), p ≠ (a, b) → ((p.1 : ℤ), p.2) ≠ ((a : ℤ), b) := fun p a b hne h0 => by
        have h1 := congrArg Prod.fst h0; have h2 := congrArg Prod.snd h0
        dsimp at h1 h2; exact hne (Prod.ext (by exact_mod_cast h1) h2)
      rcases lt_or_gt_of_ne hdiag_ne with hlt | hgt
      · have hz : (q.1, q.2 0) ∈ triLow h ((i : ℤ), j) := by
          change 0 < q.1 / h - ((i : ℤ) : ℝ) ∧ 0 < q.2 0 / h - (j : ℝ) ∧
            (q.1 / h - ((i : ℤ) : ℝ)) + (q.2 0 / h - (j : ℝ)) < 1
          simpa using And.intro hu_pos (And.intro hv_pos hlt)
        have hsum3 : ∀ (f : GridVertex → ℝ),
            (∀ p : GridVertex, p ≠ (i, j) → p ≠ (i + 1, j) → p ≠ (i, j + 1) → f p = 0) →
            ∑ p ∈ S m, c m p * f p = c m (i, j) * f (i, j) + c m (i + 1, j) * f (i + 1, j) +
              c m (i, j + 1) * f (i, j + 1) := by
          intro f hf
          let T3 : Finset GridVertex := {(i, j), (i + 1, j), (i, j + 1)}
          have h1 : ∑ p ∈ S m, c m p * f p = ∑ p ∈ S m ∪ T3, c m p * f p :=
            Finset.sum_subset Finset.subset_union_left fun p _ hp => by rw [hc_supp p hp, zero_mul]
          have h2 : ∑ p ∈ S m ∪ T3, c m p * f p = ∑ p ∈ T3, c m p * f p := by
            symm; refine Finset.sum_subset Finset.subset_union_right fun p _ hp => ?_
            rw [hf p (fun h0 => hp (by simp [T3, h0])) (fun h0 => hp (by simp [T3, h0]))
              (fun h0 => hp (by simp [T3, h0])), mul_zero]
          rw [h1, h2]
          have e1 : (i, j) ≠ (i + 1, j) := fun h0 => by have := congrArg Prod.fst h0; dsimp at this; omega
          have e2 : (i, j) ≠ (i, j + 1) := fun h0 => by have := congrArg Prod.snd h0; dsimp at this; omega
          have e3 : (i + 1, j) ≠ (i, j + 1) := fun h0 => by have := congrArg Prod.fst h0; dsimp at this; omega
          simp [T3, e1, e2, e3]; ring
        have hval_eq : p1Val h (S m) (c m) q =
            c m (i, j) * (1 - (q.1 / h - (i : ℝ)) - (q.2 0 / h - (j : ℝ))) +
            c m (i + 1, j) * (q.1 / h - (i : ℝ)) + c m (i, j + 1) * (q.2 0 / h - (j : ℝ)) := by
          unfold p1Val hatNode
          rw [hsum3 _ (fun p h1 h2 h3 => by
            have := (hat_on_triLow hh ((i : ℤ), j) ((p.1 : ℤ), p.2) hz).1
            have ne1 := hprod_ne p i j h1
            have ne2 : ((p.1 : ℤ), p.2) ≠ ((i : ℤ) + 1, j) := by simpa using hprod_ne p (i + 1) j h2
            have ne3 := hprod_ne p i (j + 1) h3
            simpa [ne1, ne2, ne3] using this)]
          have ha := (hat_on_triLow hh ((i : ℤ), j) ((i : ℤ), j) hz).1
          have hb := (hat_on_triLow hh ((i : ℤ), j) ((i : ℤ) + 1, j) hz).1
          have hc' := (hat_on_triLow hh ((i : ℤ), j) ((i : ℤ), j + 1) hz).1
          have e1 : ((i : ℤ) + 1, j) ≠ ((i : ℤ), j) := fun h0 => by have := congrArg Prod.fst h0; dsimp at this; omega
          have e2 : ((i : ℤ), j + 1) ≠ ((i : ℤ), j) := fun h0 => by have := congrArg Prod.snd h0; dsimp at this; omega
          have e3 : ((i : ℤ), j + 1) ≠ ((i : ℤ) + 1, j) := fun h0 => by have := congrArg Prod.fst h0; dsimp at this; omega
          simp only [↓reduceIte, e1, e2, e3, Int.cast_natCast, Int.cast_add, Int.cast_one] at ha hb hc'
          push_cast; rw [ha, hb, hc']
        have hdt_eq : p1Dt h (S m) (c m) q = h⁻¹ * (c m (i + 1, j) - c m (i, j)) := by
          unfold p1Dt hatNodeDt
          rw [hsum3 _ (fun p h1 h2 _ => by
            have := (hat_on_triLow hh ((i : ℤ), j) ((p.1 : ℤ), p.2) hz).2.1
            have ne1 := hprod_ne p i j h1
            have ne2 : ((p.1 : ℤ), p.2) ≠ ((i : ℤ) + 1, j) := by simpa using hprod_ne p (i + 1) j h2
            simp only [ne1, ne2, ↓reduceIte, Int.cast_natCast] at this
            rw [this, mul_zero])]
          have ha := (hat_on_triLow hh ((i : ℤ), j) ((i : ℤ), j) hz).2.1
          have hb := (hat_on_triLow hh ((i : ℤ), j) ((i : ℤ) + 1, j) hz).2.1
          have hc' := (hat_on_triLow hh ((i : ℤ), j) ((i : ℤ), j + 1) hz).2.1
          have e1 : ((i : ℤ) + 1, j) ≠ ((i : ℤ), j) := fun h0 => by have := congrArg Prod.fst h0; dsimp at this; omega
          have e2 : ((i : ℤ), j + 1) ≠ ((i : ℤ), j) := fun h0 => by have := congrArg Prod.snd h0; dsimp at this; omega
          have e3 : ((i : ℤ), j + 1) ≠ ((i : ℤ) + 1, j) := fun h0 => by have := congrArg Prod.fst h0; dsimp at this; omega
          simp only [↓reduceIte, e1, e2, e3, Int.cast_natCast, Int.cast_add, Int.cast_one] at ha hb hc'
          push_cast; rw [ha, hb, hc']; ring
        have hdy_eq : p1Dy h (S m) (c m) q = h⁻¹ * (c m (i, j + 1) - c m (i, j)) := by
          unfold p1Dy hatNodeDy
          rw [hsum3 _ (fun p h1 _ h3 => by
            have := (hat_on_triLow hh ((i : ℤ), j) ((p.1 : ℤ), p.2) hz).2.2
            have ne1 := hprod_ne p i j h1
            have ne3 := hprod_ne p i (j + 1) h3
            simp only [ne1, ne3, ↓reduceIte, Int.cast_natCast] at this
            rw [this, mul_zero])]
          have ha := (hat_on_triLow hh ((i : ℤ), j) ((i : ℤ), j) hz).2.2
          have hb := (hat_on_triLow hh ((i : ℤ), j) ((i : ℤ) + 1, j) hz).2.2
          have hc' := (hat_on_triLow hh ((i : ℤ), j) ((i : ℤ), j + 1) hz).2.2
          have e1 : ((i : ℤ) + 1, j) ≠ ((i : ℤ), j) := fun h0 => by have := congrArg Prod.fst h0; dsimp at this; omega
          have e2 : ((i : ℤ), j + 1) ≠ ((i : ℤ), j) := fun h0 => by have := congrArg Prod.snd h0; dsimp at this; omega
          have e3 : ((i : ℤ) + 1, j) ≠ ((i : ℤ), j + 1) := fun h0 => by have := congrArg Prod.fst h0; dsimp at this; omega
          simp only [↓reduceIte, e1, e2, e3, Int.cast_natCast, Int.cast_add, Int.cast_one] at ha hb hc'
          push_cast; rw [ha, hb, hc']; ring
        refine ⟨?_, ?_, ?_⟩
        · rw [hval_eq, hc00, hc10, hc01]
          set u := q.1 / h - (i : ℝ); set v := q.2 0 / h - (j : ℝ)
          have h1 : |ψ ((i : ℝ) * h, euc1MeasEquiv.symm ((j : ℝ) * h)) - ψ q| < η / 3 := by
            simpa [Real.dist_eq] using hδ₁ ((hdist_box _ _ le_rfl (by linarith) le_rfl (by linarith)).trans_le
              ((min_le_left _ _).trans (min_le_left _ _)))
          have h2 : |ψ ((((i : ℝ) + 1) * h), euc1MeasEquiv.symm ((j : ℝ) * h)) - ψ q| < η / 3 := by
            simpa [Real.dist_eq] using hδ₁ ((hdist_box _ _ (by linarith) le_rfl le_rfl (by linarith)).trans_le
              ((min_le_left _ _).trans (min_le_left _ _)))
          have h3 : |ψ ((i : ℝ) * h, euc1MeasEquiv.symm ((((j : ℝ) + 1) * h))) - ψ q| < η / 3 := by
            simpa [Real.dist_eq] using hδ₁ ((hdist_box _ _ le_rfl (by linarith) (by linarith) le_rfl).trans_le
              ((min_le_left _ _).trans (min_le_left _ _)))
          have halg : ψ ((i : ℝ) * h, euc1MeasEquiv.symm ((j : ℝ) * h)) * (1 - u - v) +
              ψ ((((i : ℝ) + 1) * h), euc1MeasEquiv.symm ((j : ℝ) * h)) * u +
              ψ ((i : ℝ) * h, euc1MeasEquiv.symm ((((j : ℝ) + 1) * h))) * v - ψ q =
              (ψ ((i : ℝ) * h, euc1MeasEquiv.symm ((j : ℝ) * h)) - ψ q) * (1 - u - v) +
              (ψ ((((i : ℝ) + 1) * h), euc1MeasEquiv.symm ((j : ℝ) * h)) - ψ q) * u +
              (ψ ((i : ℝ) * h, euc1MeasEquiv.symm ((((j : ℝ) + 1) * h))) - ψ q) * v := by ring
          rw [halg]
          calc |_ + _ + _| ≤ |_ * (1 - u - v)| + |_ * u| + |_ * v| :=
                (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
            _ ≤ (η / 3) * (1 - u - v) + (η / 3) * u + (η / 3) * v := by
                rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - u - v),
                  abs_of_nonneg hu_pos.le, abs_of_nonneg hv_pos.le]
                exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right h1.le (by linarith))
                  (mul_le_mul_of_nonneg_right h2.le hu_pos.le)) (mul_le_mul_of_nonneg_right h3.le hv_pos.le)
            _ = η / 3 := by ring
            _ ≤ η := by linarith
        · obtain ⟨ξ, hξ, hmvt⟩ := hmvt_t i j
          rw [hdt_eq, hc10, hc00, hmvt]
          have h1 : |pdT ψ (ξ, euc1MeasEquiv.symm ((j : ℝ) * h)) - pdT ψ q| < η / 2 := by
            simpa [Real.dist_eq] using hδ₂ ((hdist_box _ _ hξ.1.le hξ.2.le le_rfl (by linarith)).trans_le
              ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
          linarith
        · obtain ⟨ζ, hζ, hmvt⟩ := hmvt_y i j
          rw [hdy_eq, hc01, hc00, hmvt]
          have h1 : |pdY 0 ψ ((i : ℝ) * h, euc1MeasEquiv.symm ζ) - pdY 0 ψ q| < η / 2 := by
            simpa [Real.dist_eq] using hδ₃ ((hdist_box _ _ le_rfl (by linarith) hζ.1.le hζ.2.le).trans_le
              ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
          linarith
      · have hz : (q.1, q.2 0) ∈ triHigh h ((i : ℤ), j) := by
          change 0 < (((i : ℤ) : ℝ) + 1) - q.1 / h ∧ 0 < ((j : ℝ) + 1) - q.2 0 / h ∧
            ((((i : ℤ) : ℝ) + 1) - q.1 / h) + (((j : ℝ) + 1) - q.2 0 / h) < 1
          simp only [Int.cast_natCast]; exact ⟨by linarith, by linarith, by linarith⟩
        have hsum3 : ∀ (f : GridVertex → ℝ),
            (∀ p : GridVertex, p ≠ (i + 1, j + 1) → p ≠ (i, j + 1) → p ≠ (i + 1, j) → f p = 0) →
            ∑ p ∈ S m, c m p * f p = c m (i + 1, j + 1) * f (i + 1, j + 1) +
              c m (i, j + 1) * f (i, j + 1) + c m (i + 1, j) * f (i + 1, j) := by
          intro f hf
          let T3 : Finset GridVertex := {(i + 1, j + 1), (i, j + 1), (i + 1, j)}
          have h1 : ∑ p ∈ S m, c m p * f p = ∑ p ∈ S m ∪ T3, c m p * f p :=
            Finset.sum_subset Finset.subset_union_left fun p _ hp => by rw [hc_supp p hp, zero_mul]
          have h2 : ∑ p ∈ S m ∪ T3, c m p * f p = ∑ p ∈ T3, c m p * f p := by
            symm; refine Finset.sum_subset Finset.subset_union_right fun p _ hp => ?_
            rw [hf p (fun h0 => hp (by simp [T3, h0])) (fun h0 => hp (by simp [T3, h0]))
              (fun h0 => hp (by simp [T3, h0])), mul_zero]
          rw [h1, h2]
          have e1 : (i + 1, j + 1) ≠ (i, j + 1) := fun h0 => by have := congrArg Prod.fst h0; dsimp at this; omega
          have e2 : (i + 1, j + 1) ≠ (i + 1, j) := fun h0 => by have := congrArg Prod.snd h0; dsimp at this; omega
          have e3 : (i, j + 1) ≠ (i + 1, j) := fun h0 => by have := congrArg Prod.fst h0; dsimp at this; omega
          simp [T3, e1, e2, e3]; ring
        have hval_eq : p1Val h (S m) (c m) q =
            c m (i + 1, j + 1) * (1 - (((i : ℝ) + 1) - q.1 / h) - (((j : ℝ) + 1) - q.2 0 / h)) +
            c m (i, j + 1) * (((i : ℝ) + 1) - q.1 / h) + c m (i + 1, j) * (((j : ℝ) + 1) - q.2 0 / h) := by
          unfold p1Val hatNode
          rw [hsum3 _ (fun p h1 h2 h3 => by
            have := (hat_on_triHigh hh ((i : ℤ), j) ((p.1 : ℤ), p.2) hz).1
            have ne1 : ((p.1 : ℤ), p.2) ≠ ((i : ℤ) + 1, j + 1) := by simpa using hprod_ne p (i + 1) (j + 1) h1
            have ne2 := hprod_ne p i (j + 1) h2
            have ne3 : ((p.1 : ℤ), p.2) ≠ ((i : ℤ) + 1, j) := by simpa using hprod_ne p (i + 1) j h3
            simpa [ne1, ne2, ne3] using this)]
          have ha := (hat_on_triHigh hh ((i : ℤ), j) ((i : ℤ) + 1, j + 1) hz).1
          have hb := (hat_on_triHigh hh ((i : ℤ), j) ((i : ℤ), j + 1) hz).1
          have hc' := (hat_on_triHigh hh ((i : ℤ), j) ((i : ℤ) + 1, j) hz).1
          have e1 : ((i : ℤ), j + 1) ≠ ((i : ℤ) + 1, j + 1) := fun h0 => by have := congrArg Prod.fst h0; dsimp at this; omega
          have e2 : ((i : ℤ) + 1, j) ≠ ((i : ℤ) + 1, j + 1) := fun h0 => by have := congrArg Prod.snd h0; dsimp at this; omega
          have e3 : ((i : ℤ) + 1, j) ≠ ((i : ℤ), j + 1) := fun h0 => by have := congrArg Prod.fst h0; dsimp at this; omega
          simp only [↓reduceIte, e1, e2, e3, Int.cast_natCast, Int.cast_add, Int.cast_one] at ha hb hc'
          push_cast; rw [ha, hb, hc']
        have hdt_eq : p1Dt h (S m) (c m) q = h⁻¹ * (c m (i + 1, j + 1) - c m (i, j + 1)) := by
          unfold p1Dt hatNodeDt
          rw [hsum3 _ (fun p h1 h2 _ => by
            have := (hat_on_triHigh hh ((i : ℤ), j) ((p.1 : ℤ), p.2) hz).2.1
            have ne1 : ((p.1 : ℤ), p.2) ≠ ((i : ℤ) + 1, j + 1) := by simpa using hprod_ne p (i + 1) (j + 1) h1
            have ne2 := hprod_ne p i (j + 1) h2
            simp only [ne1, ne2, ↓reduceIte, Int.cast_natCast] at this
            rw [this, mul_zero])]
          have ha := (hat_on_triHigh hh ((i : ℤ), j) ((i : ℤ) + 1, j + 1) hz).2.1
          have hb := (hat_on_triHigh hh ((i : ℤ), j) ((i : ℤ), j + 1) hz).2.1
          have hc' := (hat_on_triHigh hh ((i : ℤ), j) ((i : ℤ) + 1, j) hz).2.1
          have e1 : ((i : ℤ), j + 1) ≠ ((i : ℤ) + 1, j + 1) := fun h0 => by have := congrArg Prod.fst h0; dsimp at this; omega
          have e2 : ((i : ℤ) + 1, j) ≠ ((i : ℤ) + 1, j + 1) := fun h0 => by have := congrArg Prod.snd h0; dsimp at this; omega
          have e3 : ((i : ℤ) + 1, j) ≠ ((i : ℤ), j + 1) := fun h0 => by have := congrArg Prod.fst h0; dsimp at this; omega
          simp only [↓reduceIte, e1, e2, e3, Int.cast_natCast, Int.cast_add, Int.cast_one] at ha hb hc'
          push_cast; rw [ha, hb, hc']; ring
        have hdy_eq : p1Dy h (S m) (c m) q = h⁻¹ * (c m (i + 1, j + 1) - c m (i + 1, j)) := by
          unfold p1Dy hatNodeDy
          rw [hsum3 _ (fun p h1 _ h3 => by
            have := (hat_on_triHigh hh ((i : ℤ), j) ((p.1 : ℤ), p.2) hz).2.2
            have ne1 : ((p.1 : ℤ), p.2) ≠ ((i : ℤ) + 1, j + 1) := by simpa using hprod_ne p (i + 1) (j + 1) h1
            have ne3 : ((p.1 : ℤ), p.2) ≠ ((i : ℤ) + 1, j) := by simpa using hprod_ne p (i + 1) j h3
            simp only [ne1, ne3, ↓reduceIte, Int.cast_natCast] at this
            rw [this, mul_zero])]
          have ha := (hat_on_triHigh hh ((i : ℤ), j) ((i : ℤ) + 1, j + 1) hz).2.2
          have hb := (hat_on_triHigh hh ((i : ℤ), j) ((i : ℤ), j + 1) hz).2.2
          have hc' := (hat_on_triHigh hh ((i : ℤ), j) ((i : ℤ) + 1, j) hz).2.2
          have e1 : ((i : ℤ), j + 1) ≠ ((i : ℤ) + 1, j + 1) := fun h0 => by have := congrArg Prod.fst h0; dsimp at this; omega
          have e2 : ((i : ℤ) + 1, j) ≠ ((i : ℤ) + 1, j + 1) := fun h0 => by have := congrArg Prod.snd h0; dsimp at this; omega
          have e3 : ((i : ℤ), j + 1) ≠ ((i : ℤ) + 1, j) := fun h0 => by have := congrArg Prod.fst h0; dsimp at this; omega
          simp only [↓reduceIte, e1, e2, e3, Int.cast_natCast, Int.cast_add, Int.cast_one] at ha hb hc'
          push_cast; rw [ha, hb, hc']; ring
        refine ⟨?_, ?_, ?_⟩
        · rw [hval_eq, hc11, hc01, hc10]
          set u' := ((i : ℝ) + 1) - q.1 / h; set v' := ((j : ℝ) + 1) - q.2 0 / h
          have h1 : |ψ ((((i : ℝ) + 1) * h), euc1MeasEquiv.symm ((((j : ℝ) + 1) * h))) - ψ q| < η / 3 := by
            simpa [Real.dist_eq] using hδ₁ ((hdist_box _ _ (by linarith) le_rfl (by linarith) le_rfl).trans_le
              ((min_le_left _ _).trans (min_le_left _ _)))
          have h2 : |ψ ((i : ℝ) * h, euc1MeasEquiv.symm ((((j : ℝ) + 1) * h))) - ψ q| < η / 3 := by
            simpa [Real.dist_eq] using hδ₁ ((hdist_box _ _ le_rfl (by linarith) (by linarith) le_rfl).trans_le
              ((min_le_left _ _).trans (min_le_left _ _)))
          have h3 : |ψ ((((i : ℝ) + 1) * h), euc1MeasEquiv.symm ((j : ℝ) * h)) - ψ q| < η / 3 := by
            simpa [Real.dist_eq] using hδ₁ ((hdist_box _ _ (by linarith) le_rfl le_rfl (by linarith)).trans_le
              ((min_le_left _ _).trans (min_le_left _ _)))
          have halg : ψ ((((i : ℝ) + 1) * h), euc1MeasEquiv.symm ((((j : ℝ) + 1) * h))) * (1 - u' - v') +
              ψ ((i : ℝ) * h, euc1MeasEquiv.symm ((((j : ℝ) + 1) * h))) * u' +
              ψ ((((i : ℝ) + 1) * h), euc1MeasEquiv.symm ((j : ℝ) * h)) * v' - ψ q =
              (ψ ((((i : ℝ) + 1) * h), euc1MeasEquiv.symm ((((j : ℝ) + 1) * h))) - ψ q) * (1 - u' - v') +
              (ψ ((i : ℝ) * h, euc1MeasEquiv.symm ((((j : ℝ) + 1) * h))) - ψ q) * u' +
              (ψ ((((i : ℝ) + 1) * h), euc1MeasEquiv.symm ((j : ℝ) * h)) - ψ q) * v' := by ring
          rw [halg]
          calc |_ + _ + _| ≤ |_ * (1 - u' - v')| + |_ * u'| + |_ * v'| :=
                (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
            _ ≤ (η / 3) * (1 - u' - v') + (η / 3) * u' + (η / 3) * v' := by
                rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - u' - v'),
                  abs_of_nonneg (by linarith : 0 ≤ u'), abs_of_nonneg (by linarith : 0 ≤ v')]
                exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right h1.le (by linarith))
                  (mul_le_mul_of_nonneg_right h2.le (by linarith))) (mul_le_mul_of_nonneg_right h3.le (by linarith))
            _ = η / 3 := by ring
            _ ≤ η := by linarith
        · obtain ⟨ξ, hξ, hmvt⟩ := hmvt_t i (j + 1)
          rw [hdt_eq, hc11, hc01]; push_cast at hmvt; rw [hmvt]
          have h1 : |pdT ψ (ξ, euc1MeasEquiv.symm ((((j : ℝ) + 1) * h))) - pdT ψ q| < η / 2 := by
            simpa [Real.dist_eq] using hδ₂ ((hdist_box _ _ hξ.1.le hξ.2.le (by linarith) le_rfl).trans_le
              ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
          linarith
        · obtain ⟨ζ, hζ, hmvt⟩ := hmvt_y (i + 1) j
          rw [hdy_eq, hc11, hc10]; push_cast at hmvt; rw [hmvt]
          have h1 : |pdY 0 ψ ((((i : ℝ) + 1) * h), euc1MeasEquiv.symm ζ) - pdY 0 ψ q| < η / 2 := by
            simpa [Real.dist_eq] using hδ₃ ((hdist_box _ _ (by linarith) le_rfl hζ.1.le hζ.2.le).trans_le
              ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
          linarith
  -- Integrate the a.e. bound over (0, l) × [-(R + 2), R + 2]!
  let Strip : Set (SlabPoint 1) := Set.Ioo (0 : ℝ) l ×ˢ (Set.univ : Set (Euc 1))
  let Box : Set (SlabPoint 1) := Set.Ioo (0 : ℝ) l ×ˢ {y : Euc 1 | |y 0| ≤ R + 2}
  have hBox_meas : MeasurableSet Box :=
    measurableSet_Ioo.prod (isClosed_le (continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0)) continuous_const).measurableSet
  have hBox_vol : (volume Box).toReal = volBox := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, sub_zero]
    have hy : volume {y : Euc 1 | |y 0| ≤ R + 2} = ENNReal.ofReal (2 * (R + 2)) := by
      have hpre : {y : Euc 1 | |y 0| ≤ R + 2} = euc1MeasEquiv ⁻¹' Set.Icc (-(R + 2)) (R + 2) := by
        ext y; simp [abs_le, euc1MeasEquiv]
      rw [hpre, volume_preserving_euc1MeasEquiv.measure_preimage measurableSet_Icc.nullMeasurableSet, Real.volume_Icc]
      congr 1; ring
    rw [hy, ENNReal.toReal_mul, ENNReal.toReal_ofReal hl.le, ENNReal.toReal_ofReal (by positivity)]
  have hBox_fin : volume Box < ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    have hy : volume {y : Euc 1 | |y 0| ≤ R + 2} < ⊤ := by
      have hpre : {y : Euc 1 | |y 0| ≤ R + 2} = euc1MeasEquiv ⁻¹' Set.Icc (-(R + 2)) (R + 2) := by
        ext y; simp [abs_le, euc1MeasEquiv]
      rw [hpre, volume_preserving_euc1MeasEquiv.measure_preimage measurableSet_Icc.nullMeasurableSet]
      exact measure_Icc_lt_top
    exact ENNReal.mul_lt_top measure_Ioo_lt_top hy
  have hψ2 : Integrable (fun q => ψ q ^ 2) := integrable_sq_of_continuous_cs hψ_cd.continuous hψ_cs
  have hψt2 : Integrable (fun q => pdT ψ q ^ 2) := integrable_sq_of_continuous_cs hψt_cont hψt_cs
  have hψy2 : Integrable (fun q => pdY 0 ψ q ^ 2) := integrable_sq_of_continuous_cs hψy_cont hψy_cs
  have hsqueeze : ∀ (G : ℕ → SlabPoint 1 → ℝ) (G₀ : SlabPoint 1 → ℝ),
      (∀ m, 3 ≤ m → Integrable (fun q => (G m q - G₀ q) ^ 2)) →
      (∀ η > 0, ∃ M₀ : ℕ, 3 ≤ M₀ ∧ ∀ m ≥ M₀,
        (∀ q : SlabPoint 1, 0 < q.1 → q.1 < l → |q.2 0| > R + 2 → G m q = 0 ∧ G₀ q = 0) ∧
        (∀ᵐ q : SlabPoint 1 ∂volume, 0 < q.1 → q.1 < l → |G m q - G₀ q| ≤ η)) →
      Tendsto (fun m => ∫ q in Strip, (G m q - G₀ q) ^ 2) atTop (𝓝 0) := by
    intro G G₀ hG_int hG_small
    rw [Metric.tendsto_atTop]
    intro ε hε
    set η : ℝ := Real.sqrt (ε / (2 * volBox))
    have hη_pos : 0 < η := Real.sqrt_pos.mpr (by positivity)
    obtain ⟨M₀, hM₀3, hM₀⟩ := hG_small η hη_pos
    refine ⟨M₀, fun m hm => ?_⟩
    obtain ⟨hsupp_m, hae_m⟩ := hM₀ m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg (measurableSet_Ioo.prod MeasurableSet.univ) fun _ _ => sq_nonneg _)]
    have hle : ∫ q in Strip, (G m q - G₀ q) ^ 2 ≤ ∫ q in Strip, Box.indicator (fun _ => η ^ 2) q := by
      refine integral_mono_ae (hG_int m (hM₀3.trans hm)).integrableOn
        ((integrableOn_const (C := η ^ 2) hBox_fin.ne).integrable_indicator hBox_meas).integrableOn ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ),
        ae_restrict_of_ae hae_m] with q hqS hqae
      by_cases hqB : q ∈ Box
      · rw [Set.indicator_of_mem hqB, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hqae hqS.1.1 hqS.1.2) 2
      · rw [Set.indicator_of_notMem hqB]
        have hgt : |q.2 0| > R + 2 := by
          by_contra hle'; push Not at hle'; exact hqB ⟨hqS.1, hle'⟩
        rw [(hsupp_m q hqS.1.1 hqS.1.2 hgt).1, (hsupp_m q hqS.1.1 hqS.1.2 hgt).2]; norm_num
    have hind_eq : ∫ q in Strip, Box.indicator (fun _ => η ^ 2) q = volBox * η ^ 2 := by
      have hsub : Box ⊆ Strip := fun q hq => ⟨hq.1, trivial⟩
      rw [setIntegral_indicator hBox_meas, Set.inter_eq_right.mpr hsub, setIntegral_const, smul_eq_mul,
        Measure.real, hBox_vol]
    calc ∫ q in Strip, (G m q - G₀ q) ^ 2 ≤ volBox * η ^ 2 := hle.trans_eq hind_eq
      _ = ε / 2 := by dsimp [η]; rw [Real.sq_sqrt (by positivity)]; field_simp [hvolBox_pos.ne']
      _ < ε := by linarith
  refine ⟨?_, ?_, ?_⟩
  · refine hsqueeze (fun m => p1Val (l / (m : ℝ)) (S m) (c m)) ψ
      (fun m hm => let ⟨hcv, _, _, hiv, _, _⟩ := integrable_p1_components (by positivity : 0 < l / (m : ℝ)) (S m) (c m)
        integrable_sub_sq_of_sq hcv.aestronglyMeasurable hψ_cd.continuous.aestronglyMeasurable hiv hψ2)
      (fun η hη => let ⟨M₀, hM3, hM⟩ := hpt_small η hη
        ⟨M₀, hM3, fun m hm => ⟨fun q h1 h2 h3 => ⟨((hM m hm).1 q h1 h2 h3).1, hψ_supp q (by linarith)⟩,
          (hM m hm).2.mono fun q h h1 h2 => (h h1 h2).1⟩⟩)
  · refine hsqueeze (fun m => p1Dt (l / (m : ℝ)) (S m) (c m)) (pdT ψ)
      (fun m hm => let ⟨_, hmt, _, _, hit, _⟩ := integrable_p1_components (by positivity : 0 < l / (m : ℝ)) (S m) (c m)
        integrable_sub_sq_of_sq hmt.aestronglyMeasurable hψt_cont.aestronglyMeasurable hit hψt2)
      (fun η hη => let ⟨M₀, hM3, hM⟩ := hpt_small η hη
        ⟨M₀, hM3, fun m hm => ⟨fun q h1 h2 h3 => ⟨((hM m hm).1 q h1 h2 h3).2.1, (hψ_deriv_supp q (by linarith)).1⟩,
          (hM m hm).2.mono fun q h h1 h2 => (h h1 h2).2.1⟩⟩)
  · refine hsqueeze (fun m => p1Dy (l / (m : ℝ)) (S m) (c m)) (pdY 0 ψ)
      (fun m hm => let ⟨_, _, hmy, _, _, hiy⟩ := integrable_p1_components (by positivity : 0 < l / (m : ℝ)) (S m) (c m)
        integrable_sub_sq_of_sq hmy.aestronglyMeasurable hψy_cont.aestronglyMeasurable hiy hψy2)
      (fun η hη => let ⟨M₀, hM3, hM⟩ := hpt_small η hη
        ⟨M₀, hM3, fun m hm => ⟨fun q h1 h2 h3 => ⟨((hM m hm).1 q h1 h2 h3).2.2, (hψ_deriv_supp q (by linarith)).2⟩,
          (hM m hm).2.mono fun q h h1 h2 => (h h1 h2).2.2⟩⟩)

/-! ### Section 2C. Discrete Schur Complement and Convergence to `endPairing` -/

/-- Spectral gap for the discrete lattice operator: whenever `0 < l` and `E < π² / l²`,
for all sufficiently large `m ≥ 3` we have `2 + 2 cos(π / m) < 4 - E * (l / m)²`. -/
private lemma eventually_two_add_two_cos_lt {l E : ℝ} (hl : 0 < l) (hE : E < Real.pi ^ 2 / l ^ 2) :
    ∃ M₀ : ℕ, 3 ≤ M₀ ∧ ∀ m ≥ M₀,
      2 + 2 * Real.cos (Real.pi / (m : ℝ)) < 4 - E * (l / (m : ℝ)) ^ 2 := by
  -- Multiply the gap by m²: m² (2 (1 - cos(π / m)) - E (l / m)²) = (2 m sin(π / (2m)))² - E l² → π² - E l² > 0!
  have hlim_sin : Tendsto (fun m : ℕ => 2 * (m : ℝ) * Real.sin (Real.pi / (2 * (m : ℝ)))) atTop (𝓝 Real.pi) := by
    have hder : HasDerivAt Real.sin 1 0 := by simpa using Real.hasDerivAt_sin 0
    have hslope : Tendsto (fun x : ℝ => (Real.sin x - Real.sin 0) / x) (𝓝[≠] 0) (𝓝 1) := by
      have h1 := hasDerivAt_iff_tendsto_slope_zero.mp hder
      refine h1.congr fun x => by simp [slope_def_field, div_eq_inv_mul]
    have harg : Tendsto (fun m : ℕ => Real.pi / (2 * (m : ℝ))) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have htop : Tendsto (fun m : ℕ => 2 * (m : ℝ)) atTop atTop :=
          Tendsto.const_mul_atTop two_pos tendsto_natCast_atTop_atTop
        simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp htop).const_mul Real.pi
      · filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
        exact div_ne_zero Real.pi_ne_zero (by positivity)
    have h1 := (hslope.comp harg).const_mul Real.pi
    rw [mul_one] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
    dsimp only [Function.comp_apply]
    rw [Real.sin_zero, sub_zero]
    have hm_ne : (m : ℝ) ≠ 0 := by positivity
    field_simp [Real.pi_ne_zero, hm_ne]
  have hlim_sq : Tendsto (fun m : ℕ => (2 * (m : ℝ) * Real.sin (Real.pi / (2 * (m : ℝ)))) ^ 2 - E * l ^ 2)
      atTop (𝓝 (Real.pi ^ 2 - E * l ^ 2)) :=
    (hlim_sin.pow 2).sub tendsto_const_nhds
  have hgap_pos : 0 < Real.pi ^ 2 - E * l ^ 2 := by
    have h1 := (lt_div_iff₀ (sq_pos_of_pos hl)).mp hE
    linarith
  have hev : ∀ᶠ m : ℕ in atTop, 0 < (2 * (m : ℝ) * Real.sin (Real.pi / (2 * (m : ℝ)))) ^ 2 - E * l ^ 2 :=
    hlim_sq.eventually (Ioi_mem_nhds hgap_pos)
  obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max M₁ 3, le_max_right _ _, fun m hm => ?_⟩
  have hpos : 0 < (2 * (m : ℝ) * Real.sin (Real.pi / (2 * (m : ℝ)))) ^ 2 - E * l ^ 2 :=
    hM₁ m ((le_max_left M₁ 3).trans hm)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have : 3 ≤ m := (le_max_right M₁ 3).trans hm; positivity
  have hcos : 1 - Real.cos (Real.pi / (m : ℝ)) = 2 * Real.sin (Real.pi / (2 * (m : ℝ))) ^ 2 := by
    have h2 : Real.pi / (m : ℝ) = 2 * (Real.pi / (2 * (m : ℝ))) := by ring
    have hsc := Real.sin_sq_add_cos_sq (Real.pi / (2 * (m : ℝ)))
    rw [h2, Real.cos_two_mul]; linarith
  have halg : (m : ℝ) ^ 2 * ((4 - E * (l / (m : ℝ)) ^ 2) - (2 + 2 * Real.cos (Real.pi / (m : ℝ)))) =
      (2 * (m : ℝ) * Real.sin (Real.pi / (2 * (m : ℝ)))) ^ 2 - E * l ^ 2 := by
    have h1 : (4 - E * (l / (m : ℝ)) ^ 2) - (2 + 2 * Real.cos (Real.pi / (m : ℝ))) =
        2 * (1 - Real.cos (Real.pi / (m : ℝ))) - E * (l / (m : ℝ)) ^ 2 := by ring
    rw [h1, hcos, div_pow]; field_simp [hm_pos.ne']
  have hprod_pos : 0 < (m : ℝ) ^ 2 * ((4 - E * (l / (m : ℝ)) ^ 2) - (2 + 2 * Real.cos (Real.pi / (m : ℝ)))) :=
    halg.symm ▸ hpos
  have hdiff_pos : 0 < (4 - E * (l / (m : ℝ)) ^ 2) - (2 + 2 * Real.cos (Real.pi / (m : ℝ))) :=
    pos_of_mul_pos_right hprod_pos (sq_nonneg _)
  linarith

private lemma gridAdj_symm (u v : GridVertex) : gridAdj u v ↔ gridAdj v u := by
  unfold gridAdj
  constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2 | h2⟩)
  · exact Or.inl ⟨h1.symm, by rwa [← Int.natAbs_neg, neg_sub]⟩
  · exact Or.inr ⟨h1.symm, Or.inr h2⟩
  · exact Or.inr ⟨h1.symm, Or.inl h2⟩
  · exact Or.inl ⟨h1.symm, by rwa [← Int.natAbs_neg, neg_sub]⟩
  · exact Or.inr ⟨h1.symm, Or.inr h2⟩
  · exact Or.inr ⟨h1.symm, Or.inl h2⟩

private lemma latticeOp_transpose (V : Finset GridVertex) (d : ℝ) :
    (latticeOp V d)ᵀ = latticeOp V d := by
  ext u v
  simp only [Matrix.transpose_apply, latticeOp, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    gridAdjMatrix, Matrix.of_apply, eq_comm, gridAdj_symm v.1 u.1]

private lemma extLatticeInv_symm (V : Finset GridVertex) (d : ℝ) (u v : GridVertex) :
    extLatticeInv V d u v = extLatticeInv V d v u := by
  unfold extLatticeInv
  by_cases hu : u ∈ V <;> by_cases hv : v ∈ V <;> simp only [hu, hv, ↓reduceDIte]
  have htr : ((latticeOp V d)⁻¹)ᵀ = (latticeOp V d)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, latticeOp_transpose]
  exact congrFun (congrFun htr ⟨v, hv⟩) ⟨u, hu⟩

/-- Discrete lattice Schur-complement pairing `∑_{p, q ∈ V} b_l(p) b_0(q) (M_V(4 - E h²)⁻¹)_{q, p}`. -/
def discPairing (l E : ℝ) (O : Set (SlabPoint 1)) (hO : IsBoundedOpenSlab 1 l O)
    (m : ℕ) (f g : Euc 1 → ℝ) : ℝ :=
  let h : ℝ := l / (m : ℝ)
  let V := interiorNodes l O hO m
  let d : ℝ := 4 - E * h ^ 2
  ∑ p ∈ V, ∑ q ∈ V,
    (if p.1 = m - 1 then g (euc1MeasEquiv.symm ((p.2 : ℝ) * h)) else 0) *
    (if q.1 = 1 then f (euc1MeasEquiv.symm ((q.2 : ℝ) * h)) else 0) *
    extLatticeInv V d q p

/-- Rewriting `discPairing` as a double sum over ANY finite `K_f, K_g : Finset ℤ` covering the
mesh supports of `f, g` (independent of `O` and `E`!). -/
private lemma discPairing_eq_finset_sum {l E : ℝ} (hl : 0 < l) {m : ℕ} (hm : 3 ≤ m)
    {O : Set (SlabPoint 1)} (hO : IsBoundedOpenSlab 1 l O)
    (f g : Euc 1 → ℝ) (K_f K_g : Finset ℤ)
    (hfK : ∀ j : ℤ, (1, j) ∈ interiorNodes l O hO m →
      f (euc1MeasEquiv.symm ((j : ℝ) * (l / (m : ℝ)))) ≠ 0 → j ∈ K_f)
    (hgK : ∀ k : ℤ, (m - 1, k) ∈ interiorNodes l O hO m →
      g (euc1MeasEquiv.symm ((k : ℝ) * (l / (m : ℝ)))) ≠ 0 → k ∈ K_g) :
    let h : ℝ := l / (m : ℝ)
    let V := interiorNodes l O hO m
    let d : ℝ := 4 - E * h ^ 2
    discPairing l E O hO m f g =
      ∑ k ∈ K_g, ∑ j ∈ K_f,
        g (euc1MeasEquiv.symm ((k : ℝ) * h)) *
        f (euc1MeasEquiv.symm ((j : ℝ) * h)) *
        extLatticeInv V d (1, j) (m - 1, k) := by
  intro h V d
  unfold discPairing
  dsimp only
  -- Filter outer sum to p.1 = m - 1, inner sum to q.1 = 1!
  have hinner : ∀ p ∈ V,
      ∑ q ∈ V, (if p.1 = m - 1 then g (euc1MeasEquiv.symm ((p.2 : ℝ) * h)) else 0) *
        (if q.1 = 1 then f (euc1MeasEquiv.symm ((q.2 : ℝ) * h)) else 0) * extLatticeInv V d q p =
      ∑ j ∈ K_f, (if p.1 = m - 1 then g (euc1MeasEquiv.symm ((p.2 : ℝ) * h)) else 0) *
        f (euc1MeasEquiv.symm ((j : ℝ) * h)) * extLatticeInv V d (1, j) p := by
    intro p _
    let emb1 : ℤ → GridVertex := fun j => (1, j)
    have hinj1 : Function.Injective emb1 := fun _ _ h0 => congrArg Prod.snd h0
    let F : GridVertex → ℝ := fun q =>
      (if p.1 = m - 1 then g (euc1MeasEquiv.symm ((p.2 : ℝ) * h)) else 0) *
      (if q.1 = 1 then f (euc1MeasEquiv.symm ((q.2 : ℝ) * h)) else 0) * extLatticeInv V d q p
    have hRHS : ∑ j ∈ K_f, (if p.1 = m - 1 then g (euc1MeasEquiv.symm ((p.2 : ℝ) * h)) else 0) *
        f (euc1MeasEquiv.symm ((j : ℝ) * h)) * extLatticeInv V d (1, j) p =
        ∑ q ∈ K_f.image emb1, F q := by
      rw [Finset.sum_image (fun _ _ _ _ h0 => hinj1 h0)]
      refine Finset.sum_congr rfl fun j _ => by simp [F, emb1]
    rw [hRHS]
    have h1 : ∑ q ∈ V, F q = ∑ q ∈ V ∪ K_f.image emb1, F q :=
      Finset.sum_subset Finset.subset_union_left fun q _ hq => by
        simp [F, extLatticeInv, hq]
    have h2 : ∑ q ∈ K_f.image emb1, F q = ∑ q ∈ V ∪ K_f.image emb1, F q :=
      Finset.sum_subset Finset.subset_union_right fun q hqU hqI => by
        dsimp only [F]
        by_cases hqV : q ∈ V
        · by_cases hq1 : q.1 = 1
          · rw [if_pos hq1]
            have hf0 : f (euc1MeasEquiv.symm ((q.2 : ℝ) * h)) = 0 := by
              by_contra hne
              have hmem : q.2 ∈ K_f := hfK q.2 (by rwa [← hq1]) hne
              exact hqI (Finset.mem_image.mpr ⟨q.2, hmem, Prod.ext hq1.symm rfl⟩)
            rw [hf0, mul_zero, zero_mul]
          · rw [if_neg hq1, mul_zero, zero_mul]
        · simp [extLatticeInv, hqV]
    exact h1.trans h2.symm
  rw [Finset.sum_congr rfl hinner]
  let embR : ℤ → GridVertex := fun k => (m - 1, k)
  have hinjR : Function.Injective embR := fun _ _ h0 => congrArg Prod.snd h0
  let G : GridVertex → ℝ := fun p =>
    ∑ j ∈ K_f, (if p.1 = m - 1 then g (euc1MeasEquiv.symm ((p.2 : ℝ) * h)) else 0) *
      f (euc1MeasEquiv.symm ((j : ℝ) * h)) * extLatticeInv V d (1, j) p
  have hRHS : ∑ k ∈ K_g, ∑ j ∈ K_f,
      g (euc1MeasEquiv.symm ((k : ℝ) * h)) * f (euc1MeasEquiv.symm ((j : ℝ) * h)) *
        extLatticeInv V d (1, j) (m - 1, k) = ∑ p ∈ K_g.image embR, G p := by
    rw [Finset.sum_image (fun _ _ _ _ h0 => hinjR h0)]
    refine Finset.sum_congr rfl fun k _ => by simp [G, embR]
  rw [hRHS]
  have h1 : ∑ p ∈ V, G p = ∑ p ∈ V ∪ K_g.image embR, G p :=
    Finset.sum_subset Finset.subset_union_left fun p _ hp =>
      Finset.sum_eq_zero fun j _ => by
        rw [extLatticeInv_symm]; simp [extLatticeInv, hp]
  have h2 : ∑ p ∈ K_g.image embR, G p = ∑ p ∈ V ∪ K_g.image embR, G p :=
    Finset.sum_subset Finset.subset_union_right fun p _ hpI =>
      Finset.sum_eq_zero fun j _ => by
        by_cases hpV : p ∈ V
        · by_cases hp1 : p.1 = m - 1
          · rw [if_pos hp1]
            have hg0 : g (euc1MeasEquiv.symm ((p.2 : ℝ) * h)) = 0 := by
              by_contra hne
              have hmem : p.2 ∈ K_g := hgK p.2 (by rwa [← hp1]) hne
              exact hpI (Finset.mem_image.mpr ⟨p.2, hmem, Prod.ext hp1.symm rfl⟩)
            rw [hg0, zero_mul, zero_mul]
          · rw [if_neg hp1, zero_mul, zero_mul]
        · rw [extLatticeInv_symm]; simp [extLatticeInv, hpV]
  exact h1.trans h2.symm

/-- Crude `O(h⁻²)` stiffness bound for nodal interpolation of a smooth compactly supported `η`. -/
private lemma p1Stiff_nodal_bound {l : ℝ} (hl : 0 < l)
    {η : SlabPoint 1 → ℝ} (hη_cd : ContDiff ℝ (∞ : WithTop ℕ∞) η) (hη_cs : HasCompactSupport η)
    (S : ℕ → Finset GridVertex)
    (hSη : ∀ m, 3 ≤ m → ∀ p : GridVertex, p.1 ≤ m →
      η ((p.1 : ℝ) * (l / (m : ℝ)), euc1MeasEquiv.symm ((p.2 : ℝ) * (l / (m : ℝ)))) ≠ 0 → p ∈ S m) :
    let cη (m : ℕ) (p : GridVertex) : ℝ :=
      if p.1 ≤ m then η ((p.1 : ℝ) * (l / (m : ℝ)), euc1MeasEquiv.symm ((p.2 : ℝ) * (l / (m : ℝ)))) else 0
    ∃ C_stiff : ℝ, 0 < C_stiff ∧ ∀ m : ℕ, 3 ≤ m →
      p1Stiff (l / (m : ℝ)) (S m) (cη m) (cη m) ≤ C_stiff / (l / (m : ℝ)) ^ 2 := by
  intro cη
  obtain ⟨M_val, hMval_nn, hMval⟩ : ∃ M ≥ 0, ∀ q : SlabPoint 1, |η q| ≤ M := by
    obtain ⟨C, hC⟩ := hη_cd.continuous.abs.bounded_above_of_compact_support (hη_cs.comp_left abs_zero)
    exact ⟨max C 0, le_max_right _ _, fun q => by
      have h1 := (hC q).trans (le_max_left C 0)
      simpa only [Real.norm_eq_abs, abs_abs] using h1⟩
  obtain ⟨R_η, hRη_pos, hRη_supp⟩ : ∃ R > 0, ∀ q : SlabPoint 1, |q.2 0| > R → η q = 0 := by
    obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_closedBall (0 : SlabPoint 1)).mp hη_cs.isBounded
    refine ⟨max C 0 + 1, by positivity, fun q hq => by
      by_contra hne
      have hmem := hC (subset_closure hne)
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def] at hmem
      have : |q.2 0| ≤ C := by rw [← norm_euc1]; exact (le_max_right _ _).trans hmem
      linarith [le_max_left C 0]⟩
  set C_stiff : ℝ := 8 * M_val ^ 2 * (2 * l + 1) * (2 * R_η + 3 * l + 3) + 1
  refine ⟨C_stiff, by positivity, fun m hm => ?_⟩
  set h : ℝ := l / (m : ℝ)
  have hh : 0 < h := by dsimp [h]; positivity
  have hcm_supp : ∀ p, p ∉ S m → cη m p = 0 := fun p hp => by
    dsimp [cη]; split_ifs with h1
    · by_contra hne; exact hp (hSη m hm p h1 hne)
    · rfl
  rw [p1Stiff_eq_fivePoint hh (S m) (cη m) (cη m) hcm_supp hcm_supp]
  set J : ℤ := (Nat.ceil (R_η / h) : ℤ) + 1
  let BoxP : Finset GridVertex := Finset.Icc (0 : ℕ) m ×ˢ Finset.Icc (-J) J
  have hsub_nz : ∀ p ∈ S m, p ∉ BoxP → cη m p = 0 := fun p _ hp => by
    dsimp [cη]; split_ifs with h1
    · have hnotJ : ¬ (-J ≤ p.2 ∧ p.2 ≤ J) := fun h2 =>
        hp (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, h1⟩, Finset.mem_Icc.mpr h2⟩)
      have hgtJ : (J : ℝ) < |(p.2 : ℝ)| := by
        have hltJ : J < |p.2| := by
          by_cases h0 : 0 ≤ p.2
          · rw [abs_of_nonneg h0]; omega
          · rw [abs_of_neg (by omega)]; omega
        have : (J : ℝ) < (|p.2| : ℝ) := by exact_mod_cast hltJ
        simpa [Int.cast_abs] using this
      have hy_gt : R_η < |(p.2 : ℝ) * h| := by
        rw [abs_mul, abs_of_pos hh]
        have h1' : R_η / h < (J : ℝ) := by
          have := Nat.le_ceil (R_η / h)
          have : (Nat.ceil (R_η / h) : ℝ) + 1 = (J : ℝ) := by dsimp [J]; push_cast; ring
          linarith
        have := (div_lt_iff₀ hh).mp (h1'.trans hgtJ)
        linarith
      exact hRη_supp _ (by simpa [euc1MeasEquiv_symm_apply] using hy_gt)
    · rfl
  have hsum_eq : ∑ p ∈ S m, cη m p * (4 * cη m p - cη m (p.1 + 1, p.2) -
        (if 1 ≤ p.1 then cη m (p.1 - 1, p.2) else 0) - cη m (p.1, p.2 + 1) - cη m (p.1, p.2 - 1)) =
      ∑ p ∈ S m ∩ BoxP, cη m p * (4 * cη m p - cη m (p.1 + 1, p.2) -
        (if 1 ≤ p.1 then cη m (p.1 - 1, p.2) else 0) - cη m (p.1, p.2 + 1) - cη m (p.1, p.2 - 1)) := by
    symm; refine Finset.sum_subset Finset.inter_subset_left fun p hpS hpI => by
      have hpB : p ∉ BoxP := fun hB => hpI (Finset.mem_inter.mpr ⟨hpS, hB⟩)
      rw [hsub_nz p hpS hpB, zero_mul]
  rw [hsum_eq]
  have hc_bd : ∀ q : GridVertex, |cη m q| ≤ M_val := fun q => by
    dsimp [cη]; split_ifs
    · exact hMval _
    · simpa using hMval_nn
  have hterm_le : ∀ p ∈ S m ∩ BoxP,
      cη m p * (4 * cη m p - cη m (p.1 + 1, p.2) -
        (if 1 ≤ p.1 then cη m (p.1 - 1, p.2) else 0) - cη m (p.1, p.2 + 1) - cη m (p.1, p.2 - 1)) ≤
      8 * M_val ^ 2 := fun p _ => by
    have h0 := hc_bd p; have h1 := hc_bd (p.1 + 1, p.2); have h3 := hc_bd (p.1, p.2 + 1); have h4 := hc_bd (p.1, p.2 - 1)
    have h2 : |(if 1 ≤ p.1 then cη m (p.1 - 1, p.2) else 0)| ≤ M_val := by
      split_ifs
      · exact hc_bd _
      · simpa using hMval_nn
    have hfac : |4 * cη m p - cη m (p.1 + 1, p.2) -
        (if 1 ≤ p.1 then cη m (p.1 - 1, p.2) else 0) - cη m (p.1, p.2 + 1) - cη m (p.1, p.2 - 1)| ≤ 8 * M_val := by
      have a1 := abs_sub (4 * cη m p) (cη m (p.1 + 1, p.2))
      have a2 := abs_sub (4 * cη m p - cη m (p.1 + 1, p.2)) (if 1 ≤ p.1 then cη m (p.1 - 1, p.2) else 0)
      have a3 := abs_sub (4 * cη m p - cη m (p.1 + 1, p.2) - (if 1 ≤ p.1 then cη m (p.1 - 1, p.2) else 0)) (cη m (p.1, p.2 + 1))
      have a4 := abs_sub (4 * cη m p - cη m (p.1 + 1, p.2) - (if 1 ≤ p.1 then cη m (p.1 - 1, p.2) else 0) - cη m (p.1, p.2 + 1)) (cη m (p.1, p.2 - 1))
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)] at a1
      linarith
    calc _ ≤ |cη m p * _| := le_abs_self _
      _ = |cη m p| * |_| := abs_mul _ _
      _ ≤ M_val * (8 * M_val) := mul_le_mul h0 hfac (abs_nonneg _) hMval_nn
      _ = 8 * M_val ^ 2 := by ring
  have hcard : ((S m ∩ BoxP).card : ℝ) ≤ (2 * l + 1) * (2 * R_η + 3 * l + 3) / h ^ 2 := by
    have hsub_card : (S m ∩ BoxP).card ≤ BoxP.card := Finset.card_le_card Finset.inter_subset_right
    have hBox_card : (BoxP.card : ℝ) = ((m : ℝ) + 1) * (2 * (J : ℝ) + 1) := by
      dsimp [BoxP]; rw [Finset.card_product, Nat.card_Icc, Int.card_Icc]
      have hJ_nn : 0 ≤ J := by dsimp [J]; positivity
      have htoNat : (J + 1 - -J).toNat = (2 * J + 1).toNat := by congr 1; omega
      rw [htoNat, Nat.sub_zero, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hcast : ((2 * J + 1).toNat : ℝ) = 2 * (J : ℝ) + 1 := by
        have : ((2 * J + 1).toNat : ℤ) = 2 * J + 1 := Int.toNat_of_nonneg (by omega)
        exact_mod_cast this
      rw [hcast]
    have hm_eq : (m : ℝ) * h = l := by dsimp [h]; field_simp [show (m : ℝ) ≠ 0 by positivity]
    have hm1 : ((m : ℝ) + 1) * h ≤ 2 * l + 1 := by
      have hh_le : h ≤ l := by dsimp [h]; exact div_le_self hl.le (by exact_mod_cast (show 1 ≤ m by omega))
      linarith [show ((m : ℝ) + 1) * h = (m : ℝ) * h + h by ring]
    have hJ1 : (2 * (J : ℝ) + 1) * h ≤ 2 * R_η + 3 * l + 3 := by
      have hceil : (Nat.ceil (R_η / h) : ℝ) < R_η / h + 1 := Nat.ceil_lt_add_one (by positivity)
      have hJ_lt : (J : ℝ) < R_η / h + 2 := by dsimp [J]; push_cast; linarith
      have hmul : (2 * (J : ℝ) + 1) * h < (2 * (R_η / h + 2) + 1) * h :=
        mul_lt_mul_of_pos_right (by linarith) hh
      have hsimp : (2 * (R_η / h + 2) + 1) * h = 2 * R_η + 5 * h := by field_simp [hh.ne']; ring
      have h5h : 5 * h ≤ 3 * l + 3 := by
        have h3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        have hle : h ≤ l / 3 := by rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 3)]; nlinarith [hm_eq, h3, hh]
        linarith
      linarith
    calc ((S m ∩ BoxP).card : ℝ) ≤ (BoxP.card : ℝ) := by exact_mod_cast hsub_card
      _ = ((m : ℝ) + 1) * (2 * (J : ℝ) + 1) := hBox_card
      _ = (((m : ℝ) + 1) * h) * ((2 * (J : ℝ) + 1) * h) / h ^ 2 := by field_simp [hh.ne']
      _ ≤ (2 * l + 1) * (2 * R_η + 3 * l + 3) / h ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul hm1 hJ1 (by positivity) (by positivity)) (sq_nonneg h)
  calc ∑ p ∈ S m ∩ BoxP, _ ≤ ∑ _p ∈ S m ∩ BoxP, (8 * M_val ^ 2) := Finset.sum_le_sum hterm_le
    _ = ((S m ∩ BoxP).card : ℝ) * (8 * M_val ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((2 * l + 1) * (2 * R_η + 3 * l + 3) / h ^ 2) * (8 * M_val ^ 2) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ ≤ C_stiff / h ^ 2 := by
        rw [div_mul_eq_mul_div]; refine div_le_div_of_nonneg_right ?_ (sq_nonneg h)
        dsimp [C_stiff]; linarith

/-- Convergence of the discrete P1 Galerkin Dirichlet correction `ũ_m` to the continuum
Dirichlet correction `u ∈ H10Space 1 l O` in `H¹` norm as `m → ∞` (Céa–Strang lemma). -/
private lemma p1_discrete_corr_tendsto {l E : ℝ} (hl : 0 < l) (hE : E < Real.pi ^ 2 / l ^ 2)
    {O : Set (SlabPoint 1)} (hO : IsBoundedOpenSlab 1 l O)
    {η : SlabPoint 1 → ℝ} (hη_cd : ContDiff ℝ (∞ : WithTop ℕ∞) η) (hη_cs : HasCompactSupport η)
    (hη_supp : tsupport η ⊆ O)
    {u : H10Space 1 l O} (hu : IsDirichletCorrection 1 E l O η u)
    (S : ℕ → Finset GridVertex)
    (hSV : ∀ m, 3 ≤ m → interiorNodes l O hO m ⊆ S m)
    (hSη : ∀ m, 3 ≤ m → ∀ p : GridVertex, p.1 ≤ m →
      η ((p.1 : ℝ) * (l / (m : ℝ)), euc1MeasEquiv.symm ((p.2 : ℝ) * (l / (m : ℝ)))) ≠ 0 → p ∈ S m)
    {M_init : ℕ} (hM_init : 3 ≤ M_init)
    (ũ : ℕ → GridVertex → ℝ)
    (hũ_supp : ∀ m, M_init ≤ m → ∀ p, p ∉ interiorNodes l O hO m → ũ m p = 0)
    (hũ_eq : ∀ m, M_init ≤ m → ∀ v : GridVertex → ℝ, (∀ p, p ∉ interiorNodes l O hO m → v p = 0) →
      let h := l / (m : ℝ)
      let V := interiorNodes l O hO m
      let cη : GridVertex → ℝ := fun p =>
        if p.1 ≤ m then η ((p.1 : ℝ) * h, euc1MeasEquiv.symm ((p.2 : ℝ) * h)) else 0
      p1Stiff h V v (ũ m) - E * p1MassVert h V v (ũ m) =
        -(p1Stiff h (S m) v cη - E * p1MassVert h (S m) v cη)) :
    Tendsto (fun m : ℕ => if hm : 3 ≤ m then ‖p1Embed hl hm hO (ũ m) - u‖ else 0) atTop (𝓝 0) := by
  obtain ⟨c_coer, hc_pos, hc_coer⟩ := energyForm_isCoercive (k := 1) hl hE O
  let cη (m : ℕ) (p : GridVertex) : ℝ :=
    if p.1 ≤ m then η ((p.1 : ℝ) * (l / (m : ℝ)), euc1MeasEquiv.symm ((p.2 : ℝ) * (l / (m : ℝ)))) else 0
  let Strip : Set (SlabPoint 1) := Set.Ioo (0 : ℝ) l ×ˢ (Set.univ : Set (Euc 1))
  have hStrip_meas : MeasurableSet Strip := measurableSet_Ioo.prod MeasurableSet.univ
  -- Helper: any p1 function supported in V = interiorNodes vanishes a.e. outside Strip!
  have hV_supp_strip : ∀ (m : ℕ) (hm : 3 ≤ m) (v : GridVertex → ℝ),
      let h := l / (m : ℝ); let V := interiorNodes l O hO m
      ∀ᵐ q : SlabPoint 1 ∂volume, q ∉ Strip → p1Val h V v q = 0 ∧ p1Dt h V v q = 0 ∧ p1Dy h V v q = 0 := by
    intro m hm v h V
    have hh : 0 < h := by dsimp [h]; positivity
    have hm_eq : (m : ℝ) * h = l := by dsimp [h]; field_simp [show (m : ℝ) ≠ 0 by positivity]
    have hae0 : ∀ᵐ q : SlabPoint 1 ∂volume, q.1 ≠ 0 ∧ q.1 ≠ l := by
      have h1 := volume_preserving_slab1MeasEquiv.quasiMeasurePreserving.ae (ae_ne_line_fst (0 : ℝ))
      have h2 := volume_preserving_slab1MeasEquiv.quasiMeasurePreserving.ae (ae_ne_line_fst l)
      filter_upwards [h1, h2] with q hq1 hq2; exact ⟨hq1, hq2⟩
    filter_upwards [hae0] with q ⟨hq0, hql⟩ hnot
    have hout : q.1 < 0 ∨ l < q.1 := by
      have : ¬ (0 < q.1 ∧ q.1 < l) := fun h1 => hnot ⟨h1, trivial⟩
      rcases lt_or_gt_of_ne hq0 with h1 | h1
      · exact Or.inl h1
      · rcases lt_or_gt_of_ne hql with h2 | h2
        · exact absurd ⟨h1, h2⟩ this
        · exact Or.inr h2
    have hzero_p : ∀ p ∈ V, hatNode h p q = 0 ∧ hatNodeDt h p q = 0 ∧ hatNodeDy h p q = 0 := fun p hp => by
      have hb := interiorNodes_bounds hl hm hO p hp
      have hns : q ∉ nodeStar h p := by
        intro hmem
        have ha := abs_le.mp hmem.1
        have hp1 : (1 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hb.1
        have hp2 : (p.1 : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (show p.1 + 1 ≤ m by omega)
        rcases hout with h1 | h2 <;> nlinarith
      exact ⟨hatNode_zero_outside hh p hns, hatNodeDt_zero_outside hh p hns, hatNodeDy_zero_outside hh p hns⟩
    exact ⟨Finset.sum_eq_zero fun p hp => by rw [(hzero_p p hp).1, mul_zero],
      Finset.sum_eq_zero fun p hp => by rw [(hzero_p p hp).2.1, mul_zero],
      Finset.sum_eq_zero fun p hp => by rw [(hzero_p p hp).2.2, mul_zero]⟩
  -- Helper: p1Val/Dt/Dy on V agrees with p1Val/Dt/Dy on S m for v supported in V!
  have hVS_eq : ∀ (m : ℕ) (hm : 3 ≤ m) (v : GridVertex → ℝ) (hv : ∀ p, p ∉ interiorNodes l O hO m → v p = 0),
      let h := l / (m : ℝ); let V := interiorNodes l O hO m
      p1Val h (S m) v = p1Val h V v ∧ p1Dt h (S m) v = p1Dt h V v ∧ p1Dy h (S m) v = p1Dy h V v := by
    intro m hm v hv h V
    refine ⟨?_, ?_, ?_⟩ <;> (ext q; symm; refine Finset.sum_subset (hSV m hm) fun p _ hp => by rw [hv p hp, zero_mul])
  -- Helper: p1Stiff h V v v ≤ ‖p1Embed v‖² and energyForm bound!
  have hstiff_le_norm : ∀ (m : ℕ) (hm : 3 ≤ m) (v : GridVertex → ℝ),
      p1Stiff (l / (m : ℝ)) (interiorNodes l O hO m) v v ≤ ‖p1Embed hl hm hO v‖ ^ 2 := by
    intro m hm v
    rw [norm_sq_p1Embed hl hm hO v]; unfold p1Stiff
    have hnn : 0 ≤ ∫ q : SlabPoint 1, p1Val (l / (m : ℝ)) (interiorNodes l O hO m) v q ^ 2 :=
      integral_nonneg fun _ => sq_nonneg _
    simp_rw [← sq]; linarith
  -- Nodal interpolation convergence for η on Strip!
  obtain ⟨_, _, _, hη_lim_all⟩ := tendsto_p1_nodal_interp_H1 hl hη_cd hη_cs
  obtain ⟨hη_lim_v, hη_lim_t, hη_lim_y⟩ := hη_lim_all S hSη
  -- Smooth derivatives of η are L²-integrable on Strip
  have hη_cd1 := hη_cd.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)
  have hηt_cont : Continuous (pdT η) := (hη_cd1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hηy_cont : Continuous (pdY 0 η) := (hη_cd1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hη2 : Integrable (fun q => η q ^ 2) := integrable_sq_of_continuous_cs hη_cd.continuous hη_cs
  have hηt2 : Integrable (fun q => pdT η q ^ 2) := integrable_sq_of_continuous_cs hηt_cont
    (HasCompactSupport.comp_left (hη_cs.fderiv ℝ) (g := fun L : SlabPoint 1 →L[ℝ] ℝ => L (1, 0)) rfl)
  have hηy2 : Integrable (fun q => pdY 0 η q ^ 2) := integrable_sq_of_continuous_cs hηy_cont
    (HasCompactSupport.comp_left (hη_cs.fderiv ℝ) (g := fun L : SlabPoint 1 →L[ℝ] ℝ => L (0, EuclideanSpace.single 0 1)) rfl)
  -- Uniform bound on p1Stiff h (S m) (cη m) (cη m) and L² norm of (p1Val/Dt/Dy cη - η/pdT/pdY) on Strip!
  let errη (m : ℕ) : ℝ :=
    Real.sqrt (∫ q in Strip, (p1Dt (l / (m : ℝ)) (S m) (cη m) q - pdT η q) ^ 2) +
    Real.sqrt (∫ q in Strip, (p1Dy (l / (m : ℝ)) (S m) (cη m) q - pdY 0 η q) ^ 2) +
    |E| * Real.sqrt (∫ q in Strip, (p1Val (l / (m : ℝ)) (S m) (cη m) q - η q) ^ 2)
  have herrη_lim : Tendsto errη atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => Real.sqrt (∫ q in Strip, (p1Dt (l / (m : ℝ)) (S m) (cη m) q - pdT η q) ^ 2)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hη_lim_t
    have h2 : Tendsto (fun m : ℕ => Real.sqrt (∫ q in Strip, (p1Dy (l / (m : ℝ)) (S m) (cη m) q - pdY 0 η q) ^ 2)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hη_lim_y
    have h3 : Tendsto (fun m : ℕ => Real.sqrt (∫ q in Strip, (p1Val (l / (m : ℝ)) (S m) (cη m) q - η q) ^ 2)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hη_lim_v
    simpa [errη] using (h1.add h2).add (h3.const_mul |E|)
  obtain ⟨C_stiff, hCstiff_pos, hstiff_cη_bd⟩ := p1Stiff_nodal_bound hl hη_cd hη_cs S hSη
  -- Master Strang residual identity for ANY v supported in V = interiorNodes l O hO m:
  -- |energyForm (p1Embed v) (p1Embed (ũ m) - u)| ≤ ‖p1Embed v‖ * (|E| h² ‖p1Embed (ũ m)‖ + |E| h √C_stiff + errη m)
  have hstrang : ∀ (m : ℕ) (hm : 3 ≤ m) (hmi : M_init ≤ m) (v : GridVertex → ℝ),
      (∀ p, p ∉ interiorNodes l O hO m → v p = 0) →
      |energyForm 1 E l O (p1Embed hl hm hO v) (p1Embed hl hm hO (ũ m) - u)| ≤
        ‖p1Embed hl hm hO v‖ *
          (|E| * (l / (m : ℝ)) ^ 2 * ‖p1Embed hl hm hO (ũ m)‖ +
           |E| * (l / (m : ℝ)) * Real.sqrt C_stiff + errη m) := by
    intro m hm hmi v hv
    set h : ℝ := l / (m : ℝ)
    have hh : 0 < h := by dsimp [h]; positivity
    set V := interiorNodes l O hO m
    have hvS : ∀ p, p ∉ S m → v p = 0 := fun p hp => hv p fun h' => hp (hSV m hm h')
    have hcηS : ∀ p, p ∉ S m → cη m p = 0 := fun p hp => by
      dsimp [cη]; split_ifs with h1
      · by_contra hne; exact hp (hSη m hm p h1 hne)
      · rfl
    have hq1 := abs_p1MassVert_sub_p1MassEx_le hh V v (ũ m) hv (hũ_supp m hmi)
    have hq2 := abs_p1MassVert_sub_p1MassEx_le hh (S m) v (cη m) hvS hcηS
    have hS_v_eq : p1Stiff h (S m) v v = p1Stiff h V v v := by
      unfold p1Stiff; rw [(hVS_eq m hm v hv).2.1, (hVS_eq m hm v hv).2.2]
    have hQ_p1 : energyForm 1 E l O (p1Embed hl hm hO v) (p1Embed hl hm hO (ũ m)) =
        p1Stiff h V v (ũ m) - E * p1MassEx h V v (ũ m) := by
      rw [energyForm_p1Embed hl hm hO v (ũ m)]; rfl
    have hQ_u : energyForm 1 E l O (p1Embed hl hm hO v) u =
        -((∫ q : SlabPoint 1, p1Dt h V v q * pdT η q) +
          (∫ q : SlabPoint 1, p1Dy h V v q * pdY 0 η q) -
          E * ∫ q : SlabPoint 1, p1Val h V v q * η q) :=
      energyForm_p1Embed_dirichletCorr hl hm hO hη_cd hη_cs hu v
    obtain ⟨hcv, hmt, hmy, hiv, hit, hiy⟩ := integrable_p1_components hh V v
    obtain ⟨hcη_v, hcη_t, hcη_y, hiη_v, hiη_t, hiη_y⟩ := integrable_p1_components hh (S m) (cη m)
    -- Split energyForm (p1Embed v) (p1Embed (ũ m) - u) using hũ_eq!
    have hsplit_main : energyForm 1 E l O (p1Embed hl hm hO v) (p1Embed hl hm hO (ũ m) - u) =
        E * (p1MassVert h V v (ũ m) - p1MassEx h V v (ũ m)) +
        E * (p1MassVert h (S m) v (cη m) - p1MassEx h (S m) v (cη m)) +
        ((∫ q in Strip, p1Dt h V v q * (pdT η q - p1Dt h (S m) (cη m) q)) +
         (∫ q in Strip, p1Dy h V v q * (pdY 0 η q - p1Dy h (S m) (cη m) q)) -
         E * ∫ q in Strip, p1Val h V v q * (η q - p1Val h (S m) (cη m) q)) := by
      rw [map_sub, hQ_p1, hQ_u]
      have hgal : p1Stiff h V v (ũ m) - E * p1MassVert h V v (ũ m) =
          -(p1Stiff h (S m) v (cη m) - E * p1MassVert h (S m) v (cη m)) := hũ_eq m hmi v hv
      -- Restrict the integrals in p1Stiff h (S m) v (cη m), p1MassEx h (S m) v (cη m), and hQ_u to Strip!
      have hrestrict : ∀ (A B : SlabPoint 1 → ℝ),
          Integrable (fun q => A q * B q) →
          (∀ᵐ q : SlabPoint 1 ∂volume, q ∉ Strip → A q = 0) →
          ∫ q : SlabPoint 1, A q * B q = ∫ q in Strip, A q * B q := fun A B hAB hA0 => by
        rw [← integral_indicator hStrip_meas]
        refine integral_congr_ae ?_
        filter_upwards [hA0] with q hq
        by_cases hmS : q ∈ Strip
        · rw [Set.indicator_of_mem hmS]
        · rw [Set.indicator_of_notMem hmS, hq hmS, zero_mul]
      have hDt_S : (∫ q : SlabPoint 1, p1Dt h V v q * pdT η q) -
          (∫ q : SlabPoint 1, p1Dt h (S m) v q * p1Dt h (S m) (cη m) q) =
          ∫ q in Strip, p1Dt h V v q * (pdT η q - p1Dt h (S m) (cη m) q) := by
        rw [(hVS_eq m hm v hv).2.1]
        have hi1 := (integrable_mul_of_sq hmt.aestronglyMeasurable hηt_cont.aestronglyMeasurable hit hηt2).1
        have hi2 := (integrable_mul_of_sq hmt.aestronglyMeasurable hcη_t.aestronglyMeasurable hit hiη_t).1
        rw [hrestrict _ _ hi1 ((hV_supp_strip m hm v).mono fun _ h h' => (h h').2.1),
          hrestrict _ _ hi2 ((hV_supp_strip m hm v).mono fun _ h h' => (h h').2.1),
          ← integral_sub hi1.integrableOn hi2.integrableOn]
        congr 1; ext q; ring
      have hDy_S : (∫ q : SlabPoint 1, p1Dy h V v q * pdY 0 η q) -
          (∫ q : SlabPoint 1, p1Dy h (S m) v q * p1Dy h (S m) (cη m) q) =
          ∫ q in Strip, p1Dy h V v q * (pdY 0 η q - p1Dy h (S m) (cη m) q) := by
        rw [(hVS_eq m hm v hv).2.2]
        have hi1 := (integrable_mul_of_sq hmy.aestronglyMeasurable hηy_cont.aestronglyMeasurable hiy hηy2).1
        have hi2 := (integrable_mul_of_sq hmy.aestronglyMeasurable hcη_y.aestronglyMeasurable hiy hiη_y).1
        rw [hrestrict _ _ hi1 ((hV_supp_strip m hm v).mono fun _ h h' => (h h').2.2),
          hrestrict _ _ hi2 ((hV_supp_strip m hm v).mono fun _ h h' => (h h').2.2),
          ← integral_sub hi1.integrableOn hi2.integrableOn]
        congr 1; ext q; ring
      have hVal_S : (∫ q : SlabPoint 1, p1Val h V v q * η q) -
          (∫ q : SlabPoint 1, p1Val h (S m) v q * p1Val h (S m) (cη m) q) =
          ∫ q in Strip, p1Val h V v q * (η q - p1Val h (S m) (cη m) q) := by
        rw [(hVS_eq m hm v hv).1]
        have hi1 := (integrable_mul_of_sq hcv.aestronglyMeasurable hη_cd.continuous.aestronglyMeasurable hiv hη2).1
        have hi2 := (integrable_mul_of_sq hcv.aestronglyMeasurable hcη_v.aestronglyMeasurable hiv hiη_v).1
        rw [hrestrict _ _ hi1 ((hV_supp_strip m hm v).mono fun _ h h' => (h h').1),
          hrestrict _ _ hi2 ((hV_supp_strip m hm v).mono fun _ h h' => (h h').1),
          ← integral_sub hi1.integrableOn hi2.integrableOn]
        congr 1; ext q; ring
      have hstiff_split : p1Stiff h (S m) v (cη m) =
          (∫ q : SlabPoint 1, p1Dt h (S m) v q * p1Dt h (S m) (cη m) q) +
          (∫ q : SlabPoint 1, p1Dy h (S m) v q * p1Dy h (S m) (cη m) q) := by
        unfold p1Stiff; rw [(hVS_eq m hm v hv).2.1, (hVS_eq m hm v hv).2.2]
        exact integral_add (integrable_mul_of_sq hmt.aestronglyMeasurable hcη_t.aestronglyMeasurable hit hiη_t).1
          (integrable_mul_of_sq hmy.aestronglyMeasurable hcη_y.aestronglyMeasurable hiy hiη_y).1
      unfold p1MassEx at *
      dsimp only [h, V] at hgal hstiff_split hDt_S hDy_S hVal_S ⊢
      linear_combination hgal - hstiff_split + hDt_S + hDy_S - E * hVal_S
    rw [hsplit_main]
    have hit_y : Integrable (fun q : SlabPoint 1 => p1Dt h V v q ^ 2 + p1Dy h V v q ^ 2) := hit.add hiy
    have hnorm_v_t : Real.sqrt (∫ q in Strip, p1Dt h V v q ^ 2) ≤ ‖p1Embed hl hm hO v‖ := by
      have hle : ∫ q in Strip, p1Dt h V v q ^ 2 ≤ ‖p1Embed hl hm hO v‖ ^ 2 := by
        calc ∫ q in Strip, p1Dt h V v q ^ 2 ≤ ∫ q : SlabPoint 1, p1Dt h V v q ^ 2 :=
              setIntegral_le_integral hit (Eventually.of_forall fun _ => sq_nonneg _)
          _ ≤ ∫ q : SlabPoint 1, (p1Dt h V v q ^ 2 + p1Dy h V v q ^ 2) :=
              integral_mono hit hit_y fun q => by linarith [sq_nonneg (p1Dy h V v q)]
          _ ≤ ‖p1Embed hl hm hO v‖ ^ 2 := by
              rw [norm_sq_p1Embed hl hm hO v]; dsimp only [h, V]
              exact le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)
      exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (norm_nonneg _))
    have hnorm_v_y : Real.sqrt (∫ q in Strip, p1Dy h V v q ^ 2) ≤ ‖p1Embed hl hm hO v‖ := by
      have hle : ∫ q in Strip, p1Dy h V v q ^ 2 ≤ ‖p1Embed hl hm hO v‖ ^ 2 := by
        calc ∫ q in Strip, p1Dy h V v q ^ 2 ≤ ∫ q : SlabPoint 1, p1Dy h V v q ^ 2 :=
              setIntegral_le_integral hiy (Eventually.of_forall fun _ => sq_nonneg _)
          _ ≤ ∫ q : SlabPoint 1, (p1Dt h V v q ^ 2 + p1Dy h V v q ^ 2) :=
              integral_mono hiy hit_y fun q => by linarith [sq_nonneg (p1Dt h V v q)]
          _ ≤ ‖p1Embed hl hm hO v‖ ^ 2 := by
              rw [norm_sq_p1Embed hl hm hO v]; dsimp only [h, V]
              exact le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)
      exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (norm_nonneg _))
    have hnorm_v_val : Real.sqrt (∫ q in Strip, p1Val h V v q ^ 2) ≤ ‖p1Embed hl hm hO v‖ := by
      have hle : ∫ q in Strip, p1Val h V v q ^ 2 ≤ ‖p1Embed hl hm hO v‖ ^ 2 := by
        calc ∫ q in Strip, p1Val h V v q ^ 2 ≤ ∫ q : SlabPoint 1, p1Val h V v q ^ 2 :=
              setIntegral_le_integral hiv (Eventually.of_forall fun _ => sq_nonneg _)
          _ ≤ ‖p1Embed hl hm hO v‖ ^ 2 := by
              rw [norm_sq_p1Embed hl hm hO v]; dsimp only [h, V]
              exact le_add_of_nonneg_left (integral_nonneg fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
      exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (norm_nonneg _))
    have hstiff_v : Real.sqrt (p1Stiff h V v v) ≤ ‖p1Embed hl hm hO v‖ :=
      (Real.sqrt_le_sqrt (hstiff_le_norm m hm v)).trans_eq (Real.sqrt_sq (norm_nonneg _))
    have hstiff_ũ : Real.sqrt (p1Stiff h V (ũ m) (ũ m)) ≤ ‖p1Embed hl hm hO (ũ m)‖ :=
      (Real.sqrt_le_sqrt (hstiff_le_norm m hm (ũ m))).trans_eq (Real.sqrt_sq (norm_nonneg _))
    have hstiff_η : Real.sqrt (p1Stiff h (S m) (cη m) (cη m)) ≤ Real.sqrt C_stiff / h := by
      calc Real.sqrt (p1Stiff h (S m) (cη m) (cη m)) ≤ Real.sqrt (C_stiff / h ^ 2) :=
            Real.sqrt_le_sqrt (hstiff_cη_bd m hm)
        _ = Real.sqrt C_stiff / h := by rw [Real.sqrt_div hCstiff_pos.le, Real.sqrt_sq hh.le]
    have hb1 : |E * (p1MassVert h V v (ũ m) - p1MassEx h V v (ũ m))| ≤
        ‖p1Embed hl hm hO v‖ * (|E| * h ^ 2 * ‖p1Embed hl hm hO (ũ m)‖) := by
      rw [abs_mul]
      calc |E| * |p1MassVert h V v (ũ m) - p1MassEx h V v (ũ m)|
          ≤ |E| * (h ^ 2 * Real.sqrt (p1Stiff h V v v) * Real.sqrt (p1Stiff h V (ũ m) (ũ m))) :=
            mul_le_mul_of_nonneg_left hq1 (abs_nonneg _)
        _ ≤ |E| * (h ^ 2 * ‖p1Embed hl hm hO v‖ * ‖p1Embed hl hm hO (ũ m)‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hstiff_v (sq_nonneg h))
              hstiff_ũ (Real.sqrt_nonneg _) (by positivity)) (abs_nonneg _)
        _ = ‖p1Embed hl hm hO v‖ * (|E| * h ^ 2 * ‖p1Embed hl hm hO (ũ m)‖) := by ring
    have hb2 : |E * (p1MassVert h (S m) v (cη m) - p1MassEx h (S m) v (cη m))| ≤
        ‖p1Embed hl hm hO v‖ * (|E| * h * Real.sqrt C_stiff) := by
      rw [abs_mul]
      calc |E| * |p1MassVert h (S m) v (cη m) - p1MassEx h (S m) v (cη m)|
          ≤ |E| * (h ^ 2 * Real.sqrt (p1Stiff h (S m) v v) * Real.sqrt (p1Stiff h (S m) (cη m) (cη m))) :=
            mul_le_mul_of_nonneg_left hq2 (abs_nonneg _)
        _ ≤ |E| * (h ^ 2 * ‖p1Embed hl hm hO v‖ * (Real.sqrt C_stiff / h)) := by
            rw [hS_v_eq]
            exact mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hstiff_v (sq_nonneg h))
              hstiff_η (Real.sqrt_nonneg _) (by positivity)) (abs_nonneg _)
        _ = ‖p1Embed hl hm hO v‖ * (|E| * h * Real.sqrt C_stiff) := by field_simp [hh.ne']
    have hb3 : |∫ q in Strip, p1Dt h V v q * (pdT η q - p1Dt h (S m) (cη m) q)| ≤
        ‖p1Embed hl hm hO v‖ * Real.sqrt (∫ q in Strip, (p1Dt h (S m) (cη m) q - pdT η q) ^ 2) := by
      have hcs := (integrable_mul_of_sq (μ := volume.restrict Strip)
        (f := p1Dt h V v) (g := fun q => pdT η q - p1Dt h (S m) (cη m) q)
        hmt.aestronglyMeasurable (hηt_cont.aestronglyMeasurable.sub hcη_t.aestronglyMeasurable)
        hit.integrableOn
        (integrable_sub_sq_of_sq hηt_cont.aestronglyMeasurable hcη_t.aestronglyMeasurable hηt2 hiη_t).integrableOn).2
      have hsq_symm : ∫ q in Strip, (pdT η q - p1Dt h (S m) (cη m) q) ^ 2 =
          ∫ q in Strip, (p1Dt h (S m) (cη m) q - pdT η q) ^ 2 := by congr 1; ext q; ring
      rw [hsq_symm] at hcs
      exact hcs.trans (mul_le_mul_of_nonneg_right hnorm_v_t (Real.sqrt_nonneg _))
    have hb4 : |∫ q in Strip, p1Dy h V v q * (pdY 0 η q - p1Dy h (S m) (cη m) q)| ≤
        ‖p1Embed hl hm hO v‖ * Real.sqrt (∫ q in Strip, (p1Dy h (S m) (cη m) q - pdY 0 η q) ^ 2) := by
      have hcs := (integrable_mul_of_sq (μ := volume.restrict Strip)
        (f := p1Dy h V v) (g := fun q => pdY 0 η q - p1Dy h (S m) (cη m) q)
        hmy.aestronglyMeasurable (hηy_cont.aestronglyMeasurable.sub hcη_y.aestronglyMeasurable)
        hiy.integrableOn
        (integrable_sub_sq_of_sq hηy_cont.aestronglyMeasurable hcη_y.aestronglyMeasurable hηy2 hiη_y).integrableOn).2
      have hsq_symm : ∫ q in Strip, (pdY 0 η q - p1Dy h (S m) (cη m) q) ^ 2 =
          ∫ q in Strip, (p1Dy h (S m) (cη m) q - pdY 0 η q) ^ 2 := by congr 1; ext q; ring
      rw [hsq_symm] at hcs
      exact hcs.trans (mul_le_mul_of_nonneg_right hnorm_v_y (Real.sqrt_nonneg _))
    have hb5 : |E * ∫ q in Strip, p1Val h V v q * (η q - p1Val h (S m) (cη m) q)| ≤
        ‖p1Embed hl hm hO v‖ * (|E| * Real.sqrt (∫ q in Strip, (p1Val h (S m) (cη m) q - η q) ^ 2)) := by
      rw [abs_mul]
      have hcs := (integrable_mul_of_sq (μ := volume.restrict Strip)
        (f := p1Val h V v) (g := fun q => η q - p1Val h (S m) (cη m) q)
        hcv.aestronglyMeasurable (hη_cd.continuous.aestronglyMeasurable.sub hcη_v.aestronglyMeasurable)
        hiv.integrableOn
        (integrable_sub_sq_of_sq hη_cd.continuous.aestronglyMeasurable hcη_v.aestronglyMeasurable hη2 hiη_v).integrableOn).2
      have hsq_symm : ∫ q in Strip, (η q - p1Val h (S m) (cη m) q) ^ 2 =
          ∫ q in Strip, (p1Val h (S m) (cη m) q - η q) ^ 2 := by congr 1; ext q; ring
      rw [hsq_symm] at hcs
      calc |E| * |∫ q in Strip, p1Val h V v q * (η q - p1Val h (S m) (cη m) q)|
          ≤ |E| * (‖p1Embed hl hm hO v‖ * Real.sqrt (∫ q in Strip, (p1Val h (S m) (cη m) q - η q) ^ 2)) :=
            mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul_of_nonneg_right hnorm_v_val (Real.sqrt_nonneg _))) (abs_nonneg _)
        _ = ‖p1Embed hl hm hO v‖ * (|E| * Real.sqrt (∫ q in Strip, (p1Val h (S m) (cη m) q - η q) ^ 2)) := by ring
    have htri := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hb1 hb2))
      ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hb3 hb4)) hb5)))
    dsimp only [errη]; linarith
  -- Step 1: Uniform bound on ‖p1Embed (ũ m)‖ for all large m (taking v = ũ m in hstrang)!
  have hbound_ũ : ∃ M₁ : ℕ, M_init ≤ M₁ ∧ ∃ C_u : ℝ, 0 ≤ C_u ∧
      ∀ m (hm : 3 ≤ m), M₁ ≤ m → ‖p1Embed hl hm hO (ũ m)‖ ≤ C_u := by
    have hlim_small : Tendsto (fun m : ℕ => |E| * (l / (m : ℝ)) ^ 2) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ => l / (m : ℝ)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop |>.const_mul l
      simpa using (h1.pow 2).const_mul |E|
    have hlim_h : Tendsto (fun m : ℕ => |E| * (l / (m : ℝ)) * Real.sqrt C_stiff + errη m) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ => l / (m : ℝ)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop |>.const_mul l
      simpa using ((h1.const_mul |E|).mul_const (Real.sqrt C_stiff)).add herrη_lim
    obtain ⟨Ma, hMa⟩ := Filter.eventually_atTop.mp (hlim_small.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < c_coer / 2)))
    obtain ⟨Mb, hMb⟩ := Filter.eventually_atTop.mp (hlim_h.eventually (Iio_mem_nhds one_pos))
    set M₁ := max (max Ma Mb) M_init
    set C_u : ℝ := (2 / c_coer) * ((1 + |E|) * ‖u‖ + 1)
    refine ⟨M₁, le_max_right _ _, C_u, by positivity, fun m hm hm1 => ?_⟩
    have hmi : M_init ≤ m := (le_max_right _ M_init).trans hm1
    have ha : |E| * (l / (m : ℝ)) ^ 2 < c_coer / 2 := hMa m ((le_max_left Ma Mb).trans ((le_max_left _ M_init).trans hm1))
    have hb : |E| * (l / (m : ℝ)) * Real.sqrt C_stiff + errη m < 1 :=
      hMb m ((le_max_right Ma Mb).trans ((le_max_left _ M_init).trans hm1))
    set w := p1Embed hl hm hO (ũ m)
    by_cases hw0 : ‖w‖ = 0
    · rw [hw0]; positivity
    · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0)
      have hco := hc_coer w
      have hst := hstrang m hm hmi (ũ m) (hũ_supp m hmi)
      have hQu : |energyForm 1 E l O w u| ≤ (1 + |E|) * ‖w‖ * ‖u‖ := abs_energyForm_le w u
      have hsplit : energyForm 1 E l O w w = energyForm 1 E l O w (w - u) + energyForm 1 E l O w u := by
        rw [map_sub]; ring
      have hle : c_coer * ‖w‖ ^ 2 ≤ ‖w‖ * ((c_coer / 2) * ‖w‖ + 1 + (1 + |E|) * ‖u‖) := by
        have h1 : energyForm 1 E l O w w ≤ |energyForm 1 E l O w (w - u)| + |energyForm 1 E l O w u| := by
          rw [hsplit]; exact add_le_add (le_abs_self _) (le_abs_self _)
        have h2 : |energyForm 1 E l O w (w - u)| ≤ ‖w‖ * ((c_coer / 2) * ‖w‖ + 1) := by
          calc |energyForm 1 E l O w (w - u)| ≤ ‖w‖ * (|E| * (l / (m : ℝ)) ^ 2 * ‖w‖ +
                (|E| * (l / (m : ℝ)) * Real.sqrt C_stiff + errη m)) := by
                simpa [add_assoc] using hst
            _ ≤ ‖w‖ * ((c_coer / 2) * ‖w‖ + 1) :=
                mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right ha.le hw_pos.le) hb.le) hw_pos.le
        nlinarith [hco, h1, h2, hQu]
      have hdiv : (c_coer / 2) * ‖w‖ ≤ (1 + |E|) * ‖u‖ + 1 := by
        nlinarith [hw_pos]
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < c_coer / 2)).mpr (by linarith : ‖w‖ * (c_coer / 2) ≤ (1 + |E|) * ‖u‖ + 1)
      have hCeq : ((1 + |E|) * ‖u‖ + 1) / (c_coer / 2) = C_u := by dsimp [C_u]; field_simp [hc_pos.ne']
      exact this.trans_eq hCeq
  obtain ⟨M₁, hM₁i, C_u, hCu_nn, hũ_bd⟩ := hbound_ũ
  have hM₁3 : 3 ≤ M₁ := hM_init.trans hM₁i
  -- Step 2: ε-argument using density of SlabTestFn in H10Space 1 l O!
  rw [Metric.tendsto_atTop]
  intro ε hε
  set K_cea : ℝ := 1 + (1 + |E|) / c_coer
  have hKcea_pos : 0 < K_cea := by positivity
  -- Pick φ : SlabTestFn 1 (slabInterior l O) with ‖toH10 φ - u‖ < ε / (4 * K_cea)!
  have hdense : DenseRange (toH10 (k := 1) (l := l) (O := O)) := UniformSpace.Completion.denseRange_coe
  obtain ⟨φ, hφ_close⟩ : ∃ φ : SlabTestFn 1 (slabInterior l O), ‖toH10 φ - u‖ < ε / (4 * K_cea) := by
    obtain ⟨φ, hφ⟩ := Metric.denseRange_iff.mp hdense u (ε / (4 * K_cea)) (by positivity)
    exact ⟨φ, by rwa [dist_eq_norm, norm_sub_rev] at hφ⟩
  -- Compact tsupport φ.toFun ⊆ slabInterior l O = O ∩ (Ioo 0 l ×ˢ univ) has positive distance r_φ to (slabInterior l O)ᶜ!
  have hφ_open : IsOpen (slabInterior l O) := hO.1.inter (isOpen_Ioo.prod isOpen_univ)
  obtain ⟨r_φ, hrφ_pos, hrφ_sub⟩ : ∃ r > 0, ∀ q ∈ tsupport φ.toFun, ∀ q' : SlabPoint 1,
      |q'.1 - q.1| < r → |q'.2 0 - q.2 0| < r → q' ∈ slabInterior l O := by
    by_cases hne_c : (slabInterior l O)ᶜ.Nonempty
    · by_cases hne_s : (tsupport φ.toFun).Nonempty
      · obtain ⟨x, hxS, hxmin⟩ := φ.hasCompactSupport.exists_isMinOn hne_s
          (Metric.continuous_infDist_pt (slabInterior l O)ᶜ).continuousOn
        have hpos : 0 < Metric.infDist x (slabInterior l O)ᶜ :=
          (hφ_open.isClosed_compl.notMem_iff_infDist_pos hne_c).mp fun h' => h' (φ.tsupport_subset hxS)
        refine ⟨Metric.infDist x (slabInterior l O)ᶜ / 2, by positivity, fun q hq q' h1 h2 => ?_⟩
        by_contra hnot
        have hle : Metric.infDist x (slabInterior l O)ᶜ ≤ dist q q' :=
          (hxmin hq).trans (Metric.infDist_le_dist_of_mem hnot)
        have hdist : dist q q' < Metric.infDist x (slabInterior l O)ᶜ / 2 := by
          rw [Prod.dist_eq, max_lt_iff]
          refine ⟨by rwa [Real.dist_eq, abs_sub_comm], ?_⟩
          rw [dist_eq_norm, norm_euc1, PiLp.sub_apply, abs_sub_comm]; exact h2
        linarith
      · rw [Set.not_nonempty_iff_eq_empty] at hne_s
        exact ⟨1, one_pos, fun q hq => absurd (hne_s ▸ hq) (Set.notMem_empty q)⟩
    · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hne_c
      exact ⟨1, one_pos, fun _ _ q' _ _ => hne_c ▸ Set.mem_univ q'⟩
  -- For all m large enough that 2 * l / m < r_φ, every vertex p where φ(p.1 h, p.2 h) ≠ 0 lies in V = interiorNodes!
  obtain ⟨M₂, hM₂⟩ := exists_nat_gt (2 * l / r_φ)
  have hφ_in_V : ∀ m : ℕ, max M₂ 3 ≤ m → ∀ p : GridVertex, p.1 ≤ m →
      φ.toFun ((p.1 : ℝ) * (l / (m : ℝ)), euc1MeasEquiv.symm ((p.2 : ℝ) * (l / (m : ℝ)))) ≠ 0 →
      p ∈ interiorNodes l O hO m := by
    intro m hm p _ hne
    have hm3 : 3 ≤ m := (le_max_right M₂ 3).trans hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    set h := l / (m : ℝ)
    have hh : 0 < h := by dsimp [h]; positivity
    have hh_lt : 2 * h < r_φ := by
      have h1 : 2 * l / r_φ < (m : ℝ) := lt_of_lt_of_le hM₂ (by exact_mod_cast (le_max_left M₂ 3).trans hm)
      have h2 := (div_lt_iff₀ hrφ_pos).mp h1
      have h3 : 2 * h = 2 * l / (m : ℝ) := by dsimp [h]; ring
      rw [h3, div_lt_iff₀ hm_pos]; linarith
    let q₀ : SlabPoint 1 := ((p.1 : ℝ) * h, euc1MeasEquiv.symm ((p.2 : ℝ) * h))
    have hq₀_ts : q₀ ∈ tsupport φ.toFun := subset_closure hne
    rw [mem_interiorNodes hl hm3 hO]
    have hstar_sub : nodeStar h p ⊆ slabInterior l O := fun q hq =>
      hrφ_sub q₀ hq₀_ts q (hq.1.trans_lt (by linarith)) (by simpa [q₀, euc1MeasEquiv_symm_apply] using hq.2.1.trans_lt (by linarith))
    have hp1 : 1 ≤ p.1 := by
      by_contra h0; push Not at h0
      have hp0 : p.1 = 0 := by omega
      have hq_mem : (0, euc1MeasEquiv.symm ((p.2 : ℝ) * h)) ∈ nodeStar h p := by
        simp [nodeStar, hp0, euc1MeasEquiv_symm_apply, hh.le]
      have := (hstar_sub hq_mem).2.1.1; linarith
    have hp2 : p.1 ≤ m - 1 := by
      by_contra hlt; push Not at hlt
      have hpm : m ≤ p.1 := by omega
      have hm_eq : (m : ℝ) * h = l := by dsimp [h]; field_simp [hm_pos.ne']
      have hq_mem : ((p.1 : ℝ) * h, euc1MeasEquiv.symm ((p.2 : ℝ) * h)) ∈ nodeStar h p := by
        simp [nodeStar, euc1MeasEquiv_symm_apply, hh.le]
      have hlt_l : (p.1 : ℝ) * h < l := (hstar_sub hq_mem).2.1.2
      have hge_l : l ≤ (p.1 : ℝ) * h := by
        have : (m : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast hpm
        nlinarith [hm_eq]
      linarith
    exact ⟨hp1, hp2, fun q hq => (hstar_sub hq).1⟩
  -- Build a finite box covering tsupport φ for m < max M₂ 3, and use interiorNodes for m ≥ max M₂ 3!
  obtain ⟨R_φ_box, hRφb_pos, hRφb_supp, hφ_lim_all⟩ := tendsto_p1_nodal_interp_H1 hl φ.contDiff φ.hasCompactSupport
  let S_φ' (m : ℕ) : Finset GridVertex :=
    if max M₂ 3 ≤ m then interiorNodes l O hO m
    else Finset.Icc (0 : ℕ) m ×ˢ
      Finset.Icc (-((Nat.ceil (R_φ_box / (l / (m : ℝ))) : ℤ) + 2)) ((Nat.ceil (R_φ_box / (l / (m : ℝ))) : ℤ) + 2)
  have hSφ' : ∀ m, 3 ≤ m → ∀ p : GridVertex, p.1 ≤ m →
      φ.toFun ((p.1 : ℝ) * (l / (m : ℝ)), euc1MeasEquiv.symm ((p.2 : ℝ) * (l / (m : ℝ)))) ≠ 0 → p ∈ S_φ' m := by
    intro m hm p hp1 hne
    dsimp [S_φ']
    split_ifs with hM
    · exact hφ_in_V m hM p hp1 hne
    · set h := l / (m : ℝ); have hh : 0 < h := by dsimp [h]; positivity
      have hy_le : |(p.2 : ℝ) * h| ≤ R_φ_box := by
        by_contra hgt; push Not at hgt
        exact hne (hRφb_supp _ (by simpa [euc1MeasEquiv_symm_apply] using hgt))
      rw [abs_mul, abs_of_pos hh] at hy_le
      have hp2_le : |(p.2 : ℝ)| ≤ (Nat.ceil (R_φ_box / h) : ℝ) + 2 := by
        have := (le_div_iff₀ hh).mpr hy_le; linarith [Nat.le_ceil (R_φ_box / h)]
      have hp2_int : |p.2| ≤ (Nat.ceil (R_φ_box / h) : ℤ) + 2 := by
        have : (|p.2| : ℝ) ≤ (((Nat.ceil (R_φ_box / h) : ℤ) + 2 : ℤ) : ℝ) := by
          simpa [Int.cast_abs] using hp2_le
        exact_mod_cast this
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hp1⟩, Finset.mem_Icc.mpr (abs_le.mp hp2_int)⟩
  obtain ⟨hφ_lv, hφ_lt, hφ_ly⟩ := hφ_lim_all S_φ' hSφ'
  let cφ (m : ℕ) (p : GridVertex) : ℝ :=
    if p.1 ≤ m then φ.toFun ((p.1 : ℝ) * (l / (m : ℝ)), euc1MeasEquiv.symm ((p.2 : ℝ) * (l / (m : ℝ)))) else 0
  have hφ_embed_lim : Tendsto (fun m : ℕ => if hm : 3 ≤ m then ‖p1Embed hl hm hO (cφ m) - toH10 φ‖ else 0) atTop (𝓝 0) := by
    have hsq_lim : Tendsto (fun m : ℕ =>
        (∫ q in Strip, (p1Dt (l / (m : ℝ)) (S_φ' m) (cφ m) q - pdT φ.toFun q) ^ 2) +
        (∫ q in Strip, (p1Dy (l / (m : ℝ)) (S_φ' m) (cφ m) q - pdY 0 φ.toFun q) ^ 2) +
        (∫ q in Strip, (p1Val (l / (m : ℝ)) (S_φ' m) (cφ m) q - φ.toFun q) ^ 2)) atTop (𝓝 0) := by
      simpa using (hφ_lt.add hφ_ly).add hφ_lv
    have hsqrt_lim : Tendsto (fun m : ℕ => Real.sqrt (
        (∫ q in Strip, (p1Dt (l / (m : ℝ)) (S_φ' m) (cφ m) q - pdT φ.toFun q) ^ 2) +
        (∫ q in Strip, (p1Dy (l / (m : ℝ)) (S_φ' m) (cφ m) q - pdY 0 φ.toFun q) ^ 2) +
        (∫ q in Strip, (p1Val (l / (m : ℝ)) (S_φ' m) (cφ m) q - φ.toFun q) ^ 2))) atTop (𝓝 0) := by
      simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hsq_lim
    refine hsqrt_lim.congr' ?_
    filter_upwards [eventually_ge_atTop (max M₂ 3)] with m hm
    have hm3 : 3 ≤ m := (le_max_right M₂ 3).trans hm
    rw [dif_pos hm3]
    have hS_eq : S_φ' m = interiorNodes l O hO m := if_pos hm
    rw [hS_eq]
    have hnorm_eq := norm_sq_p1Embed_sub_toH10 hl hm3 hO (cφ m) φ
    dsimp only at hnorm_eq
    have hφ_out : ∀ q : SlabPoint 1, q ∉ Strip → φ.toFun q = 0 ∧ pdT φ.toFun q = 0 ∧ pdY 0 φ.toFun q = 0 := by
      intro q hq
      have hnot_ts : q ∉ tsupport φ.toFun := fun hmem => hq ⟨(φ.tsupport_subset hmem).2.1, trivial⟩
      have hev : φ.toFun =ᶠ[𝓝 q] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot_ts
      have hfd : fderiv ℝ φ.toFun q = 0 := by rw [hev.fderiv_eq]; simp
      exact ⟨hev.eq_of_nhds, by unfold pdT; rw [hfd]; rfl, by unfold pdY; rw [hfd]; rfl⟩
    have hrest : ∀ (F : SlabPoint 1 → ℝ), (∀ᵐ q : SlabPoint 1 ∂volume, q ∉ Strip → F q = 0) →
        ∫ q : SlabPoint 1, F q = ∫ q in Strip, F q := fun F hF0 => by
      rw [← integral_indicator hStrip_meas]
      refine integral_congr_ae (hF0.mono fun q hq => by by_cases h1 : q ∈ Strip <;> simp [h1, hq])
    rw [hrest (fun q => (p1Dt (l / (m : ℝ)) (interiorNodes l O hO m) (cφ m) q - pdT φ.toFun q) ^ 2)
        ((hV_supp_strip m hm3 (cφ m)).mono fun q hq hnot => by rw [(hq hnot).2.1, (hφ_out q hnot).2.1]; norm_num),
      hrest (fun q => (p1Dy (l / (m : ℝ)) (interiorNodes l O hO m) (cφ m) q - pdY 0 φ.toFun q) ^ 2)
        ((hV_supp_strip m hm3 (cφ m)).mono fun q hq hnot => by rw [(hq hnot).2.2, (hφ_out q hnot).2.2]; norm_num),
      hrest (fun q => (p1Val (l / (m : ℝ)) (interiorNodes l O hO m) (cφ m) q - φ.toFun q) ^ 2)
        ((hV_supp_strip m hm3 (cφ m)).mono fun q hq hnot => by rw [(hq hnot).1, (hφ_out q hnot).1]; norm_num)] at hnorm_eq
    change Real.sqrt _ = _
    rw [← hnorm_eq, Real.sqrt_sq (norm_nonneg _)]
  -- Pick M_fin so that for all m ≥ M_fin:
  -- (a) ‖p1Embed (cφ m) - toH10 φ‖ < ε / (4 * K_cea),
  -- (b) (|E| h² C_u + |E| h √C_stiff + errη m) / c_coer < ε / 2!
  have hlim_res : Tendsto (fun m : ℕ =>
      (|E| * (l / (m : ℝ)) ^ 2 * C_u + |E| * (l / (m : ℝ)) * Real.sqrt C_stiff + errη m) / c_coer)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => l / (m : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop |>.const_mul l
    simpa using (((((h1.pow 2).const_mul |E|).mul_const C_u).add
      ((h1.const_mul |E|).mul_const (Real.sqrt C_stiff))).add herrη_lim).div_const c_coer
  obtain ⟨M₃, hM₃⟩ := Filter.eventually_atTop.mp
    (hφ_embed_lim.eventually (Iio_mem_nhds (by positivity : 0 < ε / (4 * K_cea))))
  obtain ⟨M₄, hM₄⟩ := Filter.eventually_atTop.mp
    (hlim_res.eventually (Iio_mem_nhds (by positivity : 0 < ε / 2)))
  refine ⟨max (max M₁ M₂) (max M₃ M₄), fun m hm => ?_⟩
  have hm1 : M₁ ≤ m := (le_max_left M₁ M₂).trans ((le_max_left _ _).trans hm)
  have hmi : M_init ≤ m := hM₁i.trans hm1
  have hm2 : max M₂ 3 ≤ m := max_le ((le_max_right M₁ M₂).trans ((le_max_left _ _).trans hm)) (hM₁3.trans hm1)
  have hm3 : 3 ≤ m := hM₁3.trans hm1
  rw [dif_pos hm3, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have hφ_m : ‖p1Embed hl hm3 hO (cφ m) - toH10 φ‖ < ε / (4 * K_cea) := by
    have := hM₃ m ((le_max_left M₃ M₄).trans ((le_max_right _ _).trans hm))
    rwa [dif_pos hm3] at this
  have hφ_u : ‖p1Embed hl hm3 hO (cφ m) - u‖ < ε / (2 * K_cea) := by
    calc ‖p1Embed hl hm3 hO (cφ m) - u‖
        = ‖(p1Embed hl hm3 hO (cφ m) - toH10 φ) + (toH10 φ - u)‖ := by congr 1; abel
      _ ≤ ‖p1Embed hl hm3 hO (cφ m) - toH10 φ‖ + ‖toH10 φ - u‖ := norm_add_le _ _
      _ < ε / (4 * K_cea) + ε / (4 * K_cea) := add_lt_add hφ_m hφ_close
      _ = ε / (2 * K_cea) := by ring
  -- Set v := ũ m - cφ m (supported in V since m ≥ max M₂ 3)!
  let v : GridVertex → ℝ := fun p => ũ m p - cφ m p
  have hv_supp : ∀ p, p ∉ interiorNodes l O hO m → v p = 0 := fun p hp => by
    dsimp [v]; rw [hũ_supp m hmi p hp, zero_sub, neg_eq_zero]
    dsimp [cφ]; split_ifs with h1
    · by_contra hne; exact hp (hφ_in_V m hm2 p h1 hne)
    · rfl
  have hv_embed : p1Embed hl hm3 hO v = p1Embed hl hm3 hO (ũ m) - p1Embed hl hm3 hO (cφ m) := by
    unfold p1Embed; dsimp only [v]
    simp_rw [sub_smul, Finset.sum_sub_distrib]
  set w := p1Embed hl hm3 hO v
  have hres_m : (|E| * (l / (m : ℝ)) ^ 2 * C_u + |E| * (l / (m : ℝ)) * Real.sqrt C_stiff + errη m) / c_coer < ε / 2 :=
    hM₄ m ((le_max_right M₃ M₄).trans ((le_max_right _ _).trans hm))
  have hw_le : ‖w‖ ≤ ((1 + |E|) / c_coer) * ‖p1Embed hl hm3 hO (cφ m) - u‖ +
      (|E| * (l / (m : ℝ)) ^ 2 * C_u + |E| * (l / (m : ℝ)) * Real.sqrt C_stiff + errη m) / c_coer := by
    by_cases hw0 : ‖w‖ = 0
    · rw [hw0]; positivity
    · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0)
      have hco := hc_coer w
      have hst := hstrang m hm3 hmi v hv_supp
      have hũ_C := hũ_bd m hm3 hm1
      have hdecomp : energyForm 1 E l O w w =
          energyForm 1 E l O w (p1Embed hl hm3 hO (ũ m) - u) -
          energyForm 1 E l O w (p1Embed hl hm3 hO (cφ m) - u) := by
        rw [← map_sub, hv_embed]; congr 1; abel
      have hQφ : |energyForm 1 E l O w (p1Embed hl hm3 hO (cφ m) - u)| ≤
          (1 + |E|) * ‖w‖ * ‖p1Embed hl hm3 hO (cφ m) - u‖ := abs_energyForm_le w _
      have h1 : c_coer * ‖w‖ ^ 2 ≤ ‖w‖ * ((1 + |E|) * ‖p1Embed hl hm3 hO (cφ m) - u‖ +
          (|E| * (l / (m : ℝ)) ^ 2 * C_u + |E| * (l / (m : ℝ)) * Real.sqrt C_stiff + errη m)) := by
        have hst' : |energyForm 1 E l O w (p1Embed hl hm3 hO (ũ m) - u)| ≤
            ‖w‖ * (|E| * (l / (m : ℝ)) ^ 2 * C_u + |E| * (l / (m : ℝ)) * Real.sqrt C_stiff + errη m) :=
          hst.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
            (mul_le_mul_of_nonneg_left hũ_C (by positivity)) le_rfl) le_rfl) (norm_nonneg w))
        have hle' : energyForm 1 E l O w w ≤
            |energyForm 1 E l O w (p1Embed hl hm3 hO (ũ m) - u)| +
            |energyForm 1 E l O w (p1Embed hl hm3 hO (cφ m) - u)| := by
          rw [hdecomp]; linarith [le_abs_self (energyForm 1 E l O w (p1Embed hl hm3 hO (ũ m) - u)),
            neg_le_abs (energyForm 1 E l O w (p1Embed hl hm3 hO (cφ m) - u))]
        nlinarith [hco, hle', hst', hQφ]
      have hdiv : c_coer * ‖w‖ ≤ (1 + |E|) * ‖p1Embed hl hm3 hO (cφ m) - u‖ +
          (|E| * (l / (m : ℝ)) ^ 2 * C_u + |E| * (l / (m : ℝ)) * Real.sqrt C_stiff + errη m) := by
        nlinarith [hw_pos]
      have hdiv' : ‖w‖ ≤ ((1 + |E|) * ‖p1Embed hl hm3 hO (cφ m) - u‖ +
          (|E| * (l / (m : ℝ)) ^ 2 * C_u + |E| * (l / (m : ℝ)) * Real.sqrt C_stiff + errη m)) / c_coer :=
        (le_div_iff₀ hc_pos).mpr (by linarith)
      convert hdiv' using 1; ring
  calc ‖p1Embed hl hm3 hO (ũ m) - u‖
      = ‖w + (p1Embed hl hm3 hO (cφ m) - u)‖ := by rw [hv_embed]; congr 1; abel
    _ ≤ ‖w‖ + ‖p1Embed hl hm3 hO (cφ m) - u‖ := norm_add_le _ _
    _ ≤ K_cea * ‖p1Embed hl hm3 hO (cφ m) - u‖ +
        (|E| * (l / (m : ℝ)) ^ 2 * C_u + |E| * (l / (m : ℝ)) * Real.sqrt C_stiff + errη m) / c_coer := by
        dsimp [K_cea]; linarith [hw_le]
    _ < K_cea * (ε / (2 * K_cea)) + ε / 2 :=
        add_lt_add (mul_lt_mul_of_pos_left hφ_u hKcea_pos) hres_m
    _ = ε := by field_simp [hKcea_pos.ne']; ring

/-- **Main FEM Convergence Theorem**: the discrete lattice Schur-complement pairing
`discPairing l E O hO m f.toFun g.toFun` converges to the continuum weak transmission pairing
`endPairing hl hE hO.1 f g` as `m → ∞`. -/
theorem tendsto_discPairing_endPairing {l E : ℝ} (hl : 0 < l) (hE : E < Real.pi ^ 2 / l ^ 2)
    {O : Set (SlabPoint 1)} (hO : IsBoundedOpenSlab 1 l O)
    (f : TestFnPlane 1 (sectionAt O 0)) (g : TestFnPlane 1 (sectionAt O l)) :
    Tendsto (fun m : ℕ => discPairing l E O hO m f.toFun g.toFun) atTop
      (𝓝 (endPairing hl hE hO.1 f g)) := by
  obtain ⟨η₀, hη₀⟩ := SobolevTrace.exists_endLifting hl (Or.inl rfl) hO.1 f
  obtain ⟨ηₗ, hηₗ⟩ := SobolevTrace.exists_endLifting hl (Or.inr rfl) hO.1 g
  let u₀ : H10Space 1 l O := SobolevTrace.dirichletCorrOf hl hE ⟨η₀, hη₀.1, hη₀.2.1, hη₀.2.2.1⟩
  let uₗ : H10Space 1 l O := SobolevTrace.dirichletCorrOf hl hE ⟨ηₗ, hηₗ.1, hηₗ.2.1, hηₗ.2.2.1⟩
  have hu₀ : IsDirichletCorrection 1 E l O η₀ u₀ :=
    SobolevTrace.dirichletCorrOf_spec hl hE ⟨η₀, hη₀.1, hη₀.2.1, hη₀.2.2.1⟩
  have huₗ : IsDirichletCorrection 1 E l O ηₗ uₗ :=
    SobolevTrace.dirichletCorrOf_spec hl hE ⟨ηₗ, hηₗ.1, hηₗ.2.1, hηₗ.2.2.1⟩
  rw [endPairing_eq hl hE hO.1 f g hη₀ hηₗ hu₀ huₗ]
  -- Positive distance from compact tsupport η₀ and tsupport ηₗ to Oᶜ!
  have hdist_O : ∀ (η : SlabPoint 1 → ℝ), HasCompactSupport η → tsupport η ⊆ O →
      ∃ r > 0, ∀ q ∈ tsupport η, ∀ q' : SlabPoint 1, |q'.1 - q.1| < r → |q'.2 0 - q.2 0| < r → q' ∈ O := by
    intro η hη_cs hη_sub
    by_cases hOc : Oᶜ.Nonempty
    · by_cases hne : (tsupport η).Nonempty
      · obtain ⟨x, hxS, hxmin⟩ := hη_cs.exists_isMinOn hne (Metric.continuous_infDist_pt Oᶜ).continuousOn
        have hpos : 0 < Metric.infDist x Oᶜ :=
          (hO.1.isClosed_compl.notMem_iff_infDist_pos hOc).mp fun h' => h' (hη_sub hxS)
        refine ⟨Metric.infDist x Oᶜ / 2, by positivity, fun q hq q' h1 h2 => ?_⟩
        by_contra hnot
        have hle : Metric.infDist x Oᶜ ≤ dist q q' := (hxmin hq).trans (Metric.infDist_le_dist_of_mem hnot)
        have hdist : dist q q' < Metric.infDist x Oᶜ / 2 := by
          rw [Prod.dist_eq, max_lt_iff]
          refine ⟨by rwa [Real.dist_eq, abs_sub_comm], ?_⟩
          rw [dist_eq_norm, norm_euc1, PiLp.sub_apply, abs_sub_comm]; exact h2
        linarith
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        exact ⟨1, one_pos, fun q hq => absurd (hne ▸ hq) (Set.notMem_empty q)⟩
    · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hOc
      exact ⟨1, one_pos, fun _ _ q' _ _ => hOc ▸ Set.mem_univ q'⟩
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := hdist_O η₀ hη₀.2.1 hη₀.2.2.1
  obtain ⟨rₗ, hrₗ_pos, hrₗ_sub⟩ := hdist_O ηₗ hηₗ.2.1 hηₗ.2.2.1
  obtain ⟨M_gap, hMgap3, hMgap⟩ := eventually_two_add_two_cos_lt hl hE
  -- Choose M_sep so that for m ≥ M_sep:
  -- 1) 2 * l / m < min (min r₀ rₗ) (l / 12) (so interior nodes of η₀, ηₗ lie in V, and supports are separated!)
  -- 2) m ≥ M_gap (so latticeOp V (4 - E h²) is invertible!)
  set r_min : ℝ := min (min r₀ rₗ) (l / 12)
  have hrmin_pos : 0 < r_min := lt_min (lt_min hr₀_pos hrₗ_pos) (by positivity)
  obtain ⟨M_r, hMr⟩ := exists_nat_gt (2 * l / r_min)
  set M_sep : ℕ := max (max M_gap M_r) 12
  have hMsep_h : ∀ m ≥ M_sep, 2 * (l / (m : ℝ)) < r_min := fun m hm => by
    have h1 : 2 * l / r_min < (m : ℝ) := lt_of_lt_of_le hMr (by exact_mod_cast (le_max_right M_gap M_r).trans ((le_max_left _ 12).trans hm))
    have h2 := (div_lt_iff₀ hrmin_pos).mp h1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by
      have : 12 ≤ m := (le_max_right _ 12).trans hm; positivity
    have h3 : 2 * (l / (m : ℝ)) = 2 * l / (m : ℝ) := by ring
    rw [h3, div_lt_iff₀ hm_pos]; linarith
  -- Bounding y-radius for η₀ and ηₗ
  obtain ⟨R_y, hRy_pos, hRy0, hRyl⟩ : ∃ R > 0, (∀ q, |q.2 0| > R → η₀ q = 0) ∧ (∀ q, |q.2 0| > R → ηₗ q = 0) := by
    obtain ⟨C0, hC0⟩ := (Metric.isBounded_iff_subset_closedBall (0 : SlabPoint 1)).mp hη₀.2.1.isBounded
    obtain ⟨Cl, hCl⟩ := (Metric.isBounded_iff_subset_closedBall (0 : SlabPoint 1)).mp hηₗ.2.1.isBounded
    refine ⟨max (max C0 Cl) 0 + 1, by positivity, fun q hq => ?_, fun q hq => ?_⟩
    · by_contra hne; have hmem := hC0 (subset_closure hne)
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def] at hmem
      have : |q.2 0| ≤ C0 := by rw [← norm_euc1]; exact (le_max_right _ _).trans hmem
      linarith [le_max_left C0 Cl, le_max_left (max C0 Cl) 0]
    · by_contra hne; have hmem := hCl (subset_closure hne)
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def] at hmem
      have : |q.2 0| ≤ Cl := by rw [← norm_euc1]; exact (le_max_right _ _).trans hmem
      linarith [le_max_right C0 Cl, le_max_left (max C0 Cl) 0]
  -- Define discrete nodal decompositions for m ≥ 3:
  -- cη₀ = w₀ + z₀, cηₗ = wₗ + zₗ, and discrete solutions u₀_m, uₗ_m, ũ₀_m = u₀_m - z₀, ũₗ_m = uₗ_m - zₗ!
  let J_y (m : ℕ) : ℤ := (Nat.ceil (R_y / (l / (m : ℝ))) : ℤ) + 2
  let B₀ (m : ℕ) : Finset GridVertex := (Finset.Icc (0 : ℕ) 0) ×ˢ Finset.Icc (-(J_y m)) (J_y m)
  let Bₗ (m : ℕ) : Finset GridVertex := (Finset.Icc m m) ×ˢ Finset.Icc (-(J_y m)) (J_y m)
  let B_all (m : ℕ) : Finset GridVertex := (Finset.Icc (0 : ℕ) m) ×ˢ Finset.Icc (-(J_y m)) (J_y m)
  let S₀ (m : ℕ) : Finset GridVertex := if M_sep ≤ m then interiorNodes l O hO m ∪ B₀ m else interiorNodes l O hO m ∪ B_all m
  let Sₗ (m : ℕ) : Finset GridVertex := if M_sep ≤ m then interiorNodes l O hO m ∪ Bₗ m else interiorNodes l O hO m ∪ B_all m
  let cη₀ (m : ℕ) (p : GridVertex) : ℝ :=
    if p.1 ≤ m then η₀ ((p.1 : ℝ) * (l / (m : ℝ)), euc1MeasEquiv.symm ((p.2 : ℝ) * (l / (m : ℝ)))) else 0
  let cηₗ (m : ℕ) (p : GridVertex) : ℝ :=
    if p.1 ≤ m then ηₗ ((p.1 : ℝ) * (l / (m : ℝ)), euc1MeasEquiv.symm ((p.2 : ℝ) * (l / (m : ℝ)))) else 0
  let w₀ (m : ℕ) (p : GridVertex) : ℝ :=
    if p.1 = 0 then f.toFun (euc1MeasEquiv.symm ((p.2 : ℝ) * (l / (m : ℝ)))) else 0
  let wₗ (m : ℕ) (p : GridVertex) : ℝ :=
    if p.1 = m then g.toFun (euc1MeasEquiv.symm ((p.2 : ℝ) * (l / (m : ℝ)))) else 0
  let z₀ (m : ℕ) (p : GridVertex) : ℝ :=
    if 1 ≤ p.1 ∧ p.1 ≤ m - 1 then cη₀ m p else 0
  let zₗ (m : ℕ) (p : GridVertex) : ℝ :=
    if 1 ≤ p.1 ∧ p.1 ≤ m - 1 then cηₗ m p else 0
  -- Discrete lattice solutions u₀_m, uₗ_m (via extLatticeInv!)
  let u₀_m (m : ℕ) (p : GridVertex) : ℝ :=
    let h := l / (m : ℝ); let V := interiorNodes l O hO m; let d := 4 - E * h ^ 2
    ∑ q ∈ V, extLatticeInv V d p q * (if q.1 = 1 then f.toFun (euc1MeasEquiv.symm ((q.2 : ℝ) * h)) else 0)
  let uₗ_m (m : ℕ) (p : GridVertex) : ℝ :=
    let h := l / (m : ℝ); let V := interiorNodes l O hO m; let d := 4 - E * h ^ 2
    ∑ q ∈ V, extLatticeInv V d p q * (if q.1 = m - 1 then g.toFun (euc1MeasEquiv.symm ((q.2 : ℝ) * h)) else 0)
  let ũ₀ (m : ℕ) (p : GridVertex) : ℝ := if M_sep ≤ m then u₀_m m p - z₀ m p else 0
  let ũₗ (m : ℕ) (p : GridVertex) : ℝ := if M_sep ≤ m then uₗ_m m p - zₗ m p else 0
  -- Key properties for m ≥ M_sep:
  have hMsep_props : ∀ m, M_sep ≤ m →
      let h := l / (m : ℝ); let V := interiorNodes l O hO m; let d := 4 - E * h ^ 2
      IsUnit (latticeOp V d).det ∧
      (∀ p, p ∉ V → z₀ m p = 0) ∧ (∀ p, p ∉ V → zₗ m p = 0) ∧
      (∀ p, p ∉ B₀ m → w₀ m p = 0) ∧ (∀ p, p ∉ Bₗ m → wₗ m p = 0) ∧
      (∀ p, cη₀ m p = w₀ m p + z₀ m p) ∧ (∀ p, cηₗ m p = wₗ m p + zₗ m p) ∧
      (∀ p, cη₀ m p ≠ 0 → (p.1 : ℝ) * h < l / 3) ∧
      (∀ p, cηₗ m p ≠ 0 → 2 * l / 3 < (p.1 : ℝ) * h) := by
    intro m hm h V d
    have hm3 : 3 ≤ m := (show 3 ≤ 12 by omega).trans ((le_max_right _ 12).trans hm)
    have hh : 0 < h := by dsimp [h]; positivity
    have hh2 : 2 * h < r_min := hMsep_h m hm
    have hunit : IsUnit (latticeOp V d).det := by
      have hnorm := opNorm_gridAdjMatrix_le hm3 V (interiorNodes_bounds hl hm3 hO)
      have hgap := hMgap m ((le_max_left M_gap M_r).trans ((le_max_left _ 12).trans hm))
      exact (latticeOp_det_pos (hnorm.trans_lt hgap)).ne'.isUnit
    have hη0_t : ∀ p, cη₀ m p ≠ 0 → (p.1 : ℝ) * h < l / 3 := fun p hne => by
      dsimp [cη₀] at hne
      split_ifs at hne with h1
      · have hts : ((p.1 : ℝ) * h, euc1MeasEquiv.symm ((p.2 : ℝ) * h)) ∈ tsupport η₀ := subset_closure hne
        have := hη₀.2.2.2.2.2 _ hts
        simp only [sub_zero, abs_of_nonneg (by positivity : 0 ≤ (p.1 : ℝ) * h)] at this
        exact this
      · exact absurd rfl hne
    have hηl_t : ∀ p, cηₗ m p ≠ 0 → 2 * l / 3 < (p.1 : ℝ) * h := fun p hne => by
      dsimp [cηₗ] at hne
      split_ifs at hne with h1
      · have hts : ((p.1 : ℝ) * h, euc1MeasEquiv.symm ((p.2 : ℝ) * h)) ∈ tsupport ηₗ := subset_closure hne
        have := hηₗ.2.2.2.2.2 _ hts
        linarith [(abs_lt.mp this).1]
      · exact absurd rfl hne
    have hz0_V : ∀ p, p ∉ V → z₀ m p = 0 := fun p hp => by
      dsimp [z₀]; split_ifs with h1
      · by_contra hne
        have hts : ((p.1 : ℝ) * h, euc1MeasEquiv.symm ((p.2 : ℝ) * h)) ∈ tsupport η₀ := by
          dsimp [cη₀] at hne; rw [if_pos (by omega)] at hne; exact subset_closure hne
        have hstar_O : nodeStar h p ⊆ O := fun q hq =>
          hr₀_sub _ hts q (hq.1.trans_lt (by linarith [min_le_left r₀ rₗ, min_le_left (min r₀ rₗ) (l / 12)]))
            (by simpa [euc1MeasEquiv_symm_apply] using hq.2.1.trans_lt (by linarith [min_le_left r₀ rₗ, min_le_left (min r₀ rₗ) (l / 12)]))
        exact hp ((mem_interiorNodes hl hm3 hO p).mpr ⟨h1.1, h1.2, hstar_O⟩)
      · rfl
    have hzl_V : ∀ p, p ∉ V → zₗ m p = 0 := fun p hp => by
      dsimp [zₗ]; split_ifs with h1
      · by_contra hne
        have hts : ((p.1 : ℝ) * h, euc1MeasEquiv.symm ((p.2 : ℝ) * h)) ∈ tsupport ηₗ := by
          dsimp [cηₗ] at hne; rw [if_pos (by omega)] at hne; exact subset_closure hne
        have hstar_O : nodeStar h p ⊆ O := fun q hq =>
          hrₗ_sub _ hts q (hq.1.trans_lt (by linarith [min_le_right r₀ rₗ, min_le_left (min r₀ rₗ) (l / 12)]))
            (by simpa [euc1MeasEquiv_symm_apply] using hq.2.1.trans_lt (by linarith [min_le_right r₀ rₗ, min_le_left (min r₀ rₗ) (l / 12)]))
        exact hp ((mem_interiorNodes hl hm3 hO p).mpr ⟨h1.1, h1.2, hstar_O⟩)
      · rfl
    have hw0_B : ∀ p, p ∉ B₀ m → w₀ m p = 0 := fun p hp => by
      dsimp [w₀]; split_ifs with h1
      · by_contra hne
        have hη_ne : η₀ (0, euc1MeasEquiv.symm ((p.2 : ℝ) * h)) ≠ 0 := by rwa [hη₀.2.2.2.1]
        have hy_le : |(p.2 : ℝ) * h| ≤ R_y := by
          by_contra hgt; push Not at hgt; exact hη_ne (hRy0 _ (by simpa [euc1MeasEquiv_symm_apply] using hgt))
        rw [abs_mul, abs_of_pos hh] at hy_le
        have hp2_int : |p.2| ≤ J_y m := by
          have ha := (le_div_iff₀ hh).mpr hy_le
          have hb := Nat.le_ceil (R_y / h)
          have h1' : |(p.2 : ℝ)| ≤ (J_y m : ℝ) := by
            have hJeq : (J_y m : ℝ) = (Nat.ceil (R_y / h) : ℝ) + 2 := by dsimp [J_y, h]; push_cast; ring
            linarith
          exact_mod_cast (by simpa [Int.cast_abs] using h1' : (|p.2| : ℝ) ≤ (J_y m : ℝ))
        exact hp (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr (abs_le.mp hp2_int)⟩)
      · rfl
    have hwl_B : ∀ p, p ∉ Bₗ m → wₗ m p = 0 := fun p hp => by
      dsimp [wₗ]; split_ifs with h1
      · by_contra hne
        have hη_ne : ηₗ (l, euc1MeasEquiv.symm ((p.2 : ℝ) * h)) ≠ 0 := by rwa [hηₗ.2.2.2.1]
        have hy_le : |(p.2 : ℝ) * h| ≤ R_y := by
          by_contra hgt; push Not at hgt; exact hη_ne (hRyl _ (by simpa [euc1MeasEquiv_symm_apply] using hgt))
        rw [abs_mul, abs_of_pos hh] at hy_le
        have hp2_int : |p.2| ≤ J_y m := by
          have ha := (le_div_iff₀ hh).mpr hy_le
          have hb := Nat.le_ceil (R_y / h)
          have h1' : |(p.2 : ℝ)| ≤ (J_y m : ℝ) := by
            have hJeq : (J_y m : ℝ) = (Nat.ceil (R_y / h) : ℝ) + 2 := by dsimp [J_y, h]; push_cast; ring
            linarith
          exact_mod_cast (by simpa [Int.cast_abs] using h1' : (|p.2| : ℝ) ≤ (J_y m : ℝ))
        exact hp (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_Icc.mpr (abs_le.mp hp2_int)⟩)
      · rfl
    have hm_eq : (m : ℝ) * h = l := by dsimp [h]; field_simp [show (m : ℝ) ≠ 0 by positivity]
    have hdecomp0 : ∀ p, cη₀ m p = w₀ m p + z₀ m p := fun p => by
      dsimp [cη₀, w₀, z₀]
      by_cases hp0 : p.1 = 0
      · rw [if_pos (by omega), if_pos hp0, if_neg (by omega), add_zero, hp0]
        simp only [Nat.cast_zero, zero_mul, hη₀.2.2.2.1]
      · by_cases hpm : p.1 = m
        · rw [if_pos (by omega), if_neg hp0, if_neg (by omega), zero_add, hpm, hm_eq]
          have := hη₀.2.2.2.2.1 (euc1MeasEquiv.symm ((p.2 : ℝ) * h))
          simpa using this
        · by_cases hle : p.1 ≤ m
          · rw [if_pos hle, if_neg hp0, if_pos ⟨by omega, by omega⟩, zero_add]
          · rw [if_neg hle, if_neg hp0, if_neg (by omega), zero_add]
    have hdecompl : ∀ p, cηₗ m p = wₗ m p + zₗ m p := fun p => by
      dsimp [cηₗ, wₗ, zₗ]
      by_cases hpm : p.1 = m
      · rw [if_pos (by omega), if_pos hpm, if_neg (by omega), add_zero, hpm, hm_eq]
        exact hηₗ.2.2.2.1 _
      · by_cases hp0 : p.1 = 0
        · rw [if_pos (by omega), if_neg hpm, if_neg (by omega), zero_add, hp0]
          have := hηₗ.2.2.2.2.1 (euc1MeasEquiv.symm ((p.2 : ℝ) * h))
          simpa using this
        · by_cases hle : p.1 ≤ m
          · rw [if_pos hle, if_neg hpm, if_pos ⟨by omega, by omega⟩, zero_add]
          · rw [if_neg hle, if_neg hpm, if_neg (by omega), zero_add]
    exact ⟨hunit, hz0_V, hzl_V, hw0_B, hwl_B, hdecomp0, hdecompl, hη0_t, hηl_t⟩
  -- For m ≥ M_sep, verify the Galerkin equations for ũ₀, ũₗ AND the exact miracle identity:
  -- discPairing l E O hO m f g = p1Stiff h V (ũₗ m) (ũ₀ m) - E * p1MassVert h V (ũₗ m) (ũ₀ m)!
  have hgal_and_miracle : ∀ m, M_sep ≤ m →
      let h := l / (m : ℝ); let V := interiorNodes l O hO m
      (∀ v : GridVertex → ℝ, (∀ p, p ∉ V → v p = 0) →
        p1Stiff h V v (ũ₀ m) - E * p1MassVert h V v (ũ₀ m) =
          -(p1Stiff h (S₀ m) v (cη₀ m) - E * p1MassVert h (S₀ m) v (cη₀ m))) ∧
      (∀ v : GridVertex → ℝ, (∀ p, p ∉ V → v p = 0) →
        p1Stiff h V v (ũₗ m) - E * p1MassVert h V v (ũₗ m) =
          -(p1Stiff h (Sₗ m) v (cηₗ m) - E * p1MassVert h (Sₗ m) v (cηₗ m))) ∧
      discPairing l E O hO m f.toFun g.toFun =
        p1Stiff h V (ũₗ m) (ũ₀ m) - E * p1MassVert h V (ũₗ m) (ũ₀ m) := by
    intro m hm h V
    have hm3 : 3 ≤ m := (show 3 ≤ 12 by omega).trans ((le_max_right _ 12).trans hm)
    have hh : 0 < h := by dsimp [h]; positivity
    obtain ⟨hunit, hz0_V, hzl_V, hw0_B, hwl_B, hdec0, hdecl, hη0_t, hηl_t⟩ := hMsep_props m hm
    set d : ℝ := 4 - E * h ^ 2
    have hV1 : ∀ p ∈ V, 1 ≤ p.1 := fun p hp => (interiorNodes_bounds hl hm3 hO p hp).1
    have hu0_supp : ∀ p, p ∉ V → u₀_m m p = 0 := fun p hp => by
      dsimp [u₀_m]; exact Finset.sum_eq_zero fun q _ => by unfold extLatticeInv; rw [dif_neg hp, zero_mul]
    have hul_supp : ∀ p, p ∉ V → uₗ_m m p = 0 := fun p hp => by
      dsimp [uₗ_m]; exact Finset.sum_eq_zero fun q _ => by unfold extLatticeInv; rw [dif_neg hp, zero_mul]
    have hũ0_eq : ũ₀ m = fun p => u₀_m m p - z₀ m p := by ext p; dsimp [ũ₀]; rw [if_pos hm]
    have hũl_eq : ũₗ m = fun p => uₗ_m m p - zₗ m p := by ext p; dsimp [ũₗ]; rw [if_pos hm]
    have hũ0_supp : ∀ p, p ∉ V → ũ₀ m p = 0 := fun p hp => by rw [hũ0_eq]; simp [hu0_supp p hp, hz0_V p hp]
    have hũl_supp : ∀ p, p ∉ V → ũₗ m p = 0 := fun p hp => by rw [hũl_eq]; simp [hul_supp p hp, hzl_V p hp]
    let b₀ : V → ℝ := fun q => if q.1.1 = 1 then f.toFun (euc1MeasEquiv.symm ((q.1.2 : ℝ) * h)) else 0
    let bₗ : V → ℝ := fun q => if q.1.1 = m - 1 then g.toFun (euc1MeasEquiv.symm ((q.1.2 : ℝ) * h)) else 0
    have hu0_vec : (fun v : V => u₀_m m v.1) = (latticeOp V d)⁻¹ *ᵥ b₀ := by
      ext v; dsimp [u₀_m, Matrix.mulVec, dotProduct, b₀]
      rw [← Finset.sum_attach V]
      refine Finset.sum_congr rfl fun q _ => by
        unfold extLatticeInv; rw [dif_pos v.2, dif_pos q.2]
    have hul_vec : (fun v : V => uₗ_m m v.1) = (latticeOp V d)⁻¹ *ᵥ bₗ := by
      ext v; dsimp [uₗ_m, Matrix.mulVec, dotProduct, bₗ]
      rw [← Finset.sum_attach V]
      refine Finset.sum_congr rfl fun q _ => by
        unfold extLatticeInv; rw [dif_pos v.2, dif_pos q.2]
    have hMu0 : latticeOp V d *ᵥ (fun v : V => u₀_m m v.1) = b₀ := by
      rw [hu0_vec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
    have hMul : latticeOp V d *ᵥ (fun v : V => uₗ_m m v.1) = bₗ := by
      rw [hul_vec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
    have hu0_gal : ∀ v : GridVertex → ℝ, (∀ p, p ∉ V → v p = 0) →
        p1Stiff h V v (u₀_m m) - E * p1MassVert h V v (u₀_m m) =
          -(p1Stiff h (V ∪ B₀ m) v (w₀ m) - E * p1MassVert h (V ∪ B₀ m) v (w₀ m)) := by
      intro v hv
      rw [p1DiscForm_eq_latticeOp hh V hV1 v (u₀_m m) hv hu0_supp, hMu0,
        p1DiscForm_bdry_left hh hm3 (interiorNodes_bounds hl hm3 hO)
          (fun p hp => by have := (Finset.mem_Icc.mp (Finset.mem_product.mp hp).1); omega) v (w₀ m) hv hw0_B,
        neg_neg]
      unfold dotProduct; rw [← Finset.sum_attach V]
      refine Finset.sum_congr rfl fun p _ => by
        by_cases h1 : p.1.1 = 1 <;> simp [b₀, w₀, h1, h]
    have hul_gal : ∀ v : GridVertex → ℝ, (∀ p, p ∉ V → v p = 0) →
        p1Stiff h V v (uₗ_m m) - E * p1MassVert h V v (uₗ_m m) =
          -(p1Stiff h (V ∪ Bₗ m) v (wₗ m) - E * p1MassVert h (V ∪ Bₗ m) v (wₗ m)) := by
      intro v hv
      rw [p1DiscForm_eq_latticeOp hh V hV1 v (uₗ_m m) hv hul_supp, hMul,
        p1DiscForm_bdry_right hh hm3 (interiorNodes_bounds hl hm3 hO)
          (fun p hp => by have := (Finset.mem_Icc.mp (Finset.mem_product.mp hp).1); omega) v (wₗ m) hv hwl_B,
        neg_neg]
      unfold dotProduct; rw [← Finset.sum_attach V]
      refine Finset.sum_congr rfl fun p _ => by
        by_cases h1 : p.1.1 = m - 1 <;> simp [bₗ, wₗ, h1, h]
    -- Bilinearity helper for a_m(v, c₁ + c₂) on V ∪ B!
    have ha_add : ∀ (B : Finset GridVertex) (v a b : GridVertex → ℝ),
        (∀ p, p ∉ V → v p = 0) → (∀ p, p ∉ V ∪ B → a p = 0) → (∀ p, p ∉ V ∪ B → b p = 0) →
        (p1Stiff h (V ∪ B) v (fun p => a p + b p) - E * p1MassVert h (V ∪ B) v (fun p => a p + b p)) =
        (p1Stiff h (V ∪ B) v a - E * p1MassVert h (V ∪ B) v a) +
        (p1Stiff h (V ∪ B) v b - E * p1MassVert h (V ∪ B) v b) := by
      intro B v a b hv ha hb
      have hv' : ∀ p, p ∉ V ∪ B → v p = 0 := fun p hp => hv p fun h' => hp (Finset.mem_union_left _ h')
      have hab' : ∀ p, p ∉ V ∪ B → a p + b p = 0 := fun p hp => by rw [ha p hp, hb p hp, add_zero]
      rw [p1Stiff_eq_fivePoint hh (V ∪ B) v _ hv' hab',
        p1Stiff_eq_fivePoint hh (V ∪ B) v a hv' ha,
        p1Stiff_eq_fivePoint hh (V ∪ B) v b hv' hb]
      unfold p1MassVert
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => by split_ifs <;> ring
    have ha_V_eq : ∀ (B : Finset GridVertex) (v a : GridVertex → ℝ),
        (∀ p, p ∉ V → v p = 0) → (∀ p, p ∉ V → a p = 0) →
        p1Stiff h (V ∪ B) v a - E * p1MassVert h (V ∪ B) v a =
        p1Stiff h V v a - E * p1MassVert h V v a := by
      intro B v a hv ha
      have hv' : ∀ p, p ∉ V ∪ B → v p = 0 := fun p hp => hv p fun h' => hp (Finset.mem_union_left _ h')
      have ha' : ∀ p, p ∉ V ∪ B → a p = 0 := fun p hp => ha p fun h' => hp (Finset.mem_union_left _ h')
      rw [p1Stiff_eq_fivePoint hh (V ∪ B) v a hv' ha', p1Stiff_eq_fivePoint hh V v a hv ha]
      unfold p1MassVert
      congr 1
      · exact (Finset.sum_subset Finset.subset_union_left fun p _ hp => by rw [hv p hp, zero_mul]).symm
      · congr 2; exact (Finset.sum_subset Finset.subset_union_left fun p _ hp => by rw [hv p hp, zero_mul]).symm
    have hgal0 : ∀ v : GridVertex → ℝ, (∀ p, p ∉ V → v p = 0) →
        p1Stiff h V v (ũ₀ m) - E * p1MassVert h V v (ũ₀ m) =
          -(p1Stiff h (S₀ m) v (cη₀ m) - E * p1MassVert h (S₀ m) v (cη₀ m)) := by
      intro v hv
      have hS0 : S₀ m = V ∪ B₀ m := if_pos hm
      rw [hS0]
      have hdec : cη₀ m = fun p => w₀ m p + z₀ m p := funext hdec0
      have hũ_sub : p1Stiff h V v (ũ₀ m) - E * p1MassVert h V v (ũ₀ m) =
          (p1Stiff h V v (u₀_m m) - E * p1MassVert h V v (u₀_m m)) -
          (p1Stiff h V v (z₀ m) - E * p1MassVert h V v (z₀ m)) := by
        rw [p1DiscForm_eq_latticeOp hh V hV1 v (ũ₀ m) hv hũ0_supp,
          p1DiscForm_eq_latticeOp hh V hV1 v (u₀_m m) hv hu0_supp,
          p1DiscForm_eq_latticeOp hh V hV1 v (z₀ m) hv hz0_V]
        have hsub : (fun w : V => ũ₀ m w.1) = (fun w : V => u₀_m m w.1) - (fun w : V => z₀ m w.1) := by
          ext w; rw [hũ0_eq]; rfl
        rw [hsub, Matrix.mulVec_sub, dotProduct_sub]
      rw [hũ_sub, hdec, ha_add (B₀ m) v (w₀ m) (z₀ m) hv
        (fun p hp => hw0_B p fun h' => hp (Finset.mem_union_right _ h'))
        (fun p hp => hz0_V p fun h' => hp (Finset.mem_union_left _ h')),
        ha_V_eq (B₀ m) v (z₀ m) hv hz0_V, hu0_gal v hv]
      ring
    have hgall : ∀ v : GridVertex → ℝ, (∀ p, p ∉ V → v p = 0) →
        p1Stiff h V v (ũₗ m) - E * p1MassVert h V v (ũₗ m) =
          -(p1Stiff h (Sₗ m) v (cηₗ m) - E * p1MassVert h (Sₗ m) v (cηₗ m)) := by
      intro v hv
      have hSl : Sₗ m = V ∪ Bₗ m := if_pos hm
      rw [hSl]
      have hdec : cηₗ m = fun p => wₗ m p + zₗ m p := funext hdecl
      have hũ_sub : p1Stiff h V v (ũₗ m) - E * p1MassVert h V v (ũₗ m) =
          (p1Stiff h V v (uₗ_m m) - E * p1MassVert h V v (uₗ_m m)) -
          (p1Stiff h V v (zₗ m) - E * p1MassVert h V v (zₗ m)) := by
        rw [p1DiscForm_eq_latticeOp hh V hV1 v (ũₗ m) hv hũl_supp,
          p1DiscForm_eq_latticeOp hh V hV1 v (uₗ_m m) hv hul_supp,
          p1DiscForm_eq_latticeOp hh V hV1 v (zₗ m) hv hzl_V]
        have hsub : (fun w : V => ũₗ m w.1) = (fun w : V => uₗ_m m w.1) - (fun w : V => zₗ m w.1) := by
          ext w; rw [hũl_eq]; rfl
        rw [hsub, Matrix.mulVec_sub, dotProduct_sub]
      rw [hũ_sub, hdec, ha_add (Bₗ m) v (wₗ m) (zₗ m) hv
        (fun p hp => hwl_B p fun h' => hp (Finset.mem_union_right _ h'))
        (fun p hp => hzl_V p fun h' => hp (Finset.mem_union_left _ h')),
        ha_V_eq (Bₗ m) v (zₗ m) hv hzl_V, hul_gal v hv]
      ring
    refine ⟨hgal0, hgall, ?_⟩
    have hdisc_eq_a' : discPairing l E O hO m f.toFun g.toFun =
        dotProduct (fun v : V => uₗ_m m v.1) (latticeOp V d *ᵥ (fun v : V => u₀_m m v.1)) := by
      rw [hMu0]; unfold dotProduct discPairing; dsimp only [uₗ_m, b₀]
      calc ∑ p ∈ V, ∑ q ∈ V,
              (if p.1 = m - 1 then g.toFun (euc1MeasEquiv.symm ((p.2 : ℝ) * h)) else 0) *
              (if q.1 = 1 then f.toFun (euc1MeasEquiv.symm ((q.2 : ℝ) * h)) else 0) *
              extLatticeInv V d q p
          = ∑ q ∈ V, ∑ p ∈ V,
              extLatticeInv V d q p *
              (if p.1 = m - 1 then g.toFun (euc1MeasEquiv.symm ((p.2 : ℝ) * h)) else 0) *
              (if q.1 = 1 then f.toFun (euc1MeasEquiv.symm ((q.2 : ℝ) * h)) else 0) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => by ring
        _ = ∑ q ∈ V.attach, (∑ p ∈ V, extLatticeInv V d q.1 p *
              (if p.1 = m - 1 then g.toFun (euc1MeasEquiv.symm ((p.2 : ℝ) * h)) else 0)) *
              (if q.1.1 = 1 then f.toFun (euc1MeasEquiv.symm ((q.1.2 : ℝ) * h)) else 0) := by
            rw [← Finset.sum_attach V]
            refine Finset.sum_congr rfl fun q _ => (Finset.sum_mul _ _ _).symm
        _ = ∑ q : V, (∑ p ∈ V, extLatticeInv V d q.1 p *
              (if p.1 = m - 1 then g.toFun (euc1MeasEquiv.symm ((p.2 : ℝ) * h)) else 0)) *
              (if q.1.1 = 1 then f.toFun (euc1MeasEquiv.symm ((q.1.2 : ℝ) * h)) else 0) := rfl
    -- Disjoint support annihilations: a_m(zₗ, cη₀) = 0, a_m(z₀, cηₗ) = 0, a_m(zₗ, z₀) = 0!
    have hdisj : ∀ (a b : GridVertex → ℝ) (Sa Sb : Finset GridVertex),
        (∀ p, p ∉ Sa → a p = 0) → (∀ p, p ∉ Sb → b p = 0) →
        (∀ p, a p ≠ 0 → 2 * l / 3 < (p.1 : ℝ) * h) →
        (∀ p, b p ≠ 0 → (p.1 : ℝ) * h < l / 3) →
        p1Stiff h (Sa ∪ Sb) a b - E * p1MassVert h (Sa ∪ Sb) a b = 0 := by
      intro a b Sa Sb ha hb ha_t hb_t
      have ha' : ∀ p, p ∉ Sa ∪ Sb → a p = 0 := fun p hp => ha p fun h' => hp (Finset.mem_union_left _ h')
      have hb' : ∀ p, p ∉ Sa ∪ Sb → b p = 0 := fun p hp => hb p fun h' => hp (Finset.mem_union_right _ h')
      rw [p1Stiff_eq_fivePoint hh (Sa ∪ Sb) a b ha' hb', p1MassVert]
      have hsep : ∀ p q : GridVertex, a p ≠ 0 → b q ≠ 0 → |((p.1 : ℝ) - (q.1 : ℝ))| > 2 := fun p q hap hbq => by
        have h1 := ha_t p hap; have h2 := hb_t q hbq
        have hh2 : 2 * h < l / 12 := (hMsep_h m hm).trans_le (min_le_right _ _)
        have hdiff : l / 3 < ((p.1 : ℝ) - (q.1 : ℝ)) * h := by linarith
        have hgt : 2 < (p.1 : ℝ) - (q.1 : ℝ) := by nlinarith
        rw [abs_of_pos (by linarith)]; exact hgt
      have hst0 : ∑ p ∈ Sa ∪ Sb, a p * (4 * b p - b (p.1 + 1, p.2) -
            (if 1 ≤ p.1 then b (p.1 - 1, p.2) else 0) - b (p.1, p.2 + 1) - b (p.1, p.2 - 1)) = 0 :=
        Finset.sum_eq_zero fun p _ => by
          by_cases hap : a p = 0
          · rw [hap, zero_mul]
          · have hb0 : b p = 0 := by by_contra h0; have := hsep p p hap h0; simp at this; linarith
            have hb1 : b (p.1 + 1, p.2) = 0 := by
              by_contra h0; have := hsep p (p.1 + 1, p.2) hap h0; push_cast at this
              have : |((p.1 : ℝ) - ((p.1 : ℝ) + 1))| = 1 := by norm_num
              linarith
            have hb2 : (if 1 ≤ p.1 then b (p.1 - 1, p.2) else 0) = 0 := by
              split_ifs with h1
              · by_contra h0; have := hsep p (p.1 - 1, p.2) hap h0
                have hcast : ((p.1 - 1 : ℕ) : ℝ) = (p.1 : ℝ) - 1 := by simpa using Nat.cast_sub h1
                rw [hcast] at this; have : |((p.1 : ℝ) - ((p.1 : ℝ) - 1))| = 1 := by norm_num
                linarith
              · rfl
            have hb3 : b (p.1, p.2 + 1) = 0 := by by_contra h0; have := hsep p (p.1, p.2 + 1) hap h0; simp at this; linarith
            have hb4 : b (p.1, p.2 - 1) = 0 := by by_contra h0; have := hsep p (p.1, p.2 - 1) hap h0; simp at this; linarith
            rw [hb0, hb1, hb2, hb3, hb4]; ring
      have hm0 : ∑ p ∈ Sa ∪ Sb, a p * b p = 0 := Finset.sum_eq_zero fun p _ => by
        by_cases hap : a p = 0
        · rw [hap, zero_mul]
        · have hb0 : b p = 0 := by by_contra h0; have := hsep p p hap h0; simp at this; linarith
          rw [hb0, mul_zero]
      rw [hst0, hm0]; ring
    have hz0_t : ∀ p, z₀ m p ≠ 0 → (p.1 : ℝ) * h < l / 3 := fun p hp => by
      dsimp [z₀] at hp; split_ifs at hp
      · exact hη0_t p hp
      · exact absurd rfl hp
    have hzl_t : ∀ p, zₗ m p ≠ 0 → 2 * l / 3 < (p.1 : ℝ) * h := fun p hp => by
      dsimp [zₗ] at hp; split_ifs at hp
      · exact hηl_t p hp
      · exact absurd rfl hp
    have h0_zl_c0 : p1Stiff h (S₀ m) (zₗ m) (cη₀ m) - E * p1MassVert h (S₀ m) (zₗ m) (cη₀ m) = 0 := by
      have hS0 : S₀ m = V ∪ B₀ m := if_pos hm
      have hU : V ∪ (V ∪ B₀ m) = V ∪ B₀ m := by ext p; simp [or_left_comm, or_self]
      rw [hS0, ← hU]
      exact hdisj (zₗ m) (cη₀ m) V (V ∪ B₀ m) hzl_V
        (fun p hp => by rw [hdec0 p, hw0_B p fun h' => hp (Finset.mem_union_right _ h'), hz0_V p fun h' => hp (Finset.mem_union_left _ h'), add_zero])
        hzl_t hη0_t
    have h0_z0_cl : p1Stiff h (Sₗ m) (z₀ m) (cηₗ m) - E * p1MassVert h (Sₗ m) (z₀ m) (cηₗ m) = 0 := by
      -- Use symmetry of p1Stiff & p1MassVert!
      have hsymm : p1Stiff h (Sₗ m) (z₀ m) (cηₗ m) - E * p1MassVert h (Sₗ m) (z₀ m) (cηₗ m) =
          p1Stiff h (Sₗ m) (cηₗ m) (z₀ m) - E * p1MassVert h (Sₗ m) (cηₗ m) (z₀ m) := by
        unfold p1Stiff p1MassVert; congr 1
        · congr 1; ext q; ring
        · congr 2; refine Finset.sum_congr rfl fun p _ => mul_comm _ _
      rw [hsymm]
      have hSl : Sₗ m = V ∪ Bₗ m := if_pos hm
      have hU : (V ∪ Bₗ m) ∪ V = V ∪ Bₗ m := by ext p; simp [or_comm, or_left_comm, or_self]
      rw [hSl, ← hU]
      exact hdisj (cηₗ m) (z₀ m) (V ∪ Bₗ m) V
        (fun p hp => by rw [hdecl p, hwl_B p fun h' => hp (Finset.mem_union_right _ h'), hzl_V p fun h' => hp (Finset.mem_union_left _ h'), add_zero])
        hz0_V hηl_t hz0_t
    have h0_zl_z0 : p1Stiff h V (zₗ m) (z₀ m) - E * p1MassVert h V (zₗ m) (z₀ m) = 0 := by
      have hU : V ∪ V = V := Finset.union_self V
      rw [← hU]; exact hdisj (zₗ m) (z₀ m) V V hzl_V hz0_V hzl_t hz0_t
    have hsymm_V : ∀ a b : GridVertex → ℝ,
        p1Stiff h V a b - E * p1MassVert h V a b = p1Stiff h V b a - E * p1MassVert h V b a := fun a b => by
      unfold p1Stiff p1MassVert; congr 1
      · congr 1; ext q; ring
      · congr 2; refine Finset.sum_congr rfl fun p _ => mul_comm _ _
    have hzl_ũ0 : p1Stiff h V (zₗ m) (ũ₀ m) - E * p1MassVert h V (zₗ m) (ũ₀ m) = 0 := by
      rw [hgal0 (zₗ m) hzl_V, h0_zl_c0, neg_zero]
    have hũl_z0 : p1Stiff h V (ũₗ m) (z₀ m) - E * p1MassVert h V (ũₗ m) (z₀ m) = 0 := by
      rw [hsymm_V, hgall (z₀ m) hz0_V, h0_z0_cl, neg_zero]
    rw [hdisc_eq_a', ← p1DiscForm_eq_latticeOp hh V hV1 (uₗ_m m) (u₀_m m) hul_supp hu0_supp]
    rw [p1DiscForm_eq_latticeOp hh V hV1 (uₗ_m m) (u₀_m m) hul_supp hu0_supp,
      p1DiscForm_eq_latticeOp hh V hV1 (ũₗ m) (ũ₀ m) hũl_supp hũ0_supp]
    rw [p1DiscForm_eq_latticeOp hh V hV1 (zₗ m) (ũ₀ m) hzl_V hũ0_supp] at hzl_ũ0
    rw [p1DiscForm_eq_latticeOp hh V hV1 (ũₗ m) (z₀ m) hũl_supp hz0_V] at hũl_z0
    rw [p1DiscForm_eq_latticeOp hh V hV1 (zₗ m) (z₀ m) hzl_V hz0_V] at h0_zl_z0
    have hl_add : (fun v : V => uₗ_m m v.1) = (fun v : V => ũₗ m v.1) + (fun v : V => zₗ m v.1) := by
      ext v; dsimp [Pi.add_apply]; rw [hũl_eq]; ring
    have h0_add : (fun v : V => u₀_m m v.1) = (fun v : V => ũ₀ m v.1) + (fun v : V => z₀ m v.1) := by
      ext v; dsimp [Pi.add_apply]; rw [hũ0_eq]; ring
    rw [hl_add, h0_add, Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct,
      hzl_ũ0, hũl_z0, h0_zl_z0]
    ring
  -- Check support hypotheses for S₀, Sₗ and apply p1_discrete_corr_tendsto to BOTH ũ₀ and ũₗ!
  have hS0_sub : ∀ m, 3 ≤ m → interiorNodes l O hO m ⊆ S₀ m := fun m _ => by
    dsimp [S₀]; split_ifs <;> exact Finset.subset_union_left
  have hSl_sub : ∀ m, 3 ≤ m → interiorNodes l O hO m ⊆ Sₗ m := fun m _ => by
    dsimp [Sₗ]; split_ifs <;> exact Finset.subset_union_left
  have hS0_η : ∀ m, 3 ≤ m → ∀ p : GridVertex, p.1 ≤ m →
      η₀ ((p.1 : ℝ) * (l / (m : ℝ)), euc1MeasEquiv.symm ((p.2 : ℝ) * (l / (m : ℝ)))) ≠ 0 → p ∈ S₀ m := by
    intro m hm p hp1 hne
    set h := l / (m : ℝ); have hh : 0 < h := by dsimp [h]; positivity
    dsimp [S₀]; split_ifs with hM
    · obtain ⟨_, hz0_V, _, hw0_B, _, hdec0, _, _, _⟩ := hMsep_props m hM
      have hc_ne : cη₀ m p ≠ 0 := by dsimp [cη₀]; rwa [if_pos hp1]
      by_cases hpV : p ∈ interiorNodes l O hO m
      · exact Finset.mem_union_left _ hpV
      · refine Finset.mem_union_right _ ?_
        by_contra hpB
        exact hc_ne (by rw [hdec0 p, hw0_B p hpB, hz0_V p hpV, add_zero])
    · refine Finset.mem_union_right _ ?_
      have hy_le : |(p.2 : ℝ) * h| ≤ R_y := by
        by_contra hgt; push Not at hgt; exact hne (hRy0 _ (by simpa [euc1MeasEquiv_symm_apply] using hgt))
      rw [abs_mul, abs_of_pos hh] at hy_le
      have hp2_int : |p.2| ≤ J_y m := by
        have ha := (le_div_iff₀ hh).mpr hy_le
        have hb := Nat.le_ceil (R_y / h)
        have h1' : |(p.2 : ℝ)| ≤ (J_y m : ℝ) := by
          have hJeq : (J_y m : ℝ) = (Nat.ceil (R_y / h) : ℝ) + 2 := by dsimp [J_y, h]; push_cast; ring
          linarith
        exact_mod_cast (by simpa [Int.cast_abs] using h1' : (|p.2| : ℝ) ≤ (J_y m : ℝ))
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hp1⟩, Finset.mem_Icc.mpr (abs_le.mp hp2_int)⟩
  have hSl_η : ∀ m, 3 ≤ m → ∀ p : GridVertex, p.1 ≤ m →
      ηₗ ((p.1 : ℝ) * (l / (m : ℝ)), euc1MeasEquiv.symm ((p.2 : ℝ) * (l / (m : ℝ)))) ≠ 0 → p ∈ Sₗ m := by
    intro m hm p hp1 hne
    set h := l / (m : ℝ); have hh : 0 < h := by dsimp [h]; positivity
    dsimp [Sₗ]; split_ifs with hM
    · obtain ⟨_, _, hzl_V, _, hwl_B, _, hdecl, _, _⟩ := hMsep_props m hM
      have hc_ne : cηₗ m p ≠ 0 := by dsimp [cηₗ]; rwa [if_pos hp1]
      by_cases hpV : p ∈ interiorNodes l O hO m
      · exact Finset.mem_union_left _ hpV
      · refine Finset.mem_union_right _ ?_
        by_contra hpB
        exact hc_ne (by rw [hdecl p, hwl_B p hpB, hzl_V p hpV, add_zero])
    · refine Finset.mem_union_right _ ?_
      have hy_le : |(p.2 : ℝ) * h| ≤ R_y := by
        by_contra hgt; push Not at hgt; exact hne (hRyl _ (by simpa [euc1MeasEquiv_symm_apply] using hgt))
      rw [abs_mul, abs_of_pos hh] at hy_le
      have hp2_int : |p.2| ≤ J_y m := by
        have ha := (le_div_iff₀ hh).mpr hy_le
        have hb := Nat.le_ceil (R_y / h)
        have h1' : |(p.2 : ℝ)| ≤ (J_y m : ℝ) := by
          have hJeq : (J_y m : ℝ) = (Nat.ceil (R_y / h) : ℝ) + 2 := by dsimp [J_y, h]; push_cast; ring
          linarith
        exact_mod_cast (by simpa [Int.cast_abs] using h1' : (|p.2| : ℝ) ≤ (J_y m : ℝ))
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hp1⟩, Finset.mem_Icc.mpr (abs_le.mp hp2_int)⟩
  -- For m < M_sep, hũ_eq only needs to hold for all m ≥ M_sep — wait: p1_discrete_corr_tendsto asks ∀ m, 3 ≤ m!
  -- Actually, notice p1_discrete_corr_tendsto only uses hũ_eq for m ≥ M_sep if we shift, OR even simpler:
  -- let's just define ũ₀_ok and ũₗ_ok that equal ũ₀ / ũₗ for m ≥ M_sep and satisfy the exact linear system for all m ≥ 3?
  -- Wait: for m < M_sep, latticeOp might not be invertible! So let's just check: in p1_discrete_corr_tendsto,
  -- we ONLY used hũ_eq for m ≥ M₁! Let's check if we need a separate hypothesis `M_init` in `p1_discrete_corr_tendsto` — YES!
  -- Wait: we already wrote `p1_discrete_corr_tendsto` with `∀ m, 3 ≤ m`, so we can easily add `{M_init : ℕ} (hM_init : 3 ≤ M_init)` to `p1_discrete_corr_tendsto` (2-line change)!
  -- Even cleaner right here: let's add `M_init` to `p1_discrete_corr_tendsto` in the next edit? Wait, we're in the same edit!
  -- Let's check: we can pass `M_sep` if we put `{M_init : ℕ} (hM_init : 3 ≤ M_init)` right above in `p1_discrete_corr_tendsto`!
  -- Let's finish `tendsto_discPairing_endPairing` assuming `p1_discrete_corr_tendsto` takes `(hM_init : 3 ≤ M_init)`!
  have hlim0 : Tendsto (fun m : ℕ => if hm : 3 ≤ m then ‖p1Embed hl hm hO (ũ₀ m) - u₀‖ else 0) atTop (𝓝 0) :=
    p1_discrete_corr_tendsto hl hE hO hη₀.1 hη₀.2.1 hη₀.2.2.1 hu₀ S₀ hS0_sub hS0_η
      (M_init := M_sep) (by dsimp [M_sep]; omega) ũ₀
      (fun m hm p hp => by
        dsimp [ũ₀]; rw [if_pos hm]
        have h1 : u₀_m m p = 0 := Finset.sum_eq_zero fun q _ => by simp [extLatticeInv, hp]
        rw [h1, (hMsep_props m hm).2.1 p hp, sub_self])
      (fun m hm => (hgal_and_miracle m hm).1)
  have hliml : Tendsto (fun m : ℕ => if hm : 3 ≤ m then ‖p1Embed hl hm hO (ũₗ m) - uₗ‖ else 0) atTop (𝓝 0) :=
    p1_discrete_corr_tendsto hl hE hO hηₗ.1 hηₗ.2.1 hηₗ.2.2.1 huₗ Sₗ hSl_sub hSl_η
      (M_init := M_sep) (by dsimp [M_sep]; omega) ũₗ
      (fun m hm p hp => by
        dsimp [ũₗ]; rw [if_pos hm]
        have h1 : uₗ_m m p = 0 := Finset.sum_eq_zero fun q _ => by simp [extLatticeInv, hp]
        rw [h1, (hMsep_props m hm).2.2.1 p hp, sub_self])
      (fun m hm => (hgal_and_miracle m hm).2.1)
  -- Finally, pass to the limit in discPairing = a_m(ũₗ, ũ₀) = energyForm (p1Embed ũₗ) (p1Embed ũ₀) + O(|E| h²)!
  let U0 (m : ℕ) : H10Space 1 l O := if hm : 3 ≤ m then p1Embed hl hm hO (ũ₀ m) else 0
  let Ul (m : ℕ) : H10Space 1 l O := if hm : 3 ≤ m then p1Embed hl hm hO (ũₗ m) else 0
  have hU0_lim : Tendsto U0 atTop (𝓝 u₀) := by
    rw [Metric.tendsto_atTop] at hlim0 ⊢
    intro ε hε; obtain ⟨N, hN⟩ := hlim0 ε hε
    refine ⟨max N 3, fun m hm => ?_⟩
    have hm3 : 3 ≤ m := (le_max_right N 3).trans hm
    have h1 := hN m ((le_max_left N 3).trans hm)
    rw [dif_pos hm3, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h1
    rw [dist_eq_norm]; dsimp [U0]; rwa [dif_pos hm3]
  have hUl_lim : Tendsto Ul atTop (𝓝 uₗ) := by
    rw [Metric.tendsto_atTop] at hliml ⊢
    intro ε hε; obtain ⟨N, hN⟩ := hliml ε hε
    refine ⟨max N 3, fun m hm => ?_⟩
    have hm3 : 3 ≤ m := (le_max_right N 3).trans hm
    have h1 := hN m ((le_max_left N 3).trans hm)
    rw [dif_pos hm3, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h1
    rw [dist_eq_norm]; dsimp [Ul]; rwa [dif_pos hm3]
  have hQ_lim : Tendsto (fun m => energyForm 1 E l O (Ul m) (U0 m)) atTop (𝓝 (energyForm 1 E l O uₗ u₀)) :=
    (energyForm 1 E l O).continuous₂.continuousAt.tendsto.comp (hUl_lim.prodMk_nhds hU0_lim)
  have hdiff_lim : Tendsto (fun m : ℕ => discPairing l E O hO m f.toFun g.toFun - energyForm 1 E l O (Ul m) (U0 m))
      atTop (𝓝 0) := by
    have hnorm_lim : Tendsto (fun m : ℕ => |E| * (l / (m : ℝ)) ^ 2 * ‖Ul m‖ * ‖U0 m‖) atTop (𝓝 0) := by
      have hh_lim : Tendsto (fun m : ℕ => l / (m : ℝ)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop |>.const_mul l
      simpa using ((((hh_lim.pow 2).const_mul |E|).mul hUl_lim.norm).mul hU0_lim.norm)
    refine squeeze_zero_norm' ?_ hnorm_lim
    filter_upwards [eventually_ge_atTop M_sep] with m hm
    have hm3 : 3 ≤ m := (show 3 ≤ 12 by omega).trans ((le_max_right _ 12).trans hm)
    set h := l / (m : ℝ); have hh : 0 < h := by dsimp [h]; positivity
    set V := interiorNodes l O hO m
    rw [(hgal_and_miracle m hm).2.2]
    dsimp only [Ul, U0]; rw [dif_pos hm3, dif_pos hm3, energyForm_p1Embed hl hm3 hO (ũₗ m) (ũ₀ m)]
    change |(p1Stiff h V (ũₗ m) (ũ₀ m) - E * p1MassVert h V (ũₗ m) (ũ₀ m)) -
        (p1Stiff h V (ũₗ m) (ũ₀ m) - E * p1MassEx h V (ũₗ m) (ũ₀ m))| ≤ _
    rw [show (p1Stiff h V (ũₗ m) (ũ₀ m) - E * p1MassVert h V (ũₗ m) (ũ₀ m)) -
        (p1Stiff h V (ũₗ m) (ũ₀ m) - E * p1MassEx h V (ũₗ m) (ũ₀ m)) =
        -(E * (p1MassVert h V (ũₗ m) (ũ₀ m) - p1MassEx h V (ũₗ m) (ũ₀ m))) by ring,
      abs_neg, abs_mul]
    have hũ0_s : ∀ p, p ∉ V → ũ₀ m p = 0 := fun p hp => by
      dsimp only [ũ₀]; rw [if_pos hm]
      have hu0 : u₀_m m p = 0 := by dsimp [u₀_m]; exact Finset.sum_eq_zero fun q _ => by unfold extLatticeInv; rw [dif_neg hp, zero_mul]
      rw [hu0, (hMsep_props m hm).2.1 p hp, sub_self]
    have hũl_s : ∀ p, p ∉ V → ũₗ m p = 0 := fun p hp => by
      dsimp only [ũₗ]; rw [if_pos hm]
      have hul : uₗ_m m p = 0 := by dsimp [uₗ_m]; exact Finset.sum_eq_zero fun q _ => by unfold extLatticeInv; rw [dif_neg hp, zero_mul]
      rw [hul, (hMsep_props m hm).2.2.1 p hp, sub_self]
    have hq := abs_p1MassVert_sub_p1MassEx_le hh V (ũₗ m) (ũ₀ m) hũl_s hũ0_s
    have hs1 : Real.sqrt (p1Stiff h V (ũₗ m) (ũₗ m)) ≤ ‖p1Embed hl hm3 hO (ũₗ m)‖ := by
      have hle : p1Stiff h V (ũₗ m) (ũₗ m) ≤ ‖p1Embed hl hm3 hO (ũₗ m)‖ ^ 2 := by
        rw [norm_sq_p1Embed hl hm3 hO (ũₗ m)]; unfold p1Stiff
        simp_rw [← sq]; exact le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)
      exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (norm_nonneg _))
    have hs2 : Real.sqrt (p1Stiff h V (ũ₀ m) (ũ₀ m)) ≤ ‖p1Embed hl hm3 hO (ũ₀ m)‖ := by
      have hle : p1Stiff h V (ũ₀ m) (ũ₀ m) ≤ ‖p1Embed hl hm3 hO (ũ₀ m)‖ ^ 2 := by
        rw [norm_sq_p1Embed hl hm3 hO (ũ₀ m)]; unfold p1Stiff
        simp_rw [← sq]; exact le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)
      exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (norm_nonneg _))
    calc |E| * |p1MassVert h V (ũₗ m) (ũ₀ m) - p1MassEx h V (ũₗ m) (ũ₀ m)|
        ≤ |E| * (h ^ 2 * Real.sqrt (p1Stiff h V (ũₗ m) (ũₗ m)) * Real.sqrt (p1Stiff h V (ũ₀ m) (ũ₀ m))) :=
          mul_le_mul_of_nonneg_left hq (abs_nonneg _)
      _ ≤ |E| * (h ^ 2 * ‖p1Embed hl hm3 hO (ũₗ m)‖ * ‖p1Embed hl hm3 hO (ũ₀ m)‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hs1 (sq_nonneg h))
            hs2 (Real.sqrt_nonneg _) (by positivity)) (abs_nonneg _)
      _ = |E| * h ^ 2 * ‖p1Embed hl hm3 hO (ũₗ m)‖ * ‖p1Embed hl hm3 hO (ũ₀ m)‖ := by ring
  simpa using hdiff_lim.add hQ_lim

/-! ## Section 3. Ordered Continuum Minors: Positivity, Domain/Energy Monotonicity, Log-Convexity, and Free-Slab Comparison -/

/-- Finite weighted Hölder inequality for log-convexity of positive sums:
`∑ w_i a_i^{1-θ} b_i^θ ≤ (∑ w_i a_i)^{1-θ} (∑ w_i b_i)^θ` for `0 < θ < 1` and `w_i, a_i, b_i ≥ 0`. -/
private lemma finset_holder_logConvex {ι : Type*} (s : Finset ι) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (w a b : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i) :
    ∑ i ∈ s, w i * (a i) ^ (1 - θ) * (b i) ^ θ ≤
      (∑ i ∈ s, w i * a i) ^ (1 - θ) * (∑ i ∈ s, w i * b i) ^ θ := by
  set p : ℝ := (1 - θ)⁻¹
  set q : ℝ := θ⁻¹
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨?_, ?_⟩
    · dsimp [p]; rw [one_lt_inv₀ (by linarith)]; linarith
    · dsimp [p, q]; rw [inv_inv, inv_inv]; ring
  let f : ι → ℝ := fun i => (w i * a i) ^ (1 - θ)
  let g : ι → ℝ := fun i => (w i * b i) ^ θ
  have h1 := Real.inner_le_Lp_mul_Lq s f g hpq
  have hLHS : ∑ i ∈ s, w i * (a i) ^ (1 - θ) * (b i) ^ θ = ∑ i ∈ s, f i * g i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    dsimp only [f, g]
    rw [Real.mul_rpow (hw i hi) (ha i hi), Real.mul_rpow (hw i hi) (hb i hi)]
    have hw_pow : (w i) ^ (1 - θ) * (w i) ^ θ = w i := by
      by_cases hw0 : w i = 0
      · rw [hw0, Real.zero_rpow (by linarith), zero_mul]
      · rw [← Real.rpow_add (lt_of_le_of_ne (hw i hi) (Ne.symm hw0)), sub_add_cancel, Real.rpow_one]
    calc w i * (a i) ^ (1 - θ) * (b i) ^ θ
        = ((w i) ^ (1 - θ) * (w i) ^ θ) * (a i) ^ (1 - θ) * (b i) ^ θ := by rw [hw_pow]
      _ = (w i) ^ (1 - θ) * (a i) ^ (1 - θ) * ((w i) ^ θ * (b i) ^ θ) := by ring
  have hfp : ∑ i ∈ s, |f i| ^ p = ∑ i ∈ s, w i * a i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    dsimp only [f, p]
    rw [abs_of_nonneg (Real.rpow_nonneg (mul_nonneg (hw i hi) (ha i hi)) _),
      ← Real.rpow_mul (mul_nonneg (hw i hi) (ha i hi)), mul_inv_cancel₀ (by linarith), Real.rpow_one]
  have hgq : ∑ i ∈ s, |g i| ^ q = ∑ i ∈ s, w i * b i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    dsimp only [g, q]
    rw [abs_of_nonneg (Real.rpow_nonneg (mul_nonneg (hw i hi) (hb i hi)) _),
      ← Real.rpow_mul (mul_nonneg (hw i hi) (hb i hi)), mul_inv_cancel₀ hθ0.ne', Real.rpow_one]
  rw [hLHS]
  calc ∑ i ∈ s, f i * g i ≤ (∑ i ∈ s, |f i| ^ p) ^ (1 / p) * (∑ i ∈ s, |g i| ^ q) ^ (1 / q) := h1
    _ = (∑ i ∈ s, w i * a i) ^ (1 - θ) * (∑ i ∈ s, w i * b i) ^ θ := by
        rw [hfp, hgq]; dsimp [p, q]; rw [one_div, one_div, inv_inv, inv_inv]

/-- Bilinear multilinearity expansion of `Matrix.det` for a matrix of double sums
`A_{r, s} = ∑_{k ∈ K_g r} ∑_{j ∈ K_f s} g_w r k * f_w s j * K j k`. -/
private lemma det_bilinear_sum {n : ℕ} (K_g K_f : Fin n → Finset ℤ)
    (g_w f_w : Fin n → ℤ → ℝ) (K : ℤ → ℤ → ℝ) :
    (Matrix.of fun r s : Fin n =>
        ∑ k ∈ K_g r, ∑ j ∈ K_f s, g_w r k * f_w s j * K j k).det =
      ∑ α ∈ Fintype.piFinset K_g, ∑ β ∈ Fintype.piFinset K_f,
        (∏ r : Fin n, g_w r (α r)) * (∏ s : Fin n, f_w s (β s)) *
        (Matrix.of fun i j : Fin n => K (β i) (α j)).det := by
  have htr : ∀ (α β : Fin n → ℤ),
      (Matrix.of fun i j : Fin n => K (β i) (α j)).det =
      (Matrix.of fun j i : Fin n => K (β i) (α j)).det := fun α β => by
    rw [← Matrix.det_transpose]; rfl
  simp_rw [htr, Matrix.det_apply]
  simp only [Matrix.of_apply]
  have hrow : ∀ σ : Equiv.Perm (Fin n),
      (∏ s : Fin n, ∑ k ∈ K_g (σ s), ∑ j ∈ K_f s, g_w (σ s) k * f_w s j * K j k) =
      ∑ α ∈ Fintype.piFinset K_g, ∑ β ∈ Fintype.piFinset K_f,
        (∏ r : Fin n, g_w r (α r)) * (∏ s : Fin n, f_w s (β s)) * ∏ s : Fin n, K (β s) (α (σ s)) := by
    intro σ
    rw [Finset.prod_univ_sum (t := fun s => K_g (σ s))]
    have hbij : (∑ γ ∈ Fintype.piFinset (fun s => K_g (σ s)),
          ∏ s : Fin n, ∑ j ∈ K_f s, g_w (σ s) (γ s) * f_w s j * K j (γ s)) =
        ∑ α ∈ Fintype.piFinset K_g,
          ∏ s : Fin n, ∑ j ∈ K_f s, g_w (σ s) (α (σ s)) * f_w s j * K j (α (σ s)) := by
      symm
      refine Finset.sum_bij (fun α _ s => α (σ s)) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro α hα
        rw [Fintype.mem_piFinset] at hα ⊢
        intro s; exact hα (σ s)
      · intro α₁ _ α₂ _ h
        funext r
        have := congr_fun h (σ.symm r)
        simpa using this
      · intro γ hγ
        refine ⟨fun r => γ (σ.symm r), ?_, ?_⟩
        · rw [Fintype.mem_piFinset] at hγ ⊢
          intro r; simpa using hγ (σ.symm r)
        · funext s; simp
    rw [hbij]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.prod_univ_sum (t := K_f)]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp_rw [Finset.prod_mul_distrib]
    rw [Equiv.prod_comp σ (fun r => g_w r (α r))]
  simp only [Units.smul_def, zsmul_eq_mul]
  calc ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ s : Fin n, ∑ k ∈ K_g (σ s), ∑ j ∈ K_f s, g_w (σ s) k * f_w s j * K j k
      = ∑ σ : Equiv.Perm (Fin n), ∑ α ∈ Fintype.piFinset K_g, ∑ β ∈ Fintype.piFinset K_f,
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            ((∏ r : Fin n, g_w r (α r)) * (∏ s : Fin n, f_w s (β s)) * ∏ s : Fin n, K (β s) (α (σ s))) := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [hrow σ, Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => Finset.mul_sum _ _ _
    _ = ∑ α ∈ Fintype.piFinset K_g, ∑ σ : Equiv.Perm (Fin n), ∑ β ∈ Fintype.piFinset K_f,
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            ((∏ r : Fin n, g_w r (α r)) * (∏ s : Fin n, f_w s (β s)) * ∏ s : Fin n, K (β s) (α (σ s))) :=
        Finset.sum_comm
    _ = ∑ α ∈ Fintype.piFinset K_g, ∑ β ∈ Fintype.piFinset K_f, ∑ σ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            ((∏ r : Fin n, g_w r (α r)) * (∏ s : Fin n, f_w s (β s)) * ∏ s : Fin n, K (β s) (α (σ s))) :=
        Finset.sum_congr rfl fun α _ => Finset.sum_comm
    _ = ∑ α ∈ Fintype.piFinset K_g, ∑ β ∈ Fintype.piFinset K_f,
          (∏ r : Fin n, g_w r (α r)) * (∏ s : Fin n, f_w s (β s)) *
          ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ s : Fin n, K (β s) (α (σ s)) := by
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => by ring

/-- Predicate: a finite family of `TestFnPlane 1 S` functions is nonnegative and strictly
left-to-right ordered (`r < s → sup(supp f_r) < inf(supp f_s)`). -/
def IsOrderedNonneg {n : ℕ} {S : Set (Euc 1)} (f : Fin n → TestFnPlane 1 S) : Prop :=
  (∀ r y, 0 ≤ (f r).toFun y) ∧
  (∀ r s : Fin n, r < s → ∀ y₁ ∈ tsupport (f r).toFun, ∀ y₂ ∈ tsupport (f s).toFun, y₁ 0 < y₂ 0)

/-- **Ordered Continuum Minors Theorem**: for `0 < l`, `E₀, E₁ < π² / l²`, bounded open slabs `O ⊆ O'`,
and strictly left-to-right ordered nonnegative test families `f` on `S_0(O)` and `g` on `S_l(O)`,
the `n × n` transmission minor `det(B_O(g_r, f_s))` is:
1. nonnegative,
2. nondecreasing under domain enlargement `O ⊆ O'`,
3. nondecreasing in `E < π² / l²`,
4. log-convex in `E < π² / l²`. -/
theorem ordered_minor_mono_and_logConvex {n : ℕ} {l E₀ E₁ : ℝ} (hl : 0 < l)
    (hE₀ : E₀ < Real.pi ^ 2 / l ^ 2) (hE₁ : E₁ < Real.pi ^ 2 / l ^ 2)
    {O O' : Set (SlabPoint 1)} (hO : IsBoundedOpenSlab 1 l O) (hO' : IsBoundedOpenSlab 1 l O')
    (hOO' : O ⊆ O')
    (f : Fin n → TestFnPlane 1 (sectionAt O 0))
    (g : Fin n → TestFnPlane 1 (sectionAt O l))
    (hf : IsOrderedNonneg f) (hg : IsOrderedNonneg g) :
    let f' : Fin n → TestFnPlane 1 (sectionAt O' 0) := fun s =>
      ⟨(f s).toFun, (f s).contDiff, (f s).hasCompactSupport,
        (f s).tsupport_subset.trans fun y hy => hOO' hy⟩
    let g' : Fin n → TestFnPlane 1 (sectionAt O' l) := fun r =>
      ⟨(g r).toFun, (g r).contDiff, (g r).hasCompactSupport,
        (g r).tsupport_subset.trans fun y hy => hOO' hy⟩
    let mO (E : ℝ) (hE : E < Real.pi ^ 2 / l ^ 2) : ℝ :=
      (Matrix.of fun r s : Fin n => endPairing hl hE hO.1 (f s) (g r)).det
    let mO' (E : ℝ) (hE : E < Real.pi ^ 2 / l ^ 2) : ℝ :=
      (Matrix.of fun r s : Fin n => endPairing hl hE hO'.1 (f' s) (g' r)).det
    0 ≤ mO E₀ hE₀ ∧
    mO E₀ hE₀ ≤ mO' E₀ hE₀ ∧
    (E₀ ≤ E₁ → mO E₀ hE₀ ≤ mO E₁ hE₁) ∧
    (∀ θ : ℝ, ∀ hθ0 : 0 < θ, ∀ hθ1 : θ < 1,
      mO ((1 - θ) * E₀ + θ * E₁) (by nlinarith) ≤
        (mO E₀ hE₀) ^ (1 - θ) * (mO E₁ hE₁) ^ θ) := by
  intro f' g' mO mO'
  -- Bound the supports of all f s and g r inside [-R_fg, R_fg]
  obtain ⟨R_fg, hRfg_pos, hRfg_f, hRfg_g⟩ : ∃ R > 0,
      (∀ s : Fin n, ∀ y : Euc 1, |y 0| > R → (f s).toFun y = 0) ∧
      (∀ r : Fin n, ∀ y : Euc 1, |y 0| > R → (g r).toFun y = 0) := by
    choose Cf hCf using fun s : Fin n => (Metric.isBounded_iff_subset_closedBall (0 : Euc 1)).mp (f s).hasCompactSupport.isBounded
    choose Cg hCg using fun r : Fin n => (Metric.isBounded_iff_subset_closedBall (0 : Euc 1)).mp (g r).hasCompactSupport.isBounded
    set R : ℝ := (∑ s : Fin n, max (Cf s) 0) + (∑ r : Fin n, max (Cg r) 0) + 1
    have hsumf_nn : 0 ≤ ∑ s : Fin n, max (Cf s) 0 := Finset.sum_nonneg fun s _ => le_max_right _ _
    have hsumg_nn : 0 ≤ ∑ r : Fin n, max (Cg r) 0 := Finset.sum_nonneg fun r _ => le_max_right _ _
    refine ⟨R, by linarith, fun s y hy => ?_, fun r y hy => ?_⟩
    · by_contra hne
      have hmem := hCf s (subset_closure hne)
      rw [Metric.mem_closedBall, dist_zero_right, norm_euc1] at hmem
      have hle : Cf s ≤ ∑ s' : Fin n, max (Cf s') 0 :=
        (le_max_left _ _).trans (Finset.single_le_sum (f := fun s' : Fin n => max (Cf s') 0)
          (fun s' _ => le_max_right _ _) (Finset.mem_univ s))
      linarith
    · by_contra hne
      have hmem := hCg r (subset_closure hne)
      rw [Metric.mem_closedBall, dist_zero_right, norm_euc1] at hmem
      have hle : Cg r ≤ ∑ r' : Fin n, max (Cg r') 0 :=
        (le_max_left _ _).trans (Finset.single_le_sum (f := fun r' : Fin n => max (Cg r') 0)
          (fun r' _ => le_max_right _ _) (Finset.mem_univ r))
      linarith
  -- Helper: discrete minor converges to continuum minor as m → ∞!
  have hlim_minor : ∀ {E : ℝ} (hE : E < Real.pi ^ 2 / l ^ 2)
      {W : Set (SlabPoint 1)} (hW : IsBoundedOpenSlab 1 l W)
      (F : Fin n → TestFnPlane 1 (sectionAt W 0))
      (G : Fin n → TestFnPlane 1 (sectionAt W l)),
      Tendsto (fun m : ℕ => (Matrix.of fun r s : Fin n =>
          discPairing l E W hW m (F s).toFun (G r).toFun).det)
        atTop (𝓝 ((Matrix.of fun r s : Fin n => endPairing hl hE hW.1 (F s) (G r)).det)) := by
    intro E hE W hW F G
    have hent : ∀ r s : Fin n, Tendsto (fun m : ℕ => discPairing l E W hW m (F s).toFun (G r).toFun)
        atTop (𝓝 (endPairing hl hE hW.1 (F s) (G r))) := fun r s =>
      tendsto_discPairing_endPairing hl hE hW (F s) (G r)
    have hmat : Tendsto (fun m : ℕ => Matrix.of fun r s : Fin n => discPairing l E W hW m (F s).toFun (G r).toFun)
        atTop (𝓝 (Matrix.of fun r s : Fin n => endPairing hl hE hW.1 (F s) (G r))) :=
      tendsto_pi_nhds.mpr fun r => tendsto_pi_nhds.mpr fun s => hent r s
    exact (continuous_id.matrix_det).continuousAt.tendsto.comp hmat
  -- For any m ≥ 3 with 2 + 2 cos(π/m) < min(d₀, d₁), prove ALL FOUR inequalities at discrete level m!
  have hdisc_ineq : ∀ (m : ℕ) (hm : 3 ≤ m),
      let h := l / (m : ℝ)
      let d₀ := 4 - E₀ * h ^ 2
      let d₁ := 4 - E₁ * h ^ 2
      2 + 2 * Real.cos (Real.pi / (m : ℝ)) < d₀ →
      2 + 2 * Real.cos (Real.pi / (m : ℝ)) < d₁ →
      let Dm (W : Set (SlabPoint 1)) (hW : IsBoundedOpenSlab 1 l W) (E : ℝ) : ℝ :=
        (Matrix.of fun r s : Fin n => discPairing l E W hW m (f s).toFun (g r).toFun).det
      0 ≤ Dm O hO E₀ ∧
      Dm O hO E₀ ≤ Dm O' hO' E₀ ∧
      (E₀ ≤ E₁ → Dm O hO E₀ ≤ Dm O hO E₁) ∧
      (∀ θ : ℝ, 0 < θ → θ < 1 →
        Dm O hO ((1 - θ) * E₀ + θ * E₁) ≤ (Dm O hO E₀) ^ (1 - θ) * (Dm O hO E₁) ^ θ) := by
    intro m hm h d₀ d₁ hd₀ hd₁ Dm
    have hh : 0 < h := by dsimp [h]; positivity
    set J : ℤ := (Nat.ceil (R_fg / h) : ℤ) + 2
    let K_f : Fin n → Finset ℤ := fun s =>
      (Finset.Icc (-J) J).filter (fun j => 0 < (f s).toFun (euc1MeasEquiv.symm ((j : ℝ) * h)))
    let K_g : Fin n → Finset ℤ := fun r =>
      (Finset.Icc (-J) J).filter (fun k => 0 < (g r).toFun (euc1MeasEquiv.symm ((k : ℝ) * h)))
    -- Every nonzero mesh value of f s (resp. g r) lies in K_f s (resp. K_g r)!
    have hfK : ∀ (s : Fin n) (j : ℤ), (f s).toFun (euc1MeasEquiv.symm ((j : ℝ) * h)) ≠ 0 → j ∈ K_f s := by
      intro s j hne
      have hpos : 0 < (f s).toFun (euc1MeasEquiv.symm ((j : ℝ) * h)) :=
        lt_of_le_of_ne (hf.1 s _) (Ne.symm hne)
      have hj_le : |(j : ℝ) * h| ≤ R_fg := by
        by_contra hgt; push Not at hgt
        exact hne (hRfg_f s _ (by simpa [euc1MeasEquiv_symm_apply] using hgt))
      rw [abs_mul, abs_of_pos hh] at hj_le
      have hj_int : |j| ≤ J := by
        have ha := (le_div_iff₀ hh).mpr hj_le
        have hb := Nat.le_ceil (R_fg / h)
        have hJeq : (J : ℝ) = (Nat.ceil (R_fg / h) : ℝ) + 2 := by dsimp [J]; push_cast; ring
        have h1' : ((|j| : ℤ) : ℝ) ≤ (J : ℝ) := by rw [Int.cast_abs]; linarith
        exact_mod_cast h1'
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp hj_int), hpos⟩
    have hgK : ∀ (r : Fin n) (k : ℤ), (g r).toFun (euc1MeasEquiv.symm ((k : ℝ) * h)) ≠ 0 → k ∈ K_g r := by
      intro r k hne
      have hpos : 0 < (g r).toFun (euc1MeasEquiv.symm ((k : ℝ) * h)) :=
        lt_of_le_of_ne (hg.1 r _) (Ne.symm hne)
      have hk_le : |(k : ℝ) * h| ≤ R_fg := by
        by_contra hgt; push Not at hgt
        exact hne (hRfg_g r _ (by simpa [euc1MeasEquiv_symm_apply] using hgt))
      rw [abs_mul, abs_of_pos hh] at hk_le
      have hk_int : |k| ≤ J := by
        have ha := (le_div_iff₀ hh).mpr hk_le
        have hb := Nat.le_ceil (R_fg / h)
        have hJeq : (J : ℝ) = (Nat.ceil (R_fg / h) : ℝ) + 2 := by dsimp [J]; push_cast; ring
        have h1' : ((|k| : ℤ) : ℝ) ≤ (J : ℝ) := by rw [Int.cast_abs]; linarith
        exact_mod_cast h1'
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp hk_int), hpos⟩
    -- Rewrite Dm W hW E via discPairing_eq_finset_sum + det_bilinear_sum!
    have hDm_exp : ∀ (W : Set (SlabPoint 1)) (hW : IsBoundedOpenSlab 1 l W) (E : ℝ),
        Dm W hW E =
          ∑ α ∈ Fintype.piFinset K_g, ∑ β ∈ Fintype.piFinset K_f,
            (∏ r : Fin n, (g r).toFun (euc1MeasEquiv.symm ((α r : ℝ) * h))) *
            (∏ s : Fin n, (f s).toFun (euc1MeasEquiv.symm ((β s : ℝ) * h))) *
            (Matrix.of fun i j : Fin n =>
              extLatticeInv (interiorNodes l W hW m) (4 - E * h ^ 2) (1, β i) (m - 1, α j)).det := by
      intro W hW E
      dsimp only [Dm]
      have hmat : (Matrix.of fun r s : Fin n => discPairing l E W hW m (f s).toFun (g r).toFun) =
          Matrix.of fun r s : Fin n => ∑ k ∈ K_g r, ∑ j ∈ K_f s,
            (g r).toFun (euc1MeasEquiv.symm ((k : ℝ) * h)) *
            (f s).toFun (euc1MeasEquiv.symm ((j : ℝ) * h)) *
            extLatticeInv (interiorNodes l W hW m) (4 - E * h ^ 2) (1, j) (m - 1, k) := by
        ext r s; simp only [Matrix.of_apply]
        exact discPairing_eq_finset_sum hl hm hW (f s).toFun (g r).toFun (K_f s) (K_g r)
          (fun j _ hne => hfK s j hne) (fun k _ hne => hgK r k hne)
      rw [hmat]
      exact det_bilinear_sum K_g K_f
        (fun r k => (g r).toFun (euc1MeasEquiv.symm ((k : ℝ) * h)))
        (fun s j => (f s).toFun (euc1MeasEquiv.symm ((j : ℝ) * h)))
        (fun j k => extLatticeInv (interiorNodes l W hW m) (4 - E * h ^ 2) (1, j) (m - 1, k))
    -- Every α ∈ piFinset K_g and β ∈ piFinset K_f is StrictMono!
    have hα_strict : ∀ α ∈ Fintype.piFinset K_g, StrictMono α := by
      intro α hα r s hrs
      have hr : 0 < (g r).toFun (euc1MeasEquiv.symm ((α r : ℝ) * h)) :=
        (Finset.mem_filter.mp ((Fintype.mem_piFinset.mp hα) r)).2
      have hs : 0 < (g s).toFun (euc1MeasEquiv.symm ((α s : ℝ) * h)) :=
        (Finset.mem_filter.mp ((Fintype.mem_piFinset.mp hα) s)).2
      have hlt := hg.2 r s hrs _ (subset_closure hr.ne') _ (subset_closure hs.ne')
      simp only [euc1MeasEquiv_symm_apply] at hlt
      have hlt' : (α r : ℝ) < (α s : ℝ) := lt_of_mul_lt_mul_right hlt hh.le
      exact_mod_cast hlt'
    have hβ_strict : ∀ β ∈ Fintype.piFinset K_f, StrictMono β := by
      intro β hβ r s hrs
      have hr : 0 < (f r).toFun (euc1MeasEquiv.symm ((β r : ℝ) * h)) :=
        (Finset.mem_filter.mp ((Fintype.mem_piFinset.mp hβ) r)).2
      have hs : 0 < (f s).toFun (euc1MeasEquiv.symm ((β s : ℝ) * h)) :=
        (Finset.mem_filter.mp ((Fintype.mem_piFinset.mp hβ) s)).2
      have hlt := hf.2 r s hrs _ (subset_closure hr.ne') _ (subset_closure hs.ne')
      simp only [euc1MeasEquiv_symm_apply] at hlt
      have hlt' : (β r : ℝ) < (β s : ℝ) := lt_of_mul_lt_mul_right hlt hh.le
      exact_mod_cast hlt'
    have hw_nn : ∀ (α β : Fin n → ℤ),
        0 ≤ (∏ r : Fin n, (g r).toFun (euc1MeasEquiv.symm ((α r : ℝ) * h))) *
            (∏ s : Fin n, (f s).toFun (euc1MeasEquiv.symm ((β s : ℝ) * h))) := fun α β =>
      mul_nonneg (Finset.prod_nonneg fun r _ => hg.1 r _) (Finset.prod_nonneg fun s _ => hf.1 s _)
    have hVV' : interiorNodes l O hO m ⊆ interiorNodes l O' hO' m := interiorNodes_mono hl hm hO hO' hOO'
    have hV'_bd : ∀ v ∈ interiorNodes l O' hO' m, 1 ≤ v.1 ∧ v.1 ≤ m - 1 := interiorNodes_bounds hl hm hO'
    -- Apply LatticeLGV.lattice_minor_mono_and_logConvex term-by-term!
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hDm_exp O hO E₀]
      refine Finset.sum_nonneg fun α hα => Finset.sum_nonneg fun β hβ =>
        mul_nonneg (hw_nn α β) (lattice_minor_mono_and_logConvex hm hVV' hV'_bd β α
          (hβ_strict β hβ) (hα_strict α hα) d₀ d₁ hd₀ hd₁).1
    · rw [hDm_exp O hO E₀, hDm_exp O' hO' E₀]
      refine Finset.sum_le_sum fun α hα => Finset.sum_le_sum fun β hβ =>
        mul_le_mul_of_nonneg_left (lattice_minor_mono_and_logConvex hm hVV' hV'_bd β α
          (hβ_strict β hβ) (hα_strict α hα) d₀ d₁ hd₀ hd₁).2.1 (hw_nn α β)
    · intro h01
      have hd10 : d₁ ≤ d₀ := by dsimp [d₀, d₁]; nlinarith [sq_nonneg h]
      rw [hDm_exp O hO E₀, hDm_exp O hO E₁]
      refine Finset.sum_le_sum fun α hα => Finset.sum_le_sum fun β hβ =>
        mul_le_mul_of_nonneg_left ((lattice_minor_mono_and_logConvex hm hVV' hV'_bd β α
          (hβ_strict β hβ) (hα_strict α hα) d₀ d₁ hd₀ hd₁).2.2.1 hd10).1 (hw_nn α β)
    · intro θ hθ0 hθ1
      have hdθ : 4 - ((1 - θ) * E₀ + θ * E₁) * h ^ 2 = (1 - θ) * d₀ + θ * d₁ := by dsimp [d₀, d₁]; ring
      rw [hDm_exp O hO ((1 - θ) * E₀ + θ * E₁), hDm_exp O hO E₀, hDm_exp O hO E₁]
      -- Combine the double sum into a single Finset product sum and apply finset_holder_logConvex!
      let P := Fintype.piFinset K_g ×ˢ Fintype.piFinset K_f
      let W_fn : (Fin n → ℤ) × (Fin n → ℤ) → ℝ := fun p =>
        (∏ r : Fin n, (g r).toFun (euc1MeasEquiv.symm ((p.1 r : ℝ) * h))) *
        (∏ s : Fin n, (f s).toFun (euc1MeasEquiv.symm ((p.2 s : ℝ) * h)))
      let A_fn : (Fin n → ℤ) × (Fin n → ℤ) → ℝ := fun p =>
        (Matrix.of fun i j : Fin n => extLatticeInv (interiorNodes l O hO m) d₀ (1, p.2 i) (m - 1, p.1 j)).det
      let B_fn : (Fin n → ℤ) × (Fin n → ℤ) → ℝ := fun p =>
        (Matrix.of fun i j : Fin n => extLatticeInv (interiorNodes l O hO m) d₁ (1, p.2 i) (m - 1, p.1 j)).det
      rw [← Finset.sum_product', ← Finset.sum_product', ← Finset.sum_product']
      calc ∑ p ∈ P, W_fn p * (Matrix.of fun i j : Fin n =>
              extLatticeInv (interiorNodes l O hO m) (4 - ((1 - θ) * E₀ + θ * E₁) * h ^ 2) (1, p.2 i) (m - 1, p.1 j)).det
          ≤ ∑ p ∈ P, W_fn p * (A_fn p) ^ (1 - θ) * (B_fn p) ^ θ := by
            refine Finset.sum_le_sum fun p hp => ?_
            obtain ⟨hα, hβ⟩ := Finset.mem_product.mp hp
            rw [hdθ]
            calc W_fn p * (Matrix.of fun i j : Fin n =>
                    extLatticeInv (interiorNodes l O hO m) ((1 - θ) * d₀ + θ * d₁) (1, p.2 i) (m - 1, p.1 j)).det
                ≤ W_fn p * ((A_fn p) ^ (1 - θ) * (B_fn p) ^ θ) :=
                  mul_le_mul_of_nonneg_left
                    ((lattice_minor_mono_and_logConvex hm hVV' hV'_bd p.2 p.1
                      (hβ_strict p.2 hβ) (hα_strict p.1 hα) d₀ d₁ hd₀ hd₁).2.2.2 θ hθ0 hθ1).1
                    (hw_nn p.1 p.2)
              _ = W_fn p * (A_fn p) ^ (1 - θ) * (B_fn p) ^ θ := by ring
        _ ≤ (∑ p ∈ P, W_fn p * A_fn p) ^ (1 - θ) * (∑ p ∈ P, W_fn p * B_fn p) ^ θ :=
            finset_holder_logConvex P hθ0 hθ1 W_fn A_fn B_fn
              (fun p _ => hw_nn p.1 p.2)
              (fun p hp => (lattice_minor_mono_and_logConvex hm hVV' hV'_bd p.2 p.1
                (hβ_strict p.2 (Finset.mem_product.mp hp).2) (hα_strict p.1 (Finset.mem_product.mp hp).1)
                d₀ d₁ hd₀ hd₁).1)
              (fun p hp => (lattice_minor_mono_and_logConvex hm hVV' hV'_bd p.2 p.1
                (hβ_strict p.2 (Finset.mem_product.mp hp).2) (hα_strict p.1 (Finset.mem_product.mp hp).1)
                d₁ d₀ hd₁ hd₀).1)
  -- Pass m → ∞ using hlim_minor + eventually_two_add_two_cos_lt!
  obtain ⟨M₀, hM₀3, hM₀⟩ := eventually_two_add_two_cos_lt hl hE₀
  obtain ⟨M₁, hM₁3, hM₁⟩ := eventually_two_add_two_cos_lt hl hE₁
  set M_all := max M₀ M₁
  have hev_m : ∀ᶠ m : ℕ in atTop,
      3 ≤ m ∧ 2 + 2 * Real.cos (Real.pi / (m : ℝ)) < 4 - E₀ * (l / (m : ℝ)) ^ 2 ∧
      2 + 2 * Real.cos (Real.pi / (m : ℝ)) < 4 - E₁ * (l / (m : ℝ)) ^ 2 := by
    filter_upwards [eventually_ge_atTop M_all] with m hm
    exact ⟨hM₀3.trans ((le_max_left M₀ M₁).trans hm),
      hM₀ m ((le_max_left M₀ M₁).trans hm),
      hM₁ m ((le_max_right M₀ M₁).trans hm)⟩
  have hlim_O0 := hlim_minor hE₀ hO f g
  have hlim_O'0 := hlim_minor hE₀ hO' f' g'
  have hlim_O1 := hlim_minor hE₁ hO f g
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ge_of_tendsto hlim_O0 (hev_m.mono fun m ⟨hm3, hd0, hd1⟩ => (hdisc_ineq m hm3 hd0 hd1).1)
  · exact le_of_tendsto_of_tendsto hlim_O0 hlim_O'0
      (hev_m.mono fun m ⟨hm3, hd0, hd1⟩ => (hdisc_ineq m hm3 hd0 hd1).2.1)
  · intro h01
    exact le_of_tendsto_of_tendsto hlim_O0 hlim_O1
      (hev_m.mono fun m ⟨hm3, hd0, hd1⟩ => (hdisc_ineq m hm3 hd0 hd1).2.2.1 h01)
  · intro θ hθ0 hθ1
    have hEθ : (1 - θ) * E₀ + θ * E₁ < Real.pi ^ 2 / l ^ 2 := by nlinarith
    have hlim_Oθ := hlim_minor hEθ hO f g
    have hlim_rhs : Tendsto (fun m : ℕ =>
        ((Matrix.of fun r s : Fin n => discPairing l E₀ O hO m (f s).toFun (g r).toFun).det) ^ (1 - θ) *
        ((Matrix.of fun r s : Fin n => discPairing l E₁ O hO m (f s).toFun (g r).toFun).det) ^ θ)
        atTop (𝓝 ((mO E₀ hE₀) ^ (1 - θ) * (mO E₁ hE₁) ^ θ)) :=
      ((Real.continuous_rpow_const (by linarith : 0 ≤ 1 - θ)).continuousAt.tendsto.comp hlim_O0).mul
        ((Real.continuous_rpow_const hθ0.le).continuousAt.tendsto.comp hlim_O1)
    exact le_of_tendsto_of_tendsto hlim_Oθ hlim_rhs
      (hev_m.mono fun m ⟨hm3, hd0, hd1⟩ => (hdisc_ineq m hm3 hd0 hd1).2.2.2 θ hθ0 hθ1)

/-- **Free-Slab Comparison for Ordered Minors**: for any bounded open slab `O` and strictly
left-to-right ordered nonnegative test families `f, g` on `S_0(O), S_l(O)`,
`det(B_O(g_r, f_s)) ≤ det(⟨g_r, U f_s⟩)`. -/
theorem ordered_minor_le_free {n : ℕ} {l E : ℝ} (hl : 0 < l) (hE : E < Real.pi ^ 2 / l ^ 2)
    {O : Set (SlabPoint 1)} (hO : IsBoundedOpenSlab 1 l O)
    (f : Fin n → TestFnPlane 1 (sectionAt O 0))
    (g : Fin n → TestFnPlane 1 (sectionAt O l))
    (hf : IsOrderedNonneg f) (hg : IsOrderedNonneg g) :
    (Matrix.of fun r s : Fin n => endPairing hl hE hO.1 (f s) (g r)).det ≤
      (Matrix.of fun r s : Fin n =>
        ⟪toL2Section (g r), fullSlabRestrictionOp 1 E l O (toL2Section (f s))⟫).det := by
  obtain ⟨R₀, hR₀_pos, hR₀⟩ := exists_slab_y_bound hO
  -- Trim O to O_trim ⊆ boxSlab l (-R) R for any R ≥ R₀ + 1 without changing slabInterior or end sections!
  have hbox_le : ∀ R : ℝ, R₀ + 1 ≤ R →
      (Matrix.of fun r s : Fin n => endPairing hl hE hO.1 (f s) (g r)).det ≤
      (Matrix.of fun r s : Fin n =>
        ∑' j : Fin 1 → ℕ, gFunc E l (boxFreq (fun _ => -R) (fun _ => R) j) *
          boxCoeff (fun _ => -R) (fun _ => R) (f s).toFun j *
          boxCoeff (fun _ => -R) (fun _ => R) (g r).toFun j).det := by
    intro R hR
    have hR_pos : 0 < R := by linarith
    have hab : ∀ i : Fin 1, (-R : ℝ) < R := fun _ => by linarith
    let O_trim : Set (SlabPoint 1) :=
      O ∩ (Set.Ioo (-1 / 2 : ℝ) (l + 1 / 2) ×ˢ openBox (fun _ => -R) (fun _ => R))
    have hO_trim_open : IsOpen O_trim :=
      hO.1.inter (isOpen_Ioo.prod (isOpen_openBox _ _))
    have hO_trim_sub_box : O_trim ⊆ boxSlab l (fun _ => -R) (fun _ => R) := fun q hq =>
      ⟨⟨by linarith [hq.2.1.1], by linarith [hq.2.1.2]⟩, hq.2.2⟩
    have hO_trim_sub_O : O_trim ⊆ O := Set.inter_subset_left
    have hO_trim_bd : IsBoundedOpenSlab 1 l O_trim :=
      ⟨hO_trim_open, hO.2.subset fun q hq => ⟨hq.1.1, hq.2⟩⟩
    have hsec0 : sectionAt O_trim 0 = sectionAt O 0 := by
      ext y; simp only [sectionAt, O_trim, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_prod,
        Set.mem_Ioo, openBox, Set.mem_setOf_eq]
      constructor
      · exact fun h => h.1
      · intro hy
        have hbd := hR₀ (0, y) hy le_rfl hl.le
        refine ⟨hy, ⟨by norm_num, by linarith⟩, fun i => ?_⟩
        have hi : i = 0 := Subsingleton.elim i 0; subst hi
        exact abs_lt.mp (hbd.trans_lt (by linarith))
    have hsecl : sectionAt O_trim l = sectionAt O l := by
      ext y; simp only [sectionAt, O_trim, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_prod,
        Set.mem_Ioo, openBox, Set.mem_setOf_eq]
      constructor
      · exact fun h => h.1
      · intro hy
        have hbd := hR₀ (l, y) hy hl.le le_rfl
        refine ⟨hy, ⟨by linarith, by linarith⟩, fun i => ?_⟩
        have hi : i = 0 := Subsingleton.elim i 0; subst hi
        exact abs_lt.mp (hbd.trans_lt (by linarith))
    have hint_eq : slabInterior l O_trim = slabInterior l O := by
      ext ⟨t, y⟩; simp only [slabInterior, O_trim, Set.mem_inter_iff, Set.mem_prod,
        Set.mem_Ioo, Set.mem_univ, and_true, openBox, Set.mem_setOf_eq]
      constructor
      · rintro ⟨⟨h1, _⟩, ht⟩; exact ⟨h1, ht⟩
      · rintro ⟨h1, ht⟩
        have hbd := hR₀ (t, y) h1 ht.1.le ht.2.le
        refine ⟨⟨h1, ⟨by linarith [ht.1], by linarith [ht.2]⟩, fun i => ?_⟩, ht⟩
        have hi : i = 0 := Subsingleton.elim i 0; subst hi
        exact abs_lt.mp (hbd.trans_lt (by linarith))
    let ft : Fin n → TestFnPlane 1 (sectionAt O_trim 0) := fun s =>
      ⟨(f s).toFun, (f s).contDiff, (f s).hasCompactSupport, hsec0.symm ▸ (f s).tsupport_subset⟩
    let gt : Fin n → TestFnPlane 1 (sectionAt O_trim l) := fun r =>
      ⟨(g r).toFun, (g r).contDiff, (g r).hasCompactSupport, hsecl.symm ▸ (g r).tsupport_subset⟩
    -- endPairing on O_trim equals endPairing on O (since slabInterior is identical)!
    have hend_trim_eq : ∀ r s : Fin n,
        endPairing hl hE hO_trim_open (ft s) (gt r) = endPairing hl hE hO.1 (f s) (g r) := by
      intro r s
      obtain ⟨η₀, hη₀⟩ := SobolevTrace.exists_endLifting hl (Or.inl rfl) hO_trim_open (ft s)
      obtain ⟨ηₗ, hηₗ⟩ := SobolevTrace.exists_endLifting hl (Or.inr rfl) hO_trim_open (gt r)
      have hη₀' : IsEndLifting 1 l O 0 (f s).toFun η₀ :=
        ⟨hη₀.1, hη₀.2.1, hη₀.2.2.1.trans hO_trim_sub_O, hη₀.2.2.2.1, hη₀.2.2.2.2.1, hη₀.2.2.2.2.2⟩
      have hηₗ' : IsEndLifting 1 l O l (g r).toFun ηₗ :=
        ⟨hηₗ.1, hηₗ.2.1, hηₗ.2.2.1.trans hO_trim_sub_O, hηₗ.2.2.2.1, hηₗ.2.2.2.2.1, hηₗ.2.2.2.2.2⟩
      let u₀ : H10Space 1 l O_trim := SobolevTrace.dirichletCorrOf hl hE ⟨η₀, hη₀.1, hη₀.2.1, hη₀.2.2.1⟩
      let uₗ : H10Space 1 l O_trim := SobolevTrace.dirichletCorrOf hl hE ⟨ηₗ, hηₗ.1, hηₗ.2.1, hηₗ.2.2.1⟩
      have hu₀ : IsDirichletCorrection 1 E l O_trim η₀ u₀ :=
        SobolevTrace.dirichletCorrOf_spec hl hE ⟨η₀, hη₀.1, hη₀.2.1, hη₀.2.2.1⟩
      have huₗ : IsDirichletCorrection 1 E l O_trim ηₗ uₗ :=
        SobolevTrace.dirichletCorrOf_spec hl hE ⟨ηₗ, hηₗ.1, hηₗ.2.1, hηₗ.2.2.1⟩
      rw [endPairing_eq hl hE hO_trim_open (ft s) (gt r) hη₀ hηₗ hu₀ huₗ]
      -- Transport u₀, uₗ via embedH10CLM hO_trim_sub_O (which is surjective since slabInterior l O_trim = slabInterior l O)!
      let u₀' : H10Space 1 l O := embedH10CLM hO_trim_sub_O u₀
      let uₗ' : H10Space 1 l O := embedH10CLM hO_trim_sub_O uₗ
      have hu₀' : IsDirichletCorrection 1 E l O η₀ u₀' := fun v => by
        let v_trim : SlabTestFn 1 (slabInterior l O_trim) :=
          ⟨v.toFun, v.contDiff, v.hasCompactSupport, hint_eq.symm ▸ v.tsupport_subset⟩
        have hveq : toH10 v = embedH10CLM hO_trim_sub_O (toH10 v_trim) :=
          (embedH10CLM_toH10 hO_trim_sub_O v_trim).symm
        rw [hveq, energyForm_embedH10CLM hO_trim_sub_O]
        exact hu₀ v_trim
      have huₗ' : IsDirichletCorrection 1 E l O ηₗ uₗ' := fun v => by
        let v_trim : SlabTestFn 1 (slabInterior l O_trim) :=
          ⟨v.toFun, v.contDiff, v.hasCompactSupport, hint_eq.symm ▸ v.tsupport_subset⟩
        have hveq : toH10 v = embedH10CLM hO_trim_sub_O (toH10 v_trim) :=
          (embedH10CLM_toH10 hO_trim_sub_O v_trim).symm
        rw [hveq, energyForm_embedH10CLM hO_trim_sub_O]
        exact huₗ v_trim
      rw [endPairing_eq hl hE hO.1 (f s) (g r) hη₀' hηₗ' hu₀' huₗ',
        energyForm_embedH10CLM hO_trim_sub_O]
    -- Apply ordered_minor_mono_and_logConvex to O_trim ⊆ boxSlab l (-R) R!
    have hmono := (ordered_minor_mono_and_logConvex hl hE hE hO_trim_bd
      (isBoundedOpenSlab_boxSlab hl hab) hO_trim_sub_box ft gt hf hg).2.1
    have hL : (Matrix.of fun r s : Fin n => endPairing hl hE hO_trim_open (ft s) (gt r)) =
        Matrix.of fun r s : Fin n => endPairing hl hE hO.1 (f s) (g r) := by
      ext r s; exact hend_trim_eq r s
    have hR_mat : (Matrix.of fun r s : Fin n =>
        endPairing hl hE (isOpen_boxSlab l (fun _ => -R) (fun _ => R))
          ⟨(ft s).toFun, (ft s).contDiff, (ft s).hasCompactSupport,
            (ft s).tsupport_subset.trans fun y hy => hO_trim_sub_box hy⟩
          ⟨(gt r).toFun, (gt r).contDiff, (gt r).hasCompactSupport,
            (gt r).tsupport_subset.trans fun y hy => hO_trim_sub_box hy⟩) =
        Matrix.of fun r s : Fin n =>
          ∑' j : Fin 1 → ℕ, gFunc E l (boxFreq (fun _ => -R) (fun _ => R) j) *
            boxCoeff (fun _ => -R) (fun _ => R) (f s).toFun j *
            boxCoeff (fun _ => -R) (fun _ => R) (g r).toFun j := by
      ext r s; simp only [Matrix.of_apply]
      let f_box : TestFnPlane 1 (openBox (fun _ => -R) (fun _ => R)) :=
        ⟨(f s).toFun, (f s).contDiff, (f s).hasCompactSupport, fun y hy => by
          have h1 : y ∈ sectionAt (boxSlab l (fun _ => -R) (fun _ => R)) 0 :=
            hO_trim_sub_box ((ft s).tsupport_subset hy)
          rwa [sectionAt_boxSlab_zero hl] at h1⟩
      let g_box : TestFnPlane 1 (openBox (fun _ => -R) (fun _ => R)) :=
        ⟨(g r).toFun, (g r).contDiff, (g r).hasCompactSupport, fun y hy => by
          have h1 : y ∈ sectionAt (boxSlab l (fun _ => -R) (fun _ => R)) l :=
            hO_trim_sub_box ((gt r).tsupport_subset hy)
          rwa [sectionAt_boxSlab_top hl] at h1⟩
      exact box_endPairing_eq_tsum hl hE hab f_box g_box
    dsimp only at hmono
    rw [hL, hR_mat] at hmono
    exact hmono
  -- Let R → ∞ using tendsto_box_endPairing_freeKernel + fullSlabRestrictionOp_eq_kernelOpCLM!
  have hlim_R : Tendsto (fun R : ℝ =>
      (Matrix.of fun r s : Fin n =>
        ∑' j : Fin 1 → ℕ, gFunc E l (boxFreq (fun _ => -R) (fun _ => R) j) *
          boxCoeff (fun _ => -R) (fun _ => R) (f s).toFun j *
          boxCoeff (fun _ => -R) (fun _ => R) (g r).toFun j).det)
      atTop (𝓝 ((Matrix.of fun r s : Fin n =>
        ∫ y : Euc 1, (g r).toFun y * ∫ y' : Euc 1, freeKernel 1 E l (y - y') * (f s).toFun y').det)) := by
    have hmat : Tendsto (fun R : ℝ => Matrix.of fun r s : Fin n =>
        ∑' j : Fin 1 → ℕ, gFunc E l (boxFreq (fun _ => -R) (fun _ => R) j) *
          boxCoeff (fun _ => -R) (fun _ => R) (f s).toFun j *
          boxCoeff (fun _ => -R) (fun _ => R) (g r).toFun j)
        atTop (𝓝 (Matrix.of fun r s : Fin n =>
          ∫ y : Euc 1, (g r).toFun y * ∫ y' : Euc 1, freeKernel 1 E l (y - y') * (f s).toFun y')) := by
      change Tendsto (fun R : ℝ => fun r s : Fin n =>
        ∑' j : Fin 1 → ℕ, gFunc E l (boxFreq (fun _ => -R) (fun _ => R) j) *
          boxCoeff (fun _ => -R) (fun _ => R) (f s).toFun j *
          boxCoeff (fun _ => -R) (fun _ => R) (g r).toFun j)
        atTop (𝓝 (fun r s : Fin n =>
          ∫ y : Euc 1, (g r).toFun y * ∫ y' : Euc 1, freeKernel 1 E l (y - y') * (f s).toFun y'))
      rw [tendsto_pi_nhds]; intro r; rw [tendsto_pi_nhds]; intro s
      let fu : TestFnPlane 1 Set.univ := ⟨(f s).toFun, (f s).contDiff, (f s).hasCompactSupport, Set.subset_univ _⟩
      let gu : TestFnPlane 1 Set.univ := ⟨(g r).toFun, (g r).contDiff, (g r).hasCompactSupport, Set.subset_univ _⟩
      exact tendsto_box_endPairing_freeKernel (by omega) hl hE fu gu
    exact (continuous_id.matrix_det).continuousAt.tendsto.comp hmat
  have hU_eq : ∀ r s : Fin n,
      ∫ y : Euc 1, (g r).toFun y * ∫ y' : Euc 1, freeKernel 1 E l (y - y') * (f s).toFun y' =
      ⟪toL2Section (g r), fullSlabRestrictionOp 1 E l O (toL2Section (f s))⟫ := by
    intro r s
    rw [fullSlabRestrictionOp_eq_kernelOpCLM hl hE hO, kernelOpCLM_inner_eq]
    have hinner : ∀ y : Euc 1,
        ∫ y' : Euc 1, freeKernel 1 E l (y - y') * (f s).toFun y' =
        ∫ y' : Euc 1, freeKernel 1 E l (y - y') * ((toL2Section (f s) : L2Section 1 _) : Euc 1 → ℝ) y' := fun y =>
      integral_congr_ae ((toL2Section_coeFn (f s)).symm.mono fun y' hy' => by dsimp only; rw [hy'])
    simp_rw [hinner]
    exact integral_congr_ae ((toL2Section_coeFn (g r)).symm.mono fun y hy => by dsimp only; rw [hy])
  have hmat_eq : (Matrix.of fun r s : Fin n =>
      ∫ y : Euc 1, (g r).toFun y * ∫ y' : Euc 1, freeKernel 1 E l (y - y') * (f s).toFun y') =
      Matrix.of fun r s : Fin n => ⟪toL2Section (g r), fullSlabRestrictionOp 1 E l O (toL2Section (f s))⟫ := by
    ext r s; exact hU_eq r s
  rw [← hmat_eq]
  exact ge_of_tendsto hlim_R (Filter.eventually_atTop.mpr ⟨R₀ + 1, hbox_le⟩)

/-! ## Section 4. Interval Compression and Parts (a) & (c) of Theorem 6.1 -/

/-- Monotonicity of singular values under composition with contractions `‖A‖ ≤ 1, ‖C‖ ≤ 1`. -/
private lemma singularValue_comp_le_of_norm_le_one {H₁ H₂ H₃ H₄ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    [NormedAddCommGroup H₃] [InnerProductSpace ℝ H₃]
    [NormedAddCommGroup H₄] [InnerProductSpace ℝ H₄]
    (A : H₃ →L[ℝ] H₄) (B : H₂ →L[ℝ] H₃) (C : H₁ →L[ℝ] H₂)
    (hA : ‖A‖ ≤ 1) (hC : ‖C‖ ≤ 1) (j : ℕ) :
    singularValue (A.comp (B.comp C)) j ≤ singularValue B j := by
  unfold singularValue
  refine csInf_le_csInf ?_ ?_ ?_
  · refine ⟨0, fun r hr => ?_⟩
    rcases hr with ⟨F, _, _, hF⟩
    exact (norm_nonneg _).trans hF
  · refine ⟨‖B‖, 0, ?_, ?_, by simp⟩
    · have : LinearMap.range (0 : H₂ →L[ℝ] H₃).toLinearMap = ⊥ := by
        ext x; simp
      rw [this]; infer_instance
    · have : LinearMap.range (0 : H₂ →L[ℝ] H₃).toLinearMap = ⊥ := by
        ext x; simp
      rw [this, finrank_bot]; exact Nat.zero_le j
  · rintro r ⟨F, hF_fd, hF_rk, hF_norm⟩
    refine ⟨A.comp (F.comp C), ?_, ?_, ?_⟩
    · have hsub : LinearMap.range (A.comp (F.comp C)).toLinearMap ≤
          Submodule.map A.toLinearMap (LinearMap.range F.toLinearMap) := by
        rintro y ⟨x, rfl⟩
        exact ⟨F (C x), ⟨C x, rfl⟩, rfl⟩
      haveI : FiniteDimensional ℝ (LinearMap.range F.toLinearMap) := hF_fd
      exact Submodule.finiteDimensional_of_le hsub
    · have hsub : LinearMap.range (A.comp (F.comp C)).toLinearMap ≤
          Submodule.map A.toLinearMap (LinearMap.range F.toLinearMap) := by
        rintro y ⟨x, rfl⟩
        exact ⟨F (C x), ⟨C x, rfl⟩, rfl⟩
      haveI : FiniteDimensional ℝ (LinearMap.range F.toLinearMap) := hF_fd
      exact (Submodule.finrank_mono hsub).trans ((Submodule.finrank_map_le _ _).trans hF_rk)
    · have hdiff : A.comp (B.comp C) - A.comp (F.comp C) = A.comp ((B - F).comp C) := by
        ext x; simp [map_sub]
      rw [hdiff]
      calc ‖A.comp ((B - F).comp C)‖
          ≤ ‖A‖ * ‖(B - F).comp C‖ := A.opNorm_comp_le _
        _ ≤ ‖A‖ * (‖B - F‖ * ‖C‖) :=
            mul_le_mul_of_nonneg_left ((B - F).opNorm_comp_le C) (norm_nonneg A)
        _ ≤ 1 * (r * 1) := by
            have h1 : ‖B - F‖ * ‖C‖ ≤ r * 1 :=
              mul_le_mul hF_norm hC (norm_nonneg C) ((norm_nonneg _).trans hF_norm)
            exact mul_le_mul hA h1 (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
        _ = r := by ring

/-- Operator-norm convergence of two-sided compressions `Pₗ N ∘L X ∘L P₀ N → X`
when `P₀ N, Pₗ N` are strongly convergent contractions with `P₀ N` self-adjoint and `ApproxFinRank X`. -/
private lemma tendsto_opNorm_compress_of_approxFinRank {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (P₀ : ℕ → H₁ →L[ℝ] H₁) (Pₗ : ℕ → H₂ →L[ℝ] H₂)
    (hP₀_norm : ∀ N, ‖P₀ N‖ ≤ 1) (hPₗ_norm : ∀ N, ‖Pₗ N‖ ≤ 1)
    (hP₀_sa : ∀ N x y, ⟪P₀ N x, y⟫ = ⟪x, P₀ N y⟫)
    (hP₀_str : ∀ x : H₁, Tendsto (fun N => P₀ N x) atTop (𝓝 x))
    (hPₗ_str : ∀ y : H₂, Tendsto (fun N => Pₗ N y) atTop (𝓝 y))
    {X : H₁ →L[ℝ] H₂} (hX : ApproxFinRank X) :
    Tendsto (fun N => ‖(Pₗ N).comp (X.comp (P₀ N)) - X‖) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨F, hF_fd, hF_norm⟩ := hX (ε / 4) (by positivity)
  haveI : FiniteDimensional ℝ (LinearMap.range F.toLinearMap) := hF_fd
  let b := stdOrthonormalBasis ℝ (LinearMap.range F.toLinearMap)
  let u : Fin (Module.finrank ℝ (LinearMap.range F.toLinearMap)) → H₂ := fun k => (b k : H₂)
  let v : Fin (Module.finrank ℝ (LinearMap.range F.toLinearMap)) → H₁ := fun k => F.adjoint (u k)
  have hu_norm : ∀ k, ‖u k‖ = 1 := fun k => by
    change ‖(b k : H₂)‖ = 1; exact b.orthonormal.1 k
  have hF_repr : ∀ x : H₁, F x = ∑ k, ⟪u k, F x⟫ • u k := by
    intro x
    let y : LinearMap.range F.toLinearMap := ⟨F x, ⟨x, rfl⟩⟩
    have hy := (b.sum_repr' y).symm
    have hsub := congrArg (Submodule.subtype (LinearMap.range F.toLinearMap)) hy
    simpa [u, y, map_sum, map_smul] using hsub
  have hlim_l : Tendsto (fun N => ‖F‖ * ∑ k, ‖Pₗ N (u k) - u k‖) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N => ∑ k, ‖Pₗ N (u k) - u k‖) atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∑ _k : Fin (Module.finrank ℝ (LinearMap.range F.toLinearMap)), (0 : ℝ) := by simp
      rw [h0]
      refine tendsto_finset_sum' _ fun k _ => ?_
      simpa [sub_self, norm_zero] using ((hPₗ_str (u k)).sub (tendsto_const_nhds (x := u k))).norm
    simpa [mul_zero] using h1.const_mul ‖F‖
  have hlim_0 : Tendsto (fun N => ∑ k, ‖P₀ N (v k) - v k‖) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∑ _k : Fin (Module.finrank ℝ (LinearMap.range F.toLinearMap)), (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_finset_sum' _ fun k _ => ?_
    simpa [sub_self, norm_zero] using ((hP₀_str (v k)).sub (tendsto_const_nhds (x := v k))).norm
  have hlim_sum : Tendsto (fun N => ‖F‖ * (∑ k, ‖Pₗ N (u k) - u k‖) + ∑ k, ‖P₀ N (v k) - v k‖)
      atTop (𝓝 0) := by simpa using hlim_l.add hlim_0
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hlim_sum) (ε / 2) (by positivity)
  refine ⟨N₀, fun N hN => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (ContinuousLinearMap.opNorm_nonneg _)]
  have hdec : (Pₗ N).comp (X.comp (P₀ N)) - X =
      (Pₗ N).comp ((X - F).comp (P₀ N)) + (F - X) +
      ((Pₗ N - ContinuousLinearMap.id ℝ H₂).comp (F.comp (P₀ N))) +
      F.comp (P₀ N - ContinuousLinearMap.id ℝ H₁) := by
    ext x; simp [map_sub, map_add]; abel
  have h1 : ‖(Pₗ N).comp ((X - F).comp (P₀ N))‖ ≤ ‖X - F‖ := by
    calc ‖(Pₗ N).comp ((X - F).comp (P₀ N))‖
        ≤ ‖Pₗ N‖ * (‖X - F‖ * ‖P₀ N‖) :=
          ((Pₗ N).opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left ((X - F).opNorm_comp_le _) (norm_nonneg _))
      _ ≤ 1 * (‖X - F‖ * 1) := by
          have ha : ‖X - F‖ * ‖P₀ N‖ ≤ ‖X - F‖ * 1 :=
            mul_le_mul_of_nonneg_left (hP₀_norm N) (norm_nonneg _)
          exact mul_le_mul (hPₗ_norm N) ha (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
      _ = ‖X - F‖ := by ring
  have h2 : ‖F - X‖ = ‖X - F‖ := norm_sub_rev F X
  have h3 : ‖(Pₗ N - ContinuousLinearMap.id ℝ H₂).comp (F.comp (P₀ N))‖ ≤
      ‖F‖ * ∑ k, ‖Pₗ N (u k) - u k‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg F)
      (Finset.sum_nonneg fun _ _ => norm_nonneg _)) fun x => ?_
    change ‖Pₗ N (F (P₀ N x)) - F (P₀ N x)‖ ≤ _
    have hexp : Pₗ N (F (P₀ N x)) - F (P₀ N x) =
        ∑ k, ⟪u k, F (P₀ N x)⟫ • (Pₗ N (u k) - u k) := by
      conv_lhs => rw [hF_repr (P₀ N x)]
      rw [map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by rw [map_smul, ← smul_sub]
    rw [hexp]
    calc ‖∑ k, ⟪u k, F (P₀ N x)⟫ • (Pₗ N (u k) - u k)‖
        ≤ ∑ k, ‖⟪u k, F (P₀ N x)⟫ • (Pₗ N (u k) - u k)‖ := norm_sum_le _ _
      _ = ∑ k, |⟪u k, F (P₀ N x)⟫| * ‖Pₗ N (u k) - u k‖ := by
          refine Finset.sum_congr rfl fun k _ => by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ∑ k, (‖F‖ * ‖x‖) * ‖Pₗ N (u k) - u k‖ := by
          refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          calc |⟪u k, F (P₀ N x)⟫| ≤ ‖u k‖ * ‖F (P₀ N x)‖ := abs_real_inner_le_norm _ _
            _ = ‖F (P₀ N x)‖ := by rw [hu_norm k, one_mul]
            _ ≤ ‖F‖ * ‖P₀ N x‖ := F.le_opNorm _
            _ ≤ ‖F‖ * (‖P₀ N‖ * ‖x‖) := mul_le_mul_of_nonneg_left ((P₀ N).le_opNorm x) (norm_nonneg F)
            _ ≤ ‖F‖ * (1 * ‖x‖) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hP₀_norm N) (norm_nonneg x)) (norm_nonneg F)
            _ = ‖F‖ * ‖x‖ := by ring
      _ = ‖F‖ * (∑ k, ‖Pₗ N (u k) - u k‖) * ‖x‖ := by rw [← Finset.mul_sum]; ring
  have h4 : ‖F.comp (P₀ N - ContinuousLinearMap.id ℝ H₁)‖ ≤ ∑ k, ‖P₀ N (v k) - v k‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun x => ?_
    change ‖F (P₀ N x - x)‖ ≤ _
    rw [hF_repr (P₀ N x - x)]
    calc ‖∑ k, ⟪u k, F (P₀ N x - x)⟫ • u k‖
        ≤ ∑ k, ‖⟪u k, F (P₀ N x - x)⟫ • u k‖ := norm_sum_le _ _
      _ = ∑ k, |⟪u k, F (P₀ N x - x)⟫| := by
          refine Finset.sum_congr rfl fun k _ => by rw [norm_smul, Real.norm_eq_abs, hu_norm k, mul_one]
      _ = ∑ k, |⟪P₀ N (v k) - v k, x⟫| := by
          refine Finset.sum_congr rfl fun k _ => ?_
          congr 1
          rw [← ContinuousLinearMap.adjoint_inner_left F (P₀ N x - x) (u k)]
          change ⟪v k, P₀ N x - x⟫ = ⟪P₀ N (v k) - v k, x⟫
          rw [inner_sub_right, inner_sub_left, hP₀_sa N (v k) x]
      _ ≤ ∑ k, ‖P₀ N (v k) - v k‖ * ‖x‖ :=
          Finset.sum_le_sum fun k _ => abs_real_inner_le_norm _ _
      _ = (∑ k, ‖P₀ N (v k) - v k‖) * ‖x‖ := (Finset.sum_mul _ _ _).symm
  have hsum_small : ‖F‖ * (∑ k, ‖Pₗ N (u k) - u k‖) + ∑ k, ‖P₀ N (v k) - v k‖ < ε / 2 := by
    have hnn : 0 ≤ ‖F‖ * (∑ k, ‖Pₗ N (u k) - u k‖) + ∑ k, ‖P₀ N (v k) - v k‖ :=
      add_nonneg (mul_nonneg (norm_nonneg F) (Finset.sum_nonneg fun _ _ => norm_nonneg _))
        (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    simpa [Real.dist_eq, abs_of_nonneg hnn] using hN₀ N hN
  rw [hdec]
  calc ‖(Pₗ N).comp ((X - F).comp (P₀ N)) + (F - X) +
        (Pₗ N - ContinuousLinearMap.id ℝ H₂).comp (F.comp (P₀ N)) +
        F.comp (P₀ N - ContinuousLinearMap.id ℝ H₁)‖
      ≤ ‖(Pₗ N).comp ((X - F).comp (P₀ N))‖ + ‖F - X‖ +
        ‖(Pₗ N - ContinuousLinearMap.id ℝ H₂).comp (F.comp (P₀ N))‖ +
        ‖F.comp (P₀ N - ContinuousLinearMap.id ℝ H₁)‖ := by
        have ha := norm_add_le
          ((Pₗ N).comp ((X - F).comp (P₀ N)) + (F - X) + (Pₗ N - ContinuousLinearMap.id ℝ H₂).comp (F.comp (P₀ N)))
          (F.comp (P₀ N - ContinuousLinearMap.id ℝ H₁))
        have hb := norm_add_le
          ((Pₗ N).comp ((X - F).comp (P₀ N)) + (F - X))
          ((Pₗ N - ContinuousLinearMap.id ℝ H₂).comp (F.comp (P₀ N)))
        have hc := norm_add_le ((Pₗ N).comp ((X - F).comp (P₀ N))) (F - X)
        linarith
    _ ≤ ‖X - F‖ + ‖X - F‖ + (‖F‖ * (∑ k, ‖Pₗ N (u k) - u k‖) + ∑ k, ‖P₀ N (v k) - v k‖) := by linarith
    _ < ε / 4 + ε / 4 + ε / 2 := by linarith
    _ = ε := by ring

/-! ### Ordered Interval Cells and Orthogonal Projections on `L2Section 1 S` -/

private def intervalLeft (R : ℝ) (N : ℕ) (r : Fin N) : ℝ :=
  -R + (r : ℝ) * (2 * R / (N : ℝ))

private def intervalRight (R : ℝ) (N : ℕ) (r : Fin N) : ℝ :=
  -R + ((r : ℝ) + 1) * (2 * R / (N : ℝ))

private def cellOpen (S : Set (Euc 1)) (R : ℝ) (N : ℕ) (r : Fin N) : Set (Euc 1) :=
  S ∩ {y : Euc 1 | intervalLeft R N r < y 0 ∧ y 0 < intervalRight R N r}

private lemma isOpen_cellOpen {S : Set (Euc 1)} (hS : IsOpen S) (R : ℝ) (N : ℕ) (r : Fin N) :
    IsOpen (cellOpen S R N r) :=
  hS.inter ((isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).inter
    (isOpen_lt (PiLp.continuous_apply 2 _ 0) continuous_const))

private lemma cellOpen_disjoint {S : Set (Euc 1)} {R : ℝ} (hR : 0 < R) {N : ℕ}
    {r₁ r₂ : Fin N} (hlt : r₁ < r₂) :
    Disjoint (cellOpen S R N r₁) (cellOpen S R N r₂) := by
  refine Set.disjoint_left.mpr fun y h1 h2 => ?_
  have hstep : 0 ≤ 2 * R / (N : ℝ) := by positivity
  have hr : (r₁ : ℝ) + 1 ≤ (r₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
  have hbd : intervalRight R N r₁ ≤ intervalLeft R N r₂ := by
    unfold intervalRight intervalLeft; nlinarith
  linarith [h1.2.2, h2.2.1]

private noncomputable def activeCells (S : Set (Euc 1)) (R : ℝ) (N : ℕ) : Finset (Fin N) :=
  Finset.univ.filter (fun r : Fin N => 0 < (volume (cellOpen S R N r)).toReal)

private noncomputable def activeEmb (S : Set (Euc 1)) (R : ℝ) (N : ℕ) :
    Fin (activeCells S R N).card ↪o Fin N :=
  (activeCells S R N).orderEmbOfFin rfl

private noncomputable def activeCell (S : Set (Euc 1)) (R : ℝ) (N : ℕ)
    (i : Fin (activeCells S R N).card) : Set (Euc 1) :=
  cellOpen S R N (activeEmb S R N i)

private lemma isOpen_activeCell {S : Set (Euc 1)} (hS : IsOpen S) (R : ℝ) (N : ℕ)
    (i : Fin (activeCells S R N).card) : IsOpen (activeCell S R N i) :=
  isOpen_cellOpen hS R N (activeEmb S R N i)

private lemma activeCell_vol_pos {S : Set (Euc 1)} (R : ℝ) (N : ℕ)
    (i : Fin (activeCells S R N).card) :
    0 < (volume (activeCell S R N i)).toReal := by
  have hmem : activeEmb S R N i ∈ activeCells S R N :=
    Finset.orderEmbOfFin_mem (activeCells S R N) rfl i
  exact (Finset.mem_filter.mp hmem).2

private lemma activeCell_vol_lt_top {S : Set (Euc 1)} (hS_fin : volume S < ⊤) (R : ℝ) (N : ℕ)
    (i : Fin (activeCells S R N).card) :
    volume (activeCell S R N i) < ⊤ :=
  lt_of_le_of_lt (measure_mono Set.inter_subset_left) hS_fin

private noncomputable def cellBasisFun (S : Set (Euc 1)) (R : ℝ) (N : ℕ)
    (i : Fin (activeCells S R N).card) (y : Euc 1) : ℝ :=
  (activeCell S R N i).indicator (fun _ => (Real.sqrt (volume (activeCell S R N i)).toReal)⁻¹) y

private lemma cellBasisFun_memLp {S : Set (Euc 1)} (hS_open : IsOpen S) (hS_fin : volume S < ⊤)
    (R : ℝ) (N : ℕ) (i : Fin (activeCells S R N).card) :
    MemLp (cellBasisFun S R N i) 2 (volume : Measure (Euc 1)) :=
  memLp_indicator_const 2 (isOpen_activeCell hS_open R N i).measurableSet.nullMeasurableSet _
    (Or.inr (activeCell_vol_lt_top hS_fin R N i).ne)

private noncomputable def cellBasis {S : Set (Euc 1)} (hS_open : IsOpen S) (hS_fin : volume S < ⊤)
    (R : ℝ) (N : ℕ) (i : Fin (activeCells S R N).card) : L2Section 1 S :=
  ⟨(cellBasisFun_memLp hS_open hS_fin R N i).toLp (cellBasisFun S R N i), by
    filter_upwards [MemLp.coeFn_toLp (cellBasisFun_memLp hS_open hS_fin R N i)] with y hy hyS
    rw [hy]; unfold cellBasisFun
    have hnot : y ∉ activeCell S R N i := fun h => hyS h.1
    exact Set.indicator_of_notMem hnot _⟩

private lemma cellBasis_coeFn {S : Set (Euc 1)} (hS_open : IsOpen S) (hS_fin : volume S < ⊤)
    (R : ℝ) (N : ℕ) (i : Fin (activeCells S R N).card) :
    ((cellBasis hS_open hS_fin R N i : L2Section 1 S) : Euc 1 → ℝ) =ᵐ[volume]
      cellBasisFun S R N i :=
  MemLp.coeFn_toLp (cellBasisFun_memLp hS_open hS_fin R N i)

private lemma real_inner_smul_left_L2Section {S : Set (Euc 1)} (r : ℝ) (f g : L2Section 1 S) :
    ⟪r • f, g⟫ = r * ⟪f, g⟫ :=
  real_inner_smul_left (f : L2Plane 1) (g : L2Plane 1) r

private lemma real_inner_smul_right_L2Section {S : Set (Euc 1)} (r : ℝ) (f g : L2Section 1 S) :
    ⟪f, r • g⟫ = r * ⟪f, g⟫ :=
  real_inner_smul_right (f : L2Plane 1) (g : L2Plane 1) r

private lemma cellBasis_orthonormal {S : Set (Euc 1)} (hS_open : IsOpen S) (hS_fin : volume S < ⊤)
    {R : ℝ} (hR : 0 < R) (N : ℕ) (i j : Fin (activeCells S R N).card) :
    ⟪cellBasis hS_open hS_fin R N i, cellBasis hS_open hS_fin R N j⟫ = if i = j then 1 else 0 := by
  rw [inner_L2Section_eq]
  have hae : (fun y : Euc 1 => ((cellBasis hS_open hS_fin R N i : L2Section 1 S) : Euc 1 → ℝ) y *
      ((cellBasis hS_open hS_fin R N j : L2Section 1 S) : Euc 1 → ℝ) y) =ᵐ[volume]
      fun y => cellBasisFun S R N i y * cellBasisFun S R N j y := by
    filter_upwards [cellBasis_coeFn hS_open hS_fin R N i, cellBasis_coeFn hS_open hS_fin R N j]
      with y hi hj
    rw [hi, hj]
  rw [integral_congr_ae hae]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]
    have hprod : (fun y => cellBasisFun S R N i y * cellBasisFun S R N i y) =
        (activeCell S R N i).indicator (fun _ => ((volume (activeCell S R N i)).toReal)⁻¹) := by
      ext y; unfold cellBasisFun
      by_cases hy : y ∈ activeCell S R N i
      · simp only [Set.indicator_of_mem hy]
        rw [← mul_inv, Real.mul_self_sqrt (activeCell_vol_pos R N i).le]
      · simp [hy]
    rw [hprod, integral_indicator_const _ (isOpen_activeCell hS_open R N i).measurableSet,
      smul_eq_mul, Measure.real, mul_inv_cancel₀ (activeCell_vol_pos R N i).ne']
  · simp only [hij, ↓reduceIte]
    have hdisj : Disjoint (activeCell S R N i) (activeCell S R N j) := by
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact cellOpen_disjoint hR ((activeEmb S R N).strictMono hlt)
      · exact (cellOpen_disjoint hR ((activeEmb S R N).strictMono hgt)).symm
    have hzero : ∀ y, cellBasisFun S R N i y * cellBasisFun S R N j y = 0 := fun y => by
      unfold cellBasisFun
      by_cases hy : y ∈ activeCell S R N i
      · have hy' : y ∉ activeCell S R N j := Set.disjoint_left.mp hdisj hy
        simp [hy, hy']
      · simp [hy]
    simp [hzero]

private noncomputable def cellEmbedCLM {S : Set (Euc 1)} (hS_open : IsOpen S) (hS_fin : volume S < ⊤)
    {R : ℝ} (hR : 0 < R) (N : ℕ) :
    Euc (activeCells S R N).card →L[ℝ] L2Section 1 S :=
  LinearMap.mkContinuous
    { toFun := fun x => ∑ i, x i • cellBasis hS_open hS_fin R N i
      map_add' := fun x y => by
        simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
    1
    (fun x => by
      rw [one_mul]
      have hsq : ‖∑ i, x i • cellBasis hS_open hS_fin R N i‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, sum_inner, EuclideanSpace.real_norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [inner_sum, Finset.sum_eq_single i]
        · rw [real_inner_smul_left_L2Section, real_inner_smul_right_L2Section,
            cellBasis_orthonormal hS_open hS_fin hR N i i, if_pos rfl]; ring
        · intro j _ hji
          rw [real_inner_smul_left_L2Section, real_inner_smul_right_L2Section,
            cellBasis_orthonormal hS_open hS_fin hR N i j, if_neg hji.symm, mul_zero, mul_zero]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      exact le_of_eq ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq))

private lemma cellEmbedCLM_norm_le {S : Set (Euc 1)} (hS_open : IsOpen S) (hS_fin : volume S < ⊤)
    {R : ℝ} (hR : 0 < R) (N : ℕ) :
    ‖cellEmbedCLM hS_open hS_fin hR N‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private lemma cellEmbedCLM_adjoint_apply {S : Set (Euc 1)} (hS_open : IsOpen S) (hS_fin : volume S < ⊤)
    {R : ℝ} (hR : 0 < R) (N : ℕ) (f : L2Section 1 S) (i : Fin (activeCells S R N).card) :
    ((cellEmbedCLM hS_open hS_fin hR N).adjoint f) i = ⟪cellBasis hS_open hS_fin R N i, f⟫ := by
  let b := EuclideanSpace.basisFun (Fin (activeCells S R N).card) ℝ
  have h1 : ((cellEmbedCLM hS_open hS_fin hR N).adjoint f) i =
      ⟪b i, (cellEmbedCLM hS_open hS_fin hR N).adjoint f⟫ := by
    rw [PiLp.inner_apply, Finset.sum_eq_single i]
    · simp [b, EuclideanSpace.basisFun_apply]
    · intro k _ hki; simp [b, EuclideanSpace.basisFun_apply, hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [h1, ContinuousLinearMap.adjoint_inner_right]
  congr 1
  change ∑ k, (b i) k • cellBasis hS_open hS_fin R N k = cellBasis hS_open hS_fin R N i
  rw [Finset.sum_eq_single i]
  · simp [b, EuclideanSpace.basisFun_apply]
  · intro k _ hki; simp [b, EuclideanSpace.basisFun_apply, hki]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma cellEmbedCLM_adjoint_comp_self {S : Set (Euc 1)} (hS_open : IsOpen S) (hS_fin : volume S < ⊤)
    {R : ℝ} (hR : 0 < R) (N : ℕ) :
    (cellEmbedCLM hS_open hS_fin hR N).adjoint.comp (cellEmbedCLM hS_open hS_fin hR N) =
      ContinuousLinearMap.id ℝ _ := by
  ext x i
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
  rw [cellEmbedCLM_adjoint_apply]
  change ⟪cellBasis hS_open hS_fin R N i, ∑ k, x k • cellBasis hS_open hS_fin R N k⟫ = x i
  rw [inner_sum, Finset.sum_eq_single i]
  · rw [real_inner_smul_right_L2Section, cellBasis_orthonormal hS_open hS_fin hR N i i, if_pos rfl, mul_one]
  · intro k _ hki
    rw [real_inner_smul_right_L2Section, cellBasis_orthonormal hS_open hS_fin hR N i k, if_neg hki.symm, mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private noncomputable def cellProjCLM {S : Set (Euc 1)} (hS_open : IsOpen S) (hS_fin : volume S < ⊤)
    {R : ℝ} (hR : 0 < R) (N : ℕ) :
    L2Section 1 S →L[ℝ] L2Section 1 S :=
  (cellEmbedCLM hS_open hS_fin hR N).comp (cellEmbedCLM hS_open hS_fin hR N).adjoint

private lemma cellProjCLM_norm_le {S : Set (Euc 1)} (hS_open : IsOpen S) (hS_fin : volume S < ⊤)
    {R : ℝ} (hR : 0 < R) (N : ℕ) :
    ‖cellProjCLM hS_open hS_fin hR N‖ ≤ 1 := by
  have h1 := cellEmbedCLM_norm_le hS_open hS_fin hR N
  have h2 : ‖(cellEmbedCLM hS_open hS_fin hR N).adjoint‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]; exact h1
  calc ‖cellProjCLM hS_open hS_fin hR N‖
      ≤ ‖cellEmbedCLM hS_open hS_fin hR N‖ * ‖(cellEmbedCLM hS_open hS_fin hR N).adjoint‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * 1 := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

private lemma cellProjCLM_symm {S : Set (Euc 1)} (hS_open : IsOpen S) (hS_fin : volume S < ⊤)
    {R : ℝ} (hR : 0 < R) (N : ℕ) (f g : L2Section 1 S) :
    ⟪cellProjCLM hS_open hS_fin hR N f, g⟫ = ⟪f, cellProjCLM hS_open hS_fin hR N g⟫ := by
  unfold cellProjCLM
  simp only [ContinuousLinearMap.comp_apply]
  rw [← ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_left]

/-- Strong convergence `cellProjCLM (N + 1) f → f` in `L2Section 1 S`. -/
private lemma tendsto_cellProjCLM {S : Set (Euc 1)} (hS_open : IsOpen S) (hS_fin : volume S < ⊤)
    {R : ℝ} (hR : 0 < R) (hS_bd : ∀ y ∈ S, |y 0| < R) (f : L2Section 1 S) :
    Tendsto (fun N : ℕ => cellProjCLM hS_open hS_fin hR (N + 1) f) atTop (𝓝 f) := by
  -- First prove convergence on smooth compactly supported φ : TestFnPlane 1 S!
  have htest : ∀ φ : TestFnPlane 1 S,
      Tendsto (fun N : ℕ => cellProjCLM hS_open hS_fin hR (N + 1) (toL2Section φ))
        atTop (𝓝 (toL2Section φ)) := by
    intro φ
    rw [Metric.tendsto_atTop]
    intro ε hε
    set η : ℝ := ε / (Real.sqrt (volume S).toReal + 1)
    have hη_pos : 0 < η := by positivity
    have huc : UniformContinuous φ.toFun :=
      φ.hasCompactSupport.uniformContinuous_of_continuous φ.contDiff.continuous
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp huc η hη_pos
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * R / δ)
    refine ⟨N₀, fun N hN => ?_⟩
    set M : ℕ := N + 1
    have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
    have hstep_lt : 2 * R / (M : ℝ) < δ := by
      have h1 : (N₀ : ℝ) < (M : ℝ) := by
        have : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        dsimp [M]; push_cast; linarith
      have h2 := lt_trans hN₀ h1
      exact (div_lt_iff₀ hM_pos).mpr (by have := (div_lt_iff₀ hδ_pos).mp h2; linarith)
    -- Volume of S \ ⋃ i, activeCell S R M i is 0!
    have hnull_rem : volume (S \ ⋃ i : Fin (activeCells S R M).card, activeCell S R M i) = 0 := by
      let gridPts : Set (Euc 1) := ⋃ r : Fin M, euc1MeasEquiv ⁻¹' {intervalLeft R M r}
      let nullCells : Set (Euc 1) :=
        ⋃ r ∈ Finset.univ.filter (fun r : Fin M => (volume (cellOpen S R M r)).toReal = 0),
          cellOpen S R M r
      have hsub : S \ ⋃ i : Fin (activeCells S R M).card, activeCell S R M i ⊆ gridPts ∪ nullCells := by
        intro y ⟨hyS, hyU⟩
        have hyR : -R < y 0 ∧ y 0 < R := abs_lt.mp (hS_bd y hyS)
        set step : ℝ := 2 * R / (M : ℝ)
        have hstep_pos : 0 < step := by positivity
        set t : ℝ := (y 0 + R) / step
        have ht0 : 0 < t := div_pos (by linarith) hstep_pos
        have htM : t < (M : ℝ) := by
          dsimp [t, step]
          rw [div_lt_iff₀ (by positivity)]
          have h1 : (M : ℝ) * (2 * R / (M : ℝ)) = 2 * R := by field_simp [hM_pos.ne']
          linarith
        let k : ℕ := Nat.floor t
        have hk_lt : k < M := (Nat.floor_lt ht0.le).mpr htM
        let r : Fin M := ⟨k, hk_lt⟩
        have hleft : intervalLeft R M r ≤ y 0 := by
          unfold intervalLeft; dsimp [r]
          have hfl : (k : ℝ) ≤ t := Nat.floor_le ht0.le
          have h1 := mul_le_mul_of_nonneg_right hfl hstep_pos.le
          have h2 : t * step = y 0 + R := div_mul_cancel₀ _ hstep_pos.ne'
          linarith
        have hright : y 0 < intervalRight R M r := by
          unfold intervalRight; dsimp [r]
          have hfl : t < (k : ℝ) + 1 := Nat.lt_floor_add_one t
          have h1 := mul_lt_mul_of_pos_right hfl hstep_pos
          have h2 : t * step = y 0 + R := div_mul_cancel₀ _ hstep_pos.ne'
          linarith
        rcases eq_or_lt_of_le hleft with heq | hlt_l
        · left; exact Set.mem_iUnion.mpr ⟨r, by simpa [euc1MeasEquiv_apply] using heq.symm⟩
        · have hycell : y ∈ cellOpen S R M r := ⟨hyS, hlt_l, hright⟩
          by_cases hact : r ∈ activeCells S R M
          · exfalso; apply hyU
            have hact' : r ∈ Set.range ((activeCells S R M).orderEmbOfFin rfl) := by
              rw [Finset.range_orderEmbOfFin]; exact hact
            obtain ⟨i, hi⟩ := hact'
            exact Set.mem_iUnion.mpr ⟨i, by simpa [activeCell, activeEmb, hi] using hycell⟩
          · right
            have hv0 : (volume (cellOpen S R M r)).toReal = 0 := by
              simp only [activeCells, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hact
              exact le_antisymm hact ENNReal.toReal_nonneg
            exact Set.mem_iUnion₂.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0⟩, hycell⟩
      refine measure_mono_null hsub (measure_union_null ?_ ?_)
      · refine measure_iUnion_null fun r => ?_
        rw [volume_preserving_euc1MeasEquiv.measure_preimage (MeasurableSet.singleton _).nullMeasurableSet]
        exact Real.volume_singleton
      · refine (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr fun r hr => ?_
        have hv0 : (volume (cellOpen S R M r)).toReal = 0 := (Finset.mem_filter.mp hr).2
        have hvfin : volume (cellOpen S R M r) ≠ ⊤ :=
          (lt_of_le_of_lt (measure_mono Set.inter_subset_left) hS_fin).ne
        exact (ENNReal.toReal_eq_zero_iff _).mp hv0 |>.resolve_right hvfin
    -- Compute the a.e. value of P_M (toL2Section φ)
    let Pφ : L2Section 1 S := cellProjCLM hS_open hS_fin hR M (toL2Section φ)
    have hPφ_ae : (Pφ : Euc 1 → ℝ) =ᵐ[volume]
        fun y => ∑ i : Fin (activeCells S R M).card,
          ⟪cellBasis hS_open hS_fin R M i, toL2Section φ⟫ * cellBasisFun S R M i y := by
      have hsum_eq : Pφ = ∑ i : Fin (activeCells S R M).card,
          ⟪cellBasis hS_open hS_fin R M i, toL2Section φ⟫ • cellBasis hS_open hS_fin R M i := by
        dsimp only [Pφ, cellProjCLM]; simp only [ContinuousLinearMap.comp_apply]
        change ∑ i, ((cellEmbedCLM hS_open hS_fin hR M).adjoint (toL2Section φ)) i •
          cellBasis hS_open hS_fin R M i = _
        refine Finset.sum_congr rfl fun i _ => by rw [cellEmbedCLM_adjoint_apply]
      have h1 : ∀ (s : Finset (Fin (activeCells S R M).card)),
          ((∑ i ∈ s, ⟪cellBasis hS_open hS_fin R M i, toL2Section φ⟫ •
              cellBasis hS_open hS_fin R M i : L2Section 1 S) : Euc 1 → ℝ) =ᵐ[volume]
          fun y => ∑ i ∈ s, ⟪cellBasis hS_open hS_fin R M i, toL2Section φ⟫ * cellBasisFun S R M i y := by
        intro s; induction s using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty]
          filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure (Euc 1))] with y hy
          exact hy
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha]
          have hadd := Lp.coeFn_add
            ((⟪cellBasis hS_open hS_fin R M a, toL2Section φ⟫ • cellBasis hS_open hS_fin R M a : L2Section 1 S) : L2Plane 1)
            ((∑ i ∈ s, ⟪cellBasis hS_open hS_fin R M i, toL2Section φ⟫ • cellBasis hS_open hS_fin R M i : L2Section 1 S) : L2Plane 1)
          have hsmul := Lp.coeFn_smul ⟪cellBasis hS_open hS_fin R M a, toL2Section φ⟫
            ((cellBasis hS_open hS_fin R M a : L2Section 1 S) : L2Plane 1)
          have hbase := cellBasis_coeFn hS_open hS_fin R M a
          filter_upwards [hadd, hsmul, hbase, ih] with y hy_add hy_smul hy_base hy_ih
          rw [Finset.sum_insert ha, Submodule.coe_add, hy_add, Pi.add_apply,
            Submodule.coe_smul, hy_smul, Pi.smul_apply, smul_eq_mul, hy_ih, hy_base]
      rw [hsum_eq]; exact h1 Finset.univ
    -- Compute inner product ⟪cellBasis i, toL2Section φ⟫!
    have hcoeff : ∀ i : Fin (activeCells S R M).card,
        ⟪cellBasis hS_open hS_fin R M i, toL2Section φ⟫ =
        (Real.sqrt (volume (activeCell S R M i)).toReal)⁻¹ *
          ∫ y' in activeCell S R M i, φ.toFun y' := by
      intro i
      rw [inner_L2Section_eq]
      have hae : (fun y : Euc 1 => ((cellBasis hS_open hS_fin R M i : L2Section 1 S) : Euc 1 → ℝ) y *
          ((toL2Section φ : L2Section 1 S) : Euc 1 → ℝ) y) =ᵐ[volume]
          (activeCell S R M i).indicator
            (fun y => (Real.sqrt (volume (activeCell S R M i)).toReal)⁻¹ * φ.toFun y) := by
        filter_upwards [cellBasis_coeFn hS_open hS_fin R M i, toL2Section_coeFn φ] with y hb hφ
        rw [hb, hφ]; unfold cellBasisFun
        by_cases hy : y ∈ activeCell S R M i
        · simp [hy]
        · simp [hy]
      rw [integral_congr_ae hae, integral_indicator (isOpen_activeCell hS_open R M i).measurableSet,
        integral_const_mul]
    -- Pointwise a.e. bound |Pφ y - φ y| ≤ η on S and 0 outside S!
    have hdiff_ae : ∀ᵐ y ∂volume,
        ((Pφ : Euc 1 → ℝ) y - (toL2Section φ : Euc 1 → ℝ) y) ^ 2 ≤ S.indicator (fun _ => η ^ 2) y := by
      have hnull_ae : ∀ᵐ y ∂volume, y ∉ S \ ⋃ i : Fin (activeCells S R M).card, activeCell S R M i :=
        compl_mem_ae_iff.mpr (by simpa using hnull_rem)
      filter_upwards [hPφ_ae, toL2Section_coeFn φ, hnull_ae] with y hPy hφy hnotrem
      rw [hPy, hφy]
      by_cases hyS : y ∈ S
      · rw [Set.indicator_of_mem hyS]
        have hyU : y ∈ ⋃ i : Fin (activeCells S R M).card, activeCell S R M i := by
          by_contra hno; exact hnotrem ⟨hyS, hno⟩
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hyU
        have hsum_i : ∑ j : Fin (activeCells S R M).card,
            ⟪cellBasis hS_open hS_fin R M j, toL2Section φ⟫ * cellBasisFun S R M j y =
            ((volume (activeCell S R M i)).toReal)⁻¹ * ∫ y' in activeCell S R M i, φ.toFun y' := by
          rw [Finset.sum_eq_single i]
          · rw [hcoeff i]; unfold cellBasisFun
            rw [Set.indicator_of_mem hi]
            have hsq_inv : (Real.sqrt (volume (activeCell S R M i)).toReal)⁻¹ *
                (Real.sqrt (volume (activeCell S R M i)).toReal)⁻¹ =
                ((volume (activeCell S R M i)).toReal)⁻¹ := by
              rw [← mul_inv, Real.mul_self_sqrt (activeCell_vol_pos R M i).le]
            linear_combination (∫ y' in activeCell S R M i, φ.toFun y') * hsq_inv
          · intro j _ hji
            have hdisj : Disjoint (activeCell S R M i) (activeCell S R M j) := by
              rcases lt_or_gt_of_ne hji with hlt | hgt
              · exact (cellOpen_disjoint hR ((activeEmb S R M).strictMono hlt)).symm
              · exact cellOpen_disjoint hR ((activeEmb S R M).strictMono hgt)
            have hj : y ∉ activeCell S R M j := Set.disjoint_left.mp hdisj hi
            simp [cellBasisFun, hj]
          · intro hni; exact absurd (Finset.mem_univ i) hni
        rw [hsum_i]
        have hvol_pos : 0 < (volume (activeCell S R M i)).toReal := activeCell_vol_pos R M i
        have hsub_avg : ((volume (activeCell S R M i)).toReal)⁻¹ * (∫ y' in activeCell S R M i, φ.toFun y') - φ.toFun y =
            ((volume (activeCell S R M i)).toReal)⁻¹ * ∫ y' in activeCell S R M i, (φ.toFun y' - φ.toFun y) := by
          have hint_φ : IntegrableOn φ.toFun (activeCell S R M i) :=
            (φ.contDiff.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).integrableOn
          have hint_c : IntegrableOn (fun _ : Euc 1 => φ.toFun y) (activeCell S R M i) :=
            integrableOn_const (activeCell_vol_lt_top hS_fin R M i).ne (by simp)
          rw [integral_sub hint_φ hint_c, setIntegral_const, smul_eq_mul, Measure.real, mul_sub]
          field_simp [hvol_pos.ne']
        rw [hsub_avg, ← sq_abs]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        rw [abs_mul, abs_of_pos (inv_pos.mpr hvol_pos)]
        have hpt : ∀ y' ∈ activeCell S R M i, |φ.toFun y' - φ.toFun y| ≤ η := fun y' hy' => by
          have hdist : dist y' y < δ := by
            rw [dist_eq_norm, norm_euc1, PiLp.sub_apply]
            have h1 : intervalLeft R M (activeEmb S R M i) < y' 0 ∧ y' 0 < intervalRight R M (activeEmb S R M i) := hy'.2
            have h2 : intervalLeft R M (activeEmb S R M i) < y 0 ∧ y 0 < intervalRight R M (activeEmb S R M i) := hi.2
            have hwid : intervalRight R M (activeEmb S R M i) - intervalLeft R M (activeEmb S R M i) = 2 * R / (M : ℝ) := by
              unfold intervalRight intervalLeft; ring
            rw [abs_lt]; constructor <;> linarith
          exact (hδ hdist).le
        have hint_diff : IntegrableOn (fun y' : Euc 1 => φ.toFun y' - φ.toFun y) (activeCell S R M i) :=
          (φ.contDiff.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).integrableOn.sub
            (integrableOn_const (activeCell_vol_lt_top hS_fin R M i).ne (by simp))
        calc ((volume (activeCell S R M i)).toReal)⁻¹ * |∫ y' in activeCell S R M i, (φ.toFun y' - φ.toFun y)|
            ≤ ((volume (activeCell S R M i)).toReal)⁻¹ * ∫ y' in activeCell S R M i, |φ.toFun y' - φ.toFun y| :=
              mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (inv_pos.mpr hvol_pos).le
          _ ≤ ((volume (activeCell S R M i)).toReal)⁻¹ * ∫ _y' in activeCell S R M i, η :=
              mul_le_mul_of_nonneg_left
                (setIntegral_mono_on hint_diff.norm
                  (integrableOn_const (activeCell_vol_lt_top hS_fin R M i).ne (by simp))
                  (isOpen_activeCell hS_open R M i).measurableSet hpt)
                (inv_pos.mpr hvol_pos).le
          _ = η := by
              rw [setIntegral_const, smul_eq_mul, Measure.real]; field_simp [hvol_pos.ne']
      · rw [Set.indicator_of_notMem hyS]
        have hzero : ∀ i : Fin (activeCells S R M).card, cellBasisFun S R M i y = 0 := fun i => by
          have hnot : y ∉ activeCell S R M i := fun h => hyS h.1
          exact Set.indicator_of_notMem hnot _
        have hφ0 : φ.toFun y = 0 := by
          by_contra hne; exact hyS (φ.tsupport_subset (subset_closure hne))
        simp [hzero, hφ0]
    rw [dist_eq_norm]
    have hsq : ‖Pφ - toL2Section φ‖ ^ 2 ≤ (volume S).toReal * η ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_L2Section_eq]
      have hae_sub : (fun y : Euc 1 => ((Pφ - toL2Section φ : L2Section 1 S) : Euc 1 → ℝ) y *
          ((Pφ - toL2Section φ : L2Section 1 S) : Euc 1 → ℝ) y) =ᵐ[volume]
          fun y => ((Pφ : Euc 1 → ℝ) y - (toL2Section φ : Euc 1 → ℝ) y) ^ 2 := by
        filter_upwards [Lp.coeFn_sub (Pφ : L2Plane 1) (toL2Section φ : L2Plane 1)] with y hy
        rw [Submodule.coe_sub, hy, Pi.sub_apply, sq]
      rw [integral_congr_ae hae_sub]
      have hint_lhs : Integrable (fun y : Euc 1 => ((Pφ : Euc 1 → ℝ) y - (toL2Section φ : Euc 1 → ℝ) y) ^ 2) :=
        ((Lp.memLp ((Pφ : L2Plane 1) - (toL2Section φ : L2Plane 1))).integrable_mul
          (Lp.memLp ((Pφ : L2Plane 1) - (toL2Section φ : L2Plane 1)))).congr (by
            filter_upwards [Lp.coeFn_sub (Pφ : L2Plane 1) (toL2Section φ : L2Plane 1)] with y hy
            simp only [Pi.mul_apply, hy, Pi.sub_apply, sq])
      have hint_rhs : Integrable (S.indicator fun _ : Euc 1 => η ^ 2) :=
        (integrableOn_const hS_fin.ne (by simp)).integrable_indicator hS_open.measurableSet
      calc ∫ y : Euc 1, ((Pφ : Euc 1 → ℝ) y - (toL2Section φ : Euc 1 → ℝ) y) ^ 2
          ≤ ∫ y : Euc 1, S.indicator (fun _ => η ^ 2) y := integral_mono_ae hint_lhs hint_rhs hdiff_ae
        _ = (volume S).toReal * η ^ 2 := by
            rw [integral_indicator_const _ hS_open.measurableSet, smul_eq_mul, Measure.real]
    have hlt : (volume S).toReal * η ^ 2 < ε ^ 2 := by
      have h1 : Real.sqrt (volume S).toReal * η < ε := by
        dsimp [η]
        have hd : 0 < Real.sqrt (volume S).toReal + 1 := by positivity
        rw [mul_div_assoc', div_lt_iff₀ hd]
        nlinarith [Real.sqrt_nonneg (volume S).toReal]
      have hsq1 : (Real.sqrt (volume S).toReal * η) ^ 2 < ε ^ 2 :=
        pow_lt_pow_left₀ h1 (mul_nonneg (Real.sqrt_nonneg _) hη_pos.le) two_ne_zero
      rwa [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg] at hsq1
    nlinarith [norm_nonneg (Pφ - toL2Section φ)]
  -- Extend from TestFnPlane 1 S to all f : L2Section 1 S by density + ‖P_M‖ ≤ 1!
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨φ, _, hφ⟩ := exists_testFnPlane_approx hS_open f (ε := ε / 3) (by positivity)
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp (htest φ)) (ε / 3) (by positivity)
  refine ⟨N₀, fun N hN => ?_⟩
  rw [dist_eq_norm]
  set P := cellProjCLM hS_open hS_fin hR (N + 1)
  have hdec : P f - f = P (f - toL2Section φ) + (P (toL2Section φ) - toL2Section φ) + (toL2Section φ - f) := by
    rw [map_sub]; abel
  rw [hdec]
  have h1 : ‖P (f - toL2Section φ)‖ ≤ ‖toL2Section φ - f‖ := by
    calc ‖P (f - toL2Section φ)‖ ≤ ‖P‖ * ‖f - toL2Section φ‖ := P.le_opNorm _
      _ ≤ 1 * ‖f - toL2Section φ‖ :=
          mul_le_mul_of_nonneg_right (cellProjCLM_norm_le hS_open hS_fin hR (N + 1)) (norm_nonneg _)
      _ = ‖toL2Section φ - f‖ := by rw [one_mul, norm_sub_rev]
  have h2 : ‖P (toL2Section φ) - toL2Section φ‖ < ε / 3 := by
    simpa [dist_eq_norm] using hN₀ N hN
  calc ‖P (f - toL2Section φ) + (P (toL2Section φ) - toL2Section φ) + (toL2Section φ - f)‖
      ≤ ‖P (f - toL2Section φ)‖ + ‖P (toL2Section φ) - toL2Section φ‖ + ‖toL2Section φ - f‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-- Helper: `inclusionL2` maps `toL2Section f` to `toL2Section` of the lifted `TestFnPlane`. -/
private lemma inclusionL2_toL2Section {S₁ S₂ : Set (Euc 1)} (h : S₁ ⊆ S₂) (f : TestFnPlane 1 S₁) :
    inclusionL2 h (toL2Section f) =
      toL2Section (⟨f.toFun, f.contDiff, f.hasCompactSupport, f.tsupport_subset.trans h⟩ : TestFnPlane 1 S₂) := by
  ext1; apply Lp.ext
  let f' : TestFnPlane 1 S₂ := ⟨f.toFun, f.contDiff, f.hasCompactSupport, f.tsupport_subset.trans h⟩
  exact (toL2Section_coeFn f).trans (toL2Section_coeFn f').symm

/-- **Parts (a) and (c) of Theorem 6.1**: Domain monotonicity, free-slab upper bound, energy
monotonicity, and energy log-convexity of singular value products `𝒫_n` in dimension `k = 1`. -/
theorem planar_singProd_ordered {l E₀ E₁ : ℝ} (hl : 0 < l)
    (hE₀ : E₀ < Real.pi ^ 2 / l ^ 2) (hE₁ : E₁ < Real.pi ^ 2 / l ^ 2)
    {O O' : Set (SlabPoint 1)} (hO : IsBoundedOpenSlab 1 l O) (hO' : IsBoundedOpenSlab 1 l O')
    (hOO' : O ⊆ O') (n : ℕ) :
    singProd (transmissionOp 1 E₀ l O) n ≤ singProd (restrictedTransmissionOp 1 E₀ l O O' hOO') n ∧
    singProd (restrictedTransmissionOp 1 E₀ l O O' hOO') n ≤ singProd (fullSlabRestrictionOp 1 E₀ l O) n ∧
    (E₀ ≤ E₁ → singProd (transmissionOp 1 E₀ l O) n ≤ singProd (transmissionOp 1 E₁ l O) n) ∧
    (∀ θ : ℝ, 0 < θ → θ < 1 →
      singProd (transmissionOp 1 ((1 - θ) * E₀ + θ * E₁) l O) n ≤
        (singProd (transmissionOp 1 E₀ l O) n) ^ (1 - θ) *
        (singProd (transmissionOp 1 E₁ l O) n) ^ θ) := by
  obtain ⟨hS0_open, hS0_fin⟩ := sectionAt_isOpen_and_finite hO ⟨le_rfl, hl.le⟩
  obtain ⟨hSl_open, hSl_fin⟩ := sectionAt_isOpen_and_finite hO ⟨hl.le, le_rfl⟩
  obtain ⟨R₀, hR₀_pos, hR₀⟩ := exists_slab_y_bound hO
  set R : ℝ := R₀ + 1
  have hR_pos : 0 < R := by linarith
  have hS0_bd : ∀ y ∈ sectionAt O 0, |y 0| < R := fun y hy =>
    (hR₀ (0, y) hy le_rfl hl.le).trans_lt (by linarith)
  have hSl_bd : ∀ y ∈ sectionAt O l, |y 0| < R := fun y hy =>
    (hR₀ (l, y) hy hl.le le_rfl).trans_lt (by linarith)
  -- For any operator X : L²(S_0) →L L²(S_l) and any M ≥ 1, relate singProd of its interval
  -- compression to the operator norm of its n-th compound matrix!
  let P₀ (M : ℕ) := cellProjCLM hS0_open hS0_fin hR_pos M
  let Pₗ (M : ℕ) := cellProjCLM hSl_open hSl_fin hR_pos M
  let Mat (M : ℕ) (X : L2Section 1 (sectionAt O 0) →L[ℝ] L2Section 1 (sectionAt O l)) :
      Matrix (Fin (activeCells (sectionAt O l) R M).card) (Fin (activeCells (sectionAt O 0) R M).card) ℝ :=
    Matrix.of fun r s => ⟪cellBasis hSl_open hSl_fin R M r, X (cellBasis hS0_open hS0_fin R M s)⟫
  have hcomp_singProd : ∀ (M : ℕ) (X : L2Section 1 (sectionAt O 0) →L[ℝ] L2Section 1 (sectionAt O l)),
      singProd ((Pₗ M).comp (X.comp (P₀ M))) n =
        ‖(Matrix.toEuclideanLin (compoundMatrix (Mat M X) n)).toContinuousLinearMap‖ := by
    intro M X
    let V₀ := cellEmbedCLM hS0_open hS0_fin hR_pos M
    let Vₗ := cellEmbedCLM hSl_open hSl_fin hR_pos M
    let L_M : Euc (activeCells (sectionAt O 0) R M).card →L[ℝ] Euc (activeCells (sectionAt O l) R M).card :=
      (Matrix.toEuclideanLin (Mat M X)).toContinuousLinearMap
    have hLM_eq : L_M = Vₗ.adjoint.comp (X.comp V₀) := by
      ext x r
      simp only [ContinuousLinearMap.comp_apply]
      rw [cellEmbedCLM_adjoint_apply]
      change (Mat M X *ᵥ x.ofLp) r = ⟪cellBasis hSl_open hSl_fin R M r, X (∑ s, x s • cellBasis hS0_open hS0_fin R M s)⟫
      rw [map_sum, inner_sum]
      simp only [Matrix.mulVec, dotProduct, Mat, Matrix.of_apply]
      refine Finset.sum_congr rfl fun s _ => by rw [map_smul, real_inner_smul_right_L2Section, mul_comm]
    have hcomp_eq : (Pₗ M).comp (X.comp (P₀ M)) = Vₗ.comp (L_M.comp V₀.adjoint) := by
      rw [hLM_eq]; ext f; simp [P₀, Pₗ, cellProjCLM, V₀, Vₗ]
    have hLM_back : L_M = Vₗ.adjoint.comp (((Pₗ M).comp (X.comp (P₀ M))).comp V₀) := by
      rw [hcomp_eq]
      have h1 : Vₗ.adjoint.comp ((Vₗ.comp (L_M.comp V₀.adjoint)).comp V₀) =
          (Vₗ.adjoint.comp Vₗ).comp (L_M.comp (V₀.adjoint.comp V₀)) := by ext x; simp
      rw [h1, cellEmbedCLM_adjoint_comp_self, cellEmbedCLM_adjoint_comp_self]
      ext x; simp
    have hV0_n : ‖V₀‖ ≤ 1 := cellEmbedCLM_norm_le hS0_open hS0_fin hR_pos M
    have hVl_n : ‖Vₗ‖ ≤ 1 := cellEmbedCLM_norm_le hSl_open hSl_fin hR_pos M
    have hV0a_n : ‖V₀.adjoint‖ ≤ 1 := by rw [LinearIsometryEquiv.norm_map]; exact hV0_n
    have hVla_n : ‖Vₗ.adjoint‖ ≤ 1 := by rw [LinearIsometryEquiv.norm_map]; exact hVl_n
    have hsv_eq : ∀ j : ℕ, singularValue ((Pₗ M).comp (X.comp (P₀ M))) j = singularValue L_M j := fun j =>
      le_antisymm
        (hcomp_eq ▸ singularValue_comp_le_of_norm_le_one Vₗ L_M V₀.adjoint hVl_n hV0a_n j)
        (hLM_back ▸ singularValue_comp_le_of_norm_le_one Vₗ.adjoint ((Pₗ M).comp (X.comp (P₀ M))) V₀ hVla_n hV0_n j)
    have hsp : singProd ((Pₗ M).comp (X.comp (P₀ M))) n = singProd L_M n := by
      unfold singProd; exact Finset.prod_congr rfl fun j _ => hsv_eq j
    rw [hsp]
    exact singProd_matrix_eq_opNorm_compoundMatrix (Mat M X) n
  -- Prove all four inequalities at compression level M ≥ 1!
  have hM_ineq : ∀ M : ℕ, 1 ≤ M →
      let T₀ := transmissionOp 1 E₀ l O
      let T₁ := transmissionOp 1 E₁ l O
      let T' := restrictedTransmissionOp 1 E₀ l O O' hOO'
      let U := fullSlabRestrictionOp 1 E₀ l O
      singProd ((Pₗ M).comp (T₀.comp (P₀ M))) n ≤ singProd ((Pₗ M).comp (T'.comp (P₀ M))) n ∧
      singProd ((Pₗ M).comp (T'.comp (P₀ M))) n ≤ singProd ((Pₗ M).comp (U.comp (P₀ M))) n ∧
      (E₀ ≤ E₁ → singProd ((Pₗ M).comp (T₀.comp (P₀ M))) n ≤ singProd ((Pₗ M).comp (T₁.comp (P₀ M))) n) ∧
      (∀ θ : ℝ, 0 < θ → θ < 1 →
        singProd ((Pₗ M).comp ((transmissionOp 1 ((1 - θ) * E₀ + θ * E₁) l O).comp (P₀ M))) n ≤
          (singProd ((Pₗ M).comp (T₀.comp (P₀ M))) n) ^ (1 - θ) *
          (singProd ((Pₗ M).comp (T₁.comp (P₀ M))) n) ^ θ) := by
    intro M _ T₀ T₁ T' U
    -- Prove entrywise inequalities on compoundMatrix (Mat M ·) n!
    have hentry : ∀ (i : Fin (Fintype.card (Set.powersetCard (Fin (activeCells (sectionAt O l) R M).card) n)))
        (j : Fin (Fintype.card (Set.powersetCard (Fin (activeCells (sectionAt O 0) R M).card) n))),
        (∀ E : ℝ, E < Real.pi ^ 2 / l ^ 2 → 0 ≤ compoundMatrix (Mat M (transmissionOp 1 E l O)) n i j) ∧
        compoundMatrix (Mat M T₀) n i j ≤ compoundMatrix (Mat M T') n i j ∧
        compoundMatrix (Mat M T') n i j ≤ compoundMatrix (Mat M U) n i j ∧
        (E₀ ≤ E₁ → compoundMatrix (Mat M T₀) n i j ≤ compoundMatrix (Mat M T₁) n i j) ∧
        (∀ θ : ℝ, 0 < θ → θ < 1 →
          compoundMatrix (Mat M (transmissionOp 1 ((1 - θ) * E₀ + θ * E₁) l O)) n i j ≤
            (compoundMatrix (Mat M T₀) n i j) ^ (1 - θ) *
            (compoundMatrix (Mat M T₁) n i j) ^ θ) := by
      intro i j
      let fi : Fin n ↪o Fin (activeCells (sectionAt O l) R M).card :=
        Set.powersetCard.ofFinEmbEquiv.symm ((Fintype.equivFin _).symm i)
      let fj : Fin n ↪o Fin (activeCells (sectionAt O 0) R M).card :=
        Set.powersetCard.ofFinEmbEquiv.symm ((Fintype.equivFin _).symm j)
      -- Approximate each cellBasis on activeCell by nonnegative TestFnPlane supported in that open cell!
      have hex_f : ∀ (k : ℕ) (s : Fin n),
          ∃ φ : TestFnPlane 1 (sectionAt O 0),
            (∀ y, 0 ≤ φ.toFun y) ∧
            tsupport φ.toFun ⊆ activeCell (sectionAt O 0) R M (fj s) ∧
            ‖toL2Section φ - cellBasis hS0_open hS0_fin R M (fj s)‖ < 1 / ((k : ℝ) + 1) := by
        intro k s
        let A := activeCell (sectionAt O 0) R M (fj s)
        have hA_open : IsOpen A := isOpen_cellOpen hS0_open R M _
        have hA_sub : A ⊆ sectionAt O 0 := Set.inter_subset_left
        let eA : L2Section 1 A :=
          ⟨(cellBasisFun_memLp hS0_open hS0_fin R M (fj s)).toLp (cellBasisFun (sectionAt O 0) R M (fj s)), by
            filter_upwards [MemLp.coeFn_toLp (cellBasisFun_memLp hS0_open hS0_fin R M (fj s))] with y hy hyA
            rw [hy]; unfold cellBasisFun; exact Set.indicator_of_notMem hyA _⟩
        obtain ⟨ψ, hψ_nn, hψ_dist⟩ := exists_testFnPlane_approx hA_open eA (ε := 1 / ((k : ℝ) + 1)) (by positivity)
        have heA_nn : 0 ≤ᵐ[volume] (eA : Euc 1 → ℝ) := by
          filter_upwards [MemLp.coeFn_toLp (cellBasisFun_memLp hS0_open hS0_fin R M (fj s))] with y hy
          change 0 ≤ ((cellBasisFun_memLp hS0_open hS0_fin R M (fj s)).toLp _ : Euc 1 → ℝ) y
          rw [hy]; unfold cellBasisFun
          by_cases hyA : y ∈ A
          · simp [A, hyA]
          · simp [A, hyA]
        let φ : TestFnPlane 1 (sectionAt O 0) :=
          ⟨ψ.toFun, ψ.contDiff, ψ.hasCompactSupport, ψ.tsupport_subset.trans hA_sub⟩
        have hnorm_eq : ‖toL2Section φ - cellBasis hS0_open hS0_fin R M (fj s)‖ = ‖toL2Section ψ - eA‖ := by
          have h1 : toL2Section φ = inclusionL2 hA_sub (toL2Section ψ) :=
            (inclusionL2_toL2Section hA_sub ψ).symm
          have h2 : cellBasis hS0_open hS0_fin R M (fj s) = inclusionL2 hA_sub eA := rfl
          rw [h1, h2, ← map_sub]; rfl
        exact ⟨φ, hψ_nn heA_nn, ψ.tsupport_subset, hnorm_eq ▸ hψ_dist⟩
      have hex_g : ∀ (k : ℕ) (r : Fin n),
          ∃ ψ : TestFnPlane 1 (sectionAt O l),
            (∀ y, 0 ≤ ψ.toFun y) ∧
            tsupport ψ.toFun ⊆ activeCell (sectionAt O l) R M (fi r) ∧
            ‖toL2Section ψ - cellBasis hSl_open hSl_fin R M (fi r)‖ < 1 / ((k : ℝ) + 1) := by
        intro k r
        let A := activeCell (sectionAt O l) R M (fi r)
        have hA_open : IsOpen A := isOpen_cellOpen hSl_open R M _
        have hA_sub : A ⊆ sectionAt O l := Set.inter_subset_left
        let eA : L2Section 1 A :=
          ⟨(cellBasisFun_memLp hSl_open hSl_fin R M (fi r)).toLp (cellBasisFun (sectionAt O l) R M (fi r)), by
            filter_upwards [MemLp.coeFn_toLp (cellBasisFun_memLp hSl_open hSl_fin R M (fi r))] with y hy hyA
            rw [hy]; unfold cellBasisFun; exact Set.indicator_of_notMem hyA _⟩
        obtain ⟨ψ₀, hψ₀_nn, hψ₀_dist⟩ := exists_testFnPlane_approx hA_open eA (ε := 1 / ((k : ℝ) + 1)) (by positivity)
        have heA_nn : 0 ≤ᵐ[volume] (eA : Euc 1 → ℝ) := by
          filter_upwards [MemLp.coeFn_toLp (cellBasisFun_memLp hSl_open hSl_fin R M (fi r))] with y hy
          change 0 ≤ ((cellBasisFun_memLp hSl_open hSl_fin R M (fi r)).toLp _ : Euc 1 → ℝ) y
          rw [hy]; unfold cellBasisFun
          by_cases hyA : y ∈ A
          · simp [A, hyA]
          · simp [A, hyA]
        let ψ : TestFnPlane 1 (sectionAt O l) :=
          ⟨ψ₀.toFun, ψ₀.contDiff, ψ₀.hasCompactSupport, ψ₀.tsupport_subset.trans hA_sub⟩
        have hnorm_eq : ‖toL2Section ψ - cellBasis hSl_open hSl_fin R M (fi r)‖ = ‖toL2Section ψ₀ - eA‖ := by
          have h1 : toL2Section ψ = inclusionL2 hA_sub (toL2Section ψ₀) :=
            (inclusionL2_toL2Section hA_sub ψ₀).symm
          have h2 : cellBasis hSl_open hSl_fin R M (fi r) = inclusionL2 hA_sub eA := rfl
          rw [h1, h2, ← map_sub]; rfl
        exact ⟨ψ, hψ₀_nn heA_nn, ψ₀.tsupport_subset, hnorm_eq ▸ hψ₀_dist⟩
      choose Fk hFk_nn hFk_supp hFk_dist using hex_f
      choose Gk hGk_nn hGk_supp hGk_dist using hex_g
      have hFk_ord : ∀ k, IsOrderedNonneg (Fk k) := fun k => ⟨hFk_nn k, fun s₁ s₂ hs y₁ hy₁ y₂ hy₂ => by
        have h1 := (hFk_supp k s₁ hy₁).2.2
        have h2 := (hFk_supp k s₂ hy₂).2.1
        have hlt : activeEmb (sectionAt O 0) R M (fj s₁) < activeEmb (sectionAt O 0) R M (fj s₂) :=
          (activeEmb (sectionAt O 0) R M).strictMono (fj.strictMono hs)
        have hr : ((activeEmb (sectionAt O 0) R M (fj s₁) : ℕ) : ℝ) + 1 ≤
            ((activeEmb (sectionAt O 0) R M (fj s₂) : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        have hstep : 0 ≤ 2 * R / (M : ℝ) := by positivity
        have hbd : intervalRight R M (activeEmb (sectionAt O 0) R M (fj s₁)) ≤
            intervalLeft R M (activeEmb (sectionAt O 0) R M (fj s₂)) := by
          unfold intervalRight intervalLeft; nlinarith
        linarith⟩
      have hGk_ord : ∀ k, IsOrderedNonneg (Gk k) := fun k => ⟨hGk_nn k, fun r₁ r₂ hr' y₁ hy₁ y₂ hy₂ => by
        have h1 := (hGk_supp k r₁ hy₁).2.2
        have h2 := (hGk_supp k r₂ hy₂).2.1
        have hlt : activeEmb (sectionAt O l) R M (fi r₁) < activeEmb (sectionAt O l) R M (fi r₂) :=
          (activeEmb (sectionAt O l) R M).strictMono (fi.strictMono hr')
        have hr : ((activeEmb (sectionAt O l) R M (fi r₁) : ℕ) : ℝ) + 1 ≤
            ((activeEmb (sectionAt O l) R M (fi r₂) : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        have hstep : 0 ≤ 2 * R / (M : ℝ) := by positivity
        have hbd : intervalRight R M (activeEmb (sectionAt O l) R M (fi r₁)) ≤
            intervalLeft R M (activeEmb (sectionAt O l) R M (fi r₂)) := by
          unfold intervalRight intervalLeft; nlinarith
        linarith⟩
      -- Convergence of det(⟨Gk r, X (Fk s)⟩) → compoundMatrix (Mat M X) n i j for ANY bounded X!
      have hdet_lim : ∀ X : L2Section 1 (sectionAt O 0) →L[ℝ] L2Section 1 (sectionAt O l),
          Tendsto (fun k : ℕ => (Matrix.of fun r s : Fin n =>
              ⟪toL2Section (Gk k r), X (toL2Section (Fk k s))⟫).det)
            atTop (𝓝 (compoundMatrix (Mat M X) n i j)) := by
        intro X
        have hFt : ∀ s : Fin n, Tendsto (fun k => toL2Section (Fk k s)) atTop
            (𝓝 (cellBasis hS0_open hS0_fin R M (fj s))) := fun s => by
          rw [Metric.tendsto_atTop]; intro ε hε
          obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
          refine ⟨K, fun k hk => ?_⟩; rw [dist_eq_norm]
          refine (hFk_dist k s).trans ?_
          have h1 : 1 / ((k : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) := by gcongr
          have h2 : 1 / ε < (K : ℝ) + 1 := lt_trans hK (by linarith)
          exact h1.trans_lt ((div_lt_iff₀ (by positivity)).mpr (by have := (div_lt_iff₀ hε).mp h2; linarith))
        have hGt : ∀ r : Fin n, Tendsto (fun k => toL2Section (Gk k r)) atTop
            (𝓝 (cellBasis hSl_open hSl_fin R M (fi r))) := fun r => by
          rw [Metric.tendsto_atTop]; intro ε hε
          obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
          refine ⟨K, fun k hk => ?_⟩; rw [dist_eq_norm]
          refine (hGk_dist k r).trans ?_
          have h1 : 1 / ((k : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) := by gcongr
          have h2 : 1 / ε < (K : ℝ) + 1 := lt_trans hK (by linarith)
          exact h1.trans_lt ((div_lt_iff₀ (by positivity)).mpr (by have := (div_lt_iff₀ hε).mp h2; linarith))
        have hmat : Tendsto (fun k : ℕ => Matrix.of fun r s : Fin n =>
            ⟪toL2Section (Gk k r), X (toL2Section (Fk k s))⟫)
            atTop (𝓝 (Matrix.of fun r s : Fin n => Mat M X (fi r) (fj s))) := by
          change Tendsto (fun k : ℕ => fun r s : Fin n => ⟪toL2Section (Gk k r), X (toL2Section (Fk k s))⟫)
            atTop (𝓝 (fun r s : Fin n => Mat M X (fi r) (fj s)))
          rw [tendsto_pi_nhds]; intro r; rw [tendsto_pi_nhds]; intro s
          exact (hGt r).inner (X.continuous.continuousAt.tendsto.comp (hFt s))
        exact (continuous_id.matrix_det).continuousAt.tendsto.comp hmat
      -- Relate ⟨Gk r, T_E (Fk s)⟩ = endPairing O, ⟨Gk r, T' (Fk s)⟩ = endPairing O', and ⟨Gk r, U (Fk s)⟩ = ⟨Gk' r, U' (Fk' s)⟩!
      have hT_entry : ∀ (E : ℝ) (hE : E < Real.pi ^ 2 / l ^ 2) (k : ℕ) (r s : Fin n),
          ⟪toL2Section (Gk k r), transmissionOp 1 E l O (toL2Section (Fk k s))⟫ =
          endPairing hl hE hO.1 (Fk k s) (Gk k r) := fun E hE k r s =>
        transmissionOp_inner_eq_endPairing le_rfl hl hE hO (Fk k s) (Gk k r)
      have hT'_entry : ∀ (k : ℕ) (r s : Fin n),
          ⟪toL2Section (Gk k r), T' (toL2Section (Fk k s))⟫ =
          endPairing hl hE₀ hO'.1
            ⟨(Fk k s).toFun, (Fk k s).contDiff, (Fk k s).hasCompactSupport,
              (Fk k s).tsupport_subset.trans fun y hy => hOO' hy⟩
            ⟨(Gk k r).toFun, (Gk k r).contDiff, (Gk k r).hasCompactSupport,
              (Gk k r).tsupport_subset.trans fun y hy => hOO' hy⟩ := by
        intro k r s
        dsimp only [T', restrictedTransmissionOp]
        simp only [ContinuousLinearMap.comp_apply]
        rw [ContinuousLinearMap.adjoint_inner_right,
          inclusionL2_toL2Section _ (Fk k s), inclusionL2_toL2Section _ (Gk k r)]
        exact transmissionOp_inner_eq_endPairing le_rfl hl hE₀ hO' _ _
      have hU_entry : ∀ (k : ℕ) (r s : Fin n),
          ⟪toL2Section (Gk k r), U (toL2Section (Fk k s))⟫ =
          ⟪toL2Section (⟨(Gk k r).toFun, (Gk k r).contDiff, (Gk k r).hasCompactSupport,
              (Gk k r).tsupport_subset.trans fun y hy => hOO' hy⟩ : TestFnPlane 1 (sectionAt O' l)),
            fullSlabRestrictionOp 1 E₀ l O'
              (toL2Section (⟨(Fk k s).toFun, (Fk k s).contDiff, (Fk k s).hasCompactSupport,
                (Fk k s).tsupport_subset.trans fun y hy => hOO' hy⟩ : TestFnPlane 1 (sectionAt O' 0)))⟫ := by
        intro k r s
        dsimp only [U, fullSlabRestrictionOp]
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
        rfl
      -- Pass k → ∞ on all five inequalities!
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro E hE
        refine ge_of_tendsto (hdet_lim (transmissionOp 1 E l O)) (Eventually.of_forall fun k => ?_)
        have h := (ordered_minor_mono_and_logConvex hl hE hE hO hO' hOO' (Fk k) (Gk k)
          (hFk_ord k) (hGk_ord k)).1
        simpa [hT_entry E hE k] using h
      · refine le_of_tendsto_of_tendsto (hdet_lim T₀) (hdet_lim T') (Eventually.of_forall fun k => ?_)
        have h := (ordered_minor_mono_and_logConvex hl hE₀ hE₁ hO hO' hOO' (Fk k) (Gk k)
          (hFk_ord k) (hGk_ord k)).2.1
        simpa [T₀, hT_entry E₀ hE₀ k, hT'_entry k] using h
      · refine le_of_tendsto_of_tendsto (hdet_lim T') (hdet_lim U) (Eventually.of_forall fun k => ?_)
        let Fk' : Fin n → TestFnPlane 1 (sectionAt O' 0) := fun s =>
          ⟨(Fk k s).toFun, (Fk k s).contDiff, (Fk k s).hasCompactSupport,
            (Fk k s).tsupport_subset.trans fun y hy => hOO' hy⟩
        let Gk' : Fin n → TestFnPlane 1 (sectionAt O' l) := fun r =>
          ⟨(Gk k r).toFun, (Gk k r).contDiff, (Gk k r).hasCompactSupport,
            (Gk k r).tsupport_subset.trans fun y hy => hOO' hy⟩
        have h := ordered_minor_le_free hl hE₀ hO' Fk' Gk' (hFk_ord k) (hGk_ord k)
        simpa [hT'_entry k, hU_entry k, Fk', Gk'] using h
      · intro h01
        refine le_of_tendsto_of_tendsto (hdet_lim T₀) (hdet_lim T₁) (Eventually.of_forall fun k => ?_)
        have h := (ordered_minor_mono_and_logConvex hl hE₀ hE₁ hO hO' hOO' (Fk k) (Gk k)
          (hFk_ord k) (hGk_ord k)).2.2.1 h01
        simpa [T₀, T₁, hT_entry E₀ hE₀ k, hT_entry E₁ hE₁ k] using h
      · intro θ hθ0 hθ1
        have hEθ : (1 - θ) * E₀ + θ * E₁ < Real.pi ^ 2 / l ^ 2 := by nlinarith
        have hlim_rhs : Tendsto (fun k : ℕ =>
            ((Matrix.of fun r s : Fin n => ⟪toL2Section (Gk k r), T₀ (toL2Section (Fk k s))⟫).det) ^ (1 - θ) *
            ((Matrix.of fun r s : Fin n => ⟪toL2Section (Gk k r), T₁ (toL2Section (Fk k s))⟫).det) ^ θ)
            atTop (𝓝 ((compoundMatrix (Mat M T₀) n i j) ^ (1 - θ) * (compoundMatrix (Mat M T₁) n i j) ^ θ)) :=
          ((Real.continuous_rpow_const (by linarith : 0 ≤ 1 - θ)).continuousAt.tendsto.comp (hdet_lim T₀)).mul
            ((Real.continuous_rpow_const hθ0.le).continuousAt.tendsto.comp (hdet_lim T₁))
        refine le_of_tendsto_of_tendsto (hdet_lim (transmissionOp 1 ((1 - θ) * E₀ + θ * E₁) l O))
            hlim_rhs (Eventually.of_forall fun k => ?_)
        have h := (ordered_minor_mono_and_logConvex hl hE₀ hE₁ hO hO' hOO' (Fk k) (Gk k)
          (hFk_ord k) (hGk_ord k)).2.2.2 θ hθ0 hθ1
        simpa [T₀, T₁, hT_entry E₀ hE₀ k, hT_entry E₁ hE₁ k, hT_entry _ hEθ k] using h
    -- Apply opNorm_le_of_nonneg_le and opNorm_logConvex_of_entrywise!
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hcomp_singProd M T₀, hcomp_singProd M T']
      exact opNorm_le_of_nonneg_le _ _ (fun i j => (hentry i j).1 E₀ hE₀) (fun i j => (hentry i j).2.1)
    · rw [hcomp_singProd M T', hcomp_singProd M U]
      exact opNorm_le_of_nonneg_le _ _ (fun i j => ((hentry i j).1 E₀ hE₀).trans (hentry i j).2.1)
        (fun i j => (hentry i j).2.2.1)
    · intro h01
      rw [hcomp_singProd M T₀, hcomp_singProd M T₁]
      exact opNorm_le_of_nonneg_le _ _ (fun i j => (hentry i j).1 E₀ hE₀) (fun i j => (hentry i j).2.2.2.1 h01)
    · intro θ hθ0 hθ1
      have hEθ : (1 - θ) * E₀ + θ * E₁ < Real.pi ^ 2 / l ^ 2 := by nlinarith
      rw [hcomp_singProd M (transmissionOp 1 ((1 - θ) * E₀ + θ * E₁) l O),
        hcomp_singProd M T₀, hcomp_singProd M T₁]
      exact opNorm_logConvex_of_entrywise hθ0 hθ1 _ _ _
        (fun i j => (hentry i j).1 E₀ hE₀)
        (fun i j => (hentry i j).1 E₁ hE₁)
        (fun i j => (hentry i j).1 ((1 - θ) * E₀ + θ * E₁) hEθ)
        (fun i j => (hentry i j).2.2.2.2 θ hθ0 hθ1)
  -- Pass M → ∞ via tendsto_opNorm_compress_of_approxFinRank + tendsto_singProd_of_opNorm_tendsto!
  have hlim_X : ∀ (X : L2Section 1 (sectionAt O 0) →L[ℝ] L2Section 1 (sectionAt O l)),
      ApproxFinRank X →
      Tendsto (fun N : ℕ => singProd ((Pₗ (N + 1)).comp (X.comp (P₀ (N + 1)))) n) atTop (𝓝 (singProd X n)) :=
    fun X hX => tendsto_singProd_of_opNorm_tendsto
      (tendsto_opNorm_compress_of_approxFinRank
        (fun N => P₀ (N + 1)) (fun N => Pₗ (N + 1))
        (fun N => cellProjCLM_norm_le hS0_open hS0_fin hR_pos (N + 1))
        (fun N => cellProjCLM_norm_le hSl_open hSl_fin hR_pos (N + 1))
        (fun N => cellProjCLM_symm hS0_open hS0_fin hR_pos (N + 1))
        (tendsto_cellProjCLM hS0_open hS0_fin hR_pos hS0_bd)
        (tendsto_cellProjCLM hSl_open hSl_fin hR_pos hSl_bd)
        hX) n
  have hlim_T₀ := hlim_X (transmissionOp 1 E₀ l O) (transmissionOp_approxFinRank le_rfl hl hE₀ hO)
  have hlim_T₁ := hlim_X (transmissionOp 1 E₁ l O) (transmissionOp_approxFinRank le_rfl hl hE₁ hO)
  have hlim_T' := hlim_X (restrictedTransmissionOp 1 E₀ l O O' hOO')
    (restrictedTransmissionOp_approxFinRank le_rfl hl hE₀ hO' hOO')
  have hlim_U := hlim_X (fullSlabRestrictionOp 1 E₀ l O) (fullSlabRestrictionOp_approxFinRank le_rfl hl hE₀ hO)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact le_of_tendsto_of_tendsto hlim_T₀ hlim_T' (Eventually.of_forall fun N => (hM_ineq (N + 1) (Nat.succ_pos N)).1)
  · exact le_of_tendsto_of_tendsto hlim_T' hlim_U (Eventually.of_forall fun N => (hM_ineq (N + 1) (Nat.succ_pos N)).2.1)
  · intro h01
    exact le_of_tendsto_of_tendsto hlim_T₀ hlim_T₁ (Eventually.of_forall fun N => (hM_ineq (N + 1) (Nat.succ_pos N)).2.2.1 h01)
  · intro θ hθ0 hθ1
    have hEθ : (1 - θ) * E₀ + θ * E₁ < Real.pi ^ 2 / l ^ 2 := by nlinarith
    have hlim_Tθ := hlim_X (transmissionOp 1 ((1 - θ) * E₀ + θ * E₁) l O)
      (transmissionOp_approxFinRank le_rfl hl hEθ hO)
    have hlim_rhs : Tendsto (fun N : ℕ =>
        (singProd ((Pₗ (N + 1)).comp ((transmissionOp 1 E₀ l O).comp (P₀ (N + 1)))) n) ^ (1 - θ) *
        (singProd ((Pₗ (N + 1)).comp ((transmissionOp 1 E₁ l O).comp (P₀ (N + 1)))) n) ^ θ)
        atTop (𝓝 ((singProd (transmissionOp 1 E₀ l O) n) ^ (1 - θ) *
          (singProd (transmissionOp 1 E₁ l O) n) ^ θ)) :=
      ((Real.continuous_rpow_const (by linarith : 0 ≤ 1 - θ)).continuousAt.tendsto.comp hlim_T₀).mul
        ((Real.continuous_rpow_const hθ0.le).continuousAt.tendsto.comp hlim_T₁)
    exact le_of_tendsto_of_tendsto hlim_Tθ hlim_rhs
      (Eventually.of_forall fun N => (hM_ineq (N + 1) (Nat.succ_pos N)).2.2.2 θ hθ0 hθ1)

/-! ## Section 5. Parts (b), (d), (e), and Theorem 6.1 (`theorem_6_1_ordered`) -/

/-- **Theorem 6.1 (`th:ordered`)**: In the plane (`k = 1`), for any enlargement `O ⊆ O'`
between the same cutting planes, every `𝒫_n` (`n ≥ 1`) and `𝒮_q` (`q > 0`) satisfies
`𝒫_n(T) ≤ 𝒫_n(T') ≤ 𝒫_n(U)` and `𝒮_q(T) ≤ 𝒮_q(T') ≤ 𝒮_q(U)`, is nondecreasing and
log-convex in `E < π² / l²`, and satisfies the sharp end-area estimate for every real `q ≥ 1`. -/
theorem theorem_6_1_ordered : SlabTransmission.Statements.Theorem_6_1_Ordered_Prop := by
  intro l E hl hE O O' hO hO' hOO'
  -- Helper: summability and Part (b) comparison for any E' < π² / l² and q > 0!
  have hschatten_comp : ∀ {E' : ℝ} (hE' : E' < Real.pi ^ 2 / l ^ 2) {q : ℝ} (hq : 0 < q),
      Summable (fun j => (singularValue (transmissionOp 1 E' l O) j) ^ q) ∧
      schattenSum (transmissionOp 1 E' l O) q ≤
        schattenSum (restrictedTransmissionOp 1 E' l O O' hOO') q ∧
      schattenSum (restrictedTransmissionOp 1 E' l O O' hOO') q ≤
        schattenSum (fullSlabRestrictionOp 1 E' l O) q := by
    intro E' hE' q hq
    have hU_sum := fullSlabRestrictionOp_summable_rpow hl hE' hO hq
    have hT'_U := Rearrangement.tsum_rpow_le_of_prod_le_discrete hq
      (singularValue_nonneg _) (singularValue_nonneg _)
      (singularValue_antitone _) (singularValue_antitone _)
      (tendsto_singularValue_zero_of_approxFinRank (restrictedTransmissionOp_approxFinRank le_rfl hl hE' hO' hOO'))
      hU_sum (fun n => (planar_singProd_ordered hl hE' hE' hO hO' hOO' n).2.1)
    have hT_T' := Rearrangement.tsum_rpow_le_of_prod_le_discrete hq
      (singularValue_nonneg _) (singularValue_nonneg _)
      (singularValue_antitone _) (singularValue_antitone _)
      (tendsto_singularValue_zero_of_approxFinRank (transmissionOp_approxFinRank le_rfl hl hE' hO))
      hT'_U.1 (fun n => (planar_singProd_ordered hl hE' hE' hO hO' hOO' n).1)
    exact ⟨hT_T'.1, hT_T'.2, hT'_U.2⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  -- Part (a): singProd T n ≤ singProd T' n ≤ singProd U n
  · intro n _
    have h := planar_singProd_ordered hl hE hE hO hO' hOO' n
    exact ⟨h.1, h.2.1⟩
  -- Part (b): schattenSum T q ≤ schattenSum T' q ≤ schattenSum U q
  · intro q hq
    exact ⟨(hschatten_comp hE hq).2.1, (hschatten_comp hE hq).2.2⟩
  -- Part (c): MonotoneOn and IsLogConvexOn for singProd (T ·) n on Iio (π² / l²)
  · intro n _
    refine ⟨?_, ?_⟩
    · intro E₀ hE₀ E₁ hE₁ h01
      exact (planar_singProd_ordered hl hE₀ hE₁ hO hO' hOO' n).2.2.1 h01
    · intro E₀ hE₀ E₁ hE₁ θ hθ0 hθ1
      exact (planar_singProd_ordered hl hE₀ hE₁ hO hO' hOO' n).2.2.2 θ hθ0 hθ1
  -- Part (d): MonotoneOn and IsLogConvexOn for schattenSum (T ·) q on Iio (π² / l²)
  · intro q hq
    refine ⟨?_, ?_⟩
    · intro E₀ hE₀ E₁ hE₁ h01
      exact (Rearrangement.tsum_rpow_le_of_prod_le_discrete hq
        (singularValue_nonneg _) (singularValue_nonneg _)
        (singularValue_antitone _) (singularValue_antitone _)
        (tendsto_singularValue_zero_of_approxFinRank (transmissionOp_approxFinRank le_rfl hl hE₀ hO))
        (hschatten_comp hE₁ hq).1
        (fun n => (planar_singProd_ordered hl hE₀ hE₁ hO hO' hOO' n).2.2.1 h01)).2
    · intro E₀ hE₀ E₁ hE₁ θ hθ0 hθ1
      have hEθ : (1 - θ) * E₀ + θ * E₁ < Real.pi ^ 2 / l ^ 2 := by
        have h0 : E₀ < Real.pi ^ 2 / l ^ 2 := hE₀
        have h1 : E₁ < Real.pi ^ 2 / l ^ 2 := hE₁
        nlinarith
      let T₀ := transmissionOp 1 E₀ l O
      let T₁ := transmissionOp 1 E₁ l O
      let Tθ := transmissionOp 1 ((1 - θ) * E₀ + θ * E₁) l O
      let b : ℕ → ℝ := fun j => (singularValue T₀ j) ^ (1 - θ) * (singularValue T₁ j) ^ θ
      have hb_nn : ∀ j, 0 ≤ b j := fun j =>
        mul_nonneg (Real.rpow_nonneg (singularValue_nonneg T₀ j) _)
          (Real.rpow_nonneg (singularValue_nonneg T₁ j) _)
      have hb_anti : Antitone b := fun i j hij =>
        mul_le_mul
          (Real.rpow_le_rpow (singularValue_nonneg T₀ j) (singularValue_antitone T₀ hij) (by linarith))
          (Real.rpow_le_rpow (singularValue_nonneg T₁ j) (singularValue_antitone T₁ hij) hθ0.le)
          (Real.rpow_nonneg (singularValue_nonneg T₁ j) _)
          (Real.rpow_nonneg (singularValue_nonneg T₀ i) _)
      have hprod_le : ∀ n : ℕ, ∏ j ∈ Finset.range n, singularValue Tθ j ≤ ∏ j ∈ Finset.range n, b j := by
        intro n
        have hbr : ∏ j ∈ Finset.range n, b j =
            (singProd T₀ n) ^ (1 - θ) * (singProd T₁ n) ^ θ := by
          have hprod_rpow : ∀ (a : ℕ → ℝ) (p : ℝ), (∀ j, 0 ≤ a j) →
              ∏ j ∈ Finset.range n, (a j) ^ p = (∏ j ∈ Finset.range n, a j) ^ p := by
            intro a p ha
            induction n with
            | zero => simp
            | succ m ih =>
              rw [Finset.prod_range_succ, Finset.prod_range_succ, ih,
                Real.mul_rpow (Finset.prod_nonneg fun j _ => ha j) (ha m)]
          dsimp only [b, singProd]
          rw [Finset.prod_mul_distrib,
            hprod_rpow _ _ (singularValue_nonneg T₀),
            hprod_rpow _ _ (singularValue_nonneg T₁)]
        rw [hbr]
        exact (planar_singProd_ordered hl hE₀ hE₁ hO hO' hOO' n).2.2.2 θ hθ0 hθ1
      have hbq_eq : ∀ j : ℕ,
          (b j) ^ q = ((singularValue T₀ j) ^ q) ^ (1 - θ) * ((singularValue T₁ j) ^ q) ^ θ := fun j => by
        dsimp only [b]
        rw [Real.mul_rpow (Real.rpow_nonneg (singularValue_nonneg T₀ j) _)
            (Real.rpow_nonneg (singularValue_nonneg T₁ j) _),
          ← Real.rpow_mul (singularValue_nonneg T₀ j), ← Real.rpow_mul (singularValue_nonneg T₁ j),
          ← Real.rpow_mul (singularValue_nonneg T₀ j), ← Real.rpow_mul (singularValue_nonneg T₁ j)]
        ring_nf
      have hsum0 := (hschatten_comp hE₀ hq).1
      have hsum1 := (hschatten_comp hE₁ hq).1
      have hfin_le : ∀ s : Finset ℕ, ∑ j ∈ s, (b j) ^ q ≤
          (schattenSum T₀ q) ^ (1 - θ) * (schattenSum T₁ q) ^ θ := fun s => by
        have h1 := finset_holder_logConvex s hθ0 hθ1 (fun _ => 1)
          (fun j => (singularValue T₀ j) ^ q) (fun j => (singularValue T₁ j) ^ q)
          (fun _ _ => zero_le_one)
          (fun j _ => Real.rpow_nonneg (singularValue_nonneg T₀ j) _)
          (fun j _ => Real.rpow_nonneg (singularValue_nonneg T₁ j) _)
        simp only [one_mul] at h1
        have hlhs : ∑ j ∈ s, (b j) ^ q =
            ∑ j ∈ s, ((singularValue T₀ j) ^ q) ^ (1 - θ) * ((singularValue T₁ j) ^ q) ^ θ :=
          Finset.sum_congr rfl fun j _ => hbq_eq j
        rw [hlhs]
        calc ∑ j ∈ s, ((singularValue T₀ j) ^ q) ^ (1 - θ) * ((singularValue T₁ j) ^ q) ^ θ
            ≤ (∑ j ∈ s, (singularValue T₀ j) ^ q) ^ (1 - θ) *
              (∑ j ∈ s, (singularValue T₁ j) ^ q) ^ θ := h1
          _ ≤ (schattenSum T₀ q) ^ (1 - θ) * (schattenSum T₁ q) ^ θ :=
              mul_le_mul
                (Real.rpow_le_rpow (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (singularValue_nonneg T₀ j) _)
                  (hsum0.sum_le_tsum s fun j _ => Real.rpow_nonneg (singularValue_nonneg T₀ j) _) (by linarith))
                (Real.rpow_le_rpow (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (singularValue_nonneg T₁ j) _)
                  (hsum1.sum_le_tsum s fun j _ => Real.rpow_nonneg (singularValue_nonneg T₁ j) _) hθ0.le)
                (Real.rpow_nonneg (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (singularValue_nonneg T₁ j) _) _)
                (Real.rpow_nonneg (tsum_nonneg fun j => Real.rpow_nonneg (singularValue_nonneg T₀ j) _) _)
      have hb_sum : Summable (fun j => (b j) ^ q) :=
        summable_of_sum_le (fun j => Real.rpow_nonneg (hb_nn j) _) hfin_le
      have hb_tsum : ∑' j, (b j) ^ q ≤ (schattenSum T₀ q) ^ (1 - θ) * (schattenSum T₁ q) ^ θ :=
        hb_sum.tsum_le_of_sum_le hfin_le
      have hdisc := (Rearrangement.tsum_rpow_le_of_prod_le_discrete hq
        (singularValue_nonneg Tθ) hb_nn (singularValue_antitone Tθ) hb_anti
        (tendsto_singularValue_zero_of_approxFinRank (transmissionOp_approxFinRank le_rfl hl hEθ hO))
        hb_sum hprod_le).2
      exact hdisc.trans hb_tsum
  -- Part (e): sharp end-area bound for every real q ≥ 1!
  · intro q hq
    exact ((hschatten_comp hE (by linarith)).2.1.trans (hschatten_comp hE (by linarith)).2.2).trans
      (fullSlabRestrictionOp_schattenSum_le hl hE hO hq)

end SlabTransmission.PlanarOrdered
end
