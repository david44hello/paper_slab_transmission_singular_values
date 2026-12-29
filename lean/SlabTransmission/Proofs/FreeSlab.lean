-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SlabTransmission.Defs.Core
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

open MeasureTheory Set Filter Topology Real
open scoped ENNReal ContDiff

noncomputable section

namespace SlabTransmission.FreeSlab

/-! ## 1. Positivity, limits, and continuity of `g_a(r)` and `d_a(r)` -/

private lemma sinh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.sinh x := by
  rw [Real.sinh_eq]
  have : Real.exp (-x) < Real.exp x := Real.exp_lt_exp.mpr (by linarith)
  linarith

private lemma az_lt_pi {E a r : ℝ} (ha : 0 < a) (hE : E < Real.pi ^ 2 / a ^ 2)
    (hlt : r ^ 2 < E) : a * Real.sqrt (E - r ^ 2) < Real.pi := by
  have hsub : E - r ^ 2 < Real.pi ^ 2 / a ^ 2 := by nlinarith [sq_nonneg r]
  have hsq : Real.sqrt (E - r ^ 2) < Real.pi / a := by
    rw [← Real.sqrt_sq (div_nonneg Real.pi_pos.le ha.le), div_pow]
    exact Real.sqrt_lt_sqrt (by linarith) hsub
  calc a * Real.sqrt (E - r ^ 2) < a * (Real.pi / a) := mul_lt_mul_of_pos_left hsq ha
    _ = Real.pi := mul_div_cancel₀ Real.pi ha.ne'

/-- For `0 < a`, `E < π² / a²`, and `r ≥ 0`, the free-slab multiplier `g_a(r)` is strictly positive. -/
theorem gFunc_pos {E a r : ℝ} (ha : 0 < a) (hE : E < Real.pi ^ 2 / a ^ 2) (_hr : 0 ≤ r) :
    0 < gFunc E a r := by
  unfold gFunc
  split_ifs with h1 h2
  · have hz : 0 < Real.sqrt (E - r ^ 2) := Real.sqrt_pos.mpr (by linarith)
    have hsin : 0 < Real.sin (a * Real.sqrt (E - r ^ 2)) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos ha hz) (az_lt_pi ha hE h1)
    exact div_pos hz hsin
  · positivity
  · have hgt : E < r ^ 2 := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
    have hu : 0 < Real.sqrt (r ^ 2 - E) := Real.sqrt_pos.mpr (by linarith)
    exact div_pos hu (sinh_pos_of_pos (mul_pos ha hu))

/-- Helper: `sin x / x → 1` as `x → 0` (through `x ≠ 0`). -/
private lemma tendsto_sin_div_self :
    Tendsto (fun x : ℝ => Real.sin x / x) (𝓝[≠] 0) (𝓝 1) := by
  have h := Real.hasDerivAt_sin 0
  rw [hasDerivAt_iff_tendsto_slope, Real.cos_zero] at h
  refine h.congr fun x => ?_
  simp [slope_def_field, Real.sin_zero]

/-- Helper: `sinh x / x → 1` as `x → 0` (through `x ≠ 0`). -/
private lemma tendsto_sinh_div_self :
    Tendsto (fun x : ℝ => Real.sinh x / x) (𝓝[≠] 0) (𝓝 1) := by
  have h := Real.hasDerivAt_sinh 0
  rw [hasDerivAt_iff_tendsto_slope, Real.cosh_zero] at h
  refine h.congr fun x => ?_
  simp [slope_def_field, Real.sinh_zero]

private lemma tendsto_div_sin_mul {a : ℝ} (ha : 0 < a) :
    Tendsto (fun z : ℝ => z / Real.sin (a * z)) (𝓝[>] 0) (𝓝 (1 / a)) := by
  have hcont : ContinuousAt (fun z : ℝ => a * z) 0 := continuous_const.mul continuous_id |>.continuousAt
  have h1 : Tendsto (fun z : ℝ => a * z) (𝓝[>] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa [mul_zero] using hcont.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun z (hz : 0 < z) => (mul_pos ha hz).ne')
  have h2 : Tendsto (fun z : ℝ => (1 / a) * (Real.sin (a * z) / (a * z))⁻¹) (𝓝[>] 0) (𝓝 (1 / a)) := by
    have hinv := (tendsto_sin_div_self.comp h1).inv₀ one_ne_zero
    simpa using hinv.const_mul (1 / a)
  refine h2.congr' (eventually_nhdsWithin_of_forall fun z (hz : 0 < z) => ?_)
  field_simp [ha.ne', hz.ne']

private lemma tendsto_div_sinh_mul {a : ℝ} (ha : 0 < a) :
    Tendsto (fun u : ℝ => u / Real.sinh (a * u)) (𝓝[>] 0) (𝓝 (1 / a)) := by
  have hcont : ContinuousAt (fun u : ℝ => a * u) 0 := continuous_const.mul continuous_id |>.continuousAt
  have h1 : Tendsto (fun u : ℝ => a * u) (𝓝[>] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa [mul_zero] using hcont.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun u (hu : 0 < u) => (mul_pos ha hu).ne')
  have h2 : Tendsto (fun u : ℝ => (1 / a) * (Real.sinh (a * u) / (a * u))⁻¹) (𝓝[>] 0) (𝓝 (1 / a)) := by
    have hinv := (tendsto_sinh_div_self.comp h1).inv₀ one_ne_zero
    simpa using hinv.const_mul (1 / a)
  refine h2.congr' (eventually_nhdsWithin_of_forall fun u (hu : 0 < u) => ?_)
  field_simp [ha.ne', hu.ne']

/-- For fixed `a > 0` and `E < π² / a²`, `r ↦ g_a(r)` is continuous on `[0, ∞)`. -/
theorem continuousOn_gFunc {E a : ℝ} (ha : 0 < a) (hE : E < Real.pi ^ 2 / a ^ 2) :
    ContinuousOn (gFunc E a) (Set.Ici 0) := by
  intro r₀ _hr₀
  have hcontAt : ContinuousAt (gFunc E a) r₀ := by
    rcases lt_trichotomy (r₀ ^ 2) E with hlt | heq | hgt
    · have hopen : IsOpen {r : ℝ | r ^ 2 < E} := isOpen_lt (continuous_pow 2) continuous_const
      have hev : gFunc E a =ᶠ[𝓝 r₀] fun r => Real.sqrt (E - r ^ 2) / Real.sin (a * Real.sqrt (E - r ^ 2)) :=
        Filter.eventually_of_mem (hopen.mem_nhds hlt) fun r (hr : r ^ 2 < E) => by
          unfold gFunc; exact if_pos hr
      refine ContinuousAt.congr ?_ hev.symm
      have hz : 0 < Real.sqrt (E - r₀ ^ 2) := Real.sqrt_pos.mpr (by linarith)
      have hsin : Real.sin (a * Real.sqrt (E - r₀ ^ 2)) ≠ 0 :=
        (Real.sin_pos_of_pos_of_lt_pi (mul_pos ha hz) (az_lt_pi ha hE hlt)).ne'
      exact ContinuousAt.div (by fun_prop) (by fun_prop) hsin
    · rw [ContinuousAt, Metric.tendsto_nhds_nhds]
      have hval : gFunc E a r₀ = 1 / a := by simp [gFunc, heq]
      rw [hval]
      intro ε hε
      obtain ⟨δ₁, hδ₁, h1⟩ := Metric.tendsto_nhdsWithin_nhds.mp (tendsto_div_sin_mul ha) ε hε
      obtain ⟨δ₂, hδ₂, h2⟩ := Metric.tendsto_nhdsWithin_nhds.mp (tendsto_div_sinh_mul ha) ε hε
      set δ := min δ₁ δ₂
      have hδ : 0 < δ := lt_min hδ₁ hδ₂
      have hcont_sq : ContinuousAt (fun r : ℝ => r ^ 2 - E) r₀ := by fun_prop
      obtain ⟨η, hη, hη_bound⟩ := Metric.continuousAt_iff.mp hcont_sq (δ ^ 2) (by positivity)
      refine ⟨η, hη, fun r hr => ?_⟩
      have hsq_small : |r ^ 2 - E| < δ ^ 2 := by
        simpa [Real.dist_eq, heq] using hη_bound hr
      unfold gFunc
      split_ifs with hlt' heq'
      · have hz_pos : 0 < Real.sqrt (E - r ^ 2) := Real.sqrt_pos.mpr (by linarith)
        have hz_lt : Real.sqrt (E - r ^ 2) < δ₁ := by
          have : E - r ^ 2 < δ ^ 2 := by linarith [(abs_lt.mp hsq_small).1]
          calc Real.sqrt (E - r ^ 2) < Real.sqrt (δ ^ 2) := Real.sqrt_lt_sqrt (by linarith) this
            _ = δ := Real.sqrt_sq hδ.le
            _ ≤ δ₁ := min_le_left _ _
        exact h1 hz_pos (by simpa [Real.dist_eq, abs_of_pos hz_pos] using hz_lt)
      · simpa [dist_self] using hε
      · have hgt' : E < r ^ 2 := lt_of_le_of_ne (not_lt.mp hlt') (Ne.symm heq')
        have hu_pos : 0 < Real.sqrt (r ^ 2 - E) := Real.sqrt_pos.mpr (by linarith)
        have hu_lt : Real.sqrt (r ^ 2 - E) < δ₂ := by
          have : r ^ 2 - E < δ ^ 2 := (abs_lt.mp hsq_small).2
          calc Real.sqrt (r ^ 2 - E) < Real.sqrt (δ ^ 2) := Real.sqrt_lt_sqrt (by linarith) this
            _ = δ := Real.sqrt_sq hδ.le
            _ ≤ δ₂ := min_le_right _ _
        exact h2 hu_pos (by simpa [Real.dist_eq, abs_of_pos hu_pos] using hu_lt)
    · have hopen : IsOpen {r : ℝ | E < r ^ 2} := isOpen_lt continuous_const (continuous_pow 2)
      have hev : gFunc E a =ᶠ[𝓝 r₀] fun r => Real.sqrt (r ^ 2 - E) / Real.sinh (a * Real.sqrt (r ^ 2 - E)) :=
        Filter.eventually_of_mem (hopen.mem_nhds hgt) fun r (hr : E < r ^ 2) => by
          unfold gFunc; simp [not_lt.mpr hr.le, hr.ne']
      refine ContinuousAt.congr ?_ hev.symm
      have hu : 0 < Real.sqrt (r₀ ^ 2 - E) := Real.sqrt_pos.mpr (by linarith)
      have hsinh : Real.sinh (a * Real.sqrt (r₀ ^ 2 - E)) ≠ 0 :=
        (sinh_pos_of_pos (mul_pos ha hu)).ne'
      exact ContinuousAt.div (by fun_prop) (by fun_prop) hsinh
  exact hcontAt.continuousWithinAt

/-- For fixed `a > 0` and `E < π² / a²`, `r ↦ d_a(r)` is continuous on `[0, ∞)`. -/
theorem continuousOn_dFunc {E a : ℝ} (ha : 0 < a) (hE : E < Real.pi ^ 2 / a ^ 2) :
    ContinuousOn (dFunc E a) (Set.Ici 0) := by
  intro r₀ _hr₀
  have hcontAt : ContinuousAt (dFunc E a) r₀ := by
    rcases lt_trichotomy (r₀ ^ 2) E with hlt | heq | hgt
    · have hopen : IsOpen {r : ℝ | r ^ 2 < E} := isOpen_lt (continuous_pow 2) continuous_const
      have hev : dFunc E a =ᶠ[𝓝 r₀] fun r =>
          Real.sqrt (E - r ^ 2) * (Real.cos (a * Real.sqrt (E - r ^ 2)) / Real.sin (a * Real.sqrt (E - r ^ 2))) :=
        Filter.eventually_of_mem (hopen.mem_nhds hlt) fun r (hr : r ^ 2 < E) => by
          unfold dFunc; exact if_pos hr
      refine ContinuousAt.congr ?_ hev.symm
      have hz : 0 < Real.sqrt (E - r₀ ^ 2) := Real.sqrt_pos.mpr (by linarith)
      have hsin : Real.sin (a * Real.sqrt (E - r₀ ^ 2)) ≠ 0 :=
        (Real.sin_pos_of_pos_of_lt_pi (mul_pos ha hz) (az_lt_pi ha hE hlt)).ne'
      exact ContinuousAt.mul (by fun_prop) (ContinuousAt.div (by fun_prop) (by fun_prop) hsin)
    · rw [ContinuousAt, Metric.tendsto_nhds_nhds]
      have hval : dFunc E a r₀ = 1 / a := by simp [dFunc, heq]
      rw [hval]
      have ht1 : Tendsto (fun z : ℝ => z * (Real.cos (a * z) / Real.sin (a * z))) (𝓝[>] 0) (𝓝 (1 / a)) := by
        have hcc : ContinuousAt (fun z : ℝ => Real.cos (a * z)) 0 := by fun_prop
        have hc : Tendsto (fun z : ℝ => Real.cos (a * z)) (𝓝[>] 0) (𝓝 1) := by
          simpa [mul_zero, Real.cos_zero] using hcc.tendsto.mono_left nhdsWithin_le_nhds
        have hm := (tendsto_div_sin_mul ha).mul hc
        rw [mul_one] at hm
        refine hm.congr fun z => by ring
      have ht2 : Tendsto (fun u : ℝ => u * (Real.cosh (a * u) / Real.sinh (a * u))) (𝓝[>] 0) (𝓝 (1 / a)) := by
        have hcc : ContinuousAt (fun u : ℝ => Real.cosh (a * u)) 0 := by fun_prop
        have hc : Tendsto (fun u : ℝ => Real.cosh (a * u)) (𝓝[>] 0) (𝓝 1) := by
          simpa [mul_zero, Real.cosh_zero] using hcc.tendsto.mono_left nhdsWithin_le_nhds
        have hm := (tendsto_div_sinh_mul ha).mul hc
        rw [mul_one] at hm
        refine hm.congr fun u => by ring
      intro ε hε
      obtain ⟨δ₁, hδ₁, h1⟩ := Metric.tendsto_nhdsWithin_nhds.mp ht1 ε hε
      obtain ⟨δ₂, hδ₂, h2⟩ := Metric.tendsto_nhdsWithin_nhds.mp ht2 ε hε
      set δ := min δ₁ δ₂
      have hδ : 0 < δ := lt_min hδ₁ hδ₂
      have hcont_sq : ContinuousAt (fun r : ℝ => r ^ 2 - E) r₀ := by fun_prop
      obtain ⟨η, hη, hη_bound⟩ := Metric.continuousAt_iff.mp hcont_sq (δ ^ 2) (by positivity)
      refine ⟨η, hη, fun r hr => ?_⟩
      have hsq_small : |r ^ 2 - E| < δ ^ 2 := by
        simpa [Real.dist_eq, heq] using hη_bound hr
      unfold dFunc
      split_ifs with hlt' heq'
      · have hz_pos : 0 < Real.sqrt (E - r ^ 2) := Real.sqrt_pos.mpr (by linarith)
        have hz_lt : Real.sqrt (E - r ^ 2) < δ₁ := by
          have : E - r ^ 2 < δ ^ 2 := by linarith [(abs_lt.mp hsq_small).1]
          calc Real.sqrt (E - r ^ 2) < Real.sqrt (δ ^ 2) := Real.sqrt_lt_sqrt (by linarith) this
            _ = δ := Real.sqrt_sq hδ.le
            _ ≤ δ₁ := min_le_left _ _
        exact h1 hz_pos (by simpa [Real.dist_eq, abs_of_pos hz_pos] using hz_lt)
      · simpa [dist_self] using hε
      · have hgt' : E < r ^ 2 := lt_of_le_of_ne (not_lt.mp hlt') (Ne.symm heq')
        have hu_pos : 0 < Real.sqrt (r ^ 2 - E) := Real.sqrt_pos.mpr (by linarith)
        have hu_lt : Real.sqrt (r ^ 2 - E) < δ₂ := by
          have : r ^ 2 - E < δ ^ 2 := (abs_lt.mp hsq_small).2
          calc Real.sqrt (r ^ 2 - E) < Real.sqrt (δ ^ 2) := Real.sqrt_lt_sqrt (by linarith) this
            _ = δ := Real.sqrt_sq hδ.le
            _ ≤ δ₂ := min_le_right _ _
        exact h2 hu_pos (by simpa [Real.dist_eq, abs_of_pos hu_pos] using hu_lt)
    · have hopen : IsOpen {r : ℝ | E < r ^ 2} := isOpen_lt continuous_const (continuous_pow 2)
      have hev : dFunc E a =ᶠ[𝓝 r₀] fun r =>
          Real.sqrt (r ^ 2 - E) * (Real.cosh (a * Real.sqrt (r ^ 2 - E)) / Real.sinh (a * Real.sqrt (r ^ 2 - E))) :=
        Filter.eventually_of_mem (hopen.mem_nhds hgt) fun r (hr : E < r ^ 2) => by
          unfold dFunc; simp [not_lt.mpr hr.le, hr.ne']
      refine ContinuousAt.congr ?_ hev.symm
      have hu : 0 < Real.sqrt (r₀ ^ 2 - E) := Real.sqrt_pos.mpr (by linarith)
      have hsinh : Real.sinh (a * Real.sqrt (r₀ ^ 2 - E)) ≠ 0 :=
        (sinh_pos_of_pos (mul_pos ha hu)).ne'
      exact ContinuousAt.mul (by fun_prop) (ContinuousAt.div (by fun_prop) (by fun_prop) hsinh)
  exact hcontAt.continuousWithinAt

/-! ## 2. Exact 1D minimum energy via the Picone identity -/

private def minSol (E a r t : ℝ) : ℝ :=
  if r ^ 2 < E then
    Real.sin ((a - t) * Real.sqrt (E - r ^ 2)) / Real.sin (a * Real.sqrt (E - r ^ 2))
  else if r ^ 2 = E then
    (a - t) / a
  else
    Real.sinh ((a - t) * Real.sqrt (r ^ 2 - E)) / Real.sinh (a * Real.sqrt (r ^ 2 - E))

private def minSol' (E a r t : ℝ) : ℝ :=
  if r ^ 2 < E then
    -(Real.sqrt (E - r ^ 2) * Real.cos ((a - t) * Real.sqrt (E - r ^ 2)) /
      Real.sin (a * Real.sqrt (E - r ^ 2)))
  else if r ^ 2 = E then
    -(1 / a)
  else
    -(Real.sqrt (r ^ 2 - E) * Real.cosh ((a - t) * Real.sqrt (r ^ 2 - E)) /
      Real.sinh (a * Real.sqrt (r ^ 2 - E)))

private lemma minSol_props {E a r : ℝ} (ha : 0 < a) (hE : E < Real.pi ^ 2 / a ^ 2) :
    minSol E a r 0 = 1 ∧
    minSol' E a r 0 = -dFunc E a r ∧
    (∀ t, 0 ≤ t → t < a → 0 < minSol E a r t) ∧
    (∀ t, HasDerivAt (minSol E a r) (minSol' E a r t) t) ∧
    (∀ t, HasDerivAt (minSol' E a r) ((r ^ 2 - E) * minSol E a r t) t) ∧
    minSol' E a r a = -gFunc E a r ∧
    minSol E a r a = 0 := by
  by_cases h1 : r ^ 2 < E
  · set z := Real.sqrt (E - r ^ 2)
    have hz : 0 < z := Real.sqrt_pos.mpr (by linarith)
    have haz : a * z < Real.pi := az_lt_pi ha hE h1
    have hsin_pos : 0 < Real.sin (a * z) := Real.sin_pos_of_pos_of_lt_pi (mul_pos ha hz) haz
    have hm : minSol E a r = fun t => Real.sin ((a - t) * z) / Real.sin (a * z) := by
      ext t; simp [minSol, h1, z]
    have hm' : minSol' E a r = fun t => -(z * Real.cos ((a - t) * z) / Real.sin (a * z)) := by
      ext t; simp [minSol', h1, z]
    have hd_val : dFunc E a r = z * (Real.cos (a * z) / Real.sin (a * z)) := by
      simp [dFunc, h1, z]
    have hg_val : gFunc E a r = z / Real.sin (a * z) := by
      simp [gFunc, h1, z]
    rw [hm, hm', hd_val, hg_val]
    refine ⟨by simp [div_self hsin_pos.ne'], by simp; ring, ?_, ?_, ?_, by simp, by simp⟩
    · intro t _ hta
      have h1' : 0 < (a - t) * z := mul_pos (by linarith) hz
      have h2' : (a - t) * z < Real.pi :=
        (mul_le_mul_of_nonneg_right (by linarith) hz.le).trans_lt haz
      exact div_pos (Real.sin_pos_of_pos_of_lt_pi h1' h2') hsin_pos
    · intro t
      have ha1 : HasDerivAt (fun x : ℝ => (a - x) * z) (-z) t := by
        simpa using ((hasDerivAt_id t).const_sub a).mul_const z
      have ha2 : HasDerivAt (fun x : ℝ => Real.sin ((a - x) * z)) (Real.cos ((a - t) * z) * (-z)) t :=
        ha1.sin
      convert ha2.div_const (Real.sin (a * z)) using 1; ring
    · intro t
      have ha1 : HasDerivAt (fun x : ℝ => (a - x) * z) (-z) t := by
        simpa using ((hasDerivAt_id t).const_sub a).mul_const z
      have ha2 : HasDerivAt (fun x : ℝ => Real.cos ((a - x) * z)) (-Real.sin ((a - t) * z) * (-z)) t :=
        ha1.cos
      have ha3 : HasDerivAt (fun x : ℝ => -(z * Real.cos ((a - x) * z) / Real.sin (a * z)))
          (-(z * (-Real.sin ((a - t) * z) * (-z)) / Real.sin (a * z))) t :=
        ((ha2.const_mul z).div_const (Real.sin (a * z))).neg
      convert ha3 using 1
      have hz2 : z ^ 2 = E - r ^ 2 := Real.sq_sqrt (by linarith)
      field_simp [hsin_pos.ne']
      rw [hz2]; ring
  · by_cases h2 : r ^ 2 = E
    · have hm : minSol E a r = fun t => (a - t) / a := by ext t; simp [minSol, h1, h2]
      have hm' : minSol' E a r = fun _ => -(1 / a) := by ext t; simp [minSol', h1, h2]
      have hd_val : dFunc E a r = 1 / a := by simp [dFunc, h1, h2]
      have hg_val : gFunc E a r = 1 / a := by simp [gFunc, h1, h2]
      rw [hm, hm', hd_val, hg_val]
      refine ⟨by simp [div_self ha.ne'], rfl, fun t _ hta => div_pos (by linarith) ha, ?_, ?_, rfl, by simp⟩
      · intro t
        have ha1 : HasDerivAt (fun x : ℝ => a - x) (-1) t := by simpa using (hasDerivAt_id t).const_sub a
        convert ha1.div_const a using 1; ring
      · intro t
        have h0 : r ^ 2 - E = 0 := by linarith
        rw [h0, zero_mul]
        exact hasDerivAt_const t _
    · have hgt : E < r ^ 2 := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
      set u := Real.sqrt (r ^ 2 - E)
      have hu : 0 < u := Real.sqrt_pos.mpr (by linarith)
      have hsinh_pos : 0 < Real.sinh (a * u) := sinh_pos_of_pos (mul_pos ha hu)
      have hm : minSol E a r = fun t => Real.sinh ((a - t) * u) / Real.sinh (a * u) := by
        ext t; simp [minSol, h1, h2, u]
      have hm' : minSol' E a r = fun t => -(u * Real.cosh ((a - t) * u) / Real.sinh (a * u)) := by
        ext t; simp [minSol', h1, h2, u]
      have hd_val : dFunc E a r = u * (Real.cosh (a * u) / Real.sinh (a * u)) := by
        simp [dFunc, h1, h2, u]
      have hg_val : gFunc E a r = u / Real.sinh (a * u) := by
        simp [gFunc, h1, h2, u]
      rw [hm, hm', hd_val, hg_val]
      refine ⟨by simp [div_self hsinh_pos.ne'], by simp; ring, ?_, ?_, ?_, by simp, by simp⟩
      · intro t _ hta
        exact div_pos (sinh_pos_of_pos (mul_pos (by linarith) hu)) hsinh_pos
      · intro t
        have ha1 : HasDerivAt (fun x : ℝ => (a - x) * u) (-u) t := by
          simpa using ((hasDerivAt_id t).const_sub a).mul_const u
        have ha2 : HasDerivAt (fun x : ℝ => Real.sinh ((a - x) * u)) (Real.cosh ((a - t) * u) * (-u)) t :=
          ha1.sinh
        convert ha2.div_const (Real.sinh (a * u)) using 1; ring
      · intro t
        have ha1 : HasDerivAt (fun x : ℝ => (a - x) * u) (-u) t := by
          simpa using ((hasDerivAt_id t).const_sub a).mul_const u
        have ha2 : HasDerivAt (fun x : ℝ => Real.cosh ((a - x) * u)) (Real.sinh ((a - t) * u) * (-u)) t :=
          ha1.cosh
        have ha3 : HasDerivAt (fun x : ℝ => -(u * Real.cosh ((a - x) * u) / Real.sinh (a * u)))
            (-(u * (Real.sinh ((a - t) * u) * (-u)) / Real.sinh (a * u))) t :=
          ((ha2.const_mul u).div_const (Real.sinh (a * u))).neg
        convert ha3 using 1
        have hu2 : u ^ 2 = r ^ 2 - E := Real.sq_sqrt (by linarith)
        field_simp [hsinh_pos.ne']
        rw [hu2]

/-- For `0 < a`, `E < π² / a²`, and `r ≥ 0`, the 1D boundary-value energy functional
`∫_0^a ((v')² + (r² - E) v²)` for any `C¹` function `v` with `v(0) = 1` and `v(a) = 0`
is bounded below by `d_a(r)`. Proved via the Picone identity on `[0, a - δ]` as `δ → 0⁺`. -/
theorem oneDim_energy_ge_dFunc {E a r : ℝ} (ha : 0 < a) (hE : E < Real.pi ^ 2 / a ^ 2)
    (hr : 0 ≤ r) {v : ℝ → ℝ} (hv : ContDiffOn ℝ 1 v (Set.Icc 0 a))
    (hv0 : v 0 = 1) (hva : v a = 0) :
    dFunc E a r ≤ ∫ t in (0 : ℝ)..a, ((deriv v t) ^ 2 + (r ^ 2 - E) * (v t) ^ 2) := by
  obtain ⟨hw0, hw'0, hw_pos, hw_d, hw'_d, hw'a, hwa⟩ := minSol_props ha hE (r := r)
  set w := minSol E a r
  set w' := minSol' E a r
  have hcont_v : ContinuousOn v (Set.Icc 0 a) := hv.continuousOn
  let dv : ℝ → ℝ := derivWithin v (Set.Icc 0 a)
  have hcont_dv : ContinuousOn dv (Set.Icc 0 a) :=
    hv.continuousOn_derivWithin (uniqueDiffOn_Icc ha) le_rfl
  have hdv_eq_Ioo : ∀ t ∈ Set.Ioo 0 a, dv t = deriv v t := fun t ht =>
    derivWithin_of_mem_nhds (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) Set.Ioo_subset_Icc_self)
  have hcont_integrand : ContinuousOn (fun t => (dv t) ^ 2 + (r ^ 2 - E) * (v t) ^ 2) (Set.Icc 0 a) :=
    (hcont_dv.pow 2).add (continuousOn_const.mul (hcont_v.pow 2))
  have hint_full : IntervalIntegrable (fun t => (dv t) ^ 2 + (r ^ 2 - E) * (v t) ^ 2) volume 0 a :=
    hcont_integrand.intervalIntegrable_of_Icc ha.le
  have hint_eq_full : ∫ t in (0 : ℝ)..a, ((deriv v t) ^ 2 + (r ^ 2 - E) * (v t) ^ 2) =
      ∫ t in (0 : ℝ)..a, ((dv t) ^ 2 + (r ^ 2 - E) * (v t) ^ 2) := by
    rw [intervalIntegral.integral_of_le ha.le, intervalIntegral.integral_of_le ha.le]
    rw [MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    rw [hdv_eq_Ioo t ht]
  rw [hint_eq_full]
  have hcont_w : Continuous w := continuous_iff_continuousAt.mpr fun t => (hw_d t).continuousAt
  have hcont_w' : Continuous w' := continuous_iff_continuousAt.mpr fun t => (hw'_d t).continuousAt
  have hpicone : ∀ b : ℝ, 0 < b → b < a →
      (w' b / w b) * (v b) ^ 2 + dFunc E a r ≤
        ∫ t in (0 : ℝ)..b, ((dv t) ^ 2 + (r ^ 2 - E) * (v t) ^ 2) := by
    intro b hb0 hba
    let F : ℝ → ℝ := fun t => (w' t / w t) * (v t) ^ 2
    have hF_deriv : ∀ t ∈ Set.Ioo 0 b,
        HasDerivAt F ((dv t) ^ 2 + (r ^ 2 - E) * (v t) ^ 2 - (dv t - (w' t / w t) * v t) ^ 2) t := by
      intro t ht
      have ht_Ioo : t ∈ Set.Ioo 0 a := ⟨ht.1, ht.2.trans hba⟩
      have hwt_pos : 0 < w t := hw_pos t ht.1.le (ht.2.trans hba)
      have hvd : HasDerivAt v (dv t) t := by
        have hdw := hv.differentiableOn one_ne_zero t (Set.Ioo_subset_Icc_self ht_Ioo)
        have hda : DifferentiableAt ℝ v t :=
          hdw.differentiableAt (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht_Ioo) Set.Ioo_subset_Icc_self)
        rw [hdv_eq_Ioo t ht_Ioo]
        exact hda.hasDerivAt
      have hq_d : HasDerivAt (fun x => w' x / w x)
          (((r ^ 2 - E) * w t * w t - w' t * w' t) / (w t) ^ 2) t :=
        (hw'_d t).div (hw_d t) hwt_pos.ne'
      have hv2_d : HasDerivAt (fun x => (v x) ^ 2) (2 * v t * dv t) t := by
        have hm := hvd.mul hvd
        convert hm using 1
        · ext x; simp [Pi.mul_apply, sq]
        · ring
      convert hq_d.mul hv2_d using 1
      field_simp [hwt_pos.ne']; ring
    have hcont_F : ContinuousOn F (Set.Icc 0 b) := by
      refine ContinuousOn.mul (ContinuousOn.div hcont_w'.continuousOn hcont_w.continuousOn ?_)
        ((hcont_v.mono (Set.Icc_subset_Icc_right hba.le)).pow 2)
      intro t ht; exact (hw_pos t ht.1 (ht.2.trans_lt hba)).ne'
    have hcont_rem : ContinuousOn (fun t => (dv t - (w' t / w t) * v t) ^ 2) (Set.Icc 0 b) := by
      refine ContinuousOn.pow (ContinuousOn.sub (hcont_dv.mono (Set.Icc_subset_Icc_right hba.le)) ?_) 2
      refine ContinuousOn.mul (ContinuousOn.div hcont_w'.continuousOn hcont_w.continuousOn ?_)
        (hcont_v.mono (Set.Icc_subset_Icc_right hba.le))
      intro t ht; exact (hw_pos t ht.1 (ht.2.trans_lt hba)).ne'
    have hi_lhs : IntervalIntegrable (fun t => (dv t) ^ 2 + (r ^ 2 - E) * (v t) ^ 2) volume 0 b :=
      (hcont_integrand.mono (Set.Icc_subset_Icc_right hba.le)).intervalIntegrable_of_Icc hb0.le
    have hi_rem : IntervalIntegrable (fun t => (dv t - (w' t / w t) * v t) ^ 2) volume 0 b :=
      hcont_rem.intervalIntegrable_of_Icc hb0.le
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb0.le hcont_F
      hF_deriv (hi_lhs.sub hi_rem)
    have hF0 : F 0 = -dFunc E a r := by simp [F, hw0, hw'0, hv0]
    have hnn : 0 ≤ ∫ t in (0 : ℝ)..b, (dv t - (w' t / w t) * v t) ^ 2 :=
      intervalIntegral.integral_nonneg hb0.le fun _ _ => sq_nonneg _
    rw [intervalIntegral.integral_sub hi_lhs hi_rem, hF0] at hFTC
    dsimp only [F] at hFTC
    linarith
  have hLHS_lim : Tendsto (fun b : ℝ => (w' b / w b) * (v b) ^ 2 + dFunc E a r)
      (𝓝[<] a) (𝓝 (0 + dFunc E a r)) := by
    refine Tendsto.add ?_ tendsto_const_nhds
    have h_vslope : Tendsto (fun b : ℝ => (v b - v a) / (b - a)) (𝓝[<] a) (𝓝 (dv a)) := by
      have hdw : HasDerivWithinAt v (dv a) (Set.Icc 0 a) a :=
        (hv.differentiableOn one_ne_zero a (Set.right_mem_Icc.mpr ha.le)).hasDerivWithinAt
      rw [hasDerivWithinAt_iff_tendsto_slope] at hdw
      have hsub : 𝓝[<] a ≤ 𝓝[Set.Icc 0 a \ {a}] a := by
        rw [nhdsWithin_le_iff]
        refine Filter.mem_of_superset (inter_mem (Ioo_mem_nhdsLT ha) self_mem_nhdsWithin) ?_
        intro b ⟨hb1, hb2⟩
        exact ⟨⟨hb1.1.le, hb1.2.le⟩, ne_of_lt hb2⟩
      exact (hdw.mono_left hsub).congr fun b => by simp [slope_def_field]
    have h_wslope : Tendsto (fun b : ℝ => (w b - w a) / (b - a)) (𝓝[<] a) (𝓝 (-gFunc E a r)) := by
      have hdw := hw_d a
      rw [hw'a, hasDerivAt_iff_tendsto_slope] at hdw
      have hsub : 𝓝[<] a ≤ 𝓝[≠] a := nhdsWithin_mono a fun _ hb => ne_of_lt hb
      exact (hdw.mono_left hsub).congr fun b => by simp [slope_def_field]
    have hg_pos : 0 < gFunc E a r := gFunc_pos ha hE hr
    have h_w'_lim : Tendsto w' (𝓝[<] a) (𝓝 (-gFunc E a r)) :=
      hw'a ▸ (hw'_d a).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h_v_lim : Tendsto v (𝓝[<] a) (𝓝 0) := by
      have hc : ContinuousWithinAt v (Set.Icc 0 a) a := hcont_v a (Set.right_mem_Icc.mpr ha.le)
      have hsub : 𝓝[<] a ≤ 𝓝[Set.Icc 0 a] a := by
        rw [nhdsWithin_le_iff]
        exact Filter.mem_of_superset (Ioo_mem_nhdsLT ha) fun b hb => Set.Ioo_subset_Icc_self hb
      exact hva ▸ hc.tendsto.mono_left hsub
    have hprod := ((h_w'_lim.mul h_vslope).div h_wslope (neg_ne_zero.mpr hg_pos.ne')).mul h_v_lim
    rw [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT ha] with b hb
    have hba : b - a ≠ 0 := sub_ne_zero.mpr hb.2.ne
    have hwb : w b ≠ 0 := (hw_pos b hb.1.le hb.2).ne'
    dsimp only [Pi.div_apply]
    simp only [hva, hwa, sub_zero]
    field_simp [hba, hwb]
  have hRHS_lim' : Tendsto (fun b : ℝ => ∫ t in (0 : ℝ)..b, ((dv t) ^ 2 + (r ^ 2 - E) * (v t) ^ 2))
      (𝓝[<] a) (𝓝 (∫ t in (0 : ℝ)..a, ((dv t) ^ 2 + (r ^ 2 - E) * (v t) ^ 2))) := by
    have hIntOn : IntegrableOn (fun t => (dv t) ^ 2 + (r ^ 2 - E) * (v t) ^ 2) (Set.uIcc 0 a) volume := by
      rw [Set.uIcc_of_le ha.le]
      exact hcont_integrand.integrableOn_Icc
    have hc := intervalIntegral.continuousOn_primitive_interval (a := 0) (b := a) hIntOn
    have h := hc a Set.right_mem_uIcc
    have hsub : 𝓝[<] a ≤ 𝓝[Set.uIcc 0 a] a := by
      rw [nhdsWithin_le_iff, Set.uIcc_of_le ha.le]
      exact Filter.mem_of_superset (Ioo_mem_nhdsLT ha) fun b hb => Set.Ioo_subset_Icc_self hb
    exact h.tendsto.mono_left hsub
  have hle_ev : ∀ᶠ b in 𝓝[<] a,
      (w' b / w b) * (v b) ^ 2 + dFunc E a r ≤
        ∫ t in (0 : ℝ)..b, ((dv t) ^ 2 + (r ^ 2 - E) * (v t) ^ 2) := by
    filter_upwards [Ioo_mem_nhdsLT ha] with b hb
    exact hpicone b hb.1 hb.2
  have hlim := le_of_tendsto_of_tendsto hLHS_lim hRHS_lim' hle_ev
  linarith

/-! ## 3. Monotonicity of `d_a`, `h_a`, and derivative/integral identities for `g_a` -/

private lemma oneDim_energy_minSol {E a r : ℝ} (ha : 0 < a) (hE : E < Real.pi ^ 2 / a ^ 2) :
    ∫ t in (0 : ℝ)..a, ((deriv (minSol E a r) t) ^ 2 + (r ^ 2 - E) * (minSol E a r t) ^ 2) =
      dFunc E a r := by
  obtain ⟨hw0, hw'0, _, hw_d, hw'_d, _, hwa⟩ := minSol_props ha hE (r := r)
  let F : ℝ → ℝ := fun t => minSol E a r t * minSol' E a r t
  have hF_d : ∀ t : ℝ, HasDerivAt F
      ((minSol' E a r t) ^ 2 + (r ^ 2 - E) * (minSol E a r t) ^ 2) t := fun t => by
    convert (hw_d t).mul (hw'_d t) using 1; ring
  have hcont : Continuous (fun t => (minSol' E a r t) ^ 2 + (r ^ 2 - E) * (minSol E a r t) ^ 2) := by
    have h1 : Continuous (minSol E a r) := continuous_iff_continuousAt.mpr fun t => (hw_d t).continuousAt
    have h2 : Continuous (minSol' E a r) := continuous_iff_continuousAt.mpr fun t => (hw'_d t).continuousAt
    exact (h2.pow 2).add (continuous_const.mul (h1.pow 2))
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF_d t)
    (hcont.intervalIntegrable 0 a)
  have hEq : ∀ t, deriv (minSol E a r) t = minSol' E a r t := fun t => (hw_d t).deriv
  simp_rw [hEq]
  rw [hFTC]
  simp [F, hw0, hw'0, hwa]

/-- Monotonicity of `d_a(r)` in `r ≥ 0` for `0 < a` and `E < π² / a²`. -/
theorem dFunc_mono {E a r₁ r₂ : ℝ} (ha : 0 < a) (hE : E < Real.pi ^ 2 / a ^ 2)
    (hr₁ : 0 ≤ r₁) (hle : r₁ ≤ r₂) :
    dFunc E a r₁ ≤ dFunc E a r₂ := by
  obtain ⟨hw0, _, _, hw_d, hw'_d, _, hwa⟩ := minSol_props ha hE (r := r₂)
  have hcd : ContDiffOn ℝ 1 (minSol E a r₂) (Set.Icc 0 a) := by
    have hdiff : Differentiable ℝ (minSol E a r₂) := fun t => (hw_d t).differentiableAt
    have hcont' : Continuous (deriv (minSol E a r₂)) := by
      have heq : deriv (minSol E a r₂) = minSol' E a r₂ := funext fun t => (hw_d t).deriv
      rw [heq]
      exact continuous_iff_continuousAt.mpr fun t => (hw'_d t).continuousAt
    exact (contDiff_one_iff_deriv.mpr ⟨hdiff, hcont'⟩).contDiffOn
  have h1 := oneDim_energy_ge_dFunc ha hE hr₁ hcd hw0 hwa
  have h2 := oneDim_energy_minSol ha hE (r := r₂)
  have hc1 : Continuous (minSol E a r₂) := continuous_iff_continuousAt.mpr fun t => (hw_d t).continuousAt
  have hc2 : Continuous (minSol' E a r₂) := continuous_iff_continuousAt.mpr fun t => (hw'_d t).continuousAt
  have hcont1 : Continuous (fun t => (deriv (minSol E a r₂) t) ^ 2 + (r₁ ^ 2 - E) * (minSol E a r₂ t) ^ 2) := by
    have heq : deriv (minSol E a r₂) = minSol' E a r₂ := funext fun t => (hw_d t).deriv
    rw [heq]; exact (hc2.pow 2).add (continuous_const.mul (hc1.pow 2))
  have hcont2 : Continuous (fun t => (deriv (minSol E a r₂) t) ^ 2 + (r₂ ^ 2 - E) * (minSol E a r₂ t) ^ 2) := by
    have heq : deriv (minSol E a r₂) = minSol' E a r₂ := funext fun t => (hw_d t).deriv
    rw [heq]; exact (hc2.pow 2).add (continuous_const.mul (hc1.pow 2))
  have hmono_int : ∫ t in (0 : ℝ)..a, ((deriv (minSol E a r₂) t) ^ 2 + (r₁ ^ 2 - E) * (minSol E a r₂ t) ^ 2) ≤
      ∫ t in (0 : ℝ)..a, ((deriv (minSol E a r₂) t) ^ 2 + (r₂ ^ 2 - E) * (minSol E a r₂ t) ^ 2) := by
    refine intervalIntegral.integral_mono_on ha.le (hcont1.intervalIntegrable 0 a)
      (hcont2.intervalIntegrable 0 a) fun t _ => ?_
    have hr_sq : r₁ ^ 2 ≤ r₂ ^ 2 := by nlinarith
    nlinarith [sq_nonneg (minSol E a r₂ t)]
  linarith

/-- Nonnegativity of `h_a(r) = d_a(r) - d_a(0)` for `r ≥ 0`. -/
theorem hFunc_nonneg {E a r : ℝ} (ha : 0 < a) (hE : E < Real.pi ^ 2 / a ^ 2) (hr : 0 ≤ r) :
    0 ≤ hFunc E a r :=
  sub_nonneg.mpr (dFunc_mono ha hE le_rfl hr)

/-- Monotonicity of `h_a(r)` in `r ≥ 0`. -/
theorem hFunc_mono {E a r₁ r₂ : ℝ} (ha : 0 < a) (hE : E < Real.pi ^ 2 / a ^ 2)
    (hr₁ : 0 ≤ r₁) (hle : r₁ ≤ r₂) :
    hFunc E a r₁ ≤ hFunc E a r₂ :=
  sub_le_sub_right (dFunc_mono ha hE hr₁ hle) _

/-- Exact derivative identity `∂_a log g_a(r) = -d_a(r)` for `0 < a` and `E < π² / a²`. -/
theorem hasDerivAt_log_gFunc {E a r : ℝ} (ha : 0 < a) (hE : E < Real.pi ^ 2 / a ^ 2) :
    HasDerivAt (fun x => Real.log (gFunc E x r)) (-dFunc E a r) a := by
  by_cases h1 : r ^ 2 < E
  · set z := Real.sqrt (E - r ^ 2)
    have hz : 0 < z := Real.sqrt_pos.mpr (by linarith)
    have hsin : 0 < Real.sin (a * z) := Real.sin_pos_of_pos_of_lt_pi (mul_pos ha hz) (az_lt_pi ha hE h1)
    have heq : (fun x => Real.log (gFunc E x r)) = fun x => Real.log (z / Real.sin (x * z)) := by
      ext x; simp [gFunc, h1, z]
    have hd_val : dFunc E a r = z * (Real.cos (a * z) / Real.sin (a * z)) := by
      simp [dFunc, h1, z]
    rw [heq, hd_val]
    have ha1 : HasDerivAt (fun x : ℝ => x * z) z a := by simpa using (hasDerivAt_id a).mul_const z
    have hd_sin : HasDerivAt (fun x : ℝ => Real.sin (x * z)) (Real.cos (a * z) * z) a := ha1.sin
    have hd_g : HasDerivAt (fun x : ℝ => z / Real.sin (x * z))
        ((0 * Real.sin (a * z) - z * (Real.cos (a * z) * z)) / (Real.sin (a * z)) ^ 2) a :=
      (hasDerivAt_const a z).div hd_sin hsin.ne'
    have hlog := hd_g.log (div_pos hz hsin).ne'
    convert hlog using 1
    field_simp [hz.ne', hsin.ne']; ring
  · by_cases h2 : r ^ 2 = E
    · have heq : (fun x => Real.log (gFunc E x r)) = fun x => Real.log (1 / x) := by
        ext x; simp [gFunc, h1, h2]
      have hd_val : dFunc E a r = 1 / a := by simp [dFunc, h1, h2]
      rw [heq, hd_val]
      have hd : HasDerivAt (fun x : ℝ => 1 / x) ((0 * a - 1 * 1) / a ^ 2) a :=
        (hasDerivAt_const a (1 : ℝ)).div (hasDerivAt_id a) ha.ne'
      have hlog := hd.log (one_div_pos.mpr ha).ne'
      convert hlog using 1
      field_simp [ha.ne']; ring
    · have hgt : E < r ^ 2 := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
      set u := Real.sqrt (r ^ 2 - E)
      have hu : 0 < u := Real.sqrt_pos.mpr (by linarith)
      have hsinh : 0 < Real.sinh (a * u) := sinh_pos_of_pos (mul_pos ha hu)
      have heq : (fun x => Real.log (gFunc E x r)) = fun x => Real.log (u / Real.sinh (x * u)) := by
        ext x; simp [gFunc, h1, h2, u]
      have hd_val : dFunc E a r = u * (Real.cosh (a * u) / Real.sinh (a * u)) := by
        simp [dFunc, h1, h2, u]
      rw [heq, hd_val]
      have ha1 : HasDerivAt (fun x : ℝ => x * u) u a := by simpa using (hasDerivAt_id a).mul_const u
      have hd_sinh : HasDerivAt (fun x : ℝ => Real.sinh (x * u)) (Real.cosh (a * u) * u) a := ha1.sinh
      have hd_g : HasDerivAt (fun x : ℝ => u / Real.sinh (x * u))
          ((0 * Real.sinh (a * u) - u * (Real.cosh (a * u) * u)) / (Real.sinh (a * u)) ^ 2) a :=
        (hasDerivAt_const a u).div hd_sinh hsinh.ne'
      have hlog := hd_g.log (div_pos hu hsinh).ne'
      convert hlog using 1
      field_simp [hu.ne', hsinh.ne']; ring

private lemma tendsto_mul_gFunc (E r : ℝ) :
    Tendsto (fun ε : ℝ => ε * gFunc E ε r) (𝓝[>] 0) (𝓝 1) := by
  by_cases h1 : r ^ 2 < E
  · set z := Real.sqrt (E - r ^ 2)
    have hz : 0 < z := Real.sqrt_pos.mpr (by linarith)
    have heq : (fun ε : ℝ => ε * gFunc E ε r) = fun ε => ε * (z / Real.sin (ε * z)) := by
      ext ε; simp [gFunc, h1, z]
    rw [heq]
    have hcont : ContinuousAt (fun ε : ℝ => ε * z) 0 := continuous_id.mul continuous_const |>.continuousAt
    have hcomp : Tendsto (fun ε : ℝ => ε * z) (𝓝[>] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa [zero_mul] using hcont.tendsto.mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) => (mul_pos hε hz).ne')
    have hinv := (tendsto_sin_div_self.comp hcomp).inv₀ one_ne_zero
    simp only [inv_one] at hinv
    refine hinv.congr' (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) => ?_)
    dsimp only [Function.comp_def]
    field_simp [hε.ne', hz.ne']
  · by_cases h2 : r ^ 2 = E
    · have heq : (fun ε : ℝ => ε * gFunc E ε r) = fun ε => ε * (1 / ε) := by
        ext ε; simp [gFunc, h1, h2]
      rw [heq]
      refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) => ?_)
      field_simp [hε.ne']
    · have hgt : E < r ^ 2 := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
      set u := Real.sqrt (r ^ 2 - E)
      have hu : 0 < u := Real.sqrt_pos.mpr (by linarith)
      have heq : (fun ε : ℝ => ε * gFunc E ε r) = fun ε => ε * (u / Real.sinh (ε * u)) := by
        ext ε; simp [gFunc, h1, h2, u]
      rw [heq]
      have hcont : ContinuousAt (fun ε : ℝ => ε * u) 0 := continuous_id.mul continuous_const |>.continuousAt
      have hcomp : Tendsto (fun ε : ℝ => ε * u) (𝓝[>] 0) (𝓝[≠] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa [zero_mul] using hcont.tendsto.mono_left nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) => (mul_pos hε hu).ne')
      have hinv := (tendsto_sinh_div_self.comp hcomp).inv₀ one_ne_zero
      simp only [inv_one] at hinv
      refine hinv.congr' (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) => ?_)
      dsimp only [Function.comp_def]
      field_simp [hε.ne', hu.ne']

/-- Limit `ε * g_ε(0) → 1` as `ε → 0⁺` for any fixed real `E`. -/
theorem tendsto_mul_gFunc_zero (E : ℝ) :
    Tendsto (fun ε : ℝ => ε * gFunc E ε 0) (𝓝[>] 0) (𝓝 1) :=
  tendsto_mul_gFunc E 0

/-- Helper: `dFunc E a r - 1 / a → 0` as `a → 0⁺`. -/
private lemma tendsto_dFunc_sub_inv (E r : ℝ) :
    Tendsto (fun a : ℝ => dFunc E a r - 1 / a) (𝓝[>] 0) (𝓝 0) := by
  by_cases h1 : r ^ 2 < E
  · set z := Real.sqrt (E - r ^ 2)
    have hz : 0 < z := Real.sqrt_pos.mpr (by linarith)
    have heq : ∀ a : ℝ, dFunc E a r - 1 / a = z * (Real.cos (a * z) / Real.sin (a * z)) - 1 / a :=
      fun a => by simp [dFunc, h1, z]
    simp_rw [heq]
    -- Rewrite z cos(az)/sin(az) - 1/a = z * (a z cos(az) - sin(az)) / (a z sin(az))
    -- Note (x cos x - sin x) / x^2 = (cos x - 1)/x - (sin x - x)/x^2 → 0
    -- Even simpler: by L'Hôpital / MVT, |x cos x - sin x| ≤ x^2 for 0 < x ≤ 1!
    -- Indeed d/dx (x cos x - sin x) = -x sin x, so |x cos x - sin x| ≤ x * (x * 1) = x^2 (actually x^3/3)!
    have hsin_lb : ∀ x : ℝ, 0 < x → x ≤ 1 → x / 2 ≤ Real.sin x := by
      intro x hx hx1
      have h := Real.sin_gt_sub_cube hx
      have hx2 : x ^ 2 ≤ 1 := by nlinarith
      have hx3 : x ^ 3 ≤ x := by nlinarith
      linarith
    have hbound3 : ∀ x : ℝ, 0 < x → x ≤ 1 → |x * Real.cos x - Real.sin x| ≤ x ^ 3 := by
      intro x hx hx1
      have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) x, HasDerivAt (fun s => s * Real.cos s - Real.sin s) (-(t * Real.sin t)) t := by
        intro t _
        have h1' : HasDerivAt (fun s => s * Real.cos s) (1 * Real.cos t + t * (-Real.sin t)) t :=
          (hasDerivAt_id t).mul (Real.hasDerivAt_cos t)
        convert h1'.sub (Real.hasDerivAt_sin t) using 1; ring
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun s => s * Real.cos s - Real.sin s)
        (f' := fun t => -(t * Real.sin t))
        (s := Set.Icc 0 x) (C := x ^ 2)
        (fun t ht => (hderiv t ht).hasDerivWithinAt)
        (fun t ht => by
          rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg ht.1]
          have hst : |Real.sin t| ≤ t := by
            rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2, Real.two_le_pi]))]
            exact Real.sin_le ht.1
          nlinarith [ht.1, ht.2])
        (convex_Icc 0 x) (Set.left_mem_Icc.mpr hx.le) (Set.right_mem_Icc.mpr hx.le)
      simpa [Real.norm_eq_abs, Real.sin_zero, pow_succ, sq, abs_of_pos hx] using hmvt
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    refine ⟨min (1 / z) (ε / (2 * z ^ 2 + 1)), by positivity, fun a (ha : 0 < a) hdist => ?_⟩
    have ha_lt : a < min (1 / z) (ε / (2 * z ^ 2 + 1)) := by
      simpa [Real.dist_eq, abs_of_pos ha] using hdist
    have haz_le1 : a * z ≤ 1 := by
      have : a ≤ 1 / z := ha_lt.le.trans (min_le_left _ _)
      exact (le_div_iff₀ hz).mp this
    have haz_pos : 0 < a * z := mul_pos ha hz
    have hsin_pos : 0 < Real.sin (a * z) := by linarith [hsin_lb (a * z) haz_pos haz_le1]
    have hrew : z * (Real.cos (a * z) / Real.sin (a * z)) - 1 / a =
        (a * z * Real.cos (a * z) - Real.sin (a * z)) / (a * Real.sin (a * z)) := by
      rw [mul_div_assoc', div_sub_div _ _ hsin_pos.ne' ha.ne']
      ring
    rw [Real.dist_eq, sub_zero, hrew, abs_div, abs_of_pos (mul_pos ha hsin_pos)]
    have hnum := hbound3 (a * z) haz_pos haz_le1
    have hden : a * (a * z / 2) ≤ a * Real.sin (a * z) :=
      mul_le_mul_of_nonneg_left (hsin_lb (a * z) haz_pos haz_le1) ha.le
    calc |a * z * Real.cos (a * z) - Real.sin (a * z)| / (a * Real.sin (a * z))
        ≤ (a * z) ^ 3 / (a * (a * z / 2)) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = 2 * z ^ 2 * a := by field_simp [ha.ne', hz.ne']
      _ < ε := by
          have ha2 : a < ε / (2 * z ^ 2 + 1) := ha_lt.trans_le (min_le_right _ _)
          have h2 : a * (2 * z ^ 2 + 1) < ε := (lt_div_iff₀ (by positivity)).mp ha2
          nlinarith
  · by_cases h2 : r ^ 2 = E
    · have heq : ∀ a : ℝ, dFunc E a r - 1 / a = 0 := fun a => by simp [dFunc, h1, h2]
      simp_rw [heq]; exact tendsto_const_nhds
    · have hgt : E < r ^ 2 := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
      set u := Real.sqrt (r ^ 2 - E)
      have hu : 0 < u := Real.sqrt_pos.mpr (by linarith)
      have heq : ∀ a : ℝ, dFunc E a r - 1 / a = u * (Real.cosh (a * u) / Real.sinh (a * u)) - 1 / a :=
        fun a => by simp [dFunc, h1, h2, u]
      simp_rw [heq]
      -- Similarly for sinh: d/dt (t cosh t - sinh t) = t sinh t, and for 0 ≤ t ≤ 1, sinh t ≤ 2 t
      have hsinh_ub : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → Real.sinh t ≤ 3 * t := by
        intro t ht0 ht1
        have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivAt Real.sinh (Real.cosh s) s :=
          fun s _ => Real.hasDerivAt_sinh s
        have he1_le4 : Real.exp 1 ≤ 4 := by
          have h1' : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
            linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
          have h2' : Real.exp (1 / 2 : ℝ) ≤ 2 := by
            have hmul : Real.exp (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ)) = 1 := by
              rw [← Real.exp_add]; norm_num
            nlinarith [Real.exp_pos (1 / 2 : ℝ)]
          have h3' : Real.exp (1 : ℝ) = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
            rw [← Real.exp_add]; norm_num
          nlinarith [Real.exp_pos (1 / 2 : ℝ)]
        have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := Real.sinh) (f' := Real.cosh) (s := Set.Icc 0 t) (C := 3)
          (fun s hs => (hderiv s hs).hasDerivWithinAt)
          (fun s hs => by
            rw [Real.norm_eq_abs, abs_of_pos (Real.cosh_pos s), Real.cosh_eq]
            have he1 : Real.exp s ≤ Real.exp 1 := Real.exp_le_exp.mpr (hs.2.trans ht1)
            have he2 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hs.1])
            linarith)
          (convex_Icc 0 t) (Set.left_mem_Icc.mpr ht0) (Set.right_mem_Icc.mpr ht0)
        have hnn : 0 ≤ Real.sinh t := by
          rw [Real.sinh_eq]; linarith [Real.exp_le_exp.mpr (by linarith : -t ≤ t)]
        simpa [Real.norm_eq_abs, Real.sinh_zero, abs_of_nonneg hnn, abs_of_nonneg ht0] using hmvt
      have hbound3 : ∀ x : ℝ, 0 < x → x ≤ 1 → |x * Real.cosh x - Real.sinh x| ≤ 3 * x ^ 3 := by
        intro x hx hx1
        have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) x, HasDerivAt (fun s => s * Real.cosh s - Real.sinh s) (t * Real.sinh t) t := by
          intro t _
          have h1' : HasDerivAt (fun s => s * Real.cosh s) (1 * Real.cosh t + t * Real.sinh t) t :=
            (hasDerivAt_id t).mul (Real.hasDerivAt_cosh t)
          convert h1'.sub (Real.hasDerivAt_sinh t) using 1; ring
        have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := fun s => s * Real.cosh s - Real.sinh s) (f' := fun t => t * Real.sinh t)
          (s := Set.Icc 0 x) (C := 3 * x ^ 2)
          (fun t ht => (hderiv t ht).hasDerivWithinAt)
          (fun t ht => by
            have hnn : 0 ≤ Real.sinh t := by
              rw [Real.sinh_eq]; linarith [Real.exp_le_exp.mpr (by linarith [ht.1] : -t ≤ t)]
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ht.1, abs_of_nonneg hnn]
            have hub := hsinh_ub t ht.1 (ht.2.trans hx1)
            nlinarith [ht.1, ht.2])
          (convex_Icc 0 x) (Set.left_mem_Icc.mpr hx.le) (Set.right_mem_Icc.mpr hx.le)
        simpa [Real.norm_eq_abs, Real.sinh_zero, pow_succ, sq, mul_assoc, abs_of_pos hx] using hmvt
      have hsinh_lb : ∀ x : ℝ, 0 < x → x ≤ Real.sinh x := by
        intro x hx
        have hd : ∀ t ∈ Set.Icc (0 : ℝ) x, HasDerivAt (fun s => Real.sinh s - s) (Real.cosh t - 1) t :=
          fun t _ => (Real.hasDerivAt_sinh t).sub (hasDerivAt_id t)
        have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
          (Real.continuous_sinh.sub continuous_id).continuousOn
          (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            have hd' : deriv (fun s => Real.sinh s - s) t = Real.cosh t - 1 :=
              (hd t (interior_subset ht)).deriv
            change 0 ≤ deriv (fun s => Real.sinh s - s) t
            rw [hd']
            linarith [Real.one_le_cosh t])
        have h0 := hmono (Set.left_mem_Icc.mpr hx.le) (Set.right_mem_Icc.mpr hx.le) hx.le
        simpa [Real.sinh_zero] using h0
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      refine ⟨min (1 / u) (ε / (3 * u ^ 2 + 1)), by positivity, fun a (ha : 0 < a) hdist => ?_⟩
      have ha_lt : a < min (1 / u) (ε / (3 * u ^ 2 + 1)) := by
        simpa [Real.dist_eq, abs_of_pos ha] using hdist
      have hau_le1 : a * u ≤ 1 := (le_div_iff₀ hu).mp (ha_lt.le.trans (min_le_left _ _))
      have hau_pos : 0 < a * u := mul_pos ha hu
      have hsinh_pos : 0 < Real.sinh (a * u) := sinh_pos_of_pos hau_pos
      have hrew : u * (Real.cosh (a * u) / Real.sinh (a * u)) - 1 / a =
          (a * u * Real.cosh (a * u) - Real.sinh (a * u)) / (a * Real.sinh (a * u)) := by
        rw [mul_div_assoc', div_sub_div _ _ hsinh_pos.ne' ha.ne']; ring
      rw [Real.dist_eq, sub_zero, hrew, abs_div, abs_of_pos (mul_pos ha hsinh_pos)]
      have hnum := hbound3 (a * u) hau_pos hau_le1
      have hden : a * (a * u) ≤ a * Real.sinh (a * u) :=
        mul_le_mul_of_nonneg_left (hsinh_lb (a * u) hau_pos) ha.le
      calc |a * u * Real.cosh (a * u) - Real.sinh (a * u)| / (a * Real.sinh (a * u))
          ≤ (3 * (a * u) ^ 3) / (a * (a * u)) :=
            div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = 3 * u ^ 2 * a := by field_simp [ha.ne', hu.ne']
        _ < ε := by
            have ha2 : a < ε / (3 * u ^ 2 + 1) := ha_lt.trans_le (min_le_right _ _)
            have h2 : a * (3 * u ^ 2 + 1) < ε := (lt_div_iff₀ (by positivity)).mp ha2
            nlinarith

/-- Helper: `a ↦ hFunc E a r` is continuous on `(0, l]` and tends to `0` as `a → 0⁺`. -/
private lemma continuousOn_hFunc_a {E l r : ℝ} (hl : 0 < l) (hE : E < Real.pi ^ 2 / l ^ 2) :
    ContinuousOn (fun a : ℝ => if a = 0 then 0 else hFunc E a r) (Set.Icc 0 l) := by
  have hE_sub : ∀ a ∈ Set.Ioc (0 : ℝ) l, E < Real.pi ^ 2 / a ^ 2 := fun a ha => by
    have h1 : Real.pi ^ 2 / l ^ 2 ≤ Real.pi ^ 2 / a ^ 2 :=
      div_le_div_of_nonneg_left (sq_nonneg Real.pi) (sq_pos_of_pos ha.1) (by nlinarith [ha.1, ha.2])
    linarith
  have hd_cont : ∀ s : ℝ, ∀ a ∈ Set.Ioc (0 : ℝ) l, ContinuousAt (fun x : ℝ => dFunc E x s) a := by
    intro s a ha
    have hEa := hE_sub a ha
    by_cases h1 : s ^ 2 < E
    · set z := Real.sqrt (E - s ^ 2)
      have hz : 0 < z := Real.sqrt_pos.mpr (by linarith)
      have hsin : Real.sin (a * z) ≠ 0 :=
        (Real.sin_pos_of_pos_of_lt_pi (mul_pos ha.1 hz) (az_lt_pi ha.1 hEa h1)).ne'
      have heq : (fun x : ℝ => dFunc E x s) = fun x => z * (Real.cos (x * z) / Real.sin (x * z)) := by
        ext x; simp [dFunc, h1, z]
      rw [heq]
      have hc1 : ContinuousAt (fun x : ℝ => Real.cos (x * z)) a :=
        (Real.continuous_cos.comp (continuous_id.mul continuous_const)).continuousAt
      have hc2 : ContinuousAt (fun x : ℝ => Real.sin (x * z)) a :=
        (Real.continuous_sin.comp (continuous_id.mul continuous_const)).continuousAt
      exact ContinuousAt.mul continuousAt_const (hc1.div hc2 hsin)
    · by_cases h2 : s ^ 2 = E
      · have heq : (fun x : ℝ => dFunc E x s) = fun x => 1 / x := by ext x; simp [dFunc, h2]
        rw [heq]
        exact ContinuousAt.div continuousAt_const continuousAt_id ha.1.ne'
      · have hgt : E < s ^ 2 := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
        set u := Real.sqrt (s ^ 2 - E)
        have hu : 0 < u := Real.sqrt_pos.mpr (by linarith)
        have hsinh : Real.sinh (a * u) ≠ 0 := (sinh_pos_of_pos (mul_pos ha.1 hu)).ne'
        have heq : (fun x : ℝ => dFunc E x s) = fun x => u * (Real.cosh (x * u) / Real.sinh (x * u)) := by
          ext x; simp [dFunc, h1, h2, u]
        rw [heq]
        have hc1 : ContinuousAt (fun x : ℝ => Real.cosh (x * u)) a :=
          (Real.continuous_cosh.comp (continuous_id.mul continuous_const)).continuousAt
        have hc2 : ContinuousAt (fun x : ℝ => Real.sinh (x * u)) a :=
          (Real.continuous_sinh.comp (continuous_id.mul continuous_const)).continuousAt
        exact ContinuousAt.mul continuousAt_const (hc1.div hc2 hsinh)
  intro a ha
  by_cases ha0 : a = 0
  · subst ha0
    rw [ContinuousWithinAt]
    simp only [↓reduceIte]
    have hlim : Tendsto (fun x : ℝ => hFunc E x r) (𝓝[>] 0) (𝓝 0) := by
      have h := (tendsto_dFunc_sub_inv E r).sub (tendsto_dFunc_sub_inv E 0)
      rw [sub_self] at h
      refine h.congr fun x => by simp [hFunc]
    rw [Metric.tendsto_nhdsWithin_nhds] at hlim ⊢
    intro ε hε
    obtain ⟨δ, hδ, hbound⟩ := hlim ε hε
    refine ⟨δ, hδ, fun x hx hxd => ?_⟩
    by_cases hx0 : x = 0
    · simp [hx0, hε]
    · have hxpos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
      simpa [hx0] using hbound hxpos hxd
  · have ha_pos : 0 < a := lt_of_le_of_ne ha.1 (Ne.symm ha0)
    have hc : ContinuousAt (fun x : ℝ => hFunc E x r) a :=
      (hd_cont r a ⟨ha_pos, ha.2⟩).sub (hd_cont 0 a ⟨ha_pos, ha.2⟩)
    have hev : (fun x : ℝ => if x = 0 then 0 else hFunc E x r) =ᶠ[𝓝 a] fun x => hFunc E x r :=
      Filter.eventually_of_mem (Ioi_mem_nhds ha_pos) fun x (hx : 0 < x) => if_neg hx.ne'
    exact (hc.congr hev.symm).continuousWithinAt

/-- Exact integral identity `∫_0^l h_a(r) da = log (g_l(0) / g_l(r))` for `0 < l`, `E < π² / l²`,
and `r ≥ 0`. -/
theorem integral_hFunc_eq_log_ratio {E l r : ℝ} (hl : 0 < l) (hE : E < Real.pi ^ 2 / l ^ 2)
    (hr : 0 ≤ r) :
    ∫ a in (0 : ℝ)..l, hFunc E a r = Real.log (gFunc E l 0 / gFunc E l r) := by
  let F : ℝ → ℝ := fun a => if a = 0 then 0 else Real.log (gFunc E a 0) - Real.log (gFunc E a r)
  let h0 : ℝ → ℝ := fun a => if a = 0 then 0 else hFunc E a r
  have hE_sub : ∀ a ∈ Set.Ioc (0 : ℝ) l, E < Real.pi ^ 2 / a ^ 2 := fun a ha => by
    have h1 : Real.pi ^ 2 / l ^ 2 ≤ Real.pi ^ 2 / a ^ 2 :=
      div_le_div_of_nonneg_left (sq_nonneg Real.pi) (sq_pos_of_pos ha.1) (by nlinarith [ha.1, ha.2])
    linarith
  have hF_deriv : ∀ a ∈ Set.Ioo (0 : ℝ) l, HasDerivAt F (h0 a) a := fun a ha => by
    have hEa := hE_sub a ⟨ha.1, ha.2.le⟩
    have h0' := hasDerivAt_log_gFunc (r := 0) ha.1 hEa
    have hr' := hasDerivAt_log_gFunc (r := r) ha.1 hEa
    have hev : F =ᶠ[𝓝 a] fun x => Real.log (gFunc E x 0) - Real.log (gFunc E x r) :=
      Filter.eventually_of_mem (Ioi_mem_nhds ha.1) fun x (hx : 0 < x) => if_neg hx.ne'
    have hd : HasDerivAt F (-dFunc E a 0 - -dFunc E a r) a := (h0'.sub hr').congr_of_eventuallyEq hev
    convert hd using 1
    simp [h0, hFunc, ha.1.ne']; ring
  have hF_cont : ContinuousOn F (Set.Icc 0 l) := by
    intro a ha
    by_cases ha0 : a = 0
    · subst ha0
      rw [ContinuousWithinAt]
      simp only [F, ↓reduceIte]
      have hdiv := (tendsto_mul_gFunc E 0).div (tendsto_mul_gFunc E r) one_ne_zero
      rw [div_one] at hdiv
      have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp hdiv
      rw [Real.log_one] at hlog
      rw [Metric.tendsto_nhdsWithin_nhds] at hlog ⊢
      intro ε hε
      obtain ⟨δ, hδ, hbound⟩ := hlog ε hε
      refine ⟨min δ l, lt_min hδ hl, fun x hx hxd => ?_⟩
      by_cases hx0 : x = 0
      · simp [hx0, hε]
      · have hxpos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
        have hxl : x ≤ l := hx.2
        have hEx := hE_sub x ⟨hxpos, hxl⟩
        have hg0 : 0 < gFunc E x 0 := gFunc_pos hxpos hEx le_rfl
        have hgr : 0 < gFunc E x r := gFunc_pos hxpos hEx hr
        have hEq_log : Real.log (gFunc E x 0) - Real.log (gFunc E x r) =
            Real.log ((x * gFunc E x 0) / (x * gFunc E x r)) := by
          rw [mul_div_mul_left _ _ hxpos.ne', Real.log_div hg0.ne' hgr.ne']
        have hxd' : dist x 0 < δ := hxd.trans_le (min_le_left _ _)
        simpa [hx0, hEq_log] using hbound hxpos hxd'
    · have ha_pos : 0 < a := lt_of_le_of_ne ha.1 (Ne.symm ha0)
      have hEa := hE_sub a ⟨ha_pos, ha.2⟩
      have hd : HasDerivAt (fun x => Real.log (gFunc E x 0) - Real.log (gFunc E x r))
          (-dFunc E a 0 - -dFunc E a r) a :=
        (hasDerivAt_log_gFunc ha_pos hEa).sub (hasDerivAt_log_gFunc ha_pos hEa)
      have hev : F =ᶠ[𝓝 a] fun x => Real.log (gFunc E x 0) - Real.log (gFunc E x r) :=
        Filter.eventually_of_mem (Ioi_mem_nhds ha_pos) fun x (hx : 0 < x) => if_neg hx.ne'
      exact (hd.continuousAt.congr hev.symm).continuousWithinAt
  have hint_h0 : IntervalIntegrable h0 volume 0 l :=
    (continuousOn_hFunc_a hl hE).intervalIntegrable_of_Icc hl.le
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hl.le hF_cont hF_deriv hint_h0
  have hint_eq : ∫ a in (0 : ℝ)..l, hFunc E a r = ∫ a in (0 : ℝ)..l, h0 a := by
    rw [intervalIntegral.integral_of_le hl.le, intervalIntegral.integral_of_le hl.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun a ha => ?_
    simp [h0, ha.1.ne']
  rw [hint_eq, hFTC]
  have hg0 : 0 < gFunc E l 0 := gFunc_pos hl hE le_rfl
  have hgr : 0 < gFunc E l r := gFunc_pos hl hE hr
  simp [F, hl.ne', Real.log_div hg0.ne' hgr.ne']

/-- Antitonicity of `g_a(r)` in `r ≥ 0`. -/
theorem gFunc_antitone {E a r₁ r₂ : ℝ} (ha : 0 < a) (hE : E < Real.pi ^ 2 / a ^ 2)
    (hr₁ : 0 ≤ r₁) (hle : r₁ ≤ r₂) :
    gFunc E a r₂ ≤ gFunc E a r₁ := by
  have hr₂ : 0 ≤ r₂ := hr₁.trans hle
  have h1 := integral_hFunc_eq_log_ratio ha hE hr₁
  have h2 := integral_hFunc_eq_log_ratio ha hE hr₂
  have hE_sub : ∀ s ∈ Set.Ioc (0 : ℝ) a, E < Real.pi ^ 2 / s ^ 2 := fun s hs => by
    have : Real.pi ^ 2 / a ^ 2 ≤ Real.pi ^ 2 / s ^ 2 :=
      div_le_div_of_nonneg_left (sq_nonneg Real.pi) (sq_pos_of_pos hs.1) (by nlinarith [hs.1, hs.2])
    linarith
  have hi1 : IntervalIntegrable (fun s => hFunc E s r₁) volume 0 a := by
    have hc : IntervalIntegrable (fun s => if s = 0 then 0 else hFunc E s r₁) volume 0 a :=
      (continuousOn_hFunc_a ha hE (r := r₁)).intervalIntegrable_of_Icc ha.le
    refine hc.congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
    rw [Set.uIoc_of_le ha.le] at hs
    simp [hs.1.ne']
  have hi2 : IntervalIntegrable (fun s => hFunc E s r₂) volume 0 a := by
    have hc : IntervalIntegrable (fun s => if s = 0 then 0 else hFunc E s r₂) volume 0 a :=
      (continuousOn_hFunc_a ha hE (r := r₂)).intervalIntegrable_of_Icc ha.le
    refine hc.congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
    rw [Set.uIoc_of_le ha.le] at hs
    simp [hs.1.ne']
  have hle_int : ∫ s in (0 : ℝ)..a, hFunc E s r₁ ≤ ∫ s in (0 : ℝ)..a, hFunc E s r₂ := by
    rw [intervalIntegral.integral_of_le ha.le, intervalIntegral.integral_of_le ha.le]
    refine setIntegral_mono_on (hi1.1) (hi2.1) measurableSet_Ioc fun s hs => ?_
    exact hFunc_mono hs.1 (hE_sub s hs) hr₁ hle
  rw [h1, h2] at hle_int
  have hg0 : 0 < gFunc E a 0 := gFunc_pos ha hE le_rfl
  have hg1 : 0 < gFunc E a r₁ := gFunc_pos ha hE hr₁
  have hg2 : 0 < gFunc E a r₂ := gFunc_pos ha hE hr₂
  have hdiv : gFunc E a 0 / gFunc E a r₁ ≤ gFunc E a 0 / gFunc E a r₂ :=
    (Real.log_le_log_iff (div_pos hg0 hg1) (div_pos hg0 hg2)).mp hle_int
  have hmul := (div_le_div_iff₀ hg1 hg2).mp hdiv
  nlinarith

/-- Exponential high-frequency decay: for `0 < a`, `E < π² / a²`, and `r ≥ 0`,
`g_a(r) ≤ C * exp(-a * r / 2)`. -/
theorem gFunc_exp_decay {E a : ℝ} (ha : 0 < a) (hE : E < Real.pi ^ 2 / a ^ 2) :
    ∃ C > 0, ∀ r : ℝ, 0 ≤ r → gFunc E a r ≤ C * Real.exp (-(a / 2) * r) := by
  let R0 : ℝ := max (2 * Real.sqrt (max E 0) + 2) (2 / a + 1)
  have hR0_pos : 0 < R0 := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hcont : ContinuousOn (fun r => gFunc E a r * Real.exp ((a / 2) * r)) (Set.Icc 0 R0) :=
    ((continuousOn_gFunc ha hE).mono (fun r (hr : r ∈ Set.Icc 0 R0) => hr.1)).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  obtain ⟨r_max, _, hr_max⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hR0_pos.le) hcont
  set C1 := max (gFunc E a r_max * Real.exp ((a / 2) * r_max)) 1
  set C2 := 16 / (a * (1 - Real.exp (-2)))
  set C := max C1 C2
  have hC1_pos : 0 < C1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hC_pos : 0 < C := hC1_pos.trans_le (le_max_left _ _)
  refine ⟨C, hC_pos, fun r hr => ?_⟩
  by_cases hle : r ≤ R0
  · have hbound : gFunc E a r * Real.exp ((a / 2) * r) ≤ C :=
      (hr_max ⟨hr, hle⟩).trans ((le_max_left _ _).trans (le_max_left _ _))
    calc gFunc E a r
        = (gFunc E a r * Real.exp ((a / 2) * r)) * Real.exp (-(a / 2) * r) := by
            rw [mul_assoc, ← Real.exp_add]; ring_nf; simp
      _ ≤ C * Real.exp (-(a / 2) * r) :=
            mul_le_mul_of_nonneg_right hbound (Real.exp_pos _).le
  · have hgt_R0 : R0 < r := not_le.mp hle
    have hR1 : 2 * Real.sqrt (max E 0) + 2 ≤ R0 := le_max_left _ _
    have hR2 : 2 / a + 1 ≤ R0 := le_max_right _ _
    have hr_gt_E : E < r ^ 2 := by
      have h1 : Real.sqrt (max E 0) < r := by linarith [Real.sqrt_nonneg (max E 0)]
      have h2 : max E 0 < r ^ 2 := by
        calc max E 0 = (Real.sqrt (max E 0)) ^ 2 := (Real.sq_sqrt (le_max_right E 0)).symm
          _ < r ^ 2 := by nlinarith [Real.sqrt_nonneg (max E 0)]
      exact (le_max_left E 0).trans_lt h2
    have hg_eq : gFunc E a r = Real.sqrt (r ^ 2 - E) / Real.sinh (a * Real.sqrt (r ^ 2 - E)) := by
      simp [gFunc, not_lt.mpr hr_gt_E.le, hr_gt_E.ne']
    rw [hg_eq]
    set u := Real.sqrt (r ^ 2 - E)
    have hu_ge : (3 / 4 : ℝ) * r ≤ u := by
      have hsq : ((3 / 4 : ℝ) * r) ^ 2 ≤ r ^ 2 - E := by
        have hE_le : E ≤ (r / 2) ^ 2 := by
          have h1 : Real.sqrt (max E 0) ≤ r / 2 := by linarith
          calc E ≤ max E 0 := le_max_left E 0
            _ = (Real.sqrt (max E 0)) ^ 2 := (Real.sq_sqrt (le_max_right E 0)).symm
            _ ≤ (r / 2) ^ 2 := by nlinarith [Real.sqrt_nonneg (max E 0)]
        nlinarith
      calc (3 / 4 : ℝ) * r = Real.sqrt (((3 / 4 : ℝ) * r) ^ 2) := (Real.sqrt_sq (by linarith)).symm
        _ ≤ Real.sqrt (r ^ 2 - E) := Real.sqrt_le_sqrt hsq
    have hu_pos : 0 < u := by linarith
    have hau_ge1 : 1 ≤ a * u := by
      have h1 : 2 / a < r := by linarith
      have h2 : 2 < r * a := (div_lt_iff₀ ha).mp h1
      nlinarith
    have hsinh_lb : ((1 - Real.exp (-2)) / 2) * Real.exp (a * u) ≤ Real.sinh (a * u) := by
      rw [Real.sinh_eq]
      have h1 : Real.exp (-(a * u)) ≤ Real.exp (-2) * Real.exp (a * u) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)
      linarith
    have h1m_pos : 0 < 1 - Real.exp (-2) := by
      have : Real.exp (-2) < Real.exp 0 := Real.exp_lt_exp.mpr (by norm_num)
      rw [Real.exp_zero] at this; linarith
    have hu_exp : u ≤ (4 / a) * Real.exp ((a / 4) * u) := by
      have h1 : (a / 4) * u + 1 ≤ Real.exp ((a / 4) * u) := Real.add_one_le_exp _
      have h2 : (a / 4) * u ≤ Real.exp ((a / 4) * u) := by linarith
      have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 4 / a by positivity)
      have h4 : (4 / a) * ((a / 4) * u) = u := by field_simp [ha.ne']
      linarith
    have hC2_le : C2 ≤ C := le_max_right _ _
    have hexp_cmp : Real.exp ((a / 4) * u - a * u) ≤ Real.exp (-(a / 2) * r) :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc u / Real.sinh (a * u)
        ≤ ((4 / a) * Real.exp ((a / 4) * u)) / (((1 - Real.exp (-2)) / 2) * Real.exp (a * u)) :=
          div_le_div₀ (by positivity) hu_exp (by positivity) hsinh_lb
      _ = (8 / (a * (1 - Real.exp (-2)))) * Real.exp ((a / 4) * u - a * u) := by
          rw [Real.exp_sub]; field_simp [ha.ne', h1m_pos.ne', (Real.exp_pos (a * u)).ne']; ring
      _ ≤ C2 * Real.exp (-(a / 2) * r) := by
          have h8 : 8 / (a * (1 - Real.exp (-2))) ≤ C2 := by
            dsimp only [C2]; gcongr; norm_num
          exact mul_le_mul h8 hexp_cmp (Real.exp_pos _).le (by positivity)
      _ ≤ C * Real.exp (-(a / 2) * r) := mul_le_mul_of_nonneg_right hC2_le (Real.exp_pos _).le

end SlabTransmission.FreeSlab
end
