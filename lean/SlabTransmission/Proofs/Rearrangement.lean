-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SlabTransmission.Defs.Core
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.MeanInequalitiesPow

@[expose] public section

open MeasureTheory Set Filter Topology Real Classical
open scoped ENNReal

noncomputable section

namespace SlabTransmission.Rearrangement

/-- Berezin–Li–Yau frequency-ball rearrangement inequality (Section 3):
if `0 ≤ ρ(ξ) ≤ M` a.e. on `ℝ^k`, `∫ ρ = N`, `M * |B(0, R)| = N`, and `h : ℝ → ℝ` is
monotone on `[0, ∞)`, then filling the frequency ball `B(0, R)` at density `M` minimizes
`∫ h(‖ξ‖) ρ(ξ) dξ`. -/
theorem berezin_li_yau_rearrangement {k : ℕ} {ρ : Euc k → ℝ} {h : ℝ → ℝ} {M R : ℝ}
    (_hM : 0 ≤ M) (hR : 0 ≤ R)
    (hρ_int : Integrable ρ)
    (hρ_nn : ∀ᵐ ξ : Euc k, 0 ≤ ρ ξ)
    (hρ_le : ∀ᵐ ξ : Euc k, ρ ξ ≤ M)
    (hN : ∫ ξ : Euc k, ρ ξ = M * (volume (Metric.ball (0 : Euc k) R)).toReal)
    (hh_mono : MonotoneOn h (Set.Ici 0))
    (hhρ_int : Integrable (fun ξ : Euc k => h ‖ξ‖ * ρ ξ))
    (hhB_int : Integrable (fun ξ : Euc k => h ‖ξ‖ * ((Metric.ball (0 : Euc k) R).indicator (fun _ => M) ξ))) :
    ∫ ξ : Euc k, h ‖ξ‖ * ((Metric.ball (0 : Euc k) R).indicator (fun _ => M) ξ) ≤
      ∫ ξ : Euc k, h ‖ξ‖ * ρ ξ := by
  let B : Set (Euc k) := Metric.ball (0 : Euc k) R
  let f : Euc k → ℝ := B.indicator (fun _ => M)
  have hf_int : Integrable f :=
    integrable_indicator_iff measurableSet_ball |>.mpr
      (integrableOn_const (by exact measure_ball_lt_top.ne))
  have hf_integral : ∫ ξ : Euc k, f ξ = M * (volume B).toReal := by
    change ∫ ξ : Euc k, B.indicator (fun _ => M) ξ = M * (volume B).toReal
    rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
  have hdiff_zero : ∫ ξ : Euc k, (ρ ξ - f ξ) = 0 := by
    rw [integral_sub hρ_int hf_int, hN, hf_integral, sub_self]
  have hpoint : ∀ᵐ ξ : Euc k, 0 ≤ (h ‖ξ‖ - h R) * (ρ ξ - f ξ) := by
    filter_upwards [hρ_nn, hρ_le] with ξ hnn hle
    by_cases hξ : ξ ∈ B
    · have hnorm_lt : ‖ξ‖ < R := by simpa [B, Metric.mem_ball, dist_zero_right] using hξ
      have hhle : h ‖ξ‖ ≤ h R := hh_mono (norm_nonneg ξ) hR hnorm_lt.le
      have hfξ : f ξ = M := Set.indicator_of_mem hξ _
      rw [hfξ]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hhle) (sub_nonpos.mpr hle)
    · have hnorm_ge : R ≤ ‖ξ‖ := by
        simpa [B, Metric.mem_ball, dist_zero_right, not_lt] using hξ
      have hhge : h R ≤ h ‖ξ‖ := hh_mono hR (norm_nonneg ξ) hnorm_ge
      have hfξ : f ξ = 0 := Set.indicator_of_notMem hξ _
      rw [hfξ, sub_zero]
      exact mul_nonneg (sub_nonneg.mpr hhge) hnn
  have hInt_prod : Integrable (fun ξ : Euc k => (h ‖ξ‖ - h R) * (ρ ξ - f ξ)) := by
    have h1 : Integrable (fun ξ : Euc k => (h ‖ξ‖ * ρ ξ - h ‖ξ‖ * f ξ) - h R * (ρ ξ - f ξ)) :=
      (hhρ_int.sub hhB_int).sub ((hρ_int.sub hf_int).const_mul (h R))
    exact h1.congr (.of_forall fun ξ => by ring)
  have h0_le : 0 ≤ ∫ ξ : Euc k, (h ‖ξ‖ - h R) * (ρ ξ - f ξ) :=
    integral_nonneg_of_ae hpoint
  have hexpand : ∫ ξ : Euc k, (h ‖ξ‖ - h R) * (ρ ξ - f ξ) =
      (∫ ξ : Euc k, h ‖ξ‖ * ρ ξ) - (∫ ξ : Euc k, h ‖ξ‖ * f ξ) := by
    have hsub1 : Integrable (fun ξ : Euc k => h ‖ξ‖ * ρ ξ - h ‖ξ‖ * f ξ) :=
      (hhρ_int.sub hhB_int).congr (.of_forall fun _ => rfl)
    have hsub2 : Integrable (fun ξ : Euc k => h R * (ρ ξ - f ξ)) :=
      ((hρ_int.sub hf_int).const_mul (h R)).congr (.of_forall fun _ => rfl)
    have heq : (fun ξ : Euc k => (h ‖ξ‖ - h R) * (ρ ξ - f ξ)) =
        fun ξ : Euc k => (h ‖ξ‖ * ρ ξ - h ‖ξ‖ * f ξ) - h R * (ρ ξ - f ξ) := by
      ext ξ; ring
    rw [heq, integral_sub hsub1 hsub2, integral_sub hhρ_int hhB_int, integral_const_mul,
      hdiff_zero, mul_zero, sub_zero]
  linarith

/-- Helper: `q² s e^{q(x - s)}` is integrable on `Ioi 0` with integral `e^{q x}`. -/
private lemma integrableOn_and_integral_Ioi_exp {q : ℝ} (hq : 0 < q) (x : ℝ) :
    IntegrableOn (fun s : ℝ => q ^ 2 * Real.exp (q * (x - s)) * s) (Set.Ioi 0) ∧
    ∫ s in Set.Ioi (0 : ℝ), q ^ 2 * Real.exp (q * (x - s)) * s = Real.exp (q * x) := by
  let F : ℝ → ℝ := fun s => -(q * s + 1) * Real.exp (q * (x - s))
  let f' : ℝ → ℝ := fun s => q ^ 2 * Real.exp (q * (x - s)) * s
  have hF_deriv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivAt F (f' s) s := fun s _ => by
    have h1 : HasDerivAt (fun t : ℝ => -(q * t + 1)) (-q) s := by
      have ha : HasDerivAt (fun t : ℝ => q * t) q s := by simpa using (hasDerivAt_id s).const_mul q
      exact (ha.add_const 1).neg
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (q * (x - t))) (-q * Real.exp (q * (x - s))) s := by
      have hb : HasDerivAt (fun t : ℝ => x - t) (-1) s := by
        simpa using (hasDerivAt_id s).const_sub x
      have hc : HasDerivAt (fun t : ℝ => q * (x - t)) (-q) s := by
        simpa using hb.const_mul q
      simpa [mul_comm] using hc.exp
    convert h1.mul h2 using 1
    dsimp only [f']; ring
  have hF_tendsto : Tendsto F atTop (𝓝 0) := by
    have hqs : Tendsto (fun s : ℝ => q * s) atTop atTop :=
      Tendsto.const_mul_atTop hq tendsto_id
    have h1 : Tendsto (fun t : ℝ => t * Real.exp (-t)) atTop (𝓝 0) := by
      simpa [pow_one] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have h2 : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero
    have h3 : Tendsto (fun t : ℝ => (-Real.exp (q * x)) * (t * Real.exp (-t) + Real.exp (-t)))
        atTop (𝓝 0) := by
      simpa using (h1.add h2).const_mul (-Real.exp (q * x))
    refine (h3.comp hqs).congr fun s => ?_
    simp only [Function.comp_def, F]
    have hexp : Real.exp (q * (x - s)) = Real.exp (q * x) * Real.exp (-(q * s)) := by
      rw [mul_sub, sub_eq_add_neg, Real.exp_add]
    rw [hexp]; ring
  have hf'_nn : ∀ s ∈ Set.Ioi (0 : ℝ), 0 ≤ f' s := fun s hs => by
    dsimp only [f']; have : 0 < s := hs; positivity
  have hInt : IntegrableOn f' (Set.Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' hF_deriv hf'_nn hF_tendsto
  have hVal : ∫ s in Set.Ioi (0 : ℝ), f' s = 0 - F 0 :=
    integral_Ioi_of_hasDerivAt_of_nonneg' hF_deriv hf'_nn hF_tendsto
  have hF0 : F 0 = -Real.exp (q * x) := by simp [F]
  rw [hF0, sub_neg_eq_add, zero_add] at hVal
  exact ⟨hInt, hVal⟩

/-- Exact 1D Laplace-type integral for converting logarithmic positive parts to powers:
for `q > 0` and any `x : ℝ`, `∫_{-∞}^∞ q² e^{qu} (x - u)_+ du = e^{qx}`. -/
theorem integral_exp_mul_posPart {q : ℝ} (hq : 0 < q) (x : ℝ) :
    ∫ u : ℝ, q ^ 2 * Real.exp (q * u) * max (x - u) 0 = Real.exp (q * x) := by
  have hmp : MeasurePreserving (fun s : ℝ => x - s) volume volume :=
    Measure.measurePreserving_sub_left volume x
  have hchg : ∫ u : ℝ, q ^ 2 * Real.exp (q * u) * max (x - u) 0 =
      ∫ s : ℝ, q ^ 2 * Real.exp (q * (x - s)) * max s 0 := by
    have h := hmp.integral_comp' (f := MeasurableEquiv.subLeft x)
      (fun u : ℝ => q ^ 2 * Real.exp (q * u) * max (x - u) 0)
    have hrew : (fun s : ℝ => q ^ 2 * Real.exp (q * (MeasurableEquiv.subLeft x s)) *
        max (x - MeasurableEquiv.subLeft x s) 0) =
        fun s : ℝ => q ^ 2 * Real.exp (q * (x - s)) * max s 0 := by
      ext s; change q ^ 2 * Real.exp (q * (x - s)) * max (x - (x - s)) 0 = _
      rw [sub_sub_cancel]
    rw [← h, hrew]
  rw [hchg]
  have hsplit : ∫ s : ℝ, q ^ 2 * Real.exp (q * (x - s)) * max s 0 =
      ∫ s in Set.Ioi (0 : ℝ), q ^ 2 * Real.exp (q * (x - s)) * max s 0 := by
    symm
    refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs => ?_
    have hle : s ≤ 0 := not_lt.mp hs
    simp [max_eq_right hle]
  rw [hsplit]
  have hcongr : ∫ s in Set.Ioi (0 : ℝ), q ^ 2 * Real.exp (q * (x - s)) * max s 0 =
      ∫ s in Set.Ioi (0 : ℝ), q ^ 2 * Real.exp (q * (x - s)) * s := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    simp [max_eq_left (le_of_lt hs)]
  rw [hcongr]
  exact (integrableOn_and_integral_Ioi_exp hq x).2

private lemma lintegral_exp_mul_log_posPart {q : ℝ} (hq : 0 < q) {y : ℝ} (hy : 0 ≤ y) :
    ∫⁻ u : ℝ, ENNReal.ofReal (q ^ 2 * Real.exp (q * u)) *
      (if y = 0 then (0 : ℝ≥0∞) else ENNReal.ofReal (max (Real.log y - u) 0)) =
      ENNReal.ofReal (y ^ q) := by
  by_cases hy0 : y = 0
  · subst hy0
    simp [Real.zero_rpow hq.ne']
  · have hy_pos : 0 < y := lt_of_le_of_ne hy (Ne.symm hy0)
    simp only [hy0, ↓reduceIte]
    have hmul : ∀ u : ℝ, ENNReal.ofReal (q ^ 2 * Real.exp (q * u)) *
        ENNReal.ofReal (max (Real.log y - u) 0) =
        ENNReal.ofReal (q ^ 2 * Real.exp (q * u) * max (Real.log y - u) 0) := fun u =>
      (ENNReal.ofReal_mul (by positivity)).symm
    simp_rw [hmul]
    have hInt : Integrable (fun u : ℝ => q ^ 2 * Real.exp (q * u) * max (Real.log y - u) 0) := by
      let x := Real.log y
      have hIoi := (integrableOn_and_integral_Ioi_exp hq x).1
      have hInd : Integrable ((Set.Ioi (0 : ℝ)).indicator (fun s : ℝ => q ^ 2 * Real.exp (q * (x - s)) * s)) :=
        (integrable_indicator_iff measurableSet_Ioi).mpr hIoi
      have hInd2 : Integrable (fun s : ℝ => q ^ 2 * Real.exp (q * (x - s)) * max s 0) := by
        refine hInd.congr (.of_forall fun s => ?_)
        by_cases hs : s ∈ Set.Ioi (0 : ℝ)
        · have hs' : (0 : ℝ) < s := hs
          simp [Set.indicator_of_mem hs, max_eq_left hs'.le]
        · have hs' : s ≤ 0 := not_lt.mp hs
          simp [Set.indicator_of_notMem hs, max_eq_right hs']
      have hmp : MeasurePreserving (fun u : ℝ => x - u) volume volume :=
        Measure.measurePreserving_sub_left volume x
      have hcomp := hmp.integrable_comp_emb (MeasurableEquiv.subLeft x).measurableEmbedding |>.mpr hInd2
      refine hcomp.congr (.of_forall fun u => ?_)
      simp [Function.comp_def, MeasurableEquiv.subLeft, x]
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hInt
      (.of_forall fun u => by positivity)]
    rw [integral_exp_mul_posPart hq (Real.log y)]
    congr 1
    rw [Real.rpow_def_of_pos hy_pos, mul_comm]

/-- Continuous logarithm-to-power comparison (end of Section 3):
if an antitone nonnegative sequence `σ : ℕ → ℝ` with `σ → 0` and a nonnegative measurable
function `P : ℝ → ℝ` satisfy, for every `u : ℝ`,
`∑' j, max (log (σ j) - u) 0 ≤ ∫ s in Ioi 0, max (log (P s) - u) 0` (in `ℝ≥0∞`),
then for every `q > 0`, `∑' j, (σ j)^q ≤ ∫ s in Ioi 0, (P s)^q` (in `ℝ≥0∞`). -/
theorem lintegral_rpow_le_of_log_posPart_le {σ : ℕ → ℝ} {P : ℝ → ℝ} {q : ℝ} (hq : 0 < q)
    (hσ_nn : ∀ j, 0 ≤ σ j) (hP_nn : ∀ s, 0 ≤ P s) (hP_meas : Measurable P)
    (hcut : ∀ u : ℝ,
      (∑' j : ℕ, if σ j = 0 then (0 : ℝ≥0∞) else ENNReal.ofReal (max (Real.log (σ j) - u) 0)) ≤
      ∫⁻ s in Set.Ioi (0 : ℝ),
        if P s = 0 then (0 : ℝ≥0∞) else ENNReal.ofReal (max (Real.log (P s) - u) 0)) :
    (∑' j : ℕ, ENNReal.ofReal ((σ j) ^ q)) ≤
      ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal ((P s) ^ q) := by
  let w : ℝ → ℝ≥0∞ := fun u => ENNReal.ofReal (q ^ 2 * Real.exp (q * u))
  have hw_meas : Measurable w := by fun_prop
  have hLHS : (∑' j : ℕ, ENNReal.ofReal ((σ j) ^ q)) =
      ∫⁻ u : ℝ, w u * ∑' j : ℕ,
        (if σ j = 0 then (0 : ℝ≥0∞) else ENNReal.ofReal (max (Real.log (σ j) - u) 0)) := by
    have hterm : ∀ j : ℕ, ENNReal.ofReal ((σ j) ^ q) =
        ∫⁻ u : ℝ, w u * (if σ j = 0 then (0 : ℝ≥0∞) else ENNReal.ofReal (max (Real.log (σ j) - u) 0)) :=
      fun j => (lintegral_exp_mul_log_posPart hq (hσ_nn j)).symm
    simp_rw [hterm]
    rw [← MeasureTheory.lintegral_tsum]
    · congr 1; ext u; rw [ENNReal.tsum_mul_left]
    · intro j
      by_cases hj : σ j = 0
      · simp [hj]
      · simp only [hj, ↓reduceIte]
        exact (hw_meas.mul (by fun_prop)).aemeasurable
  have hRHS : (∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal ((P s) ^ q)) =
      ∫⁻ u : ℝ, w u * ∫⁻ s in Set.Ioi (0 : ℝ),
        (if P s = 0 then (0 : ℝ≥0∞) else ENNReal.ofReal (max (Real.log (P s) - u) 0)) := by
    have hterm : ∀ s : ℝ, ENNReal.ofReal ((P s) ^ q) =
        ∫⁻ u : ℝ, w u * (if P s = 0 then (0 : ℝ≥0∞) else ENNReal.ofReal (max (Real.log (P s) - u) 0)) :=
      fun s => (lintegral_exp_mul_log_posPart hq (hP_nn s)).symm
    simp_rw [hterm]
    have hmeas2 : Measurable (fun p : ℝ × ℝ => w p.2 *
        (if P p.1 = 0 then (0 : ℝ≥0∞) else ENNReal.ofReal (max (Real.log (P p.1) - p.2) 0))) := by
      refine (hw_meas.comp measurable_snd).mul ?_
      refine Measurable.ite (measurableSet_eq_fun (hP_meas.comp measurable_fst) measurable_const)
        measurable_const ?_
      exact ENNReal.measurable_ofReal.comp
        (((Real.measurable_log.comp (hP_meas.comp measurable_fst)).sub measurable_snd).max measurable_const)
    rw [MeasureTheory.lintegral_lintegral_swap hmeas2.aemeasurable]
    congr 1; ext u
    rw [MeasureTheory.lintegral_const_mul _]
    refine Measurable.ite (measurableSet_eq_fun hP_meas measurable_const) measurable_const ?_
    exact ENNReal.measurable_ofReal.comp
      (((Real.measurable_log.comp hP_meas).sub measurable_const).max measurable_const)
  rw [hLHS, hRHS]
  exact MeasureTheory.lintegral_mono fun u => mul_le_mul_right (hcut u) (w u)

/-- Discrete logarithm-to-power comparison (end of Section 4):
if two antitone nonnegative sequences `(a_j), (b_j)` satisfy `∏_{j < n} a_j ≤ ∏_{j < n} b_j`
for every `n : ℕ` (with `a_j → 0` and `∑' j, b_j^q < ∞`), then `∑' j, a_j^q ≤ ∑' j, b_j^q`
for every `q > 0`. -/
theorem tsum_rpow_le_of_prod_le_discrete {a b : ℕ → ℝ} {q : ℝ} (hq : 0 < q)
    (ha_nn : ∀ j, 0 ≤ a j) (hb_nn : ∀ j, 0 ≤ b j)
    (ha_anti : Antitone a) (_hb_anti : Antitone b)
    (ha_zero : Tendsto a atTop (𝓝 0))
    (hb_sum : Summable (fun j => (b j) ^ q))
    (hprod : ∀ n : ℕ, ∏ j ∈ Finset.range n, a j ≤ ∏ j ∈ Finset.range n, b j) :
    Summable (fun j => (a j) ^ q) ∧ ∑' j : ℕ, (a j) ^ q ≤ ∑' j : ℕ, (b j) ^ q := by
  let w : ℝ → ℝ≥0∞ := fun u => ENNReal.ofReal (q ^ 2 * Real.exp (q * u))
  have hw_meas : Measurable w := by fun_prop
  -- Step 1: For every real u, ∑' j, (log a_j - u)_+ ≤ ∑' j, (log b_j - u)_+
  have hcut : ∀ u : ℝ,
      (∑' j : ℕ, if a j = 0 then (0 : ℝ≥0∞) else ENNReal.ofReal (max (Real.log (a j) - u) 0)) ≤
      (∑' j : ℕ, if b j = 0 then (0 : ℝ≥0∞) else ENNReal.ofReal (max (Real.log (b j) - u) 0)) := by
    intro u
    have hexp_pos : 0 < Real.exp u := Real.exp_pos u
    -- Find N such that a j ≤ exp u for all j ≥ N
    have hev : ∀ᶠ j in atTop, a j < Real.exp u :=
      ha_zero.eventually (gt_mem_nhds hexp_pos)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
    -- Let n be the number of indices j < N with a j > exp u
    let S := (Finset.range N).filter (fun j => Real.exp u < a j)
    -- Since a is antitone, S = Finset.range n for n = S.card
    set n := S.card
    have hS_eq : S = Finset.range n := by
      have hdown : ∀ j ∈ S, ∀ i < j, i ∈ S := by
        intro j hj i hij
        simp only [S, Finset.mem_filter, Finset.mem_range] at hj ⊢
        exact ⟨hij.trans hj.1, hj.2.trans_le (ha_anti hij.le)⟩
      -- Every element of S is < n, or by induction on Finset
      by_contra hne
      have hlt_all : ∀ j ∈ S, j < n := by
        intro j hj
        have hsub : Finset.range (j + 1) ⊆ S := by
          intro i hi
          rw [Finset.mem_range, Nat.lt_succ_iff] at hi
          rcases hi.eq_or_lt with rfl | hlt
          · exact hj
          · exact hdown j hj i hlt
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_range] at hcard
        omega
      have hsub : S ⊆ Finset.range n := fun j hj => Finset.mem_range.mpr (hlt_all j hj)
      exact hne (Finset.eq_of_subset_of_card_le hsub (by simp [n]))
    have ha_gt : ∀ j < n, Real.exp u < a j := fun j hj => by
      have : j ∈ S := hS_eq ▸ Finset.mem_range.mpr hj
      exact (Finset.mem_filter.mp this).2
    have ha_le : ∀ j ≥ n, a j ≤ Real.exp u := fun j hj => by
      by_cases hjN : j < N
      · by_contra hgt
        push_neg at hgt
        have hmem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjN, hgt⟩
        have : j < n := Finset.mem_range.mp (hS_eq ▸ hmem)
        omega
      · exact (hN j (not_lt.mp hjN)).le
    have hLHS_fin : (∑' j : ℕ, if a j = 0 then (0 : ℝ≥0∞) else ENNReal.ofReal (max (Real.log (a j) - u) 0)) =
        ∑ j ∈ Finset.range n, ENNReal.ofReal (Real.log (a j) - u) := by
      rw [tsum_eq_sum (s := Finset.range n)]
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hgt := ha_gt j (Finset.mem_range.mp hj)
        have hpos : 0 < a j := hexp_pos.trans hgt
        have hlog : u < Real.log (a j) := (Real.lt_log_iff_exp_lt hpos).mpr hgt
        simp [hpos.ne', max_eq_left (sub_nonneg.mpr hlog.le)]
      · intro j hj
        have hle := ha_le j (not_lt.mp (Finset.mem_range.not.mp hj))
        by_cases hj0 : a j = 0
        · simp [hj0]
        · have hpos : 0 < a j := lt_of_le_of_ne (ha_nn j) (Ne.symm hj0)
          have hlog : Real.log (a j) ≤ u := (Real.log_le_iff_le_exp hpos).mpr hle
          simp [hj0, max_eq_right (sub_nonpos.mpr hlog)]
    rw [hLHS_fin]
    -- Compare the finite sum over range n with the corresponding finite sum for b
    by_cases hn0 : n = 0
    · rw [hn0]; simp
    · have hprod_a_pos : 0 < ∏ j ∈ Finset.range n, a j :=
        Finset.prod_pos fun j hj => hexp_pos.trans (ha_gt j (Finset.mem_range.mp hj))
      have hprod_b_pos : 0 < ∏ j ∈ Finset.range n, b j :=
        hprod_a_pos.trans_le (hprod n)
      have hb_pos : ∀ j ∈ Finset.range n, 0 < b j := by
        intro j hj
        by_contra hle
        have hb0 : b j = 0 := le_antisymm (not_lt.mp hle) (hb_nn j)
        have h0 : ∏ i ∈ Finset.range n, b i = 0 := Finset.prod_eq_zero hj hb0
        linarith
      have hlog_le : ∑ j ∈ Finset.range n, (Real.log (a j) - u) ≤
          ∑ j ∈ Finset.range n, (Real.log (b j) - u) := by
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
          ← Real.log_prod (fun j hj => (hexp_pos.trans (ha_gt j (Finset.mem_range.mp hj))).ne'),
          ← Real.log_prod (fun j hj => (hb_pos j hj).ne')]
        exact sub_le_sub_right (Real.log_le_log hprod_a_pos (hprod n)) _
      have hsum_a_eq : ∑ j ∈ Finset.range n, ENNReal.ofReal (Real.log (a j) - u) =
          ENNReal.ofReal (∑ j ∈ Finset.range n, (Real.log (a j) - u)) := by
        rw [ENNReal.ofReal_sum_of_nonneg]
        intro j hj
        have hgt := ha_gt j (Finset.mem_range.mp hj)
        exact sub_nonneg.mpr ((Real.lt_log_iff_exp_lt (hexp_pos.trans hgt)).mpr hgt).le
      have hsum_b_le : ENNReal.ofReal (∑ j ∈ Finset.range n, (Real.log (b j) - u)) ≤
          ∑ j ∈ Finset.range n, ENNReal.ofReal (max (Real.log (b j) - u) 0) := by
        calc ENNReal.ofReal (∑ j ∈ Finset.range n, (Real.log (b j) - u))
            ≤ ENNReal.ofReal (∑ j ∈ Finset.range n, max (Real.log (b j) - u) 0) :=
              ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun j _ => le_max_left _ _)
          _ = ∑ j ∈ Finset.range n, ENNReal.ofReal (max (Real.log (b j) - u) 0) :=
              ENNReal.ofReal_sum_of_nonneg fun j _ => le_max_right _ _
      calc ∑ j ∈ Finset.range n, ENNReal.ofReal (Real.log (a j) - u)
          = ENNReal.ofReal (∑ j ∈ Finset.range n, (Real.log (a j) - u)) := hsum_a_eq
        _ ≤ ENNReal.ofReal (∑ j ∈ Finset.range n, (Real.log (b j) - u)) :=
            ENNReal.ofReal_le_ofReal hlog_le
        _ ≤ ∑ j ∈ Finset.range n, ENNReal.ofReal (max (Real.log (b j) - u) 0) := hsum_b_le
        _ = ∑ j ∈ Finset.range n,
              (if b j = 0 then (0 : ℝ≥0∞) else ENNReal.ofReal (max (Real.log (b j) - u) 0)) := by
            refine Finset.sum_congr rfl fun j hj => ?_
            simp [(hb_pos j hj).ne']
        _ ≤ ∑' j : ℕ,
              (if b j = 0 then (0 : ℝ≥0∞) else ENNReal.ofReal (max (Real.log (b j) - u) 0)) :=
            ENNReal.sum_le_tsum (Finset.range n)
  -- Step 2: Integrate hcut against w(u) = q^2 exp(qu)
  have htsum_enn : (∑' j : ℕ, ENNReal.ofReal ((a j) ^ q)) ≤
      (∑' j : ℕ, ENNReal.ofReal ((b j) ^ q)) := by
    have hA : (∑' j : ℕ, ENNReal.ofReal ((a j) ^ q)) =
        ∫⁻ u : ℝ, w u * ∑' j : ℕ,
          (if a j = 0 then (0 : ℝ≥0∞) else ENNReal.ofReal (max (Real.log (a j) - u) 0)) := by
      simp_rw [fun j => (lintegral_exp_mul_log_posPart hq (ha_nn j)).symm]
      rw [← MeasureTheory.lintegral_tsum]
      · congr 1; ext u; rw [ENNReal.tsum_mul_left]
      · intro j
        by_cases hj : a j = 0
        · simp [hj]
        · simp only [hj, ↓reduceIte]; exact (hw_meas.mul (by fun_prop)).aemeasurable
    have hB : (∑' j : ℕ, ENNReal.ofReal ((b j) ^ q)) =
        ∫⁻ u : ℝ, w u * ∑' j : ℕ,
          (if b j = 0 then (0 : ℝ≥0∞) else ENNReal.ofReal (max (Real.log (b j) - u) 0)) := by
      simp_rw [fun j => (lintegral_exp_mul_log_posPart hq (hb_nn j)).symm]
      rw [← MeasureTheory.lintegral_tsum]
      · congr 1; ext u; rw [ENNReal.tsum_mul_left]
      · intro j
        by_cases hj : b j = 0
        · simp [hj]
        · simp only [hj, ↓reduceIte]; exact (hw_meas.mul (by fun_prop)).aemeasurable
    rw [hA, hB]
    exact MeasureTheory.lintegral_mono fun u => mul_le_mul_right (hcut u) (w u)
  -- Step 3: Convert ENNReal tsum inequality back to ℝ Summable + tsum inequality
  have hB_fin : (∑' j : ℕ, ENNReal.ofReal ((b j) ^ q)) = ENNReal.ofReal (∑' j : ℕ, (b j) ^ q) :=
    (ENNReal.ofReal_tsum_of_nonneg (fun j => Real.rpow_nonneg (hb_nn j) q) hb_sum).symm
  have hA_ne_top : (∑' j : ℕ, ENNReal.ofReal ((a j) ^ q)) ≠ ⊤ :=
    ne_top_of_le_ne_top (hB_fin ▸ ENNReal.ofReal_ne_top) htsum_enn
  have ha_sum : Summable (fun j : ℕ => (a j) ^ q) := by
    have h := ENNReal.summable_toReal hA_ne_top
    refine h.congr fun j => ?_
    exact ENNReal.toReal_ofReal (Real.rpow_nonneg (ha_nn j) q)
  refine ⟨ha_sum, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (tsum_nonneg fun j => Real.rpow_nonneg (hb_nn j) q),
    ENNReal.ofReal_tsum_of_nonneg (fun j => Real.rpow_nonneg (ha_nn j) q) ha_sum,
    ← hB_fin]
  exact htsum_enn

/-- Elementary Hölder interpolation for nonnegative sequences between adjacent integers
`m` and `m + 1` (Section 4 remark on noninteger `q > 1`). -/
theorem tsum_rpow_holder_interp {σ : ℕ → ℝ} {m : ℕ} {q : ℝ} (_hm : 1 ≤ m)
    (hq1 : (m : ℝ) < q) (hq2 : q < (m : ℝ) + 1)
    (hσ : ∀ j, 0 ≤ σ j)
    (hs1 : Summable (fun j => (σ j) ^ m)) (hs2 : Summable (fun j => (σ j) ^ (m + 1))) :
    Summable (fun j => (σ j) ^ q) ∧
      ∑' j : ℕ, (σ j) ^ q ≤
        (∑' j : ℕ, (σ j) ^ m) ^ ((m : ℝ) + 1 - q) *
        (∑' j : ℕ, (σ j) ^ (m + 1)) ^ (q - (m : ℝ)) := by
  set α : ℝ := (m : ℝ) + 1 - q
  set β : ℝ := q - (m : ℝ)
  have hα : 0 < α := by linarith
  have hβ : 0 < β := by linarith
  have hαβ : α + β = 1 := by ring
  let p : ℝ := 1 / α
  let p' : ℝ := 1 / β
  have hpq : p.HolderConjugate p' := by
    rw [Real.holderConjugate_iff]
    refine ⟨?_, ?_⟩
    · rw [one_lt_div hα]; linarith
    · simp only [p, p', one_div, inv_inv]; exact hαβ
  have hterm : ∀ j : ℕ, (σ j) ^ q = ((σ j) ^ m) ^ α * ((σ j) ^ (m + 1)) ^ β := fun j => by
    have hnn := hσ j
    rw [← Real.rpow_natCast (σ j) m, ← Real.rpow_natCast (σ j) (m + 1),
      ← Real.rpow_mul hnn, ← Real.rpow_mul hnn, ← Real.rpow_add' hnn]
    · congr 1; push_cast; ring
    · have : (m : ℝ) * α + ((m : ℝ) + 1) * β = q := by ring
      push_cast; linarith
  -- Finite partial sums bound by Hölder's inequality
  have hfin : ∀ s : Finset ℕ,
      ∑ j ∈ s, (σ j) ^ q ≤
        (∑' j : ℕ, (σ j) ^ m) ^ α * (∑' j : ℕ, (σ j) ^ (m + 1)) ^ β := by
    intro s
    have h1 := Real.inner_le_Lp_mul_Lq s
      (fun j => ((σ j) ^ m) ^ α) (fun j => ((σ j) ^ (m + 1)) ^ β) hpq
    have hA : (∑ j ∈ s, |((σ j) ^ m) ^ α| ^ p) ^ (1 / p) ≤ (∑' j : ℕ, (σ j) ^ m) ^ α := by
      have hrew : ∑ j ∈ s, |((σ j) ^ m) ^ α| ^ p = ∑ j ∈ s, (σ j) ^ m := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hnn : 0 ≤ (σ j) ^ m := pow_nonneg (hσ j) m
        rw [abs_of_nonneg (Real.rpow_nonneg hnn α), ← Real.rpow_mul hnn]
        have h1 : α * p = 1 := by
          dsimp only [p]; exact mul_one_div_cancel hα.ne'
        rw [h1, Real.rpow_one]
      rw [hrew]
      have h1p : 1 / p = α := by simp [p]
      rw [h1p]
      exact Real.rpow_le_rpow (Finset.sum_nonneg fun j _ => pow_nonneg (hσ j) m)
        (hs1.sum_le_tsum s fun j _ => pow_nonneg (hσ j) m) hα.le
    have hB : (∑ j ∈ s, |((σ j) ^ (m + 1)) ^ β| ^ p') ^ (1 / p') ≤
        (∑' j : ℕ, (σ j) ^ (m + 1)) ^ β := by
      have hrew : ∑ j ∈ s, |((σ j) ^ (m + 1)) ^ β| ^ p' = ∑ j ∈ s, (σ j) ^ (m + 1) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hnn : 0 ≤ (σ j) ^ (m + 1) := pow_nonneg (hσ j) (m + 1)
        rw [abs_of_nonneg (Real.rpow_nonneg hnn β), ← Real.rpow_mul hnn]
        have h1 : β * p' = 1 := by
          dsimp only [p']; exact mul_one_div_cancel hβ.ne'
        rw [h1, Real.rpow_one]
      rw [hrew]
      have h1p' : 1 / p' = β := by simp [p']
      rw [h1p']
      exact Real.rpow_le_rpow (Finset.sum_nonneg fun j _ => pow_nonneg (hσ j) (m + 1))
        (hs2.sum_le_tsum s fun j _ => pow_nonneg (hσ j) (m + 1)) hβ.le
    calc ∑ j ∈ s, (σ j) ^ q
        = ∑ j ∈ s, ((σ j) ^ m) ^ α * ((σ j) ^ (m + 1)) ^ β :=
          Finset.sum_congr rfl fun j _ => hterm j
      _ ≤ (∑ j ∈ s, |((σ j) ^ m) ^ α| ^ p) ^ (1 / p) *
            (∑ j ∈ s, |((σ j) ^ (m + 1)) ^ β| ^ p') ^ (1 / p') := h1
      _ ≤ (∑' j : ℕ, (σ j) ^ m) ^ α * (∑' j : ℕ, (σ j) ^ (m + 1)) ^ β :=
          mul_le_mul hA hB (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) _)
            (Real.rpow_nonneg (tsum_nonneg fun j => pow_nonneg (hσ j) m) _)
  have hsum : Summable (fun j : ℕ => (σ j) ^ q) :=
    summable_of_sum_le (fun j => Real.rpow_nonneg (hσ j) q) hfin
  exact ⟨hsum, hsum.tsum_le_of_sum_le hfin⟩

end SlabTransmission.Rearrangement
end
