-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SlabTransmission.Defs.Statements
public import SlabTransmission.Proofs.SobolevSlab
public import SlabTransmission.Proofs.SobolevTrace
public import SlabTransmission.Proofs.LiftingAndSymmetry
public import SlabTransmission.Proofs.EndComparison
public import SlabTransmission.Proofs.EndPositivity
public import SlabTransmission.Proofs.EndOperators
public import SlabTransmission.Proofs.FreeSlab
public import SlabTransmission.Proofs.Rearrangement
public import SlabTransmission.Proofs.SingularValuesBasic
public import SlabTransmission.Proofs.SingularValuesFinDim
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.ExpDecay
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

@[expose] public section

open MeasureTheory Set Filter Topology Real Classical
open scoped ENNReal ContDiff RealInnerProductSpace FourierTransform

noncomputable section

namespace SlabTransmission.VolumeBound

open SlabTransmission.FreeSlab
open SlabTransmission.Rearrangement
open SlabTransmission.SingularValuesBasic
open SlabTransmission.SingularValuesFinDim
open SlabTransmission.EndOperators

/-! ## 1. Polar-coordinate integrals, section-area measurability, and profile comparisons -/

lemma unitBallVol_pos {k : ℕ} (_hk : 1 ≤ k) : 0 < unitBallVol k := by
  unfold unitBallVol
  have h1 : (0 : ℝ≥0∞) < volume (Metric.ball (0 : Euc k) 1) :=
    Metric.measure_ball_pos volume (0 : Euc k) zero_lt_one
  have h2 : volume (Metric.ball (0 : Euc k) 1) < ⊤ := MeasureTheory.measure_ball_lt_top
  exact ENNReal.toReal_pos h1.ne' h2.ne

lemma weylBallConst_pos {k : ℕ} (hk : 1 ≤ k) : 0 < weylBallConst k := by
  unfold weylBallConst
  exact div_pos (unitBallVol_pos hk) (pow_pos (by positivity) k)

lemma volume_ball_toReal_eq {k : ℕ} (hk : 1 ≤ k) {R : ℝ} (hR : 0 ≤ R) :
    (volume (Metric.ball (0 : Euc k) R)).toReal = R ^ k * unitBallVol k := by
  have : Nontrivial (Euc k) := by
    have : 0 < Module.finrank ℝ (Euc k) := by simp; omega
    exact Module.nontrivial_of_finrank_pos this
  rw [Measure.addHaar_ball volume (0 : Euc k) hR, finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hR k)]
  rfl

/-- Radial integral over an open ball `B(0, R) ⊂ ℝ^k` rewritten as a 1D integral in volume
coordinates `s = M * ω_k * r^k`. -/
lemma integral_radial_ball_eq_Ioo {k : ℕ} (hk : 1 ≤ k) {M R : ℝ} (hM : 0 < M) (hR : 0 ≤ R)
    {F : ℝ → ℝ} (hF : ContinuousOn F (Set.Ici 0)) :
    M * ∫ ξ in Metric.ball (0 : Euc k) R, F ‖ξ‖ =
      ∫ s in Set.Ioo (0 : ℝ) (M * unitBallVol k * R ^ k),
        F ((s / (M * unitBallVol k)) ^ (1 / (k : ℝ))) := by
  have : Nontrivial (Euc k) := by
    have : 0 < Module.finrank ℝ (Euc k) := by simp; omega
    exact Module.nontrivial_of_finrank_pos this
  have hω : 0 < unitBallVol k := unitBallVol_pos hk
  set c : ℝ := M * unitBallVol k
  have hc : 0 < c := mul_pos hM hω
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hball : ∫ ξ in Metric.ball (0 : Euc k) R, F ‖ξ‖ =
      (k : ℝ) * unitBallVol k * ∫ r in Set.Ioo (0 : ℝ) R, r ^ (k - 1) * F r := by
    let g : ℝ → ℝ := (Set.Iio R).indicator F
    have h1 : ∫ ξ in Metric.ball (0 : Euc k) R, F ‖ξ‖ = ∫ ξ : Euc k, g ‖ξ‖ := by
      rw [← integral_indicator measurableSet_ball]
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      by_cases hξ : ξ ∈ Metric.ball (0 : Euc k) R
      · have hlt : ‖ξ‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hξ
        simp [g, hξ, Set.indicator_of_mem (show ‖ξ‖ ∈ Set.Iio R from hlt)]
      · have hge : ¬ ‖ξ‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hξ
        simp [g, hξ, Set.indicator_of_notMem (show ‖ξ‖ ∉ Set.Iio R from hge)]
    rw [h1, MeasureTheory.integral_fun_norm_addHaar volume g]
    simp only [finrank_euclideanSpace_fin, nsmul_eq_mul, smul_eq_mul, Measure.real]
    have h2 : ∫ r in Set.Ioi (0 : ℝ), r ^ (k - 1) * g r =
        ∫ r in Set.Ioo (0 : ℝ) R, r ^ (k - 1) * F r := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (Eventually.of_forall fun r => ?_)
      by_cases hr0 : (0 : ℝ) < r <;> by_cases hrR : r < R
      · simp [g, Set.indicator_of_mem (show r ∈ Set.Ioi 0 from hr0),
          Set.indicator_of_mem (show r ∈ Set.Iio R from hrR),
          Set.indicator_of_mem (show r ∈ Set.Ioo 0 R from ⟨hr0, hrR⟩)]
      · simp [g, Set.indicator_of_mem (show r ∈ Set.Ioi 0 from hr0),
          Set.indicator_of_notMem (show r ∉ Set.Iio R from hrR),
          Set.indicator_of_notMem (show r ∉ Set.Ioo 0 R from fun h => hrR h.2)]
      · simp [Set.indicator_of_notMem (show r ∉ Set.Ioi 0 from hr0),
          Set.indicator_of_notMem (show r ∉ Set.Ioo 0 R from fun h => hr0 h.1)]
      · simp [Set.indicator_of_notMem (show r ∉ Set.Ioi 0 from hr0),
          Set.indicator_of_notMem (show r ∉ Set.Ioo 0 R from fun h => hr0 h.1)]
    rw [h2, mul_assoc]; rfl
  rw [hball]
  have hLHS : M * ((k : ℝ) * unitBallVol k * ∫ r in Set.Ioo (0 : ℝ) R, r ^ (k - 1) * F r) =
      ∫ r in (0 : ℝ)..R, F r * (c * (k : ℝ) * r ^ (k - 1)) := by
    rw [intervalIntegral.integral_of_le hR, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    rw [show M * ((k : ℝ) * unitBallVol k * ∫ r in Set.Ioo (0 : ℝ) R, r ^ (k - 1) * F r) =
        (c * (k : ℝ)) * ∫ r in Set.Ioo (0 : ℝ) R, r ^ (k - 1) * F r by dsimp [c]; ring]
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun r _ => by ring
  rw [hLHS]
  let φ : ℝ → ℝ := fun r => c * r ^ k
  let φ' : ℝ → ℝ := fun r => c * (k : ℝ) * r ^ (k - 1)
  let G : ℝ → ℝ := fun s => F ((s / c) ^ (1 / (k : ℝ)))
  have hφ_deriv : ∀ r ∈ Set.uIcc (0 : ℝ) R, HasDerivAt φ (φ' r) r := fun r _ => by
    have h1 := (hasDerivAt_pow k r).const_mul c
    convert h1 using 1
    dsimp [φ']; ring
  have hφ'_cont : ContinuousOn φ' (Set.uIcc (0 : ℝ) R) :=
    (continuous_const.mul (continuous_pow (k - 1))).continuousOn
  have hG_cont : ContinuousOn G (φ '' Set.uIcc (0 : ℝ) R) := by
    refine hF.comp ?_ (fun s hs => by
      rcases hs with ⟨r, hr, rfl⟩
      rw [Set.uIcc_of_le hR] at hr
      exact Real.rpow_nonneg (div_nonneg (mul_nonneg hc.le (pow_nonneg hr.1 k)) hc.le) _)
    have hcont_rpow : ContinuousOn (fun s : ℝ => (s / c) ^ (1 / (k : ℝ))) (Set.Ici 0) :=
      (continuousOn_id.div_const c).rpow_const (fun _ _ => Or.inr (by positivity))
    refine hcont_rpow.mono ?_
    rintro _ ⟨r, hr, rfl⟩
    rw [Set.uIcc_of_le hR] at hr
    exact mul_nonneg hc.le (pow_nonneg hr.1 k)
  have hchg := intervalIntegral.integral_comp_mul_deriv' hφ_deriv hφ'_cont hG_cont
  have hφ0 : φ 0 = 0 := by simp [φ, zero_pow (by omega : k ≠ 0)]
  have hφR : φ R = c * R ^ k := rfl
  rw [hφ0, hφR, intervalIntegral.integral_of_le (mul_nonneg hc.le (pow_nonneg hR k)),
    MeasureTheory.integral_Ioc_eq_integral_Ioo] at hchg
  rw [← hchg]
  refine intervalIntegral.integral_congr fun r hr => ?_
  rw [Set.uIcc_of_le hR] at hr
  simp only [Function.comp_def, G, φ, mul_div_cancel_left₀ _ hc.ne']
  have hinv : (r ^ k) ^ (1 / (k : ℝ)) = r := by
    rw [← Real.rpow_natCast r k, ← Real.rpow_mul hr.1, mul_one_div_cancel hk_pos.ne', Real.rpow_one]
  rw [hinv]

/-- Radial integral over all of `ℝ^k` rewritten as a 1D integral over `(0, ∞)` in volume
coordinates `s = c * r^k` (for any `c > 0`, `k ≥ 1`, and `F : ℝ → ℝ`). -/
lemma integral_radial_univ_eq_Ioi {k : ℕ} (hk : 1 ≤ k) {c : ℝ} (hc : 0 < c) (F : ℝ → ℝ) :
    (c / unitBallVol k) * ∫ ξ : Euc k, F ‖ξ‖ =
      ∫ s in Set.Ioi (0 : ℝ), F ((s / c) ^ (1 / (k : ℝ))) := by
  have : Nontrivial (Euc k) := by
    have : 0 < Module.finrank ℝ (Euc k) := by simp; omega
    exact Module.nontrivial_of_finrank_pos this
  have hω : 0 < unitBallVol k := unitBallVol_pos hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [MeasureTheory.integral_fun_norm_addHaar volume F]
  simp only [finrank_euclideanSpace_fin, nsmul_eq_mul, smul_eq_mul, Measure.real]
  change (c / unitBallVol k) * ((k : ℝ) * (unitBallVol k *
      ∫ r in Set.Ioi (0 : ℝ), r ^ (k - 1) * F r)) = _
  rw [← mul_assoc (k : ℝ) (unitBallVol k)]
  have hLHS : (c / unitBallVol k) * ((k : ℝ) * unitBallVol k *
      ∫ r in Set.Ioi (0 : ℝ), r ^ (k - 1) * F r) =
      c * ∫ r in Set.Ioi (0 : ℝ), ((k : ℝ) * r ^ ((k : ℝ) - 1)) • F ((r ^ (k : ℝ)) ^ (1 / (k : ℝ))) := by
    have hcoeff : (c / unitBallVol k) * ((k : ℝ) * unitBallVol k) = c * (k : ℝ) := by
      field_simp [hω.ne']
    rw [← mul_assoc, hcoeff, mul_assoc, ← integral_const_mul]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
    rw [smul_eq_mul, ← Real.rpow_mul hr.le, mul_one_div_cancel hk_pos.ne', Real.rpow_one]
    have hpow : r ^ ((k : ℝ) - 1) = r ^ (k - 1) := by
      rw [← Real.rpow_natCast r (k - 1), Nat.cast_sub hk, Nat.cast_one]
    rw [hpow]; ring
  rw [hLHS, MeasureTheory.integral_comp_rpow_Ioi_of_pos (g := fun u => F (u ^ (1 / (k : ℝ)))) hk_pos]
  -- Now substitute s = c * u on Ioi 0
  have hscale : c * ∫ u in Set.Ioi (0 : ℝ), F (u ^ (1 / (k : ℝ))) =
      ∫ s in Set.Ioi (0 : ℝ), F ((s / c) ^ (1 / (k : ℝ))) := by
    have h1 := MeasureTheory.integral_comp_mul_left_Ioi
      (fun s : ℝ => F ((s / c) ^ (1 / (k : ℝ)))) (0 : ℝ) hc
    simp only [mul_zero, smul_eq_mul] at h1
    have h2 : ∫ u in Set.Ioi (0 : ℝ), F (((c * u) / c) ^ (1 / (k : ℝ))) =
        ∫ u in Set.Ioi (0 : ℝ), F (u ^ (1 / (k : ℝ))) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
      rw [mul_div_cancel_left₀ _ hc.ne']
    rw [h2] at h1
    have h3 := congrArg (fun x => c * x) h1
    rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at h3
    exact h3
  exact hscale

/-- Integrability of `(g_l(‖ξ‖))^q` on `ℝ^k` for `l > 0`, `E < π² / l²`, and `q > 0`. -/
lemma integrable_gFunc_rpow {k : ℕ} (hk : 1 ≤ k) {E l q : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) (hq : 0 < q) :
    Integrable (fun ξ : Euc k => (gFunc E l ‖ξ‖) ^ q) := by
  have : Nontrivial (Euc k) := by
    have : 0 < Module.finrank ℝ (Euc k) := by simp; omega
    exact Module.nontrivial_of_finrank_pos this
  rw [MeasureTheory.integrable_fun_norm_addHaar volume (f := fun r => (gFunc E l r) ^ q)]
  simp only [finrank_euclideanSpace_fin, smul_eq_mul]
  obtain ⟨C, hC_pos, hC⟩ := FreeSlab.gFunc_exp_decay hl hE
  set α : ℝ := q * (l / 2)
  have hα : 0 < α := by positivity
  have hdom : IntegrableOn (fun r : ℝ => C ^ q * (r ^ (k - 1) * Real.exp (-α * r))) (Set.Ioi 0) := by
    set β : ℝ := α / (2 * (k : ℝ))
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hβ : 0 < β := by positivity
    have hpow_le : ∀ r : ℝ, 0 ≤ r → r ^ (k - 1) ≤ β⁻¹ ^ (k - 1) * Real.exp ((α / 2) * r) := by
      intro r hr
      have h1 : β * r ≤ Real.exp (β * r) := by linarith [Real.add_one_le_exp (β * r)]
      have h2 : (β * r) ^ (k - 1) ≤ (Real.exp (β * r)) ^ (k - 1) :=
        pow_le_pow_left₀ (mul_nonneg hβ.le hr) h1 (k - 1)
      rw [mul_pow, ← Real.exp_natCast_mul] at h2
      have hexp_le : ((k - 1 : ℕ) : ℝ) * (β * r) ≤ (α / 2) * r := by
        have hk1 : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
        have hmul : (k : ℝ) * β = α / 2 := by dsimp [β]; field_simp [hk_pos.ne']
        nlinarith [mul_nonneg hβ.le hr]
      have h3 : Real.exp (((k - 1 : ℕ) : ℝ) * (β * r)) ≤ Real.exp ((α / 2) * r) :=
        Real.exp_le_exp.mpr hexp_le
      have h4 : β ^ (k - 1) * r ^ (k - 1) ≤ Real.exp ((α / 2) * r) := h2.trans h3
      have h5 := mul_le_mul_of_nonneg_left h4 (pow_nonneg (inv_nonneg.mpr hβ.le) (k - 1))
      rwa [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hβ.ne', one_pow, one_mul] at h5
    have hexp_int : IntegrableOn (fun r : ℝ => (C ^ q * β⁻¹ ^ (k - 1)) * Real.exp (-(α / 2) * r)) (Set.Ioi 0) :=
      (exp_neg_integrableOn_Ioi 0 (by positivity : 0 < α / 2)).const_mul _
    refine hexp_int.mono' ?_ ?_
    · exact ((continuous_const.mul ((continuous_pow (k - 1)).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).continuousOn).aestronglyMeasurable
        measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
      rw [Real.norm_of_nonneg (by positivity)]
      have h1 := hpow_le r hr.le
      calc C ^ q * (r ^ (k - 1) * Real.exp (-α * r))
          ≤ C ^ q * ((β⁻¹ ^ (k - 1) * Real.exp ((α / 2) * r)) * Real.exp (-α * r)) := by
            gcongr
        _ = (C ^ q * β⁻¹ ^ (k - 1)) * (Real.exp ((α / 2) * r) * Real.exp (-α * r)) := by ring
        _ = (C ^ q * β⁻¹ ^ (k - 1)) * Real.exp (-(α / 2) * r) := by
            rw [← Real.exp_add]; congr 2; ring
  refine hdom.mono' ?_ ?_
  · have hc : ContinuousOn (fun r : ℝ => r ^ (k - 1) * (gFunc E l r) ^ q) (Set.Ioi 0) :=
      (continuousOn_pow (k - 1)).mul
        (((FreeSlab.continuousOn_gFunc hl hE).mono Set.Ioi_subset_Ici_self).rpow_const
          (fun _ _ => Or.inr hq.le))
    exact hc.aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
    have hg_nn : 0 ≤ gFunc E l r := (FreeSlab.gFunc_pos hl hE hr.le).le
    rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hr.le _) (Real.rpow_nonneg hg_nn q))]
    have h1 : (gFunc E l r) ^ q ≤ (C * Real.exp (-(l / 2) * r)) ^ q :=
      Real.rpow_le_rpow hg_nn (hC r hr.le) hq.le
    rw [Real.mul_rpow hC_pos.le (Real.exp_pos _).le, ← Real.exp_mul] at h1
    have hexp : -(l / 2) * r * q = -α * r := by dsimp [α]; ring
    rw [hexp] at h1
    calc r ^ (k - 1) * (gFunc E l r) ^ q
        ≤ r ^ (k - 1) * (C ^ q * Real.exp (-α * r)) :=
          mul_le_mul_of_nonneg_left h1 (pow_nonneg hr.le _)
      _ = C ^ q * (r ^ (k - 1) * Real.exp (-α * r)) := by ring

/-- Exact identity between `A * freeSchattenConst k E l q` and the 1D `lintegral` / Bochner
integral of `g_l((s / (L_k A))^{1/k})^q` over `(0, ∞)`. -/
lemma lintegral_gFunc_constProfile_eq {k : ℕ} (hk : 1 ≤ k) {E l q A : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) (hq : 0 < q) (hA : 0 < A) :
    ∫⁻ s in Set.Ioi (0 : ℝ),
        ENNReal.ofReal ((gFunc E l ((s / (weylBallConst k * A)) ^ (1 / (k : ℝ)))) ^ q) =
      ENNReal.ofReal (A * freeSchattenConst k E l q) := by
  have : Nontrivial (Euc k) := by
    have : 0 < Module.finrank ℝ (Euc k) := by simp; omega
    exact Module.nontrivial_of_finrank_pos this
  set c : ℝ := weylBallConst k * A
  have hc : 0 < c := mul_pos (weylBallConst_pos hk) hA
  have hω : 0 < unitBallVol k := unitBallVol_pos hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hInt_Euc := integrable_gFunc_rpow hk hl hE hq
  -- First prove IntegrableOn of s ↦ g_l((s/c)^{1/k})^q on Ioi 0
  have hInt_Ioi : IntegrableOn (fun s : ℝ => (gFunc E l ((s / c) ^ (1 / (k : ℝ)))) ^ q) (Set.Ioi 0) := by
    have hrad : IntegrableOn (fun r : ℝ => r ^ (k - 1) * (gFunc E l r) ^ q) (Set.Ioi 0) := by
      have h := (MeasureTheory.integrable_fun_norm_addHaar volume (f := fun r => (gFunc E l r) ^ q)).mp hInt_Euc
      simpa [finrank_euclideanSpace_fin, smul_eq_mul] using h
    -- Use integral_comp_rpow_Ioi_of_pos via lintegral or direct exponential domination!
    obtain ⟨C, hC_pos, hC⟩ := FreeSlab.gFunc_exp_decay hl hE
    have hc_rad : ContinuousOn (fun s : ℝ => (gFunc E l ((s / c) ^ (1 / (k : ℝ)))) ^ q) (Set.Ioi 0) := by
      have h1 : ContinuousOn (fun s : ℝ => (s / c) ^ (1 / (k : ℝ))) (Set.Ioi 0) :=
        (continuousOn_id.div_const c).rpow_const (fun _ _ => Or.inr (by positivity))
      exact ((FreeSlab.continuousOn_gFunc hl hE).comp h1
        (fun s hs => Real.rpow_nonneg (div_nonneg (le_of_lt hs) hc.le) _)).rpow_const
        (fun _ _ => Or.inr hq.le)
    -- Show finite lintegral via monotone exhaustion on (0, c R^k) and radial ball formula!
    have hlin_le : ∫⁻ s in Set.Ioi (0 : ℝ),
        ENNReal.ofReal ((gFunc E l ((s / c) ^ (1 / (k : ℝ)))) ^ q) ≤
        ENNReal.ofReal (A * freeSchattenConst k E l q) := by
      have hcov : Set.Ioi (0 : ℝ) = ⋃ n : ℕ, Set.Ioo (0 : ℝ) (c * ((n : ℝ) + 1) ^ k) := by
        ext s; simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioo]
        constructor
        · intro hs
          obtain ⟨n, hn⟩ := exists_nat_gt ((s / c) ^ (1 / (k : ℝ)))
          refine ⟨n, hs, ?_⟩
          have h1 : (s / c) ^ (1 / (k : ℝ)) < (n : ℝ) + 1 := lt_trans hn (by linarith)
          have h2 : s / c < ((n : ℝ) + 1) ^ k := by
            have := Real.rpow_lt_rpow (Real.rpow_nonneg (div_nonneg hs.le hc.le) _) h1 hk_pos
            rw [← Real.rpow_mul (div_nonneg hs.le hc.le), one_div_mul_cancel hk_pos.ne',
              Real.rpow_one, Real.rpow_natCast] at this
            exact this
          exact (div_lt_iff₀' hc).mp h2
        · rintro ⟨_, hs, _⟩; exact hs
      have hmono : Monotone (fun n : ℕ => Set.Ioo (0 : ℝ) (c * ((n : ℝ) + 1) ^ k)) := by
        intro m n hmn s hs
        refine ⟨hs.1, hs.2.trans_le ?_⟩
        gcongr
      let fn : ℕ → ℝ → ℝ≥0∞ := fun n =>
        (Set.Ioo (0 : ℝ) (c * ((n : ℝ) + 1) ^ k)).indicator
          (fun s => ENNReal.ofReal ((gFunc E l ((s / c) ^ (1 / (k : ℝ)))) ^ q))
      have hsup_eq : ∀ s : ℝ,
          (Set.Ioi (0 : ℝ)).indicator
            (fun s => ENNReal.ofReal ((gFunc E l ((s / c) ^ (1 / (k : ℝ)))) ^ q)) s =
          ⨆ n : ℕ, fn n s := by
        intro s
        by_cases hs : s ∈ Set.Ioi (0 : ℝ)
        · rw [Set.indicator_of_mem hs]
          have hmem : ∃ n : ℕ, s ∈ Set.Ioo (0 : ℝ) (c * ((n : ℝ) + 1) ^ k) := by
            have : s ∈ ⋃ n : ℕ, Set.Ioo (0 : ℝ) (c * ((n : ℝ) + 1) ^ k) := hcov ▸ hs
            exact Set.mem_iUnion.mp this
          obtain ⟨n₀, hn₀⟩ := hmem
          refine le_antisymm ?_ (iSup_le fun n => ?_)
          · exact le_iSup_of_le n₀ (by simp [fn, hn₀])
          · by_cases h : s ∈ Set.Ioo (0 : ℝ) (c * ((n : ℝ) + 1) ^ k)
            · simp [fn, h]
            · simp [fn, h]
        · rw [Set.indicator_of_notMem hs]
          symm
          have hall0 : ∀ n : ℕ, fn n s = 0 := fun n => by
            have hnot : s ∉ Set.Ioo (0 : ℝ) (c * ((n : ℝ) + 1) ^ k) := fun h => hs h.1
            simp [fn, hnot]
          simp [hall0]
      rw [← MeasureTheory.lintegral_indicator measurableSet_Ioi]
      simp_rw [hsup_eq]
      have hfn_aem : ∀ n, AEMeasurable (fn n) volume := fun n => by
        rw [aemeasurable_indicator_iff measurableSet_Ioo]
        have hsub : Set.Ioo (0 : ℝ) (c * ((n : ℝ) + 1) ^ k) ⊆ Set.Ioi (0 : ℝ) := fun s hs => hs.1
        exact ENNReal.measurable_ofReal.comp_aemeasurable
          ((hc_rad.mono hsub).aestronglyMeasurable measurableSet_Ioo).aemeasurable
      have hfn_mono : Monotone fn := fun m n hmn s => by
        by_cases hm : s ∈ Set.Ioo (0 : ℝ) (c * ((m : ℝ) + 1) ^ k)
        · simp [fn, hm, hmono hmn hm]
        · simp [fn, hm]
      rw [MeasureTheory.lintegral_iSup' hfn_aem (Eventually.of_forall fun _ m n hmn => hfn_mono hmn _)]
      refine iSup_le fun n => ?_
      dsimp only [fn]
      rw [MeasureTheory.lintegral_indicator measurableSet_Ioo]
      set R : ℝ := (n : ℝ) + 1
      have hR : 0 ≤ R := by positivity
      have hF_cont : ContinuousOn (fun r : ℝ => (gFunc E l r) ^ q) (Set.Ici 0) :=
        (FreeSlab.continuousOn_gFunc hl hE).rpow_const (fun _ _ => Or.inr hq.le)
      have hInt_ball_s : IntegrableOn (fun s : ℝ => (gFunc E l ((s / c) ^ (1 / (k : ℝ)))) ^ q)
          (Set.Ioo 0 (c * R ^ k)) := by
        have hIcc : ContinuousOn (fun s : ℝ => (gFunc E l ((s / c) ^ (1 / (k : ℝ)))) ^ q)
            (Set.Icc 0 (c * R ^ k)) :=
          hF_cont.comp ((continuousOn_id.div_const c).rpow_const (fun _ _ => Or.inr (by positivity)))
            (fun s hs => Real.rpow_nonneg (div_nonneg hs.1 hc.le) _)
        exact hIcc.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hInt_ball_s
        (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs =>
          Real.rpow_nonneg (FreeSlab.gFunc_pos hl hE (Real.rpow_nonneg (div_nonneg hs.1.le hc.le) _)).le q)]
      have hM_eq : A / (2 * Real.pi) ^ k * unitBallVol k = c := by
        dsimp [c, weylBallConst]; ring
      have hball_eq := integral_radial_ball_eq_Ioo hk (M := A / (2 * Real.pi) ^ k) (R := R)
        (by positivity) hR hF_cont
      rw [hM_eq] at hball_eq
      rw [← hball_eq]
      refine ENNReal.ofReal_le_ofReal ?_
      have hle_univ : ∫ ξ in Metric.ball (0 : Euc k) R, (gFunc E l ‖ξ‖) ^ q ≤
          ∫ ξ : Euc k, (gFunc E l ‖ξ‖) ^ q :=
        setIntegral_le_integral hInt_Euc (Eventually.of_forall fun ξ =>
          Real.rpow_nonneg (FreeSlab.gFunc_pos hl hE (norm_nonneg ξ)).le q)
      have hpow_neg : A / (2 * Real.pi) ^ k = A * (2 * Real.pi) ^ (-(k : ℝ)) := by
        rw [Real.rpow_neg (by positivity), Real.rpow_natCast, div_eq_mul_inv]
      unfold freeSchattenConst
      rw [← mul_assoc, ← hpow_neg]
      exact mul_le_mul_of_nonneg_left hle_univ (by positivity)
    refine ⟨hc_rad.aestronglyMeasurable measurableSet_Ioi, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs =>
      Real.rpow_nonneg (FreeSlab.gFunc_pos hl hE (Real.rpow_nonneg (div_nonneg (le_of_lt hs) hc.le) _)).le q)]
    exact lt_of_le_of_lt hlin_le ENNReal.ofReal_lt_top
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hInt_Ioi
    (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs =>
      Real.rpow_nonneg (FreeSlab.gFunc_pos hl hE (Real.rpow_nonneg (div_nonneg (le_of_lt hs) hc.le) _)).le q)]
  congr 1
  rw [← integral_radial_univ_eq_Ioi hk hc (fun r => (gFunc E l r) ^ q)]
  unfold freeSchattenConst
  have hcoeff : c / unitBallVol k = A * (2 * Real.pi) ^ (-(k : ℝ)) := by
    dsimp [c, weylBallConst]
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
    field_simp [hω.ne']
  rw [hcoeff, mul_assoc]

/-! ## 2. Measurability of `sectionArea`, `profileExponent`, `profileP`, and essential supremum comparison -/

lemma measurable_sectionArea {k : ℕ} {O : Set (SlabPoint k)} (hO : IsOpen O) :
    Measurable (sectionArea O) := by
  have hm : Measurable (fun t : ℝ => volume (sectionAt O t)) :=
    measurable_measure_prodMk_left (ν := (volume : Measure (Euc k))) hO.measurableSet
  exact ENNReal.measurable_toReal.comp hm

lemma sectionArea_nonneg {k : ℕ} (O : Set (SlabPoint k)) (t : ℝ) : 0 ≤ sectionArea O t :=
  ENNReal.toReal_nonneg

lemma essSupArea_nonneg {k : ℕ} (l : ℝ) (O : Set (SlabPoint k)) : 0 ≤ essSupArea l O :=
  ENNReal.toReal_nonneg

lemma sectionArea_le_essSupArea_ae {k : ℕ} {l : ℝ} {O : Set (SlabPoint k)}
    (hO : IsBoundedOpenSlab k l O) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 l)), sectionArea O t ≤ essSupArea l O := by
  obtain ⟨R, hR⟩ := hO.2.subset_closedBall ((0 : ℝ), (0 : Euc k))
  have hbound : ∀ t ∈ Set.Ioo 0 l, volume (sectionAt O t) ≤ volume (Metric.closedBall (0 : Euc k) R) := by
    intro t ht
    refine measure_mono fun y hy => ?_
    have hmem : (t, y) ∈ O ∩ (Set.Icc 0 l ×ˢ (Set.univ : Set (Euc k))) :=
      ⟨hy, ⟨ht.1.le, ht.2.le⟩, Set.mem_univ _⟩
    have h1 := hR hmem
    rw [Metric.mem_closedBall, show ((0 : ℝ), (0 : Euc k)) = (0 : SlabPoint k) from rfl,
      dist_zero_right, Prod.norm_def] at h1
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (le_max_right _ _).trans h1
  have hess_lt : essSup (fun t : ℝ => volume (sectionAt O t)) (volume.restrict (Set.Ioo 0 l)) < ⊤ := by
    have hle : essSup (fun t : ℝ => volume (sectionAt O t)) (volume.restrict (Set.Ioo 0 l)) ≤
        volume (Metric.closedBall (0 : Euc k) R) :=
      essSup_le_of_ae_le _ (ae_restrict_of_forall_mem measurableSet_Ioo hbound)
    exact lt_of_le_of_lt hle MeasureTheory.measure_closedBall_lt_top
  filter_upwards [ENNReal.ae_le_essSup (μ := volume.restrict (Set.Ioo 0 l))
    (fun t : ℝ => volume (sectionAt O t))] with t ht
  exact ENNReal.toReal_mono hess_lt.ne ht

lemma measurable_dFunc_uncurry (E : ℝ) : Measurable (fun p : ℝ × ℝ => dFunc E p.1 p.2) := by
  unfold dFunc
  refine Measurable.ite (measurableSet_lt (measurable_snd.pow_const 2) measurable_const) ?_ ?_
  · refine (Real.continuous_sqrt.measurable.comp (measurable_const.sub (measurable_snd.pow_const 2))).mul ?_
    refine (Real.measurable_cos.comp (measurable_fst.mul
      (Real.continuous_sqrt.measurable.comp (measurable_const.sub (measurable_snd.pow_const 2))))).div ?_
    exact Real.measurable_sin.comp (measurable_fst.mul
      (Real.continuous_sqrt.measurable.comp (measurable_const.sub (measurable_snd.pow_const 2))))
  · refine Measurable.ite (measurableSet_eq_fun (measurable_snd.pow_const 2) measurable_const) ?_ ?_
    · exact measurable_const.div measurable_fst
    · refine (Real.continuous_sqrt.measurable.comp ((measurable_snd.pow_const 2).sub measurable_const)).mul ?_
      refine (Real.measurable_cosh.comp (measurable_fst.mul
        (Real.continuous_sqrt.measurable.comp ((measurable_snd.pow_const 2).sub measurable_const)))).div ?_
      exact Real.measurable_sinh.comp (measurable_fst.mul
        (Real.continuous_sqrt.measurable.comp ((measurable_snd.pow_const 2).sub measurable_const)))

lemma measurable_hFuncExt_uncurry (E : ℝ) :
    Measurable (fun p : ℝ × ℝ≥0∞ => hFuncExt E p.1 p.2) := by
  unfold hFuncExt hFunc
  refine Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const) measurable_const ?_
  refine ENNReal.measurable_ofReal.comp ?_
  have h1 : Measurable (fun p : ℝ × ℝ≥0∞ => dFunc E p.1 p.2.toReal) :=
    (measurable_dFunc_uncurry E).comp (measurable_fst.prodMk (ENNReal.measurable_toReal.comp measurable_snd))
  have h2 : Measurable (fun p : ℝ × ℝ≥0∞ => dFunc E p.1 0) :=
    (measurable_dFunc_uncurry E).comp (measurable_fst.prodMk measurable_const)
  exact h1.sub h2

lemma measurable_radiusProfile_uncurry {k : ℕ} {O : Set (SlabPoint k)} (hO : IsOpen O) :
    Measurable (fun p : ℝ × ℝ => radiusProfile k O p.1 p.2) := by
  unfold radiusProfile
  have hA : Measurable (fun p : ℝ × ℝ => sectionArea O p.2) :=
    (measurable_sectionArea hO).comp measurable_snd
  refine Measurable.ite (measurableSet_eq_fun hA measurable_const) measurable_const ?_
  exact ENNReal.measurable_ofReal.comp
    ((measurable_fst.div (measurable_const.mul hA)).pow_const (1 / (k : ℝ)))

lemma measurable_profileIntegrand {k : ℕ} {E l : ℝ} {O : Set (SlabPoint k)} (hO : IsOpen O) :
    Measurable (fun p : ℝ × ℝ => hFuncExt E (l - p.2) (radiusProfile k O p.1 p.2)) :=
  (measurable_hFuncExt_uncurry E).comp
    ((measurable_const.sub measurable_snd).prodMk (measurable_radiusProfile_uncurry hO))

lemma measurable_profileExponent {k : ℕ} {E l : ℝ} {O : Set (SlabPoint k)} (hO : IsOpen O) :
    Measurable (profileExponent k E l O) := by
  unfold profileExponent
  exact (measurable_profileIntegrand (E := E) (l := l) hO).lintegral_prod_right'

lemma measurable_profileP {k : ℕ} {E l : ℝ} {O : Set (SlabPoint k)} (hO : IsOpen O) :
    Measurable (profileP k E l O) := by
  unfold profileP
  refine Measurable.ite (measurableSet_eq_fun (measurable_profileExponent hO) measurable_const)
    measurable_const ?_
  exact measurable_const.mul
    (Real.measurable_exp.comp ((ENNReal.measurable_toReal.comp (measurable_profileExponent hO)).neg))

lemma profileP_nonneg {k : ℕ} {E l : ℝ} (hl : 0 < l) (hE : E < Real.pi ^ 2 / l ^ 2)
    (O : Set (SlabPoint k)) (s : ℝ) : 0 ≤ profileP k E l O s := by
  unfold profileP
  dsimp only
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (FreeSlab.gFunc_pos hl hE le_rfl).le (Real.exp_pos _).le

/-- Pointwise comparison of `profileExponent` against the constant-area benchmark `A_*`:
for `A_* > 0` and `s > 0`,
`ENNReal.ofReal (log (g_l(0) / g_l((s / (L_k A_*))^{1/k}))) ≤ profileExponent k E l O s`. -/
lemma log_ratio_le_profileExponent {k : ℕ} (hk : 1 ≤ k) {E l : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) {O : Set (SlabPoint k)} (hO : IsBoundedOpenSlab k l O)
    (hA : 0 < essSupArea l O) {s : ℝ} (hs : 0 < s) :
    ENNReal.ofReal (Real.log (gFunc E l 0 /
      gFunc E l ((s / (weylBallConst k * essSupArea l O)) ^ (1 / (k : ℝ))))) ≤
      profileExponent k E l O s := by
  set rStar : ℝ := (s / (weylBallConst k * essSupArea l O)) ^ (1 / (k : ℝ))
  have hLk : 0 < weylBallConst k := weylBallConst_pos hk
  have hrStar_nn : 0 ≤ rStar := Real.rpow_nonneg (div_nonneg hs.le (mul_pos hLk hA).le) _
  have hE_sub : ∀ t ∈ Set.Ioo (0 : ℝ) l, E < Real.pi ^ 2 / (l - t) ^ 2 := fun t ht => by
    have h1 : Real.pi ^ 2 / l ^ 2 ≤ Real.pi ^ 2 / (l - t) ^ 2 :=
      div_le_div_of_nonneg_left (sq_nonneg Real.pi) (sq_pos_of_pos (by linarith [ht.2]))
        (by nlinarith [ht.1, ht.2])
    linarith
  have hInt_h : ∫ t in Set.Ioo (0 : ℝ) l, hFunc E (l - t) rStar =
      Real.log (gFunc E l 0 / gFunc E l rStar) := by
    have h1 := FreeSlab.integral_hFunc_eq_log_ratio hl hE hrStar_nn
    have hsub := intervalIntegral.integral_comp_sub_left (fun a => hFunc E a rStar) l (a := 0) (b := l)
    simp only [sub_self, sub_zero] at hsub
    rw [intervalIntegral.integral_of_le hl.le, MeasureTheory.integral_Ioc_eq_integral_Ioo] at hsub
    rw [hsub, h1]
  by_cases hInt : IntegrableOn (fun t : ℝ => hFunc E (l - t) rStar) (Set.Ioo 0 l)
  · rw [← hInt_h, MeasureTheory.ofReal_integral_eq_lintegral_ofReal hInt
      (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht =>
        FreeSlab.hFunc_nonneg (by linarith [ht.2]) (hE_sub t ht) hrStar_nn)]
    unfold profileExponent
    refine MeasureTheory.lintegral_mono_ae ?_
    filter_upwards [sectionArea_le_essSupArea_ae hO, ae_restrict_mem measurableSet_Ioo] with t htA ht
    unfold hFuncExt radiusProfile
    by_cases hAt0 : sectionArea O t = 0
    · simp [hAt0]
    · have hAt_pos : 0 < sectionArea O t := lt_of_le_of_ne (sectionArea_nonneg O t) (Ne.symm hAt0)
      have hratio_nn : 0 ≤ s / (weylBallConst k * sectionArea O t) := by positivity
      have hr_le : rStar ≤ (s / (weylBallConst k * sectionArea O t)) ^ (1 / (k : ℝ)) := by
        refine Real.rpow_le_rpow (div_nonneg hs.le (mul_pos hLk hA).le) ?_ (by positivity)
        exact div_le_div_of_nonneg_left hs.le (mul_pos hLk hAt_pos)
          (mul_le_mul_of_nonneg_left htA hLk.le)
      simp only [hAt0, ↓reduceIte, ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (Real.rpow_nonneg hratio_nn _)]
      exact ENNReal.ofReal_le_ofReal
        (FreeSlab.hFunc_mono (by linarith [ht.2]) (hE_sub t ht) hrStar_nn hr_le)
  · have hzero : ∫ t in Set.Ioo (0 : ℝ) l, hFunc E (l - t) rStar = 0 :=
      MeasureTheory.integral_undef hInt
    rw [hzero] at hInt_h
    rw [← hInt_h, ENNReal.ofReal_zero]
    exact bot_le

/-- Pointwise domination of `profileP` by the constant-area benchmark when `A_* > 0`. -/
lemma profileP_le_constProfile {k : ℕ} (hk : 1 ≤ k) {E l : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) {O : Set (SlabPoint k)} (hO : IsBoundedOpenSlab k l O)
    (hA : 0 < essSupArea l O) {s : ℝ} (hs : 0 < s) :
    profileP k E l O s ≤
      gFunc E l ((s / (weylBallConst k * essSupArea l O)) ^ (1 / (k : ℝ))) := by
  set rStar : ℝ := (s / (weylBallConst k * essSupArea l O)) ^ (1 / (k : ℝ))
  have hrStar_nn : 0 ≤ rStar :=
    Real.rpow_nonneg (div_nonneg hs.le (mul_pos (weylBallConst_pos hk) hA).le) _
  have hg0 : 0 < gFunc E l 0 := FreeSlab.gFunc_pos hl hE le_rfl
  have hgr : 0 < gFunc E l rStar := FreeSlab.gFunc_pos hl hE hrStar_nn
  unfold profileP
  dsimp only
  split_ifs with htop
  · exact hgr.le
  · have hle := log_ratio_le_profileExponent hk hl hE hO hA hs
    have hlog_nn : 0 ≤ Real.log (gFunc E l 0 / gFunc E l rStar) := by
      have hge1 : 1 ≤ gFunc E l 0 / gFunc E l rStar :=
        (one_le_div hgr).mpr (FreeSlab.gFunc_antitone hl hE le_rfl hrStar_nn)
      exact Real.log_nonneg hge1
    have hle_real : Real.log (gFunc E l 0 / gFunc E l rStar) ≤ (profileExponent k E l O s).toReal := by
      have h1 := ENNReal.toReal_mono htop hle
      rwa [ENNReal.toReal_ofReal hlog_nn] at h1
    have hexp : Real.exp (-(profileExponent k E l O s).toReal) ≤
        gFunc E l rStar / gFunc E l 0 := by
      calc Real.exp (-(profileExponent k E l O s).toReal)
          ≤ Real.exp (-Real.log (gFunc E l 0 / gFunc E l rStar)) :=
            Real.exp_le_exp.mpr (neg_le_neg hle_real)
        _ = (Real.exp (Real.log (gFunc E l 0 / gFunc E l rStar)))⁻¹ := Real.exp_neg _
        _ = (gFunc E l 0 / gFunc E l rStar)⁻¹ := by rw [Real.exp_log (div_pos hg0 hgr)]
        _ = gFunc E l rStar / gFunc E l 0 := inv_div _ _
    calc gFunc E l 0 * Real.exp (-(profileExponent k E l O s).toReal)
        ≤ gFunc E l 0 * (gFunc E l rStar / gFunc E l 0) :=
          mul_le_mul_of_nonneg_left hexp hg0.le
      _ = gFunc E l rStar := mul_div_cancel₀ _ hg0.ne'

/-- When `essSupArea l O = 0`, `profileExponent = ⊤` and `profileP = 0` for every `s > 0`. -/
lemma profileExponent_eq_top_of_essSupArea_zero {k : ℕ} {E l : ℝ} (hl : 0 < l)
    {O : Set (SlabPoint k)} (hO : IsBoundedOpenSlab k l O) (hA0 : essSupArea l O = 0)
    (s : ℝ) :
    profileExponent k E l O s = ⊤ ∧ profileP k E l O s = 0 := by
  have hae0 : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 l)), sectionArea O t = 0 := by
    filter_upwards [sectionArea_le_essSupArea_ae hO] with t ht
    rw [hA0] at ht
    exact le_antisymm ht (sectionArea_nonneg O t)
  have htop : profileExponent k E l O s = ⊤ := by
    unfold profileExponent
    have hae_top : (fun t : ℝ => hFuncExt E (l - t) (radiusProfile k O s t)) =ᵐ[volume.restrict (Set.Ioo 0 l)]
        fun _ => (⊤ : ℝ≥0∞) := by
      filter_upwards [hae0] with t ht
      simp [radiusProfile, ht, hFuncExt]
    rw [MeasureTheory.lintegral_congr_ae hae_top, MeasureTheory.lintegral_const,
      Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero]
    exact ENNReal.top_mul (ENNReal.ofReal_pos.mpr hl).ne'
  refine ⟨htop, ?_⟩
  simp [profileP, htop]

/-- Second inequality of Theorem 2 (`eq:product`):
`intLogProfileP k E l O N ≤ intLogConstProfile k E l (essSupArea l O) N` for every `N ≥ 1`. -/
theorem intLogProfileP_le_intLogConstProfile {k : ℕ} (hk : 1 ≤ k) {E l : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) {O : Set (SlabPoint k)} (hO : IsBoundedOpenSlab k l O)
    {N : ℕ} (hN : 1 ≤ N) :
    intLogProfileP k E l O N ≤ intLogConstProfile k E l (essSupArea l O) N := by
  unfold intLogProfileP intLogConstProfile
  dsimp only
  by_cases hA : essSupArea l O ≤ 0
  · have hA0 : essSupArea l O = 0 := le_antisymm hA (essSupArea_nonneg l O)
    have hJ : ∫⁻ s in Set.Ioo (0 : ℝ) (N : ℝ), profileExponent k E l O s = ⊤ := by
      have hae : (fun s => profileExponent k E l O s) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) (N : ℝ))]
          fun _ => (⊤ : ℝ≥0∞) :=
        Eventually.of_forall fun s => (profileExponent_eq_top_of_essSupArea_zero hl hO hA0 s).1
      rw [MeasureTheory.lintegral_congr_ae hae, MeasureTheory.lintegral_const,
        Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero]
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      exact ENNReal.top_mul (ENNReal.ofReal_pos.mpr hNpos).ne'
    simp [hA, hJ]
  · push Not at hA
    simp only [not_le.mpr hA, ↓reduceIte]
    split_ifs with hJ
    · exact bot_le
    · rw [EReal.coe_le_coe_iff]
      set c : ℝ := weylBallConst k * essSupArea l O
      have hc : 0 < c := mul_pos (weylBallConst_pos hk) hA
      have hg0 : 0 < gFunc E l 0 := FreeSlab.gFunc_pos hl hE le_rfl
      have hcont_log : ContinuousOn (fun s : ℝ =>
          Real.log (gFunc E l ((s / c) ^ (1 / (k : ℝ))))) (Set.Icc 0 (N : ℝ)) := by
        have hrad : ContinuousOn (fun s : ℝ => (s / c) ^ (1 / (k : ℝ))) (Set.Icc 0 (N : ℝ)) :=
          (continuousOn_id.div_const c).rpow_const (fun _ _ => Or.inr (by positivity))
        have hg_cont : ContinuousOn (fun s : ℝ => gFunc E l ((s / c) ^ (1 / (k : ℝ)))) (Set.Icc 0 (N : ℝ)) :=
          (FreeSlab.continuousOn_gFunc hl hE).comp hrad
            (fun s hs => Real.rpow_nonneg (div_nonneg hs.1 hc.le) _)
        exact hg_cont.log fun s hs =>
          (FreeSlab.gFunc_pos hl hE (Real.rpow_nonneg (div_nonneg hs.1 hc.le) _)).ne'
      have hInt_log : IntegrableOn (fun s : ℝ =>
          Real.log (gFunc E l ((s / c) ^ (1 / (k : ℝ))))) (Set.Ioo 0 (N : ℝ)) :=
        hcont_log.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
      have hInt_diff : IntegrableOn (fun s : ℝ =>
          Real.log (gFunc E l 0 / gFunc E l ((s / c) ^ (1 / (k : ℝ))))) (Set.Ioo 0 (N : ℝ)) := by
        have hconst : IntegrableOn (fun _ : ℝ => Real.log (gFunc E l 0)) (Set.Ioo (0 : ℝ) (N : ℝ)) :=
          integrableOn_const measure_Ioo_lt_top.ne
        refine (hconst.sub hInt_log).congr_fun (fun s hs => ?_) measurableSet_Ioo
        have hgr : 0 < gFunc E l ((s / c) ^ (1 / (k : ℝ))) :=
          FreeSlab.gFunc_pos hl hE (Real.rpow_nonneg (div_nonneg hs.1.le hc.le) _)
        exact (Real.log_div hg0.ne' hgr.ne').symm
      have hnn_diff : ∀ᵐ s ∂(volume.restrict (Set.Ioo (0 : ℝ) (N : ℝ))),
          0 ≤ Real.log (gFunc E l 0 / gFunc E l ((s / c) ^ (1 / (k : ℝ)))) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hr_nn : 0 ≤ (s / c) ^ (1 / (k : ℝ)) := Real.rpow_nonneg (div_nonneg hs.1.le hc.le) _
        have hgr : 0 < gFunc E l ((s / c) ^ (1 / (k : ℝ))) := FreeSlab.gFunc_pos hl hE hr_nn
        exact Real.log_nonneg ((one_le_div hgr).mpr (FreeSlab.gFunc_antitone hl hE le_rfl hr_nn))
      have hlin_le : ENNReal.ofReal (∫ s in Set.Ioo (0 : ℝ) (N : ℝ),
            Real.log (gFunc E l 0 / gFunc E l ((s / c) ^ (1 / (k : ℝ))))) ≤
          ∫⁻ s in Set.Ioo (0 : ℝ) (N : ℝ), profileExponent k E l O s := by
        rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hInt_diff hnn_diff]
        refine MeasureTheory.lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        exact log_ratio_le_profileExponent hk hl hE hO hA hs.1
      have hreal_le : ∫ s in Set.Ioo (0 : ℝ) (N : ℝ),
            Real.log (gFunc E l 0 / gFunc E l ((s / c) ^ (1 / (k : ℝ)))) ≤
          (∫⁻ s in Set.Ioo (0 : ℝ) (N : ℝ), profileExponent k E l O s).toReal := by
        have h1 := ENNReal.toReal_mono hJ hlin_le
        rwa [ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn_diff)] at h1
      have hsplit : ∫ s in Set.Ioo (0 : ℝ) (N : ℝ),
            Real.log (gFunc E l 0 / gFunc E l ((s / c) ^ (1 / (k : ℝ)))) =
          (N : ℝ) * Real.log (gFunc E l 0) -
            ∫ s in Set.Ioo (0 : ℝ) (N : ℝ), Real.log (gFunc E l ((s / c) ^ (1 / (k : ℝ)))) := by
        have hcongr : ∫ s in Set.Ioo (0 : ℝ) (N : ℝ),
              Real.log (gFunc E l 0 / gFunc E l ((s / c) ^ (1 / (k : ℝ)))) =
            ∫ s in Set.Ioo (0 : ℝ) (N : ℝ),
              (Real.log (gFunc E l 0) - Real.log (gFunc E l ((s / c) ^ (1 / (k : ℝ))))) := by
          refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
          have hgr : 0 < gFunc E l ((s / c) ^ (1 / (k : ℝ))) :=
            FreeSlab.gFunc_pos hl hE (Real.rpow_nonneg (div_nonneg hs.1.le hc.le) _)
          exact Real.log_div hg0.ne' hgr.ne'
        rw [hcongr, integral_sub (integrableOn_const measure_Ioo_lt_top.ne) hInt_log,
          setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, sub_zero,
          ENNReal.toReal_ofReal (Nat.cast_nonneg N)]
      linarith

/-! ## 3. Weak derivatives on `H¹₀(G)`, slab solutions, `B' = -2Q`, IMS positivity, and boundary limit -/

lemma integrable_L2_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f g : Lp ℝ 2 μ) : Integrable (fun x => (f : α → ℝ) x * (g : α → ℝ) x) μ :=
  (Lp.memLp f).integrable_mul (Lp.memLp g)

lemma integrable_L2_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℝ 2 μ) : Integrable (fun x => ((f : α → ℝ) x) ^ 2) μ :=
  (integrable_L2_mul f f).congr (.of_forall fun _ => (sq _).symm)

lemma integrable_finset_sum_v {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact (h1.add h2).congr (.of_forall fun x => by simp [Finset.sum_insert ha])

lemma integral_finset_sum_v {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := integrable_finset_sum_v s (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [heq, integral_add h1 h2, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha]

lemma continuous_finset_sum_v {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    convert h1.add h2 using 1; ext x; simp [Finset.sum_insert ha]

lemma integral_add_sub {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g h : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) :
    (∫ x, f x ∂μ) + (∫ x, g x ∂μ) - (∫ x, h x ∂μ) = ∫ x, (f x + g x - h x) ∂μ := by
  have hfg : Integrable (fun x => f x + g x) μ := hf.add hg
  rw [← integral_add hf hg, ← integral_sub hfg hh]

lemma integral_add_add {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g h : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) :
    ∫ x, (f x + g x + h x) ∂μ = (∫ x, f x ∂μ) + (∫ x, g x ∂μ) + (∫ x, h x ∂μ) := by
  have hfg : Integrable (fun x => f x + g x) μ := hf.add hg
  rw [integral_add hfg hh, integral_add hf hg]

lemma testTraceAt_coeFn {k : ℕ} {l : ℝ} {O : Set (SlabPoint k)} (t : ℝ)
    (u : SlabTestFn k (slabInterior l O)) :
    (SobolevTrace.testTraceAt t u : Euc k → ℝ) =ᵐ[volume] fun y => u.toFun (t, y) := by
  unfold SobolevTrace.testTraceAt
  exact MemLp.coeFn_toLp _

lemma traceAtCLM_toH10 {k : ℕ} {l : ℝ} (hl : 0 < l) {O : Set (SlabPoint k)}
    {t : ℝ} (ht0 : 0 ≤ t) (htl : t ≤ l) (u : SlabTestFn k (slabInterior l O)) :
    SobolevTrace.traceAtCLM hl O ht0 htl (toH10 u) = SobolevTrace.testTraceAt t u := by
  change UniformSpace.Completion.extension (SobolevTrace.testTraceCLM hl O ht0 htl) (u : H10Space k l O) = _
  rw [UniformSpace.Completion.extension_coe (SobolevTrace.testTraceCLM hl O ht0 htl).uniformContinuous]
  rfl

lemma traceAtCLM_norm_le {k : ℕ} {l : ℝ} (hl : 0 < l) {O : Set (SlabPoint k)}
    {t : ℝ} (ht0 : 0 ≤ t) (htl : t ≤ l) (u : H10Space k l O) :
    ‖SobolevTrace.traceAtCLM hl O ht0 htl u‖ ≤ Real.sqrt t * ‖u‖ := by
  have hclm : ‖SobolevTrace.testTraceCLM hl O ht0 htl‖ ≤ Real.sqrt t :=
    LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg t) _
  induction u using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_le (continuous_norm.comp (SobolevTrace.traceAtCLM hl O ht0 htl).continuous)
      (continuous_const.mul continuous_norm)
  | ih v =>
    change ‖SobolevTrace.traceAtCLM hl O ht0 htl (toH10 v)‖ ≤ Real.sqrt t * ‖(v : H10Space k l O)‖
    rw [traceAtCLM_toH10, UniformSpace.Completion.norm_coe]
    exact ((SobolevTrace.testTraceCLM hl O ht0 htl).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right hclm (norm_nonneg v))

/-- Bounded restriction projection `f ↦ 1_S · f` on `L²(ℝ × ℝ^k)`. -/
def restrL2Slab {k : ℕ} (S : Set (SlabPoint k)) (hS : MeasurableSet S) :
    EndComparison.L2Slab k →L[ℝ] EndComparison.L2Slab k :=
  LinearMap.mkContinuous
    { toFun := fun f => ((Lp.memLp f).indicator hS.nullMeasurableSet).toLp (S.indicator f)
      map_add' := fun f g => by
        ext1
        filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (f + g)).indicator hS.nullMeasurableSet),
          Lp.coeFn_add (((Lp.memLp f).indicator hS.nullMeasurableSet).toLp (S.indicator f))
            (((Lp.memLp g).indicator hS.nullMeasurableSet).toLp (S.indicator g)),
          MemLp.coeFn_toLp ((Lp.memLp f).indicator hS.nullMeasurableSet),
          MemLp.coeFn_toLp ((Lp.memLp g).indicator hS.nullMeasurableSet),
          Lp.coeFn_add f g] with p h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4]
        by_cases hp : p ∈ S
        · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp, Set.indicator_of_mem hp, h5, Pi.add_apply]
        · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp, Set.indicator_of_notMem hp, add_zero]
      map_smul' := fun c f => by
        ext1; simp only [RingHom.id_apply]
        filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (c • f)).indicator hS.nullMeasurableSet),
          Lp.coeFn_smul c (((Lp.memLp f).indicator hS.nullMeasurableSet).toLp (S.indicator f)),
          MemLp.coeFn_toLp ((Lp.memLp f).indicator hS.nullMeasurableSet),
          Lp.coeFn_smul c f] with p h1 h2 h3 h4
        rw [h1, h2, Pi.smul_apply, h3]
        by_cases hp : p ∈ S
        · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp, h4, Pi.smul_apply]
        · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp, smul_zero] }
    1
    (fun f => by
      rw [one_mul]
      have hsq : ‖(((Lp.memLp f).indicator hS.nullMeasurableSet).toLp (S.indicator f) : EndComparison.L2Slab k)‖ ^ 2 ≤
          ‖f‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
        refine integral_mono_ae (integrable_L2_mul _ _) (integrable_L2_mul f f) ?_
        filter_upwards [MemLp.coeFn_toLp ((Lp.memLp f).indicator hS.nullMeasurableSet)] with p hp
        simp only [RCLike.inner_apply, conj_trivial]
        rw [hp]
        by_cases hmem : p ∈ S
        · rw [Set.indicator_of_mem hmem]
        · rw [Set.indicator_of_notMem hmem, mul_zero]; exact mul_self_nonneg _
      change ‖(((Lp.memLp f).indicator hS.nullMeasurableSet).toLp (S.indicator f) : EndComparison.L2Slab k)‖ ≤ ‖f‖
      nlinarith [norm_nonneg (((Lp.memLp f).indicator hS.nullMeasurableSet).toLp (S.indicator f) : EndComparison.L2Slab k),
        norm_nonneg f])

lemma restrL2Slab_coeFn {k : ℕ} (S : Set (SlabPoint k)) (hS : MeasurableSet S)
    (f : EndComparison.L2Slab k) :
    (restrL2Slab S hS f : SlabPoint k → ℝ) =ᵐ[volume] S.indicator f :=
  MemLp.coeFn_toLp ((Lp.memLp f).indicator hS.nullMeasurableSet)

lemma inner_restrL2Slab {k : ℕ} (S : Set (SlabPoint k)) (hS : MeasurableSet S)
    (f g : EndComparison.L2Slab k) :
    ⟪restrL2Slab S hS f, g⟫ = ∫ p in S, (f : SlabPoint k → ℝ) p * (g : SlabPoint k → ℝ) p := by
  rw [L2.inner_def, ← integral_indicator hS]
  refine integral_congr_ae ?_
  filter_upwards [restrL2Slab_coeFn S hS f] with p hp
  simp only [RCLike.inner_apply, conj_trivial]
  rw [hp]
  by_cases hmem : p ∈ S
  · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, mul_comm]
  · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem, mul_zero]

lemma test_pdT_cont {k : ℕ} {U : Set (SlabPoint k)} (u : SlabTestFn k U) :
    Continuous (pdT u.toFun) :=
  ((u.contDiff.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).continuous_fderiv
    one_ne_zero).clm_apply continuous_const

lemma test_pdY_cont {k : ℕ} {U : Set (SlabPoint k)} (i : Fin k) (u : SlabTestFn k U) :
    Continuous (pdY i u.toFun) :=
  ((u.contDiff.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).continuous_fderiv
    one_ne_zero).clm_apply continuous_const

lemma test_pdT_cs {k : ℕ} {U : Set (SlabPoint k)} (u : SlabTestFn k U) :
    HasCompactSupport (pdT u.toFun) :=
  HasCompactSupport.comp_left (u.hasCompactSupport.fderiv ℝ)
    (g := fun L : SlabPoint k →L[ℝ] ℝ => L (1, 0)) rfl

lemma test_pdY_cs {k : ℕ} {U : Set (SlabPoint k)} (i : Fin k) (u : SlabTestFn k U) :
    HasCompactSupport (pdY i u.toFun) :=
  HasCompactSupport.comp_left (u.hasCompactSupport.fderiv ℝ)
    (g := fun L : SlabPoint k →L[ℝ] ℝ => L (0, EuclideanSpace.single i 1)) rfl

lemma test_pdT_memLp {k : ℕ} {U : Set (SlabPoint k)} (u : SlabTestFn k U) :
    MemLp (pdT u.toFun) 2 (volume : Measure (SlabPoint k)) :=
  (test_pdT_cont u).memLp_of_hasCompactSupport (test_pdT_cs u)

lemma test_pdY_memLp {k : ℕ} {U : Set (SlabPoint k)} (i : Fin k) (u : SlabTestFn k U) :
    MemLp (pdY i u.toFun) 2 (volume : Measure (SlabPoint k)) :=
  (test_pdY_cont i u).memLp_of_hasCompactSupport (test_pdY_cs i u)

lemma test_h1_integrable {k : ℕ} {U : Set (SlabPoint k)} (u : SlabTestFn k U) :
    Integrable (fun p : SlabPoint k => gradInner u.toFun u.toFun p + u.toFun p * u.toFun p) := by
  have h1 : Integrable (fun p => pdT u.toFun p * pdT u.toFun p) :=
    ((test_pdT_cont u).mul (test_pdT_cont u)).integrable_of_hasCompactSupport (test_pdT_cs u).mul_right
  have h2 : Integrable (fun p => ∑ i : Fin k, pdY i u.toFun p * pdY i u.toFun p) :=
    integrable_finset_sum_v Finset.univ fun i _ =>
      ((test_pdY_cont i u).mul (test_pdY_cont i u)).integrable_of_hasCompactSupport
        (test_pdY_cs i u).mul_right
  have h3 : Integrable (fun p => u.toFun p * u.toFun p) :=
    (u.contDiff.continuous.mul u.contDiff.continuous).integrable_of_hasCompactSupport
      u.hasCompactSupport.mul_right
  exact (h1.add h2).add h3

/-- Weak vertical partial derivative `∂_t` on test functions `C_c^∞(G) →L[ℝ] L²(ℝ × ℝ^k)`. -/
def weakPdTOnTest (k : ℕ) (l : ℝ) (O : Set (SlabPoint k)) :
    SlabTestFn k (slabInterior l O) →L[ℝ] EndComparison.L2Slab k :=
  LinearMap.mkContinuous
    { toFun := fun u => (test_pdT_memLp u).toLp (pdT u.toFun)
      map_add' := fun u v => by
        ext1
        filter_upwards [MemLp.coeFn_toLp (test_pdT_memLp (u + v)),
          Lp.coeFn_add ((test_pdT_memLp u).toLp _) ((test_pdT_memLp v).toLp _),
          MemLp.coeFn_toLp (test_pdT_memLp u), MemLp.coeFn_toLp (test_pdT_memLp v)]
          with p hp hadd hu hv
        rw [hp, hadd, Pi.add_apply, hu, hv]
        have hu1 := (u.contDiff.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).differentiable one_ne_zero p
        have hv1 := (v.contDiff.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).differentiable one_ne_zero p
        change fderiv ℝ (u.toFun + v.toFun) p (1, 0) = _
        rw [fderiv_add hu1 hv1]; rfl
      map_smul' := fun c u => by
        ext1; simp only [RingHom.id_apply]
        filter_upwards [MemLp.coeFn_toLp (test_pdT_memLp (c • u)),
          Lp.coeFn_smul c ((test_pdT_memLp u).toLp _),
          MemLp.coeFn_toLp (test_pdT_memLp u)] with p hp hsmul hu
        rw [hp, hsmul, Pi.smul_apply, hu]
        have hu1 := (u.contDiff.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).differentiable one_ne_zero p
        change fderiv ℝ (c • u.toFun) p (1, 0) = _
        rw [fderiv_const_smul hu1]; rfl }
    1
    (fun u => by
      rw [one_mul]
      have hsq : ‖((test_pdT_memLp u).toLp (pdT u.toFun) : EndComparison.L2Slab k)‖ ^ 2 ≤ ‖u‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← real_inner_self_eq_norm_sq]
        change ∫ p, _ ≤ h1Inner u.toFun u.toFun
        have hae : (fun p => ⟪((test_pdT_memLp u).toLp (pdT u.toFun) : SlabPoint k → ℝ) p,
            ((test_pdT_memLp u).toLp (pdT u.toFun) : SlabPoint k → ℝ) p⟫) =ᵐ[volume]
            fun p => pdT u.toFun p * pdT u.toFun p := by
          filter_upwards [MemLp.coeFn_toLp (test_pdT_memLp u)] with p hp
          rw [hp]; simp [RCLike.inner_apply, sq]
        rw [integral_congr_ae hae]
        refine integral_mono
          (((test_pdT_cont u).mul (test_pdT_cont u)).integrable_of_hasCompactSupport (test_pdT_cs u).mul_right)
          (test_h1_integrable u) fun p => ?_
        unfold gradInner
        have h1 : 0 ≤ ∑ i : Fin k, pdY i u.toFun p * pdY i u.toFun p :=
          Finset.sum_nonneg fun _ _ => mul_self_nonneg _
        have h2 : 0 ≤ u.toFun p * u.toFun p := mul_self_nonneg _
        linarith
      change ‖((test_pdT_memLp u).toLp (pdT u.toFun) : EndComparison.L2Slab k)‖ ≤ ‖u‖
      nlinarith [norm_nonneg ((test_pdT_memLp u).toLp (pdT u.toFun) : EndComparison.L2Slab k), norm_nonneg u])

/-- Weak horizontal partial derivative `∂_{y_i}` on test functions `C_c^∞(G) →L[ℝ] L²(ℝ × ℝ^k)`. -/
def weakPdYOnTest (k : ℕ) (l : ℝ) (O : Set (SlabPoint k)) (i : Fin k) :
    SlabTestFn k (slabInterior l O) →L[ℝ] EndComparison.L2Slab k :=
  LinearMap.mkContinuous
    { toFun := fun u => (test_pdY_memLp i u).toLp (pdY i u.toFun)
      map_add' := fun u v => by
        ext1
        filter_upwards [MemLp.coeFn_toLp (test_pdY_memLp i (u + v)),
          Lp.coeFn_add ((test_pdY_memLp i u).toLp _) ((test_pdY_memLp i v).toLp _),
          MemLp.coeFn_toLp (test_pdY_memLp i u), MemLp.coeFn_toLp (test_pdY_memLp i v)]
          with p hp hadd hu hv
        rw [hp, hadd, Pi.add_apply, hu, hv]
        have hu1 := (u.contDiff.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).differentiable one_ne_zero p
        have hv1 := (v.contDiff.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).differentiable one_ne_zero p
        change fderiv ℝ (u.toFun + v.toFun) p (0, EuclideanSpace.single i 1) = _
        rw [fderiv_add hu1 hv1]; rfl
      map_smul' := fun c u => by
        ext1; simp only [RingHom.id_apply]
        filter_upwards [MemLp.coeFn_toLp (test_pdY_memLp i (c • u)),
          Lp.coeFn_smul c ((test_pdY_memLp i u).toLp _),
          MemLp.coeFn_toLp (test_pdY_memLp i u)] with p hp hsmul hu
        rw [hp, hsmul, Pi.smul_apply, hu]
        have hu1 := (u.contDiff.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).differentiable one_ne_zero p
        change fderiv ℝ (c • u.toFun) p (0, EuclideanSpace.single i 1) = _
        rw [fderiv_const_smul hu1]; rfl }
    1
    (fun u => by
      rw [one_mul]
      have hsq : ‖((test_pdY_memLp i u).toLp (pdY i u.toFun) : EndComparison.L2Slab k)‖ ^ 2 ≤ ‖u‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← real_inner_self_eq_norm_sq]
        change ∫ p, _ ≤ h1Inner u.toFun u.toFun
        have hae : (fun p => ⟪((test_pdY_memLp i u).toLp (pdY i u.toFun) : SlabPoint k → ℝ) p,
            ((test_pdY_memLp i u).toLp (pdY i u.toFun) : SlabPoint k → ℝ) p⟫) =ᵐ[volume]
            fun p => pdY i u.toFun p * pdY i u.toFun p := by
          filter_upwards [MemLp.coeFn_toLp (test_pdY_memLp i u)] with p hp
          rw [hp]; simp [RCLike.inner_apply, sq]
        rw [integral_congr_ae hae]
        refine integral_mono
          (((test_pdY_cont i u).mul (test_pdY_cont i u)).integrable_of_hasCompactSupport
            (test_pdY_cs i u).mul_right)
          (test_h1_integrable u) fun p => ?_
        unfold gradInner
        have h1 : pdY i u.toFun p * pdY i u.toFun p ≤ ∑ j : Fin k, pdY j u.toFun p * pdY j u.toFun p :=
          Finset.single_le_sum (f := fun j => pdY j u.toFun p * pdY j u.toFun p)
            (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)
        have h2 : 0 ≤ pdT u.toFun p * pdT u.toFun p := mul_self_nonneg _
        have h3 : 0 ≤ u.toFun p * u.toFun p := mul_self_nonneg _
        linarith
      change ‖((test_pdY_memLp i u).toLp (pdY i u.toFun) : EndComparison.L2Slab k)‖ ≤ ‖u‖
      nlinarith [norm_nonneg ((test_pdY_memLp i u).toLp (pdY i u.toFun) : EndComparison.L2Slab k), norm_nonneg u])

/-- Weak vertical derivative `∂_t : H¹₀(G) →L[ℝ] L²(ℝ × ℝ^k)`. -/
def weakPdT (k : ℕ) (l : ℝ) (O : Set (SlabPoint k)) :
    H10Space k l O →L[ℝ] EndComparison.L2Slab k :=
  extendToCompletion (weakPdTOnTest k l O)

/-- Weak horizontal derivative `∂_{y_i} : H¹₀(G) →L[ℝ] L²(ℝ × ℝ^k)`. -/
def weakPdY (k : ℕ) (l : ℝ) (O : Set (SlabPoint k)) (i : Fin k) :
    H10Space k l O →L[ℝ] EndComparison.L2Slab k :=
  extendToCompletion (weakPdYOnTest k l O i)

lemma weakPdT_toH10 {k : ℕ} {l : ℝ} {O : Set (SlabPoint k)}
    (u : SlabTestFn k (slabInterior l O)) :
    (weakPdT k l O (toH10 u) : SlabPoint k → ℝ) =ᵐ[volume] pdT u.toFun := by
  have h1 : weakPdT k l O (toH10 u) = weakPdTOnTest k l O u := by
    change UniformSpace.Completion.extension (weakPdTOnTest k l O) (u : H10Space k l O) = _
    rw [UniformSpace.Completion.extension_coe (weakPdTOnTest k l O).uniformContinuous]
  rw [h1]; exact MemLp.coeFn_toLp (test_pdT_memLp u)

lemma weakPdY_toH10 {k : ℕ} {l : ℝ} {O : Set (SlabPoint k)} (i : Fin k)
    (u : SlabTestFn k (slabInterior l O)) :
    (weakPdY k l O i (toH10 u) : SlabPoint k → ℝ) =ᵐ[volume] pdY i u.toFun := by
  have h1 : weakPdY k l O i (toH10 u) = weakPdYOnTest k l O i u := by
    change UniformSpace.Completion.extension (weakPdYOnTest k l O i) (u : H10Space k l O) = _
    rw [UniformSpace.Completion.extension_coe (weakPdYOnTest k l O i).uniformContinuous]
  rw [h1]; exact MemLp.coeFn_toLp (test_pdY_memLp i u)

lemma weakPdT_zero_outside {k : ℕ} {l : ℝ} {O : Set (SlabPoint k)} (u : H10Space k l O) :
    ∀ᵐ p ∂(volume : Measure (SlabPoint k)), p ∉ slabInterior l O →
      (weakPdT k l O u : SlabPoint k → ℝ) p = 0 := by
  let S : Set (EndComparison.L2Slab k) :=
    {f | ∀ᵐ p ∂volume, p ∉ slabInterior l O → (f : SlabPoint k → ℝ) p = 0}
  have hS_closed : IsClosed S := by
    rw [← isSeqClosed_iff_isClosed]
    intro seq f hseq hlim
    obtain ⟨φ, _, hφ_ae⟩ := MeasureTheory.TendstoInMeasure.exists_seq_tendsto_ae
      (MeasureTheory.tendstoInMeasure_of_tendsto_Lp hlim)
    have hall := ae_all_iff.mpr fun n => hseq (φ n)
    filter_upwards [hφ_ae, hall] with p hp hpn hpG
    exact tendsto_nhds_unique hp (by simp [hpn _ hpG])
  have hmem : weakPdT k l O u ∈ S := by
    induction u using UniformSpace.Completion.induction_on with
    | hp => exact hS_closed.preimage (weakPdT k l O).continuous
    | ih w =>
      show ∀ᵐ p ∂volume, p ∉ slabInterior l O → (weakPdT k l O (toH10 w) : SlabPoint k → ℝ) p = 0
      filter_upwards [weakPdT_toH10 w] with p hp hpG
      rw [hp]
      have hnt : p ∉ tsupport w.toFun := fun h => hpG (w.tsupport_subset h)
      have hev : w.toFun =ᶠ[𝓝 p] fun _ => (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp hnt
      simp [pdT, hev.fderiv_eq, fderiv_const_apply]
  exact hmem

lemma weakPdY_zero_outside {k : ℕ} {l : ℝ} {O : Set (SlabPoint k)} (i : Fin k) (u : H10Space k l O) :
    ∀ᵐ p ∂(volume : Measure (SlabPoint k)), p ∉ slabInterior l O →
      (weakPdY k l O i u : SlabPoint k → ℝ) p = 0 := by
  let S : Set (EndComparison.L2Slab k) :=
    {f | ∀ᵐ p ∂volume, p ∉ slabInterior l O → (f : SlabPoint k → ℝ) p = 0}
  have hS_closed : IsClosed S := by
    rw [← isSeqClosed_iff_isClosed]
    intro seq f hseq hlim
    obtain ⟨φ, _, hφ_ae⟩ := MeasureTheory.TendstoInMeasure.exists_seq_tendsto_ae
      (MeasureTheory.tendstoInMeasure_of_tendsto_Lp hlim)
    have hall := ae_all_iff.mpr fun n => hseq (φ n)
    filter_upwards [hφ_ae, hall] with p hp hpn hpG
    exact tendsto_nhds_unique hp (by simp [hpn _ hpG])
  have hmem : weakPdY k l O i u ∈ S := by
    induction u using UniformSpace.Completion.induction_on with
    | hp => exact hS_closed.preimage (weakPdY k l O i).continuous
    | ih w =>
      show ∀ᵐ p ∂volume, p ∉ slabInterior l O → (weakPdY k l O i (toH10 w) : SlabPoint k → ℝ) p = 0
      filter_upwards [weakPdY_toH10 i w] with p hp hpG
      rw [hp]
      have hnt : p ∉ tsupport w.toFun := fun h => hpG (w.tsupport_subset h)
      have hev : w.toFun =ᶠ[𝓝 p] fun _ => (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp hnt
      simp [pdY, hev.fderiv_eq, fderiv_const_apply]
  exact hmem

/-- Energy form expressed in terms of `L²` inner products of weak derivatives. -/
lemma energyForm_eq_weakInner {k : ℕ} {E l : ℝ} {O : Set (SlabPoint k)}
    (u v : H10Space k l O) :
    energyForm k E l O u v =
      ⟪weakPdT k l O u, weakPdT k l O v⟫ +
        (∑ i : Fin k, ⟪weakPdY k l O i u, weakPdY k l O i v⟫) -
        E * ⟪EndComparison.toL2SlabCLM k l O u, EndComparison.toL2SlabCLM k l O v⟫ := by
  induction u, v using UniformSpace.Completion.induction_on₂ with
  | hp =>
    have hc1 : Continuous (fun p : H10Space k l O × H10Space k l O => energyForm k E l O p.1 p.2) :=
      (energyForm k E l O).continuous₂
    have hc2 : Continuous (fun p : H10Space k l O × H10Space k l O =>
        ⟪weakPdT k l O p.1, weakPdT k l O p.2⟫ +
          (∑ i : Fin k, ⟪weakPdY k l O i p.1, weakPdY k l O i p.2⟫) -
          E * ⟪EndComparison.toL2SlabCLM k l O p.1, EndComparison.toL2SlabCLM k l O p.2⟫) := by
      refine (Continuous.add ?_ ?_).sub (continuous_const.mul ?_)
      · exact ((weakPdT k l O).continuous.comp continuous_fst).inner
          ((weakPdT k l O).continuous.comp continuous_snd)
      · exact continuous_finset_sum_v Finset.univ fun i _ =>
          ((weakPdY k l O i).continuous.comp continuous_fst).inner
            ((weakPdY k l O i).continuous.comp continuous_snd)
      · exact ((EndComparison.toL2SlabCLM k l O).continuous.comp continuous_fst).inner
          ((EndComparison.toL2SlabCLM k l O).continuous.comp continuous_snd)
    exact isClosed_eq hc1 hc2
  | ih a b =>
    change energyForm k E l O (toH10 a) (toH10 b) =
      ⟪weakPdT k l O (toH10 a), weakPdT k l O (toH10 b)⟫ +
        (∑ i : Fin k, ⟪weakPdY k l O i (toH10 a), weakPdY k l O i (toH10 b)⟫) -
        E * ⟪EndComparison.toL2SlabCLM k l O (toH10 a), EndComparison.toL2SlabCLM k l O (toH10 b)⟫
    rw [SobolevSlab.energyForm_toH10]
    simp only [slabForm, gradInner, L2.inner_def, RCLike.inner_apply, conj_trivial]
    have h1 : ∫ p : SlabPoint k, (weakPdT k l O (toH10 b) : SlabPoint k → ℝ) p *
        (weakPdT k l O (toH10 a) : SlabPoint k → ℝ) p =
        ∫ p : SlabPoint k, pdT a.toFun p * pdT b.toFun p := by
      refine integral_congr_ae ?_
      filter_upwards [weakPdT_toH10 a, weakPdT_toH10 b] with p ha hb
      rw [ha, hb, mul_comm]
    have h2 : ∑ i : Fin k, ∫ p : SlabPoint k, (weakPdY k l O i (toH10 b) : SlabPoint k → ℝ) p *
        (weakPdY k l O i (toH10 a) : SlabPoint k → ℝ) p =
        ∫ p : SlabPoint k, ∑ i : Fin k, pdY i a.toFun p * pdY i b.toFun p := by
      rw [integral_finset_sum_v Finset.univ (f := fun i p => pdY i a.toFun p * pdY i b.toFun p) fun i _ =>
        ((test_pdY_cont i a).mul (test_pdY_cont i b)).integrable_of_hasCompactSupport
          (test_pdY_cs i a).mul_right]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine integral_congr_ae ?_
      filter_upwards [weakPdY_toH10 i a, weakPdY_toH10 i b] with p ha hb
      rw [ha, hb, mul_comm]
    have h3 : ∫ p : SlabPoint k, (EndComparison.toL2SlabCLM k l O (toH10 b) : SlabPoint k → ℝ) p *
        (EndComparison.toL2SlabCLM k l O (toH10 a) : SlabPoint k → ℝ) p =
        ∫ p : SlabPoint k, a.toFun p * b.toFun p := by
      refine integral_congr_ae ?_
      filter_upwards [EndComparison.toL2SlabCLM_toH10 a, EndComparison.toL2SlabCLM_toH10 b] with p ha hb
      rw [ha, hb, mul_comm]
    rw [h1, h2, h3, ← integral_const_mul]
    have hi1 : Integrable (fun p : SlabPoint k => pdT a.toFun p * pdT b.toFun p) :=
      ((test_pdT_cont a).mul (test_pdT_cont b)).integrable_of_hasCompactSupport (test_pdT_cs a).mul_right
    have hi2 : Integrable (fun p : SlabPoint k => ∑ i : Fin k, pdY i a.toFun p * pdY i b.toFun p) :=
      integrable_finset_sum_v Finset.univ fun i _ =>
        ((test_pdY_cont i a).mul (test_pdY_cont i b)).integrable_of_hasCompactSupport (test_pdY_cs i a).mul_right
    have hi3 : Integrable (fun p : SlabPoint k => E * (a.toFun p * b.toFun p)) :=
      ((a.contDiff.continuous.mul b.contDiff.continuous).integrable_of_hasCompactSupport
        a.hasCompactSupport.mul_right).const_mul E
    exact (integral_add_sub hi1 hi2 hi3).symm

/-- Weak Dirichlet correction identity extended from `C_c^∞(G)` to all `v ∈ H¹₀(G)`. -/
lemma isDirichletCorrection_weakInner {k : ℕ} {E l : ℝ} {O : Set (SlabPoint k)}
    {η : SlabPoint k → ℝ} (hη_cd : ContDiff ℝ (∞ : WithTop ℕ∞) η) (hη_cs : HasCompactSupport η)
    {u : H10Space k l O} (hu : IsDirichletCorrection k E l O η u) (v : H10Space k l O)
    (hη_mem : MemLp η 2 (volume : Measure (SlabPoint k)))
    (hηt_mem : MemLp (pdT η) 2 (volume : Measure (SlabPoint k)))
    (hηy_mem : ∀ i : Fin k, MemLp (pdY i η) 2 (volume : Measure (SlabPoint k))) :
    energyForm k E l O v u =
      -(⟪weakPdT k l O v, hηt_mem.toLp (pdT η)⟫ +
        (∑ i : Fin k, ⟪weakPdY k l O i v, (hηy_mem i).toLp (pdY i η)⟫) -
        E * ⟪EndComparison.toL2SlabCLM k l O v, hη_mem.toLp η⟫) := by
  induction v using UniformSpace.Completion.induction_on with
  | hp =>
    have hc1 : Continuous (fun x : H10Space k l O => energyForm k E l O x u) :=
      (energyForm k E l O).continuous₂.comp (continuous_id.prodMk continuous_const)
    have hc2 : Continuous (fun x : H10Space k l O =>
        -(⟪weakPdT k l O x, hηt_mem.toLp (pdT η)⟫ +
          (∑ i : Fin k, ⟪weakPdY k l O i x, (hηy_mem i).toLp (pdY i η)⟫) -
          E * ⟪EndComparison.toL2SlabCLM k l O x, hη_mem.toLp η⟫)) := by
      refine Continuous.neg ((Continuous.add ?_ ?_).sub (continuous_const.mul ?_))
      · exact (weakPdT k l O).continuous.inner continuous_const
      · exact continuous_finset_sum_v Finset.univ fun i _ =>
          (weakPdY k l O i).continuous.inner continuous_const
      · exact (EndComparison.toL2SlabCLM k l O).continuous.inner continuous_const
    exact isClosed_eq hc1 hc2
  | ih w =>
    change energyForm k E l O (toH10 w) u =
      -(⟪weakPdT k l O (toH10 w), hηt_mem.toLp (pdT η)⟫ +
        (∑ i : Fin k, ⟪weakPdY k l O i (toH10 w), (hηy_mem i).toLp (pdY i η)⟫) -
        E * ⟪EndComparison.toL2SlabCLM k l O (toH10 w), hη_mem.toLp η⟫)
    rw [hu w]
    congr 1
    simp only [slabForm, gradInner, L2.inner_def, RCLike.inner_apply, conj_trivial]
    have hη_c1 : ContDiff ℝ (1 : WithTop ℕ∞) η :=
      hη_cd.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)
    have hηt_cont : Continuous (pdT η) := (hη_c1.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hηy_cont : ∀ i, Continuous (pdY i η) := fun i =>
      (hη_c1.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have h1 : ∫ p : SlabPoint k, (hηt_mem.toLp (pdT η) : SlabPoint k → ℝ) p *
        (weakPdT k l O (toH10 w) : SlabPoint k → ℝ) p =
        ∫ p : SlabPoint k, pdT w.toFun p * pdT η p := by
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp hηt_mem, weakPdT_toH10 w] with p h1' h2'
      rw [h1', h2', mul_comm]
    have h2 : ∑ i : Fin k, ∫ p : SlabPoint k, ((hηy_mem i).toLp (pdY i η) : SlabPoint k → ℝ) p *
        (weakPdY k l O i (toH10 w) : SlabPoint k → ℝ) p =
        ∫ p : SlabPoint k, ∑ i : Fin k, pdY i w.toFun p * pdY i η p := by
      rw [integral_finset_sum_v Finset.univ (f := fun i p => pdY i w.toFun p * pdY i η p) fun i _ =>
        ((test_pdY_cont i w).mul (hηy_cont i)).integrable_of_hasCompactSupport
          (test_pdY_cs i w).mul_right]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp (hηy_mem i), weakPdY_toH10 i w] with p h1' h2'
      rw [h1', h2', mul_comm]
    have h3 : ∫ p : SlabPoint k, (hη_mem.toLp η : SlabPoint k → ℝ) p *
        (EndComparison.toL2SlabCLM k l O (toH10 w) : SlabPoint k → ℝ) p =
        ∫ p : SlabPoint k, w.toFun p * η p := by
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp hη_mem, EndComparison.toL2SlabCLM_toH10 w] with p h1' h2'
      rw [h1', h2', mul_comm]
    rw [h1, h2, h3, ← integral_const_mul]
    have hi1 : Integrable (fun p : SlabPoint k => pdT w.toFun p * pdT η p) :=
      ((test_pdT_cont w).mul hηt_cont).integrable_of_hasCompactSupport (test_pdT_cs w).mul_right
    have hi2 : Integrable (fun p : SlabPoint k => ∑ i : Fin k, pdY i w.toFun p * pdY i η p) :=
      integrable_finset_sum_v Finset.univ fun i _ =>
        ((test_pdY_cont i w).mul (hηy_cont i)).integrable_of_hasCompactSupport (test_pdY_cs i w).mul_right
    have hi3 : Integrable (fun p : SlabPoint k => E * (w.toFun p * η p)) :=
      ((w.contDiff.continuous.mul hη_cd.continuous).integrable_of_hasCompactSupport
        w.hasCompactSupport.mul_right).const_mul E
    exact (integral_add_sub hi1 hi2 hi3).symm

/-- Bundled weak solution `w = η + u` on the slab `G = slabInterior l O` with smooth compactly
supported boundary lifting `η` supported near `t = 0` (`|t| < l / 3`). -/
structure SlabSol (k : ℕ) (E l : ℝ) (O : Set (SlabPoint k)) where
  eta : SlabPoint k → ℝ
  eta_cd : ContDiff ℝ (∞ : WithTop ℕ∞) eta
  eta_cs : HasCompactSupport eta
  eta_supp : tsupport eta ⊆ O
  eta_top : ∀ y : Euc k, eta (l, y) = 0
  eta_near0 : ∀ p ∈ tsupport eta, |p.1| < l / 3
  u : H10Space k l O
  corr : IsDirichletCorrection k E l O eta u

/-- Construct a `SlabSol` from any smooth compactly supported boundary datum `f ∈ C_c^∞(S_0)`. -/
def slabSolOfTestFn {k : ℕ} {E l : ℝ} (hl : 0 < l) (hE : E < Real.pi ^ 2 / l ^ 2)
    {O : Set (SlabPoint k)} (hO : IsOpen O) (f : TestFnPlane k (sectionAt O 0)) :
    {w : SlabSol k E l O // ∀ y, w.eta (0, y) = f.toFun y} := by
  let η := Classical.choose (SobolevTrace.exists_endLifting hl (Or.inl rfl) hO f)
  have hη := Classical.choose_spec (SobolevTrace.exists_endLifting hl (Or.inl rfl) hO f)
  let η' : SlabTestFn k O := ⟨η, hη.1, hη.2.1, hη.2.2.1⟩
  let u := SobolevTrace.dirichletCorrOf hl hE η'
  have hu : IsDirichletCorrection k E l O η u := SobolevTrace.dirichletCorrOf_spec hl hE η'
  refine ⟨⟨η, hη.1, hη.2.1, hη.2.2.1, ?_, ?_, u, hu⟩, hη.2.2.2.1⟩
  · intro y; simpa using hη.2.2.2.2.1 y
  · intro p hp; simpa using hη.2.2.2.2.2 p hp

/-- Linear combination `∑ i, c i • w i` of slab solutions is again a `SlabSol`. -/
def slabSolLinearComb {k N : ℕ} {E l : ℝ} {O : Set (SlabPoint k)}
    (c : Fin N → ℝ) (w : Fin N → SlabSol k E l O) : SlabSol k E l O where
  eta p := ∑ i : Fin N, c i * (w i).eta p
  eta_cd := ContDiff.sum fun i _ => contDiff_const.mul (w i).eta_cd
  eta_cs := by
    have h : ∀ s : Finset (Fin N), HasCompactSupport (fun p => ∑ i ∈ s, c i * (w i).eta p) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        have h0 : (fun p : SlabPoint k => ∑ i ∈ (∅ : Finset (Fin N)), c i * (w i).eta p) = 0 := by
          ext p; simp
        rw [h0]; exact HasCompactSupport.zero
      | @insert a s ha ih =>
        have heq : (fun p => ∑ i ∈ insert a s, c i * (w i).eta p) =
            (fun p => c a * (w a).eta p) + (fun p => ∑ i ∈ s, c i * (w i).eta p) := by
          ext p; simp [Finset.sum_insert ha]
        rw [heq]; exact ((w a).eta_cs.mul_left).add ih
    exact h Finset.univ
  eta_supp := by
    intro p hp
    have hsub : tsupport (fun q => ∑ i : Fin N, c i * (w i).eta q) ⊆
        ⋃ i : Fin N, tsupport (w i).eta := by
      refine closure_minimal ?_ (isClosed_iUnion_of_finite fun i => isClosed_tsupport (w i).eta)
      intro q hq
      rw [Function.mem_support] at hq
      by_contra hnot
      rw [Set.mem_iUnion] at hnot; push Not at hnot
      apply hq
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [image_eq_zero_of_notMem_tsupport (hnot i), mul_zero]
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hsub hp)
    exact (w i).eta_supp hi
  eta_top y := Finset.sum_eq_zero fun i _ => by rw [(w i).eta_top y, mul_zero]
  eta_near0 p hp := by
    have hsub : tsupport (fun q => ∑ i : Fin N, c i * (w i).eta q) ⊆
        ⋃ i : Fin N, tsupport (w i).eta := by
      refine closure_minimal ?_ (isClosed_iUnion_of_finite fun i => isClosed_tsupport (w i).eta)
      intro q hq
      rw [Function.mem_support] at hq
      by_contra hnot
      rw [Set.mem_iUnion] at hnot; push Not at hnot
      apply hq
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [image_eq_zero_of_notMem_tsupport (hnot i), mul_zero]
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hsub hp)
    exact (w i).eta_near0 p hi
  u := ∑ i : Fin N, c i • (w i).u
  corr v := by
    rw [map_sum]
    have h1 : ∑ i : Fin N, energyForm k E l O (toH10 v) (c i • (w i).u) =
        ∑ i : Fin N, -(c i * slabForm E v.toFun (w i).eta) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, (w i).corr v, smul_eq_mul]; ring
    rw [h1, Finset.sum_neg_distrib]
    congr 1
    unfold slabForm
    have hInt : ∀ i : Fin N, Integrable (fun p => c i * (gradInner v.toFun (w i).eta p - E * (v.toFun p * (w i).eta p))) := by
      intro i
      have hcd1 := (w i).eta_cd.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)
      have ht : Integrable (fun p => pdT v.toFun p * pdT (w i).eta p) :=
        ((test_pdT_cont v).mul ((hcd1.continuous_fderiv one_ne_zero).clm_apply continuous_const)).integrable_of_hasCompactSupport
          (test_pdT_cs v).mul_right
      have hy : Integrable (fun p => ∑ j : Fin k, pdY j v.toFun p * pdY j (w i).eta p) :=
        integrable_finset_sum_v Finset.univ fun j _ =>
          ((test_pdY_cont j v).mul ((hcd1.continuous_fderiv one_ne_zero).clm_apply continuous_const)).integrable_of_hasCompactSupport
            (test_pdY_cs j v).mul_right
      have hm : Integrable (fun p => E * (v.toFun p * (w i).eta p)) :=
        ((v.contDiff.continuous.mul (w i).eta_cd.continuous).integrable_of_hasCompactSupport
          v.hasCompactSupport.mul_right).const_mul E
      exact ((ht.add hy).sub hm).const_mul (c i)
    have hsum_int : ∑ i : Fin N, c i * ∫ p, (gradInner v.toFun (w i).eta p - E * (v.toFun p * (w i).eta p)) =
        ∫ p, ∑ i : Fin N, c i * (gradInner v.toFun (w i).eta p - E * (v.toFun p * (w i).eta p)) := by
      rw [integral_finset_sum_v Finset.univ fun i _ => hInt i]
      refine Finset.sum_congr rfl fun i _ => (integral_const_mul _ _).symm
    rw [hsum_int]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    have hfd : fderiv ℝ (fun q => ∑ i : Fin N, c i * (w i).eta q) p =
        ∑ i : Fin N, c i • fderiv ℝ (w i).eta p := by
      have hdiff : ∀ i : Fin N, DifferentiableAt ℝ (fun q => c i * (w i).eta q) p := fun i =>
        (((w i).eta_cd.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).differentiable
          one_ne_zero p).const_mul (c i)
      have hsum_f : (fun q => ∑ i : Fin N, c i * (w i).eta q) = ∑ i : Fin N, (fun q => c i * (w i).eta q) := by
        ext q; simp
      rw [hsum_f, fderiv_sum (fun i _ => hdiff i)]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hd := ((w i).eta_cd.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).differentiable one_ne_zero p
      exact fderiv_const_mul hd (c i)
    have hpdT : pdT (fun q => ∑ i : Fin N, c i * (w i).eta q) p = ∑ i : Fin N, c i * pdT (w i).eta p := by
      simp [pdT, hfd]
    have hpdY : ∀ j : Fin k, pdY j (fun q => ∑ i : Fin N, c i * (w i).eta q) p =
        ∑ i : Fin N, c i * pdY j (w i).eta p := fun j => by
      simp [pdY, hfd]
    simp only [gradInner, hpdT, hpdY, Finset.mul_sum, Finset.sum_add_distrib]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    have h1' : ∑ i : Fin N, c i * (pdT v.toFun p * pdT (w i).eta p) =
        ∑ i : Fin N, pdT v.toFun p * (c i * pdT (w i).eta p) :=
      Finset.sum_congr rfl fun _ _ => by ring
    have h2' : ∑ i : Fin N, c i * (∑ j : Fin k, pdY j v.toFun p * pdY j (w i).eta p) =
        ∑ i : Fin N, ∑ j : Fin k, pdY j v.toFun p * (c i * pdY j (w i).eta p) :=
      Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    have h3' : ∑ i : Fin N, c i * (E * (v.toFun p * (w i).eta p)) =
        ∑ i : Fin N, E * (v.toFun p * (c i * (w i).eta p)) :=
      Finset.sum_congr rfl fun _ _ => by ring
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [h1', h2', h3']

lemma eta_memLp {k : ℕ} {E l : ℝ} {O : Set (SlabPoint k)} (w : SlabSol k E l O) :
    MemLp w.eta 2 (volume : Measure (SlabPoint k)) :=
  w.eta_cd.continuous.memLp_of_hasCompactSupport w.eta_cs

lemma eta_pdT_memLp {k : ℕ} {E l : ℝ} {O : Set (SlabPoint k)} (w : SlabSol k E l O) :
    MemLp (pdT w.eta) 2 (volume : Measure (SlabPoint k)) :=
  (((w.eta_cd.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).continuous_fderiv
    one_ne_zero).clm_apply continuous_const).memLp_of_hasCompactSupport
    (HasCompactSupport.comp_left (w.eta_cs.fderiv ℝ)
      (g := fun L : SlabPoint k →L[ℝ] ℝ => L (1, 0)) rfl)

lemma eta_pdY_memLp {k : ℕ} {E l : ℝ} {O : Set (SlabPoint k)} (i : Fin k) (w : SlabSol k E l O) :
    MemLp (pdY i w.eta) 2 (volume : Measure (SlabPoint k)) :=
  (((w.eta_cd.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).continuous_fderiv
    one_ne_zero).clm_apply continuous_const).memLp_of_hasCompactSupport
    (HasCompactSupport.comp_left (w.eta_cs.fderiv ℝ)
      (g := fun L : SlabPoint k →L[ℝ] ℝ => L (0, EuclideanSpace.single i 1)) rfl)

lemma eta_slice_memLp {k : ℕ} {E l : ℝ} {O : Set (SlabPoint k)} (t : ℝ) (w : SlabSol k E l O) :
    MemLp (fun y : Euc k => w.eta (t, y)) 2 (volume : Measure (Euc k)) := by
  have hc : Continuous (fun y : Euc k => w.eta (t, y)) :=
    w.eta_cd.continuous.comp (continuous_const.prodMk continuous_id)
  have hcs : HasCompactSupport (fun y : Euc k => w.eta (t, y)) :=
    HasCompactSupport.of_support_subset_isCompact (w.eta_cs.image continuous_snd)
      fun y hy => ⟨(t, y), subset_tsupport w.eta hy, rfl⟩
  exact hc.memLp_of_hasCompactSupport hcs

/-- Ambient `L²(ℝ × ℝ^k)` value of `w = η + u`. -/
def solVal {k : ℕ} {E l : ℝ} {O : Set (SlabPoint k)} (w : SlabSol k E l O) : EndComparison.L2Slab k :=
  (eta_memLp w).toLp w.eta + EndComparison.toL2SlabCLM k l O w.u

/-- Ambient `L²(ℝ × ℝ^k)` weak vertical derivative `∂_t w = ∂_t η + ∂_t u`. -/
def solPdT {k : ℕ} {E l : ℝ} {O : Set (SlabPoint k)} (w : SlabSol k E l O) : EndComparison.L2Slab k :=
  (eta_pdT_memLp w).toLp (pdT w.eta) + weakPdT k l O w.u

/-- Ambient `L²(ℝ × ℝ^k)` weak horizontal derivative `∂_{y_i} w = ∂_{y_i} η + ∂_{y_i} u`. -/
def solPdY {k : ℕ} {E l : ℝ} {O : Set (SlabPoint k)} (i : Fin k) (w : SlabSol k E l O) : EndComparison.L2Slab k :=
  (eta_pdY_memLp i w).toLp (pdY i w.eta) + weakPdY k l O i w.u

/-- Horizontal `L²(ℝ^k)` trace of `w = η + u` at height `t ∈ [0, l]`. -/
def solTraceAt {k : ℕ} {E l : ℝ} (hl : 0 < l) {O : Set (SlabPoint k)}
    (w : SlabSol k E l O) {t : ℝ} (ht0 : 0 ≤ t) (htl : t ≤ l) : L2Plane k :=
  (eta_slice_memLp t w).toLp (fun y => w.eta (t, y)) + SobolevTrace.traceAtCLM hl O ht0 htl w.u

/-- Weak PDE for `w : SlabSol` tested against any `v ∈ H¹₀(G)`. -/
lemma slabSol_weakEq {k : ℕ} {E l : ℝ} {O : Set (SlabPoint k)}
    (w : SlabSol k E l O) (v : H10Space k l O) :
    ⟪weakPdT k l O v, solPdT w⟫ +
      (∑ i : Fin k, ⟪weakPdY k l O i v, solPdY i w⟫) -
      E * ⟪EndComparison.toL2SlabCLM k l O v, solVal w⟫ = 0 := by
  have h1 := energyForm_eq_weakInner (E := E) v w.u
  have h2 := isDirichletCorrection_weakInner w.eta_cd w.eta_cs w.corr v
    (eta_memLp w) (eta_pdT_memLp w) (fun i => eta_pdY_memLp i w)
  simp only [solPdT, solPdY, solVal, inner_add_right, Finset.sum_add_distrib]
  linarith

lemma solTraceAt_mem_sectionAt {k : ℕ} {E l : ℝ} (hl : 0 < l) {O : Set (SlabPoint k)}
    (w : SlabSol k E l O) {t : ℝ} (ht0 : 0 ≤ t) (htl : t ≤ l) :
    solTraceAt hl w ht0 htl ∈ L2SectionSubmodule k (sectionAt O t) := by
  refine (L2SectionSubmodule k (sectionAt O t)).add_mem ?_
    (SobolevTrace.traceAtCLM_mem_sectionAt hl O ht0 htl w.u)
  show ∀ᵐ y ∂volume, y ∉ sectionAt O t →
    ((eta_slice_memLp t w).toLp (fun y => w.eta (t, y)) : Euc k → ℝ) y = 0
  filter_upwards [MemLp.coeFn_toLp (eta_slice_memLp t w)] with y hy hyS
  rw [hy]
  by_contra hne
  exact hyS (w.eta_supp (subset_tsupport w.eta hne))

lemma traceAtCLM_zero {k : ℕ} {l : ℝ} (hl : 0 < l) {O : Set (SlabPoint k)} (u : H10Space k l O) :
    SobolevTrace.traceAtCLM hl O le_rfl hl.le u = 0 := by
  have h := traceAtCLM_norm_le hl le_rfl hl.le u
  rw [Real.sqrt_zero, zero_mul] at h
  exact norm_eq_zero.mp (le_antisymm h (norm_nonneg _))

lemma traceAtCLM_top {k : ℕ} {l : ℝ} (hl : 0 < l) {O : Set (SlabPoint k)} (u : H10Space k l O) :
    SobolevTrace.traceAtCLM hl O hl.le le_rfl u = 0 := by
  induction u using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (SobolevTrace.traceAtCLM hl O hl.le le_rfl).continuous continuous_const
  | ih w =>
    change SobolevTrace.traceAtCLM hl O hl.le le_rfl (toH10 w) = 0
    rw [traceAtCLM_toH10]
    ext1
    filter_upwards [testTraceAt_coeFn l w, Lp.coeFn_zero ℝ 2 (volume : Measure (Euc k))] with y hy h0
    rw [hy, h0]
    by_contra hne
    have hmem : (l, y) ∈ slabInterior l O := w.tsupport_subset (subset_tsupport w.toFun hne)
    exact lt_irrefl l hmem.2.1.2

lemma solTraceAt_zero {k : ℕ} {E l : ℝ} (hl : 0 < l) {O : Set (SlabPoint k)}
    (w : SlabSol k E l O) :
    solTraceAt hl w le_rfl hl.le = (eta_slice_memLp 0 w).toLp (fun y => w.eta (0, y)) := by
  simp [solTraceAt, traceAtCLM_zero]

lemma solTraceAt_top {k : ℕ} {E l : ℝ} (hl : 0 < l) {O : Set (SlabPoint k)}
    (w : SlabSol k E l O) :
    solTraceAt hl w hl.le le_rfl = 0 := by
  simp only [solTraceAt, traceAtCLM_top, add_zero]
  ext1
  filter_upwards [MemLp.coeFn_toLp (eta_slice_memLp l w),
    Lp.coeFn_zero ℝ 2 (volume : Measure (Euc k))] with y hy h0
  rw [hy, h0, w.eta_top y]; rfl

lemma solVal_linearComb {k N : ℕ} {E l : ℝ} {O : Set (SlabPoint k)}
    (c : Fin N → ℝ) (w : Fin N → SlabSol k E l O) :
    solVal (slabSolLinearComb c w) = ∑ i : Fin N, c i • solVal (w i) := by
  simp only [solVal, slabSolLinearComb, map_sum, map_smul, Finset.sum_add_distrib, smul_add]
  congr 1
  ext1
  have hsum : ∀ s : Finset (Fin N),
      ((∑ i ∈ s, c i • (eta_memLp (w i)).toLp (w i).eta : EndComparison.L2Slab k) : SlabPoint k → ℝ) =ᵐ[volume]
      fun p => ∑ i ∈ s, c i * (w i).eta p := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact Lp.coeFn_zero ℝ 2 (volume : Measure (SlabPoint k))
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (c a • (eta_memLp (w a)).toLp (w a).eta) _,
        Lp.coeFn_smul (c a) ((eta_memLp (w a)).toLp (w a).eta),
        MemLp.coeFn_toLp (eta_memLp (w a)), ih] with p h1 h2 h3 h4
      rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3, h4]
  filter_upwards [MemLp.coeFn_toLp (eta_memLp (slabSolLinearComb c w)), hsum Finset.univ] with p h1 h2
  change ((eta_memLp (slabSolLinearComb c w)).toLp (slabSolLinearComb c w).eta : SlabPoint k → ℝ) p = _
  rw [h1, h2]; rfl

lemma solPdT_linearComb {k N : ℕ} {E l : ℝ} {O : Set (SlabPoint k)}
    (c : Fin N → ℝ) (w : Fin N → SlabSol k E l O) :
    solPdT (slabSolLinearComb c w) = ∑ i : Fin N, c i • solPdT (w i) := by
  simp only [solPdT, slabSolLinearComb, map_sum, map_smul, Finset.sum_add_distrib, smul_add]
  congr 1
  ext1
  have hsum : ∀ s : Finset (Fin N),
      ((∑ i ∈ s, c i • (eta_pdT_memLp (w i)).toLp (pdT (w i).eta) : EndComparison.L2Slab k) : SlabPoint k → ℝ) =ᵐ[volume]
      fun p => ∑ i ∈ s, c i * pdT (w i).eta p := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact Lp.coeFn_zero ℝ 2 (volume : Measure (SlabPoint k))
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (c a • (eta_pdT_memLp (w a)).toLp (pdT (w a).eta)) _,
        Lp.coeFn_smul (c a) ((eta_pdT_memLp (w a)).toLp (pdT (w a).eta)),
        MemLp.coeFn_toLp (eta_pdT_memLp (w a)), ih] with p h1 h2 h3 h4
      rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3, h4]
  filter_upwards [MemLp.coeFn_toLp (eta_pdT_memLp (slabSolLinearComb c w)), hsum Finset.univ] with p h1 h2
  change ((eta_pdT_memLp (slabSolLinearComb c w)).toLp (pdT (slabSolLinearComb c w).eta) : SlabPoint k → ℝ) p = _
  rw [h1, h2]
  have hfd : fderiv ℝ (fun q => ∑ i : Fin N, c i * (w i).eta q) p =
      ∑ i : Fin N, c i • fderiv ℝ (w i).eta p := by
    have hdiff : ∀ i : Fin N, DifferentiableAt ℝ (fun q => c i * (w i).eta q) p := fun i =>
      (((w i).eta_cd.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).differentiable
        one_ne_zero p).const_mul (c i)
    have hsum_f : (fun q => ∑ i : Fin N, c i * (w i).eta q) = ∑ i : Fin N, (fun q => c i * (w i).eta q) := by
      ext q; simp
    rw [hsum_f, fderiv_sum (fun i _ => hdiff i)]
    refine Finset.sum_congr rfl fun i _ =>
      fderiv_const_mul (((w i).eta_cd.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).differentiable one_ne_zero p) (c i)
  simp [pdT, slabSolLinearComb, hfd]

lemma solPdY_linearComb {k N : ℕ} {E l : ℝ} {O : Set (SlabPoint k)}
    (j : Fin k) (c : Fin N → ℝ) (w : Fin N → SlabSol k E l O) :
    solPdY j (slabSolLinearComb c w) = ∑ i : Fin N, c i • solPdY j (w i) := by
  simp only [solPdY, slabSolLinearComb, map_sum, map_smul, Finset.sum_add_distrib, smul_add]
  congr 1
  ext1
  have hsum : ∀ s : Finset (Fin N),
      ((∑ i ∈ s, c i • (eta_pdY_memLp j (w i)).toLp (pdY j (w i).eta) : EndComparison.L2Slab k) : SlabPoint k → ℝ) =ᵐ[volume]
      fun p => ∑ i ∈ s, c i * pdY j (w i).eta p := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact Lp.coeFn_zero ℝ 2 (volume : Measure (SlabPoint k))
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (c a • (eta_pdY_memLp j (w a)).toLp (pdY j (w a).eta)) _,
        Lp.coeFn_smul (c a) ((eta_pdY_memLp j (w a)).toLp (pdY j (w a).eta)),
        MemLp.coeFn_toLp (eta_pdY_memLp j (w a)), ih] with p h1 h2 h3 h4
      rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3, h4]
  filter_upwards [MemLp.coeFn_toLp (eta_pdY_memLp j (slabSolLinearComb c w)), hsum Finset.univ] with p h1 h2
  change ((eta_pdY_memLp j (slabSolLinearComb c w)).toLp (pdY j (slabSolLinearComb c w).eta) : SlabPoint k → ℝ) p = _
  rw [h1, h2]
  have hfd : fderiv ℝ (fun q => ∑ i : Fin N, c i * (w i).eta q) p =
      ∑ i : Fin N, c i • fderiv ℝ (w i).eta p := by
    have hdiff : ∀ i : Fin N, DifferentiableAt ℝ (fun q => c i * (w i).eta q) p := fun i =>
      (((w i).eta_cd.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).differentiable
        one_ne_zero p).const_mul (c i)
    have hsum_f : (fun q => ∑ i : Fin N, c i * (w i).eta q) = ∑ i : Fin N, (fun q => c i * (w i).eta q) := by
      ext q; simp
    rw [hsum_f, fderiv_sum (fun i _ => hdiff i)]
    refine Finset.sum_congr rfl fun i _ =>
      fderiv_const_mul (((w i).eta_cd.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).differentiable one_ne_zero p) (c i)
  simp [pdY, slabSolLinearComb, hfd]

lemma solTraceAt_linearComb {k N : ℕ} {E l : ℝ} (hl : 0 < l) {O : Set (SlabPoint k)}
    (c : Fin N → ℝ) (w : Fin N → SlabSol k E l O) {t : ℝ} (ht0 : 0 ≤ t) (htl : t ≤ l) :
    solTraceAt hl (slabSolLinearComb c w) ht0 htl = ∑ i : Fin N, c i • solTraceAt hl (w i) ht0 htl := by
  simp only [solTraceAt, slabSolLinearComb, map_sum, map_smul, Finset.sum_add_distrib, smul_add]
  congr 1
  ext1
  have hsum : ∀ s : Finset (Fin N),
      ((∑ i ∈ s, c i • (eta_slice_memLp t (w i)).toLp (fun y => (w i).eta (t, y)) : L2Plane k) : Euc k → ℝ) =ᵐ[volume]
      fun y => ∑ i ∈ s, c i * (w i).eta (t, y) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact Lp.coeFn_zero ℝ 2 (volume : Measure (Euc k))
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (c a • (eta_slice_memLp t (w a)).toLp _) _,
        Lp.coeFn_smul (c a) ((eta_slice_memLp t (w a)).toLp _),
        MemLp.coeFn_toLp (eta_slice_memLp t (w a)), ih] with y h1 h2 h3 h4
      rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3, h4]
  filter_upwards [MemLp.coeFn_toLp (eta_slice_memLp t (slabSolLinearComb c w)), hsum Finset.univ] with y h1 h2
  change ((eta_slice_memLp t (slabSolLinearComb c w)).toLp (fun y => (slabSolLinearComb c w).eta (t, y)) : Euc k → ℝ) y = _
  rw [h1, h2]; rfl

/-- Smooth-function FTC on horizontal slices: for smooth compactly supported `F, G : ℝ × ℝ^k → ℝ`,
`∫ F(b, y) G(b, y) dy - ∫ F(a, y) G(a, y) dy = ∫_{(a, b) × ℝ^k} (F ∂_t G + ∂_t F G)`. -/
private lemma smooth_slice_inner_sub {k : ℕ} {F G : SlabPoint k → ℝ}
    (hF_cd : ContDiff ℝ (∞ : WithTop ℕ∞) F) (hF_cs : HasCompactSupport F)
    (hG_cd : ContDiff ℝ (∞ : WithTop ℕ∞) G) (hG_cs : HasCompactSupport G)
    {a b : ℝ} (hab : a ≤ b) :
    (∫ y : Euc k, F (b, y) * G (b, y)) - (∫ y : Euc k, F (a, y) * G (a, y)) =
      ∫ p in Set.Ioo a b ×ˢ (Set.univ : Set (Euc k)),
        (F p * pdT G p + pdT F p * G p) := by
  have hF1 := hF_cd.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)
  have hG1 := hG_cd.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)
  have hpdT_F : Continuous (pdT F) := (hF1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hpdT_G : Continuous (pdT G) := (hG1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hcs_pdT_F : HasCompactSupport (pdT F) :=
    HasCompactSupport.comp_left (hF_cs.fderiv ℝ) (g := fun L : SlabPoint k →L[ℝ] ℝ => L (1, 0)) rfl
  have hslice_int : ∀ s : ℝ, Integrable (fun y : Euc k => F (s, y) * G (s, y)) := fun s =>
    ((hF_cd.continuous.comp (continuous_const.prodMk continuous_id)).mul
      (hG_cd.continuous.comp (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (hF_cs.image continuous_snd)
        fun y hy => ⟨(s, y), subset_tsupport F (left_ne_zero_of_mul hy), rfl⟩)
  rw [← integral_sub (hslice_int b) (hslice_int a)]
  have hpt : ∀ y : Euc k, F (b, y) * G (b, y) - F (a, y) * G (a, y) =
      ∫ s in Set.Ioo a b, (F (s, y) * pdT G (s, y) + pdT F (s, y) * G (s, y)) := by
    intro y
    have hderiv : ∀ s : ℝ, HasDerivAt (fun x : ℝ => F (x, y) * G (x, y))
        (pdT F (s, y) * G (s, y) + F (s, y) * pdT G (s, y)) s := fun s => by
      have h1 : HasDerivAt (fun x : ℝ => F (x, y)) (pdT F (s, y)) s :=
        (hF1.differentiable one_ne_zero (s, y)).hasFDerivAt.comp_hasDerivAt s
          ((hasDerivAt_id s).prodMk (hasDerivAt_const s y))
      have h2 : HasDerivAt (fun x : ℝ => G (x, y)) (pdT G (s, y)) s :=
        (hG1.differentiable one_ne_zero (s, y)).hasFDerivAt.comp_hasDerivAt s
          ((hasDerivAt_id s).prodMk (hasDerivAt_const s y))
      exact h1.mul h2
    have hcont : Continuous (fun s : ℝ => pdT F (s, y) * G (s, y) + F (s, y) * pdT G (s, y)) :=
      ((hpdT_F.comp (continuous_id.prodMk continuous_const)).mul
        (hG_cd.continuous.comp (continuous_id.prodMk continuous_const))).add
        ((hF_cd.continuous.comp (continuous_id.prodMk continuous_const)).mul
          (hpdT_G.comp (continuous_id.prodMk continuous_const)))
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv s)
      (hcont.intervalIntegrable a b)
    rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_Ioc_eq_integral_Ioo] at hFTC
    rw [← hFTC]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ => by ring
  simp_rw [hpt]
  have hInt_prod : Integrable (fun p : SlabPoint k => F p * pdT G p + pdT F p * G p) :=
    ((hF_cd.continuous.mul hpdT_G).integrable_of_hasCompactSupport hF_cs.mul_right).add
      ((hpdT_F.mul hG_cd.continuous).integrable_of_hasCompactSupport hcs_pdT_F.mul_right)
  have hInt_ind : Integrable ((Set.Ioo a b ×ˢ (Set.univ : Set (Euc k))).indicator
      (fun p : SlabPoint k => F p * pdT G p + pdT F p * G p)) :=
    hInt_prod.indicator (measurableSet_Ioo.prod MeasurableSet.univ)
  rw [← integral_indicator (measurableSet_Ioo.prod MeasurableSet.univ),
    Measure.volume_eq_prod, MeasureTheory.integral_prod_symm _ hInt_ind]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [← integral_indicator measurableSet_Ioo]
  congr 1; ext s
  by_cases hs : s ∈ Set.Ioo a b <;> simp [hs]

/-- Horizontal trace FTC extended to all `SlabSol` pairs `(w₁, w₂)`. -/
lemma solTraceAt_inner_sub {k : ℕ} {E l : ℝ} (hl : 0 < l) {O : Set (SlabPoint k)}
    (w₁ w₂ : SlabSol k E l O) {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hbl : b ≤ l) :
    ⟪solTraceAt hl w₁ (ha0.trans hab) hbl, solTraceAt hl w₂ (ha0.trans hab) hbl⟫ -
      ⟪solTraceAt hl w₁ ha0 (hab.trans hbl), solTraceAt hl w₂ ha0 (hab.trans hbl)⟫ =
      ∫ p in Set.Ioo a b ×ˢ (Set.univ : Set (Euc k)),
        ((solVal w₁ : SlabPoint k → ℝ) p * (solPdT w₂ : SlabPoint k → ℝ) p +
          (solPdT w₁ : SlabPoint k → ℝ) p * (solVal w₂ : SlabPoint k → ℝ) p) := by
  let S : Set (SlabPoint k) := Set.Ioo a b ×ˢ (Set.univ : Set (Euc k))
  have hS : MeasurableSet S := measurableSet_Ioo.prod MeasurableSet.univ
  have hRHS_eq : ∀ (f₁ g₁ f₂ g₂ : EndComparison.L2Slab k),
      ∫ p in S, ((f₁ : SlabPoint k → ℝ) p * (g₂ : SlabPoint k → ℝ) p +
          (g₁ : SlabPoint k → ℝ) p * (f₂ : SlabPoint k → ℝ) p) =
        ⟪restrL2Slab S hS f₁, g₂⟫ + ⟪restrL2Slab S hS g₁, f₂⟫ := by
    intro f₁ g₁ f₂ g₂
    rw [inner_restrL2Slab, inner_restrL2Slab,
      integral_add (integrable_L2_mul f₁ g₂).integrableOn (integrable_L2_mul g₁ f₂).integrableOn]
  have hgen : ∀ (u₁ u₂ : H10Space k l O),
      ⟪(eta_slice_memLp b w₁).toLp (fun y => w₁.eta (b, y)) + SobolevTrace.traceAtCLM hl O (ha0.trans hab) hbl u₁,
        (eta_slice_memLp b w₂).toLp (fun y => w₂.eta (b, y)) + SobolevTrace.traceAtCLM hl O (ha0.trans hab) hbl u₂⟫ -
      ⟪(eta_slice_memLp a w₁).toLp (fun y => w₁.eta (a, y)) + SobolevTrace.traceAtCLM hl O ha0 (hab.trans hbl) u₁,
        (eta_slice_memLp a w₂).toLp (fun y => w₂.eta (a, y)) + SobolevTrace.traceAtCLM hl O ha0 (hab.trans hbl) u₂⟫ =
      ⟪restrL2Slab S hS ((eta_memLp w₁).toLp w₁.eta + EndComparison.toL2SlabCLM k l O u₁),
        (eta_pdT_memLp w₂).toLp (pdT w₂.eta) + weakPdT k l O u₂⟫ +
      ⟪restrL2Slab S hS ((eta_pdT_memLp w₁).toLp (pdT w₁.eta) + weakPdT k l O u₁),
        (eta_memLp w₂).toLp w₂.eta + EndComparison.toL2SlabCLM k l O u₂⟫ := by
    intro u₁ u₂
    induction u₁, u₂ using UniformSpace.Completion.induction_on₂ with
    | hp =>
      have hcL : Continuous (fun q : H10Space k l O × H10Space k l O =>
          ⟪(eta_slice_memLp b w₁).toLp (fun y => w₁.eta (b, y)) + SobolevTrace.traceAtCLM hl O (ha0.trans hab) hbl q.1,
            (eta_slice_memLp b w₂).toLp (fun y => w₂.eta (b, y)) + SobolevTrace.traceAtCLM hl O (ha0.trans hab) hbl q.2⟫ -
          ⟪(eta_slice_memLp a w₁).toLp (fun y => w₁.eta (a, y)) + SobolevTrace.traceAtCLM hl O ha0 (hab.trans hbl) q.1,
            (eta_slice_memLp a w₂).toLp (fun y => w₂.eta (a, y)) + SobolevTrace.traceAtCLM hl O ha0 (hab.trans hbl) q.2⟫) :=
        ((continuous_const.add ((SobolevTrace.traceAtCLM hl O (ha0.trans hab) hbl).continuous.comp continuous_fst)).inner
          (continuous_const.add ((SobolevTrace.traceAtCLM hl O (ha0.trans hab) hbl).continuous.comp continuous_snd))).sub
        ((continuous_const.add ((SobolevTrace.traceAtCLM hl O ha0 (hab.trans hbl)).continuous.comp continuous_fst)).inner
          (continuous_const.add ((SobolevTrace.traceAtCLM hl O ha0 (hab.trans hbl)).continuous.comp continuous_snd)))
      have hcR : Continuous (fun q : H10Space k l O × H10Space k l O =>
          ⟪restrL2Slab S hS ((eta_memLp w₁).toLp w₁.eta + EndComparison.toL2SlabCLM k l O q.1),
            (eta_pdT_memLp w₂).toLp (pdT w₂.eta) + weakPdT k l O q.2⟫ +
          ⟪restrL2Slab S hS ((eta_pdT_memLp w₁).toLp (pdT w₁.eta) + weakPdT k l O q.1),
            (eta_memLp w₂).toLp w₂.eta + EndComparison.toL2SlabCLM k l O q.2⟫) :=
        (((restrL2Slab S hS).continuous.comp (continuous_const.add ((EndComparison.toL2SlabCLM k l O).continuous.comp continuous_fst))).inner
          (continuous_const.add ((weakPdT k l O).continuous.comp continuous_snd))).add
        (((restrL2Slab S hS).continuous.comp (continuous_const.add ((weakPdT k l O).continuous.comp continuous_fst))).inner
          (continuous_const.add ((EndComparison.toL2SlabCLM k l O).continuous.comp continuous_snd)))
      exact isClosed_eq hcL hcR
    | ih v₁ v₂ =>
      change ⟪(eta_slice_memLp b w₁).toLp (fun y => w₁.eta (b, y)) + SobolevTrace.traceAtCLM hl O (ha0.trans hab) hbl (toH10 v₁),
          (eta_slice_memLp b w₂).toLp (fun y => w₂.eta (b, y)) + SobolevTrace.traceAtCLM hl O (ha0.trans hab) hbl (toH10 v₂)⟫ -
        ⟪(eta_slice_memLp a w₁).toLp (fun y => w₁.eta (a, y)) + SobolevTrace.traceAtCLM hl O ha0 (hab.trans hbl) (toH10 v₁),
          (eta_slice_memLp a w₂).toLp (fun y => w₂.eta (a, y)) + SobolevTrace.traceAtCLM hl O ha0 (hab.trans hbl) (toH10 v₂)⟫ =
        ⟪restrL2Slab S hS ((eta_memLp w₁).toLp w₁.eta + EndComparison.toL2SlabCLM k l O (toH10 v₁)),
          (eta_pdT_memLp w₂).toLp (pdT w₂.eta) + weakPdT k l O (toH10 v₂)⟫ +
        ⟪restrL2Slab S hS ((eta_pdT_memLp w₁).toLp (pdT w₁.eta) + weakPdT k l O (toH10 v₁)),
          (eta_memLp w₂).toLp w₂.eta + EndComparison.toL2SlabCLM k l O (toH10 v₂)⟫
      rw [← hRHS_eq]
      let F : SlabPoint k → ℝ := fun p => w₁.eta p + v₁.toFun p
      let G : SlabPoint k → ℝ := fun p => w₂.eta p + v₂.toFun p
      have hF_cd : ContDiff ℝ (∞ : WithTop ℕ∞) F := w₁.eta_cd.add v₁.contDiff
      have hG_cd : ContDiff ℝ (∞ : WithTop ℕ∞) G := w₂.eta_cd.add v₂.contDiff
      have hF_cs : HasCompactSupport F := w₁.eta_cs.add v₁.hasCompactSupport
      have hG_cs : HasCompactSupport G := w₂.eta_cs.add v₂.hasCompactSupport
      have hLHS_s : ∀ (s : ℝ) (hs0 : 0 ≤ s) (hsl : s ≤ l),
          ⟪(eta_slice_memLp s w₁).toLp (fun y => w₁.eta (s, y)) + SobolevTrace.traceAtCLM hl O hs0 hsl (toH10 v₁),
            (eta_slice_memLp s w₂).toLp (fun y => w₂.eta (s, y)) + SobolevTrace.traceAtCLM hl O hs0 hsl (toH10 v₂)⟫ =
          ∫ y : Euc k, F (s, y) * G (s, y) := by
        intro s hs0 hsl
        rw [traceAtCLM_toH10, traceAtCLM_toH10, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add ((eta_slice_memLp s w₁).toLp _) (SobolevTrace.testTraceAt s v₁),
          Lp.coeFn_add ((eta_slice_memLp s w₂).toLp _) (SobolevTrace.testTraceAt s v₂),
          MemLp.coeFn_toLp (eta_slice_memLp s w₁), MemLp.coeFn_toLp (eta_slice_memLp s w₂),
          testTraceAt_coeFn s v₁, testTraceAt_coeFn s v₂] with y ha1 ha2 he1 he2 hv1 hv2
        simp only [RCLike.inner_apply, conj_trivial]
        rw [ha1, ha2, Pi.add_apply, Pi.add_apply, he1, he2, hv1, hv2, mul_comm]
      rw [hLHS_s b (ha0.trans hab) hbl, hLHS_s a ha0 (hab.trans hbl),
        smooth_slice_inner_sub hF_cd hF_cs hG_cd hG_cs hab]
      refine setIntegral_congr_ae hS ?_
      filter_upwards [Lp.coeFn_add ((eta_memLp w₁).toLp w₁.eta) (EndComparison.toL2SlabCLM k l O (toH10 v₁)),
        Lp.coeFn_add ((eta_memLp w₂).toLp w₂.eta) (EndComparison.toL2SlabCLM k l O (toH10 v₂)),
        Lp.coeFn_add ((eta_pdT_memLp w₁).toLp (pdT w₁.eta)) (weakPdT k l O (toH10 v₁)),
        Lp.coeFn_add ((eta_pdT_memLp w₂).toLp (pdT w₂.eta)) (weakPdT k l O (toH10 v₂)),
        MemLp.coeFn_toLp (eta_memLp w₁), MemLp.coeFn_toLp (eta_memLp w₂),
        MemLp.coeFn_toLp (eta_pdT_memLp w₁), MemLp.coeFn_toLp (eta_pdT_memLp w₂),
        EndComparison.toL2SlabCLM_toH10 v₁, EndComparison.toL2SlabCLM_toH10 v₂,
        weakPdT_toH10 v₁, weakPdT_toH10 v₂]
        with p ha1 ha2 ht1 ht2 he1 he2 het1 het2 hv1 hv2 hvt1 hvt2 _
      rw [ha1, ha2, ht1, ht2, Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply,
        he1, he2, het1, het2, hv1, hv2, hvt1, hvt2]
      have hpdT_F : pdT F p = pdT w₁.eta p + pdT v₁.toFun p := by
        have h1 := (w₁.eta_cd.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).differentiable one_ne_zero p
        have h2 := (v₁.contDiff.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).differentiable one_ne_zero p
        change fderiv ℝ (fun q => w₁.eta q + v₁.toFun q) p (1, 0) = _
        rw [fderiv_fun_add h1 h2]; rfl
      have hpdT_G : pdT G p = pdT w₂.eta p + pdT v₂.toFun p := by
        have h1 := (w₂.eta_cd.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).differentiable one_ne_zero p
        have h2 := (v₂.contDiff.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).differentiable one_ne_zero p
        change fderiv ℝ (fun q => w₂.eta q + v₂.toFun q) p (1, 0) = _
        rw [fderiv_fun_add h1 h2]; rfl
      rw [hpdT_F, hpdT_G]
  rw [hRHS_eq]
  exact hgen w₁.u w₂.u

/-- Quantitative horizontal trace increment bound:
`‖w(b) - w(a)‖_{L²(ℝ^k)}² ≤ (b - a) ∫_{(a, b) × ℝ^k} (∂_t w)²`. -/
lemma solTraceAt_norm_sub_sq_le {k : ℕ} {E l : ℝ} (hl : 0 < l) {O : Set (SlabPoint k)}
    (w : SlabSol k E l O) {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hbl : b ≤ l) :
    ‖solTraceAt hl w (ha0.trans hab) hbl - solTraceAt hl w ha0 (hab.trans hbl)‖ ^ 2 ≤
      (b - a) * ∫ p in Set.Ioo a b ×ˢ (Set.univ : Set (Euc k)),
        ((solPdT w : SlabPoint k → ℝ) p) ^ 2 := by
  let S : Set (SlabPoint k) := Set.Ioo a b ×ˢ (Set.univ : Set (Euc k))
  have hS : MeasurableSet S := measurableSet_Ioo.prod MeasurableSet.univ
  have hnorm_S : ∀ f : EndComparison.L2Slab k,
      ‖restrL2Slab S hS f‖ ^ 2 = ∫ p in S, ((f : SlabPoint k → ℝ) p) ^ 2 := fun f => by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_indicator hS]
    refine integral_congr_ae ?_
    filter_upwards [restrL2Slab_coeFn S hS f] with p hp
    simp only [RCLike.inner_apply, conj_trivial]
    rw [hp]
    by_cases hmem : p ∈ S
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, sq]
    · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem, mul_zero]
  rw [← hnorm_S (solPdT w)]
  have hgen : ∀ u : H10Space k l O,
      ‖((eta_slice_memLp b w).toLp (fun y => w.eta (b, y)) + SobolevTrace.traceAtCLM hl O (ha0.trans hab) hbl u) -
        ((eta_slice_memLp a w).toLp (fun y => w.eta (a, y)) + SobolevTrace.traceAtCLM hl O ha0 (hab.trans hbl) u)‖ ^ 2 ≤
      (b - a) * ‖restrL2Slab S hS ((eta_pdT_memLp w).toLp (pdT w.eta) + weakPdT k l O u)‖ ^ 2 := by
    intro u
    induction u using UniformSpace.Completion.induction_on with
    | hp =>
      refine isClosed_le ?_ ?_
      · exact (((continuous_const.add (SobolevTrace.traceAtCLM hl O (ha0.trans hab) hbl).continuous).sub
          (continuous_const.add (SobolevTrace.traceAtCLM hl O ha0 (hab.trans hbl)).continuous)).norm).pow 2
      · exact continuous_const.mul
          (((restrL2Slab S hS).continuous.comp (continuous_const.add (weakPdT k l O).continuous)).norm.pow 2)
    | ih v =>
      let F : SlabPoint k → ℝ := fun p => w.eta p + v.toFun p
      have hF_cd : ContDiff ℝ (∞ : WithTop ℕ∞) F := w.eta_cd.add v.contDiff
      have hF1 := hF_cd.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)
      have hF_cs : HasCompactSupport F := w.eta_cs.add v.hasCompactSupport
      have hpdT_F : Continuous (pdT F) := (hF1.continuous_fderiv one_ne_zero).clm_apply continuous_const
      have hcs_pdT_F : HasCompactSupport (pdT F) :=
        HasCompactSupport.comp_left (hF_cs.fderiv ℝ) (g := fun L : SlabPoint k →L[ℝ] ℝ => L (1, 0)) rfl
      have hLHS_eq : ‖((eta_slice_memLp b w).toLp (fun y => w.eta (b, y)) + SobolevTrace.traceAtCLM hl O (ha0.trans hab) hbl (toH10 v)) -
          ((eta_slice_memLp a w).toLp (fun y => w.eta (a, y)) + SobolevTrace.traceAtCLM hl O ha0 (hab.trans hbl) (toH10 v))‖ ^ 2 =
          ∫ y : Euc k, (F (b, y) - F (a, y)) ^ 2 := by
        rw [traceAtCLM_toH10, traceAtCLM_toH10, ← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub ((eta_slice_memLp b w).toLp _ + SobolevTrace.testTraceAt b v)
            ((eta_slice_memLp a w).toLp _ + SobolevTrace.testTraceAt a v),
          Lp.coeFn_add ((eta_slice_memLp b w).toLp _) (SobolevTrace.testTraceAt b v),
          Lp.coeFn_add ((eta_slice_memLp a w).toLp _) (SobolevTrace.testTraceAt a v),
          MemLp.coeFn_toLp (eta_slice_memLp b w), MemLp.coeFn_toLp (eta_slice_memLp a w),
          testTraceAt_coeFn b v, testTraceAt_coeFn a v] with y hs hb ha heb hea hv1 hv2
        simp only [RCLike.inner_apply, conj_trivial]
        rw [hs, Pi.sub_apply, hb, ha, Pi.add_apply, Pi.add_apply, heb, hea, hv1, hv2, sq]
      have hRHS_eq : ‖restrL2Slab S hS ((eta_pdT_memLp w).toLp (pdT w.eta) + weakPdT k l O (toH10 v))‖ ^ 2 =
          ∫ p in S, (pdT F p) ^ 2 := by
        rw [hnorm_S]
        refine setIntegral_congr_ae hS ?_
        filter_upwards [Lp.coeFn_add ((eta_pdT_memLp w).toLp (pdT w.eta)) (weakPdT k l O (toH10 v)),
          MemLp.coeFn_toLp (eta_pdT_memLp w), weakPdT_toH10 v] with p hadd he hv _
        rw [hadd, Pi.add_apply, he, hv]
        have hpdT : pdT F p = pdT w.eta p + pdT v.toFun p := by
          have h1 := (w.eta_cd.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).differentiable one_ne_zero p
          have h2 := (v.contDiff.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).differentiable one_ne_zero p
          change fderiv ℝ (fun q => w.eta q + v.toFun q) p (1, 0) = _
          rw [fderiv_fun_add h1 h2]; rfl
        rw [hpdT]
      change ‖((eta_slice_memLp b w).toLp (fun y => w.eta (b, y)) + SobolevTrace.traceAtCLM hl O (ha0.trans hab) hbl (toH10 v)) -
          ((eta_slice_memLp a w).toLp (fun y => w.eta (a, y)) + SobolevTrace.traceAtCLM hl O ha0 (hab.trans hbl) (toH10 v))‖ ^ 2 ≤
        (b - a) * ‖restrL2Slab S hS ((eta_pdT_memLp w).toLp (pdT w.eta) + weakPdT k l O (toH10 v))‖ ^ 2
      rw [hLHS_eq, hRHS_eq]
      have hpt : ∀ y : Euc k, (F (b, y) - F (a, y)) ^ 2 ≤
          (b - a) * ∫ s in Set.Ioo a b, (pdT F (s, y)) ^ 2 := by
        intro y
        have hdu : ∀ s, HasDerivAt (fun x : ℝ => F (x, y)) (pdT F (s, y)) s := fun s => by
          have hline : HasDerivAt (fun x : ℝ => (x, y)) ((1 : ℝ), (0 : Euc k)) s :=
            (hasDerivAt_id s).prodMk (hasDerivAt_const s y)
          exact (hF1.differentiable one_ne_zero (s, y)).hasFDerivAt.comp_hasDerivAt s hline
        have hcont_y : Continuous (fun s => pdT F (s, y)) :=
          hpdT_F.comp (continuous_id.prodMk continuous_const)
        have hFTC : ∫ s in a..b, pdT F (s, y) = F (b, y) - F (a, y) :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hdu s) (hcont_y.intervalIntegrable a b)
        rw [← hFTC, ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
        by_cases heq : a = b
        · subst heq; simp
        · have hpos : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne hab heq)
          set m := (∫ s in a..b, pdT F (s, y)) / (b - a)
          have hnn : 0 ≤ ∫ s in a..b, (pdT F (s, y) - m) ^ 2 :=
            intervalIntegral.integral_nonneg hab fun _ _ => sq_nonneg _
          have hexp : ∫ s in a..b, (pdT F (s, y) - m) ^ 2 =
              (∫ s in a..b, (pdT F (s, y)) ^ 2) - 2 * m * (∫ s in a..b, pdT F (s, y)) + m ^ 2 * (b - a) := by
            have hi1 : IntervalIntegrable (fun s => (pdT F (s, y)) ^ 2) volume a b :=
              (hcont_y.pow 2).intervalIntegrable a b
            have hi2 : IntervalIntegrable (fun s => 2 * m * pdT F (s, y)) volume a b :=
              (continuous_const.mul hcont_y).intervalIntegrable a b
            have hi3 : IntervalIntegrable (fun _ : ℝ => m ^ 2) volume a b :=
              continuous_const.intervalIntegrable a b
            have hrew : (fun s => (pdT F (s, y) - m) ^ 2) =
                fun s => (pdT F (s, y)) ^ 2 - 2 * m * pdT F (s, y) + m ^ 2 := by ext s; ring
            rw [hrew, intervalIntegral.integral_add (hi1.sub hi2) hi3,
              intervalIntegral.integral_sub hi1 hi2,
              intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
              smul_eq_mul, mul_comm (b - a) (m ^ 2)]
          have hsimp : -2 * m * (∫ s in a..b, pdT F (s, y)) + m ^ 2 * (b - a) =
              -((∫ s in a..b, pdT F (s, y)) ^ 2 / (b - a)) := by
            dsimp [m]; field_simp [hpos.ne']; ring
          have hsub : 0 ≤ (∫ s in a..b, (pdT F (s, y)) ^ 2) - (∫ s in a..b, pdT F (s, y)) ^ 2 / (b - a) := by
            linarith
          have hmul := mul_le_mul_of_nonneg_left (sub_nonneg.mp hsub) hpos.le
          simpa [mul_div_cancel₀ _ hpos.ne'] using hmul
      have hInt_L : Integrable (fun y : Euc k => (F (b, y) - F (a, y)) ^ 2) :=
        (((hF_cd.continuous.comp (continuous_const.prodMk continuous_id)).sub
          (hF_cd.continuous.comp (continuous_const.prodMk continuous_id))).pow 2).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact (hF_cs.image continuous_snd) fun y hy => by
            rw [Function.mem_support] at hy
            by_cases hb' : F (b, y) ≠ 0
            · exact ⟨(b, y), subset_tsupport F hb', rfl⟩
            · push Not at hb'
              have ha' : F (a, y) ≠ 0 := fun h => hy (by simp [hb', h])
              exact ⟨(a, y), subset_tsupport F ha', rfl⟩)
      have hInt_R_prod : Integrable (S.indicator (fun p : SlabPoint k => (pdT F p) ^ 2)) :=
        ((hpdT_F.pow 2).integrable_of_hasCompactSupport (by simpa [sq] using hcs_pdT_F.mul_right)).indicator hS
      have hInt_R : Integrable (fun y : Euc k => ∫ s in Set.Ioo a b, (pdT F (s, y)) ^ 2) := by
        have h1 := hInt_R_prod.integral_prod_right
        refine h1.congr (Eventually.of_forall fun y => ?_)
        dsimp only
        rw [← integral_indicator measurableSet_Ioo]
        congr 1; ext s
        by_cases hs : s ∈ Set.Ioo a b <;> simp [S, hs]
      calc ∫ y : Euc k, (F (b, y) - F (a, y)) ^ 2
          ≤ ∫ y : Euc k, (b - a) * ∫ s in Set.Ioo a b, (pdT F (s, y)) ^ 2 :=
            integral_mono hInt_L (hInt_R.const_mul (b - a)) hpt
        _ = (b - a) * ∫ y : Euc k, ∫ s in Set.Ioo a b, (pdT F (s, y)) ^ 2 := integral_const_mul _ _
        _ = (b - a) * ∫ p in S, (pdT F p) ^ 2 := by
            congr 1
            rw [← integral_indicator hS, Measure.volume_eq_prod, MeasureTheory.integral_prod_symm _ hInt_R_prod]
            refine integral_congr_ae (Eventually.of_forall fun y => ?_)
            dsimp only
            rw [← integral_indicator measurableSet_Ioo]
            congr 1; ext s
            by_cases hs : s ∈ Set.Ioo a b <;> simp [S, hs]
  exact hgen w.u

/-- Remaining energy form `Q(t; w₁, w₂) = ∫_{(t, l) × ℝ^k} (∇w₁ · ∇w₂ - E w₁ w₂)`. -/
def remEnergy {k : ℕ} (E l t : ℝ) {O : Set (SlabPoint k)} (w₁ w₂ : SlabSol k E l O) : ℝ :=
  ∫ p in Set.Ioo t l ×ˢ (Set.univ : Set (Euc k)),
    ((solPdT w₁ : SlabPoint k → ℝ) p * (solPdT w₂ : SlabPoint k → ℝ) p +
      (∑ i : Fin k, (solPdY i w₁ : SlabPoint k → ℝ) p * (solPdY i w₂ : SlabPoint k → ℝ) p) -
      E * ((solVal w₁ : SlabPoint k → ℝ) p * (solVal w₂ : SlabPoint k → ℝ) p))

lemma remEnergy_symm {k : ℕ} (E l t : ℝ) {O : Set (SlabPoint k)} (w₁ w₂ : SlabSol k E l O) :
    remEnergy E l t w₁ w₂ = remEnergy E l t w₂ w₁ := by
  unfold remEnergy
  refine setIntegral_congr_fun (measurableSet_Ioo.prod MeasurableSet.univ) fun p _ => ?_
  have h1 : (solPdT w₁ : SlabPoint k → ℝ) p * (solPdT w₂ : SlabPoint k → ℝ) p =
      (solPdT w₂ : SlabPoint k → ℝ) p * (solPdT w₁ : SlabPoint k → ℝ) p := mul_comm _ _
  have h2 : ∑ i : Fin k, (solPdY i w₁ : SlabPoint k → ℝ) p * (solPdY i w₂ : SlabPoint k → ℝ) p =
      ∑ i : Fin k, (solPdY i w₂ : SlabPoint k → ℝ) p * (solPdY i w₁ : SlabPoint k → ℝ) p :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have h3 : (solVal w₁ : SlabPoint k → ℝ) p * (solVal w₂ : SlabPoint k → ℝ) p =
      (solVal w₂ : SlabPoint k → ℝ) p * (solVal w₁ : SlabPoint k → ℝ) p := mul_comm _ _
  rw [h1, h2, h3]

lemma integrable_remEnergy_density {k : ℕ} {E l : ℝ} {O : Set (SlabPoint k)}
    (w₁ w₂ : SlabSol k E l O) :
    Integrable (fun p : SlabPoint k =>
      (solPdT w₁ : SlabPoint k → ℝ) p * (solPdT w₂ : SlabPoint k → ℝ) p +
        (∑ i : Fin k, (solPdY i w₁ : SlabPoint k → ℝ) p * (solPdY i w₂ : SlabPoint k → ℝ) p) -
        E * ((solVal w₁ : SlabPoint k → ℝ) p * (solVal w₂ : SlabPoint k → ℝ) p)) := by
  have h1 := integrable_L2_mul (solPdT w₁) (solPdT w₂)
  have h2 := integrable_finset_sum_v Finset.univ fun i _ => integrable_L2_mul (solPdY i w₁) (solPdY i w₂)
  have h3 := (integrable_L2_mul (solVal w₁) (solVal w₂)).const_mul E
  exact (h1.add h2).sub h3

/-- Continuity of `t ↦ remEnergy E l t w₁ w₂` on `ℝ` (by dominated convergence). -/
lemma continuous_remEnergy {k : ℕ} {E l : ℝ} {O : Set (SlabPoint k)}
    (w₁ w₂ : SlabSol k E l O) :
    Continuous (fun t : ℝ => remEnergy E l t w₁ w₂) := by
  let q : SlabPoint k → ℝ := fun p =>
    (solPdT w₁ : SlabPoint k → ℝ) p * (solPdT w₂ : SlabPoint k → ℝ) p +
      (∑ i : Fin k, (solPdY i w₁ : SlabPoint k → ℝ) p * (solPdY i w₂ : SlabPoint k → ℝ) p) -
      E * ((solVal w₁ : SlabPoint k → ℝ) p * (solVal w₂ : SlabPoint k → ℝ) p)
  have hq_int : Integrable q := integrable_remEnergy_density w₁ w₂
  have hrew : (fun t : ℝ => remEnergy E l t w₁ w₂) =
      fun t => ∫ p : SlabPoint k, (Set.Ioo t l ×ˢ (Set.univ : Set (Euc k))).indicator q p := by
    ext t; exact (integral_indicator (measurableSet_Ioo.prod MeasurableSet.univ)).symm
  rw [hrew]
  refine continuous_iff_continuousAt.mpr fun t₀ => ?_
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun p : SlabPoint k => ‖q p‖) ?_ ?_ hq_int.norm ?_
  · exact Eventually.of_forall fun t =>
      hq_int.aestronglyMeasurable.indicator (measurableSet_Ioo.prod MeasurableSet.univ)
  · exact Eventually.of_forall fun t => Eventually.of_forall fun p => by
      by_cases hp : p ∈ Set.Ioo t l ×ˢ (Set.univ : Set (Euc k))
      · simp [hp]
      · simp [hp, norm_nonneg]
  · have hnull : volume ({p : SlabPoint k | p.1 = t₀}) = 0 := by
      have heq : {p : SlabPoint k | p.1 = t₀} = ({t₀} : Set ℝ) ×ˢ (Set.univ : Set (Euc k)) := by
        ext ⟨x, y⟩; simp
      rw [heq, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
    have hae : ∀ᵐ p : SlabPoint k ∂volume, p.1 ≠ t₀ := by rw [ae_iff]; simpa using hnull
    filter_upwards [hae] with p hp
    rcases lt_or_gt_of_ne hp with hlt | hgt
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioi_mem_nhds hlt] with t (ht : p.1 < t)
      have h1 : p ∉ Set.Ioo t l ×ˢ (Set.univ : Set (Euc k)) := fun h => not_lt_of_ge h.1.1.le ht
      have h2 : p ∉ Set.Ioo t₀ l ×ˢ (Set.univ : Set (Euc k)) := fun h => not_lt_of_ge h.1.1.le hlt
      simp [h1, h2]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Iio_mem_nhds hgt] with t (ht : t < p.1)
      by_cases hpl : p.1 < l
      · have h1 : p ∈ Set.Ioo t l ×ˢ (Set.univ : Set (Euc k)) := ⟨⟨ht, hpl⟩, trivial⟩
        have h2 : p ∈ Set.Ioo t₀ l ×ˢ (Set.univ : Set (Euc k)) := ⟨⟨hgt, hpl⟩, trivial⟩
        simp [h1, h2]
      · have h1 : p ∉ Set.Ioo t l ×ˢ (Set.univ : Set (Euc k)) := fun h => hpl h.1.2
        have h2 : p ∉ Set.Ioo t₀ l ×ˢ (Set.univ : Set (Euc k)) := fun h => hpl h.1.2
        simp [h1, h2]

/-- Helper: multiply a `SlabTestFn` by a smooth vertical function `χ : ℝ → ℝ`. -/
def mulHeightTestFn {k : ℕ} {l : ℝ} {O : Set (SlabPoint k)}
    (χ : ℝ → ℝ) (hχ_cd : ContDiff ℝ (∞ : WithTop ℕ∞) χ)
    (v : SlabTestFn k (slabInterior l O)) : SlabTestFn k (slabInterior l O) :=
  ⟨fun p => χ p.1 * v.toFun p,
    (hχ_cd.comp contDiff_fst).mul v.contDiff,
    v.hasCompactSupport.mul_left,
    (tsupport_mul_subset_right (f := fun q : SlabPoint k => χ q.1) (g := v.toFun)).trans v.tsupport_subset⟩

/-- Multiplication by a smooth vertical function `χ : ℝ → ℝ` defines a bounded linear operator
`H¹₀(G) →L[ℝ] H¹₀(G)`. -/
def mulHeightH10 {k : ℕ} {l : ℝ} (_hl : 0 < l) (O : Set (SlabPoint k))
    (χ : ℝ → ℝ) (hχ_cd : ContDiff ℝ (∞ : WithTop ℕ∞) χ) :
    H10Space k l O →L[ℝ] H10Space k l O :=
  let hχ1 : ContDiff ℝ (1 : WithTop ℕ∞) χ :=
    hχ_cd.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)
  let M0 : ℝ := sSup ((fun t => |χ t|) '' Set.Icc 0 l)
  let M1 : ℝ := sSup ((fun t => |deriv χ t|) '' Set.Icc 0 l)
  let C : ℝ := Real.sqrt (2 * max M0 0 ^ 2 + 2 * max M1 0 ^ 2 + 1)
  have hM0_bd : ∀ t ∈ Set.Icc (0 : ℝ) l, |χ t| ≤ max M0 0 := fun t ht =>
    (le_csSup (isCompact_Icc.image hχ_cd.continuous.abs).bddAbove ⟨t, ht, rfl⟩).trans (le_max_left _ _)
  have hM1_bd : ∀ t ∈ Set.Icc (0 : ℝ) l, |deriv χ t| ≤ max M1 0 := fun t ht =>
    (le_csSup (isCompact_Icc.image (hχ1.continuous_deriv le_rfl).abs).bddAbove ⟨t, ht, rfl⟩).trans (le_max_left _ _)
  let onTest : SlabTestFn k (slabInterior l O) →L[ℝ] H10Space k l O :=
    LinearMap.mkContinuous
      { toFun := fun v => toH10 (mulHeightTestFn χ hχ_cd v)
        map_add' := fun u v => by
          have heq : mulHeightTestFn χ hχ_cd (u + v) =
              mulHeightTestFn χ hχ_cd u + mulHeightTestFn χ hχ_cd v := by
            ext p; simp [mulHeightTestFn, mul_add]
          rw [heq]; exact UniformSpace.Completion.coe_add _ _
        map_smul' := fun c u => by
          have heq : mulHeightTestFn χ hχ_cd (c • u) = c • mulHeightTestFn χ hχ_cd u := by
            ext p; simp [mulHeightTestFn, mul_left_comm]
          rw [heq]; exact UniformSpace.Completion.coe_smul c _ }
      C
      (fun v => by
        set w := mulHeightTestFn χ hχ_cd v
        change ‖(w : H10Space k l O)‖ ≤ C * ‖v‖
        rw [UniformSpace.Completion.norm_coe]
        have hsq : ‖w‖ ^ 2 ≤ C ^ 2 * ‖v‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
          change h1Inner w.toFun w.toFun ≤ C ^ 2 * h1Inner v.toFun v.toFun
          simp only [h1Inner]
          rw [← integral_const_mul]
          refine integral_mono (test_h1_integrable w) ((test_h1_integrable v).const_mul (C ^ 2)) fun p => ?_
          by_cases hp : p ∈ tsupport v.toFun
          · have htIcc : p.1 ∈ Set.Icc (0 : ℝ) l := Set.Ioo_subset_Icc_self (v.tsupport_subset hp).2.1
            have h0 := hM0_bd p.1 htIcc
            have h1 := hM1_bd p.1 htIcc
            have hpdT_w : pdT w.toFun p = deriv χ p.1 * v.toFun p + χ p.1 * pdT v.toFun p := by
              have hdχ : HasFDerivAt (fun q : SlabPoint k => χ q.1)
                  ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv χ p.1)).comp
                    (ContinuousLinearMap.fst ℝ ℝ (Euc k))) p :=
                ((hχ1.differentiable one_ne_zero p.1).hasDerivAt).hasFDerivAt.comp p
                  (ContinuousLinearMap.fst ℝ ℝ (Euc k)).hasFDerivAt
              have hdv : DifferentiableAt ℝ v.toFun p :=
                (v.contDiff.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).differentiable one_ne_zero p
              have hfm := fderiv_fun_mul hdχ.differentiableAt hdv
              change fderiv ℝ (fun q => χ q.1 * v.toFun q) p (1, 0) = _
              rw [hfm, hdχ.fderiv]; simp [pdT]; ring
            have hpdY_w : ∀ i : Fin k, pdY i w.toFun p = χ p.1 * pdY i v.toFun p := fun i => by
              have hdχ : HasFDerivAt (fun q : SlabPoint k => χ q.1)
                  ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv χ p.1)).comp
                    (ContinuousLinearMap.fst ℝ ℝ (Euc k))) p :=
                ((hχ1.differentiable one_ne_zero p.1).hasDerivAt).hasFDerivAt.comp p
                  (ContinuousLinearMap.fst ℝ ℝ (Euc k)).hasFDerivAt
              have hdv : DifferentiableAt ℝ v.toFun p :=
                (v.contDiff.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).differentiable one_ne_zero p
              have hfm := fderiv_fun_mul hdχ.differentiableAt hdv
              change fderiv ℝ (fun q => χ q.1 * v.toFun q) p (0, EuclideanSpace.single i 1) = _
              rw [hfm, hdχ.fderiv]; simp [pdY]
            have hC2 : C ^ 2 = 2 * max M0 0 ^ 2 + 2 * max M1 0 ^ 2 + 1 := Real.sq_sqrt (by positivity)
            have hχ2 : (χ p.1) ^ 2 ≤ max M0 0 ^ 2 := by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h0 2
            have hχ'2 : (deriv χ p.1) ^ 2 ≤ max M1 0 ^ 2 := by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
            have hdt_le : pdT w.toFun p * pdT w.toFun p ≤
                2 * max M1 0 ^ 2 * (v.toFun p * v.toFun p) + 2 * max M0 0 ^ 2 * (pdT v.toFun p * pdT v.toFun p) := by
              rw [hpdT_w]
              have hab : (deriv χ p.1 * v.toFun p + χ p.1 * pdT v.toFun p) ^ 2 ≤
                  2 * (deriv χ p.1 * v.toFun p) ^ 2 + 2 * (χ p.1 * pdT v.toFun p) ^ 2 := by
                nlinarith [sq_nonneg (deriv χ p.1 * v.toFun p - χ p.1 * pdT v.toFun p)]
              nlinarith [mul_self_nonneg (v.toFun p), mul_self_nonneg (pdT v.toFun p)]
            have hdy_le : ∑ i : Fin k, pdY i w.toFun p * pdY i w.toFun p ≤
                max M0 0 ^ 2 * ∑ i : Fin k, pdY i v.toFun p * pdY i v.toFun p := by
              have heq : ∑ i : Fin k, pdY i w.toFun p * pdY i w.toFun p =
                  (χ p.1) ^ 2 * ∑ i : Fin k, pdY i v.toFun p * pdY i v.toFun p := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by rw [hpdY_w i]; ring
              rw [heq]
              exact mul_le_mul_of_nonneg_right hχ2 (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
            have hv_le : w.toFun p * w.toFun p ≤ max M0 0 ^ 2 * (v.toFun p * v.toFun p) := by
              change (χ p.1 * v.toFun p) * (χ p.1 * v.toFun p) ≤ _
              nlinarith [mul_self_nonneg (v.toFun p)]
            rw [hC2]
            unfold gradInner
            have hsum_nn : 0 ≤ ∑ i : Fin k, pdY i v.toFun p * pdY i v.toFun p :=
              Finset.sum_nonneg fun _ _ => mul_self_nonneg _
            nlinarith [mul_self_nonneg (v.toFun p), mul_self_nonneg (pdT v.toFun p),
              sq_nonneg (max M0 0), sq_nonneg (max M1 0)]
          · have hev : v.toFun =ᶠ[𝓝 p] fun _ => (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp hp
            have hevw : w.toFun =ᶠ[𝓝 p] fun _ => (0 : ℝ) := hev.mono fun q hq => by simp [w, mulHeightTestFn, hq]
            have hw0 : w.toFun p = 0 := hevw.eq_of_nhds
            have hfdw : fderiv ℝ w.toFun p = 0 := by rw [hevw.fderiv_eq, fderiv_const_apply]
            have h0 : gradInner w.toFun w.toFun p + w.toFun p * w.toFun p = 0 := by
              simp [gradInner, pdT, pdY, hw0, hfdw]
            rw [h0]
            exact mul_nonneg (sq_nonneg C) (add_nonneg
              (add_nonneg (mul_self_nonneg _) (Finset.sum_nonneg fun _ _ => mul_self_nonneg _))
              (mul_self_nonneg _))
        have hCnn : 0 ≤ C := Real.sqrt_nonneg _
        nlinarith [norm_nonneg w, mul_nonneg hCnn (norm_nonneg v)])
  extendToCompletion onTest

lemma mulHeightH10_toH10 {k : ℕ} {l : ℝ} (hl : 0 < l) {O : Set (SlabPoint k)}
    (χ : ℝ → ℝ) (hχ_cd : ContDiff ℝ (∞ : WithTop ℕ∞) χ)
    (v : SlabTestFn k (slabInterior l O)) :
    mulHeightH10 hl O χ hχ_cd (toH10 v) = toH10 (mulHeightTestFn χ hχ_cd v) := by
  change UniformSpace.Completion.extension _ (v : H10Space k l O) = _
  rw [UniformSpace.Completion.extension_coe (ContinuousLinearMap.uniformContinuous _)]
  rfl

/-- Weak derivatives of `mulHeightH10 χ u` agree a.e. with the product rule! -/
lemma mulHeightH10_weakDerivs {k : ℕ} {l : ℝ} (hl : 0 < l) {O : Set (SlabPoint k)}
    (χ : ℝ → ℝ) (hχ_cd : ContDiff ℝ (∞ : WithTop ℕ∞) χ) (u : H10Space k l O) :
    ((EndComparison.toL2SlabCLM k l O (mulHeightH10 hl O χ hχ_cd u) : SlabPoint k → ℝ) =ᵐ[volume]
      fun p => χ p.1 * (EndComparison.toL2SlabCLM k l O u : SlabPoint k → ℝ) p) ∧
    ((weakPdT k l O (mulHeightH10 hl O χ hχ_cd u) : SlabPoint k → ℝ) =ᵐ[volume]
      fun p => deriv χ p.1 * (EndComparison.toL2SlabCLM k l O u : SlabPoint k → ℝ) p +
        χ p.1 * (weakPdT k l O u : SlabPoint k → ℝ) p) ∧
    (∀ i : Fin k, (weakPdY k l O i (mulHeightH10 hl O χ hχ_cd u) : SlabPoint k → ℝ) =ᵐ[volume]
      fun p => χ p.1 * (weakPdY k l O i u : SlabPoint k → ℝ) p) := by
  have hχ1 : ContDiff ℝ (1 : WithTop ℕ∞) χ :=
    hχ_cd.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)
  let S : Set (SlabPoint k) := Set.Ioo 0 l ×ˢ (Set.univ : Set (Euc k))
  have hS : MeasurableSet S := measurableSet_Ioo.prod MeasurableSet.univ
  have hmul_clm : ∀ (φ : ℝ → ℝ), Continuous φ →
      ∃ L : EndComparison.L2Slab k →L[ℝ] EndComparison.L2Slab k,
        ∀ f : EndComparison.L2Slab k, (L f : SlabPoint k → ℝ) =ᵐ[volume]
          fun p => S.indicator (fun q => φ q.1 * (f : SlabPoint k → ℝ) q) p := by
    intro φ hφ
    set M := max (sSup ((fun t => |φ t|) '' Set.Icc 0 l)) 0
    have hM_nn : 0 ≤ M := le_max_right _ _
    have hM_bd : ∀ t ∈ Set.Icc (0 : ℝ) l, |φ t| ≤ M := fun t ht =>
      (le_csSup (isCompact_Icc.image hφ.abs).bddAbove ⟨t, ht, rfl⟩).trans (le_max_left _ _)
    have hmem : ∀ f : EndComparison.L2Slab k,
        MemLp (S.indicator (fun q => φ q.1 * (f : SlabPoint k → ℝ) q)) 2 volume := fun f => by
      refine ((Lp.memLp f).norm.const_mul M).mono'
        (((hφ.comp continuous_fst).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)).indicator hS)
        (Eventually.of_forall fun p => ?_)
      by_cases hp : p ∈ S
      · rw [Set.indicator_of_mem hp, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hM_bd p.1 (Set.Ioo_subset_Icc_self hp.1)) (abs_nonneg _)
      · rw [Set.indicator_of_notMem hp, norm_zero]
        exact mul_nonneg hM_nn (norm_nonneg _)
    refine ⟨LinearMap.mkContinuous
      { toFun := fun f => (hmem f).toLp _
        map_add' := fun f g => by
          ext1
          filter_upwards [MemLp.coeFn_toLp (hmem (f + g)),
            Lp.coeFn_add ((hmem f).toLp _) ((hmem g).toLp _),
            MemLp.coeFn_toLp (hmem f), MemLp.coeFn_toLp (hmem g), Lp.coeFn_add f g]
            with p h1 h2 h3 h4 h5
          rw [h1, h2, Pi.add_apply, h3, h4]
          by_cases hp : p ∈ S
          · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp, Set.indicator_of_mem hp, h5, Pi.add_apply, mul_add]
          · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp, Set.indicator_of_notMem hp, add_zero]
        map_smul' := fun c f => by
          ext1; simp only [RingHom.id_apply]
          filter_upwards [MemLp.coeFn_toLp (hmem (c • f)),
            Lp.coeFn_smul c ((hmem f).toLp _), MemLp.coeFn_toLp (hmem f),
            Lp.coeFn_smul c f] with p h1 h2 h3 h4
          rw [h1, h2, Pi.smul_apply, h3]
          by_cases hp : p ∈ S
          · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp, h4, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring
          · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp, smul_zero] }
      M
      (fun f => by
        have hsq : ‖((hmem f).toLp _ : EndComparison.L2Slab k)‖ ^ 2 ≤ (M * ‖f‖) ^ 2 := by
          rw [mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
            L2.inner_def, L2.inner_def, ← integral_const_mul]
          refine integral_mono_ae (integrable_L2_mul _ _) ((integrable_L2_mul f f).const_mul (M ^ 2)) ?_
          filter_upwards [MemLp.coeFn_toLp (hmem f)] with p hp
          simp only [RCLike.inner_apply, conj_trivial]
          rw [hp]
          by_cases hmem' : p ∈ S
          · rw [Set.indicator_of_mem hmem']
            have h1 : (φ p.1) ^ 2 ≤ M ^ 2 := by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM_bd p.1 (Set.Ioo_subset_Icc_self hmem'.1)) 2
            nlinarith [mul_self_nonneg ((f : SlabPoint k → ℝ) p)]
          · rw [Set.indicator_of_notMem hmem', mul_zero]
            exact mul_nonneg (sq_nonneg M) (mul_self_nonneg _)
        change ‖((hmem f).toLp _ : EndComparison.L2Slab k)‖ ≤ M * ‖f‖
        nlinarith [norm_nonneg ((hmem f).toLp _ : EndComparison.L2Slab k), mul_nonneg hM_nn (norm_nonneg f)]),
      fun f => MemLp.coeFn_toLp (hmem f)⟩
  obtain ⟨Lχ, hLχ⟩ := hmul_clm χ hχ_cd.continuous
  obtain ⟨Lχ', hLχ'⟩ := hmul_clm (deriv χ) (hχ1.continuous_deriv le_rfl)
  have h1_eq : EndComparison.toL2SlabCLM k l O (mulHeightH10 hl O χ hχ_cd u) =
      Lχ (EndComparison.toL2SlabCLM k l O u) := by
    induction u using UniformSpace.Completion.induction_on with
    | hp =>
      exact isClosed_eq ((EndComparison.toL2SlabCLM k l O).continuous.comp (mulHeightH10 hl O χ hχ_cd).continuous)
        (Lχ.continuous.comp (EndComparison.toL2SlabCLM k l O).continuous)
    | ih v =>
      change EndComparison.toL2SlabCLM k l O (mulHeightH10 hl O χ hχ_cd (toH10 v)) =
        Lχ (EndComparison.toL2SlabCLM k l O (toH10 v))
      rw [mulHeightH10_toH10]
      ext1
      filter_upwards [EndComparison.toL2SlabCLM_toH10 (mulHeightTestFn χ hχ_cd v),
        hLχ (EndComparison.toL2SlabCLM k l O (toH10 v)), EndComparison.toL2SlabCLM_toH10 v] with p hp1 hp2 hp3
      rw [hp1, hp2]
      by_cases hpS : p ∈ S
      · rw [Set.indicator_of_mem hpS, hp3]; rfl
      · rw [Set.indicator_of_notMem hpS]
        have hnt : p ∉ tsupport v.toFun := fun h => hpS ⟨(v.tsupport_subset h).2.1, trivial⟩
        simp [mulHeightTestFn, image_eq_zero_of_notMem_tsupport hnt]
  have h2_eq : weakPdT k l O (mulHeightH10 hl O χ hχ_cd u) =
      Lχ' (EndComparison.toL2SlabCLM k l O u) + Lχ (weakPdT k l O u) := by
    clear h1_eq
    induction u using UniformSpace.Completion.induction_on with
    | hp =>
      have hc1 : Continuous (fun x : H10Space k l O => weakPdT k l O (mulHeightH10 hl O χ hχ_cd x)) :=
        (weakPdT k l O).continuous.comp (mulHeightH10 hl O χ hχ_cd).continuous
      have hc2 : Continuous (fun x : H10Space k l O =>
          Lχ' (EndComparison.toL2SlabCLM k l O x) + Lχ (weakPdT k l O x)) :=
        (Lχ'.continuous.comp (EndComparison.toL2SlabCLM k l O).continuous).add
          (Lχ.continuous.comp (weakPdT k l O).continuous)
      exact isClosed_eq hc1 hc2
    | ih v =>
      change weakPdT k l O (mulHeightH10 hl O χ hχ_cd (toH10 v)) =
        Lχ' (EndComparison.toL2SlabCLM k l O (toH10 v)) + Lχ (weakPdT k l O (toH10 v))
      rw [mulHeightH10_toH10]
      ext1
      filter_upwards [weakPdT_toH10 (mulHeightTestFn χ hχ_cd v),
        Lp.coeFn_add (Lχ' (EndComparison.toL2SlabCLM k l O (toH10 v))) (Lχ (weakPdT k l O (toH10 v))),
        hLχ' (EndComparison.toL2SlabCLM k l O (toH10 v)), hLχ (weakPdT k l O (toH10 v)),
        EndComparison.toL2SlabCLM_toH10 v, weakPdT_toH10 v]
        with p hp1 hadd hp2 hp3 hv1 hv2
      rw [hp1, hadd, Pi.add_apply, hp2, hp3]
      have hpdT_prod : pdT (mulHeightTestFn χ hχ_cd v).toFun p = deriv χ p.1 * v.toFun p + χ p.1 * pdT v.toFun p := by
        have hdχ : HasFDerivAt (fun q : SlabPoint k => χ q.1)
            ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv χ p.1)).comp
              (ContinuousLinearMap.fst ℝ ℝ (Euc k))) p :=
          ((hχ1.differentiable one_ne_zero p.1).hasDerivAt).hasFDerivAt.comp p
            (ContinuousLinearMap.fst ℝ ℝ (Euc k)).hasFDerivAt
        have hdv : DifferentiableAt ℝ v.toFun p :=
          (v.contDiff.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).differentiable one_ne_zero p
        have hfm := fderiv_fun_mul hdχ.differentiableAt hdv
        change fderiv ℝ (fun q => χ q.1 * v.toFun q) p (1, 0) = _
        rw [hfm, hdχ.fderiv]; simp [pdT]; ring
      rw [hpdT_prod]
      by_cases hpS : p ∈ S
      · rw [Set.indicator_of_mem hpS, Set.indicator_of_mem hpS, hv1, hv2]
      · rw [Set.indicator_of_notMem hpS, Set.indicator_of_notMem hpS, add_zero]
        have hnt : p ∉ tsupport v.toFun := fun h => hpS ⟨(v.tsupport_subset h).2.1, trivial⟩
        have hev : v.toFun =ᶠ[𝓝 p] fun _ => (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp hnt
        have hv0 : v.toFun p = 0 := hev.eq_of_nhds
        have hfd0 : fderiv ℝ v.toFun p = 0 := by rw [hev.fderiv_eq, fderiv_const_apply]
        simp [pdT, hv0, hfd0]
  have h3_eq : ∀ i : Fin k, weakPdY k l O i (mulHeightH10 hl O χ hχ_cd u) =
      Lχ (weakPdY k l O i u) := by
    intro i
    clear h1_eq h2_eq
    induction u using UniformSpace.Completion.induction_on with
    | hp =>
      have hc1 : Continuous (fun x : H10Space k l O => weakPdY k l O i (mulHeightH10 hl O χ hχ_cd x)) :=
        (weakPdY k l O i).continuous.comp (mulHeightH10 hl O χ hχ_cd).continuous
      have hc2 : Continuous (fun x : H10Space k l O => Lχ (weakPdY k l O i x)) :=
        Lχ.continuous.comp (weakPdY k l O i).continuous
      exact isClosed_eq hc1 hc2
    | ih v =>
      change weakPdY k l O i (mulHeightH10 hl O χ hχ_cd (toH10 v)) =
        Lχ (weakPdY k l O i (toH10 v))
      rw [mulHeightH10_toH10]
      ext1
      filter_upwards [weakPdY_toH10 i (mulHeightTestFn χ hχ_cd v),
        hLχ (weakPdY k l O i (toH10 v)), weakPdY_toH10 i v] with p hp1 hp2 hv
      rw [hp1, hp2]
      have hpdY_prod : pdY i (mulHeightTestFn χ hχ_cd v).toFun p = χ p.1 * pdY i v.toFun p := by
        have hdχ : HasFDerivAt (fun q : SlabPoint k => χ q.1)
            ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv χ p.1)).comp
              (ContinuousLinearMap.fst ℝ ℝ (Euc k))) p :=
          ((hχ1.differentiable one_ne_zero p.1).hasDerivAt).hasFDerivAt.comp p
            (ContinuousLinearMap.fst ℝ ℝ (Euc k)).hasFDerivAt
        have hdv : DifferentiableAt ℝ v.toFun p :=
          (v.contDiff.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).differentiable one_ne_zero p
        have hfm := fderiv_fun_mul hdχ.differentiableAt hdv
        change fderiv ℝ (fun q => χ q.1 * v.toFun q) p (0, EuclideanSpace.single i 1) = _
        rw [hfm, hdχ.fderiv]; simp [pdY]
      rw [hpdY_prod]
      by_cases hpS : p ∈ S
      · rw [Set.indicator_of_mem hpS, hv]
      · rw [Set.indicator_of_notMem hpS]
        have hnt : p ∉ tsupport v.toFun := fun h => hpS ⟨(v.tsupport_subset h).2.1, trivial⟩
        have hev : v.toFun =ᶠ[𝓝 p] fun _ => (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp hnt
        have hfd0 : fderiv ℝ v.toFun p = 0 := by rw [hev.fderiv_eq, fderiv_const_apply]
        simp [pdY, hfd0]
  refine ⟨?_, ?_, fun i => ?_⟩
  · rw [h1_eq]
    filter_upwards [hLχ _, EndComparison.toL2SlabCLM_zero_outside u] with p hp h0
    rw [hp]
    by_cases hpS : p ∈ S
    · simp [hpS]
    · simp [hpS, h0 (fun hG => hpS ⟨hG.2.1, trivial⟩)]
  · rw [h2_eq]
    filter_upwards [Lp.coeFn_add (Lχ' _) (Lχ _), hLχ' _, hLχ _,
      EndComparison.toL2SlabCLM_zero_outside u, weakPdT_zero_outside u] with p hadd hp1 hp2 h0u h0t
    rw [hadd, Pi.add_apply, hp1, hp2]
    by_cases hpS : p ∈ S
    · simp [hpS]
    · simp [hpS, h0u (fun hG => hpS ⟨hG.2.1, trivial⟩), h0t (fun hG => hpS ⟨hG.2.1, trivial⟩)]
  · rw [h3_eq i]
    filter_upwards [hLχ _, weakPdY_zero_outside i u] with p hp h0
    rw [hp]
    by_cases hpS : p ∈ S
    · simp [hpS]
    · simp [hpS, h0 (fun hG => hpS ⟨hG.2.1, trivial⟩)]

/-- Smooth test function `χ(t) η(t, y) ∈ C_c^∞(G)` for a vertical cutoff `χ` vanishing near `0`. -/
def mulCutoffEta {k : ℕ} {E l : ℝ} (hl : 0 < l) {O : Set (SlabPoint k)}
    (χ : ℝ → ℝ) (hχ_cd : ContDiff ℝ (∞ : WithTop ℕ∞) χ)
    {δ : ℝ} (hδ : 0 < δ) (hχ0 : ∀ t ≤ δ, χ t = 0) (w : SlabSol k E l O) :
    SlabTestFn k (slabInterior l O) :=
  ⟨fun p => χ p.1 * w.eta p,
    (hχ_cd.comp contDiff_fst).mul w.eta_cd,
    w.eta_cs.mul_left,
    by
      intro p hp
      have hp_eta : p ∈ tsupport w.eta :=
        (tsupport_mul_subset_right (f := fun q : SlabPoint k => χ q.1) (g := w.eta)) hp
      refine ⟨w.eta_supp hp_eta, ⟨?_, ?_⟩, trivial⟩
      · by_contra hle; push Not at hle
        have hopen : IsOpen {q : SlabPoint k | q.1 < δ} := isOpen_lt continuous_fst continuous_const
        have hev : (fun q : SlabPoint k => χ q.1 * w.eta q) =ᶠ[𝓝 p] fun _ => (0 : ℝ) :=
          Filter.eventually_of_mem (hopen.mem_nhds (lt_of_le_of_lt hle hδ)) fun q hq => by
            have hq0 : χ q.1 = 0 := hχ0 q.1 (le_of_lt hq)
            simp [hq0]
        exact (notMem_tsupport_iff_eventuallyEq.mpr hev) hp
      · linarith [(abs_lt.mp (w.eta_near0 p hp_eta)).2]⟩

/-- Multiply a slab solution `w = η + u` by a smooth vertical cutoff `χ` vanishing near `t = 0`:
the result `χ w` lies in `H¹₀(G)`! -/
def mulCutoffSol {k : ℕ} {E l : ℝ} (hl : 0 < l) {O : Set (SlabPoint k)}
    (χ : ℝ → ℝ) (hχ_cd : ContDiff ℝ (∞ : WithTop ℕ∞) χ)
    {δ : ℝ} (hδ : 0 < δ) (hχ0 : ∀ t ≤ δ, χ t = 0) (w : SlabSol k E l O) :
    H10Space k l O :=
  toH10 (mulCutoffEta hl χ hχ_cd hδ hχ0 w) + mulHeightH10 hl O χ hχ_cd w.u

/-- Weak derivatives of `mulCutoffSol χ w` agree with the product rule! -/
lemma mulCutoffSol_weakDerivs {k : ℕ} {E l : ℝ} (hl : 0 < l) {O : Set (SlabPoint k)}
    (χ : ℝ → ℝ) (hχ_cd : ContDiff ℝ (∞ : WithTop ℕ∞) χ)
    {δ : ℝ} (hδ : 0 < δ) (hχ0 : ∀ t ≤ δ, χ t = 0) (w : SlabSol k E l O) :
    ((EndComparison.toL2SlabCLM k l O (mulCutoffSol hl χ hχ_cd hδ hχ0 w) : SlabPoint k → ℝ) =ᵐ[volume]
      fun p => χ p.1 * (solVal w : SlabPoint k → ℝ) p) ∧
    ((weakPdT k l O (mulCutoffSol hl χ hχ_cd hδ hχ0 w) : SlabPoint k → ℝ) =ᵐ[volume]
      fun p => deriv χ p.1 * (solVal w : SlabPoint k → ℝ) p + χ p.1 * (solPdT w : SlabPoint k → ℝ) p) ∧
    (∀ i : Fin k, (weakPdY k l O i (mulCutoffSol hl χ hχ_cd hδ hχ0 w) : SlabPoint k → ℝ) =ᵐ[volume]
      fun p => χ p.1 * (solPdY i w : SlabPoint k → ℝ) p) := by
  obtain ⟨hu_val, hu_t, hu_y⟩ := mulHeightH10_weakDerivs hl χ hχ_cd w.u
  have hχ1 : ContDiff ℝ (1 : WithTop ℕ∞) χ :=
    hχ_cd.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)
  have hhdχ : ∀ p : SlabPoint k, HasFDerivAt (fun q : SlabPoint k => χ q.1)
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv χ p.1)).comp
        (ContinuousLinearMap.fst ℝ ℝ (Euc k))) p := fun p =>
    ((hχ1.differentiable one_ne_zero p.1).hasDerivAt).hasFDerivAt.comp p
      (ContinuousLinearMap.fst ℝ ℝ (Euc k)).hasFDerivAt
  set χη := mulCutoffEta hl χ hχ_cd hδ hχ0 w
  refine ⟨?_, ?_, fun i => ?_⟩
  · unfold mulCutoffSol; rw [map_add]
    filter_upwards [Lp.coeFn_add (EndComparison.toL2SlabCLM k l O (toH10 χη))
        (EndComparison.toL2SlabCLM k l O (mulHeightH10 hl O χ hχ_cd w.u)),
      EndComparison.toL2SlabCLM_toH10 χη, hu_val,
      Lp.coeFn_add ((eta_memLp w).toLp w.eta) (EndComparison.toL2SlabCLM k l O w.u),
      MemLp.coeFn_toLp (eta_memLp w)] with p hadd h1 h2 h3 h4
    rw [hadd, Pi.add_apply, h1, h2]
    change χ p.1 * w.eta p + χ p.1 * (EndComparison.toL2SlabCLM k l O w.u : SlabPoint k → ℝ) p =
      χ p.1 * ((eta_memLp w).toLp w.eta + EndComparison.toL2SlabCLM k l O w.u : EndComparison.L2Slab k) p
    rw [h3, Pi.add_apply, h4]; ring
  · unfold mulCutoffSol; rw [map_add]
    filter_upwards [Lp.coeFn_add (weakPdT k l O (toH10 χη))
        (weakPdT k l O (mulHeightH10 hl O χ hχ_cd w.u)),
      weakPdT_toH10 χη, hu_t,
      Lp.coeFn_add ((eta_memLp w).toLp w.eta) (EndComparison.toL2SlabCLM k l O w.u),
      Lp.coeFn_add ((eta_pdT_memLp w).toLp (pdT w.eta)) (weakPdT k l O w.u),
      MemLp.coeFn_toLp (eta_memLp w), MemLp.coeFn_toLp (eta_pdT_memLp w)]
      with p hadd h1 h2 h3 h4 h5 h6
    rw [hadd, Pi.add_apply, h1, h2]
    have hpdT_prod : pdT χη.toFun p = deriv χ p.1 * w.eta p + χ p.1 * pdT w.eta p := by
      have hde : DifferentiableAt ℝ w.eta p :=
        (w.eta_cd.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).differentiable one_ne_zero p
      have hfm := fderiv_fun_mul (hhdχ p).differentiableAt hde
      change fderiv ℝ (fun q => χ q.1 * w.eta q) p (1, 0) = _
      rw [hfm, (hhdχ p).fderiv]; simp [pdT]; ring
    rw [hpdT_prod]
    change deriv χ p.1 * w.eta p + χ p.1 * pdT w.eta p +
        (deriv χ p.1 * (EndComparison.toL2SlabCLM k l O w.u : SlabPoint k → ℝ) p +
          χ p.1 * (weakPdT k l O w.u : SlabPoint k → ℝ) p) =
      deriv χ p.1 * ((eta_memLp w).toLp w.eta + EndComparison.toL2SlabCLM k l O w.u : EndComparison.L2Slab k) p +
      χ p.1 * ((eta_pdT_memLp w).toLp (pdT w.eta) + weakPdT k l O w.u : EndComparison.L2Slab k) p
    rw [h3, h4, Pi.add_apply, Pi.add_apply, h5, h6]; ring
  · unfold mulCutoffSol; rw [map_add]
    filter_upwards [Lp.coeFn_add (weakPdY k l O i (toH10 χη))
        (weakPdY k l O i (mulHeightH10 hl O χ hχ_cd w.u)),
      weakPdY_toH10 i χη, hu_y i,
      Lp.coeFn_add ((eta_pdY_memLp i w).toLp (pdY i w.eta)) (weakPdY k l O i w.u),
      MemLp.coeFn_toLp (eta_pdY_memLp i w)] with p hadd h1 h2 h3 h4
    rw [hadd, Pi.add_apply, h1, h2]
    have hpdY_prod : pdY i χη.toFun p = χ p.1 * pdY i w.eta p := by
      have hde : DifferentiableAt ℝ w.eta p :=
        (w.eta_cd.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).differentiable one_ne_zero p
      have hfm := fderiv_fun_mul (hhdχ p).differentiableAt hde
      change fderiv ℝ (fun q => χ q.1 * w.eta q) p (0, EuclideanSpace.single i 1) = _
      rw [hfm, (hhdχ p).fderiv]; simp [pdY]
    rw [hpdY_prod]
    change χ p.1 * pdY i w.eta p + χ p.1 * (weakPdY k l O i w.u : SlabPoint k → ℝ) p =
      χ p.1 * ((eta_pdY_memLp i w).toLp (pdY i w.eta) + weakPdY k l O i w.u : EndComparison.L2Slab k) p
    rw [h3, Pi.add_apply, h4]; ring

/-- Fundamental weak-equation identity tested with `χ w₁ ∈ H¹₀(G)`:
`∫_{(0, l) × ℝ^k} χ(t) (∇w₁ · ∇w₂ - E w₁ w₂) + ∫_{(0, l) × ℝ^k} χ'(t) w₁ ∂_t w₂ = 0`. -/
lemma weakEq_mulCutoffSol {k : ℕ} {E l : ℝ} (hl : 0 < l) {O : Set (SlabPoint k)}
    (χ : ℝ → ℝ) (hχ_cd : ContDiff ℝ (∞ : WithTop ℕ∞) χ)
    {δ : ℝ} (hδ : 0 < δ) (hχ0 : ∀ t ≤ δ, χ t = 0)
    (w₁ w₂ : SlabSol k E l O) :
    (∫ p in Set.Ioo 0 l ×ˢ (Set.univ : Set (Euc k)),
      χ p.1 * ((solPdT w₁ : SlabPoint k → ℝ) p * (solPdT w₂ : SlabPoint k → ℝ) p +
        (∑ i : Fin k, (solPdY i w₁ : SlabPoint k → ℝ) p * (solPdY i w₂ : SlabPoint k → ℝ) p) -
        E * ((solVal w₁ : SlabPoint k → ℝ) p * (solVal w₂ : SlabPoint k → ℝ) p))) +
    (∫ p in Set.Ioo 0 l ×ˢ (Set.univ : Set (Euc k)),
      deriv χ p.1 * ((solVal w₁ : SlabPoint k → ℝ) p * (solPdT w₂ : SlabPoint k → ℝ) p)) = 0 := by
  set v : H10Space k l O := mulCutoffSol hl χ hχ_cd hδ hχ0 w₁
  have hzero : ⟪weakPdT k l O v, solPdT w₂⟫ +
      (∑ i : Fin k, ⟪weakPdY k l O i v, solPdY i w₂⟫) -
      E * ⟪EndComparison.toL2SlabCLM k l O v, solVal w₂⟫ = 0 := slabSol_weakEq w₂ v
  obtain ⟨hv_val, hv_t, hv_y⟩ := mulCutoffSol_weakDerivs hl χ hχ_cd hδ hχ0 w₁
  let S : Set (SlabPoint k) := Set.Ioo 0 l ×ˢ (Set.univ : Set (Euc k))
  have hS : MeasurableSet S := measurableSet_Ioo.prod MeasurableSet.univ
  have hv_zero : ∀ᵐ p ∂volume, p ∉ S →
      (EndComparison.toL2SlabCLM k l O v : SlabPoint k → ℝ) p = 0 ∧
      (weakPdT k l O v : SlabPoint k → ℝ) p = 0 ∧
      (∀ i : Fin k, (weakPdY k l O i v : SlabPoint k → ℝ) p = 0) := by
    filter_upwards [EndComparison.toL2SlabCLM_zero_outside v, weakPdT_zero_outside v,
      ae_all_iff.mpr fun i => weakPdY_zero_outside i v] with p h1 h2 h3 hpS
    have hpG : p ∉ slabInterior l O := fun hG => hpS ⟨hG.2.1, trivial⟩
    exact ⟨h1 hpG, h2 hpG, fun i => h3 i hpG⟩
  have hzero_int : ∫ p in S,
      ((weakPdT k l O v : SlabPoint k → ℝ) p * (solPdT w₂ : SlabPoint k → ℝ) p +
        (∑ i : Fin k, (weakPdY k l O i v : SlabPoint k → ℝ) p * (solPdY i w₂ : SlabPoint k → ℝ) p) -
        E * ((EndComparison.toL2SlabCLM k l O v : SlabPoint k → ℝ) p * (solVal w₂ : SlabPoint k → ℝ) p)) = 0 := by
    rw [← hzero, ← integral_indicator hS]
    simp only [L2.inner_def, RCLike.inner_apply, conj_trivial]
    have h1 := integrable_L2_mul (solPdT w₂) (weakPdT k l O v)
    have h2 := integrable_finset_sum_v Finset.univ fun i _ => integrable_L2_mul (solPdY i w₂) (weakPdY k l O i v)
    have h3 := (integrable_L2_mul (solVal w₂) (EndComparison.toL2SlabCLM k l O v)).const_mul E
    rw [← integral_finset_sum_v Finset.univ fun i _ => integrable_L2_mul (solPdY i w₂) (weakPdY k l O i v),
      ← integral_const_mul, integral_add_sub h1 h2 h3]
    refine integral_congr_ae ?_
    filter_upwards [hv_zero] with p hp0
    by_cases hpS : p ∈ S
    · rw [Set.indicator_of_mem hpS]
      have hsum : ∑ i : Fin k, (weakPdY k l O i v : SlabPoint k → ℝ) p * (solPdY i w₂ : SlabPoint k → ℝ) p =
          ∑ i : Fin k, (solPdY i w₂ : SlabPoint k → ℝ) p * (weakPdY k l O i v : SlabPoint k → ℝ) p :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [hsum]; ring
    · obtain ⟨h1', h2', h3'⟩ := hp0 hpS
      rw [Set.indicator_of_notMem hpS, h1', h2']
      have hsum : ∑ i : Fin k, (solPdY i w₂ : SlabPoint k → ℝ) p * (weakPdY k l O i v : SlabPoint k → ℝ) p = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [h3' i, mul_zero]
      rw [hsum]; ring
  have hχ1 : ContDiff ℝ (1 : WithTop ℕ∞) χ :=
    hχ_cd.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)
  obtain ⟨M0, hM0_nn, hM0⟩ : ∃ M ≥ 0, ∀ t ∈ Set.Icc (0 : ℝ) l, |χ t| ≤ M := by
    obtain ⟨C, hC⟩ := (isCompact_Icc.image hχ_cd.continuous.abs).bddAbove
    exact ⟨max C 0, le_max_right _ _, fun t ht => (hC ⟨t, ht, rfl⟩).trans (le_max_left _ _)⟩
  obtain ⟨M1, hM1_nn, hM1⟩ : ∃ M ≥ 0, ∀ t ∈ Set.Icc (0 : ℝ) l, |deriv χ t| ≤ M := by
    obtain ⟨C, hC⟩ := (isCompact_Icc.image (hχ1.continuous_deriv le_rfl).abs).bddAbove
    exact ⟨max C 0, le_max_right _ _, fun t ht => (hC ⟨t, ht, rfl⟩).trans (le_max_left _ _)⟩
  have hInt1 : IntegrableOn (fun p : SlabPoint k =>
      χ p.1 * ((solPdT w₁ : SlabPoint k → ℝ) p * (solPdT w₂ : SlabPoint k → ℝ) p +
        (∑ i : Fin k, (solPdY i w₁ : SlabPoint k → ℝ) p * (solPdY i w₂ : SlabPoint k → ℝ) p) -
        E * ((solVal w₁ : SlabPoint k → ℝ) p * (solVal w₂ : SlabPoint k → ℝ) p))) S := by
    refine ((integrable_remEnergy_density w₁ w₂).norm.const_mul M0).integrableOn.mono'
      (((hχ_cd.continuous.comp continuous_fst).aestronglyMeasurable.mul
        (integrable_remEnergy_density w₁ w₂).aestronglyMeasurable).restrict) ?_
    filter_upwards [ae_restrict_mem hS] with p hp
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hM0 p.1 (Set.Ioo_subset_Icc_self hp.1)) (abs_nonneg _)
  have hInt2 : IntegrableOn (fun p : SlabPoint k =>
      deriv χ p.1 * ((solVal w₁ : SlabPoint k → ℝ) p * (solPdT w₂ : SlabPoint k → ℝ) p)) S := by
    have hprod := integrable_L2_mul (solVal w₁) (solPdT w₂)
    refine (hprod.norm.const_mul M1).integrableOn.mono'
      ((((hχ1.continuous_deriv le_rfl).comp continuous_fst).aestronglyMeasurable.mul
        hprod.aestronglyMeasurable).restrict) ?_
    filter_upwards [ae_restrict_mem hS] with p hp
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hM1 p.1 (Set.Ioo_subset_Icc_self hp.1)) (abs_nonneg _)
  rw [← integral_add hInt1 hInt2, ← hzero_int]
  refine setIntegral_congr_ae hS ?_
  filter_upwards [hv_val, hv_t, ae_all_iff.mpr hv_y] with p h1 h2 h3 _
  rw [h1, h2]
  have hsum : ∑ i : Fin k, (weakPdY k l O i v : SlabPoint k → ℝ) p * (solPdY i w₂ : SlabPoint k → ℝ) p =
      χ p.1 * ∑ i : Fin k, (solPdY i w₁ : SlabPoint k → ℝ) p * (solPdY i w₂ : SlabPoint k → ℝ) p := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by rw [h3 i]; ring
  rw [hsum]; ring

/-- Exact integrated form of `B' = -2Q`: for `0 < a ≤ b < l`,
`∫_{(a, b) × ℝ^k} w₁ ∂_t w₂ = -∫_a^b remEnergy E l t w₁ w₂ dt`. -/
lemma integral_solVal_mul_solPdT_eq_neg_integral_remEnergy {k : ℕ} {E l : ℝ} (hl : 0 < l)
    {O : Set (SlabPoint k)} (w₁ w₂ : SlabSol k E l O) {a b : ℝ}
    (ha0 : 0 < a) (hab : a ≤ b) (hbl : b < l) :
    ∫ p in Set.Ioo a b ×ˢ (Set.univ : Set (Euc k)),
        (solVal w₁ : SlabPoint k → ℝ) p * (solPdT w₂ : SlabPoint k → ℝ) p =
      -∫ t in Set.Ioo a b, remEnergy E l t w₁ w₂ := by
  by_cases heq : a = b
  · subst heq; simp
  have hab_lt : a < b := lt_of_le_of_ne hab heq
  let S0 : Set (SlabPoint k) := Set.Ioo 0 l ×ˢ (Set.univ : Set (Euc k))
  have hS0 : MeasurableSet S0 := measurableSet_Ioo.prod MeasurableSet.univ
  let q : SlabPoint k → ℝ := fun p =>
    (solPdT w₁ : SlabPoint k → ℝ) p * (solPdT w₂ : SlabPoint k → ℝ) p +
      (∑ i : Fin k, (solPdY i w₁ : SlabPoint k → ℝ) p * (solPdY i w₂ : SlabPoint k → ℝ) p) -
      E * ((solVal w₁ : SlabPoint k → ℝ) p * (solVal w₂ : SlabPoint k → ℝ) p)
  have hq_int : Integrable q := integrable_remEnergy_density w₁ w₂
  have hprod_int : Integrable (fun p : SlabPoint k => (solVal w₁ : SlabPoint k → ℝ) p * (solPdT w₂ : SlabPoint k → ℝ) p) :=
    integrable_L2_mul (solVal w₁) (solPdT w₂)
  let ε : ℕ → ℝ := fun n => min (a / 4) ((b - a) / 4) / ((n : ℝ) + 1)
  have hε_pos : ∀ n, 0 < ε n := fun n => by
    have : 0 < min (a / 4) ((b - a) / 4) := lt_min (by linarith) (by linarith)
    positivity
  let φ : ℕ → ℝ → ℝ := fun n t =>
    Real.smoothTransition ((t - a) / ε n) * (1 - Real.smoothTransition ((t - b) / ε n))
  let χ : ℕ → ℝ → ℝ := fun n x => ∫ s in (0 : ℝ)..x, φ n s
  have hφ_cd : ∀ n, ContDiff ℝ (∞ : WithTop ℕ∞) (φ n) := fun n =>
    (EndComparison.contDiff_smoothTransition_infty.comp ((contDiff_id.sub contDiff_const).div_const (ε n))).mul
      (contDiff_const.sub (EndComparison.contDiff_smoothTransition_infty.comp
        ((contDiff_id.sub contDiff_const).div_const (ε n))))
  have hφ_bd : ∀ n t, 0 ≤ φ n t ∧ φ n t ≤ 1 := fun n t =>
    ⟨mul_nonneg (Real.smoothTransition.nonneg _) (by linarith [Real.smoothTransition.le_one ((t - b) / ε n)]),
      by nlinarith [Real.smoothTransition.nonneg ((t - a) / ε n), Real.smoothTransition.le_one ((t - a) / ε n),
        Real.smoothTransition.nonneg ((t - b) / ε n), Real.smoothTransition.le_one ((t - b) / ε n)]⟩
  have hχ_deriv : ∀ n x, HasDerivAt (χ n) (φ n x) x := fun n x =>
    intervalIntegral.integral_hasDerivAt_right ((hφ_cd n).continuous.intervalIntegrable 0 x)
      ((hφ_cd n).continuous.stronglyMeasurableAtFilter volume (𝓝 x)) (hφ_cd n).continuous.continuousAt
  have hχ_cd : ∀ n, ContDiff ℝ (∞ : WithTop ℕ∞) (χ n) := fun n => by
    rw [contDiff_infty]; intro m
    cases m with
    | zero =>
      exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x => (hχ_deriv n x).continuousAt)
    | succ m =>
      rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
      refine ⟨fun x => (hχ_deriv n x).differentiableAt, by simp, ?_⟩
      have heq : deriv (χ n) = φ n := funext fun x => (hχ_deriv n x).deriv
      rw [heq]; exact (hφ_cd n).of_le (by simp)
  have hχ_zero : ∀ n, ∀ t ≤ a / 2, χ n t = 0 := fun n t ht => by
    dsimp [χ]
    have h0 : ∀ s ∈ Set.uIcc (0 : ℝ) t, φ n s = 0 := fun s hs => by
      have hst : s ≤ a := by
        rcases le_or_gt 0 t with h | h
        · rw [Set.uIcc_of_le h] at hs; linarith [hs.2]
        · rw [Set.uIcc_of_ge h.le] at hs; linarith [hs.2]
      have hnp : (s - a) / ε n ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (hε_pos n).le
      simp [φ, Real.smoothTransition.zero_of_nonpos hnp]
    rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero]
  have heq_n : ∀ n : ℕ,
      (∫ p in S0, χ n p.1 * q p) +
        (∫ p in S0, φ n p.1 * ((solVal w₁ : SlabPoint k → ℝ) p * (solPdT w₂ : SlabPoint k → ℝ) p)) = 0 := by
    intro n
    have h := weakEq_mulCutoffSol hl (χ n) (hχ_cd n) (by linarith : 0 < a / 2) (hχ_zero n) w₁ w₂
    have hderiv_eq : ∀ x, deriv (χ n) x = φ n x := fun x => (hχ_deriv n x).deriv
    simpa only [hderiv_eq] using h
  have hFub_n : ∀ n : ℕ, ∫ p in S0, χ n p.1 * q p =
      ∫ t in Set.Ioo (0 : ℝ) l, φ n t * remEnergy E l t w₁ w₂ := by
    intro n
    let Hset : Set (ℝ × SlabPoint k) := {z : ℝ × SlabPoint k | z.1 ∈ Set.Ioo (0 : ℝ) z.2.1 ∧ z.2 ∈ S0}
    have hmeas : MeasurableSet Hset :=
      ((measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_lt measurable_fst (measurable_fst.comp measurable_snd))).inter
        (hS0.preimage measurable_snd)
    have hInt_2d : Integrable (Hset.indicator fun z : ℝ × SlabPoint k => φ n z.1 * q z.2)
        ((volume : Measure ℝ).prod (volume : Measure (SlabPoint k))) := by
      have hdom : Integrable (fun z : ℝ × SlabPoint k =>
          (Set.Ioo (0 : ℝ) l).indicator (fun _ => (1 : ℝ)) z.1 * |q z.2|)
          ((volume : Measure ℝ).prod (volume : Measure (SlabPoint k))) :=
        ((integrableOn_const measure_Ioo_lt_top.ne).integrable_indicator measurableSet_Ioo).mul_prod hq_int.abs
      refine hdom.mono'
        ((((hφ_cd n).continuous.comp continuous_fst).aestronglyMeasurable.mul
          (hq_int.aestronglyMeasurable.comp_snd)).indicator hmeas)
        (Eventually.of_forall fun z => ?_)
      by_cases hz : z ∈ Hset
      · rw [Set.indicator_of_mem hz, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ_bd n z.1).1,
          Set.indicator_of_mem (show z.1 ∈ Set.Ioo 0 l from ⟨hz.1.1, hz.1.2.trans hz.2.1.2⟩), one_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (hφ_bd n z.1).2
      · rw [Set.indicator_of_notMem hz, norm_zero]
        exact mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (abs_nonneg _)
    have hL : ∫ p in S0, χ n p.1 * q p =
        ∫ z : ℝ × SlabPoint k, Hset.indicator (fun z => φ n z.1 * q z.2) z
          ∂((volume : Measure ℝ).prod (volume : Measure (SlabPoint k))) := by
      rw [MeasureTheory.integral_prod_symm _ hInt_2d, ← integral_indicator hS0]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      dsimp only
      by_cases hp : p ∈ S0
      · rw [Set.indicator_of_mem hp]
        have hrew : (fun t : ℝ => Hset.indicator (fun z => φ n z.1 * q z.2) (t, p)) =
            (Set.Ioo (0 : ℝ) p.1).indicator (fun t => φ n t * q p) := by
          ext t
          by_cases ht : t ∈ Set.Ioo (0 : ℝ) p.1
          · rw [Set.indicator_of_mem (show (t, p) ∈ Hset from ⟨ht, hp⟩), Set.indicator_of_mem ht]
          · rw [Set.indicator_of_notMem (show (t, p) ∉ Hset from fun h => ht h.1), Set.indicator_of_notMem ht]
        rw [hrew, integral_indicator measurableSet_Ioo, integral_mul_const,
          ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hp.1.1.le]
      · rw [Set.indicator_of_notMem hp]
        symm
        refine integral_eq_zero_of_ae (Eventually.of_forall fun t => ?_)
        change Hset.indicator (fun z => φ n z.1 * q z.2) (t, p) = 0
        rw [Set.indicator_of_notMem (show (t, p) ∉ Hset from fun h => hp h.2)]
    have hR : ∫ t in Set.Ioo (0 : ℝ) l, φ n t * remEnergy E l t w₁ w₂ =
        ∫ z : ℝ × SlabPoint k, Hset.indicator (fun z => φ n z.1 * q z.2) z
          ∂((volume : Measure ℝ).prod (volume : Measure (SlabPoint k))) := by
      rw [MeasureTheory.integral_prod _ hInt_2d, ← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      dsimp only
      by_cases ht : t ∈ Set.Ioo (0 : ℝ) l
      · rw [Set.indicator_of_mem ht]
        have hrew : (fun p : SlabPoint k => Hset.indicator (fun z => φ n z.1 * q z.2) (t, p)) =
            (Set.Ioo t l ×ˢ (Set.univ : Set (Euc k))).indicator (fun p => φ n t * q p) := by
          ext p
          by_cases h : p ∈ Set.Ioo t l ×ˢ (Set.univ : Set (Euc k))
          · have h1 : (t, p) ∈ Hset := ⟨⟨ht.1, h.1.1⟩, ⟨⟨ht.1.trans h.1.1, h.1.2⟩, trivial⟩⟩
            rw [Set.indicator_of_mem h1, Set.indicator_of_mem h]
          · have h1 : (t, p) ∉ Hset := fun hc => h ⟨⟨hc.1.2, hc.2.1.2⟩, trivial⟩
            rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h]
        rw [hrew, integral_indicator (measurableSet_Ioo.prod MeasurableSet.univ), integral_const_mul]; rfl
      · rw [Set.indicator_of_notMem ht]
        symm
        refine integral_eq_zero_of_ae (Eventually.of_forall fun p => ?_)
        have hnot : (t, p) ∉ Hset := fun hc => ht ⟨hc.1.1, hc.1.2.trans hc.2.1.2⟩
        change Hset.indicator (fun z => φ n z.1 * q z.2) (t, p) = 0
        rw [Set.indicator_of_notMem hnot]
    rw [hL, hR]
  have hφ_lim : ∀ t : ℝ, t ≠ a → t ≠ b →
      Tendsto (fun n => φ n t) atTop (𝓝 ((Set.Ioo a b).indicator (fun _ => (1 : ℝ)) t)) := by
    intro t hta htb
    have hε_zero : Tendsto ε atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    rcases lt_or_gt_of_ne hta with h1 | h1
    · refine tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ => ?_
      have hnot : t ∉ Set.Ioo a b := fun h => not_lt_of_ge h1.le h.1
      rw [Set.indicator_of_notMem hnot]
      have hnp : (t - a) / ε n ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (hε_pos n).le
      simp [φ, Real.smoothTransition.zero_of_nonpos hnp]
    · rcases lt_or_gt_of_ne htb with h2 | h2
      · rw [Set.indicator_of_mem (show t ∈ Set.Ioo a b from ⟨h1, h2⟩)]
        obtain ⟨N, hN⟩ := (hε_zero.eventually (gt_mem_nhds (sub_pos.mpr h1))).exists_forall_of_atTop
        refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
        have hge1 : 1 ≤ (t - a) / ε n := (one_le_div (hε_pos n)).mpr (hN n hn).le
        have hle0 : (t - b) / ε n ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (hε_pos n).le
        simp [φ, Real.smoothTransition.one_of_one_le hge1, Real.smoothTransition.zero_of_nonpos hle0]
      · have hnot : t ∉ Set.Ioo a b := fun h => not_lt_of_ge h2.le h.2
        rw [Set.indicator_of_notMem hnot]
        obtain ⟨N, hN⟩ := (hε_zero.eventually (gt_mem_nhds (sub_pos.mpr h2))).exists_forall_of_atTop
        refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
        have hge1 : 1 ≤ (t - b) / ε n := (one_le_div (hε_pos n)).mpr (hN n hn).le
        simp [φ, Real.smoothTransition.one_of_one_le hge1]
  have hlim1 : Tendsto (fun n => ∫ t in Set.Ioo (0 : ℝ) l, φ n t * remEnergy E l t w₁ w₂) atTop
      (𝓝 (∫ t in Set.Ioo a b, remEnergy E l t w₁ w₂)) := by
    have htarget : ∫ t in Set.Ioo a b, remEnergy E l t w₁ w₂ =
        ∫ t in Set.Ioo (0 : ℝ) l, (Set.Ioo a b).indicator (fun _ => (1 : ℝ)) t * remEnergy E l t w₁ w₂ := by
      rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
      congr 1; ext t
      by_cases ht : t ∈ Set.Ioo a b
      · have htl : t ∈ Set.Ioo (0 : ℝ) l := ⟨ha0.trans ht.1, ht.2.trans hbl⟩
        simp [ht, htl]
      · by_cases htl : t ∈ Set.Ioo (0 : ℝ) l <;> simp [ht, htl]
    rw [htarget]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun t => |remEnergy E l t w₁ w₂|) ?_ ?_ ?_ ?_
    · intro n
      exact (((hφ_cd n).continuous.mul (continuous_remEnergy w₁ w₂)).aestronglyMeasurable).restrict
    · exact ((continuous_remEnergy w₁ w₂).abs.continuousOn.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
    · intro n; refine Eventually.of_forall fun t => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ_bd n t).1]
      exact mul_le_of_le_one_left (abs_nonneg _) (hφ_bd n t).2
    · have hae : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) l)), t ≠ a ∧ t ≠ b := by
        have h1 : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ a := by rw [ae_iff]; simp
        have h2 : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ b := by rw [ae_iff]; simp
        exact ae_restrict_of_ae (h1.and h2)
      filter_upwards [hae] with t ⟨hta, htb⟩
      exact (hφ_lim t hta htb).mul_const _
  have hlim2 : Tendsto (fun n => ∫ p in S0, φ n p.1 * ((solVal w₁ : SlabPoint k → ℝ) p * (solPdT w₂ : SlabPoint k → ℝ) p))
      atTop (𝓝 (∫ p in Set.Ioo a b ×ˢ (Set.univ : Set (Euc k)),
        (solVal w₁ : SlabPoint k → ℝ) p * (solPdT w₂ : SlabPoint k → ℝ) p)) := by
    have htarget : ∫ p in Set.Ioo a b ×ˢ (Set.univ : Set (Euc k)),
          (solVal w₁ : SlabPoint k → ℝ) p * (solPdT w₂ : SlabPoint k → ℝ) p =
        ∫ p in S0, (Set.Ioo a b).indicator (fun _ => (1 : ℝ)) p.1 *
          ((solVal w₁ : SlabPoint k → ℝ) p * (solPdT w₂ : SlabPoint k → ℝ) p) := by
      rw [← integral_indicator (measurableSet_Ioo.prod MeasurableSet.univ), ← integral_indicator hS0]
      congr 1; ext p
      by_cases hp : p.1 ∈ Set.Ioo a b
      · have hp0 : p ∈ S0 := ⟨⟨ha0.trans hp.1, hp.2.trans hbl⟩, trivial⟩
        have hpab : p ∈ Set.Ioo a b ×ˢ (Set.univ : Set (Euc k)) := ⟨hp, trivial⟩
        simp [hp, hp0, hpab]
      · have hpab : p ∉ Set.Ioo a b ×ˢ (Set.univ : Set (Euc k)) := fun h => hp h.1
        by_cases hp0 : p ∈ S0 <;> simp [hp, hp0, hpab]
    rw [htarget]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun p => |(solVal w₁ : SlabPoint k → ℝ) p * (solPdT w₂ : SlabPoint k → ℝ) p|) ?_ ?_ ?_ ?_
    · intro n
      exact (((hφ_cd n).continuous.comp continuous_fst).aestronglyMeasurable.mul
        hprod_int.aestronglyMeasurable).restrict
    · exact hprod_int.abs.integrableOn
    · intro n; refine Eventually.of_forall fun p => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ_bd n p.1).1]
      exact mul_le_of_le_one_left (abs_nonneg _) (hφ_bd n p.1).2
    · have hnull : ∀ c : ℝ, ∀ᵐ p : SlabPoint k ∂volume, p.1 ≠ c := fun c => by
        rw [ae_iff]
        have heq : {p : SlabPoint k | ¬ p.1 ≠ c} = ({c} : Set ℝ) ×ˢ (Set.univ : Set (Euc k)) := by
          ext ⟨x, y⟩; simp
        rw [heq, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
      filter_upwards [ae_restrict_of_ae ((hnull a).and (hnull b))] with p ⟨hta, htb⟩
      exact (hφ_lim p.1 hta htb).mul_const _
  have hsum_lim := hlim1.add hlim2
  have hsum0 : (fun n => (∫ t in Set.Ioo (0 : ℝ) l, φ n t * remEnergy E l t w₁ w₂) +
      (∫ p in S0, φ n p.1 * ((solVal w₁ : SlabPoint k → ℝ) p * (solPdT w₂ : SlabPoint k → ℝ) p))) =
      fun _ => (0 : ℝ) := by
    ext n; rw [← hFub_n n, heq_n n]
  rw [hsum0] at hsum_lim
  have heq0 : (∫ t in Set.Ioo a b, remEnergy E l t w₁ w₂) +
      (∫ p in Set.Ioo a b ×ˢ (Set.univ : Set (Euc k)),
        (solVal w₁ : SlabPoint k → ℝ) p * (solPdT w₂ : SlabPoint k → ℝ) p) = 0 :=
    tendsto_nhds_unique hsum_lim tendsto_const_nhds
  linarith

/-- Total Gram inner product function `t ↦ ⟪w₁(t), w₂(t)⟫` on `[0, l]` (extended by `0` outside). -/
def gramInnerFn {k : ℕ} {E l : ℝ} (hl : 0 < l) {O : Set (SlabPoint k)}
    (w₁ w₂ : SlabSol k E l O) (t : ℝ) : ℝ :=
  if h : 0 ≤ t ∧ t ≤ l then ⟪solTraceAt hl w₁ h.1 h.2, solTraceAt hl w₂ h.1 h.2⟫ else 0

lemma gramInnerFn_eq {k : ℕ} {E l : ℝ} (hl : 0 < l) {O : Set (SlabPoint k)}
    (w₁ w₂ : SlabSol k E l O) {t : ℝ} (ht0 : 0 ≤ t) (htl : t ≤ l) :
    gramInnerFn hl w₁ w₂ t = ⟪solTraceAt hl w₁ ht0 htl, solTraceAt hl w₂ ht0 htl⟫ := by
  simp [gramInnerFn, ht0, htl]

lemma continuousOn_gramInnerFn {k : ℕ} {E l : ℝ} (hl : 0 < l) {O : Set (SlabPoint k)}
    (w₁ w₂ : SlabSol k E l O) :
    ContinuousOn (gramInnerFn hl w₁ w₂) (Set.Icc 0 l) := by
  have htr_cont : ∀ (w : SlabSol k E l O),
      ContinuousOn (fun t : ℝ => if h : 0 ≤ t ∧ t ≤ l then solTraceAt hl w h.1 h.2 else 0) (Set.Icc 0 l) := by
    intro w
    rw [Metric.continuousOn_iff]
    intro t₀ ht₀ ε hε
    set M := ∫ p : SlabPoint k, ((solPdT w : SlabPoint k → ℝ) p) ^ 2
    have hM_nn : 0 ≤ M := integral_nonneg fun _ => sq_nonneg _
    refine ⟨ε ^ 2 / (M + 1), by positivity, fun t ht hdist => ?_⟩
    have ht' : 0 ≤ t ∧ t ≤ l := ht
    have ht₀' : 0 ≤ t₀ ∧ t₀ ≤ l := ht₀
    simp only [dif_pos ht', dif_pos ht₀', dist_eq_norm]
    have hbd : ‖solTraceAt hl w ht'.1 ht'.2 - solTraceAt hl w ht₀'.1 ht₀'.2‖ ^ 2 ≤ |t - t₀| * M := by
      rcases le_or_gt t₀ t with hle | hlt
      · have h1 := solTraceAt_norm_sub_sq_le hl w ht₀'.1 hle ht'.2
        have h2 : ∫ p in Set.Ioo t₀ t ×ˢ (Set.univ : Set (Euc k)), ((solPdT w : SlabPoint k → ℝ) p) ^ 2 ≤ M :=
          setIntegral_le_integral (integrable_L2_sq (solPdT w)) (Eventually.of_forall fun _ => sq_nonneg _)
        rw [abs_of_nonneg (sub_nonneg.mpr hle)]
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hle))
      · have h1 := solTraceAt_norm_sub_sq_le hl w ht'.1 hlt.le ht₀'.2
        have h2 : ∫ p in Set.Ioo t t₀ ×ˢ (Set.univ : Set (Euc k)), ((solPdT w : SlabPoint k → ℝ) p) ^ 2 ≤ M :=
          setIntegral_le_integral (integrable_L2_sq (solPdT w)) (Eventually.of_forall fun _ => sq_nonneg _)
        rw [norm_sub_rev, abs_of_neg (sub_neg.mpr hlt), neg_sub]
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hlt.le))
    have hlt_sq : |t - t₀| * M < ε ^ 2 := by
      have hd : |t - t₀| < ε ^ 2 / (M + 1) := by simpa [Real.dist_eq] using hdist
      have h1 : |t - t₀| * (M + 1) < ε ^ 2 := (lt_div_iff₀ (by positivity)).mp hd
      nlinarith [abs_nonneg (t - t₀)]
    have hlt2 : ‖solTraceAt hl w ht'.1 ht'.2 - solTraceAt hl w ht₀'.1 ht₀'.2‖ ^ 2 < ε ^ 2 :=
      hbd.trans_lt hlt_sq
    nlinarith [norm_nonneg (solTraceAt hl w ht'.1 ht'.2 - solTraceAt hl w ht₀'.1 ht₀'.2), hε]
  have heq : Set.EqOn (gramInnerFn hl w₁ w₂)
      (fun t => ⟪if h : 0 ≤ t ∧ t ≤ l then solTraceAt hl w₁ h.1 h.2 else 0,
        if h : 0 ≤ t ∧ t ≤ l then solTraceAt hl w₂ h.1 h.2 else 0⟫) (Set.Icc 0 l) := by
    intro t ht
    have ht' : 0 ≤ t ∧ t ≤ l := ht
    simp only [gramInnerFn, dif_pos ht']
  exact ((htr_cont w₁).inner (htr_cont w₂)).congr heq

/-- Exact integral formula `B(b) - B(a) = -2 ∫_a^b Q(t) dt` for ALL `0 ≤ a ≤ b ≤ l`! -/
lemma gramInnerFn_sub_eq {k : ℕ} {E l : ℝ} (hl : 0 < l) {O : Set (SlabPoint k)}
    (w₁ w₂ : SlabSol k E l O) {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hbl : b ≤ l) :
    gramInnerFn hl w₁ w₂ b - gramInnerFn hl w₁ w₂ a =
      -2 * ∫ t in a..b, remEnergy E l t w₁ w₂ := by
  have hinner : ∀ a' b' : ℝ, 0 < a' → a' ≤ b' → b' < l →
      gramInnerFn hl w₁ w₂ b' - gramInnerFn hl w₁ w₂ a' =
        -2 * ∫ t in a'..b', remEnergy E l t w₁ w₂ := by
    intro a' b' ha' hab' hb'
    rw [gramInnerFn_eq hl w₁ w₂ (ha'.le.trans hab') hb'.le,
      gramInnerFn_eq hl w₁ w₂ ha'.le (hab'.trans hb'.le),
      solTraceAt_inner_sub hl w₁ w₂ ha'.le hab' hb'.le]
    have h1 := integral_solVal_mul_solPdT_eq_neg_integral_remEnergy hl w₁ w₂ ha' hab' hb'
    have h2 := integral_solVal_mul_solPdT_eq_neg_integral_remEnergy hl w₂ w₁ ha' hab' hb'
    have hsplit : ∫ p in Set.Ioo a' b' ×ˢ (Set.univ : Set (Euc k)),
        ((solVal w₁ : SlabPoint k → ℝ) p * (solPdT w₂ : SlabPoint k → ℝ) p +
          (solPdT w₁ : SlabPoint k → ℝ) p * (solVal w₂ : SlabPoint k → ℝ) p) =
        (∫ p in Set.Ioo a' b' ×ˢ (Set.univ : Set (Euc k)),
          (solVal w₁ : SlabPoint k → ℝ) p * (solPdT w₂ : SlabPoint k → ℝ) p) +
        (∫ p in Set.Ioo a' b' ×ˢ (Set.univ : Set (Euc k)),
          (solVal w₂ : SlabPoint k → ℝ) p * (solPdT w₁ : SlabPoint k → ℝ) p) := by
      rw [integral_add (integrable_L2_mul (solVal w₁) (solPdT w₂)).integrableOn
        (integrable_L2_mul (solPdT w₁) (solVal w₂)).integrableOn]
      congr 1
      refine setIntegral_congr_fun (measurableSet_Ioo.prod MeasurableSet.univ) fun p _ => mul_comm _ _
    rw [hsplit, h1, h2, intervalIntegral.integral_of_le hab', MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hsym : ∫ t in Set.Ioo a' b', remEnergy E l t w₂ w₁ = ∫ t in Set.Ioo a' b', remEnergy E l t w₁ w₂ :=
      setIntegral_congr_fun measurableSet_Ioo fun t _ => remEnergy_symm E l t w₂ w₁
    rw [hsym]; ring
  have hcont_g := continuousOn_gramInnerFn hl w₁ w₂
  by_cases hab_eq : a = b
  · subst hab_eq; simp
  have hab_lt : a < b := lt_of_le_of_ne hab hab_eq
  let an : ℕ → ℝ := fun n => a + (b - a) / (3 * ((n : ℝ) + 1))
  let bn : ℕ → ℝ := fun n => b - (b - a) / (3 * ((n : ℝ) + 1))
  have hstep_bd : ∀ n : ℕ, 0 < (b - a) / (3 * ((n : ℝ) + 1)) ∧ (b - a) / (3 * ((n : ℝ) + 1)) ≤ (b - a) / 3 := fun n =>
    ⟨by positivity, by gcongr; linarith [Nat.cast_nonneg (α := ℝ) n]⟩
  have ha_lim : Tendsto an atTop (𝓝[Set.Icc 0 l] a) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n => ⟨by dsimp [an]; linarith [(hstep_bd n).1],
      by dsimp [an]; linarith [(hstep_bd n).2]⟩⟩
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
      (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 3)
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)))
  have hb_lim : Tendsto bn atTop (𝓝[Set.Icc 0 l] b) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n => ⟨by dsimp [bn]; linarith [(hstep_bd n).2],
      by dsimp [bn]; linarith [(hstep_bd n).1]⟩⟩
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
      (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 3)
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)))
  have hL_lim : Tendsto (fun n => gramInnerFn hl w₁ w₂ (bn n) - gramInnerFn hl w₁ w₂ (an n)) atTop
      (𝓝 (gramInnerFn hl w₁ w₂ b - gramInnerFn hl w₁ w₂ a)) :=
    ((hcont_g b ⟨ha0.trans hab, hbl⟩).tendsto.comp hb_lim).sub
      ((hcont_g a ⟨ha0, hab.trans hbl⟩).tendsto.comp ha_lim)
  have hR_lim : Tendsto (fun n => -2 * ∫ t in an n..bn n, remEnergy E l t w₁ w₂) atTop
      (𝓝 (-2 * ∫ t in a..b, remEnergy E l t w₁ w₂)) := by
    refine tendsto_const_nhds.mul ?_
    have hprim := intervalIntegral.continuous_primitive (μ := volume) (continuous_remEnergy w₁ w₂).intervalIntegrable 0
    have hsplit : ∀ x y, ∫ t in x..y, remEnergy E l t w₁ w₂ =
        (∫ t in (0 : ℝ)..y, remEnergy E l t w₁ w₂) - ∫ t in (0 : ℝ)..x, remEnergy E l t w₁ w₂ := fun x y => by
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        ((continuous_remEnergy w₁ w₂).intervalIntegrable (μ := volume) 0 x)
        ((continuous_remEnergy w₁ w₂).intervalIntegrable (μ := volume) x y)
      linarith
    have hfn_eq : (fun n => ∫ t in an n..bn n, remEnergy E l t w₁ w₂) =
        fun n => (∫ t in (0 : ℝ)..bn n, remEnergy E l t w₁ w₂) - ∫ t in (0 : ℝ)..an n, remEnergy E l t w₁ w₂ :=
      funext fun n => hsplit (an n) (bn n)
    rw [hfn_eq, hsplit a b]
    exact (hprim.continuousAt.tendsto.comp (hb_lim.mono_right nhdsWithin_le_nhds)).sub
      (hprim.continuousAt.tendsto.comp (ha_lim.mono_right nhdsWithin_le_nhds))
  refine tendsto_nhds_unique hL_lim (hR_lim.congr fun n => ?_)
  symm
  exact hinner (an n) (bn n) (by dsimp [an]; linarith [(hstep_bd n).1])
    (by dsimp [an, bn]; linarith [(hstep_bd n).2]) (by dsimp [bn]; linarith [(hstep_bd n).1])

/-- `gramInnerFn hl w₁ w₂` is `C¹` on `(0, l)` with exact derivative `-2 * remEnergy E l t w₁ w₂`! -/
lemma hasDerivAt_gramInnerFn {k : ℕ} {E l : ℝ} (hl : 0 < l) {O : Set (SlabPoint k)}
    (w₁ w₂ : SlabSol k E l O) {t : ℝ} (ht : t ∈ Set.Ioo 0 l) :
    HasDerivAt (gramInnerFn hl w₁ w₂) (-2 * remEnergy E l t w₁ w₂) t := by
  have hev : gramInnerFn hl w₁ w₂ =ᶠ[𝓝 t]
      fun s => gramInnerFn hl w₁ w₂ 0 + (-2 * ∫ x in (0 : ℝ)..s, remEnergy E l x w₁ w₂) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    have h := gramInnerFn_sub_eq hl w₁ w₂ le_rfl hs.1.le hs.2.le
    linarith
  have hd : HasDerivAt (fun s => gramInnerFn hl w₁ w₂ 0 + (-2 * ∫ x in (0 : ℝ)..s, remEnergy E l x w₁ w₂))
      (-2 * remEnergy E l t w₁ w₂) t := by
    have h1 := intervalIntegral.integral_hasDerivAt_right
      ((continuous_remEnergy w₁ w₂).intervalIntegrable 0 t)
      ((continuous_remEnergy w₁ w₂).stronglyMeasurableAtFilter volume (𝓝 t))
      (continuous_remEnergy w₁ w₂).continuousAt
    simpa using (h1.const_mul (-2 : ℝ)).const_add (gramInnerFn hl w₁ w₂ 0)
  exact hd.congr_of_eventuallyEq hev

/-- Slice Fubini identity for `solVal`: `∫_{(a, b) × ℝ^k} (solVal w)² = ∫_a^b gramInnerFn w w x dx`. -/
lemma integral_solVal_sq_eq_integral_gramInnerFn {k : ℕ} {E l : ℝ} (hl : 0 < l)
    {O : Set (SlabPoint k)} (w : SlabSol k E l O) {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hbl : b ≤ l) :
    ∫ p in Set.Ioo a b ×ˢ (Set.univ : Set (Euc k)), ((solVal w : SlabPoint k → ℝ) p) ^ 2 =
      ∫ x in Set.Ioo a b, gramInnerFn hl w w x := by
  let S : Set (SlabPoint k) := Set.Ioo a b ×ˢ (Set.univ : Set (Euc k))
  have hS : MeasurableSet S := measurableSet_Ioo.prod MeasurableSet.univ
  have hnorm_S : ∀ f : EndComparison.L2Slab k,
      ‖restrL2Slab S hS f‖ ^ 2 = ∫ p in S, ((f : SlabPoint k → ℝ) p) ^ 2 := fun f => by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_indicator hS]
    refine integral_congr_ae ?_
    filter_upwards [restrL2Slab_coeFn S hS f] with p hp
    simp only [RCLike.inner_apply, conj_trivial]; rw [hp]
    by_cases hmem : p ∈ S
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, sq]
    · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem, mul_zero]
  -- Prove for general u ∈ H10Space by approximating u with v_n ∈ SlabTestFn!
  have hseq : ∀ m : ℕ, ∃ v : SlabTestFn k (slabInterior l O), ‖toH10 v - w.u‖ < 1 / ((m : ℝ) + 1) := by
    intro m
    have hd := UniformSpace.Completion.denseRange_coe (α := SlabTestFn k (slabInterior l O))
    obtain ⟨_, ⟨v, rfl⟩, hv⟩ := Metric.mem_closure_iff.mp (hd.closure_eq ▸ Set.mem_univ w.u)
      (1 / ((m : ℝ) + 1)) (by positivity)
    exact ⟨v, by simpa [toH10, dist_eq_norm, norm_sub_rev] using hv⟩
  choose v hv using hseq
  have hv_lim : Tendsto (fun m => toH10 (v m)) atTop (𝓝 w.u) := by
    rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun m hm => ?_⟩; rw [dist_eq_norm]
    exact (hv m).trans (by
      have h1 : 1 / ((m : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
      have h2 : 1 / ε < (N : ℝ) + 1 := lt_trans hN (by linarith)
      exact h1.trans_lt ((div_lt_iff₀ (by positivity)).mpr (by have := (div_lt_iff₀ hε).mp h2; linarith)))
  -- LHS converges along v m
  have hL_lim : Tendsto (fun m => ‖restrL2Slab S hS ((eta_memLp w).toLp w.eta + EndComparison.toL2SlabCLM k l O (toH10 (v m)))‖ ^ 2)
      atTop (𝓝 (∫ p in S, ((solVal w : SlabPoint k → ℝ) p) ^ 2)) := by
    rw [← hnorm_S (solVal w)]
    exact (((restrL2Slab S hS).continuous.comp
      (continuous_const.add (EndComparison.toL2SlabCLM k l O).continuous)).norm.pow 2).continuousAt.tendsto.comp hv_lim
  -- For each m, ‖restrL2Slab ...‖² = ∫_{Ioo a b} ‖eta(x) + testTraceAt x (v m)‖² dx
  have heq_m : ∀ m : ℕ,
      ‖restrL2Slab S hS ((eta_memLp w).toLp w.eta + EndComparison.toL2SlabCLM k l O (toH10 (v m)))‖ ^ 2 =
      ∫ x in Set.Ioo a b, ∫ y : Euc k, (w.eta (x, y) + (v m).toFun (x, y)) ^ 2 := by
    intro m
    let F : SlabPoint k → ℝ := fun p => w.eta p + (v m).toFun p
    have hF_cd : ContDiff ℝ (∞ : WithTop ℕ∞) F := w.eta_cd.add (v m).contDiff
    have hF_cs : HasCompactSupport F := w.eta_cs.add (v m).hasCompactSupport
    rw [hnorm_S]
    have h1 : ∫ p in S, (((eta_memLp w).toLp w.eta + EndComparison.toL2SlabCLM k l O (toH10 (v m)) : EndComparison.L2Slab k) p) ^ 2 =
        ∫ p in S, (F p) ^ 2 := by
      refine setIntegral_congr_ae hS ?_
      filter_upwards [Lp.coeFn_add ((eta_memLp w).toLp w.eta) (EndComparison.toL2SlabCLM k l O (toH10 (v m))),
        MemLp.coeFn_toLp (eta_memLp w), EndComparison.toL2SlabCLM_toH10 (v m)] with p hadd he hv' _
      rw [hadd, Pi.add_apply, he, hv']
    rw [h1, ← integral_indicator hS, Measure.volume_eq_prod]
    have hF2_int : Integrable (S.indicator fun p : SlabPoint k => (F p) ^ 2) :=
      ((hF_cd.continuous.pow 2).integrable_of_hasCompactSupport (by simpa [sq] using hF_cs.mul_right)).indicator hS
    rw [MeasureTheory.integral_prod _ hF2_int, ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    by_cases hx : x ∈ Set.Ioo a b
    · rw [Set.indicator_of_mem hx]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      change S.indicator (fun p : SlabPoint k => (F p) ^ 2) (x, y) = (F (x, y)) ^ 2
      rw [Set.indicator_of_mem (show (x, y) ∈ S from ⟨hx, trivial⟩)]
    · rw [Set.indicator_of_notMem hx]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
      change S.indicator (fun p : SlabPoint k => (F p) ^ 2) (x, y) = 0
      rw [Set.indicator_of_notMem (show (x, y) ∉ S from fun h => hx h.1)]
  -- RHS converges along v m by uniform bound on ‖traceAtCLM x (toH10 (v m) - w.u)‖ ≤ √l ‖toH10 (v m) - w.u‖!
  have hR_lim : Tendsto (fun m => ∫ x in Set.Ioo a b, ∫ y : Euc k, (w.eta (x, y) + (v m).toFun (x, y)) ^ 2)
      atTop (𝓝 (∫ x in Set.Ioo a b, gramInnerFn hl w w x)) := by
    obtain ⟨C0, hC0⟩ := w.eta_cd.continuous.bounded_above_of_compact_support w.eta_cs
    set Ky := Prod.snd '' tsupport w.eta
    have hKy_cpt : IsCompact Ky := w.eta_cs.image continuous_snd
    set M_eta := max C0 0 * Real.sqrt (volume Ky).toReal
    have hMe : ∀ x : ℝ, ‖(eta_slice_memLp x w).toLp (fun y => w.eta (x, y))‖ ≤ M_eta := fun x => by
      have hsq : ‖(eta_slice_memLp x w).toLp (fun y => w.eta (x, y))‖ ^ 2 ≤ M_eta ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        have hae : (fun y : Euc k => ⟪((eta_slice_memLp x w).toLp (fun y => w.eta (x, y)) : Euc k → ℝ) y,
            ((eta_slice_memLp x w).toLp (fun y => w.eta (x, y)) : Euc k → ℝ) y⟫) =ᵐ[volume]
            fun y => (w.eta (x, y)) ^ 2 := by
          filter_upwards [MemLp.coeFn_toLp (eta_slice_memLp x w)] with y hy
          rw [hy]; simp [RCLike.inner_apply, sq]
        rw [integral_congr_ae hae]
        have hdom : Integrable (Ky.indicator fun _ : Euc k => max C0 0 ^ 2) :=
          (integrableOn_const hKy_cpt.measure_lt_top.ne).integrable_indicator hKy_cpt.isClosed.measurableSet
        calc ∫ y : Euc k, (w.eta (x, y)) ^ 2
            ≤ ∫ y : Euc k, Ky.indicator (fun _ => max C0 0 ^ 2) y := by
              refine integral_mono (((eta_slice_memLp x w).integrable_mul (eta_slice_memLp x w)).congr
                (Eventually.of_forall fun _ => (sq _).symm)) hdom fun y => ?_
              by_cases hy : y ∈ Ky
              · rw [Set.indicator_of_mem hy, ← sq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) ((hC0 (x, y)).trans (le_max_left _ _)) 2
              · rw [Set.indicator_of_notMem hy]
                have h0 : w.eta (x, y) = 0 := by by_contra hne; exact hy ⟨(x, y), subset_tsupport w.eta hne, rfl⟩
                simp [h0]
          _ = (volume Ky).toReal * max C0 0 ^ 2 := by
              rw [integral_indicator_const _ hKy_cpt.isClosed.measurableSet, smul_eq_mul, Measure.real]
          _ = M_eta ^ 2 := by dsimp [M_eta]; rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]; ring
      nlinarith [norm_nonneg ((eta_slice_memLp x w).toLp (fun y => w.eta (x, y))),
        show 0 ≤ M_eta by dsimp [M_eta]; positivity]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun _ => (M_eta + Real.sqrt l * (‖w.u‖ + 1)) ^ 2) ?_
      (integrableOn_const measure_Ioo_lt_top.ne) ?_ ?_
    · intro m
      let F : SlabPoint k → ℝ := fun p => w.eta p + (v m).toFun p
      have hF_cd : ContDiff ℝ (∞ : WithTop ℕ∞) F := w.eta_cd.add (v m).contDiff
      have hF_cs : HasCompactSupport F := w.eta_cs.add (v m).hasCompactSupport
      obtain ⟨CF, hCF⟩ := hF_cd.continuous.bounded_above_of_compact_support hF_cs
      set KyF := Prod.snd '' tsupport F
      have hKyF_cpt : IsCompact KyF := hF_cs.image continuous_snd
      have hc : Continuous (fun x : ℝ => ∫ y : Euc k, (F (x, y)) ^ 2) := by
        refine MeasureTheory.continuous_of_dominated
          (bound := KyF.indicator (fun _ => max CF 0 ^ 2)) ?_ ?_
          ((integrableOn_const hKyF_cpt.measure_lt_top.ne).integrable_indicator hKyF_cpt.isClosed.measurableSet) ?_
        · intro x; exact ((hF_cd.continuous.comp (continuous_const.prodMk continuous_id)).pow 2).aestronglyMeasurable
        · intro x; refine Eventually.of_forall fun y => ?_
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          by_cases hy : y ∈ KyF
          · rw [Set.indicator_of_mem hy, ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) ((hCF (x, y)).trans (le_max_left _ _)) 2
          · rw [Set.indicator_of_notMem hy]
            have h0 : F (x, y) = 0 := by by_contra hne; exact hy ⟨(x, y), subset_tsupport F hne, rfl⟩
            simp [h0]
        · refine Eventually.of_forall fun y => (hF_cd.continuous.comp (continuous_id.prodMk continuous_const)).pow 2
      exact hc.aestronglyMeasurable.restrict
    · intro m
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hxI : 0 ≤ x ∧ x ≤ l := ⟨ha0.trans hx.1.le, hx.2.le.trans hbl⟩
      have hnorm_eq : ∫ y : Euc k, (w.eta (x, y) + (v m).toFun (x, y)) ^ 2 =
          ‖(eta_slice_memLp x w).toLp (fun y => w.eta (x, y)) +
            SobolevTrace.traceAtCLM hl O hxI.1 hxI.2 (toH10 (v m))‖ ^ 2 := by
        rw [traceAtCLM_toH10, ← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add ((eta_slice_memLp x w).toLp _) (SobolevTrace.testTraceAt x (v m)),
          MemLp.coeFn_toLp (eta_slice_memLp x w), testTraceAt_coeFn x (v m)] with y ha he hv'
        simp only [RCLike.inner_apply, conj_trivial]; rw [ha, Pi.add_apply, he, hv', sq]
      rw [hnorm_eq, Real.norm_of_nonneg (sq_nonneg _)]
      have hvm_le : ‖toH10 (v m)‖ ≤ ‖w.u‖ + 1 := by
        have h1 : ‖toH10 (v m) - w.u‖ < 1 := (hv m).trans_le (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by positivity))
        have h2 := norm_sub_norm_le (toH10 (v m)) w.u
        linarith
      have htr : ‖SobolevTrace.traceAtCLM hl O hxI.1 hxI.2 (toH10 (v m))‖ ≤ Real.sqrt l * (‖w.u‖ + 1) :=
        (traceAtCLM_norm_le hl hxI.1 hxI.2 _).trans
          (mul_le_mul (Real.sqrt_le_sqrt hxI.2) hvm_le (norm_nonneg _) (Real.sqrt_nonneg l))
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (add_le_add (hMe x) htr)) 2
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hxI : 0 ≤ x ∧ x ≤ l := ⟨ha0.trans hx.1.le, hx.2.le.trans hbl⟩
      have hnorm_eq : ∀ m, ∫ y : Euc k, (w.eta (x, y) + (v m).toFun (x, y)) ^ 2 =
          ‖(eta_slice_memLp x w).toLp (fun y => w.eta (x, y)) +
            SobolevTrace.traceAtCLM hl O hxI.1 hxI.2 (toH10 (v m))‖ ^ 2 := fun m => by
        rw [traceAtCLM_toH10, ← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add ((eta_slice_memLp x w).toLp _) (SobolevTrace.testTraceAt x (v m)),
          MemLp.coeFn_toLp (eta_slice_memLp x w), testTraceAt_coeFn x (v m)] with y ha he hv'
        simp only [RCLike.inner_apply, conj_trivial]; rw [ha, Pi.add_apply, he, hv', sq]
      simp_rw [hnorm_eq]
      rw [gramInnerFn_eq hl w w hxI.1 hxI.2, real_inner_self_eq_norm_sq]
      exact ((tendsto_const_nhds.add
        ((SobolevTrace.traceAtCLM hl O hxI.1 hxI.2).continuous.tendsto w.u |>.comp hv_lim)).norm).pow 2
  exact tendsto_nhds_unique hL_lim (hR_lim.congr fun m => (heq_m m).symm)

/-- **IMS localization uniqueness**: if `solTraceAt t w = 0` for some `t ∈ (0, l)`, then
`solTraceAt s w = 0` for EVERY `s ∈ [t, l]`! -/
lemma solTraceAt_eq_zero_above {k : ℕ} {E l : ℝ} (hl : 0 < l) (hE : E < Real.pi ^ 2 / l ^ 2)
    {O : Set (SlabPoint k)} (w : SlabSol k E l O) {t : ℝ} (ht : t ∈ Set.Ioo 0 l)
    (ht0 : solTraceAt hl w ht.1.le ht.2.le = 0) :
    ∀ {s : ℝ} (hs1 : t ≤ s) (hs2 : s ≤ l), solTraceAt hl w (ht.1.le.trans hs1) hs2 = 0 := by
  obtain ⟨c_coer, hc_pos, hcoer⟩ := SobolevSlab.energyForm_isCoercive (k := k) (O := O) hl hE
  obtain ⟨Mχ, hMχ_nn, hMχ⟩ : ∃ M ≥ 0, ∀ x : ℝ, |deriv Real.smoothTransition x| ≤ M := by
    have hcont := (EndComparison.contDiff_smoothTransition_infty.of_le
      (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).continuous_deriv le_rfl
    obtain ⟨C, hC⟩ := (isCompact_Icc.image hcont.abs).bddAbove
    refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
    by_cases hx0 : x < 0
    · have hev : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (Iio_mem_nhds hx0) fun y hy => Real.smoothTransition.zero_of_nonpos hy.le
      rw [hev.deriv_eq, deriv_const, abs_zero]; exact le_max_right _ _
    · by_cases hx1 : 1 < x
      · have hev : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
          Filter.eventually_of_mem (Ioi_mem_nhds hx1) fun y hy => Real.smoothTransition.one_of_one_le hy.le
        rw [hev.deriv_eq, deriv_const, abs_zero]; exact le_max_right _ _
      · exact (hC ⟨x, ⟨not_lt.mp hx0, not_lt.mp hx1⟩, rfl⟩).trans (le_max_left _ _)
  -- Step 1: IMS bound for any δ > 0 with 2 * δ < l - t
  have hIMS : ∀ (δ : ℝ) (hδ : 0 < δ) (_h2δ : 2 * δ < l - t),
      c_coer * ‖mulCutoffSol hl (fun x => Real.smoothTransition ((x - t) / δ - 1))
        (EndComparison.contDiff_smoothTransition_infty.comp (((contDiff_id.sub contDiff_const).div_const δ).sub contDiff_const))
        ht.1 (fun x hx => Real.smoothTransition.zero_of_nonpos (by
          have : (x - t) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
          linarith)) w‖ ^ 2 ≤
      2 * Mχ ^ 2 * ∫ p in Set.Ioo t (t + 2 * δ) ×ˢ (Set.univ : Set (Euc k)),
        ((solPdT w : SlabPoint k → ℝ) p) ^ 2 := by
    intro δ hδ h2δ
    let χ : ℝ → ℝ := fun x => Real.smoothTransition ((x - t) / δ - 1)
    have hχ_cd : ContDiff ℝ (∞ : WithTop ℕ∞) χ :=
      EndComparison.contDiff_smoothTransition_infty.comp
        (((contDiff_id.sub contDiff_const).div_const δ).sub contDiff_const)
    have hχ0 : ∀ x ≤ t, χ x = 0 := fun x hx =>
      Real.smoothTransition.zero_of_nonpos (by
        have : (x - t) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le; linarith)
    let χ2 : ℝ → ℝ := fun x => (χ x) ^ 2
    have hχ2_cd : ContDiff ℝ (∞ : WithTop ℕ∞) χ2 := hχ_cd.pow 2
    have hχ20 : ∀ x ≤ t, χ2 x = 0 := fun x hx => by simp [χ2, hχ0 x hx]
    set v := mulCutoffSol hl χ hχ_cd ht.1 hχ0 w
    have hco : c_coer * ‖v‖ ^ 2 ≤ energyForm k E l O v v := by
      have h1 := hcoer v; nlinarith [h1]
    have hweq := weakEq_mulCutoffSol hl χ2 hχ2_cd ht.1 hχ20 w w
    obtain ⟨hv_val, hv_t, hv_y⟩ := mulCutoffSol_weakDerivs hl χ hχ_cd ht.1 hχ0 w
    let S0 : Set (SlabPoint k) := Set.Ioo 0 l ×ˢ (Set.univ : Set (Euc k))
    have hS0 : MeasurableSet S0 := measurableSet_Ioo.prod MeasurableSet.univ
    have hderiv_χ : ∀ x : ℝ, deriv χ x = deriv Real.smoothTransition ((x - t) / δ - 1) / δ := fun x => by
      have h1 : HasDerivAt (fun s => (s - t) / δ - 1) (1 / δ) x := by
        simpa using (((hasDerivAt_id x).sub_const t).div_const δ).sub_const 1
      have h2 : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition ((x - t) / δ - 1)) ((x - t) / δ - 1) :=
        ((EndComparison.contDiff_smoothTransition_infty.of_le
          (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).differentiable one_ne_zero _).hasDerivAt
      have hc : HasDerivAt χ (deriv Real.smoothTransition ((x - t) / δ - 1) * (1 / δ)) x := by
        simpa [χ, Function.comp_def] using h2.comp x h1
      rw [hc.deriv]; ring
    have hderiv_χ2 : ∀ x : ℝ, deriv χ2 x = 2 * χ x * deriv χ x := fun x => by
      have h1 : HasDerivAt χ (deriv χ x) x :=
        ((hχ_cd.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).differentiable one_ne_zero x).hasDerivAt
      have h2 : HasDerivAt χ2 (2 * (χ x) ^ (2 - 1) * deriv χ x) x := h1.pow 2
      rw [h2.deriv]; ring
    have hχ'_bd : ∀ x : ℝ, |deriv χ x| ≤ Mχ / δ := fun x => by
      rw [hderiv_χ, abs_div, abs_of_pos hδ]
      exact div_le_div_of_nonneg_right (hMχ _) hδ.le
    have hEv_eq : energyForm k E l O v v =
        ∫ p in S0, (deriv χ p.1) ^ 2 * ((solVal w : SlabPoint k → ℝ) p) ^ 2 := by
      rw [energyForm_eq_weakInner]
      have hv_zero : ∀ᵐ p ∂volume, p ∉ S0 →
          (EndComparison.toL2SlabCLM k l O v : SlabPoint k → ℝ) p = 0 ∧
          (weakPdT k l O v : SlabPoint k → ℝ) p = 0 ∧
          (∀ i : Fin k, (weakPdY k l O i v : SlabPoint k → ℝ) p = 0) := by
        filter_upwards [EndComparison.toL2SlabCLM_zero_outside v, weakPdT_zero_outside v,
          ae_all_iff.mpr fun i => weakPdY_zero_outside i v] with p h1 h2 h3 hpS
        have hpG : p ∉ slabInterior l O := fun hG => hpS ⟨hG.2.1, trivial⟩
        exact ⟨h1 hpG, h2 hpG, fun i => h3 i hpG⟩
      have hEv_int : ⟪weakPdT k l O v, weakPdT k l O v⟫ +
          (∑ i : Fin k, ⟪weakPdY k l O i v, weakPdY k l O i v⟫) -
          E * ⟪EndComparison.toL2SlabCLM k l O v, EndComparison.toL2SlabCLM k l O v⟫ =
          ∫ p in S0, ((weakPdT k l O v : SlabPoint k → ℝ) p * (weakPdT k l O v : SlabPoint k → ℝ) p +
            (∑ i : Fin k, (weakPdY k l O i v : SlabPoint k → ℝ) p * (weakPdY k l O i v : SlabPoint k → ℝ) p) -
            E * ((EndComparison.toL2SlabCLM k l O v : SlabPoint k → ℝ) p * (EndComparison.toL2SlabCLM k l O v : SlabPoint k → ℝ) p)) := by
        rw [← integral_indicator hS0]
        simp only [L2.inner_def, RCLike.inner_apply, conj_trivial]
        have h1 := integrable_L2_mul (weakPdT k l O v) (weakPdT k l O v)
        have h2 := integrable_finset_sum_v Finset.univ fun i _ => integrable_L2_mul (weakPdY k l O i v) (weakPdY k l O i v)
        have h3 := (integrable_L2_mul (EndComparison.toL2SlabCLM k l O v) (EndComparison.toL2SlabCLM k l O v)).const_mul E
        rw [← integral_finset_sum_v Finset.univ fun i _ => integrable_L2_mul (weakPdY k l O i v) (weakPdY k l O i v),
          ← integral_const_mul, integral_add_sub h1 h2 h3]
        refine integral_congr_ae ?_
        filter_upwards [hv_zero] with p hp0
        by_cases hpS : p ∈ S0
        · rw [Set.indicator_of_mem hpS]
        · obtain ⟨h1', h2', h3'⟩ := hp0 hpS
          rw [Set.indicator_of_notMem hpS, h1', h2']
          have hsum : ∑ i : Fin k, (weakPdY k l O i v : SlabPoint k → ℝ) p * (weakPdY k l O i v : SlabPoint k → ℝ) p = 0 :=
            Finset.sum_eq_zero fun i _ => by rw [h3' i, mul_zero]
          rw [hsum]; ring
      rw [hEv_int]
      have hχ2_bd : ∀ x : ℝ, |χ2 x| ≤ 1 := fun x => by
        rw [abs_of_nonneg (sq_nonneg _)]
        nlinarith [Real.smoothTransition.nonneg ((x - t) / δ - 1), Real.smoothTransition.le_one ((x - t) / δ - 1)]
      have hI1 : IntegrableOn (fun p : SlabPoint k =>
          χ2 p.1 * ((solPdT w : SlabPoint k → ℝ) p * (solPdT w : SlabPoint k → ℝ) p +
            (∑ i : Fin k, (solPdY i w : SlabPoint k → ℝ) p * (solPdY i w : SlabPoint k → ℝ) p) -
            E * ((solVal w : SlabPoint k → ℝ) p * (solVal w : SlabPoint k → ℝ) p))) S0 := by
        refine (integrable_remEnergy_density w w).norm.integrableOn.mono'
          (((hχ2_cd.continuous.comp continuous_fst).aestronglyMeasurable.mul
            (integrable_remEnergy_density w w).aestronglyMeasurable).restrict) ?_
        filter_upwards [ae_restrict_mem hS0] with p _
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (hχ2_bd p.1)
      have hI2 : IntegrableOn (fun p : SlabPoint k =>
          deriv χ2 p.1 * ((solVal w : SlabPoint k → ℝ) p * (solPdT w : SlabPoint k → ℝ) p)) S0 := by
        have hprod := integrable_L2_mul (solVal w) (solPdT w)
        refine (hprod.norm.const_mul (2 * Mχ / δ)).integrableOn.mono'
          (((((hχ2_cd.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).continuous_deriv le_rfl).comp
            continuous_fst).aestronglyMeasurable.mul hprod.aestronglyMeasurable).restrict) ?_
        filter_upwards [ae_restrict_mem hS0] with p _
        rw [Real.norm_eq_abs, abs_mul, hderiv_χ2, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
          abs_of_nonneg (Real.smoothTransition.nonneg _)]
        have hle : 2 * χ p.1 * |deriv χ p.1| ≤ 2 * Mχ / δ := by
          have h1 : χ p.1 ≤ 1 := Real.smoothTransition.le_one _
          have h2 := hχ'_bd p.1
          calc 2 * χ p.1 * |deriv χ p.1| ≤ 2 * 1 * (Mχ / δ) := by gcongr
            _ = 2 * Mχ / δ := by ring
        exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)
      have hI3 : IntegrableOn (fun p : SlabPoint k =>
          (deriv χ p.1) ^ 2 * ((solVal w : SlabPoint k → ℝ) p) ^ 2) S0 := by
        have hv2 := integrable_L2_sq (solVal w)
        refine (hv2.norm.const_mul ((Mχ / δ) ^ 2)).integrableOn.mono'
          (((((hχ_cd.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).continuous_deriv le_rfl).pow 2 |>.comp
            continuous_fst).aestronglyMeasurable.mul hv2.aestronglyMeasurable).restrict) ?_
        filter_upwards [ae_restrict_mem hS0] with p _
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hχ'_bd p.1) 2
      have hcongr : ∫ p in S0, ((weakPdT k l O v : SlabPoint k → ℝ) p * (weakPdT k l O v : SlabPoint k → ℝ) p +
            (∑ i : Fin k, (weakPdY k l O i v : SlabPoint k → ℝ) p * (weakPdY k l O i v : SlabPoint k → ℝ) p) -
            E * ((EndComparison.toL2SlabCLM k l O v : SlabPoint k → ℝ) p * (EndComparison.toL2SlabCLM k l O v : SlabPoint k → ℝ) p)) =
          ∫ p in S0,
            ((χ2 p.1 * ((solPdT w : SlabPoint k → ℝ) p * (solPdT w : SlabPoint k → ℝ) p +
              (∑ i : Fin k, (solPdY i w : SlabPoint k → ℝ) p * (solPdY i w : SlabPoint k → ℝ) p) -
              E * ((solVal w : SlabPoint k → ℝ) p * (solVal w : SlabPoint k → ℝ) p)) +
            deriv χ2 p.1 * ((solVal w : SlabPoint k → ℝ) p * (solPdT w : SlabPoint k → ℝ) p)) +
            (deriv χ p.1) ^ 2 * ((solVal w : SlabPoint k → ℝ) p) ^ 2) := by
        refine setIntegral_congr_ae hS0 ?_
        filter_upwards [hv_val, hv_t, ae_all_iff.mpr hv_y] with p h1 h2 h3 _
        rw [h1, h2, hderiv_χ2]
        have hsum : ∑ i : Fin k, (weakPdY k l O i v : SlabPoint k → ℝ) p * (weakPdY k l O i v : SlabPoint k → ℝ) p =
            (χ p.1) ^ 2 * ∑ i : Fin k, (solPdY i w : SlabPoint k → ℝ) p * (solPdY i w : SlabPoint k → ℝ) p := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by rw [h3 i]; ring
        rw [hsum]; dsimp only [χ2]; ring
      rw [hcongr, integral_add_add hI1 hI2 hI3, hweq, zero_add]
    have hsupp_χ' : ∀ x : ℝ, x ∉ Set.Ioo (t + δ) (t + 2 * δ) → deriv χ x = 0 := by
      intro x hx
      rw [hderiv_χ]
      by_cases hx1 : x ≤ t + δ
      · have hle : (x - t) / δ - 1 ≤ 0 := by
          have : (x - t) / δ ≤ 1 := (div_le_one hδ).mpr (by linarith); linarith
        have h0 : deriv Real.smoothTransition ((x - t) / δ - 1) = 0 := by
          rcases lt_or_eq_of_le hle with hlt | heq
          · have hev : Real.smoothTransition =ᶠ[𝓝 ((x - t) / δ - 1)] fun _ => (0 : ℝ) :=
              Filter.eventually_of_mem (Iio_mem_nhds hlt) fun y hy => Real.smoothTransition.zero_of_nonpos hy.le
            rw [hev.deriv_eq, deriv_const]
          · rw [heq]
            have hcont_d := (EndComparison.contDiff_smoothTransition_infty.of_le
              (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).continuous_deriv le_rfl
            have hlim : Tendsto (deriv Real.smoothTransition) (𝓝[<] 0) (𝓝 0) :=
              tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun y (hy : y < 0) => by
                have hev : Real.smoothTransition =ᶠ[𝓝 y] fun _ => (0 : ℝ) :=
                  Filter.eventually_of_mem (Iio_mem_nhds hy) fun z hz => Real.smoothTransition.zero_of_nonpos hz.le
                rw [hev.deriv_eq, deriv_const])
            exact tendsto_nhds_unique (hcont_d.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hlim
        simp [h0]
      · push Not at hx1
        have hx2 : t + 2 * δ ≤ x := not_lt.mp (fun h => hx ⟨hx1, h⟩)
        have hge : 1 ≤ (x - t) / δ - 1 := by
          have : 2 ≤ (x - t) / δ := (le_div_iff₀ hδ).mpr (by linarith); linarith
        have h0 : deriv Real.smoothTransition ((x - t) / δ - 1) = 0 := by
          rcases lt_or_eq_of_le hge with hlt | heq
          · have hev : Real.smoothTransition =ᶠ[𝓝 ((x - t) / δ - 1)] fun _ => (1 : ℝ) :=
              Filter.eventually_of_mem (Ioi_mem_nhds hlt) fun y hy => Real.smoothTransition.one_of_one_le hy.le
            rw [hev.deriv_eq, deriv_const]
          · rw [← heq]
            have hcont_d := (EndComparison.contDiff_smoothTransition_infty.of_le
              (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).continuous_deriv le_rfl
            have hlim : Tendsto (deriv Real.smoothTransition) (𝓝[>] 1) (𝓝 0) :=
              tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun y (hy : 1 < y) => by
                have hev : Real.smoothTransition =ᶠ[𝓝 y] fun _ => (1 : ℝ) :=
                  Filter.eventually_of_mem (Ioi_mem_nhds hy) fun z hz => Real.smoothTransition.one_of_one_le hz.le
                rw [hev.deriv_eq, deriv_const])
            exact tendsto_nhds_unique (hcont_d.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hlim
        simp [h0]
    have hEv_le : ∫ p in S0, (deriv χ p.1) ^ 2 * ((solVal w : SlabPoint k → ℝ) p) ^ 2 ≤
        (Mχ / δ) ^ 2 * ∫ p in Set.Ioo (t + δ) (t + 2 * δ) ×ˢ (Set.univ : Set (Euc k)),
          ((solVal w : SlabPoint k → ℝ) p) ^ 2 := by
      have hv2_int := integrable_L2_sq (solVal w)
      rw [← integral_const_mul, ← integral_indicator hS0,
        ← integral_indicator (measurableSet_Ioo.prod MeasurableSet.univ)]
      refine integral_mono ?_ ((hv2_int.const_mul _).indicator (measurableSet_Ioo.prod MeasurableSet.univ)) fun p => ?_
      · refine ((hv2_int.norm.const_mul ((Mχ / δ) ^ 2)).indicator hS0).mono' ?_ (Eventually.of_forall fun p => ?_)
        · exact ((((hχ_cd.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).continuous_deriv le_rfl).pow 2 |>.comp
            continuous_fst).aestronglyMeasurable.mul hv2_int.aestronglyMeasurable).indicator hS0
        · by_cases hp : p ∈ S0
          · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp, Real.norm_of_nonneg (by positivity),
              Real.norm_of_nonneg (sq_nonneg _)]
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hχ'_bd p.1) 2
          · simp [hp]
      · by_cases hp : p ∈ Set.Ioo (t + δ) (t + 2 * δ) ×ˢ (Set.univ : Set (Euc k))
        · have hpS0 : p ∈ S0 := ⟨⟨by linarith [ht.1, hp.1.1], by linarith [hp.1.2]⟩, trivial⟩
          rw [Set.indicator_of_mem hpS0, Set.indicator_of_mem hp]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hχ'_bd p.1) 2
        · have hnotx : p.1 ∉ Set.Ioo (t + δ) (t + 2 * δ) := fun hx => hp ⟨hx, trivial⟩
          rw [Set.indicator_of_notMem hp]
          by_cases hpS0 : p ∈ S0
          · rw [Set.indicator_of_mem hpS0, hsupp_χ' p.1 hnotx]; simp
          · rw [Set.indicator_of_notMem hpS0]
    have htr_le : ∀ x ∈ Set.Ioo (t + δ) (t + 2 * δ),
        gramInnerFn hl w w x ≤
          (2 * δ) * ∫ p in Set.Ioo t (t + 2 * δ) ×ˢ (Set.univ : Set (Euc k)),
            ((solPdT w : SlabPoint k → ℝ) p) ^ 2 := by
      intro x hx
      have hx0 : 0 ≤ x := by linarith [ht.1, hx.1]
      have hxl : x ≤ l := by linarith [hx.2]
      rw [gramInnerFn_eq hl w w hx0 hxl, real_inner_self_eq_norm_sq]
      have h1 := solTraceAt_norm_sub_sq_le hl w ht.1.le (by linarith [hx.1] : t ≤ x) hxl
      rw [ht0, sub_zero] at h1
      have h2 : ∫ p in Set.Ioo t x ×ˢ (Set.univ : Set (Euc k)), ((solPdT w : SlabPoint k → ℝ) p) ^ 2 ≤
          ∫ p in Set.Ioo t (t + 2 * δ) ×ˢ (Set.univ : Set (Euc k)), ((solPdT w : SlabPoint k → ℝ) p) ^ 2 :=
        setIntegral_mono_set (integrable_L2_sq (solPdT w)).integrableOn
          (Eventually.of_forall fun _ => sq_nonneg _)
          (Eventually.of_forall fun p hp => ⟨⟨hp.1.1, hp.1.2.trans hx.2⟩, trivial⟩)
      calc ‖solTraceAt hl w hx0 hxl‖ ^ 2
          ≤ (x - t) * ∫ p in Set.Ioo t x ×ˢ (Set.univ : Set (Euc k)), ((solPdT w : SlabPoint k → ℝ) p) ^ 2 := h1
        _ ≤ (2 * δ) * ∫ p in Set.Ioo t (t + 2 * δ) ×ˢ (Set.univ : Set (Euc k)), ((solPdT w : SlabPoint k → ℝ) p) ^ 2 :=
            mul_le_mul (by linarith [hx.2]) h2 (integral_nonneg fun _ => sq_nonneg _) (by positivity)
    have hint_tr_le : ∫ x in Set.Ioo (t + δ) (t + 2 * δ), gramInnerFn hl w w x ≤
        δ * ((2 * δ) * ∫ p in Set.Ioo t (t + 2 * δ) ×ˢ (Set.univ : Set (Euc k)),
          ((solPdT w : SlabPoint k → ℝ) p) ^ 2) := by
      have hInt_g : IntegrableOn (gramInnerFn hl w w) (Set.Ioo (t + δ) (t + 2 * δ)) :=
        ((continuousOn_gramInnerFn hl w w).mono
          (Set.Icc_subset_Icc (by linarith [ht.1]) (by linarith))).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
      calc ∫ x in Set.Ioo (t + δ) (t + 2 * δ), gramInnerFn hl w w x
          ≤ ∫ _x in Set.Ioo (t + δ) (t + 2 * δ),
              (2 * δ) * ∫ p in Set.Ioo t (t + 2 * δ) ×ˢ (Set.univ : Set (Euc k)),
                ((solPdT w : SlabPoint k → ℝ) p) ^ 2 :=
            setIntegral_mono_on hInt_g (integrableOn_const measure_Ioo_lt_top.ne) measurableSet_Ioo htr_le
        _ = δ * ((2 * δ) * ∫ p in Set.Ioo t (t + 2 * δ) ×ˢ (Set.univ : Set (Euc k)),
              ((solPdT w : SlabPoint k → ℝ) p) ^ 2) := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
              show t + 2 * δ - (t + δ) = δ by ring, ENNReal.toReal_ofReal hδ.le]
    calc c_coer * ‖v‖ ^ 2
        ≤ energyForm k E l O v v := hco
      _ = ∫ p in S0, (deriv χ p.1) ^ 2 * ((solVal w : SlabPoint k → ℝ) p) ^ 2 := hEv_eq
      _ ≤ (Mχ / δ) ^ 2 * ∫ p in Set.Ioo (t + δ) (t + 2 * δ) ×ˢ (Set.univ : Set (Euc k)),
            ((solVal w : SlabPoint k → ℝ) p) ^ 2 := hEv_le
      _ = (Mχ / δ) ^ 2 * ∫ x in Set.Ioo (t + δ) (t + 2 * δ), gramInnerFn hl w w x := by
            rw [integral_solVal_sq_eq_integral_gramInnerFn hl w (by linarith [ht.1]) (by linarith) (by linarith)]
      _ ≤ (Mχ / δ) ^ 2 * (δ * ((2 * δ) * ∫ p in Set.Ioo t (t + 2 * δ) ×ˢ (Set.univ : Set (Euc k)),
            ((solPdT w : SlabPoint k → ℝ) p) ^ 2)) :=
          mul_le_mul_of_nonneg_left hint_tr_le (sq_nonneg _)
      _ = 2 * Mχ ^ 2 * ∫ p in Set.Ioo t (t + 2 * δ) ×ˢ (Set.univ : Set (Euc k)),
            ((solPdT w : SlabPoint k → ℝ) p) ^ 2 := by field_simp [hδ.ne']
  -- Step 2: For any s ∈ (t, l), send δ → 0⁺!
  intro s hs1 hs2
  rcases eq_or_lt_of_le hs1 with rfl | hts
  · exact ht0
  rcases eq_or_lt_of_le hs2 with rfl | hsl
  · exact solTraceAt_top hl w
  have hbound_s : ∀ (δ : ℝ) (_hδ : 0 < δ) (_h2δ : 2 * δ < s - t),
      ‖solTraceAt hl w (ht.1.le.trans hs1) hs2‖ ^ 2 ≤
        (l / c_coer) * (2 * Mχ ^ 2 * ∫ p in Set.Ioo t (t + 2 * δ) ×ˢ (Set.univ : Set (Euc k)),
          ((solPdT w : SlabPoint k → ℝ) p) ^ 2) := by
    intro δ hδ h2δ
    let χ : ℝ → ℝ := fun x => Real.smoothTransition ((x - t) / δ - 1)
    have hχ_cd : ContDiff ℝ (∞ : WithTop ℕ∞) χ :=
      EndComparison.contDiff_smoothTransition_infty.comp
        (((contDiff_id.sub contDiff_const).div_const δ).sub contDiff_const)
    have hχ0 : ∀ x ≤ t, χ x = 0 := fun x hx =>
      Real.smoothTransition.zero_of_nonpos (by
        have : (x - t) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le; linarith)
    have hχs : χ s = 1 :=
      Real.smoothTransition.one_of_one_le (by have : 2 ≤ (s - t) / δ := (le_div_iff₀ hδ).mpr (by linarith); linarith)
    set v := mulCutoffSol hl χ hχ_cd ht.1 hχ0 w
    have htr_eq : SobolevTrace.traceAtCLM hl O (ht.1.le.trans hs1) hs2 v =
        solTraceAt hl w (ht.1.le.trans hs1) hs2 := by
      have hmul_tr : ∀ u : H10Space k l O,
          SobolevTrace.traceAtCLM hl O (ht.1.le.trans hs1) hs2 (mulHeightH10 hl O χ hχ_cd u) =
          χ s • SobolevTrace.traceAtCLM hl O (ht.1.le.trans hs1) hs2 u := by
        intro u
        induction u using UniformSpace.Completion.induction_on with
        | hp =>
          exact isClosed_eq
            ((SobolevTrace.traceAtCLM hl O (ht.1.le.trans hs1) hs2).continuous.comp
              (mulHeightH10 hl O χ hχ_cd).continuous)
            ((continuous_const_smul (χ s)).comp (SobolevTrace.traceAtCLM hl O (ht.1.le.trans hs1) hs2).continuous)
        | ih v₀ =>
          change SobolevTrace.traceAtCLM hl O (ht.1.le.trans hs1) hs2 (mulHeightH10 hl O χ hχ_cd (toH10 v₀)) =
            χ s • SobolevTrace.traceAtCLM hl O (ht.1.le.trans hs1) hs2 (toH10 v₀)
          rw [mulHeightH10_toH10, traceAtCLM_toH10, traceAtCLM_toH10]
          ext1
          filter_upwards [testTraceAt_coeFn s (mulHeightTestFn χ hχ_cd v₀),
            Lp.coeFn_smul (χ s) (SobolevTrace.testTraceAt s v₀), testTraceAt_coeFn s v₀] with y h1' h2' h3'
          rw [h1', h2', Pi.smul_apply, smul_eq_mul, h3']; rfl
      dsimp only [v, mulCutoffSol]
      rw [map_add, hmul_tr w.u, hχs, one_smul, traceAtCLM_toH10]
      congr 1
      ext1
      filter_upwards [testTraceAt_coeFn s (mulCutoffEta hl χ hχ_cd ht.1 hχ0 w),
        MemLp.coeFn_toLp (eta_slice_memLp s w)] with y h1' h2'
      rw [h1', h2']; simp [mulCutoffEta, hχs]
    rw [← htr_eq]
    have htr_norm : ‖SobolevTrace.traceAtCLM hl O (ht.1.le.trans hs1) hs2 v‖ ^ 2 ≤ l * ‖v‖ ^ 2 := by
      have h1 := traceAtCLM_norm_le hl (ht.1.le.trans hs1) hs2 v
      have hsq : ‖SobolevTrace.traceAtCLM hl O (ht.1.le.trans hs1) hs2 v‖ ^ 2 ≤ s * ‖v‖ ^ 2 := by
        calc ‖SobolevTrace.traceAtCLM hl O (ht.1.le.trans hs1) hs2 v‖ ^ 2
            ≤ (Real.sqrt s * ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
          _ = s * ‖v‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt (ht.1.le.trans hs1)]
      exact hsq.trans (mul_le_mul_of_nonneg_right hs2 (sq_nonneg _))
    have hims := hIMS δ hδ (by linarith)
    have hv_le : ‖v‖ ^ 2 ≤ (2 * Mχ ^ 2 * ∫ p in Set.Ioo t (t + 2 * δ) ×ˢ (Set.univ : Set (Euc k)),
        ((solPdT w : SlabPoint k → ℝ) p) ^ 2) / c_coer :=
      (le_div_iff₀' hc_pos).mpr hims
    calc ‖SobolevTrace.traceAtCLM hl O (ht.1.le.trans hs1) hs2 v‖ ^ 2
        ≤ l * ‖v‖ ^ 2 := htr_norm
      _ ≤ l * ((2 * Mχ ^ 2 * ∫ p in Set.Ioo t (t + 2 * δ) ×ˢ (Set.univ : Set (Euc k)),
            ((solPdT w : SlabPoint k → ℝ) p) ^ 2) / c_coer) := mul_le_mul_of_nonneg_left hv_le hl.le
      _ = (l / c_coer) * (2 * Mχ ^ 2 * ∫ p in Set.Ioo t (t + 2 * δ) ×ˢ (Set.univ : Set (Euc k)),
            ((solPdT w : SlabPoint k → ℝ) p) ^ 2) := by ring
  let δn : ℕ → ℝ := fun n => (s - t) / (4 * ((n : ℝ) + 1))
  have hlim0 : Tendsto (fun n : ℕ => ∫ p in Set.Ioo t (t + 2 * δn n) ×ˢ (Set.univ : Set (Euc k)),
      ((solPdT w : SlabPoint k → ℝ) p) ^ 2) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _p : SlabPoint k, (0 : ℝ) := by simp
    rw [h0]
    have hrew : (fun n : ℕ => ∫ p in Set.Ioo t (t + 2 * δn n) ×ˢ (Set.univ : Set (Euc k)),
        ((solPdT w : SlabPoint k → ℝ) p) ^ 2) =
        fun n => ∫ p : SlabPoint k, (Set.Ioo t (t + 2 * δn n) ×ˢ (Set.univ : Set (Euc k))).indicator
          (fun p => ((solPdT w : SlabPoint k → ℝ) p) ^ 2) p := by
      ext n; exact (integral_indicator (measurableSet_Ioo.prod MeasurableSet.univ)).symm
    rw [hrew]
    have hpdt_int := integrable_L2_sq (solPdT w)
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun p => ((solPdT w : SlabPoint k → ℝ) p) ^ 2) ?_ hpdt_int ?_ ?_
    · intro n; exact hpdt_int.aestronglyMeasurable.indicator (measurableSet_Ioo.prod MeasurableSet.univ)
    · intro n; refine Eventually.of_forall fun p => ?_
      by_cases hp : p ∈ Set.Ioo t (t + 2 * δn n) ×ˢ (Set.univ : Set (Euc k))
      · rw [Set.indicator_of_mem hp, Real.norm_of_nonneg (sq_nonneg _)]
      · rw [Set.indicator_of_notMem hp, norm_zero]; exact sq_nonneg _
    · refine Eventually.of_forall fun p => ?_
      by_cases hgt : t < p.1
      · have hδ_zero : Tendsto δn atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 4)
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        obtain ⟨N, hN⟩ := (hδ_zero.eventually (gt_mem_nhds (by linarith : 0 < (p.1 - t) / 2))).exists_forall_of_atTop
        refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
        have hnot : p ∉ Set.Ioo t (t + 2 * δn n) ×ˢ (Set.univ : Set (Euc k)) := fun h => by
          have := hN n hn; linarith [h.1.2]
        simp [hnot]
      · refine tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ => ?_
        have hnot : p ∉ Set.Ioo t (t + 2 * δn n) ×ˢ (Set.univ : Set (Euc k)) := fun h => hgt h.1.1
        simp [hnot]
  have hle0 : ‖solTraceAt hl w (ht.1.le.trans hs1) hs2‖ ^ 2 ≤ 0 := by
    have hrhs : Tendsto (fun n : ℕ => (l / c_coer) * (2 * Mχ ^ 2 *
        ∫ p in Set.Ioo t (t + 2 * δn n) ×ˢ (Set.univ : Set (Euc k)),
          ((solPdT w : SlabPoint k → ℝ) p) ^ 2)) atTop (𝓝 0) := by
      simpa using (hlim0.const_mul (2 * Mχ ^ 2)).const_mul (l / c_coer)
    refine ge_of_tendsto hrhs (Eventually.of_forall fun n => ?_)
    have hδpos : 0 < δn n := by dsimp [δn]; positivity
    have h2δ : 2 * δn n < s - t := by
      dsimp [δn]
      have h1 : (4 : ℝ) ≤ 4 * ((n : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have h2 : (s - t) / (4 * ((n : ℝ) + 1)) ≤ (s - t) / 4 := by gcongr
      linarith
    exact hbound_s (δn n) hδpos h2δ
  have hn0 : ‖solTraceAt hl w (ht.1.le.trans hs1) hs2‖ = 0 := by
    nlinarith [norm_nonneg (solTraceAt hl w (ht.1.le.trans hs1) hs2)]
  exact norm_eq_zero.mp hn0


/-- Cauchy–Schwarz on a thin boundary strip `(l - ε, l) × ℝ^k` for a plane function `φ ∈ L²(ℝ^k)`
and a slab function `vL ∈ L²(ℝ × ℝ^k)`. -/
lemma boundary_CS_plane {k : ℕ} {l ε : ℝ} (hε : 0 < ε)
    (φ : Euc k → ℝ) (hφ_mem : MemLp φ 2 (volume : Measure (Euc k))) (vL : EndComparison.L2Slab k) :
    IntegrableOn (fun p : SlabPoint k => φ p.2 * (vL : SlabPoint k → ℝ) p)
      (Set.Ioo (l - ε) l ×ˢ (Set.univ : Set (Euc k))) ∧
    ∫ p in Set.Ioo (l - ε) l ×ˢ (Set.univ : Set (Euc k)), |φ p.2 * (vL : SlabPoint k → ℝ) p| ≤
      Real.sqrt ε * ‖hφ_mem.toLp φ‖ * ‖vL‖ := by
  let Sε : Set (SlabPoint k) := Set.Ioo (l - ε) l ×ˢ (Set.univ : Set (Euc k))
  have hSε : MeasurableSet Sε := measurableSet_Ioo.prod MeasurableSet.univ
  have hprod_mem : MemLp (Sε.indicator fun p : SlabPoint k => φ p.2) 2 (volume : Measure (SlabPoint k)) := by
    rw [Measure.volume_eq_prod]
    have hm : AEStronglyMeasurable (Sε.indicator fun p : SlabPoint k => φ p.2)
        ((volume : Measure ℝ).prod (volume : Measure (Euc k))) :=
      (hφ_mem.aestronglyMeasurable.comp_snd (μ := (volume : Measure ℝ))).indicator hSε
    rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num),
      eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) hm]
    simp only [ENNReal.toReal_ofNat]
    rw [lintegral_prod _ (hm.enorm.pow_const _)]
    have hφ_fin : ∫⁻ y : Euc k, ‖φ y‖ₑ ^ (2 : ℝ) < ⊤ := by
      have := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) hφ_mem.aestronglyMeasurable).mp
        ((memLp_iff_eLpNorm_of_ne_zero (by norm_num)).mp hφ_mem)
      simpa only [ENNReal.toReal_ofNat] using this
    have hrew : ∀ x : ℝ, ∫⁻ y : Euc k, ‖Sε.indicator (fun p : SlabPoint k => φ p.2) (x, y)‖ₑ ^ (2 : ℝ) =
        (Set.Ioo (l - ε) l).indicator (fun _ => ∫⁻ y : Euc k, ‖φ y‖ₑ ^ (2 : ℝ)) x := fun x => by
      by_cases hx : x ∈ Set.Ioo (l - ε) l
      · rw [Set.indicator_of_mem hx]; refine lintegral_congr fun y => by simp [Sε, hx]
      · rw [Set.indicator_of_notMem hx]
        have h0 : ∀ y : Euc k, ‖Sε.indicator (fun p : SlabPoint k => φ p.2) (x, y)‖ₑ ^ (2 : ℝ) = 0 := fun y => by
          simp [Sε, hx]
        simp [h0]
    simp_rw [hrew]; rw [lintegral_indicator_const measurableSet_Ioo]
    exact ENNReal.mul_lt_top hφ_fin measure_Ioo_lt_top
  have hInt_Sε : IntegrableOn (fun p : SlabPoint k => φ p.2 * (vL : SlabPoint k → ℝ) p) Sε :=
    ((hprod_mem.integrable_mul (Lp.memLp vL)).integrableOn (s := Sε)).congr_fun
      (fun p hp => by simp [hp]) hSε
  refine ⟨hInt_Sε, ?_⟩
  have hnorm_φS : ‖hprod_mem.toLp _‖ = Real.sqrt ε * ‖hφ_mem.toLp φ‖ := by
    have hsq : ‖hprod_mem.toLp _‖ ^ 2 = (Real.sqrt ε * ‖hφ_mem.toLp φ‖) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def, mul_pow, Real.sq_sqrt hε.le,
        ← real_inner_self_eq_norm_sq, L2.inner_def]
      have hae1 : (fun p : SlabPoint k => ⟪(hprod_mem.toLp _ : SlabPoint k → ℝ) p, (hprod_mem.toLp _ : SlabPoint k → ℝ) p⟫) =ᵐ[volume]
          fun p => (Set.Ioo (l - ε) l).indicator (fun _ => (1 : ℝ)) p.1 * (φ p.2 * φ p.2) := by
        filter_upwards [MemLp.coeFn_toLp hprod_mem] with p hp
        simp only [RCLike.inner_apply, conj_trivial]; rw [hp]
        by_cases hx : p.1 ∈ Set.Ioo (l - ε) l
        · rw [Set.indicator_of_mem (show p ∈ Sε from ⟨hx, trivial⟩), Set.indicator_of_mem hx, one_mul]
        · rw [Set.indicator_of_notMem (show p ∉ Sε from fun h => hx h.1), Set.indicator_of_notMem hx, mul_zero, zero_mul]
      have hae2 : (fun y : Euc k => ⟪(hφ_mem.toLp φ : Euc k → ℝ) y, (hφ_mem.toLp φ : Euc k → ℝ) y⟫) =ᵐ[volume]
          fun y => φ y * φ y := by
        filter_upwards [MemLp.coeFn_toLp hφ_mem] with y hy
        simp only [RCLike.inner_apply, conj_trivial]; rw [hy]
      rw [integral_congr_ae hae1, integral_congr_ae hae2, Measure.volume_eq_prod,
        integral_prod_mul (f := (Set.Ioo (l - ε) l).indicator (fun _ : ℝ => (1 : ℝ)))
          (g := fun y : Euc k => φ y * φ y),
        integral_indicator_const _ measurableSet_Ioo, smul_eq_mul, Measure.real,
        Real.volume_Ioo, sub_sub_cancel, ENNReal.toReal_ofReal hε.le, mul_one]
    nlinarith [norm_nonneg (hprod_mem.toLp _), mul_nonneg (Real.sqrt_nonneg ε) (norm_nonneg (hφ_mem.toLp φ))]
  have habs_mem1 : MemLp (fun p => |Sε.indicator (fun q : SlabPoint k => φ q.2) p|) 2 volume := hprod_mem.abs
  have habs_mem2 : MemLp (fun p => |(vL : SlabPoint k → ℝ) p|) 2 volume := (Lp.memLp vL).abs
  have hcs := abs_real_inner_le_norm (habs_mem1.toLp _) (habs_mem2.toLp _)
  have hinner : ⟪habs_mem1.toLp _, habs_mem2.toLp _⟫ = ∫ p in Sε, |φ p.2 * (vL : SlabPoint k → ℝ) p| := by
    rw [L2.inner_def, ← integral_indicator hSε]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp habs_mem1, MemLp.coeFn_toLp habs_mem2] with p h1 h2
    simp only [RCLike.inner_apply, conj_trivial]; rw [h1, h2]
    by_cases hp : p ∈ Sε
    · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp, abs_mul, mul_comm]
    · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp, abs_zero, mul_zero]
  have hn1 : ‖habs_mem1.toLp _‖ = ‖hprod_mem.toLp _‖ := by
    have hsq : ‖habs_mem1.toLp _‖ ^ 2 = ‖hprod_mem.toLp _‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp habs_mem1, MemLp.coeFn_toLp hprod_mem] with p h1 h2
      simp only [RCLike.inner_apply, conj_trivial]; rw [h1, h2, ← sq, ← sq, sq_abs]
    nlinarith [norm_nonneg (habs_mem1.toLp _), norm_nonneg (hprod_mem.toLp _)]
  have hn2 : ‖habs_mem2.toLp _‖ = ‖vL‖ := by
    have hsq : ‖habs_mem2.toLp _‖ ^ 2 = ‖vL‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp habs_mem2] with p h1
      simp only [RCLike.inner_apply, conj_trivial]; rw [h1, ← sq, ← sq, sq_abs]
    nlinarith [norm_nonneg (habs_mem2.toLp _), norm_nonneg vL]
  rw [hinner, abs_of_nonneg (setIntegral_nonneg hSε fun _ _ => abs_nonneg _), hn1, hn2, hnorm_φS] at hcs
  exact hcs

/-- Boundary FTC for `u ∈ H¹₀(G)` paired against `g ∈ C_c^∞(S_l)` on `(l - ε, l) × ℝ^k`:
`-∫_{(l - ε, l) × ℝ^k} g(y) ∂_t u(t, y) = ⟪g, traceAt(l - ε) u⟫`. -/
lemma boundary_FTC_u {k : ℕ} {l : ℝ} (hl : 0 < l) {O : Set (SlabPoint k)}
    (g : TestFnPlane k (sectionAt O l)) {ε : ℝ} (hε : 0 < ε) (hεl : ε ≤ l)
    (u : H10Space k l O) :
    -(∫ p in Set.Ioo (l - ε) l ×ˢ (Set.univ : Set (Euc k)),
        g.toFun p.2 * (weakPdT k l O u : SlabPoint k → ℝ) p) =
      ⟪(toL2Section g : L2Plane k), SobolevTrace.traceAtCLM hl O (t := l - ε) (by linarith) (by linarith) u⟫ := by
  let Sε : Set (SlabPoint k) := Set.Ioo (l - ε) l ×ˢ (Set.univ : Set (Euc k))
  have hSε : MeasurableSet Sε := measurableSet_Ioo.prod MeasurableSet.univ
  have hg_Sε_memLp : MemLp (Sε.indicator (fun p : SlabPoint k => g.toFun p.2)) 2 (volume : Measure (SlabPoint k)) := by
    have h2 : MemLp g.toFun 2 (volume : Measure (Euc k)) :=
      g.contDiff.continuous.memLp_of_hasCompactSupport g.hasCompactSupport
    rw [Measure.volume_eq_prod]
    have hm : AEStronglyMeasurable (Sε.indicator (fun p : SlabPoint k => g.toFun p.2))
        ((volume : Measure ℝ).prod (volume : Measure (Euc k))) :=
      (g.contDiff.continuous.comp continuous_snd).aestronglyMeasurable.indicator hSε
    rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num),
      eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) hm]
    simp only [ENNReal.toReal_ofNat]
    rw [lintegral_prod _ (hm.enorm.pow_const _)]
    have hg_fin : ∫⁻ y : Euc k, ‖g.toFun y‖ₑ ^ (2 : ℝ) < ⊤ := by
      have := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) h2.aestronglyMeasurable).mp
        ((memLp_iff_eLpNorm_of_ne_zero (by norm_num)).mp h2)
      simpa only [ENNReal.toReal_ofNat] using this
    have hrew : ∀ x : ℝ, ∫⁻ y : Euc k, ‖Sε.indicator (fun p : SlabPoint k => g.toFun p.2) (x, y)‖ₑ ^ (2 : ℝ) =
        (Set.Ioo (l - ε) l).indicator (fun _ => ∫⁻ y : Euc k, ‖g.toFun y‖ₑ ^ (2 : ℝ)) x := fun x => by
      by_cases hx : x ∈ Set.Ioo (l - ε) l
      · rw [Set.indicator_of_mem hx]; refine lintegral_congr fun y => by simp [Sε, hx]
      · rw [Set.indicator_of_notMem hx]
        have h0 : ∀ y : Euc k, ‖Sε.indicator (fun p : SlabPoint k => g.toFun p.2) (x, y)‖ₑ ^ (2 : ℝ) = 0 := fun y => by
          simp [Sε, hx]
        simp [h0]
    simp_rw [hrew]; rw [lintegral_indicator_const measurableSet_Ioo]
    exact ENNReal.mul_lt_top hg_fin measure_Ioo_lt_top
  let gSε : EndComparison.L2Slab k := hg_Sε_memLp.toLp _
  have hL_eq : ∀ z : H10Space k l O,
      -(∫ p in Sε, g.toFun p.2 * (weakPdT k l O z : SlabPoint k → ℝ) p) = -⟪gSε, weakPdT k l O z⟫ := fun z => by
    congr 1
    rw [L2.inner_def, ← integral_indicator hSε]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp hg_Sε_memLp] with p hp
    have hg' : (gSε : SlabPoint k → ℝ) p = Sε.indicator (fun q : SlabPoint k => g.toFun q.2) p := hp
    simp only [RCLike.inner_apply, conj_trivial]; rw [hg']
    by_cases hmem : p ∈ Sε
    · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, mul_comm]
    · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem, mul_zero]
  rw [hL_eq u]
  induction u using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_eq (Continuous.neg (continuous_const.inner (weakPdT k l O).continuous))
      (continuous_const.inner (SobolevTrace.traceAtCLM hl O (t := l - ε) (by linarith) (by linarith)).continuous)
  | ih v =>
    change -⟪gSε, weakPdT k l O (toH10 v)⟫ =
      ⟪(toL2Section g : L2Plane k), SobolevTrace.traceAtCLM hl O (t := l - ε) (by linarith) (by linarith) (toH10 v)⟫
    rw [← hL_eq (toH10 v), traceAtCLM_toH10, L2.inner_def]
    have hR : ∫ y : Euc k, ⟪((toL2Section g : L2Plane k) : Euc k → ℝ) y,
        (SobolevTrace.testTraceAt (l - ε) v : Euc k → ℝ) y⟫ =
        ∫ y : Euc k, g.toFun y * v.toFun (l - ε, y) := by
      refine integral_congr_ae ?_
      filter_upwards [EndOperators.toL2Section_coeFn g, testTraceAt_coeFn (l - ε) v] with y hg' hv'
      simp only [RCLike.inner_apply, conj_trivial]
      change (SobolevTrace.testTraceAt (l - ε) v : Euc k → ℝ) y * ((toL2Section g : L2Section k (sectionAt O l)) : Euc k → ℝ) y = _
      rw [hg', hv', mul_comm]
    rw [hR]
    have hL : ∫ p in Sε, g.toFun p.2 * (weakPdT k l O (toH10 v) : SlabPoint k → ℝ) p =
        ∫ p in Sε, g.toFun p.2 * pdT v.toFun p :=
      setIntegral_congr_ae hSε ((weakPdT_toH10 v).mono fun p hp _ => by rw [hp])
    rw [hL]
    have hInt_p : Integrable (Sε.indicator fun p : SlabPoint k => g.toFun p.2 * pdT v.toFun p) :=
      (((g.contDiff.continuous.comp continuous_snd).mul (test_pdT_cont v)).integrable_of_hasCompactSupport
        (test_pdT_cs v).mul_left).indicator hSε
    rw [← integral_indicator hSε, Measure.volume_eq_prod, MeasureTheory.integral_prod_symm _ hInt_p,
      ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    have hv1 := v.contDiff.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)
    have hdu : ∀ s, HasDerivAt (fun x => v.toFun (x, y)) (pdT v.toFun (s, y)) s := fun s => by
      have hline : HasDerivAt (fun x : ℝ => (x, y)) ((1 : ℝ), (0 : Euc k)) s :=
        (hasDerivAt_id s).prodMk (hasDerivAt_const s y)
      exact (hv1.differentiable one_ne_zero (s, y)).hasFDerivAt.comp_hasDerivAt s hline
    have hvl : v.toFun (l, y) = 0 := by
      by_contra hne; exact lt_irrefl l (v.tsupport_subset (subset_tsupport v.toFun hne)).2.1.2
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hdu s)
      (((test_pdT_cont v).comp (continuous_id.prodMk continuous_const)).intervalIntegrable (l - ε) l)
    rw [hvl, zero_sub, intervalIntegral.integral_of_le (by linarith), MeasureTheory.integral_Ioc_eq_integral_Ioo] at hFTC
    have hrew : ∫ x : ℝ, Sε.indicator (fun p : SlabPoint k => g.toFun p.2 * pdT v.toFun p) (x, y) =
        g.toFun y * ∫ x in Set.Ioo (l - ε) l, pdT v.toFun (x, y) := by
      rw [← integral_const_mul, ← integral_indicator measurableSet_Ioo]
      congr 1; ext x; by_cases hx : x ∈ Set.Ioo (l - ε) l <;> simp [Sε, hx]
    rw [hrew, hFTC]; ring

/-- **Boundary normal-derivative limit without elliptic regularity**:
for any `f ∈ C_c^∞(S_0)` with solution `w = η₀ + u₀` and any `g ∈ C_c^∞(S_l)`,
`(1 / ε) ⟪g, w(l - ε)⟫ → ⟪g, T f⟫` as `ε → 0⁺`! -/
lemma boundary_trace_tendsto_transmissionOp {k : ℕ} (hk : 1 ≤ k) {E l : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) {O : Set (SlabPoint k)} (hO : IsBoundedOpenSlab k l O)
    (f : TestFnPlane k (sectionAt O 0)) (w : SlabSol k E l O) (hw0 : ∀ y, w.eta (0, y) = f.toFun y)
    (g : TestFnPlane k (sectionAt O l)) :
    Tendsto (fun ε : ℝ => (1 / ε) * ⟪(toL2Section g : L2Plane k),
        if h : 0 ≤ l - ε ∧ l - ε ≤ l then solTraceAt hl w h.1 h.2 else 0⟫)
      (𝓝[>] 0) (𝓝 ⟪toL2Section g, transmissionOp k E l O (toL2Section f)⟫) := by
  have hsubO : ({l} : Set ℝ) ×ˢ tsupport g.toFun ⊆ O := by
    rintro ⟨t, y⟩ ⟨ht, hy⟩; rw [Set.mem_singleton_iff] at ht; subst ht; exact g.tsupport_subset hy
  obtain ⟨U, V, hUo, hVo, hlU, hKV, hUVO⟩ :=
    generalized_tube_lemma isCompact_singleton g.hasCompactSupport hO.1 hsubO
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hUo l (hlU rfl)
  set ε₀ : ℝ := min (r / 4) (l / 4)
  have hε₀_pos : 0 < ε₀ := lt_min (by positivity) (by positivity)
  have hε₀_le_r4 : ε₀ ≤ r / 4 := min_le_left _ _
  have hε₀_le_l4 : ε₀ ≤ l / 4 := min_le_right _ _
  let ζ : ℝ → ℝ := fun t => 1 - Real.smoothTransition ((t - (l + ε₀ / 2)) / (ε₀ / 2))
  have hζ_cd : ContDiff ℝ (∞ : WithTop ℕ∞) ζ :=
    contDiff_const.sub (EndComparison.contDiff_smoothTransition_infty.comp
      ((contDiff_id.sub contDiff_const).div_const (ε₀ / 2)))
  have hζ_one : ∀ t ≤ l + ε₀ / 2, ζ t = 1 := fun t ht => by
    have hnp : (t - (l + ε₀ / 2)) / (ε₀ / 2) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    simp [ζ, Real.smoothTransition.zero_of_nonpos hnp]
  have hζ_zero : ∀ t ≥ l + ε₀, ζ t = 0 := fun t ht => by
    have hge1 : 1 ≤ (t - (l + ε₀ / 2)) / (ε₀ / 2) := (one_le_div (by positivity)).mpr (by linarith)
    simp [ζ, Real.smoothTransition.one_of_one_le hge1]
  have hg1 := g.contDiff.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)
  have hgy_mem : ∀ i : Fin k, MemLp (fun y : Euc k => fderiv ℝ g.toFun y (EuclideanSpace.single i 1)) 2 volume := fun i =>
    ((hg1.continuous_fderiv one_ne_zero).clm_apply continuous_const).memLp_of_hasCompactSupport
      (HasCompactSupport.comp_left (g.hasCompactSupport.fderiv ℝ)
        (g := fun L : Euc k →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) rfl)
  have hg_mem : MemLp g.toFun 2 (volume : Measure (Euc k)) :=
    g.contDiff.continuous.memLp_of_hasCompactSupport g.hasCompactSupport
  set Cg : ℝ := (∑ i : Fin k, ‖(hgy_mem i).toLp _‖ * ‖weakPdY k l O i w.u‖) +
      |E| * ‖hg_mem.toLp g.toFun‖ * ‖EndComparison.toL2SlabCLM k l O w.u‖
  have hCg_nn : 0 ≤ Cg := by
    refine add_nonneg (Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (mul_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg (hg_mem.toLp g.toFun))) (norm_nonneg _))
  have hdiff_le : ∀ (ε : ℝ) (hε : 0 < ε) (hεlt : ε < ε₀),
      |⟪toL2Section g, transmissionOp k E l O (toL2Section f)⟫ -
        (1 / ε) * ⟪(toL2Section g : L2Plane k),
          solTraceAt hl w (t := l - ε) (by linarith [hε₀_le_l4]) (by linarith)⟫| ≤
      Cg * Real.sqrt ε := by
    intro ε hε hεlt
    have hw_eta_zero : ∀ y : Euc k, w.eta (l - ε, y) = 0 := fun y => by
      by_contra hne
      have h1 := w.eta_near0 (l - ε, y) (subset_tsupport w.eta hne)
      linarith [(abs_lt.mp h1).2]
    have htr_u : solTraceAt hl w (t := l - ε) (by linarith) (by linarith) =
        SobolevTrace.traceAtCLM hl O (t := l - ε) (by linarith) (by linarith) w.u := by
      unfold solTraceAt
      have h0 : (eta_slice_memLp (l - ε) w).toLp (fun y => w.eta (l - ε, y)) = 0 := by
        ext1
        filter_upwards [MemLp.coeFn_toLp (eta_slice_memLp (l - ε) w), Lp.coeFn_zero ℝ 2 volume] with y h1 h2
        rw [h1, h2, hw_eta_zero y]; rfl
      rw [h0, zero_add]
    rw [htr_u, ← boundary_FTC_u hl g hε (by linarith) w.u]
    let δn : ℕ → ℝ := fun n => ε / (4 * ((n : ℝ) + 1))
    have hδn_pos : ∀ n, 0 < δn n := fun n => by dsimp [δn]; positivity
    have hδn_lt : ∀ n, 2 * δn n < ε := fun n => by
      dsimp [δn]
      have h1 : (4 : ℝ) ≤ 4 * ((n : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have h2 : ε / (4 * ((n : ℝ) + 1)) ≤ ε / 4 := by gcongr
      linarith
    let βn : ℕ → ℝ → ℝ := fun n s =>
      Real.smoothTransition ((s - (l - ε)) / δn n) * (1 - Real.smoothTransition ((s - (l - δn n)) / δn n))
    let cn : ℕ → ℝ := fun n => ∫ s in (l - ε)..l, βn n s
    have hβn_cd : ∀ n, ContDiff ℝ (∞ : WithTop ℕ∞) (βn n) := fun n =>
      (EndComparison.contDiff_smoothTransition_infty.comp ((contDiff_id.sub contDiff_const).div_const (δn n))).mul
        (contDiff_const.sub (EndComparison.contDiff_smoothTransition_infty.comp
          ((contDiff_id.sub contDiff_const).div_const (δn n))))
    have hβn_bd : ∀ n s, 0 ≤ βn n s ∧ βn n s ≤ 1 := fun n s =>
      ⟨mul_nonneg (Real.smoothTransition.nonneg _) (by linarith [Real.smoothTransition.le_one ((s - (l - δn n)) / δn n)]),
        by nlinarith [Real.smoothTransition.nonneg ((s - (l - ε)) / δn n), Real.smoothTransition.le_one ((s - (l - ε)) / δn n),
          Real.smoothTransition.nonneg ((s - (l - δn n)) / δn n), Real.smoothTransition.le_one ((s - (l - δn n)) / δn n)]⟩
    have hβn_one : ∀ n s, l - ε + δn n ≤ s → s ≤ l - δn n → βn n s = 1 := fun n s h1 h2 => by
      have ha : 1 ≤ (s - (l - ε)) / δn n := (one_le_div (hδn_pos n)).mpr (by linarith)
      have hb : (s - (l - δn n)) / δn n ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (hδn_pos n).le
      simp [βn, Real.smoothTransition.one_of_one_le ha, Real.smoothTransition.zero_of_nonpos hb]
    have hβn_zero_left : ∀ n s, s ≤ l - ε → βn n s = 0 := fun n s h => by
      have ha : (s - (l - ε)) / δn n ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (hδn_pos n).le
      simp [βn, Real.smoothTransition.zero_of_nonpos ha]
    have hβn_zero_right : ∀ n s, l ≤ s → βn n s = 0 := fun n s h => by
      have hb : 1 ≤ (s - (l - δn n)) / δn n := (one_le_div (hδn_pos n)).mpr (by linarith)
      simp [βn, Real.smoothTransition.one_of_one_le hb]
    have hcn_lb : ∀ n, ε - 2 * δn n ≤ cn n := fun n => by
      have hsub : ∫ s in (l - ε + δn n)..(l - δn n), βn n s ≤ cn n := by
        dsimp [cn]
        rw [intervalIntegral.integral_of_le (by linarith [hδn_lt n]),
          intervalIntegral.integral_of_le (by linarith : l - ε ≤ l)]
        exact setIntegral_mono_set ((hβn_cd n).continuous.integrableOn_Ioc)
          (Eventually.of_forall fun s => (hβn_bd n s).1)
          (Eventually.of_forall fun s hs => ⟨by linarith [hs.1, hδn_pos n], by linarith [hs.2, hδn_pos n]⟩)
      have heq1 : ∫ s in (l - ε + δn n)..(l - δn n), βn n s = ε - 2 * δn n := by
        have hcongr : ∫ s in (l - ε + δn n)..(l - δn n), βn n s = ∫ _s in (l - ε + δn n)..(l - δn n), (1 : ℝ) :=
          intervalIntegral.integral_congr fun s hs => by
            rw [Set.uIcc_of_le (by linarith [hδn_lt n])] at hs
            exact hβn_one n s hs.1 hs.2
        rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one]; ring
      linarith
    have hcn_ge : ∀ n, ε / 2 ≤ cn n := fun n => by
      have hδ4 : 2 * δn n ≤ ε / 2 := by
        dsimp [δn]
        have h1 : (4 : ℝ) ≤ 4 * ((n : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have h2 : ε / (4 * ((n : ℝ) + 1)) ≤ ε / 4 := by gcongr
        linarith
      linarith [hcn_lb n]
    have hcn_pos : ∀ n, 0 < cn n := fun n => lt_of_lt_of_le (by positivity) (hcn_ge n)
    have hcn_le : ∀ n, cn n ≤ ε := fun n => by
      calc cn n = ∫ s in (l - ε)..l, βn n s := rfl
        _ ≤ ∫ _s in (l - ε)..l, (1 : ℝ) :=
            intervalIntegral.integral_mono_on (by linarith : l - ε ≤ l)
              ((hβn_cd n).continuous.intervalIntegrable _ _)
              intervalIntegrable_const fun s _ => (hβn_bd n s).2
        _ = ε := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]; ring
    have hcn_lim : Tendsto cn atTop (𝓝 ε) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun n => ε - 2 * δn n) (h := fun _ => ε) ?_ tendsto_const_nhds
        (Eventually.of_forall hcn_lb) (Eventually.of_forall hcn_le)
      have hδ0 : Tendsto δn atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 4)
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      simpa using tendsto_const_nhds.sub (hδ0.const_mul 2)
    let θn : ℕ → ℝ → ℝ := fun n t => (1 / cn n) * ∫ s in (l - ε)..t, βn n s
    have hθn_deriv : ∀ n t, HasDerivAt (θn n) (βn n t / cn n) t := fun n t => by
      have h1 := intervalIntegral.integral_hasDerivAt_right ((hβn_cd n).continuous.intervalIntegrable (l - ε) t)
        ((hβn_cd n).continuous.stronglyMeasurableAtFilter volume (𝓝 t)) (hβn_cd n).continuous.continuousAt
      convert h1.const_mul (1 / cn n) using 1
      ring
    have hθn_cd : ∀ n, ContDiff ℝ (∞ : WithTop ℕ∞) (θn n) := fun n => by
      rw [contDiff_infty]; intro m
      cases m with
      | zero => exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun t => (hθn_deriv n t).continuousAt)
      | succ m =>
        rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
        refine ⟨fun t => (hθn_deriv n t).differentiableAt, by simp, ?_⟩
        have heq : deriv (θn n) = fun t => βn n t / cn n := funext fun t => (hθn_deriv n t).deriv
        rw [heq]; exact ((hβn_cd n).of_le (by simp)).div_const (cn n)
    have hθn_zero : ∀ n t, t ≤ l - ε → θn n t = 0 := fun n t ht => by
      dsimp [θn]
      have h0 : ∀ s ∈ Set.uIcc (l - ε) t, βn n s = 0 := fun s hs => by
        rw [Set.uIcc_of_ge ht] at hs; exact hβn_zero_left n s hs.2
      rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero, mul_zero]
    have hθn_one : ∀ n t, l ≤ t → θn n t = 1 := fun n t ht => by
      dsimp [θn]
      rw [← intervalIntegral.integral_add_adjacent_intervals
        ((hβn_cd n).continuous.intervalIntegrable (l - ε) l)
        ((hβn_cd n).continuous.intervalIntegrable l t)]
      have h0 : ∀ s ∈ Set.uIcc l t, βn n s = 0 := fun s hs => by
        rw [Set.uIcc_of_le ht] at hs; exact hβn_zero_right n s hs.1
      rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero, add_zero]
      exact one_div_mul_cancel (hcn_pos n).ne'
    have hθn_bd : ∀ n t, t ∈ Set.Ioo (l - ε) l → 0 ≤ θn n t ∧ θn n t ≤ 1 := fun n t ht => by
      dsimp [θn]
      constructor
      · exact mul_nonneg (one_div_nonneg.mpr (hcn_pos n).le)
          (intervalIntegral.integral_nonneg ht.1.le fun s _ => (hβn_bd n s).1)
      · rw [one_div_mul_eq_div, div_le_one (hcn_pos n)]
        dsimp [cn]
        rw [intervalIntegral.integral_of_le ht.1.le, intervalIntegral.integral_of_le (by linarith : l - ε ≤ l)]
        exact setIntegral_mono_set ((hβn_cd n).continuous.integrableOn_Ioc)
          (Eventually.of_forall fun s => (hβn_bd n s).1)
          (Eventually.of_forall fun s hs => ⟨hs.1, hs.2.trans ht.2.le⟩)
    let ηn : ℕ → SlabPoint k → ℝ := fun n p => ζ p.1 * θn n p.1 * g.toFun p.2
    have hηn_lift : ∀ n, IsEndLifting k l O l g.toFun (ηn n) := fun n => by
      have hcd : ContDiff ℝ (∞ : WithTop ℕ∞) (ηn n) :=
        ((hζ_cd.comp contDiff_fst).mul ((hθn_cd n).comp contDiff_fst)).mul (g.contDiff.comp contDiff_snd)
      have htsupp : tsupport (ηn n) ⊆ Set.Icc (l - ε) (l + ε₀) ×ˢ tsupport g.toFun := by
        refine closure_minimal ?_ (isClosed_Icc.prod (isClosed_tsupport g.toFun))
        intro ⟨t, y⟩ hne
        have h1 : t ∈ Set.Icc (l - ε) (l + ε₀) := by
          refine ⟨?_, ?_⟩
          · by_contra hlt; push Not at hlt
            apply hne; simp [ηn, hθn_zero n t hlt.le]
          · by_contra hgt; push Not at hgt
            apply hne; simp [ηn, hζ_zero t hgt.le]
        have h2 : g.toFun y ≠ 0 := fun h => hne (by simp [ηn, h])
        exact ⟨h1, subset_tsupport g.toFun h2⟩
      have hcs : HasCompactSupport (ηn n) :=
        HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.prod g.hasCompactSupport)
          (subset_closure.trans htsupp)
      refine ⟨hcd, hcs, ?_, ?_, ?_, ?_⟩
      · intro ⟨t, y⟩ hmem
        obtain ⟨htI, hyK⟩ := htsupp hmem
        have ht_ball : t ∈ Metric.ball l r := by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          exact ⟨by linarith [htI.1], by linarith [htI.2]⟩
        exact hUVO ⟨hr_sub ht_ball, hKV hyK⟩
      · intro y; simp [ηn, hζ_one l (by linarith), hθn_one n l le_rfl]
      · intro y; simp [ηn, hθn_zero n 0 (by linarith)]
      · intro ⟨t, y⟩ hmem
        obtain ⟨htI, _⟩ := htsupp hmem
        rw [abs_lt]; exact ⟨by linarith [htI.1], by linarith [htI.2]⟩
    have hw_lift : IsEndLifting k l O 0 f.toFun w.eta :=
      ⟨w.eta_cd, w.eta_cs, w.eta_supp, hw0, by simpa using w.eta_top, by simpa using w.eta_near0⟩
    let Sε : Set (SlabPoint k) := Set.Ioo (l - ε) l ×ˢ (Set.univ : Set (Euc k))
    have hSε : MeasurableSet Sε := measurableSet_Ioo.prod MeasurableSet.univ
    have hpair_n : ∀ n : ℕ,
        ⟪toL2Section g, transmissionOp k E l O (toL2Section f)⟫ =
          -(∫ p in Sε,
              ((βn n p.1 / cn n) * g.toFun p.2 * (weakPdT k l O w.u : SlabPoint k → ℝ) p +
                (∑ i : Fin k, θn n p.1 * fderiv ℝ g.toFun p.2 (EuclideanSpace.single i 1) *
                  (weakPdY k l O i w.u : SlabPoint k → ℝ) p) -
                E * (θn n p.1 * g.toFun p.2 * (EndComparison.toL2SlabCLM k l O w.u : SlabPoint k → ℝ) p))) := by
      intro n
      let ηn' : SlabTestFn k O := ⟨ηn n, (hηn_lift n).1, (hηn_lift n).2.1, (hηn_lift n).2.2.1⟩
      let uₗ := SobolevTrace.dirichletCorrOf hl hE ηn'
      have huₗ : IsDirichletCorrection k E l O (ηn n) uₗ := SobolevTrace.dirichletCorrOf_spec hl hE ηn'
      set hη_m : MemLp (ηn n) 2 (volume : Measure (SlabPoint k)) :=
        (hηn_lift n).1.continuous.memLp_of_hasCompactSupport (hηn_lift n).2.1
      set hηt_m : MemLp (pdT (ηn n)) 2 (volume : Measure (SlabPoint k)) :=
        ((((hηn_lift n).1.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).continuous_fderiv
          one_ne_zero).clm_apply continuous_const).memLp_of_hasCompactSupport
          (HasCompactSupport.comp_left ((hηn_lift n).2.1.fderiv ℝ)
            (g := fun L : SlabPoint k →L[ℝ] ℝ => L (1, 0)) rfl)
      set hηy_m : ∀ i : Fin k, MemLp (pdY i (ηn n)) 2 (volume : Measure (SlabPoint k)) := fun i =>
        ((((hηn_lift n).1.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).continuous_fderiv
          one_ne_zero).clm_apply continuous_const).memLp_of_hasCompactSupport
          (HasCompactSupport.comp_left ((hηn_lift n).2.1.fderiv ℝ)
            (g := fun L : SlabPoint k →L[ℝ] ℝ => L (0, EuclideanSpace.single i 1)) rfl)
      rw [EndOperators.transmissionOp_spec hk hl hE hO f g w.eta (ηn n) w.u uₗ hw_lift (hηn_lift n) w.corr huₗ,
        SobolevSlab.energyForm_symm,
        isDirichletCorrection_weakInner (hηn_lift n).1 (hηn_lift n).2.1 huₗ w.u hη_m hηt_m hηy_m]
      congr 1
      have hpd_on_Sε : ∀ p ∈ Sε,
          ηn n p = θn n p.1 * g.toFun p.2 ∧
          pdT (ηn n) p = (βn n p.1 / cn n) * g.toFun p.2 ∧
          (∀ i : Fin k, pdY i (ηn n) p = θn n p.1 * fderiv ℝ g.toFun p.2 (EuclideanSpace.single i 1)) := by
        intro p hp
        have hev : ηn n =ᶠ[𝓝 p] fun q : SlabPoint k => θn n q.1 * g.toFun q.2 := by
          have hopen : IsOpen {q : SlabPoint k | q.1 < l + ε₀ / 2} := isOpen_lt continuous_fst continuous_const
          filter_upwards [hopen.mem_nhds (by linarith [hp.1.2] : p.1 < l + ε₀ / 2)] with q hq
          simp [ηn, hζ_one q.1 (le_of_lt hq)]
        have hval : ηn n p = θn n p.1 * g.toFun p.2 := hev.eq_of_nhds
        have hθd : HasFDerivAt (fun q : SlabPoint k => θn n q.1)
            ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (βn n p.1 / cn n)).comp
              (ContinuousLinearMap.fst ℝ ℝ (Euc k))) p :=
          (hθn_deriv n p.1).hasFDerivAt.comp p (ContinuousLinearMap.fst ℝ ℝ (Euc k)).hasFDerivAt
        have hgd : HasFDerivAt (fun q : SlabPoint k => g.toFun q.2)
            ((fderiv ℝ g.toFun p.2).comp (ContinuousLinearMap.snd ℝ ℝ (Euc k))) p :=
          (hg1.differentiable one_ne_zero p.2).hasFDerivAt.comp p (ContinuousLinearMap.snd ℝ ℝ (Euc k)).hasFDerivAt
        have hfd : fderiv ℝ (ηn n) p =
            θn n p.1 • ((fderiv ℝ g.toFun p.2).comp (ContinuousLinearMap.snd ℝ ℝ (Euc k))) +
            g.toFun p.2 • ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (βn n p.1 / cn n)).comp
              (ContinuousLinearMap.fst ℝ ℝ (Euc k))) := by
          rw [hev.fderiv_eq, fderiv_fun_mul hθd.differentiableAt hgd.differentiableAt, hθd.fderiv, hgd.fderiv, add_comm]
        refine ⟨hval, ?_, fun i => ?_⟩
        · simp [pdT, hfd]; ring
        · simp [pdY, hfd]
      have hη_zero_below : ∀ p : SlabPoint k, p.1 < l - ε →
          ηn n p = 0 ∧ pdT (ηn n) p = 0 ∧ (∀ i : Fin k, pdY i (ηn n) p = 0) := by
        intro p hp
        have hopen : IsOpen {q : SlabPoint k | q.1 < l - ε} := isOpen_lt continuous_fst continuous_const
        have hev : ηn n =ᶠ[𝓝 p] fun _ => (0 : ℝ) :=
          Filter.eventually_of_mem (hopen.mem_nhds hp) fun q hq => by simp [ηn, hθn_zero n q.1 (le_of_lt hq)]
        refine ⟨hev.eq_of_nhds, ?_, fun i => ?_⟩
        · simp [pdT, hev.fderiv_eq, fderiv_const_apply]
        · simp [pdY, hev.fderiv_eq, fderiv_const_apply]
      have hnull_eq : ∀ᵐ p : SlabPoint k ∂volume, p.1 ≠ l - ε := by
        rw [ae_iff]
        have heq : {p : SlabPoint k | ¬ p.1 ≠ l - ε} = ({l - ε} : Set ℝ) ×ˢ (Set.univ : Set (Euc k)) := by
          ext ⟨x, y⟩; simp
        rw [heq, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
      simp only [L2.inner_def, RCLike.inner_apply, conj_trivial]
      have hI1 := integrable_L2_mul (hηt_m.toLp (pdT (ηn n))) (weakPdT k l O w.u)
      have hI2 := integrable_finset_sum_v Finset.univ fun i _ =>
        integrable_L2_mul ((hηy_m i).toLp (pdY i (ηn n))) (weakPdY k l O i w.u)
      have hI3 := (integrable_L2_mul (hη_m.toLp (ηn n)) (EndComparison.toL2SlabCLM k l O w.u)).const_mul E
      rw [← integral_finset_sum_v Finset.univ fun i _ =>
          integrable_L2_mul ((hηy_m i).toLp (pdY i (ηn n))) (weakPdY k l O i w.u),
        ← integral_const_mul, integral_add_sub hI1 hI2 hI3, ← integral_indicator hSε]
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp hη_m, MemLp.coeFn_toLp hηt_m,
        ae_all_iff.mpr fun i => MemLp.coeFn_toLp (hηy_m i),
        EndComparison.toL2SlabCLM_zero_outside w.u, weakPdT_zero_outside w.u,
        ae_all_iff.mpr fun i => weakPdY_zero_outside i w.u, hnull_eq]
        with p he het hey hu0 hut0 huy0 hne
      rw [he, het]
      by_cases hp : p ∈ Sε
      · obtain ⟨h1, h2, h3⟩ := hpd_on_Sε p hp
        rw [Set.indicator_of_mem hp, h1, h2]
        have hsum : ∑ i : Fin k, ((hηy_m i).toLp (pdY i (ηn n)) : SlabPoint k → ℝ) p * (weakPdY k l O i w.u : SlabPoint k → ℝ) p =
            ∑ i : Fin k, θn n p.1 * fderiv ℝ g.toFun p.2 (EuclideanSpace.single i 1) * (weakPdY k l O i w.u : SlabPoint k → ℝ) p :=
          Finset.sum_congr rfl fun i _ => by rw [hey i, h3 i]
        rw [hsum]
      · rw [Set.indicator_of_notMem hp]
        by_cases hlt : p.1 < l - ε
        · obtain ⟨h1, h2, h3⟩ := hη_zero_below p hlt
          rw [h1, h2]
          have hsum : ∑ i : Fin k, ((hηy_m i).toLp (pdY i (ηn n)) : SlabPoint k → ℝ) p * (weakPdY k l O i w.u : SlabPoint k → ℝ) p = 0 :=
            Finset.sum_eq_zero fun i _ => by rw [hey i, h3 i, zero_mul]
          rw [hsum]; ring
        · have hpG : p ∉ slabInterior l O := fun hG => by
            have hgt : l - ε < p.1 := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne)
            exact hp ⟨⟨hgt, hG.2.1.2⟩, trivial⟩
          rw [hu0 hpG, hut0 hpG]
          have hsum : ∑ i : Fin k, ((hηy_m i).toLp (pdY i (ηn n)) : SlabPoint k → ℝ) p * (weakPdY k l O i w.u : SlabPoint k → ℝ) p = 0 :=
            Finset.sum_eq_zero fun i _ => by rw [huy0 i hpG, mul_zero]
          rw [hsum]; ring
    have hInt_pdt : IntegrableOn (fun p : SlabPoint k => g.toFun p.2 * (weakPdT k l O w.u : SlabPoint k → ℝ) p) Sε :=
      (boundary_CS_plane (l := l) hε g.toFun hg_mem (weakPdT k l O w.u)).1
    have hrem_n : ∀ n : ℕ,
        |⟪toL2Section g, transmissionOp k E l O (toL2Section f)⟫ +
          ∫ p in Sε, (βn n p.1 / cn n) * (g.toFun p.2 * (weakPdT k l O w.u : SlabPoint k → ℝ) p)| ≤
        Cg * Real.sqrt ε := by
      intro n
      have hI_t : IntegrableOn (fun p : SlabPoint k =>
          (βn n p.1 / cn n) * g.toFun p.2 * (weakPdT k l O w.u : SlabPoint k → ℝ) p) Sε := by
        refine (hInt_pdt.norm.const_mul (1 / cn n)).mono' ?_ ?_
        · exact ((((hβn_cd n).continuous.div_const (cn n)).comp continuous_fst).aestronglyMeasurable.mul
            hInt_pdt.aestronglyMeasurable).congr (Eventually.of_forall fun p => by
              change (βn n p.1 / cn n) * (g.toFun p.2 * (weakPdT k l O w.u : SlabPoint k → ℝ) p) = _; ring)
        · filter_upwards [ae_restrict_mem hSε] with p _
          rw [mul_assoc, Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg (hβn_bd n p.1).1 (hcn_pos n).le),
            Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hβn_bd n p.1).2 (hcn_pos n).le) (abs_nonneg _)
      have hI_y : ∀ i : Fin k, IntegrableOn (fun p : SlabPoint k =>
          θn n p.1 * fderiv ℝ g.toFun p.2 (EuclideanSpace.single i 1) * (weakPdY k l O i w.u : SlabPoint k → ℝ) p) Sε := by
        intro i
        have hbase := (boundary_CS_plane (l := l) hε _ (hgy_mem i) (weakPdY k l O i w.u)).1
        refine hbase.norm.mono' ?_ ?_
        · exact (((hθn_cd n).continuous.comp continuous_fst).aestronglyMeasurable.mul
            hbase.aestronglyMeasurable).congr (Eventually.of_forall fun p => by
              change θn n p.1 * (fderiv ℝ g.toFun p.2 (EuclideanSpace.single i 1) * (weakPdY k l O i w.u : SlabPoint k → ℝ) p) = _; ring)
        · filter_upwards [ae_restrict_mem hSε] with p hp
          rw [mul_assoc, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hθn_bd n p.1 hp.1).1, Real.norm_eq_abs]
          exact mul_le_of_le_one_left (abs_nonneg _) (hθn_bd n p.1 hp.1).2
      have hI_y_sum : IntegrableOn (fun p : SlabPoint k =>
          ∑ i : Fin k, θn n p.1 * fderiv ℝ g.toFun p.2 (EuclideanSpace.single i 1) *
            (weakPdY k l O i w.u : SlabPoint k → ℝ) p) Sε :=
        integrable_finset_sum_v Finset.univ fun i _ => hI_y i
      have hI_E : IntegrableOn (fun p : SlabPoint k =>
          E * (θn n p.1 * g.toFun p.2 * (EndComparison.toL2SlabCLM k l O w.u : SlabPoint k → ℝ) p)) Sε := by
        have hbase := (boundary_CS_plane (l := l) hε g.toFun hg_mem
          (EndComparison.toL2SlabCLM k l O w.u)).1
        refine (hbase.norm.const_mul |E|).mono' ?_ ?_
        · exact ((((hθn_cd n).continuous.comp continuous_fst).aestronglyMeasurable.mul
            hbase.aestronglyMeasurable).const_mul E).congr (Eventually.of_forall fun p => by
              change E * (θn n p.1 * (g.toFun p.2 * (EndComparison.toL2SlabCLM k l O w.u : SlabPoint k → ℝ) p)) = _; ring)
        · filter_upwards [ae_restrict_mem hSε] with p hp
          rw [mul_assoc (θn n p.1), Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hθn_bd n p.1 hp.1).1,
            Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) (hθn_bd n p.1 hp.1).2) (abs_nonneg E)
      rw [hpair_n n, ← integral_add_sub hI_t hI_y_sum hI_E]
      have hcancel : ∫ p in Sε, (βn n p.1 / cn n) * g.toFun p.2 * (weakPdT k l O w.u : SlabPoint k → ℝ) p =
          ∫ p in Sε, (βn n p.1 / cn n) * (g.toFun p.2 * (weakPdT k l O w.u : SlabPoint k → ℝ) p) :=
        setIntegral_congr_fun hSε fun p _ => by ring
      have hrew : -((∫ p in Sε, (βn n p.1 / cn n) * g.toFun p.2 * (weakPdT k l O w.u : SlabPoint k → ℝ) p) +
          (∫ p in Sε, ∑ i : Fin k, θn n p.1 * fderiv ℝ g.toFun p.2 (EuclideanSpace.single i 1) *
            (weakPdY k l O i w.u : SlabPoint k → ℝ) p) -
          (∫ p in Sε, E * (θn n p.1 * g.toFun p.2 * (EndComparison.toL2SlabCLM k l O w.u : SlabPoint k → ℝ) p))) +
          (∫ p in Sε, (βn n p.1 / cn n) * (g.toFun p.2 * (weakPdT k l O w.u : SlabPoint k → ℝ) p)) =
          -(∫ p in Sε, ∑ i : Fin k, θn n p.1 * fderiv ℝ g.toFun p.2 (EuclideanSpace.single i 1) *
            (weakPdY k l O i w.u : SlabPoint k → ℝ) p) +
          (∫ p in Sε, E * (θn n p.1 * g.toFun p.2 * (EndComparison.toL2SlabCLM k l O w.u : SlabPoint k → ℝ) p)) := by
        linarith
      rw [hrew]
      have hby : |∫ p in Sε, ∑ i : Fin k, θn n p.1 * fderiv ℝ g.toFun p.2 (EuclideanSpace.single i 1) *
            (weakPdY k l O i w.u : SlabPoint k → ℝ) p| ≤
          (∑ i : Fin k, ‖(hgy_mem i).toLp _‖ * ‖weakPdY k l O i w.u‖) * Real.sqrt ε := by
        rw [integral_finset_sum_v Finset.univ fun i _ => hI_y i, Finset.sum_mul]
        calc |∑ i : Fin k, ∫ p in Sε, θn n p.1 * fderiv ℝ g.toFun p.2 (EuclideanSpace.single i 1) *
              (weakPdY k l O i w.u : SlabPoint k → ℝ) p|
            ≤ ∑ i : Fin k, |∫ p in Sε, θn n p.1 * fderiv ℝ g.toFun p.2 (EuclideanSpace.single i 1) *
              (weakPdY k l O i w.u : SlabPoint k → ℝ) p| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin k, ‖(hgy_mem i).toLp _‖ * ‖weakPdY k l O i w.u‖ * Real.sqrt ε := by
              refine Finset.sum_le_sum fun i _ => ?_
              have hcs := boundary_CS_plane (l := l) hε _ (hgy_mem i) (weakPdY k l O i w.u)
              calc |∫ p in Sε, θn n p.1 * fderiv ℝ g.toFun p.2 (EuclideanSpace.single i 1) *
                    (weakPdY k l O i w.u : SlabPoint k → ℝ) p|
                  ≤ ∫ p in Sε, |θn n p.1 * fderiv ℝ g.toFun p.2 (EuclideanSpace.single i 1) *
                    (weakPdY k l O i w.u : SlabPoint k → ℝ) p| := abs_integral_le_integral_abs
                _ ≤ ∫ p in Sε, |fderiv ℝ g.toFun p.2 (EuclideanSpace.single i 1) *
                    (weakPdY k l O i w.u : SlabPoint k → ℝ) p| := by
                    refine setIntegral_mono_on (hI_y i).abs hcs.1.abs hSε fun p hp => ?_
                    rw [mul_assoc, abs_mul, abs_of_nonneg (hθn_bd n p.1 hp.1).1]
                    exact mul_le_of_le_one_left (abs_nonneg _) (hθn_bd n p.1 hp.1).2
                _ ≤ Real.sqrt ε * ‖(hgy_mem i).toLp _‖ * ‖weakPdY k l O i w.u‖ := hcs.2
                _ = ‖(hgy_mem i).toLp _‖ * ‖weakPdY k l O i w.u‖ * Real.sqrt ε := by ring
      have hbE : |∫ p in Sε, E * (θn n p.1 * g.toFun p.2 * (EndComparison.toL2SlabCLM k l O w.u : SlabPoint k → ℝ) p)| ≤
          |E| * ‖hg_mem.toLp g.toFun‖ * ‖EndComparison.toL2SlabCLM k l O w.u‖ * Real.sqrt ε := by
        have hcs := boundary_CS_plane (l := l) hε g.toFun hg_mem (EndComparison.toL2SlabCLM k l O w.u)
        calc |∫ p in Sε, E * (θn n p.1 * g.toFun p.2 * (EndComparison.toL2SlabCLM k l O w.u : SlabPoint k → ℝ) p)|
            ≤ ∫ p in Sε, |E * (θn n p.1 * g.toFun p.2 * (EndComparison.toL2SlabCLM k l O w.u : SlabPoint k → ℝ) p)| :=
              abs_integral_le_integral_abs
          _ ≤ ∫ p in Sε, |E| * |g.toFun p.2 * (EndComparison.toL2SlabCLM k l O w.u : SlabPoint k → ℝ) p| := by
              refine setIntegral_mono_on hI_E.abs (hcs.1.abs.const_mul |E|) hSε fun p hp => ?_
              rw [mul_assoc (θn n p.1), abs_mul, abs_mul, abs_of_nonneg (hθn_bd n p.1 hp.1).1]
              exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) (hθn_bd n p.1 hp.1).2) (abs_nonneg E)
          _ = |E| * ∫ p in Sε, |g.toFun p.2 * (EndComparison.toL2SlabCLM k l O w.u : SlabPoint k → ℝ) p| :=
              integral_const_mul _ _
          _ ≤ |E| * (Real.sqrt ε * ‖hg_mem.toLp g.toFun‖ * ‖EndComparison.toL2SlabCLM k l O w.u‖) :=
              mul_le_mul_of_nonneg_left hcs.2 (abs_nonneg E)
          _ = _ := by ring
      calc |-(∫ p in Sε, ∑ i : Fin k, θn n p.1 * fderiv ℝ g.toFun p.2 (EuclideanSpace.single i 1) *
              (weakPdY k l O i w.u : SlabPoint k → ℝ) p) +
            (∫ p in Sε, E * (θn n p.1 * g.toFun p.2 * (EndComparison.toL2SlabCLM k l O w.u : SlabPoint k → ℝ) p))|
          ≤ |-(∫ p in Sε, ∑ i : Fin k, θn n p.1 * fderiv ℝ g.toFun p.2 (EuclideanSpace.single i 1) *
              (weakPdY k l O i w.u : SlabPoint k → ℝ) p)| +
            |∫ p in Sε, E * (θn n p.1 * g.toFun p.2 * (EndComparison.toL2SlabCLM k l O w.u : SlabPoint k → ℝ) p)| :=
            abs_add_le _ _
        _ = |∫ p in Sε, ∑ i : Fin k, θn n p.1 * fderiv ℝ g.toFun p.2 (EuclideanSpace.single i 1) *
              (weakPdY k l O i w.u : SlabPoint k → ℝ) p| +
            |∫ p in Sε, E * (θn n p.1 * g.toFun p.2 * (EndComparison.toL2SlabCLM k l O w.u : SlabPoint k → ℝ) p)| := by
            rw [abs_neg]
        _ ≤ Cg * Real.sqrt ε := by dsimp [Cg]; linarith
    have hlim_t : Tendsto (fun n : ℕ =>
        ∫ p in Sε, (βn n p.1 / cn n) * (g.toFun p.2 * (weakPdT k l O w.u : SlabPoint k → ℝ) p)) atTop
        (𝓝 ((1 / ε) * ∫ p in Sε, g.toFun p.2 * (weakPdT k l O w.u : SlabPoint k → ℝ) p)) := by
      rw [← integral_const_mul]
      refine MeasureTheory.tendsto_integral_of_dominated_convergence
        (fun p => (2 / ε) * |g.toFun p.2 * (weakPdT k l O w.u : SlabPoint k → ℝ) p|) ?_
        (hInt_pdt.abs.const_mul (2 / ε)) ?_ ?_
      · intro n
        exact (((hβn_cd n).continuous.div_const (cn n)).comp continuous_fst).aestronglyMeasurable.mul
          hInt_pdt.aestronglyMeasurable
      · intro n; filter_upwards [ae_restrict_mem hSε] with p _
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg (hβn_bd n p.1).1 (hcn_pos n).le)]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        calc βn n p.1 / cn n ≤ 1 / (ε / 2) := div_le_div₀ zero_le_one (hβn_bd n p.1).2 (by positivity) (hcn_ge n)
          _ = 2 / ε := by field_simp [hε.ne']
      · filter_upwards [ae_restrict_mem hSε] with p hp
        have hβ_lim : Tendsto (fun n => βn n p.1) atTop (𝓝 1) := by
          have hδ0 : Tendsto δn atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 4)
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
          have hpos : 0 < min (p.1 - (l - ε)) (l - p.1) := lt_min (by linarith [hp.1.1]) (by linarith [hp.1.2])
          obtain ⟨N, hN⟩ := (hδ0.eventually (gt_mem_nhds hpos)).exists_forall_of_atTop
          refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
          have hlt := hN n hn
          exact hβn_one n p.1 (by linarith [hlt.trans_le (min_le_left _ _)])
            (by linarith [hlt.trans_le (min_le_right _ _)])
        exact (hβ_lim.div hcn_lim hε.ne').mul_const _
    have hlim_abs := ((tendsto_const_nhds (x := ⟪toL2Section g, transmissionOp k E l O (toL2Section f)⟫)).add hlim_t).abs
    have hle := le_of_tendsto hlim_abs (Eventually.of_forall hrem_n)
    simpa [mul_neg, sub_neg_eq_add] using hle
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  refine ⟨min ε₀ ((η / (Cg + 1)) ^ 2), lt_min hε₀_pos (by positivity), fun ε (hε : 0 < ε) hdist => ?_⟩
  have hε_lt1 : ε < ε₀ := lt_of_lt_of_le (by simpa [Real.dist_eq, abs_of_pos hε] using hdist) (min_le_left _ _)
  have hε_lt2 : ε < (η / (Cg + 1)) ^ 2 :=
    lt_of_lt_of_le (by simpa [Real.dist_eq, abs_of_pos hε] using hdist) (min_le_right _ _)
  have hI : 0 ≤ l - ε ∧ l - ε ≤ l := ⟨by linarith, by linarith⟩
  rw [dif_pos hI, Real.dist_eq, abs_sub_comm]
  have hsqrt : Real.sqrt ε < η / (Cg + 1) := by
    calc Real.sqrt ε < Real.sqrt ((η / (Cg + 1)) ^ 2) := Real.sqrt_lt_sqrt hε.le hε_lt2
      _ = η / (Cg + 1) := Real.sqrt_sq (by positivity)
  calc |⟪toL2Section g, transmissionOp k E l O (toL2Section f)⟫ -
        1 / ε * ⟪(toL2Section g : L2Plane k), solTraceAt hl w (t := l - ε) hI.1 hI.2⟫|
      ≤ Cg * Real.sqrt ε := hdiff_le ε hε hε_lt1
    _ ≤ (Cg + 1) * Real.sqrt ε := by nlinarith [Real.sqrt_nonneg ε]
    _ < (Cg + 1) * (η / (Cg + 1)) := mul_lt_mul_of_pos_left hsqrt (by positivity)
    _ = η := by field_simp

/-! ## 4. Fourier lower bound on remaining energy, Bessel inequality, and Berezin–Li–Yau on slices -/

/-- Homogeneous 1D Picone lower bound: for `0 < a`, `E < π² / a²`, `r ≥ 0`, and any `C¹` function
`v` on `[0, a]` with `v(a) = 0`, `d_a(r) * v(0)² ≤ ∫_0^a ((v')² + (r² - E) v²)`. -/
lemma oneDim_energy_ge_dFunc_homog {E a r : ℝ} (ha : 0 < a) (hE : E < Real.pi ^ 2 / a ^ 2)
    (hr : 0 ≤ r) {v : ℝ → ℝ} (hv : ContDiffOn ℝ 1 v (Set.Icc 0 a)) (hva : v a = 0) :
    dFunc E a r * (v 0) ^ 2 ≤ ∫ t in (0 : ℝ)..a, ((deriv v t) ^ 2 + (r ^ 2 - E) * (v t) ^ 2) := by
  by_cases hv0 : v 0 = 0
  · rw [hv0, zero_pow two_ne_zero, mul_zero]
    let l0 : ℝ → ℝ := fun t => (a - t) / a
    have hl0_cd : ContDiffOn ℝ 1 l0 (Set.Icc 0 a) :=
      ((contDiff_const.sub contDiff_id).div_const a).contDiffOn
    have hl0_0 : l0 0 = 1 := by simp [l0, div_self ha.ne']
    have hl0_a : l0 a = 0 := by simp [l0]
    have hl0_deriv : ∀ t : ℝ, HasDerivAt l0 (-(1 / a)) t := fun t => by
      have h1 : HasDerivAt (fun x : ℝ => a - x) (-1) t := by simpa using (hasDerivAt_id t).const_sub a
      convert h1.div_const a using 1; ring
    have hcont_v : ContinuousOn v (Set.Icc 0 a) := hv.continuousOn
    let dv : ℝ → ℝ := derivWithin v (Set.Icc 0 a)
    have hcont_dv : ContinuousOn dv (Set.Icc 0 a) :=
      hv.continuousOn_derivWithin (uniqueDiffOn_Icc ha) le_rfl
    have hdv_eq : ∀ t ∈ Set.Ioo 0 a, dv t = deriv v t := fun t ht =>
      derivWithin_of_mem_nhds (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) Set.Ioo_subset_Icc_self)
    have hI_l : IntervalIntegrable (fun t => (-(1 / a)) ^ 2 + (r ^ 2 - E) * (l0 t) ^ 2) volume 0 a :=
      (continuousOn_const.add (continuousOn_const.mul (hl0_cd.continuousOn.pow 2))).intervalIntegrable_of_Icc ha.le
    have hI_cross : IntervalIntegrable (fun t => 2 * (-(1 / a)) * dv t + 2 * (r ^ 2 - E) * l0 t * v t) volume 0 a :=
      ((continuousOn_const.mul hcont_dv).add ((continuousOn_const.mul hl0_cd.continuousOn).mul hcont_v)).intervalIntegrable_of_Icc ha.le
    have hI_v : IntervalIntegrable (fun t => (dv t) ^ 2 + (r ^ 2 - E) * (v t) ^ 2) volume 0 a :=
      ((hcont_dv.pow 2).add (continuousOn_const.mul (hcont_v.pow 2))).intervalIntegrable_of_Icc ha.le
    have hEq_v : ∫ t in (0 : ℝ)..a, ((deriv v t) ^ 2 + (r ^ 2 - E) * (v t) ^ 2) =
        ∫ t in (0 : ℝ)..a, ((dv t) ^ 2 + (r ^ 2 - E) * (v t) ^ 2) := by
      rw [intervalIntegral.integral_of_le ha.le, intervalIntegral.integral_of_le ha.le,
        MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht => by rw [hdv_eq t ht]
    rw [hEq_v]
    set A := ∫ t in (0 : ℝ)..a, ((-(1 / a)) ^ 2 + (r ^ 2 - E) * (l0 t) ^ 2)
    set B := ∫ t in (0 : ℝ)..a, (2 * (-(1 / a)) * dv t + 2 * (r ^ 2 - E) * l0 t * v t)
    set Qv := ∫ t in (0 : ℝ)..a, ((dv t) ^ 2 + (r ^ 2 - E) * (v t) ^ 2)
    have hquad : ∀ c : ℝ, dFunc E a r ≤ A + c * B + c ^ 2 * Qv := by
      intro c
      let uc : ℝ → ℝ := fun t => l0 t + c * v t
      have huc_cd : ContDiffOn ℝ 1 uc (Set.Icc 0 a) := hl0_cd.add (contDiffOn_const.mul hv)
      have huc0 : uc 0 = 1 := by simp [uc, hl0_0, hv0]
      have huca : uc a = 0 := by simp [uc, hl0_a, hva]
      have h1 := FreeSlab.oneDim_energy_ge_dFunc ha hE hr huc_cd huc0 huca
      have hEq_uc : ∫ t in (0 : ℝ)..a, ((deriv uc t) ^ 2 + (r ^ 2 - E) * (uc t) ^ 2) =
          A + c * B + c ^ 2 * Qv := by
        have hIoo : ∫ t in (0 : ℝ)..a, ((deriv uc t) ^ 2 + (r ^ 2 - E) * (uc t) ^ 2) =
            ∫ t in (0 : ℝ)..a, (((-(1 / a)) ^ 2 + (r ^ 2 - E) * (l0 t) ^ 2) +
              c * (2 * (-(1 / a)) * dv t + 2 * (r ^ 2 - E) * l0 t * v t) +
              c ^ 2 * ((dv t) ^ 2 + (r ^ 2 - E) * (v t) ^ 2)) := by
          rw [intervalIntegral.integral_of_le ha.le, intervalIntegral.integral_of_le ha.le,
            MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
          refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
          have hvd : HasDerivAt v (dv t) t := by
            have hda : DifferentiableAt ℝ v t :=
              (hv.differentiableOn one_ne_zero t (Set.Ioo_subset_Icc_self ht)).differentiableAt
                (Filter.mem_of_superset (isOpen_Ioo.mem_nhds ht) Set.Ioo_subset_Icc_self)
            rw [hdv_eq t ht]; exact hda.hasDerivAt
          have hduc : deriv uc t = -(1 / a) + c * dv t := ((hl0_deriv t).add (hvd.const_mul c)).deriv
          rw [hduc]; dsimp only [uc]; ring
        rw [hIoo, intervalIntegral.integral_add (hI_l.add (hI_cross.const_mul c)) (hI_v.const_mul (c ^ 2)),
          intervalIntegral.integral_add hI_l (hI_cross.const_mul c),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      linarith
    by_contra hneg; push Not at hneg
    -- Choose c > 0 large enough that A + c * B + c² * Qv < dFunc E a r!
    set c : ℝ := max 1 ((|A| + |B| + |dFunc E a r| + 1) / (-Qv))
    have hc1 : 1 ≤ c := le_max_left _ _
    have hc2 : (|A| + |B| + |dFunc E a r| + 1) / (-Qv) ≤ c := le_max_right _ _
    have hmul : |A| + |B| + |dFunc E a r| + 1 ≤ c * (-Qv) := (div_le_iff₀ (by linarith)).mp hc2
    have hc_pos : 0 < c := by linarith
    have hsq : c * (|A| + |B| + |dFunc E a r| + 1) ≤ c ^ 2 * (-Qv) := by nlinarith
    have h1 := hquad c
    have hA_le : A ≤ |A| := le_abs_self A
    have hB_le : B ≤ |B| := le_abs_self B
    have hd_ge : -|dFunc E a r| ≤ dFunc E a r := neg_abs_le _
    nlinarith [abs_nonneg A, abs_nonneg B, abs_nonneg (dFunc E a r)]
  · let w : ℝ → ℝ := fun t => v t / v 0
    have hw_cd : ContDiffOn ℝ 1 w (Set.Icc 0 a) := hv.div_const (v 0)
    have hw0 : w 0 = 1 := div_self hv0
    have hwa : w a = 0 := by simp [w, hva]
    have h1 := FreeSlab.oneDim_energy_ge_dFunc ha hE hr hw_cd hw0 hwa
    have hEq : ∫ t in (0 : ℝ)..a, ((deriv w t) ^ 2 + (r ^ 2 - E) * (w t) ^ 2) =
        (∫ t in (0 : ℝ)..a, ((deriv v t) ^ 2 + (r ^ 2 - E) * (v t) ^ 2)) / (v 0) ^ 2 := by
      rw [← intervalIntegral.integral_div]
      refine intervalIntegral.integral_congr fun t _ => ?_
      have hd : deriv w t = deriv v t / v 0 := by
        change deriv (fun x => v x * (v 0)⁻¹) t = deriv v t / v 0
        rw [deriv_mul_const_field, div_eq_mul_inv]
      rw [hd]; dsimp [w]; field_simp [hv0]
    rw [hEq, le_div_iff₀ (sq_pos_of_ne_zero hv0)] at h1
    exact h1

/-- Complexification of a real function `f : Euc k → ℝ` to `Euc k → ℂ`. -/
def toComplexFn {k : ℕ} (f : Euc k → ℝ) : Euc k → ℂ := fun y => (f y : ℂ)

lemma continuous_fourierChar_coe : Continuous (fun x : ℝ => (Real.fourierChar x : ℂ)) :=
  continuous_subtype_val.comp Real.continuous_fourierChar

lemma continuous_fourier_of_integrable {k : ℕ} {f : Euc k → ℂ} (hf : Integrable f) :
    Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hf

lemma memLp_toComplexFn {k : ℕ} (f : L2Plane k) :
    MemLp (toComplexFn (f : Euc k → ℝ)) 2 (volume : Measure (Euc k)) :=
  (Lp.memLp f).norm.mono' (Complex.continuous_ofReal.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f))
    (Eventually.of_forall fun y => by simp [toComplexFn])

lemma norm_sq_L2_complex {k : ℕ} (f : Lp ℂ 2 (volume : Measure (Euc k))) :
    ‖f‖ ^ 2 = ∫ y : Euc k, ‖(f : Euc k → ℂ) y‖ ^ 2 := by
  have h1 : inner ℂ f f = ∫ y : Euc k, inner ℂ ((f : Euc k → ℂ) y) ((f : Euc k → ℂ) y) := L2.inner_def f f
  have hre : ‖f‖ ^ 2 = (inner ℂ f f).re := (@inner_self_eq_norm_sq ℂ _ _ _ _ f).symm
  rw [h1] at hre
  have hcomm : (∫ y : Euc k, inner ℂ ((f : Euc k → ℂ) y) ((f : Euc k → ℂ) y)).re =
      ∫ y : Euc k, (inner ℂ ((f : Euc k → ℂ) y) ((f : Euc k → ℂ) y)).re :=
    (Complex.reCLM.integral_comp_comm (L2.integrable_inner f f)).symm
  rw [hre, hcomm]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  exact @inner_self_eq_norm_sq ℂ _ _ _ _ ((f : Euc k → ℂ) y)

/-- Plancherel's theorem for smooth compactly supported real functions on `ℝ^k`:
`∫ ‖𝓕 f_ℂ η‖² dη = ∫ (f y)² dy`. -/
lemma fourier_smooth_plancherel {k : ℕ} {f : Euc k → ℝ}
    (hf_cd : ContDiff ℝ (∞ : WithTop ℕ∞) f) (hf_cs : HasCompactSupport f) :
    ∫ η : Euc k, ‖𝓕 (toComplexFn f) η‖ ^ 2 = ∫ y : Euc k, (f y) ^ 2 := by
  have hcdC : ContDiff ℝ (∞ : WithTop ℕ∞) (toComplexFn f) :=
    Complex.ofRealCLM.contDiff.comp hf_cd
  have hcsC : HasCompactSupport (toComplexFn f) :=
    hf_cs.comp_left Complex.ofReal_zero
  let S : SchwartzMap (Euc k) ℂ := hcsC.toSchwartzMap hcdC
  have hpl := SchwartzMap.integral_norm_sq_fourier S
  have hL : ∫ η : Euc k, ‖𝓕 S η‖ ^ 2 = ∫ η : Euc k, ‖𝓕 (toComplexFn f) η‖ ^ 2 := rfl
  have hR : ∫ y : Euc k, ‖S y‖ ^ 2 = ∫ y : Euc k, (f y) ^ 2 := by
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    change ‖(f y : ℂ)‖ ^ 2 = (f y) ^ 2
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [← hL, ← hR, hpl]

/-- Fourier gradient Plancherel identity for smooth compactly supported real functions on `ℝ^k`:
`∫ (2π ‖η‖)² ‖𝓕 f_ℂ η‖² dη = ∑ i, ∫ (∂_{y_i} f)² dy`. -/
lemma fourier_smooth_grad_plancherel {k : ℕ} {f : Euc k → ℝ}
    (hf_cd : ContDiff ℝ (∞ : WithTop ℕ∞) f) (hf_cs : HasCompactSupport f) :
    ∫ η : Euc k, (2 * Real.pi * ‖η‖) ^ 2 * ‖𝓕 (toComplexFn f) η‖ ^ 2 =
      ∑ i : Fin k, ∫ y : Euc k, (fderiv ℝ f y (EuclideanSpace.single i 1)) ^ 2 := by
  have hcdC : ContDiff ℝ (∞ : WithTop ℕ∞) (toComplexFn f) :=
    Complex.ofRealCLM.contDiff.comp hf_cd
  have hcsC : HasCompactSupport (toComplexFn f) := hf_cs.comp_left Complex.ofReal_zero
  have hf1 : ContDiff ℝ (1 : WithTop ℕ∞) f :=
    hf_cd.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)
  have hC1 : ContDiff ℝ (1 : WithTop ℕ∞) (toComplexFn f) :=
    hcdC.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)
  have hf_int : Integrable (toComplexFn f) :=
    hcdC.continuous.integrable_of_hasCompactSupport hcsC
  have hfd_int : Integrable (fderiv ℝ (toComplexFn f)) :=
    (hC1.continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport (hcsC.fderiv ℝ)
  have hff := Real.fourier_fderiv hf_int (hC1.differentiable one_ne_zero) hfd_int
  -- For each coordinate i : Fin k, compute 𝓕 (∂_{y_i} f_ℂ) η = (2πI * η i) * 𝓕 f_ℂ η!
  have hcoord : ∀ i : Fin k, ∀ η : Euc k,
      𝓕 (toComplexFn (fun y => fderiv ℝ f y (EuclideanSpace.single i 1))) η =
        ((2 * Real.pi * Complex.I * (η i : ℂ)) : ℂ) * 𝓕 (toComplexFn f) η := by
    intro i η
    set e_i : Euc k := EuclideanSpace.single i 1
    have hderiv_C : ∀ y : Euc k,
        (fderiv ℝ (toComplexFn f) y) e_i = ((fderiv ℝ f y e_i : ℝ) : ℂ) := fun y => by
      have hcomp := (Complex.ofRealCLM.hasFDerivAt.comp y (hf1.differentiable one_ne_zero y).hasFDerivAt).fderiv
      change (fderiv ℝ (Complex.ofRealCLM ∘ f) y) e_i = _
      rw [hcomp]; rfl
    have heval : (𝓕 (fderiv ℝ (toComplexFn f)) η) e_i =
        𝓕 (toComplexFn (fun y => fderiv ℝ f y e_i)) η := by
      rw [Real.fourier_eq, Real.fourier_eq]
      let eval_i : (Euc k →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ e_i
      have hint_e : Integrable (fun y : Euc k => Real.fourierChar (-(⟪y, η⟫ : ℝ)) • fderiv ℝ (toComplexFn f) y) := by
        refine hfd_int.norm.mono' ?_ (Eventually.of_forall fun y => ?_)
        · exact (continuous_fourierChar_coe.comp
            (continuous_neg.comp (continuous_id.inner continuous_const))).aestronglyMeasurable.smul
            hfd_int.aestronglyMeasurable
        · rw [Circle.smul_def, norm_smul, Circle.norm_coe, one_mul]
      have hcomm := eval_i.integral_comp_comm hint_e
      change eval_i (∫ y : Euc k, Real.fourierChar (-(⟪y, η⟫ : ℝ)) • fderiv ℝ (toComplexFn f) y) = _
      rw [← hcomm]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      change (Real.fourierChar (-(⟪y, η⟫ : ℝ)) • fderiv ℝ (toComplexFn f) y) e_i =
        Real.fourierChar (-(⟪y, η⟫ : ℝ)) • toComplexFn (fun z => fderiv ℝ f z e_i) y
      rw [Circle.smul_def, Circle.smul_def]
      change (Real.fourierChar (-(⟪y, η⟫ : ℝ)) : ℂ) * (fderiv ℝ (toComplexFn f) y) e_i = _
      rw [hderiv_C y]; rfl
    rw [← heval, hff, VectorFourier.fourierSMulRight_apply]
    have hinner : ((-innerSL ℝ) η) e_i = -(η i) := by
      change -(⟪η, e_i⟫) = -(η i)
      rw [real_inner_comm, EuclideanSpace.inner_single_left]; simp
    rw [hinner]; simp [Complex.real_smul]; ring
  have hnorm_coeff : ∀ r : ℝ, ‖(2 * Real.pi * Complex.I * (r : ℂ) : ℂ)‖ ^ 2 = (2 * Real.pi * |r|) ^ 2 := fun r => by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs, show ‖(2 : ℂ)‖ = 2 by norm_num]
  -- Apply Plancherel to each ∂_{y_i} f!
  have hpl_i : ∀ i : Fin k,
      ∫ η : Euc k, (2 * Real.pi * |η i|) ^ 2 * ‖𝓕 (toComplexFn f) η‖ ^ 2 =
        ∫ y : Euc k, (fderiv ℝ f y (EuclideanSpace.single i 1)) ^ 2 := by
    intro i
    have hcd_i : ContDiff ℝ (∞ : WithTop ℕ∞) (fun y => fderiv ℝ f y (EuclideanSpace.single i 1)) :=
      (hf_cd.fderiv_right (le_refl _)).clm_apply contDiff_const
    have hcs_i : HasCompactSupport (fun y => fderiv ℝ f y (EuclideanSpace.single i 1)) :=
      HasCompactSupport.comp_left (hf_cs.fderiv ℝ)
        (g := fun L : Euc k →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) rfl
    rw [← fourier_smooth_plancherel hcd_i hcs_i]
    refine integral_congr_ae (Eventually.of_forall fun η => ?_)
    dsimp only
    rw [hcoord i η, norm_mul, mul_pow ‖(2 * Real.pi * Complex.I * (η i : ℂ) : ℂ)‖, hnorm_coeff]
  have hint_i : ∀ i : Fin k,
      Integrable (fun η : Euc k => (2 * Real.pi * |η i|) ^ 2 * ‖𝓕 (toComplexFn f) η‖ ^ 2) := by
    intro i
    have hcd_i : ContDiff ℝ (∞ : WithTop ℕ∞) (toComplexFn (fun y => fderiv ℝ f y (EuclideanSpace.single i 1))) :=
      Complex.ofRealCLM.contDiff.comp ((hf_cd.fderiv_right (le_refl _)).clm_apply contDiff_const)
    have hcs_i : HasCompactSupport (toComplexFn (fun y => fderiv ℝ f y (EuclideanSpace.single i 1))) :=
      (HasCompactSupport.comp_left (hf_cs.fderiv ℝ)
        (g := fun L : Euc k →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) rfl).comp_left Complex.ofReal_zero
    let Si : SchwartzMap (Euc k) ℂ := hcs_i.toSchwartzMap hcd_i
    have hSq : Integrable (fun η : Euc k => ‖𝓕 Si η‖ ^ 2) :=
      ((𝓕 Si).memLp 2 two_ne_zero volume).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top |>.congr
        (.of_forall fun η => by simp)
    refine hSq.congr (Eventually.of_forall fun η => ?_)
    change ‖𝓕 (toComplexFn (fun y => fderiv ℝ f y (EuclideanSpace.single i 1))) η‖ ^ 2 = _
    rw [hcoord i η, norm_mul, mul_pow ‖(2 * Real.pi * Complex.I * (η i : ℂ) : ℂ)‖, hnorm_coeff]
  have hsum := integral_finset_sum_v Finset.univ fun i _ => hint_i i
  rw [← Finset.sum_congr rfl fun i _ => hpl_i i, ← hsum]
  refine integral_congr_ae (Eventually.of_forall fun η => ?_)
  dsimp only
  rw [← Finset.sum_mul, mul_pow, EuclideanSpace.norm_sq_eq]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by simp [mul_pow, Real.norm_eq_abs]

/-- Complex 1D Picone lower bound on `(t, l)` for a `C¹` curve `v : ℝ → ℂ` with `v(l) = 0`. -/
lemma complex_oneDim_energy_ge_dFunc {E l t r : ℝ} (ht : t < l)
    (hEa : E < Real.pi ^ 2 / (l - t) ^ 2) (hr : 0 ≤ r)
    {v v' : ℝ → ℂ} (hv_deriv : ∀ x, HasDerivAt v (v' x) x) (hv'_cont : Continuous v')
    (hvl : v l = 0) :
    dFunc E (l - t) r * ‖v t‖ ^ 2 ≤
      ∫ x in Set.Ioo t l, (‖v' x‖ ^ 2 + (r ^ 2 - E) * ‖v x‖ ^ 2) := by
  have ha : 0 < l - t := sub_pos.mpr ht
  let aRe : ℝ → ℝ := fun s => (v (t + s)).re
  let aIm : ℝ → ℝ := fun s => (v (t + s)).im
  have haRe_d : ∀ s, HasDerivAt aRe (v' (t + s)).re s := fun s => by
    have h1 : HasDerivAt (fun u : ℝ => t + u) 1 s := by simpa using (hasDerivAt_id s).const_add t
    have h2 : HasDerivAt (fun u : ℝ => v (t + u)) (v' (t + s)) s := by
      have hc := (hv_deriv (t + s)).hasFDerivAt.comp_hasDerivAt s h1
      simpa [Function.comp_def] using hc
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt s h2
  have haIm_d : ∀ s, HasDerivAt aIm (v' (t + s)).im s := fun s => by
    have h1 : HasDerivAt (fun u : ℝ => t + u) 1 s := by simpa using (hasDerivAt_id s).const_add t
    have h2 : HasDerivAt (fun u : ℝ => v (t + u)) (v' (t + s)) s := by
      have hc := (hv_deriv (t + s)).hasFDerivAt.comp_hasDerivAt s h1
      simpa [Function.comp_def] using hc
    exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt s h2
  have hv_cont : Continuous v := continuous_iff_continuousAt.mpr fun x => (hv_deriv x).continuousAt
  have haRe_cd : ContDiffOn ℝ 1 aRe (Set.Icc 0 (l - t)) := by
    refine (contDiff_one_iff_deriv.mpr ⟨fun s => (haRe_d s).differentiableAt, ?_⟩).contDiffOn
    have heq : deriv aRe = fun s => (v' (t + s)).re := funext fun s => (haRe_d s).deriv
    rw [heq]; exact Complex.continuous_re.comp (hv'_cont.comp (continuous_const.add continuous_id))
  have haIm_cd : ContDiffOn ℝ 1 aIm (Set.Icc 0 (l - t)) := by
    refine (contDiff_one_iff_deriv.mpr ⟨fun s => (haIm_d s).differentiableAt, ?_⟩).contDiffOn
    have heq : deriv aIm = fun s => (v' (t + s)).im := funext fun s => (haIm_d s).deriv
    rw [heq]; exact Complex.continuous_im.comp (hv'_cont.comp (continuous_const.add continuous_id))
  have h1 := oneDim_energy_ge_dFunc_homog ha hEa hr haRe_cd (by simp [aRe, hvl])
  have h2 := oneDim_energy_ge_dFunc_homog ha hEa hr haIm_cd (by simp [aIm, hvl])
  have hnorm_sq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hc1 : Continuous (fun s => (deriv aRe s) ^ 2 + (r ^ 2 - E) * (aRe s) ^ 2) := by
    have heq : deriv aRe = fun s => (v' (t + s)).re := funext fun s => (haRe_d s).deriv
    rw [heq]
    exact ((Complex.continuous_re.comp (hv'_cont.comp (continuous_const.add continuous_id))).pow 2).add
      (continuous_const.mul ((Complex.continuous_re.comp (hv_cont.comp (continuous_const.add continuous_id))).pow 2))
  have hc2 : Continuous (fun s => (deriv aIm s) ^ 2 + (r ^ 2 - E) * (aIm s) ^ 2) := by
    have heq : deriv aIm = fun s => (v' (t + s)).im := funext fun s => (haIm_d s).deriv
    rw [heq]
    exact ((Complex.continuous_im.comp (hv'_cont.comp (continuous_const.add continuous_id))).pow 2).add
      (continuous_const.mul ((Complex.continuous_im.comp (hv_cont.comp (continuous_const.add continuous_id))).pow 2))
  have hsum : dFunc E (l - t) r * ‖v t‖ ^ 2 ≤
      ∫ s in (0 : ℝ)..(l - t), (‖v' (t + s)‖ ^ 2 + (r ^ 2 - E) * ‖v (t + s)‖ ^ 2) := by
    have hL : dFunc E (l - t) r * ‖v t‖ ^ 2 =
        dFunc E (l - t) r * (aRe 0) ^ 2 + dFunc E (l - t) r * (aIm 0) ^ 2 := by
      simp only [aRe, aIm, add_zero, hnorm_sq]; ring
    rw [hL]
    calc dFunc E (l - t) r * (aRe 0) ^ 2 + dFunc E (l - t) r * (aIm 0) ^ 2
        ≤ (∫ s in (0 : ℝ)..(l - t), ((deriv aRe s) ^ 2 + (r ^ 2 - E) * (aRe s) ^ 2)) +
          (∫ s in (0 : ℝ)..(l - t), ((deriv aIm s) ^ 2 + (r ^ 2 - E) * (aIm s) ^ 2)) :=
          add_le_add h1 h2
      _ = ∫ s in (0 : ℝ)..(l - t),
            (((deriv aRe s) ^ 2 + (r ^ 2 - E) * (aRe s) ^ 2) +
              ((deriv aIm s) ^ 2 + (r ^ 2 - E) * (aIm s) ^ 2)) :=
          (intervalIntegral.integral_add (hc1.intervalIntegrable 0 (l - t)) (hc2.intervalIntegrable 0 (l - t))).symm
      _ = ∫ s in (0 : ℝ)..(l - t), (‖v' (t + s)‖ ^ 2 + (r ^ 2 - E) * ‖v (t + s)‖ ^ 2) := by
          refine intervalIntegral.integral_congr fun s _ => ?_
          rw [(haRe_d s).deriv, (haIm_d s).deriv, hnorm_sq (v' (t + s)), hnorm_sq (v (t + s))]
          dsimp [aRe, aIm]; ring
  have hshift := intervalIntegral.integral_comp_add_left
    (fun x => ‖v' x‖ ^ 2 + (r ^ 2 - E) * ‖v x‖ ^ 2) t (a := 0) (b := l - t)
  simp only [add_zero, add_sub_cancel] at hshift
  rw [hshift, intervalIntegral.integral_of_le ht.le, MeasureTheory.integral_Ioc_eq_integral_Ioo] at hsum
  exact hsum

/-- Opaque wrapper for the horizontal slice Fourier transform `(η, x) ↦ 𝓕 (F(x, ·)_ℂ) η`,
preventing `whnf` from unfolding `Real.fourierIntegral` during continuity unification. -/
def sliceFourier {k : ℕ} (F : SlabPoint k → ℝ) (η : Euc k) (x : ℝ) : ℂ :=
  𝓕 (toComplexFn (fun y => F (x, y))) η

/-- Helper 1: differentiation under the integral sign for `sliceFourier F`. -/
lemma smooth_slice_fourier_deriv {k : ℕ} {F : SlabPoint k → ℝ}
    (hF_cd : ContDiff ℝ (∞ : WithTop ℕ∞) F) (hF_cs : HasCompactSupport F)
    (η : Euc k) (x : ℝ) :
    HasDerivAt (sliceFourier F η) (sliceFourier (pdT F) η x) x := by
  have hF1 := hF_cd.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)
  have hpdT_cont : Continuous (pdT F) := (hF1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hpdT_cs : HasCompactSupport (pdT F) :=
    HasCompactSupport.comp_left (hF_cs.fderiv ℝ) (g := fun L : SlabPoint k →L[ℝ] ℝ => L (1, 0)) rfl
  have hF_slice_cd : ∀ s : ℝ, ContDiff ℝ (∞ : WithTop ℕ∞) (fun y => F (s, y)) := fun s =>
    hF_cd.comp (contDiff_const.prodMk contDiff_id)
  have hF_slice_cs : ∀ s : ℝ, HasCompactSupport (fun y => F (s, y)) := fun s =>
    HasCompactSupport.of_support_subset_isCompact (hF_cs.image continuous_snd)
      fun y hy => ⟨(s, y), subset_tsupport F hy, rfl⟩
  have hpdT_slice_cont : Continuous (fun y => pdT F (x, y)) :=
    hpdT_cont.comp (continuous_const.prodMk continuous_id)
  obtain ⟨M1, hM1⟩ := hpdT_cont.bounded_above_of_compact_support hpdT_cs
  set Ky := Prod.snd '' tsupport F ∪ Prod.snd '' tsupport (pdT F)
  have hKy_cpt : IsCompact Ky := (hF_cs.image continuous_snd).union (hpdT_cs.image continuous_snd)
  have hbound_int : Integrable (Ky.indicator fun _ : Euc k => max M1 0) :=
    (integrableOn_const hKy_cpt.measure_lt_top.ne).integrable_indicator hKy_cpt.isClosed.measurableSet
  have hF_der := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s y => Real.fourierChar (-(⟪y, η⟫ : ℝ)) • (F (s, y) : ℂ))
    (F' := fun s y => Real.fourierChar (-(⟪y, η⟫ : ℝ)) • (pdT F (s, y) : ℂ))
    (bound := Ky.indicator fun _ : Euc k => max M1 0)
    (s := Set.univ) (x₀ := x) Filter.univ_mem ?_ ?_ ?_ ?_ hbound_int ?_
  · exact hF_der.2
  · exact Eventually.of_forall fun s =>
      ((continuous_fourierChar_coe.comp
        (continuous_neg.comp (continuous_id.inner continuous_const))).smul
        (Complex.continuous_ofReal.comp (hF_slice_cd s).continuous)).aestronglyMeasurable
  · exact ((continuous_fourierChar_coe.comp
        (continuous_neg.comp (continuous_id.inner continuous_const))).smul
        (Complex.continuous_ofReal.comp (hF_slice_cd x).continuous)).integrable_of_hasCompactSupport
      ((hF_slice_cs x).comp_left Complex.ofReal_zero).smul_left
  · exact ((continuous_fourierChar_coe.comp
        (continuous_neg.comp (continuous_id.inner continuous_const))).smul
        (Complex.continuous_ofReal.comp hpdT_slice_cont)).aestronglyMeasurable
  · refine Eventually.of_forall fun y s _ => ?_
    rw [Circle.smul_def, norm_smul, Circle.norm_coe, one_mul, Complex.norm_real, Real.norm_eq_abs]
    by_cases hy : y ∈ Ky
    · rw [Set.indicator_of_mem hy]; exact (hM1 (s, y)).trans (le_max_left _ _)
    · rw [Set.indicator_of_notMem hy]
      have h0 : pdT F (s, y) = 0 := by
        by_contra hne; exact hy (Or.inr ⟨(s, y), subset_tsupport (pdT F) hne, rfl⟩)
      simp [h0]
  · refine Eventually.of_forall fun y s _ => ?_
    have hline : HasDerivAt (fun u : ℝ => (u, y)) ((1 : ℝ), (0 : Euc k)) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s y)
    have h1 : HasDerivAt (fun u : ℝ => F (u, y)) (pdT F (s, y)) s :=
      (hF1.differentiable one_ne_zero (s, y)).hasFDerivAt.comp_hasDerivAt s hline
    have h2 : HasDerivAt (fun u : ℝ => (F (u, y) : ℂ)) (pdT F (s, y) : ℂ) s :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s h1
    simpa [Circle.smul_def, smul_eq_mul] using h2.const_mul (Real.fourierChar (-(⟪y, η⟫ : ℝ)) : ℂ)

/-- Helper 2: joint continuity of `sliceFourier G` for any continuous compactly supported `G`. -/
lemma continuous_sliceFourier_of_compact {k : ℕ} {G : SlabPoint k → ℝ}
    (hG_cont : Continuous G) (hG_cs : HasCompactSupport G) :
    Continuous (fun q : Euc k × ℝ => sliceFourier G q.1 q.2) := by
  obtain ⟨M0, hM0⟩ := hG_cont.bounded_above_of_compact_support hG_cs
  set Ky := Prod.snd '' tsupport G
  have hKy_cpt : IsCompact Ky := hG_cs.image continuous_snd
  have hrew : (fun q : Euc k × ℝ => sliceFourier G q.1 q.2) = fun q : Euc k × ℝ =>
      ∫ y : Euc k, (Real.fourierChar (-(⟪y, q.1⟫ : ℝ)) : ℂ) • (G (q.2, y) : ℂ) := by
    ext ⟨η, x⟩; exact Real.fourier_eq _ _
  rw [hrew]
  refine MeasureTheory.continuous_of_dominated
    (bound := Ky.indicator fun _ => max M0 0) ?_ ?_
    ((integrableOn_const hKy_cpt.measure_lt_top.ne).integrable_indicator hKy_cpt.isClosed.measurableSet) ?_
  · intro ⟨η, x⟩
    exact ((continuous_fourierChar_coe.comp
      (continuous_neg.comp (continuous_id.inner continuous_const))).smul
      (Complex.continuous_ofReal.comp (hG_cont.comp (continuous_const.prodMk continuous_id)))).aestronglyMeasurable
  · intro ⟨η, x⟩; refine Eventually.of_forall fun y => ?_
    rw [norm_smul, Circle.norm_coe, one_mul, Complex.norm_real, Real.norm_eq_abs]
    by_cases hy : y ∈ Ky
    · rw [Set.indicator_of_mem hy]; exact (hM0 (x, y)).trans (le_max_left _ _)
    · rw [Set.indicator_of_notMem hy]
      have h0 : G (x, y) = 0 := by by_contra hne; exact hy ⟨(x, y), subset_tsupport G hne, rfl⟩
      simp [h0]
  · refine Eventually.of_forall fun y =>
      ((continuous_fourierChar_coe.comp
        (continuous_neg.comp (continuous_const.inner continuous_fst))).smul
        (Complex.continuous_ofReal.comp (hG_cont.comp (continuous_snd.prodMk continuous_const))))

lemma continuous_uncurry_left {α β γ : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [TopologicalSpace γ] {f : α → β → γ} (hf : Continuous fun q : α × β => f q.1 q.2) (a : α) :
    Continuous (fun b => f a b) :=
  hf.comp (continuous_const.prodMk continuous_id)

lemma continuous_uncurry_right {α β γ : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [TopologicalSpace γ] {f : α → β → γ} (hf : Continuous fun q : α × β => f q.1 q.2) (b : β) :
    Continuous (fun a => f a b) :=
  hf.comp (continuous_id.prodMk continuous_const)

/-- Abstract Fubini + split step on `B(0, R') × (t, l)` with opaque `V, V'` so the kernel never
unfolds `sliceFourier` or `pdT`. -/
lemma ball_fubini_abstract {k : ℕ} {E l t R R' : ℝ} (ht : t ∈ Set.Ioo 0 l)
    (hE : E < Real.pi ^ 2 / l ^ 2) (hRR' : R ≤ R')
    (V V' : Euc k → ℝ → ℂ)
    (hV_cont : Continuous (fun q : Euc k × ℝ => V q.1 q.2))
    (hV'_cont : Continuous (fun q : Euc k × ℝ => V' q.1 q.2))
    (hpt_η : ∀ η : Euc k,
      dFunc E (l - t) (2 * Real.pi * ‖η‖) * ‖V η t‖ ^ 2 ≤
        ∫ x in Set.Ioo t l, (‖V' η x‖ ^ 2 + ((2 * Real.pi * ‖η‖) ^ 2 - E) * ‖V η x‖ ^ 2)) :
    dFunc E (l - t) 0 * (∫ η in Metric.ball (0 : Euc k) R', ‖V η t‖ ^ 2) +
      (∫ η in Metric.ball (0 : Euc k) R,
        hFunc E (l - t) (2 * Real.pi * ‖η‖) * ‖V η t‖ ^ 2) ≤
    ∫ x in Set.Ioo t l, ∫ η in Metric.ball (0 : Euc k) R',
      (‖V' η x‖ ^ 2 + ((2 * Real.pi * ‖η‖) ^ 2 - E) * ‖V η x‖ ^ 2) := by
  have ha : 0 < l - t := sub_pos.mpr ht.2
  have hEa : E < Real.pi ^ 2 / (l - t) ^ 2 := by
    have h1 : Real.pi ^ 2 / l ^ 2 ≤ Real.pi ^ 2 / (l - t) ^ 2 :=
      div_le_div_of_nonneg_left (sq_nonneg Real.pi) (sq_pos_of_pos ha) (by nlinarith [ht.1, ht.2])
    linarith
  have hV_cont_t : Continuous (fun η : Euc k => V η t) :=
    hV_cont.comp (show Continuous (fun η : Euc k => (η, t)) from continuous_id.prodMk continuous_const)
  set B : Set (Euc k) := Metric.ball (0 : Euc k) R
  set B' : Set (Euc k) := Metric.ball (0 : Euc k) R'
  have hB'_cpt : IsCompact (Metric.closedBall (0 : Euc k) R') := isCompact_closedBall _ _
  have hcont_d : Continuous (fun η : Euc k => dFunc E (l - t) (2 * Real.pi * ‖η‖)) :=
    (FreeSlab.continuousOn_dFunc ha hEa).comp_continuous (continuous_const.mul continuous_norm)
      fun η => mul_nonneg (by positivity) (norm_nonneg η)
  have hInt_L' : IntegrableOn (fun η : Euc k => dFunc E (l - t) (2 * Real.pi * ‖η‖) * ‖V η t‖ ^ 2) B' :=
    ((hcont_d.mul (hV_cont_t.norm.pow 2)).continuousOn.integrableOn_compact
      hB'_cpt).mono_set Metric.ball_subset_closedBall
  have hInt_prod' : IntegrableOn (fun q : Euc k × ℝ =>
      ‖V' q.1 q.2‖ ^ 2 + ((2 * Real.pi * ‖q.1‖) ^ 2 - E) * ‖V q.1 q.2‖ ^ 2) (B' ×ˢ Set.Ioo t l) := by
    have hc : Continuous (fun q : Euc k × ℝ =>
        ‖V' q.1 q.2‖ ^ 2 + ((2 * Real.pi * ‖q.1‖) ^ 2 - E) * ‖V q.1 q.2‖ ^ 2) :=
      ((hV'_cont.norm).pow 2).add
        ((((continuous_const.mul (continuous_norm.comp continuous_fst)).pow 2).sub continuous_const).mul
          ((hV_cont.norm).pow 2))
    exact (hc.continuousOn.integrableOn_compact (hB'_cpt.prod isCompact_Icc)).mono_set
      (Set.prod_mono Metric.ball_subset_closedBall Set.Ioo_subset_Icc_self)
  have hInt_2d' : Integrable ((B' ×ˢ Set.Ioo t l).indicator fun q : Euc k × ℝ =>
      ‖V' q.1 q.2‖ ^ 2 + ((2 * Real.pi * ‖q.1‖) ^ 2 - E) * ‖V q.1 q.2‖ ^ 2)
      ((volume : Measure (Euc k)).prod (volume : Measure ℝ)) := by
    rw [← Measure.volume_eq_prod]
    exact hInt_prod'.integrable_indicator (measurableSet_ball.prod measurableSet_Ioo)
  have hInt_R' : IntegrableOn (fun η : Euc k =>
      ∫ x in Set.Ioo t l, (‖V' η x‖ ^ 2 + ((2 * Real.pi * ‖η‖) ^ 2 - E) * ‖V η x‖ ^ 2)) B' := by
    have h1 := hInt_2d'.integral_prod_left.integrableOn (s := B')
    refine h1.congr_fun (fun η hη => ?_) measurableSet_ball
    rw [← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Set.Ioo t l <;> simp [hη, hx]
  have hFub' : ∫ η in B', dFunc E (l - t) (2 * Real.pi * ‖η‖) * ‖V η t‖ ^ 2 ≤
      ∫ x in Set.Ioo t l, ∫ η in B', (‖V' η x‖ ^ 2 + ((2 * Real.pi * ‖η‖) ^ 2 - E) * ‖V η x‖ ^ 2) := by
    calc ∫ η in B', dFunc E (l - t) (2 * Real.pi * ‖η‖) * ‖V η t‖ ^ 2
        ≤ ∫ η in B', ∫ x in Set.Ioo t l, (‖V' η x‖ ^ 2 + ((2 * Real.pi * ‖η‖) ^ 2 - E) * ‖V η x‖ ^ 2) :=
          setIntegral_mono_on hInt_L' hInt_R' measurableSet_ball fun η _ => hpt_η η
      _ = ∫ q : Euc k × ℝ, (B' ×ˢ Set.Ioo t l).indicator
            (fun q => ‖V' q.1 q.2‖ ^ 2 + ((2 * Real.pi * ‖q.1‖) ^ 2 - E) * ‖V q.1 q.2‖ ^ 2) q
            ∂((volume : Measure (Euc k)).prod (volume : Measure ℝ)) := by
          rw [MeasureTheory.integral_prod _ hInt_2d', ← integral_indicator measurableSet_ball]
          refine integral_congr_ae (Eventually.of_forall fun η => ?_)
          dsimp only
          by_cases hη : η ∈ B'
          · rw [Set.indicator_of_mem hη, ← integral_indicator measurableSet_Ioo]
            refine integral_congr_ae (Eventually.of_forall fun x => ?_)
            by_cases hx : x ∈ Set.Ioo t l <;> simp [hη, hx]
          · rw [Set.indicator_of_notMem hη]
            refine (integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)).symm
            change (B' ×ˢ Set.Ioo t l).indicator _ (η, x) = 0
            rw [Set.indicator_of_notMem (fun (h : (η, x) ∈ B' ×ˢ Set.Ioo t l) => hη h.1)]
      _ = ∫ x in Set.Ioo t l, ∫ η in B', (‖V' η x‖ ^ 2 + ((2 * Real.pi * ‖η‖) ^ 2 - E) * ‖V η x‖ ^ 2) := by
          rw [MeasureTheory.integral_prod_symm _ hInt_2d', ← integral_indicator measurableSet_Ioo]
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          dsimp only
          by_cases hx : x ∈ Set.Ioo t l
          · rw [Set.indicator_of_mem hx, ← integral_indicator measurableSet_ball]
            refine integral_congr_ae (Eventually.of_forall fun η => ?_)
            dsimp only
            by_cases hη : η ∈ B'
            · rw [Set.indicator_of_mem (show (η, x) ∈ B' ×ˢ Set.Ioo t l from ⟨hη, hx⟩),
                Set.indicator_of_mem (show η ∈ Metric.ball (0 : Euc k) R' from hη)]
            · rw [Set.indicator_of_notMem (show (η, x) ∉ B' ×ˢ Set.Ioo t l from fun h => hη h.1),
                Set.indicator_of_notMem (show η ∉ Metric.ball (0 : Euc k) R' from hη)]
          · rw [Set.indicator_of_notMem hx]
            refine integral_eq_zero_of_ae (Eventually.of_forall fun η => ?_)
            change (B' ×ˢ Set.Ioo t l).indicator _ (η, x) = 0
            rw [Set.indicator_of_notMem (fun (h : (η, x) ∈ B' ×ˢ Set.Ioo t l) => hx h.2)]
  have hL_split : dFunc E (l - t) 0 * (∫ η in B', ‖V η t‖ ^ 2) +
      (∫ η in B, hFunc E (l - t) (2 * Real.pi * ‖η‖) * ‖V η t‖ ^ 2) ≤
      ∫ η in B', dFunc E (l - t) (2 * Real.pi * ‖η‖) * ‖V η t‖ ^ 2 := by
    have hi1 : IntegrableOn (fun η : Euc k => dFunc E (l - t) 0 * ‖V η t‖ ^ 2) B' :=
      ((continuous_const.mul (hV_cont_t.norm.pow 2)).continuousOn.integrableOn_compact
        hB'_cpt).mono_set Metric.ball_subset_closedBall
    have hi2 : IntegrableOn (fun η : Euc k => hFunc E (l - t) (2 * Real.pi * ‖η‖) * ‖V η t‖ ^ 2) B' :=
      (((hcont_d.sub continuous_const).mul (hV_cont_t.norm.pow 2)).continuousOn.integrableOn_compact
        hB'_cpt).mono_set Metric.ball_subset_closedBall
    have heq : ∫ η in B', dFunc E (l - t) (2 * Real.pi * ‖η‖) * ‖V η t‖ ^ 2 =
        dFunc E (l - t) 0 * (∫ η in B', ‖V η t‖ ^ 2) +
        ∫ η in B', hFunc E (l - t) (2 * Real.pi * ‖η‖) * ‖V η t‖ ^ 2 := by
      rw [← integral_const_mul, ← integral_add hi1 hi2]
      refine setIntegral_congr_fun measurableSet_ball fun η _ => by unfold hFunc; ring
    rw [heq]
    have hmono : ∫ η in B, hFunc E (l - t) (2 * Real.pi * ‖η‖) * ‖V η t‖ ^ 2 ≤
        ∫ η in B', hFunc E (l - t) (2 * Real.pi * ‖η‖) * ‖V η t‖ ^ 2 :=
      setIntegral_mono_set hi2 (Eventually.of_forall fun η =>
        mul_nonneg (FreeSlab.hFunc_nonneg ha hEa (by positivity)) (sq_nonneg _))
        (Eventually.of_forall (Metric.ball_subset_ball hRR'))
    linarith
  exact hL_split.trans hFub'

/-- Helper step 1 for `smooth_remEnergy_ge_fourier_ball`: Picone + Fubini on `B(0, R') × (t, l)`. -/
lemma smooth_remEnergy_ball_fubini {k : ℕ} {E l t R R' : ℝ} (ht : t ∈ Set.Ioo 0 l)
    (hE : E < Real.pi ^ 2 / l ^ 2) (hRR' : R ≤ R')
    {F : SlabPoint k → ℝ} (hF_cd : ContDiff ℝ (∞ : WithTop ℕ∞) F) (hF_cs : HasCompactSupport F)
    (hFl : ∀ y : Euc k, F (l, y) = 0) :
    dFunc E (l - t) 0 * (∫ η in Metric.ball (0 : Euc k) R', ‖sliceFourier F η t‖ ^ 2) +
      (∫ η in Metric.ball (0 : Euc k) R,
        hFunc E (l - t) (2 * Real.pi * ‖η‖) * ‖sliceFourier F η t‖ ^ 2) ≤
    ∫ x in Set.Ioo t l, ∫ η in Metric.ball (0 : Euc k) R',
      (‖sliceFourier (pdT F) η x‖ ^ 2 + ((2 * Real.pi * ‖η‖) ^ 2 - E) * ‖sliceFourier F η x‖ ^ 2) := by
  have ha : 0 < l - t := sub_pos.mpr ht.2
  have hEa : E < Real.pi ^ 2 / (l - t) ^ 2 := by
    have h1 : Real.pi ^ 2 / l ^ 2 ≤ Real.pi ^ 2 / (l - t) ^ 2 :=
      div_le_div_of_nonneg_left (sq_nonneg Real.pi) (sq_pos_of_pos ha) (by nlinarith [ht.1, ht.2])
    linarith
  have hF1 := hF_cd.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)
  have hpdT_cont : Continuous (pdT F) := (hF1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hpdT_cs : HasCompactSupport (pdT F) :=
    HasCompactSupport.comp_left (hF_cs.fderiv ℝ) (g := fun L : SlabPoint k →L[ℝ] ℝ => L (1, 0)) rfl
  have hV_cont : Continuous (fun q : Euc k × ℝ => sliceFourier F q.1 q.2) :=
    continuous_sliceFourier_of_compact hF_cd.continuous hF_cs
  have hV'_cont : Continuous (fun q : Euc k × ℝ => sliceFourier (pdT F) q.1 q.2) :=
    continuous_sliceFourier_of_compact hpdT_cont hpdT_cs
  refine ball_fubini_abstract ht hE hRR' (sliceFourier F) (sliceFourier (pdT F)) hV_cont hV'_cont fun η => ?_
  have hVl0 : sliceFourier F η l = 0 := by
    unfold sliceFourier; rw [Real.fourier_eq]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun y => by simp [toComplexFn, hFl y])
  have hV'_cont_η : Continuous (fun x : ℝ => sliceFourier (pdT F) η x) :=
    continuous_uncurry_left (f := sliceFourier (pdT F)) hV'_cont η
  exact complex_oneDim_energy_ge_dFunc (v := sliceFourier F η) (v' := sliceFourier (pdT F) η)
    ht.2 hEa (by positivity) (smooth_slice_fourier_deriv hF_cd hF_cs η) hV'_cont_η hVl0

/-- Abstract slicewise integration step on `B(0, R') × (t, l)` with opaque `V, V', g`. -/
lemma ball_plancherel_abstract {k : ℕ} {E l t R' : ℝ}
    (V V' : Euc k → ℝ → ℂ) (g : ℝ → ℝ)
    (hV_cont : Continuous (fun q : Euc k × ℝ => V q.1 q.2))
    (hV'_cont : Continuous (fun q : Euc k × ℝ => V' q.1 q.2))
    (hg_int : IntegrableOn g (Set.Ioo t l))
    (hpl1 : ∀ x ∈ Set.Ioo t l,
      (∫ η in Metric.ball (0 : Euc k) R', ‖V' η x‖ ^ 2) +
        (∫ η in Metric.ball (0 : Euc k) R', (2 * Real.pi * ‖η‖) ^ 2 * ‖V η x‖ ^ 2) ≤ g x) :
    ∫ x in Set.Ioo t l, ∫ η in Metric.ball (0 : Euc k) R',
      (‖V' η x‖ ^ 2 + ((2 * Real.pi * ‖η‖) ^ 2 - E) * ‖V η x‖ ^ 2) ≤
    (∫ x in Set.Ioo t l, g x) -
    E * (∫ x in Set.Ioo t l, ∫ η in Metric.ball (0 : Euc k) R', ‖V η x‖ ^ 2) := by
  set B' : Set (Euc k) := Metric.ball (0 : Euc k) R'
  have hB'_cpt : IsCompact (Metric.closedBall (0 : Euc k) R') := isCompact_closedBall _ _
  have hV_cont_x : ∀ x : ℝ, Continuous (fun η : Euc k => V η x) := fun x =>
    hV_cont.comp (show Continuous (fun η : Euc k => (η, x)) from continuous_id.prodMk continuous_const)
  have hV'_cont_x : ∀ x : ℝ, Continuous (fun η : Euc k => V' η x) := fun x =>
    hV'_cont.comp (show Continuous (fun η : Euc k => (η, x)) from continuous_id.prodMk continuous_const)
  have hslice_le : ∀ x ∈ Set.Ioo t l,
      ∫ η in B', (‖V' η x‖ ^ 2 + ((2 * Real.pi * ‖η‖) ^ 2 - E) * ‖V η x‖ ^ 2) ≤
      g x - E * (∫ η in B', ‖V η x‖ ^ 2) := by
    intro x hx
    have hi1 : IntegrableOn (fun η : Euc k => ‖V' η x‖ ^ 2) B' :=
      (((hV'_cont_x x).norm.pow 2).continuousOn.integrableOn_compact
        hB'_cpt).mono_set Metric.ball_subset_closedBall
    have hi2 : IntegrableOn (fun η : Euc k => (2 * Real.pi * ‖η‖) ^ 2 * ‖V η x‖ ^ 2) B' :=
      ((((continuous_const.mul continuous_norm).pow 2).mul
        ((hV_cont_x x).norm.pow 2)).continuousOn.integrableOn_compact
        hB'_cpt).mono_set Metric.ball_subset_closedBall
    have hi3 : IntegrableOn (fun η : Euc k => E * ‖V η x‖ ^ 2) B' :=
      ((continuous_const.mul ((hV_cont_x x).norm.pow 2)).continuousOn.integrableOn_compact
        hB'_cpt).mono_set Metric.ball_subset_closedBall
    have hsplit : ∫ η in B', (‖V' η x‖ ^ 2 + ((2 * Real.pi * ‖η‖) ^ 2 - E) * ‖V η x‖ ^ 2) =
        (∫ η in B', ‖V' η x‖ ^ 2) + (∫ η in B', (2 * Real.pi * ‖η‖) ^ 2 * ‖V η x‖ ^ 2) -
          E * (∫ η in B', ‖V η x‖ ^ 2) := by
      rw [← integral_const_mul, integral_add_sub hi1 hi2 hi3]
      refine setIntegral_congr_fun measurableSet_ball fun η _ => by ring
    linarith [hpl1 x hx]
  have hInt_2d' : Integrable ((B' ×ˢ Set.Ioo t l).indicator fun q : Euc k × ℝ =>
      ‖V' q.1 q.2‖ ^ 2 + ((2 * Real.pi * ‖q.1‖) ^ 2 - E) * ‖V q.1 q.2‖ ^ 2)
      ((volume : Measure (Euc k)).prod (volume : Measure ℝ)) := by
    rw [← Measure.volume_eq_prod]
    have hc : Continuous (fun q : Euc k × ℝ =>
        ‖V' q.1 q.2‖ ^ 2 + ((2 * Real.pi * ‖q.1‖) ^ 2 - E) * ‖V q.1 q.2‖ ^ 2) :=
      ((hV'_cont.norm).pow 2).add
        ((((continuous_const.mul (continuous_norm.comp continuous_fst)).pow 2).sub continuous_const).mul
          ((hV_cont.norm).pow 2))
    exact ((hc.continuousOn.integrableOn_compact (hB'_cpt.prod isCompact_Icc)).mono_set
      (Set.prod_mono Metric.ball_subset_closedBall Set.Ioo_subset_Icc_self)).integrable_indicator
      (measurableSet_ball.prod measurableSet_Ioo)
  have hInt_L_x : IntegrableOn (fun x : ℝ => ∫ η in B', (‖V' η x‖ ^ 2 + ((2 * Real.pi * ‖η‖) ^ 2 - E) * ‖V η x‖ ^ 2)) (Set.Ioo t l) := by
    have h1 := hInt_2d'.integral_prod_right.integrableOn (s := Set.Ioo t l)
    refine h1.congr_fun (fun x hx => ?_) measurableSet_Ioo
    rw [← integral_indicator measurableSet_ball]
    refine integral_congr_ae (Eventually.of_forall fun η => ?_)
    dsimp only
    by_cases hη : η ∈ B'
    · rw [Set.indicator_of_mem (show (η, x) ∈ B' ×ˢ Set.Ioo t l from ⟨hη, hx⟩),
        Set.indicator_of_mem (show η ∈ Metric.ball (0 : Euc k) R' from hη)]
    · rw [Set.indicator_of_notMem (show (η, x) ∉ B' ×ˢ Set.Ioo t l from fun h => hη h.1),
        Set.indicator_of_notMem (show η ∉ Metric.ball (0 : Euc k) R' from hη)]
  have hInt_V_x : IntegrableOn (fun x : ℝ => ∫ η in B', ‖V η x‖ ^ 2) (Set.Ioo t l) := by
    have hc : Continuous (fun q : Euc k × ℝ => ‖V q.1 q.2‖ ^ 2) := (hV_cont.norm).pow 2
    have h2d : Integrable ((B' ×ˢ Set.Ioo t l).indicator fun q : Euc k × ℝ => ‖V q.1 q.2‖ ^ 2)
        ((volume : Measure (Euc k)).prod (volume : Measure ℝ)) := by
      rw [← Measure.volume_eq_prod]
      exact ((hc.continuousOn.integrableOn_compact (hB'_cpt.prod isCompact_Icc)).mono_set
        (Set.prod_mono Metric.ball_subset_closedBall Set.Ioo_subset_Icc_self)).integrable_indicator
        (measurableSet_ball.prod measurableSet_Ioo)
    refine h2d.integral_prod_right.integrableOn.congr_fun (fun x hx => ?_) measurableSet_Ioo
    rw [← integral_indicator measurableSet_ball]
    refine integral_congr_ae (Eventually.of_forall fun η => ?_)
    dsimp only
    by_cases hη : η ∈ B'
    · rw [Set.indicator_of_mem (show (η, x) ∈ B' ×ˢ Set.Ioo t l from ⟨hη, hx⟩),
        Set.indicator_of_mem (show η ∈ Metric.ball (0 : Euc k) R' from hη)]
    · rw [Set.indicator_of_notMem (show (η, x) ∉ B' ×ˢ Set.Ioo t l from fun h => hη h.1),
        Set.indicator_of_notMem (show η ∉ Metric.ball (0 : Euc k) R' from hη)]
  rw [← integral_const_mul, ← integral_sub hg_int (hInt_V_x.const_mul E)]
  exact setIntegral_mono_on hInt_L_x (hg_int.sub (hInt_V_x.const_mul E)) measurableSet_Ioo hslice_le

/-- Helper step 2 for `smooth_remEnergy_ge_fourier_ball`: slicewise Plancherel upper bound on `B(0, R')`. -/
lemma smooth_remEnergy_ball_plancherel {k : ℕ} {E l t R' : ℝ}
    {F : SlabPoint k → ℝ} (hF_cd : ContDiff ℝ (∞ : WithTop ℕ∞) F) (hF_cs : HasCompactSupport F) :
    ∫ x in Set.Ioo t l, ∫ η in Metric.ball (0 : Euc k) R',
      (‖sliceFourier (pdT F) η x‖ ^ 2 + ((2 * Real.pi * ‖η‖) ^ 2 - E) * ‖sliceFourier F η x‖ ^ 2) ≤
    (∫ x in Set.Ioo t l, ((∫ y : Euc k, (pdT F (x, y)) ^ 2) +
      (∑ i : Fin k, ∫ y : Euc k, (pdY i F (x, y)) ^ 2))) -
    E * (∫ x in Set.Ioo t l, ∫ η in Metric.ball (0 : Euc k) R', ‖sliceFourier F η x‖ ^ 2) := by
  have hF1 := hF_cd.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)
  have hpdT_cont : Continuous (pdT F) := (hF1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hpdT_cs : HasCompactSupport (pdT F) :=
    HasCompactSupport.comp_left (hF_cs.fderiv ℝ) (g := fun L : SlabPoint k →L[ℝ] ℝ => L (1, 0)) rfl
  have hF_slice_cd : ∀ x : ℝ, ContDiff ℝ (∞ : WithTop ℕ∞) (fun y => F (x, y)) := fun x =>
    hF_cd.comp (contDiff_const.prodMk contDiff_id)
  have hF_slice_cs : ∀ x : ℝ, HasCompactSupport (fun y => F (x, y)) := fun x =>
    HasCompactSupport.of_support_subset_isCompact (hF_cs.image continuous_snd)
      fun y hy => ⟨(x, y), subset_tsupport F hy, rfl⟩
  have hpdT_slice_cd : ∀ x : ℝ, ContDiff ℝ (∞ : WithTop ℕ∞) (fun y => pdT F (x, y)) := fun x =>
    ((hF_cd.fderiv_right (le_refl _)).clm_apply contDiff_const).comp (contDiff_const.prodMk contDiff_id)
  have hpdT_slice_cs : ∀ x : ℝ, HasCompactSupport (fun y => pdT F (x, y)) := fun x =>
    HasCompactSupport.of_support_subset_isCompact (hpdT_cs.image continuous_snd)
      fun y hy => ⟨(x, y), subset_tsupport (pdT F) hy, rfl⟩
  have hV_cont : Continuous (fun q : Euc k × ℝ => sliceFourier F q.1 q.2) :=
    continuous_sliceFourier_of_compact hF_cd.continuous hF_cs
  have hV'_cont : Continuous (fun q : Euc k × ℝ => sliceFourier (pdT F) q.1 q.2) :=
    continuous_sliceFourier_of_compact hpdT_cont hpdT_cs
  have hInt_grad_x : IntegrableOn (fun x : ℝ =>
      (∫ y : Euc k, (pdT F (x, y)) ^ 2) + (∑ i : Fin k, ∫ y : Euc k, (pdY i F (x, y)) ^ 2)) (Set.Ioo t l) := by
    have h1 : Integrable (fun p : SlabPoint k => (pdT F p) ^ 2) :=
      (hpdT_cont.pow 2).integrable_of_hasCompactSupport (by simpa [sq] using hpdT_cs.mul_right)
    have h2 : ∀ i : Fin k, Integrable (fun p : SlabPoint k => (pdY i F p) ^ 2) := fun i => by
      have hcs_i : HasCompactSupport (pdY i F) :=
        HasCompactSupport.comp_left (hF_cs.fderiv ℝ)
          (g := fun L : SlabPoint k →L[ℝ] ℝ => L (0, EuclideanSpace.single i 1)) rfl
      have hcont_i : Continuous (pdY i F) :=
        (hF1.continuous_fderiv one_ne_zero).clm_apply continuous_const
      exact (hcont_i.pow 2).integrable_of_hasCompactSupport (by simpa [sq] using hcs_i.mul_right)
    exact (h1.integral_prod_left.add (integrable_finset_sum_v Finset.univ fun i _ => (h2 i).integral_prod_left)).integrableOn
  refine ball_plancherel_abstract (sliceFourier F) (sliceFourier (pdT F))
    (fun x => (∫ y : Euc k, (pdT F (x, y)) ^ 2) + (∑ i : Fin k, ∫ y : Euc k, (pdY i F (x, y)) ^ 2))
    hV_cont hV'_cont hInt_grad_x fun x _ => ?_
  have hpl1 : ∫ η in Metric.ball (0 : Euc k) R', ‖sliceFourier (pdT F) η x‖ ^ 2 ≤
      ∫ y : Euc k, (pdT F (x, y)) ^ 2 := by
    rw [← fourier_smooth_plancherel (hpdT_slice_cd x) (hpdT_slice_cs x)]
    let hS' : SchwartzMap (Euc k) ℂ :=
      ((hpdT_slice_cs x).comp_left Complex.ofReal_zero).toSchwartzMap
        (Complex.ofRealCLM.contDiff.comp (hpdT_slice_cd x))
    have hInt_all : Integrable (fun η : Euc k => ‖sliceFourier (pdT F) η x‖ ^ 2) :=
      (((𝓕 hS').memLp 2 two_ne_zero volume).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top).congr
        (.of_forall fun η => by simp only [ENNReal.toReal_ofNat, Real.rpow_two]; rfl)
    exact setIntegral_le_integral hInt_all (Eventually.of_forall fun _ => sq_nonneg _)
  have hpl2 : ∫ η in Metric.ball (0 : Euc k) R', (2 * Real.pi * ‖η‖) ^ 2 * ‖sliceFourier F η x‖ ^ 2 ≤
      ∑ i : Fin k, ∫ y : Euc k, (pdY i F (x, y)) ^ 2 := by
    have hpdY_eq : ∀ i : Fin k, ∀ y : Euc k,
        fderiv ℝ (fun z => F (x, z)) y (EuclideanSpace.single i 1) = pdY i F (x, y) := fun i y => by
      have h1 : HasFDerivAt (fun z : Euc k => (x, z))
          ((0 : Euc k →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (Euc k))) y :=
        (hasFDerivAt_const x y).prodMk (hasFDerivAt_id y)
      have hcomp := ((hF1.differentiable one_ne_zero (x, y)).hasFDerivAt.comp y h1).fderiv
      change fderiv ℝ (F ∘ fun z => (x, z)) y (EuclideanSpace.single i 1) = pdY i F (x, y)
      rw [hcomp]; simp [pdY]
    have hgrad := fourier_smooth_grad_plancherel (hF_slice_cd x) (hF_slice_cs x)
    have hV_cont_x : Continuous (fun η : Euc k => sliceFourier F η x) :=
      continuous_uncurry_right (f := sliceFourier F) hV_cont x
    have hInt_grad : Integrable (fun η : Euc k => (2 * Real.pi * ‖η‖) ^ 2 * ‖sliceFourier F η x‖ ^ 2) := by
      let Sx : SchwartzMap (Euc k) ℂ :=
        ((hF_slice_cs x).comp_left Complex.ofReal_zero).toSchwartzMap
          (Complex.ofRealCLM.contDiff.comp (hF_slice_cd x))
      have h1 := ((𝓕 Sx).integrable_pow_mul volume 2)
      obtain ⟨C0, hC0⟩ := (𝓕 Sx).decay' 0 0
      have hC0_nn : 0 ≤ C0 := le_trans (by positivity) (hC0 0)
      refine (h1.const_mul ((2 * Real.pi) ^ 2 * C0)).mono'
        ((((continuous_const.mul continuous_norm).pow 2).mul
          (hV_cont_x.norm.pow 2)).aestronglyMeasurable)
        (Eventually.of_forall fun η => ?_)
      rw [Real.norm_of_nonneg (by positivity), mul_pow]
      have hbd : ‖(𝓕 Sx) η‖ ≤ C0 := by
        change ‖(𝓕 Sx).toFun η‖ ≤ C0
        simpa using hC0 η
      have hVeq : ‖sliceFourier F η x‖ = ‖(𝓕 Sx) η‖ := rfl
      have hsq : ‖sliceFourier F η x‖ ^ 2 ≤ C0 * ‖(𝓕 Sx) η‖ := by
        rw [hVeq]; nlinarith [norm_nonneg ((𝓕 Sx) η)]
      exact (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq (by ring)
    have hle := setIntegral_le_integral (s := Metric.ball (0 : Euc k) R') hInt_grad
      (Eventually.of_forall fun _ => by positivity)
    have hsum_eq : ∑ i : Fin k, ∫ y : Euc k, (fderiv ℝ (fun z => F (x, z)) y (EuclideanSpace.single i 1)) ^ 2 =
        ∑ i : Fin k, ∫ y : Euc k, (pdY i F (x, y)) ^ 2 :=
      Finset.sum_congr rfl fun i _ => integral_congr_ae (Eventually.of_forall fun y => by
        dsimp only; rw [hpdY_eq i y])
    exact hle.trans_eq (hgrad.trans hsum_eq)
  exact add_le_add hpl1 hpl2

/-- Fourier energy lower bound on any ball `B(0, R)` for a smooth compactly supported function `F`
on `ℝ × ℝ^k` vanishing at `x = l`! -/
lemma smooth_remEnergy_ge_fourier_ball {k : ℕ} {E l t R : ℝ} (ht : t ∈ Set.Ioo 0 l)
    (hE : E < Real.pi ^ 2 / l ^ 2) (hR : 0 ≤ R)
    {F : SlabPoint k → ℝ} (hF_cd : ContDiff ℝ (∞ : WithTop ℕ∞) F) (hF_cs : HasCompactSupport F)
    (hFl : ∀ y : Euc k, F (l, y) = 0) :
    dFunc E (l - t) 0 * (∫ y : Euc k, (F (t, y)) ^ 2) +
      ∫ η in Metric.ball (0 : Euc k) R,
        hFunc E (l - t) (2 * Real.pi * ‖η‖) * ‖𝓕 (toComplexFn (fun y => F (t, y))) η‖ ^ 2 ≤
      ∫ p in Set.Ioo t l ×ˢ (Set.univ : Set (Euc k)),
        ((pdT F p) ^ 2 + (∑ i : Fin k, (pdY i F p) ^ 2) - E * (F p) ^ 2) := by
  have hF1 := hF_cd.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)
  have hpdT_cont : Continuous (pdT F) := (hF1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hpdT_cs : HasCompactSupport (pdT F) :=
    HasCompactSupport.comp_left (hF_cs.fderiv ℝ) (g := fun L : SlabPoint k →L[ℝ] ℝ => L (1, 0)) rfl
  have hF_slice_cd : ∀ x : ℝ, ContDiff ℝ (∞ : WithTop ℕ∞) (fun y => F (x, y)) := fun x =>
    hF_cd.comp (contDiff_const.prodMk contDiff_id)
  have hF_slice_cs : ∀ x : ℝ, HasCompactSupport (fun y => F (x, y)) := fun x =>
    HasCompactSupport.of_support_subset_isCompact (hF_cs.image continuous_snd)
      fun y hy => ⟨(x, y), subset_tsupport F hy, rfl⟩
  set V := sliceFourier F
  have hV_cont : Continuous (fun q : Euc k × ℝ => V q.1 q.2) :=
    continuous_sliceFourier_of_compact hF_cd.continuous hF_cs
  have hstep_R' : ∀ R' : ℝ, R ≤ R' →
      dFunc E (l - t) 0 * (∫ η in Metric.ball (0 : Euc k) R', ‖V η t‖ ^ 2) +
        (∫ η in Metric.ball (0 : Euc k) R, hFunc E (l - t) (2 * Real.pi * ‖η‖) * ‖V η t‖ ^ 2) ≤
      (∫ x in Set.Ioo t l, ((∫ y : Euc k, (pdT F (x, y)) ^ 2) +
        (∑ i : Fin k, ∫ y : Euc k, (pdY i F (x, y)) ^ 2))) -
      E * (∫ x in Set.Ioo t l, ∫ η in Metric.ball (0 : Euc k) R', ‖V η x‖ ^ 2) :=
    fun R' hRR' => (smooth_remEnergy_ball_fubini ht hE hRR' hF_cd hF_cs hFl).trans
      (smooth_remEnergy_ball_plancherel hF_cd hF_cs)
  -- Step 5: Send R' = R + n → ∞!
  have hV_lim_x : ∀ x : ℝ, Tendsto (fun n : ℕ => ∫ η in Metric.ball (0 : Euc k) (R + (n : ℝ)), ‖V η x‖ ^ 2)
      atTop (𝓝 (∫ y : Euc k, (F (x, y)) ^ 2)) := by
    intro x
    rw [← fourier_smooth_plancherel (hF_slice_cd x) (hF_slice_cs x)]
    let hSx : SchwartzMap (Euc k) ℂ :=
      ((hF_slice_cs x).comp_left Complex.ofReal_zero).toSchwartzMap
        (Complex.ofRealCLM.contDiff.comp (hF_slice_cd x))
    have hInt_all : Integrable (fun η : Euc k => ‖V η x‖ ^ 2) :=
      (((𝓕 hSx).memLp 2 two_ne_zero volume).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top).congr
        (.of_forall fun η => by simp only [ENNReal.toReal_ofNat, Real.rpow_two]; rfl)
    have hrew : (fun n : ℕ => ∫ η in Metric.ball (0 : Euc k) (R + (n : ℝ)), ‖V η x‖ ^ 2) =
        fun n : ℕ => ∫ η : Euc k, (Metric.ball (0 : Euc k) (R + (n : ℝ))).indicator (fun η => ‖V η x‖ ^ 2) η := by
      ext n; exact (integral_indicator measurableSet_ball).symm
    rw [hrew]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun η => ‖V η x‖ ^ 2)
      (fun _ => hInt_all.aestronglyMeasurable.indicator measurableSet_ball) hInt_all
      (fun n => Eventually.of_forall fun η => by
        by_cases hη : η ∈ Metric.ball (0 : Euc k) (R + (n : ℝ))
        · rw [Set.indicator_of_mem hη, Real.norm_of_nonneg (sq_nonneg _)]
        · rw [Set.indicator_of_notMem hη, norm_zero]; exact sq_nonneg _)
      (Eventually.of_forall fun η => ?_)
    obtain ⟨N, hN⟩ := exists_nat_gt ‖η‖
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
    have hmem : η ∈ Metric.ball (0 : Euc k) (R + (n : ℝ)) := by
      rw [Metric.mem_ball, dist_zero_right]
      have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    rw [Set.indicator_of_mem hmem]; rfl
  have hF2_x_int : Integrable (fun x : ℝ => ∫ y : Euc k, (F (x, y)) ^ 2) :=
    ((hF_cd.continuous.pow 2).integrable_of_hasCompactSupport (by simpa [sq] using hF_cs.mul_right)).integral_prod_left
  have hR_lim_x : Tendsto (fun n : ℕ => ∫ x in Set.Ioo t l, ∫ η in Metric.ball (0 : Euc k) (R + (n : ℝ)), ‖V η x‖ ^ 2)
      atTop (𝓝 (∫ x in Set.Ioo t l, ∫ y : Euc k, (F (x, y)) ^ 2)) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun x => ∫ y : Euc k, (F (x, y)) ^ 2)
      ?_ hF2_x_int.integrableOn ?_ ?_
    · intro n
      have hc : Continuous (fun q : Euc k × ℝ => ‖V q.1 q.2‖ ^ 2) := (hV_cont.norm).pow 2
      have h2d : Integrable ((Metric.ball (0 : Euc k) (R + (n : ℝ)) ×ˢ Set.Ioo t l).indicator fun q : Euc k × ℝ => ‖V q.1 q.2‖ ^ 2)
          ((volume : Measure (Euc k)).prod (volume : Measure ℝ)) := by
        rw [← Measure.volume_eq_prod]
        exact ((hc.continuousOn.integrableOn_compact ((isCompact_closedBall _ _).prod isCompact_Icc)).mono_set
          (Set.prod_mono Metric.ball_subset_closedBall Set.Ioo_subset_Icc_self)).integrable_indicator
          (measurableSet_ball.prod measurableSet_Ioo)
      exact (h2d.integral_prod_right.integrableOn.congr_fun (fun x hx => by
        rw [← integral_indicator measurableSet_ball]
        refine integral_congr_ae (Eventually.of_forall fun η => ?_)
        by_cases hη : η ∈ Metric.ball (0 : Euc k) (R + (n : ℝ))
        · simp [Set.indicator_of_mem hη, Set.indicator_of_mem (show (η, x) ∈ Metric.ball (0 : Euc k) (R + (n : ℝ)) ×ˢ Set.Ioo t l from ⟨hη, hx⟩)]
        · simp [Set.indicator_of_notMem hη, Set.indicator_of_notMem (show (η, x) ∉ Metric.ball (0 : Euc k) (R + (n : ℝ)) ×ˢ Set.Ioo t l from fun h => hη h.1)])
        measurableSet_Ioo).aestronglyMeasurable
    · intro n; filter_upwards [ae_restrict_mem measurableSet_Ioo] with x _
      rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_ball fun _ _ => sq_nonneg _),
        ← fourier_smooth_plancherel (hF_slice_cd x) (hF_slice_cs x)]
      let hSx : SchwartzMap (Euc k) ℂ :=
        ((hF_slice_cs x).comp_left Complex.ofReal_zero).toSchwartzMap
          (Complex.ofRealCLM.contDiff.comp (hF_slice_cd x))
      have hInt_all : Integrable (fun η : Euc k => ‖V η x‖ ^ 2) :=
        (((𝓕 hSx).memLp 2 two_ne_zero volume).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top).congr
          (.of_forall fun η => by simp only [ENNReal.toReal_ofNat, Real.rpow_two]; rfl)
      exact setIntegral_le_integral hInt_all (Eventually.of_forall fun _ => sq_nonneg _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x _
      exact hV_lim_x x
  have hlim_L := ((hV_lim_x t).const_mul (dFunc E (l - t) 0)).add
    (tendsto_const_nhds (x := ∫ η in Metric.ball (0 : Euc k) R, hFunc E (l - t) (2 * Real.pi * ‖η‖) * ‖V η t‖ ^ 2))
  have hlim_R := (tendsto_const_nhds (x := ∫ x in Set.Ioo t l,
      ((∫ y : Euc k, (pdT F (x, y)) ^ 2) + (∑ i : Fin k, ∫ y : Euc k, (pdY i F (x, y)) ^ 2)))).sub
    (hR_lim_x.const_mul E)
  have hfin := le_of_tendsto_of_tendsto hlim_L hlim_R
    (Eventually.of_forall fun n => hstep_R' (R + (n : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  -- Identify the RHS iterated integral with ∫_{(t, l) × ℝ^k} ((∂_t F)² + ∑ (∂_{y_i} F)² - E F²)!
  have hRHS_eq : (∫ x in Set.Ioo t l, ((∫ y : Euc k, (pdT F (x, y)) ^ 2) +
        (∑ i : Fin k, ∫ y : Euc k, (pdY i F (x, y)) ^ 2))) -
      E * (∫ x in Set.Ioo t l, ∫ y : Euc k, (F (x, y)) ^ 2) =
      ∫ p in Set.Ioo t l ×ˢ (Set.univ : Set (Euc k)),
        ((pdT F p) ^ 2 + (∑ i : Fin k, (pdY i F p) ^ 2) - E * (F p) ^ 2) := by
    let St : Set (SlabPoint k) := Set.Ioo t l ×ˢ (Set.univ : Set (Euc k))
    have hSt : MeasurableSet St := measurableSet_Ioo.prod MeasurableSet.univ
    have h1 : Integrable (fun p : SlabPoint k => (pdT F p) ^ 2) :=
      (hpdT_cont.pow 2).integrable_of_hasCompactSupport (by simpa [sq] using hpdT_cs.mul_right)
    have h2 : ∀ i : Fin k, Integrable (fun p : SlabPoint k => (pdY i F p) ^ 2) := fun i => by
      have hcs_i : HasCompactSupport (pdY i F) :=
        HasCompactSupport.comp_left (hF_cs.fderiv ℝ)
          (g := fun L : SlabPoint k →L[ℝ] ℝ => L (0, EuclideanSpace.single i 1)) rfl
      have hcont_i : Continuous (pdY i F) :=
        (hF1.continuous_fderiv one_ne_zero).clm_apply continuous_const
      exact (hcont_i.pow 2).integrable_of_hasCompactSupport (by simpa [sq] using hcs_i.mul_right)
    have h3 : Integrable (fun p : SlabPoint k => (F p) ^ 2) :=
      (hF_cd.continuous.pow 2).integrable_of_hasCompactSupport (by simpa [sq] using hF_cs.mul_right)
    have hFub_fn : ∀ (g : SlabPoint k → ℝ), Integrable g →
        ∫ x in Set.Ioo t l, ∫ y : Euc k, g (x, y) = ∫ p in St, g p := fun g hg => by
      rw [← integral_indicator hSt, Measure.volume_eq_prod, MeasureTheory.integral_prod _ (hg.indicator hSt),
        ← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      by_cases hx : x ∈ Set.Ioo t l
      · rw [Set.indicator_of_mem hx]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        change g (x, y) = St.indicator g (x, y)
        rw [Set.indicator_of_mem (show (x, y) ∈ St from ⟨hx, trivial⟩)]
      · rw [Set.indicator_of_notMem hx]
        refine (integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)).symm
        change St.indicator g (x, y) = 0
        rw [Set.indicator_of_notMem (fun (h : (x, y) ∈ St) => hx h.1)]
    rw [integral_add h1.integral_prod_left.integrableOn
        (integrable_finset_sum_v Finset.univ fun i _ => (h2 i).integral_prod_left).integrableOn,
      integral_finset_sum_v Finset.univ fun i _ => (h2 i).integral_prod_left.integrableOn,
      hFub_fn _ h1, hFub_fn _ h3]
    have hsum_fub : ∑ i : Fin k, ∫ x in Set.Ioo t l, ∫ y : Euc k, (pdY i F (x, y)) ^ 2 =
        ∫ p in St, ∑ i : Fin k, (pdY i F p) ^ 2 := by
      rw [integral_finset_sum_v Finset.univ fun i _ => (h2 i).integrableOn]
      exact Finset.sum_congr rfl fun i _ => hFub_fn _ (h2 i)
    rw [hsum_fub, ← integral_const_mul, integral_add_sub h1.integrableOn
      (integrable_finset_sum_v Finset.univ fun i _ => (h2 i).integrableOn) (h3.const_mul E).integrableOn]
  dsimp only [V, sliceFourier] at hfin
  linarith

/-- For any open `S ⊆ ℝ^k` of finite measure and any `φ ∈ L²(S)`, `φ` is integrable and its
pointwise Fourier transform `𝓕 φ_ℂ` satisfies Plancherel `∫ ‖𝓕 φ_ℂ η‖² dη = ‖φ‖²`. -/
lemma l2Section_fourier_plancherel {k : ℕ} {S : Set (Euc k)} (hS_open : IsOpen S)
    (hS_fin : volume S < ⊤) (φ : L2Plane k) (hφ : φ ∈ L2SectionSubmodule k S) :
    Integrable (fun η : Euc k => ‖𝓕 (toComplexFn (φ : Euc k → ℝ)) η‖ ^ 2) ∧
    ∫ η : Euc k, ‖𝓕 (toComplexFn (φ : Euc k → ℝ)) η‖ ^ 2 = ‖φ‖ ^ 2 := by
  let φSec : L2Section k S := ⟨φ, hφ⟩
  -- Approximate φSec by smooth compactly supported g_n ∈ TestFnPlane k S!
  choose gn _ hgn using fun n : ℕ =>
    EndOperators.exists_testFnPlane_approx hS_open φSec (ε := 1 / ((n : ℝ) + 1)) (by positivity)
  have hgn_lim : Tendsto (fun n => (toL2Section (gn n) : L2Plane k)) atTop (𝓝 φ) := by
    rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun n hn => ?_⟩; rw [dist_eq_norm]
    exact (hgn n).trans (by
      have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
      have h2 : 1 / ε < (N : ℝ) + 1 := lt_trans hN (by linarith)
      exact h1.trans_lt ((div_lt_iff₀ (by positivity)).mpr (by have := (div_lt_iff₀ hε).mp h2; linarith)))
  -- Lift to Lp ℂ 2 volume via Complex.ofRealCLM
  let liftC : L2Plane k →L[ℝ] Lp ℂ 2 (volume : Measure (Euc k)) :=
    LinearMap.mkContinuous
      { toFun := fun f => (memLp_toComplexFn f).toLp (toComplexFn (f : Euc k → ℝ))
        map_add' := fun f g => by
          ext1
          filter_upwards [MemLp.coeFn_toLp (memLp_toComplexFn (f + g)),
            Lp.coeFn_add ((memLp_toComplexFn f).toLp _) ((memLp_toComplexFn g).toLp _),
            MemLp.coeFn_toLp (memLp_toComplexFn f), MemLp.coeFn_toLp (memLp_toComplexFn g), Lp.coeFn_add f g]
            with y h1 h2 h3 h4 h5
          rw [h1, h2, Pi.add_apply, h3, h4]
          change (((f + g : L2Plane k) : Euc k → ℝ) y : ℂ) = (((f : Euc k → ℝ) y : ℂ) + ((g : Euc k → ℝ) y : ℂ))
          rw [h5, Pi.add_apply, Complex.ofReal_add]
        map_smul' := fun c f => by
          ext1; simp only [RingHom.id_apply]
          filter_upwards [MemLp.coeFn_toLp (memLp_toComplexFn (c • f)),
            Lp.coeFn_smul c ((memLp_toComplexFn f).toLp _), MemLp.coeFn_toLp (memLp_toComplexFn f), Lp.coeFn_smul c f]
            with y h1 h2 h3 h4
          rw [h1, h2, Pi.smul_apply, h3]
          change (((c • f : L2Plane k) : Euc k → ℝ) y : ℂ) = c • ((f : Euc k → ℝ) y : ℂ)
          rw [h4, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.real_smul] }
      1
      (fun f => by
        rw [one_mul]
        have hsq : ‖((memLp_toComplexFn f).toLp (toComplexFn (f : Euc k → ℝ)) : Lp ℂ 2 volume)‖ ^ 2 = ‖f‖ ^ 2 := by
          rw [norm_sq_L2_complex, ← real_inner_self_eq_norm_sq, L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [MemLp.coeFn_toLp (memLp_toComplexFn f)] with y hy
          rw [hy]; simp [toComplexFn, RCLike.inner_apply, sq]
        change ‖((memLp_toComplexFn f).toLp (toComplexFn (f : Euc k → ℝ)) : Lp ℂ 2 volume)‖ ≤ ‖f‖
        nlinarith [norm_nonneg ((memLp_toComplexFn f).toLp (toComplexFn (f : Euc k → ℝ)) : Lp ℂ 2 volume), norm_nonneg f])
  have hlift_norm : ∀ f : L2Plane k, ‖liftC f‖ = ‖f‖ := fun f => by
    have hsq : ‖liftC f‖ ^ 2 = ‖f‖ ^ 2 := by
      rw [norm_sq_L2_complex, ← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp (memLp_toComplexFn f)] with y hy
      change ‖((memLp_toComplexFn f).toLp (toComplexFn (f : Euc k → ℝ)) : Euc k → ℂ) y‖ ^ 2 = _
      rw [hy]; simp [toComplexFn, RCLike.inner_apply, sq]
    nlinarith [norm_nonneg (liftC f), norm_nonneg f]
  -- Pointwise convergence 𝓕 (gn n) η → 𝓕 φ η for EVERY η ∈ Euc k (since gn n → φ in L¹(S)!)
  have hpt_lim : ∀ η : Euc k,
      Tendsto (fun n => 𝓕 (toComplexFn (gn n).toFun) η) atTop
        (𝓝 (𝓕 (toComplexFn (φ : Euc k → ℝ)) η)) := by
    intro η
    have hL1_diff : ∀ n : ℕ, ∫ y : Euc k, |((toL2Section (gn n) : L2Plane k) : Euc k → ℝ) y - (φ : Euc k → ℝ) y| ≤
        Real.sqrt (volume S).toReal * ‖(toL2Section (gn n) : L2Plane k) - φ‖ := fun n => by
      have h1 := (EndOperators.integral_abs_le_sqrt_area_mul_norm hS_fin hS_open.measurableSet
        (toL2Section (gn n) - φSec)).2
      have hae : (fun y : Euc k => |((toL2Section (gn n) - φSec : L2Section k S) : Euc k → ℝ) y|) =ᵐ[volume]
          fun y => |((toL2Section (gn n) : L2Plane k) : Euc k → ℝ) y - (φ : Euc k → ℝ) y| := by
        filter_upwards [Lp.coeFn_sub (toL2Section (gn n) : L2Plane k) φ] with y hy
        change |((toL2Section (gn n) : L2Plane k) - φ : L2Plane k) y| = _
        rw [hy, Pi.sub_apply]
      rwa [integral_congr_ae hae] at h1
    have hInt_φ : Integrable (toComplexFn (φ : Euc k → ℝ)) := by
      have h1 := (EndOperators.integral_abs_le_sqrt_area_mul_norm hS_fin hS_open.measurableSet φSec).1
      exact h1.mono' (Complex.continuous_ofReal.comp_aestronglyMeasurable (Lp.aestronglyMeasurable φ))
        (Eventually.of_forall fun y => by
          change ‖((φ : Euc k → ℝ) y : ℂ)‖ ≤ |(φ : Euc k → ℝ) y|
          rw [Complex.norm_real, Real.norm_eq_abs])
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hlim_bd : Tendsto (fun n => Real.sqrt (volume S).toReal * ‖(toL2Section (gn n) : L2Plane k) - φ‖) atTop (𝓝 0) := by
      have hsub : Tendsto (fun n => ‖(toL2Section (gn n) : L2Plane k) - φ‖) atTop (𝓝 0) := by
        simpa [sub_self] using (hgn_lim.sub (tendsto_const_nhds (x := φ))).norm
      simpa using hsub.const_mul (Real.sqrt (volume S).toReal)
    rw [Metric.tendsto_atTop] at hlim_bd
    obtain ⟨N, hN⟩ := hlim_bd ε hε
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm, Real.fourier_eq, Real.fourier_eq]
    have hi1 : Integrable (fun y : Euc k => Real.fourierChar (-(⟪y, η⟫ : ℝ)) • (toComplexFn (gn n).toFun y)) :=
      ((continuous_fourierChar_coe.comp
        (continuous_neg.comp (continuous_id.inner continuous_const))).smul
        (Complex.continuous_ofReal.comp (gn n).contDiff.continuous)).integrable_of_hasCompactSupport
        ((gn n).hasCompactSupport.comp_left Complex.ofReal_zero).smul_left
    have hi2 : Integrable (fun y : Euc k => Real.fourierChar (-(⟪y, η⟫ : ℝ)) • (toComplexFn (φ : Euc k → ℝ) y)) :=
      hInt_φ.norm.mono'
        ((continuous_fourierChar_coe.comp
          (continuous_neg.comp (continuous_id.inner continuous_const))).aestronglyMeasurable.smul
          hInt_φ.aestronglyMeasurable)
        (Eventually.of_forall fun y => by rw [Circle.smul_def, norm_smul, Circle.norm_coe, one_mul])
    rw [← integral_sub hi1 hi2]
    have hnorm_le : ‖∫ y : Euc k, (Real.fourierChar (-(⟪y, η⟫ : ℝ)) • toComplexFn (gn n).toFun y -
        Real.fourierChar (-(⟪y, η⟫ : ℝ)) • toComplexFn (φ : Euc k → ℝ) y)‖ ≤
        ∫ y : Euc k, |((toL2Section (gn n) : L2Plane k) : Euc k → ℝ) y - (φ : Euc k → ℝ) y| := by
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      refine integral_congr_ae ?_
      filter_upwards [EndOperators.toL2Section_coeFn (gn n)] with y hy
      rw [← smul_sub, Circle.smul_def, norm_smul, Circle.norm_coe, one_mul, toComplexFn, toComplexFn,
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hy]
    calc ‖_‖ ≤ ∫ y : Euc k, |((toL2Section (gn n) : L2Plane k) : Euc k → ℝ) y - (φ : Euc k → ℝ) y| := hnorm_le
      _ ≤ Real.sqrt (volume S).toReal * ‖(toL2Section (gn n) : L2Plane k) - φ‖ := hL1_diff n
      _ < ε := by
          have h1 := hN n hn
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))] at h1
          exact h1
  -- Identify Lp.fourierTransformₗᵢ (liftC φ) =ᵐ 𝓕 (toComplexFn φ)!
  let FL2 : Lp ℂ 2 (volume : Measure (Euc k)) → Lp ℂ 2 (volume : Measure (Euc k)) :=
    fun f => Lp.fourierTransformₗᵢ (Euc k) ℂ f
  have hF_lim : Tendsto (fun n => FL2 (liftC (toL2Section (gn n) : L2Plane k))) atTop (𝓝 (FL2 (liftC φ))) :=
    (Lp.fourierTransformₗᵢ (Euc k) ℂ).continuous.tendsto (liftC φ) |>.comp
      (liftC.continuous.tendsto φ |>.comp hgn_lim)
  obtain ⟨ψ, hψ_mono, hψ_ae⟩ := MeasureTheory.TendstoInMeasure.exists_seq_tendsto_ae
    (MeasureTheory.tendstoInMeasure_of_tendsto_Lp hF_lim)
  have hFn_eq : ∀ n : ℕ,
      (FL2 (liftC (toL2Section (gn n) : L2Plane k)) : Euc k → ℂ) =ᵐ[volume]
        𝓕 (toComplexFn (gn n).toFun) := by
    intro n
    let Sn : SchwartzMap (Euc k) ℂ :=
      ((gn n).hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
        (Complex.ofRealCLM.contDiff.comp (gn n).contDiff)
    have hlift_Sn : liftC (toL2Section (gn n) : L2Plane k) = Sn.toLp 2 volume := by
      ext1
      filter_upwards [MemLp.coeFn_toLp (memLp_toComplexFn (toL2Section (gn n) : L2Plane k)),
        Sn.coeFn_toLp two_ne_zero volume, EndOperators.toL2Section_coeFn (gn n)] with y h1 h2 h3
      change ((memLp_toComplexFn (toL2Section (gn n) : L2Plane k)).toLp _ : Euc k → ℂ) y = (Sn.toLp 2 volume : Euc k → ℂ) y
      have h3' : ((toL2Section (gn n) : L2Plane k) : Euc k → ℝ) y = (gn n).toFun y := h3
      rw [h1, h2]
      change (((toL2Section (gn n) : L2Plane k) : Euc k → ℝ) y : ℂ) = ((gn n).toFun y : ℂ)
      rw [h3']
    have hFT : FL2 (Sn.toLp 2 volume) = (𝓕 Sn).toLp 2 volume := SchwartzMap.toLp_fourier_eq Sn
    rw [hlift_Sn, hFT]
    exact (𝓕 Sn).coeFn_toLp two_ne_zero volume
  have hF_ae : (FL2 (liftC φ) : Euc k → ℂ) =ᵐ[volume] 𝓕 (toComplexFn (φ : Euc k → ℝ)) := by
    filter_upwards [hψ_ae, ae_all_iff.mpr fun n => hFn_eq (ψ n)] with η hlim hfn
    have h1 : Tendsto (fun n => 𝓕 (toComplexFn (gn (ψ n)).toFun) η) atTop
        (𝓝 ((FL2 (liftC φ) : Euc k → ℂ) η)) :=
      hlim.congr fun n => hfn n
    exact tendsto_nhds_unique h1 ((hpt_lim η).comp hψ_mono.tendsto_atTop)
  have hInt_F : Integrable (fun η : Euc k => ‖(FL2 (liftC φ) : Euc k → ℂ) η‖ ^ 2) :=
    ((Lp.memLp (FL2 (liftC φ))).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top).congr
      (.of_forall fun _ => by simp)
  have hnorm_F : ∫ η : Euc k, ‖(FL2 (liftC φ) : Euc k → ℂ) η‖ ^ 2 = ‖φ‖ ^ 2 := by
    rw [← norm_sq_L2_complex (FL2 (liftC φ))]
    have hn : ‖FL2 (liftC φ)‖ = ‖liftC φ‖ := (Lp.fourierTransformₗᵢ (Euc k) ℂ).norm_map (liftC φ)
    rw [hn, hlift_norm]
  refine ⟨hInt_F.congr (hF_ae.mono fun η hη => by dsimp only; rw [hη]), ?_⟩
  rw [← hnorm_F]
  exact integral_congr_ae (hF_ae.symm.mono fun η hη => by dsimp only; rw [hη])

/-- **Bessel inequality for plane waves on `S`**:
if `φ : Fin N → L2Plane k` is orthonormal and supported on open `S` of finite measure, then
`∑ m, ‖𝓕 (φ m)_ℂ η‖² ≤ (volume S).toReal` for EVERY `η ∈ ℝ^k`! -/
lemma l2Section_bessel_fourier {k N : ℕ} {S : Set (Euc k)} (hS_open : IsOpen S)
    (hS_fin : volume S < ⊤) (φ : Fin N → L2Plane k) (hφ_orth : Orthonormal ℝ φ)
    (hφ_mem : ∀ m, φ m ∈ L2SectionSubmodule k S) (η : Euc k) :
    ∑ m : Fin N, ‖𝓕 (toComplexFn (φ m : Euc k → ℝ)) η‖ ^ 2 ≤ (volume S).toReal := by
  have he_mem : MemLp (S.indicator fun y : Euc k => (Real.fourierChar (⟪y, η⟫ : ℝ) : ℂ)) 2 (volume : Measure (Euc k)) := by
    refine (memLp_indicator_const 2 hS_open.measurableSet.nullMeasurableSet (1 : ℝ) (Or.inr hS_fin.ne)).mono'
      ((continuous_fourierChar_coe.comp
        (continuous_id.inner continuous_const)).aestronglyMeasurable.indicator hS_open.measurableSet)
      (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ S
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, Circle.norm_coe]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, norm_zero]
  let eη : Lp ℂ 2 (volume : Measure (Euc k)) := he_mem.toLp _
  let φC : Fin N → Lp ℂ 2 (volume : Measure (Euc k)) := fun m => (memLp_toComplexFn (φ m)).toLp _
  have hinner_φ : ∀ m n : Fin N, inner ℂ (φC m) (φC n) = if m = n then 1 else 0 := by
    intro m n
    rw [L2.inner_def]
    have hae : (fun y : Euc k => inner ℂ ((φC m : Euc k → ℂ) y) ((φC n : Euc k → ℂ) y)) =ᵐ[volume]
        fun y => (((φ n : Euc k → ℝ) y * (φ m : Euc k → ℝ) y : ℝ) : ℂ) := by
      filter_upwards [MemLp.coeFn_toLp (memLp_toComplexFn (φ m)), MemLp.coeFn_toLp (memLp_toComplexFn (φ n))] with y h1 h2
      change inner ℂ (((memLp_toComplexFn (φ m)).toLp _ : Euc k → ℂ) y) (((memLp_toComplexFn (φ n)).toLp _ : Euc k → ℂ) y) = _
      rw [h1, h2]; simp [toComplexFn, RCLike.inner_apply, Complex.conj_ofReal]
    rw [integral_congr_ae hae]
    have hofR : ∫ y : Euc k, (((φ n : Euc k → ℝ) y * (φ m : Euc k → ℝ) y : ℝ) : ℂ) =
        ((∫ y : Euc k, (φ n : Euc k → ℝ) y * (φ m : Euc k → ℝ) y : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm (integrable_L2_mul (φ n) (φ m))
    rw [hofR]
    have hreal : ∫ y : Euc k, (φ n : Euc k → ℝ) y * (φ m : Euc k → ℝ) y = ⟪φ m, φ n⟫ := by
      rw [L2.inner_def]; refine integral_congr_ae (Eventually.of_forall fun _ => by simp [RCLike.inner_apply])
    rw [hreal]
    by_cases hmn : m = n
    · subst hmn; rw [if_pos rfl, real_inner_self_eq_norm_sq, hφ_orth.1 m, one_pow, Complex.ofReal_one]
    · rw [if_neg hmn, hφ_orth.2 hmn, Complex.ofReal_zero]
  have hinner_e : ∀ m : Fin N, inner ℂ eη (φC m) = 𝓕 (toComplexFn (φ m : Euc k → ℝ)) η := by
    intro m
    rw [L2.inner_def, Real.fourier_eq]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp he_mem, MemLp.coeFn_toLp (memLp_toComplexFn (φ m)), hφ_mem m] with y h1 h2 hzero
    change inner ℂ ((he_mem.toLp _ : Euc k → ℂ) y) (((memLp_toComplexFn (φ m)).toLp _ : Euc k → ℂ) y) = _
    rw [h1, h2]
    by_cases hy : y ∈ S
    · rw [Set.indicator_of_mem hy]
      simp only [RCLike.inner_apply]
      have hconj : starRingEnd ℂ (Real.fourierChar (⟪y, η⟫ : ℝ) : ℂ) =
          (Real.fourierChar (-(⟪y, η⟫ : ℝ)) : ℂ) := by
        rw [AddChar.map_neg_eq_inv]; exact (Circle.coe_inv_eq_conj _).symm
      rw [hconj, Circle.smul_def, smul_eq_mul, mul_comm]
    · rw [Set.indicator_of_notMem hy, inner_zero_left, toComplexFn, hzero hy, Complex.ofReal_zero, smul_zero]
  have he_norm_sq : ‖eη‖ ^ 2 = (volume S).toReal := by
    rw [norm_sq_L2_complex eη]
    have hae : (fun y : Euc k => ‖(eη : Euc k → ℂ) y‖ ^ 2) =ᵐ[volume] S.indicator (fun _ => (1 : ℝ)) := by
      filter_upwards [MemLp.coeFn_toLp he_mem] with y hy
      change ‖(he_mem.toLp _ : Euc k → ℂ) y‖ ^ 2 = _
      rw [hy]
      by_cases hmem : y ∈ S
      · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, Circle.norm_coe, one_pow]
      · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem, norm_zero, zero_pow two_ne_zero]
    rw [integral_congr_ae hae, integral_indicator_const _ hS_open.measurableSet, smul_eq_mul, Measure.real, mul_one]
  let proj : Lp ℂ 2 (volume : Measure (Euc k)) := ∑ m : Fin N, inner ℂ (φC m) eη • φC m
  have hnn : 0 ≤ (inner ℂ (eη - proj) (eη - proj)).re := by
    rw [show (inner ℂ (eη - proj) (eη - proj)).re = ‖eη - proj‖ ^ 2 from @inner_self_eq_norm_sq ℂ _ _ _ _ _]
    exact sq_nonneg _
  have hconj_mul : ∀ m : Fin N,
      starRingEnd ℂ (inner ℂ (φC m) eη) * inner ℂ (φC m) eη = (‖inner ℂ eη (φC m)‖ ^ 2 : ℂ) := fun m => by
    have hsym : inner ℂ (φC m) eη = starRingEnd ℂ (inner ℂ eη (φC m)) := (inner_conj_symm (φC m) eη).symm
    rw [hsym, starRingEnd_self_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_cast
  have hmul_conj : ∀ m : Fin N,
      inner ℂ (φC m) eη * inner ℂ eη (φC m) = (‖inner ℂ eη (φC m)‖ ^ 2 : ℂ) := fun m => by
    have hsym : inner ℂ (φC m) eη = starRingEnd ℂ (inner ℂ eη (φC m)) := (inner_conj_symm (φC m) eη).symm
    rw [hsym, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_cast
  have hexp : inner ℂ (eη - proj) (eη - proj) = inner ℂ eη eη - ∑ m : Fin N, (‖inner ℂ eη (φC m)‖ ^ 2 : ℂ) := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right]
    have h1 : inner ℂ proj eη = ∑ m : Fin N, (‖inner ℂ eη (φC m)‖ ^ 2 : ℂ) := by
      simp only [proj, sum_inner, inner_smul_left]
      exact Finset.sum_congr rfl fun m _ => hconj_mul m
    have h2 : inner ℂ eη proj = ∑ m : Fin N, (‖inner ℂ eη (φC m)‖ ^ 2 : ℂ) := by
      simp only [proj, inner_sum, inner_smul_right]
      exact Finset.sum_congr rfl fun m _ => hmul_conj m
    have h3 : inner ℂ proj proj = ∑ m : Fin N, (‖inner ℂ eη (φC m)‖ ^ 2 : ℂ) := by
      simp only [proj, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_eq_single m]
      · rw [hinner_φ m m, if_pos rfl, mul_one]; exact (mul_comm _ _).trans (hconj_mul m)
      · intro n _ hnm; rw [hinner_φ n m, if_neg hnm, mul_zero]
      · intro hm; exact absurd (Finset.mem_univ m) hm
    rw [h1, h2, h3]; ring
  rw [hexp, Complex.sub_re] at hnn
  have he_re : (inner ℂ eη eη).re = ‖eη‖ ^ 2 := @inner_self_eq_norm_sq ℂ _ _ _ _ eη
  have hsum_re : (∑ m : Fin N, (‖inner ℂ eη (φC m)‖ ^ 2 : ℂ)).re = ∑ m : Fin N, ‖inner ℂ eη (φC m)‖ ^ 2 := by
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun m _ => by
      rw [show (‖inner ℂ eη (φC m)‖ : ℂ) ^ 2 = ((‖inner ℂ eη (φC m)‖ ^ 2 : ℝ) : ℂ) by push_cast; rfl,
        Complex.ofReal_re]
  rw [he_re, hsum_re, he_norm_sq] at hnn
  simp only [hinner_e] at hnn
  linarith

/-- Fourier energy lower bound extended to any weak slab solution `w : SlabSol k E l O` on a
bounded open slab: both integrability of `h_{l-t}(2π‖η‖) ‖𝓕(w(t))‖²` and the exact lower bound
`d_{l-t}(0) ‖w(t)‖² + ∫ h_{l-t}(2π‖η‖) ‖𝓕(w(t))‖² ≤ remEnergy E l t w w`. -/
lemma slabSol_remEnergy_ge_fourier {k : ℕ} {E l t : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) {O : Set (SlabPoint k)} (hO : IsBoundedOpenSlab k l O)
    (w : SlabSol k E l O) (ht : t ∈ Set.Ioo 0 l) :
    Integrable (fun η : Euc k =>
      hFunc E (l - t) (2 * Real.pi * ‖η‖) * ‖𝓕 (toComplexFn (solTraceAt hl w ht.1.le ht.2.le : Euc k → ℝ)) η‖ ^ 2) ∧
    dFunc E (l - t) 0 * ‖solTraceAt hl w ht.1.le ht.2.le‖ ^ 2 +
      ∫ η : Euc k, hFunc E (l - t) (2 * Real.pi * ‖η‖) *
        ‖𝓕 (toComplexFn (solTraceAt hl w ht.1.le ht.2.le : Euc k → ℝ)) η‖ ^ 2 ≤
      remEnergy E l t w w := by
  have ha : 0 < l - t := sub_pos.mpr ht.2
  have hEa : E < Real.pi ^ 2 / (l - t) ^ 2 := by
    have h1 : Real.pi ^ 2 / l ^ 2 ≤ Real.pi ^ 2 / (l - t) ^ 2 :=
      div_le_div_of_nonneg_left (sq_nonneg Real.pi) (sq_pos_of_pos ha) (by nlinarith [ht.1, ht.2])
    linarith
  obtain ⟨hSt_open, hSt_fin⟩ := EndOperators.sectionAt_isOpen_and_finite hO (Set.Ioo_subset_Icc_self ht)
  -- Approximate w.u by v_m ∈ SlabTestFn k (slabInterior l O)!
  have hseq : ∀ m : ℕ, ∃ v : SlabTestFn k (slabInterior l O), ‖toH10 v - w.u‖ < 1 / ((m : ℝ) + 1) := by
    intro m
    have hd := UniformSpace.Completion.denseRange_coe (α := SlabTestFn k (slabInterior l O))
    obtain ⟨_, ⟨v, rfl⟩, hv⟩ := Metric.mem_closure_iff.mp (hd.closure_eq ▸ Set.mem_univ w.u)
      (1 / ((m : ℝ) + 1)) (by positivity)
    exact ⟨v, by simpa [toH10, dist_eq_norm, norm_sub_rev] using hv⟩
  choose v hv using hseq
  have hv_lim : Tendsto (fun m => toH10 (v m)) atTop (𝓝 w.u) := by
    rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun m hm => ?_⟩; rw [dist_eq_norm]
    exact (hv m).trans (by
      have h1 : 1 / ((m : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
      have h2 : 1 / ε < (N : ℝ) + 1 := lt_trans hN (by linarith)
      exact h1.trans_lt ((div_lt_iff₀ (by positivity)).mpr (by have := (div_lt_iff₀ hε).mp h2; linarith)))
  -- For any fixed R ≥ 0, pass to the limit m → ∞ in smooth_remEnergy_ge_fourier_ball!
  have hball_R : ∀ R : ℝ, 0 ≤ R →
      dFunc E (l - t) 0 * ‖solTraceAt hl w ht.1.le ht.2.le‖ ^ 2 +
        ∫ η in Metric.ball (0 : Euc k) R, hFunc E (l - t) (2 * Real.pi * ‖η‖) *
          ‖𝓕 (toComplexFn (solTraceAt hl w ht.1.le ht.2.le : Euc k → ℝ)) η‖ ^ 2 ≤
      remEnergy E l t w w := by
    intro R hR
    let Fm : ℕ → SlabPoint k → ℝ := fun m p => w.eta p + (v m).toFun p
    let wm_tr : ℕ → L2Plane k := fun m =>
      (eta_slice_memLp t w).toLp (fun y => w.eta (t, y)) + SobolevTrace.traceAtCLM hl O ht.1.le ht.2.le (toH10 (v m))
    have htr_lim : Tendsto wm_tr atTop (𝓝 (solTraceAt hl w ht.1.le ht.2.le)) :=
      tendsto_const_nhds.add ((SobolevTrace.traceAtCLM hl O ht.1.le ht.2.le).continuous.tendsto w.u |>.comp hv_lim)
    have htr_mem : ∀ m, wm_tr m ∈ L2SectionSubmodule k (sectionAt O t) := fun m => by
      refine (L2SectionSubmodule k (sectionAt O t)).add_mem ?_
        (SobolevTrace.traceAtCLM_mem_sectionAt hl O ht.1.le ht.2.le (toH10 (v m)))
      show ∀ᵐ y ∂volume, y ∉ sectionAt O t → ((eta_slice_memLp t w).toLp _ : Euc k → ℝ) y = 0
      filter_upwards [MemLp.coeFn_toLp (eta_slice_memLp t w)] with y hy hyS
      rw [hy]; by_contra hne; exact hyS (w.eta_supp (subset_tsupport w.eta hne))
    have htr_coe : ∀ m, (wm_tr m : Euc k → ℝ) =ᵐ[volume] fun y => Fm m (t, y) := fun m => by
      dsimp only [wm_tr]; rw [traceAtCLM_toH10]
      filter_upwards [Lp.coeFn_add ((eta_slice_memLp t w).toLp _) (SobolevTrace.testTraceAt t (v m)),
        MemLp.coeFn_toLp (eta_slice_memLp t w), testTraceAt_coeFn t (v m)] with y h1 h2 h3
      rw [h1, Pi.add_apply, h2, h3]
    -- Uniform convergence of 𝓕 (Fm m (t, ·)) → 𝓕 (solTraceAt t w) via L¹(S_t) ≤ √A(t) L²(S_t)!
    have hF_unif : ∀ m : ℕ, ∀ η : Euc k,
        ‖𝓕 (toComplexFn (fun y => Fm m (t, y))) η -
          𝓕 (toComplexFn (solTraceAt hl w ht.1.le ht.2.le : Euc k → ℝ)) η‖ ≤
          Real.sqrt (volume (sectionAt O t)).toReal * ‖wm_tr m - solTraceAt hl w ht.1.le ht.2.le‖ := by
      intro m η
      rw [Real.fourier_eq, Real.fourier_eq]
      let diffSec : L2Section k (sectionAt O t) :=
        ⟨wm_tr m - solTraceAt hl w ht.1.le ht.2.le,
          (L2SectionSubmodule k (sectionAt O t)).sub_mem (htr_mem m) (solTraceAt_mem_sectionAt hl w ht.1.le ht.2.le)⟩
      have hL1 := (EndOperators.integral_abs_le_sqrt_area_mul_norm hSt_fin hSt_open.measurableSet diffSec).2
      have hInt_w : Integrable (toComplexFn (solTraceAt hl w ht.1.le ht.2.le : Euc k → ℝ)) :=
        (EndOperators.integral_abs_le_sqrt_area_mul_norm hSt_fin hSt_open.measurableSet
          ⟨solTraceAt hl w ht.1.le ht.2.le, solTraceAt_mem_sectionAt hl w ht.1.le ht.2.le⟩).1.mono'
          (Complex.continuous_ofReal.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _))
          (Eventually.of_forall fun y => by simp [toComplexFn])
      have hi1 : Integrable (fun y : Euc k => (Real.fourierChar (-(⟪y, η⟫ : ℝ)) : ℂ) • toComplexFn (fun y => Fm m (t, y)) y) :=
        ((continuous_fourierChar_coe.comp
          (continuous_neg.comp (continuous_id.inner continuous_const))).smul
          (Complex.continuous_ofReal.comp ((w.eta_cd.add (v m).contDiff).continuous.comp (continuous_const.prodMk continuous_id)))).integrable_of_hasCompactSupport
          ((HasCompactSupport.of_support_subset_isCompact ((w.eta_cs.add (v m).hasCompactSupport).image continuous_snd)
            fun y hy => ⟨(t, y), subset_tsupport _ hy, rfl⟩).comp_left Complex.ofReal_zero).smul_left
      have hi2 : Integrable (fun y : Euc k => (Real.fourierChar (-(⟪y, η⟫ : ℝ)) : ℂ) •
          toComplexFn (solTraceAt hl w ht.1.le ht.2.le : Euc k → ℝ) y) :=
        hInt_w.norm.mono'
          ((continuous_fourierChar_coe.comp
            (continuous_neg.comp (continuous_id.inner continuous_const))).aestronglyMeasurable.smul
            hInt_w.aestronglyMeasurable)
          (Eventually.of_forall fun y => by rw [norm_smul, Circle.norm_coe, one_mul])
      have hc1 : (fun y : Euc k => Real.fourierChar (-(⟪y, η⟫ : ℝ)) • toComplexFn (fun y => Fm m (t, y)) y) =
          fun y => (Real.fourierChar (-(⟪y, η⟫ : ℝ)) : ℂ) • toComplexFn (fun y => Fm m (t, y)) y := rfl
      have hc2 : (fun y : Euc k => Real.fourierChar (-(⟪y, η⟫ : ℝ)) • toComplexFn (solTraceAt hl w ht.1.le ht.2.le : Euc k → ℝ) y) =
          fun y => (Real.fourierChar (-(⟪y, η⟫ : ℝ)) : ℂ) • toComplexFn (solTraceAt hl w ht.1.le ht.2.le : Euc k → ℝ) y := rfl
      rw [hc1, hc2, ← integral_sub hi1 hi2]
      refine (norm_integral_le_integral_norm _).trans (le_trans (le_of_eq ?_) hL1)
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (wm_tr m) (solTraceAt hl w ht.1.le ht.2.le), htr_coe m] with y hs hm'
      rw [← smul_sub, norm_smul, Circle.norm_coe, one_mul, toComplexFn, toComplexFn, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs]
      change |Fm m (t, y) - (solTraceAt hl w ht.1.le ht.2.le : Euc k → ℝ) y| =
        |(wm_tr m - solTraceAt hl w ht.1.le ht.2.le : L2Plane k) y|
      rw [hs, Pi.sub_apply, hm']
    -- RHS converges along v m to remEnergy E l t w w!
    let St : Set (SlabPoint k) := Set.Ioo t l ×ˢ (Set.univ : Set (Euc k))
    have hSt : MeasurableSet St := measurableSet_Ioo.prod MeasurableSet.univ
    have hR_lim : Tendsto (fun m : ℕ =>
        ∫ p in St, ((pdT (Fm m) p) ^ 2 + (∑ i : Fin k, (pdY i (Fm m) p) ^ 2) - E * (Fm m p) ^ 2))
        atTop (𝓝 (remEnergy E l t w w)) := by
      have hEq_m : ∀ m : ℕ,
          ∫ p in St, ((pdT (Fm m) p) ^ 2 + (∑ i : Fin k, (pdY i (Fm m) p) ^ 2) - E * (Fm m p) ^ 2) =
          ⟪restrL2Slab St hSt ((eta_pdT_memLp w).toLp (pdT w.eta) + weakPdT k l O (toH10 (v m))),
            (eta_pdT_memLp w).toLp (pdT w.eta) + weakPdT k l O (toH10 (v m))⟫ +
          (∑ i : Fin k, ⟪restrL2Slab St hSt ((eta_pdY_memLp i w).toLp (pdY i w.eta) + weakPdY k l O i (toH10 (v m))),
            (eta_pdY_memLp i w).toLp (pdY i w.eta) + weakPdY k l O i (toH10 (v m))⟫) -
          E * ⟪restrL2Slab St hSt ((eta_memLp w).toLp w.eta + EndComparison.toL2SlabCLM k l O (toH10 (v m))),
            (eta_memLp w).toLp w.eta + EndComparison.toL2SlabCLM k l O (toH10 (v m))⟫ := by
        intro m
        rw [inner_restrL2Slab, inner_restrL2Slab]
        have hsum_in : ∑ i : Fin k, ⟪restrL2Slab St hSt ((eta_pdY_memLp i w).toLp (pdY i w.eta) + weakPdY k l O i (toH10 (v m))),
            (eta_pdY_memLp i w).toLp (pdY i w.eta) + weakPdY k l O i (toH10 (v m))⟫ =
            ∫ p in St, ∑ i : Fin k, (((eta_pdY_memLp i w).toLp (pdY i w.eta) + weakPdY k l O i (toH10 (v m)) : EndComparison.L2Slab k) p) *
              (((eta_pdY_memLp i w).toLp (pdY i w.eta) + weakPdY k l O i (toH10 (v m)) : EndComparison.L2Slab k) p) := by
          rw [integral_finset_sum_v Finset.univ fun i _ => (integrable_L2_mul _ _).integrableOn]
          exact Finset.sum_congr rfl fun i _ => inner_restrL2Slab St hSt _ _
        rw [hsum_in, ← integral_const_mul, integral_add_sub (integrable_L2_mul _ _).integrableOn
          (integrable_finset_sum_v Finset.univ fun i _ => (integrable_L2_mul _ _).integrableOn)
          ((integrable_L2_mul _ _).const_mul E).integrableOn]
        refine setIntegral_congr_ae hSt ?_
        filter_upwards [Lp.coeFn_add ((eta_memLp w).toLp w.eta) (EndComparison.toL2SlabCLM k l O (toH10 (v m))),
          Lp.coeFn_add ((eta_pdT_memLp w).toLp (pdT w.eta)) (weakPdT k l O (toH10 (v m))),
          ae_all_iff.mpr fun i => Lp.coeFn_add ((eta_pdY_memLp i w).toLp (pdY i w.eta)) (weakPdY k l O i (toH10 (v m))),
          MemLp.coeFn_toLp (eta_memLp w), MemLp.coeFn_toLp (eta_pdT_memLp w),
          ae_all_iff.mpr fun i => MemLp.coeFn_toLp (eta_pdY_memLp i w),
          EndComparison.toL2SlabCLM_toH10 (v m), weakPdT_toH10 (v m),
          ae_all_iff.mpr fun i => weakPdY_toH10 i (v m)]
          with p ha1 ha2 hay he het hey' hv1 hvt hvy _
        rw [ha1, ha2, Pi.add_apply, Pi.add_apply, he, het, hv1, hvt]
        have hpdT_F : pdT (Fm m) p = pdT w.eta p + pdT (v m).toFun p := by
          have h1 := (w.eta_cd.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).differentiable one_ne_zero p
          have h2 := ((v m).contDiff.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).differentiable one_ne_zero p
          change fderiv ℝ (fun q => w.eta q + (v m).toFun q) p (1, 0) = _
          rw [fderiv_fun_add h1 h2]; rfl
        have hpdY_F : ∀ i : Fin k, pdY i (Fm m) p = pdY i w.eta p + pdY i (v m).toFun p := fun i => by
          have h1 := (w.eta_cd.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).differentiable one_ne_zero p
          have h2 := ((v m).contDiff.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).differentiable one_ne_zero p
          change fderiv ℝ (fun q => w.eta q + (v m).toFun q) p (0, EuclideanSpace.single i 1) = _
          rw [fderiv_fun_add h1 h2]; rfl
        have hsum_y : ∑ i : Fin k, (pdY i (Fm m) p) ^ 2 =
            ∑ i : Fin k, ((eta_pdY_memLp i w).toLp (pdY i w.eta) + weakPdY k l O i (toH10 (v m)) : EndComparison.L2Slab k) p *
              ((eta_pdY_memLp i w).toLp (pdY i w.eta) + weakPdY k l O i (toH10 (v m)) : EndComparison.L2Slab k) p :=
          Finset.sum_congr rfl fun i _ => by rw [hay i, Pi.add_apply, hey' i, hvy i, hpdY_F i, sq]
        rw [hpdT_F, hsum_y]; dsimp only [Fm]; ring
      have hEq_w : remEnergy E l t w w =
          ⟪restrL2Slab St hSt (solPdT w), solPdT w⟫ +
          (∑ i : Fin k, ⟪restrL2Slab St hSt (solPdY i w), solPdY i w⟫) -
          E * ⟪restrL2Slab St hSt (solVal w), solVal w⟫ := by
        rw [inner_restrL2Slab, inner_restrL2Slab]
        have hsum_in : ∑ i : Fin k, ⟪restrL2Slab St hSt (solPdY i w), solPdY i w⟫ =
            ∫ p in St, ∑ i : Fin k, (solPdY i w : SlabPoint k → ℝ) p * (solPdY i w : SlabPoint k → ℝ) p := by
          rw [integral_finset_sum_v Finset.univ fun i _ => (integrable_L2_mul _ _).integrableOn]
          exact Finset.sum_congr rfl fun i _ => inner_restrL2Slab St hSt _ _
        rw [hsum_in, ← integral_const_mul, integral_add_sub (integrable_L2_mul _ _).integrableOn
          (integrable_finset_sum_v Finset.univ fun i _ => (integrable_L2_mul _ _).integrableOn)
          ((integrable_L2_mul _ _).const_mul E).integrableOn]
        rfl
      simp_rw [hEq_m]; rw [hEq_w]
      have hcont : Continuous (fun u : H10Space k l O =>
          ⟪restrL2Slab St hSt ((eta_pdT_memLp w).toLp (pdT w.eta) + weakPdT k l O u),
            (eta_pdT_memLp w).toLp (pdT w.eta) + weakPdT k l O u⟫ +
          (∑ i : Fin k, ⟪restrL2Slab St hSt ((eta_pdY_memLp i w).toLp (pdY i w.eta) + weakPdY k l O i u),
            (eta_pdY_memLp i w).toLp (pdY i w.eta) + weakPdY k l O i u⟫) -
          E * ⟪restrL2Slab St hSt ((eta_memLp w).toLp w.eta + EndComparison.toL2SlabCLM k l O u),
            (eta_memLp w).toLp w.eta + EndComparison.toL2SlabCLM k l O u⟫) := by
        refine (Continuous.add ?_ ?_).sub (continuous_const.mul ?_)
        · exact ((restrL2Slab St hSt).continuous.comp (continuous_const.add (weakPdT k l O).continuous)).inner
            (continuous_const.add (weakPdT k l O).continuous)
        · exact continuous_finset_sum_v Finset.univ fun i _ =>
            ((restrL2Slab St hSt).continuous.comp (continuous_const.add (weakPdY k l O i).continuous)).inner
              (continuous_const.add (weakPdY k l O i).continuous)
        · exact ((restrL2Slab St hSt).continuous.comp (continuous_const.add (EndComparison.toL2SlabCLM k l O).continuous)).inner
            (continuous_const.add (EndComparison.toL2SlabCLM k l O).continuous)
      exact hcont.continuousAt.tendsto.comp hv_lim
    -- LHS converges on B(0, R) by dominated convergence (uniform bound on B(0, R))!
    have hL_lim : Tendsto (fun m : ℕ =>
        dFunc E (l - t) 0 * (∫ y : Euc k, (Fm m (t, y)) ^ 2) +
          ∫ η in Metric.ball (0 : Euc k) R, hFunc E (l - t) (2 * Real.pi * ‖η‖) *
            ‖𝓕 (toComplexFn (fun y => Fm m (t, y))) η‖ ^ 2)
        atTop (𝓝 (dFunc E (l - t) 0 * ‖solTraceAt hl w ht.1.le ht.2.le‖ ^ 2 +
          ∫ η in Metric.ball (0 : Euc k) R, hFunc E (l - t) (2 * Real.pi * ‖η‖) *
            ‖𝓕 (toComplexFn (solTraceAt hl w ht.1.le ht.2.le : Euc k → ℝ)) η‖ ^ 2)) := by
      have hterm1 : Tendsto (fun m : ℕ => dFunc E (l - t) 0 * (∫ y : Euc k, (Fm m (t, y)) ^ 2))
          atTop (𝓝 (dFunc E (l - t) 0 * ‖solTraceAt hl w ht.1.le ht.2.le‖ ^ 2)) := by
        have hEq_n : ∀ m, ∫ y : Euc k, (Fm m (t, y)) ^ 2 = ‖wm_tr m‖ ^ 2 := fun m => by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [htr_coe m] with y hy
          simp [RCLike.inner_apply, hy, sq]
        simp_rw [hEq_n]
        exact (htr_lim.norm.pow 2).const_mul _
      have hterm2 : Tendsto (fun m : ℕ =>
          ∫ η in Metric.ball (0 : Euc k) R, hFunc E (l - t) (2 * Real.pi * ‖η‖) *
            ‖𝓕 (toComplexFn (fun y => Fm m (t, y))) η‖ ^ 2)
          atTop (𝓝 (∫ η in Metric.ball (0 : Euc k) R, hFunc E (l - t) (2 * Real.pi * ‖η‖) *
            ‖𝓕 (toComplexFn (solTraceAt hl w ht.1.le ht.2.le : Euc k → ℝ)) η‖ ^ 2)) := by
        have htr_bdd : ∃ C ≥ 0, ∀ m, ‖wm_tr m‖ ≤ C := by
          obtain ⟨C, hC⟩ := (htr_lim.norm.isBoundedUnder_le)
          -- Use convergence directly: ‖wm_tr m - solTraceAt t w‖ → 0 so bounded!
          have h1 : ∀ m, ‖wm_tr m‖ ≤ ‖solTraceAt hl w ht.1.le ht.2.le‖ + Real.sqrt l * 1 := fun m => by
            have hsub : wm_tr m - solTraceAt hl w ht.1.le ht.2.le =
                SobolevTrace.traceAtCLM hl O ht.1.le ht.2.le (toH10 (v m) - w.u) := by
              simp [wm_tr, solTraceAt, map_sub]
            have hn := norm_sub_norm_le (wm_tr m) (solTraceAt hl w ht.1.le ht.2.le)
            have htr := (traceAtCLM_norm_le hl ht.1.le ht.2.le (toH10 (v m) - w.u)).trans
              (mul_le_mul (Real.sqrt_le_sqrt ht.2.le)
                ((hv m).le.trans (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by positivity)))
                (norm_nonneg _) (Real.sqrt_nonneg l))
            rw [hsub] at hn; linarith
          exact ⟨‖solTraceAt hl w ht.1.le ht.2.le‖ + Real.sqrt l * 1, by positivity, h1⟩
        obtain ⟨C_tr, hCtr_nn, hCtr⟩ := htr_bdd
        set hMax := hFunc E (l - t) (2 * Real.pi * R)
        have hMax_nn : 0 ≤ hMax := FreeSlab.hFunc_nonneg ha hEa (by positivity)
        set Bconst : ℝ := hMax * (Real.sqrt (volume (sectionAt O t)).toReal * C_tr) ^ 2
        refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => Bconst)
          ?_ (integrableOn_const MeasureTheory.measure_ball_lt_top.ne) ?_ ?_
        · intro m
          have hcont_h : Continuous (fun η : Euc k => hFunc E (l - t) (2 * Real.pi * ‖η‖)) :=
            ((FreeSlab.continuousOn_dFunc ha hEa).comp_continuous (continuous_const.mul continuous_norm)
              fun η => mul_nonneg (by positivity) (norm_nonneg η)).sub continuous_const
          have hcont_F : Continuous (𝓕 (toComplexFn (fun y => Fm m (t, y)))) :=
            continuous_fourier_of_integrable
              ((Complex.continuous_ofReal.comp ((w.eta_cd.add (v m).contDiff).continuous.comp
                (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
                ((HasCompactSupport.of_support_subset_isCompact ((w.eta_cs.add (v m).hasCompactSupport).image continuous_snd)
                  fun y hy => ⟨(t, y), subset_tsupport _ hy, rfl⟩).comp_left Complex.ofReal_zero))
          exact (hcont_h.mul (hcont_F.norm.pow 2)).aestronglyMeasurable.restrict
        · intro m; filter_upwards [ae_restrict_mem measurableSet_ball] with η hη
          have hηR : ‖η‖ ≤ R := (by simpa [Metric.mem_ball, dist_zero_right] using hη : ‖η‖ < R).le
          have hh_nn : 0 ≤ hFunc E (l - t) (2 * Real.pi * ‖η‖) := FreeSlab.hFunc_nonneg ha hEa (by positivity)
          have hh_le : hFunc E (l - t) (2 * Real.pi * ‖η‖) ≤ hMax :=
            FreeSlab.hFunc_mono ha hEa (by positivity) (mul_le_mul_of_nonneg_left hηR (by positivity))
          have hF_bd : ‖𝓕 (toComplexFn (fun y => Fm m (t, y))) η‖ ≤ Real.sqrt (volume (sectionAt O t)).toReal * C_tr := by
            rw [Real.fourier_eq]
            have hL1 := (EndOperators.integral_abs_le_sqrt_area_mul_norm hSt_fin hSt_open.measurableSet
              ⟨wm_tr m, htr_mem m⟩).2
            have h1 : ‖∫ y : Euc k, (Real.fourierChar (-(⟪y, η⟫ : ℝ)) : ℂ) • toComplexFn (fun y => Fm m (t, y)) y‖ ≤
                ∫ y : Euc k, |(wm_tr m : Euc k → ℝ) y| := by
              refine (norm_integral_le_integral_norm _).trans_eq ?_
              refine integral_congr_ae ?_
              filter_upwards [htr_coe m] with y hy
              rw [norm_smul, Circle.norm_coe, one_mul, toComplexFn, Complex.norm_real, Real.norm_eq_abs, hy]
            exact h1.trans (hL1.trans (mul_le_mul_of_nonneg_left (hCtr m) (Real.sqrt_nonneg _)))
          rw [Real.norm_of_nonneg (mul_nonneg hh_nn (sq_nonneg _))]
          exact mul_le_mul hh_le (pow_le_pow_left₀ (norm_nonneg _) hF_bd 2) (sq_nonneg _) hMax_nn
        · filter_upwards [ae_restrict_mem measurableSet_ball] with η _
          have hF_lim_η : Tendsto (fun m => 𝓕 (toComplexFn (fun y => Fm m (t, y))) η) atTop
              (𝓝 (𝓕 (toComplexFn (solTraceAt hl w ht.1.le ht.2.le : Euc k → ℝ)) η)) := by
            rw [Metric.tendsto_atTop]; intro ε hε
            have hbd0 : Tendsto (fun m => Real.sqrt (volume (sectionAt O t)).toReal *
                ‖wm_tr m - solTraceAt hl w ht.1.le ht.2.le‖) atTop (𝓝 0) := by
              have hsub : Tendsto (fun m => ‖wm_tr m - solTraceAt hl w ht.1.le ht.2.le‖) atTop (𝓝 0) := by
                simpa [sub_self] using (htr_lim.sub (tendsto_const_nhds (x := solTraceAt hl w ht.1.le ht.2.le))).norm
              simpa using hsub.const_mul _
            rw [Metric.tendsto_atTop] at hbd0
            obtain ⟨N, hN⟩ := hbd0 ε hε
            refine ⟨N, fun m hm => ?_⟩
            rw [dist_eq_norm]
            have h1 := hN m hm
            rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))] at h1
            exact (hF_unif m η).trans_lt h1
          exact (hF_lim_η.norm.pow 2).const_mul _
      exact hterm1.add hterm2
    refine le_of_tendsto_of_tendsto hL_lim hR_lim (Eventually.of_forall fun m => ?_)
    refine smooth_remEnergy_ge_fourier_ball ht hE hR (w.eta_cd.add (v m).contDiff)
      (w.eta_cs.add (v m).hasCompactSupport) (fun y => ?_)
    have hv0 : (v m).toFun (l, y) = 0 := by
      by_contra hne; exact lt_irrefl l ((v m).tsupport_subset (subset_tsupport (v m).toFun hne)).2.1.2
    simp [Fm, w.eta_top y, hv0]
  -- Now send R = (n : ℝ) → ∞ via monotone convergence (lintegral) to get Integrable + full bound!
  let Fη : Euc k → ℝ := fun η =>
    hFunc E (l - t) (2 * Real.pi * ‖η‖) *
      ‖𝓕 (toComplexFn (solTraceAt hl w ht.1.le ht.2.le : Euc k → ℝ)) η‖ ^ 2
  have hFη_nn : ∀ η, 0 ≤ Fη η := fun η =>
    mul_nonneg (FreeSlab.hFunc_nonneg ha hEa (by positivity)) (sq_nonneg _)
  have hFη_cont : Continuous Fη := by
    have hInt_w : Integrable (toComplexFn (solTraceAt hl w ht.1.le ht.2.le : Euc k → ℝ)) :=
      (EndOperators.integral_abs_le_sqrt_area_mul_norm hSt_fin hSt_open.measurableSet
        ⟨solTraceAt hl w ht.1.le ht.2.le, solTraceAt_mem_sectionAt hl w ht.1.le ht.2.le⟩).1.mono'
        (Complex.continuous_ofReal.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _))
        (Eventually.of_forall fun y => by simp [toComplexFn])
    have hc1 : Continuous (fun η : Euc k => hFunc E (l - t) (2 * Real.pi * ‖η‖)) :=
      ((FreeSlab.continuousOn_dFunc ha hEa).comp_continuous (continuous_const.mul continuous_norm)
        fun η => mul_nonneg (by positivity) (norm_nonneg η)).sub continuous_const
    have hc2 : Continuous (𝓕 (toComplexFn (solTraceAt hl w ht.1.le ht.2.le : Euc k → ℝ))) :=
      continuous_fourier_of_integrable hInt_w
    exact hc1.mul (hc2.norm.pow 2)
  set M_ub : ℝ := remEnergy E l t w w - dFunc E (l - t) 0 * ‖solTraceAt hl w ht.1.le ht.2.le‖ ^ 2
  have hM_nn : 0 ≤ M_ub := by
    have h0 := hball_R 0 le_rfl
    simp only [Metric.ball_zero, setIntegral_empty, add_zero] at h0
    linarith
  have hlin_le : ∫⁻ η : Euc k, ENNReal.ofReal (Fη η) ≤ ENNReal.ofReal M_ub := by
    let fn : ℕ → Euc k → ℝ≥0∞ := fun n =>
      (Metric.ball (0 : Euc k) (n : ℝ)).indicator (fun η => ENNReal.ofReal (Fη η))
    have hsup : ∀ η : Euc k, ENNReal.ofReal (Fη η) = ⨆ n : ℕ, fn n η := fun η => by
      obtain ⟨N, hN⟩ := exists_nat_gt ‖η‖
      refine le_antisymm ?_ (iSup_le fun n => ?_)
      · refine le_iSup_of_le N ?_
        have hmem : η ∈ Metric.ball (0 : Euc k) (N : ℝ) := by simpa [Metric.mem_ball, dist_zero_right] using hN
        simp [fn, hmem]
      · by_cases h : η ∈ Metric.ball (0 : Euc k) (n : ℝ) <;> simp [fn, h]
    have hfn_meas : ∀ n, Measurable (fn n) := fun n =>
      (ENNReal.measurable_ofReal.comp hFη_cont.measurable).indicator measurableSet_ball
    have hfn_mono : Monotone fn := fun m n hmn η => by
      by_cases hm : η ∈ Metric.ball (0 : Euc k) (m : ℝ)
      · have hn : η ∈ Metric.ball (0 : Euc k) (n : ℝ) := Metric.ball_subset_ball (by exact_mod_cast hmn) hm
        simp [fn, hm, hn]
      · simp [fn, hm]
    simp_rw [hsup]
    rw [MeasureTheory.lintegral_iSup hfn_meas hfn_mono]
    refine iSup_le fun n => ?_
    dsimp only [fn]
    rw [MeasureTheory.lintegral_indicator measurableSet_ball]
    have hInt_b : IntegrableOn Fη (Metric.ball (0 : Euc k) (n : ℝ)) :=
      (hFη_cont.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set Metric.ball_subset_closedBall
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hInt_b (Eventually.of_forall hFη_nn)]
    refine ENNReal.ofReal_le_ofReal ?_
    linarith [hball_R (n : ℝ) (Nat.cast_nonneg n)]
  have hFη_int : Integrable Fη := by
    refine ⟨hFη_cont.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hFη_nn)]
    exact lt_of_le_of_lt hlin_le ENNReal.ofReal_lt_top
  refine ⟨hFη_int, ?_⟩
  have hle_M : ∫ η : Euc k, Fη η ≤ M_ub := by
    rw [← ENNReal.ofReal_le_ofReal_iff hM_nn,
      MeasureTheory.ofReal_integral_eq_lintegral_ofReal hFη_int (Eventually.of_forall hFη_nn)]
    exact hlin_le
  linarith

/-- **Berezin–Li–Yau slice energy bound**:
for `N ≥ 1` slab solutions `w : Fin N → SlabSol k E l O` whose horizontal traces at height
`t ∈ (0, l)` are orthonormal, we have `0 < sectionArea O t` and
`N * d_{l-t}(0) + ∫_0^N h_{l-t}((s / (L_k A(t)))^{1/k}) ds ≤ ∑ m, remEnergy E l t (w m) (w m)`! -/
lemma sum_remEnergy_ge_profile_slice {k N : ℕ} (hk : 1 ≤ k) (hN : 1 ≤ N) {E l t : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) {O : Set (SlabPoint k)} (hO : IsBoundedOpenSlab k l O)
    (ht : t ∈ Set.Ioo 0 l) (w : Fin N → SlabSol k E l O)
    (horth : Orthonormal ℝ (fun m : Fin N => solTraceAt hl (w m) ht.1.le ht.2.le)) :
    0 < sectionArea O t ∧
    (N : ℝ) * dFunc E (l - t) 0 +
      ∫ s in Set.Ioo (0 : ℝ) (N : ℝ),
        hFunc E (l - t) ((s / (weylBallConst k * sectionArea O t)) ^ (1 / (k : ℝ))) ≤
      ∑ m : Fin N, remEnergy E l t (w m) (w m) := by
  have ha : 0 < l - t := sub_pos.mpr ht.2
  have hEa : E < Real.pi ^ 2 / (l - t) ^ 2 := by
    have h1 : Real.pi ^ 2 / l ^ 2 ≤ Real.pi ^ 2 / (l - t) ^ 2 :=
      div_le_div_of_nonneg_left (sq_nonneg Real.pi) (sq_pos_of_pos ha) (by nlinarith [ht.1, ht.2])
    linarith
  obtain ⟨hSt_open, hSt_fin⟩ := EndOperators.sectionAt_isOpen_and_finite hO (Set.Ioo_subset_Icc_self ht)
  let φ : Fin N → L2Plane k := fun m => solTraceAt hl (w m) ht.1.le ht.2.le
  have hφ_mem : ∀ m, φ m ∈ L2SectionSubmodule k (sectionAt O t) := fun m =>
    solTraceAt_mem_sectionAt hl (w m) ht.1.le ht.2.le
  -- First show 0 < sectionArea O t (since φ 0 has norm 1 and vanishes outside S_t!)
  have hAt_pos : 0 < sectionArea O t := by
    by_contra hle; push Not at hle
    have hAt0 : sectionArea O t = 0 := le_antisymm hle (sectionArea_nonneg O t)
    have hvol0 : volume (sectionAt O t) = 0 := by
      unfold sectionArea at hAt0
      exact (ENNReal.toReal_eq_zero_iff _).mp hAt0 |>.resolve_right hSt_fin.ne
    let m0 : Fin N := ⟨0, by omega⟩
    have hzero_ae : (φ m0 : Euc k → ℝ) =ᵐ[volume] 0 := by
      have hnot_ae : ∀ᵐ y ∂volume, y ∉ sectionAt O t := by
        rw [ae_iff]; simpa using hvol0
      filter_upwards [hnot_ae, hφ_mem m0] with y hny hmem
      exact hmem hny
    have hnorm0 : ‖φ m0‖ = 0 := by
      have : φ m0 = 0 := Lp.ext (hzero_ae.trans (Lp.coeFn_zero ℝ 2 volume).symm)
      rw [this, norm_zero]
    linarith [horth.1 m0]
  refine ⟨hAt_pos, ?_⟩
  -- Define spectral density ρ(η) = ∑ m, ‖𝓕 (φ m)_ℂ η‖²
  let ρ : Euc k → ℝ := fun η => ∑ m : Fin N, ‖𝓕 (toComplexFn (φ m : Euc k → ℝ)) η‖ ^ 2
  have hpl : ∀ m : Fin N,
      Integrable (fun η : Euc k => ‖𝓕 (toComplexFn (φ m : Euc k → ℝ)) η‖ ^ 2) ∧
      ∫ η : Euc k, ‖𝓕 (toComplexFn (φ m : Euc k → ℝ)) η‖ ^ 2 = 1 := fun m => by
    have h := l2Section_fourier_plancherel hSt_open hSt_fin (φ m) (hφ_mem m)
    rw [horth.1 m, one_pow] at h
    exact h
  have hρ_int : Integrable ρ := integrable_finset_sum_v Finset.univ fun m _ => (hpl m).1
  have hρ_nn : ∀ᵐ η : Euc k, 0 ≤ ρ η :=
    Eventually.of_forall fun η => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hρ_le : ∀ᵐ η : Euc k, ρ η ≤ sectionArea O t :=
    Eventually.of_forall fun η => l2Section_bessel_fourier hSt_open hSt_fin φ horth hφ_mem η
  have hρ_mass : ∫ η : Euc k, ρ η = (N : ℝ) := by
    rw [integral_finset_sum_v Finset.univ fun m _ => (hpl m).1]
    simp [fun m => (hpl m).2]
  -- Choose ball radius Rη = (N / (ω_k * A(t)))^{1/k}
  have hω : 0 < unitBallVol k := unitBallVol_pos hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  set Rη : ℝ := ((N : ℝ) / (unitBallVol k * sectionArea O t)) ^ (1 / (k : ℝ))
  have hRη_nn : 0 ≤ Rη := Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg N) (mul_pos hω hAt_pos).le) _
  have hRη_pow : Rη ^ k = (N : ℝ) / (unitBallVol k * sectionArea O t) := by
    dsimp [Rη]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg (Nat.cast_nonneg N) (mul_pos hω hAt_pos).le),
      one_div_mul_cancel hk_pos.ne', Real.rpow_one]
  have hmass_ball : ∫ η : Euc k, ρ η = sectionArea O t * (volume (Metric.ball (0 : Euc k) Rη)).toReal := by
    rw [hρ_mass, volume_ball_toReal_eq hk hRη_nn, hRη_pow]
    field_simp [hω.ne', hAt_pos.ne']
  -- Apply Rearrangement.berezin_li_yau_rearrangement with h(r) = hFunc E (l - t) (2π r)!
  let hRad : ℝ → ℝ := fun r => hFunc E (l - t) (2 * Real.pi * r)
  have hhRad_mono : MonotoneOn hRad (Set.Ici 0) := fun r₁ hr₁ r₂ _ h12 =>
    FreeSlab.hFunc_mono ha hEa (mul_nonneg (by positivity) hr₁) (mul_le_mul_of_nonneg_left h12 (by positivity))
  have hhRad_cont : ContinuousOn hRad (Set.Ici 0) :=
    (((FreeSlab.continuousOn_dFunc ha hEa).comp
      (continuousOn_const.mul continuousOn_id) (fun r hr => mul_nonneg (by positivity) hr)).sub continuousOn_const)
  have hrem_m := fun m : Fin N => slabSol_remEnergy_ge_fourier hl hE hO (w m) ht
  have hhρ_int : Integrable (fun η : Euc k => hRad ‖η‖ * ρ η) := by
    have h1 := integrable_finset_sum_v Finset.univ fun m _ => (hrem_m m).1
    exact h1.congr (Eventually.of_forall fun η => by dsimp [hRad, ρ]; rw [Finset.mul_sum])
  have hhB_int : Integrable (fun η : Euc k =>
      hRad ‖η‖ * ((Metric.ball (0 : Euc k) Rη).indicator (fun _ => sectionArea O t) η)) := by
    have hc : Continuous (fun η : Euc k => hRad ‖η‖ * sectionArea O t) :=
      (hhRad_cont.comp_continuous continuous_norm fun _ => norm_nonneg _).mul continuous_const
    have h1 : Integrable ((Metric.ball (0 : Euc k) Rη).indicator fun η => hRad ‖η‖ * sectionArea O t) :=
      ((hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
        Metric.ball_subset_closedBall).integrable_indicator measurableSet_ball
    refine h1.congr (Eventually.of_forall fun η => ?_)
    by_cases hη : η ∈ Metric.ball (0 : Euc k) Rη <;> simp [hη]
  have hBLY := Rearrangement.berezin_li_yau_rearrangement hAt_pos.le hRη_nn hρ_int hρ_nn hρ_le
    hmass_ball hhRad_mono hhρ_int hhB_int
  -- Identify the ball integral with ∫_0^N h_{l-t}((s / (L_k A(t)))^{1/k}) ds via integral_radial_ball_eq_Ioo!
  have hBLY_L : ∫ η : Euc k, hRad ‖η‖ * ((Metric.ball (0 : Euc k) Rη).indicator (fun _ => sectionArea O t) η) =
      ∫ s in Set.Ioo (0 : ℝ) (N : ℝ),
        hFunc E (l - t) ((s / (weylBallConst k * sectionArea O t)) ^ (1 / (k : ℝ))) := by
    have h1 : ∫ η : Euc k, hRad ‖η‖ * ((Metric.ball (0 : Euc k) Rη).indicator (fun _ => sectionArea O t) η) =
        sectionArea O t * ∫ η in Metric.ball (0 : Euc k) Rη, hRad ‖η‖ := by
      rw [← integral_const_mul, ← integral_indicator measurableSet_ball]
      refine integral_congr_ae (Eventually.of_forall fun η => ?_)
      dsimp only
      by_cases hη : η ∈ Metric.ball (0 : Euc k) Rη
      · rw [Set.indicator_of_mem hη, Set.indicator_of_mem hη, mul_comm]
      · rw [Set.indicator_of_notMem hη, Set.indicator_of_notMem hη, mul_zero]
    rw [h1, integral_radial_ball_eq_Ioo hk hAt_pos hRη_nn hhRad_cont]
    have htop : sectionArea O t * unitBallVol k * Rη ^ k = (N : ℝ) := by
      rw [hRη_pow]; field_simp [hω.ne', hAt_pos.ne']
    rw [htop]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    dsimp [hRad]
    congr 1
    have h2pi_pow : (2 * Real.pi) = ((2 * Real.pi) ^ k) ^ (1 / (k : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_one_div_cancel hk_pos.ne', Real.rpow_one]
    conv_lhs => rw [h2pi_pow]
    rw [← Real.mul_rpow (by positivity) (div_nonneg hs.1.le (mul_pos hAt_pos hω).le)]
    congr 1
    unfold weylBallConst
    field_simp [hω.ne', hAt_pos.ne']
  -- Combine with ∑ m, (hrem_m m).2!
  have hsum_rem : (N : ℝ) * dFunc E (l - t) 0 + ∫ η : Euc k, hRad ‖η‖ * ρ η ≤
      ∑ m : Fin N, remEnergy E l t (w m) (w m) := by
    have hL : (N : ℝ) * dFunc E (l - t) 0 + ∫ η : Euc k, hRad ‖η‖ * ρ η =
        ∑ m : Fin N, (dFunc E (l - t) 0 * ‖φ m‖ ^ 2 +
          ∫ η : Euc k, hFunc E (l - t) (2 * Real.pi * ‖η‖) * ‖𝓕 (toComplexFn (φ m : Euc k → ℝ)) η‖ ^ 2) := by
      rw [Finset.sum_add_distrib]
      have h1 : ∑ m : Fin N, dFunc E (l - t) 0 * ‖φ m‖ ^ 2 = (N : ℝ) * dFunc E (l - t) 0 := by
        have hc : ∑ m : Fin N, dFunc E (l - t) 0 * ‖φ m‖ ^ 2 = ∑ _m : Fin N, dFunc E (l - t) 0 :=
          Finset.sum_congr rfl fun m _ => by rw [horth.1 m, one_pow, mul_one]
        rw [hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h2 : ∑ m : Fin N, ∫ η : Euc k, hFunc E (l - t) (2 * Real.pi * ‖η‖) *
            ‖𝓕 (toComplexFn (φ m : Euc k → ℝ)) η‖ ^ 2 = ∫ η : Euc k, hRad ‖η‖ * ρ η := by
        rw [← integral_finset_sum_v Finset.univ fun m _ => (hrem_m m).1]
        refine integral_congr_ae (Eventually.of_forall fun η => ?_)
        dsimp [hRad, ρ]; rw [Finset.mul_sum]
      rw [h1, h2]
    rw [hL]
    exact Finset.sum_le_sum fun m _ => (hrem_m m).2
  linarith

/-! ## 5. Matrix calculus, spectral orthonormalization, differential inequality, and `singProd` bound -/

/-- Gram matrix of `N` vectors in a real Hilbert space. -/
def gramMat {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N : ℕ}
    (v : Fin N → H) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j => ⟪v i, v j⟫

lemma gramMat_isHermitian {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N : ℕ}
    (v : Fin N → H) : (gramMat v).IsHermitian := by
  ext i j
  simp [gramMat, Matrix.conjTranspose_apply, real_inner_comm]

lemma quadForm_gramMat {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {N : ℕ}
    (v : Fin N → H) (c : Fin N → ℝ) :
    ∑ i : Fin N, ∑ j : Fin N, c i * gramMat v i j * c j = ‖∑ i : Fin N, c i • v i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right]; simp [gramMat]; ring

/-- Every eigenvalue of a real Hermitian matrix equals the Rayleigh quotient of its eigenvector. -/
lemma isHermitian_eigenvalue_eq_quad {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian)
    (m : Fin N) :
    hA.eigenvalues m =
      ∑ i : Fin N, ∑ j : Fin N, (hA.eigenvectorBasis m i) * A i j * (hA.eigenvectorBasis m j) := by
  have h1 := hA.eigenvalues_eq m
  rw [h1]
  simp only [RCLike.re_to_real, dotProduct, star_trivial, Matrix.mulVec]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

/-- Positive-semidefinite real Hermitian matrices have nonnegative eigenvalues and determinant. -/
lemma isHermitian_det_nonneg_of_psd {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian)
    (hpsd : ∀ c : Fin N → ℝ, 0 ≤ ∑ i : Fin N, ∑ j : Fin N, c i * A i j * c j) :
    0 ≤ Matrix.det A := by
  rw [hA.det_eq_prod_eigenvalues]
  exact Finset.prod_nonneg fun m _ => by
    rw [isHermitian_eigenvalue_eq_quad hA m]
    exact hpsd (fun i => hA.eigenvectorBasis m i)

/-- Positive-definite real Hermitian matrices have strictly positive eigenvalues and determinant. -/
lemma isHermitian_eigenvalues_pos_of_pd {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian)
    (hpd : ∀ c : Fin N → ℝ, c ≠ 0 → 0 < ∑ i : Fin N, ∑ j : Fin N, c i * A i j * c j) :
    (∀ m : Fin N, 0 < hA.eigenvalues m) ∧ 0 < Matrix.det A := by
  have heig : ∀ m : Fin N, 0 < hA.eigenvalues m := fun m => by
    rw [isHermitian_eigenvalue_eq_quad hA m]
    refine hpd (fun i => hA.eigenvectorBasis m i) ?_
    intro h0
    have hnorm := hA.eigenvectorBasis.orthonormal.1 m
    have hzero : hA.eigenvectorBasis m = 0 := by
      ext i; exact congrFun h0 i
    rw [hzero, norm_zero] at hnorm
    linarith
  refine ⟨heig, ?_⟩
  rw [hA.det_eq_prod_eigenvalues]
  exact Finset.prod_pos fun m _ => heig m

/-- **Spectral orthonormalization**: for any positive-definite real Hermitian matrix `A`, there is
a matrix `C` with `C * A * Cᵀ = 1` and `Cᵀ * C = A⁻¹`, so for any matrix `Q`,
`∑ m, ∑ i, ∑ j, C m i * Q i j * C m j = Matrix.trace (A⁻¹ * Q)`. -/
lemma exists_orthonormalizing_matrix {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsHermitian)
    (hpd : ∀ c : Fin N → ℝ, c ≠ 0 → 0 < ∑ i : Fin N, ∑ j : Fin N, c i * A i j * c j) :
    ∃ C : Matrix (Fin N) (Fin N) ℝ,
      C * A * C.transpose = 1 ∧
      C.transpose * C = A⁻¹ ∧
      (∀ m n : Fin N, ∑ i : Fin N, ∑ j : Fin N, C m i * A i j * C n j = if m = n then 1 else 0) ∧
      (∀ Q : Matrix (Fin N) (Fin N) ℝ,
        ∑ m : Fin N, ∑ i : Fin N, ∑ j : Fin N, C m i * Q i j * C m j = Matrix.trace (A⁻¹ * Q)) := by
  obtain ⟨heig_pos, hdet_pos⟩ := isHermitian_eigenvalues_pos_of_pd hA hpd
  let u := hA.eigenvectorBasis
  let C : Matrix (Fin N) (Fin N) ℝ :=
    Matrix.of fun m i => (Real.sqrt (hA.eigenvalues m))⁻¹ * u m i
  have hCAC : C * A * C.transpose = 1 := by
    ext m n
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h1 : ∀ j : Fin N, (C * A) m j =
        (Real.sqrt (hA.eigenvalues m))⁻¹ * hA.eigenvalues m * u m j := fun j => by
      rw [Matrix.mul_apply]
      have hsym : ∑ i : Fin N, u m i * A i j = Matrix.mulVec A (u m) j := by
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hAji : A j i = A i j := by
          have h := congrFun (congrFun hA i) j
          simpa [Matrix.conjTranspose_apply] using h
        rw [hAji, mul_comm]
      have hmv := congrFun (hA.mulVec_eigenvectorBasis m) j
      calc ∑ i : Fin N, C m i * A i j
          = (Real.sqrt (hA.eigenvalues m))⁻¹ * ∑ i : Fin N, u m i * A i j := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by simp [C, mul_assoc]
        _ = (Real.sqrt (hA.eigenvalues m))⁻¹ * (hA.eigenvalues m * u m j) := by
              rw [hsym, hmv]; rfl
        _ = (Real.sqrt (hA.eigenvalues m))⁻¹ * hA.eigenvalues m * u m j := by ring
    have hsum : ∑ j : Fin N, (C * A) m j * C.transpose j n =
        ((Real.sqrt (hA.eigenvalues m))⁻¹ * hA.eigenvalues m * (Real.sqrt (hA.eigenvalues n))⁻¹) *
          ⟪u m, u n⟫ := by
      have hinn : ⟪u m, u n⟫ = ∑ j : Fin N, u m j * u n j := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [dotProduct, mul_comm]
      rw [hinn, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [h1 j, Matrix.transpose_apply]; simp [C]; ring
    rw [hsum]
    by_cases hmn : m = n
    · subst hmn
      rw [if_pos rfl, real_inner_self_eq_norm_sq, u.orthonormal.1 m, one_pow, mul_one]
      have hsq : Real.sqrt (hA.eigenvalues m) ^ 2 = hA.eigenvalues m :=
        Real.sq_sqrt (heig_pos m).le
      have hrt_ne : Real.sqrt (hA.eigenvalues m) ≠ 0 := (Real.sqrt_pos.mpr (heig_pos m)).ne'
      field_simp [hrt_ne]
      exact hsq.symm
    · rw [if_neg hmn, u.orthonormal.2 hmn, mul_zero]
  have hCtC : C.transpose * C = A⁻¹ := by
    have hdetCt : Matrix.det C.transpose ≠ 0 := by
      intro h0
      have h1 := congrArg Matrix.det hCAC
      rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at h1
      exact one_ne_zero h1.symm
    have hCA_eq : C * A = C.transpose⁻¹ := by
      calc C * A = (C * A) * (C.transpose * C.transpose⁻¹) := by
            rw [Matrix.mul_nonsing_inv C.transpose (isUnit_iff_ne_zero.mpr hdetCt), Matrix.mul_one]
        _ = (C * A * C.transpose) * C.transpose⁻¹ := (Matrix.mul_assoc _ _ _).symm
        _ = C.transpose⁻¹ := by rw [hCAC, Matrix.one_mul]
    have h3 : (C.transpose * C) * A = 1 := by
      rw [Matrix.mul_assoc, hCA_eq, Matrix.mul_nonsing_inv C.transpose (isUnit_iff_ne_zero.mpr hdetCt)]
    have hA_inv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hdet_pos.ne')
    calc C.transpose * C = (C.transpose * C) * 1 := (Matrix.mul_one _).symm
      _ = (C.transpose * C) * (A * A⁻¹) := by rw [hA_inv]
      _ = ((C.transpose * C) * A) * A⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * A⁻¹ := by rw [h3]
      _ = A⁻¹ := Matrix.one_mul _
  refine ⟨C, hCAC, hCtC, ?_, ?_⟩
  · intro m n
    have h := congrFun (congrFun hCAC m) n
    rw [Matrix.one_apply] at h
    rw [← h, Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  · intro Q
    rw [← hCtC, Matrix.mul_assoc, Matrix.trace_mul_comm C.transpose (C * Q)]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]

/-- **Loewner monotonicity of determinant for PSD real Hermitian matrices**:
if `A` and `D` are symmetric PSD, then `det A ≤ det (A + D)`. -/
lemma det_le_det_add_of_psd {N : ℕ} {A D : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) (hD : D.IsHermitian)
    (hA_psd : ∀ c : Fin N → ℝ, 0 ≤ ∑ i : Fin N, ∑ j : Fin N, c i * A i j * c j)
    (hD_psd : ∀ c : Fin N → ℝ, 0 ≤ ∑ i : Fin N, ∑ j : Fin N, c i * D i j * c j) :
    Matrix.det A ≤ Matrix.det (A + D) := by
  have hAD : (A + D).IsHermitian := hA.add hD
  have hAD_psd : ∀ c : Fin N → ℝ, 0 ≤ ∑ i : Fin N, ∑ j : Fin N, c i * (A + D) i j * c j := fun c => by
    have hsum : ∑ i : Fin N, ∑ j : Fin N, c i * (A + D) i j * c j =
        (∑ i : Fin N, ∑ j : Fin N, c i * A i j * c j) +
        (∑ i : Fin N, ∑ j : Fin N, c i * D i j * c j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by simp only [Matrix.add_apply]; ring
    rw [hsum]; exact add_nonneg (hA_psd c) (hD_psd c)
  have hdetA_nn : 0 ≤ Matrix.det A := isHermitian_det_nonneg_of_psd hA hA_psd
  by_cases hdetA0 : Matrix.det A = 0
  · rw [hdetA0]; exact isHermitian_det_nonneg_of_psd hAD hAD_psd
  · have hdetA_pos : 0 < Matrix.det A := lt_of_le_of_ne hdetA_nn (Ne.symm hdetA0)
    -- Show A is strictly positive definite (all eigenvalues > 0 since product = det A > 0 and all ≥ 0)
    have hA_pd : ∀ c : Fin N → ℝ, c ≠ 0 → 0 < ∑ i : Fin N, ∑ j : Fin N, c i * A i j * c j := by
      have heig_pos : ∀ m : Fin N, 0 < hA.eigenvalues m := fun m => by
        have hnn : 0 ≤ hA.eigenvalues m := by
          rw [isHermitian_eigenvalue_eq_quad hA m]; exact hA_psd _
        have hne : hA.eigenvalues m ≠ 0 := by
          intro h0
          have hdet0 : Matrix.det A = 0 := by
            rw [hA.det_eq_prod_eigenvalues]
            exact Finset.prod_eq_zero (Finset.mem_univ m) h0
          exact hdetA0 hdet0
        exact lt_of_le_of_ne hnn (Ne.symm hne)
      intro c hc
      let x : Euc N := WithLp.toLp 2 c
      have hx_ne : x ≠ 0 := fun h => hc (by ext i; exact congrFun (congrArg WithLp.ofLp h) i)
      let u := hA.eigenvectorBasis
      have hrepr : x = ∑ m : Fin N, ⟪u m, x⟫ • u m := (u.sum_repr' x).symm
      have hquad_eq : ∑ i : Fin N, ∑ j : Fin N, c i * A i j * c j =
          ∑ m : Fin N, hA.eigenvalues m * ⟪u m, x⟫ ^ 2 := by
        have hL : ∑ i : Fin N, ∑ j : Fin N, c i * A i j * c j = ⟪x, Matrix.toEuclideanLin A x⟫ := by
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          simp only [dotProduct, star_trivial]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hmv : (Matrix.toEuclideanLin A x).ofLp i = ∑ j : Fin N, A i j * c j := by
            simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, x]
          rw [hmv, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [x]; ring
        rw [hL]
        conv_lhs => rw [hrepr]
        rw [map_sum, sum_inner]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [inner_sum]
        rw [Finset.sum_eq_single m]
        · rw [map_smul, real_inner_smul_left, real_inner_smul_right]
          have hmv : Matrix.toEuclideanLin A (u m) = hA.eigenvalues m • u m := by
            ext i; exact congrFun (hA.mulVec_eigenvectorBasis m) i
          rw [hmv, real_inner_smul_right, real_inner_self_eq_norm_sq, u.orthonormal.1 m, one_pow, mul_one]
          ring
        · intro n _ hnm
          rw [map_smul, real_inner_smul_left, real_inner_smul_right]
          have hmv : Matrix.toEuclideanLin A (u n) = hA.eigenvalues n • u n := by
            ext i; exact congrFun (hA.mulVec_eigenvectorBasis n) i
          rw [hmv, real_inner_smul_right, u.orthonormal.2 (Ne.symm hnm), mul_zero, mul_zero, mul_zero]
        · intro hm; exact absurd (Finset.mem_univ m) hm
      rw [hquad_eq]
      have hex : ∃ m : Fin N, ⟪u m, x⟫ ≠ 0 := by
        by_contra hall; push Not at hall
        apply hx_ne; rw [hrepr]; simp [hall]
      obtain ⟨m₀, hm₀⟩ := hex
      have hterm_pos : 0 < hA.eigenvalues m₀ * ⟪u m₀, x⟫ ^ 2 := mul_pos (heig_pos m₀) (sq_pos_of_ne_zero hm₀)
      exact lt_of_lt_of_le hterm_pos
        (Finset.single_le_sum (f := fun m => hA.eigenvalues m * ⟪u m, x⟫ ^ 2)
          (fun m _ => mul_nonneg (heig_pos m).le (sq_nonneg _)) (Finset.mem_univ m₀))
    obtain ⟨C, hCAC, _, _, _⟩ := exists_orthonormalizing_matrix hA hA_pd
    let S : Matrix (Fin N) (Fin N) ℝ := C * D * C.transpose
    have hS : S.IsHermitian := by
      ext i j
      simp only [S, Matrix.conjTranspose_apply, star_trivial, Matrix.mul_apply, Matrix.transpose_apply]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      refine Finset.sum_congr rfl fun b _ => ?_
      have hDab : D b a = D a b := by
        have h := congrFun (congrFun hD a) b; simpa [Matrix.conjTranspose_apply] using h
      rw [hDab]; ring
    have h1S : (1 + S).IsHermitian := Matrix.isHermitian_one.add hS
    have h1S_eig : ∀ m : Fin N, 1 ≤ h1S.eigenvalues m := fun m => by
      rw [isHermitian_eigenvalue_eq_quad h1S m]
      let v : Fin N → ℝ := fun i => h1S.eigenvectorBasis m i
      have hv_norm : ∑ i : Fin N, v i ^ 2 = 1 := by
        have h1 := h1S.eigenvectorBasis.orthonormal.1 m
        have h2 : ‖h1S.eigenvectorBasis m‖ ^ 2 = ∑ i : Fin N, v i ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun i _ => by simp [v]
        rw [← h2, h1, one_pow]
      have hsplit : ∑ i : Fin N, ∑ j : Fin N, v i * (1 + S) i j * v j =
          (∑ i : Fin N, v i ^ 2) + ∑ i : Fin N, ∑ j : Fin N, v i * S i j * v j := by
        have h1 : ∑ i : Fin N, ∑ j : Fin N, v i * (1 : Matrix (Fin N) (Fin N) ℝ) i j * v j =
            ∑ i : Fin N, v i ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single i]
          · simp [sq]
          · intro j _ hji; simp [Matrix.one_apply, Ne.symm hji]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        rw [← h1, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by simp only [Matrix.add_apply]; ring
      have hS_nn : 0 ≤ ∑ i : Fin N, ∑ j : Fin N, v i * S i j * v j := by
        let w : Fin N → ℝ := fun a => ∑ i : Fin N, C i a * v i
        have hL' : ∑ i : Fin N, ∑ j : Fin N, v i * S i j * v j =
            ∑ i : Fin N, ∑ j : Fin N, ∑ b : Fin N, ∑ a : Fin N,
              (C i a * v i) * D a b * (C j b * v j) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          simp only [S, Matrix.mul_apply, Matrix.transpose_apply]
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => by ring
        have hR' : ∑ a : Fin N, ∑ b : Fin N, w a * D a b * w b =
            ∑ b : Fin N, ∑ a : Fin N, ∑ i : Fin N, ∑ j : Fin N,
              (C i a * v i) * D a b * (C j b * v j) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
          dsimp only [w]
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
        have heq : ∑ i : Fin N, ∑ j : Fin N, v i * S i j * v j =
            ∑ a : Fin N, ∑ b : Fin N, w a * D a b * w b := by
          rw [hL', hR']
          -- Swap (i, j) past (b, a) via Finset.sum_comm!
          calc ∑ i : Fin N, ∑ j : Fin N, ∑ b : Fin N, ∑ a : Fin N, (C i a * v i) * D a b * (C j b * v j)
              = ∑ i : Fin N, ∑ b : Fin N, ∑ j : Fin N, ∑ a : Fin N, (C i a * v i) * D a b * (C j b * v j) :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ b : Fin N, ∑ i : Fin N, ∑ j : Fin N, ∑ a : Fin N, (C i a * v i) * D a b * (C j b * v j) :=
                  Finset.sum_comm
            _ = ∑ b : Fin N, ∑ i : Fin N, ∑ a : Fin N, ∑ j : Fin N, (C i a * v i) * D a b * (C j b * v j) :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ b : Fin N, ∑ a : Fin N, ∑ i : Fin N, ∑ j : Fin N, (C i a * v i) * D a b * (C j b * v j) :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        rw [heq]; exact hD_psd w
      linarith
    have hdet_ge1 : 1 ≤ Matrix.det (1 + S) := by
      rw [h1S.det_eq_prod_eigenvalues]
      have hprod_ge1 : ∀ s : Finset (Fin N), (∀ m ∈ s, (1 : ℝ) ≤ h1S.eigenvalues m) →
          1 ≤ ∏ m ∈ s, h1S.eigenvalues m := by
        intro s; induction s using Finset.induction_on with
        | empty => intro _; simp
        | @insert a s ha ih =>
          intro hs; rw [Finset.prod_insert ha]
          exact one_le_mul_of_one_le_of_one_le (hs a (Finset.mem_insert_self a s))
            (ih fun m hm => hs m (Finset.mem_insert_of_mem hm))
      exact hprod_ge1 Finset.univ fun m _ => h1S_eig m
    have hC_det : (Matrix.det C) ^ 2 * Matrix.det A = 1 := by
      have h := congrArg Matrix.det hCAC
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
      linarith [show Matrix.det C * Matrix.det A * Matrix.det C = (Matrix.det C) ^ 2 * Matrix.det A by ring]
    have hC_det_pos : 0 < (Matrix.det C) ^ 2 := by
      nlinarith [sq_nonneg (Matrix.det C)]
    have hdet_eq : Matrix.det (1 + S) = (Matrix.det C) ^ 2 * Matrix.det (A + D) := by
      have hmat : 1 + S = C * (A + D) * C.transpose := by
        rw [Matrix.mul_add, Matrix.add_mul, hCAC]
      rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]; ring
    nlinarith

/-- **Projection determinant lower bound**: for any vectors `v : Fin N → H` and any orthonormal
`g : Fin N → H`, `|det (⟪g r, v i⟫)| ≤ √(det Gram(v))`. -/
lemma abs_det_proj_le_sqrt_det_gram {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {N : ℕ} (v g : Fin N → H) (hg : Orthonormal ℝ g) :
    |Matrix.det (Matrix.of fun r i : Fin N => ⟪g r, v i⟫)| ≤ Real.sqrt (Matrix.det (gramMat v)) := by
  let M : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun r i => ⟪g r, v i⟫
  let w : Fin N → H := fun i => v i - ∑ r : Fin N, ⟪g r, v i⟫ • g r
  have hdecomp : gramMat v = M.transpose * M + gramMat w := by
    ext i j
    simp only [gramMat, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, M, Matrix.of_apply]
    have hw_inner : ⟪w i, w j⟫ = ⟪v i, v j⟫ - ∑ r : Fin N, ⟪g r, v i⟫ * ⟪g r, v j⟫ := by
      dsimp only [w]
      rw [inner_sub_left, inner_sub_right, inner_sub_right]
      have h1 : ⟪v i, ∑ r : Fin N, ⟪g r, v j⟫ • g r⟫ = ∑ r : Fin N, ⟪g r, v i⟫ * ⟪g r, v j⟫ := by
        rw [inner_sum]; refine Finset.sum_congr rfl fun r _ => ?_
        rw [real_inner_smul_right, real_inner_comm (v i) (g r)]; ring
      have h2 : ⟪∑ r : Fin N, ⟪g r, v i⟫ • g r, v j⟫ = ∑ r : Fin N, ⟪g r, v i⟫ * ⟪g r, v j⟫ := by
        rw [sum_inner]; refine Finset.sum_congr rfl fun r _ => ?_
        rw [real_inner_smul_left]
      have h3 : ⟪∑ r : Fin N, ⟪g r, v i⟫ • g r, ∑ s : Fin N, ⟪g s, v j⟫ • g s⟫ =
          ∑ r : Fin N, ⟪g r, v i⟫ * ⟪g r, v j⟫ := by
        rw [sum_inner]; refine Finset.sum_congr rfl fun r _ => ?_
        rw [inner_sum, Finset.sum_eq_single r]
        · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hg.1 r, one_pow, mul_one]
        · intro s _ hsr; rw [real_inner_smul_left, real_inner_smul_right, hg.2 (Ne.symm hsr), mul_zero, mul_zero]
        · intro hr; exact absurd (Finset.mem_univ r) hr
      rw [h1, h2, h3]; ring
    linarith
  have hMM_herm : (M.transpose * M).IsHermitian := by
    ext i j; simp [Matrix.conjTranspose_apply, Matrix.mul_apply, mul_comm]
  have hMM_psd : ∀ c : Fin N → ℝ, 0 ≤ ∑ i : Fin N, ∑ j : Fin N, c i * (M.transpose * M) i j * c j := fun c => by
    have heq : ∑ i : Fin N, ∑ j : Fin N, c i * (M.transpose * M) i j * c j =
        ∑ r : Fin N, (∑ i : Fin N, M r i * c i) ^ 2 := by
      have hL : ∑ i : Fin N, ∑ j : Fin N, c i * (M.transpose * M) i j * c j =
          ∑ i : Fin N, ∑ j : Fin N, ∑ r : Fin N, (M r i * c i) * (M r j * c j) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => by ring
      have hR : ∑ r : Fin N, (∑ i : Fin N, M r i * c i) ^ 2 =
          ∑ r : Fin N, ∑ i : Fin N, ∑ j : Fin N, (M r i * c i) * (M r j * c j) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [sq, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      rw [hL, hR]
      calc ∑ i : Fin N, ∑ j : Fin N, ∑ r : Fin N, (M r i * c i) * (M r j * c j)
          = ∑ i : Fin N, ∑ r : Fin N, ∑ j : Fin N, (M r i * c i) * (M r j * c j) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ r : Fin N, ∑ i : Fin N, ∑ j : Fin N, (M r i * c i) * (M r j * c j) :=
              Finset.sum_comm
    rw [heq]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hw_psd : ∀ c : Fin N → ℝ, 0 ≤ ∑ i : Fin N, ∑ j : Fin N, c i * gramMat w i j * c j := fun c => by
    rw [quadForm_gramMat]; exact sq_nonneg _
  have hdet_le := det_le_det_add_of_psd hMM_herm (gramMat_isHermitian w) hMM_psd hw_psd
  rw [← hdecomp, Matrix.det_mul, Matrix.det_transpose, ← sq] at hdet_le
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hdet_le

/-- Helper: product rule for a finite product of differentiable real functions. -/
lemma hasDerivAt_finset_prod_real {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → ℝ → ℝ} {f' : ι → ℝ} {x : ℝ}
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) x) :
    HasDerivAt (fun t => ∏ i ∈ s, f i t)
      (∑ j ∈ s, (∏ i ∈ s.erase j, f i x) * f' j) x := by
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const x (1 : ℝ)
  | @insert a s ha ih =>
    have ha_d := hf a (Finset.mem_insert_self a s)
    have hs_d := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hprod := ha_d.mul hs_d
    have hfn : (fun t => ∏ i ∈ insert a s, f i t) = fun t => f a t * ∏ i ∈ s, f i t := by
      ext t; exact Finset.prod_insert ha
    rw [hfn]
    convert hprod using 1
    rw [Finset.sum_insert ha, Finset.erase_insert ha, mul_comm (f' a) _]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hne : a ≠ j := fun h => ha (h ▸ hj)
    have her : (insert a s).erase j = insert a (s.erase j) := Finset.erase_insert_of_ne hne
    rw [her, Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h))]
    ring

/-- **Jacobi's formula at the identity**: if `C(t₀) = 1` and `C'(t₀) = D`, then
`(det ∘ C)'(t₀) = tr(D)`. -/
lemma hasDerivAt_det_at_one {N : ℕ} {C : ℝ → Matrix (Fin N) (Fin N) ℝ}
    {D : Matrix (Fin N) (Fin N) ℝ} {t₀ : ℝ}
    (hC1 : C t₀ = 1) (hC : ∀ i j : Fin N, HasDerivAt (fun s => C s i j) (D i j) t₀) :
    HasDerivAt (fun s => Matrix.det (C s)) (Matrix.trace D) t₀ := by
  have hdet_eq : (fun s => Matrix.det (C s)) =
      fun s => ∑ σ : Equiv.Perm (Fin N), (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin N, C s (σ i) i := by
    ext s; rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp [Units.smul_def, zsmul_eq_mul]
  rw [hdet_eq]
  have hterm : ∀ σ : Equiv.Perm (Fin N),
      HasDerivAt (fun s => (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin N, C s (σ i) i)
        ((Equiv.Perm.sign σ : ℝ) *
          ∑ j : Fin N, (∏ i ∈ Finset.univ.erase j, C t₀ (σ i) i) * D (σ j) j) t₀ := fun σ =>
    (hasDerivAt_finset_prod_real Finset.univ fun i _ => hC (σ i) i).const_mul _
  have hsum := HasDerivAt.sum (u := Finset.univ) fun σ _ => hterm σ
  convert hsum using 1
  · ext s; simp
  · symm
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin N))]
    · simp only [map_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.coe_one, id_eq, hC1]
      simp only [Matrix.trace, Matrix.diag]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hprod1 : ∏ i ∈ Finset.univ.erase j, (1 : Matrix (Fin N) (Fin N) ℝ) i i = 1 :=
        Finset.prod_eq_one fun i _ => by simp [Matrix.one_apply]
      rw [hprod1, one_mul]
    · intro σ _ hσ1
      suffices h0 : ∑ j : Fin N, (∏ i ∈ Finset.univ.erase j, C t₀ (σ i) i) * D (σ j) j = 0 by
        rw [h0, mul_zero]
      have hex1 : ∃ i₁ : Fin N, σ i₁ ≠ i₁ := by
        by_contra hall; push Not at hall
        exact hσ1 (Equiv.ext hall)
      obtain ⟨i₁, hi₁⟩ := hex1
      let i₂ : Fin N := σ i₁
      have hne12 : i₂ ≠ i₁ := hi₁
      have hi₂ : σ i₂ ≠ i₂ := fun h => hne12 (σ.injective (h.trans rfl))
      refine Finset.sum_eq_zero fun j _ => ?_
      have hprod0 : ∏ i ∈ Finset.univ.erase j, C t₀ (σ i) i = 0 := by
        by_cases hj1 : i₁ = j
        · refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj1 ▸ hne12, Finset.mem_univ i₂⟩) ?_
          rw [hC1, Matrix.one_apply_ne hi₂]
        · refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj1, Finset.mem_univ i₁⟩) ?_
          rw [hC1, Matrix.one_apply_ne hi₁]
      rw [hprod0, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- **Jacobi's formula for `½ log det B(t)`**:
if `det B(t₀) > 0` and `B'(t₀) = B'`, then
`d/dt (½ log det B(t))|_{t₀} = ½ tr(B(t₀)⁻¹ B')`. -/
lemma hasDerivAt_half_log_det {N : ℕ} {B : ℝ → Matrix (Fin N) (Fin N) ℝ}
    {B' : Matrix (Fin N) (Fin N) ℝ} {t₀ : ℝ}
    (hdet : 0 < Matrix.det (B t₀))
    (hB : ∀ i j : Fin N, HasDerivAt (fun s => B s i j) (B' i j) t₀) :
    HasDerivAt (fun s => (1 / 2 : ℝ) * Real.log (Matrix.det (B s)))
      ((1 / 2 : ℝ) * Matrix.trace ((B t₀)⁻¹ * B')) t₀ := by
  let C : ℝ → Matrix (Fin N) (Fin N) ℝ := fun s => (B t₀)⁻¹ * B s
  have hC1 : C t₀ = 1 := Matrix.nonsing_inv_mul (B t₀) (isUnit_iff_ne_zero.mpr hdet.ne')
  have hC_d : ∀ i j : Fin N, HasDerivAt (fun s => C s i j) (((B t₀)⁻¹ * B') i j) t₀ := fun i j => by
    have heq : (fun s => C s i j) = ∑ r : Fin N, fun s => (B t₀)⁻¹ i r * B s r j := by
      ext s; rw [Finset.sum_apply]; exact Matrix.mul_apply
    rw [heq, Matrix.mul_apply]
    exact HasDerivAt.sum fun r _ => (hB r j).const_mul ((B t₀)⁻¹ i r)
  have hdetC := hasDerivAt_det_at_one hC1 hC_d
  have hdetB_eq : (fun s => Matrix.det (B s)) = fun s => Matrix.det (B t₀) * Matrix.det (C s) := by
    ext s
    have hmul : B t₀ * C s = B s := by
      dsimp [C]
      rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv (B t₀) (isUnit_iff_ne_zero.mpr hdet.ne'), Matrix.one_mul]
    rw [← hmul, Matrix.det_mul]
  have hdetB : HasDerivAt (fun s => Matrix.det (B s))
      (Matrix.det (B t₀) * Matrix.trace ((B t₀)⁻¹ * B')) t₀ := by
    rw [hdetB_eq]
    exact hdetC.const_mul (Matrix.det (B t₀))
  have hlog := hdetB.log hdet.ne'
  have hlog' : HasDerivAt (fun s => Real.log (Matrix.det (B s))) (Matrix.trace ((B t₀)⁻¹ * B')) t₀ := by
    convert hlog using 1
    field_simp [hdet.ne']
  exact hlog'.const_mul (1 / 2 : ℝ)

lemma continuousOn_finset_sum_v {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {t : Set α} {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x => ∑ i ∈ s, f i x) t := by
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    convert h1.add h2 using 1; ext x; exact Finset.sum_insert ha

lemma continuousOn_finset_prod_v {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {t : Set α} {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x => ∏ i ∈ s, f i x) t := by
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    convert h1.mul h2 using 1; ext x; exact Finset.prod_insert ha

lemma tendsto_finset_sum_v {α ι : Type*} {l : Filter α}
    (s : Finset ι) {f : ι → α → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert c s hc ih =>
    have h1 := hf c (Finset.mem_insert_self c s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    simpa [Finset.sum_insert hc] using h1.add h2

lemma tendsto_finset_prod_v {α ι : Type*} {l : Filter α}
    (s : Finset ι) {f : ι → α → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x => ∏ i ∈ s, f i x) l (𝓝 (∏ i ∈ s, a i)) := by
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert c s hc ih =>
    have h1 := hf c (Finset.mem_insert_self c s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    simpa [Finset.prod_insert hc] using h1.mul h2

/-- Continuity of `Matrix.det (B t)` and `(B t)⁻¹` on a set where `B` is entrywise continuous and
invertible. -/
lemma continuousOn_det_and_inv {N : ℕ} {B : ℝ → Matrix (Fin N) (Fin N) ℝ} {s : Set ℝ}
    (hB : ∀ i j : Fin N, ContinuousOn (fun t => B t i j) s)
    (hdet : ∀ t ∈ s, Matrix.det (B t) ≠ 0) :
    ContinuousOn (fun t => Matrix.det (B t)) s ∧
    ∀ i j : Fin N, ContinuousOn (fun t => (B t)⁻¹ i j) s := by
  have hcont_det_gen : ∀ (M : ℝ → Matrix (Fin N) (Fin N) ℝ),
      (∀ i j, ContinuousOn (fun t => M t i j) s) → ContinuousOn (fun t => Matrix.det (M t)) s := by
    intro M hM
    have hrew : (fun t => Matrix.det (M t)) =
        fun t => ∑ σ : Equiv.Perm (Fin N), (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin N, M t (σ i) i := by
      ext t; rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [hrew]
    refine continuousOn_finset_sum_v Finset.univ fun σ _ =>
      continuousOn_const.mul (continuousOn_finset_prod_v Finset.univ fun i _ => hM (σ i) i)
  have hdet_cont := hcont_det_gen B hB
  refine ⟨hdet_cont, fun i j => ?_⟩
  have hrew : Set.EqOn (fun t => (B t)⁻¹ i j)
      (fun t => (Matrix.det (B t))⁻¹ * Matrix.adjugate (B t) i j) s := by
    intro t _
    dsimp only
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  refine ContinuousOn.congr ?_ hrew
  refine (hdet_cont.inv₀ hdet).mul ?_
  -- adjugate (B t) i j = det (updateRow (B t) j (Pi.single i 1))
  have hadj : (fun t => Matrix.adjugate (B t) i j) =
      fun t => Matrix.det (Matrix.updateRow (B t) j (Pi.single i (1 : ℝ))) := by
    ext t; exact Matrix.adjugate_apply (B t) i j
  rw [hadj]
  refine hcont_det_gen _ fun a b => ?_
  by_cases ha : a = j
  · subst ha; simpa [Matrix.updateRow_self] using continuousOn_const
  · simpa [Matrix.updateRow_ne ha] using hB a b

/-- Continuity of `a ↦ dFunc E a 0` on any positive interval `[ε, l]` below the first eigenvalue. -/
lemma continuousOn_dFunc_zero {E l ε : ℝ} (hε : 0 < ε) (hE : E < Real.pi ^ 2 / l ^ 2) :
    ContinuousOn (fun a : ℝ => dFunc E a 0) (Set.Icc ε l) := by
  by_cases h1 : (0 : ℝ) < E
  · set z := Real.sqrt E
    have hz : 0 < z := Real.sqrt_pos.mpr h1
    have heq : (fun a : ℝ => dFunc E a 0) = fun a => z * (Real.cos (a * z) / Real.sin (a * z)) := by
      ext a; simp [dFunc, h1, z]
    rw [heq]
    refine continuousOn_const.mul ((Real.continuous_cos.comp (continuous_id.mul continuous_const)).continuousOn.div
      (Real.continuous_sin.comp (continuous_id.mul continuous_const)).continuousOn fun a ha => ?_)
    have ha_pos : 0 < a := lt_of_lt_of_le hε ha.1
    have haz_lt : a * z < Real.pi := by
      have hz2 : z ^ 2 = E := Real.sq_sqrt h1.le
      have h1' : (a * z) ^ 2 < Real.pi ^ 2 := by
        have hl_pos : 0 < l := lt_of_lt_of_le ha_pos ha.2
        have hE' : E * l ^ 2 < Real.pi ^ 2 := (lt_div_iff₀ (sq_pos_of_pos hl_pos)).mp hE
        have ha2 : a ^ 2 ≤ l ^ 2 := pow_le_pow_left₀ ha_pos.le ha.2 2
        nlinarith [sq_nonneg a, sq_nonneg l]
      nlinarith [Real.pi_pos, mul_pos ha_pos hz]
    exact (Real.sin_pos_of_pos_of_lt_pi (mul_pos ha_pos hz) haz_lt).ne'
  · by_cases h2 : (0 : ℝ) = E
    · have heq : (fun a : ℝ => dFunc E a 0) = fun a => 1 / a := by ext a; simp [dFunc, ← h2]
      rw [heq]
      exact continuousOn_const.div continuousOn_id fun a ha => (lt_of_lt_of_le hε ha.1).ne'
    · have hgt : E < 0 := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
      set u := Real.sqrt (-E)
      have hu : 0 < u := Real.sqrt_pos.mpr (by linarith)
      have heq : (fun a : ℝ => dFunc E a 0) = fun a => u * (Real.cosh (a * u) / Real.sinh (a * u)) := by
        ext a; simp [dFunc, h1, h2, u]
      rw [heq]
      refine continuousOn_const.mul ((Real.continuous_cosh.comp (continuous_id.mul continuous_const)).continuousOn.div
        (Real.continuous_sinh.comp (continuous_id.mul continuous_const)).continuousOn fun a ha => ?_)
      have ha_pos : 0 < a := lt_of_lt_of_le hε ha.1
      have hsinh_pos : 0 < Real.sinh (a * u) := by
        rw [Real.sinh_eq]; linarith [Real.exp_lt_exp.mpr (show -(a * u) < a * u by linarith [mul_pos ha_pos hu])]
      exact hsinh_pos.ne'

/-- Helper operations on `TestFnPlane k S` (zero, add, smul, sub, finite sum). -/
def testFnPlaneZero {k : ℕ} {S : Set (Euc k)} : TestFnPlane k S :=
  ⟨0, contDiff_const, HasCompactSupport.zero, by simp⟩

def testFnPlaneAdd {k : ℕ} {S : Set (Euc k)} (f g : TestFnPlane k S) : TestFnPlane k S :=
  ⟨f.toFun + g.toFun, f.contDiff.add g.contDiff, f.hasCompactSupport.add g.hasCompactSupport,
    (tsupport_add _ _).trans (Set.union_subset f.tsupport_subset g.tsupport_subset)⟩

def testFnPlaneSmul {k : ℕ} {S : Set (Euc k)} (c : ℝ) (f : TestFnPlane k S) : TestFnPlane k S :=
  ⟨c • f.toFun, contDiff_const.smul f.contDiff, f.hasCompactSupport.smul_left (f := fun _ => c),
    (tsupport_smul_subset_right (fun _ => c) _).trans f.tsupport_subset⟩

def testFnPlaneSub {k : ℕ} {S : Set (Euc k)} (f g : TestFnPlane k S) : TestFnPlane k S :=
  testFnPlaneAdd f (testFnPlaneSmul (-1) g)

lemma toL2Section_zero {k : ℕ} {S : Set (Euc k)} :
    toL2Section (testFnPlaneZero (k := k) (S := S)) = 0 := by
  apply Subtype.ext; apply Lp.ext
  filter_upwards [EndOperators.toL2Section_coeFn testFnPlaneZero, Lp.coeFn_zero ℝ 2 volume] with y h1 h2
  exact h1.trans h2.symm

lemma toL2Section_add {k : ℕ} {S : Set (Euc k)} (f g : TestFnPlane k S) :
    toL2Section (testFnPlaneAdd f g) = toL2Section f + toL2Section g := by
  apply Subtype.ext; apply Lp.ext
  filter_upwards [EndOperators.toL2Section_coeFn (testFnPlaneAdd f g),
    Lp.coeFn_add (toL2Section f : L2Plane k) (toL2Section g : L2Plane k),
    EndOperators.toL2Section_coeFn f, EndOperators.toL2Section_coeFn g] with y h1 h2 h3 h4
  change ((toL2Section (testFnPlaneAdd f g) : L2Plane k) : Euc k → ℝ) y =
    (((toL2Section f : L2Plane k) + (toL2Section g : L2Plane k) : L2Plane k) : Euc k → ℝ) y
  rw [h1, h2, Pi.add_apply, h3, h4]; rfl

lemma toL2Section_smul {k : ℕ} {S : Set (Euc k)} (c : ℝ) (f : TestFnPlane k S) :
    toL2Section (testFnPlaneSmul c f) = c • toL2Section f := by
  apply Subtype.ext; apply Lp.ext
  filter_upwards [EndOperators.toL2Section_coeFn (testFnPlaneSmul c f),
    Lp.coeFn_smul c (toL2Section f : L2Plane k), EndOperators.toL2Section_coeFn f] with y h1 h2 h3
  change ((toL2Section (testFnPlaneSmul c f) : L2Plane k) : Euc k → ℝ) y =
    ((c • (toL2Section f : L2Plane k) : L2Plane k) : Euc k → ℝ) y
  rw [h1, h2, Pi.smul_apply, h3]; rfl

lemma toL2Section_sub {k : ℕ} {S : Set (Euc k)} (f g : TestFnPlane k S) :
    toL2Section (testFnPlaneSub f g) = toL2Section f - toL2Section g := by
  rw [testFnPlaneSub, toL2Section_add, toL2Section_smul]
  module

/-- Linear combination of `m` smooth test functions in `TestFnPlane k S`. -/
def testFnPlaneFinSum {k : ℕ} {S : Set (Euc k)} :
    ∀ {m : ℕ}, (Fin m → ℝ) → (Fin m → TestFnPlane k S) → TestFnPlane k S
  | 0, _, _ => testFnPlaneZero
  | _ + 1, c, f =>
    testFnPlaneAdd (testFnPlaneSmul (c 0) (f 0))
      (testFnPlaneFinSum (fun i => c i.succ) (fun i => f i.succ))

lemma toL2Section_finSum {k : ℕ} {S : Set (Euc k)} :
    ∀ {m : ℕ} (c : Fin m → ℝ) (f : Fin m → TestFnPlane k S),
      toL2Section (testFnPlaneFinSum c f) = ∑ i : Fin m, c i • toL2Section (f i)
  | 0, _, _ => by simp [testFnPlaneFinSum, toL2Section_zero]
  | _ + 1, c, f => by
    rw [testFnPlaneFinSum, toL2Section_add, toL2Section_smul, toL2Section_finSum, Fin.sum_univ_succ]

/-- **Smooth Gram–Schmidt approximation**: every orthonormal `N`-tuple in `L²(S)` (for open `S`)
can be approximated arbitrarily closely by an orthonormal `N`-tuple in `C_c^∞(S)`. -/
lemma exists_orthonormal_testFnPlane_approx {k : ℕ} {S : Set (Euc k)} (hS_open : IsOpen S) :
    ∀ {N : ℕ} (e : Fin N → L2Section k S) (_he : Orthonormal ℝ e) {ε : ℝ} (_hε : 0 < ε),
      ∃ f : Fin N → TestFnPlane k S,
        Orthonormal ℝ (fun i => toL2Section (f i)) ∧ ∀ i : Fin N, ‖toL2Section (f i) - e i‖ < ε
  | 0, _, _, _, _ => ⟨Fin.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩, fun i => i.elim0⟩
  | n + 1, e, he, ε, hε => by
    let δ : ℝ := min (1 / (8 * ((n : ℝ) + 1))) (ε / (8 * ((n : ℝ) + 1)))
    have hδ : 0 < δ := lt_min (div_pos one_pos (by positivity)) (div_pos hε (by positivity))
    have hδ1 : δ ≤ 1 / (8 * ((n : ℝ) + 1)) := min_le_left _ _
    have hδ2 : δ ≤ ε / (8 * ((n : ℝ) + 1)) := min_le_right _ _
    have hδ_le_quarter : δ ≤ 1 / 4 := hδ1.trans (by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [Nat.cast_nonneg (α := ℝ) n])
    have he_init : Orthonormal ℝ (fun i : Fin n => e i.castSucc) :=
      he.comp Fin.castSucc (Fin.castSucc_injective n)
    obtain ⟨f', hf'_orth, hf'_approx⟩ :=
      exists_orthonormal_testFnPlane_approx hS_open (fun i : Fin n => e i.castSucc) he_init hδ
    obtain ⟨h_last, _, hh_approx⟩ :=
      EndOperators.exists_testFnPlane_approx hS_open (e (Fin.last n)) hδ
    -- Orthogonalize h_last against f' 0, ..., f' (n-1)
    let coeff : Fin n → ℝ := fun j => ⟪toL2Section (f' j), toL2Section h_last⟫
    let r : TestFnPlane k S := testFnPlaneSub h_last (testFnPlaneFinSum coeff f')
    have hr_L2 : toL2Section r = toL2Section h_last - ∑ j : Fin n, coeff j • toL2Section (f' j) := by
      rw [toL2Section_sub, toL2Section_finSum]
    have hcoeff_bd : ∀ j : Fin n, |coeff j| < 3 * δ := fun j => by
      have horth_je : ⟪e j.castSucc, e (Fin.last n)⟫ = 0 :=
        he.2 (Fin.castSucc_ne_last j)
      have hde : coeff j = ⟪toL2Section (f' j) - e j.castSucc, toL2Section h_last - e (Fin.last n)⟫ +
          ⟪toL2Section (f' j) - e j.castSucc, e (Fin.last n)⟫ +
          ⟪e j.castSucc, toL2Section h_last - e (Fin.last n)⟫ := by
        dsimp only [coeff]
        simp only [inner_sub_left, inner_sub_right, horth_je]
        ring
      have h1 : |⟪toL2Section (f' j) - e j.castSucc, toL2Section h_last - e (Fin.last n)⟫| ≤
          ‖toL2Section (f' j) - e j.castSucc‖ * ‖toL2Section h_last - e (Fin.last n)‖ :=
        abs_real_inner_le_norm _ _
      have h2 : |⟪toL2Section (f' j) - e j.castSucc, e (Fin.last n)⟫| ≤
          ‖toL2Section (f' j) - e j.castSucc‖ * 1 := by
        simpa [he.1 (Fin.last n)] using abs_real_inner_le_norm (toL2Section (f' j) - e j.castSucc) (e (Fin.last n))
      have h3 : |⟪e j.castSucc, toL2Section h_last - e (Fin.last n)⟫| ≤
          1 * ‖toL2Section h_last - e (Fin.last n)‖ := by
        simpa [he.1 j.castSucc] using abs_real_inner_le_norm (e j.castSucc) (toL2Section h_last - e (Fin.last n))
      have hfj := hf'_approx j
      have hmul : ‖toL2Section (f' j) - e j.castSucc‖ * ‖toL2Section h_last - e (Fin.last n)‖ ≤ δ * δ :=
        mul_le_mul hfj.le hh_approx.le (norm_nonneg _) hδ.le
      rw [hde]
      have htri1 := abs_add_le
        (⟪toL2Section (f' j) - e j.castSucc, toL2Section h_last - e (Fin.last n)⟫ +
          ⟪toL2Section (f' j) - e j.castSucc, e (Fin.last n)⟫)
        ⟪e j.castSucc, toL2Section h_last - e (Fin.last n)⟫
      have htri2 := abs_add_le
        ⟪toL2Section (f' j) - e j.castSucc, toL2Section h_last - e (Fin.last n)⟫
        ⟪toL2Section (f' j) - e j.castSucc, e (Fin.last n)⟫
      nlinarith
    have hr_dist : ‖toL2Section r - e (Fin.last n)‖ < (3 * (n : ℝ) + 1) * δ := by
      have heq : toL2Section r - e (Fin.last n) =
          (toL2Section h_last - e (Fin.last n)) - ∑ j : Fin n, coeff j • toL2Section (f' j) := by
        rw [hr_L2]; abel
      rw [heq]
      have htri : ‖(toL2Section h_last - e (Fin.last n)) - ∑ j : Fin n, coeff j • toL2Section (f' j)‖ ≤
          ‖toL2Section h_last - e (Fin.last n)‖ + ‖∑ j : Fin n, coeff j • toL2Section (f' j)‖ :=
        norm_sub_le _ _
      have hsum_bd : ‖∑ j : Fin n, coeff j • toL2Section (f' j)‖ ≤ ∑ j : Fin n, |coeff j| := by
        refine (norm_sum_le _ _).trans ?_
        exact Finset.sum_le_sum fun j _ => by rw [norm_smul, Real.norm_eq_abs, hf'_orth.1 j, mul_one]
      have hsum_lt : ∑ j : Fin n, |coeff j| ≤ (n : ℝ) * (3 * δ) := by
        calc ∑ j : Fin n, |coeff j| ≤ ∑ _j : Fin n, (3 * δ) :=
              Finset.sum_le_sum fun j _ => (hcoeff_bd j).le
          _ = (n : ℝ) * (3 * δ) := by simp
      linarith
    have h4n_half : (3 * (n : ℝ) + 1) * δ ≤ 1 / 2 := by
      have h1 : 8 * ((n : ℝ) + 1) * δ ≤ 1 := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * ((n : ℝ) + 1))).mp hδ1; linarith
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have h4n_eps : 2 * ((3 * (n : ℝ) + 1) * δ) ≤ ε := by
      have h1 : 8 * ((n : ℝ) + 1) * δ ≤ ε := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * ((n : ℝ) + 1))).mp hδ2; linarith
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hr_norm_sub : |‖toL2Section r‖ - 1| ≤ ‖toL2Section r - e (Fin.last n)‖ := by
      rw [← he.1 (Fin.last n)]
      exact abs_norm_sub_norm_le (toL2Section r) (e (Fin.last n))
    have hr_norm_pos : 0 < ‖toL2Section r‖ := by
      have h1 := (abs_le.mp hr_norm_sub).1
      linarith
    have hr_orth : ∀ j : Fin n, ⟪toL2Section (f' j), toL2Section r⟫ = 0 := fun j => by
      rw [hr_L2, inner_sub_right, inner_sum, Finset.sum_eq_single j]
      · rw [real_inner_smul_right (x := toL2Section (f' j)) (y := toL2Section (f' j)) (r := coeff j),
          real_inner_self_eq_norm_sq, hf'_orth.1 j, one_pow, mul_one]
        exact sub_self _
      · intro i _ hij
        rw [real_inner_smul_right (x := toL2Section (f' j)) (y := toL2Section (f' i)) (r := coeff i),
          hf'_orth.2 (Ne.symm hij), mul_zero]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    let f_last : TestFnPlane k S := testFnPlaneSmul (‖toL2Section r‖⁻¹) r
    let f : Fin (n + 1) → TestFnPlane k S := Fin.snoc f' f_last
    have hf_last_L2 : toL2Section f_last = ‖toL2Section r‖⁻¹ • toL2Section r := toL2Section_smul _ _
    have hf_orth : Orthonormal ℝ (fun i => toL2Section (f i)) := by
      refine ⟨fun i => ?_, fun i j hij => ?_⟩
      · refine Fin.lastCases ?_ (fun i' => ?_) i
        · simp only [f, Fin.snoc_last, hf_last_L2, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hr_norm_pos), inv_mul_cancel₀ hr_norm_pos.ne']
        · simpa [f] using hf'_orth.1 i'
      · revert hij
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · refine Fin.lastCases (fun h => absurd rfl h) (fun j' _ => ?_) j
          simp only [f, Fin.snoc_last, Fin.snoc_castSucc, hf_last_L2]
          change ⟪‖toL2Section r‖⁻¹ • (toL2Section r : L2Plane k), (toL2Section (f' j') : L2Plane k)⟫ = 0
          rw [real_inner_smul_left, real_inner_comm (toL2Section (f' j') : L2Plane k) (toL2Section r : L2Plane k)]
          change ‖toL2Section r‖⁻¹ * ⟪toL2Section (f' j'), toL2Section r⟫ = 0
          rw [hr_orth j', mul_zero]
        · refine Fin.lastCases (fun _ => ?_) (fun j' hij' => ?_) j
          · simp only [f, Fin.snoc_last, Fin.snoc_castSucc, hf_last_L2]
            change ⟪(toL2Section (f' i') : L2Plane k), ‖toL2Section r‖⁻¹ • (toL2Section r : L2Plane k)⟫ = 0
            rw [real_inner_smul_right]
            change ‖toL2Section r‖⁻¹ * ⟪toL2Section (f' i'), toL2Section r⟫ = 0
            rw [hr_orth i', mul_zero]
          · have hne : i' ≠ j' := fun h => hij' (by simp [h])
            simpa [f] using hf'_orth.2 hne
    refine ⟨f, hf_orth, fun i => ?_⟩
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · simp only [f, Fin.snoc_last]
      have hdiff1 : ‖toL2Section f_last - toL2Section r‖ = |1 - ‖toL2Section r‖| := by
        have heq : toL2Section f_last - toL2Section r = (‖toL2Section r‖⁻¹ - 1) • toL2Section r := by
          rw [hf_last_L2]; module
        rw [heq, norm_smul, Real.norm_eq_abs]
        calc |‖toL2Section r‖⁻¹ - 1| * ‖toL2Section r‖
            = |‖toL2Section r‖⁻¹ - 1| * |‖toL2Section r‖| := by rw [abs_of_pos hr_norm_pos]
          _ = |(‖toL2Section r‖⁻¹ - 1) * ‖toL2Section r‖| := (abs_mul _ _).symm
          _ = |1 - ‖toL2Section r‖| := by congr 1; field_simp [hr_norm_pos.ne']
      have htri : ‖toL2Section f_last - e (Fin.last n)‖ ≤
          ‖toL2Section f_last - toL2Section r‖ + ‖toL2Section r - e (Fin.last n)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      rw [hdiff1, abs_sub_comm] at htri
      linarith
    · simp only [f, Fin.snoc_castSucc]
      have hδ_lt_eps : δ < ε := by
        have h1 : 8 * ((n : ℝ) + 1) * δ ≤ ε := by
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * ((n : ℝ) + 1))).mp hδ2; linarith
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      exact (hf'_approx i').trans hδ_lt_eps

/-- **Hilbert Gram–Schmidt for a linearly independent tuple**:
if `v : Fin N → H` is linearly independent, there is an orthonormal `N`-tuple `e : Fin N → H`
such that every `v i` lies in `span {e 0, ..., e (N-1)}`, i.e., `v i = ∑ r, ⟪e r, v i⟫ • e r`. -/
lemma exists_orthonormal_span_of_linIndep {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    ∀ {N : ℕ} (v : Fin N → H) (_hli : ∀ c : Fin N → ℝ, (∑ i : Fin N, c i • v i = 0) → c = 0),
      ∃ e : Fin N → H,
        Orthonormal ℝ e ∧
        (∀ r : Fin N, ∃ a : Fin N → ℝ, e r = ∑ j : Fin N, a j • v j) ∧
        (∀ i : Fin N, v i = ∑ r : Fin N, ⟪e r, v i⟫ • e r)
  | 0, _, _ => ⟨Fin.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩, fun i => i.elim0, fun i => i.elim0⟩
  | n + 1, v, hli => by
    have hli_init : ∀ c : Fin n → ℝ, (∑ i : Fin n, c i • v i.castSucc = 0) → c = 0 := by
      intro c hc
      let c' : Fin (n + 1) → ℝ := Fin.snoc c 0
      have hc' : ∑ i : Fin (n + 1), c' i • v i = 0 := by
        rw [Fin.sum_univ_castSucc]
        simp [c', hc]
      have h0 := hli c' hc'
      ext i
      have hi := congrFun h0 i.castSucc
      simpa [c'] using hi
    obtain ⟨e', he'_orth, he'_span, hv_init⟩ :=
      exists_orthonormal_span_of_linIndep (fun i : Fin n => v i.castSucc) hli_init
    let u : H := v (Fin.last n) - ∑ r : Fin n, ⟪e' r, v (Fin.last n)⟫ • e' r
    have hu_orth : ∀ r : Fin n, ⟪e' r, u⟫ = 0 := fun r => by
      dsimp only [u]
      rw [inner_sub_right, inner_sum, Finset.sum_eq_single r]
      · rw [real_inner_smul_right, real_inner_self_eq_norm_sq, he'_orth.1 r, one_pow, mul_one, sub_self]
      · intro s _ hsr; rw [real_inner_smul_right, he'_orth.2 (Ne.symm hsr), mul_zero]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    have hu_ne : u ≠ 0 := by
      intro hu0
      choose a ha using he'_span
      let c : Fin (n + 1) → ℝ :=
        Fin.snoc (fun j : Fin n => -(∑ r : Fin n, ⟪e' r, v (Fin.last n)⟫ * a r j)) 1
      have hcomb : ∑ i : Fin (n + 1), c i • v i = 0 := by
        rw [Fin.sum_univ_castSucc]
        simp only [c, Fin.snoc_castSucc, Fin.snoc_last, one_smul]
        have hproj : ∑ r : Fin n, ⟪e' r, v (Fin.last n)⟫ • e' r =
            ∑ j : Fin n, (∑ r : Fin n, ⟪e' r, v (Fin.last n)⟫ * a r j) • v j.castSucc := by
          calc ∑ r : Fin n, ⟪e' r, v (Fin.last n)⟫ • e' r
              = ∑ r : Fin n, ∑ j : Fin n, (⟪e' r, v (Fin.last n)⟫ * a r j) • v j.castSucc := by
                  refine Finset.sum_congr rfl fun r _ => ?_
                  rw [ha r, Finset.smul_sum]
                  exact Finset.sum_congr rfl fun j _ => by rw [smul_smul]
            _ = ∑ j : Fin n, ∑ r : Fin n, (⟪e' r, v (Fin.last n)⟫ * a r j) • v j.castSucc :=
                  Finset.sum_comm
            _ = ∑ j : Fin n, (∑ r : Fin n, ⟪e' r, v (Fin.last n)⟫ * a r j) • v j.castSucc :=
                  Finset.sum_congr rfl fun j _ => Finset.sum_smul.symm
        have hneg : ∑ j : Fin n, (-(∑ r : Fin n, ⟪e' r, v (Fin.last n)⟫ * a r j)) • v j.castSucc =
            -(∑ r : Fin n, ⟪e' r, v (Fin.last n)⟫ • e' r) := by
          rw [hproj, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun j _ => neg_smul _ _
        rw [hneg, neg_add_eq_sub]
        exact hu0
      have h0 := congrFun (hli c hcomb) (Fin.last n)
      simp [c] at h0
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
    let e_last : H := ‖u‖⁻¹ • u
    let e : Fin (n + 1) → H := Fin.snoc e' e_last
    have he_orth : Orthonormal ℝ e := by
      refine ⟨fun i => ?_, fun i j hij => ?_⟩
      · refine Fin.lastCases ?_ (fun i' => ?_) i
        · simp [e, e_last, norm_smul, inv_mul_cancel₀ hu_pos.ne']
        · simpa [e] using he'_orth.1 i'
      · revert hij
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · refine Fin.lastCases (fun h => absurd rfl h) (fun j' _ => ?_) j
          simp only [e, Fin.snoc_last, Fin.snoc_castSucc, e_last]
          rw [real_inner_smul_left, real_inner_comm (e' j') u, hu_orth j', mul_zero]
        · refine Fin.lastCases (fun _ => ?_) (fun j' hij' => ?_) j
          · simp only [e, Fin.snoc_last, Fin.snoc_castSucc, e_last]
            rw [real_inner_smul_right, hu_orth i', mul_zero]
          · have hne : i' ≠ j' := fun h => hij' (by simp [h])
            simpa [e] using he'_orth.2 hne
    refine ⟨e, he_orth, ?_, ?_⟩
    · intro r
      refine Fin.lastCases ?_ (fun r' => ?_) r
      · choose a ha using he'_span
        refine ⟨Fin.snoc (fun j : Fin n => -(‖u‖⁻¹ * ∑ s : Fin n, ⟪e' s, v (Fin.last n)⟫ * a s j)) (‖u‖⁻¹), ?_⟩
        rw [Fin.sum_univ_castSucc]
        simp only [e, Fin.snoc_last, Fin.snoc_castSucc, e_last]
        have hproj : ∑ s : Fin n, ⟪e' s, v (Fin.last n)⟫ • e' s =
            ∑ j : Fin n, (∑ s : Fin n, ⟪e' s, v (Fin.last n)⟫ * a s j) • v j.castSucc := by
          calc ∑ s : Fin n, ⟪e' s, v (Fin.last n)⟫ • e' s
              = ∑ s : Fin n, ∑ j : Fin n, (⟪e' s, v (Fin.last n)⟫ * a s j) • v j.castSucc :=
                  Finset.sum_congr rfl fun s _ => by rw [ha s, Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ => smul_smul _ _ _
            _ = ∑ j : Fin n, (∑ s : Fin n, ⟪e' s, v (Fin.last n)⟫ * a s j) • v j.castSucc := by
                  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => Finset.sum_smul.symm
        dsimp only [u]
        rw [smul_sub, hproj, Finset.smul_sum, sub_eq_add_neg, add_comm, ← Finset.sum_neg_distrib]
        congr 1; refine Finset.sum_congr rfl fun j _ => ?_
        rw [neg_smul, smul_smul]
      · obtain ⟨a, ha⟩ := he'_span r'
        refine ⟨Fin.snoc a 0, ?_⟩
        rw [Fin.sum_univ_castSucc]; simp [e, ha]
    · intro i
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · rw [Fin.sum_univ_castSucc]
        simp only [e, Fin.snoc_castSucc, Fin.snoc_last]
        have hlast : ⟪e_last, v (Fin.last n)⟫ • e_last = u := by
          have h1 : ⟪e_last, v (Fin.last n)⟫ = ‖u‖ := by
            have hv_eq : v (Fin.last n) = u + ∑ r : Fin n, ⟪e' r, v (Fin.last n)⟫ • e' r := by
              dsimp only [u]; abel
            rw [hv_eq, inner_add_right, inner_sum]
            have hsum0 : ∑ r : Fin n, ⟪e_last, ⟪e' r, v (Fin.last n)⟫ • e' r⟫ = 0 :=
              Finset.sum_eq_zero fun r _ => by
                rw [real_inner_smul_right, show ⟪e_last, e' r⟫ = 0 from by
                  dsimp only [e_last]; rw [real_inner_smul_left, real_inner_comm (e' r) u, hu_orth r, mul_zero], mul_zero]
            rw [hsum0, add_zero]
            dsimp only [e_last]
            rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
            field_simp [hu_pos.ne']
          rw [h1]
          dsimp only [e_last]
          rw [smul_smul, mul_inv_cancel₀ hu_pos.ne', one_smul]
        rw [hlast]
        dsimp only [u]; abel
      · rw [Fin.sum_univ_castSucc]
        simp only [e, Fin.snoc_castSucc, Fin.snoc_last]
        have h0 : ⟪e_last, v i'.castSucc⟫ = 0 := by
          rw [hv_init i', inner_sum]
          refine Finset.sum_eq_zero fun r _ => ?_
          rw [real_inner_smul_right, show ⟪e_last, e' r⟫ = 0 from by
            dsimp only [e_last]; rw [real_inner_smul_left, real_inner_comm (e' r) u, hu_orth r, mul_zero], mul_zero]
        rw [h0, zero_smul, add_zero]
        exact hv_init i'

/-- Area-profile upper bound on the `N`-th singular-value product `𝒫_N(T)`:
`0` if `∫_0^N profileExponent(s) ds = ∞`, else `g_l(0)^N exp(-∫_0^N profileExponent(s) ds)`. -/
def profileProdBound (k : ℕ) (E l : ℝ) (O : Set (SlabPoint k)) (N : ℕ) : ℝ :=
  let J := ∫⁻ s in Set.Ioo (0 : ℝ) (N : ℝ), profileExponent k E l O s
  if J = ⊤ then 0 else (gFunc E l 0) ^ N * Real.exp (-J.toReal)

lemma profileProdBound_nonneg {k : ℕ} {E l : ℝ} (hl : 0 < l) (hE : E < Real.pi ^ 2 / l ^ 2)
    (O : Set (SlabPoint k)) (N : ℕ) : 0 ≤ profileProdBound k E l O N := by
  unfold profileProdBound; dsimp only; split_ifs
  · exact le_rfl
  · exact mul_nonneg (pow_nonneg (FreeSlab.gFunc_pos hl hE le_rfl).le N) (Real.exp_pos _).le

/-- **Core differential-inequality Gram determinant bound on smooth orthonormal tuples**:
for any `N ≥ 1` and any orthonormal `f : Fin N → TestFnPlane k (sectionAt O 0)`,
`√(det Gram(T f)) ≤ profileProdBound k E l O N`. -/
lemma sqrt_det_gram_le_profileProdBound_smooth {k N : ℕ} (hk : 1 ≤ k) (hN : 1 ≤ N)
    {E l : ℝ} (hl : 0 < l) (hE : E < Real.pi ^ 2 / l ^ 2)
    {O : Set (SlabPoint k)} (hO : IsBoundedOpenSlab k l O)
    (f : Fin N → TestFnPlane k (sectionAt O 0))
    (hf : Orthonormal ℝ (fun i : Fin N => toL2Section (f i))) :
    Real.sqrt (Matrix.det (Matrix.of fun i j : Fin N =>
      ⟪transmissionOp k E l O (toL2Section (f i)), transmissionOp k E l O (toL2Section (f j))⟫)) ≤
      profileProdBound k E l O N := by
  set T := transmissionOp k E l O
  let Tf : Fin N → L2Section k (sectionAt O l) := fun i => T (toL2Section (f i))
  -- Case 1: T f is linearly dependent → Gram determinant = 0
  by_cases hli : ∀ c : Fin N → ℝ, (∑ i : Fin N, c i • Tf i = 0) → c = 0
  · -- Case 2: T f is linearly independent!
    let w : Fin N → SlabSol k E l O := fun i => (slabSolOfTestFn hl hE hO.1 (f i)).1
    have hw_tr0 : ∀ i : Fin N, solTraceAt hl (w i) le_rfl hl.le = (toL2Section (f i) : L2Plane k) := fun i => by
      rw [solTraceAt_zero hl (w i)]
      apply Lp.ext
      filter_upwards [MemLp.coeFn_toLp (eta_slice_memLp 0 (w i)),
        EndOperators.toL2Section_coeFn (f i)] with y h1 h2
      rw [h1, h2]
      exact (slabSolOfTestFn hl hE hO.1 (f i)).2 y
    let B : ℝ → Matrix (Fin N) (Fin N) ℝ := fun t =>
      Matrix.of fun i j => gramInnerFn hl (w i) (w j) t
    let Q : ℝ → Matrix (Fin N) (Fin N) ℝ := fun t =>
      Matrix.of fun i j => remEnergy E l t (w i) (w j)
    -- Step A: B(t) is Hermitian and strictly positive definite for every t ∈ [0, l)!
    have hB_eq_gram : ∀ t (ht0 : 0 ≤ t) (htl : t ≤ l),
        B t = gramMat (fun i => solTraceAt hl (w i) ht0 htl) := fun t ht0 htl => by
      ext i j; exact gramInnerFn_eq hl (w i) (w j) ht0 htl
    have hB_herm : ∀ t ∈ Set.Ico (0 : ℝ) l, (B t).IsHermitian := fun t ht => by
      rw [hB_eq_gram t ht.1 ht.2.le]; exact gramMat_isHermitian _
    have hB_pd : ∀ t ∈ Set.Ico (0 : ℝ) l,
        ∀ c : Fin N → ℝ, c ≠ 0 → 0 < ∑ i : Fin N, ∑ j : Fin N, c i * B t i j * c j := by
      intro t ht c hc
      rw [hB_eq_gram t ht.1 ht.2.le, quadForm_gramMat]
      refine sq_pos_of_ne_zero (norm_ne_zero_iff.mpr ?_)
      intro htr0
      have htr_comb : solTraceAt hl (slabSolLinearComb c w) ht.1 ht.2.le = 0 := by
        rw [solTraceAt_linearComb]; exact htr0
      rcases ht.1.eq_or_lt with rfl | ht_pos
      · have h0 : ∑ i : Fin N, c i • toL2Section (f i) = 0 := by
          apply Subtype.ext; simp only [Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero]
          simpa [hw_tr0] using htr0
        apply hc; ext i
        have hi := congrArg (fun x => ⟪toL2Section (f i), x⟫) h0
        rw [inner_zero_right, inner_sum, Finset.sum_eq_single i] at hi
        · change ⟪(toL2Section (f i) : L2Plane k), c i • (toL2Section (f i) : L2Plane k)⟫ = 0 at hi
          rw [real_inner_smul_right] at hi
          change c i * ⟪toL2Section (f i), toL2Section (f i)⟫ = 0 at hi
          rw [real_inner_self_eq_norm_sq, hf.1 i, one_pow, mul_one] at hi
          exact hi
        · intro j _ hji
          change ⟪(toL2Section (f i) : L2Plane k), c j • (toL2Section (f j) : L2Plane k)⟫ = 0
          rw [real_inner_smul_right]
          change c j * ⟪toL2Section (f i), toL2Section (f j)⟫ = 0
          rw [hf.2 (Ne.symm hji), mul_zero]
        · intro hi'; exact absurd (Finset.mem_univ i) hi'
      · -- For t ∈ (0, l), IMS uniqueness gives solTraceAt s w_c = 0 for all s ∈ [t, l]!
        have hzero_above : ∀ s (hs : s ∈ Set.Icc t l),
            solTraceAt hl (slabSolLinearComb c w) (ht_pos.le.trans hs.1) hs.2 = 0 :=
          fun s hs => solTraceAt_eq_zero_above hl hE (slabSolLinearComb c w) ⟨ht_pos, ht.2⟩ htr_comb hs.1 hs.2
        -- By boundary_trace_tendsto_transmissionOp, ⟪toL2Section g, ∑ c_i T(f_i)⟫ = 0 for every g ∈ C_c^∞(S_l)!
        have horth_g : ∀ g : TestFnPlane k (sectionAt O l), ⟪toL2Section g, ∑ i : Fin N, c i • Tf i⟫ = 0 := by
          intro g
          have hlim_i : ∀ i : Fin N,
              Tendsto (fun ε : ℝ => (1 / ε) * ⟪(toL2Section g : L2Plane k),
                  if h : 0 ≤ l - ε ∧ l - ε ≤ l then solTraceAt hl (w i) h.1 h.2 else 0⟫)
                (𝓝[>] 0) (𝓝 ⟪toL2Section g, Tf i⟫) := fun i =>
            boundary_trace_tendsto_transmissionOp hk hl hE hO (f i) (w i) (slabSolOfTestFn hl hE hO.1 (f i)).2 g
          have hlim_sum := tendsto_finset_sum_v Finset.univ fun i _ => (hlim_i i).const_mul (c i)
          have hev0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
              (∑ i : Fin N, c i * ((1 / ε) * ⟪(toL2Section g : L2Plane k),
                  if h : 0 ≤ l - ε ∧ l - ε ≤ l then solTraceAt hl (w i) h.1 h.2 else 0⟫)) = 0 := by
            have hmem : Set.Ioo (0 : ℝ) (l - t) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (sub_pos.mpr ht.2)
            filter_upwards [hmem] with ε hε
            have hεl : 0 ≤ l - ε ∧ l - ε ≤ l := ⟨by linarith [ht_pos, hε.2], by linarith [hε.1]⟩
            have hcomb_eq : ∑ i : Fin N, c i * ((1 / ε) * ⟪(toL2Section g : L2Plane k),
                if h : 0 ≤ l - ε ∧ l - ε ≤ l then solTraceAt hl (w i) h.1 h.2 else 0⟫) =
                (1 / ε) * ⟪(toL2Section g : L2Plane k),
                  solTraceAt hl (slabSolLinearComb c w) hεl.1 hεl.2⟫ := by
              rw [solTraceAt_linearComb, inner_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [dif_pos hεl, real_inner_smul_right]; ring
            rw [hcomb_eq, hzero_above (l - ε) ⟨by linarith [hε.2], by linarith [hε.1]⟩, inner_zero_right, mul_zero]
          have hzero_lim : ∑ i : Fin N, c i * ⟪toL2Section g, Tf i⟫ = 0 :=
            tendsto_nhds_unique hlim_sum (tendsto_const_nhds.congr' (hev0.mono fun _ h => h.symm))
          rw [inner_sum]
          have hrew_sum : ∑ i : Fin N, ⟪toL2Section g, c i • Tf i⟫ = ∑ i : Fin N, c i * ⟪toL2Section g, Tf i⟫ :=
            Finset.sum_congr rfl fun i _ => by
              change ⟪(toL2Section g : L2Plane k), c i • (Tf i : L2Plane k)⟫ = _
              rw [real_inner_smul_right]; rfl
          rw [hrew_sum]; exact hzero_lim
        -- Density of C_c^∞(S_l) in L²(S_l) forces ∑ c_i T(f_i) = 0, contradicting hli!
        have hSl_open : IsOpen (sectionAt O l) := (EndOperators.sectionAt_isOpen_and_finite hO ⟨hl.le, le_rfl⟩).1
        have hTf0 : ∑ i : Fin N, c i • Tf i = 0 := by
          set z : L2Section k (sectionAt O l) := ∑ i : Fin N, c i • Tf i
          by_contra hz
          have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
          obtain ⟨g, _, hg⟩ := EndOperators.exists_testFnPlane_approx hSl_open z hz_pos
          have h1 : ‖z‖ ^ 2 = ⟪z - toL2Section g, z⟫ := by
            rw [inner_sub_left, horth_g g, sub_zero, real_inner_self_eq_norm_sq]
          have h2 : ‖z‖ ^ 2 ≤ ‖z - toL2Section g‖ * ‖z‖ := by
            rw [h1]; exact (le_abs_self _).trans (abs_real_inner_le_norm _ _)
          rw [norm_sub_rev] at h2
          nlinarith
        exact hc (hli c hTf0)
    have hB_det_pos : ∀ t ∈ Set.Ico (0 : ℝ) l, 0 < Matrix.det (B t) := fun t ht =>
      (isHermitian_eigenvalues_pos_of_pd (hB_herm t ht) (hB_pd t ht)).2
    have hB0 : B 0 = 1 := by
      rw [hB_eq_gram 0 le_rfl hl.le]
      ext i j
      simp only [gramMat, Matrix.of_apply, Matrix.one_apply, hw_tr0 i, hw_tr0 j]
      change ⟪toL2Section (f i), toL2Section (f j)⟫ = _
      by_cases hij : i = j
      · subst hij; rw [if_pos rfl, real_inner_self_eq_norm_sq, hf.1 i, one_pow]
      · rw [if_neg hij, hf.2 hij]
    -- Step B: Differential inequality at every t ∈ (0, l)!
    let F : ℝ → ℝ := fun t => (1 / 2 : ℝ) * Real.log (Matrix.det (B t)) + (N : ℝ) * Real.log (gFunc E (l - t) 0)
    have hF_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) l,
        HasDerivAt F (-Matrix.trace ((B t)⁻¹ * Q t) + (N : ℝ) * dFunc E (l - t) 0) t := by
      intro t ht
      have hB_d : ∀ i j : Fin N, HasDerivAt (fun s => B s i j) (-2 * Q t i j) t := fun i j =>
        hasDerivAt_gramInnerFn hl (w i) (w j) ht
      have h1 := hasDerivAt_half_log_det (B' := (-2 : ℝ) • Q t) (hB_det_pos t ⟨ht.1.le, ht.2⟩) hB_d
      have htr_eq : (1 / 2 : ℝ) * Matrix.trace ((B t)⁻¹ * ((-2 : ℝ) • Q t)) = -Matrix.trace ((B t)⁻¹ * Q t) := by
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]; ring
      rw [htr_eq] at h1
      have ha : 0 < l - t := sub_pos.mpr ht.2
      have hEa : E < Real.pi ^ 2 / (l - t) ^ 2 := by
        have h' : Real.pi ^ 2 / l ^ 2 ≤ Real.pi ^ 2 / (l - t) ^ 2 :=
          div_le_div_of_nonneg_left (sq_nonneg Real.pi) (sq_pos_of_pos ha) (by nlinarith [ht.1, ht.2])
        linarith
      have hlog_g := (FreeSlab.hasDerivAt_log_gFunc (r := 0) ha hEa).comp t
        (by simpa using (hasDerivAt_id t).const_sub l)
      have h2 : HasDerivAt (fun s => (N : ℝ) * Real.log (gFunc E (l - s) 0))
          ((N : ℝ) * dFunc E (l - t) 0) t := by
        convert hlog_g.const_mul (N : ℝ) using 1
        · ext s; rfl
        · ring
      exact h1.add h2
    have hslice_ineq : ∀ t ∈ Set.Ioo (0 : ℝ) l,
        0 < sectionArea O t ∧
        0 ≤ Matrix.trace ((B t)⁻¹ * Q t) - (N : ℝ) * dFunc E (l - t) 0 ∧
        ∫⁻ s in Set.Ioo (0 : ℝ) (N : ℝ), hFuncExt E (l - t) (radiusProfile k O s t) ≤
          ENNReal.ofReal (Matrix.trace ((B t)⁻¹ * Q t) - (N : ℝ) * dFunc E (l - t) 0) := by
      intro t ht
      obtain ⟨C, _, _, hC_orth, hC_tr⟩ := exists_orthonormalizing_matrix (hB_herm t ⟨ht.1.le, ht.2⟩)
        (hB_pd t ⟨ht.1.le, ht.2⟩)
      let wTilde : Fin N → SlabSol k E l O := fun m => slabSolLinearComb (fun i => C m i) w
      have hwTilde_orth : Orthonormal ℝ (fun m : Fin N => solTraceAt hl (wTilde m) ht.1.le ht.2.le) := by
        have hinner_mn : ∀ m n : Fin N,
            ⟪solTraceAt hl (wTilde m) ht.1.le ht.2.le, solTraceAt hl (wTilde n) ht.1.le ht.2.le⟫ =
              if m = n then 1 else 0 := fun m n => by
          rw [solTraceAt_linearComb, solTraceAt_linearComb, sum_inner]
          have h1 : ∑ i : Fin N, ⟪C m i • solTraceAt hl (w i) ht.1.le ht.2.le,
              ∑ j : Fin N, C n j • solTraceAt hl (w j) ht.1.le ht.2.le⟫ =
              ∑ i : Fin N, ∑ j : Fin N, C m i * B t i j * C n j := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [inner_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [real_inner_smul_left, real_inner_smul_right, hB_eq_gram t ht.1.le ht.2.le]
            simp [gramMat]; ring
          rw [h1, hC_orth m n]
        refine ⟨fun m => ?_, fun m n hmn => by dsimp only; rw [hinner_mn m n, if_neg hmn]⟩
        have h1 := hinner_mn m m
        rw [if_pos rfl, real_inner_self_eq_norm_sq] at h1
        nlinarith [norm_nonneg (solTraceAt hl (wTilde m) ht.1.le ht.2.le)]
      obtain ⟨hAt_pos, hBLY⟩ := sum_remEnergy_ge_profile_slice hk hN hl hE hO ht wTilde hwTilde_orth
      -- Identify ∑ m, remEnergy (wTilde m) (wTilde m) = Matrix.trace ((B t)⁻¹ * Q t)!
      have hrem_sum : ∑ m : Fin N, remEnergy E l t (wTilde m) (wTilde m) = Matrix.trace ((B t)⁻¹ * Q t) := by
        rw [← hC_tr (Q t)]
        refine Finset.sum_congr rfl fun m _ => ?_
        -- Expand bilinear remEnergy on slabSolLinearComb!
        unfold remEnergy
        have hae : (fun p : SlabPoint k =>
            (solPdT (wTilde m) : SlabPoint k → ℝ) p * (solPdT (wTilde m) : SlabPoint k → ℝ) p +
            (∑ r : Fin k, (solPdY r (wTilde m) : SlabPoint k → ℝ) p * (solPdY r (wTilde m) : SlabPoint k → ℝ) p) -
            E * ((solVal (wTilde m) : SlabPoint k → ℝ) p * (solVal (wTilde m) : SlabPoint k → ℝ) p)) =ᵐ[volume]
            fun p => ∑ i : Fin N, ∑ j : Fin N, C m i * C m j *
              ((solPdT (w i) : SlabPoint k → ℝ) p * (solPdT (w j) : SlabPoint k → ℝ) p +
              (∑ r : Fin k, (solPdY r (w i) : SlabPoint k → ℝ) p * (solPdY r (w j) : SlabPoint k → ℝ) p) -
              E * ((solVal (w i) : SlabPoint k → ℝ) p * (solVal (w j) : SlabPoint k → ℝ) p)) := by
          have hpdT_ae : (solPdT (wTilde m) : SlabPoint k → ℝ) =ᵐ[volume]
              fun p => ∑ i : Fin N, C m i * (solPdT (w i) : SlabPoint k → ℝ) p := by
            rw [solPdT_linearComb]
            have hsum_ae : ∀ s : Finset (Fin N),
                ((∑ i ∈ s, C m i • solPdT (w i) : EndComparison.L2Slab k) : SlabPoint k → ℝ) =ᵐ[volume]
                  fun p => ∑ i ∈ s, C m i * (solPdT (w i) : SlabPoint k → ℝ) p := by
              intro s; induction s using Finset.induction_on with
              | empty => exact (Lp.coeFn_zero ℝ 2 (volume : Measure (SlabPoint k))).mono fun _ hp => hp
              | @insert a s ha ih =>
                rw [Finset.sum_insert ha]
                filter_upwards [Lp.coeFn_add (C m a • solPdT (w a)) (∑ i ∈ s, C m i • solPdT (w i)),
                  Lp.coeFn_smul (C m a) (solPdT (w a)), ih] with p h1 h2 h3
                rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3, Finset.sum_insert ha]
            exact hsum_ae Finset.univ
          have hval_ae : (solVal (wTilde m) : SlabPoint k → ℝ) =ᵐ[volume]
              fun p => ∑ i : Fin N, C m i * (solVal (w i) : SlabPoint k → ℝ) p := by
            rw [solVal_linearComb]
            have hsum_ae : ∀ s : Finset (Fin N),
                ((∑ i ∈ s, C m i • solVal (w i) : EndComparison.L2Slab k) : SlabPoint k → ℝ) =ᵐ[volume]
                  fun p => ∑ i ∈ s, C m i * (solVal (w i) : SlabPoint k → ℝ) p := by
              intro s; induction s using Finset.induction_on with
              | empty => exact (Lp.coeFn_zero ℝ 2 (volume : Measure (SlabPoint k))).mono fun _ hp => hp
              | @insert a s ha ih =>
                rw [Finset.sum_insert ha]
                filter_upwards [Lp.coeFn_add (C m a • solVal (w a)) (∑ i ∈ s, C m i • solVal (w i)),
                  Lp.coeFn_smul (C m a) (solVal (w a)), ih] with p h1 h2 h3
                rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3, Finset.sum_insert ha]
            exact hsum_ae Finset.univ
          have hpdY_ae : ∀ᵐ p ∂volume, ∀ r : Fin k,
              (solPdY r (wTilde m) : SlabPoint k → ℝ) p = ∑ i : Fin N, C m i * (solPdY r (w i) : SlabPoint k → ℝ) p := by
            rw [ae_all_iff]; intro r; rw [solPdY_linearComb]
            have hsum_ae : ∀ s : Finset (Fin N),
                ((∑ i ∈ s, C m i • solPdY r (w i) : EndComparison.L2Slab k) : SlabPoint k → ℝ) =ᵐ[volume]
                  fun p => ∑ i ∈ s, C m i * (solPdY r (w i) : SlabPoint k → ℝ) p := by
              intro s; induction s using Finset.induction_on with
              | empty => exact (Lp.coeFn_zero ℝ 2 (volume : Measure (SlabPoint k))).mono fun _ hp => hp
              | @insert a s ha ih =>
                rw [Finset.sum_insert ha]
                filter_upwards [Lp.coeFn_add (C m a • solPdY r (w a)) (∑ i ∈ s, C m i • solPdY r (w i)),
                  Lp.coeFn_smul (C m a) (solPdY r (w a)), ih] with p h1 h2 h3
                rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3, Finset.sum_insert ha]
            exact hsum_ae Finset.univ
          filter_upwards [hpdT_ae, hval_ae, hpdY_ae] with p hT hV hY
          rw [hT, hV]; simp_rw [hY]
          have hA1 : (∑ i : Fin N, C m i * (solPdT (w i) : SlabPoint k → ℝ) p) *
              (∑ j : Fin N, C m j * (solPdT (w j) : SlabPoint k → ℝ) p) =
              ∑ i : Fin N, ∑ j : Fin N, C m i * C m j * ((solPdT (w i) : SlabPoint k → ℝ) p * (solPdT (w j) : SlabPoint k → ℝ) p) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
          have hA2 : ∑ r : Fin k, (∑ i : Fin N, C m i * (solPdY r (w i) : SlabPoint k → ℝ) p) *
              (∑ j : Fin N, C m j * (solPdY r (w j) : SlabPoint k → ℝ) p) =
              ∑ i : Fin N, ∑ j : Fin N, C m i * C m j *
                (∑ r : Fin k, (solPdY r (w i) : SlabPoint k → ℝ) p * (solPdY r (w j) : SlabPoint k → ℝ) p) := by
            have h1 : ∀ r : Fin k, (∑ i : Fin N, C m i * (solPdY r (w i) : SlabPoint k → ℝ) p) *
                (∑ j : Fin N, C m j * (solPdY r (w j) : SlabPoint k → ℝ) p) =
                ∑ i : Fin N, ∑ j : Fin N, C m i * C m j *
                  ((solPdY r (w i) : SlabPoint k → ℝ) p * (solPdY r (w j) : SlabPoint k → ℝ) p) := fun r => by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
            simp_rw [h1]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
          have hA3 : E * ((∑ i : Fin N, C m i * (solVal (w i) : SlabPoint k → ℝ) p) *
              (∑ j : Fin N, C m j * (solVal (w j) : SlabPoint k → ℝ) p)) =
              ∑ i : Fin N, ∑ j : Fin N, C m i * C m j *
                (E * ((solVal (w i) : SlabPoint k → ℝ) p * (solVal (w j) : SlabPoint k → ℝ) p)) := by
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring
          rw [hA1, hA2, hA3]
          simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        rw [setIntegral_congr_ae (measurableSet_Ioo.prod MeasurableSet.univ) (hae.mono fun p hp _ => hp)]
        rw [integral_finset_sum_v Finset.univ fun i _ =>
          integrable_finset_sum_v Finset.univ fun j _ => ((integrable_remEnergy_density (w i) (w j)).const_mul _).integrableOn]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finset_sum_v Finset.univ fun j _ => ((integrable_remEnergy_density (w i) (w j)).const_mul _).integrableOn]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_const_mul]; simp [Q, remEnergy]; ring
      rw [hrem_sum] at hBLY
      -- Convert ∫⁻_0^N hFuncExt to ENNReal.ofReal (∫_0^N hFunc) since A(t) > 0!
      have ha : 0 < l - t := sub_pos.mpr ht.2
      have hEa : E < Real.pi ^ 2 / (l - t) ^ 2 := by
        have h' : Real.pi ^ 2 / l ^ 2 ≤ Real.pi ^ 2 / (l - t) ^ 2 :=
          div_le_div_of_nonneg_left (sq_nonneg Real.pi) (sq_pos_of_pos ha) (by nlinarith [ht.1, ht.2])
        linarith
      have hLk : 0 < weylBallConst k := weylBallConst_pos hk
      have hH_nn : 0 ≤ ∫ s in Set.Ioo (0 : ℝ) (N : ℝ),
          hFunc E (l - t) ((s / (weylBallConst k * sectionArea O t)) ^ (1 / (k : ℝ))) :=
        setIntegral_nonneg measurableSet_Ioo fun s (hs : s ∈ Set.Ioo (0 : ℝ) (N : ℝ)) =>
          FreeSlab.hFunc_nonneg ha hEa (Real.rpow_nonneg (div_nonneg hs.1.le (mul_pos hLk hAt_pos).le) _)
      refine ⟨hAt_pos, by linarith, ?_⟩
      have hInt_s : IntegrableOn (fun s : ℝ =>
          hFunc E (l - t) ((s / (weylBallConst k * sectionArea O t)) ^ (1 / (k : ℝ)))) (Set.Ioo 0 (N : ℝ)) := by
        have hcont : ContinuousOn (fun s : ℝ =>
            hFunc E (l - t) ((s / (weylBallConst k * sectionArea O t)) ^ (1 / (k : ℝ)))) (Set.Icc 0 (N : ℝ)) :=
          (((FreeSlab.continuousOn_dFunc ha hEa).comp
            ((continuousOn_id.div_const _).rpow_const fun _ _ => Or.inr (by positivity))
            fun s (hs : s ∈ Set.Icc (0 : ℝ) (N : ℝ)) =>
              Real.rpow_nonneg (div_nonneg hs.1 (mul_pos hLk hAt_pos).le) _).sub continuousOn_const)
        exact hcont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
      have hlin_eq : ∫⁻ s in Set.Ioo (0 : ℝ) (N : ℝ), hFuncExt E (l - t) (radiusProfile k O s t) =
          ENNReal.ofReal (∫ s in Set.Ioo (0 : ℝ) (N : ℝ),
            hFunc E (l - t) ((s / (weylBallConst k * sectionArea O t)) ^ (1 / (k : ℝ)))) := by
        rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hInt_s
          (ae_restrict_of_forall_mem measurableSet_Ioo fun s (hs : s ∈ Set.Ioo (0 : ℝ) (N : ℝ)) =>
            FreeSlab.hFunc_nonneg ha hEa (Real.rpow_nonneg (div_nonneg hs.1.le (mul_pos hLk hAt_pos).le) _))]
        refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo fun s (hs : s ∈ Set.Ioo (0 : ℝ) (N : ℝ)) => ?_
        unfold hFuncExt radiusProfile
        have hnn : 0 ≤ (s / (weylBallConst k * sectionArea O t)) ^ (1 / (k : ℝ)) :=
          Real.rpow_nonneg (div_nonneg hs.1.le (mul_pos hLk hAt_pos).le) _
        rw [if_neg hAt_pos.ne', if_neg ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hnn]
      rw [hlin_eq]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    -- Step C: Integrate on [0, l - ε] for any 0 < ε < l using FTC + Tonelli!
    let J_eps : ℝ → ℝ≥0∞ := fun ε =>
      ∫⁻ s in Set.Ioo (0 : ℝ) (N : ℝ), ∫⁻ t in Set.Ioo (0 : ℝ) (l - ε),
        hFuncExt E (l - t) (radiusProfile k O s t)
    have hdet_eps : ∀ ε : ℝ, 0 < ε → ε < l →
        J_eps ε < ⊤ ∧
        Real.sqrt (Matrix.det (B (l - ε))) / ε ^ N ≤
          (gFunc E l 0 / (ε * gFunc E ε 0)) ^ N * Real.exp (-(J_eps ε).toReal) := by
      intro ε hε0 hεl
      have hB_cont : ∀ i j : Fin N, ContinuousOn (fun t => B t i j) (Set.Icc 0 (l - ε)) := fun i j =>
        (continuousOn_gramInnerFn hl (w i) (w j)).mono (Set.Icc_subset_Icc_right (by linarith))
      obtain ⟨hdet_cont, hinv_cont⟩ := continuousOn_det_and_inv hB_cont
        fun t ht => (hB_det_pos t ⟨ht.1, by linarith [ht.2]⟩).ne'
      have hF_cont : ContinuousOn F (Set.Icc 0 (l - ε)) := by
        have h1 : ContinuousOn (fun t => (1 / 2 : ℝ) * Real.log (Matrix.det (B t))) (Set.Icc 0 (l - ε)) :=
          continuousOn_const.mul (hdet_cont.log fun t ht => (hB_det_pos t ⟨ht.1, by linarith [ht.2]⟩).ne')
        have h2 : ContinuousOn (fun t => (N : ℝ) * Real.log (gFunc E (l - t) 0)) (Set.Icc 0 (l - ε)) := by
          intro t ht
          have ha : 0 < l - t := by linarith [ht.2]
          have hEa : E < Real.pi ^ 2 / (l - t) ^ 2 := by
            have h' : Real.pi ^ 2 / l ^ 2 ≤ Real.pi ^ 2 / (l - t) ^ 2 :=
              div_le_div_of_nonneg_left (sq_nonneg Real.pi) (sq_pos_of_pos ha) (by nlinarith [ht.1, ht.2])
            linarith
          have hd := ((FreeSlab.hasDerivAt_log_gFunc (r := 0) ha hEa).comp t
            (by simpa using (hasDerivAt_id t).const_sub l)).const_mul (N : ℝ)
          exact hd.continuousAt.continuousWithinAt
        exact h1.add h2
      have hF'_cont : ContinuousOn (fun t => -Matrix.trace ((B t)⁻¹ * Q t) + (N : ℝ) * dFunc E (l - t) 0)
          (Set.Icc 0 (l - ε)) := by
        have htr_cont : ContinuousOn (fun t => Matrix.trace ((B t)⁻¹ * Q t)) (Set.Icc 0 (l - ε)) := by
          have hrew : (fun t => Matrix.trace ((B t)⁻¹ * Q t)) =
              fun t => ∑ i : Fin N, ∑ j : Fin N, (B t)⁻¹ i j * Q t j i := by
            ext t; simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
          rw [hrew]
          exact continuousOn_finset_sum_v Finset.univ fun i _ =>
            continuousOn_finset_sum_v Finset.univ fun j _ =>
              (hinv_cont i j).mul (continuous_remEnergy (w j) (w i)).continuousOn
        have hd_cont : ContinuousOn (fun t => dFunc E (l - t) 0) (Set.Icc 0 (l - ε)) :=
          (continuousOn_dFunc_zero hε0 hE).comp (continuousOn_const.sub continuousOn_id)
            fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
        exact htr_cont.neg.add (continuousOn_const.mul hd_cont)
      have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (a := 0) (b := l - ε)
        (by linarith) hF_cont (fun t ht => hF_deriv t ⟨ht.1, by linarith [ht.2]⟩)
        (hF'_cont.intervalIntegrable_of_Icc (by linarith))
      have hInt_neg : ∫ t in Set.Ioo (0 : ℝ) (l - ε),
          (Matrix.trace ((B t)⁻¹ * Q t) - (N : ℝ) * dFunc E (l - t) 0) = F 0 - F (l - ε) := by
        rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)]
        have hneg : (fun t => Matrix.trace ((B t)⁻¹ * Q t) - (N : ℝ) * dFunc E (l - t) 0) =
            fun t => -(-Matrix.trace ((B t)⁻¹ * Q t) + (N : ℝ) * dFunc E (l - t) 0) := by ext t; ring
        rw [hneg, intervalIntegral.integral_neg, hFTC]; ring
      have hInt_neg_int : IntegrableOn (fun t => Matrix.trace ((B t)⁻¹ * Q t) - (N : ℝ) * dFunc E (l - t) 0)
          (Set.Ioo 0 (l - ε)) := by
        have hneg_cont : ContinuousOn (fun t => Matrix.trace ((B t)⁻¹ * Q t) - (N : ℝ) * dFunc E (l - t) 0)
            (Set.Icc 0 (l - ε)) := by
          convert hF'_cont.neg using 1; ext t; dsimp; ring
        exact hneg_cont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
      have hJ_le : J_eps ε ≤ ENNReal.ofReal (F 0 - F (l - ε)) := by
        dsimp only [J_eps]
        rw [MeasureTheory.lintegral_lintegral_swap (measurable_profileIntegrand hO.1).aemeasurable]
        calc ∫⁻ t in Set.Ioo (0 : ℝ) (l - ε), ∫⁻ s in Set.Ioo (0 : ℝ) (N : ℝ),
              hFuncExt E (l - t) (radiusProfile k O s t)
            ≤ ∫⁻ t in Set.Ioo (0 : ℝ) (l - ε),
                ENNReal.ofReal (Matrix.trace ((B t)⁻¹ * Q t) - (N : ℝ) * dFunc E (l - t) 0) :=
              MeasureTheory.lintegral_mono_ae
                (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => (hslice_ineq t ⟨ht.1, by linarith [ht.2]⟩).2.2)
          _ = ENNReal.ofReal (∫ t in Set.Ioo (0 : ℝ) (l - ε),
                (Matrix.trace ((B t)⁻¹ * Q t) - (N : ℝ) * dFunc E (l - t) 0)) :=
              (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hInt_neg_int
                (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht =>
                  (hslice_ineq t ⟨ht.1, by linarith [ht.2]⟩).2.1)).symm
          _ = ENNReal.ofReal (F 0 - F (l - ε)) := by rw [hInt_neg]
      have hJ_lt : J_eps ε < ⊤ := lt_of_le_of_lt hJ_le ENNReal.ofReal_lt_top
      refine ⟨hJ_lt, ?_⟩
      have hF_diff_nn : 0 ≤ F 0 - F (l - ε) := by
        rw [← hInt_neg]
        exact setIntegral_nonneg measurableSet_Ioo fun t ht =>
          (hslice_ineq t ⟨ht.1, by linarith [ht.2]⟩).2.1
      have hJ_real : (J_eps ε).toReal ≤ F 0 - F (l - ε) := by
        have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hJ_le
        rwa [ENNReal.toReal_ofReal hF_diff_nn] at h1
      have hF0 : F 0 = (N : ℝ) * Real.log (gFunc E l 0) := by
        dsimp [F]; rw [hB0, Matrix.det_one, Real.log_one, mul_zero, zero_add, sub_zero]
      have hFl_eps : F (l - ε) =
          (1 / 2 : ℝ) * Real.log (Matrix.det (B (l - ε))) + (N : ℝ) * Real.log (gFunc E ε 0) := by
        dsimp [F]; rw [sub_sub_cancel]
      have hlog_le : (1 / 2 : ℝ) * Real.log (Matrix.det (B (l - ε))) ≤
          (N : ℝ) * Real.log (gFunc E l 0) - (N : ℝ) * Real.log (gFunc E ε 0) - (J_eps ε).toReal := by
        linarith
      have hdet_pos_eps : 0 < Matrix.det (B (l - ε)) := hB_det_pos (l - ε) ⟨by linarith, by linarith⟩
      have hg0_pos : 0 < gFunc E l 0 := FreeSlab.gFunc_pos hl hE le_rfl
      have hE_eps : E < Real.pi ^ 2 / ε ^ 2 := by
        have h' : Real.pi ^ 2 / l ^ 2 ≤ Real.pi ^ 2 / ε ^ 2 :=
          div_le_div_of_nonneg_left (sq_nonneg Real.pi) (sq_pos_of_pos hε0) (by nlinarith)
        linarith
      have hgeps_pos : 0 < gFunc E ε 0 := FreeSlab.gFunc_pos hε0 hE_eps le_rfl
      have hexp_le := Real.exp_le_exp.mpr hlog_le
      have hexp_L : Real.exp ((1 / 2 : ℝ) * Real.log (Matrix.det (B (l - ε)))) =
          Real.sqrt (Matrix.det (B (l - ε))) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hdet_pos_eps, mul_comm]
      have hexp_R : Real.exp ((N : ℝ) * Real.log (gFunc E l 0) - (N : ℝ) * Real.log (gFunc E ε 0) - (J_eps ε).toReal) =
          (gFunc E l 0 / gFunc E ε 0) ^ N * Real.exp (-(J_eps ε).toReal) := by
        rw [sub_eq_add_neg, Real.exp_add, sub_eq_add_neg, Real.exp_add, Real.exp_neg,
          mul_comm (N : ℝ) (Real.log (gFunc E l 0)), ← Real.rpow_def_of_pos hg0_pos, Real.rpow_natCast,
          mul_comm (N : ℝ) (Real.log (gFunc E ε 0)), ← Real.rpow_def_of_pos hgeps_pos, Real.rpow_natCast,
          ← div_eq_mul_inv, div_pow]
      rw [hexp_L, hexp_R] at hexp_le
      have hdiv := div_le_div_of_nonneg_right hexp_le (pow_nonneg hε0.le N)
      refine hdiv.trans_eq ?_
      rw [div_pow, div_pow, mul_pow]
      field_simp [hε0.ne', hgeps_pos.ne']
    -- Step D: Send ε_m = l / (m + 2) → 0⁺ to bound |det (⟪g r, T f_i⟫)| for every smooth orthonormal g!
    have hSl_open : IsOpen (sectionAt O l) := (EndOperators.sectionAt_isOpen_and_finite hO ⟨hl.le, le_rfl⟩).1
    have hproj_smooth : ∀ g : Fin N → TestFnPlane k (sectionAt O l),
        Orthonormal ℝ (fun r : Fin N => toL2Section (g r)) →
        |Matrix.det (Matrix.of fun r i : Fin N => ⟪toL2Section (g r), Tf i⟫)| ≤
          profileProdBound k E l O N := by
      intro g hg
      let εseq : ℕ → ℝ := fun m => l / ((m : ℝ) + 2)
      have hε_pos : ∀ m : ℕ, 0 < εseq m := fun m => div_pos hl (by positivity)
      have hε_lt : ∀ m : ℕ, εseq m < l := fun m => by
        dsimp [εseq]; rw [div_lt_iff₀ (by positivity)]
        nlinarith [Nat.cast_nonneg (α := ℝ) m]
      have hε_tendsto : Tendsto εseq atTop (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
          (Eventually.of_forall hε_pos)
        have h1 : Tendsto (fun m : ℕ => ((m : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [εseq, div_eq_mul_inv] using h1.const_mul l
      -- Step D1: For each m, |det M_m| ≤ √(det B(l - ε_m)) / ε_m^N ≤ RHS_m
      let Mm : ℕ → Matrix (Fin N) (Fin N) ℝ := fun m =>
        Matrix.of fun r i => (1 / εseq m) *
          ⟪(toL2Section (g r) : L2Plane k),
            solTraceAt hl (w i) (t := l - εseq m) (by linarith [hε_lt m]) (by linarith [hε_pos m])⟫
      have hMm_le : ∀ m : ℕ,
          |Matrix.det (Mm m)| ≤
            (gFunc E l 0 / (εseq m * gFunc E (εseq m) 0)) ^ N * Real.exp (-(J_eps (εseq m)).toReal) := by
        intro m
        let vm : Fin N → L2Plane k := fun i =>
          (1 / εseq m) • solTraceAt hl (w i) (t := l - εseq m) (by linarith [hε_lt m]) (by linarith [hε_pos m])
        have hg_plane : Orthonormal ℝ (fun r : Fin N => (toL2Section (g r) : L2Plane k)) := hg
        have hproj := abs_det_proj_le_sqrt_det_gram vm (fun r => (toL2Section (g r) : L2Plane k)) hg_plane
        have hM_eq : (Matrix.of fun r i : Fin N => ⟪(toL2Section (g r) : L2Plane k), vm i⟫) = Mm m := by
          ext r i; simp [Mm, vm, real_inner_smul_right]
        have hgram_eq : gramMat vm = ((1 / εseq m) ^ 2) • B (l - εseq m) := by
          ext i j
          rw [hB_eq_gram (l - εseq m) (by linarith [hε_lt m]) (by linarith [hε_pos m])]
          simp only [gramMat, vm, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
            real_inner_smul_left, real_inner_smul_right]
          ring
        have hsqrt_eq : Real.sqrt (Matrix.det (gramMat vm)) =
            Real.sqrt (Matrix.det (B (l - εseq m))) / (εseq m) ^ N := by
          rw [hgram_eq, Matrix.det_smul, Fintype.card_fin,
            Real.sqrt_mul (pow_nonneg (sq_nonneg _) N)]
          have hpow : Real.sqrt (((1 / εseq m) ^ 2) ^ N) = 1 / (εseq m) ^ N := by
            rw [← pow_mul, mul_comm 2 N, pow_mul, Real.sqrt_sq (pow_nonneg (by positivity) N),
              one_div_pow]
          rw [hpow]; ring
        rw [hM_eq, hsqrt_eq] at hproj
        exact hproj.trans (hdet_eps (εseq m) (hε_pos m) (hε_lt m)).2
      -- Step D2: LHS |det (Mm m)| → |det (⟪g r, T f_i⟫)| as m → ∞!
      have hMm_lim : Tendsto (fun m => |Matrix.det (Mm m)|) atTop
          (𝓝 |Matrix.det (Matrix.of fun r i : Fin N => ⟪toL2Section (g r), Tf i⟫)|) := by
        have hentry : ∀ r i : Fin N, Tendsto (fun m => Mm m r i) atTop (𝓝 ⟪toL2Section (g r), Tf i⟫) := by
          intro r i
          have h1 := (boundary_trace_tendsto_transmissionOp hk hl hE hO (f i) (w i)
            (slabSolOfTestFn hl hE hO.1 (f i)).2 (g r)).comp hε_tendsto
          refine h1.congr fun m => ?_
          have hε_ok : 0 ≤ l - εseq m ∧ l - εseq m ≤ l := ⟨by linarith [hε_lt m], by linarith [hε_pos m]⟩
          dsimp only [Mm, Matrix.of_apply, Function.comp_def]
          rw [dif_pos hε_ok]
        have hdet_lim : Tendsto (fun m => Matrix.det (Mm m)) atTop
            (𝓝 (Matrix.det (Matrix.of fun r i : Fin N => ⟪toL2Section (g r), Tf i⟫))) := by
          have hrew : ∀ M : Matrix (Fin N) (Fin N) ℝ,
              Matrix.det M = ∑ σ : Equiv.Perm (Fin N), (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin N, M (σ i) i := by
            intro M; rw [Matrix.det_apply]
            exact Finset.sum_congr rfl fun _ _ => by simp [Units.smul_def, zsmul_eq_mul]
          simp_rw [hrew]
          refine tendsto_finset_sum_v Finset.univ fun σ _ => Tendsto.const_mul _ ?_
          exact tendsto_finset_prod_v Finset.univ fun i _ => hentry (σ i) i
        exact hdet_lim.abs
      -- Step D3: Monotone convergence J_eps (εseq m) ↑ J := ∫⁻_0^N profileExponent(s) ds!
      set J : ℝ≥0∞ := ∫⁻ s in Set.Ioo (0 : ℝ) (N : ℝ), profileExponent k E l O s
      have hJ_mono : Monotone (fun m => J_eps (εseq m)) := fun m₁ m₂ hm => by
        dsimp only [J_eps]
        refine MeasureTheory.lintegral_mono_ae
          (ae_restrict_of_forall_mem measurableSet_Ioo fun s _ => ?_)
        refine MeasureTheory.lintegral_mono_set ?_
        have hε_le : εseq m₂ ≤ εseq m₁ := by
          dsimp [εseq]; exact div_le_div_of_nonneg_left hl.le (by positivity) (by gcongr)
        exact Set.Ioo_subset_Ioo_right (by linarith)
      have hJ_sup : ⨆ m : ℕ, J_eps (εseq m) = J := by
        let gm : ℕ → ℝ → ℝ≥0∞ := fun m s =>
          ∫⁻ t in Set.Ioo (0 : ℝ) (l - εseq m), hFuncExt E (l - t) (radiusProfile k O s t)
        have hgm_meas : ∀ m, Measurable (gm m) := fun m =>
          (measurable_profileIntegrand hO.1).lintegral_prod_right'
        have hgm_mono : Monotone gm := fun m₁ m₂ hm s => by
          refine MeasureTheory.lintegral_mono_set ?_
          have hε_le : εseq m₂ ≤ εseq m₁ := by
            dsimp [εseq]; exact div_le_div_of_nonneg_left hl.le (by positivity) (by gcongr)
          exact Set.Ioo_subset_Ioo_right (by linarith)
        have hgm_sup : ∀ s : ℝ, ⨆ m : ℕ, gm m s = profileExponent k E l O s := fun s => by
          unfold profileExponent
          let fm : ℕ → ℝ → ℝ≥0∞ := fun m =>
            (Set.Ioo (0 : ℝ) (l - εseq m)).indicator (fun t => hFuncExt E (l - t) (radiusProfile k O s t))
          have hfm_meas : ∀ m, Measurable (fm m) := fun m =>
            ((measurable_profileIntegrand hO.1).comp (measurable_const.prodMk measurable_id)).indicator measurableSet_Ioo
          have hfm_mono : Monotone fm := fun m₁ m₂ hm t => by
            have hε_le : εseq m₂ ≤ εseq m₁ := by
              dsimp [εseq]; exact div_le_div_of_nonneg_left hl.le (by positivity) (by gcongr)
            by_cases ht1 : t ∈ Set.Ioo (0 : ℝ) (l - εseq m₁)
            · have ht2 : t ∈ Set.Ioo (0 : ℝ) (l - εseq m₂) := ⟨ht1.1, by linarith [ht1.2]⟩
              simp [fm, ht1, ht2]
            · simp [fm, ht1]
          have hgm_eq : ∀ m, gm m s = ∫⁻ t : ℝ, fm m t := fun m =>
            (MeasureTheory.lintegral_indicator measurableSet_Ioo _).symm
          simp_rw [hgm_eq]
          rw [← MeasureTheory.lintegral_iSup hfm_meas hfm_mono, ← MeasureTheory.lintegral_indicator measurableSet_Ioo]
          refine MeasureTheory.lintegral_congr fun t => ?_
          by_cases ht : t ∈ Set.Ioo (0 : ℝ) l
          · rw [Set.indicator_of_mem ht]
            refine le_antisymm (iSup_le fun m => by by_cases h : t ∈ Set.Ioo 0 (l - εseq m) <;> simp [fm, h]) ?_
            obtain ⟨m₀, hm₀⟩ := exists_nat_gt (l / (l - t))
            refine le_iSup_of_le m₀ ?_
            have hlt : εseq m₀ < l - t := by
              dsimp [εseq]; rw [div_lt_iff₀ (by positivity)]
              have h1 : l / (l - t) < (m₀ : ℝ) + 2 := lt_trans hm₀ (by linarith)
              have h2 := (div_lt_iff₀ (sub_pos.mpr ht.2)).mp h1
              linarith
            have hmem : t ∈ Set.Ioo (0 : ℝ) (l - εseq m₀) := ⟨ht.1, by linarith⟩
            simp [fm, hmem]
          · rw [Set.indicator_of_notMem ht]
            refine le_antisymm (iSup_le fun m => ?_) bot_le
            have hnot : t ∉ Set.Ioo (0 : ℝ) (l - εseq m) := fun h => ht ⟨h.1, by linarith [h.2, hε_pos m]⟩
            simp [fm, hnot]
        have h1 : ⨆ m : ℕ, J_eps (εseq m) = ∫⁻ s in Set.Ioo (0 : ℝ) (N : ℝ), ⨆ m : ℕ, gm m s :=
          (MeasureTheory.lintegral_iSup hgm_meas hgm_mono).symm
        rw [h1]
        exact MeasureTheory.lintegral_congr hgm_sup
      -- Step D4: Limit of RHS gives profileProdBound k E l O N!
      have hg_lim : Tendsto (fun m => (gFunc E l 0 / (εseq m * gFunc E (εseq m) 0)) ^ N) atTop
          (𝓝 ((gFunc E l 0) ^ N)) := by
        have h1 : Tendsto (fun m => εseq m * gFunc E (εseq m) 0) atTop (𝓝 1) :=
          (FreeSlab.tendsto_mul_gFunc_zero E).comp hε_tendsto
        have h2 : Tendsto (fun m => gFunc E l 0 / (εseq m * gFunc E (εseq m) 0)) atTop (𝓝 (gFunc E l 0 / 1)) :=
          tendsto_const_nhds.div h1 one_ne_zero
        simpa [div_one] using h2.pow N
      unfold profileProdBound
      dsimp only
      split_ifs with hJtop
      · have hexp_lim : Tendsto (fun m => Real.exp (-(J_eps (εseq m)).toReal)) atTop (𝓝 0) := by
          rw [Metric.tendsto_atTop]
          intro δ hδ
          set M : ℝ := max 0 (-Real.log δ) + 1
          have hM_nn : 0 ≤ M := by positivity
          have hlt : ENNReal.ofReal M < ⨆ m : ℕ, J_eps (εseq m) := by
            rw [hJ_sup, show J = ⊤ from hJtop]; exact ENNReal.ofReal_lt_top
          obtain ⟨m₀, hm₀⟩ := lt_iSup_iff.mp hlt
          refine ⟨m₀, fun m hm => ?_⟩
          rw [Real.dist_eq, sub_zero, abs_of_pos (Real.exp_pos _)]
          have hle1 : ENNReal.ofReal M ≤ J_eps (εseq m) := hm₀.le.trans (hJ_mono hm)
          have hle2 : M ≤ (J_eps (εseq m)).toReal := by
            have h1 := ENNReal.toReal_mono (hdet_eps (εseq m) (hε_pos m) (hε_lt m)).1.ne hle1
            rwa [ENNReal.toReal_ofReal hM_nn] at h1
          have hneg : -(J_eps (εseq m)).toReal < Real.log δ := by
            have : -Real.log δ < M := by dsimp [M]; linarith [le_max_right (0 : ℝ) (-Real.log δ)]
            linarith
          calc Real.exp (-(J_eps (εseq m)).toReal) < Real.exp (Real.log δ) := Real.exp_lt_exp.mpr hneg
            _ = δ := Real.exp_log hδ
        have hR_lim : Tendsto (fun m => (gFunc E l 0 / (εseq m * gFunc E (εseq m) 0)) ^ N *
            Real.exp (-(J_eps (εseq m)).toReal)) atTop (𝓝 0) := by
          simpa using hg_lim.mul hexp_lim
        exact le_of_tendsto_of_tendsto hMm_lim hR_lim (Eventually.of_forall hMm_le)
      · have hJ_tendsto : Tendsto (fun m => J_eps (εseq m)) atTop (𝓝 J) := by
          rw [← hJ_sup]; exact tendsto_atTop_iSup hJ_mono
        have hexp_lim : Tendsto (fun m => Real.exp (-(J_eps (εseq m)).toReal)) atTop (𝓝 (Real.exp (-J.toReal))) :=
          (Real.continuous_exp.tendsto (-J.toReal)).comp
            (((ENNReal.tendsto_toReal (show J ≠ ⊤ from hJtop)).comp hJ_tendsto).neg)
        have hR_lim := hg_lim.mul hexp_lim
        exact le_of_tendsto_of_tendsto hMm_lim hR_lim (Eventually.of_forall hMm_le)
    -- Step E: Approximate an orthonormal basis of span{T f_0, ..., T f_{N-1}} by smooth orthonormal g_m!
    obtain ⟨e, he_orth, _, hTf_span⟩ := exists_orthonormal_span_of_linIndep Tf hli
    have hMe_det : |Matrix.det (Matrix.of fun r i : Fin N => ⟪e r, Tf i⟫)| =
        Real.sqrt (Matrix.det (Matrix.of fun i j : Fin N => ⟪Tf i, Tf j⟫)) := by
      let Me : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun r i => ⟪e r, Tf i⟫
      have hgram_eq : (Matrix.of fun i j : Fin N => ⟪Tf i, Tf j⟫) = Me.transpose * Me := by
        ext i j
        simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, Me]
        conv_lhs => rw [hTf_span i, hTf_span j]
        rw [sum_inner]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [inner_sum, Finset.sum_eq_single r]
        · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, he_orth.1 r, one_pow, mul_one]
        · intro s _ hsr; rw [real_inner_smul_left, real_inner_smul_right, he_orth.2 (Ne.symm hsr), mul_zero, mul_zero]
        · intro hr; exact absurd (Finset.mem_univ r) hr
      rw [hgram_eq, Matrix.det_mul, Matrix.det_transpose, ← sq, Real.sqrt_sq_eq_abs]
    rw [← hMe_det]
    choose gm hgm_orth hgm_approx using fun m : ℕ =>
      exists_orthonormal_testFnPlane_approx hSl_open e he_orth (ε := 1 / ((m : ℝ) + 1)) (by positivity)
    have hgm_tendsto : ∀ r : Fin N, Tendsto (fun m => toL2Section (gm m r)) atTop (𝓝 (e r)) := fun r => by
      rw [Metric.tendsto_atTop]; intro δ hδ; obtain ⟨K, hK⟩ := exists_nat_gt (1 / δ)
      refine ⟨K, fun m hm => ?_⟩; rw [dist_eq_norm]
      refine (hgm_approx m r).trans ?_
      have h1 : 1 / ((m : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) := by gcongr
      have h2 : 1 / δ < (K : ℝ) + 1 := lt_trans hK (by linarith)
      exact h1.trans_lt ((div_lt_iff₀ (by positivity)).mpr (by have := (div_lt_iff₀ hδ).mp h2; linarith))
    have hdet_gm_lim : Tendsto (fun m => |Matrix.det (Matrix.of fun r i : Fin N => ⟪toL2Section (gm m r), Tf i⟫)|)
        atTop (𝓝 |Matrix.det (Matrix.of fun r i : Fin N => ⟪e r, Tf i⟫)|) := by
      have hrew : ∀ M : Matrix (Fin N) (Fin N) ℝ,
          Matrix.det M = ∑ σ : Equiv.Perm (Fin N), (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin N, M (σ i) i := by
        intro M; rw [Matrix.det_apply]
        exact Finset.sum_congr rfl fun _ _ => by simp [Units.smul_def, zsmul_eq_mul]
      simp_rw [hrew]
      refine Tendsto.abs (tendsto_finset_sum_v Finset.univ fun σ _ => Tendsto.const_mul _ ?_)
      refine tendsto_finset_prod_v Finset.univ fun i _ => ?_
      exact (hgm_tendsto (σ i)).inner tendsto_const_nhds
    exact le_of_tendsto hdet_gm_lim (Eventually.of_forall fun m => hproj_smooth (gm m) (hgm_orth m))
  · -- Linear dependence case: det Gram(T f) = 0 ≤ profileProdBound!
    push Not at hli
    obtain ⟨c, hc_sum, hc_ne⟩ := hli
    let Gmat : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j : Fin N => ⟪Tf i, Tf j⟫
    have hmul0 : Matrix.mulVec Gmat c = 0 := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Gmat, Matrix.of_apply, Pi.zero_apply]
      have h1 : ∑ j : Fin N, ⟪Tf i, Tf j⟫ * c j = ⟪Tf i, ∑ j : Fin N, c j • Tf j⟫ := by
        rw [inner_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        change ⟪(Tf i : L2Plane k), (Tf j : L2Plane k)⟫ * c j = ⟪(Tf i : L2Plane k), c j • (Tf j : L2Plane k)⟫
        rw [real_inner_smul_right]; ring
      rw [h1, hc_sum, inner_zero_right]
    have hdet0 : Matrix.det Gmat = 0 := by
      by_contra hne
      have hc0 : c = 0 := by
        calc c = Matrix.mulVec (1 : Matrix (Fin N) (Fin N) ℝ) c := (Matrix.one_mulVec c).symm
          _ = Matrix.mulVec (Gmat⁻¹ * Gmat) c := by rw [Matrix.nonsing_inv_mul Gmat (isUnit_iff_ne_zero.mpr hne)]
          _ = Matrix.mulVec Gmat⁻¹ (Matrix.mulVec Gmat c) := (Matrix.mulVec_mulVec c Gmat⁻¹ Gmat).symm
          _ = Matrix.mulVec Gmat⁻¹ 0 := by rw [hmul0]
          _ = 0 := Matrix.mulVec_zero Gmat⁻¹
      exact hc_ne hc0
    change Real.sqrt (Matrix.det Gmat) ≤ profileProdBound k E l O N
    rw [hdet0, Real.sqrt_zero]
    exact profileProdBound_nonneg hl hE O N

/-- **Singular-value product volume bound**: for any `N ≥ 1`,
`singProd (transmissionOp k E l O) N ≤ profileProdBound k E l O N`. -/
theorem singProd_le_profileProdBound {k N : ℕ} (hk : 1 ≤ k) (hN : 1 ≤ N)
    {E l : ℝ} (hl : 0 < l) (hE : E < Real.pi ^ 2 / l ^ 2)
    {O : Set (SlabPoint k)} (hO : IsBoundedOpenSlab k l O) :
    singProd (transmissionOp k E l O) N ≤ profileProdBound k E l O N := by
  set T := transmissionOp k E l O
  have hS0_open : IsOpen (sectionAt O 0) := (EndOperators.sectionAt_isOpen_and_finite hO ⟨le_rfl, hl.le⟩).1
  refine SingularValuesFinDim.singProd_le_of_gram_det_le
    (EndOperators.transmissionOp_approxFinRank hk hl hE hO)
    (profileProdBound_nonneg hl hE O N) ?_
  intro e he
  choose fm hfm_orth hfm_approx using fun m : ℕ =>
    exists_orthonormal_testFnPlane_approx hS0_open e he (ε := 1 / ((m : ℝ) + 1)) (by positivity)
  have hfm_tendsto : ∀ i : Fin N, Tendsto (fun m => toL2Section (fm m i)) atTop (𝓝 (e i)) := fun i => by
    rw [Metric.tendsto_atTop]; intro δ hδ; obtain ⟨K, hK⟩ := exists_nat_gt (1 / δ)
    refine ⟨K, fun m hm => ?_⟩; rw [dist_eq_norm]
    refine (hfm_approx m i).trans ?_
    have h1 : 1 / ((m : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) := by gcongr
    have h2 : 1 / δ < (K : ℝ) + 1 := lt_trans hK (by linarith)
    exact h1.trans_lt ((div_lt_iff₀ (by positivity)).mpr (by have := (div_lt_iff₀ hδ).mp h2; linarith))
  have hdet_lim : Tendsto (fun m => Real.sqrt (Matrix.det (Matrix.of fun i j : Fin N =>
      ⟪T (toL2Section (fm m i)), T (toL2Section (fm m j))⟫))) atTop
      (𝓝 (Real.sqrt (Matrix.det (Matrix.of fun i j : Fin N => ⟪T (e i), T (e j)⟫)))) := by
    have hrew : ∀ M : Matrix (Fin N) (Fin N) ℝ,
        Matrix.det M = ∑ σ : Equiv.Perm (Fin N), (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin N, M (σ i) i := by
      intro M; rw [Matrix.det_apply]
      exact Finset.sum_congr rfl fun _ _ => by simp [Units.smul_def, zsmul_eq_mul]
    simp_rw [hrew]
    refine (Real.continuous_sqrt.tendsto _).comp
      (tendsto_finset_sum_v Finset.univ fun σ _ => Tendsto.const_mul _ ?_)
    refine tendsto_finset_prod_v Finset.univ fun i _ => ?_
    exact ((T.continuous.tendsto (e (σ i))).comp (hfm_tendsto (σ i))).inner
      ((T.continuous.tendsto (e i)).comp (hfm_tendsto i))
  exact le_of_tendsto hdet_lim
    (Eventually.of_forall fun m => sqrt_det_gram_le_profileProdBound_smooth hk hN hl hE hO (fm m) (hfm_orth m))

/-! ## 6. Logarithmic products, Schatten power bounds, reflection symmetry, and Theorem 2 -/

/-- Helper: a finite sum of `EReal` values that are never `⊤` equals `⊥` if any summand is `⊥`. -/
lemma ereal_sum_eq_bot_of_mem {ι : Type*} (s : Finset ι) {f : ι → EReal}
    (hntop : ∀ i ∈ s, f i ≠ ⊤) {j : ι} (hj : j ∈ s) (hbot : f j = ⊥) :
    ∑ i ∈ s, f i = ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hj (Finset.notMem_empty j)
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have ha_ntop : f a ≠ ⊤ := hntop a (Finset.mem_insert_self a s)
    have hs_ntop : ∑ i ∈ s, f i ≠ ⊤ := by
      have hlt : ∀ t : Finset ι, (∀ i ∈ t, f i ≠ ⊤) → ∑ i ∈ t, f i ≠ ⊤ := by
        intro t; induction t using Finset.induction_on with
        | empty => intro _; simp
        | @insert b t hb ih' =>
          intro ht; rw [Finset.sum_insert hb]
          exact EReal.add_ne_top (ht b (Finset.mem_insert_self b t))
            (ih' fun i hi => ht i (Finset.mem_insert_of_mem hi))
      exact hlt s fun i hi => hntop i (Finset.mem_insert_of_mem hi)
    rcases Finset.mem_insert.mp hj with rfl | hjs
    · rw [hbot, EReal.bot_add _]
    · rw [ih (fun i hi => hntop i (Finset.mem_insert_of_mem hi)) hjs, EReal.add_bot _]

/-- **Logarithmic product volume bound** (`Theorem 2`, first inequality):
for `N ≥ 1`, `logSingProd (transmissionOp k E l O) N ≤ intLogProfileP k E l O N`. -/
theorem logSingProd_le_intLogProfileP {k N : ℕ} (hk : 1 ≤ k) (hN : 1 ≤ N)
    {E l : ℝ} (hl : 0 < l) (hE : E < Real.pi ^ 2 / l ^ 2)
    {O : Set (SlabPoint k)} (hO : IsBoundedOpenSlab k l O) :
    logSingProd (transmissionOp k E l O) N ≤ intLogProfileP k E l O N := by
  set T := transmissionOp k E l O
  set J : ℝ≥0∞ := ∫⁻ s in Set.Ioo (0 : ℝ) (N : ℝ), profileExponent k E l O s
  by_cases hzero : ∃ j ∈ Finset.range N, singularValue T j = 0
  · obtain ⟨j, hj, hσj0⟩ := hzero
    have hbot : logSingProd T N = ⊥ := by
      unfold logSingProd
      refine ereal_sum_eq_bot_of_mem (Finset.range N) (fun i _ => ?_) hj (by simp [hσj0])
      split_ifs
      · exact bot_ne_top
      · exact EReal.coe_ne_top _
    rw [hbot]; exact bot_le
  · push Not at hzero
    have hσ_pos : ∀ j ∈ Finset.range N, 0 < singularValue T j := fun j hj =>
      lt_of_le_of_ne (singularValue_nonneg T j) (Ne.symm (hzero j hj))
    have hsp_pos : 0 < singProd T N := Finset.prod_pos hσ_pos
    have hprod := singProd_le_profileProdBound hk hN hl hE hO
    have hJ_ne_top : J ≠ ⊤ := by
      intro htop
      have h0 : profileProdBound k E l O N = 0 := by unfold profileProdBound; simp [J, htop]
      linarith
    have hpb_eq : profileProdBound k E l O N = (gFunc E l 0) ^ N * Real.exp (-J.toReal) := by
      unfold profileProdBound; simp [J, hJ_ne_top]
    rw [hpb_eq] at hprod
    have hlog_le : Real.log (singProd T N) ≤ (N : ℝ) * Real.log (gFunc E l 0) - J.toReal := by
      have hg0 : 0 < gFunc E l 0 := FreeSlab.gFunc_pos hl hE le_rfl
      calc Real.log (singProd T N)
          ≤ Real.log ((gFunc E l 0) ^ N * Real.exp (-J.toReal)) :=
            Real.log_le_log hsp_pos hprod
        _ = Real.log ((gFunc E l 0) ^ N) + Real.log (Real.exp (-J.toReal)) :=
            Real.log_mul (pow_pos hg0 N).ne' (Real.exp_pos _).ne'
        _ = (N : ℝ) * Real.log (gFunc E l 0) - J.toReal := by
            rw [Real.log_pow, Real.log_exp]; ring
    have hLHS : logSingProd T N = ((Real.log (singProd T N) : ℝ) : EReal) := by
      unfold logSingProd singProd
      rw [Real.log_prod (fun j hj => hzero j hj)]
      have hcoe_sum : ∀ (s : Finset ℕ) (g : ℕ → ℝ),
          ((∑ j ∈ s, g j : ℝ) : EReal) = ∑ j ∈ s, (g j : EReal) := by
        intro s g; induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]
      rw [hcoe_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp [hzero j hj]
    have hRHS : intLogProfileP k E l O N = (((N : ℝ) * Real.log (gFunc E l 0) - J.toReal : ℝ) : EReal) := by
      unfold intLogProfileP; simp [J, hJ_ne_top]
    rw [hLHS, hRHS]
    exact EReal.coe_le_coe_iff.mpr hlog_le

/-- The singular values of `transmissionOp k E l O` converge to `0`. -/
lemma tendsto_singularValue_transmissionOp_zero {k : ℕ} (hk : 1 ≤ k) {E l : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) {O : Set (SlabPoint k)} (hO : IsBoundedOpenSlab k l O) :
    Tendsto (singularValue (transmissionOp k E l O)) atTop (𝓝 0) := by
  obtain ⟨hhs, happr⟩ := EndOperators.transmissionOp_hs_and_approxFinRank hk hl hE hO
  set M : ℝ := |freeKernel k E l 0| * Real.sqrt (sectionArea O 0) * Real.sqrt (sectionArea O l)
  have hM_nn : 0 ≤ M := by positivity
  have hM_sq : M ^ 2 = (freeKernel k E l 0) ^ 2 * sectionArea O 0 * sectionArea O l := by
    dsimp [M]
    rw [mul_pow, mul_pow, sq_abs, Real.sq_sqrt (sectionArea_nonneg O 0),
      Real.sq_sqrt (sectionArea_nonneg O l)]
  have hbound := (SingularValuesFinDim.sum_sq_singularValue_le_of_hs happr hM_nn fun m f hf => by
    rw [hM_sq]; exact hhs (Fin m) Finset.univ f hf).2
  refine squeeze_zero (singularValue_nonneg _) hbound ?_
  have h1 : Tendsto (fun n : ℕ => ((Real.sqrt ((n : ℝ) + 1))⁻¹)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  simpa [div_eq_mul_inv] using h1.const_mul M

/-- **Schatten `q`-power bound by `profileP` and by `essSupArea * freeSchattenConst`**:
for every `q > 0`, `s_j(T)^q` is summable and
`∑_{j=0}^∞ s_j(T)^q ≤ ∫_0^∞ P(s)^q ds ≤ essSupArea l O * freeSchattenConst k E l q`. -/
theorem schattenSum_le_profileP_and_essSup {k : ℕ} (hk : 1 ≤ k) {E l q : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) (hq : 0 < q)
    {O : Set (SlabPoint k)} (hO : IsBoundedOpenSlab k l O) :
    Summable (fun j : ℕ => (singularValue (transmissionOp k E l O) j) ^ q) ∧
    ENNReal.ofReal (schattenSum (transmissionOp k E l O) q) ≤
      ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal ((profileP k E l O s) ^ q) ∧
    schattenSum (transmissionOp k E l O) q ≤ essSupArea l O * freeSchattenConst k E l q := by
  set T := transmissionOp k E l O
  set σ : ℕ → ℝ := singularValue T
  set P : ℝ → ℝ := profileP k E l O
  have hσ_nn : ∀ j, 0 ≤ σ j := singularValue_nonneg T
  have hσ_anti : Antitone σ := singularValue_antitone T
  have hσ_zero : Tendsto σ atTop (𝓝 0) := tendsto_singularValue_transmissionOp_zero hk hl hE hO
  have hP_nn : ∀ s, 0 ≤ P s := profileP_nonneg hl hE O
  have hP_meas : Measurable P := measurable_profileP hO.1
  -- Step 1: Verify the cut inequality for Rearrangement.lintegral_rpow_le_of_log_posPart_le!
  have hcut : ∀ u : ℝ,
      (∑' j : ℕ, if σ j = 0 then (0 : ℝ≥0∞) else ENNReal.ofReal (max (Real.log (σ j) - u) 0)) ≤
      ∫⁻ s in Set.Ioi (0 : ℝ),
        if P s = 0 then (0 : ℝ≥0∞) else ENNReal.ofReal (max (Real.log (P s) - u) 0) := by
    intro u
    have hexp_pos : 0 < Real.exp u := Real.exp_pos u
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (hσ_zero.eventually (gt_mem_nhds hexp_pos))
    let S := (Finset.range M).filter (fun j => Real.exp u < σ j)
    set N := S.card
    have hS_eq : S = Finset.range N := by
      have hdown : ∀ j ∈ S, ∀ i < j, i ∈ S := fun j hj i hij => by
        simp only [S, Finset.mem_filter, Finset.mem_range] at hj ⊢
        exact ⟨hij.trans hj.1, hj.2.trans_le (hσ_anti hij.le)⟩
      have hlt_all : ∀ j ∈ S, j < N := fun j hj => by
        have hsub : Finset.range (j + 1) ⊆ S := fun i hi => by
          rw [Finset.mem_range, Nat.lt_succ_iff] at hi
          rcases hi.eq_or_lt with rfl | hlt
          · exact hj
          · exact hdown j hj i hlt
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_range] at hcard; omega
      exact Finset.eq_of_subset_of_card_le (fun j hj => Finset.mem_range.mpr (hlt_all j hj)) (by simp [N])
    have hσ_gt : ∀ j < N, Real.exp u < σ j := fun j hj => by
      have hmem : j ∈ S := hS_eq ▸ Finset.mem_range.mpr hj
      exact (Finset.mem_filter.mp hmem).2
    have hσ_le : ∀ j ≥ N, σ j ≤ Real.exp u := fun j hj => by
      by_cases hjM : j < M
      · by_contra hgt; push Not at hgt
        have hmem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjM, hgt⟩
        have : j < N := Finset.mem_range.mp (hS_eq ▸ hmem); omega
      · exact (hM j (not_lt.mp hjM)).le
    have hLHS_fin : (∑' j : ℕ, if σ j = 0 then (0 : ℝ≥0∞) else ENNReal.ofReal (max (Real.log (σ j) - u) 0)) =
        ∑ j ∈ Finset.range N, ENNReal.ofReal (Real.log (σ j) - u) := by
      rw [tsum_eq_sum (s := Finset.range N)]
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hgt := hσ_gt j (Finset.mem_range.mp hj)
        have hpos : 0 < σ j := hexp_pos.trans hgt
        have hlog_pos : 0 ≤ Real.log (σ j) - u := by
          have : u < Real.log (σ j) := by rw [← Real.log_exp u]; exact Real.log_lt_log hexp_pos hgt
          linarith
        simp [hpos.ne', max_eq_left hlog_pos]
      · intro j hj
        have hle := hσ_le j (not_lt.mp (Finset.mem_range.not.mp hj))
        by_cases h0 : σ j = 0
        · simp [h0]
        · have hpos : 0 < σ j := lt_of_le_of_ne (hσ_nn j) (Ne.symm h0)
          have hlog_le : Real.log (σ j) - u ≤ 0 := by
            have : Real.log (σ j) ≤ u := by rw [← Real.log_exp u]; exact Real.log_le_log hpos hle
            linarith
          simp [h0, max_eq_right hlog_le]
    rw [hLHS_fin]
    by_cases hN0 : N = 0
    · rw [hN0]; simp
    · have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN0
      have hσ_pos : ∀ j ∈ Finset.range N, 0 < σ j := fun j hj =>
        hexp_pos.trans (hσ_gt j (Finset.mem_range.mp hj))
      have hsp_pos : 0 < singProd T N := Finset.prod_pos hσ_pos
      have hprod := singProd_le_profileProdBound hk hN1 hl hE hO
      set J : ℝ≥0∞ := ∫⁻ s in Set.Ioo (0 : ℝ) (N : ℝ), profileExponent k E l O s
      have hJ_ne_top : J ≠ ⊤ := by
        intro htop
        have h0 : profileProdBound k E l O N = 0 := by unfold profileProdBound; simp [J, htop]
        linarith
      have hpb_eq : profileProdBound k E l O N = (gFunc E l 0) ^ N * Real.exp (-J.toReal) := by
        unfold profileProdBound; simp [J, hJ_ne_top]
      rw [hpb_eq] at hprod
      have hg0 : 0 < gFunc E l 0 := FreeSlab.gFunc_pos hl hE le_rfl
      have hsum_log : ∑ j ∈ Finset.range N, (Real.log (σ j) - u) ≤
          (N : ℝ) * Real.log (gFunc E l 0) - J.toReal - (N : ℝ) * u := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← Real.log_prod (fun j hj => (hσ_pos j hj).ne')]
        have h1 : Real.log (∏ j ∈ Finset.range N, σ j) ≤ (N : ℝ) * Real.log (gFunc E l 0) - J.toReal := by
          calc Real.log (∏ j ∈ Finset.range N, σ j)
              ≤ Real.log ((gFunc E l 0) ^ N * Real.exp (-J.toReal)) := Real.log_le_log hsp_pos hprod
            _ = Real.log ((gFunc E l 0) ^ N) + Real.log (Real.exp (-J.toReal)) :=
                Real.log_mul (pow_pos hg0 N).ne' (Real.exp_pos _).ne'
            _ = (N : ℝ) * Real.log (gFunc E l 0) - J.toReal := by rw [Real.log_pow, Real.log_exp]; ring
        linarith
      -- Identify (N : ℝ) * log g_l(0) - J.toReal - N * u = ∫ s in Ioo 0 N, (log (P s) - u)!
      have hae_fin : ∀ᵐ s ∂(volume.restrict (Set.Ioo (0 : ℝ) (N : ℝ))), profileExponent k E l O s ≠ ⊤ :=
        MeasureTheory.ae_lt_top (measurable_profileExponent hO.1) hJ_ne_top |>.mono fun _ h => h.ne
      have hInt_exp : IntegrableOn (fun s => (profileExponent k E l O s).toReal) (Set.Ioo (0 : ℝ) (N : ℝ)) :=
        MeasureTheory.integrable_toReal_of_lintegral_ne_top
          (measurable_profileExponent hO.1).aemeasurable hJ_ne_top
      have hint_exp_eq : ∫ s in Set.Ioo (0 : ℝ) (N : ℝ), (profileExponent k E l O s).toReal = J.toReal :=
        MeasureTheory.integral_toReal (measurable_profileExponent hO.1).aemeasurable
          (MeasureTheory.ae_lt_top (measurable_profileExponent hO.1) hJ_ne_top)
      have hae_logP : ∀ᵐ s ∂(volume.restrict (Set.Ioo (0 : ℝ) (N : ℝ))),
          P s ≠ 0 ∧ Real.log (P s) - u = Real.log (gFunc E l 0) - (profileExponent k E l O s).toReal - u := by
        filter_upwards [hae_fin] with s hs
        have hPs : P s = gFunc E l 0 * Real.exp (-(profileExponent k E l O s).toReal) := by
          unfold P profileP; simp [hs]
        have hPpos : 0 < P s := by rw [hPs]; positivity
        refine ⟨hPpos.ne', ?_⟩
        rw [hPs, Real.log_mul hg0.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
      have hInt_logP : IntegrableOn (fun s => Real.log (P s) - u) (Set.Ioo (0 : ℝ) (N : ℝ)) := by
        have h1 : IntegrableOn (fun s => Real.log (gFunc E l 0) - (profileExponent k E l O s).toReal - u)
            (Set.Ioo (0 : ℝ) (N : ℝ)) :=
          ((integrableOn_const (by simp : volume (Set.Ioo (0 : ℝ) (N : ℝ)) ≠ ⊤)).sub hInt_exp).sub
            (integrableOn_const (by simp : volume (Set.Ioo (0 : ℝ) (N : ℝ)) ≠ ⊤))
        exact h1.congr (hae_logP.mono fun _ h => h.2.symm)
      have hint_logP_eq : ∫ s in Set.Ioo (0 : ℝ) (N : ℝ), (Real.log (P s) - u) =
          (N : ℝ) * Real.log (gFunc E l 0) - J.toReal - (N : ℝ) * u := by
        rw [integral_congr_ae (hae_logP.mono fun _ h => h.2)]
        have hc1 : IntegrableOn (fun _ : ℝ => Real.log (gFunc E l 0)) (Set.Ioo (0 : ℝ) (N : ℝ)) :=
          integrableOn_const (by simp : volume (Set.Ioo (0 : ℝ) (N : ℝ)) ≠ ⊤)
        have hc2 : IntegrableOn (fun _ : ℝ => u) (Set.Ioo (0 : ℝ) (N : ℝ)) :=
          integrableOn_const (by simp : volume (Set.Ioo (0 : ℝ) (N : ℝ)) ≠ ⊤)
        have h12 : IntegrableOn (fun s => Real.log (gFunc E l 0) - (profileExponent k E l O s).toReal)
            (Set.Ioo (0 : ℝ) (N : ℝ)) := hc1.sub hInt_exp
        rw [integral_sub h12 hc2, integral_sub hc1 hInt_exp,
          setIntegral_const, setIntegral_const, hint_exp_eq]
        simp [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (Nat.cast_nonneg N)]
      have hInt_max : IntegrableOn (fun s => max (Real.log (P s) - u) 0) (Set.Ioo (0 : ℝ) (N : ℝ)) :=
        hInt_logP.pos_part
      have hsum_le_int : ∑ j ∈ Finset.range N, (Real.log (σ j) - u) ≤
          ∫ s in Set.Ioo (0 : ℝ) (N : ℝ), max (Real.log (P s) - u) 0 := by
        calc ∑ j ∈ Finset.range N, (Real.log (σ j) - u)
            ≤ ∫ s in Set.Ioo (0 : ℝ) (N : ℝ), (Real.log (P s) - u) := by
              rw [hint_logP_eq]; exact hsum_log
          _ ≤ ∫ s in Set.Ioo (0 : ℝ) (N : ℝ), max (Real.log (P s) - u) 0 :=
              integral_mono hInt_logP hInt_max fun s => le_max_left _ _
      have hLHS_ofReal : ∑ j ∈ Finset.range N, ENNReal.ofReal (Real.log (σ j) - u) =
          ENNReal.ofReal (∑ j ∈ Finset.range N, (Real.log (σ j) - u)) := by
        symm
        exact ENNReal.ofReal_sum_of_nonneg fun j hj => by
          have hgt := hσ_gt j (Finset.mem_range.mp hj)
          have : u < Real.log (σ j) := by rw [← Real.log_exp u]; exact Real.log_lt_log hexp_pos hgt
          linarith
      rw [hLHS_ofReal]
      calc ENNReal.ofReal (∑ j ∈ Finset.range N, (Real.log (σ j) - u))
          ≤ ENNReal.ofReal (∫ s in Set.Ioo (0 : ℝ) (N : ℝ), max (Real.log (P s) - u) 0) :=
            ENNReal.ofReal_le_ofReal hsum_le_int
        _ = ∫⁻ s in Set.Ioo (0 : ℝ) (N : ℝ), ENNReal.ofReal (max (Real.log (P s) - u) 0) :=
            MeasureTheory.ofReal_integral_eq_lintegral_ofReal hInt_max
              (Eventually.of_forall fun _ => le_max_right _ _)
        _ = ∫⁻ s in Set.Ioo (0 : ℝ) (N : ℝ),
              if P s = 0 then (0 : ℝ≥0∞) else ENNReal.ofReal (max (Real.log (P s) - u) 0) :=
            MeasureTheory.lintegral_congr_ae (hae_logP.mono fun s hs => by simp [hs.1])
        _ ≤ ∫⁻ s in Set.Ioi (0 : ℝ),
              if P s = 0 then (0 : ℝ≥0∞) else ENNReal.ofReal (max (Real.log (P s) - u) 0) :=
            MeasureTheory.lintegral_mono_set Set.Ioo_subset_Ioi_self
  have htsum_le := Rearrangement.lintegral_rpow_le_of_log_posPart_le hq hσ_nn hP_nn hP_meas hcut
  -- Step 2: Bound ∫⁻_0^∞ P(s)^q ds ≤ ENNReal.ofReal (essSupArea l O * freeSchattenConst k E l q)
  have hP_int_le : ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal ((P s) ^ q) ≤
      ENNReal.ofReal (essSupArea l O * freeSchattenConst k E l q) := by
    by_cases hA0 : essSupArea l O = 0
    · have hP0 : ∀ s : ℝ, P s = 0 := fun s => (profileExponent_eq_top_of_essSupArea_zero hl hO hA0 s).2
      have hzero : ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal ((P s) ^ q) = 0 := by
        simp [hP0, Real.zero_rpow hq.ne']
      rw [hzero]; exact bot_le
    · have hA_pos : 0 < essSupArea l O := lt_of_le_of_ne (essSupArea_nonneg l O) (Ne.symm hA0)
      rw [← lintegral_gFunc_constProfile_eq hk hl hE hq hA_pos]
      refine MeasureTheory.lintegral_mono_ae
        (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs => ?_)
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (hP_nn s) (profileP_le_constProfile hk hl hE hO hA_pos hs) hq.le)
  have hfree_nn : 0 ≤ freeSchattenConst k E l q := by
    unfold freeSchattenConst
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (integral_nonneg fun ξ => Real.rpow_nonneg (FreeSlab.gFunc_pos hl hE (norm_nonneg ξ)).le q)
  have hbound_nn : 0 ≤ essSupArea l O * freeSchattenConst k E l q :=
    mul_nonneg (essSupArea_nonneg l O) hfree_nn
  -- Step 3: Deduce Summable and the real Schatten power sum inequalities!
  have hsumm : Summable (fun j : ℕ => (σ j) ^ q) := by
    refine summable_of_sum_le (fun j => Real.rpow_nonneg (hσ_nn j) q) (c := essSupArea l O * freeSchattenConst k E l q) fun s => ?_
    have h1 : ENNReal.ofReal (∑ j ∈ s, (σ j) ^ q) ≤
        ENNReal.ofReal (essSupArea l O * freeSchattenConst k E l q) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun j _ => Real.rpow_nonneg (hσ_nn j) q]
      exact (sum_le_tsum s).trans (htsum_le.trans hP_int_le)
    exact (ENNReal.ofReal_le_ofReal_iff hbound_nn).mp h1
  have hofReal_eq : ENNReal.ofReal (schattenSum T q) = ∑' j : ℕ, ENNReal.ofReal ((σ j) ^ q) :=
    ENNReal.ofReal_tsum_of_nonneg (fun j => Real.rpow_nonneg (hσ_nn j) q) hsumm
  refine ⟨hsumm, by rw [hofReal_eq]; exact htsum_le, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff hbound_nn, hofReal_eq]
  exact htsum_le.trans hP_int_le

/-- **Reflection symmetry of singular values**: reflecting a slab vertically preserves every
singular value of its transmission operator (since `T(reflectSlab l O)` is unitarily equivalent
to `T(O)^*`). -/
lemma singularValue_reflectSlab {k : ℕ} (hk : 1 ≤ k) {E l : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) {O : Set (SlabPoint k)} (hO : IsBoundedOpenSlab k l O)
    (j : ℕ) :
    singularValue (transmissionOp k E l (reflectSlab l O)) j =
      singularValue (transmissionOp k E l O) j := by
  set O' := reflectSlab l O
  have hO' : IsBoundedOpenSlab k l O' := EndOperators.isBoundedOpenSlab_reflect hO
  have hS0 : sectionAt O' 0 = sectionAt O l := by ext y; simp [O', sectionAt, reflectSlab]
  have hSl : sectionAt O' l = sectionAt O 0 := by ext y; simp [O', sectionAt, reflectSlab]
  have hS0_open : IsOpen (sectionAt O 0) := (EndOperators.sectionAt_isOpen_and_finite hO ⟨le_rfl, hl.le⟩).1
  have hSl_open : IsOpen (sectionAt O l) := (EndOperators.sectionAt_isOpen_and_finite hO ⟨hl.le, le_rfl⟩).1
  let e0 : L2Section k (sectionAt O' 0) →L[ℝ] L2Section k (sectionAt O l) :=
    inclusionL2 hS0.subset
  let e0Inv : L2Section k (sectionAt O l) →L[ℝ] L2Section k (sectionAt O' 0) :=
    inclusionL2 hS0.symm.subset
  let el : L2Section k (sectionAt O' l) →L[ℝ] L2Section k (sectionAt O 0) :=
    inclusionL2 hSl.subset
  let elInv : L2Section k (sectionAt O 0) →L[ℝ] L2Section k (sectionAt O' l) :=
    inclusionL2 hSl.symm.subset
  have hnorm_inc : ∀ {S₁ S₂ : Set (Euc k)} (h : S₁ ⊆ S₂), ‖inclusionL2 h‖ ≤ 1 := fun h =>
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
      rw [one_mul]; exact le_rfl
  set T := transmissionOp k E l O
  set T' := transmissionOp k E l O'
  have hadj_eq : el.comp (T'.comp e0Inv) = T.adjoint := by
    refine EndOperators.clm_ext_on_testFnPlane hSl_open fun g => ?_
    -- Show equality in L²(S_0) by testing against every f ∈ C_c^∞(S_0)!
    set z : L2Section k (sectionAt O 0) := (el.comp (T'.comp e0Inv)) (toL2Section g) - T.adjoint (toL2Section g)
    suffices hz0 : z = 0 from sub_eq_zero.mp hz0
    have horth_f : ∀ f : TestFnPlane k (sectionAt O 0), ⟪toL2Section f, z⟫ = 0 := by
      intro f
      dsimp only [z]
      rw [inner_sub_right, ContinuousLinearMap.adjoint_inner_right]
      have hpair : ⟪toL2Section g, T (toL2Section f)⟫ =
          ⟪toL2Section (⟨f.toFun, f.contDiff, f.hasCompactSupport, fun y hy => by
              simpa [O', sectionAt, reflectSlab] using f.tsupport_subset hy⟩ :
              TestFnPlane k (sectionAt O' l)),
            T' (toL2Section (⟨g.toFun, g.contDiff, g.hasCompactSupport, fun y hy => by
              simpa [O', sectionAt, reflectSlab] using g.tsupport_subset hy⟩ :
              TestFnPlane k (sectionAt O' 0)))⟫ :=
        (EndOperators.lemma_2_1 hk hl hE hO).2.2 f g
      have he0_g : e0Inv (toL2Section g) = toL2Section
          (⟨g.toFun, g.contDiff, g.hasCompactSupport, fun y hy => by
            simpa [O', sectionAt, reflectSlab] using g.tsupport_subset hy⟩ :
            TestFnPlane k (sectionAt O' 0)) := by
        apply Subtype.ext; rfl
      have hinner_el : ⟪toL2Section f, el (T' (e0Inv (toL2Section g)))⟫ =
          ⟪toL2Section (⟨f.toFun, f.contDiff, f.hasCompactSupport, fun y hy => by
              simpa [O', sectionAt, reflectSlab] using f.tsupport_subset hy⟩ :
              TestFnPlane k (sectionAt O' l)),
            T' (e0Inv (toL2Section g))⟫ := rfl
      change ⟪toL2Section f, el (T' (e0Inv (toL2Section g)))⟫ - ⟪T (toL2Section f), toL2Section g⟫ = 0
      rw [hinner_el, he0_g, real_inner_comm (toL2Section g) (T (toL2Section f)), hpair, sub_self]
    by_contra hz
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    obtain ⟨f, _, hf⟩ := EndOperators.exists_testFnPlane_approx hS0_open z hz_pos
    have h1 : ‖z‖ ^ 2 = ⟪z - toL2Section f, z⟫ := by
      rw [inner_sub_left, horth_f f, sub_zero, real_inner_self_eq_norm_sq]
    have h2 : ‖z‖ ^ 2 ≤ ‖z - toL2Section f‖ * ‖z‖ := by
      rw [h1]; exact (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    rw [norm_sub_rev z (toL2Section f)] at h2
    nlinarith
  have hT'_eq : T' = elInv.comp (T.adjoint.comp e0) := by
    refine ContinuousLinearMap.ext fun x => Subtype.ext ?_
    have he0_inv : e0Inv (e0 x) = x := Subtype.ext rfl
    have h1 := congrArg (fun (L : L2Section k (sectionAt O l) →L[ℝ] L2Section k (sectionAt O 0)) =>
      (L (e0 x) : L2Plane k)) hadj_eq
    change (T' (e0Inv (e0 x)) : L2Plane k) = (T.adjoint (e0 x) : L2Plane k) at h1
    rw [he0_inv] at h1
    exact h1
  have hle1 : singularValue T' j ≤ singularValue T j := by
    rw [← SingularValuesFinDim.singularValue_adjoint T j, hT'_eq]
    calc singularValue (elInv.comp (T.adjoint.comp e0)) j
        ≤ ‖elInv‖ * singularValue (T.adjoint.comp e0) j := singularValue_ideal_le _ _ _
      _ ≤ 1 * (singularValue T.adjoint j * ‖e0‖) :=
          mul_le_mul (hnorm_inc _) (singularValue_comp_right_le _ _ _) (singularValue_nonneg _ _) zero_le_one
      _ ≤ singularValue T.adjoint j := by
          nlinarith [singularValue_nonneg T.adjoint j, hnorm_inc hS0.subset]
  have hle2 : singularValue T j ≤ singularValue T' j := by
    rw [← SingularValuesFinDim.singularValue_adjoint T j, ← hadj_eq]
    calc singularValue (el.comp (T'.comp e0Inv)) j
        ≤ ‖el‖ * singularValue (T'.comp e0Inv) j := singularValue_ideal_le _ _ _
      _ ≤ 1 * (singularValue T' j * ‖e0Inv‖) :=
          mul_le_mul (hnorm_inc _) (singularValue_comp_right_le _ _ _) (singularValue_nonneg _ _) zero_le_one
      _ ≤ singularValue T' j := by
          nlinarith [singularValue_nonneg T' j, hnorm_inc hS0.symm.subset]
  exact le_antisymm hle1 hle2

/-- **Proof of Theorem 2 (`SlabTransmission.Statements.Theorem_2_Product_Prop`)**! -/
theorem theorem_2_product : SlabTransmission.Statements.Theorem_2_Product_Prop := by
  intro k hk l E hl hE O hO
  have hO' : IsBoundedOpenSlab k l (reflectSlab l O) := EndOperators.isBoundedOpenSlab_reflect hO
  have hlog_eq : ∀ N : ℕ,
      logSingProd (transmissionOp k E l (reflectSlab l O)) N =
        logSingProd (transmissionOp k E l O) N := fun N => by
    unfold logSingProd
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [singularValue_reflectSlab hk hl hE hO j]
  have hsch_eq : ∀ q : ℝ,
      schattenSum (transmissionOp k E l (reflectSlab l O)) q =
        schattenSum (transmissionOp k E l O) q := fun q => by
    unfold schattenSum
    exact tsum_congr fun j => by rw [singularValue_reflectSlab hk hl hE hO j]
  refine ⟨fun N hN => ⟨logSingProd_le_intLogProfileP hk hN hl hE hO,
      intLogProfileP_le_intLogConstProfile hk hl hE hO hN⟩,
    fun q hq => (schattenSum_le_profileP_and_essSup hk hl hE hq hO).2.1,
    fun N hN => ⟨by rw [← hlog_eq N]; exact logSingProd_le_intLogProfileP hk hN hl hE hO',
      intLogProfileP_le_intLogConstProfile hk hl hE hO' hN⟩,
    fun q hq => by rw [← hsch_eq q]; exact (schattenSum_le_profileP_and_essSup hk hl hE hq hO').2.1⟩

/-! ## 7. Proof of Theorem 1 (`Theorem_1_Sum_Prop`) -/

/-- **Proof of Theorem 1 (`SlabTransmission.Statements.Theorem_1_Sum_Prop`)**! -/
theorem theorem_1_sum : SlabTransmission.Statements.Theorem_1_Sum_Prop := by
  intro k hk l E hl hE O hO
  refine ⟨EndOperators.existsUnique_isTransmissionOperator hk hl hE hO,
    EndOperators.transmissionOp_isCompact hk hl hE hO,
    fun {q} hq => ?_⟩
  have h := schattenSum_le_profileP_and_essSup hk hl hE hq hO
  exact ⟨h.1, h.2.2⟩

end SlabTransmission.VolumeBound
end
