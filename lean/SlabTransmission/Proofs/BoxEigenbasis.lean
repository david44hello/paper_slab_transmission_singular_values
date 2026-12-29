-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SlabTransmission.Proofs.EndPositivity
public import SlabTransmission.Proofs.FreeSlab
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section

open MeasureTheory Set Filter Topology Real Classical
open scoped ENNReal ContDiff RealInnerProductSpace

noncomputable section

namespace SlabTransmission.BoxEigenbasis

open SlabTransmission.EndComparison SlabTransmission.EndPositivity SlabTransmission.FreeSlab

/-! ## 1. Free-slab vertical propagator `sFunc E l t r` -/

/-- Free-slab vertical propagator `s_l(t, r)`:
`sin((l - t) z) / sin(l z)` for `r² < E` (`z = √(E - r²)`),
`(l - t) / l` for `r² = E`,
and `sinh((l - t) u) / sinh(l u)` for `r² > E` (`u = √(r² - E)`). -/
def sFunc (E l t r : ℝ) : ℝ :=
  if r ^ 2 < E then
    let z := Real.sqrt (E - r ^ 2)
    Real.sin ((l - t) * z) / Real.sin (l * z)
  else if r ^ 2 = E then
    (l - t) / l
  else
    let u := Real.sqrt (r ^ 2 - E)
    Real.sinh ((l - t) * u) / Real.sinh (l * u)

lemma sFunc_zero {E l r : ℝ} (hl : 0 < l) (hE : E < Real.pi ^ 2 / l ^ 2) :
    sFunc E l 0 r = 1 := by
  unfold sFunc
  split_ifs with hlt heq
  · set z := Real.sqrt (E - r ^ 2)
    have hz_pos : 0 < z := Real.sqrt_pos.mpr (sub_pos.mpr hlt)
    have hz_lt : z < Real.pi / l := by
      have hsq : E - r ^ 2 < (Real.pi / l) ^ 2 := by
        rw [div_pow]; linarith [sq_nonneg r]
      have h1 := Real.sqrt_lt_sqrt (sub_nonneg.mpr hlt.le) hsq
      rwa [Real.sqrt_sq (div_nonneg Real.pi_pos.le hl.le)] at h1
    have hlz_pos : 0 < l * z := mul_pos hl hz_pos
    have hlz_lt : l * z < Real.pi := by
      have := (lt_div_iff₀' hl).mp hz_lt; linarith
    have hsin_ne : Real.sin (l * z) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hlz_pos hlz_lt).ne'
    simp [div_self hsin_ne]
  · simp [div_self hl.ne']
  · set u := Real.sqrt (r ^ 2 - E)
    have hu_pos : 0 < u := Real.sqrt_pos.mpr (by
      have : E < r ^ 2 := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
      linarith)
    have hsinh_ne : Real.sinh (l * u) ≠ 0 := (Real.sinh_pos_iff.mpr (mul_pos hl hu_pos)).ne'
    simp [div_self hsinh_ne]

lemma sFunc_top (E l r : ℝ) : sFunc E l l r = 0 := by
  unfold sFunc; split_ifs <;> simp

lemma sFunc_nonneg {E l t r : ℝ} (hl : 0 < l) (hE : E < Real.pi ^ 2 / l ^ 2)
    (ht0 : 0 ≤ t) (htl : t ≤ l) : 0 ≤ sFunc E l t r := by
  unfold sFunc
  split_ifs with hlt heq
  · set z := Real.sqrt (E - r ^ 2)
    have hz_pos : 0 < z := Real.sqrt_pos.mpr (sub_pos.mpr hlt)
    have hz_lt : z < Real.pi / l := by
      have hsq : E - r ^ 2 < (Real.pi / l) ^ 2 := by rw [div_pow]; linarith [sq_nonneg r]
      have h1 := Real.sqrt_lt_sqrt (sub_nonneg.mpr hlt.le) hsq
      rwa [Real.sqrt_sq (div_nonneg Real.pi_pos.le hl.le)] at h1
    have hlz_pos : 0 < l * z := mul_pos hl hz_pos
    have hlz_lt : l * z < Real.pi := by have := (lt_div_iff₀' hl).mp hz_lt; linarith
    have hden : 0 < Real.sin (l * z) := Real.sin_pos_of_pos_of_lt_pi hlz_pos hlz_lt
    have hnum : 0 ≤ Real.sin ((l - t) * z) := by
      refine Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (by linarith) hz_pos.le) ?_
      calc (l - t) * z ≤ l * z := mul_le_mul_of_nonneg_right (by linarith) hz_pos.le
        _ ≤ Real.pi := hlz_lt.le
    exact div_nonneg hnum hden.le
  · exact div_nonneg (by linarith) hl.le
  · set u := Real.sqrt (r ^ 2 - E)
    have hu_pos : 0 < u := Real.sqrt_pos.mpr (by
      have : E < r ^ 2 := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
      linarith)
    have hden : 0 < Real.sinh (l * u) := Real.sinh_pos_iff.mpr (mul_pos hl hu_pos)
    have hnum : 0 ≤ Real.sinh ((l - t) * u) :=
      Real.sinh_nonneg_iff.mpr (mul_nonneg (by linarith) hu_pos.le)
    exact div_nonneg hnum hden.le

lemma contDiff_sFunc (E l r : ℝ) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun t => sFunc E l t r) := by
  unfold sFunc
  split_ifs
  · exact (Real.contDiff_sin.comp ((contDiff_const.sub contDiff_id).mul contDiff_const)).div_const _
  · exact (contDiff_const.sub contDiff_id).div_const _
  · exact (Real.contDiff_sinh.comp ((contDiff_const.sub contDiff_id).mul contDiff_const)).div_const _

/-- First derivative of `t ↦ sFunc E l t r`. -/
lemma hasDerivAt_sFunc (E l t r : ℝ) :
    HasDerivAt (fun s => sFunc E l s r)
      (if r ^ 2 < E then
        let z := Real.sqrt (E - r ^ 2);
        -(z * Real.cos ((l - t) * z)) / Real.sin (l * z)
      else if r ^ 2 = E then
        -(1 / l)
      else
        let u := Real.sqrt (r ^ 2 - E);
        -(u * Real.cosh ((l - t) * u)) / Real.sinh (l * u)) t := by
  unfold sFunc
  split_ifs with hlt heq
  · set z := Real.sqrt (E - r ^ 2)
    have h1 : HasDerivAt (fun s => (l - s) * z) (-z) t := by
      simpa using ((hasDerivAt_id t).const_sub l).mul_const z
    have h2 : HasDerivAt (fun s => Real.sin ((l - s) * z)) (Real.cos ((l - t) * z) * (-z)) t :=
      (Real.hasDerivAt_sin _).comp t h1
    simpa [mul_neg, neg_div, mul_comm] using h2.div_const (Real.sin (l * z))
  · have h1 : HasDerivAt (fun s => (l - s) / l) ((-1) / l) t :=
      ((hasDerivAt_id t).const_sub l).div_const l
    simpa [neg_div] using h1
  · set u := Real.sqrt (r ^ 2 - E)
    have h1 : HasDerivAt (fun s => (l - s) * u) (-u) t := by
      simpa using ((hasDerivAt_id t).const_sub l).mul_const u
    have h2 : HasDerivAt (fun s => Real.sinh ((l - s) * u)) (Real.cosh ((l - t) * u) * (-u)) t :=
      (Real.hasDerivAt_sinh _).comp t h1
    simpa [mul_neg, neg_div, mul_comm] using h2.div_const (Real.sinh (l * u))

/-- At `t = l`, the inward normal derivative `-∂_t sFunc(l, r)` equals `gFunc E l r`! -/
lemma hasDerivAt_sFunc_top (E l r : ℝ) :
    HasDerivAt (fun s => sFunc E l s r) (-gFunc E l r) l := by
  have h := hasDerivAt_sFunc E l l r
  convert h using 1
  unfold gFunc
  split_ifs <;> simp [neg_div]

/-- Second derivative ODE: `∂_t² sFunc E l t r = (r² - E) * sFunc E l t r`. -/
lemma deriv_deriv_sFunc (E l t r : ℝ) :
    deriv (deriv (fun s => sFunc E l s r)) t = (r ^ 2 - E) * sFunc E l t r := by
  have hfun : deriv (fun s => sFunc E l s r) = fun s =>
      if r ^ 2 < E then
        let z := Real.sqrt (E - r ^ 2);
        -(z * Real.cos ((l - s) * z)) / Real.sin (l * z)
      else if r ^ 2 = E then
        -(1 / l)
      else
        let u := Real.sqrt (r ^ 2 - E);
        -(u * Real.cosh ((l - s) * u)) / Real.sinh (l * u) := by
    ext s; exact (hasDerivAt_sFunc E l s r).deriv
  rw [hfun]
  unfold sFunc
  split_ifs with hlt heq
  · set z := Real.sqrt (E - r ^ 2)
    have hz2 : z ^ 2 = E - r ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hlt.le)
    have h1 : HasDerivAt (fun s => (l - s) * z) (-z) t := by
      simpa using ((hasDerivAt_id t).const_sub l).mul_const z
    have h2 : HasDerivAt (fun s => Real.cos ((l - s) * z)) (-Real.sin ((l - t) * z) * (-z)) t :=
      (Real.hasDerivAt_cos _).comp t h1
    have h3 : HasDerivAt (fun s => -(z * Real.cos ((l - s) * z)) / Real.sin (l * z))
        (-(z * (-Real.sin ((l - t) * z) * (-z))) / Real.sin (l * z)) t :=
      ((h2.const_mul z).neg).div_const (Real.sin (l * z))
    rw [h3.deriv]
    have hring : -(z * (-Real.sin ((l - t) * z) * (-z))) = -(z ^ 2) * Real.sin ((l - t) * z) := by ring
    rw [hring, hz2]; ring
  · rw [deriv_const, heq, sub_self, zero_mul]
  · set u := Real.sqrt (r ^ 2 - E)
    have hu2 : u ^ 2 = r ^ 2 - E := Real.sq_sqrt (by
      have : E < r ^ 2 := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq); linarith)
    have h1 : HasDerivAt (fun s => (l - s) * u) (-u) t := by
      simpa using ((hasDerivAt_id t).const_sub l).mul_const u
    have h2 : HasDerivAt (fun s => Real.cosh ((l - s) * u)) (Real.sinh ((l - t) * u) * (-u)) t :=
      (Real.hasDerivAt_cosh _).comp t h1
    have h3 : HasDerivAt (fun s => -(u * Real.cosh ((l - s) * u)) / Real.sinh (l * u))
        (-(u * (Real.sinh ((l - t) * u) * (-u))) / Real.sinh (l * u)) t :=
      ((h2.const_mul u).neg).div_const (Real.sinh (l * u))
    rw [h3.deriv]
    have hring : -(u * (Real.sinh ((l - t) * u) * (-u))) = u ^ 2 * Real.sinh ((l - t) * u) := by ring
    rw [hring, hu2]; ring

/-- Uniform bound on `sFunc E l t r` for `t ∈ [0, l]` and `r ≥ 0`. -/
lemma sFunc_le_const {E l : ℝ} (hl : 0 < l) (hE : E < Real.pi ^ 2 / l ^ 2) :
    ∃ C > 0, ∀ t ∈ Set.Icc (0 : ℝ) l, ∀ r : ℝ, sFunc E l t r ≤ C := by
  by_cases hEpos : 0 < E
  · set z₀ := Real.sqrt E
    have hz₀_pos : 0 < z₀ := Real.sqrt_pos.mpr hEpos
    have hz₀_lt : z₀ < Real.pi / l := by
      have h1 := Real.sqrt_lt_sqrt hEpos.le hE
      rwa [Real.sqrt_div (sq_nonneg Real.pi), Real.sqrt_sq Real.pi_pos.le, Real.sqrt_sq hl.le] at h1
    have hlz₀_pos : 0 < l * z₀ := mul_pos hl hz₀_pos
    have hlz₀_lt : l * z₀ < Real.pi := by have := (lt_div_iff₀' hl).mp hz₀_lt; linarith
    -- For r² < E, z ∈ (0, z₀], sin(l z) ≥ (l z / (l z₀)) * sin(l z₀) by concavity of sin on [0, π]!
    -- Even simpler: sin((l-t)z)/sin(lz) ≤ l z / sin(l z) ≤ l z₀ / sin(l z₀) (since x/sin(x) is increasing on (0, π))!
    -- Wait: for 0 < x ≤ y < π, sin(x)/x ≥ sin(y)/y is concavity of sin on [0, π]:
    -- sin(x) = sin((x/y)*y + (1 - x/y)*0) ≥ (x/y) sin(y)!
    -- So sin((l-t)z) ≤ (l-t)z ≤ lz, hence sin((l-t)z) / sin(lz) ≤ lz / ((z/z₀) sin(lz₀)) = l z₀ / sin(l z₀)!
    have hsin_pos : 0 < Real.sin (l * z₀) := Real.sin_pos_of_pos_of_lt_pi hlz₀_pos hlz₀_lt
    refine ⟨max 1 (l * z₀ / Real.sin (l * z₀)), lt_of_lt_of_le one_pos (le_max_left _ _), fun t ht r => ?_⟩
    unfold sFunc
    split_ifs with hlt heq
    · set z := Real.sqrt (E - r ^ 2)
      have hz_pos : 0 < z := Real.sqrt_pos.mpr (sub_pos.mpr hlt)
      have hz_le : z ≤ z₀ := Real.sqrt_le_sqrt (by linarith [sq_nonneg r])
      have hconc : (z / z₀) * Real.sin (l * z₀) ≤ Real.sin (l * z) := by
        have h1 := strictConcaveOn_sin_Icc.concaveOn.2
          (show (0 : ℝ) ∈ Set.Icc 0 Real.pi from ⟨le_rfl, Real.pi_pos.le⟩)
          (show l * z₀ ∈ Set.Icc 0 Real.pi from ⟨hlz₀_pos.le, hlz₀_lt.le⟩)
          (show 0 ≤ 1 - z / z₀ by rw [sub_nonneg, div_le_one hz₀_pos]; exact hz_le)
          (show 0 ≤ z / z₀ by positivity)
          (by ring)
        have hcomb : (1 - z / z₀) * 0 + (z / z₀) * (l * z₀) = l * z := by field_simp; ring
        rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hcomb, Real.sin_zero, mul_zero, zero_add] at h1
        exact h1
      have hden_pos : 0 < Real.sin (l * z) := lt_of_lt_of_le (mul_pos (div_pos hz_pos hz₀_pos) hsin_pos) hconc
      have hnum_le : Real.sin ((l - t) * z) ≤ l * z := by
        calc Real.sin ((l - t) * z) ≤ (l - t) * z := Real.sin_le (mul_nonneg (by linarith [ht.2]) hz_pos.le)
          _ ≤ l * z := mul_le_mul_of_nonneg_right (by linarith [ht.1]) hz_pos.le
      calc Real.sin ((l - t) * z) / Real.sin (l * z)
          ≤ (l * z) / ((z / z₀) * Real.sin (l * z₀)) :=
            div_le_div₀ (mul_nonneg hl.le hz_pos.le) hnum_le (mul_pos (div_pos hz_pos hz₀_pos) hsin_pos) hconc
        _ = l * z₀ / Real.sin (l * z₀) := by field_simp
        _ ≤ max 1 (l * z₀ / Real.sin (l * z₀)) := le_max_right _ _
    · have h1 : (l - t) / l ≤ 1 := (div_le_one hl).mpr (by linarith [ht.1])
      exact h1.trans (le_max_left _ _)
    · set u := Real.sqrt (r ^ 2 - E)
      have hu_pos : 0 < u := Real.sqrt_pos.mpr (by
        have : E < r ^ 2 := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq); linarith)
      have hden_pos : 0 < Real.sinh (l * u) := Real.sinh_pos_iff.mpr (mul_pos hl hu_pos)
      have hle : Real.sinh ((l - t) * u) ≤ Real.sinh (l * u) :=
        Real.sinh_le_sinh.mpr (mul_le_mul_of_nonneg_right (by linarith [ht.1]) hu_pos.le)
      exact ((div_le_one hden_pos).mpr hle).trans (le_max_left _ _)
  · refine ⟨1, one_pos, fun t ht r => ?_⟩
    unfold sFunc
    split_ifs with hlt heq
    · linarith [sq_nonneg r]
    · exact (div_le_one hl).mpr (by linarith [ht.1])
    · set u := Real.sqrt (r ^ 2 - E)
      have hu_pos : 0 < u := Real.sqrt_pos.mpr (by
        have : E < r ^ 2 := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq); linarith)
      have hden_pos : 0 < Real.sinh (l * u) := Real.sinh_pos_iff.mpr (mul_pos hl hu_pos)
      exact (div_le_one hden_pos).mpr
        (Real.sinh_le_sinh.mpr (mul_le_mul_of_nonneg_right (by linarith [ht.1]) hu_pos.le))

/-! ## 2. Product sine eigenbasis on an open box `openBox a b` -/

/-- `L²`-normalized product sine eigenfunction `φ_j` on `openBox a b` (`j : Fin k → ℕ` encodes
frequencies `j i + 1 ≥ 1`). -/
def boxSine {k : ℕ} (a b : Fin k → ℝ) (j : Fin k → ℕ) (y : Euc k) : ℝ :=
  ∏ i : Fin k, Real.sqrt (2 / (b i - a i)) *
    Real.sin (Real.pi * ((j i + 1 : ℕ) : ℝ) * (y i - a i) / (b i - a i))

/-- Frequency modulus `r_j = √(∑_i (π (j_i + 1) / (b_i - a_i))²)` of `boxSine a b j`. -/
def boxFreq {k : ℕ} (a b : Fin k → ℝ) (j : Fin k → ℕ) : ℝ :=
  Real.sqrt (∑ i : Fin k, (Real.pi * ((j i + 1 : ℕ) : ℝ) / (b i - a i)) ^ 2)

lemma boxFreq_nonneg {k : ℕ} (a b : Fin k → ℝ) (j : Fin k → ℕ) :
    0 ≤ boxFreq a b j := Real.sqrt_nonneg _

lemma boxFreq_sq {k : ℕ} (a b : Fin k → ℝ) (j : Fin k → ℕ) :
    (boxFreq a b j) ^ 2 = ∑ i : Fin k, (Real.pi * ((j i + 1 : ℕ) : ℝ) / (b i - a i)) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- 1D sine orthonormality on `(a, b)`:
`∫ x in a..b, (2 / (b - a)) * sin(π m (x - a) / (b - a)) * sin(π n (x - a) / (b - a)) = δ_{mn}`
for positive integers `m, n ≥ 1`. -/
lemma integral_sine_1d_ortho {a b : ℝ} (hab : a < b) (m n : ℕ) :
    ∫ x in a..b,
      (Real.sqrt (2 / (b - a)) * Real.sin (Real.pi * ((m + 1 : ℕ) : ℝ) * (x - a) / (b - a))) *
      (Real.sqrt (2 / (b - a)) * Real.sin (Real.pi * ((n + 1 : ℕ) : ℝ) * (x - a) / (b - a))) =
    if m = n then 1 else 0 := by
  set L := b - a
  have hL : 0 < L := sub_pos.mpr hab
  have hsq : Real.sqrt (2 / L) * Real.sqrt (2 / L) = 2 / L := Real.mul_self_sqrt (by positivity)
  have hrew : (fun x : ℝ =>
      (Real.sqrt (2 / L) * Real.sin (Real.pi * ((m + 1 : ℕ) : ℝ) * (x - a) / L)) *
      (Real.sqrt (2 / L) * Real.sin (Real.pi * ((n + 1 : ℕ) : ℝ) * (x - a) / L))) =
      fun x => (1 / L) * (Real.cos (Real.pi * (((m + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ)) * (x - a) / L) -
        Real.cos (Real.pi * (((m + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ)) * (x - a) / L)) := by
    ext x
    have hprod : 2 * (Real.sin (Real.pi * ((m + 1 : ℕ) : ℝ) * (x - a) / L) *
        Real.sin (Real.pi * ((n + 1 : ℕ) : ℝ) * (x - a) / L)) =
        Real.cos (Real.pi * ((m + 1 : ℕ) : ℝ) * (x - a) / L - Real.pi * ((n + 1 : ℕ) : ℝ) * (x - a) / L) -
        Real.cos (Real.pi * ((m + 1 : ℕ) : ℝ) * (x - a) / L + Real.pi * ((n + 1 : ℕ) : ℝ) * (x - a) / L) := by
      rw [Real.cos_sub, Real.cos_add]; ring
    have ha1 : Real.pi * ((m + 1 : ℕ) : ℝ) * (x - a) / L - Real.pi * ((n + 1 : ℕ) : ℝ) * (x - a) / L =
        Real.pi * (((m + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ)) * (x - a) / L := by ring
    have ha2 : Real.pi * ((m + 1 : ℕ) : ℝ) * (x - a) / L + Real.pi * ((n + 1 : ℕ) : ℝ) * (x - a) / L =
        Real.pi * (((m + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ)) * (x - a) / L := by ring
    rw [ha1, ha2] at hprod
    have hstep : (Real.sqrt (2 / L) * Real.sin (Real.pi * ((m + 1 : ℕ) : ℝ) * (x - a) / L)) *
        (Real.sqrt (2 / L) * Real.sin (Real.pi * ((n + 1 : ℕ) : ℝ) * (x - a) / L)) =
        (Real.sqrt (2 / L) * Real.sqrt (2 / L)) *
          (Real.sin (Real.pi * ((m + 1 : ℕ) : ℝ) * (x - a) / L) *
           Real.sin (Real.pi * ((n + 1 : ℕ) : ℝ) * (x - a) / L)) := by ring
    rw [hstep, hsq]
    rw [show (2 / L) * (Real.sin (Real.pi * ((m + 1 : ℕ) : ℝ) * (x - a) / L) *
        Real.sin (Real.pi * ((n + 1 : ℕ) : ℝ) * (x - a) / L)) =
        (1 / L) * (2 * (Real.sin (Real.pi * ((m + 1 : ℕ) : ℝ) * (x - a) / L) *
        Real.sin (Real.pi * ((n + 1 : ℕ) : ℝ) * (x - a) / L))) by ring, hprod]
  rw [hrew, intervalIntegral.integral_const_mul]
  have hcos_int : ∀ c : ℤ, c ≠ 0 →
      ∫ x in a..b, Real.cos (Real.pi * (c : ℝ) * (x - a) / L) = 0 := by
    intro c hc
    have hcR : (c : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc
    have hderiv : ∀ x ∈ Set.uIcc a b,
        HasDerivAt (fun t => (L / (Real.pi * (c : ℝ))) * Real.sin (Real.pi * (c : ℝ) * (t - a) / L))
          (Real.cos (Real.pi * (c : ℝ) * (x - a) / L)) x := fun x _ => by
      have h1 : HasDerivAt (fun t => Real.pi * (c : ℝ) * (t - a) / L) (Real.pi * (c : ℝ) / L) x := by
        have h1' := (((hasDerivAt_id x).sub_const a).const_mul (Real.pi * (c : ℝ))).div_const L
        simpa using h1'
      have h2 := ((Real.hasDerivAt_sin _).comp x h1).const_mul (L / (Real.pi * (c : ℝ)))
      have h2' : HasDerivAt (fun t => (L / (Real.pi * (c : ℝ))) * Real.sin (Real.pi * (c : ℝ) * (t - a) / L))
          ((L / (Real.pi * (c : ℝ))) * (Real.cos (Real.pi * (c : ℝ) * (x - a) / L) * (Real.pi * (c : ℝ) / L))) x := h2
      convert h2' using 1
      field_simp [hL.ne', Real.pi_ne_zero, hcR]
    have hint : IntervalIntegrable (fun x => Real.cos (Real.pi * (c : ℝ) * (x - a) / L)) volume a b :=
      (Real.continuous_cos.comp (((continuous_const.mul (continuous_id.sub continuous_const)).div_const L))).intervalIntegrable a b
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hb_arg : Real.pi * (c : ℝ) * (b - a) / L = (c : ℝ) * Real.pi := by
      dsimp [L]; field_simp [hL.ne']
    rw [hb_arg, Real.sin_int_mul_pi]
    simp
  have hsum_int : ∫ x in a..b, Real.cos (Real.pi * (((m + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ)) * (x - a) / L) = 0 := by
    have h := hcos_int ((m + 1 : ℤ) + (n + 1 : ℤ)) (by omega)
    simpa [Int.cast_add, Int.cast_natCast] using h
  have hint1 : IntervalIntegrable (fun x => Real.cos (Real.pi * (((m + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ)) * (x - a) / L)) volume a b :=
    (Real.continuous_cos.comp ((continuous_const.mul (continuous_id.sub continuous_const)).div_const L)).intervalIntegrable a b
  have hint2 : IntervalIntegrable (fun x => Real.cos (Real.pi * (((m + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ)) * (x - a) / L)) volume a b :=
    (Real.continuous_cos.comp ((continuous_const.mul (continuous_id.sub continuous_const)).div_const L)).intervalIntegrable a b
  rw [intervalIntegral.integral_sub hint1 hint2, hsum_int, sub_zero]
  by_cases hmn : m = n
  · subst hmn
    simp [L, inv_mul_cancel₀ hL.ne']
  · simp only [hmn, ↓reduceIte]
    have h := hcos_int ((m + 1 : ℤ) - (n + 1 : ℤ)) (by omega)
    have hcast : (((m + 1 : ℤ) - (n + 1 : ℤ) : ℤ) : ℝ) = ((m + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) := by
      push_cast; ring
    rw [hcast] at h
    rw [h, mul_zero]

/-! ## 3. Multi-dimensional orthonormality, Fourier decay, and completeness on a box -/

/-- 1D `L²`-normalized sine mode on `(a, b)`. -/
def sine1d (a b : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (2 / (b - a)) * Real.sin (Real.pi * ((n + 1 : ℕ) : ℝ) * (x - a) / (b - a))

lemma boxSine_eq_prod_sine1d {k : ℕ} (a b : Fin k → ℝ) (j : Fin k → ℕ) (y : Euc k) :
    boxSine a b j y = ∏ i : Fin k, sine1d (a i) (b i) (j i) (y i) := rfl

lemma isOpen_openBox {k : ℕ} (a b : Fin k → ℝ) : IsOpen (openBox a b) := by
  have h : openBox a b = ⋂ i : Fin k, {y : Euc k | a i < y i ∧ y i < b i} := by
    ext y; simp [openBox]
  rw [h]
  refine isOpen_iInter_of_finite fun i => ?_
  exact (isOpen_lt continuous_const (EuclideanSpace.proj i).continuous).inter
    (isOpen_lt (EuclideanSpace.proj i).continuous continuous_const)

lemma measurableSet_openBox {k : ℕ} (a b : Fin k → ℝ) : MeasurableSet (openBox a b) :=
  (isOpen_openBox a b).measurableSet

lemma integral_boxSine_mul {k : ℕ} {a b : Fin k → ℝ} (hab : ∀ i, a i < b i)
    (j m : Fin k → ℕ) :
    ∫ y in openBox a b, boxSine a b j y * boxSine a b m y = if j = m then 1 else 0 := by
  rw [← integral_indicator (measurableSet_openBox a b)]
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin k)
  let F : (Fin k → ℝ) → ℝ := fun x =>
    ∏ i : Fin k, (Set.Ioo (a i) (b i)).indicator
      (fun t => sine1d (a i) (b i) (j i) t * sine1d (a i) (b i) (m i) t) (x i)
  have hcomp : (openBox a b).indicator (fun y => boxSine a b j y * boxSine a b m y) =
      F ∘ (MeasurableEquiv.toLp 2 (Fin k → ℝ)).symm := by
    ext y
    simp only [Function.comp_apply, F]
    by_cases hy : y ∈ openBox a b
    · rw [Set.indicator_of_mem hy]
      simp only [boxSine_eq_prod_sine1d, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hi : y i ∈ Set.Ioo (a i) (b i) := hy i
      exact (Set.indicator_of_mem (s := Set.Ioo (a i) (b i)) hi
        (fun t => sine1d (a i) (b i) (j i) t * sine1d (a i) (b i) (m i) t)).symm
    · rw [Set.indicator_of_notMem hy]
      simp only [openBox, Set.mem_setOf_eq, not_forall] at hy
      obtain ⟨i₀, hi₀⟩ := hy
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      exact Set.indicator_of_notMem (s := Set.Ioo (a i₀) (b i₀)) hi₀
        (fun t => sine1d (a i₀) (b i₀) (j i₀) t * sine1d (a i₀) (b i₀) (m i₀) t)
  rw [hcomp]
  change ∫ y : Euc k, F ((MeasurableEquiv.toLp 2 (Fin k → ℝ)).symm y) = _
  rw [hmp.integral_comp']
  change ∫ x : Fin k → ℝ, ∏ i : Fin k, (Set.Ioo (a i) (b i)).indicator
      (fun t => sine1d (a i) (b i) (j i) t * sine1d (a i) (b i) (m i) t) (x i) = _
  rw [MeasureTheory.integral_fintype_prod_volume_eq_prod]
  have hfac : ∀ i : Fin k,
      (∫ t : ℝ, (Set.Ioo (a i) (b i)).indicator
        (fun t => sine1d (a i) (b i) (j i) t * sine1d (a i) (b i) (m i) t) t) =
      if j i = m i then 1 else 0 := fun i => by
    rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (hab i).le]
    exact integral_sine_1d_ortho (hab i) (j i) (m i)
  simp_rw [hfac]
  by_cases hjm : j = m
  · subst hjm; simp
  · rw [if_neg hjm]
    have hex : ∃ i, j i ≠ m i := by
      by_contra hall; push Not at hall; exact hjm (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (if_neg hi₀)

/-- Box sine Fourier coefficient `c_j(f) = ∫_{openBox a b} f(y) φ_j(y) dy`. -/
def boxCoeff {k : ℕ} (a b : Fin k → ℝ) (f : Euc k → ℝ) (j : Fin k → ℕ) : ℝ :=
  ∫ y in openBox a b, f y * boxSine a b j y

lemma abs_sine1d_le {a b : ℝ} (n : ℕ) (x : ℝ) :
    |sine1d a b n x| ≤ Real.sqrt (2 / (b - a)) := by
  unfold sine1d
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_sin_le_one _)

private lemma finset_prod_le_prod_nn {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    refine mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

lemma abs_boxSine_le {k : ℕ} (a b : Fin k → ℝ) (j : Fin k → ℕ) (y : Euc k) :
    |boxSine a b j y| ≤ ∏ i : Fin k, Real.sqrt (2 / (b i - a i)) := by
  rw [boxSine_eq_prod_sine1d, Finset.abs_prod]
  exact finset_prod_le_prod_nn Finset.univ _ _ (fun i _ => abs_nonneg _)
    (fun i _ => abs_sine1d_le (j i) (y i))

lemma contDiff_sine1d (a b : ℝ) (n : ℕ) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (sine1d a b n) :=
  contDiff_const.mul (Real.contDiff_sin.comp
    ((contDiff_const.mul (contDiff_id.sub contDiff_const)).div_const _))

lemma contDiff_boxSine {k : ℕ} (a b : Fin k → ℝ) (j : Fin k → ℕ) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (boxSine a b j) := by
  have h : ∀ s : Finset (Fin k),
      ContDiff ℝ (∞ : WithTop ℕ∞) (fun y : Euc k => ∏ i ∈ s, sine1d (a i) (b i) (j i) (y i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [contDiff_const]
    | @insert i s hi ih =>
      have hproj : ContDiff ℝ (∞ : WithTop ℕ∞) (fun y : Euc k => y i) :=
        (EuclideanSpace.proj i : Euc k →L[ℝ] ℝ).contDiff
      have h1 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun y : Euc k => sine1d (a i) (b i) (j i) (y i)) :=
        (contDiff_sine1d (a i) (b i) (j i)).comp hproj
      convert h1.mul ih using 1
      ext y; simp [Finset.prod_insert hi]
  exact h Finset.univ

lemma hasDerivAt_sine1d (a b : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (sine1d a b n)
      (Real.sqrt (2 / (b - a)) * (Real.pi * ((n + 1 : ℕ) : ℝ) / (b - a)) *
        Real.cos (Real.pi * ((n + 1 : ℕ) : ℝ) * (x - a) / (b - a))) x := by
  unfold sine1d
  have h1 : HasDerivAt (fun t => Real.pi * ((n + 1 : ℕ) : ℝ) * (t - a) / (b - a))
      (Real.pi * ((n + 1 : ℕ) : ℝ) / (b - a)) x := by
    have h1' := (((hasDerivAt_id x).sub_const a).const_mul (Real.pi * ((n + 1 : ℕ) : ℝ))).div_const (b - a)
    simpa using h1'
  have h2 : HasDerivAt (fun t => Real.sqrt (2 / (b - a)) * Real.sin (Real.pi * ((n + 1 : ℕ) : ℝ) * (t - a) / (b - a)))
      (Real.sqrt (2 / (b - a)) * (Real.cos (Real.pi * ((n + 1 : ℕ) : ℝ) * (x - a) / (b - a)) *
        (Real.pi * ((n + 1 : ℕ) : ℝ) / (b - a)))) x :=
    ((Real.hasDerivAt_sin _).comp x h1).const_mul (Real.sqrt (2 / (b - a)))
  convert h2 using 1; ring

lemma hasDerivAt_deriv_sine1d (a b : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (deriv (sine1d a b n))
      (-((Real.pi * ((n + 1 : ℕ) : ℝ) / (b - a)) ^ 2) * sine1d a b n x) x := by
  have hfun : deriv (sine1d a b n) = fun t =>
      Real.sqrt (2 / (b - a)) * (Real.pi * ((n + 1 : ℕ) : ℝ) / (b - a)) *
        Real.cos (Real.pi * ((n + 1 : ℕ) : ℝ) * (t - a) / (b - a)) := by
    ext t; exact (hasDerivAt_sine1d a b n t).deriv
  rw [hfun]
  have h1 : HasDerivAt (fun t => Real.pi * ((n + 1 : ℕ) : ℝ) * (t - a) / (b - a))
      (Real.pi * ((n + 1 : ℕ) : ℝ) / (b - a)) x := by
    have h1' := (((hasDerivAt_id x).sub_const a).const_mul (Real.pi * ((n + 1 : ℕ) : ℝ))).div_const (b - a)
    simpa using h1'
  have h2 : HasDerivAt (fun t => Real.sqrt (2 / (b - a)) * (Real.pi * ((n + 1 : ℕ) : ℝ) / (b - a)) *
        Real.cos (Real.pi * ((n + 1 : ℕ) : ℝ) * (t - a) / (b - a)))
      (Real.sqrt (2 / (b - a)) * (Real.pi * ((n + 1 : ℕ) : ℝ) / (b - a)) *
        (-Real.sin (Real.pi * ((n + 1 : ℕ) : ℝ) * (x - a) / (b - a)) * (Real.pi * ((n + 1 : ℕ) : ℝ) / (b - a)))) x :=
    ((Real.hasDerivAt_cos _).comp x h1).const_mul
      (Real.sqrt (2 / (b - a)) * (Real.pi * ((n + 1 : ℕ) : ℝ) / (b - a)))
  convert h2 using 1
  unfold sine1d; ring

lemma fderiv_boxSine_single {k : ℕ} (a b : Fin k → ℝ) (j : Fin k → ℕ) (i : Fin k) (y : Euc k) :
    fderiv ℝ (boxSine a b j) y (EuclideanSpace.single i 1) =
      deriv (sine1d (a i) (b i) (j i)) (y i) *
        ∏ m ∈ Finset.univ.erase i, sine1d (a m) (b m) (j m) (y m) := by
  have hdiff : DifferentiableAt ℝ (boxSine a b j) y :=
    ((contDiff_boxSine a b j).of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).differentiable one_ne_zero y
  have hline : HasDerivAt (fun s : ℝ => boxSine a b j (y + s • EuclideanSpace.single i 1))
      (fderiv ℝ (boxSine a b j) y (EuclideanSpace.single i 1)) 0 := by
    have hpath : HasDerivAt (fun s : ℝ => y + s • EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single i 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add y
    have hfd : HasFDerivAt (boxSine a b j) (fderiv ℝ (boxSine a b j) y)
        (y + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) := by
      simpa using hdiff.hasFDerivAt
    exact hfd.comp_hasDerivAt (0 : ℝ) hpath
  have hpath_eq : (fun s : ℝ => boxSine a b j (y + s • EuclideanSpace.single i 1)) =
      fun s => sine1d (a i) (b i) (j i) (y i + s) *
        ∏ m ∈ Finset.univ.erase i, sine1d (a m) (b m) (j m) (y m) := by
    ext s
    rw [boxSine_eq_prod_sine1d, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    congr 1
    · simp [EuclideanSpace.single, Pi.single_apply]
    · refine Finset.prod_congr rfl fun m hm => ?_
      have hmi : m ≠ i := (Finset.mem_erase.mp hm).1
      simp [EuclideanSpace.single, Pi.single_apply, hmi]
  have hline2 : HasDerivAt (fun s : ℝ => sine1d (a i) (b i) (j i) (y i + s) *
      ∏ m ∈ Finset.univ.erase i, sine1d (a m) (b m) (j m) (y m))
      (deriv (sine1d (a i) (b i) (j i)) (y i) *
        ∏ m ∈ Finset.univ.erase i, sine1d (a m) (b m) (j m) (y m)) 0 := by
    have hlin : HasDerivAt (fun s : ℝ => y i + s) 1 (0 : ℝ) := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (y i)
    have hsd : HasDerivAt (sine1d (a i) (b i) (j i)) (deriv (sine1d (a i) (b i) (j i)) (y i)) (y i + 0) := by
      rw [add_zero, (hasDerivAt_sine1d (a i) (b i) (j i) (y i)).deriv]
      exact hasDerivAt_sine1d (a i) (b i) (j i) (y i)
    have h1 := hsd.comp (0 : ℝ) hlin
    rw [mul_one] at h1
    exact h1.mul_const _
  rw [hpath_eq] at hline
  exact hline.unique hline2

lemma lapPlane_boxSine {k : ℕ} (a b : Fin k → ℝ) (j : Fin k → ℕ) (y : Euc k) :
    lapPlane (boxSine a b j) y = -(boxFreq a b j) ^ 2 * boxSine a b j y := by
  unfold lapPlane
  have hterm : ∀ i : Fin k,
      fderiv ℝ (fun z => fderiv ℝ (boxSine a b j) z (EuclideanSpace.single i 1)) y
        (EuclideanSpace.single i 1) =
      -((Real.pi * ((j i + 1 : ℕ) : ℝ) / (b i - a i)) ^ 2) * boxSine a b j y := by
    intro i
    have hf1 : ContDiff ℝ (1 : WithTop ℕ∞)
        (fun z => fderiv ℝ (boxSine a b j) z (EuclideanSpace.single i 1)) :=
      (((contDiff_boxSine a b j).of_le (show (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).fderiv_right
        (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const
    have hdiff := hf1.differentiable one_ne_zero y
    have hline : HasDerivAt (fun s : ℝ => fderiv ℝ (boxSine a b j)
        (y + s • EuclideanSpace.single i 1) (EuclideanSpace.single i 1))
        (fderiv ℝ (fun z => fderiv ℝ (boxSine a b j) z (EuclideanSpace.single i 1)) y
          (EuclideanSpace.single i 1)) 0 := by
      have hpath : HasDerivAt (fun s : ℝ => y + s • EuclideanSpace.single i (1 : ℝ))
          (EuclideanSpace.single i 1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add y
      have hfd : HasFDerivAt (fun z => fderiv ℝ (boxSine a b j) z (EuclideanSpace.single i 1))
          (fderiv ℝ (fun z => fderiv ℝ (boxSine a b j) z (EuclideanSpace.single i 1)) y)
          (y + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) := by
        simpa using hdiff.hasFDerivAt
      exact hfd.comp_hasDerivAt (0 : ℝ) hpath
    have hpath_eq : (fun s : ℝ => fderiv ℝ (boxSine a b j)
        (y + s • EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) =
        fun s => deriv (sine1d (a i) (b i) (j i)) (y i + s) *
          ∏ m ∈ Finset.univ.erase i, sine1d (a m) (b m) (j m) (y m) := by
      ext s
      rw [fderiv_boxSine_single]
      congr 1
      · simp [EuclideanSpace.single, Pi.single_apply]
      · refine Finset.prod_congr rfl fun m hm => ?_
        have hmi : m ≠ i := (Finset.mem_erase.mp hm).1
        simp [EuclideanSpace.single, Pi.single_apply, hmi]
    have hline2 : HasDerivAt (fun s : ℝ => deriv (sine1d (a i) (b i) (j i)) (y i + s) *
        ∏ m ∈ Finset.univ.erase i, sine1d (a m) (b m) (j m) (y m))
        ((-((Real.pi * ((j i + 1 : ℕ) : ℝ) / (b i - a i)) ^ 2) * sine1d (a i) (b i) (j i) (y i)) *
          ∏ m ∈ Finset.univ.erase i, sine1d (a m) (b m) (j m) (y m)) 0 := by
      have hlin : HasDerivAt (fun s : ℝ => y i + s) 1 (0 : ℝ) := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (y i)
      have hsd : HasDerivAt (deriv (sine1d (a i) (b i) (j i)))
          (-((Real.pi * ((j i + 1 : ℕ) : ℝ) / (b i - a i)) ^ 2) * sine1d (a i) (b i) (j i) (y i)) (y i + 0) := by
        simpa using hasDerivAt_deriv_sine1d (a i) (b i) (j i) (y i)
      have h1 := hsd.comp (0 : ℝ) hlin
      rw [mul_one] at h1
      exact h1.mul_const _
    rw [hpath_eq] at hline
    rw [hline.unique hline2, boxSine_eq_prod_sine1d,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    ring
  simp_rw [hterm]
  rw [← Finset.sum_mul, Finset.sum_neg_distrib, boxFreq_sq]

/-- 1-direction integration by parts on `Euc k` (by translation invariance of Lebesgue measure). -/
lemma ibp_euc_dir {k : ℕ} {v w : Euc k → ℝ}
    (hv : ContDiff ℝ (1 : WithTop ℕ∞) v) (hv_cs : HasCompactSupport v)
    (hw : ContDiff ℝ (1 : WithTop ℕ∞) w) (e : Euc k) :
    ∫ y : Euc k, fderiv ℝ v y e * w y = -(∫ y : Euc k, v y * fderiv ℝ w y e) := by
  have hprod_cd : ContDiff ℝ (1 : WithTop ℕ∞) (fun y => v y * w y) := hv.mul hw
  have hprod_cs : HasCompactSupport (fun y => v y * w y) := hv_cs.mul_right
  have hderiv_eq : ∀ y : Euc k, fderiv ℝ (fun z => v z * w z) y e =
      fderiv ℝ v y e * w y + v y * fderiv ℝ w y e := fun y => by
    have h1 := (hv.differentiable one_ne_zero y).hasFDerivAt.mul
      (hw.differentiable one_ne_zero y).hasFDerivAt
    have h2 : fderiv ℝ (fun z => v z * w z) y = v y • fderiv ℝ w y + w y • fderiv ℝ v y := h1.fderiv
    rw [h2]; simp [mul_comm, add_comm]
  have hzero : ∫ y : Euc k, fderiv ℝ (fun z => v z * w z) y e = 0 := by
    let g : Euc k → ℝ := fun y => v y * w y
    have hg_cd : ContDiff ℝ (1 : WithTop ℕ∞) g := hprod_cd
    have hg_cs : HasCompactSupport g := hprod_cs
    have hI_zero : ∀ h : ℝ, h ≠ 0 → ∫ y : Euc k, h⁻¹ * (g (y + h • e) - g y) = 0 := by
      intro h _
      have hg_int : Integrable g := hg_cd.continuous.integrable_of_hasCompactSupport hg_cs
      have hg_shift : Integrable (fun y => g (y + h • e)) := hg_int.comp_add_right (h • e)
      rw [integral_const_mul, integral_sub hg_shift hg_int, integral_add_right_eq_self g (h • e),
        sub_self, mul_zero]
    have hbound : ∃ M > 0, ∀ y : Euc k, ‖fderiv ℝ g y e‖ ≤ M := by
      have hcont : Continuous (fun y => ‖fderiv ℝ g y e‖) :=
        ((hg_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const).norm
      have hcs : HasCompactSupport (fun y => ‖fderiv ℝ g y e‖) :=
        HasCompactSupport.comp_left (HasCompactSupport.comp_left (hg_cs.fderiv ℝ)
          (g := fun L : Euc k →L[ℝ] ℝ => L e) rfl) norm_zero
      obtain ⟨M, hM⟩ := hcont.bounded_above_of_compact_support hcs
      exact ⟨max M 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun y => by
        have hy := hM y; rw [norm_norm] at hy; exact hy.trans (le_max_left _ _)⟩
    obtain ⟨M, hM_pos, hM⟩ := hbound
    obtain ⟨R, hR⟩ := hg_cs.isBounded.subset_closedBall (0 : Euc k)
    let K := Metric.closedBall (0 : Euc k) (R + ‖e‖ + 1)
    have hK_meas : MeasurableSet K := Metric.isClosed_closedBall.measurableSet
    have hK_fin : volume K < ⊤ := MeasureTheory.measure_closedBall_lt_top
    let dom : Euc k → ℝ := K.indicator (fun _ => M)
    have hdom_int : Integrable dom := (integrableOn_const hK_fin.ne).integrable_indicator hK_meas
    have hseq : Tendsto (fun n : ℕ => ∫ y : Euc k, (((n : ℝ) + 1)) * (g (y + (((n : ℝ) + 1)⁻¹) • e) - g y))
        atTop (𝓝 (∫ y : Euc k, fderiv ℝ g y e)) := by
      refine MeasureTheory.tendsto_integral_of_dominated_convergence dom ?_ hdom_int ?_ ?_
      · intro n
        exact (continuous_const.mul ((hg_cd.continuous.comp (continuous_id.add continuous_const)).sub
          hg_cd.continuous)).aestronglyMeasurable
      · intro n
        refine Eventually.of_forall fun y => ?_
        set h : ℝ := (((n : ℝ) + 1)⁻¹)
        have hh_pos : 0 < h := by positivity
        have hh_le : h ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
        dsimp [dom]
        by_cases hyK : y ∈ K
        · rw [Set.indicator_of_mem hyK]
          have hpath : ∀ s ∈ Set.Icc (0 : ℝ) h,
              HasDerivAt (fun t => g (y + t • e)) (fderiv ℝ g (y + s • e) e) s := fun s _ => by
            have h1 : HasDerivAt (fun t : ℝ => y + t • e) e s := by
              simpa using ((hasDerivAt_id s).smul_const e).const_add y
            exact (hg_cd.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s h1
          have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
            (f := fun t => g (y + t • e)) (f' := fun s => fderiv ℝ g (y + s • e) e)
            (s := Set.Icc 0 h) (C := M)
            (fun s hs => (hpath s hs).hasDerivWithinAt)
            (fun s _ => hM _) (convex_Icc 0 h) ⟨le_rfl, hh_pos.le⟩ ⟨hh_pos.le, le_rfl⟩
          simp only [zero_smul, add_zero, Real.norm_eq_abs, sub_zero, abs_of_pos hh_pos] at hmvt
          have hinv : ((n : ℝ) + 1) = h⁻¹ := (inv_inv ((n : ℝ) + 1)).symm
          rw [hinv, abs_mul, abs_of_pos (inv_pos.mpr hh_pos)]
          calc h⁻¹ * |g (y + h • e) - g y| ≤ h⁻¹ * (M * h) :=
                mul_le_mul_of_nonneg_left hmvt (inv_pos.mpr hh_pos).le
            _ = M := by field_simp [hh_pos.ne']
        · rw [Set.indicator_of_notMem hyK]
          have hy_norm : R + ‖e‖ + 1 < ‖y‖ := by
            simpa [K, Metric.mem_closedBall, dist_zero_right, not_le] using hyK
          have h1 : g y = 0 := by
            by_contra hne
            have := hR (subset_tsupport g hne)
            rw [Metric.mem_closedBall, dist_zero_right] at this
            linarith [norm_nonneg e]
          have h2 : g (y + h • e) = 0 := by
            by_contra hne
            have hle := hR (subset_tsupport g hne)
            rw [Metric.mem_closedBall, dist_zero_right] at hle
            have htri : ‖y‖ ≤ ‖y + h • e‖ + h * ‖e‖ := by
              have hsub : ‖y‖ = ‖(y + h • e) + (-(h • e))‖ := by simp
              calc ‖y‖ ≤ ‖y + h • e‖ + ‖-(h • e)‖ := by rw [hsub]; exact norm_add_le _ _
                _ = ‖y + h • e‖ + h * ‖e‖ := by rw [norm_neg, norm_smul, Real.norm_of_nonneg hh_pos.le]
            nlinarith [norm_nonneg e]
          simp [h1, h2]
      · refine Eventually.of_forall fun y => ?_
        have hd : HasDerivAt (fun t : ℝ => g (y + t • e)) (fderiv ℝ g y e) 0 := by
          have h1 : HasDerivAt (fun t : ℝ => y + t • e) e 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add y
          have hfd : HasFDerivAt g (fderiv ℝ g y) (y + (0 : ℝ) • e) := by
            simpa using (hg_cd.differentiable one_ne_zero y).hasFDerivAt
          exact hfd.comp_hasDerivAt (0 : ℝ) h1
        rw [hasDerivAt_iff_tendsto_slope] at hd
        have hinv_t : Tendsto (fun n : ℕ => (((n : ℝ) + 1)⁻¹)) atTop (𝓝[≠] 0) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
            (Eventually.of_forall fun n => inv_ne_zero (by positivity))
        have hcomp := hd.comp hinv_t
        simpa [Function.comp_def, slope_def_field, inv_inv, div_eq_inv_mul] using hcomp
    have hconst : (fun n : ℕ => ∫ y : Euc k, (((n : ℝ) + 1)) * (g (y + (((n : ℝ) + 1)⁻¹) • e) - g y)) =
        fun _ => (0 : ℝ) := by
      ext n
      have hne : (((n : ℝ) + 1)⁻¹) ≠ 0 := inv_ne_zero (by positivity)
      simpa [inv_inv] using hI_zero (((n : ℝ) + 1)⁻¹) hne
    rw [hconst] at hseq
    exact tendsto_nhds_unique hseq tendsto_const_nhds
  have hI1 : Integrable (fun y => fderiv ℝ v y e * w y) :=
    (((hv.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul hw.continuous).integrable_of_hasCompactSupport
      ((HasCompactSupport.comp_left (hv_cs.fderiv ℝ) (g := fun L : Euc k →L[ℝ] ℝ => L e) rfl).mul_right)
  have hI2 : Integrable (fun y => v y * fderiv ℝ w y e) :=
    (hv.continuous.mul ((hw.continuous_fderiv one_ne_zero).clm_apply continuous_const)).integrable_of_hasCompactSupport
      hv_cs.mul_right
  have hsum : (∫ y : Euc k, fderiv ℝ v y e * w y) + (∫ y : Euc k, v y * fderiv ℝ w y e) = 0 := by
    rw [← integral_add hI1 hI2]
    simpa [hderiv_eq] using hzero
  linarith

/-- Laplacian self-adjointness on `boxCoeff`: `c_j(Δ f) = -r_j² c_j(f)`. -/
lemma boxCoeff_lapPlane {k : ℕ} {a b : Fin k → ℝ}
    (f : TestFnPlane k (openBox a b)) (j : Fin k → ℕ) :
    boxCoeff a b (lapPlane f.toFun) j = -(boxFreq a b j) ^ 2 * boxCoeff a b f.toFun j := by
  have hsupp_f : ∀ y, y ∉ openBox a b → f.toFun y = 0 := fun y hy => by
    by_contra hne; exact hy (f.tsupport_subset (subset_tsupport f.toFun hne))
  have hsupp_lap : ∀ y, y ∉ openBox a b → lapPlane f.toFun y = 0 := fun y hy => by
    unfold lapPlane
    refine Finset.sum_eq_zero fun i _ => ?_
    have h0 : f.toFun =ᶠ[𝓝 y] (0 : Euc k → ℝ) := by
      have hcompl : (tsupport f.toFun)ᶜ ∈ 𝓝 y :=
        (isClosed_tsupport f.toFun).isOpen_compl.mem_nhds (fun hmem => hy (f.tsupport_subset hmem))
      filter_upwards [hcompl] with z hz
      by_contra hne; exact hz (subset_tsupport f.toFun hne)
    have h1 : (fun z => fderiv ℝ f.toFun z (EuclideanSpace.single i 1)) =ᶠ[𝓝 y] (0 : Euc k → ℝ) := by
      filter_upwards [h0.eventuallyEq_nhds] with z hz
      rw [hz.fderiv_eq]; simp
    rw [h1.fderiv_eq]; simp
  have heq1 : boxCoeff a b (lapPlane f.toFun) j = ∫ y : Euc k, lapPlane f.toFun y * boxSine a b j y := by
    unfold boxCoeff
    rw [← integral_indicator (measurableSet_openBox a b)]
    congr 1; ext y
    by_cases hy : y ∈ openBox a b
    · simp [hy]
    · simp [hy, hsupp_lap y hy]
  have heq2 : boxCoeff a b f.toFun j = ∫ y : Euc k, f.toFun y * boxSine a b j y := by
    unfold boxCoeff
    rw [← integral_indicator (measurableSet_openBox a b)]
    congr 1; ext y
    by_cases hy : y ∈ openBox a b
    · simp [hy]
    · simp [hy, hsupp_f y hy]
  rw [heq1, heq2]
  have hf2 : ContDiff ℝ (2 : WithTop ℕ∞) f.toFun := f.contDiff.of_le (by simp)
  have hφ2 : ContDiff ℝ (2 : WithTop ℕ∞) (boxSine a b j) := (contDiff_boxSine a b j).of_le (by simp)
  have hterm : ∀ i : Fin k,
      ∫ y : Euc k, fderiv ℝ (fun z => fderiv ℝ f.toFun z (EuclideanSpace.single i 1)) y
          (EuclideanSpace.single i 1) * boxSine a b j y =
      ∫ y : Euc k, f.toFun y * fderiv ℝ (fun z => fderiv ℝ (boxSine a b j) z
          (EuclideanSpace.single i 1)) y (EuclideanSpace.single i 1) := by
    intro i
    set e := EuclideanSpace.single i (1 : ℝ)
    have hf1_cd : ContDiff ℝ (1 : WithTop ℕ∞) (fun z => fderiv ℝ f.toFun z e) :=
      (hf2.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const
    have hf1_cs : HasCompactSupport (fun z => fderiv ℝ f.toFun z e) :=
      HasCompactSupport.comp_left (f.hasCompactSupport.fderiv ℝ) (g := fun L : Euc k →L[ℝ] ℝ => L e) rfl
    have hφ1_cd : ContDiff ℝ (1 : WithTop ℕ∞) (fun z => fderiv ℝ (boxSine a b j) z e) :=
      (hφ2.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const
    have h1 := ibp_euc_dir hf1_cd hf1_cs (hφ2.of_le (by norm_num)) e
    have h2 := ibp_euc_dir (hf2.of_le (by norm_num)) f.hasCompactSupport hφ1_cd e
    rw [h1, h2, neg_neg]
  have hI_L : ∀ i : Fin k, Integrable (fun y : Euc k =>
      fderiv ℝ (fun z => fderiv ℝ f.toFun z (EuclideanSpace.single i 1)) y
        (EuclideanSpace.single i 1) * boxSine a b j y) := fun i => by
    have hf1_cd : ContDiff ℝ (1 : WithTop ℕ∞) (fun z => fderiv ℝ f.toFun z (EuclideanSpace.single i 1)) :=
      (hf2.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const
    have hf1_cs : HasCompactSupport (fun z => fderiv ℝ f.toFun z (EuclideanSpace.single i 1)) :=
      HasCompactSupport.comp_left (f.hasCompactSupport.fderiv ℝ)
        (g := fun L : Euc k →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) rfl
    have hc : Continuous (fun y => fderiv ℝ (fun z => fderiv ℝ f.toFun z (EuclideanSpace.single i 1)) y
        (EuclideanSpace.single i 1)) :=
      (hf1_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hcs : HasCompactSupport (fun y => fderiv ℝ (fun z => fderiv ℝ f.toFun z (EuclideanSpace.single i 1)) y
        (EuclideanSpace.single i 1)) :=
      HasCompactSupport.comp_left (hf1_cs.fderiv ℝ)
        (g := fun L : Euc k →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) rfl
    exact (hc.mul (contDiff_boxSine a b j).continuous).integrable_of_hasCompactSupport hcs.mul_right
  have hI_R : ∀ i : Fin k, Integrable (fun y : Euc k =>
      f.toFun y * fderiv ℝ (fun z => fderiv ℝ (boxSine a b j) z (EuclideanSpace.single i 1)) y
        (EuclideanSpace.single i 1)) := fun i => by
    have hφ1_cd : ContDiff ℝ (1 : WithTop ℕ∞)
        (fun z => fderiv ℝ (boxSine a b j) z (EuclideanSpace.single i 1)) :=
      (hφ2.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const
    have hc : Continuous (fun y => fderiv ℝ (fun z => fderiv ℝ (boxSine a b j) z (EuclideanSpace.single i 1)) y
        (EuclideanSpace.single i 1)) :=
      (hφ1_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const
    exact (f.contDiff.continuous.mul hc).integrable_of_hasCompactSupport f.hasCompactSupport.mul_right
  have hint_sum : ∀ (s : Finset (Fin k)) (F : Fin k → Euc k → ℝ),
      (∀ i ∈ s, Integrable (F i)) →
      ∫ y : Euc k, ∑ i ∈ s, F i y = ∑ i ∈ s, ∫ y : Euc k, F i y := by
    intro s F hF
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have hrest : Integrable (fun y => ∑ i ∈ s, F i y) := by
        have hFs : ∀ i ∈ s, Integrable (F i) := fun i hi => hF i (Finset.mem_insert_of_mem hi)
        clear ha ih hF
        induction s using Finset.induction_on with
        | empty => simp
        | @insert b t hb iht =>
          have hb_int := hFs b (Finset.mem_insert_self b t)
          have ht_int := iht (fun i hi => hFs i (Finset.mem_insert_of_mem hi))
          exact (hb_int.add ht_int).congr (.of_forall fun y => by simp [Finset.sum_insert hb])
      simp_rw [Finset.sum_insert ha]
      rw [integral_add (hF a (Finset.mem_insert_self a s)) hrest,
        ih (fun i hi => hF i (Finset.mem_insert_of_mem hi))]
  calc ∫ y : Euc k, lapPlane f.toFun y * boxSine a b j y
      = ∫ y : Euc k, ∑ i : Fin k, fderiv ℝ (fun z => fderiv ℝ f.toFun z (EuclideanSpace.single i 1)) y
          (EuclideanSpace.single i 1) * boxSine a b j y := by
          simp only [lapPlane, Finset.sum_mul]
    _ = ∑ i : Fin k, ∫ y : Euc k, fderiv ℝ (fun z => fderiv ℝ f.toFun z (EuclideanSpace.single i 1)) y
          (EuclideanSpace.single i 1) * boxSine a b j y :=
          hint_sum Finset.univ _ fun i _ => hI_L i
    _ = ∑ i : Fin k, ∫ y : Euc k, f.toFun y * fderiv ℝ (fun z => fderiv ℝ (boxSine a b j) z
          (EuclideanSpace.single i 1)) y (EuclideanSpace.single i 1) :=
          Finset.sum_congr rfl fun i _ => hterm i
    _ = ∫ y : Euc k, ∑ i : Fin k, f.toFun y * fderiv ℝ (fun z => fderiv ℝ (boxSine a b j) z
          (EuclideanSpace.single i 1)) y (EuclideanSpace.single i 1) :=
          (hint_sum Finset.univ _ fun i _ => hI_R i).symm
    _ = ∫ y : Euc k, f.toFun y * lapPlane (boxSine a b j) y := by
          simp only [lapPlane, Finset.mul_sum]
    _ = ∫ y : Euc k, (-(boxFreq a b j) ^ 2) * (f.toFun y * boxSine a b j y) := by
          refine integral_congr_ae (Eventually.of_forall fun y => ?_)
          dsimp only; rw [lapPlane_boxSine]; ring
    _ = -(boxFreq a b j) ^ 2 * ∫ y : Euc k, f.toFun y * boxSine a b j y := integral_const_mul _ _

/-- `TestFnPlane` is closed under `(1 - Δ)`. -/
def oneSubLap {k : ℕ} {S : Set (Euc k)} (f : TestFnPlane k S) : TestFnPlane k S where
  toFun := fun y => f.toFun y - lapPlane f.toFun y
  contDiff := by
    refine f.contDiff.sub ?_
    unfold lapPlane
    have h : ∀ s : Finset (Fin k), ContDiff ℝ (∞ : WithTop ℕ∞) (fun y : Euc k =>
        ∑ i ∈ s, fderiv ℝ (fun z => fderiv ℝ f.toFun z (EuclideanSpace.single i 1)) y
          (EuclideanSpace.single i 1)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [contDiff_const]
      | @insert a s ha ih =>
        have hf1 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun z : Euc k => fderiv ℝ f.toFun z (EuclideanSpace.single a 1)) :=
          (f.contDiff.fderiv_right (by simp)).clm_apply contDiff_const
        have hf2 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun y : Euc k =>
            fderiv ℝ (fun z => fderiv ℝ f.toFun z (EuclideanSpace.single a 1)) y
              (EuclideanSpace.single a 1)) :=
          (hf1.fderiv_right (by simp)).clm_apply contDiff_const
        convert hf2.add ih using 1
        ext y; simp [Finset.sum_insert ha]
    exact h Finset.univ
  hasCompactSupport := by
    refine f.hasCompactSupport.sub ?_
    unfold lapPlane
    have hcs : ∀ s : Finset (Fin k), HasCompactSupport (fun y : Euc k =>
        ∑ i ∈ s, fderiv ℝ (fun z => fderiv ℝ f.toFun z (EuclideanSpace.single i 1)) y
          (EuclideanSpace.single i 1)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact HasCompactSupport.zero
      | @insert a s ha ih =>
        have hcs1 : HasCompactSupport (fun z : Euc k => fderiv ℝ f.toFun z (EuclideanSpace.single a 1)) :=
          HasCompactSupport.comp_left (f.hasCompactSupport.fderiv ℝ)
            (g := fun L : Euc k →L[ℝ] ℝ => L (EuclideanSpace.single a 1)) rfl
        have hcs2 : HasCompactSupport (fun y : Euc k =>
            fderiv ℝ (fun z => fderiv ℝ f.toFun z (EuclideanSpace.single a 1)) y
              (EuclideanSpace.single a 1)) :=
          HasCompactSupport.comp_left (hcs1.fderiv ℝ)
            (g := fun L : Euc k →L[ℝ] ℝ => L (EuclideanSpace.single a 1)) rfl
        convert hcs2.add ih using 1
        ext y; simp [Finset.sum_insert ha]
    exact hcs Finset.univ
  tsupport_subset := by
    refine (tsupport_sub _ _).trans (Set.union_subset f.tsupport_subset ?_)
    intro y hy
    by_contra hnot
    have h0 : f.toFun =ᶠ[𝓝 y] (0 : Euc k → ℝ) := by
      have hcompl : (tsupport f.toFun)ᶜ ∈ 𝓝 y :=
        (isClosed_tsupport f.toFun).isOpen_compl.mem_nhds (fun hmem => hnot (f.tsupport_subset hmem))
      filter_upwards [hcompl] with z hz
      by_contra hne; exact hz (subset_tsupport f.toFun hne)
    have hlap0 : lapPlane f.toFun =ᶠ[𝓝 y] (0 : Euc k → ℝ) := by
      filter_upwards [h0.eventuallyEq_nhds] with z hz
      unfold lapPlane
      refine Finset.sum_eq_zero fun i _ => ?_
      have h1 : (fun w => fderiv ℝ f.toFun w (EuclideanSpace.single i 1)) =ᶠ[𝓝 z] (0 : Euc k → ℝ) := by
        filter_upwards [hz.eventuallyEq_nhds] with w hw
        rw [hw.fderiv_eq]; simp
      rw [h1.fderiv_eq]; simp
    have : y ∉ tsupport (lapPlane f.toFun) := by
      rw [notMem_tsupport_iff_eventuallyEq]
      exact hlap0
    exact this hy

/-- Super-polynomial decay of box sine coefficients for `f ∈ C_c^∞(openBox a b)`. -/
lemma boxCoeff_decay {k : ℕ} {a b : Fin k → ℝ} (hab : ∀ i, a i < b i)
    (f : TestFnPlane k (openBox a b)) (N : ℕ) :
    ∃ C ≥ 0, ∀ j : Fin k → ℕ,
      |boxCoeff a b f.toFun j| * (1 + (boxFreq a b j) ^ 2) ^ N ≤ C := by
  have hstep : ∀ (g : TestFnPlane k (openBox a b)) (j : Fin k → ℕ),
      boxCoeff a b (oneSubLap g).toFun j = (1 + (boxFreq a b j) ^ 2) * boxCoeff a b g.toFun j := by
    intro g j
    unfold boxCoeff oneSubLap
    simp only
    have hint1 : IntegrableOn (fun y => g.toFun y * boxSine a b j y) (openBox a b) :=
      (g.contDiff.continuous.mul (contDiff_boxSine a b j).continuous).integrable_of_hasCompactSupport
        g.hasCompactSupport.mul_right |>.integrableOn
    have hlap_cont : Continuous (lapPlane g.toFun) := by
      have h1 : Continuous (fun y => g.toFun y - (oneSubLap g).toFun y) :=
        g.contDiff.continuous.sub (oneSubLap g).contDiff.continuous
      convert h1 using 1; ext y; simp [oneSubLap]
    have hlap_cs : HasCompactSupport (lapPlane g.toFun) := by
      have h1 : HasCompactSupport (fun y => g.toFun y - (oneSubLap g).toFun y) :=
        g.hasCompactSupport.sub (oneSubLap g).hasCompactSupport
      convert h1 using 1; ext y; simp [oneSubLap]
    have hint2 : IntegrableOn (fun y => lapPlane g.toFun y * boxSine a b j y) (openBox a b) :=
      (hlap_cont.mul (contDiff_boxSine a b j).continuous).integrable_of_hasCompactSupport
        hlap_cs.mul_right |>.integrableOn
    have hsub : ∫ y in openBox a b, (g.toFun y - lapPlane g.toFun y) * boxSine a b j y =
        (∫ y in openBox a b, g.toFun y * boxSine a b j y) -
        (∫ y in openBox a b, lapPlane g.toFun y * boxSine a b j y) := by
      simp_rw [sub_mul]
      exact integral_sub hint1 hint2
    rw [hsub]
    have h1 := boxCoeff_lapPlane g j
    unfold boxCoeff at h1
    rw [h1]; ring
  have hiter : ∀ m : ℕ, ∀ j : Fin k → ℕ,
      boxCoeff a b (oneSubLap^[m] f).toFun j =
        (1 + (boxFreq a b j) ^ 2) ^ m * boxCoeff a b f.toFun j := by
    intro m
    induction m with
    | zero => intro j; simp
    | succ m ih =>
      intro j
      rw [Function.iterate_succ_apply', hstep, ih j]
      ring
  set g := oneSubLap^[N] f
  set M_sin : ℝ := ∏ i : Fin k, Real.sqrt (2 / (b i - a i))
  have hM_nn : 0 ≤ M_sin := Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _
  refine ⟨M_sin * ∫ y : Euc k, |g.toFun y|, mul_nonneg hM_nn (integral_nonneg fun _ => abs_nonneg _), fun j => ?_⟩
  have h1 : |boxCoeff a b f.toFun j| * (1 + (boxFreq a b j) ^ 2) ^ N = |boxCoeff a b g.toFun j| := by
    have hnn : 0 ≤ (1 + (boxFreq a b j) ^ 2) ^ N := by positivity
    rw [hiter N j, abs_mul, abs_of_nonneg hnn, mul_comm]
  rw [h1]
  unfold boxCoeff
  calc |∫ y in openBox a b, g.toFun y * boxSine a b j y|
      ≤ ∫ y in openBox a b, |g.toFun y * boxSine a b j y| := abs_integral_le_integral_abs
    _ ≤ ∫ y in openBox a b, M_sin * |g.toFun y| := by
        refine setIntegral_mono_on ?_ ?_ (measurableSet_openBox a b) fun y _ => ?_
        · exact ((g.contDiff.continuous.mul (contDiff_boxSine a b j).continuous).norm).integrable_of_hasCompactSupport
            (g.hasCompactSupport.mul_right.norm) |>.integrableOn
        · exact ((g.contDiff.continuous.norm).integrable_of_hasCompactSupport
            g.hasCompactSupport.norm).const_mul M_sin |>.integrableOn
        · rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (abs_boxSine_le a b j y) (abs_nonneg _)
    _ ≤ ∫ y : Euc k, M_sin * |g.toFun y| :=
        setIntegral_le_integral (((g.contDiff.continuous.norm).integrable_of_hasCompactSupport
          g.hasCompactSupport.norm).const_mul M_sin)
          (Eventually.of_forall fun y => mul_nonneg hM_nn (abs_nonneg _))
    _ = M_sin * ∫ y : Euc k, |g.toFun y| := integral_const_mul _ _

/-- Summability of `(1 + (boxFreq a b j)²)⁻ᵏ` over `j : Fin k → ℕ`. -/
lemma summable_inv_one_add_boxFreq_pow {k : ℕ} {a b : Fin k → ℝ} (hab : ∀ i, a i < b i) :
    Summable (fun j : Fin k → ℕ => ((1 + (boxFreq a b j) ^ 2) ^ k)⁻¹) := by
  have h1d : ∀ c : ℝ, 0 < c → Summable (fun n : ℕ => (1 + c * ((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
    intro c hc
    have hbase : Summable (fun n : ℕ => (1 / c) * (1 / ((n + 1 : ℕ) : ℝ) ^ 2)) := by
      have hs : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
        Real.summable_one_div_nat_pow.mpr (by norm_num)
      exact (hs.comp_injective Nat.succ_injective).mul_left (1 / c)
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) hbase
    have hpos : 0 < c * ((n + 1 : ℕ) : ℝ) ^ 2 := by positivity
    calc (1 + c * ((n + 1 : ℕ) : ℝ) ^ 2)⁻¹
        ≤ (c * ((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ := inv_anti₀ hpos (by linarith)
      _ = (1 / c) * (1 / ((n + 1 : ℕ) : ℝ) ^ 2) := by field_simp
  have hprod_sum : ∀ {m : ℕ} (f : Fin m → ℕ → ℝ),
      (∀ i n, 0 ≤ f i n) → (∀ i, Summable (f i)) →
      Summable (fun j : Fin m → ℕ => ∏ i : Fin m, f i (j i)) := by
    intro m
    induction m with
    | zero => intro f _ _; exact Summable.of_finite
    | succ m ih =>
      intro f hf_nn hf_sum
      let e : (ℕ × (Fin m → ℕ)) ≃ (Fin (m + 1) → ℕ) :=
        Fin.consEquiv (fun _ : Fin (m + 1) => ℕ)
      rw [← e.summable_iff]
      have hrew : (fun j : Fin (m + 1) → ℕ => ∏ i : Fin (m + 1), f i (j i)) ∘ e =
          fun p : ℕ × (Fin m → ℕ) => f 0 p.1 * ∏ i : Fin m, f i.succ (p.2 i) := by
        ext ⟨n, j⟩
        simp only [Function.comp_apply, Fin.prod_univ_succ, e, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
      rw [hrew]
      exact (hf_sum 0).mul_of_nonneg (ih (fun i => f i.succ) (fun i => hf_nn i.succ)
        (fun i => hf_sum i.succ)) (hf_nn 0) (fun j => Finset.prod_nonneg fun i _ => hf_nn i.succ (j i))
  set c : Fin k → ℝ := fun i => (Real.pi / (b i - a i)) ^ 2
  have hc_pos : ∀ i, 0 < c i := fun i => sq_pos_of_pos (div_pos Real.pi_pos (sub_pos.mpr (hab i)))
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun j => ?_)
    (hprod_sum (fun i n => (1 + c i * ((n + 1 : ℕ) : ℝ) ^ 2)⁻¹)
      (fun i n => by positivity) (fun i => h1d (c i) (hc_pos i)))
  rw [Finset.prod_inv_distrib]
  have hle : ∏ i : Fin k, (1 + c i * ((j i + 1 : ℕ) : ℝ) ^ 2) ≤ (1 + (boxFreq a b j) ^ 2) ^ k := by
    calc ∏ i : Fin k, (1 + c i * ((j i + 1 : ℕ) : ℝ) ^ 2)
        ≤ ∏ _i : Fin k, (1 + (boxFreq a b j) ^ 2) := by
          refine finset_prod_le_prod_nn Finset.univ _ _ (fun i _ => by positivity) fun i _ => ?_
          rw [boxFreq_sq]
          have hterm : c i * ((j i + 1 : ℕ) : ℝ) ^ 2 = (Real.pi * ((j i + 1 : ℕ) : ℝ) / (b i - a i)) ^ 2 := by
            dsimp [c]; ring
          rw [hterm]
          linarith [Finset.single_le_sum (f := fun m : Fin k => (Real.pi * ((j m + 1 : ℕ) : ℝ) / (b m - a m)) ^ 2)
            (fun m _ => sq_nonneg _) (Finset.mem_univ i)]
      _ = (1 + (boxFreq a b j) ^ 2) ^ k := by simp
  exact inv_anti₀ (Finset.prod_pos fun i _ => by positivity) hle

/-- 1D sine completeness: a continuous function on `[a, b]` vanishing at `a, b` and orthogonal to
every `sine1d a b n` vanishes identically on `[a, b]`. -/
lemma eq_zero_of_integral_sine1d_eq_zero {a b : ℝ} (hab : a < b) {φ : ℝ → ℝ}
    (hφ_cont : ContinuousOn φ (Set.Icc a b)) (hφa : φ a = 0) (hφb : φ b = 0)
    (horth : ∀ n : ℕ, ∫ x in a..b, φ x * sine1d a b n x = 0) :
    ∀ x ∈ Set.Icc a b, φ x = 0 := by
  set L := b - a
  have hL : 0 < L := sub_pos.mpr hab
  haveI : Fact (0 < 2 * L) := ⟨by positivity⟩
  let g : ℝ → ℂ := fun x =>
    if a ≤ x then (φ x : ℂ) else -(φ (2 * a - x) : ℂ)
  have hg_cont : ContinuousOn g (Set.Icc (a - L) (a - L + 2 * L)) := by
    have hsplit : Set.Icc (a - L) (a - L + 2 * L) = Set.Icc (a - L) a ∪ Set.Icc a b := by
      ext x; simp only [Set.mem_Icc, Set.mem_union, L]; constructor
      · rintro ⟨h1, h2⟩
        by_cases hx : x ≤ a
        · exact Or.inl ⟨h1, hx⟩
        · exact Or.inr ⟨by linarith, by linarith⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
    rw [hsplit]
    have hleft : ContinuousOn g (Set.Icc (a - L) a) := by
      have h1 : ContinuousOn (fun x : ℝ => -(φ (2 * a - x) : ℂ)) (Set.Icc (a - L) a) := by
        refine (Complex.continuous_ofReal.comp_continuousOn ?_).neg
        refine hφ_cont.comp (continuous_const.sub continuous_id).continuousOn fun x hx => ?_
        exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
      refine h1.congr fun x hx => ?_
      dsimp [g]
      split_ifs with hax
      · have hxa : x = a := le_antisymm hx.2 hax
        have h2a : 2 * a - x = a := by linarith
        rw [h2a, hxa, hφa]; simp
      · rfl
    have hright : ContinuousOn g (Set.Icc a b) := by
      refine (Complex.continuous_ofReal.comp_continuousOn hφ_cont).congr fun x hx => ?_
      dsimp [g]; rw [if_pos hx.1]
    exact ContinuousOn.union_of_isClosed hleft hright isClosed_Icc isClosed_Icc
  have hg_end : g (a - L) = g (a - L + 2 * L) := by
    dsimp [g]
    have h1 : ¬ (a ≤ a - L) := by linarith
    have h2 : a ≤ a - L + 2 * L := by linarith
    have h3 : 2 * a - (a - L) = b := by dsimp [L]; ring
    have h4 : a - L + 2 * L = b := by dsimp [L]; ring
    rw [if_neg h1, if_pos h2, h3, h4, hφb]; simp
  let Φ : C(AddCircle (2 * L), ℂ) :=
    ⟨AddCircle.liftIco (2 * L) (a - L) g,
      AddCircle.liftIco_continuous (f := g) (a := a - L) (p := 2 * L) hg_end hg_cont⟩
  have hfc_zero : ∀ m : ℤ, AddCircle.fourierCoeff Φ m = 0 := by
    intro m
    rw [AddCircle.fourierCoeff_eq_intervalIntegral (f := Φ) m (a - L)]
    have hsplit : ∫ x in (a - L)..(a - L + 2 * L), AddCircle.fourier (-m) (x : AddCircle (2 * L)) • Φ x =
        (∫ x in (a - L)..a, AddCircle.fourier (-m) (x : AddCircle (2 * L)) • g x) +
        (∫ x in a..b, AddCircle.fourier (-m) (x : AddCircle (2 * L)) • g x) := by
      have hcongr : ∫ x in (a - L)..(a - L + 2 * L), AddCircle.fourier (-m) (x : AddCircle (2 * L)) • Φ x =
          ∫ x in (a - L)..(a - L + 2 * L), AddCircle.fourier (-m) (x : AddCircle (2 * L)) • g x := by
        refine intervalIntegral.integral_congr_ae ?_
        have hne : ∀ᵐ x ∂volume, x ≠ a - L + 2 * L := by
          rw [ae_iff]; simp
        filter_upwards [hne] with x hne hx
        rw [Set.uIoc_of_le (by linarith : a - L ≤ a - L + 2 * L)] at hx
        have hmem : x ∈ Set.Ico (a - L) (a - L + 2 * L) := ⟨hx.1.le, lt_of_le_of_ne hx.2 hne⟩
        simp [Φ, AddCircle.liftIco_coe_apply hmem]
      rw [hcongr]
      have hba : a - L + 2 * L = b := by dsimp [L]; ring
      rw [hba]
      have hint_all : IntervalIntegrable (fun x : ℝ => AddCircle.fourier (-m) (x : AddCircle (2 * L)) • g x)
          volume (a - L) b := by
        have hc : ContinuousOn (fun x : ℝ => AddCircle.fourier (-m) (x : AddCircle (2 * L)) • g x)
            (Set.Icc (a - L) b) := by
          refine ((AddCircle.fourier (-m)).continuous.comp (AddCircle.continuous_mk' _)).continuousOn.smul ?_
          simpa [hba] using hg_cont
        exact hc.intervalIntegrable_of_Icc (by linarith)
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hint_all.mono_set (Set.uIcc_subset_uIcc_left (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨by linarith, hab.le⟩)))
        (hint_all.mono_set (Set.uIcc_subset_uIcc_right (by rw [Set.uIcc_of_le (by linarith)]; exact ⟨by linarith, hab.le⟩)))).symm
    rw [hsplit]
    -- Change of variable x ↦ 2a - x on [a - L, a] maps it to [a, b] with g(2a - x) = -g(x)!
    have hleft_sub : ∫ x in (a - L)..a, AddCircle.fourier (-m) (x : AddCircle (2 * L)) • g x =
        ∫ x in a..b, -(AddCircle.fourier (-m) ((2 * a - x : ℝ) : AddCircle (2 * L)) • (φ x : ℂ)) := by
      have h1 : ∫ x in (a - L)..a, AddCircle.fourier (-m) (x : AddCircle (2 * L)) • g x =
          ∫ x in (a - L)..a, -(AddCircle.fourier (-m) (x : AddCircle (2 * L)) • (φ (2 * a - x) : ℂ)) := by
        refine intervalIntegral.integral_congr_ae ?_
        have hne : ∀ᵐ x ∂volume, x ≠ a := by rw [ae_iff]; simp
        filter_upwards [hne] with x hne hx
        rw [Set.uIoc_of_le (by linarith : a - L ≤ a)] at hx
        have hlt : ¬ (a ≤ x) := not_le.mpr (lt_of_le_of_ne hx.2 hne)
        simp [g, hlt]
      rw [h1]
      have hcomp := intervalIntegral.integral_comp_sub_left
        (fun t : ℝ => -(AddCircle.fourier (-m) ((2 * a - t : ℝ) : AddCircle (2 * L)) • (φ t : ℂ))) (2 * a) (a := a - L) (b := a)
      have h2a1 : 2 * a - a = a := by ring
      have h2a2 : 2 * a - (a - L) = b := by dsimp [L]; ring
      rw [h2a1, h2a2] at hcomp
      simpa [sub_sub_cancel] using hcomp
    have hright_eq : ∫ x in a..b, AddCircle.fourier (-m) (x : AddCircle (2 * L)) • g x =
        ∫ x in a..b, AddCircle.fourier (-m) (x : AddCircle (2 * L)) • (φ x : ℂ) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le hab.le] at hx
      simp [g, hx.1]
    rw [hleft_sub, hright_eq]
    have hintR : IntervalIntegrable (fun x : ℝ => AddCircle.fourier (-m) (x : AddCircle (2 * L)) • (φ x : ℂ)) volume a b :=
      ((((AddCircle.fourier (-m)).continuous.comp (AddCircle.continuous_mk' _)).continuousOn).smul
        (Complex.continuous_ofReal.comp_continuousOn hφ_cont)).intervalIntegrable_of_Icc hab.le
    have hintL : IntervalIntegrable (fun x : ℝ => -(AddCircle.fourier (-m) ((2 * a - x : ℝ) : AddCircle (2 * L)) • (φ x : ℂ))) volume a b :=
      ((((AddCircle.fourier (-m)).continuous.comp ((AddCircle.continuous_mk' _).comp
        (continuous_const.sub continuous_id))).continuousOn).smul
        (Complex.continuous_ofReal.comp_continuousOn hφ_cont)).neg.intervalIntegrable_of_Icc hab.le
    rw [← intervalIntegral.integral_add hintL hintR]
    -- Compute fourier(-m)(x) - fourier(-m)(2a - x) = e^{-i π m a / L} * (-2 i sin(π m (x - a) / L))!
    have hdiff_eq : ∀ x : ℝ,
        -(AddCircle.fourier (-m) ((2 * a - x : ℝ) : AddCircle (2 * L)) • (φ x : ℂ)) +
          AddCircle.fourier (-m) (x : AddCircle (2 * L)) • (φ x : ℂ) =
        (Complex.exp (-Complex.I * Real.pi * (m : ℂ) * (a : ℂ) / (L : ℂ)) * (-2 * Complex.I)) *
          ((φ x * Real.sin (Real.pi * (m : ℝ) * (x - a) / L) : ℝ) : ℂ) := by
      intro x
      simp only [AddCircle.fourier_coe_apply, smul_eq_mul, Int.cast_neg, neg_mul]
      have harg1 : 2 * Real.pi * Complex.I * -(m : ℂ) * (x : ℂ) / ((2 * L : ℝ) : ℂ) =
          (-Complex.I * Real.pi * (m : ℂ) * (a : ℂ) / (L : ℂ)) -
          (Real.pi * (m : ℝ) * (x - a) / L : ℝ) * Complex.I := by
        push_cast; field_simp [hL.ne']; ring
      have harg2 : 2 * Real.pi * Complex.I * -(m : ℂ) * ((2 * a - x : ℝ) : ℂ) / ((2 * L : ℝ) : ℂ) =
          (-Complex.I * Real.pi * (m : ℂ) * (a : ℂ) / (L : ℂ)) +
          (Real.pi * (m : ℝ) * (x - a) / L : ℝ) * Complex.I := by
        push_cast; field_simp [hL.ne']; ring
      rw [harg1, harg2, Complex.exp_sub, Complex.exp_add]
      -- exp(-i θ) - exp(i θ) = -2 i sin θ
      have hsin : Complex.exp (-((Real.pi * (m : ℝ) * (x - a) / L : ℝ) * Complex.I)) -
          Complex.exp ((Real.pi * (m : ℝ) * (x - a) / L : ℝ) * Complex.I) =
          -2 * Complex.I * (Real.sin (Real.pi * (m : ℝ) * (x - a) / L) : ℂ) := by
        have hne : (2 : ℂ) * Complex.I ≠ 0 := by simp [Complex.I_ne_zero]
        rw [Complex.ofReal_sin, Complex.sin]
        field_simp [hne]
        ring_nf
        rw [Complex.I_sq]
        ring
      have hfact : -(Complex.exp (-Complex.I * Real.pi * (m : ℂ) * (a : ℂ) / (L : ℂ)) *
          Complex.exp ((Real.pi * (m : ℝ) * (x - a) / L : ℝ) * Complex.I) * (φ x : ℂ)) +
          Complex.exp (-Complex.I * Real.pi * (m : ℂ) * (a : ℂ) / (L : ℂ)) /
          Complex.exp ((Real.pi * (m : ℝ) * (x - a) / L : ℝ) * Complex.I) * (φ x : ℂ) =
          Complex.exp (-Complex.I * Real.pi * (m : ℂ) * (a : ℂ) / (L : ℂ)) *
          (Complex.exp (-((Real.pi * (m : ℝ) * (x - a) / L : ℝ) * Complex.I)) -
            Complex.exp ((Real.pi * (m : ℝ) * (x - a) / L : ℝ) * Complex.I)) * (φ x : ℂ) := by
        rw [Complex.exp_neg]; ring
      rw [hfact, hsin, Complex.ofReal_mul]; ring
    simp_rw [hdiff_eq]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
    have hsin_int_zero : ∫ x in a..b, φ x * Real.sin (Real.pi * (m : ℝ) * (x - a) / L) = 0 := by
      rcases Int.lt_trichotomy m 0 with hm | rfl | hm
      · set n : ℕ := (-m - 1).toNat
        have hmn : (m : ℝ) = -((n + 1 : ℕ) : ℝ) := by
          have : (-m - 1 : ℤ) ≥ 0 := by omega
          have h1 : (n : ℤ) = -m - 1 := Int.toNat_of_nonneg this
          have h2 : (m : ℤ) = -(n + 1 : ℕ) := by omega
          exact_mod_cast h2
        have hrew : (fun x : ℝ => φ x * Real.sin (Real.pi * (m : ℝ) * (x - a) / L)) =
            fun x => -(Real.sqrt (2 / L))⁻¹ * (φ x * sine1d a b n x) := by
          ext x; unfold sine1d
          have hne : Real.sqrt (2 / L) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
          rw [hmn]
          have hneg : Real.pi * -((n + 1 : ℕ) : ℝ) * (x - a) / L = -(Real.pi * ((n + 1 : ℕ) : ℝ) * (x - a) / L) := by ring
          rw [hneg, Real.sin_neg]
          field_simp [hne]; ring
        rw [hrew, intervalIntegral.integral_const_mul, horth n, mul_zero]
      · simp
      · set n : ℕ := (m - 1).toNat
        have hmn : (m : ℝ) = ((n + 1 : ℕ) : ℝ) := by
          have h1 : (n : ℤ) = m - 1 := Int.toNat_of_nonneg (by omega)
          have h2 : (m : ℤ) = (n + 1 : ℕ) := by omega
          exact_mod_cast h2
        have hrew : (fun x : ℝ => φ x * Real.sin (Real.pi * (m : ℝ) * (x - a) / L)) =
            fun x => (Real.sqrt (2 / L))⁻¹ * (φ x * sine1d a b n x) := by
          ext x; unfold sine1d
          have hne : Real.sqrt (2 / L) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
          rw [hmn]; field_simp [hne]; dsimp [L]; ring
        rw [hrew, intervalIntegral.integral_const_mul, horth n, mul_zero]
    rw [hsin_int_zero]; simp
  have hsum : Summable (AddCircle.fourierCoeff Φ) := by
    rw [show AddCircle.fourierCoeff Φ = 0 from funext hfc_zero]
    exact summable_zero
  intro x hx
  by_cases hxb : x = b
  · rw [hxb, hφb]
  · have hx_lt : x < a - L + 2 * L := by
      have : a - L + 2 * L = b := by dsimp [L]; ring
      rw [this]; exact lt_of_le_of_ne hx.2 hxb
    have hmem : x ∈ Set.Ico (a - L) (a - L + 2 * L) := ⟨by linarith [hx.1], hx_lt⟩
    have hhs := (AddCircle.hasSum_fourier_series_of_summable hsum).map
      (ContinuousMap.evalCLM ℂ (x : AddCircle (2 * L)))
      (ContinuousMap.evalCLM ℂ (x : AddCircle (2 * L))).continuous
    have h0 : HasSum (fun i : ℤ => AddCircle.fourierCoeff Φ i • AddCircle.fourier i (x : AddCircle (2 * L))) 0 := by
      simp [hfc_zero]
    have hΦx : Φ (x : AddCircle (2 * L)) = 0 := by
      have hhs' : HasSum (fun i : ℤ => AddCircle.fourierCoeff Φ i • AddCircle.fourier i (x : AddCircle (2 * L)))
          (Φ (x : AddCircle (2 * L))) := by
        simpa [Function.comp_def] using hhs
      exact hhs'.unique h0
    have hgx : g x = 0 := by
      simpa [Φ, AddCircle.liftIco_coe_apply hmem] using hΦx
    simpa [g, hx.1] using hgx

/-- Multi-dimensional sine completeness on `openBox a b` (by induction on `k`). -/
lemma eq_zero_of_integral_boxSine_eq_zero {k : ℕ} {a b : Fin k → ℝ} (hab : ∀ i, a i < b i)
    {φ : Euc k → ℝ} (hφ_cont : Continuous φ)
    (hφ_bdry : ∀ y : Euc k, (∀ i, y i ∈ Set.Icc (a i) (b i)) →
      (∃ i, y i = a i ∨ y i = b i) → φ y = 0)
    (horth : ∀ j : Fin k → ℕ, ∫ y in openBox a b, φ y * boxSine a b j y = 0) :
    ∀ y ∈ openBox a b, φ y = 0 := by
  induction k with
  | zero =>
    intro y _
    have h0 := horth Fin.elim0
    have hbox : openBox a b = Set.univ := by ext z; simp [openBox]
    have hsin : boxSine a b Fin.elim0 = fun _ => 1 := by ext z; simp [boxSine]
    rw [hbox, hsin, Measure.restrict_univ] at h0
    simp only [mul_one] at h0
    have hconst : φ = fun _ => φ y := by ext z; congr 1; ext i; exact Fin.elim0 i
    rw [hconst, integral_const, smul_eq_mul] at h0
    have hvol : (volume : Measure (Euc 0)).real Set.univ = 1 := by
      have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 0)
      have h1 : (volume : Measure (Euc 0)) Set.univ = volume (Set.univ : Set (Fin 0 → ℝ)) := by
        simpa using (hmp.measure_preimage_equiv (Set.univ : Set (Fin 0 → ℝ)))
      have h2 : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
        have hpi := Measure.pi_pi (fun _ : Fin 0 => (volume : Measure ℝ)) (fun _ => (Set.univ : Set ℝ))
        simp only [Set.pi_univ, Finset.prod_empty] at hpi
        exact hpi
      rw [Measure.real, h1, h2]; simp
    rw [hvol, one_mul] at h0
    exact h0
  | succ k ih =>
    -- Split `Euc (k + 1)` into `ℝ × Euc k` via `Fin.cons`
    let a' : Fin k → ℝ := fun i => a i.succ
    let b' : Fin k → ℝ := fun i => b i.succ
    have hab' : ∀ i, a' i < b' i := fun i => hab i.succ
    let mkPt : ℝ → Euc k → Euc (k + 1) := fun x y' =>
      WithLp.toLp 2 (Fin.cons x (WithLp.ofLp y'))
    have hmk_cont : Continuous (fun p : ℝ × Euc k => mkPt p.1 p.2) := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin (k + 1) => ℝ)).comp ?_
      rw [continuous_pi_iff]
      intro i
      refine Fin.cases ?_ (fun r => ?_) i
      · exact continuous_fst
      · exact (EuclideanSpace.proj r).continuous.comp continuous_snd
    have hvol_split : ∀ (F : Euc (k + 1) → ℝ), Continuous F →
        ∫ z in openBox a b, F z =
          ∫ x in Set.Ioo (a 0) (b 0), ∫ y' in openBox a' b', F (mkPt x y') := by
      intro F hF
      rw [← integral_indicator (measurableSet_openBox a b)]
      let e1 := (MeasurableEquiv.toLp 2 (Fin (k + 1) → ℝ)).symm
      let e2 : (Fin (k + 1) → ℝ) ≃ᵐ ℝ × (Fin k → ℝ) :=
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
      let e3 : ℝ × (Fin k → ℝ) ≃ᵐ ℝ × Euc k :=
        (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin k → ℝ))
      have hmp1 : MeasurePreserving e1 volume volume :=
        EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (k + 1))
      have hmp2 : MeasurePreserving e2 volume volume :=
        MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
      have hmp3 : MeasurePreserving e3 volume volume :=
        (MeasurePreserving.id volume).prod
          (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin k)).symm
      have hmp_all : MeasurePreserving (e1.trans (e2.trans e3)).symm volume volume :=
        (hmp1.trans (hmp2.trans hmp3)).symm
      have hsymm_apply : ∀ p : ℝ × Euc k, (e1.trans (e2.trans e3)).symm p = mkPt p.1 p.2 := by
        intro ⟨x, y'⟩
        ext i
        refine Fin.cases ?_ (fun r => ?_) i <;> rfl
      rw [← hmp_all.integral_comp']
      simp_rw [hsymm_apply]
      have hpre : ∀ p : ℝ × Euc k,
          (openBox a b).indicator F (mkPt p.1 p.2) =
            (Set.Ioo (a 0) (b 0) ×ˢ openBox a' b').indicator (fun q => F (mkPt q.1 q.2)) p := by
        intro ⟨x, y'⟩
        have hiff : mkPt x y' ∈ openBox a b ↔ x ∈ Set.Ioo (a 0) (b 0) ∧ y' ∈ openBox a' b' := by
          simp only [openBox, Set.mem_setOf_eq, Set.mem_Ioo, mkPt, a', b']
          constructor
          · intro h; exact ⟨h 0, fun i => h i.succ⟩
          · rintro ⟨h0, h'⟩ i; refine Fin.cases h0 h' i
        by_cases h : mkPt x y' ∈ openBox a b
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hiff.mp h)]
        · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt hiff.mpr h)]
      simp_rw [hpre]
      have hbox_cpt : IsCompact (Set.Icc (a 0) (b 0) ×ˢ
          (WithLp.toLp 2 '' Set.univ.pi (fun i : Fin k => Set.Icc (a' i) (b' i)))) := by
        refine isCompact_Icc.prod ?_
        exact (isCompact_univ_pi fun i => isCompact_Icc).image (PiLp.continuous_toLp 2 (fun _ : Fin k => ℝ))
      have hsub_cpt : Set.Ioo (a 0) (b 0) ×ˢ openBox a' b' ⊆
          Set.Icc (a 0) (b 0) ×ˢ
            (WithLp.toLp 2 '' Set.univ.pi (fun i : Fin k => Set.Icc (a' i) (b' i))) := by
        rintro ⟨x, y'⟩ ⟨hx, hy'⟩
        refine ⟨⟨hx.1.le, hx.2.le⟩, WithLp.ofLp y', fun i _ => ⟨(hy' i).1.le, (hy' i).2.le⟩, rfl⟩
      have hint_prod : Integrable ((Set.Ioo (a 0) (b 0) ×ˢ openBox a' b').indicator
          (fun q : ℝ × Euc k => F (mkPt q.1 q.2))) := by
        have hmeas : MeasurableSet (Set.Ioo (a 0) (b 0) ×ˢ openBox a' b') :=
          measurableSet_Ioo.prod (measurableSet_openBox a' b')
        refine (IntegrableOn.mono_set (t := Set.Icc (a 0) (b 0) ×ˢ
            (WithLp.toLp 2 '' Set.univ.pi (fun i : Fin k => Set.Icc (a' i) (b' i))))
          ((hF.comp hmk_cont).continuousOn.integrableOn_compact hbox_cpt) hsub_cpt).integrable_indicator hmeas
      rw [Measure.volume_eq_prod, integral_prod _ hint_prod]
      rw [← integral_indicator measurableSet_Ioo]
      congr 1; ext x
      by_cases hx : x ∈ Set.Ioo (a 0) (b 0)
      · rw [Set.indicator_of_mem hx, ← integral_indicator (measurableSet_openBox a' b')]
        congr 1; ext y'
        by_cases hy' : y' ∈ openBox a' b'
        · have hmem : (x, y') ∈ Set.Ioo (a 0) (b 0) ×ˢ openBox a' b' := ⟨hx, hy'⟩
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hy']
        · have hnot : (x, y') ∉ Set.Ioo (a 0) (b 0) ×ˢ openBox a' b' := fun h => hy' h.2
          rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hy']
      · rw [Set.indicator_of_notMem hx]
        have h0 : (fun y' => (Set.Ioo (a 0) (b 0) ×ˢ openBox a' b').indicator
            (fun q => F (mkPt q.1 q.2)) (x, y')) = fun _ => (0 : ℝ) := by
          ext y'
          have hnot : (x, y') ∉ Set.Ioo (a 0) (b 0) ×ˢ openBox a' b' := fun h => hx h.1
          exact Set.indicator_of_notMem hnot _
        rw [h0, integral_zero]
    -- Fix any `j' : Fin k → ℕ` and define `ψ_{j'}(x) = ∫_{openBox a' b'} φ(x, y') boxSine a' b' j' y'`
    have hslice_orth : ∀ (j' : Fin k → ℕ) (x : ℝ), x ∈ Set.Ioo (a 0) (b 0) →
        ∫ y' in openBox a' b', φ (mkPt x y') * boxSine a' b' j' y' = 0 := by
      intro j' x hx
      let ψ : ℝ → ℝ := fun t => ∫ y' in openBox a' b', φ (mkPt t y') * boxSine a' b' j' y'
      have hψ_cont : ContinuousOn ψ (Set.Icc (a 0) (b 0)) := by
        have hK_cpt : IsCompact (WithLp.toLp 2 '' Set.univ.pi (fun i : Fin k => Set.Icc (a' i) (b' i))) :=
          (isCompact_univ_pi fun i => isCompact_Icc).image (PiLp.continuous_toLp 2 (fun _ : Fin k => ℝ))
        have hbox_sub : openBox a' b' ⊆ WithLp.toLp 2 '' Set.univ.pi (fun i : Fin k => Set.Icc (a' i) (b' i)) := by
          intro y' hy'; exact ⟨WithLp.ofLp y', fun i _ => ⟨(hy' i).1.le, (hy' i).2.le⟩, rfl⟩
        have hbox_fin : volume (openBox a' b') < ⊤ :=
          lt_of_le_of_lt (measure_mono hbox_sub) hK_cpt.measure_lt_top
        have hprod_cpt : IsCompact (Set.Icc (a 0) (b 0) ×ˢ
            (WithLp.toLp 2 '' Set.univ.pi (fun i : Fin k => Set.Icc (a' i) (b' i)))) :=
          isCompact_Icc.prod hK_cpt
        obtain ⟨M, hM⟩ := hprod_cpt.exists_bound_of_continuousOn
          ((hφ_cont.comp hmk_cont).mul ((contDiff_boxSine a' b' j').continuous.comp continuous_snd)).continuousOn
        have hdom_int : Integrable (fun _ : Euc k => max M 0) (volume.restrict (openBox a' b')) :=
          integrableOn_const hbox_fin.ne
        refine MeasureTheory.continuousOn_of_dominated (bound := fun _ => max M 0) ?_ ?_ hdom_int ?_
        · intro t _
          exact ((hφ_cont.comp (hmk_cont.comp (continuous_const.prodMk continuous_id))).mul
            (contDiff_boxSine a' b' j').continuous).aestronglyMeasurable
        · intro t ht
          refine (ae_restrict_mem (measurableSet_openBox a' b')).mono fun y' hy' => ?_
          exact (hM (t, y') ⟨ht, hbox_sub hy'⟩).trans (le_max_left _ _)
        · refine Eventually.of_forall fun y' => ?_
          exact ((hφ_cont.comp (hmk_cont.comp (continuous_id.prodMk continuous_const))).mul
            continuous_const).continuousOn
      have hψa : ψ (a 0) = 0 := by
        dsimp [ψ]
        have h0 : ∀ y' ∈ openBox a' b', φ (mkPt (a 0) y') * boxSine a' b' j' y' = 0 := fun y' hy' => by
          have hφ0 : φ (mkPt (a 0) y') = 0 := by
            refine hφ_bdry (mkPt (a 0) y') ?_ ⟨0, Or.inl rfl⟩
            intro i; refine Fin.cases ⟨le_rfl, (hab 0).le⟩ (fun r => ⟨(hy' r).1.le, (hy' r).2.le⟩) i
          rw [hφ0, zero_mul]
        exact setIntegral_eq_zero_of_forall_eq_zero h0
      have hψb : ψ (b 0) = 0 := by
        dsimp [ψ]
        have h0 : ∀ y' ∈ openBox a' b', φ (mkPt (b 0) y') * boxSine a' b' j' y' = 0 := fun y' hy' => by
          have hφ0 : φ (mkPt (b 0) y') = 0 := by
            refine hφ_bdry (mkPt (b 0) y') ?_ ⟨0, Or.inr rfl⟩
            intro i; refine Fin.cases ⟨(hab 0).le, le_rfl⟩ (fun r => ⟨(hy' r).1.le, (hy' r).2.le⟩) i
          rw [hφ0, zero_mul]
        exact setIntegral_eq_zero_of_forall_eq_zero h0
      have hψ_orth : ∀ n : ℕ, ∫ t in a 0..b 0, ψ t * sine1d (a 0) (b 0) n t = 0 := by
        intro n
        rw [intervalIntegral.integral_of_le (hab 0).le, integral_Ioc_eq_integral_Ioo]
        have hpull : ∀ t : ℝ, ψ t * sine1d (a 0) (b 0) n t =
            ∫ y' in openBox a' b', (φ (mkPt t y') * boxSine a b (Fin.cons n j') (mkPt t y')) := fun t => by
          dsimp [ψ]
          rw [← integral_mul_const]
          congr 1; ext y'
          have hprod : boxSine a b (Fin.cons n j') (mkPt t y') =
              sine1d (a 0) (b 0) n t * boxSine a' b' j' y' := by
            rw [boxSine_eq_prod_sine1d, Fin.prod_univ_succ]
            rfl
          rw [hprod]; ring
        simp_rw [hpull]
        rw [← hvol_split (fun z => φ z * boxSine a b (Fin.cons n j') z)
          (hφ_cont.mul (contDiff_boxSine a b (Fin.cons n j')).continuous)]
        exact horth (Fin.cons n j')
      exact eq_zero_of_integral_sine1d_eq_zero (hab 0) hψ_cont hψa hψb hψ_orth x ⟨hx.1.le, hx.2.le⟩
    intro y hy
    have hy0 : y 0 ∈ Set.Ioo (a 0) (b 0) := hy 0
    let y' : Euc k := WithLp.toLp 2 (fun i : Fin k => y i.succ)
    have hy' : y' ∈ openBox a' b' := fun i => hy i.succ
    have hmk_eq : mkPt (y 0) y' = y := by
      ext i; refine Fin.cases rfl (fun r => rfl) i
    rw [← hmk_eq]
    refine ih hab' (φ := fun z => φ (mkPt (y 0) z))
      (hφ_cont.comp (hmk_cont.comp (continuous_const.prodMk continuous_id))) ?_ ?_ y' hy'
    · intro z hz ⟨i, hi⟩
      refine hφ_bdry (mkPt (y 0) z) ?_ ⟨i.succ, hi⟩
      intro m; refine Fin.cases ⟨hy0.1.le, hy0.2.le⟩ hz m
    · intro j'; exact hslice_orth j' (y 0) hy0

/-- Pointwise uniformly convergent sine expansion for every `f ∈ C_c^∞(openBox a b)`. -/
theorem hasSum_boxSine {k : ℕ} {a b : Fin k → ℝ} (hab : ∀ i, a i < b i)
    (f : TestFnPlane k (openBox a b)) (y : Euc k) (hy : y ∈ openBox a b) :
    HasSum (fun j : Fin k → ℕ => boxCoeff a b f.toFun j * boxSine a b j y) (f.toFun y) := by
  set M_sin : ℝ := ∏ i : Fin k, Real.sqrt (2 / (b i - a i))
  have hM_nn : 0 ≤ M_sin := Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _
  obtain ⟨C, hC_nn, hC⟩ := boxCoeff_decay hab f k
  have hsum_dom : Summable (fun j : Fin k → ℕ => C * M_sin * ((1 + (boxFreq a b j) ^ 2) ^ k)⁻¹) :=
    (summable_inv_one_add_boxFreq_pow hab).mul_left (C * M_sin)
  have hbound : ∀ (j : Fin k → ℕ) (z : Euc k),
      ‖boxCoeff a b f.toFun j * boxSine a b j z‖ ≤ C * M_sin * ((1 + (boxFreq a b j) ^ 2) ^ k)⁻¹ := by
    intro j z
    rw [Real.norm_eq_abs, abs_mul]
    have hpos : 0 < (1 + (boxFreq a b j) ^ 2) ^ k := by positivity
    have hc_le : |boxCoeff a b f.toFun j| ≤ C * ((1 + (boxFreq a b j) ^ 2) ^ k)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hpos]; exact hC j
    calc |boxCoeff a b f.toFun j| * |boxSine a b j z|
        ≤ (C * ((1 + (boxFreq a b j) ^ 2) ^ k)⁻¹) * M_sin :=
          mul_le_mul hc_le (abs_boxSine_le a b j z) (abs_nonneg _) (by positivity)
      _ = C * M_sin * ((1 + (boxFreq a b j) ^ 2) ^ k)⁻¹ := by ring
  have hsum_y : ∀ z : Euc k, Summable (fun j : Fin k → ℕ => boxCoeff a b f.toFun j * boxSine a b j z) :=
    fun z => Summable.of_norm_bounded hsum_dom (fun j => hbound j z)
  let S : Euc k → ℝ := fun z => ∑' j : Fin k → ℕ, boxCoeff a b f.toFun j * boxSine a b j z
  have hS_cont : Continuous S :=
    continuous_tsum (fun j => continuous_const.mul (contDiff_boxSine a b j).continuous) hsum_dom hbound
  have hS_bdry : ∀ z : Euc k, (∀ i, z i ∈ Set.Icc (a i) (b i)) →
      (∃ i, z i = a i ∨ z i = b i) → S z = 0 := by
    intro z _ ⟨i₀, hi₀⟩
    dsimp [S]
    have h0 : ∀ j : Fin k → ℕ, boxSine a b j z = 0 := fun j => by
      rw [boxSine_eq_prod_sine1d]
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      unfold sine1d
      rcases hi₀ with ha | hb
      · rw [ha, sub_self, mul_zero, zero_div, Real.sin_zero, mul_zero]
      · rw [hb]
        have hne : b i₀ - a i₀ ≠ 0 := (sub_pos.mpr (hab i₀)).ne'
        have harg : Real.pi * ((j i₀ + 1 : ℕ) : ℝ) * (b i₀ - a i₀) / (b i₀ - a i₀) =
            ((j i₀ + 1 : ℕ) : ℝ) * Real.pi := by field_simp [hne]
        rw [harg, Real.sin_nat_mul_pi, mul_zero]
    simp [h0]
  have hf_bdry : ∀ z : Euc k, (∀ i, z i ∈ Set.Icc (a i) (b i)) →
      (∃ i, z i = a i ∨ z i = b i) → f.toFun z = 0 := by
    intro z _ ⟨i₀, hi₀⟩
    by_contra hne
    have hmem := f.tsupport_subset (subset_tsupport f.toFun hne) i₀
    rcases hi₀ with ha | hb <;> linarith [hmem.1, hmem.2]
  have horth : ∀ m : Fin k → ℕ, ∫ z in openBox a b, (f.toFun z - S z) * boxSine a b m z = 0 := by
    intro m
    have hK_cpt : IsCompact (WithLp.toLp 2 '' Set.univ.pi (fun i : Fin k => Set.Icc (a i) (b i))) :=
      (isCompact_univ_pi fun i => isCompact_Icc).image (PiLp.continuous_toLp 2 (fun _ : Fin k => ℝ))
    have hbox_sub : openBox a b ⊆ WithLp.toLp 2 '' Set.univ.pi (fun i : Fin k => Set.Icc (a i) (b i)) :=
      fun z hz => ⟨WithLp.ofLp z, fun i _ => ⟨(hz i).1.le, (hz i).2.le⟩, rfl⟩
    have hbox_fin : volume (openBox a b) < ⊤ :=
      lt_of_le_of_lt (measure_mono hbox_sub) hK_cpt.measure_lt_top
    have hint_f : IntegrableOn (fun z => f.toFun z * boxSine a b m z) (openBox a b) :=
      (f.contDiff.continuous.mul (contDiff_boxSine a b m).continuous).integrable_of_hasCompactSupport
        f.hasCompactSupport.mul_right |>.integrableOn
    have hint_S : IntegrableOn (fun z => S z * boxSine a b m z) (openBox a b) := by
      have hdom_const : IntegrableOn (fun _ : Euc k =>
          (∑' j, C * M_sin * ((1 + (boxFreq a b j) ^ 2) ^ k)⁻¹) * M_sin) (openBox a b) :=
        integrableOn_const hbox_fin.ne
      refine Integrable.mono' hdom_const
        ((hS_cont.mul (contDiff_boxSine a b m).continuous).aestronglyMeasurable) ?_
      refine Eventually.of_forall fun z => ?_
      rw [Real.norm_eq_abs, abs_mul]
      have hSz : |S z| ≤ ∑' j, C * M_sin * ((1 + (boxFreq a b j) ^ 2) ^ k)⁻¹ := by
        calc |∑' j, boxCoeff a b f.toFun j * boxSine a b j z|
            = ‖∑' j, boxCoeff a b f.toFun j * boxSine a b j z‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∑' j, ‖boxCoeff a b f.toFun j * boxSine a b j z‖ := norm_tsum_le_tsum_norm (hsum_y z).norm
          _ ≤ ∑' j, C * M_sin * ((1 + (boxFreq a b j) ^ 2) ^ k)⁻¹ :=
              Summable.tsum_le_tsum (fun j => hbound j z) (hsum_y z).norm hsum_dom
      exact mul_le_mul hSz (abs_boxSine_le a b m z) (abs_nonneg _)
        (tsum_nonneg fun _ => by positivity)
    have hS_int : ∫ z in openBox a b, S z * boxSine a b m z = boxCoeff a b f.toFun m := by
      have hrew : (fun z => S z * boxSine a b m z) =
          fun z => ∑' j : Fin k → ℕ, (boxCoeff a b f.toFun j * boxSine a b j z) * boxSine a b m z := by
        ext z; dsimp [S]; exact (tsum_mul_right (f := fun j => boxCoeff a b f.toFun j * boxSine a b j z)).symm
      rw [hrew]
      have hswap : ∫ z in openBox a b, ∑' j, (boxCoeff a b f.toFun j * boxSine a b j z) * boxSine a b m z =
          ∑' j, ∫ z in openBox a b, (boxCoeff a b f.toFun j * boxSine a b j z) * boxSine a b m z := by
        refine MeasureTheory.integral_tsum ?_ ?_
        · intro j
          exact (((continuous_const.mul (contDiff_boxSine a b j).continuous).mul
            (contDiff_boxSine a b m).continuous).aestronglyMeasurable)
        · have hle_int : ∑' j, ∫⁻ z in openBox a b,
              ‖(boxCoeff a b f.toFun j * boxSine a b j z) * boxSine a b m z‖ₑ ≤
              ∑' j, ENNReal.ofReal (C * M_sin * ((1 + (boxFreq a b j) ^ 2) ^ k)⁻¹ * M_sin) *
                volume (openBox a b) := by
            refine ENNReal.tsum_le_tsum fun j => ?_
            calc ∫⁻ z in openBox a b, ‖(boxCoeff a b f.toFun j * boxSine a b j z) * boxSine a b m z‖ₑ
                ≤ ∫⁻ _z in openBox a b,
                    ENNReal.ofReal (C * M_sin * ((1 + (boxFreq a b j) ^ 2) ^ k)⁻¹ * M_sin) := by
                  refine setLIntegral_mono' (measurableSet_openBox a b) fun z _ => ?_
                  rw [Real.enorm_eq_ofReal_abs, abs_mul]
                  exact ENNReal.ofReal_le_ofReal (mul_le_mul (by simpa [Real.norm_eq_abs] using hbound j z)
                    (abs_boxSine_le a b m z) (abs_nonneg _) (by positivity))
              _ = ENNReal.ofReal (C * M_sin * ((1 + (boxFreq a b j) ^ 2) ^ k)⁻¹ * M_sin) *
                    volume (openBox a b) := by
                  rw [MeasureTheory.setLIntegral_const]
          refine (lt_of_le_of_lt hle_int ?_).ne
          rw [ENNReal.tsum_mul_right]
          refine ENNReal.mul_lt_top ?_ hbox_fin
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (hsum_dom.mul_right M_sin)]
          exact ENNReal.ofReal_lt_top
      rw [hswap]
      have hterm : ∀ j : Fin k → ℕ,
          ∫ z in openBox a b, (boxCoeff a b f.toFun j * boxSine a b j z) * boxSine a b m z =
          if j = m then boxCoeff a b f.toFun m else 0 := fun j => by
        have hmul : (fun z => (boxCoeff a b f.toFun j * boxSine a b j z) * boxSine a b m z) =
            fun z => boxCoeff a b f.toFun j * (boxSine a b j z * boxSine a b m z) := by
          ext z; ring
        rw [hmul, integral_const_mul, integral_boxSine_mul hab j m]
        split_ifs with hjm
        · subst hjm; ring
        · ring
      simp_rw [hterm]
      rw [tsum_ite_eq]
    have hsub : ∫ z in openBox a b, (f.toFun z - S z) * boxSine a b m z =
        (∫ z in openBox a b, f.toFun z * boxSine a b m z) -
        (∫ z in openBox a b, S z * boxSine a b m z) := by
      simp_rw [sub_mul]; exact integral_sub hint_f hint_S
    rw [hsub, hS_int]
    exact sub_self _
  have heq : f.toFun y - S y = 0 :=
    eq_zero_of_integral_boxSine_eq_zero hab (f.contDiff.continuous.sub hS_cont)
      (fun z hz hbd => by
        change f.toFun z - S z = 0
        rw [hf_bdry z hz hbd, hS_bdry z hz hbd, sub_zero]) horth y hy
  have hSy : S y = f.toFun y := by linarith
  rw [← hSy]
  exact (hsum_y y).hasSum

end SlabTransmission.BoxEigenbasis
end
