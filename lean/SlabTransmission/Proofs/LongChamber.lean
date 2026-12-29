-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SlabTransmission.Proofs.ScreensAndEnergy

@[expose] public section

open MeasureTheory Set Filter Topology Real Classical
open scoped ENNReal ContDiff RealInnerProductSpace

noncomputable section

namespace SlabTransmission.LongChamber

open SlabTransmission.FreeSlab SlabTransmission.BoxEigenbasis
open SlabTransmission.BoxPairing SlabTransmission.ScreensAndEnergy

/-!
# Long-Chamber Energy Asymptotics and Energy Continuity of `boxKernel`

This module proves the two `boxKernel` energy-dependence theorems needed for
`Theorem_3_Class_Prop` part (4):
1. `continuousOn_boxKernel_energy`: for a fixed box `(a, b)`, `E ↦ boxKernel E h a b x y`
   is continuous on `(-∞, π² / h²)`.
2. `tendsto_longChamber_boxKernel_ratio`: on a long chamber `(b₀, 2R) × D` with `k ≥ 2`,
   the energy-perturbed ratio
   `boxKernel (E + t / R) h (longBoxA b₀ a) (longBoxB R b) (longChamberPt x_pt R) y_pt /`
   `boxKernel E h (longBoxA b₀ a) (longBoxB R b) (longChamberPt x_pt R) y_pt`
   converges to `exp (t / (2 * longChamberRate h E a b))` as `R → +∞`.
-/

/-! ## Section 1: Energy Continuity of `gFunc` and `boxKernel` (Lemma 1) -/

private lemma gFunc_eq_of_sub_eq {E₁ E₂ h r₁ r₂ : ℝ} (hsub : r₁ ^ 2 - E₁ = r₂ ^ 2 - E₂) :
    gFunc E₁ h r₁ = gFunc E₂ h r₂ := by
  have hlt : r₁ ^ 2 < E₁ ↔ r₂ ^ 2 < E₂ := by constructor <;> intro h <;> linarith
  have heq : r₁ ^ 2 = E₁ ↔ r₂ ^ 2 = E₂ := by constructor <;> intro h <;> linarith
  have h1 : E₁ - r₁ ^ 2 = E₂ - r₂ ^ 2 := by linarith
  unfold gFunc
  by_cases hA : r₁ ^ 2 < E₁
  · simp only [hA, hlt.mp hA, ↓reduceIte, h1]
  · simp only [hA, show ¬ r₂ ^ 2 < E₂ from fun h => hA (hlt.mpr h), ↓reduceIte]
    by_cases hC : r₁ ^ 2 = E₁
    · simp only [hC, heq.mp hC, ↓reduceIte]
    · simp only [hC, show r₂ ^ 2 ≠ E₂ from fun h => hC (heq.mpr h), ↓reduceIte, hsub]

private lemma gFunc_mono_energy {E₁ E₂ h r : ℝ} (hh : 0 < h)
    (hE₂ : E₂ < Real.pi ^ 2 / h ^ 2) (h12 : E₁ ≤ E₂) (hr : 0 ≤ r) :
    gFunc E₁ h r ≤ gFunc E₂ h r := by
  set r' : ℝ := Real.sqrt (r ^ 2 + (E₂ - E₁))
  have hsq : r' ^ 2 = r ^ 2 + (E₂ - E₁) := Real.sq_sqrt (by nlinarith [sq_nonneg r])
  rw [gFunc_eq_of_sub_eq (r₂ := r') (E₂ := E₂) (by linarith)]
  exact gFunc_antitone hh hE₂ hr (by rw [← Real.sqrt_sq hr]; exact Real.sqrt_le_sqrt (by linarith))

private lemma continuousOn_gFunc_energy {h : ℝ} (hh : 0 < h) (r : ℝ) :
    ContinuousOn (fun E : ℝ => gFunc E h r) (Set.Iio (Real.pi ^ 2 / h ^ 2)) := by
  intro E₀ hE₀
  have hE₀_lt : E₀ < Real.pi ^ 2 / h ^ 2 := hE₀
  set E_hi : ℝ := (E₀ + Real.pi ^ 2 / h ^ 2) / 2
  have hE_hi : E_hi < Real.pi ^ 2 / h ^ 2 := by dsimp [E_hi]; linarith
  have hev : (fun E : ℝ => gFunc E h r) =ᶠ[𝓝 E₀]
      fun E : ℝ => gFunc E_hi h (Real.sqrt (r ^ 2 + (E_hi - E))) := by
    filter_upwards [Iio_mem_nhds (show E₀ < E_hi by dsimp [E_hi]; linarith)] with E hE
    have hsq : (Real.sqrt (r ^ 2 + (E_hi - E))) ^ 2 = r ^ 2 + (E_hi - E) :=
      Real.sq_sqrt (by nlinarith [sq_nonneg r, Set.mem_Iio.mp hE])
    exact gFunc_eq_of_sub_eq (by linarith)
  have hcont : Continuous (fun E : ℝ => gFunc E_hi h (Real.sqrt (r ^ 2 + (E_hi - E)))) :=
    (continuousOn_gFunc hh hE_hi).comp_continuous
      (Real.continuous_sqrt.comp (continuous_const.add (continuous_const.sub continuous_id)))
      fun _ => Real.sqrt_nonneg _
  exact (hcont.continuousAt.congr hev.symm).continuousWithinAt

private lemma summable_pi_prod_nat {k : ℕ} {f : Fin k → ℕ → ℝ}
    (hnn : ∀ i n, 0 ≤ f i n) (hsum : ∀ i, Summable (f i)) :
    Summable (fun j : Fin k → ℕ => ∏ i : Fin k, f i (j i)) := by
  induction k with
  | zero => exact Summable.of_finite
  | succ k ih =>
    let e : (ℕ × (Fin k → ℕ)) ≃ (Fin (k + 1) → ℕ) := Fin.consEquiv (fun _ : Fin (k + 1) => ℕ)
    rw [← e.summable_iff]
    have hcomp : (fun j : Fin (k + 1) → ℕ => ∏ i : Fin (k + 1), f i (j i)) ∘ e =
        fun p : ℕ × (Fin k → ℕ) => f 0 p.1 * ∏ i : Fin k, f i.succ (p.2 i) := by
      ext ⟨n, j⟩; simp [e, Fin.prod_univ_succ]
    rw [hcomp]
    exact (hsum 0).mul_of_nonneg (ih (fun i => hnn i.succ) (fun i => hsum i.succ))
      (hnn 0) (fun j => Finset.prod_nonneg fun i _ => hnn i.succ (j i))

private lemma summable_exp_neg_boxFreq {k : ℕ} {a b : Fin k → ℝ} (hab : ∀ i, a i < b i)
    {c : ℝ} (hc : 0 < c) :
    Summable (fun j : Fin k → ℕ => Real.exp (-c * boxFreq a b j)) := by
  let α : Fin k → ℝ := fun i => c * Real.pi / (((k : ℝ) + 1) * (b i - a i))
  have hα : ∀ i, 0 < α i := fun i => by have := sub_pos.mpr (hab i); dsimp [α]; positivity
  let f : Fin k → ℕ → ℝ := fun i n => Real.exp (-α i * ((n : ℝ) + 1))
  have hf_sum : ∀ i, Summable (f i) := fun i => by
    have hq : Real.exp (-α i) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (hα i))
    have hrew : f i = fun n => Real.exp (-α i) * (Real.exp (-α i)) ^ n := by
      ext n; dsimp [f]; rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; ring
    rw [hrew]; exact (summable_geometric_of_lt_one (Real.exp_pos _).le hq).mul_left _
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun j => ?_)
    (summable_pi_prod_nat (fun _ _ => (Real.exp_pos _).le) hf_sum)
  rw [← Real.exp_sum]; refine Real.exp_le_exp.mpr ?_
  have hterm : ∀ i : Fin k, α i * ((j i : ℝ) + 1) ≤ (c / ((k : ℝ) + 1)) * boxFreq a b j := fun i => by
    have hL : 0 < b i - a i := sub_pos.mpr (hab i)
    have hcoord : Real.pi * ((j i + 1 : ℕ) : ℝ) / (b i - a i) ≤ boxFreq a b j := by
      unfold boxFreq
      rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.pi * ((j i + 1 : ℕ) : ℝ) / (b i - a i))]
      exact Real.sqrt_le_sqrt (Finset.single_le_sum
        (f := fun r => (Real.pi * ((j r + 1 : ℕ) : ℝ) / (b r - a r)) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
    have heq : α i * ((j i : ℝ) + 1) = (c / ((k : ℝ) + 1)) * (Real.pi * ((j i + 1 : ℕ) : ℝ) / (b i - a i)) := by
      dsimp [α]; push_cast; field_simp [hL.ne', show (k : ℝ) + 1 ≠ 0 by positivity]
    rw [heq]; exact mul_le_mul_of_nonneg_left hcoord (by positivity)
  have hsum_le : ∑ i : Fin k, α i * ((j i : ℝ) + 1) ≤ c * boxFreq a b j := by
    have hbf_nn : 0 ≤ (c / ((k : ℝ) + 1)) * boxFreq a b j := mul_nonneg (by positivity) (boxFreq_nonneg a b j)
    calc ∑ i : Fin k, α i * ((j i : ℝ) + 1)
        ≤ ∑ _i : Fin k, (c / ((k : ℝ) + 1)) * boxFreq a b j := Finset.sum_le_sum fun i _ => hterm i
      _ = (k : ℝ) * ((c / ((k : ℝ) + 1)) * boxFreq a b j) := by simp
      _ ≤ ((k : ℝ) + 1) * ((c / ((k : ℝ) + 1)) * boxFreq a b j) := by linarith
      _ = c * boxFreq a b j := by field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]
  have hneg : ∑ i : Fin k, -α i * ((j i : ℝ) + 1) = -∑ i : Fin k, α i * ((j i : ℝ) + 1) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
  rw [hneg]; linarith

/-- **Lemma 1 (Energy continuity of `boxKernel`)**: for any fixed box `(a, b)` and `x, y : Euc k`,
`E ↦ boxKernel E h a b x y` is continuous on `(-∞, π² / h²)`. -/
theorem continuousOn_boxKernel_energy {k : ℕ} (_hk : 1 ≤ k) {h : ℝ} (hh : 0 < h)
    {a b : Fin k → ℝ} (hab : ∀ i, a i < b i) (x y : Euc k) :
    ContinuousOn (fun E : ℝ => SlabTransmission.ScreensAndEnergy.boxKernel E h a b x y)
      (Set.Iio (Real.pi ^ 2 / h ^ 2)) := by
  intro E₀ hE₀
  have hE₀_lt : E₀ < Real.pi ^ 2 / h ^ 2 := hE₀
  set E_hi : ℝ := (E₀ + Real.pi ^ 2 / h ^ 2) / 2
  have hE_hi : E_hi < Real.pi ^ 2 / h ^ 2 := by dsimp [E_hi]; linarith
  obtain ⟨C, _, hC⟩ := boxKernel_summable_bound hh hE_hi hab
  have hsumm : Summable (fun j : Fin k → ℕ => C * Real.exp (-(h / 2) * boxFreq a b j)) :=
    (summable_exp_neg_boxFreq hab (by positivity : 0 < h / 2)).mul_left C
  have hcont_Iio : ContinuousOn
      (fun E : ℝ => SlabTransmission.ScreensAndEnergy.boxKernel E h a b x y) (Set.Iio E_hi) := by
    unfold SlabTransmission.ScreensAndEnergy.boxKernel
    refine continuousOn_tsum (fun j => ?_) hsumm (fun j E hE => ?_)
    · exact (((continuousOn_gFunc_energy hh (boxFreq a b j)).mono
        (fun E hE => lt_trans hE hE_hi)).mul continuousOn_const).mul continuousOn_const
    · have hE_lt : E < Real.pi ^ 2 / h ^ 2 := lt_trans hE hE_hi
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (gFunc_pos hh hE_lt (boxFreq_nonneg a b j))]
      have hhi := hC j x y
      rw [abs_mul, abs_mul, abs_of_pos (gFunc_pos hh hE_hi (boxFreq_nonneg a b j))] at hhi
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (gFunc_mono_energy hh hE_hi (le_of_lt hE) (boxFreq_nonneg a b j)) (abs_nonneg _))
        (abs_nonneg _)).trans hhi
  exact (hcont_Iio.continuousAt (Iio_mem_nhds (show E₀ < E_hi by dsimp [E_hi]; linarith))).continuousWithinAt

/-! ## Section 2: Exact 1D Axes-Swap Identity for the 1D Box Kernel -/

private lemma intervalIntegral_tsum_of_bound {a₀ b₀ : ℝ} (hab : a₀ < b₀)
    (f : ℕ → ℝ → ℝ) {u : ℕ → ℝ} (hf : ∀ n, Continuous (f n)) (hu : Summable u)
    (hu_nn : ∀ n, 0 ≤ u n) (hbd : ∀ n x, |f n x| ≤ u n) :
    ∫ x in a₀..b₀, (∑' n : ℕ, f n x) = ∑' n : ℕ, ∫ x in a₀..b₀, f n x := by
  simp_rw [intervalIntegral.integral_of_le hab.le]
  refine MeasureTheory.integral_tsum (fun n => (hf n).aestronglyMeasurable) ?_
  have hle : ∀ n : ℕ, ∫⁻ x in Set.Ioc a₀ b₀, ‖f n x‖ₑ ≤ ENNReal.ofReal (u n) * volume (Set.Ioc a₀ b₀) := fun n => by
    calc ∫⁻ x in Set.Ioc a₀ b₀, ‖f n x‖ₑ
        ≤ ∫⁻ _x in Set.Ioc a₀ b₀, ENNReal.ofReal (u n) :=
          lintegral_mono fun x => by rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (hbd n x)
      _ = ENNReal.ofReal (u n) * volume (Set.Ioc a₀ b₀) := by rw [setLIntegral_const]
  refine (lt_of_le_of_lt (tsum_le_tsum hle) ?_).ne
  rw [ENNReal.tsum_mul_right]
  refine ENNReal.mul_lt_top ?_ (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
  rw [← ENNReal.ofReal_tsum_of_nonneg hu_nn hu]; exact ENNReal.ofReal_lt_top

private def green1d (a₀ b₀ κ x y : ℝ) : ℝ :=
  if x ≤ y then
    Real.sinh (κ * (x - a₀)) * Real.sinh (κ * (b₀ - y)) / (κ * Real.sinh (κ * (b₀ - a₀)))
  else
    Real.sinh (κ * (y - a₀)) * Real.sinh (κ * (b₀ - x)) / (κ * Real.sinh (κ * (b₀ - a₀)))

private def dualModeFreq (h : ℝ) (n : ℕ) : ℝ := Real.pi * ((n + 1 : ℕ) : ℝ) / h

private def dualKappa (E₁ h : ℝ) (n : ℕ) : ℝ := Real.sqrt ((dualModeFreq h n) ^ 2 - E₁)

private def boxKernel1d (E₁ h a₀ b₀ x y : ℝ) : ℝ :=
  ∑' m : ℕ, gFunc E₁ h (Real.pi * ((m + 1 : ℕ) : ℝ) / (b₀ - a₀)) * sine1d a₀ b₀ m x * sine1d a₀ b₀ m y

private lemma dualModeFreq_pos {h : ℝ} (hh : 0 < h) (n : ℕ) : 0 < dualModeFreq h n := by
  unfold dualModeFreq; positivity

private lemma dualModeFreq_sq_ge {h : ℝ} (n : ℕ) : Real.pi ^ 2 / h ^ 2 ≤ (dualModeFreq h n) ^ 2 := by
  unfold dualModeFreq; rw [div_pow, mul_pow]
  have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hsq : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
  exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg Real.pi]) (sq_nonneg h)

private lemma dualKappa_sq {E₁ h : ℝ} (_hh : 0 < h) (hE₁ : E₁ < Real.pi ^ 2 / h ^ 2) (n : ℕ) :
    (dualKappa E₁ h n) ^ 2 = (dualModeFreq h n) ^ 2 - E₁ :=
  Real.sq_sqrt (by linarith [dualModeFreq_sq_ge (h := h) n])

private lemma dualKappa_pos {E₁ h : ℝ} (_hh : 0 < h) (hE₁ : E₁ < Real.pi ^ 2 / h ^ 2) (n : ℕ) :
    0 < dualKappa E₁ h n :=
  Real.sqrt_pos.mpr (by linarith [dualModeFreq_sq_ge (h := h) n])

private lemma sinh_prod_div_sinh_eq {A B C : ℝ} (hABC : 0 < A + B + C) :
    Real.sinh A * Real.sinh B / Real.sinh (A + B + C) =
      (1 / 2 : ℝ) * Real.exp (-C) *
        ((1 - Real.exp (-2 * A)) * (1 - Real.exp (-2 * B)) /
          (1 - Real.exp (-2 * (A + B + C)))) := by
  have hden : 1 - Real.exp (-2 * (A + B + C)) ≠ 0 := by
    linarith [Real.exp_lt_one_iff.mpr (show -2 * (A + B + C) < 0 by linarith)]
  have hsinh_rew : ∀ u : ℝ, Real.sinh u = (1 / 2 : ℝ) * Real.exp u * (1 - Real.exp (-2 * u)) := fun u => by
    rw [Real.sinh_eq, mul_sub, mul_one, mul_assoc, ← Real.exp_add, show u + -2 * u = -u by ring]; ring
  rw [hsinh_rew A, hsinh_rew B, hsinh_rew (A + B + C)]
  have hexp_comb : Real.exp A * Real.exp B / Real.exp (A + B + C) = Real.exp (-C) := by
    rw [← Real.exp_add, ← Real.exp_sub]; congr 1; ring
  calc (1 / 2 : ℝ) * Real.exp A * (1 - Real.exp (-2 * A)) *
          ((1 / 2 : ℝ) * Real.exp B * (1 - Real.exp (-2 * B))) /
        ((1 / 2 : ℝ) * Real.exp (A + B + C) * (1 - Real.exp (-2 * (A + B + C))))
      = (1 / 2 : ℝ) * (Real.exp A * Real.exp B / Real.exp (A + B + C)) *
        ((1 - Real.exp (-2 * A)) * (1 - Real.exp (-2 * B)) / (1 - Real.exp (-2 * (A + B + C)))) := by
        field_simp [(Real.exp_pos (A + B + C)).ne', hden]
    _ = _ := by rw [hexp_comb]

private lemma green1d_pos_and_le {a₀ b₀ κ x y : ℝ} (hκ : 0 < κ)
    (hy : a₀ < y) (hyx : y < x) (hx : x < b₀) :
    0 < green1d a₀ b₀ κ x y ∧ green1d a₀ b₀ κ x y ≤ (2 * κ)⁻¹ * Real.exp (-κ * (x - y)) := by
  unfold green1d; simp only [not_le.mpr hyx, ↓reduceIte]
  set A := κ * (y - a₀); set B := κ * (b₀ - x); set C := κ * (x - y)
  have hA : 0 < A := mul_pos hκ (sub_pos.mpr hy)
  have hB : 0 < B := mul_pos hκ (sub_pos.mpr hx)
  have hC : 0 < C := mul_pos hκ (sub_pos.mpr hyx)
  have hsum : A + B + C = κ * (b₀ - a₀) := by dsimp [A, B, C]; ring
  have hrew : Real.sinh (κ * (y - a₀)) * Real.sinh (κ * (b₀ - x)) / (κ * Real.sinh (κ * (b₀ - a₀))) =
      κ⁻¹ * (Real.sinh A * Real.sinh B / Real.sinh (A + B + C)) := by
    rw [← hsum]; dsimp [A, B]; field_simp [hκ.ne']
  rw [hrew, sinh_prod_div_sinh_eq (by linarith)]
  have h1A : 0 < 1 - Real.exp (-2 * A) := by linarith [Real.exp_lt_one_iff.mpr (show -2 * A < 0 by linarith)]
  have h1B : 0 < 1 - Real.exp (-2 * B) := by linarith [Real.exp_lt_one_iff.mpr (show -2 * B < 0 by linarith)]
  have h1ABC : 0 < 1 - Real.exp (-2 * (A + B + C)) := by
    linarith [Real.exp_lt_one_iff.mpr (show -2 * (A + B + C) < 0 by linarith)]
  have h1B_le : 1 - Real.exp (-2 * B) ≤ 1 - Real.exp (-2 * (A + B + C)) := by
    linarith [Real.exp_le_exp.mpr (show -2 * (A + B + C) ≤ -2 * B by linarith)]
  refine ⟨by positivity, ?_⟩
  have hfrac : (1 - Real.exp (-2 * A)) * (1 - Real.exp (-2 * B)) / (1 - Real.exp (-2 * (A + B + C))) ≤ 1 := by
    rw [div_le_one h1ABC]
    have h1A_le : 1 - Real.exp (-2 * A) ≤ 1 := by linarith [Real.exp_pos (-2 * A)]
    nlinarith
  calc κ⁻¹ * ((1 / 2 : ℝ) * Real.exp (-C) *
          ((1 - Real.exp (-2 * A)) * (1 - Real.exp (-2 * B)) / (1 - Real.exp (-2 * (A + B + C)))))
      ≤ κ⁻¹ * ((1 / 2 : ℝ) * Real.exp (-C) * 1) := by gcongr
    _ = (2 * κ)⁻¹ * Real.exp (-κ * (x - y)) := by dsimp [C]; field_simp [hκ.ne']

private lemma green1d_continuous (a₀ b₀ κ y : ℝ) : Continuous (fun x => green1d a₀ b₀ κ x y) := by
  unfold green1d
  exact Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const fun x hx => by rw [hx]

private lemma green1d_left (a₀ b₀ κ y : ℝ) (hy : a₀ ≤ y) : green1d a₀ b₀ κ a₀ y = 0 := by
  unfold green1d; simp [hy]

private lemma green1d_right (a₀ b₀ κ y : ℝ) (hy : y ≤ b₀) : green1d a₀ b₀ κ b₀ y = 0 := by
  unfold green1d; split_ifs with h
  · have : y = b₀ := le_antisymm hy h; subst this; simp
  · simp

private lemma integral_sinh_mul_sin (κ r L : ℝ) (hκ : 0 < κ) :
    ∫ u in (0 : ℝ)..L, Real.sinh (κ * u) * Real.sin (r * u) =
      (κ * Real.cosh (κ * L) * Real.sin (r * L) - r * Real.sinh (κ * L) * Real.cos (r * L)) /
        (r ^ 2 + κ ^ 2) := by
  have hden : r ^ 2 + κ ^ 2 ≠ 0 := by positivity
  let F : ℝ → ℝ := fun u =>
    (κ * Real.cosh (κ * u) * Real.sin (r * u) - r * Real.sinh (κ * u) * Real.cos (r * u)) / (r ^ 2 + κ ^ 2)
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) L, HasDerivAt F (Real.sinh (κ * u) * Real.sin (r * u)) u := fun u _ => by
    have h1 : HasDerivAt (fun t => Real.cosh (κ * t)) (Real.sinh (κ * u) * κ) u :=
      (Real.hasDerivAt_cosh _).comp u (by simpa using (hasDerivAt_id u).const_mul κ)
    have h2 : HasDerivAt (fun t => Real.sin (r * t)) (Real.cos (r * u) * r) u :=
      (Real.hasDerivAt_sin _).comp u (by simpa using (hasDerivAt_id u).const_mul r)
    have h3 : HasDerivAt (fun t => Real.sinh (κ * t)) (Real.cosh (κ * u) * κ) u :=
      (Real.hasDerivAt_sinh _).comp u (by simpa using (hasDerivAt_id u).const_mul κ)
    have h4 : HasDerivAt (fun t => Real.cos (r * t)) (-Real.sin (r * u) * r) u :=
      (Real.hasDerivAt_cos _).comp u (by simpa using (hasDerivAt_id u).const_mul r)
    convert (((h1.const_mul κ).mul h2).sub ((h3.const_mul r).mul h4)).div_const (r ^ 2 + κ ^ 2) using 1
    field_simp [hden]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp [F]

private lemma integral_green1d_sine1d {a₀ b₀ κ y : ℝ} (hab : a₀ < b₀) (hκ : 0 < κ)
    (hy1 : a₀ < y) (hy2 : y < b₀) (m : ℕ) :
    ∫ x in a₀..b₀, green1d a₀ b₀ κ x y * sine1d a₀ b₀ m x =
      ((Real.pi * ((m + 1 : ℕ) : ℝ) / (b₀ - a₀)) ^ 2 + κ ^ 2)⁻¹ * sine1d a₀ b₀ m y := by
  set L := b₀ - a₀; have hL : 0 < L := sub_pos.mpr hab
  set r := Real.pi * ((m + 1 : ℕ) : ℝ) / L; set c := Real.sqrt (2 / L)
  have hsinhL : Real.sinh (κ * L) ≠ 0 := (Real.sinh_pos_iff.mpr (mul_pos hκ hL)).ne'
  have hden : r ^ 2 + κ ^ 2 ≠ 0 := by positivity
  have hint : ∀ u v, IntervalIntegrable (fun x => green1d a₀ b₀ κ x y * sine1d a₀ b₀ m x) volume u v :=
    fun u v => ((green1d_continuous a₀ b₀ κ y).mul (contDiff_sine1d a₀ b₀ m).continuous).intervalIntegrable u v
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint a₀ y) (hint y b₀)]
  have hsin_refl : ∀ x : ℝ, Real.sin (r * (x - a₀)) = (-1 : ℝ) ^ m * Real.sin (r * (b₀ - x)) := fun x => by
    have harg : r * (x - a₀) = ((m + 1 : ℕ) : ℝ) * Real.pi - r * (b₀ - x) := by
      dsimp [r, L]; field_simp [hL.ne']; ring
    rw [harg, Real.sin_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi, pow_succ]; ring
  have hleft : ∫ x in a₀..y, green1d a₀ b₀ κ x y * sine1d a₀ b₀ m x =
      c * (Real.sinh (κ * (b₀ - y)) / (κ * Real.sinh (κ * L))) *
        ∫ u in (0 : ℝ)..(y - a₀), Real.sinh (κ * u) * Real.sin (r * u) := by
    have hcongr : ∫ x in a₀..y, green1d a₀ b₀ κ x y * sine1d a₀ b₀ m x =
        ∫ x in a₀..y, c * (Real.sinh (κ * (b₀ - y)) / (κ * Real.sinh (κ * L))) *
          (Real.sinh (κ * (x - a₀)) * Real.sin (r * (x - a₀))) :=
      intervalIntegral.integral_congr fun x hx => by
        rw [Set.uIcc_of_le hy1.le] at hx; unfold green1d sine1d; simp only [hx.2, ↓reduceIte]
        have : Real.pi * ((m + 1 : ℕ) : ℝ) * (x - a₀) / (b₀ - a₀) = r * (x - a₀) := by dsimp [r, L]; ring
        rw [this]; dsimp [c, L]; ring
    rw [hcongr, intervalIntegral.integral_const_mul]
    congr 1; simpa [sub_self] using intervalIntegral.integral_comp_sub_right
      (fun u => Real.sinh (κ * u) * Real.sin (r * u)) a₀ (a := a₀) (b := y)
  have hright : ∫ x in y..b₀, green1d a₀ b₀ κ x y * sine1d a₀ b₀ m x =
      c * (Real.sinh (κ * (y - a₀)) / (κ * Real.sinh (κ * L))) * (-1 : ℝ) ^ m *
        ∫ v in (0 : ℝ)..(b₀ - y), Real.sinh (κ * v) * Real.sin (r * v) := by
    have hcongr : ∫ x in y..b₀, green1d a₀ b₀ κ x y * sine1d a₀ b₀ m x =
        ∫ x in y..b₀, c * (Real.sinh (κ * (y - a₀)) / (κ * Real.sinh (κ * L))) * (-1 : ℝ) ^ m *
          (Real.sinh (κ * (b₀ - x)) * Real.sin (r * (b₀ - x))) :=
      intervalIntegral.integral_congr_ae (by
        filter_upwards with x hx; rw [Set.uIoc_of_le hy2.le] at hx
        unfold green1d sine1d; simp only [not_le.mpr hx.1, ↓reduceIte]
        have : Real.pi * ((m + 1 : ℕ) : ℝ) * (x - a₀) / (b₀ - a₀) = r * (x - a₀) := by dsimp [r, L]; ring
        rw [this, hsin_refl x]; dsimp [c, L]; ring)
    rw [hcongr, intervalIntegral.integral_const_mul]
    congr 1; simpa [sub_self] using intervalIntegral.integral_comp_sub_left
      (fun v => Real.sinh (κ * v) * Real.sin (r * v)) b₀ (a := y) (b := b₀)
  rw [hleft, hright, integral_sinh_mul_sin κ r (y - a₀) hκ, integral_sinh_mul_sin κ r (b₀ - y) hκ]
  have hsin_y : (-1 : ℝ) ^ m * Real.sin (r * (b₀ - y)) = Real.sin (r * (y - a₀)) := (hsin_refl y).symm
  have hcos_y : (-1 : ℝ) ^ m * Real.cos (r * (b₀ - y)) = -Real.cos (r * (y - a₀)) := by
    have harg : r * (y - a₀) = ((m + 1 : ℕ) : ℝ) * Real.pi - r * (b₀ - y) := by
      dsimp [r, L]; field_simp [hL.ne']; ring
    rw [harg, Real.cos_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi, pow_succ]; ring
  have hsinh_add : Real.sinh (κ * (b₀ - y)) * Real.cosh (κ * (y - a₀)) +
      Real.sinh (κ * (y - a₀)) * Real.cosh (κ * (b₀ - y)) = Real.sinh (κ * L) := by
    rw [show κ * L = κ * (b₀ - y) + κ * (y - a₀) by dsimp [L]; ring, Real.sinh_add]; ring
  have hsine_y : sine1d a₀ b₀ m y = c * Real.sin (r * (y - a₀)) := by
    unfold sine1d; dsimp [c, r, L]; congr 2; ring
  have h1 : (-1 : ℝ) ^ m * (κ * Real.cosh (κ * (b₀ - y)) * Real.sin (r * (b₀ - y)) -
      r * Real.sinh (κ * (b₀ - y)) * Real.cos (r * (b₀ - y))) =
      κ * Real.cosh (κ * (b₀ - y)) * Real.sin (r * (y - a₀)) +
      r * Real.sinh (κ * (b₀ - y)) * Real.cos (r * (y - a₀)) := by
    have ha : (-1 : ℝ) ^ m * (κ * Real.cosh (κ * (b₀ - y)) * Real.sin (r * (b₀ - y))) =
        κ * Real.cosh (κ * (b₀ - y)) * ((-1 : ℝ) ^ m * Real.sin (r * (b₀ - y))) := by ring
    have hb : (-1 : ℝ) ^ m * (r * Real.sinh (κ * (b₀ - y)) * Real.cos (r * (b₀ - y))) =
        r * Real.sinh (κ * (b₀ - y)) * ((-1 : ℝ) ^ m * Real.cos (r * (b₀ - y))) := by ring
    rw [mul_sub, ha, hb, hsin_y, hcos_y]; ring
  rw [hsine_y]
  have h2 : c * (Real.sinh (κ * (y - a₀)) / (κ * Real.sinh (κ * L))) * (-1 : ℝ) ^ m *
      ((κ * Real.cosh (κ * (b₀ - y)) * Real.sin (r * (b₀ - y)) -
        r * Real.sinh (κ * (b₀ - y)) * Real.cos (r * (b₀ - y))) / (r ^ 2 + κ ^ 2)) =
      c * (Real.sinh (κ * (y - a₀)) / (κ * Real.sinh (κ * L))) *
      (((-1 : ℝ) ^ m * (κ * Real.cosh (κ * (b₀ - y)) * Real.sin (r * (b₀ - y)) -
        r * Real.sinh (κ * (b₀ - y)) * Real.cos (r * (b₀ - y)))) / (r ^ 2 + κ ^ 2)) := by ring
  rw [h2, h1, ← hsinh_add]; field_simp [hκ.ne', hsinhL, hden]; ring

private lemma green1d_eq_tsum {a₀ b₀ κ y : ℝ} (hab : a₀ < b₀) (hκ : 0 < κ)
    (hy1 : a₀ < y) (hy2 : y < b₀) :
    ∀ x ∈ Set.Icc a₀ b₀,
      green1d a₀ b₀ κ x y =
        ∑' m : ℕ, ((Real.pi * ((m + 1 : ℕ) : ℝ) / (b₀ - a₀)) ^ 2 + κ ^ 2)⁻¹ *
          sine1d a₀ b₀ m x * sine1d a₀ b₀ m y := by
  set L := b₀ - a₀; have hL : 0 < L := sub_pos.mpr hab
  set M := Real.sqrt (2 / L); have hM_nn : 0 ≤ M := Real.sqrt_nonneg _
  have hdom : Summable (fun m : ℕ => ((Real.pi / L) ^ 2)⁻¹ * M ^ 2 * (1 / ((m + 1 : ℕ) : ℝ) ^ 2)) :=
    ((Real.summable_one_div_nat_pow.mpr (by norm_num)).comp_injective Nat.succ_injective).mul_left _
  have hbd : ∀ (m : ℕ) (x : ℝ),
      ‖((Real.pi * ((m + 1 : ℕ) : ℝ) / L) ^ 2 + κ ^ 2)⁻¹ * sine1d a₀ b₀ m x * sine1d a₀ b₀ m y‖ ≤
        ((Real.pi / L) ^ 2)⁻¹ * M ^ 2 * (1 / ((m + 1 : ℕ) : ℝ) ^ 2) := fun m x => by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity)]
    have hinv : ((Real.pi * ((m + 1 : ℕ) : ℝ) / L) ^ 2 + κ ^ 2)⁻¹ ≤
        ((Real.pi / L) ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ :=
      inv_anti₀ (by positivity) (by rw [show (Real.pi * ((m + 1 : ℕ) : ℝ) / L) ^ 2 =
        (Real.pi / L) ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2 by ring]; linarith [sq_nonneg κ])
    have hmul : |sine1d a₀ b₀ m x| * |sine1d a₀ b₀ m y| ≤ M ^ 2 := by
      rw [sq]; exact mul_le_mul (abs_sine1d_le m x) (abs_sine1d_le m y) (abs_nonneg _) hM_nn
    calc ((Real.pi * ((m + 1 : ℕ) : ℝ) / L) ^ 2 + κ ^ 2)⁻¹ * |sine1d a₀ b₀ m x| * |sine1d a₀ b₀ m y|
        = ((Real.pi * ((m + 1 : ℕ) : ℝ) / L) ^ 2 + κ ^ 2)⁻¹ * (|sine1d a₀ b₀ m x| * |sine1d a₀ b₀ m y|) := by ring
      _ ≤ ((Real.pi / L) ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ * M ^ 2 :=
          mul_le_mul hinv hmul (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
      _ = ((Real.pi / L) ^ 2)⁻¹ * M ^ 2 * (1 / ((m + 1 : ℕ) : ℝ) ^ 2) := by rw [mul_inv]; ring
  let S : ℝ → ℝ := fun x =>
    ∑' m : ℕ, ((Real.pi * ((m + 1 : ℕ) : ℝ) / L) ^ 2 + κ ^ 2)⁻¹ * sine1d a₀ b₀ m x * sine1d a₀ b₀ m y
  have hS_cont : Continuous S :=
    continuous_tsum (fun m => (continuous_const.mul (contDiff_sine1d a₀ b₀ m).continuous).mul continuous_const) hdom hbd
  have hdiff_zero : ∀ x ∈ Set.Icc a₀ b₀, green1d a₀ b₀ κ x y - S x = 0 := by
    refine eq_zero_of_integral_sine1d_eq_zero hab ((green1d_continuous a₀ b₀ κ y).sub hS_cont).continuousOn
      (by rw [green1d_left a₀ b₀ κ y hy1.le]; dsimp [S]; simp [sine1d])
      (by rw [green1d_right a₀ b₀ κ y hy2.le]; dsimp [S]
          have h0 : ∀ m : ℕ, sine1d a₀ b₀ m b₀ = 0 := fun m => by
            unfold sine1d
            rw [show Real.pi * ((m + 1 : ℕ) : ℝ) * (b₀ - a₀) / (b₀ - a₀) = ((m + 1 : ℕ) : ℝ) * Real.pi by
              field_simp [hL.ne'], Real.sin_nat_mul_pi, mul_zero]
          simp [h0]) fun k_idx => ?_
    simp_rw [sub_mul]
    have hint1 : IntervalIntegrable (fun x => green1d a₀ b₀ κ x y * sine1d a₀ b₀ k_idx x) volume a₀ b₀ :=
      ((green1d_continuous a₀ b₀ κ y).mul (contDiff_sine1d a₀ b₀ k_idx).continuous).intervalIntegrable a₀ b₀
    have hint2 : IntervalIntegrable (fun x => S x * sine1d a₀ b₀ k_idx x) volume a₀ b₀ :=
      (hS_cont.mul (contDiff_sine1d a₀ b₀ k_idx).continuous).intervalIntegrable a₀ b₀
    rw [intervalIntegral.integral_sub hint1 hint2, integral_green1d_sine1d hab hκ hy1 hy2 k_idx]
    have hS_int : ∫ x in a₀..b₀, S x * sine1d a₀ b₀ k_idx x =
        ((Real.pi * ((k_idx + 1 : ℕ) : ℝ) / L) ^ 2 + κ ^ 2)⁻¹ * sine1d a₀ b₀ k_idx y := by
      let g : ℕ → ℝ → ℝ := fun m x =>
        (((Real.pi * ((m + 1 : ℕ) : ℝ) / L) ^ 2 + κ ^ 2)⁻¹ * sine1d a₀ b₀ m y) *
          (sine1d a₀ b₀ m x * sine1d a₀ b₀ k_idx x)
      have hrew : (fun x => S x * sine1d a₀ b₀ k_idx x) = fun x => ∑' m : ℕ, g m x := by
        ext x; dsimp [S, g]; rw [← tsum_mul_right]; refine tsum_congr fun m => by ring
      rw [hrew, intervalIntegral_tsum_of_bound hab g
        (fun m => continuous_const.mul ((contDiff_sine1d a₀ b₀ m).continuous.mul
          (contDiff_sine1d a₀ b₀ k_idx).continuous))
        (hdom.mul_right M) (fun _ => by positivity) (fun m x => by
          dsimp [g]; have h1 := hbd m x; rw [Real.norm_eq_abs] at h1
          have h2 : |(((Real.pi * ((m + 1 : ℕ) : ℝ) / L) ^ 2 + κ ^ 2)⁻¹ * sine1d a₀ b₀ m y) *
              (sine1d a₀ b₀ m x * sine1d a₀ b₀ k_idx x)| =
              |((Real.pi * ((m + 1 : ℕ) : ℝ) / L) ^ 2 + κ ^ 2)⁻¹ * sine1d a₀ b₀ m x *
                sine1d a₀ b₀ m y| * |sine1d a₀ b₀ k_idx x| := by rw [← abs_mul]; congr 1; ring
          rw [h2]; exact mul_le_mul h1 (abs_sine1d_le k_idx x) (abs_nonneg _) (by positivity))]
      have heach : ∀ m : ℕ, ∫ x in a₀..b₀, g m x = if m = k_idx then
          ((Real.pi * ((k_idx + 1 : ℕ) : ℝ) / L) ^ 2 + κ ^ 2)⁻¹ * sine1d a₀ b₀ k_idx y else 0 := fun m => by
        dsimp [g]; rw [intervalIntegral.integral_const_mul]
        have horth : ∫ x in a₀..b₀, sine1d a₀ b₀ m x * sine1d a₀ b₀ k_idx x = if m = k_idx then 1 else 0 :=
          integral_sine_1d_ortho hab m k_idx
        rw [horth]
        split_ifs with hmk
        · subst hmk; ring
        · ring
      simp_rw [heach, tsum_ite_eq]
    rw [hS_int, sub_self]
  intro x hx; linarith [hdiff_zero x hx]

private lemma integral_sFunc_sin {E₁ h : ℝ} (hh : 0 < h) (hE₁ : E₁ < Real.pi ^ 2 / h ^ 2)
    (r : ℝ) (n : ℕ) :
    ∫ t in (0 : ℝ)..h, sFunc E₁ h t r * Real.sin (dualModeFreq h n * t) =
      dualModeFreq h n / (r ^ 2 + (dualKappa E₁ h n) ^ 2) := by
  set w := dualModeFreq h n
  have hκ2 : (dualKappa E₁ h n) ^ 2 = w ^ 2 - E₁ := dualKappa_sq hh hE₁ n
  have hden : r ^ 2 + (dualKappa E₁ h n) ^ 2 ≠ 0 := by have := dualKappa_pos hh hE₁ n; positivity
  let S : ℝ → ℝ := fun t => sFunc E₁ h t r
  let S' : ℝ → ℝ := deriv S
  have hS_cd : ContDiff ℝ (∞ : WithTop ℕ∞) S := contDiff_sFunc E₁ h r
  have hS_cd2 : ContDiff ℝ 2 S := hS_cd.of_le (by simp)
  have hS_diff : ∀ t, HasDerivAt S (S' t) t := fun t => (hS_cd2.differentiable (by norm_num) t).hasDerivAt
  have hS'_diff : ∀ t, HasDerivAt S' ((r ^ 2 - E₁) * S t) t := fun t => by
    have h2 := (((contDiff_succ_iff_deriv (n := 1)).mp hS_cd2).2.2.differentiable one_ne_zero t).hasDerivAt
    rwa [show deriv S' t = (r ^ 2 - E₁) * S t from deriv_deriv_sFunc E₁ h t r] at h2
  let H : ℝ → ℝ := fun t => (S' t * Real.sin (w * t) - w * S t * Real.cos (w * t)) /
    (r ^ 2 + (dualKappa E₁ h n) ^ 2)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) h, HasDerivAt H (S t * Real.sin (w * t)) t := fun t _ => by
    have hsin : HasDerivAt (fun u => Real.sin (w * u)) (Real.cos (w * t) * w) t :=
      (Real.hasDerivAt_sin _).comp t (by simpa using (hasDerivAt_id t).const_mul w)
    have hcos : HasDerivAt (fun u => Real.cos (w * u)) (-Real.sin (w * t) * w) t :=
      (Real.hasDerivAt_cos _).comp t (by simpa using (hasDerivAt_id t).const_mul w)
    convert (((hS'_diff t).mul hsin).sub (((hS_diff t).const_mul w).mul hcos)).div_const
      (r ^ 2 + (dualKappa E₁ h n) ^ 2) using 1
    rw [hκ2]; field_simp [show r ^ 2 + (w ^ 2 - E₁) ≠ 0 by rwa [← hκ2]]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((hS_cd.continuous.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _)]
  have hsin_h : Real.sin (w * h) = 0 := by
    rw [show w * h = ((n + 1 : ℕ) : ℝ) * Real.pi by dsimp [w, dualModeFreq]; field_simp [hh.ne'],
      Real.sin_nat_mul_pi]
  dsimp only [H, S]
  rw [hsin_h, sFunc_zero hh hE₁, sFunc_top E₁ h r]; simp; ring

private lemma integral_linear_sin {h : ℝ} (hh : 0 < h) (n : ℕ) :
    ∫ t in (0 : ℝ)..h, ((h - t) / h) * Real.sin (dualModeFreq h n * t) = (dualModeFreq h n)⁻¹ := by
  set w := dualModeFreq h n; have hw : 0 < w := dualModeFreq_pos hh n
  let F : ℝ → ℝ := fun t => -(((h - t) / h) * Real.cos (w * t) / w) - Real.sin (w * t) / (h * w ^ 2)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) h, HasDerivAt F (((h - t) / h) * Real.sin (w * t)) t := fun t _ => by
    have hlin : HasDerivAt (fun u => (h - u) / h) ((-1) / h) t :=
      ((hasDerivAt_id t).const_sub h).div_const h
    have hcos : HasDerivAt (fun u => Real.cos (w * u)) (-Real.sin (w * t) * w) t :=
      (Real.hasDerivAt_cos _).comp t (by simpa using (hasDerivAt_id t).const_mul w)
    have hsin : HasDerivAt (fun u => Real.sin (w * u)) (Real.cos (w * t) * w) t :=
      (Real.hasDerivAt_sin _).comp t (by simpa using (hasDerivAt_id t).const_mul w)
    convert (((hlin.mul hcos).div_const w).neg).sub (hsin.div_const (h * w ^ 2)) using 1
    field_simp [hh.ne', hw.ne']; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hsin_h : Real.sin (w * h) = 0 := by
    rw [show w * h = ((n + 1 : ℕ) : ℝ) * Real.pi by dsimp [w, dualModeFreq]; field_simp [hh.ne'],
      Real.sin_nat_mul_pi]
  simp [F, hsin_h, div_self hh.ne']

private lemma dualKappa_ge_linear {E₁ h : ℝ} (hh : 0 < h) (hE₁ : E₁ < Real.pi ^ 2 / h ^ 2) :
    ∃ c > 0, ∀ n : ℕ, c * ((n + 1 : ℕ) : ℝ) ≤ dualKappa E₁ h n := by
  set δ := Real.pi ^ 2 / h ^ 2 - E₁; have hδ : 0 < δ := by linarith
  set c := Real.sqrt (min (Real.pi ^ 2 / h ^ 2) δ)
  have hc : 0 < c := Real.sqrt_pos.mpr (lt_min (by positivity) hδ)
  refine ⟨c, hc, fun n => ?_⟩
  have hsq : (c * ((n + 1 : ℕ) : ℝ)) ^ 2 ≤ (dualKappa E₁ h n) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (le_of_lt (lt_min (by positivity) hδ)), dualKappa_sq hh hE₁ n]
    have h1 : (dualModeFreq h n) ^ 2 = (Real.pi ^ 2 / h ^ 2) * ((n + 1 : ℕ) : ℝ) ^ 2 := by
      unfold dualModeFreq; ring
    rw [h1]
    have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      nlinarith
    by_cases hE0 : 0 ≤ E₁
    · have hmul := mul_le_mul_of_nonneg_right (min_le_right (Real.pi ^ 2 / h ^ 2) δ) (sq_nonneg ((n + 1 : ℕ) : ℝ))
      have hE_le : E₁ ≤ E₁ * ((n + 1 : ℕ) : ℝ) ^ 2 := le_mul_of_one_le_right hE0 hn1
      dsimp [δ] at hmul; nlinarith
    · have hmul := mul_le_mul_of_nonneg_right (min_le_left (Real.pi ^ 2 / h ^ 2) δ) (sq_nonneg ((n + 1 : ℕ) : ℝ))
      linarith
  nlinarith [dualKappa_pos hh hE₁ n, mul_nonneg hc.le (Nat.cast_nonneg (α := ℝ) (n + 1))]

private lemma sFunc_sub_linear_eq_tsum {E₁ h : ℝ} (hh : 0 < h)
    (hE₁ : E₁ < Real.pi ^ 2 / h ^ 2) (r : ℝ) :
    ∀ t ∈ Set.Icc (0 : ℝ) h,
      sFunc E₁ h t r - (h - t) / h =
        (2 / h) * ∑' n : ℕ,
          ((E₁ - r ^ 2) / (dualModeFreq h n * (r ^ 2 + (dualKappa E₁ h n) ^ 2))) *
            Real.sin (dualModeFreq h n * t) := by
  obtain ⟨c_κ, hc_κ, hκ_ge⟩ := dualKappa_ge_linear hh hE₁
  set C_bd : ℝ := |E₁ - r ^ 2| / ((Real.pi / h) * c_κ ^ 2)
  have hdom : Summable (fun n : ℕ => C_bd * (1 / ((n + 1 : ℕ) : ℝ) ^ 3)) :=
    ((Real.summable_one_div_nat_pow.mpr (by norm_num)).comp_injective Nat.succ_injective).mul_left C_bd
  have hcoef_bd : ∀ n : ℕ, |(E₁ - r ^ 2) / (dualModeFreq h n * (r ^ 2 + (dualKappa E₁ h n) ^ 2))| ≤
      C_bd * (1 / ((n + 1 : ℕ) : ℝ) ^ 3) := fun n => by
    have hω_pos := dualModeFreq_pos hh n; have hκ_pos := dualKappa_pos hh hE₁ n
    rw [abs_div, abs_of_pos (mul_pos hω_pos (by positivity))]
    have hκ_sq : c_κ ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 ≤ (dualKappa E₁ h n) ^ 2 := by
      have := hκ_ge n; nlinarith [mul_nonneg hc_κ.le (Nat.cast_nonneg (α := ℝ) (n + 1))]
    have hprod_ge : (Real.pi / h) * c_κ ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 3 ≤
        dualModeFreq h n * (r ^ 2 + (dualKappa E₁ h n) ^ 2) := by
      rw [show dualModeFreq h n = (Real.pi / h) * ((n + 1 : ℕ) : ℝ) by unfold dualModeFreq; ring]
      calc (Real.pi / h) * c_κ ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 3
          = ((Real.pi / h) * ((n + 1 : ℕ) : ℝ)) * (c_κ ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2) := by ring
        _ ≤ ((Real.pi / h) * ((n + 1 : ℕ) : ℝ)) * (r ^ 2 + (dualKappa E₁ h n) ^ 2) :=
            mul_le_mul_of_nonneg_left (by linarith [sq_nonneg r]) (by positivity)
    calc |E₁ - r ^ 2| / (dualModeFreq h n * (r ^ 2 + (dualKappa E₁ h n) ^ 2))
        ≤ |E₁ - r ^ 2| / ((Real.pi / h) * c_κ ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 3) :=
          div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hprod_ge
      _ = C_bd * (1 / ((n + 1 : ℕ) : ℝ) ^ 3) := by dsimp [C_bd]; ring
  have hbd : ∀ (n : ℕ) (t : ℝ),
      ‖((E₁ - r ^ 2) / (dualModeFreq h n * (r ^ 2 + (dualKappa E₁ h n) ^ 2))) *
          Real.sin (dualModeFreq h n * t)‖ ≤ C_bd * (1 / ((n + 1 : ℕ) : ℝ) ^ 3) := fun n t => by
    rw [Real.norm_eq_abs, abs_mul]
    calc _ ≤ C_bd * (1 / ((n + 1 : ℕ) : ℝ) ^ 3) * 1 :=
          mul_le_mul (hcoef_bd n) (Real.abs_sin_le_one _) (abs_nonneg _) (by dsimp [C_bd]; positivity)
      _ = _ := mul_one _
  let S : ℝ → ℝ := fun t => (2 / h) * ∑' n : ℕ,
    ((E₁ - r ^ 2) / (dualModeFreq h n * (r ^ 2 + (dualKappa E₁ h n) ^ 2))) * Real.sin (dualModeFreq h n * t)
  have hS_cont : Continuous S := continuous_const.mul (continuous_tsum
    (fun n => continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))) hdom hbd)
  have hdiff_zero : ∀ t ∈ Set.Icc (0 : ℝ) h, (sFunc E₁ h t r - (h - t) / h) - S t = 0 := by
    refine eq_zero_of_integral_sine1d_eq_zero hh
      (((contDiff_sFunc E₁ h r).continuous.sub ((continuous_const.sub continuous_id).div_const h)).sub hS_cont).continuousOn
      (by rw [sFunc_zero hh hE₁, sub_zero, div_self hh.ne', sub_self]; simp [S])
      (by rw [sFunc_top E₁ h r, sub_self, zero_div, sub_self]; dsimp [S]
          have h0 : ∀ n : ℕ, Real.sin (dualModeFreq h n * h) = 0 := fun n => by
            rw [show dualModeFreq h n * h = ((n + 1 : ℕ) : ℝ) * Real.pi by unfold dualModeFreq; field_simp [hh.ne'],
              Real.sin_nat_mul_pi]
          simp [h0]) fun k_idx => ?_
    set c := Real.sqrt (2 / h); have hc_nn : 0 ≤ c := Real.sqrt_nonneg _
    have hsine_eq : ∀ n t, sine1d 0 h n t = c * Real.sin (dualModeFreq h n * t) := fun n t => by
      unfold sine1d dualModeFreq; dsimp [c]; simp only [sub_zero]; congr 2; ring
    simp_rw [sub_mul]
    have hi1 : IntervalIntegrable (fun t => sFunc E₁ h t r * sine1d 0 h k_idx t) volume 0 h :=
      ((contDiff_sFunc E₁ h r).continuous.mul (contDiff_sine1d 0 h k_idx).continuous).intervalIntegrable 0 h
    have hi2 : IntervalIntegrable (fun t => (h - t) / h * sine1d 0 h k_idx t) volume 0 h :=
      (((continuous_const.sub continuous_id).div_const h).mul (contDiff_sine1d 0 h k_idx).continuous).intervalIntegrable 0 h
    have hi3 : IntervalIntegrable (fun t => S t * sine1d 0 h k_idx t) volume 0 h :=
      (hS_cont.mul (contDiff_sine1d 0 h k_idx).continuous).intervalIntegrable 0 h
    rw [intervalIntegral.integral_sub (hi1.sub hi2) hi3, intervalIntegral.integral_sub hi1 hi2]
    have hL1 : ∫ t in (0 : ℝ)..h, sFunc E₁ h t r * sine1d 0 h k_idx t =
        c * (dualModeFreq h k_idx / (r ^ 2 + (dualKappa E₁ h k_idx) ^ 2)) := by
      simp_rw [hsine_eq k_idx, ← mul_assoc, mul_comm _ c, mul_assoc]
      rw [intervalIntegral.integral_const_mul, integral_sFunc_sin hh hE₁ r k_idx]
    have hL2 : ∫ t in (0 : ℝ)..h, (h - t) / h * sine1d 0 h k_idx t = c * (dualModeFreq h k_idx)⁻¹ := by
      simp_rw [hsine_eq k_idx, ← mul_assoc, mul_comm _ c, mul_assoc]
      rw [intervalIntegral.integral_const_mul, integral_linear_sin hh k_idx]
    have hR : ∫ t in (0 : ℝ)..h, S t * sine1d 0 h k_idx t =
        c * ((E₁ - r ^ 2) / (dualModeFreq h k_idx * (r ^ 2 + (dualKappa E₁ h k_idx) ^ 2))) := by
      let g : ℕ → ℝ → ℝ := fun n t =>
        (c * ((E₁ - r ^ 2) / (dualModeFreq h n * (r ^ 2 + (dualKappa E₁ h n) ^ 2)))) *
          (sine1d 0 h n t * sine1d 0 h k_idx t)
      have hrew : (fun t => S t * sine1d 0 h k_idx t) = fun t => ∑' n : ℕ, g n t := by
        ext t; dsimp [S, g]; rw [mul_assoc, ← tsum_mul_right, ← tsum_mul_left]
        refine tsum_congr fun n => ?_
        rw [hsine_eq n t, ← Real.mul_self_sqrt (by positivity : 0 ≤ 2 / h)]; ring
      rw [hrew, intervalIntegral_tsum_of_bound hh g
        (fun n => continuous_const.mul ((contDiff_sine1d 0 h n).continuous.mul
          (contDiff_sine1d 0 h k_idx).continuous))
        (hdom.mul_left (c ^ 3)) (fun _ => by dsimp [C_bd]; positivity) (fun n t => by
          dsimp [g]; rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hc_nn]
          have h1 : |sine1d 0 h n t| ≤ c := by simpa [c] using abs_sine1d_le (a := 0) (b := h) n t
          have h2 : |sine1d 0 h k_idx t| ≤ c := by simpa [c] using abs_sine1d_le (a := 0) (b := h) k_idx t
          calc c * |(E₁ - r ^ 2) / (dualModeFreq h n * (r ^ 2 + (dualKappa E₁ h n) ^ 2))| *
                (|sine1d 0 h n t| * |sine1d 0 h k_idx t|)
              ≤ c * (C_bd * (1 / ((n + 1 : ℕ) : ℝ) ^ 3)) * (c * c) :=
                mul_le_mul (mul_le_mul_of_nonneg_left (hcoef_bd n) hc_nn)
                  (mul_le_mul h1 h2 (abs_nonneg _) hc_nn)
                  (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by dsimp [C_bd]; positivity)
            _ = c ^ 3 * (C_bd * (1 / ((n + 1 : ℕ) : ℝ) ^ 3)) := by ring)]
      have heach : ∀ n : ℕ, ∫ t in (0 : ℝ)..h, g n t = if n = k_idx then
          c * ((E₁ - r ^ 2) / (dualModeFreq h k_idx * (r ^ 2 + (dualKappa E₁ h k_idx) ^ 2))) else 0 := fun n => by
        dsimp [g]; rw [intervalIntegral.integral_const_mul]
        have horth : ∫ t in (0 : ℝ)..h, sine1d 0 h n t * sine1d 0 h k_idx t = if n = k_idx then 1 else 0 :=
          integral_sine_1d_ortho hh n k_idx
        rw [horth]
        split_ifs with hnk
        · subst hnk; ring
        · ring
      simp_rw [heach, tsum_ite_eq]
    rw [hL1, hL2, hR]
    have hω_ne : dualModeFreq h k_idx ≠ 0 := (dualModeFreq_pos hh k_idx).ne'
    have hden_ne : r ^ 2 + (dualKappa E₁ h k_idx) ^ 2 ≠ 0 := by have := dualKappa_pos hh hE₁ k_idx; positivity
    field_simp [hω_ne, hden_ne]; rw [dualKappa_sq hh hE₁ k_idx]; ring
  intro t ht; linarith [hdiff_zero t ht]

private lemma sFunc_and_deriv_exp_bound_half {E₁ h : ℝ} (hh : 0 < h)
    (hE₁ : E₁ < Real.pi ^ 2 / h ^ 2) :
    ∃ C > 0, ∀ t ∈ Set.Icc (h / 2) h, ∀ r : ℝ, 0 ≤ r →
      |sFunc E₁ h t r| ≤ C * Real.exp (-(h / 4) * r) ∧
      |deriv (fun s => sFunc E₁ h s r) t| ≤ C * Real.exp (-(h / 4) * r) := by
  obtain ⟨Cs, hCs_pos, hCs⟩ := sFunc_le_const hh hE₁
  obtain ⟨Cd, hCd_pos, hCd⟩ := abs_deriv_sFunc_le hh hE₁
  set R₀ : ℝ := max (2 * Real.sqrt (max E₁ 0) + 2) (2 / h + 1)
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  set K_lo : ℝ := max Cs (Cd * (1 + R₀)) * Real.exp ((h / 4) * R₀)
  have h1e2 : 0 < 1 - Real.exp (-2) := by linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-2 : ℝ) < 0)]
  set K_hi : ℝ := max (2 / (1 - Real.exp (-2))) (16 / (h * (1 - Real.exp (-2))))
  set C : ℝ := max K_lo K_hi + 1
  refine ⟨C, by positivity, fun t ht r hr => ?_⟩
  have ht_full : t ∈ Set.Icc (0 : ℝ) h := ⟨by linarith [ht.1], ht.2⟩
  by_cases hle : r ≤ R₀
  · have hexp_ge : 1 ≤ Real.exp ((h / 4) * R₀) * Real.exp (-(h / 4) * r) := by
      rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
    have hK_le : K_lo ≤ C := (le_max_left K_lo K_hi).trans (by linarith)
    have hstep : ∀ x : ℝ, x ≤ max Cs (Cd * (1 + R₀)) → x ≤ C * Real.exp (-(h / 4) * r) := fun x hx =>
      calc x ≤ max Cs (Cd * (1 + R₀)) := hx
        _ ≤ max Cs (Cd * (1 + R₀)) * (Real.exp ((h / 4) * R₀) * Real.exp (-(h / 4) * r)) :=
            le_mul_of_one_le_right (le_trans hCs_pos.le (le_max_left _ _)) hexp_ge
        _ = K_lo * Real.exp (-(h / 4) * r) := by dsimp [K_lo]; ring
        _ ≤ C * Real.exp (-(h / 4) * r) := mul_le_mul_of_nonneg_right hK_le (Real.exp_pos _).le
    have hs_le : |sFunc E₁ h t r| ≤ Cs := by
      rw [abs_of_nonneg (sFunc_nonneg hh hE₁ ht_full.1 ht_full.2)]; exact hCs t ht_full r
    have hd_le : |deriv (fun s => sFunc E₁ h s r) t| ≤ Cd * (1 + R₀) := by
      have := hCd t ht_full r; rw [abs_of_nonneg hr] at this; nlinarith
    exact ⟨hstep _ (hs_le.trans (le_max_left _ _)), hstep _ (hd_le.trans (le_max_right _ _))⟩
  · push Not at hle
    have hR1 : 2 * Real.sqrt (max E₁ 0) + 2 ≤ R₀ := le_max_left _ _
    have hR2 : 2 / h + 1 ≤ R₀ := le_max_right _ _
    have hr_gt_E : E₁ < r ^ 2 := by
      have h1 : Real.sqrt (max E₁ 0) < r := by linarith [Real.sqrt_nonneg (max E₁ 0)]
      exact (le_max_left E₁ 0).trans_lt (by rw [← Real.sq_sqrt (le_max_right E₁ 0)]; nlinarith [Real.sqrt_nonneg (max E₁ 0)])
    set u : ℝ := Real.sqrt (r ^ 2 - E₁)
    have hu_ge : (3 / 4 : ℝ) * r ≤ u := by
      have hE_le : E₁ ≤ (r / 2) ^ 2 := (le_max_left E₁ 0).trans
        (by rw [← Real.sq_sqrt (le_max_right E₁ 0)]; nlinarith [Real.sqrt_nonneg (max E₁ 0)])
      rw [← Real.sqrt_sq (by linarith : 0 ≤ (3 / 4 : ℝ) * r)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have hu_pos : 0 < u := by linarith
    have hhu_ge1 : 1 ≤ h * u := by nlinarith [(div_lt_iff₀ hh).mp (by linarith : 2 / h < r)]
    have hsinh_lb : ((1 - Real.exp (-2)) / 2) * Real.exp (h * u) ≤ Real.sinh (h * u) := by
      rw [Real.sinh_eq, show Real.exp (-(h * u)) = Real.exp (h * u) * Real.exp (-2 * (h * u)) by
        rw [← Real.exp_add]; congr 1; ring]
      nlinarith [Real.exp_le_exp.mpr (by linarith : -2 * (h * u) ≤ -2), Real.exp_pos (h * u)]
    have hsinh_pos : 0 < Real.sinh (h * u) := Real.sinh_pos_iff.mpr (mul_pos hh hu_pos)
    have hcosh_ub : Real.cosh ((h - t) * u) ≤ Real.exp ((h / 2) * u) := by
      rw [Real.cosh_eq]
      have hv_nn : 0 ≤ (h - t) * u := mul_nonneg (by linarith [ht.2]) hu_pos.le
      have hv_le : (h - t) * u ≤ (h / 2) * u := mul_le_mul_of_nonneg_right (by linarith [ht.1]) hu_pos.le
      linarith [Real.exp_le_exp.mpr (by linarith : -((h - t) * u) ≤ (h - t) * u), Real.exp_le_exp.mpr hv_le]
    have hsinh_ub : Real.sinh ((h - t) * u) ≤ Real.exp ((h / 2) * u) :=
      (show Real.sinh ((h - t) * u) ≤ Real.cosh ((h - t) * u) by
        rw [Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_pos (-((h - t) * u))]).trans hcosh_ub
    have hexp_ratio : Real.exp ((h / 2) * u) / Real.exp (h * u) = Real.exp (-(h / 2) * u) := by
      rw [← Real.exp_sub]; congr 1; ring
    have hK_le : K_hi ≤ C := (le_max_right K_lo K_hi).trans (by linarith)
    constructor
    · rw [abs_of_nonneg (sFunc_nonneg hh hE₁ ht_full.1 ht_full.2),
        show sFunc E₁ h t r = Real.sinh ((h - t) * u) / Real.sinh (h * u) by
          unfold sFunc; simp [not_lt.mpr hr_gt_E.le, hr_gt_E.ne', u]]
      calc Real.sinh ((h - t) * u) / Real.sinh (h * u)
          ≤ Real.exp ((h / 2) * u) / (((1 - Real.exp (-2)) / 2) * Real.exp (h * u)) :=
            div_le_div₀ (Real.exp_pos _).le hsinh_ub (by positivity) hsinh_lb
        _ = (2 / (1 - Real.exp (-2))) * Real.exp (-(h / 2) * u) := by
            rw [← hexp_ratio]; field_simp [h1e2.ne', (Real.exp_pos (h * u)).ne']
        _ ≤ (2 / (1 - Real.exp (-2))) * Real.exp (-(h / 4) * r) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)
        _ ≤ C * Real.exp (-(h / 4) * r) :=
            mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hK_le) (Real.exp_pos _).le
    · rw [show deriv (fun s => sFunc E₁ h s r) t = -(u * Real.cosh ((h - t) * u)) / Real.sinh (h * u) by
          simpa [not_lt.mpr hr_gt_E.le, hr_gt_E.ne', u] using (hasDerivAt_sFunc E₁ h t r).deriv,
        abs_div, abs_neg, abs_of_pos (mul_pos hu_pos (Real.cosh_pos _)), abs_of_pos hsinh_pos]
      have hu_exp : u * Real.exp (-(h / 8) * u) ≤ 8 / h := by
        have h2 : ((h / 8) * u) * Real.exp (-(h / 8) * u) ≤ 1 := by
          calc _ ≤ Real.exp ((h / 8) * u) * Real.exp (-(h / 8) * u) :=
                mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp ((h / 8) * u)]) (Real.exp_pos _).le
            _ = 1 := by rw [← Real.exp_add]; simp
        rw [show u * Real.exp (-(h / 8) * u) = (8 / h) * (((h / 8) * u) * Real.exp (-(h / 8) * u)) by
          field_simp [hh.ne']]; nlinarith [div_pos (by norm_num : (0 : ℝ) < 8) hh]
      have hexp_split : Real.exp (-(h / 2) * u) = Real.exp (-(h / 8) * u) * Real.exp (-(3 * h / 8) * u) := by
        rw [← Real.exp_add]; congr 1; ring
      have hexp_r : Real.exp (-(3 * h / 8) * u) ≤ Real.exp (-(h / 4) * r) :=
        Real.exp_le_exp.mpr (by nlinarith)
      calc u * Real.cosh ((h - t) * u) / Real.sinh (h * u)
          ≤ (u * Real.exp ((h / 2) * u)) / (((1 - Real.exp (-2)) / 2) * Real.exp (h * u)) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hcosh_ub hu_pos.le) (by positivity) hsinh_lb
        _ = (2 / (1 - Real.exp (-2))) * ((u * Real.exp (-(h / 8) * u)) * Real.exp (-(3 * h / 8) * u)) := by
            rw [mul_assoc u, ← hexp_split, ← hexp_ratio]; field_simp [h1e2.ne', (Real.exp_pos (h * u)).ne']
        _ ≤ (2 / (1 - Real.exp (-2))) * ((8 / h) * Real.exp (-(h / 4) * r)) := by gcongr
        _ = (16 / (h * (1 - Real.exp (-2)))) * Real.exp (-(h / 4) * r) := by
            field_simp [hh.ne', h1e2.ne']; norm_num
        _ ≤ C * Real.exp (-(h / 4) * r) :=
            mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hK_le) (Real.exp_pos _).le

private lemma summable_exp_neg_nat {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℕ => Real.exp (-c * ((n + 1 : ℕ) : ℝ))) := by
  have hq : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc)
  have hrew : (fun n : ℕ => Real.exp (-c * ((n + 1 : ℕ) : ℝ))) = fun n => Real.exp (-c) * (Real.exp (-c)) ^ n := by
    ext n; rw [← Real.exp_natCast_mul, ← Real.exp_add]; push_cast; congr 1; ring
  rw [hrew]; exact (summable_geometric_of_lt_one (Real.exp_pos _).le hq).mul_left _

private lemma summable_pow_mul_exp_neg_nat {c : ℝ} (hc : 0 < c) (p : ℕ) :
    Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ p * Real.exp (-c * ((n + 1 : ℕ) : ℝ))) := by
  have hlim : Tendsto (fun x : ℝ => ((c / 2) * x) ^ p * Real.exp (-((c / 2) * x))) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero p).comp (Tendsto.const_mul_atTop (by positivity) tendsto_id)
  obtain ⟨R₀, hR₀⟩ := Metric.tendsto_atTop.mp hlim 1 one_pos
  set R := max R₀ 1; set C := max (R ^ p) ((2 / c) ^ p)
  have hbound : ∀ x : ℝ, 0 ≤ x → x ^ p * Real.exp (-(c / 2) * x) ≤ C := fun x hx => by
    by_cases hle : x ≤ R
    · exact (mul_le_mul (pow_le_pow_left₀ hx hle p) (Real.exp_le_one_iff.mpr (by nlinarith))
        (Real.exp_pos _).le (by positivity)).trans (by rw [mul_one]; exact le_max_left _ _)
    · push Not at hle
      have h1 := hR₀ x ((le_max_left R₀ 1).trans hle.le)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
      have hrew : x ^ p * Real.exp (-(c / 2) * x) =
          (2 / c) ^ p * (((c / 2) * x) ^ p * Real.exp (-((c / 2) * x))) := by
        rw [← mul_assoc, ← mul_pow, ← mul_assoc, show (2 / c) * (c / 2) = 1 by field_simp [hc.ne'], one_mul]
        congr 2; ring
      rw [hrew]
      exact (mul_le_mul_of_nonneg_left h1.le (by positivity)).trans (by rw [mul_one]; exact le_max_right _ _)
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
    ((summable_exp_neg_nat (by positivity : 0 < c / 2)).mul_left C)
  rw [show Real.exp (-c * ((n + 1 : ℕ) : ℝ)) = Real.exp (-(c / 2) * ((n + 1 : ℕ) : ℝ)) *
      Real.exp (-(c / 2) * ((n + 1 : ℕ) : ℝ)) by rw [← Real.exp_add]; congr 1; ring, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hbound _ (by positivity)) (Real.exp_pos _).le

private def mk1d (x : ℝ) : Euc 1 := WithLp.toLp 2 (fun _ : Fin 1 => x)

private lemma continuous_mk1d : Continuous mk1d :=
  (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm.toContinuousLinearMap.continuous.comp
    (continuous_pi fun _ => continuous_id)

private lemma setIntegral_openBox_euc1_eq_interval {a₀ b₀ : ℝ} (hab : a₀ < b₀) (f : Euc 1 → ℝ) :
    ∫ v in openBox (fun _ : Fin 1 => a₀) (fun _ : Fin 1 => b₀), f v = ∫ x in a₀..b₀, f (mk1d x) := by
  have heuc : ∀ g : Euc 1 → ℝ, ∫ v : Euc 1, g v = ∫ x : ℝ, g (mk1d x) := fun g => by
    have hmp1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)
    have hmp2 := MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
    have h1 : ∫ v : Euc 1, g v = ∫ u : Fin 1 → ℝ, g (WithLp.toLp 2 u) := by
      rw [← hmp1.integral_comp (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.measurableEmbedding]; rfl
    rw [h1, ← hmp2.integral_comp (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding]
    refine integral_congr_ae (Eventually.of_forall fun u => by dsimp [mk1d]; congr 1; ext i; fin_cases i; rfl)
  rw [← integral_indicator (measurableSet_openBox _ _), heuc,
    intervalIntegral.integral_of_le hab.le, ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae ?_
  filter_upwards [show ∀ᵐ x : ℝ ∂volume, x ≠ b₀ by rw [ae_iff]; simp] with x hxb
  have hmem : mk1d x ∈ openBox (fun _ : Fin 1 => a₀) (fun _ : Fin 1 => b₀) ↔ a₀ < x ∧ x < b₀ := by
    simp [openBox, mk1d]
  by_cases hx : a₀ < x ∧ x < b₀
  · simp [hmem.mpr hx, show x ∈ Set.Ioc a₀ b₀ from ⟨hx.1, hx.2.le⟩]
  · simp [show mk1d x ∉ openBox (fun _ : Fin 1 => a₀) (fun _ : Fin 1 => b₀) from fun h => hx (hmem.mp h),
      show x ∉ Set.Ioc a₀ b₀ from fun ⟨hlo, hhi⟩ => hx ⟨hlo, lt_of_le_of_ne hhi hxb⟩]

private lemma abs_sub_lt_of_mem_ball_mk1d {z₀ ρ : ℝ} {v : Euc 1}
    (hv : v ∈ Metric.ball (mk1d z₀) ρ) : |v 0 - z₀| < ρ := by
  have h1 : ‖v - mk1d z₀‖ < ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hv
  have h2 : |v 0 - z₀| ≤ ‖v - mk1d z₀‖ := by
    have h0 : ‖(v - mk1d z₀) 0‖ ≤ ‖v - mk1d z₀‖ := PiLp.norm_apply_le (v - mk1d z₀) 0
    simpa [Real.norm_eq_abs, mk1d] using h0
  exact lt_of_le_of_lt h2 h1

private lemma ball_mk1d_subset_openBox {a₀ b₀ z₀ ρ : ℝ} (hlo : a₀ + ρ ≤ z₀) (hhi : z₀ + ρ ≤ b₀) :
    Metric.ball (mk1d z₀) ρ ⊆ openBox (fun _ : Fin 1 => a₀) (fun _ : Fin 1 => b₀) := by
  intro v hv i; fin_cases i
  have hd := abs_sub_lt_of_mem_ball_mk1d hv
  change a₀ < v 0 ∧ v 0 < b₀; constructor <;> linarith [(abs_lt.mp hd).1, (abs_lt.mp hd).2]

/-- Equality of the horizontal and vertical 1D propagator expansions for `t ∈ [h / 2, h)`
and `a₀ < y < z₀ < b₀`. -/
private lemma dual_propagator_eq {E₁ h a₀ b₀ y t z₀ : ℝ} (hh : 0 < h)
    (hE₁ : E₁ < Real.pi ^ 2 / h ^ 2) (hab : a₀ < b₀)
    (hy : a₀ < y) (hyz₀ : y < z₀) (hz₀b : z₀ < b₀) (ht : t ∈ Set.Ico (h / 2) h) :
    (∑' m : ℕ, sFunc E₁ h t (Real.pi * ((m + 1 : ℕ) : ℝ) / (b₀ - a₀)) *
        sine1d a₀ b₀ m z₀ * sine1d a₀ b₀ m y) =
      (2 / h) * ∑' n : ℕ, dualModeFreq h n * Real.sin (dualModeFreq h n * t) *
        green1d a₀ b₀ (dualKappa E₁ h n) z₀ y := by
  set L := b₀ - a₀; have hL : 0 < L := sub_pos.mpr hab
  set M_sin := Real.sqrt (2 / L); have hM_nn : 0 ≤ M_sin := Real.sqrt_nonneg _
  let r : ℕ → ℝ := fun m => Real.pi * ((m + 1 : ℕ) : ℝ) / L
  let F1 : ℝ → ℝ := fun z => ∑' m : ℕ, sFunc E₁ h t (r m) * sine1d a₀ b₀ m z * sine1d a₀ b₀ m y
  let F2 : ℝ → ℝ := fun z =>
    (2 / h) * ∑' n : ℕ, dualModeFreq h n * Real.sin (dualModeFreq h n * t) *
      green1d a₀ b₀ (dualKappa E₁ h n) z y
  obtain ⟨Cs, hCs_pos, hCs⟩ := sFunc_and_deriv_exp_bound_half hh hE₁
  obtain ⟨c_κ, hc_κ, hκ_ge⟩ := dualKappa_ge_linear hh hE₁
  have hF1_dom : Summable (fun m : ℕ => Cs * M_sin ^ 2 * Real.exp (-(h * Real.pi / (4 * L)) * ((m + 1 : ℕ) : ℝ))) :=
    (summable_exp_neg_nat (by positivity : 0 < h * Real.pi / (4 * L))).mul_left _
  have hF1_bd : ∀ (m : ℕ) (z : ℝ),
      ‖sFunc E₁ h t (r m) * sine1d a₀ b₀ m z * sine1d a₀ b₀ m y‖ ≤
        Cs * M_sin ^ 2 * Real.exp (-(h * Real.pi / (4 * L)) * ((m + 1 : ℕ) : ℝ)) := fun m z => by
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have h1 := (hCs t ⟨ht.1, ht.2.le⟩ (r m) (by dsimp [r]; positivity)).1
    rw [show -(h / 4) * r m = -(h * Real.pi / (4 * L)) * ((m + 1 : ℕ) : ℝ) by dsimp [r]; field_simp [hL.ne']] at h1
    have h2 : |sine1d a₀ b₀ m z| * |sine1d a₀ b₀ m y| ≤ M_sin ^ 2 := by
      rw [sq]; exact mul_le_mul (abs_sine1d_le m z) (abs_sine1d_le m y) (abs_nonneg _) hM_nn
    calc _ = |sFunc E₁ h t (r m)| * (|sine1d a₀ b₀ m z| * |sine1d a₀ b₀ m y|) := by ring
      _ ≤ _ := mul_le_mul h1 h2 (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
      _ = _ := by ring
  have hF1_cont : Continuous F1 :=
    continuous_tsum (fun m => (continuous_const.mul (contDiff_sine1d a₀ b₀ m).continuous).mul continuous_const)
      hF1_dom hF1_bd
  have hF2_term_bd : ∀ {δ : ℝ}, 0 < δ → ∀ (n : ℕ) (z : ℝ), y + δ ≤ z → z < b₀ →
      ‖dualModeFreq h n * Real.sin (dualModeFreq h n * t) * green1d a₀ b₀ (dualKappa E₁ h n) z y‖ ≤
        ((Real.pi / h) / (2 * c_κ)) * Real.exp (-(c_κ * δ) * ((n + 1 : ℕ) : ℝ)) := fun {δ} hδ n z hz1 hz2 => by
    have hω_pos := dualModeFreq_pos hh n; have hκ_pos := dualKappa_pos hh hE₁ n
    have hgr := green1d_pos_and_le hκ_pos hy (by linarith) hz2
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hω_pos, abs_of_pos hgr.1]
    have hquot : dualModeFreq h n * (2 * dualKappa E₁ h n)⁻¹ ≤ (Real.pi / h) / (2 * c_κ) := by
      have h1 : 2 * (c_κ * ((n + 1 : ℕ) : ℝ)) ≤ 2 * dualKappa E₁ h n := by linarith [hκ_ge n]
      have h2 := inv_anti₀ (by positivity : 0 < 2 * (c_κ * ((n + 1 : ℕ) : ℝ))) h1
      calc dualModeFreq h n * (2 * dualKappa E₁ h n)⁻¹
          ≤ dualModeFreq h n * (2 * (c_κ * ((n + 1 : ℕ) : ℝ)))⁻¹ := mul_le_mul_of_nonneg_left h2 hω_pos.le
        _ = (Real.pi / h) / (2 * c_κ) := by
            unfold dualModeFreq; field_simp [hh.ne', hc_κ.ne', show ((n + 1 : ℕ) : ℝ) ≠ 0 by positivity]
    have hexp : Real.exp (-dualKappa E₁ h n * (z - y)) ≤ Real.exp (-(c_κ * δ) * ((n + 1 : ℕ) : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith [mul_le_mul (hκ_ge n) (by linarith : δ ≤ z - y) hδ.le hκ_pos.le])
    calc dualModeFreq h n * |Real.sin (dualModeFreq h n * t)| * green1d a₀ b₀ (dualKappa E₁ h n) z y
        ≤ dualModeFreq h n * 1 * ((2 * dualKappa E₁ h n)⁻¹ * Real.exp (-dualKappa E₁ h n * (z - y))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hω_pos.le) hgr.2 hgr.1.le (by positivity)
      _ = (dualModeFreq h n * (2 * dualKappa E₁ h n)⁻¹) * Real.exp (-dualKappa E₁ h n * (z - y)) := by ring
      _ ≤ ((Real.pi / h) / (2 * c_κ)) * Real.exp (-(c_κ * δ) * ((n + 1 : ℕ) : ℝ)) :=
          mul_le_mul hquot hexp (Real.exp_pos _).le (by positivity)
  set δ₀ := min ((z₀ - y) / 2) ((b₀ - z₀) / 2); have hδ₀ : 0 < δ₀ := lt_min (by linarith) (by linarith)
  have hF2_on : ContinuousOn F2 (Metric.ball z₀ δ₀) := by
    refine continuousOn_const.mul (continuousOn_tsum
      (fun n => (continuous_const.mul (green1d_continuous a₀ b₀ (dualKappa E₁ h n) y)).continuousOn)
      ((summable_exp_neg_nat (by positivity : 0 < c_κ * δ₀)).mul_left ((Real.pi / h) / (2 * c_κ)))
      fun n z hz => ?_)
    have hz_dist : |z - z₀| < δ₀ := by simpa [Metric.mem_ball, Real.dist_eq] using hz
    exact hF2_term_bd hδ₀ n z
      (by linarith [(abs_lt.mp hz_dist).1, min_le_left ((z₀ - y) / 2) ((b₀ - z₀) / 2)])
      (by linarith [(abs_lt.mp hz_dist).2, min_le_right ((z₀ - y) / 2) ((b₀ - z₀) / 2)])
  have hint_eq_bump : ∀ (ρ : ℝ), 0 < ρ → ρ < δ₀ →
      ∀ φ : TestFnPlane 1 (Metric.ball (mk1d z₀) ρ),
        ∫ z in a₀..b₀, F1 z * φ.toFun (mk1d z) = ∫ z in a₀..b₀, F2 z * φ.toFun (mk1d z) := by
    intro ρ hρ hρ_lt φ
    have hball_sub := ball_mk1d_subset_openBox (a₀ := a₀) (b₀ := b₀) (z₀ := z₀) (ρ := ρ)
      (by linarith [hρ_lt.le.trans (min_le_left ((z₀ - y) / 2) ((b₀ - z₀) / 2))])
      (by linarith [hρ_lt.le.trans (min_le_right ((z₀ - y) / 2) ((b₀ - z₀) / 2))])
    let φBox : TestFnPlane 1 (openBox (fun _ : Fin 1 => a₀) (fun _ : Fin 1 => b₀)) :=
      ⟨φ.toFun, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hball_sub⟩
    have hφ_supp : ∀ z : ℝ, φ.toFun (mk1d z) ≠ 0 → y + δ₀ ≤ z ∧ z < b₀ := fun z hz => by
      have hd : |z - z₀| < ρ := abs_sub_lt_of_mem_ball_mk1d (φ.tsupport_subset (subset_tsupport _ hz))
      constructor <;> linarith [(abs_lt.mp hd).1, (abs_lt.mp hd).2,
        min_le_left ((z₀ - y) / 2) ((b₀ - z₀) / 2), min_le_right ((z₀ - y) / 2) ((b₀ - z₀) / 2)]
    have hφ_y : φ.toFun (mk1d y) = 0 := by by_contra hne; linarith [(hφ_supp y hne).1]
    let c_φ : ℕ → ℝ := fun m => ∫ z in a₀..b₀, φ.toFun (mk1d z) * sine1d a₀ b₀ m z
    have hc_eq : ∀ m : ℕ, c_φ m = boxCoeff (fun _ : Fin 1 => a₀) (fun _ : Fin 1 => b₀) φBox.toFun (fun _ => m) := fun m => by
      unfold boxCoeff; rw [setIntegral_openBox_euc1_eq_interval hab]
      refine intervalIntegral.integral_congr fun z _ => by rw [boxSine_eq_prod_sine1d, Fin.prod_univ_one]; rfl
    have hsum_c_zero : ∑' m : ℕ, c_φ m * sine1d a₀ b₀ m y = 0 := by
      have hy_mem : mk1d y ∈ openBox (fun _ : Fin 1 => a₀) (fun _ : Fin 1 => b₀) := by
        intro i; fin_cases i; exact ⟨hy, lt_trans hyz₀ hz₀b⟩
      let e1 : ℕ ≃ (Fin 1 → ℕ) := (Equiv.funUnique (Fin 1) ℕ).symm
      have hhs' := (e1.hasSum_iff).mpr (hasSum_boxSine (fun _ : Fin 1 => hab) φBox (mk1d y) hy_mem)
      have hrew : ((fun j : Fin 1 → ℕ =>
          boxCoeff (fun _ : Fin 1 => a₀) (fun _ : Fin 1 => b₀) φBox.toFun j *
            boxSine (fun _ : Fin 1 => a₀) (fun _ : Fin 1 => b₀) j (mk1d y)) ∘ e1) =
          fun m => c_φ m * sine1d a₀ b₀ m y := by
        ext m; change boxCoeff _ _ _ (fun _ => m) * boxSine _ _ (fun _ => m) (mk1d y) = _
        rw [← hc_eq m, boxSine_eq_prod_sine1d, Fin.prod_univ_one]; rfl
      rw [hrew] at hhs'; exact hhs'.tsum_eq.trans hφ_y
    obtain ⟨Cφ, hCφ_nn, hCφ⟩ := boxCoeff_decay (fun _ : Fin 1 => hab) φBox 3
    have hc_mul_sin_bd : ∀ m : ℕ, |c_φ m * sine1d a₀ b₀ m y| ≤ (Cφ * M_sin) / (1 + (r m) ^ 2) ^ 3 := fun m => by
      have hc_dec : |c_φ m| ≤ Cφ / (1 + (r m) ^ 2) ^ 3 := by
        rw [le_div_iff₀ (by positivity)]
        have h1 := hCφ (fun _ : Fin 1 => m); rw [← hc_eq m] at h1
        rwa [show (boxFreq (fun _ : Fin 1 => a₀) (fun _ : Fin 1 => b₀) (fun _ : Fin 1 => m)) ^ 2 = (r m) ^ 2 by
          rw [boxFreq_sq, Fin.sum_univ_one]] at h1
      rw [abs_mul, mul_div_assoc]
      calc |c_φ m| * |sine1d a₀ b₀ m y| ≤ (Cφ / (1 + (r m) ^ 2) ^ 3) * M_sin :=
            mul_le_mul hc_dec (abs_sine1d_le m y) (abs_nonneg _) (by positivity)
        _ = Cφ * (M_sin / (1 + (r m) ^ 2) ^ 3) := by ring
    obtain ⟨Mφ₀, hMφ₀⟩ := φ.contDiff.continuous.bounded_above_of_compact_support φ.hasCompactSupport
    set Mφ := max Mφ₀ 0; have hMφ_nn : 0 ≤ Mφ := le_max_right _ _
    have hMφ : ∀ z : ℝ, |φ.toFun (mk1d z)| ≤ Mφ := fun z => (hMφ₀ (mk1d z)).trans (le_max_left _ _)
    have hLHS : ∫ z in a₀..b₀, F1 z * φ.toFun (mk1d z) =
        ∑' m : ℕ, sFunc E₁ h t (r m) * (c_φ m * sine1d a₀ b₀ m y) := by
      let g : ℕ → ℝ → ℝ := fun m z => (sFunc E₁ h t (r m) * sine1d a₀ b₀ m y) * (φ.toFun (mk1d z) * sine1d a₀ b₀ m z)
      have hrew : (fun z => F1 z * φ.toFun (mk1d z)) = fun z => ∑' m : ℕ, g m z := by
        ext z; dsimp [F1, g]; rw [← tsum_mul_right]; refine tsum_congr fun m => by ring
      rw [hrew, intervalIntegral_tsum_of_bound hab g
        (fun m => continuous_const.mul ((φ.contDiff.continuous.comp continuous_mk1d).mul
          (contDiff_sine1d a₀ b₀ m).continuous))
        (hF1_dom.mul_right Mφ) (fun _ => by positivity) (fun m z => by
          dsimp [g]; have h1 := hF1_bd m z; rw [Real.norm_eq_abs] at h1
          have h2 : |(sFunc E₁ h t (r m) * sine1d a₀ b₀ m y) * (φ.toFun (mk1d z) * sine1d a₀ b₀ m z)| =
              |sFunc E₁ h t (r m) * sine1d a₀ b₀ m z * sine1d a₀ b₀ m y| * |φ.toFun (mk1d z)| := by
            rw [← abs_mul]; congr 1; ring
          rw [h2]; exact mul_le_mul h1 (hMφ z) (abs_nonneg _) (by positivity))]
      refine tsum_congr fun m => by dsimp [g]; rw [intervalIntegral.integral_const_mul]; dsimp [c_φ]; ring
    have hsum_m_inv2 : Summable (fun m : ℕ => 1 / ((m + 1 : ℕ) : ℝ) ^ 2) :=
      (Real.summable_one_div_nat_pow.mpr (by norm_num)).comp_injective Nat.succ_injective
    have hsum_n_inv3 : Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ) ^ 3) :=
      (Real.summable_one_div_nat_pow.mpr (by norm_num)).comp_injective Nat.succ_injective
    have hsum_c_sin : Summable (fun m : ℕ => c_φ m * sine1d a₀ b₀ m y) := by
      refine Summable.of_norm_bounded (hsum_m_inv2.mul_left (Cφ * M_sin / (Real.pi / L) ^ 2)) fun m => ?_
      rw [Real.norm_eq_abs]
      have h1 : (Real.pi / L) ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2 ≤ (1 + (r m) ^ 2) ^ 3 := by
        have hge1 : 1 ≤ 1 + (r m) ^ 2 := by linarith [sq_nonneg (r m)]
        calc (Real.pi / L) ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2 = (r m) ^ 2 := by dsimp [r]; ring
          _ ≤ 1 + (r m) ^ 2 := by linarith
          _ ≤ (1 + (r m) ^ 2) ^ 3 := le_self_pow₀ hge1 (by norm_num)
      calc |c_φ m * sine1d a₀ b₀ m y| ≤ (Cφ * M_sin) / (1 + (r m) ^ 2) ^ 3 := hc_mul_sin_bd m
        _ ≤ (Cφ * M_sin) / ((Real.pi / L) ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) h1
        _ = (Cφ * M_sin / (Real.pi / L) ^ 2) * (1 / ((m + 1 : ℕ) : ℝ) ^ 2) := by ring
    have hsum_sFunc_c : Summable (fun m : ℕ => sFunc E₁ h t (r m) * (c_φ m * sine1d a₀ b₀ m y)) := by
      refine Summable.of_norm_bounded (hsum_c_sin.norm.mul_left Cs) fun m => ?_
      rw [Real.norm_eq_abs, abs_mul]
      have hr_nn : 0 ≤ r m := by dsimp [r]; positivity
      have h1 : |sFunc E₁ h t (r m)| ≤ Cs :=
        (hCs t ⟨ht.1, ht.2.le⟩ (r m) hr_nn).1.trans (by
          have : Real.exp (-(h / 4) * r m) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
          nlinarith)
      simpa only [Real.norm_eq_abs] using mul_le_mul_of_nonneg_right h1 (abs_nonneg (c_φ m * sine1d a₀ b₀ m y))
    have hLHS_sub : ∑' m : ℕ, sFunc E₁ h t (r m) * (c_φ m * sine1d a₀ b₀ m y) =
        ∑' m : ℕ, (sFunc E₁ h t (r m) - (h - t) / h) * (c_φ m * sine1d a₀ b₀ m y) := by
      rw [show (fun m : ℕ => (sFunc E₁ h t (r m) - (h - t) / h) * (c_φ m * sine1d a₀ b₀ m y)) =
          fun m => sFunc E₁ h t (r m) * (c_φ m * sine1d a₀ b₀ m y) -
            ((h - t) / h) * (c_φ m * sine1d a₀ b₀ m y) by ext m; ring,
        Summable.tsum_sub hsum_sFunc_c (hsum_c_sin.mul_left _), tsum_mul_left, hsum_c_zero, mul_zero, sub_zero]
    let D : ℕ × ℕ → ℝ := fun p =>
      (2 / h) * ((E₁ - (r p.1) ^ 2) / (dualModeFreq h p.2 * ((r p.1) ^ 2 + (dualKappa E₁ h p.2) ^ 2))) *
        Real.sin (dualModeFreq h p.2 * t) * (c_φ p.1 * sine1d a₀ b₀ p.1 y)
    have hD_summ : Summable D := by
      set C_D : ℝ := (2 / h) * ((|E₁| + 1) * (Cφ * M_sin) / ((Real.pi / L) ^ 2 * (Real.pi / h) * c_κ ^ 2))
      refine Summable.of_norm_bounded
        ((hsum_m_inv2.mul_of_nonneg hsum_n_inv3 (fun _ => by positivity) (fun _ => by positivity)).mul_left C_D)
        fun ⟨m, n⟩ => ?_
      dsimp only [D]
      have hω_pos := dualModeFreq_pos hh n; have hκ_pos := dualKappa_pos hh hE₁ n
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 / h),
        abs_div, abs_of_pos (mul_pos hω_pos (by positivity))]
      have hnum_le : |E₁ - (r m) ^ 2| ≤ (|E₁| + 1) * (1 + (r m) ^ 2) := by
        have h1 : |E₁ - (r m) ^ 2| ≤ |E₁| + |(r m) ^ 2| := abs_sub _ _
        rw [abs_of_nonneg (sq_nonneg (r m))] at h1; nlinarith [abs_nonneg E₁, sq_nonneg (r m)]
      have hκ_sq : c_κ ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 ≤ (dualKappa E₁ h n) ^ 2 := by
        have := hκ_ge n; nlinarith [mul_nonneg hc_κ.le (Nat.cast_nonneg (α := ℝ) (n + 1))]
      have hden_ge : (Real.pi / h) * c_κ ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 3 ≤
          dualModeFreq h n * ((r m) ^ 2 + (dualKappa E₁ h n) ^ 2) := by
        rw [show dualModeFreq h n = (Real.pi / h) * ((n + 1 : ℕ) : ℝ) by unfold dualModeFreq; ring]
        calc (Real.pi / h) * c_κ ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 3
            = ((Real.pi / h) * ((n + 1 : ℕ) : ℝ)) * (c_κ ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2) := by ring
          _ ≤ ((Real.pi / h) * ((n + 1 : ℕ) : ℝ)) * ((r m) ^ 2 + (dualKappa E₁ h n) ^ 2) :=
              mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (r m)]) (by positivity)
      have hrm_ge : (Real.pi / L) ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2 ≤ (1 + (r m) ^ 2) ^ 2 := by
        have hge1 : 1 ≤ 1 + (r m) ^ 2 := by linarith [sq_nonneg (r m)]
        calc (Real.pi / L) ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2 = (r m) ^ 2 := by dsimp [r]; ring
          _ ≤ 1 + (r m) ^ 2 := by linarith
          _ ≤ (1 + (r m) ^ 2) ^ 2 := le_self_pow₀ hge1 (by norm_num)
      have h1 : |E₁ - (r m) ^ 2| / (dualModeFreq h n * ((r m) ^ 2 + (dualKappa E₁ h n) ^ 2)) ≤
          ((|E₁| + 1) * (1 + (r m) ^ 2)) / ((Real.pi / h) * c_κ ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 3) :=
        div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
      have h12 : ((|E₁| + 1) * (1 + (r m) ^ 2)) / ((Real.pi / h) * c_κ ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 3) *
          ((Cφ * M_sin) / (1 + (r m) ^ 2) ^ 3) =
          ((|E₁| + 1) * (Cφ * M_sin) / ((Real.pi / h) * c_κ ^ 2)) *
            ((1 / (1 + (r m) ^ 2) ^ 2) * (1 / ((n + 1 : ℕ) : ℝ) ^ 3)) := by
        field_simp [show 1 + (r m) ^ 2 ≠ 0 by positivity, hh.ne', hc_κ.ne', Real.pi_ne_zero,
          show ((n + 1 : ℕ) : ℝ) ≠ 0 by positivity]
      have hinv_m : 1 / (1 + (r m) ^ 2) ^ 2 ≤ 1 / ((Real.pi / L) ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2) :=
        one_div_le_one_div_of_le (by positivity) hrm_ge
      calc (2 / h) * (|E₁ - (r m) ^ 2| / (dualModeFreq h n * ((r m) ^ 2 + (dualKappa E₁ h n) ^ 2))) *
            |Real.sin (dualModeFreq h n * t)| * |c_φ m * sine1d a₀ b₀ m y|
          ≤ (2 / h) * (((|E₁| + 1) * (1 + (r m) ^ 2)) / ((Real.pi / h) * c_κ ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 3)) *
              1 * ((Cφ * M_sin) / (1 + (r m) ^ 2) ^ 3) := by
            gcongr; exact Real.abs_sin_le_one _; exact hc_mul_sin_bd m
        _ = (2 / h) * (((|E₁| + 1) * (Cφ * M_sin) / ((Real.pi / h) * c_κ ^ 2)) *
              ((1 / (1 + (r m) ^ 2) ^ 2) * (1 / ((n + 1 : ℕ) : ℝ) ^ 3))) := by rw [← h12]; ring
        _ ≤ (2 / h) * (((|E₁| + 1) * (Cφ * M_sin) / ((Real.pi / h) * c_κ ^ 2)) *
              ((1 / ((Real.pi / L) ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2)) * (1 / ((n + 1 : ℕ) : ℝ) ^ 3))) := by gcongr
        _ = C_D * ((1 / ((m + 1 : ℕ) : ℝ) ^ 2) * (1 / ((n + 1 : ℕ) : ℝ) ^ 3)) := by dsimp [C_D]; ring
    have hswap : ∑' m : ℕ, ∑' n : ℕ, D (m, n) = ∑' n : ℕ, ∑' m : ℕ, D (m, n) := by
      have h1 := hD_summ.tsum_prod' (fun m => hD_summ.comp_injective fun _ _ h => (Prod.mk.inj h).2)
      have hD_swap : Summable (fun p : ℕ × ℕ => D (p.2, p.1)) := (Equiv.prodComm ℕ ℕ).summable_iff.mpr hD_summ
      have h2 := hD_swap.tsum_prod' (fun n => hD_swap.comp_injective fun _ _ h => (Prod.mk.inj h).2)
      rw [← h1, ← h2]; exact ((Equiv.prodComm ℕ ℕ).tsum_eq D).symm
    have hLHS_D : ∫ z in a₀..b₀, F1 z * φ.toFun (mk1d z) = ∑' m : ℕ, ∑' n : ℕ, D (m, n) := by
      rw [hLHS, hLHS_sub]
      refine tsum_congr fun m => ?_
      rw [sFunc_sub_linear_eq_tsum hh hE₁ (r m) t ⟨by linarith [ht.1], ht.2.le⟩,
        mul_assoc, ← tsum_mul_right, ← tsum_mul_left]
      exact tsum_congr fun n => by dsimp [D]; ring
    have hinner_n : ∀ n : ℕ, ∑' m : ℕ, D (m, n) =
        (2 / h) * (dualModeFreq h n * Real.sin (dualModeFreq h n * t) *
          ∫ z in a₀..b₀, green1d a₀ b₀ (dualKappa E₁ h n) z y * φ.toFun (mk1d z)) := fun n => by
      have hsplit_term : ∀ m : ℕ, D (m, n) =
          (2 / h) * Real.sin (dualModeFreq h n * t) *
            ((dualModeFreq h n * (((r m) ^ 2 + (dualKappa E₁ h n) ^ 2)⁻¹ * (c_φ m * sine1d a₀ b₀ m y))) -
              ((dualModeFreq h n)⁻¹ * (c_φ m * sine1d a₀ b₀ m y))) := fun m => by
        dsimp [D]
        have hω_ne := (dualModeFreq_pos hh n).ne'
        have hden_ne : (r m) ^ 2 + (dualKappa E₁ h n) ^ 2 ≠ 0 := by have := dualKappa_pos hh hE₁ n; positivity
        rw [show (E₁ - (r m) ^ 2) / (dualModeFreq h n * ((r m) ^ 2 + (dualKappa E₁ h n) ^ 2)) =
            dualModeFreq h n * ((r m) ^ 2 + (dualKappa E₁ h n) ^ 2)⁻¹ - (dualModeFreq h n)⁻¹ by
          field_simp [hω_ne, hden_ne]; rw [dualKappa_sq hh hE₁ n]; ring]; ring
      have hsum_inv_c : Summable (fun m : ℕ => ((r m) ^ 2 + (dualKappa E₁ h n) ^ 2)⁻¹ * (c_φ m * sine1d a₀ b₀ m y)) := by
        have hκ2_pos : 0 < (dualKappa E₁ h n) ^ 2 := sq_pos_of_pos (dualKappa_pos hh hE₁ n)
        refine Summable.of_norm_bounded (hsum_c_sin.norm.mul_left ((dualKappa E₁ h n) ^ 2)⁻¹) fun m => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
        simpa only [Real.norm_eq_abs] using mul_le_mul_of_nonneg_right
          (inv_anti₀ hκ2_pos (by linarith [sq_nonneg (r m)])) (abs_nonneg (c_φ m * sine1d a₀ b₀ m y))
      simp_rw [hsplit_term, tsum_mul_left]
      rw [Summable.tsum_sub (hsum_inv_c.mul_left _) (hsum_c_sin.mul_left _),
        tsum_mul_left, tsum_mul_left, hsum_c_zero, mul_zero, sub_zero]
      have hint_green : ∫ z in a₀..b₀, green1d a₀ b₀ (dualKappa E₁ h n) z y * φ.toFun (mk1d z) =
          ∑' m : ℕ, ((r m) ^ 2 + (dualKappa E₁ h n) ^ 2)⁻¹ * (c_φ m * sine1d a₀ b₀ m y) := by
        let g : ℕ → ℝ → ℝ := fun m z =>
          (((r m) ^ 2 + (dualKappa E₁ h n) ^ 2)⁻¹ * sine1d a₀ b₀ m y) * (φ.toFun (mk1d z) * sine1d a₀ b₀ m z)
        have hcongr : ∫ z in a₀..b₀, green1d a₀ b₀ (dualKappa E₁ h n) z y * φ.toFun (mk1d z) =
            ∫ z in a₀..b₀, ∑' m : ℕ, g m z :=
          intervalIntegral.integral_congr fun z hz => by
            rw [Set.uIcc_of_le hab.le] at hz
            rw [green1d_eq_tsum hab (dualKappa_pos hh hE₁ n) hy (lt_trans hyz₀ hz₀b) z hz, ← tsum_mul_right]
            exact tsum_congr fun m => by dsimp [r, g]; ring
        rw [hcongr, intervalIntegral_tsum_of_bound hab g
          (fun m => continuous_const.mul ((φ.contDiff.continuous.comp continuous_mk1d).mul
            (contDiff_sine1d a₀ b₀ m).continuous))
          (hsum_m_inv2.mul_left (((Real.pi / L) ^ 2)⁻¹ * M_sin ^ 2 * Mφ)) (fun _ => by positivity)
          (fun m z => by
            dsimp [g]; rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity)]
            have hinv : ((r m) ^ 2 + (dualKappa E₁ h n) ^ 2)⁻¹ ≤ ((Real.pi / L) ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ :=
              inv_anti₀ (by positivity) (by rw [show (r m) ^ 2 = (Real.pi / L) ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2 by dsimp [r]; ring]; linarith [sq_nonneg (dualKappa E₁ h n)])
            calc _ ≤ ((Real.pi / L) ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ * M_sin * (Mφ * M_sin) := by
                  gcongr; exact abs_sine1d_le m y; exact hMφ z; exact abs_sine1d_le m z
              _ = (((Real.pi / L) ^ 2)⁻¹ * M_sin ^ 2 * Mφ) * (1 / ((m + 1 : ℕ) : ℝ) ^ 2) := by rw [mul_inv]; ring)]
        exact tsum_congr fun m => by dsimp [g]; rw [intervalIntegral.integral_const_mul]; dsimp [c_φ]; ring
      rw [hint_green]; ring
    have hRHS : ∫ z in a₀..b₀, F2 z * φ.toFun (mk1d z) =
        ∑' n : ℕ, (2 / h) * (dualModeFreq h n * Real.sin (dualModeFreq h n * t) *
          ∫ z in a₀..b₀, green1d a₀ b₀ (dualKappa E₁ h n) z y * φ.toFun (mk1d z)) := by
      let g : ℕ → ℝ → ℝ := fun n z =>
        ((2 / h) * (dualModeFreq h n * Real.sin (dualModeFreq h n * t))) *
          (green1d a₀ b₀ (dualKappa E₁ h n) z y * φ.toFun (mk1d z))
      have hrew : (fun z => F2 z * φ.toFun (mk1d z)) = fun z => ∑' n : ℕ, g n z := by
        ext z; dsimp [F2, g]; rw [mul_assoc, ← tsum_mul_right, ← tsum_mul_left]; exact tsum_congr fun n => by ring
      rw [hrew, intervalIntegral_tsum_of_bound hab g
        (fun n => continuous_const.mul ((green1d_continuous a₀ b₀ (dualKappa E₁ h n) y).mul
          (φ.contDiff.continuous.comp continuous_mk1d)))
        ((summable_exp_neg_nat (by positivity : 0 < c_κ * δ₀)).mul_left ((2 / h) * ((Real.pi / h) / (2 * c_κ)) * Mφ))
        (fun _ => by positivity) (fun n z => by
          dsimp [g]; by_cases hφ0 : φ.toFun (mk1d z) = 0
          · simp [hφ0]; positivity
          · obtain ⟨hz1, hz2⟩ := hφ_supp z hφ0
            have hbd := hF2_term_bd hδ₀ n z hz1 hz2; rw [Real.norm_eq_abs] at hbd
            have heq : |((2 / h) * (dualModeFreq h n * Real.sin (dualModeFreq h n * t))) *
                (green1d a₀ b₀ (dualKappa E₁ h n) z y * φ.toFun (mk1d z))| =
                (2 / h) * |dualModeFreq h n * Real.sin (dualModeFreq h n * t) *
                  green1d a₀ b₀ (dualKappa E₁ h n) z y| * |φ.toFun (mk1d z)| := by
              rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 / h)]; simp only [abs_mul]; ring
            rw [heq]
            calc _ ≤ (2 / h) * (((Real.pi / h) / (2 * c_κ)) * Real.exp (-(c_κ * δ₀) * ((n + 1 : ℕ) : ℝ))) * Mφ := by
                  gcongr; exact hMφ z
              _ = _ := by ring)]
      exact tsum_congr fun n => by dsimp [g]; rw [intervalIntegral.integral_const_mul]; ring
    rw [hLHS_D, hswap, hRHS]; exact tsum_congr hinner_n
  -- Conclude F1 z₀ = F2 z₀ by continuity at z₀ and testing against one small bump
  change F1 z₀ = F2 z₀; by_contra hne
  set Δ := |F1 z₀ - F2 z₀|; have hΔ : 0 < Δ := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨ρ₁, hρ₁, hclose⟩ := Metric.continuousAt_iff.mp
    (hF1_cont.continuousAt.sub (hF2_on.continuousAt (Metric.ball_mem_nhds z₀ hδ₀))) (Δ / 2) (by positivity)
  set ρ := min (ρ₁ / 2) (δ₀ / 2); have hρ : 0 < ρ := lt_min (by positivity) (by positivity)
  have hρ_lt_δ₀ : ρ < δ₀ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hρ_lt_ρ₁ : ρ < ρ₁ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  obtain ⟨φ, hφ_nn, hφ_int⟩ := exists_smooth_bump_prob (mk1d z₀) hρ
  have hF2φ_cont : Continuous (fun z => F2 z * φ.toFun (mk1d z)) := by
    rw [continuous_iff_continuousAt]; intro z
    by_cases hmem : z ∈ Metric.ball z₀ δ₀
    · exact (hF2_on.continuousAt (Metric.isOpen_ball.mem_nhds hmem)).mul
        (φ.contDiff.continuous.comp continuous_mk1d).continuousAt
    · have hnot : z ∉ tsupport (fun w => φ.toFun (mk1d w)) := fun hts => by
        have hsub : tsupport (fun w => φ.toFun (mk1d w)) ⊆ Metric.closedBall z₀ ρ :=
          closure_minimal (fun w hw => by
            have hd : |w - z₀| < ρ := abs_sub_lt_of_mem_ball_mk1d (φ.tsupport_subset (subset_tsupport _ hw))
            rw [Metric.mem_closedBall, Real.dist_eq]; exact hd.le) Metric.isClosed_closedBall
        exact hmem (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp (hsub hts)) hρ_lt_δ₀))
      have hev : (fun w => F2 w * φ.toFun (mk1d w)) =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hnot] with w hw
        rw [image_eq_zero_of_notMem_tsupport hw, mul_zero]
      exact continuousAt_const.congr hev.symm
  have hi1 : IntervalIntegrable (fun z => F1 z * φ.toFun (mk1d z)) volume a₀ b₀ :=
    (hF1_cont.mul (φ.contDiff.continuous.comp continuous_mk1d)).intervalIntegrable a₀ b₀
  have hi2 : IntervalIntegrable (fun z => F2 z * φ.toFun (mk1d z)) volume a₀ b₀ :=
    hF2φ_cont.intervalIntegrable a₀ b₀
  have hi_diff : IntervalIntegrable (fun z => (F1 z - F2 z) * φ.toFun (mk1d z)) volume a₀ b₀ := by
    simpa only [sub_mul] using hi1.sub hi2
  have hzero : ∫ z in a₀..b₀, (F1 z - F2 z) * φ.toFun (mk1d z) = 0 := by
    simp_rw [sub_mul]; rw [intervalIntegral.integral_sub hi1 hi2, hint_eq_bump ρ hρ hρ_lt_δ₀ φ, sub_self]
  have hφ_int_ab : ∫ z in a₀..b₀, φ.toFun (mk1d z) = 1 := by
    rw [← setIntegral_openBox_euc1_eq_interval hab, ← integral_indicator (measurableSet_openBox _ _), ← hφ_int]
    have hball_sub := ball_mk1d_subset_openBox (a₀ := a₀) (b₀ := b₀) (z₀ := z₀) (ρ := ρ)
      (by linarith [hρ_lt_δ₀.le.trans (min_le_left ((z₀ - y) / 2) ((b₀ - z₀) / 2))])
      (by linarith [hρ_lt_δ₀.le.trans (min_le_right ((z₀ - y) / 2) ((b₀ - z₀) / 2))])
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    by_cases hv : v ∈ openBox (fun _ : Fin 1 => a₀) (fun _ : Fin 1 => b₀)
    · simp [hv]
    · rw [Set.indicator_of_notMem hv]
      exact (image_eq_zero_of_notMem_tsupport fun hm => hv (hball_sub (φ.tsupport_subset hm))).symm
  have hbound : |(∫ z in a₀..b₀, (F1 z - F2 z) * φ.toFun (mk1d z)) - (F1 z₀ - F2 z₀)| ≤ Δ / 2 := by
    have hi_const : IntervalIntegrable (fun z => (F1 z₀ - F2 z₀) * φ.toFun (mk1d z)) volume a₀ b₀ :=
      (continuous_const.mul (φ.contDiff.continuous.comp continuous_mk1d)).intervalIntegrable a₀ b₀
    have hsub_eq : (∫ z in a₀..b₀, (F1 z - F2 z) * φ.toFun (mk1d z)) - (F1 z₀ - F2 z₀) =
        ∫ z in a₀..b₀, ((F1 z - F2 z) - (F1 z₀ - F2 z₀)) * φ.toFun (mk1d z) := by
      conv_lhs => rw [show F1 z₀ - F2 z₀ = ∫ z in a₀..b₀, (F1 z₀ - F2 z₀) * φ.toFun (mk1d z) by
        rw [intervalIntegral.integral_const_mul, hφ_int_ab, mul_one]]
      rw [← intervalIntegral.integral_sub hi_diff hi_const]
      exact intervalIntegral.integral_congr fun z _ => by ring
    rw [hsub_eq, intervalIntegral.integral_of_le hab.le]
    have hi_abs : IntegrableOn (fun z => |((F1 z - F2 z) - (F1 z₀ - F2 z₀)) * φ.toFun (mk1d z)|) (Set.Ioc a₀ b₀) := by
      have h3 := (hi_diff.sub hi_const).norm
      rw [show (fun z => ‖(F1 z - F2 z) * φ.toFun (mk1d z) - (F1 z₀ - F2 z₀) * φ.toFun (mk1d z)‖) =
          fun z => |((F1 z - F2 z) - (F1 z₀ - F2 z₀)) * φ.toFun (mk1d z)| by ext z; rw [Real.norm_eq_abs, ← sub_mul]] at h3
      exact h3.1
    calc |∫ z in Set.Ioc a₀ b₀, ((F1 z - F2 z) - (F1 z₀ - F2 z₀)) * φ.toFun (mk1d z)|
        ≤ ∫ z in Set.Ioc a₀ b₀, |((F1 z - F2 z) - (F1 z₀ - F2 z₀)) * φ.toFun (mk1d z)| := abs_integral_le_integral_abs
      _ ≤ ∫ z in Set.Ioc a₀ b₀, (Δ / 2) * φ.toFun (mk1d z) := by
          refine setIntegral_mono_on hi_abs
            ((continuous_const.mul (φ.contDiff.continuous.comp continuous_mk1d)).intervalIntegrable a₀ b₀).1
            measurableSet_Ioc fun z _ => ?_
          by_cases hφ0 : φ.toFun (mk1d z) = 0
          · simp [hφ0]
          · have hd : dist z z₀ < ρ₁ := by
              rw [Real.dist_eq]
              exact lt_trans (abs_sub_lt_of_mem_ball_mk1d (φ.tsupport_subset (subset_tsupport _ hφ0))) hρ_lt_ρ₁
            have hcl := hclose hd; rw [Real.dist_eq] at hcl
            rw [abs_mul, abs_of_nonneg (hφ_nn (mk1d z))]
            exact mul_le_mul_of_nonneg_right hcl.le (hφ_nn (mk1d z))
      _ = Δ / 2 := by rw [integral_const_mul, ← intervalIntegral.integral_of_le hab.le, hφ_int_ab, mul_one]
  rw [hzero, zero_sub, abs_neg] at hbound; linarith

/-- **Exact 1D Axes-Swap Identity**: for `h > 0`, `E₁ < π² / h²`, and `a₀ < y < x < b₀`,
the 1D spectral box kernel equals the alternating sum of horizontal 1D Green's functions
over vertical modes `n : ℕ`. -/
private theorem boxKernel1d_eq_dual_tsum {E₁ h a₀ b₀ x y : ℝ} (hh : 0 < h)
    (hE₁ : E₁ < Real.pi ^ 2 / h ^ 2) (hab : a₀ < b₀)
    (hy : a₀ < y) (hyx : y < x) (hx : x < b₀) :
    boxKernel1d E₁ h a₀ b₀ x y =
      (2 / h) * ∑' n : ℕ, (-1 : ℝ) ^ n * (dualModeFreq h n) ^ 2 *
        green1d a₀ b₀ (dualKappa E₁ h n) x y := by
  set L := b₀ - a₀; have hL : 0 < L := sub_pos.mpr hab
  set M_sin := Real.sqrt (2 / L); have hM_nn : 0 ≤ M_sin := Real.sqrt_nonneg _
  let r : ℕ → ℝ := fun m => Real.pi * ((m + 1 : ℕ) : ℝ) / L
  obtain ⟨Cs, hCs_pos, hCs⟩ := sFunc_and_deriv_exp_bound_half hh hE₁
  obtain ⟨c_κ, hc_κ, hκ_ge⟩ := dualKappa_ge_linear hh hE₁
  have hIio_diff : Set.Iio h \ {h} = Set.Iio h := by ext t; simp
  have hdom1 : Summable (fun m : ℕ => Cs * M_sin ^ 2 * Real.exp (-(h * Real.pi / (4 * L)) * ((m + 1 : ℕ) : ℝ))) :=
    (summable_exp_neg_nat (by positivity : 0 < h * Real.pi / (4 * L))).mul_left _
  have hlim1 : Tendsto
      (fun t : ℝ => ∑' m : ℕ, (sFunc E₁ h t (r m) / (t - h)) * sine1d a₀ b₀ m x * sine1d a₀ b₀ m y)
      (𝓝[<] h) (𝓝 (-boxKernel1d E₁ h a₀ b₀ x y)) := by
    rw [show -boxKernel1d E₁ h a₀ b₀ x y = ∑' m : ℕ, (-gFunc E₁ h (r m)) * sine1d a₀ b₀ m x * sine1d a₀ b₀ m y by
      unfold boxKernel1d; rw [← tsum_neg]; exact tsum_congr fun m => by dsimp [r]; ring]
    refine tendsto_tsum_of_dominated_convergence hdom1 (fun m => ?_) ?_
    · have h1 := (hasDerivAt_sFunc_top E₁ h (r m)).hasDerivWithinAt (s := Set.Iio h)
      rw [hasDerivWithinAt_iff_tendsto_slope, hIio_diff] at h1
      exact ((h1.congr' (eventually_nhdsWithin_of_forall fun t _ => by simp [slope_def_field, sFunc_top])).mul_const _).mul_const _
    · filter_upwards [Ioo_mem_nhdsLT (show h / 2 < h by linarith)] with t ht m
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      obtain ⟨c, hc, hderiv_eq⟩ := exists_deriv_eq_slope (fun s => sFunc E₁ h s (r m)) ht.2
        (contDiff_sFunc E₁ h (r m)).continuous.continuousOn
        (fun s _ => ((contDiff_sFunc E₁ h (r m)).differentiable (by simp) s).differentiableWithinAt)
      rw [show sFunc E₁ h t (r m) / (t - h) = deriv (fun s => sFunc E₁ h s (r m)) c by
        rw [hderiv_eq, sFunc_top, zero_sub, div_eq_div_iff (sub_ne_zero.mpr ht.2.ne) (sub_ne_zero.mpr ht.2.ne')]; ring]
      have h1 := (hCs c ⟨by linarith [ht.1, hc.1], hc.2.le⟩ (r m) (by dsimp [r]; positivity)).2
      rw [show -(h / 4) * r m = -(h * Real.pi / (4 * L)) * ((m + 1 : ℕ) : ℝ) by dsimp [r]; field_simp [hL.ne']] at h1
      have h2 : |sine1d a₀ b₀ m x| * |sine1d a₀ b₀ m y| ≤ M_sin ^ 2 := by
        rw [sq]; exact mul_le_mul (abs_sine1d_le m x) (abs_sine1d_le m y) (abs_nonneg _) hM_nn
      calc _ = |deriv (fun s => sFunc E₁ h s (r m)) c| * (|sine1d a₀ b₀ m x| * |sine1d a₀ b₀ m y|) := by ring
        _ ≤ (Cs * Real.exp (-(h * Real.pi / (4 * L)) * ((m + 1 : ℕ) : ℝ))) * M_sin ^ 2 :=
            mul_le_mul h1 h2 (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
        _ = _ := by ring
  have hdom2 : Summable (fun n : ℕ =>
      ((Real.pi / h) ^ 2 / (2 * c_κ)) * (((n + 1 : ℕ) : ℝ) ^ 1 * Real.exp (-(c_κ * (x - y)) * ((n + 1 : ℕ) : ℝ)))) :=
    (summable_pow_mul_exp_neg_nat (by positivity : 0 < c_κ * (x - y)) 1).mul_left _
  have hlim2 : Tendsto
      (fun t : ℝ => (2 / h) * ∑' n : ℕ,
        dualModeFreq h n * (Real.sin (dualModeFreq h n * t) / (t - h)) * green1d a₀ b₀ (dualKappa E₁ h n) x y)
      (𝓝[<] h)
      (𝓝 (-((2 / h) * ∑' n : ℕ, (-1 : ℝ) ^ n * (dualModeFreq h n) ^ 2 * green1d a₀ b₀ (dualKappa E₁ h n) x y))) := by
    rw [show -((2 / h) * ∑' n : ℕ, (-1 : ℝ) ^ n * (dualModeFreq h n) ^ 2 * green1d a₀ b₀ (dualKappa E₁ h n) x y) =
        (2 / h) * ∑' n : ℕ, dualModeFreq h n * (-((-1 : ℝ) ^ n * dualModeFreq h n)) * green1d a₀ b₀ (dualKappa E₁ h n) x y by
      rw [← mul_neg, ← tsum_neg]; congr 1; exact tsum_congr fun n => by ring]
    refine Tendsto.const_mul (2 / h) (tendsto_tsum_of_dominated_convergence hdom2 (fun n => ?_) ?_)
    · have harg : dualModeFreq h n * h = ((n + 1 : ℕ) : ℝ) * Real.pi := by unfold dualModeFreq; field_simp [hh.ne']
      have hderiv : HasDerivAt (fun u => Real.sin (dualModeFreq h n * u)) (-((-1 : ℝ) ^ n * dualModeFreq h n)) h := by
        have h1 : HasDerivAt (fun u => Real.sin (dualModeFreq h n * u))
            (Real.cos (dualModeFreq h n * h) * dualModeFreq h n) h :=
          (Real.hasDerivAt_sin _).comp h (by simpa using (hasDerivAt_id h).const_mul (dualModeFreq h n))
        convert h1 using 1; rw [harg, Real.cos_nat_mul_pi, pow_succ]; ring
      have h1 := hderiv.hasDerivWithinAt (s := Set.Iio h)
      rw [hasDerivWithinAt_iff_tendsto_slope, hIio_diff] at h1
      have hsin_h : Real.sin (dualModeFreq h n * h) = 0 := by rw [harg, Real.sin_nat_mul_pi]
      exact ((h1.congr' (eventually_nhdsWithin_of_forall fun t _ => by simp [slope_def_field, hsin_h])).const_mul _).mul_const _
    · filter_upwards [self_mem_nhdsWithin] with t (ht : t < h) n
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have hω_pos := dualModeFreq_pos hh n; have hκ_pos := dualKappa_pos hh hE₁ n
      have hsin_h : Real.sin (dualModeFreq h n * h) = 0 := by
        rw [show dualModeFreq h n * h = ((n + 1 : ℕ) : ℝ) * Real.pi by unfold dualModeFreq; field_simp [hh.ne'],
          Real.sin_nat_mul_pi]
      have hmvt : |Real.sin (dualModeFreq h n * t) / (t - h)| ≤ dualModeFreq h n := by
        have h1 := Real.abs_sin_sub_sin_le (dualModeFreq h n * t) (dualModeFreq h n * h)
        rw [hsin_h, sub_zero, ← mul_sub, abs_mul, abs_of_pos hω_pos] at h1
        rw [abs_div]; exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr ht.ne))).mpr h1
      have hgr := green1d_pos_and_le hκ_pos hy hyx hx
      rw [abs_of_pos hω_pos, abs_of_pos hgr.1]
      have hω_sq : (dualModeFreq h n) ^ 2 * (2 * dualKappa E₁ h n)⁻¹ ≤
          ((Real.pi / h) ^ 2 / (2 * c_κ)) * ((n + 1 : ℕ) : ℝ) ^ 1 := by
        have h1 : 2 * (c_κ * ((n + 1 : ℕ) : ℝ)) ≤ 2 * dualKappa E₁ h n := by linarith [hκ_ge n]
        have h2 := inv_anti₀ (by positivity : 0 < 2 * (c_κ * ((n + 1 : ℕ) : ℝ))) h1
        calc (dualModeFreq h n) ^ 2 * (2 * dualKappa E₁ h n)⁻¹
            ≤ (dualModeFreq h n) ^ 2 * (2 * (c_κ * ((n + 1 : ℕ) : ℝ)))⁻¹ := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
          _ = ((Real.pi / h) ^ 2 / (2 * c_κ)) * ((n + 1 : ℕ) : ℝ) ^ 1 := by
              unfold dualModeFreq; field_simp [hh.ne', hc_κ.ne', show ((n + 1 : ℕ) : ℝ) ≠ 0 by positivity]
      have hexp : Real.exp (-dualKappa E₁ h n * (x - y)) ≤ Real.exp (-(c_κ * (x - y)) * ((n + 1 : ℕ) : ℝ)) :=
        Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_right (hκ_ge n) (sub_pos.mpr hyx).le])
      calc dualModeFreq h n * |Real.sin (dualModeFreq h n * t) / (t - h)| * green1d a₀ b₀ (dualKappa E₁ h n) x y
          ≤ dualModeFreq h n * dualModeFreq h n * ((2 * dualKappa E₁ h n)⁻¹ * Real.exp (-dualKappa E₁ h n * (x - y))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hmvt hω_pos.le) hgr.2 hgr.1.le (by positivity)
        _ = ((dualModeFreq h n) ^ 2 * (2 * dualKappa E₁ h n)⁻¹) * Real.exp (-dualKappa E₁ h n * (x - y)) := by ring
        _ ≤ (((Real.pi / h) ^ 2 / (2 * c_κ)) * ((n + 1 : ℕ) : ℝ) ^ 1) *
              Real.exp (-(c_κ * (x - y)) * ((n + 1 : ℕ) : ℝ)) := mul_le_mul hω_sq hexp (Real.exp_pos _).le (by positivity)
        _ = _ := by ring
  have heq_ev :
      (fun t : ℝ => ∑' m : ℕ, (sFunc E₁ h t (r m) / (t - h)) * sine1d a₀ b₀ m x * sine1d a₀ b₀ m y) =ᶠ[𝓝[<] h]
      fun t : ℝ => (2 / h) * ∑' n : ℕ,
        dualModeFreq h n * (Real.sin (dualModeFreq h n * t) / (t - h)) * green1d a₀ b₀ (dualKappa E₁ h n) x y := by
    filter_upwards [Ioo_mem_nhdsLT (show h / 2 < h by linarith)] with t ht
    have hL_pull : (∑' m : ℕ, (sFunc E₁ h t (r m) / (t - h)) * sine1d a₀ b₀ m x * sine1d a₀ b₀ m y) =
        (∑' m : ℕ, sFunc E₁ h t (r m) * sine1d a₀ b₀ m x * sine1d a₀ b₀ m y) / (t - h) := by
      rw [div_eq_mul_inv, ← tsum_mul_right]; exact tsum_congr fun m => by ring
    have hR_pull : (2 / h) * (∑' n : ℕ, dualModeFreq h n * (Real.sin (dualModeFreq h n * t) / (t - h)) *
          green1d a₀ b₀ (dualKappa E₁ h n) x y) =
        ((2 / h) * ∑' n : ℕ, dualModeFreq h n * Real.sin (dualModeFreq h n * t) *
          green1d a₀ b₀ (dualKappa E₁ h n) x y) / (t - h) := by
      rw [mul_div_assoc]; congr 1; rw [div_eq_mul_inv, ← tsum_mul_right]; exact tsum_congr fun n => by ring
    rw [hL_pull, hR_pull, dual_propagator_eq hh hE₁ hab hy hyx hx ⟨ht.1.le, ht.2⟩]
  linarith [tendsto_nhds_unique (hlim1.congr' heq_ev) hlim2]

/-! ## Section 3: Long-Chamber Definitions and Mode Separation -/

/-- Left endpoint vector of the long chamber `(b₀, 2R) × D`. -/
def longBoxA {k : ℕ} (b₀ : ℝ) (a : Fin k → ℝ) : Fin k → ℝ := fun i => if i.1 = 0 then b₀ else a i

/-- Right endpoint vector of the long chamber `(b₀, 2R) × D`. -/
def longBoxB {k : ℕ} (R : ℝ) (b : Fin k → ℝ) : Fin k → ℝ := fun i => if i.1 = 0 then 2 * R else b i

/-- Evaluation point `z_R` with 0-th coordinate `R` and transverse coordinates `x_pt i`. -/
def longChamberPt {k : ℕ} (x_pt : Euc k) (R : ℝ) : Euc k :=
  WithLp.toLp 2 (fun i => if i.1 = 0 then R else x_pt i)

/-- Ground transverse Dirichlet eigenvalue `∑_{i ≠ 0} (π / (b_i - a_i))²`. -/
def transverseGroundEig (k : ℕ) (a b : Fin k → ℝ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.1 ≠ 0), (Real.pi / (b i - a i)) ^ 2

/-- Long-chamber exponential decay rate `√(π² / h² + μ_0 - E)`. -/
def longChamberRate {k : ℕ} (h E : ℝ) (a b : Fin k → ℝ) : ℝ :=
  Real.sqrt (Real.pi ^ 2 / h ^ 2 + transverseGroundEig k a b - E)

lemma longBoxA_eq_update {k : ℕ} (hk : 1 ≤ k) (b₀ : ℝ) (a : Fin k → ℝ) :
    longBoxA b₀ a = Function.update a ⟨0, by omega⟩ b₀ := by
  ext i; unfold longBoxA; by_cases h : i = ⟨0, by omega⟩
  · subst h; simp
  · simp [h, show i.1 ≠ 0 from fun h0 => h (Fin.ext h0)]

lemma longBoxB_eq_update {k : ℕ} (hk : 1 ≤ k) (R : ℝ) (b : Fin k → ℝ) :
    longBoxB R b = Function.update b ⟨0, by omega⟩ (2 * R) := by
  ext i; unfold longBoxB; by_cases h : i = ⟨0, by omega⟩
  · subst h; simp
  · simp [h, show i.1 ≠ 0 from fun h0 => h (Fin.ext h0)]

lemma longChamberPt_eq_update {k : ℕ} (hk : 1 ≤ k) (x_pt : Euc k) (R : ℝ) :
    longChamberPt x_pt R = WithLp.toLp 2 (Function.update x_pt.ofLp ⟨0, by omega⟩ R) := by
  ext i; unfold longChamberPt; by_cases h : i = ⟨0, by omega⟩
  · subst h; simp
  · simp [h, show i.1 ≠ 0 from fun h0 => h (Fin.ext h0)]

lemma transverseGroundEig_eq_erase {k : ℕ} (hk : 1 ≤ k) (a b : Fin k → ℝ) :
    transverseGroundEig k a b = ∑ i ∈ Finset.univ.erase ⟨0, by omega⟩, (Real.pi / (b i - a i)) ^ 2 := by
  unfold transverseGroundEig; congr 1; ext i; simp [Fin.ext_iff]

lemma transverseGroundEig_nonneg (k : ℕ) (a b : Fin k → ℝ) : 0 ≤ transverseGroundEig k a b :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma longChamberRate_pos {k : ℕ} {h E : ℝ} (hE : E < Real.pi ^ 2 / h ^ 2) (a b : Fin k → ℝ) :
    0 < longChamberRate h E a b := Real.sqrt_pos.mpr (by linarith [transverseGroundEig_nonneg k a b])

lemma longChamberRate_sq {k : ℕ} {h E : ℝ} (hE : E < Real.pi ^ 2 / h ^ 2) (a b : Fin k → ℝ) :
    (longChamberRate h E a b) ^ 2 = Real.pi ^ 2 / h ^ 2 + transverseGroundEig k a b - E :=
  Real.sq_sqrt (by linarith [transverseGroundEig_nonneg k a b])

private abbrev TransIdx (k : ℕ) := {i : Fin k // i.1 ≠ 0}

private def transEig {k : ℕ} (a b : Fin k → ℝ) (j' : TransIdx k → ℕ) : ℝ :=
  ∑ i : TransIdx k, (Real.pi * ((j' i + 1 : ℕ) : ℝ) / (b i.1 - a i.1)) ^ 2

private def transWeight {k : ℕ} (a b : Fin k → ℝ) (x_pt y_pt : Euc k) (j' : TransIdx k → ℕ) : ℝ :=
  ∏ i : TransIdx k, sine1d (a i.1) (b i.1) (j' i) (x_pt i.1) * sine1d (a i.1) (b i.1) (j' i) (y_pt i.1)

private def modeKappa {k : ℕ} (h E' : ℝ) (a b : Fin k → ℝ) (n : ℕ) (j' : TransIdx k → ℕ) : ℝ :=
  Real.sqrt ((dualModeFreq h n) ^ 2 + transEig a b j' - E')

private def modeGap {k : ℕ} (h : ℝ) (a b : Fin k → ℝ) (p : ℕ × (TransIdx k → ℕ)) : ℝ :=
  ((dualModeFreq h p.1) ^ 2 - Real.pi ^ 2 / h ^ 2) + (transEig a b p.2 - transverseGroundEig k a b)

private def splitModeEquiv {k : ℕ} (hk : 1 ≤ k) : ((TransIdx k → ℕ) × ℕ) ≃ (Fin k → ℕ) where
  toFun p i := if hi : i.1 = 0 then p.2 else p.1 ⟨i, hi⟩
  invFun j := (fun i => j i.1, j ⟨0, by omega⟩)
  left_inv p := Prod.ext (funext fun i => by simp [i.2]) (by simp)
  right_inv j := by
    ext i; by_cases hi : i.1 = 0
    · simp only [hi, ↓reduceDIte]; congr 1; exact Fin.ext hi.symm
    · simp [hi]

private lemma transEig_zero {k : ℕ} (a b : Fin k → ℝ) :
    transEig a b (fun _ => 0) = transverseGroundEig k a b := by
  unfold transEig transverseGroundEig; symm
  rw [Finset.sum_subtype (Finset.univ.filter (fun i : Fin k => i.1 ≠ 0))
    (p := fun i : Fin k => i.1 ≠ 0) (fun i => by simp)]
  exact Finset.sum_congr rfl fun i _ => by simp

private lemma transEig_nonneg {k : ℕ} (a b : Fin k → ℝ) (j' : TransIdx k → ℕ) : 0 ≤ transEig a b j' :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma transEig_term_ge_ground {k : ℕ} {a b : Fin k → ℝ} (hab : ∀ i, a i < b i)
    (j' : TransIdx k → ℕ) (i : TransIdx k) :
    (Real.pi / (b i.1 - a i.1)) ^ 2 ≤ (Real.pi * ((j' i + 1 : ℕ) : ℝ) / (b i.1 - a i.1)) ^ 2 := by
  have hj : (1 : ℝ) ≤ ((j' i + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (j' i)
  have hL : 0 < b i.1 - a i.1 := sub_pos.mpr (hab i.1)
  exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hL.le) 2

private lemma transEig_sub_ground_eq_sum {k : ℕ} (a b : Fin k → ℝ) (j' : TransIdx k → ℕ) :
    transEig a b j' - transverseGroundEig k a b =
      ∑ i : TransIdx k,
        ((Real.pi * ((j' i + 1 : ℕ) : ℝ) / (b i.1 - a i.1)) ^ 2 - (Real.pi / (b i.1 - a i.1)) ^ 2) := by
  rw [← transEig_zero]; unfold transEig; rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp

private lemma transEig_sub_ground_nonneg {k : ℕ} {a b : Fin k → ℝ} (hab : ∀ i, a i < b i)
    (j' : TransIdx k → ℕ) : 0 ≤ transEig a b j' - transverseGroundEig k a b := by
  rw [transEig_sub_ground_eq_sum]
  exact Finset.sum_nonneg fun i _ => sub_nonneg.mpr (transEig_term_ge_ground hab j' i)

private lemma modeKappa_eq_dualKappa {k : ℕ} (h E' : ℝ) (a b : Fin k → ℝ) (n : ℕ) (j' : TransIdx k → ℕ) :
    modeKappa h E' a b n j' = dualKappa (E' - transEig a b j') h n := by
  unfold modeKappa dualKappa; congr 1; ring

private lemma modeKappa_zero_zero {k : ℕ} (h E' : ℝ) (a b : Fin k → ℝ) :
    modeKappa h E' a b 0 (fun _ => 0) = longChamberRate h E' a b := by
  unfold modeKappa longChamberRate dualModeFreq; rw [transEig_zero]; congr 1; simp [div_pow]

private lemma boxKernel_longChamber_eq_dual_tsum {k : ℕ} (hk : 1 ≤ k) {h E' b₀ R : ℝ}
    (hh : 0 < h) (hE' : E' < Real.pi ^ 2 / h ^ 2) {a b : Fin k → ℝ} (hab : ∀ i, a i < b i)
    (x_pt y_pt : Euc k) (hy0 : b₀ < y_pt ⟨0, by omega⟩) (hR : y_pt ⟨0, by omega⟩ < R) (hR0 : 0 < R) :
    SlabTransmission.ScreensAndEnergy.boxKernel E' h (longBoxA b₀ a) (longBoxB R b)
        (longChamberPt x_pt R) y_pt =
      ∑' j' : TransIdx k → ℕ, transWeight a b x_pt y_pt j' *
        ((2 / h) * ∑' n : ℕ, (-1 : ℝ) ^ n * (dualModeFreq h n) ^ 2 *
          green1d b₀ (2 * R) (modeKappa h E' a b n j') R (y_pt ⟨0, by omega⟩)) := by
  have habR : ∀ i : Fin k, longBoxA b₀ a i < longBoxB R b i := fun i => by
    unfold longBoxA longBoxB; split_ifs
    · linarith
    · exact hab i
  obtain ⟨C, _, hC⟩ := boxKernel_summable_bound hh hE' habR
  have hsumm_full : Summable (fun j : Fin k → ℕ =>
      gFunc E' h (boxFreq (longBoxA b₀ a) (longBoxB R b) j) *
        boxSine (longBoxA b₀ a) (longBoxB R b) j (longChamberPt x_pt R) *
        boxSine (longBoxA b₀ a) (longBoxB R b) j y_pt) :=
    Summable.of_norm_bounded ((summable_exp_neg_boxFreq habR (by positivity : 0 < h / 2)).mul_left C)
      fun j => by rw [Real.norm_eq_abs]; exact hC j _ _
  unfold SlabTransmission.ScreensAndEnergy.boxKernel
  rw [← (splitModeEquiv hk).tsum_eq]
  have hsumm_prod : Summable (fun p : (TransIdx k → ℕ) × ℕ =>
      gFunc E' h (boxFreq (longBoxA b₀ a) (longBoxB R b) (splitModeEquiv hk p)) *
        boxSine (longBoxA b₀ a) (longBoxB R b) (splitModeEquiv hk p) (longChamberPt x_pt R) *
        boxSine (longBoxA b₀ a) (longBoxB R b) (splitModeEquiv hk p) y_pt) :=
    (splitModeEquiv hk).summable_iff.mpr hsumm_full
  rw [hsumm_prod.tsum_prod' (fun j' => hsumm_prod.comp_injective fun _ _ h => (Prod.mk.inj h).2)]
  refine tsum_congr fun j' => ?_
  have hterm : ∀ m : ℕ,
      gFunc E' h (boxFreq (longBoxA b₀ a) (longBoxB R b) (splitModeEquiv hk (j', m))) *
        boxSine (longBoxA b₀ a) (longBoxB R b) (splitModeEquiv hk (j', m)) (longChamberPt x_pt R) *
        boxSine (longBoxA b₀ a) (longBoxB R b) (splitModeEquiv hk (j', m)) y_pt =
      transWeight a b x_pt y_pt j' *
        (gFunc (E' - transEig a b j') h (Real.pi * ((m + 1 : ℕ) : ℝ) / (2 * R - b₀)) *
          sine1d b₀ (2 * R) m R * sine1d b₀ (2 * R) m (y_pt ⟨0, by omega⟩)) := fun m => by
    let j := splitModeEquiv hk (j', m)
    have hfreq_sq : (boxFreq (longBoxA b₀ a) (longBoxB R b) j) ^ 2 =
        (Real.pi * ((m + 1 : ℕ) : ℝ) / (2 * R - b₀)) ^ 2 + transEig a b j' := by
      rw [boxFreq_sq, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin k))]
      have h0 : (Real.pi * ((j ⟨0, by omega⟩ + 1 : ℕ) : ℝ) /
          (longBoxB R b ⟨0, by omega⟩ - longBoxA b₀ a ⟨0, by omega⟩)) ^ 2 =
          (Real.pi * ((m + 1 : ℕ) : ℝ) / (2 * R - b₀)) ^ 2 := by simp [j, splitModeEquiv, longBoxA, longBoxB]
      rw [h0]; congr 1; unfold transEig
      rw [Finset.sum_subtype (Finset.univ.erase (⟨0, by omega⟩ : Fin k))
        (p := fun i : Fin k => i.1 ≠ 0) (fun i => by simp [Fin.ext_iff])]
      exact Finset.sum_congr rfl fun i _ => by simp [j, splitModeEquiv, longBoxA, longBoxB, i.2]
    have hsin_prod : boxSine (longBoxA b₀ a) (longBoxB R b) j (longChamberPt x_pt R) *
        boxSine (longBoxA b₀ a) (longBoxB R b) j y_pt =
        transWeight a b x_pt y_pt j' * (sine1d b₀ (2 * R) m R * sine1d b₀ (2 * R) m (y_pt ⟨0, by omega⟩)) := by
      rw [boxSine_eq_prod_sine1d, boxSine_eq_prod_sine1d, ← Finset.prod_mul_distrib,
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin k))]
      have h0 : sine1d (longBoxA b₀ a ⟨0, by omega⟩) (longBoxB R b ⟨0, by omega⟩) (j ⟨0, by omega⟩)
          (longChamberPt x_pt R ⟨0, by omega⟩) *
          sine1d (longBoxA b₀ a ⟨0, by omega⟩) (longBoxB R b ⟨0, by omega⟩) (j ⟨0, by omega⟩) (y_pt ⟨0, by omega⟩) =
          sine1d b₀ (2 * R) m R * sine1d b₀ (2 * R) m (y_pt ⟨0, by omega⟩) := by
        simp [j, splitModeEquiv, longBoxA, longBoxB, longChamberPt]
      rw [h0, mul_comm]; congr 1; unfold transWeight
      rw [Finset.prod_subtype (Finset.univ.erase (⟨0, by omega⟩ : Fin k))
        (p := fun i : Fin k => i.1 ≠ 0) (fun i => by simp [Fin.ext_iff])]
      exact Finset.prod_congr rfl fun i _ => by simp [j, splitModeEquiv, longBoxA, longBoxB, longChamberPt, i.2]
    rw [gFunc_eq_of_sub_eq (E₂ := E' - transEig a b j') (r₂ := Real.pi * ((m + 1 : ℕ) : ℝ) / (2 * R - b₀)) (by linarith),
      mul_assoc, hsin_prod]; ring
  simp_rw [hterm, tsum_mul_left]; congr 1
  have hdual := boxKernel1d_eq_dual_tsum hh (show E' - transEig a b j' < Real.pi ^ 2 / h ^ 2 by
    linarith [transEig_nonneg a b j']) (by linarith : b₀ < 2 * R) hy0 hR (by linarith)
  unfold boxKernel1d at hdual; rw [hdual]
  congr 1; exact tsum_congr fun n => by rw [modeKappa_eq_dualKappa]

/-! ## Section 4: Uniform Asymptotics and Proof of Lemma 2 -/

private lemma sqrt_add_sub_ge_mul_sqrt {u Λ δ D : ℝ} (hu0 : 0 ≤ u) (huΛ : u ≤ Λ)
    (hδ : 0 < δ) (hδD : δ ≤ D) :
    (Real.sqrt δ / (Real.sqrt (Λ ^ 2 + δ) + Λ)) * Real.sqrt D ≤ Real.sqrt (u ^ 2 + D) - u := by
  have hΛ0 : 0 ≤ Λ := hu0.trans huΛ; have hD : 0 < D := lt_of_lt_of_le hδ hδD
  have hden1 : 0 < Real.sqrt (u ^ 2 + D) + u := by positivity
  have hden2 : 0 < Real.sqrt (Λ ^ 2 + D) + Λ := by positivity
  have hden3 : 0 < Real.sqrt (Λ ^ 2 + δ) + Λ := by positivity
  have hrat : Real.sqrt (u ^ 2 + D) - u = D / (Real.sqrt (u ^ 2 + D) + u) := by
    rw [eq_div_iff hden1.ne']; nlinarith [Real.sq_sqrt (show 0 ≤ u ^ 2 + D by positivity)]
  rw [hrat]
  have hstep1 : D / (Real.sqrt (Λ ^ 2 + D) + Λ) ≤ D / (Real.sqrt (u ^ 2 + D) + u) :=
    div_le_div_of_nonneg_left hD.le hden1
      (by linarith [Real.sqrt_le_sqrt (by nlinarith : u ^ 2 + D ≤ Λ ^ 2 + D)])
  refine le_trans ?_ hstep1
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hden3 hden2]
  have h1 : Real.sqrt δ * Real.sqrt (Λ ^ 2 + D) ≤ Real.sqrt D * Real.sqrt (Λ ^ 2 + δ) := by
    have hsq : (Real.sqrt δ * Real.sqrt (Λ ^ 2 + D)) ^ 2 ≤ (Real.sqrt D * Real.sqrt (Λ ^ 2 + δ)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hδ.le, Real.sq_sqrt hD.le,
        Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; nlinarith [sq_nonneg Λ]
    nlinarith [mul_nonneg (Real.sqrt_nonneg δ) (Real.sqrt_nonneg (Λ ^ 2 + D)),
      mul_nonneg (Real.sqrt_nonneg D) (Real.sqrt_nonneg (Λ ^ 2 + δ))]
  have h2 : Real.sqrt δ * Λ ≤ Real.sqrt D * Λ := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hδD) hΛ0
  calc Real.sqrt δ * Real.sqrt D * (Real.sqrt (Λ ^ 2 + D) + Λ)
      = Real.sqrt D * (Real.sqrt δ * Real.sqrt (Λ ^ 2 + D) + Real.sqrt δ * Λ) := by ring
    _ ≤ Real.sqrt D * (Real.sqrt D * Real.sqrt (Λ ^ 2 + δ) + Real.sqrt D * Λ) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg D)
    _ = (Real.sqrt D * Real.sqrt D) * (Real.sqrt (Λ ^ 2 + δ) + Λ) := by ring
    _ = D * (Real.sqrt (Λ ^ 2 + δ) + Λ) := by rw [Real.mul_self_sqrt hD.le]

private lemma summable_transIdx_prod_nat {k : ℕ} {f : TransIdx k → ℕ → ℝ}
    (hnn : ∀ i n, 0 ≤ f i n) (hsum : ∀ i, Summable (f i)) :
    Summable (fun j' : TransIdx k → ℕ => ∏ i : TransIdx k, f i (j' i)) := by
  let e : Fin (Fintype.card (TransIdx k)) ≃ TransIdx k := (Fintype.equivFin (TransIdx k)).symm
  let eFun : (Fin (Fintype.card (TransIdx k)) → ℕ) ≃ (TransIdx k → ℕ) := Equiv.arrowCongr e (Equiv.refl ℕ)
  rw [← eFun.summable_iff]
  have hcomp : (fun j' : TransIdx k → ℕ => ∏ i : TransIdx k, f i (j' i)) ∘ eFun =
      fun g => ∏ r : Fin (Fintype.card (TransIdx k)), f (e r) (g r) := by
    ext g; simp only [Function.comp_apply]; rw [← Equiv.prod_comp e]
    exact Finset.prod_congr rfl fun r _ => by simp [eFun]
  rw [hcomp]; exact summable_pi_prod_nat (fun r => hnn (e r)) (fun r => hsum (e r))

private lemma modeGap_pos_bound {k : ℕ} (hk : 2 ≤ k) {h : ℝ} (hh : 0 < h)
    {a b : Fin k → ℝ} (hab : ∀ i, a i < b i) :
    ∃ δ_gap > 0, (∀ p : ℕ × (TransIdx k → ℕ), 0 ≤ modeGap h a b p) ∧
      (∀ p : ℕ × (TransIdx k → ℕ), p ≠ (0, fun _ => 0) → δ_gap ≤ modeGap h a b p) := by
  have hTransNE : (Finset.univ : Finset (TransIdx k)).Nonempty := ⟨⟨⟨1, by omega⟩, by simp⟩, Finset.mem_univ _⟩
  set δ_trans : ℝ := Finset.univ.inf' hTransNE (fun i : TransIdx k => 3 * (Real.pi / (b i.1 - a i.1)) ^ 2)
  have hδ_trans : 0 < δ_trans := by
    rw [Finset.lt_inf'_iff]; intro i _; have := sub_pos.mpr (hab i.1); positivity
  refine ⟨min (3 * Real.pi ^ 2 / h ^ 2) δ_trans, lt_min (by positivity) hδ_trans,
    fun ⟨n, j'⟩ => by unfold modeGap; linarith [dualModeFreq_sq_ge (h := h) n, transEig_sub_ground_nonneg hab j'],
    fun ⟨n, j'⟩ hp => ?_⟩
  have h1 : 0 ≤ (dualModeFreq h n) ^ 2 - Real.pi ^ 2 / h ^ 2 := sub_nonneg.mpr (dualModeFreq_sq_ge n)
  have h2 : 0 ≤ transEig a b j' - transverseGroundEig k a b := transEig_sub_ground_nonneg hab j'
  by_cases hn0 : n = 0
  · have hj_ne : ∃ i : TransIdx k, 1 ≤ j' i := by
      by_contra hall; push Not at hall
      exact hp (Prod.ext hn0 (funext fun i => by dsimp only; have := hall i; omega))
    obtain ⟨i₀, hi₀⟩ := hj_ne
    have hterm_ge : 3 * (Real.pi / (b i₀.1 - a i₀.1)) ^ 2 ≤ transEig a b j' - transverseGroundEig k a b := by
      rw [transEig_sub_ground_eq_sum]
      have hsingle := Finset.single_le_sum
        (f := fun i : TransIdx k =>
          (Real.pi * ((j' i + 1 : ℕ) : ℝ) / (b i.1 - a i.1)) ^ 2 - (Real.pi / (b i.1 - a i.1)) ^ 2)
        (fun i _ => sub_nonneg.mpr (transEig_term_ge_ground hab j' i)) (Finset.mem_univ i₀)
      have hge2 : (2 : ℝ) ≤ ((j' i₀ + 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ j' i₀ + 1 by omega)
      have hsq4 : (4 : ℝ) ≤ ((j' i₀ + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
      have ha : (Real.pi * ((j' i₀ + 1 : ℕ) : ℝ) / (b i₀.1 - a i₀.1)) ^ 2 =
          ((j' i₀ + 1 : ℕ) : ℝ) ^ 2 * (Real.pi / (b i₀.1 - a i₀.1)) ^ 2 := by ring
      exact (show 3 * (Real.pi / (b i₀.1 - a i₀.1)) ^ 2 ≤ _ by
        rw [ha]; nlinarith [sq_nonneg (Real.pi / (b i₀.1 - a i₀.1))]).trans hsingle
    have hinf : δ_trans ≤ 3 * (Real.pi / (b i₀.1 - a i₀.1)) ^ 2 := Finset.inf'_le _ (Finset.mem_univ i₀)
    unfold modeGap; linarith [min_le_right (3 * Real.pi ^ 2 / h ^ 2) δ_trans]
  · have hge2 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ n + 1 by omega)
    have hsq4 : (4 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
    have h1' : 3 * Real.pi ^ 2 / h ^ 2 ≤ (dualModeFreq h n) ^ 2 - Real.pi ^ 2 / h ^ 2 := by
      unfold dualModeFreq
      rw [show (Real.pi * ((n + 1 : ℕ) : ℝ) / h) ^ 2 = ((n + 1 : ℕ) : ℝ) ^ 2 * (Real.pi ^ 2 / h ^ 2) by ring,
        show 3 * Real.pi ^ 2 / h ^ 2 = 3 * (Real.pi ^ 2 / h ^ 2) by ring]
      nlinarith [div_nonneg (sq_nonneg Real.pi) (sq_nonneg h)]
    unfold modeGap; linarith [min_le_left (3 * Real.pi ^ 2 / h ^ 2) δ_trans]

private lemma modeGap_sqrt_lb {k : ℕ} (hk : 2 ≤ k) {h : ℝ} (hh : 0 < h)
    {a b : Fin k → ℝ} (hab : ∀ i, a i < b i) (p : ℕ × (TransIdx k → ℕ)) :
    (1 / (k : ℝ)) * ((Real.pi / h) * (p.1 : ℝ) +
      ∑ i : TransIdx k, (Real.pi / (b i.1 - a i.1)) * (p.2 i : ℝ)) ≤
    Real.sqrt (modeGap h a b p) := by
  rcases p with ⟨n, j'⟩
  have hk1 : 1 ≤ k := by omega
  have h0 : (Real.pi / h) * (n : ℝ) ≤ Real.sqrt (modeGap h a b (n, j')) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (Real.pi / h) * (n : ℝ))]
    refine Real.sqrt_le_sqrt ?_
    have h1 : ((Real.pi / h) * (n : ℝ)) ^ 2 ≤ (dualModeFreq h n) ^ 2 - Real.pi ^ 2 / h ^ 2 := by
      unfold dualModeFreq; push_cast
      rw [show (Real.pi * ((n : ℝ) + 1) / h) ^ 2 - Real.pi ^ 2 / h ^ 2 =
          ((Real.pi / h) * (n : ℝ)) ^ 2 + 2 * (Real.pi / h) ^ 2 * (n : ℝ) by ring]
      nlinarith [sq_nonneg (Real.pi / h), Nat.cast_nonneg (α := ℝ) n]
    unfold modeGap; linarith [transEig_sub_ground_nonneg hab j']
  have hi_le : ∀ i : TransIdx k, (Real.pi / (b i.1 - a i.1)) * (j' i : ℝ) ≤ Real.sqrt (modeGap h a b (n, j')) := fun i => by
    have hL : 0 < b i.1 - a i.1 := sub_pos.mpr (hab i.1)
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (Real.pi / (b i.1 - a i.1)) * (j' i : ℝ))]
    refine Real.sqrt_le_sqrt ?_
    have h2 : ((Real.pi / (b i.1 - a i.1)) * (j' i : ℝ)) ^ 2 ≤ transEig a b j' - transverseGroundEig k a b := by
      rw [transEig_sub_ground_eq_sum]
      refine (show ((Real.pi / (b i.1 - a i.1)) * (j' i : ℝ)) ^ 2 ≤
          (Real.pi * ((j' i + 1 : ℕ) : ℝ) / (b i.1 - a i.1)) ^ 2 - (Real.pi / (b i.1 - a i.1)) ^ 2 by
        push_cast
        rw [show (Real.pi * ((j' i : ℝ) + 1) / (b i.1 - a i.1)) ^ 2 - (Real.pi / (b i.1 - a i.1)) ^ 2 =
            ((Real.pi / (b i.1 - a i.1)) * (j' i : ℝ)) ^ 2 + 2 * (Real.pi / (b i.1 - a i.1)) ^ 2 * (j' i : ℝ) by ring]
        nlinarith [sq_nonneg (Real.pi / (b i.1 - a i.1)), Nat.cast_nonneg (α := ℝ) (j' i)]).trans
        (Finset.single_le_sum (f := fun r : TransIdx k =>
          (Real.pi * ((j' r + 1 : ℕ) : ℝ) / (b r.1 - a r.1)) ^ 2 - (Real.pi / (b r.1 - a r.1)) ^ 2)
          (fun r _ => sub_nonneg.mpr (transEig_term_ge_ground hab j' r)) (Finset.mem_univ i))
    unfold modeGap; linarith [dualModeFreq_sq_ge (h := h) n]
  have hcard : (Fintype.card (TransIdx k) : ℝ) + 1 = (k : ℝ) := by
    have h1 : Fintype.card (TransIdx k) = k - 1 := by
      rw [show Fintype.card (TransIdx k) = (Finset.univ.erase (⟨0, by omega⟩ : Fin k)).card by
        rw [Fintype.card_subtype]; congr 1; ext i; simp [Fin.ext_iff],
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    rw [h1, Nat.cast_sub hk1, Nat.cast_one]; ring
  have hsum_le : (Real.pi / h) * (n : ℝ) + ∑ i : TransIdx k, (Real.pi / (b i.1 - a i.1)) * (j' i : ℝ) ≤
      (k : ℝ) * Real.sqrt (modeGap h a b (n, j')) := by
    have hs : ∑ i : TransIdx k, (Real.pi / (b i.1 - a i.1)) * (j' i : ℝ) ≤
        (Fintype.card (TransIdx k) : ℝ) * Real.sqrt (modeGap h a b (n, j')) := by
      calc _ ≤ ∑ _i : TransIdx k, Real.sqrt (modeGap h a b (n, j')) := Finset.sum_le_sum fun i _ => hi_le i
        _ = _ := by simp
    calc _ ≤ Real.sqrt (modeGap h a b (n, j')) + (Fintype.card (TransIdx k) : ℝ) * Real.sqrt (modeGap h a b (n, j')) := by linarith
      _ = ((Fintype.card (TransIdx k) : ℝ) + 1) * Real.sqrt (modeGap h a b (n, j')) := by ring
      _ = _ := by rw [hcard]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  calc (1 / (k : ℝ)) * ((Real.pi / h) * (n : ℝ) + ∑ i : TransIdx k, (Real.pi / (b i.1 - a i.1)) * (j' i : ℝ))
      ≤ (1 / (k : ℝ)) * ((k : ℝ) * Real.sqrt (modeGap h a b (n, j'))) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = Real.sqrt (modeGap h a b (n, j')) := by field_simp [hk_pos.ne']

private lemma summable_excited_majorant {k : ℕ} (hk : 2 ≤ k) {h η : ℝ} (hh : 0 < h) (hη : 0 < η)
    {a b : Fin k → ℝ} (hab : ∀ i, a i < b i) (C_pref : ℝ) (hC : 0 ≤ C_pref) :
    Summable (fun p : ℕ × (TransIdx k → ℕ) =>
      C_pref * (dualModeFreq h p.1) ^ 2 * Real.exp (-(η / 2) * Real.sqrt (modeGap h a b p))) := by
  set c0 : ℝ := (η / (2 * (k : ℝ))) * (Real.pi / h)
  have hc0 : 0 < c0 := by positivity
  let f1 : ℕ → ℝ := fun n =>
    C_pref * (Real.pi / h) ^ 2 * Real.exp c0 * (((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-c0 * ((n + 1 : ℕ) : ℝ)))
  have hf1_sum : Summable f1 := (summable_pow_mul_exp_neg_nat hc0 2).mul_left _
  let f2 : (TransIdx k → ℕ) → ℝ := fun j' =>
    ∏ i : TransIdx k, Real.exp (-(η / (2 * (k : ℝ))) * (Real.pi / (b i.1 - a i.1)) * (j' i : ℝ))
  have hf2_sum : Summable f2 :=
    summable_transIdx_prod_nat
      (f := fun (i : TransIdx k) (m : ℕ) =>
        Real.exp (-(η / (2 * (k : ℝ))) * (Real.pi / (b i.1 - a i.1)) * (m : ℝ)))
      (fun _ _ => (Real.exp_pos _).le) fun i => by
        set ci : ℝ := (η / (2 * (k : ℝ))) * (Real.pi / (b i.1 - a i.1))
        have hci : 0 < ci := by have := sub_pos.mpr (hab i.1); positivity
        have hrew : (fun m : ℕ => Real.exp (-(η / (2 * (k : ℝ))) * (Real.pi / (b i.1 - a i.1)) * (m : ℝ))) =
            fun m => (Real.exp (-ci)) ^ m := by
          ext m; rw [← Real.exp_natCast_mul]; dsimp [ci]; congr 1; ring
        rw [hrew]; exact summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hci))
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun ⟨n, j'⟩ => ?_)
    (hf1_sum.mul_of_nonneg hf2_sum (fun _ => by dsimp [f1]; positivity)
      (fun _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le))
  have hω_sq : (dualModeFreq h n) ^ 2 = (Real.pi / h) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 := by unfold dualModeFreq; ring
  have hexp_n : Real.exp c0 * Real.exp (-c0 * ((n + 1 : ℕ) : ℝ)) = Real.exp (-c0 * (n : ℝ)) := by
    rw [← Real.exp_add]; push_cast; congr 1; ring
  have hexp_arg : -(η / 2) * ((1 / (k : ℝ)) * ((Real.pi / h) * (n : ℝ) +
        ∑ i : TransIdx k, (Real.pi / (b i.1 - a i.1)) * (j' i : ℝ))) =
      -c0 * (n : ℝ) + ∑ i : TransIdx k, -(η / (2 * (k : ℝ))) * (Real.pi / (b i.1 - a i.1)) * (j' i : ℝ) := by
    rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]; dsimp [c0]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun i _ => by ring
  have hexp_le : Real.exp (-(η / 2) * Real.sqrt (modeGap h a b (n, j'))) ≤
      Real.exp (-c0 * (n : ℝ)) * f2 j' := by
    have h1 := Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (modeGap_sqrt_lb hk hh hab (n, j')) (show -(η / 2) ≤ 0 by linarith))
    rwa [hexp_arg, Real.exp_add, Real.exp_sum] at h1
  calc C_pref * (dualModeFreq h n) ^ 2 * Real.exp (-(η / 2) * Real.sqrt (modeGap h a b (n, j')))
      ≤ C_pref * (dualModeFreq h n) ^ 2 * (Real.exp (-c0 * (n : ℝ)) * f2 j') := by gcongr
    _ = f1 n * f2 j' := by dsimp [f1]; rw [hω_sq, ← hexp_n]; ring

private lemma abs_transWeight_le {k : ℕ} {a b : Fin k → ℝ} (hab : ∀ i, a i < b i)
    (x_pt y_pt : Euc k) (j' : TransIdx k → ℕ) :
    |transWeight a b x_pt y_pt j'| ≤ ∏ i : TransIdx k, (2 / (b i.1 - a i.1)) := by
  unfold transWeight; rw [Finset.abs_prod]
  gcongr with i _
  rw [abs_mul]; have hL : 0 < b i.1 - a i.1 := sub_pos.mpr (hab i.1)
  calc |sine1d (a i.1) (b i.1) (j' i) (x_pt i.1)| * |sine1d (a i.1) (b i.1) (j' i) (y_pt i.1)|
      ≤ Real.sqrt (2 / (b i.1 - a i.1)) * Real.sqrt (2 / (b i.1 - a i.1)) :=
        mul_le_mul (abs_sine1d_le _ _) (abs_sine1d_le _ _) (abs_nonneg _) (Real.sqrt_nonneg _)
    _ = 2 / (b i.1 - a i.1) := Real.mul_self_sqrt (by positivity)

private lemma transWeight_zero_pos {k : ℕ} {a b : Fin k → ℝ} (hab : ∀ i, a i < b i)
    (x_pt y_pt : Euc k)
    (hxy : ∀ i : Fin k, i.1 ≠ 0 → a i < x_pt i ∧ x_pt i < b i ∧ a i < y_pt i ∧ y_pt i < b i) :
    0 < transWeight a b x_pt y_pt (fun _ => 0) := by
  unfold transWeight; refine Finset.prod_pos fun i _ => ?_
  obtain ⟨hx1, hx2, hy1, hy2⟩ := hxy i.1 i.2
  have hL : 0 < b i.1 - a i.1 := sub_pos.mpr (hab i.1)
  have hsin_pos : ∀ w, a i.1 < w → w < b i.1 → 0 < sine1d (a i.1) (b i.1) 0 w := fun w hw1 hw2 => by
    unfold sine1d
    refine mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.sin_pos_of_pos_of_lt_pi ?_ ?_)
    · simp only [Nat.zero_add, Nat.cast_one, mul_one]; exact div_pos (mul_pos Real.pi_pos (sub_pos.mpr hw1)) hL
    · simp only [Nat.zero_add, Nat.cast_one, mul_one]; rw [div_lt_iff₀ hL]; nlinarith [Real.pi_pos]
  exact mul_pos (hsin_pos _ hx1 hx2) (hsin_pos _ hy1 hy2)

private lemma tendsto_scaled_longChamber_boxKernel {k : ℕ} (hk : 2 ≤ k) {h E : ℝ} (hh : 0 < h)
    (hE : E < Real.pi ^ 2 / h ^ 2) (b₀ : ℝ) {a b : Fin k → ℝ} (hab : ∀ i, a i < b i)
    (x_pt y_pt : Euc k)
    (hxy : ∀ i : Fin k, i.1 ≠ 0 → a i < x_pt i ∧ x_pt i < b i ∧ a i < y_pt i ∧ y_pt i < b i)
    (hy0 : b₀ < y_pt ⟨0, by omega⟩)
    (E_seq : ℝ → ℝ) (hE_seq : Tendsto E_seq atTop (𝓝 E)) :
    let y₀ := y_pt ⟨0, by omega⟩
    let lamE := longChamberRate h E a b
    let L₀ := transWeight a b x_pt y_pt (fun _ => 0) *
      (Real.pi ^ 2 / (h ^ 3 * lamE)) * (1 - Real.exp (-2 * lamE * (y₀ - b₀)))
    0 < L₀ ∧
      Tendsto (fun R : ℝ =>
        Real.exp (longChamberRate h (E_seq R) a b * (R - y₀)) *
          SlabTransmission.ScreensAndEnergy.boxKernel (E_seq R) h (longBoxA b₀ a) (longBoxB R b)
            (longChamberPt x_pt R) y_pt)
        atTop (𝓝 L₀) := by
  intro y₀ lamE L₀
  have hk1 : 1 ≤ k := by omega
  have hlamE_pos : 0 < lamE := longChamberRate_pos hE a b
  have htw0_pos : 0 < transWeight a b x_pt y_pt (fun _ => 0) := transWeight_zero_pos hab x_pt y_pt hxy
  have h1exp_pos : 0 < 1 - Real.exp (-2 * lamE * (y₀ - b₀)) := by
    linarith [Real.exp_lt_one_iff.mpr (show -2 * lamE * (y₀ - b₀) < 0 by nlinarith [sub_pos.mpr hy0])]
  refine ⟨by dsimp [L₀]; positivity, ?_⟩
  set δE : ℝ := (Real.pi ^ 2 / h ^ 2 - E) / 2
  set E_lo : ℝ := E - δE; set E_hi : ℝ := E + δE
  have hδE : 0 < δE := by dsimp [δE]; linarith
  have hE_hi_lt : E_hi < Real.pi ^ 2 / h ^ 2 := by dsimp [E_hi, δE]; linarith
  set Λ_hi : ℝ := longChamberRate h E_lo a b; set Λ_lo : ℝ := longChamberRate h E_hi a b
  have hΛ_lo_pos : 0 < Λ_lo := longChamberRate_pos hE_hi_lt a b
  have hΛ_hi_pos : 0 < Λ_hi := longChamberRate_pos (by linarith) a b
  obtain ⟨δ_gap, hδ_gap_pos, hΔ_nn, hΔ_gap⟩ := modeGap_pos_bound hk hh hab
  set η : ℝ := Real.sqrt δ_gap / (Real.sqrt (Λ_hi ^ 2 + δ_gap) + Λ_hi)
  have hη_pos : 0 < η := by positivity
  set M_trans : ℝ := ∏ i : TransIdx k, (2 / (b i.1 - a i.1))
  have hM_trans_pos : 0 < M_trans := Finset.prod_pos fun i _ => div_pos two_pos (sub_pos.mpr (hab i.1))
  let B : ℕ × (TransIdx k → ℕ) → ℝ := fun p =>
    (M_trans / (h * Λ_lo)) * (dualModeFreq h p.1) ^ 2 * Real.exp (-(η / 2) * Real.sqrt (modeGap h a b p))
  have hB_summ : Summable B := summable_excited_majorant hk hh hη_pos hab (M_trans / (h * Λ_lo)) (by positivity)
  set C_tail : ℝ := ∑' p : ℕ × (TransIdx k → ℕ), B p
  let leadTerm : ℝ → ℝ := fun R =>
    let lamR := longChamberRate h (E_seq R) a b
    transWeight a b x_pt y_pt (fun _ => 0) * (Real.pi ^ 2 / (h ^ 3 * lamR)) *
      ((1 - Real.exp (-2 * lamR * (y₀ - b₀))) * (1 - Real.exp (-2 * lamR * R)) /
        (1 - Real.exp (-2 * lamR * (2 * R - b₀))))
  have hE_window : ∀ᶠ R : ℝ in atTop, E_seq R ∈ Set.Ioo E_lo E_hi :=
    hE_seq.eventually (Ioo_mem_nhds (by dsimp [E_lo]; linarith) (by dsimp [E_hi]; linarith))
  have hlead_lim : Tendsto leadTerm atTop (𝓝 L₀) := by
    have hlam_lim : Tendsto (fun R : ℝ => longChamberRate h (E_seq R) a b) atTop (𝓝 lamE) :=
      (Real.continuous_sqrt.tendsto _).comp (tendsto_const_nhds.sub hE_seq)
    have h1 : Tendsto (fun R : ℝ => transWeight a b x_pt y_pt (fun _ => 0) *
        (Real.pi ^ 2 / (h ^ 3 * longChamberRate h (E_seq R) a b))) atTop
        (𝓝 (transWeight a b x_pt y_pt (fun _ => 0) * (Real.pi ^ 2 / (h ^ 3 * lamE)))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.div (tendsto_const_nhds.mul hlam_lim) (by positivity))
    have h2 : Tendsto (fun R : ℝ => 1 - Real.exp (-2 * longChamberRate h (E_seq R) a b * (y₀ - b₀)))
        atTop (𝓝 (1 - Real.exp (-2 * lamE * (y₀ - b₀)))) :=
      tendsto_const_nhds.sub ((Real.continuous_exp.tendsto _).comp
        ((tendsto_const_nhds.mul hlam_lim).mul tendsto_const_nhds))
    have hR_lim : Tendsto (fun R : ℝ => -2 * longChamberRate h (E_seq R) a b * R) atTop atBot := by
      refine tendsto_atBot_mono' atTop ?_
        (Tendsto.const_mul_atTop_of_neg (by linarith : -2 * Λ_lo < 0) tendsto_id)
      filter_upwards [eventually_gt_atTop (0 : ℝ), hE_window] with R hR hER
      change -2 * longChamberRate h (E_seq R) a b * R ≤ -2 * Λ_lo * R
      have hlam_ge : Λ_lo ≤ longChamberRate h (E_seq R) a b := Real.sqrt_le_sqrt (by linarith [hER.2])
      nlinarith
    have h3 : Tendsto (fun R : ℝ => 1 - Real.exp (-2 * longChamberRate h (E_seq R) a b * R)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp hR_lim)
    have h2R_lim : Tendsto (fun R : ℝ => -2 * longChamberRate h (E_seq R) a b * (2 * R - b₀)) atTop atBot := by
      have hdom : Tendsto (fun R : ℝ => -2 * Λ_lo * (2 * R + -b₀)) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (by linarith : -2 * Λ_lo < 0)
          ((Tendsto.const_mul_atTop two_pos tendsto_id).atTop_add (tendsto_const_nhds (x := -b₀)))
      refine tendsto_atBot_mono' atTop ?_ hdom
      filter_upwards [eventually_gt_atTop (max b₀ 0 + 1), hE_window] with R hR hER
      have h2Rb : 0 < 2 * R - b₀ := by linarith [le_max_left b₀ 0, le_max_right b₀ 0]
      have hlam_ge : Λ_lo ≤ longChamberRate h (E_seq R) a b := Real.sqrt_le_sqrt (by linarith [hER.2])
      nlinarith
    have h4 : Tendsto (fun R : ℝ => 1 - Real.exp (-2 * longChamberRate h (E_seq R) a b * (2 * R - b₀))) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp h2R_lim)
    simpa [leadTerm, L₀] using h1.mul ((h2.mul h3).div h4 (by norm_num))
  have hdiff_ev : ∀ᶠ R : ℝ in atTop,
      |Real.exp (longChamberRate h (E_seq R) a b * (R - y₀)) *
          SlabTransmission.ScreensAndEnergy.boxKernel (E_seq R) h (longBoxA b₀ a) (longBoxB R b)
            (longChamberPt x_pt R) y_pt -
        leadTerm R| ≤ C_tail * Real.exp (-(η * Real.sqrt δ_gap / 2) * (R - y₀)) := by
    filter_upwards [eventually_ge_atTop (max (y₀ + 1) 1), hE_window] with R hR hER
    have hRy1 : 1 ≤ R - y₀ := by linarith [le_max_left (y₀ + 1) 1]
    have hR_pos : 0 < R := by linarith [le_max_right (y₀ + 1) 1]
    have hRy : y₀ < R := by linarith
    have hER_lt : E_seq R < Real.pi ^ 2 / h ^ 2 := lt_trans hER.2 hE_hi_lt
    set lamR := longChamberRate h (E_seq R) a b
    have hlamR_ge : Λ_lo ≤ lamR := Real.sqrt_le_sqrt (by linarith [hER.2])
    have hlamR_le : lamR ≤ Λ_hi := Real.sqrt_le_sqrt (by linarith [hER.1])
    have hlamR_pos : 0 < lamR := lt_of_lt_of_le hΛ_lo_pos hlamR_ge
    let T : ℕ × (TransIdx k → ℕ) → ℝ := fun p =>
      Real.exp (lamR * (R - y₀)) *
        (transWeight a b x_pt y_pt p.2 *
          ((2 / h) * ((-1 : ℝ) ^ p.1 * (dualModeFreq h p.1) ^ 2 *
            green1d b₀ (2 * R) (modeKappa h (E_seq R) a b p.1 p.2) R y₀)))
    have hT_bd_ne : ∀ p : ℕ × (TransIdx k → ℕ), p ≠ (0, fun _ => 0) →
        |T p| ≤ Real.exp (-(η * Real.sqrt δ_gap / 2) * (R - y₀)) * B p := fun ⟨n, j'⟩ hp => by
      have hΔp : δ_gap ≤ modeGap h a b (n, j') := hΔ_gap (n, j') hp
      have hκ_pos : 0 < modeKappa h (E_seq R) a b n j' := by
        rw [modeKappa_eq_dualKappa]; exact dualKappa_pos hh (by linarith [transEig_nonneg a b j']) n
      have hκ_sq : (modeKappa h (E_seq R) a b n j') ^ 2 = lamR ^ 2 + modeGap h a b (n, j') := by
        rw [modeKappa_eq_dualKappa, dualKappa_sq hh (by linarith [transEig_nonneg a b j']),
          longChamberRate_sq hER_lt]; unfold modeGap; ring
      have hκ_ge : Λ_lo ≤ modeKappa h (E_seq R) a b n j' :=
        hlamR_ge.trans (by nlinarith [show lamR ^ 2 ≤ (modeKappa h (E_seq R) a b n j') ^ 2 by rw [hκ_sq]; linarith [hΔ_nn (n, j')]])
      have hκ_diff : η * Real.sqrt (modeGap h a b (n, j')) ≤ modeKappa h (E_seq R) a b n j' - lamR := by
        rw [show modeKappa h (E_seq R) a b n j' = Real.sqrt (lamR ^ 2 + modeGap h a b (n, j')) by
          rw [← hκ_sq, Real.sqrt_sq hκ_pos.le]]
        exact sqrt_add_sub_ge_mul_sqrt hlamR_pos.le hlamR_le hδ_gap_pos hΔp
      have hgr := green1d_pos_and_le hκ_pos hy0 hRy (by linarith : R < 2 * R)
      dsimp only [T, B]
      rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_mul, abs_mul,
        abs_of_pos (by positivity : 0 < 2 / h), abs_mul, abs_mul,
        abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (sq_nonneg (dualModeFreq h n)), abs_of_pos hgr.1]
      have hexp_comb : Real.exp (lamR * (R - y₀)) * Real.exp (-modeKappa h (E_seq R) a b n j' * (R - y₀)) ≤
          Real.exp (-(η * Real.sqrt δ_gap / 2) * (R - y₀)) * Real.exp (-(η / 2) * Real.sqrt (modeGap h a b (n, j'))) := by
        rw [← Real.exp_add, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
        have hsqrt_ge := Real.sqrt_le_sqrt hΔp
        have ha : (η / 2) * Real.sqrt δ_gap * (R - y₀) ≤ (η / 2) * Real.sqrt (modeGap h a b (n, j')) * (R - y₀) := by gcongr
        have hb : (η / 2) * Real.sqrt (modeGap h a b (n, j')) ≤
            (η / 2) * Real.sqrt (modeGap h a b (n, j')) * (R - y₀) := le_mul_of_one_le_right (by positivity) hRy1
        linarith [mul_le_mul_of_nonneg_right hκ_diff (by linarith : 0 ≤ R - y₀)]
      have hinv_κ : (2 * modeKappa h (E_seq R) a b n j')⁻¹ ≤ (2 * Λ_lo)⁻¹ := inv_anti₀ (by positivity) (by linarith)
      calc _ ≤ Real.exp (lamR * (R - y₀)) * (M_trans * ((2 / h) * ((dualModeFreq h n) ^ 2 *
              ((2 * modeKappa h (E_seq R) a b n j')⁻¹ * Real.exp (-modeKappa h (E_seq R) a b n j' * (R - y₀)))))) := by
            have htw := abs_transWeight_le hab x_pt y_pt j'
            have hgr2 := hgr.2
            have hgr1 := hgr.1.le
            gcongr
        _ = (M_trans * (2 / h) * (2 * modeKappa h (E_seq R) a b n j')⁻¹ * (dualModeFreq h n) ^ 2) *
            (Real.exp (lamR * (R - y₀)) * Real.exp (-modeKappa h (E_seq R) a b n j' * (R - y₀))) := by ring
        _ ≤ (M_trans * (2 / h) * (2 * Λ_lo)⁻¹ * (dualModeFreq h n) ^ 2) *
            (Real.exp (-(η * Real.sqrt δ_gap / 2) * (R - y₀)) *
              Real.exp (-(η / 2) * Real.sqrt (modeGap h a b (n, j')))) := by gcongr
        _ = _ := by field_simp [hh.ne', hΛ_lo_pos.ne']
    let p₀ : ℕ × (TransIdx k → ℕ) := (0, fun _ => 0)
    have hT_summ : Summable T := by
      refine Summable.of_norm_bounded
        ((hB_summ.mul_left (Real.exp (-(η * Real.sqrt δ_gap / 2) * (R - y₀)))).add
          (summable_of_ne_finset_zero (s := {p₀}) (f := fun p => if p = p₀ then |T p₀| else 0)
            fun p hp => by simp [show p ≠ p₀ from fun h => hp (Finset.mem_singleton.mpr h)])) fun p => ?_
      rw [Real.norm_eq_abs]; by_cases hp : p = p₀
      · subst hp; simp only [↓reduceIte]
        linarith [show 0 ≤ Real.exp (-(η * Real.sqrt δ_gap / 2) * (R - y₀)) * B p₀ by dsimp [B]; positivity]
      · simp only [hp, ↓reduceIte, add_zero]; exact hT_bd_ne p hp
    have hbox_eq_tsum :
        Real.exp (lamR * (R - y₀)) *
          SlabTransmission.ScreensAndEnergy.boxKernel (E_seq R) h (longBoxA b₀ a) (longBoxB R b)
            (longChamberPt x_pt R) y_pt = ∑' p : ℕ × (TransIdx k → ℕ), T p := by
      rw [boxKernel_longChamber_eq_dual_tsum hk1 hh hER_lt hab x_pt y_pt hy0 hRy hR_pos, ← tsum_mul_left]
      have hT_swap : Summable (fun q : (TransIdx k → ℕ) × ℕ => T (q.2, q.1)) :=
        (Equiv.prodComm (TransIdx k → ℕ) ℕ).summable_iff.mpr hT_summ
      have hprod := hT_swap.tsum_prod' (fun j' => hT_swap.comp_injective fun _ _ h => (Prod.mk.inj h).2)
      rw [← ((Equiv.prodComm (TransIdx k → ℕ) ℕ).tsum_eq T)]
      change _ = ∑' q : (TransIdx k → ℕ) × ℕ, T (q.2, q.1)
      rw [hprod]
      refine tsum_congr fun j' => ?_
      rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
    have hT0_eq : T p₀ = leadTerm R := by
      dsimp only [T, p₀, leadTerm]; rw [modeKappa_zero_zero]
      unfold green1d dualModeFreq
      simp only [not_le.mpr hRy, ↓reduceIte, pow_zero, one_mul, Nat.zero_add, Nat.cast_one, mul_one]
      set A := lamR * (y₀ - b₀); set B_r := lamR * R; set C_r := lamR * (R - y₀)
      have hsum : A + B_r + C_r = lamR * (2 * R - b₀) := by dsimp [A, B_r, C_r]; ring
      have hABC : 0 < A + B_r + C_r := by rw [hsum]; exact mul_pos hlamR_pos (by linarith)
      rw [show 2 * R - R = R by ring]
      have hgr_eq : Real.sinh (lamR * (y₀ - b₀)) * Real.sinh (lamR * R) / (lamR * Real.sinh (lamR * (2 * R - b₀))) =
          lamR⁻¹ * ((1 / 2 : ℝ) * Real.exp (-C_r) *
            ((1 - Real.exp (-2 * A)) * (1 - Real.exp (-2 * B_r)) / (1 - Real.exp (-2 * (A + B_r + C_r))))) := by
        rw [← sinh_prod_div_sinh_eq hABC, hsum]; dsimp [A, B_r]; field_simp [hlamR_pos.ne']
      rw [hgr_eq, hsum]
      have hexp_cancel : Real.exp (lamR * (R - y₀)) * Real.exp (-C_r) = 1 := by
        dsimp [C_r]; rw [← Real.exp_add]; simp
      dsimp only [A, B_r]
      rw [show -2 * (lamR * (y₀ - b₀)) = -2 * lamR * (y₀ - b₀) by ring,
        show -2 * (lamR * R) = -2 * lamR * R by ring,
        show -2 * (lamR * (2 * R - b₀)) = -2 * lamR * (2 * R - b₀) by ring]
      calc _ = (Real.exp (lamR * (R - y₀)) * Real.exp (-C_r)) *
            (transWeight a b x_pt y_pt (fun _ => 0) * ((2 / h) * (Real.pi / h) ^ 2 * lamR⁻¹ * (1 / 2 : ℝ)) *
              ((1 - Real.exp (-2 * lamR * (y₀ - b₀))) * (1 - Real.exp (-2 * lamR * R)) /
                (1 - Real.exp (-2 * lamR * (2 * R - b₀))))) := by ring
        _ = _ := by
            rw [hexp_cancel, one_mul]
            have hcoef : (2 / h) * (Real.pi / h) ^ 2 * lamR⁻¹ * (1 / 2 : ℝ) = Real.pi ^ 2 / (h ^ 3 * lamR) := by
              field_simp [hh.ne', hlamR_pos.ne']
            rw [hcoef]
    rw [hbox_eq_tsum, ← hT0_eq]
    have hsub_tsum : (∑' p : ℕ × (TransIdx k → ℕ), T p) - T p₀ =
        ∑' p : ℕ × (TransIdx k → ℕ), if p = p₀ then 0 else T p := by
      have hsingle : Summable (fun p : ℕ × (TransIdx k → ℕ) => if p = p₀ then T p₀ else 0) :=
        summable_of_ne_finset_zero (s := {p₀}) fun p hp => by simp [show p ≠ p₀ from fun h => hp (Finset.mem_singleton.mpr h)]
      have hdiff := Summable.tsum_sub hT_summ hsingle
      rw [tsum_ite_eq] at hdiff; rw [← hdiff]
      exact tsum_congr fun p => by split_ifs with hp <;> simp [hp]
    rw [hsub_tsum]
    have hrest_summ : Summable (fun p : ℕ × (TransIdx k → ℕ) => ‖if p = p₀ then 0 else T p‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_)
        (hB_summ.mul_left (Real.exp (-(η * Real.sqrt δ_gap / 2) * (R - y₀))))
      rw [Real.norm_eq_abs]; by_cases hp : p = p₀
      · simp only [hp, ↓reduceIte, abs_zero]; dsimp [B]; positivity
      · simp only [hp, ↓reduceIte]; exact hT_bd_ne p hp
    calc |∑' p : ℕ × (TransIdx k → ℕ), if p = p₀ then 0 else T p|
        = ‖∑' p : ℕ × (TransIdx k → ℕ), if p = p₀ then 0 else T p‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' p : ℕ × (TransIdx k → ℕ), ‖if p = p₀ then 0 else T p‖ := norm_tsum_le_tsum_norm hrest_summ
      _ ≤ ∑' p : ℕ × (TransIdx k → ℕ), Real.exp (-(η * Real.sqrt δ_gap / 2) * (R - y₀)) * B p :=
          Summable.tsum_le_tsum (fun p => by
            rw [Real.norm_eq_abs]; by_cases hp : p = p₀
            · simp only [hp, ↓reduceIte, abs_zero]; dsimp [B]; positivity
            · simp only [hp, ↓reduceIte]; exact hT_bd_ne p hp) hrest_summ
            (hB_summ.mul_left (Real.exp (-(η * Real.sqrt δ_gap / 2) * (R - y₀))))
      _ = C_tail * Real.exp (-(η * Real.sqrt δ_gap / 2) * (R - y₀)) := by rw [tsum_mul_left, mul_comm]
  have htail_zero : Tendsto (fun R : ℝ => C_tail * Real.exp (-(η * Real.sqrt δ_gap / 2) * (R - y₀)))
      atTop (𝓝 0) := by
    have hpos : 0 < η * Real.sqrt δ_gap / 2 := by positivity
    have h1 : Tendsto (fun R : ℝ => -(η * Real.sqrt δ_gap / 2) * (R - y₀)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith) (tendsto_id.atTop_add tendsto_const_nhds)
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul C_tail
  have hdiff_zero : Tendsto (fun R : ℝ =>
      Real.exp (longChamberRate h (E_seq R) a b * (R - y₀)) *
        SlabTransmission.ScreensAndEnergy.boxKernel (E_seq R) h (longBoxA b₀ a) (longBoxB R b)
          (longChamberPt x_pt R) y_pt -
      leadTerm R) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htail_zero
      (Eventually.of_forall fun _ => norm_nonneg _) ?_
    simpa only [Real.norm_eq_abs] using hdiff_ev
  simpa [zero_add, sub_add_cancel] using hdiff_zero.add hlead_lim

/-- **Lemma 2 (Long-chamber exponential energy ratio)**: for `k ≥ 2`, `h > 0`, `E < π² / h²`,
interior transverse points `x_pt, y_pt`, `b₀ < y_pt 0`, and any `t : ℝ`,
the ratio of `boxKernel` at energy `E + t / R` to `boxKernel` at energy `E` on `(b₀, 2R) × D`
converges to `exp (t / (2 * longChamberRate h E a b))` as `R → +∞`. -/
theorem tendsto_longChamber_boxKernel_ratio {k : ℕ} (hk : 2 ≤ k) {h E : ℝ} (hh : 0 < h)
    (hE : E < Real.pi ^ 2 / h ^ 2) (b₀ : ℝ) {a b : Fin k → ℝ} (hab : ∀ i, a i < b i)
    (x_pt y_pt : Euc k)
    (hxy : ∀ i : Fin k, i.1 ≠ 0 → a i < x_pt i ∧ x_pt i < b i ∧ a i < y_pt i ∧ y_pt i < b i)
    (hy0 : b₀ < y_pt ⟨0, by omega⟩) (t : ℝ) :
    Tendsto (fun R : ℝ =>
      SlabTransmission.ScreensAndEnergy.boxKernel (E + t / R) h (longBoxA b₀ a) (longBoxB R b)
        (longChamberPt x_pt R) y_pt /
      SlabTransmission.ScreensAndEnergy.boxKernel E h (longBoxA b₀ a) (longBoxB R b)
        (longChamberPt x_pt R) y_pt)
      atTop (𝓝 (Real.exp (t / (2 * longChamberRate h E a b)))) := by
  set y₀ : ℝ := y_pt ⟨0, by omega⟩; set lamE : ℝ := longChamberRate h E a b
  have hlamE_pos : 0 < lamE := longChamberRate_pos hE a b
  have hEt_lim : Tendsto (fun R : ℝ => E + t / R) atTop (𝓝 E) := by
    simpa using (tendsto_const_nhds (x := E)).add (tendsto_const_nhds.div_atTop tendsto_id)
  obtain ⟨hL₀_pos, hnum_lim⟩ :=
    tendsto_scaled_longChamber_boxKernel hk hh hE b₀ hab x_pt y_pt hxy hy0 (fun R => E + t / R) hEt_lim
  obtain ⟨_, hden_lim⟩ :=
    tendsto_scaled_longChamber_boxKernel hk hh hE b₀ hab x_pt y_pt hxy hy0 (fun _ => E) tendsto_const_nhds
  have hpref_lim : Tendsto (fun R : ℝ =>
      (Real.exp (longChamberRate h (E + t / R) a b * (R - y₀)) *
        SlabTransmission.ScreensAndEnergy.boxKernel (E + t / R) h (longBoxA b₀ a) (longBoxB R b)
          (longChamberPt x_pt R) y_pt) /
      (Real.exp (lamE * (R - y₀)) *
        SlabTransmission.ScreensAndEnergy.boxKernel E h (longBoxA b₀ a) (longBoxB R b)
          (longChamberPt x_pt R) y_pt))
      atTop (𝓝 1) := by
    have hdiv := hnum_lim.div hden_lim hL₀_pos.ne'
    rwa [div_self hL₀_pos.ne'] at hdiv
  have hlam_lim : Tendsto (fun R : ℝ => longChamberRate h (E + t / R) a b) atTop (𝓝 lamE) :=
    (Real.continuous_sqrt.tendsto _).comp (tendsto_const_nhds.sub hEt_lim)
  have hexp_arg_lim : Tendsto (fun R : ℝ => -(longChamberRate h (E + t / R) a b - lamE) * (R - y₀))
      atTop (𝓝 (t / (2 * lamE))) := by
    have h1 : Tendsto (fun R : ℝ => t * (1 - y₀ / R) / (longChamberRate h (E + t / R) a b + lamE))
        atTop (𝓝 (t * (1 - 0) / (lamE + lamE))) :=
      (tendsto_const_nhds.mul (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id))).div
        (hlam_lim.add tendsto_const_nhds) (by positivity)
    rw [show t * (1 - 0) / (lamE + lamE) = t / (2 * lamE) by ring] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), hEt_lim.eventually (Iio_mem_nhds hE)] with R hR hER
    have hlamR_pos : 0 < longChamberRate h (E + t / R) a b := longChamberRate_pos hER a b
    have hsum_pos : 0 < longChamberRate h (E + t / R) a b + lamE := by positivity
    have hsq_diff : (longChamberRate h (E + t / R) a b) ^ 2 - lamE ^ 2 = -(t / R) := by
      rw [longChamberRate_sq hER, longChamberRate_sq hE]; ring
    rw [show -(longChamberRate h (E + t / R) a b - lamE) = (t / R) / (longChamberRate h (E + t / R) a b + lamE) by
      rw [eq_div_iff hsum_pos.ne']; nlinarith]
    field_simp [hR.ne', hsum_pos.ne']
  have hprod := hpref_lim.mul ((Real.continuous_exp.tendsto _).comp hexp_arg_lim)
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R _
  dsimp only [Function.comp_def]
  have h1 : Real.exp (lamE * (R - y₀)) ≠ 0 := (Real.exp_pos _).ne'
  have h2 : Real.exp (longChamberRate h (E + t / R) a b * (R - y₀)) ≠ 0 := (Real.exp_pos _).ne'
  rw [show Real.exp (-(longChamberRate h (E + t / R) a b - lamE) * (R - y₀)) =
      Real.exp (lamE * (R - y₀)) / Real.exp (longChamberRate h (E + t / R) a b * (R - y₀)) by
    rw [← Real.exp_sub]; congr 1; ring]
  field_simp [h1, h2]

end SlabTransmission.LongChamber
