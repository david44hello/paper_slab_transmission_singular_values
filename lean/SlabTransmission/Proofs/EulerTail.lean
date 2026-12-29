-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SlabTransmission.Defs.Core
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

open MeasureTheory Set Filter Topology Real
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace SlabTransmission.EulerTail

/-! ### Section 1: Distance expansions in `Euc k` (`wall_distance_expansions`) -/

private lemma norm_smul_single0_add_smul_single1 {k : ℕ} (hk : 2 ≤ k) (a b : ℝ) :
    let e₁ : Euc k := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
    let e₂ : Euc k := EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ)
    ‖a • e₁ + b • e₂‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  intro e₁ e₂
  have h01 : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ := by
    intro h
    have := congrArg Fin.val h
    simp at this
  have he11 : ⟪e₁, e₁⟫ = (1 : ℝ) := by
    dsimp only [e₁]
    rw [EuclideanSpace.inner_single_left]
    simp
  have he22 : ⟪e₂, e₂⟫ = (1 : ℝ) := by
    dsimp only [e₂]
    rw [EuclideanSpace.inner_single_left]
    simp
  have he12 : ⟪e₁, e₂⟫ = (0 : ℝ) := by
    dsimp only [e₁]
    rw [EuclideanSpace.inner_single_left]
    simp [e₂, h01]
  have he21 : ⟪e₂, e₁⟫ = (0 : ℝ) := by
    rw [real_inner_comm, he12]
  have hsq : ‖a • e₁ + b • e₂‖ ^ 2 = a ^ 2 + b ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, he11, he22, he12, he21]
    ring
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

private lemma rpow_quarter_pows {R : ℝ} (hR : 0 < R) :
    let s := R ^ (1 / 4 : ℝ)
    0 < s ∧ s ^ 2 = Real.sqrt R ∧ s ^ 3 = R ^ (3 / 4 : ℝ) ∧ s ^ 4 = R := by
  intro s
  have hs : 0 < s := Real.rpow_pos_of_pos hR _
  have h2 : s ^ 2 = Real.sqrt R := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast s 2, ← Real.rpow_mul hR.le]
    norm_num
  have h3 : s ^ 3 = R ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_natCast s 3, ← Real.rpow_mul hR.le]
    norm_num
  have h4 : s ^ 4 = R := by
    rw [← Real.rpow_natCast s 4, ← Real.rpow_mul hR.le]
    norm_num
  exact ⟨hs, h2, h3, h4⟩

private lemma refl_sq_diff_aux (s γ₁ w r5 : ℝ) (hr5 : r5 ≠ 0) (hr5_sq : r5 ^ 2 = 5) :
    ((2 * s ^ 4 + γ₁ * s ^ 2) ^ 2 + (s ^ 4 - s ^ 3 * w) ^ 2) -
      (r5 * s ^ 4 - (s ^ 3 / r5) * w) ^ 2 =
    (4 * γ₁ + (4 / 5 : ℝ) * w ^ 2) * s ^ 6 + γ₁ ^ 2 * s ^ 4 := by
  have hd1 : (r5 * s ^ 4) ^ 2 = 5 * s ^ 8 := by
    rw [mul_pow, hr5_sq]; ring
  have hd2 : 2 * (r5 * s ^ 4) * ((s ^ 3 / r5) * w) = 2 * w * s ^ 7 := by
    field_simp [hr5]
  have hd3 : ((s ^ 3 / r5) * w) ^ 2 = (w ^ 2 / 5) * s ^ 6 := by
    rw [mul_pow, div_pow, hr5_sq]
    ring
  have hd : (r5 * s ^ 4 - (s ^ 3 / r5) * w) ^ 2 =
      5 * s ^ 8 - 2 * w * s ^ 7 + (w ^ 2 / 5) * s ^ 6 := by
    calc
      (r5 * s ^ 4 - (s ^ 3 / r5) * w) ^ 2
          = (r5 * s ^ 4) ^ 2 - 2 * (r5 * s ^ 4) * ((s ^ 3 / r5) * w) +
              ((s ^ 3 / r5) * w) ^ 2 := by ring
      _ = 5 * s ^ 8 - 2 * w * s ^ 7 + (w ^ 2 / 5) * s ^ 6 := by rw [hd1, hd2, hd3]
  rw [hd]
  ring

/-- Section 7 geometric distance expansion for the top/bottom points `x_i, y_j` and the
reflected points `y'_j` in `Q_- = Q_+ ∩ {y · e₁ > -R}`:
with `b = R^{3/4}`, `u_i = 1_{i ≠ 0}`, `v_j = 1_{j ≠ n - 1}`,
`|x_i - y_j| - (R - b (u_i + v_j) + (1/2) c₁² (i - j - 1/4)²) → 0` as `R → ∞`,
and `|x_i - y'_j| = √5 R - (b / √5) (u_i + v_j) + O(√R)`. -/
theorem wall_distance_expansions {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    {c₁ : ℝ} (hc₁ : 0 < c₁) (i j : Fin n) :
    let e₁ : Euc k := EuclideanSpace.single ⟨0, by omega⟩ 1
    let e₂ : Euc k := EuclideanSpace.single ⟨1, by omega⟩ 1
    let u : ℝ := if i.1 = 0 then 0 else 1
    let v : ℝ := if j.1 + 1 = n then 0 else 1
    let x (R : ℝ) : Euc k :=
      (c₁ * ((i.1 : ℝ) + 1 - 1 / 4) * Real.sqrt R) • e₁ + (R - R ^ (3 / 4 : ℝ) * u) • e₂
    let y (R : ℝ) : Euc k :=
      (c₁ * ((j.1 : ℝ) + 1) * Real.sqrt R) • e₁ + (R ^ (3 / 4 : ℝ) * v) • e₂
    let yRefl (R : ℝ) : Euc k :=
      (-2 * R - c₁ * ((j.1 : ℝ) + 1) * Real.sqrt R) • e₁ + (R ^ (3 / 4 : ℝ) * v) • e₂
    Tendsto
      (fun R : ℝ =>
        ‖x R - y R‖ -
          (R - R ^ (3 / 4 : ℝ) * (u + v) +
            (1 / 2) * c₁ ^ 2 * (((i.1 : ℝ) - (j.1 : ℝ) - 1 / 4) ^ 2)))
      atTop (𝓝 0) ∧
    ∃ C > 0, ∀ᶠ (R : ℝ) in atTop,
      |‖x R - yRefl R‖ - (Real.sqrt 5 * R - (R ^ (3 / 4 : ℝ) / Real.sqrt 5) * (u + v))| ≤
        C * Real.sqrt R := by
  have _ := hn
  have _ := hc₁
  intro e₁ e₂ u v x y yRefl
  have hu0 : 0 ≤ u := by dsimp only [u]; split_ifs <;> norm_num
  have hu1 : u ≤ 1 := by dsimp only [u]; split_ifs <;> norm_num
  have hv0 : 0 ≤ v := by dsimp only [v]; split_ifs <;> norm_num
  have hv1 : v ≤ 1 := by dsimp only [v]; split_ifs <;> norm_num
  set w : ℝ := u + v
  have hw0 : 0 ≤ w := by linarith
  have hw2 : w ≤ 2 := by linarith
  constructor
  · -- Part 1: asymptotic expansion of `‖x R - y R‖`
    set δ : ℝ := c₁ * ((i.1 : ℝ) - (j.1 : ℝ) - 1 / 4)
    set K : ℝ := (3 * δ ^ 2 / 4) * (4 + 3 * δ ^ 2 / 2)
    have hbound : ∀ᶠ (R : ℝ) in atTop,
        |‖x R - y R‖ -
          (R - R ^ (3 / 4 : ℝ) * w +
            (1 / 2) * c₁ ^ 2 * (((i.1 : ℝ) - (j.1 : ℝ) - 1 / 4) ^ 2))| ≤
          K * R ^ (-1 / 4 : ℝ) := by
      filter_upwards [eventually_ge_atTop (81 : ℝ)] with R hR81
      have hR : 0 < R := by linarith
      obtain ⟨hs_pos, hs2, hs3, hs4⟩ := rpow_quarter_pows hR
      set s : ℝ := R ^ (1 / 4 : ℝ)
      have hs3_ge : (3 : ℝ) ≤ s := by
        have h81 : (3 : ℝ) = (81 : ℝ) ^ (1 / 4 : ℝ) := by
          have : (81 : ℝ) = (3 : ℝ) ^ (4 : ℕ) := by norm_num
          rw [this, ← Real.rpow_natCast 3 4, ← Real.rpow_mul (by norm_num)]
          norm_num
        rw [h81]
        exact Real.rpow_le_rpow (by norm_num) hR81 (by norm_num)
      have hxy : x R - y R = (δ * s ^ 2) • e₁ + (s ^ 4 - s ^ 3 * w) • e₂ := by
        dsimp only [x, y, δ, w]
        rw [← hs2, ← hs3, ← hs4]
        ext m
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      have hnorm : ‖x R - y R‖ = Real.sqrt ((δ * s ^ 2) ^ 2 + (s ^ 4 - s ^ 3 * w) ^ 2) := by
        rw [hxy]
        exact norm_smul_single0_add_smul_single1 hk _ _
      set A : ℝ := s ^ 4 - s ^ 3 * w
      set B : ℝ := δ * s ^ 2
      set S : ℝ := Real.sqrt (B ^ 2 + A ^ 2)
      have hA_ge : s ^ 4 / 3 ≤ A := by
        have h1 : w ≤ (2 / 3 : ℝ) * s := by linarith
        have h2 : s ^ 3 * w ≤ s ^ 3 * ((2 / 3 : ℝ) * s) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        dsimp only [A]
        linarith [show s ^ 3 * ((2 / 3 : ℝ) * s) = (2 / 3 : ℝ) * s ^ 4 by ring]
      have hA_pos : 0 < A := by
        have : 0 < s ^ 4 / 3 := by positivity
        linarith
      have hS_ge_A : A ≤ S := by
        calc
          A = Real.sqrt (A ^ 2) := (Real.sqrt_sq hA_pos.le).symm
          _ ≤ S := Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg B))
      have hSA_ge : (2 / 3 : ℝ) * s ^ 4 ≤ S + A := by linarith
      have hSA_pos : 0 < S + A := by linarith
      have hS_sub_A : S - A = B ^ 2 / (S + A) := by
        rw [eq_div_iff hSA_pos.ne']
        have hS2 : S ^ 2 = B ^ 2 + A ^ 2 :=
          Real.sq_sqrt (by positivity)
        linarith [show (S - A) * (S + A) = S ^ 2 - A ^ 2 by ring]
      have hδ2 : (1 / 2) * c₁ ^ 2 * (((i.1 : ℝ) - (j.1 : ℝ) - 1 / 4) ^ 2) = δ ^ 2 / 2 := by
        dsimp only [δ]; ring
      have hB2 : B ^ 2 = δ ^ 2 * s ^ 4 := by dsimp only [B]; ring
      have hdiff :
          ‖x R - y R‖ -
            (R - R ^ (3 / 4 : ℝ) * w +
              (1 / 2) * c₁ ^ 2 * (((i.1 : ℝ) - (j.1 : ℝ) - 1 / 4) ^ 2)) =
          (δ ^ 2 / 2) * ((2 * w * s ^ 3 - (S - A)) / (S + A)) := by
        rw [hnorm, ← hs3, ← hs4, hδ2]
        change S - (A + δ ^ 2 / 2) = (δ ^ 2 / 2) * ((2 * w * s ^ 3 - (S - A)) / (S + A))
        have hSA_mul : (S - A) * (S + A) = δ ^ 2 * s ^ 4 := by
          rw [hS_sub_A, div_mul_cancel₀ _ hSA_pos.ne', hB2]
        have hs4_A : s ^ 4 = A + w * s ^ 3 := by dsimp only [A]; ring
        calc
          S - (A + δ ^ 2 / 2) = (S - A) - δ ^ 2 / 2 := by ring
          _ = ((S - A) * (S + A) - (δ ^ 2 / 2) * (S + A)) / (S + A) := by
                field_simp [hSA_pos.ne']
          _ = (δ ^ 2 * s ^ 4 - (δ ^ 2 / 2) * (S + A)) / (S + A) := by rw [hSA_mul]
          _ = (δ ^ 2 / 2) * ((2 * w * s ^ 3 - (S - A)) / (S + A)) := by
                rw [hs4_A]
                field_simp [hSA_pos.ne']
                ring
      have hSA_sub_bound : 0 ≤ S - A ∧ S - A ≤ (3 / 2 : ℝ) * δ ^ 2 := by
        refine ⟨by linarith, ?_⟩
        rw [hS_sub_A, hB2, div_le_iff₀ hSA_pos]
        calc
          δ ^ 2 * s ^ 4 = (3 / 2 : ℝ) * δ ^ 2 * ((2 / 3 : ℝ) * s ^ 4) := by ring
          _ ≤ (3 / 2 : ℝ) * δ ^ 2 * (S + A) :=
            mul_le_mul_of_nonneg_left hSA_ge (by positivity)
      have hnum_abs : |2 * w * s ^ 3 - (S - A)| ≤ (4 + 3 * δ ^ 2 / 2) * s ^ 3 := by
        have hs3_one : (1 : ℝ) ≤ s ^ 3 := one_le_pow₀ (by linarith : (1 : ℝ) ≤ s)
        have h1 : |2 * w * s ^ 3 - (S - A)| ≤ |2 * w * s ^ 3| + |S - A| := abs_sub _ _
        have h2 : |2 * w * s ^ 3| ≤ 4 * s ^ 3 := by
          rw [abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_right (by linarith : 2 * w ≤ 4) (by positivity)
        have h3 : |S - A| ≤ (3 * δ ^ 2 / 2) * s ^ 3 := by
          rw [abs_of_nonneg hSA_sub_bound.1]
          calc
            S - A ≤ (3 * δ ^ 2 / 2) * 1 := by linarith [hSA_sub_bound.2]
            _ ≤ (3 * δ ^ 2 / 2) * s ^ 3 :=
              mul_le_mul_of_nonneg_left hs3_one (by positivity)
        linarith
      rw [hdiff, abs_mul, abs_of_nonneg (by positivity : 0 ≤ δ ^ 2 / 2),
        abs_div, abs_of_pos hSA_pos]
      have hquot :
          |2 * w * s ^ 3 - (S - A)| / (S + A) ≤
            ((4 + 3 * δ ^ 2 / 2) * s ^ 3) / ((2 / 3 : ℝ) * s ^ 4) := by
        have hden : 0 < (2 / 3 : ℝ) * s ^ 4 := by positivity
        exact div_le_div₀ (by positivity) hnum_abs hden hSA_ge
      have hsimp :
          (δ ^ 2 / 2) * (((4 + 3 * δ ^ 2 / 2) * s ^ 3) / ((2 / 3 : ℝ) * s ^ 4)) =
            K * s⁻¹ := by
        dsimp only [K]
        field_simp [hs_pos.ne']
        ring
      have hsinv : s⁻¹ = R ^ (-1 / 4 : ℝ) := by
        dsimp only [s]
        rw [← Real.rpow_neg hR.le]
        norm_num
      calc
        (δ ^ 2 / 2) * (|2 * w * s ^ 3 - (S - A)| / (S + A))
            ≤ (δ ^ 2 / 2) * (((4 + 3 * δ ^ 2 / 2) * s ^ 3) / ((2 / 3 : ℝ) * s ^ 4)) :=
          mul_le_mul_of_nonneg_left hquot (by positivity)
        _ = K * R ^ (-1 / 4 : ℝ) := by rw [hsimp, hsinv]
    have htend : Tendsto (fun R : ℝ => K * R ^ (-1 / 4 : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun R : ℝ => K * R ^ (-(1 / 4 : ℝ))) atTop (𝓝 (K * 0)) :=
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).const_mul K
      simpa [neg_div] using h1
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend
      (Eventually.of_forall fun _ => norm_nonneg _) ?_
    simpa only [Real.norm_eq_abs] using hbound
  · -- Part 2: reflected distance `‖x R - yRefl R‖`
    set γ₁ : ℝ := c₁ * ((i.1 : ℝ) + (j.1 : ℝ) + 7 / 4)
    set C : ℝ := |4 * γ₁ + (4 / 5 : ℝ) * w ^ 2| + γ₁ ^ 2 + 1
    refine ⟨C, by positivity, ?_⟩
    filter_upwards [eventually_ge_atTop (81 : ℝ)] with R hR81
    have hR : 0 < R := by linarith
    obtain ⟨hs_pos, hs2, hs3, hs4⟩ := rpow_quarter_pows hR
    set s : ℝ := R ^ (1 / 4 : ℝ)
    have hs3_ge : (3 : ℝ) ≤ s := by
      have h81 : (3 : ℝ) = (81 : ℝ) ^ (1 / 4 : ℝ) := by
        have : (81 : ℝ) = (3 : ℝ) ^ (4 : ℕ) := by norm_num
        rw [this, ← Real.rpow_natCast 3 4, ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [h81]
      exact Real.rpow_le_rpow (by norm_num) hR81 (by norm_num)
    have hxyR : x R - yRefl R = (2 * s ^ 4 + γ₁ * s ^ 2) • e₁ + (s ^ 4 - s ^ 3 * w) • e₂ := by
      dsimp only [x, yRefl, γ₁, w]
      rw [← hs2, ← hs3, ← hs4]
      ext m
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hnorm : ‖x R - yRefl R‖ =
        Real.sqrt ((2 * s ^ 4 + γ₁ * s ^ 2) ^ 2 + (s ^ 4 - s ^ 3 * w) ^ 2) := by
      rw [hxyR]
      exact norm_smul_single0_add_smul_single1 hk _ _
    set A₁ : ℝ := 2 * s ^ 4 + γ₁ * s ^ 2
    set A₂ : ℝ := s ^ 4 - s ^ 3 * w
    set S : ℝ := Real.sqrt (A₁ ^ 2 + A₂ ^ 2)
    set D : ℝ := Real.sqrt 5 * s ^ 4 - (s ^ 3 / Real.sqrt 5) * w
    have hsqrt5_ge : (2 : ℝ) ≤ Real.sqrt 5 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hsqrt5_pos : 0 < Real.sqrt 5 := by linarith
    have hD_ge : s ^ 4 ≤ D := by
      have hw_div : w / Real.sqrt 5 ≤ 1 := by
        rw [div_le_one hsqrt5_pos]
        linarith
      have h1 : (s ^ 3 / Real.sqrt 5) * w = s ^ 3 * (w / Real.sqrt 5) := by ring
      have h2 : s ^ 3 * (w / Real.sqrt 5) ≤ s ^ 3 * 1 :=
        mul_le_mul_of_nonneg_left hw_div (by positivity)
      have h3 : 2 * s ^ 4 ≤ Real.sqrt 5 * s ^ 4 :=
        mul_le_mul_of_nonneg_right hsqrt5_ge (by positivity)
      have h4 : s ^ 3 ≤ s ^ 4 :=
        pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ s) (by omega : 3 ≤ 4)
      dsimp only [D]
      linarith
    have hSD_ge : s ^ 4 ≤ S + D := by
      have hS0 : 0 ≤ S := Real.sqrt_nonneg _
      linarith
    have hSD_pos : 0 < S + D := by
      have : 0 < s ^ 4 := by positivity
      linarith
    have hS_sub_D : S - D = ((A₁ ^ 2 + A₂ ^ 2) - D ^ 2) / (S + D) := by
      rw [eq_div_iff hSD_pos.ne']
      have hS2 : S ^ 2 = A₁ ^ 2 + A₂ ^ 2 := Real.sq_sqrt (by positivity)
      linarith [show (S - D) * (S + D) = S ^ 2 - D ^ 2 by ring]
    have hsq_diff :
        (A₁ ^ 2 + A₂ ^ 2) - D ^ 2 =
          (4 * γ₁ + (4 / 5 : ℝ) * w ^ 2) * s ^ 6 + γ₁ ^ 2 * s ^ 4 := by
      dsimp only [A₁, A₂, D]
      exact refl_sq_diff_aux s γ₁ w (Real.sqrt 5) hsqrt5_pos.ne' (Real.sq_sqrt (by norm_num))
    have hs4_le_s6 : s ^ 4 ≤ s ^ 6 :=
      pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ s) (by omega : 4 ≤ 6)
    have hnum_le : |(A₁ ^ 2 + A₂ ^ 2) - D ^ 2| ≤ C * s ^ 6 := by
      rw [hsq_diff]
      have h1 :
          |(4 * γ₁ + (4 / 5 : ℝ) * w ^ 2) * s ^ 6 + γ₁ ^ 2 * s ^ 4| ≤
            |(4 * γ₁ + (4 / 5 : ℝ) * w ^ 2) * s ^ 6| + |γ₁ ^ 2 * s ^ 4| :=
        abs_add_le _ _
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ s ^ 6),
        abs_of_nonneg (by positivity : 0 ≤ γ₁ ^ 2 * s ^ 4)] at h1
      have h2 : γ₁ ^ 2 * s ^ 4 ≤ γ₁ ^ 2 * s ^ 6 :=
        mul_le_mul_of_nonneg_left hs4_le_s6 (sq_nonneg γ₁)
      have hs6_pos : 0 < s ^ 6 := pow_pos hs_pos 6
      have h3 : (|4 * γ₁ + (4 / 5 : ℝ) * w ^ 2| + γ₁ ^ 2) * s ^ 6 ≤ C * s ^ 6 := by
        dsimp only [C]
        exact mul_le_mul_of_nonneg_right (by linarith) hs6_pos.le
      linarith
    have hD_eq : Real.sqrt 5 * R - (R ^ (3 / 4 : ℝ) / Real.sqrt 5) * w = D := by
      dsimp only [D]
      rw [← hs3, ← hs4]
    rw [hnorm, hD_eq]
    change |S - D| ≤ C * Real.sqrt R
    rw [hS_sub_D, abs_div, abs_of_pos hSD_pos, ← hs2]
    calc
      |(A₁ ^ 2 + A₂ ^ 2) - D ^ 2| / (S + D)
          ≤ (C * s ^ 6) / s ^ 4 :=
        div_le_div₀ (by positivity) hnum_le (by positivity) hSD_ge
      _ = C * s ^ 2 := by
        field_simp [hs_pos.ne']

/-! ### Section 2: Euler Sine Product & Laplace Density for `gFunc E 1` -/

private def lam (m : ℕ) : ℝ := Real.pi ^ 2 * ((m : ℝ) + 1) ^ 2

private lemma lam_pos (m : ℕ) : 0 < lam m := by
  dsimp only [lam]
  positivity

private lemma lam_zero : lam 0 = Real.pi ^ 2 := by
  simp [lam]

private lemma lam_lt_lam {m n : ℕ} (h : m < n) : lam m < lam n := by
  dsimp only [lam]
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hmn : (m : ℝ) + 1 < (n : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ h
  have hsq : ((m : ℝ) + 1) ^ 2 < ((n : ℝ) + 1) ^ 2 := by nlinarith
  exact mul_lt_mul_of_pos_left hsq (by positivity)

private lemma intervalIntegral_exp_mul (a t : ℝ) (ha : a ≠ 0) :
    ∫ u in (0 : ℝ)..t, Real.exp (a * u) = (Real.exp (a * t) - 1) / a := by
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun u : ℝ => Real.exp (a * u) / a) (Real.exp (a * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun u : ℝ => a * u) a x := by
      simpa using (hasDerivAt_id x).const_mul a
    have h2 : HasDerivAt (fun u : ℝ => Real.exp (a * u) / a) (Real.exp (a * x) * a / a) x :=
      h1.exp.div_const a
    rwa [mul_div_cancel_right₀ _ ha] at h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp [sub_div]

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (a b : ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ u in a..b, ∑ i ∈ s, f i u) = ∑ i ∈ s, ∫ u in a..b, f i u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hjs ih =>
    have hj : IntervalIntegrable (f j) volume a b := hf j (Finset.mem_insert_self j s)
    have hs_int : ∀ i ∈ s, IntervalIntegrable (f i) volume a b :=
      fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum_int : IntervalIntegrable (fun u => ∑ i ∈ s, f i u) volume a b := by
      clear hj hf hjs ih
      induction s using Finset.induction_on with
      | empty => simp
      | @insert k t hkt iht =>
        have hk := hs_int k (Finset.mem_insert_self k t)
        have ht := iht fun i hi => hs_int i (Finset.mem_insert_of_mem hi)
        simpa [Finset.sum_insert hkt] using hk.add ht
    simp_rw [Finset.sum_insert hjs]
    rw [intervalIntegral.integral_add hj hsum_int, ih hs_int]

private def eulerRho : ℕ → ℝ → ℝ
  | 0, t => lam 0 * Real.exp (-lam 0 * t)
  | N + 1, t =>
      lam (N + 1) * Real.exp (-lam (N + 1) * t) *
        ∫ u in (0 : ℝ)..t, Real.exp (lam (N + 1) * u) * eulerRho N u

private def eulerCoeff (N m : ℕ) : ℝ :=
  (-1 : ℝ) ^ m * 2 * ((N + 1).factorial : ℝ) ^ 2 /
    (((N - m).factorial : ℝ) * ((N + m + 2).factorial : ℝ))

private lemma eulerCoeff_step {N m : ℕ} (hm : m ≤ N) :
    eulerCoeff (N + 1) m =
      eulerCoeff N m * (lam (N + 1) / (lam (N + 1) - lam m)) := by
  dsimp only [eulerCoeff, lam]
  have hsub : N + 1 - m = (N - m) + 1 := Nat.succ_sub hm
  have hadd : N + 1 + m + 2 = (N + m + 2) + 1 := by omega
  rw [hsub, hadd, show N + 1 + 1 = (N + 1) + 1 from rfl,
    Nat.factorial_succ (N + 1), Nat.factorial_succ (N - m), Nat.factorial_succ (N + m + 2)]
  push_cast [Nat.cast_sub hm]
  have hpi : Real.pi ^ 2 ≠ 0 := by positivity
  have hf1 : ((N - m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf2 : ((N + m + 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hdiff1 : (N : ℝ) - (m : ℝ) + 1 ≠ 0 := by
    have : (m : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hm
    linarith
  have hdiff2 : (N : ℝ) + (m : ℝ) + 2 + 1 ≠ 0 := by positivity
  have hsq_ne : ((N : ℝ) + 1 + 1) ^ 2 - ((m : ℝ) + 1) ^ 2 ≠ 0 := by
    have hmR : (m : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hm
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    nlinarith
  field_simp [hpi, hf1, hf2, hdiff1, hdiff2, hsq_ne]
  ring

private lemma alternating_sum_choose_zero {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * (n.choose k : ℝ) = 0 := by
  have h := Int.alternating_sum_range_choose_of_ne (by omega : n ≠ 0)
  have hcast : ((∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ k * (n.choose k : ℤ) : ℤ) : ℝ) = 0 := by
    exact_mod_cast h
  simpa using hcast

private lemma alternating_sum_choose_mul_one {n : ℕ} (hn : 2 ≤ n) :
    ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * (n.choose k : ℝ) * (k : ℝ) = 0 := by
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, mul_zero, add_zero]
  have hrew : ∀ k ∈ Finset.range n,
      (-1 : ℝ) ^ (k + 1) * (n.choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
        -(n : ℝ) * ((-1 : ℝ) ^ k * ((n - 1).choose k : ℝ)) := by
    intro k _
    have h1 : (k + 1) * n.choose (k + 1) = n * (n - 1).choose k := by
      have hn1 : n = (n - 1) + 1 := by omega
      have hch := Nat.add_one_mul_choose_eq (n - 1) k
      rw [← hn1] at hch
      linarith
    have h1r : ((k + 1 : ℕ) : ℝ) * (n.choose (k + 1) : ℝ) =
        (n : ℝ) * ((n - 1).choose k : ℝ) := by exact_mod_cast h1
    calc
      (-1 : ℝ) ^ (k + 1) * (n.choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ)
          = (-1 : ℝ) ^ (k + 1) * (((k + 1 : ℕ) : ℝ) * (n.choose (k + 1) : ℝ)) := by ring
      _ = (-1 : ℝ) ^ (k + 1) * ((n : ℝ) * ((n - 1).choose k : ℝ)) := by rw [h1r]
      _ = -(n : ℝ) * ((-1 : ℝ) ^ k * ((n - 1).choose k : ℝ)) := by rw [pow_succ]; ring
  rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum]
  have hn1 : n = (n - 1) + 1 := by omega
  have hz : ∑ k ∈ Finset.range ((n - 1) + 1), (-1 : ℝ) ^ k * ((n - 1).choose k : ℝ) = 0 :=
    alternating_sum_choose_zero (by omega)
  rw [← hn1] at hz
  rw [hz, mul_zero]

private lemma alternating_sum_choose_mul_pair {n : ℕ} (hn : 3 ≤ n) :
    ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * (n.choose k : ℝ) * ((k : ℝ) * ((k : ℝ) - 1)) = 0 := by
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
  have hn_eq : n = (n - 1) + 1 := by omega
  conv_lhs => rw [hn_eq, Finset.sum_range_succ']
  simp only [ ← hn_eq, Nat.zero_add, Nat.cast_one, sub_self, mul_zero, add_zero]
  have hrew : ∀ k ∈ Finset.range (n - 1),
      (-1 : ℝ) ^ (k + 1 + 1) * (n.choose (k + 1 + 1) : ℝ) *
          (((k + 1 + 1 : ℕ) : ℝ) * (((k + 1 + 1 : ℕ) : ℝ) - 1)) =
        (n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((-1 : ℝ) ^ k * ((n - 2).choose k : ℝ)) := by
    intro k _
    have h1 : (k + 2) * n.choose (k + 2) = n * (n - 1).choose (k + 1) := by
      have hn1 : n = (n - 1) + 1 := by omega
      have hch := Nat.add_one_mul_choose_eq (n - 1) (k + 1)
      rw [← hn1] at hch
      linarith
    have h2 : (k + 1) * (n - 1).choose (k + 1) = (n - 1) * (n - 2).choose k := by
      have hn2 : n - 1 = (n - 2) + 1 := by omega
      have hch := Nat.add_one_mul_choose_eq (n - 2) k
      rw [← hn2] at hch
      linarith
    have h12 : (k + 2) * (k + 1) * n.choose (k + 2) = n * (n - 1) * (n - 2).choose k := by
      calc
        (k + 2) * (k + 1) * n.choose (k + 2)
            = (k + 1) * ((k + 2) * n.choose (k + 2)) := by ring
        _ = (k + 1) * (n * (n - 1).choose (k + 1)) := by rw [h1]
        _ = n * ((k + 1) * (n - 1).choose (k + 1)) := by ring
        _ = n * ((n - 1) * (n - 2).choose k) := by rw [h2]
        _ = n * (n - 1) * (n - 2).choose k := by ring
    have h12r : (((k + 1 + 1 : ℕ) : ℝ) * (((k + 1 + 1 : ℕ) : ℝ) - 1)) *
        (n.choose (k + 1 + 1) : ℝ) =
        (n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2).choose k : ℝ) := by
      have hcast : ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * (n.choose (k + 2) : ℝ) =
          (n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2).choose k : ℝ) := by exact_mod_cast h12
      push_cast at hcast ⊢
      linarith
    calc
      (-1 : ℝ) ^ (k + 1 + 1) * (n.choose (k + 1 + 1) : ℝ) *
          (((k + 1 + 1 : ℕ) : ℝ) * (((k + 1 + 1 : ℕ) : ℝ) - 1))
          = (-1 : ℝ) ^ (k + 2) *
              ((((k + 1 + 1 : ℕ) : ℝ) * (((k + 1 + 1 : ℕ) : ℝ) - 1)) *
                (n.choose (k + 1 + 1) : ℝ)) := by ring
      _ = (-1 : ℝ) ^ (k + 2) * ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2).choose k : ℝ)) := by
            rw [h12r]
      _ = (n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((-1 : ℝ) ^ k * ((n - 2).choose k : ℝ)) := by
            rw [pow_add]; norm_num; ring
  rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum]
  have hn2 : n - 1 = (n - 2) + 1 := by omega
  rw [hn2, alternating_sum_choose_zero (by omega), mul_zero]

private lemma eulerCoeff_sum_lam_eq_zero {M : ℕ} (hM : 1 ≤ M) :
    ∑ m ∈ Finset.range (M + 1), eulerCoeff M m * lam m = 0 := by
  set n : ℕ := 2 * M + 2
  have hn : 3 ≤ n := by omega
  -- Full alternating sum of `(M + 1 - k)^2` over `k = 0..n` vanishes:
  have hfull :
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ k * (n.choose k : ℝ) * (((M : ℝ) + 1 - (k : ℝ)) ^ 2) = 0 := by
    have hpoly : ∀ k : ℕ,
        (-1 : ℝ) ^ k * (n.choose k : ℝ) * (((M : ℝ) + 1 - (k : ℝ)) ^ 2) =
          ((M : ℝ) + 1) ^ 2 * ((-1 : ℝ) ^ k * (n.choose k : ℝ)) +
          (1 - 2 * ((M : ℝ) + 1)) * ((-1 : ℝ) ^ k * (n.choose k : ℝ) * (k : ℝ)) +
          ((-1 : ℝ) ^ k * (n.choose k : ℝ) * ((k : ℝ) * ((k : ℝ) - 1))) := by
      intro k; ring
    simp_rw [hpoly, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [alternating_sum_choose_zero (by omega), alternating_sum_choose_mul_one (by omega),
      alternating_sum_choose_mul_pair hn]
    ring
  -- Split `range (2 * M + 3)` into `0..M`, `M + 1`, and `M + 2 .. 2 * M + 2`:
  have hhalf :
      ∑ k ∈ Finset.range (M + 1),
        (-1 : ℝ) ^ k * (n.choose k : ℝ) * (((M : ℝ) + 1 - (k : ℝ)) ^ 2) = 0 := by
    have hlen : n + 1 = (M + 1) + 1 + (M + 1) := by omega
    rw [hlen, Finset.sum_range_add, Finset.sum_range_succ] at hfull
    have hmid : (((M : ℝ) + 1 - ((M + 1 : ℕ) : ℝ)) ^ 2) = 0 := by push_cast; ring
    rw [hmid, mul_zero, add_zero] at hfull
    have hrefl :
        ∑ x ∈ Finset.range (M + 1),
          (-1 : ℝ) ^ (M + 1 + 1 + x) * (n.choose (M + 1 + 1 + x) : ℝ) *
            (((M : ℝ) + 1 - ((M + 1 + 1 + x : ℕ) : ℝ)) ^ 2) =
        ∑ k ∈ Finset.range (M + 1),
          (-1 : ℝ) ^ k * (n.choose k : ℝ) * (((M : ℝ) + 1 - (k : ℝ)) ^ 2) := by
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkM : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hidx : M + 1 + 1 + (M + 1 - 1 - k) = n - k := by omega
      rw [hidx, Nat.choose_symm (by omega : k ≤ n)]
      have hsign : (-1 : ℝ) ^ (n - k) = (-1 : ℝ) ^ k := by
        have hnk : n - k + k = 2 * (M + 1) := by omega
        have h1 : (-1 : ℝ) ^ (n - k) * (-1 : ℝ) ^ k = 1 := by
          rw [← pow_add, hnk, pow_mul]; norm_num
        have h2 : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        calc
          (-1 : ℝ) ^ (n - k) = (-1 : ℝ) ^ (n - k) * ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) := by
            rw [h2, mul_one]
          _ = ((-1 : ℝ) ^ (n - k) * (-1 : ℝ) ^ k) * (-1 : ℝ) ^ k := by ring
          _ = (-1 : ℝ) ^ k := by rw [h1, one_mul]
      have hsq : (((M : ℝ) + 1 - ((n - k : ℕ) : ℝ)) ^ 2) = (((M : ℝ) + 1 - (k : ℝ)) ^ 2) := by
        rw [Nat.cast_sub (by omega : k ≤ n)]
        dsimp only [n]
        push_cast
        ring
      rw [hsign, hsq]
    rw [hrefl] at hfull
    linarith
  -- Relate `eulerCoeff M m * lam m` to the reflected binomial sum:
  have hterm : ∀ m ∈ Finset.range (M + 1),
      eulerCoeff M m * lam m =
        (2 * Real.pi ^ 2 * ((M + 1).factorial : ℝ) ^ 2 / (n.factorial : ℝ)) *
          ((-1 : ℝ) ^ m * (n.choose (M - m) : ℝ) * (((m : ℝ) + 1) ^ 2)) := by
    intro m hm
    have hmM : m ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hch_nat : n.choose (M - m) * (M - m).factorial * (M + m + 2).factorial = n.factorial := by
      have hsub : n - (M - m) = M + m + 2 := by omega
      have h := Nat.choose_mul_factorial_mul_factorial (by omega : M - m ≤ n)
      rwa [hsub] at h
    have hch : (n.choose (M - m) : ℝ) * ((M - m).factorial : ℝ) * ((M + m + 2).factorial : ℝ) =
        (n.factorial : ℝ) := by exact_mod_cast hch_nat
    dsimp only [eulerCoeff, lam]
    have hf1 : ((M - m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf2 : ((M + m + 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hf1, hf2, hfn]
    rw [← hch]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hrefl2 :
      ∑ m ∈ Finset.range (M + 1),
        (-1 : ℝ) ^ m * (n.choose (M - m) : ℝ) * (((m : ℝ) + 1) ^ 2) =
      (-1 : ℝ) ^ M *
        ∑ k ∈ Finset.range (M + 1),
          (-1 : ℝ) ^ k * (n.choose k : ℝ) * (((M : ℝ) + 1 - (k : ℝ)) ^ 2) := by
    rw [← Finset.sum_range_reflect (fun m =>
      (-1 : ℝ) ^ m * (n.choose (M - m) : ℝ) * (((m : ℝ) + 1) ^ 2))]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkM : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hmk0 : M + 1 - 1 - k = M - k := by omega
    rw [hmk0]
    have hsub : M - (M - k) = k := Nat.sub_sub_self hkM
    have hsign : (-1 : ℝ) ^ (M - k) = (-1 : ℝ) ^ M * (-1 : ℝ) ^ k := by
      have hmk : (M - k) + k = M := Nat.sub_add_cancel hkM
      have h1 : (-1 : ℝ) ^ (M - k) * (-1 : ℝ) ^ k = (-1 : ℝ) ^ M := by
        rw [← pow_add, hmk]
      have h2 : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      calc
        (-1 : ℝ) ^ (M - k) = ((-1 : ℝ) ^ (M - k) * (-1 : ℝ) ^ k) * (-1 : ℝ) ^ k := by
          rw [mul_assoc, h2, mul_one]
        _ = (-1 : ℝ) ^ M * (-1 : ℝ) ^ k := by rw [h1]
    rw [hsub, hsign, Nat.cast_sub hkM]
    ring
  rw [hrefl2, hhalf, mul_zero, mul_zero]

private lemma eulerRho_eq_sum (N : ℕ) (t : ℝ) :
    eulerRho N t = ∑ m ∈ Finset.range (N + 1), eulerCoeff N m * lam m * Real.exp (-lam m * t) := by
  induction N generalizing t with
  | zero =>
    simp only [eulerRho, Finset.range_one, Finset.sum_singleton, eulerCoeff, pow_zero,
      Nat.sub_zero, Nat.zero_add]
    norm_num [Nat.factorial]
  | succ N ih =>
    have hform : ∀ x : ℝ,
        eulerRho (N + 1) x =
          (∑ m ∈ Finset.range (N + 1),
            eulerCoeff (N + 1) m * lam m * Real.exp (-lam m * x)) +
          (-∑ m ∈ Finset.range (N + 1), eulerCoeff (N + 1) m * lam m) *
            Real.exp (-lam (N + 1) * x) := by
      intro x
      dsimp only [eulerRho]
      have hfun : (fun u : ℝ => Real.exp (lam (N + 1) * u) * eulerRho N u) =
          fun u : ℝ => ∑ m ∈ Finset.range (N + 1),
            (eulerCoeff N m * lam m) * Real.exp ((lam (N + 1) - lam m) * u) := by
        ext u
        rw [ih u, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        have hexp : Real.exp (lam (N + 1) * u) * Real.exp (-lam m * u) =
            Real.exp ((lam (N + 1) - lam m) * u) := by
          rw [← Real.exp_add]; congr 1; ring
        calc
          Real.exp (lam (N + 1) * u) * (eulerCoeff N m * lam m * Real.exp (-lam m * u))
              = (eulerCoeff N m * lam m) * (Real.exp (lam (N + 1) * u) * Real.exp (-lam m * u)) := by
                ring
          _ = (eulerCoeff N m * lam m) * Real.exp ((lam (N + 1) - lam m) * u) := by rw [hexp]
      rw [hfun, intervalIntegral_finset_sum]
      · rw [Finset.mul_sum]
        have hterm : ∀ m ∈ Finset.range (N + 1),
            lam (N + 1) * Real.exp (-lam (N + 1) * x) *
              (∫ u in (0 : ℝ)..x,
                (eulerCoeff N m * lam m) * Real.exp ((lam (N + 1) - lam m) * u)) =
            eulerCoeff (N + 1) m * lam m * Real.exp (-lam m * x) -
              eulerCoeff (N + 1) m * lam m * Real.exp (-lam (N + 1) * x) := by
          intro m hm
          have hmN : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
          have hne : lam (N + 1) - lam m ≠ 0 :=
            sub_ne_zero.mpr (lam_lt_lam (Nat.lt_succ_of_le hmN)).ne'
          rw [intervalIntegral.integral_const_mul, intervalIntegral_exp_mul _ _ hne]
          have hexp1 : Real.exp (-lam (N + 1) * x) * Real.exp ((lam (N + 1) - lam m) * x) =
              Real.exp (-lam m * x) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [eulerCoeff_step hmN]
          calc
            lam (N + 1) * Real.exp (-lam (N + 1) * x) *
                (eulerCoeff N m * lam m *
                  ((Real.exp ((lam (N + 1) - lam m) * x) - 1) / (lam (N + 1) - lam m)))
                = (eulerCoeff N m * (lam (N + 1) / (lam (N + 1) - lam m))) * lam m *
                    (Real.exp (-lam (N + 1) * x) * Real.exp ((lam (N + 1) - lam m) * x) -
                      Real.exp (-lam (N + 1) * x)) := by
                  field_simp [hne]
            _ = (eulerCoeff N m * (lam (N + 1) / (lam (N + 1) - lam m))) * lam m *
                  Real.exp (-lam m * x) -
                (eulerCoeff N m * (lam (N + 1) / (lam (N + 1) - lam m))) * lam m *
                  Real.exp (-lam (N + 1) * x) := by
                  rw [hexp1]; ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]
        ring
      · intro m _
        exact Continuous.intervalIntegrable (by fun_prop) _ _
    rw [hform t]
    conv_rhs => rw [Finset.sum_range_succ]
    have hzero := eulerCoeff_sum_lam_eq_zero (by omega : 1 ≤ N + 1)
    rw [Finset.sum_range_succ] at hzero
    have hlast : -∑ m ∈ Finset.range (N + 1), eulerCoeff (N + 1) m * lam m =
        eulerCoeff (N + 1) (N + 1) * lam (N + 1) := by linarith
    rw [hlast]

@[fun_prop]
private lemma eulerRho_continuous (N : ℕ) : Continuous (eulerRho N) := by
  have h : eulerRho N = fun t =>
      ∑ m ∈ Finset.range (N + 1), eulerCoeff N m * lam m * Real.exp (-lam m * t) :=
    funext (eulerRho_eq_sum N)
  rw [h]
  fun_prop

private lemma eulerRho_nonneg_and_upper (N : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ eulerRho N t ∧
      eulerRho N t ≤ (2 * ((N : ℝ) + 1) / ((N : ℝ) + 2)) * lam 0 * Real.exp (-lam 0 * t) := by
  induction N generalizing t with
  | zero =>
    dsimp only [eulerRho]
    refine ⟨mul_nonneg (lam_pos 0).le (Real.exp_pos _).le, ?_⟩
    simp only [Nat.cast_zero]
    have h1 : (2 * ((0 : ℝ) + 1) / ((0 : ℝ) + 2)) = 1 := by norm_num
    rw [h1, one_mul]
  | succ N ih =>
    dsimp only [eulerRho]
    have hnonneg : 0 ≤ ∫ u in (0 : ℝ)..t, Real.exp (lam (N + 1) * u) * eulerRho N u :=
      intervalIntegral.integral_nonneg ht fun u hu =>
        mul_nonneg (Real.exp_pos _).le (ih hu.1).1
    refine ⟨mul_nonneg (mul_nonneg (lam_pos _).le (Real.exp_pos _).le) hnonneg, ?_⟩
    set C_N : ℝ := 2 * ((N : ℝ) + 1) / ((N : ℝ) + 2)
    have hint_le :
        ∫ u in (0 : ℝ)..t, Real.exp (lam (N + 1) * u) * eulerRho N u ≤
          ∫ u in (0 : ℝ)..t, C_N * lam 0 * Real.exp ((lam (N + 1) - lam 0) * u) := by
      refine intervalIntegral.integral_mono_on ht
        ((Continuous.intervalIntegrable (by fun_prop) _ _))
        (Continuous.intervalIntegrable (by fun_prop) _ _) fun u hu => ?_
      have h1 := (ih hu.1).2
      calc
        Real.exp (lam (N + 1) * u) * eulerRho N u
            ≤ Real.exp (lam (N + 1) * u) * (C_N * lam 0 * Real.exp (-lam 0 * u)) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = C_N * lam 0 * (Real.exp (lam (N + 1) * u) * Real.exp (-lam 0 * u)) := by ring
        _ = C_N * lam 0 * Real.exp ((lam (N + 1) - lam 0) * u) := by
          rw [← Real.exp_add]; congr 2; ring
    have hne : lam (N + 1) - lam 0 ≠ 0 :=
      sub_ne_zero.mpr (lam_lt_lam (Nat.succ_pos N)).ne'
    have hpos_diff : 0 < lam (N + 1) - lam 0 :=
      sub_pos.mpr (lam_lt_lam (Nat.succ_pos N))
    rw [intervalIntegral.integral_const_mul, intervalIntegral_exp_mul _ _ hne] at hint_le
    have hmul := mul_le_mul_of_nonneg_left hint_le
      (mul_nonneg (lam_pos (N + 1)).le (Real.exp_pos (-lam (N + 1) * t)).le)
    have hexp_prod :
        Real.exp (-lam (N + 1) * t) * ((Real.exp ((lam (N + 1) - lam 0) * t) - 1) /
          (lam (N + 1) - lam 0)) ≤
        Real.exp (-lam 0 * t) / (lam (N + 1) - lam 0) := by
      have h1 : Real.exp (-lam (N + 1) * t) * (Real.exp ((lam (N + 1) - lam 0) * t) - 1) =
          Real.exp (-lam 0 * t) - Real.exp (-lam (N + 1) * t) := by
        rw [mul_sub, mul_one, ← Real.exp_add]
        congr 2; ring
      rw [← mul_div_assoc, h1]
      exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-lam (N + 1) * t)]) hpos_diff.le
    have hC_step :
        C_N * (lam (N + 1) / (lam (N + 1) - lam 0)) =
          2 * (((N + 1 : ℕ) : ℝ) + 1) / (((N + 1 : ℕ) : ℝ) + 2) := by
      dsimp only [C_N, lam]
      push_cast
      have hpi : Real.pi ^ 2 ≠ 0 := by positivity
      have hd1 : (N : ℝ) + 2 ≠ 0 := by positivity
      have hd2 : (N : ℝ) + 1 + 2 ≠ 0 := by positivity
      have hd3 : ((N : ℝ) + 1 + 1) ^ 2 - (0 + 1 : ℝ) ^ 2 ≠ 0 := by
        have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
        nlinarith
      field_simp [hpi, hd1, hd2, hd3]
      ring
    calc
      lam (N + 1) * Real.exp (-lam (N + 1) * t) *
          (∫ u in (0 : ℝ)..t, Real.exp (lam (N + 1) * u) * eulerRho N u)
          ≤ lam (N + 1) * Real.exp (-lam (N + 1) * t) *
              (C_N * lam 0 * ((Real.exp ((lam (N + 1) - lam 0) * t) - 1) /
                (lam (N + 1) - lam 0))) := hmul
      _ = C_N * lam (N + 1) * lam 0 *
            (Real.exp (-lam (N + 1) * t) *
              ((Real.exp ((lam (N + 1) - lam 0) * t) - 1) / (lam (N + 1) - lam 0))) := by ring
      _ ≤ C_N * lam (N + 1) * lam 0 * (Real.exp (-lam 0 * t) / (lam (N + 1) - lam 0)) := by
            refine mul_le_mul_of_nonneg_left hexp_prod ?_
            have : 0 ≤ C_N := by dsimp only [C_N]; positivity
            exact mul_nonneg (mul_nonneg this (lam_pos _).le) (lam_pos _).le
      _ = (C_N * (lam (N + 1) / (lam (N + 1) - lam 0))) * lam 0 * Real.exp (-lam 0 * t) := by
            ring
      _ = (2 * (((N + 1 : ℕ) : ℝ) + 1) / (((N + 1 : ℕ) : ℝ) + 2)) * lam 0 *
            Real.exp (-lam 0 * t) := by rw [hC_step]

private lemma eulerRho_le_two_exp (N : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    eulerRho N t ≤ 2 * Real.pi ^ 2 * Real.exp (-Real.pi ^ 2 * t) := by
  have h := (eulerRho_nonneg_and_upper N ht).2
  rw [lam_zero] at h
  have hcoef : 2 * ((N : ℝ) + 1) / ((N : ℝ) + 2) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcoef (by positivity)) (Real.exp_pos _).le)

private def powConst (n : ℕ) : ℝ :=
  (∏ j ∈ Finset.range (n + 1), lam j) / (n.factorial : ℝ)

private lemma powConst_nonneg (n : ℕ) : 0 ≤ powConst n := by
  dsimp only [powConst]
  exact div_nonneg (Finset.prod_nonneg fun j _ => (lam_pos j).le) (Nat.cast_nonneg _)

private lemma eulerRho_diag_pow_le (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    eulerRho n t ≤ powConst n * t ^ n := by
  induction n generalizing t with
  | zero =>
    dsimp only [eulerRho, powConst]
    simp only [zero_add, Finset.range_one, Finset.prod_singleton, Nat.factorial_zero, Nat.cast_one,
      div_one, pow_zero, mul_one]
    have hexp : Real.exp (-lam 0 * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [lam_pos 0])
    exact mul_le_of_le_one_right (lam_pos 0).le hexp
  | succ n ih =>
    dsimp only [eulerRho]
    have hrewrite :
        Real.exp (-lam (n + 1) * t) *
          (∫ u in (0 : ℝ)..t, Real.exp (lam (n + 1) * u) * eulerRho n u) =
        ∫ u in (0 : ℝ)..t, Real.exp (-lam (n + 1) * (t - u)) * eulerRho n u := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ => ?_
      rw [← mul_assoc, ← Real.exp_add]
      congr 2; ring
    have hint :
        ∫ u in (0 : ℝ)..t, Real.exp (-lam (n + 1) * (t - u)) * eulerRho n u ≤
          ∫ u in (0 : ℝ)..t, powConst n * u ^ n := by
      refine intervalIntegral.integral_mono_on ht
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _) fun u hu => ?_
      have hexp1 : Real.exp (-lam (n + 1) * (t - u)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [lam_pos (n + 1), hu.2])
      calc
        Real.exp (-lam (n + 1) * (t - u)) * eulerRho n u
            ≤ 1 * eulerRho n u :=
          mul_le_mul_of_nonneg_right hexp1 (eulerRho_nonneg_and_upper n hu.1).1
        _ ≤ powConst n * u ^ n := by rw [one_mul]; exact ih hu.1
    rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero n),
      sub_zero] at hint
    calc
      lam (n + 1) * Real.exp (-lam (n + 1) * t) *
          (∫ u in (0 : ℝ)..t, Real.exp (lam (n + 1) * u) * eulerRho n u)
          = lam (n + 1) *
              (Real.exp (-lam (n + 1) * t) *
                (∫ u in (0 : ℝ)..t, Real.exp (lam (n + 1) * u) * eulerRho n u)) := by ring
      _ = lam (n + 1) *
            (∫ u in (0 : ℝ)..t, Real.exp (-lam (n + 1) * (t - u)) * eulerRho n u) := by
            rw [hrewrite]
      _ ≤ lam (n + 1) * (powConst n * (t ^ (n + 1) / ((n : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left hint (lam_pos _).le
      _ = powConst (n + 1) * t ^ (n + 1) := by
            dsimp only [powConst]
            conv_rhs => rw [Finset.prod_range_succ, Nat.factorial_succ]
            push_cast
            have hf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
            field_simp [hf, hn1]

private lemma eulerRho_pow_le (n : ℕ) :
    ∀ {N : ℕ}, n ≤ N → ∀ {t : ℝ}, 0 ≤ t → eulerRho N t ≤ powConst n * t ^ n := by
  intro N hN
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hN
  clear hN
  induction d with
  | zero =>
    intro t ht
    exact eulerRho_diag_pow_le n ht
  | succ d ih =>
    intro t ht
    change eulerRho ((n + d) + 1) t ≤ powConst n * t ^ n
    dsimp only [eulerRho]
    have hint :
        ∫ u in (0 : ℝ)..t, Real.exp (lam (n + d + 1) * u) * eulerRho (n + d) u ≤
          ∫ u in (0 : ℝ)..t, (powConst n * t ^ n) * Real.exp (lam (n + d + 1) * u) := by
      refine intervalIntegral.integral_mono_on ht
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _) fun u hu => ?_
      have h1 : eulerRho (n + d) u ≤ powConst n * u ^ n := ih hu.1
      have h2 : powConst n * u ^ n ≤ powConst n * t ^ n :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.1 hu.2 n) (powConst_nonneg n)
      calc
        Real.exp (lam (n + d + 1) * u) * eulerRho (n + d) u
            ≤ Real.exp (lam (n + d + 1) * u) * (powConst n * t ^ n) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (Real.exp_pos _).le
        _ = (powConst n * t ^ n) * Real.exp (lam (n + d + 1) * u) := mul_comm _ _
    have hne : lam (n + d + 1) ≠ 0 := (lam_pos _).ne'
    rw [intervalIntegral.integral_const_mul, intervalIntegral_exp_mul _ _ hne] at hint
    calc
      lam (n + d + 1) * Real.exp (-lam (n + d + 1) * t) *
          (∫ u in (0 : ℝ)..t, Real.exp (lam (n + d + 1) * u) * eulerRho (n + d) u)
          ≤ lam (n + d + 1) * Real.exp (-lam (n + d + 1) * t) *
              ((powConst n * t ^ n) *
                ((Real.exp (lam (n + d + 1) * t) - 1) / lam (n + d + 1))) :=
        mul_le_mul_of_nonneg_left hint (mul_nonneg (lam_pos _).le (Real.exp_pos _).le)
      _ = (powConst n * t ^ n) *
            (Real.exp (-lam (n + d + 1) * t) * (Real.exp (lam (n + d + 1) * t) - 1)) := by
        field_simp [hne]
      _ = (powConst n * t ^ n) * (1 - Real.exp (-lam (n + d + 1) * t)) := by
        congr 1
        rw [mul_sub, mul_one, ← Real.exp_add]
        have : -lam (n + d + 1) * t + lam (n + d + 1) * t = 0 := by ring
        rw [this, Real.exp_zero]
      _ ≤ powConst n * t ^ n := by
        have h1 : 1 - Real.exp (-lam (n + d + 1) * t) ≤ 1 := by
          linarith [Real.exp_pos (-lam (n + d + 1) * t)]
        exact mul_le_of_le_one_right (mul_nonneg (powConst_nonneg n) (pow_nonneg ht n)) h1

private lemma integrableOn_Ioi_exp_neg_mul {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => Real.exp (-a * t)) (Ioi 0) := by
  have hderiv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt (fun x : ℝ => -(Real.exp (-a * x) / a)) (Real.exp (-a * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => -a * x) (-a) t := by
      simpa using (hasDerivAt_id t).const_mul (-a)
    have h2 : HasDerivAt (fun x : ℝ => -(Real.exp (-a * x) / a))
        (-(Real.exp (-a * t) * (-a) / a)) t :=
      (h1.exp.div_const a).neg
    have hval : -(Real.exp (-a * t) * (-a) / a) = Real.exp (-a * t) := by
      field_simp [ha.ne']
    rwa [hval] at h2
  have htend : Tendsto (fun x : ℝ => -(Real.exp (-a * x) / a)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => a * x) atTop atTop :=
      Tendsto.const_mul_atTop ha tendsto_id
    have h2 : Tendsto (fun x : ℝ => Real.exp (-a * x)) atTop (𝓝 0) := by
      have := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h1)
      simpa [Function.comp_def, neg_mul] using this
    simpa using (h2.div_const a).neg
  exact integrableOn_Ioi_deriv_of_nonneg (by fun_prop)
    (fun t ht => hderiv t (le_of_lt ht)) (fun t _ => (Real.exp_pos _).le) htend

private lemma integral_Ioi_exp_neg_mul {a : ℝ} (ha : 0 < a) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-a * t) = a⁻¹ := by
  have hderiv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt (fun x : ℝ => -(Real.exp (-a * x) / a)) (Real.exp (-a * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => -a * x) (-a) t := by
      simpa using (hasDerivAt_id t).const_mul (-a)
    have h2 : HasDerivAt (fun x : ℝ => -(Real.exp (-a * x) / a))
        (-(Real.exp (-a * t) * (-a) / a)) t :=
      (h1.exp.div_const a).neg
    have hval : -(Real.exp (-a * t) * (-a) / a) = Real.exp (-a * t) := by
      field_simp [ha.ne']
    rwa [hval] at h2
  have htend : Tendsto (fun x : ℝ => -(Real.exp (-a * x) / a)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => a * x) atTop atTop :=
      Tendsto.const_mul_atTop ha tendsto_id
    have h2 : Tendsto (fun x : ℝ => Real.exp (-a * x)) atTop (𝓝 0) := by
      have := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h1)
      simpa [Function.comp_def, neg_mul] using this
    simpa using (h2.div_const a).neg
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (integrableOn_Ioi_exp_neg_mul ha) htend]
  simp [one_div]

private lemma integrableOn_exp_mul_eulerRho (N : ℕ) {s : ℝ} (hs : -lam 0 < s) :
    IntegrableOn (fun t : ℝ => Real.exp (-s * t) * eulerRho N t) (Ioi 0) := by
  have ha : 0 < s + Real.pi ^ 2 := by rw [← lam_zero]; linarith
  refine Integrable.mono' ((integrableOn_Ioi_exp_neg_mul ha).const_mul (2 * Real.pi ^ 2))
    ((Continuous.aestronglyMeasurable (by fun_prop))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 ≤ t := le_of_lt ht
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (eulerRho_nonneg_and_upper N ht0).1)]
  calc
    Real.exp (-s * t) * eulerRho N t
        ≤ Real.exp (-s * t) * (2 * Real.pi ^ 2 * Real.exp (-Real.pi ^ 2 * t)) :=
      mul_le_mul_of_nonneg_left (eulerRho_le_two_exp N ht0) (Real.exp_pos _).le
    _ = 2 * Real.pi ^ 2 * (Real.exp (-s * t) * Real.exp (-Real.pi ^ 2 * t)) := by ring
    _ = 2 * Real.pi ^ 2 * Real.exp (-(s + Real.pi ^ 2) * t) := by
      rw [← Real.exp_add]; congr 2; ring

private lemma inv_one_add_div_eq {s L : ℝ} (hL : L ≠ 0) :
    (1 + s / L)⁻¹ = L / (s + L) := by
  have h : 1 + s / L = (s + L) / L := by
    rw [one_add_div hL, add_comm]
  rw [h, inv_div]

private lemma eulerRho_laplace (N : ℕ) {s : ℝ} (hs : -lam 0 < s) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * eulerRho N t =
      ∏ m ∈ Finset.range (N + 1), (1 + s / lam m)⁻¹ := by
  induction N with
  | zero =>
    simp only [eulerRho, zero_add, Finset.range_one, Finset.prod_singleton]
    have hfun : (fun t : ℝ => Real.exp (-s * t) * (lam 0 * Real.exp (-lam 0 * t))) =
        fun t : ℝ => lam 0 * Real.exp (-(s + lam 0) * t) := by
      ext t
      calc
        Real.exp (-s * t) * (lam 0 * Real.exp (-lam 0 * t))
            = lam 0 * (Real.exp (-s * t) * Real.exp (-lam 0 * t)) := by ring
        _ = lam 0 * Real.exp (-(s + lam 0) * t) := by rw [← Real.exp_add]; congr 2; ring
    rw [hfun, integral_const_mul, integral_Ioi_exp_neg_mul (by linarith),
      inv_one_add_div_eq (lam_pos 0).ne', div_eq_mul_inv]
  | succ N ih =>
    have hsN : 0 < s + lam (N + 1) := by
      have := lam_lt_lam (Nat.succ_pos N)
      linarith
    set G : ℝ → ℝ := fun t => ∫ u in (0 : ℝ)..t, Real.exp (lam (N + 1) * u) * eulerRho N u
    have hG_eq : ∀ t : ℝ,
        G t = ∑ m ∈ Finset.range (N + 1),
          (eulerCoeff N m * lam m) *
            ((Real.exp ((lam (N + 1) - lam m) * t) - 1) / (lam (N + 1) - lam m)) := by
      intro t
      dsimp only [G]
      have hfun : (fun u : ℝ => Real.exp (lam (N + 1) * u) * eulerRho N u) =
          fun u : ℝ => ∑ m ∈ Finset.range (N + 1),
            (eulerCoeff N m * lam m) * Real.exp ((lam (N + 1) - lam m) * u) := by
        ext u
        rw [eulerRho_eq_sum N u, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        calc
          Real.exp (lam (N + 1) * u) * (eulerCoeff N m * lam m * Real.exp (-lam m * u))
              = (eulerCoeff N m * lam m) * (Real.exp (lam (N + 1) * u) * Real.exp (-lam m * u)) := by
                ring
          _ = (eulerCoeff N m * lam m) * Real.exp ((lam (N + 1) - lam m) * u) := by
                rw [← Real.exp_add]; congr 2; ring
      rw [hfun, intervalIntegral_finset_sum]
      · refine Finset.sum_congr rfl fun m hm => ?_
        have hmN : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        have hne : lam (N + 1) - lam m ≠ 0 :=
          sub_ne_zero.mpr (lam_lt_lam (Nat.lt_succ_of_le hmN)).ne'
        rw [intervalIntegral.integral_const_mul, intervalIntegral_exp_mul _ _ hne]
      · intro m _
        exact Continuous.intervalIntegrable (by fun_prop) _ _
    have hG_deriv : ∀ t : ℝ, HasDerivAt G (Real.exp (lam (N + 1) * t) * eulerRho N t) t := by
      intro t
      rw [show G = _ from funext hG_eq, eulerRho_eq_sum N t, Finset.mul_sum]
      refine HasDerivAt.fun_sum fun m hm => ?_
      have hmN : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hne : lam (N + 1) - lam m ≠ 0 :=
        sub_ne_zero.mpr (lam_lt_lam (Nat.lt_succ_of_le hmN)).ne'
      set a := lam (N + 1) - lam m
      have h1 : HasDerivAt (fun x : ℝ => a * x) a t := by
        simpa using (hasDerivAt_id t).const_mul a
      have h2 : HasDerivAt
          (fun x : ℝ => (eulerCoeff N m * lam m) * ((Real.exp (a * x) - 1) / a))
          ((eulerCoeff N m * lam m) * (Real.exp (a * t) * a / a)) t :=
        ((h1.exp.sub_const 1).div_const a).const_mul (eulerCoeff N m * lam m)
      have hval :
          (eulerCoeff N m * lam m) * (Real.exp (a * t) * a / a) =
            Real.exp (lam (N + 1) * t) * (eulerCoeff N m * lam m * Real.exp (-lam m * t)) := by
        rw [mul_div_cancel_right₀ _ hne]
        calc
          (eulerCoeff N m * lam m) * Real.exp (a * t)
              = (eulerCoeff N m * lam m) * (Real.exp (lam (N + 1) * t) * Real.exp (-lam m * t)) := by
                rw [← Real.exp_add]; congr 2; dsimp only [a]; ring
          _ = Real.exp (lam (N + 1) * t) * (eulerCoeff N m * lam m * Real.exp (-lam m * t)) := by
                ring
      rwa [hval] at h2
    set H : ℝ → ℝ := fun t =>
      -(lam (N + 1) / (s + lam (N + 1))) * Real.exp (-(s + lam (N + 1)) * t) * G t
    have hH0 : H 0 = 0 := by
      dsimp only [H, G]
      simp
    have hH_deriv : ∀ t ∈ Ici (0 : ℝ),
        HasDerivAt H
          (Real.exp (-s * t) * eulerRho (N + 1) t -
            (1 + s / lam (N + 1))⁻¹ * (Real.exp (-s * t) * eulerRho N t)) t := by
      intro t _
      have he1 : HasDerivAt (fun x : ℝ => -(s + lam (N + 1)) * x) (-(s + lam (N + 1))) t := by
        simpa using (hasDerivAt_id t).const_mul (-(s + lam (N + 1)))
      have he2 : HasDerivAt
          (fun x : ℝ => -(lam (N + 1) / (s + lam (N + 1))) * Real.exp (-(s + lam (N + 1)) * x))
          (-(lam (N + 1) / (s + lam (N + 1))) *
            (Real.exp (-(s + lam (N + 1)) * t) * -(s + lam (N + 1)))) t :=
        he1.exp.const_mul (-(lam (N + 1) / (s + lam (N + 1))))
      have hp : HasDerivAt H
          (-(lam (N + 1) / (s + lam (N + 1))) *
              (Real.exp (-(s + lam (N + 1)) * t) * -(s + lam (N + 1))) * G t +
            -(lam (N + 1) / (s + lam (N + 1))) * Real.exp (-(s + lam (N + 1)) * t) *
              (Real.exp (lam (N + 1) * t) * eulerRho N t)) t :=
        he2.mul (hG_deriv t)
      have hval :
          -(lam (N + 1) / (s + lam (N + 1))) *
              (Real.exp (-(s + lam (N + 1)) * t) * -(s + lam (N + 1))) * G t +
            -(lam (N + 1) / (s + lam (N + 1))) * Real.exp (-(s + lam (N + 1)) * t) *
              (Real.exp (lam (N + 1) * t) * eulerRho N t) =
          Real.exp (-s * t) * eulerRho (N + 1) t -
            (1 + s / lam (N + 1))⁻¹ * (Real.exp (-s * t) * eulerRho N t) := by
        have hrho_succ : eulerRho (N + 1) t =
            lam (N + 1) * Real.exp (-lam (N + 1) * t) * G t := rfl
        rw [hrho_succ]
        have hexpA : Real.exp (-(s + lam (N + 1)) * t) =
            Real.exp (-s * t) * Real.exp (-lam (N + 1) * t) := by
          rw [← Real.exp_add]; congr 1; ring
        have hexpB : Real.exp (-lam (N + 1) * t) * Real.exp (lam (N + 1) * t) = 1 := by
          rw [← Real.exp_add]; simp
        have hlN : lam (N + 1) ≠ 0 := (lam_pos _).ne'
        have hsN_ne : s + lam (N + 1) ≠ 0 := hsN.ne'
        have hcoef : (1 + s / lam (N + 1))⁻¹ = lam (N + 1) / (s + lam (N + 1)) :=
          inv_one_add_div_eq hlN
        rw [hexpA, hcoef]
        have hmid :
            -(lam (N + 1) / (s + lam (N + 1))) *
                (Real.exp (-s * t) * Real.exp (-lam (N + 1) * t)) *
                (Real.exp (lam (N + 1) * t) * eulerRho N t) =
              -(lam (N + 1) / (s + lam (N + 1))) *
                (Real.exp (-s * t) *
                  (Real.exp (-lam (N + 1) * t) * Real.exp (lam (N + 1) * t)) * eulerRho N t) := by
          ring
        rw [hmid, hexpB, mul_one]
        field_simp [hsN_ne]
        ring
      rwa [hval] at hp
    have hH_tend : Tendsto H atTop (𝓝 0) := by
      have ha : 0 < s + lam 0 := by linarith
      set K : ℝ := (lam (N + 1) / (s + lam (N + 1))) *
        (2 * Real.pi ^ 2 / (lam (N + 1) - lam 0))
      have hH_bound : ∀ᶠ t in atTop, ‖H t‖ ≤ K * Real.exp (-(s + lam 0) * t) := by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        have hG0 : 0 ≤ G t :=
          intervalIntegral.integral_nonneg ht fun u hu =>
            mul_nonneg (Real.exp_pos _).le (eulerRho_nonneg_and_upper N hu.1).1
        have hpos_diff : 0 < lam (N + 1) - lam 0 :=
          sub_pos.mpr (lam_lt_lam (Nat.succ_pos N))
        have hGle : G t ≤ (2 * Real.pi ^ 2 / (lam (N + 1) - lam 0)) *
            Real.exp ((lam (N + 1) - lam 0) * t) := by
          have hint : G t ≤
              ∫ u in (0 : ℝ)..t, 2 * Real.pi ^ 2 * Real.exp ((lam (N + 1) - lam 0) * u) := by
            refine intervalIntegral.integral_mono_on ht
              (Continuous.intervalIntegrable (by fun_prop) _ _)
              (Continuous.intervalIntegrable (by fun_prop) _ _) fun u hu => ?_
            have h1 : eulerRho N u ≤ 2 * Real.pi ^ 2 * Real.exp (-lam 0 * u) := by
              simpa only [lam_zero] using eulerRho_le_two_exp N hu.1
            calc
              Real.exp (lam (N + 1) * u) * eulerRho N u
                  ≤ Real.exp (lam (N + 1) * u) * (2 * Real.pi ^ 2 * Real.exp (-lam 0 * u)) :=
                mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
              _ = 2 * Real.pi ^ 2 * (Real.exp (lam (N + 1) * u) * Real.exp (-lam 0 * u)) := by ring
              _ = 2 * Real.pi ^ 2 * Real.exp ((lam (N + 1) - lam 0) * u) := by
                rw [← Real.exp_add]; congr 2; ring
          rw [intervalIntegral.integral_const_mul, intervalIntegral_exp_mul _ _ hpos_diff.ne'] at hint
          refine hint.trans ?_
          rw [mul_div_assoc', div_eq_mul_inv, div_eq_mul_inv]
          have : 2 * Real.pi ^ 2 * (Real.exp ((lam (N + 1) - lam 0) * t) - 1) ≤
              2 * Real.pi ^ 2 * Real.exp ((lam (N + 1) - lam 0) * t) := by
            nlinarith [Real.pi_pos]
          nlinarith [inv_pos.mpr hpos_diff]
        have hcoef_nn : 0 ≤ lam (N + 1) / (s + lam (N + 1)) :=
          div_nonneg (lam_pos _).le hsN.le
        dsimp only [H]
        rw [Real.norm_eq_abs, neg_mul, neg_mul, abs_neg,
          abs_of_nonneg (mul_nonneg (mul_nonneg hcoef_nn (Real.exp_pos _).le) hG0)]
        calc
          lam (N + 1) / (s + lam (N + 1)) * Real.exp (-(s + lam (N + 1)) * t) * G t
              ≤ lam (N + 1) / (s + lam (N + 1)) * Real.exp (-(s + lam (N + 1)) * t) *
                  ((2 * Real.pi ^ 2 / (lam (N + 1) - lam 0)) *
                    Real.exp ((lam (N + 1) - lam 0) * t)) :=
            mul_le_mul_of_nonneg_left hGle (mul_nonneg hcoef_nn (Real.exp_pos _).le)
          _ = K * (Real.exp (-(s + lam (N + 1)) * t) * Real.exp ((lam (N + 1) - lam 0) * t)) := by
            dsimp only [K]; ring
          _ = K * Real.exp (-(s + lam 0) * t) := by
            rw [← Real.exp_add]; congr 2; ring
      have ht0 : Tendsto (fun t : ℝ => K * Real.exp (-(s + lam 0) * t)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun t : ℝ => (s + lam 0) * t) atTop atTop :=
          Tendsto.const_mul_atTop ha tendsto_id
        have h2 : Tendsto (fun t : ℝ => Real.exp (-(s + lam 0) * t)) atTop (𝓝 0) := by
          convert Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h1) using 1
          ext t; dsimp only [Function.comp_def]; congr 1; ring
        simpa using h2.const_mul K
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht0
        (Eventually.of_forall fun _ => norm_nonneg _) hH_bound
    have hInt1 := integrableOn_exp_mul_eulerRho (N + 1) hs
    have hInt2 := (integrableOn_exp_mul_eulerRho N hs).const_mul ((1 + s / lam (N + 1))⁻¹)
    have hIntDiff := hInt1.sub hInt2
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hH_deriv hIntDiff hH_tend
    rw [hH0, sub_zero, integral_sub hInt1 hInt2, integral_const_mul] at hftc
    rw [sub_eq_zero.mp hftc, ih]
    conv_rhs => rw [Finset.prod_range_succ]
    rw [mul_comm]

private lemma eulerCoeff_ratio_eq_prod {N m : ℕ} (hm : m ≤ N) :
    ((N + 1).factorial : ℝ) ^ 2 /
        (((N - m).factorial : ℝ) * ((N + m + 2).factorial : ℝ)) =
      ∏ j ∈ Finset.range (m + 1), (((N + 1 - j : ℕ) : ℝ) / ((N + 2 + j : ℕ) : ℝ)) := by
  induction m with
  | zero =>
    simp only [zero_add, Finset.range_one, Finset.prod_singleton, Nat.sub_zero, Nat.add_zero]
    rw [show N + 2 = (N + 1) + 1 from rfl, Nat.factorial_succ (N + 1), Nat.factorial_succ N]
    push_cast
    have hf : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h1 : (N : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (N : ℝ) + 1 + 1 ≠ 0 := by positivity
    field_simp [hf, h1, h2]
  | succ m ih =>
    rw [Finset.prod_range_succ, ← ih (Nat.le_of_succ_le hm)]
    have hsub1 : N - m = (N - (m + 1)) + 1 := by omega
    have hsub2 : N + 1 - (m + 1) = N - m := by omega
    have hadd1 : N + (m + 1) + 2 = (N + m + 2) + 1 := by omega
    have hadd2 : N + 2 + (m + 1) = (N + m + 2) + 1 := by omega
    rw [hsub2, hadd2, hadd1]
    conv_rhs => rw [hsub1, Nat.factorial_succ (N - (m + 1))]
    conv_lhs => rw [Nat.factorial_succ (N + m + 2)]
    push_cast
    have hf1 : ((N - (m + 1)).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf2 : ((N + m + 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hd1 : ((N - (m + 1) : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    have hd2 : (N : ℝ) + (m : ℝ) + 2 + 1 ≠ 0 := by positivity
    field_simp [hf1, hf2, hd1, hd2]

private lemma abs_eulerCoeff_le_two {N m : ℕ} (hm : m ≤ N) : |eulerCoeff N m| ≤ 2 := by
  dsimp only [eulerCoeff]
  have hrew :
      (-1 : ℝ) ^ m * 2 * ((N + 1).factorial : ℝ) ^ 2 /
          (((N - m).factorial : ℝ) * ((N + m + 2).factorial : ℝ)) =
        (-1 : ℝ) ^ m * 2 *
          (((N + 1).factorial : ℝ) ^ 2 /
            (((N - m).factorial : ℝ) * ((N + m + 2).factorial : ℝ))) := by ring
  rw [hrew, eulerCoeff_ratio_eq_prod hm, abs_mul, abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, one_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hprod_nonneg :
      0 ≤ ∏ j ∈ Finset.range (m + 1), (((N + 1 - j : ℕ) : ℝ) / ((N + 2 + j : ℕ) : ℝ)) :=
    Finset.prod_nonneg fun j _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rw [abs_of_nonneg hprod_nonneg]
  have hprod_le :
      ∏ j ∈ Finset.range (m + 1), (((N + 1 - j : ℕ) : ℝ) / ((N + 2 + j : ℕ) : ℝ)) ≤ 1 := by
    have haux : ∀ k : ℕ,
        ∏ j ∈ Finset.range k, (((N + 1 - j : ℕ) : ℝ) / ((N + 2 + j : ℕ) : ℝ)) ≤ 1 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.prod_range_succ]
        have hnn : 0 ≤ ∏ j ∈ Finset.range k, (((N + 1 - j : ℕ) : ℝ) / ((N + 2 + j : ℕ) : ℝ)) :=
          Finset.prod_nonneg fun j _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        have hpos : (0 : ℝ) < ((N + 2 + k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N + 2 + k)
        have hle1 : (((N + 1 - k : ℕ) : ℝ) / ((N + 2 + k : ℕ) : ℝ)) ≤ 1 := by
          rw [div_le_one hpos]
          exact_mod_cast (by omega : N + 1 - k ≤ N + 2 + k)
        have hnn1 : 0 ≤ (((N + 1 - k : ℕ) : ℝ) / ((N + 2 + k : ℕ) : ℝ)) :=
          div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        simpa using mul_le_mul ih hle1 hnn1 zero_le_one
    exact haux (m + 1)
  linarith

private lemma tendsto_eulerCoeff (m : ℕ) :
    Tendsto (fun N : ℕ => if m ≤ N then eulerCoeff N m else 0) atTop
      (𝓝 ((-1 : ℝ) ^ m * 2)) := by
  have hprod :
      Tendsto
        (fun N : ℕ =>
          ∏ j ∈ Finset.range (m + 1), (((N : ℝ) + 1 - (j : ℝ)) / ((N : ℝ) + 2 + (j : ℝ))))
        atTop (𝓝 1) := by
    have h1 : (1 : ℝ) = ∏ _j ∈ Finset.range (m + 1), (1 : ℝ) := by simp
    conv_rhs => rw [h1]
    refine tendsto_finsetProd _ fun j _ => ?_
    have hfac : ∀ᶠ (N : ℕ) in atTop,
        (((N : ℝ) + 1 - (j : ℝ)) / ((N : ℝ) + 2 + (j : ℝ))) =
          (1 + (1 - (j : ℝ)) * ((N : ℝ))⁻¹) / (1 + (2 + (j : ℝ)) * ((N : ℝ))⁻¹) := by
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hden : (N : ℝ) + 2 + (j : ℝ) ≠ 0 := by positivity
      have hden2 : 1 + (2 + (j : ℝ)) * (N : ℝ)⁻¹ ≠ 0 := by
        field_simp [hNr]
        positivity
      field_simp [hNr, hden, hden2]
      ring
    refine Tendsto.congr' (EventuallyEq.symm hfac) ?_
    have hinv : Tendsto (fun N : ℕ => ((N : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hnum : Tendsto (fun N : ℕ => 1 + (1 - (j : ℝ)) * ((N : ℝ))⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (hinv.const_mul (1 - (j : ℝ)))
    have hden : Tendsto (fun N : ℕ => 1 + (2 + (j : ℝ)) * ((N : ℝ))⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (hinv.const_mul (2 + (j : ℝ)))
    have hq := hnum.div hden one_ne_zero
    rw [div_one] at hq
    exact hq
  have hmul := hprod.const_mul ((-1 : ℝ) ^ m * 2)
  rw [mul_one] at hmul
  refine Tendsto.congr' ?_ hmul
  filter_upwards [eventually_ge_atTop m] with N hN
  simp only [hN, ↓reduceIte]
  dsimp only [eulerCoeff]
  have hrew :
      (-1 : ℝ) ^ m * 2 * ((N + 1).factorial : ℝ) ^ 2 /
          (((N - m).factorial : ℝ) * ((N + m + 2).factorial : ℝ)) =
        (-1 : ℝ) ^ m * 2 *
          (((N + 1).factorial : ℝ) ^ 2 /
            (((N - m).factorial : ℝ) * ((N + m + 2).factorial : ℝ))) := by ring
  rw [hrew, eulerCoeff_ratio_eq_prod hN]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  have hjN : j ≤ N + 1 := by
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    omega
  rw [Nat.cast_sub hjN]
  push_cast
  ring

private lemma summable_two_lam_exp {t : ℝ} (ht : 0 < t) :
    Summable (fun m : ℕ => 2 * lam m * Real.exp (-lam m * t)) := by
  set r : ℝ := Real.exp (-(Real.pi ^ 2 * t / 2))
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  have hgeom : Summable (fun m : ℕ => (4 / t) * r ^ m) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left (4 / t)
  refine Summable.of_nonneg_of_le
    (fun m => mul_nonneg (mul_nonneg (by norm_num) (lam_pos m).le) (Real.exp_pos _).le)
    (fun m => ?_) hgeom
  dsimp only [lam]
  set u : ℝ := (Real.pi ^ 2 * t / 2) * ((m : ℝ) + 1) ^ 2
  have hu_le : u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have hsq_le : ((m : ℝ) + 1) ^ 2 ≤ (2 / (Real.pi ^ 2 * t)) * Real.exp u := by
    have hpt : 0 < Real.pi ^ 2 * t := by positivity
    calc
      ((m : ℝ) + 1) ^ 2 = (2 / (Real.pi ^ 2 * t)) * u := by
        dsimp only [u]; field_simp [hpt.ne']
      _ ≤ (2 / (Real.pi ^ 2 * t)) * Real.exp u :=
        mul_le_mul_of_nonneg_left hu_le (by positivity)
  have hexp_split :
      Real.exp u * Real.exp (-(Real.pi ^ 2 * ((m : ℝ) + 1) ^ 2) * t) =
        Real.exp (-(Real.pi ^ 2 * t / 2) * ((m : ℝ) + 1) ^ 2) := by
    rw [← Real.exp_add]
    congr 1; dsimp only [u]; ring
  have hm_le : (m : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    nlinarith
  have hexp_pow :
      Real.exp (-(Real.pi ^ 2 * t / 2) * ((m : ℝ) + 1) ^ 2) ≤ r ^ m := by
    dsimp only [r]
    rw [← Real.exp_natCast_mul]
    apply Real.exp_le_exp.mpr
    have hc : 0 < Real.pi ^ 2 * t / 2 := by positivity
    nlinarith
  calc
    2 * (Real.pi ^ 2 * ((m : ℝ) + 1) ^ 2) * Real.exp (-(Real.pi ^ 2 * ((m : ℝ) + 1) ^ 2) * t)
        ≤ 2 * (Real.pi ^ 2 * ((2 / (Real.pi ^ 2 * t)) * Real.exp u)) *
            Real.exp (-(Real.pi ^ 2 * ((m : ℝ) + 1) ^ 2) * t) := by
          gcongr
    _ = (4 / t) * (Real.exp u * Real.exp (-(Real.pi ^ 2 * ((m : ℝ) + 1) ^ 2) * t)) := by
          have hpi : Real.pi ^ 2 ≠ 0 := by positivity
          field_simp [hpi, ht.ne']; ring
    _ = (4 / t) * Real.exp (-(Real.pi ^ 2 * t / 2) * ((m : ℝ) + 1) ^ 2) := by
          rw [hexp_split]
    _ ≤ (4 / t) * r ^ m :=
          mul_le_mul_of_nonneg_left hexp_pow (by positivity)

private lemma tendsto_tsum_of_dominated {F : ℕ → ℕ → ℝ} {f B : ℕ → ℝ}
    (hB_nonneg : ∀ m, 0 ≤ B m) (hB_sum : Summable B)
    (hF_le : ∀ N m, |F N m| ≤ B m)
    (h_lim : ∀ m, Tendsto (fun N => F N m) atTop (𝓝 (f m))) :
    Tendsto (fun N => ∑' m, F N m) atTop (𝓝 (∑' m, f m)) := by
  have hf_le : ∀ m, |f m| ≤ B m := fun m =>
    le_of_tendsto (h_lim m).abs (Eventually.of_forall fun N => hF_le N m)
  have hf_sum : Summable f :=
    Summable.of_norm_bounded hB_sum fun m => by simpa [Real.norm_eq_abs] using hf_le m
  have hF_sum : ∀ N, Summable (F N) := fun N =>
    Summable.of_norm_bounded hB_sum fun m => by simpa [Real.norm_eq_abs] using hF_le N m
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hB_tend : Tendsto (fun M => ∑ m ∈ Finset.range M, B m) atTop (𝓝 (∑' m, B m)) :=
    hB_sum.hasSum.tendsto_sum_nat
  rw [Metric.tendsto_atTop] at hB_tend
  obtain ⟨M, hM⟩ := hB_tend (ε / 4) (by positivity)
  have htail_B : ∑' m, B (m + M) < ε / 4 := by
    have hsplit := hB_sum.sum_add_tsum_nat_add M
    have hdist := hM M le_rfl
    rw [Real.dist_eq, ← hsplit] at hdist
    have hpos : 0 ≤ ∑' m, B (m + M) := tsum_nonneg fun m => hB_nonneg (m + M)
    have : |(∑ m ∈ Finset.range M, B m) - ((∑ m ∈ Finset.range M, B m) + ∑' m, B (m + M))| =
        ∑' m, B (m + M) := by
      rw [show (∑ m ∈ Finset.range M, B m) - ((∑ m ∈ Finset.range M, B m) + ∑' m, B (m + M)) =
          -(∑' m, B (m + M)) by ring, abs_neg, abs_of_nonneg hpos]
    rwa [this] at hdist
  have hfin_lim :
      Tendsto (fun N => ∑ m ∈ Finset.range M, F N m) atTop
        (𝓝 (∑ m ∈ Finset.range M, f m)) :=
    tendsto_finsetSum _ fun m _ => h_lim m
  rw [Metric.tendsto_atTop] at hfin_lim
  obtain ⟨N₀, hN₀⟩ := hfin_lim (ε / 4) (by positivity)
  refine ⟨N₀, fun N hN => ?_⟩
  rw [Real.dist_eq, ← (hF_sum N).sum_add_tsum_nat_add M, ← hf_sum.sum_add_tsum_nat_add M]
  have hsub :
      ((∑ m ∈ Finset.range M, F N m) + ∑' m, F N (m + M)) -
          ((∑ m ∈ Finset.range M, f m) + ∑' m, f (m + M)) =
        ((∑ m ∈ Finset.range M, F N m) - (∑ m ∈ Finset.range M, f m)) +
          (∑' m, F N (m + M)) - (∑' m, f (m + M)) := by ring
  rw [hsub]
  have h1 : |((∑ m ∈ Finset.range M, F N m) - (∑ m ∈ Finset.range M, f m))| < ε / 4 := by
    simpa [Real.dist_eq] using hN₀ N hN
  have hB_shift : Summable (fun m => B (m + M)) :=
    (summable_nat_add_iff M).mpr hB_sum
  have h2 : |∑' m, F N (m + M)| ≤ ∑' m, B (m + M) := by
    have hFn_shift : Summable (fun m => ‖F N (m + M)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun m => by simpa [Real.norm_eq_abs] using hF_le N (m + M)) hB_shift
    calc
      |∑' m, F N (m + M)| = ‖∑' m, F N (m + M)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' m, ‖F N (m + M)‖ := norm_tsum_le_tsum_norm hFn_shift
      _ ≤ ∑' m, B (m + M) :=
        Summable.tsum_le_tsum (fun m => by simpa [Real.norm_eq_abs] using hF_le N (m + M))
          hFn_shift hB_shift
  have h3 : |∑' m, f (m + M)| ≤ ∑' m, B (m + M) := by
    have hf_shift : Summable (fun m => ‖f (m + M)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun m => by simpa [Real.norm_eq_abs] using hf_le (m + M)) hB_shift
    calc
      |∑' m, f (m + M)| = ‖∑' m, f (m + M)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' m, ‖f (m + M)‖ := norm_tsum_le_tsum_norm hf_shift
      _ ≤ ∑' m, B (m + M) :=
        Summable.tsum_le_tsum (fun m => by simpa [Real.norm_eq_abs] using hf_le (m + M))
          hf_shift hB_shift
  have htri :
      |((∑ m ∈ Finset.range M, F N m) - (∑ m ∈ Finset.range M, f m)) +
          (∑' m, F N (m + M)) - (∑' m, f (m + M))| ≤
        |((∑ m ∈ Finset.range M, F N m) - (∑ m ∈ Finset.range M, f m))| +
          |∑' m, F N (m + M)| + |∑' m, f (m + M)| := by
    calc
      |((∑ m ∈ Finset.range M, F N m) - (∑ m ∈ Finset.range M, f m)) +
          (∑' m, F N (m + M)) - (∑' m, f (m + M))|
          ≤ |((∑ m ∈ Finset.range M, F N m) - (∑ m ∈ Finset.range M, f m)) +
              (∑' m, F N (m + M))| + |∑' m, f (m + M)| := abs_sub _ _
      _ ≤ |((∑ m ∈ Finset.range M, F N m) - (∑ m ∈ Finset.range M, f m))| +
            |∑' m, F N (m + M)| + |∑' m, f (m + M)| := by
          linarith [abs_add_le ((∑ m ∈ Finset.range M, F N m) - (∑ m ∈ Finset.range M, f m))
            (∑' m, F N (m + M))]
  linarith

private def rhoInf (t : ℝ) : ℝ :=
  if 0 < t then ∑' m : ℕ, (-1 : ℝ) ^ m * 2 * lam m * Real.exp (-lam m * t) else 0

private lemma tendsto_eulerRho_rhoInf {t : ℝ} (ht : 0 < t) :
    Tendsto (fun N : ℕ => eulerRho N t) atTop (𝓝 (rhoInf t)) := by
  dsimp only [rhoInf]
  simp only [ht, ↓reduceIte]
  set F : ℕ → ℕ → ℝ := fun N m =>
    (if m ≤ N then eulerCoeff N m else 0) * (lam m * Real.exp (-lam m * t))
  have hsum_eq : ∀ N : ℕ, eulerRho N t = ∑' m : ℕ, F N m := by
    intro N
    rw [eulerRho_eq_sum N t, tsum_eq_sum (s := Finset.range (N + 1))]
    · refine Finset.sum_congr rfl fun m hm => ?_
      have hmN : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      dsimp only [F]
      simp only [hmN, ↓reduceIte]
      ring
    · intro m hm
      have hmN : ¬ m ≤ N := fun h => hm (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
      dsimp only [F]
      simp [hmN]
  simp_rw [hsum_eq]
  have hgoal :
      (fun m : ℕ => (-1 : ℝ) ^ m * 2 * lam m * Real.exp (-lam m * t)) =
        fun m : ℕ => ((-1 : ℝ) ^ m * 2) * (lam m * Real.exp (-lam m * t)) := by
    ext m; ring
  rw [hgoal]
  refine tendsto_tsum_of_dominated
    (B := fun m => 2 * lam m * Real.exp (-lam m * t))
    (fun m => mul_nonneg (mul_nonneg (by norm_num) (lam_pos m).le) (Real.exp_pos _).le)
    (summable_two_lam_exp ht)
    (fun N m => ?_)
    (fun m => (tendsto_eulerCoeff m).mul_const _)
  dsimp only [F]
  have hlam_exp_nn : 0 ≤ lam m * Real.exp (-lam m * t) :=
    mul_nonneg (lam_pos m).le (Real.exp_pos _).le
  rw [abs_mul, abs_of_nonneg hlam_exp_nn]
  by_cases hm : m ≤ N
  · simp only [hm, ↓reduceIte]
    calc
      |eulerCoeff N m| * (lam m * Real.exp (-lam m * t))
          ≤ 2 * (lam m * Real.exp (-lam m * t)) :=
        mul_le_mul_of_nonneg_right (abs_eulerCoeff_le_two hm) hlam_exp_nn
      _ = 2 * lam m * Real.exp (-lam m * t) := by ring
  · simp only [hm, ↓reduceIte, abs_zero, zero_mul]
    exact mul_nonneg (mul_nonneg (by norm_num) (lam_pos m).le) (Real.exp_pos _).le

private lemma rhoInf_nonneg {t : ℝ} (ht : 0 < t) : 0 ≤ rhoInf t :=
  ge_of_tendsto (tendsto_eulerRho_rhoInf ht)
    (Eventually.of_forall fun N => (eulerRho_nonneg_and_upper N ht.le).1)

private lemma rhoInf_le_two_exp {t : ℝ} (ht : 0 < t) :
    rhoInf t ≤ 2 * Real.pi ^ 2 * Real.exp (-Real.pi ^ 2 * t) :=
  le_of_tendsto (tendsto_eulerRho_rhoInf ht)
    (Eventually.of_forall fun N => eulerRho_le_two_exp N ht.le)

private lemma rhoInf_pow_le (n : ℕ) {t : ℝ} (ht : 0 < t) :
    rhoInf t ≤ powConst n * t ^ n := by
  refine le_of_tendsto (tendsto_eulerRho_rhoInf ht) ?_
  filter_upwards [eventually_ge_atTop n] with N hN
  exact eulerRho_pow_le n hN ht.le

private lemma rhoInf_measurable : Measurable rhoInf := by
  set fSeq : ℕ → ℝ → ℝ := fun N t => if 0 < t then eulerRho N t else 0
  have hf_meas : ∀ N, Measurable (fSeq N) := fun N =>
    Measurable.ite measurableSet_Ioi (eulerRho_continuous N).measurable measurable_const
  refine measurable_of_tendsto_metrizable hf_meas (tendsto_pi_nhds.mpr fun t => ?_)
  by_cases ht : 0 < t
  · simpa only [fSeq, ht, ↓reduceIte] using tendsto_eulerRho_rhoInf ht
  · simp only [fSeq, rhoInf, ht, ↓reduceIte, tendsto_const_nhds]

private lemma rhoInf_aestronglyMeasurable :
    AEStronglyMeasurable rhoInf (volume.restrict (Ioi (0 : ℝ))) :=
  rhoInf_measurable.aestronglyMeasurable

/-- Euler product convergence to `gFunc E 1 r` for all `r : ℝ` when `E < π²`. -/
private lemma tendsto_euler_prod_gFunc {E : ℝ} (hE : E < Real.pi ^ 2) (r : ℝ) :
    Tendsto
      (fun N : ℕ => ∏ m ∈ Finset.range (N + 1), (1 + (r ^ 2 - E) / lam m)⁻¹)
      atTop (𝓝 (gFunc E 1 r)) := by
  dsimp only [gFunc]
  by_cases hlt : r ^ 2 < E
  · simp only [hlt, ↓reduceIte, one_mul]
    set z : ℝ := Real.sqrt (E - r ^ 2)
    have hz_pos : 0 < z := Real.sqrt_pos.mpr (by linarith)
    have hz_sq : z ^ 2 = E - r ^ 2 := Real.sq_sqrt (by linarith)
    have hz_lt_pi : z < Real.pi := by
      rw [← Real.sqrt_sq Real.pi_pos.le]
      exact Real.sqrt_lt_sqrt (by linarith) (by linarith [sq_nonneg r])
    have hsin_pos : 0 < Real.sin z := Real.sin_pos_of_pos_of_lt_pi hz_pos hz_lt_pi
    have heuler := (Real.tendsto_euler_sin_prod (z / Real.pi)).comp (tendsto_add_atTop_nat 1)
    have hpi_z : Real.pi * (z / Real.pi) = z := mul_div_cancel₀ z Real.pi_ne_zero
    rw [hpi_z] at heuler
    have hinv := (heuler.inv₀ hsin_pos.ne').const_mul z
    rw [← div_eq_mul_inv] at hinv
    refine Tendsto.congr (fun N => ?_) hinv
    dsimp only [Function.comp_def]
    have hterm :
        ∏ j ∈ Finset.range (N + 1), ((1 : ℝ) - (z / Real.pi) ^ 2 / ((j : ℝ) + 1) ^ 2) =
          ∏ m ∈ Finset.range (N + 1), (1 + (r ^ 2 - E) / lam m) := by
      refine Finset.prod_congr rfl fun m _ => ?_
      dsimp only [lam]
      rw [div_pow, hz_sq]
      have hpi : Real.pi ^ 2 ≠ 0 := by positivity
      have hm1 : ((m : ℝ) + 1) ^ 2 ≠ 0 := by positivity
      field_simp [hpi, hm1]
      ring
    rw [hterm, Finset.prod_inv_distrib]
    field_simp [hz_pos.ne']
  · simp only [hlt, ↓reduceIte]
    by_cases heq : r ^ 2 = E
    · simp only [heq, ↓reduceIte, div_one, sub_self, zero_div, add_zero, inv_one,
        Finset.prod_const_one, tendsto_const_nhds]
    · simp only [heq, ↓reduceIte, one_mul]
      have hgt : E < r ^ 2 := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
      set u : ℝ := Real.sqrt (r ^ 2 - E)
      have hu_pos : 0 < u := Real.sqrt_pos.mpr (by linarith)
      have hu_sq : u ^ 2 = r ^ 2 - E := Real.sq_sqrt (by linarith)
      have hsinh_pos : 0 < Real.sinh u := Real.sinh_pos_iff.mpr hu_pos
      have heulerC :=
        (Complex.tendsto_euler_sin_prod (((u / Real.pi : ℝ) : ℂ) * Complex.I)).comp
          (tendsto_add_atTop_nat 1)
      have him := (Complex.continuous_im.tendsto _).comp heulerC
      have hrhs :
          (Complex.sin ((Real.pi : ℂ) * (((u / Real.pi : ℝ) : ℂ) * Complex.I))).im =
            Real.sinh u := by
        have h1 : (Real.pi : ℂ) * (((u / Real.pi : ℝ) : ℂ) * Complex.I) =
            (u : ℂ) * Complex.I := by
          rw [← mul_assoc]
          norm_cast
          rw [mul_div_cancel₀ u Real.pi_ne_zero]
        rw [h1, Complex.sin_mul_I, ← Complex.ofReal_sinh, Complex.mul_I_im, Complex.ofReal_re]
      rw [hrhs] at him
      have hlhs : ∀ N : ℕ,
          ((Complex.im ∘
            (fun n : ℕ =>
              (Real.pi : ℂ) * (((u / Real.pi : ℝ) : ℂ) * Complex.I) *
                ∏ j ∈ Finset.range n,
                  ((1 : ℂ) - (((u / Real.pi : ℝ) : ℂ) * Complex.I) ^ 2 /
                    ((j : ℂ) + 1) ^ 2)) ∘
            fun N : ℕ => N + 1) N) =
          u * ∏ m ∈ Finset.range (N + 1), (1 + (r ^ 2 - E) / lam m) := by
        intro N
        dsimp only [Function.comp_def]
        have h1 : (Real.pi : ℂ) * (((u / Real.pi : ℝ) : ℂ) * Complex.I) =
            (u : ℂ) * Complex.I := by
          rw [← mul_assoc]
          norm_cast
          rw [mul_div_cancel₀ u Real.pi_ne_zero]
        have hprodC :
            (∏ j ∈ Finset.range (N + 1),
              ((1 : ℂ) - (((u / Real.pi : ℝ) : ℂ) * Complex.I) ^ 2 / ((j : ℂ) + 1) ^ 2)) =
            (((∏ m ∈ Finset.range (N + 1), (1 + (r ^ 2 - E) / lam m) : ℝ)) : ℂ) := by
          rw [Complex.ofReal_prod]
          refine Finset.prod_congr rfl fun m _ => ?_
          have hI2 : (((u / Real.pi : ℝ) : ℂ) * Complex.I) ^ 2 =
              -((u / Real.pi : ℝ) ^ 2 : ℂ) := by
            rw [mul_pow, Complex.I_sq]; ring
          rw [hI2]
          dsimp only [lam]
          rw [← hu_sq]
          push_cast
          have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
          have hm1 : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
          field_simp [hpi, hm1]
          ring
        rw [h1, hprodC]
        have hmulC :
            (u : ℂ) * Complex.I *
              (((∏ m ∈ Finset.range (N + 1), (1 + (r ^ 2 - E) / lam m) : ℝ)) : ℂ) =
            (((u * ∏ m ∈ Finset.range (N + 1), (1 + (r ^ 2 - E) / lam m) : ℝ)) : ℂ) *
              Complex.I := by
          push_cast; ring
        rw [hmulC, Complex.mul_I_im, Complex.ofReal_re]
      have him' :
          Tendsto
            (fun N : ℕ => u * ∏ m ∈ Finset.range (N + 1), (1 + (r ^ 2 - E) / lam m))
            atTop (𝓝 (Real.sinh u)) :=
        Tendsto.congr hlhs him
      have hinv := (him'.inv₀ hsinh_pos.ne').const_mul u
      rw [← div_eq_mul_inv] at hinv
      refine Tendsto.congr (fun N => ?_) hinv
      rw [Finset.prod_inv_distrib]
      field_simp [hu_pos.ne']

/-- Exact Laplace-transform representation of `gFunc E 1 r` for all `r : ℝ` (`E < π²`). -/
private lemma gFunc_one_eq_integral_rhoInf {E : ℝ} (hE : E < Real.pi ^ 2) (r : ℝ) :
    gFunc E 1 r = ∫ t in Ioi (0 : ℝ), Real.exp (-(r ^ 2 - E) * t) * rhoInf t := by
  have hs : -lam 0 < r ^ 2 - E := by
    rw [lam_zero]; nlinarith [sq_nonneg r]
  have ha : 0 < Real.pi ^ 2 - E := by linarith
  have hdom_int :
      IntegrableOn (fun t : ℝ => 2 * Real.pi ^ 2 * Real.exp (-(Real.pi ^ 2 - E) * t)) (Ioi 0) :=
    (integrableOn_Ioi_exp_neg_mul ha).const_mul (2 * Real.pi ^ 2)
  have htend_int :
      Tendsto
        (fun N : ℕ => ∫ t in Ioi (0 : ℝ), Real.exp (-(r ^ 2 - E) * t) * eulerRho N t)
        atTop
        (𝓝 (∫ t in Ioi (0 : ℝ), Real.exp (-(r ^ 2 - E) * t) * rhoInf t)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun t => 2 * Real.pi ^ 2 * Real.exp (-(Real.pi ^ 2 - E) * t))
      (fun N => (Continuous.aestronglyMeasurable (by fun_prop)))
      hdom_int
      (fun N => ?_)
      ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 ≤ t := le_of_lt ht
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (eulerRho_nonneg_and_upper N ht0).1)]
      calc
        Real.exp (-(r ^ 2 - E) * t) * eulerRho N t
            ≤ Real.exp (-(r ^ 2 - E) * t) * (2 * Real.pi ^ 2 * Real.exp (-Real.pi ^ 2 * t)) :=
          mul_le_mul_of_nonneg_left (eulerRho_le_two_exp N ht0) (Real.exp_pos _).le
        _ = 2 * Real.pi ^ 2 * Real.exp (-(r ^ 2 + (Real.pi ^ 2 - E)) * t) := by
          rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
        _ ≤ 2 * Real.pi ^ 2 * Real.exp (-(Real.pi ^ 2 - E) * t) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          nlinarith [sq_nonneg r]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact (tendsto_eulerRho_rhoInf ht).const_mul _
  have hlap :
      (fun N : ℕ => ∫ t in Ioi (0 : ℝ), Real.exp (-(r ^ 2 - E) * t) * eulerRho N t) =
        fun N : ℕ => ∏ m ∈ Finset.range (N + 1), (1 + (r ^ 2 - E) / lam m)⁻¹ :=
    funext fun N => eulerRho_laplace N hs
  rw [hlap] at htend_int
  exact tendsto_nhds_unique (tendsto_euler_prod_gFunc hE r) htend_int

/-! ### Section 3: Proof of `freeKernel_tail_asymptotic` -/

private def eulerScaledF (t : ℝ) : ℝ :=
  Real.exp (Real.pi ^ 2 * t) * (rhoInf t / Real.pi ^ 2)

private lemma eulerScaledF_measurable : Measurable eulerScaledF :=
  ((Continuous.measurable (by fun_prop)).mul
    (rhoInf_measurable.div_const (Real.pi ^ 2)))

private lemma eulerScaledF_bounds {t : ℝ} (ht : 0 < t) :
    0 ≤ eulerScaledF t ∧ eulerScaledF t ≤ 2 := by
  dsimp only [eulerScaledF]
  refine ⟨mul_nonneg (Real.exp_pos _).le (div_nonneg (rhoInf_nonneg ht) (by positivity)), ?_⟩
  have h := rhoInf_le_two_exp ht
  have hpi : 0 < Real.pi ^ 2 := by positivity
  calc
    Real.exp (Real.pi ^ 2 * t) * (rhoInf t / Real.pi ^ 2)
        ≤ Real.exp (Real.pi ^ 2 * t) *
            ((2 * Real.pi ^ 2 * Real.exp (-Real.pi ^ 2 * t)) / Real.pi ^ 2) := by
          gcongr
    _ = 2 * (Real.exp (Real.pi ^ 2 * t) * Real.exp (-Real.pi ^ 2 * t)) := by
          field_simp [hpi.ne']
    _ = 2 := by
          rw [← Real.exp_add]; simp

private lemma tendsto_eulerScaledF_atTop :
    Tendsto eulerScaledF atTop (𝓝 2) := by
  have hsum_half :=
    ((summable_nat_add_iff 1).mpr
      (summable_two_lam_exp (by norm_num : (0 : ℝ) < 1 / 2))).div_const (Real.pi ^ 2)
  set K : ℝ := ∑' m : ℕ, (2 * lam (m + 1) * Real.exp (-lam (m + 1) * (1 / 2 : ℝ))) / Real.pi ^ 2
  have hbound : ∀ᶠ t in atTop, |eulerScaledF t - 2| ≤ K * Real.exp (-Real.pi ^ 2 * t) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht1
    have ht : 0 < t := by linarith
    have hsum_t : Summable (fun m : ℕ => (-1 : ℝ) ^ m * 2 * lam m * Real.exp (-lam m * t)) :=
      Summable.of_norm_bounded (summable_two_lam_exp ht) fun m => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
          one_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
          abs_of_pos (lam_pos m), abs_of_pos (Real.exp_pos _)]
    have hsplit := hsum_t.sum_add_tsum_nat_add 1
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, one_mul, lam_zero] at hsplit
    dsimp only [eulerScaledF, rhoInf]
    simp only [ht, ↓reduceIte]
    rw [← hsplit]
    have hpi : Real.pi ^ 2 ≠ 0 := by positivity
    have hdiff_eq :
        Real.exp (Real.pi ^ 2 * t) *
            ((2 * Real.pi ^ 2 * Real.exp (-Real.pi ^ 2 * t) +
                ∑' m : ℕ, (-1 : ℝ) ^ (m + 1) * 2 * lam (m + 1) *
                  Real.exp (-lam (m + 1) * t)) /
              Real.pi ^ 2) - 2 =
          (Real.exp (Real.pi ^ 2 * t) / Real.pi ^ 2) *
            (∑' m : ℕ, (-1 : ℝ) ^ (m + 1) * 2 * lam (m + 1) *
              Real.exp (-lam (m + 1) * t)) := by
      have hexp0 : Real.exp (Real.pi ^ 2 * t) * Real.exp (-Real.pi ^ 2 * t) = 1 := by
        rw [← Real.exp_add]; simp
      rw [add_div, mul_add]
      have hfirst :
          Real.exp (Real.pi ^ 2 * t) * ((2 * Real.pi ^ 2 * Real.exp (-Real.pi ^ 2 * t)) /
            Real.pi ^ 2) = 2 := by
        calc
          Real.exp (Real.pi ^ 2 * t) * ((2 * Real.pi ^ 2 * Real.exp (-Real.pi ^ 2 * t)) /
              Real.pi ^ 2)
              = 2 * (Real.exp (Real.pi ^ 2 * t) * Real.exp (-Real.pi ^ 2 * t)) := by
                field_simp [hpi]
          _ = 2 := by rw [hexp0, mul_one]
      rw [hfirst]
      ring
    rw [hdiff_eq, abs_mul, abs_of_pos (by positivity : 0 < Real.exp (Real.pi ^ 2 * t) / Real.pi ^ 2)]
    have hshift_norm :
        Summable (fun m : ℕ => ‖(-1 : ℝ) ^ (m + 1) * 2 * lam (m + 1) *
          Real.exp (-lam (m + 1) * t)‖) :=
      ((summable_nat_add_iff 1).mpr hsum_t).norm
    have htsum_abs :
        |∑' m : ℕ, (-1 : ℝ) ^ (m + 1) * 2 * lam (m + 1) * Real.exp (-lam (m + 1) * t)| ≤
          ∑' m : ℕ, 2 * lam (m + 1) * Real.exp (-lam (m + 1) * t) := by
      calc
        |∑' m : ℕ, (-1 : ℝ) ^ (m + 1) * 2 * lam (m + 1) * Real.exp (-lam (m + 1) * t)|
            = ‖∑' m : ℕ, (-1 : ℝ) ^ (m + 1) * 2 * lam (m + 1) * Real.exp (-lam (m + 1) * t)‖ :=
          (Real.norm_eq_abs _).symm
        _ ≤ ∑' m : ℕ, ‖(-1 : ℝ) ^ (m + 1) * 2 * lam (m + 1) * Real.exp (-lam (m + 1) * t)‖ :=
          norm_tsum_le_tsum_norm hshift_norm
        _ = ∑' m : ℕ, 2 * lam (m + 1) * Real.exp (-lam (m + 1) * t) := by
          congr 1; ext m
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one,
            one_pow, one_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
            abs_of_pos (lam_pos _), abs_of_pos (Real.exp_pos _)]
    have hterm_le : ∀ m : ℕ,
        (Real.exp (Real.pi ^ 2 * t) / Real.pi ^ 2) *
            (2 * lam (m + 1) * Real.exp (-lam (m + 1) * t)) ≤
          Real.exp (-Real.pi ^ 2 * t) *
            ((2 * lam (m + 1) * Real.exp (-lam (m + 1) * (1 / 2 : ℝ))) / Real.pi ^ 2) := by
      intro m
      have hlam4 : 4 * Real.pi ^ 2 ≤ lam (m + 1) := by
        dsimp only [lam]
        push_cast
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        have : (4 : ℝ) ≤ ((m : ℝ) + 1 + 1) ^ 2 := by nlinarith
        nlinarith [Real.pi_pos]
      have hexp_ineq :
          Real.exp (Real.pi ^ 2 * t) * Real.exp (-lam (m + 1) * t) ≤
            Real.exp (-Real.pi ^ 2 * t) * Real.exp (-lam (m + 1) * (1 / 2 : ℝ)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith
      calc
        (Real.exp (Real.pi ^ 2 * t) / Real.pi ^ 2) *
            (2 * lam (m + 1) * Real.exp (-lam (m + 1) * t))
            = (2 * lam (m + 1) / Real.pi ^ 2) *
                (Real.exp (Real.pi ^ 2 * t) * Real.exp (-lam (m + 1) * t)) := by ring
        _ ≤ (2 * lam (m + 1) / Real.pi ^ 2) *
              (Real.exp (-Real.pi ^ 2 * t) * Real.exp (-lam (m + 1) * (1 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left hexp_ineq
              (div_nonneg (mul_nonneg (by norm_num) (lam_pos _).le) (by positivity))
        _ = Real.exp (-Real.pi ^ 2 * t) *
              ((2 * lam (m + 1) * Real.exp (-lam (m + 1) * (1 / 2 : ℝ))) / Real.pi ^ 2) := by ring
    calc
      (Real.exp (Real.pi ^ 2 * t) / Real.pi ^ 2) *
          |∑' m : ℕ, (-1 : ℝ) ^ (m + 1) * 2 * lam (m + 1) * Real.exp (-lam (m + 1) * t)|
          ≤ (Real.exp (Real.pi ^ 2 * t) / Real.pi ^ 2) *
              (∑' m : ℕ, 2 * lam (m + 1) * Real.exp (-lam (m + 1) * t)) :=
        mul_le_mul_of_nonneg_left htsum_abs (by positivity)
      _ = ∑' m : ℕ,
            (Real.exp (Real.pi ^ 2 * t) / Real.pi ^ 2) *
              (2 * lam (m + 1) * Real.exp (-lam (m + 1) * t)) :=
        (tsum_mul_left).symm
      _ ≤ ∑' m : ℕ,
            Real.exp (-Real.pi ^ 2 * t) *
              ((2 * lam (m + 1) * Real.exp (-lam (m + 1) * (1 / 2 : ℝ))) / Real.pi ^ 2) :=
        Summable.tsum_le_tsum hterm_le
          (((summable_nat_add_iff 1).mpr (summable_two_lam_exp ht)).mul_left _)
          (hsum_half.mul_left _)
      _ = K * Real.exp (-Real.pi ^ 2 * t) := by
        rw [tsum_mul_left, mul_comm]
  have ht0 : Tendsto (fun t : ℝ => K * Real.exp (-Real.pi ^ 2 * t)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => Real.pi ^ 2 * t) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity) tendsto_id
    have h2 : Tendsto (fun t : ℝ => Real.exp (-Real.pi ^ 2 * t)) atTop (𝓝 0) := by
      have := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h1)
      simpa [Function.comp_def, neg_mul] using this
    simpa using h2.const_mul K
  have hsub0 : Tendsto (fun t : ℝ => eulerScaledF t - 2) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht0
      (Eventually.of_forall fun _ => norm_nonneg _) ?_
    simpa only [Real.norm_eq_abs] using hbound
  simpa using hsub0.add (tendsto_const_nhds (x := (2 : ℝ)))

private lemma integral_cos_inner_mul_exp_neg_sq_norm {k : ℕ} {t : ℝ} (ht : 0 < t) (y : Euc k) :
    ∫ ξ : Euc k, Real.cos ⟪y, ξ⟫ * Real.exp (-t * ‖ξ‖ ^ 2) =
      (Real.pi / t) ^ ((k : ℝ) / 2) * Real.exp (-‖y‖ ^ 2 / (4 * t)) := by
  have hb : 0 < ((t : ℂ)).re := by simpa using ht
  have hintC :=
    GaussianFourier.integrable_cexp_neg_mul_sq_norm_add_of_euclideanSpace
      (ι := Fin k) (b := (t : ℂ)) hb Complex.I y
  have heqC :=
    GaussianFourier.integral_cexp_neg_mul_sq_norm_add_of_euclideanSpace
      (ι := Fin k) (b := (t : ℂ)) hb Complex.I y
  have hre := congrArg Complex.re heqC
  have hlhs :
      (∫ ξ : Euc k, Complex.exp (-(t : ℂ) * (‖ξ‖ : ℂ) ^ 2 + Complex.I * (⟪y, ξ⟫ : ℂ))).re =
        ∫ ξ : Euc k, Real.cos ⟪y, ξ⟫ * Real.exp (-t * ‖ξ‖ ^ 2) := by
    change Complex.reCLM (∫ ξ : Euc k, _) = _
    rw [← Complex.reCLM.integral_comp_comm hintC]
    congr 1
    ext ξ
    change (Complex.exp (-(t : ℂ) * (‖ξ‖ : ℂ) ^ 2 + Complex.I * (⟪y, ξ⟫ : ℂ))).re = _
    have hexp_split :
        -(t : ℂ) * (‖ξ‖ : ℂ) ^ 2 + Complex.I * (⟪y, ξ⟫ : ℂ) =
          ((-t * ‖ξ‖ ^ 2 : ℝ) : ℂ) + ((⟪y, ξ⟫ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hexp_split, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I,
      Complex.re_ofReal_mul]
    have hcos : (Complex.cos (⟪y, ξ⟫ : ℂ) + Complex.sin (⟪y, ξ⟫ : ℂ) * Complex.I).re =
        Real.cos ⟪y, ξ⟫ := by
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.add_re, Complex.ofReal_re,
        Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero]
    rw [hcos, mul_comm]
  have hrhs :
      (((Real.pi : ℂ) / (t : ℂ)) ^ (Fintype.card (Fin k) / 2 : ℂ) *
        Complex.exp (Complex.I ^ 2 * (‖y‖ : ℂ) ^ 2 / (4 * (t : ℂ)))).re =
        (Real.pi / t) ^ ((k : ℝ) / 2) * Real.exp (-‖y‖ ^ 2 / (4 * t)) := by
    have h1 : ((Real.pi : ℂ) / (t : ℂ)) ^ (Fintype.card (Fin k) / 2 : ℂ) =
        (((Real.pi / t) ^ ((k : ℝ) / 2) : ℝ) : ℂ) := by
      rw [Fintype.card_fin, ← Complex.ofReal_div]
      have hexp_cast : ((k : ℂ) / 2) = (((k : ℝ) / 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [hexp_cast, ← Complex.ofReal_cpow (by positivity)]
    have h2 : Complex.exp (Complex.I ^ 2 * (‖y‖ : ℂ) ^ 2 / (4 * (t : ℂ))) =
        ((Real.exp (-‖y‖ ^ 2 / (4 * t)) : ℝ) : ℂ) := by
      rw [Complex.I_sq]
      have harg : (-1 : ℂ) * (‖y‖ : ℂ) ^ 2 / (4 * (t : ℂ)) =
          ((-‖y‖ ^ 2 / (4 * t) : ℝ) : ℂ) := by push_cast; ring
      rw [harg, ← Complex.ofReal_exp]
    rw [h1, h2, ← Complex.ofReal_mul, Complex.ofReal_re]
  rwa [hlhs, hrhs] at hre

private lemma integrable_exp_neg_mul_sq_norm_euc {k : ℕ} {t : ℝ} (ht : 0 < t) :
    Integrable (fun ξ : Euc k => Real.exp (-t * ‖ξ‖ ^ 2)) := by
  have hb : 0 < ((t : ℂ)).re := by simpa using ht
  have hintC :=
    GaussianFourier.integrable_cexp_neg_mul_sq_norm_add_of_euclideanSpace
      (ι := Fin k) (b := (t : ℂ)) hb 0 (0 : Euc k)
  have hre := Complex.reCLM.integrable_comp hintC
  refine hre.congr (Eventually.of_forall fun ξ => ?_)
  change (Complex.exp (-(t : ℂ) * (‖ξ‖ : ℂ) ^ 2 + 0 * (⟪(0 : Euc k), ξ⟫ : ℂ))).re = _
  have : -(t : ℂ) * (‖ξ‖ : ℂ) ^ 2 + 0 * (⟪(0 : Euc k), ξ⟫ : ℂ) =
      ((-t * ‖ξ‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [this, ← Complex.ofReal_exp, Complex.ofReal_re]

private lemma integral_exp_neg_mul_sq_norm_euc {k : ℕ} {t : ℝ} (ht : 0 < t) :
    ∫ ξ : Euc k, Real.exp (-t * ‖ξ‖ ^ 2) = (Real.pi / t) ^ ((k : ℝ) / 2) := by
  simpa using integral_cos_inner_mul_exp_neg_sq_norm ht (0 : Euc k)

private lemma freeKernel_one_eq_heat_integral {k : ℕ} (hk : 1 ≤ k) {E : ℝ}
    (hE : E < Real.pi ^ 2) (y : Euc k) :
    let α := Real.sqrt (Real.pi ^ 2 - E)
    freeKernel k E 1 y =
      (2 * Real.pi) ^ (-(k : ℝ)) *
        ∫ t in Ioi (0 : ℝ),
          (Real.pi / t) ^ ((k : ℝ) / 2) * Real.exp (-‖y‖ ^ 2 / (4 * t)) *
            (Real.exp (-α ^ 2 * t) * (Real.pi ^ 2 * eulerScaledF t)) := by
  intro α
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (by linarith)
  have hα_sq : α ^ 2 = Real.pi ^ 2 - E := Real.sq_sqrt (by linarith)
  set ν : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  set Φ : Euc k × ℝ → ℝ := fun p =>
    Real.cos ⟪y, p.1⟫ * (Real.exp (-(‖p.1‖ ^ 2 - E) * p.2) * rhoInf p.2)
  have hΦ_m : Measurable Φ := by
    have hm1 : Measurable (fun p : Euc k × ℝ =>
        Real.cos ⟪y, p.1⟫ * Real.exp (-(‖p.1‖ ^ 2 - E) * p.2)) :=
      Continuous.measurable (by fun_prop)
    have hm2 : Measurable (fun p : Euc k × ℝ => rhoInf p.2) :=
      rhoInf_measurable.comp measurable_snd
    exact hm1.mul (hm2) |> fun _ => by
      have : Φ = fun p : Euc k × ℝ =>
          (Real.cos ⟪y, p.1⟫ * Real.exp (-(‖p.1‖ ^ 2 - E) * p.2)) * rhoInf p.2 := by
        ext p; dsimp only [Φ]; ring
      rw [this]
      exact hm1.mul hm2
  have hΦ_meas : AEStronglyMeasurable Φ (volume.prod ν) := hΦ_m.aestronglyMeasurable
  -- Show `Φ` is integrable on `volume.prod ν` via `integrable_prod_iff'`
  have hΦ_int : Integrable Φ (volume.prod ν) := by
    rw [integrable_prod_iff' hΦ_meas]
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hgauss := (integrable_exp_neg_mul_sq_norm_euc (k := k) ht).mul_const
        (Real.exp (E * t) * rhoInf t)
      have hslice_m : Measurable (fun ξ : Euc k => Φ (ξ, t)) :=
        hΦ_m.comp (measurable_id.prodMk measurable_const)
      refine Integrable.mono' hgauss hslice_m.aestronglyMeasurable
        (Eventually.of_forall fun ξ => ?_)
      dsimp only [Φ]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
        abs_of_nonneg (rhoInf_nonneg ht)]
      have hcos : |Real.cos ⟪y, ξ⟫| ≤ 1 := Real.abs_cos_le_one _
      have hexp_eq : Real.exp (-(‖ξ‖ ^ 2 - E) * t) =
          Real.exp (-t * ‖ξ‖ ^ 2) * Real.exp (E * t) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp_eq]
      calc
        |Real.cos ⟪y, ξ⟫| * ((Real.exp (-t * ‖ξ‖ ^ 2) * Real.exp (E * t)) * rhoInf t)
            ≤ 1 * ((Real.exp (-t * ‖ξ‖ ^ 2) * Real.exp (E * t)) * rhoInf t) :=
          mul_le_mul_of_nonneg_right hcos
            (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (rhoInf_nonneg ht))
        _ = Real.exp (-t * ‖ξ‖ ^ 2) * (Real.exp (E * t) * rhoInf t) := by ring
    · -- Show `t ↦ ∫ ξ, ‖Φ (ξ, t)‖` is integrable on `Ioi 0`:
      -- Split majorant into `Ioc 0 1` (bounded by constant using `rhoInf_pow_le k`)
      -- and `Ioi 1` (bounded by `const * exp (-α^2 * t)`).
      set M₁ : ℝ := Real.pi ^ ((k : ℝ) / 2) * Real.exp |E| * powConst k
      set M₂ : ℝ := Real.pi ^ ((k : ℝ) / 2) * (2 * Real.pi ^ 2)
      set maj : ℝ → ℝ :=
        (Ioc (0 : ℝ) 1).indicator (fun _ => M₁) +
          (Ioi (1 : ℝ)).indicator (fun t => M₂ * Real.exp (-α ^ 2 * t))
      have hmaj_int : Integrable maj ν := by
        refine Integrable.add ?_ ?_
        · rw [integrable_indicator_iff measurableSet_Ioc]
          refine integrableOn_const (hs := ?_)
          rw [Measure.restrict_apply measurableSet_Ioc,
            Ioc_inter_Ioi, sup_eq_left.mpr le_rfl, Real.volume_Ioc]
          exact ENNReal.ofReal_ne_top
        · rw [integrable_indicator_iff measurableSet_Ioi]
          have hsub : Measure.restrict ν (Ioi (1 : ℝ)) = volume.restrict (Ioi (1 : ℝ)) := by
            rw [Measure.restrict_restrict measurableSet_Ioi, Ioi_inter_Ioi,
              sup_eq_left.mpr (by norm_num)]
          change Integrable (fun t => M₂ * Real.exp (-α ^ 2 * t)) (Measure.restrict ν (Ioi 1))
          rw [hsub]
          exact ((integrableOn_Ioi_exp_neg_mul (by positivity : 0 < α ^ 2)).mono_set
            (Ioi_subset_Ioi zero_le_one)).const_mul M₂
      refine Integrable.mono' hmaj_int
        (hΦ_m.stronglyMeasurable.norm.integral_prod_left'.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      have hint_le :
          ∫ ξ : Euc k, ‖Φ (ξ, t)‖ ≤
            (Real.pi / t) ^ ((k : ℝ) / 2) * (Real.exp (E * t) * rhoInf t) := by
        rw [← integral_exp_neg_mul_sq_norm_euc (k := k) ht, ← integral_mul_const]
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
          ((integrable_exp_neg_mul_sq_norm_euc ht).mul_const _)
          (Eventually.of_forall fun ξ => ?_)
        dsimp only [Φ]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
          abs_of_nonneg (rhoInf_nonneg ht)]
        have hexp_eq : Real.exp (-(‖ξ‖ ^ 2 - E) * t) =
            Real.exp (-t * ‖ξ‖ ^ 2) * Real.exp (E * t) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hexp_eq]
        calc
          |Real.cos ⟪y, ξ⟫| * ((Real.exp (-t * ‖ξ‖ ^ 2) * Real.exp (E * t)) * rhoInf t)
              ≤ 1 * ((Real.exp (-t * ‖ξ‖ ^ 2) * Real.exp (E * t)) * rhoInf t) :=
            mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _)
              (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (rhoInf_nonneg ht))
          _ = Real.exp (-t * ‖ξ‖ ^ 2) * (Real.exp (E * t) * rhoInf t) := by ring
      refine hint_le.trans ?_
      by_cases ht1 : t ≤ 1
      · have hmem1 : t ∈ Ioc (0 : ℝ) 1 := ⟨ht, ht1⟩
        have hmem2 : t ∉ Ioi (1 : ℝ) := not_lt.mpr ht1
        dsimp only [maj, Pi.add_apply]
        rw [indicator_of_mem hmem1, indicator_of_notMem hmem2, add_zero]
        have hrpow : (Real.pi / t) ^ ((k : ℝ) / 2) =
            Real.pi ^ ((k : ℝ) / 2) * t ^ (-(k : ℝ) / 2) := by
          rw [div_eq_mul_inv, Real.mul_rpow Real.pi_pos.le (inv_nonneg.mpr ht.le),
            Real.inv_rpow ht.le, ← Real.rpow_neg ht.le, neg_div]
        have hpow_comb : t ^ (-(k : ℝ) / 2) * t ^ k ≤ 1 := by
          rw [← Real.rpow_natCast t k, ← Real.rpow_add ht]
          have hexp_pos : 0 ≤ -(k : ℝ) / 2 + (k : ℝ) := by
            have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
            linarith
          exact Real.rpow_le_one ht.le ht1 hexp_pos
        have hexpE : Real.exp (E * t) ≤ Real.exp |E| := by
          apply Real.exp_le_exp.mpr
          calc
            E * t ≤ |E * t| := le_abs_self _
            _ = |E| * |t| := abs_mul E t
            _ = |E| * t := by rw [abs_of_pos ht]
            _ ≤ |E| * 1 := mul_le_mul_of_nonneg_left ht1 (abs_nonneg E)
            _ = |E| := mul_one _
        have hrho := rhoInf_pow_le k ht
        rw [hrpow]
        calc
          Real.pi ^ ((k : ℝ) / 2) * t ^ (-(k : ℝ) / 2) * (Real.exp (E * t) * rhoInf t)
              ≤ Real.pi ^ ((k : ℝ) / 2) * t ^ (-(k : ℝ) / 2) *
                  (Real.exp |E| * (powConst k * t ^ k)) := by
                refine mul_le_mul_of_nonneg_left
                  (mul_le_mul hexpE hrho (rhoInf_nonneg ht) (Real.exp_pos _).le)
                  (mul_nonneg (Real.rpow_nonneg Real.pi_pos.le _) (Real.rpow_nonneg ht.le _))
          _ = M₁ * (t ^ (-(k : ℝ) / 2) * t ^ k) := by dsimp only [M₁]; ring
          _ ≤ M₁ * 1 := mul_le_mul_of_nonneg_left hpow_comb
                (mul_nonneg (mul_nonneg (Real.rpow_nonneg Real.pi_pos.le _) (Real.exp_pos _).le)
                  (powConst_nonneg k))
          _ = M₁ := mul_one _
      · have hgt1 : 1 < t := lt_of_not_ge ht1
        have hmem1 : t ∉ Ioc (0 : ℝ) 1 := fun h => ht1 h.2
        have hmem2 : t ∈ Ioi (1 : ℝ) := hgt1
        dsimp only [maj, Pi.add_apply]
        rw [indicator_of_notMem hmem1, indicator_of_mem hmem2, zero_add]
        have hdiv_le : Real.pi / t ≤ Real.pi :=
          div_le_self Real.pi_pos.le hgt1.le
        have hrpow_le : (Real.pi / t) ^ ((k : ℝ) / 2) ≤ Real.pi ^ ((k : ℝ) / 2) :=
          Real.rpow_le_rpow (by positivity) hdiv_le (by positivity)
        have hrho_exp : Real.exp (E * t) * rhoInf t ≤ 2 * Real.pi ^ 2 * Real.exp (-α ^ 2 * t) := by
          calc
            Real.exp (E * t) * rhoInf t
                ≤ Real.exp (E * t) * (2 * Real.pi ^ 2 * Real.exp (-Real.pi ^ 2 * t)) :=
              mul_le_mul_of_nonneg_left (rhoInf_le_two_exp ht) (Real.exp_pos _).le
            _ = 2 * Real.pi ^ 2 * (Real.exp (E * t) * Real.exp (-Real.pi ^ 2 * t)) := by ring
            _ = 2 * Real.pi ^ 2 * Real.exp (-α ^ 2 * t) := by
              rw [← Real.exp_add, hα_sq]; congr 2; ring
        calc
          (Real.pi / t) ^ ((k : ℝ) / 2) * (Real.exp (E * t) * rhoInf t)
              ≤ Real.pi ^ ((k : ℝ) / 2) * (2 * Real.pi ^ 2 * Real.exp (-α ^ 2 * t)) :=
            mul_le_mul hrpow_le hrho_exp
              (mul_nonneg (Real.exp_pos _).le (rhoInf_nonneg ht)) (by positivity)
          _ = M₂ * Real.exp (-α ^ 2 * t) := by dsimp only [M₂]; ring
  -- Apply Fubini (`integral_prod` and `integral_prod_symm`):
  dsimp only [freeKernel]
  congr 1
  have hlhs_fub :
      ∫ ξ : Euc k, Real.cos ⟪y, ξ⟫ * gFunc E 1 ‖ξ‖ = ∫ p, Φ p ∂(volume.prod ν) := by
    rw [integral_prod Φ hΦ_int]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [gFunc_one_eq_integral_rhoInf hE ‖ξ‖, ← integral_const_mul]
  rw [hlhs_fub, integral_prod_symm Φ hΦ_int]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have hinner :
      ∫ ξ : Euc k, Φ (ξ, t) =
        (∫ ξ : Euc k, Real.cos ⟪y, ξ⟫ * Real.exp (-t * ‖ξ‖ ^ 2)) *
          (Real.exp (E * t) * rhoInf t) := by
    rw [← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only [Φ]
    have : Real.exp (-(‖ξ‖ ^ 2 - E) * t) = Real.exp (-t * ‖ξ‖ ^ 2) * Real.exp (E * t) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [this]; ring
  rw [hinner, integral_cos_inner_mul_exp_neg_sq_norm ht y]
  congr 1
  dsimp only [eulerScaledF]
  have hpi : Real.pi ^ 2 ≠ 0 := by positivity
  have hexp_α : Real.exp (-α ^ 2 * t) * Real.exp (Real.pi ^ 2 * t) = Real.exp (E * t) := by
    rw [← Real.exp_add, hα_sq]; congr 1; ring
  calc
    Real.exp (E * t) * rhoInf t
        = (Real.exp (-α ^ 2 * t) * Real.exp (Real.pi ^ 2 * t)) *
            (Real.pi ^ 2 * (rhoInf t / Real.pi ^ 2)) := by
          rw [hexp_α]; field_simp [hpi]
    _ = Real.exp (-α ^ 2 * t) *
          (Real.pi ^ 2 * (Real.exp (Real.pi ^ 2 * t) * (rhoInf t / Real.pi ^ 2))) := by ring

private lemma cosh_sub_one_eq_two_sinh_half_sq (v : ℝ) :
    Real.cosh v - 1 = 2 * Real.sinh (v / 2) ^ 2 := by
  rw [Real.cosh_eq, Real.sinh_eq]
  have h1 : Real.exp (v / 2) ^ 2 = Real.exp v := by
    rw [← Real.exp_natCast_mul]; congr 1; ring
  have h2 : Real.exp (-(v / 2)) ^ 2 = Real.exp (-v) := by
    rw [← Real.exp_natCast_mul]; congr 1; ring
  have h3 : Real.exp (v / 2) * Real.exp (-(v / 2)) = 1 := by
    rw [← Real.exp_add]; simp
  calc
    (Real.exp v + Real.exp (-v)) / 2 - 1
        = (Real.exp (v / 2) ^ 2 - 2 * (Real.exp (v / 2) * Real.exp (-(v / 2))) +
            Real.exp (-(v / 2)) ^ 2) / 2 := by
          rw [h1, h2, h3]; ring
    _ = 2 * ((Real.exp (v / 2) - Real.exp (-(v / 2))) / 2) ^ 2 := by ring

private lemma cosh_sub_one_ge_sq_div_two (v : ℝ) :
    v ^ 2 / 2 ≤ Real.cosh v - 1 := by
  have hsinh_ge : ∀ u : ℝ, 0 ≤ u → u ≤ Real.sinh u := by
    intro u hu
    rcases eq_or_lt_of_le hu with rfl | hu_pos
    · simp
    · set φ : ℝ → ℝ := fun x => Real.sinh x - x
      have hderiv : ∀ x ∈ Ioo 0 u, HasDerivAt φ (Real.cosh x - 1) x := by
        intro x _
        exact (Real.hasDerivAt_sinh x).sub (hasDerivAt_id x)
      obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope φ (fun x => Real.cosh x - 1) hu_pos
        (by fun_prop) hderiv
      have hc_nonneg : 0 ≤ Real.cosh c - 1 := by
        rw [cosh_sub_one_eq_two_sinh_half_sq]
        positivity
      dsimp only [φ] at hc
      rw [Real.sinh_zero, sub_self, sub_zero, sub_zero, eq_div_iff hu_pos.ne'] at hc
      have : 0 ≤ Real.sinh u - u := by nlinarith
      linarith
  have habs : |v / 2| ≤ |Real.sinh (v / 2)| := by
    rcases le_total 0 (v / 2) with h | h
    · rw [abs_of_nonneg h]
      exact (hsinh_ge _ h).trans (le_abs_self _)
    · have hneg : 0 ≤ -(v / 2) := neg_nonneg.mpr h
      rw [abs_of_nonpos h]
      have h1 := hsinh_ge _ hneg
      rw [Real.sinh_neg] at h1
      exact h1.trans (neg_le_abs _)
  have hsq : (v / 2) ^ 2 ≤ Real.sinh (v / 2) ^ 2 := sq_le_sq.mpr habs
  rw [cosh_sub_one_eq_two_sinh_half_sq]
  linarith

private lemma tendsto_cosh_sub_one_div_sq :
    Tendsto (fun v : ℝ => (Real.cosh v - 1) / v ^ 2) (𝓝[≠] 0) (𝓝 (1 / 2 : ℝ)) := by
  have hslope := (Real.hasDerivAt_sinh 0).tendsto_slope_zero
  simp only [zero_add, Real.sinh_zero, sub_zero, Real.cosh_zero, smul_eq_mul] at hslope
  have hhalf_map : Tendsto (fun v : ℝ => v / 2) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h0 : Tendsto (fun v : ℝ => v / 2) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_id.div_const (2 : ℝ)).tendsto (0 : ℝ)
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with v hv
      exact div_ne_zero hv two_ne_zero
  have hcomp := hslope.comp hhalf_map
  have hsq := (hcomp.pow 2).const_mul (1 / 2 : ℝ)
  have hlim : (1 / 2 : ℝ) * (1 : ℝ) ^ 2 = 1 / 2 := by norm_num
  rw [hlim] at hsq
  refine Tendsto.congr' ?_ hsq
  filter_upwards [self_mem_nhdsWithin] with v hv
  dsimp only [Function.comp_def]
  rw [cosh_sub_one_eq_two_sinh_half_sq]
  field_simp [hv]

/-- Section 7 radial kernel asymptotics (`eq:walltail`):
for `k ≥ 1`, `E < π²`, `α = √(π² - E)`, and `γ = (k - 1) / 2`,
there exists a strictly positive constant `c > 0` such that along the first axis `r • e₁`,
`freeKernel k E 1 (r • e₁) / (c * r^{-γ} * exp(-α * r)) → 1` as `r → +∞`. -/
theorem freeKernel_tail_asymptotic {k : ℕ} (hk : 1 ≤ k) {E : ℝ} (hE : E < Real.pi ^ 2) :
    let α := Real.sqrt (Real.pi ^ 2 - E)
    let γ := ((k : ℝ) - 1) / 2
    ∃ c > 0, Tendsto
      (fun r : ℝ =>
        freeKernel k E 1 (r • EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)) /
          (c * r ^ (-γ) * Real.exp (-α * r)))
      atTop (𝓝 1) := by
  intro α γ
  have hα : 0 < α := Real.sqrt_pos.mpr (by linarith)
  set e₁ : Euc k := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  have he₁_norm : ‖e₁‖ = 1 := by
    simp [e₁, PiLp.norm_single]
  set A₀ : ℝ := (2 * Real.pi) ^ (-(k : ℝ)) * Real.pi ^ ((k : ℝ) / 2) *
    Real.pi ^ 2 * (2 * α) ^ ((k : ℝ) / 2 - 1)
  have hA₀_pos : 0 < A₀ := by dsimp only [A₀]; positivity
  set Ig : ℝ := ∫ w : ℝ, 2 * Real.exp (-(α / 2) * w ^ 2)
  have hIg_eq : Ig = 2 * Real.sqrt (Real.pi / (α / 2)) := by
    dsimp only [Ig]
    rw [integral_const_mul, integral_gaussian (α / 2)]
  have hIg_pos : 0 < Ig := by
    rw [hIg_eq]
    positivity
  set c : ℝ := A₀ * Ig
  refine ⟨c, mul_pos hA₀_pos hIg_pos, ?_⟩
  -- Define the rescaled integrand `Ψ r w` for `r > 0`:
  set Ψ : ℝ → ℝ → ℝ := fun r w =>
    Real.exp ((1 - (k : ℝ) / 2) * (w / Real.sqrt r)) *
      Real.exp (-α * r * (Real.cosh (w / Real.sqrt r) - 1)) *
      eulerScaledF ((r / (2 * α)) * Real.exp (w / Real.sqrt r))
  -- Step 1: For `r > 0`, change variables `t = (r / (2 * α)) * exp (w / √r)` in the heat integral:
  have hchange : ∀ᶠ (r : ℝ) in atTop,
      freeKernel k E 1 (r • e₁) / (c * r ^ (-γ) * Real.exp (-α * r)) =
        (∫ w : ℝ, Ψ r w) / Ig := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hsqrt_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
    have hnorm_re1 : ‖r • e₁‖ ^ 2 = r ^ 2 := by
      rw [norm_smul, he₁_norm, mul_one, Real.norm_eq_abs, sq_abs]
    rw [freeKernel_one_eq_heat_integral hk hE (r • e₁), hnorm_re1]
    set g : ℝ → ℝ := fun t =>
      (Real.pi / t) ^ ((k : ℝ) / 2) * Real.exp (-r ^ 2 / (4 * t)) *
        (Real.exp (-α ^ 2 * t) * (Real.pi ^ 2 * eulerScaledF t))
    -- 3-step substitution on `∫ t in Ioi 0, g t`:
    have hb : 0 < r / (2 * α) := by positivity
    have hsub1 : ∫ t in Ioi (0 : ℝ), g t =
        (r / (2 * α)) * ∫ u in Ioi (0 : ℝ), g ((r / (2 * α)) * u) := by
      have := (integral_comp_mul_left_Ioi' g 0 hb).symm
      simpa [mul_zero, smul_eq_mul] using this
    have hsub2 : ∫ u in Ioi (0 : ℝ), g ((r / (2 * α)) * u) =
        ∫ v : ℝ, Real.exp v * g ((r / (2 * α)) * Real.exp v) := by
      simpa [smul_eq_mul] using (integral_comp_exp (fun u => g ((r / (2 * α)) * u))).symm
    have hsub3 : ∫ v : ℝ, Real.exp v * g ((r / (2 * α)) * Real.exp v) =
        (1 / Real.sqrt r) *
          ∫ w : ℝ, Real.exp ((Real.sqrt r)⁻¹ * w) *
            g ((r / (2 * α)) * Real.exp ((Real.sqrt r)⁻¹ * w)) := by
      have := Measure.integral_comp_mul_left
        (fun v : ℝ => Real.exp v * g ((r / (2 * α)) * Real.exp v)) ((Real.sqrt r)⁻¹)
      have habs : |((Real.sqrt r)⁻¹)⁻¹| = Real.sqrt r := by
        rw [inv_inv, abs_of_pos hsqrt_pos]
      rw [habs, smul_eq_mul] at this
      have hmul := congrArg (fun z => (1 / Real.sqrt r) * z) this
      rw [← mul_assoc, one_div_mul_cancel hsqrt_pos.ne', one_mul] at hmul
      exact hmul.symm
    rw [show (∫ t in Ioi (0 : ℝ), (Real.pi / t) ^ ((k : ℝ) / 2) * Real.exp (-r ^ 2 / (4 * t)) *
          (Real.exp (-α ^ 2 * t) * (Real.pi ^ 2 * eulerScaledF t))) =
        ∫ t in Ioi (0 : ℝ), g t from rfl,
      hsub1, hsub2, hsub3]
    -- Match integrand pointwise with `Ψ r w`:
    have hint_eq :
        (2 * Real.pi) ^ (-(k : ℝ)) *
          ((r / (2 * α)) * ((1 / Real.sqrt r) *
            ∫ w : ℝ, Real.exp ((Real.sqrt r)⁻¹ * w) *
              g ((r / (2 * α)) * Real.exp ((Real.sqrt r)⁻¹ * w)))) =
        A₀ * r ^ (-γ) * Real.exp (-α * r) * ∫ w : ℝ, Ψ r w := by
      have hpull :
          (2 * Real.pi) ^ (-(k : ℝ)) *
            ((r / (2 * α)) * ((1 / Real.sqrt r) *
              ∫ w : ℝ, Real.exp ((Real.sqrt r)⁻¹ * w) *
                g ((r / (2 * α)) * Real.exp ((Real.sqrt r)⁻¹ * w)))) =
          ∫ w : ℝ,
            (2 * Real.pi) ^ (-(k : ℝ)) * (r / (2 * α)) * (1 / Real.sqrt r) *
              (Real.exp ((Real.sqrt r)⁻¹ * w) *
                g ((r / (2 * α)) * Real.exp ((Real.sqrt r)⁻¹ * w))) := by
        rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
        congr 1; ext w; ring
      rw [hpull, ← integral_const_mul]
      congr 1; ext w
      set v : ℝ := w / Real.sqrt r
      have hv_eq : (Real.sqrt r)⁻¹ * w = v := by dsimp only [v]; ring
      rw [hv_eq]
      dsimp only [g, Ψ]
      change _ = A₀ * r ^ (-γ) * Real.exp (-α * r) *
        (Real.exp ((1 - (k : ℝ) / 2) * v) * Real.exp (-α * r * (Real.cosh v - 1)) *
          eulerScaledF ((r / (2 * α)) * Real.exp v))
      set t : ℝ := (r / (2 * α)) * Real.exp v
      have ht_pos : 0 < t := by dsimp only [t]; positivity
      -- Factor `(π / t)^(k/2)`:
      have hpit : (Real.pi / t) ^ ((k : ℝ) / 2) =
          Real.pi ^ ((k : ℝ) / 2) * (2 * α) ^ ((k : ℝ) / 2) *
            r ^ (-(k : ℝ) / 2) * Real.exp ((-(k : ℝ) / 2) * v) := by
        have hdiv : Real.pi / t = Real.pi * (2 * α) * r⁻¹ * Real.exp (-v) := by
          dsimp only [t]
          rw [Real.exp_neg]
          field_simp [hr.ne', hα.ne', (Real.exp_pos v).ne']
        rw [hdiv, Real.mul_rpow (by positivity) (Real.exp_pos _).le,
          Real.mul_rpow (by positivity) (inv_nonneg.mpr hr.le),
          Real.mul_rpow Real.pi_pos.le (by positivity),
          Real.inv_rpow hr.le, ← Real.rpow_neg hr.le, neg_div,
          ← Real.exp_mul]
        congr 2; ring
      -- Combine powers of `2 * α`:
      have h2a : (2 * α) ^ (-1 : ℝ) * (2 * α) ^ ((k : ℝ) / 2) = (2 * α) ^ ((k : ℝ) / 2 - 1) := by
        rw [← Real.rpow_add (by positivity)]
        congr 1; ring
      have h2a_inv : (2 * α)⁻¹ = (2 * α) ^ (-1 : ℝ) := (Real.rpow_neg_one (2 * α)).symm
      -- Combine powers of `r`: `r * (1 / √r) * r^(-k/2) = r^(-γ)`
      have hr_comb : r * (1 / Real.sqrt r) * r ^ (-(k : ℝ) / 2) = r ^ (-γ) := by
        have h1 : (1 / Real.sqrt r) = r ^ (-1 / 2 : ℝ) := by
          rw [one_div, Real.sqrt_eq_rpow, ← Real.rpow_neg hr.le]
          norm_num
        calc
          r * (1 / Real.sqrt r) * r ^ (-(k : ℝ) / 2)
              = r ^ (1 : ℝ) * r ^ (-1 / 2 : ℝ) * r ^ (-(k : ℝ) / 2) := by
                rw [h1, Real.rpow_one]
          _ = r ^ (-γ) := by
                rw [← Real.rpow_add hr, ← Real.rpow_add hr]
                congr 1; dsimp only [γ]; ring
      -- Combine `exp v * exp (-(k/2) * v) = exp ((1 - k/2) * v)`:
      have hexp_v : Real.exp v * Real.exp ((-(k : ℝ) / 2) * v) =
          Real.exp ((1 - (k : ℝ) / 2) * v) := by
        rw [← Real.exp_add]; congr 1; ring
      -- Combine `-r^2 / (4 * t) + (-α^2 * t) = -α * r + (-α * r * (cosh v - 1))`:
      have hexp_cosh :
          Real.exp (-r ^ 2 / (4 * t)) * Real.exp (-α ^ 2 * t) =
            Real.exp (-α * r) * Real.exp (-α * r * (Real.cosh v - 1)) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        dsimp only [t]
        rw [Real.cosh_eq, Real.exp_neg]
        have hexp_ne : Real.exp v ≠ 0 := (Real.exp_pos v).ne'
        field_simp [hr.ne', hα.ne', hexp_ne]
        ring
      rw [hpit]
      have hlhs_group :
          (2 * Real.pi) ^ (-(k : ℝ)) * (r / (2 * α)) * (1 / Real.sqrt r) *
              (Real.exp v *
                (Real.pi ^ ((k : ℝ) / 2) * (2 * α) ^ ((k : ℝ) / 2) *
                  r ^ (-(k : ℝ) / 2) * Real.exp ((-(k : ℝ) / 2) * v) *
                  Real.exp (-r ^ 2 / (4 * t)) *
                  (Real.exp (-α ^ 2 * t) * (Real.pi ^ 2 * eulerScaledF t)))) =
            (2 * Real.pi) ^ (-(k : ℝ)) * Real.pi ^ ((k : ℝ) / 2) * Real.pi ^ 2 *
              ((2 * α)⁻¹ * (2 * α) ^ ((k : ℝ) / 2)) *
              (r * (1 / Real.sqrt r) * r ^ (-(k : ℝ) / 2)) *
              (Real.exp v * Real.exp ((-(k : ℝ) / 2) * v)) *
              (Real.exp (-r ^ 2 / (4 * t)) * Real.exp (-α ^ 2 * t)) *
              eulerScaledF t := by
        ring
      rw [hlhs_group, h2a_inv, h2a, hr_comb, hexp_v, hexp_cosh]
      dsimp only [A₀]
      ring
    rw [hint_eq]
    have hden_ne : A₀ * r ^ (-γ) * Real.exp (-α * r) ≠ 0 := by
      have : 0 < r ^ (-γ) := Real.rpow_pos_of_pos hr _
      positivity
    dsimp only [c]
    have : A₀ * Ig * r ^ (-γ) * Real.exp (-α * r) =
        (A₀ * r ^ (-γ) * Real.exp (-α * r)) * Ig := by ring
    rw [this, mul_div_mul_left _ _ hden_ne]
  -- Step 2: Dominated convergence for `∫ w : ℝ, Ψ r w → Ig` as `r → +∞`:
  set β : ℝ := |1 - (k : ℝ) / 2|
  set B : ℝ → ℝ := fun w => 2 * Real.exp (β ^ 2 / α) * Real.exp (-(α / 4) * w ^ 2)
  have hB_int : Integrable B :=
    (integrable_exp_neg_mul_sq (by positivity : 0 < α / 4)).const_mul _
  have htend_Ψ : Tendsto (fun r : ℝ => ∫ w : ℝ, Ψ r w) atTop (𝓝 Ig) := by
    dsimp only [Ig]
    refine tendsto_integral_filter_of_dominated_convergence B
      ?_ ?_ hB_int ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with r _
      dsimp only [Ψ]
      refine ((Continuous.measurable (by fun_prop)).mul ?_).aestronglyMeasurable
      exact eulerScaledF_measurable.comp (Continuous.measurable (by fun_prop))
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
      refine Eventually.of_forall fun w => ?_
      have hr : 0 < r := by linarith
      have hsqrt1 : 1 ≤ Real.sqrt r := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt hr1
      have ht_pos : 0 < (r / (2 * α)) * Real.exp (w / Real.sqrt r) := by positivity
      have hf_b := eulerScaledF_bounds ht_pos
      dsimp only [Ψ]
      rw [Real.norm_of_nonneg
        (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) hf_b.1)]
      have hexp1 :
          (1 - (k : ℝ) / 2) * (w / Real.sqrt r) ≤ β * |w| := by
        calc
          (1 - (k : ℝ) / 2) * (w / Real.sqrt r)
              ≤ |(1 - (k : ℝ) / 2) * (w / Real.sqrt r)| := le_abs_self _
          _ = β * (|w| / Real.sqrt r) := by
            dsimp only [β]
            rw [abs_mul, abs_div, abs_of_pos (by linarith : 0 < Real.sqrt r)]
          _ ≤ β * |w| := by
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            exact div_le_self (abs_nonneg w) hsqrt1
      have hexp2 :
          w ^ 2 / 2 ≤ r * (Real.cosh (w / Real.sqrt r) - 1) := by
        have h1 := cosh_sub_one_ge_sq_div_two (w / Real.sqrt r)
        have h2 := mul_le_mul_of_nonneg_left h1 hr.le
        have h3 : r * ((w / Real.sqrt r) ^ 2 / 2) = w ^ 2 / 2 := by
          rw [div_pow, Real.sq_sqrt hr.le]
          field_simp [hr.ne']
        linarith
      have hquad :
          β * |w| - α * (w ^ 2 / 2) ≤ β ^ 2 / α - (α / 4) * w ^ 2 := by
        have hsq : 0 ≤ (α / 4) * (|w| - 2 * β / α) ^ 2 := by positivity
        have hexpand :
            (β ^ 2 / α - (α / 4) * w ^ 2) - (β * |w| - α * (w ^ 2 / 2)) =
              (α / 4) * (|w| - 2 * β / α) ^ 2 := by
          have hα_ne : α ≠ 0 := hα.ne'
          rw [← sq_abs w]
          field_simp [hα_ne]
          ring
        linarith
      calc
        Real.exp ((1 - (k : ℝ) / 2) * (w / Real.sqrt r)) *
            Real.exp (-α * r * (Real.cosh (w / Real.sqrt r) - 1)) *
            eulerScaledF ((r / (2 * α)) * Real.exp (w / Real.sqrt r))
            ≤ Real.exp ((1 - (k : ℝ) / 2) * (w / Real.sqrt r)) *
                Real.exp (-α * r * (Real.cosh (w / Real.sqrt r) - 1)) * 2 :=
          mul_le_mul_of_nonneg_left hf_b.2 (by positivity)
        _ = 2 * Real.exp ((1 - (k : ℝ) / 2) * (w / Real.sqrt r) -
              α * (r * (Real.cosh (w / Real.sqrt r) - 1))) := by
          rw [mul_comm _ 2, ← Real.exp_add]
          congr 1; congr 1; ring
        _ ≤ 2 * Real.exp (β * |w| - α * (w ^ 2 / 2)) := by
          gcongr
        _ ≤ 2 * Real.exp (β ^ 2 / α - (α / 4) * w ^ 2) := by
          gcongr
        _ = B w := by
          dsimp only [B]
          rw [sub_eq_add_neg, Real.exp_add, neg_mul]
          ring
    · -- Pointwise limit `Ψ r w → 2 * exp (-(α / 2) * w ^ 2)` for every `w : ℝ`:
      refine Eventually.of_forall fun w => ?_
      have hsqrt_atTop : Tendsto Real.sqrt atTop atTop := by
        rw [Filter.tendsto_atTop_atTop]
        intro b
        refine ⟨max 0 b ^ 2, fun r hr => ?_⟩
        calc
          b ≤ max 0 b := le_max_right 0 b
          _ = Real.sqrt (max 0 b ^ 2) := (Real.sqrt_sq (le_max_left 0 b)).symm
          _ ≤ Real.sqrt r := Real.sqrt_le_sqrt hr
      have hv0 : Tendsto (fun r : ℝ => w / Real.sqrt r) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using
          (tendsto_inv_atTop_zero.comp hsqrt_atTop).const_mul w
      have hfac1 :
          Tendsto (fun r : ℝ => Real.exp ((1 - (k : ℝ) / 2) * (w / Real.sqrt r)))
            atTop (𝓝 1) := by
        have hmul0 : Tendsto (fun r : ℝ => (1 - (k : ℝ) / 2) * (w / Real.sqrt r)) atTop (𝓝 0) := by
          simpa using hv0.const_mul (1 - (k : ℝ) / 2)
        have := (Real.continuous_exp.tendsto 0).comp hmul0
        simpa [Function.comp_def] using this
      have hfac2 :
          Tendsto (fun r : ℝ => Real.exp (-α * r * (Real.cosh (w / Real.sqrt r) - 1)))
            atTop (𝓝 (Real.exp (-(α / 2) * w ^ 2))) := by
        by_cases hw : w = 0
        · subst hw
          simp
        · have hv_nhdsWithin :
              Tendsto (fun r : ℝ => w / Real.sqrt r) atTop (𝓝[≠] 0) := by
            refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hv0 ?_
            filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
            exact div_ne_zero hw (Real.sqrt_pos.mpr hr).ne'
          have hcosh_lim := (tendsto_cosh_sub_one_div_sq.comp hv_nhdsWithin).const_mul (-α * w ^ 2)
          have hrew : ∀ᶠ (r : ℝ) in atTop,
              -α * r * (Real.cosh (w / Real.sqrt r) - 1) =
                (-α * w ^ 2) * ((Real.cosh (w / Real.sqrt r) - 1) / (w / Real.sqrt r) ^ 2) := by
            filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
            have hsr : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
            rw [div_pow, Real.sq_sqrt hr.le]
            field_simp [hw, hr.ne']
          have hexp_lim :
              Tendsto (fun r : ℝ => -α * r * (Real.cosh (w / Real.sqrt r) - 1))
                atTop (𝓝 (-(α / 2) * w ^ 2)) := by
            refine Tendsto.congr' (EventuallyEq.symm hrew) ?_
            dsimp only [Function.comp_def] at hcosh_lim
            have hlim_eq : (-α * w ^ 2) * (1 / 2 : ℝ) = -(α / 2) * w ^ 2 := by ring
            rwa [hlim_eq] at hcosh_lim
          have := (Real.continuous_exp.tendsto _).comp hexp_lim
          simpa [Function.comp_def] using this
      have hfac3 :
          Tendsto (fun r : ℝ => eulerScaledF ((r / (2 * α)) * Real.exp (w / Real.sqrt r)))
            atTop (𝓝 2) := by
        have harg : Tendsto (fun r : ℝ => (r / (2 * α)) * Real.exp (w / Real.sqrt r))
            atTop atTop := by
          have h1 : Tendsto (fun r : ℝ => r / (2 * α)) atTop atTop := by
            simpa [div_eq_inv_mul] using
              Tendsto.const_mul_atTop (inv_pos.mpr (by positivity : 0 < 2 * α)) tendsto_id
          have h2 : Tendsto (fun r : ℝ => Real.exp (w / Real.sqrt r)) atTop (𝓝 1) := by
            have := (Real.continuous_exp.tendsto 0).comp hv0
            simpa [Function.comp_def] using this
          exact Tendsto.atTop_mul_pos zero_lt_one h1 h2
        exact tendsto_eulerScaledF_atTop.comp harg
      have hprod := (hfac1.mul hfac2).mul hfac3
      convert hprod using 2
      ring
  have hdiv := htend_Ψ.div_const Ig
  rw [div_self hIg_pos.ne'] at hdiv
  exact Tendsto.congr' (EventuallyEq.symm hchange) hdiv

/-! ### Section 4: Proof of `cube_riemann_sum_tendsto` -/

private lemma gFunc_scale {E l : ℝ} (hl : 0 < l) (r : ℝ) :
    gFunc E l r = l⁻¹ * gFunc (l ^ 2 * E) 1 (l * r) := by
  dsimp only [gFunc]
  have hlt_iff : (l * r) ^ 2 < l ^ 2 * E ↔ r ^ 2 < E := by
    rw [mul_pow]
    exact mul_lt_mul_iff_right₀ (by positivity : 0 < l ^ 2)
  have heq_iff : (l * r) ^ 2 = l ^ 2 * E ↔ r ^ 2 = E := by
    rw [mul_pow]
    exact mul_right_inj' (by positivity : l ^ 2 ≠ 0)
  by_cases hlt : r ^ 2 < E
  · have hlt' : (l * r) ^ 2 < l ^ 2 * E := hlt_iff.mpr hlt
    simp only [hlt, hlt', ↓reduceIte, one_mul]
    have hsqrt : Real.sqrt (l ^ 2 * E - (l * r) ^ 2) = l * Real.sqrt (E - r ^ 2) := by
      rw [show l ^ 2 * E - (l * r) ^ 2 = l ^ 2 * (E - r ^ 2) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq hl.le]
    rw [hsqrt]
    field_simp [hl.ne']
  · have hlt' : ¬ (l * r) ^ 2 < l ^ 2 * E := fun h => hlt (hlt_iff.mp h)
    simp only [hlt, hlt', ↓reduceIte]
    by_cases heq : r ^ 2 = E
    · have heq' : (l * r) ^ 2 = l ^ 2 * E := heq_iff.mpr heq
      simp only [heq, heq', ↓reduceIte]
      field_simp [hl.ne']
    · have heq' : ¬ (l * r) ^ 2 = l ^ 2 * E := fun h => heq (heq_iff.mp h)
      simp only [heq, heq', ↓reduceIte, one_mul]
      have hsqrt : Real.sqrt ((l * r) ^ 2 - l ^ 2 * E) = l * Real.sqrt (r ^ 2 - E) := by
        rw [show (l * r) ^ 2 - l ^ 2 * E = l ^ 2 * (r ^ 2 - E) by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_sq hl.le]
      rw [hsqrt]
      field_simp [hl.ne']

private lemma gFunc_pos {E l : ℝ} (hl : 0 < l) (hE : E < Real.pi ^ 2 / l ^ 2) (r : ℝ) :
    0 < gFunc E l r := by
  have hlE : l ^ 2 * E < Real.pi ^ 2 := by
    rwa [lt_div_iff₀' (by positivity : 0 < l ^ 2)] at hE
  rw [gFunc_scale hl r]
  refine mul_pos (inv_pos.mpr hl) ?_
  set s := l * r
  dsimp only [gFunc]
  by_cases hlt : s ^ 2 < l ^ 2 * E
  · simp only [hlt, ↓reduceIte, one_mul]
    have hz_pos : 0 < Real.sqrt (l ^ 2 * E - s ^ 2) := Real.sqrt_pos.mpr (by linarith)
    have hz_lt : Real.sqrt (l ^ 2 * E - s ^ 2) < Real.pi := by
      rw [← Real.sqrt_sq Real.pi_pos.le]
      exact Real.sqrt_lt_sqrt (by linarith) (by linarith [sq_nonneg s])
    exact div_pos hz_pos (Real.sin_pos_of_pos_of_lt_pi hz_pos hz_lt)
  · simp only [hlt, ↓reduceIte]
    by_cases heq : s ^ 2 = l ^ 2 * E
    · simp only [heq, ↓reduceIte]; norm_num
    · simp only [heq, ↓reduceIte, one_mul]
      have hgt : l ^ 2 * E < s ^ 2 := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
      have hu_pos : 0 < Real.sqrt (s ^ 2 - l ^ 2 * E) := Real.sqrt_pos.mpr (by linarith)
      exact div_pos hu_pos (Real.sinh_pos_iff.mpr hu_pos)

private lemma gFunc_continuous {E l : ℝ} (hl : 0 < l) (hE : E < Real.pi ^ 2 / l ^ 2) :
    Continuous (gFunc E l) := by
  have hlE : l ^ 2 * E < Real.pi ^ 2 := by
    rwa [lt_div_iff₀' (by positivity : 0 < l ^ 2)] at hE
  have hcont1 : Continuous (gFunc (l ^ 2 * E) 1) := by
    rw [continuous_iff_continuousAt]
    intro r₀
    have hfun : gFunc (l ^ 2 * E) 1 = fun r : ℝ =>
        ∫ t in Ioi (0 : ℝ), Real.exp (-(r ^ 2 - l ^ 2 * E) * t) * rhoInf t :=
      funext (gFunc_one_eq_integral_rhoInf hlE)
    rw [hfun, ContinuousAt]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun t => 2 * Real.pi ^ 2 * Real.exp (-(Real.pi ^ 2 - l ^ 2 * E) * t))
      ?_ ?_
      ((integrableOn_Ioi_exp_neg_mul (by linarith)).const_mul _)
      ?_
    · exact Eventually.of_forall fun r =>
        (((Continuous.measurable (by fun_prop)).mul rhoInf_measurable).aestronglyMeasurable)
    · refine Eventually.of_forall fun r => ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (rhoInf_nonneg ht))]
      calc
        Real.exp (-(r ^ 2 - l ^ 2 * E) * t) * rhoInf t
            ≤ Real.exp (-(r ^ 2 - l ^ 2 * E) * t) *
                (2 * Real.pi ^ 2 * Real.exp (-Real.pi ^ 2 * t)) :=
          mul_le_mul_of_nonneg_left (rhoInf_le_two_exp ht) (Real.exp_pos _).le
        _ = 2 * Real.pi ^ 2 * Real.exp (-(r ^ 2 + (Real.pi ^ 2 - l ^ 2 * E)) * t) := by
          rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
        _ ≤ 2 * Real.pi ^ 2 * Real.exp (-(Real.pi ^ 2 - l ^ 2 * E) * t) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          have ht0 : 0 < t := ht
          nlinarith [sq_nonneg r]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      exact ((Continuous.continuousAt (by fun_prop)).tendsto).mul_const _
  have hscale : gFunc E l = fun r => l⁻¹ * gFunc (l ^ 2 * E) 1 (l * r) :=
    funext (gFunc_scale hl)
  rw [hscale]
  exact continuous_const.mul (hcont1.comp (continuous_const.mul continuous_id))

private lemma gFunc_antitoneOn_Ici {E l : ℝ} (hl : 0 < l) (hE : E < Real.pi ^ 2 / l ^ 2) :
    AntitoneOn (gFunc E l) (Ici 0) := by
  have hlE : l ^ 2 * E < Real.pi ^ 2 := by
    rwa [lt_div_iff₀' (by positivity : 0 < l ^ 2)] at hE
  intro r₁ hr₁ r₂ hr₂ hr₁₂
  rw [gFunc_scale hl r₁, gFunc_scale hl r₂]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hl.le)
  rw [gFunc_one_eq_integral_rhoInf hlE (l * r₁), gFunc_one_eq_integral_rhoInf hlE (l * r₂)]
  have hint : ∀ s : ℝ,
      IntegrableOn (fun t : ℝ => Real.exp (-(s ^ 2 - l ^ 2 * E) * t) * rhoInf t) (Ioi 0) := by
    intro s
    refine Integrable.mono'
      ((integrableOn_Ioi_exp_neg_mul (by linarith : 0 < Real.pi ^ 2 - l ^ 2 * E)).const_mul
        (2 * Real.pi ^ 2))
      (((Continuous.measurable (by fun_prop)).mul rhoInf_measurable).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (rhoInf_nonneg ht))]
    calc
      Real.exp (-(s ^ 2 - l ^ 2 * E) * t) * rhoInf t
          ≤ Real.exp (-(s ^ 2 - l ^ 2 * E) * t) *
              (2 * Real.pi ^ 2 * Real.exp (-Real.pi ^ 2 * t)) :=
        mul_le_mul_of_nonneg_left (rhoInf_le_two_exp ht) (Real.exp_pos _).le
      _ = 2 * Real.pi ^ 2 * Real.exp (-(s ^ 2 + (Real.pi ^ 2 - l ^ 2 * E)) * t) := by
        rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
      _ ≤ 2 * Real.pi ^ 2 * Real.exp (-(Real.pi ^ 2 - l ^ 2 * E) * t) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        have ht0 : 0 < t := ht
        nlinarith [sq_nonneg s]
  refine setIntegral_mono_on (hint (l * r₂)) (hint (l * r₁)) measurableSet_Ioi fun t ht => ?_
  refine mul_le_mul_of_nonneg_right ?_ (rhoInf_nonneg ht)
  apply Real.exp_le_exp.mpr
  have hlr : (l * r₁) ^ 2 ≤ (l * r₂) ^ 2 := by
    have h1 : 0 ≤ l * r₁ := mul_nonneg hl.le hr₁
    have h2 : l * r₁ ≤ l * r₂ := mul_le_mul_of_nonneg_left hr₁₂ hl.le
    nlinarith
  nlinarith [ht.le]

private lemma gFunc_exp_decay {E l : ℝ} (hl : 0 < l) (hE : E < Real.pi ^ 2 / l ^ 2) :
    ∃ C > 0, ∀ r : ℝ, 0 ≤ r → gFunc E l r ≤ C * Real.exp (-(l / 2) * r) := by
  have hlE : l ^ 2 * E < Real.pi ^ 2 := by
    rwa [lt_div_iff₀' (by positivity : 0 < l ^ 2)] at hE
  -- First prove for `gFunc E' 1 s` with `s ≥ 0`:
  set E' := l ^ 2 * E
  set s₀ : ℝ := max 2 (2 * Real.sqrt (max E' 0) + 2)
  set C₁ : ℝ := max (gFunc E' 1 0 * Real.exp (s₀ / 2)) 16 + 1
  have hC₁_pos : 0 < C₁ := by
    have := gFunc_pos zero_lt_one (by simpa using hlE) 0
    dsimp only [C₁]; positivity
  have h1 : ∀ s : ℝ, 0 ≤ s → gFunc E' 1 s ≤ C₁ * Real.exp (-s / 2) := by
    intro s hs
    by_cases hle : s ≤ s₀
    · have hmono := gFunc_antitoneOn_Ici zero_lt_one (by simpa using hlE)
        (le_rfl : (0 : ℝ) ∈ Ici 0) hs hs
      have hexp : 1 ≤ Real.exp (s₀ / 2) * Real.exp (-s / 2) := by
        rw [← Real.exp_add, Real.one_le_exp_iff]
        linarith
      calc
        gFunc E' 1 s ≤ gFunc E' 1 0 := hmono
        _ ≤ gFunc E' 1 0 * (Real.exp (s₀ / 2) * Real.exp (-s / 2)) :=
          le_mul_of_one_le_right (gFunc_pos zero_lt_one (by simpa using hlE) 0).le hexp
        _ = (gFunc E' 1 0 * Real.exp (s₀ / 2)) * Real.exp (-s / 2) := by ring
        _ ≤ C₁ * Real.exp (-s / 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          dsimp only [C₁]
          linarith [le_max_left (gFunc E' 1 0 * Real.exp (s₀ / 2)) 16]
    · have hgt_s₀ : s₀ < s := lt_of_not_ge hle
      have hs_ge2 : (2 : ℝ) < s := lt_of_le_of_lt (le_max_left _ _) hgt_s₀
      have hs_half : 2 * Real.sqrt (max E' 0) + 2 < s := lt_of_le_of_lt (le_max_right _ _) hgt_s₀
      have hE'_le : E' ≤ (s / 2) ^ 2 := by
        have h1' : Real.sqrt (max E' 0) < s / 2 := by linarith
        have h2' : max E' 0 ≤ (s / 2) ^ 2 := by
          nlinarith [Real.sqrt_nonneg (max E' 0), Real.sq_sqrt (le_max_right E' 0)]
        exact (le_max_left E' 0).trans h2'
      have hE'_lt : E' < s ^ 2 := by nlinarith
      dsimp only [gFunc]
      have hnot_lt : ¬ s ^ 2 < E' := not_lt.mpr hE'_lt.le
      have hnot_eq : ¬ s ^ 2 = E' := hE'_lt.ne'
      simp only [hnot_lt, hnot_eq, ↓reduceIte, one_mul]
      set u : ℝ := Real.sqrt (s ^ 2 - E')
      have hu_ge : (3 / 4 : ℝ) * s ≤ u := by
        have hsq : ((3 / 4 : ℝ) * s) ^ 2 ≤ s ^ 2 - E' := by nlinarith
        rw [← Real.sqrt_sq (by positivity : 0 ≤ (3 / 4 : ℝ) * s)]
        exact Real.sqrt_le_sqrt hsq
      have hu_ge1 : (1 : ℝ) ≤ u := by linarith
      have hu_pos : 0 < u := by linarith
      -- For `u ≥ 1`, `sinh u ≥ exp u / 4` and `u ≤ 4 * exp (u / 3)`:
      have hsinh_lb : Real.exp u / 4 ≤ Real.sinh u := by
        rw [Real.sinh_eq]
        have h1' : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have h2' : (2 : ℝ) ≤ Real.exp u := by
          have := Real.add_one_le_exp u
          linarith
        linarith
      have hu_ub : u ≤ 4 * Real.exp (u / 3) := by
        have := Real.add_one_le_exp (u / 3)
        linarith
      have hquot : u / Real.sinh u ≤ 16 * Real.exp (-(2 / 3 : ℝ) * u) := by
        calc
          u / Real.sinh u ≤ (4 * Real.exp (u / 3)) / (Real.exp u / 4) :=
            div_le_div₀ (by positivity) hu_ub (by positivity) hsinh_lb
          _ = 16 * (Real.exp (u / 3) / Real.exp u) := by field_simp [(Real.exp_pos u).ne']; ring
          _ = 16 * Real.exp (-(2 / 3 : ℝ) * u) := by
            rw [← Real.exp_sub]; congr 2; ring
      have hexp_u : Real.exp (-(2 / 3 : ℝ) * u) ≤ Real.exp (-s / 2) := by
        apply Real.exp_le_exp.mpr
        linarith
      have h16_le : (16 : ℝ) ≤ C₁ := by
        dsimp only [C₁]
        linarith [le_max_right (gFunc E' 1 0 * Real.exp (s₀ / 2)) 16]
      calc
        u / Real.sinh u ≤ 16 * Real.exp (-(2 / 3 : ℝ) * u) := hquot
        _ ≤ 16 * Real.exp (-s / 2) := mul_le_mul_of_nonneg_left hexp_u (by norm_num)
        _ ≤ C₁ * Real.exp (-s / 2) := mul_le_mul_of_nonneg_right h16_le (Real.exp_pos _).le
  refine ⟨l⁻¹ * C₁, by positivity, fun r hr => ?_⟩
  rw [gFunc_scale hl r]
  calc
    l⁻¹ * gFunc E' 1 (l * r)
        ≤ l⁻¹ * (C₁ * Real.exp (-(l * r) / 2)) :=
      mul_le_mul_of_nonneg_left (h1 (l * r) (mul_nonneg hl.le hr)) (inv_nonneg.mpr hl.le)
    _ = (l⁻¹ * C₁) * Real.exp (-(l / 2) * r) := by
      rw [← mul_assoc]
      congr 2; ring

/-- Coordinate sign-flip linear isometry equivalence on `Euc k`. -/
private def signFlipEuc {k : ℕ} (ε : Fin k → Bool) : Euc k ≃ₗᵢ[ℝ] Euc k := by
  let f : Euc k →ₗ[ℝ] Euc k :=
    { toFun := fun x => WithLp.toLp 2 fun i => if ε i then x i else -x i
      map_add' := fun x y => by
        ext i; simp only [PiLp.add_apply]; split_ifs <;> ring
      map_smul' := fun c x => by
        ext i; simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]
        split_ifs <;> ring }
  refine
    { toLinearEquiv := LinearEquiv.ofInvolutive f fun x => by
        ext i
        change (if ε i then (if ε i then x i else -x i) else -(if ε i then x i else -x i)) = x i
        cases ε i <;> simp
      norm_map' := fun x => by
        simp only [EuclideanSpace.norm_eq]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        change ‖if ε i then x i else -x i‖ ^ 2 = ‖x i‖ ^ 2
        cases ε i <;> simp }

/-- Section 5 Riemann-sum sharpness limit on expanding cubes `(0, R)^k`:
for `k ≥ 1`, `l > 0`, `E < π² / l²`, and `q > 0`,
`R^{-k} ∑_{j ∈ ℕ_+^k} g_l(π ‖j‖ / R)^q → freeSchattenConst k E l q` as `R → +∞`. -/
theorem cube_riemann_sum_tendsto {k : ℕ} (hk : 1 ≤ k) {l E q : ℝ}
    (hl : 0 < l) (hE : E < Real.pi ^ 2 / l ^ 2) (hq : 0 < q) :
    Tendsto
      (fun R : ℝ =>
        R ^ (-(k : ℝ)) *
          ∑' j : Fin k → ℕ,
            (gFunc E l (Real.pi * Real.sqrt (∑ i : Fin k, ((j i + 1 : ℕ) : ℝ) ^ 2) / R)) ^ q)
      atTop (𝓝 (freeSchattenConst k E l q)) := by
  have _ := hk
  have hg_cont := gFunc_continuous hl hE
  have hg_anti := gFunc_antitoneOn_Ici hl hE
  obtain ⟨C₀, hC₀_pos, hg_decay⟩ := gFunc_exp_decay hl hE
  -- Positive open orthant in `Fin k → ℝ`:
  set P : Set (Fin k → ℝ) := Set.pi univ fun _ : Fin k => Ioi (0 : ℝ)
  have hP_meas : MeasurableSet P :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ioi
  -- Limit function and step function on `Fin k → ℝ`:
  set limFn : (Fin k → ℝ) → ℝ :=
    P.indicator fun x =>
      (gFunc E l (Real.pi * Real.sqrt (∑ i : Fin k, (x i) ^ 2))) ^ q
  set stepFn : ℝ → (Fin k → ℝ) → ℝ := fun R =>
    P.indicator fun x =>
      (gFunc E l (Real.pi * Real.sqrt (∑ i : Fin k, ((Nat.ceil (R * x i) : ℕ) : ℝ) ^ 2) / R)) ^ q
  -- Step 1: Integrability of `limFn` on `Fin k → ℝ` via product exponential majorant:
  have hlim_meas : Measurable limFn := by
    refine Measurable.indicator ?_ hP_meas
    have h1 : Continuous (fun x : Fin k → ℝ =>
        gFunc E l (Real.pi * Real.sqrt (∑ i : Fin k, (x i) ^ 2))) :=
      hg_cont.comp (by fun_prop)
    exact (h1.measurable).pow_const q
  have hlim_int : Integrable limFn := by
    set α₁ : ℝ := (l * q * Real.pi) / (2 * Real.sqrt (k : ℝ))
    have hα₁_pos : 0 < α₁ := by
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      dsimp only [α₁]; positivity
    -- 1D integrable function `t ↦ C₀ ^ (q / k) * exp (-α₁ * |t|)`:
    have h1d_int : Integrable (fun t : ℝ => Real.exp (-α₁ * |t|)) := by
      have hIoi := integrableOn_Ioi_exp_neg_mul hα₁_pos
      have hIic : IntegrableOn (fun t : ℝ => Real.exp (-α₁ * (-t))) (Iic 0) := by
        have hneg := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
          (MeasurableEquiv.neg ℝ).measurableEmbedding (f := fun t : ℝ => Real.exp (-α₁ * t))
          (s := Ici 0)
        have hpre : Neg.neg ⁻¹' Ici (0 : ℝ) = Iic (0 : ℝ) := by
          ext t; simp
        rw [hpre] at hneg
        exact hneg.mpr (hIoi.congr_set_ae Ioi_ae_eq_Ici.symm)
      rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
      refine IntegrableOn.union ?_ ?_
      · refine hIic.congr_fun (fun t ht => ?_) measurableSet_Iic
        simp [abs_of_nonpos ht]
      · refine hIoi.congr_fun (fun t ht => ?_) measurableSet_Ioi
        simp [abs_of_pos ht]
    have hprod_int :
        Integrable (fun x : Fin k → ℝ => C₀ ^ q * ∏ i : Fin k, Real.exp (-α₁ * |x i|)) :=
      (Integrable.fintype_prod (f := fun (_ : Fin k) (t : ℝ) => Real.exp (-α₁ * |t|))
        fun _ => h1d_int).const_mul (C₀ ^ q)
    refine Integrable.mono' hprod_int hlim_meas.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    dsimp only [limFn]
    by_cases hx : x ∈ P
    · rw [indicator_of_mem hx]
      have hg_pos := gFunc_pos hl hE (Real.pi * Real.sqrt (∑ i : Fin k, (x i) ^ 2))
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hg_pos.le q)]
      -- Cauchy-Schwarz: `∑ |x i| ≤ √k * √(∑ (x i)^2)`:
      have hcs : ∑ i : Fin k, |x i| ≤ Real.sqrt (k : ℝ) * Real.sqrt (∑ i : Fin k, (x i) ^ 2) := by
        have hsq_le : (∑ i : Fin k, |x i|) ^ 2 ≤ (k : ℝ) * ∑ i : Fin k, (x i) ^ 2 := by
          have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k))
            (fun _ => (1 : ℝ)) (fun i => |x i|)
          simpa [sq_abs] using this
        rw [← Real.sqrt_mul (Nat.cast_nonneg k),
          ← Real.sqrt_sq (Finset.sum_nonneg fun i _ => abs_nonneg (x i))]
        exact Real.sqrt_le_sqrt hsq_le
      have hdecay := hg_decay (Real.pi * Real.sqrt (∑ i : Fin k, (x i) ^ 2)) (by positivity)
      have hrpow_le :
          (gFunc E l (Real.pi * Real.sqrt (∑ i : Fin k, (x i) ^ 2))) ^ q ≤
            C₀ ^ q * Real.exp (-(l * q * Real.pi / 2) * Real.sqrt (∑ i : Fin k, (x i) ^ 2)) := by
        calc
          (gFunc E l (Real.pi * Real.sqrt (∑ i : Fin k, (x i) ^ 2))) ^ q
              ≤ (C₀ * Real.exp (-(l / 2) * (Real.pi * Real.sqrt (∑ i : Fin k, (x i) ^ 2)))) ^ q :=
            Real.rpow_le_rpow hg_pos.le hdecay hq.le
          _ = C₀ ^ q *
                (Real.exp (-(l / 2) * (Real.pi * Real.sqrt (∑ i : Fin k, (x i) ^ 2)))) ^ q :=
            Real.mul_rpow hC₀_pos.le (Real.exp_pos _).le
          _ = C₀ ^ q * Real.exp (-(l * q * Real.pi / 2) * Real.sqrt (∑ i : Fin k, (x i) ^ 2)) := by
            rw [← Real.exp_mul]; congr 2; ring
      have hexp_sum :
          Real.exp (-(l * q * Real.pi / 2) * Real.sqrt (∑ i : Fin k, (x i) ^ 2)) ≤
            ∏ i : Fin k, Real.exp (-α₁ * |x i|) := by
        rw [← Real.exp_sum]
        apply Real.exp_le_exp.mpr
        have hsum_neg : ∑ i : Fin k, (-α₁ * |x i|) = -α₁ * ∑ i : Fin k, |x i| := by
          rw [← Finset.mul_sum]
        rw [hsum_neg]
        have hk_sqrt_pos : 0 < Real.sqrt (k : ℝ) :=
          Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < k))
        have hmul := mul_le_mul_of_nonneg_left hcs hα₁_pos.le
        have hα_simp :
            α₁ * (Real.sqrt (k : ℝ) * Real.sqrt (∑ i : Fin k, (x i) ^ 2)) =
              (l * q * Real.pi / 2) * Real.sqrt (∑ i : Fin k, (x i) ^ 2) := by
          dsimp only [α₁]
          field_simp [hk_sqrt_pos.ne']
        linarith
      exact hrpow_le.trans (mul_le_mul_of_nonneg_left hexp_sum (by positivity))
    · rw [indicator_of_notMem hx, norm_zero]
      exact mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
  -- Step 2: Measurability and pointwise domination `0 ≤ stepFn R x ≤ limFn x` for `R > 0`:
  have hmeas_ceil : Measurable (Nat.ceil : ℝ → ℕ) := by
    have hsingle : ∀ n : ℕ, MeasurableSet ((Nat.ceil : ℝ → ℕ) ⁻¹' {n}) := by
      intro n
      by_cases hn0 : n = 0
      · subst hn0
        have hpre : (Nat.ceil : ℝ → ℕ) ⁻¹' {0} = Iic (0 : ℝ) := by
          ext t; simp
        rw [hpre]; exact measurableSet_Iic
      · have hpre : (Nat.ceil : ℝ → ℕ) ⁻¹' {n} = Ioc (((n - 1 : ℕ) : ℝ)) (n : ℝ) := by
          ext t
          simp only [mem_preimage, mem_singleton_iff, mem_Ioc, Nat.ceil_eq_iff hn0]
        rw [hpre]; exact measurableSet_Ioc
    intro s _
    have hbi : (Nat.ceil : ℝ → ℕ) ⁻¹' s = ⋃ n ∈ s, (Nat.ceil : ℝ → ℕ) ⁻¹' {n} := by
      ext t; simp
    rw [hbi]
    exact MeasurableSet.biUnion (Set.to_countable s) fun n _ => hsingle n
  have hstep_meas : ∀ R : ℝ, Measurable (stepFn R) := by
    intro R
    refine Measurable.indicator ?_ hP_meas
    have hceil : ∀ i : Fin k, Measurable (fun x : Fin k → ℝ => ((Nat.ceil (R * x i) : ℕ) : ℝ)) := by
      intro i
      exact measurable_from_nat.comp (hmeas_ceil.comp
        (measurable_const.mul (measurable_pi_apply i)))
    have hsum : Measurable (fun x : Fin k → ℝ =>
        ∑ i : Fin k, ((Nat.ceil (R * x i) : ℕ) : ℝ) ^ 2) :=
      Finset.measurable_sum _ fun i _ => (hceil i).pow_const 2
    exact (hg_cont.measurable.comp
      ((measurable_const.mul (Real.continuous_sqrt.measurable.comp hsum)).div_const R)).pow_const q
  have hstep_le : ∀ {R : ℝ}, 0 < R → ∀ x : Fin k → ℝ,
      0 ≤ stepFn R x ∧ stepFn R x ≤ limFn x := by
    intro R hR x
    dsimp only [stepFn, limFn]
    by_cases hx : x ∈ P
    · rw [indicator_of_mem hx, indicator_of_mem hx]
      have hg_pos := gFunc_pos hl hE
        (Real.pi * Real.sqrt (∑ i : Fin k, ((Nat.ceil (R * x i) : ℕ) : ℝ) ^ 2) / R)
      refine ⟨Real.rpow_nonneg hg_pos.le q, ?_⟩
      refine Real.rpow_le_rpow hg_pos.le ?_ hq.le
      refine hg_anti (show (0 : ℝ) ≤ _ by positivity) (show (0 : ℝ) ≤ _ by positivity) ?_
      have hsq : ∑ i : Fin k, (x i) ^ 2 ≤
          ∑ i : Fin k, (((Nat.ceil (R * x i) : ℕ) : ℝ) / R) ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hxi : 0 < x i := hx i (mem_univ i)
        have hle : x i ≤ ((Nat.ceil (R * x i) : ℕ) : ℝ) / R := by
          rw [le_div_iff₀ hR]
          simpa [mul_comm] using Nat.le_ceil (R * x i)
        exact sq_le_sq' (by linarith) hle
      have hsqrt_div :
          Real.sqrt (∑ i : Fin k, (((Nat.ceil (R * x i) : ℕ) : ℝ) / R) ^ 2) =
            Real.sqrt (∑ i : Fin k, ((Nat.ceil (R * x i) : ℕ) : ℝ) ^ 2) / R := by
        have hrew : ∑ i : Fin k, (((Nat.ceil (R * x i) : ℕ) : ℝ) / R) ^ 2 =
            (∑ i : Fin k, ((Nat.ceil (R * x i) : ℕ) : ℝ) ^ 2) / R ^ 2 := by
          simp_rw [div_pow, ← Finset.sum_div]
        rw [hrew, Real.sqrt_div (Finset.sum_nonneg fun _ _ => sq_nonneg _),
          Real.sqrt_sq hR.le]
      rw [mul_div_assoc, ← hsqrt_div]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsq) Real.pi_pos.le
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]
      exact ⟨le_rfl, le_rfl⟩
  -- Step 3: For `R > 0`, `∫ x, stepFn R x = R^(-k) * ∑' j : Fin k → ℕ, ...`:
  have hstep_integral : ∀ {R : ℝ}, 0 < R →
      ∫ x : Fin k → ℝ, stepFn R x =
        R ^ (-(k : ℝ)) *
          ∑' j : Fin k → ℕ,
            (gFunc E l (Real.pi * Real.sqrt (∑ i : Fin k, ((j i + 1 : ℕ) : ℝ) ^ 2) / R)) ^ q := by
    intro R hR
    set B : (Fin k → ℕ) → Set (Fin k → ℝ) := fun j =>
      Set.pi univ fun i : Fin k => Ioc ((j i : ℝ) / R) (((j i : ℝ) + 1) / R)
    have hB_meas : ∀ j, MeasurableSet (B j) := fun j =>
      MeasurableSet.univ_pi fun _ => measurableSet_Ioc
    have hB_disj : Pairwise fun j₁ j₂ => Disjoint (B j₁) (B j₂) := by
      intro j₁ j₂ hj
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      apply hj
      ext i
      have h1 := hx₁ i (mem_univ i)
      have h2 := hx₂ i (mem_univ i)
      rw [mem_Ioc, div_lt_iff₀ hR, le_div_iff₀ hR] at h1 h2
      have hlt1 : (j₁ i : ℝ) < (j₂ i : ℝ) + 1 := by linarith
      have hlt2 : (j₂ i : ℝ) < (j₁ i : ℝ) + 1 := by linarith
      have hn1 : j₁ i < j₂ i + 1 := by exact_mod_cast hlt1
      have hn2 : j₂ i < j₁ i + 1 := by exact_mod_cast hlt2
      omega
    have hB_union : (⋃ j : Fin k → ℕ, B j) = P := by
      ext x
      simp only [mem_iUnion, B, P, mem_univ_pi, mem_Ioc, mem_Ioi]
      constructor
      · rintro ⟨j, hj⟩ i
        exact lt_of_le_of_lt (by positivity : 0 ≤ (j i : ℝ) / R) (hj i).1
      · intro hx
        refine ⟨fun i => Nat.ceil (R * x i) - 1, fun i => ?_⟩
        have hRx : 0 < R * x i := mul_pos hR (hx i)
        have hpos : 1 ≤ Nat.ceil (R * x i) := Nat.ceil_pos.mpr hRx
        have hcast : ((Nat.ceil (R * x i) - 1 : ℕ) : ℝ) + 1 = (Nat.ceil (R * x i) : ℝ) := by
          exact_mod_cast Nat.sub_add_cancel hpos
        constructor
        · rw [div_lt_iff₀ hR]
          have hlt := Nat.ceil_lt_add_one hRx.le
          linarith
        · rw [le_div_iff₀ hR, hcast]
          simpa [mul_comm] using Nat.le_ceil (R * x i)
    have hstep_intR : Integrable (stepFn R) := by
      refine Integrable.mono' hlim_int (hstep_meas R).aestronglyMeasurable
        (Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (hstep_le hR x).1]
      exact (hstep_le hR x).2
    have hind : ∫ x : Fin k → ℝ, stepFn R x = ∫ x in P, stepFn R x := by
      dsimp only [stepFn]
      rw [← integral_indicator hP_meas, indicator_indicator, inter_self]
    rw [hind, ← hB_union, integral_iUnion hB_meas hB_disj hstep_intR.integrableOn]
    rw [← tsum_mul_left]
    congr 1; ext j
    have hconst_on_B :
        ∀ x ∈ B j,
          stepFn R x =
            (gFunc E l (Real.pi * Real.sqrt (∑ i : Fin k, ((j i + 1 : ℕ) : ℝ) ^ 2) / R)) ^ q := by
      intro x hx
      have hxP : x ∈ P := by
        rw [← hB_union]; exact mem_iUnion.mpr ⟨j, hx⟩
      dsimp only [stepFn]
      rw [indicator_of_mem hxP]
      have hceil_eq : ∀ i : Fin k, Nat.ceil (R * x i) = j i + 1 := by
        intro i
        have hi := hx i (mem_univ i)
        rw [mem_Ioc, div_lt_iff₀ hR, le_div_iff₀ hR] at hi
        rw [Nat.ceil_eq_iff (Nat.succ_ne_zero _)]
        push_cast
        exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
      simp_rw [hceil_eq]
    rw [setIntegral_congr_fun (hB_meas j) hconst_on_B, setIntegral_const, smul_eq_mul,
      Measure.real]
    congr 1
    have ha_le_b : (fun i : Fin k => (j i : ℝ) / R) ≤ fun i : Fin k => ((j i : ℝ) + 1) / R := by
      intro i
      exact div_le_div_of_nonneg_right (by linarith) hR.le
    dsimp only [B]
    rw [Real.volume_pi_Ioc_toReal ha_le_b]
    have hdiff : ∀ i : Fin k, ((j i : ℝ) + 1) / R - (j i : ℝ) / R = R⁻¹ := by
      intro i
      rw [← sub_div, add_sub_cancel_left, one_div]
    simp_rw [hdiff, Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow,
      ← Real.rpow_natCast R k, ← Real.rpow_neg hR.le]
  -- Step 4: Dominated convergence `∫ x, stepFn R x → ∫ x, limFn x` as `R → +∞`:
  have htend_step :
      Tendsto (fun R : ℝ => ∫ x : Fin k → ℝ, stepFn R x) atTop (𝓝 (∫ x : Fin k → ℝ, limFn x)) := by
    refine tendsto_integral_filter_of_dominated_convergence limFn
      ?_ ?_ hlim_int ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R _
      exact (hstep_meas R).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      refine Eventually.of_forall fun x => ?_
      rw [Real.norm_of_nonneg (hstep_le hR x).1]
      exact (hstep_le hR x).2
    · refine Eventually.of_forall fun x => ?_
      dsimp only [stepFn, limFn]
      by_cases hx : x ∈ P
      · rw [indicator_of_mem hx]
        simp_rw [indicator_of_mem hx]
        have hcoord : ∀ i : Fin k,
            Tendsto (fun R : ℝ => ((Nat.ceil (R * x i) : ℕ) : ℝ) / R) atTop (𝓝 (x i)) := by
          intro i
          have hxi : 0 < x i := hx i (mem_univ i)
          have hlo : ∀ᶠ R : ℝ in atTop, x i ≤ ((Nat.ceil (R * x i) : ℕ) : ℝ) / R := by
            filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
            rw [le_div_iff₀ hR]
            simpa [mul_comm] using Nat.le_ceil (R * x i)
          have hhi : ∀ᶠ R : ℝ in atTop, ((Nat.ceil (R * x i) : ℕ) : ℝ) / R ≤ x i + R⁻¹ := by
            filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
            have hRx : 0 ≤ R * x i := mul_nonneg hR.le hxi.le
            have hlt := (Nat.ceil_lt_add_one hRx).le
            rw [div_le_iff₀ hR]
            calc
              ((Nat.ceil (R * x i) : ℕ) : ℝ) ≤ R * x i + 1 := hlt
              _ = (x i + R⁻¹) * R := by field_simp [hR.ne']
          have hup : Tendsto (fun R : ℝ => x i + R⁻¹) atTop (𝓝 (x i)) := by
            simpa using (tendsto_const_nhds (x := x i)).add tendsto_inv_atTop_zero
          exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup hlo hhi
        have hsum_lim :
            Tendsto
              (fun R : ℝ => ∑ i : Fin k, (((Nat.ceil (R * x i) : ℕ) : ℝ) / R) ^ 2)
              atTop (𝓝 (∑ i : Fin k, (x i) ^ 2)) :=
          tendsto_finsetSum _ fun i _ => (hcoord i).pow 2
        have harg_lim :
            Tendsto
              (fun R : ℝ =>
                Real.pi * Real.sqrt (∑ i : Fin k, ((Nat.ceil (R * x i) : ℕ) : ℝ) ^ 2) / R)
              atTop (𝓝 (Real.pi * Real.sqrt (∑ i : Fin k, (x i) ^ 2))) := by
          have hrew : ∀ᶠ R : ℝ in atTop,
              Real.pi * Real.sqrt (∑ i : Fin k, ((Nat.ceil (R * x i) : ℕ) : ℝ) ^ 2) / R =
                Real.pi * Real.sqrt (∑ i : Fin k, (((Nat.ceil (R * x i) : ℕ) : ℝ) / R) ^ 2) := by
            filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
            have h1 : ∑ i : Fin k, (((Nat.ceil (R * x i) : ℕ) : ℝ) / R) ^ 2 =
                (∑ i : Fin k, ((Nat.ceil (R * x i) : ℕ) : ℝ) ^ 2) / R ^ 2 := by
              simp_rw [div_pow, ← Finset.sum_div]
            rw [h1, Real.sqrt_div (Finset.sum_nonneg fun _ _ => sq_nonneg _),
              Real.sqrt_sq hR.le, mul_div_assoc]
          have hsqrt_lim :
              Tendsto
                (fun R : ℝ => Real.sqrt (∑ i : Fin k, (((Nat.ceil (R * x i) : ℕ) : ℝ) / R) ^ 2))
                atTop (𝓝 (Real.sqrt (∑ i : Fin k, (x i) ^ 2))) := by
            have := (Real.continuous_sqrt.tendsto _).comp hsum_lim
            simpa [Function.comp_def] using this
          exact Tendsto.congr' (EventuallyEq.symm hrew) (hsqrt_lim.const_mul Real.pi)
        have hg_lim :
            Tendsto
              (fun R : ℝ =>
                gFunc E l
                  (Real.pi * Real.sqrt (∑ i : Fin k, ((Nat.ceil (R * x i) : ℕ) : ℝ) ^ 2) / R))
              atTop (𝓝 (gFunc E l (Real.pi * Real.sqrt (∑ i : Fin k, (x i) ^ 2)))) := by
          have := (hg_cont.tendsto _).comp harg_lim
          simpa [Function.comp_def] using this
        have hg_pos0 := gFunc_pos hl hE (Real.pi * Real.sqrt (∑ i : Fin k, (x i) ^ 2))
        exact hg_lim.rpow (tendsto_const_nhds (x := q)) (Or.inl hg_pos0.ne')
      · simp [indicator_of_notMem hx]
  -- Step 5: Identify `∫ x : Fin k → ℝ, limFn x = freeSchattenConst k E l q`:
  have hlim_eq : ∫ x : Fin k → ℝ, limFn x = freeSchattenConst k E l q := by
    -- Push `Fin k → ℝ` to `Euc k`:
    set fEuc : Euc k → ℝ := fun x => (gFunc E l ‖Real.pi • x‖) ^ q
    set PEuc : Set (Euc k) := {x : Euc k | ∀ i : Fin k, 0 < x i}
    have hPEuc_open : IsOpen PEuc := by
      have : PEuc = ⋂ i : Fin k, (fun x : Euc k => x i) ⁻¹' Ioi (0 : ℝ) := by
        ext x; simp [PEuc]
      rw [this]
      exact isOpen_iInter_of_finite fun i => isOpen_Ioi.preimage (PiLp.continuous_apply 2 _ i)
    have hPEuc_meas : MeasurableSet PEuc := hPEuc_open.measurableSet
    have htoLp_eq :
        ∫ x : Fin k → ℝ, limFn x = ∫ x in PEuc, fEuc x := by
      rw [← integral_indicator hPEuc_meas]
      rw [← (PiLp.volume_preserving_toLp (Fin k)).integral_comp
        (MeasurableEquiv.toLp 2 (Fin k → ℝ)).measurableEmbedding]
      congr 1; ext x
      dsimp only [Function.comp_def, limFn, fEuc]
      have hmem_iff : WithLp.toLp 2 x ∈ PEuc ↔ x ∈ P := by
        simp [PEuc, P]
      by_cases hx : x ∈ P
      · have hx' : WithLp.toLp 2 x ∈ PEuc := hmem_iff.mpr hx
        rw [indicator_of_mem hx, indicator_of_mem hx']
        congr 2
        rw [norm_smul, Real.norm_of_nonneg Real.pi_pos.le, EuclideanSpace.norm_eq]
        simp [Real.norm_eq_abs, sq_abs]
      · have hx' : WithLp.toLp 2 x ∉ PEuc := fun h => hx (hmem_iff.mp h)
        rw [indicator_of_notMem hx, indicator_of_notMem hx']
    -- Notice `fEuc` is integrable on `Euc k` (each of the `2^k` sign-flipped orthants has the same
    -- integrable restriction, and their complement has volume `0`):
    set O : (Fin k → Bool) → Set (Euc k) := fun ε =>
      {x : Euc k | ∀ i : Fin k, if ε i then 0 < x i else x i < 0}
    have hO_meas : ∀ ε, MeasurableSet (O ε) := by
      intro ε
      have : O ε = ⋂ i : Fin k, (fun x : Euc k => x i) ⁻¹'
          (if ε i then Ioi (0 : ℝ) else Iio (0 : ℝ)) := by
        ext x
        dsimp only [O]
        simp only [mem_iInter, mem_preimage]
        change (∀ i : Fin k, if ε i then 0 < x i else x i < 0) ↔ _
        refine forall_congr' fun i => ?_
        cases ε i <;> simp
      rw [this]
      refine (isOpen_iInter_of_finite fun i => ?_).measurableSet
      refine IsOpen.preimage (PiLp.continuous_apply 2 _ i) ?_
      cases ε i <;> simp [isOpen_Ioi, isOpen_Iio]
    have hO_disj : Pairwise fun ε₁ ε₂ => Disjoint (O ε₁) (O ε₂) := by
      intro ε₁ ε₂ hne
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      apply hne
      ext i
      have h1 := hx₁ i
      have h2 := hx₂ i
      cases hε₁ : ε₁ i <;> cases hε₂ : ε₂ i
      · rfl
      · simp [hε₁, hε₂] at h1 h2; linarith
      · simp [hε₁, hε₂] at h1 h2; linarith
      · rfl
    have hO_preimage : ∀ ε, signFlipEuc ε ⁻¹' O ε = PEuc := by
      intro ε
      ext x
      change (∀ i : Fin k, if ε i then 0 < (signFlipEuc ε x) i else (signFlipEuc ε x) i < 0) ↔
        ∀ i : Fin k, 0 < x i
      refine forall_congr' fun i => ?_
      change (if ε i then 0 < (if ε i then x i else -x i) else
        (if ε i then x i else -x i) < 0) ↔ 0 < x i
      cases ε i <;> simp
    have hfEuc_PEuc_int : IntegrableOn fEuc PEuc := by
      rw [← integrable_indicator_iff hPEuc_meas]
      have h1 := ((PiLp.volume_preserving_toLp (Fin k)).integrable_comp_emb
        (MeasurableEquiv.toLp 2 (Fin k → ℝ)).measurableEmbedding
        (g := PEuc.indicator fEuc)).mp
      apply h1
      refine hlim_int.congr (Eventually.of_forall fun x => ?_)
      dsimp only [Function.comp_def, limFn, fEuc]
      have hmem_iff : WithLp.toLp 2 x ∈ PEuc ↔ x ∈ P := by simp [PEuc, P]
      by_cases hx : x ∈ P
      · rw [indicator_of_mem hx, indicator_of_mem (hmem_iff.mpr hx)]
        congr 2
        rw [norm_smul, Real.norm_of_nonneg Real.pi_pos.le, EuclideanSpace.norm_eq]
        simp [Real.norm_eq_abs, sq_abs]
      · rw [indicator_of_notMem hx, indicator_of_notMem (fun h => hx (hmem_iff.mp h))]
    have hfEuc_O_int : ∀ ε, IntegrableOn fEuc (O ε) := by
      intro ε
      have hmp := (signFlipEuc ε).measurePreserving
      have hemb := (signFlipEuc ε).toHomeomorph.measurableEmbedding
      have hcomp : ((fEuc ∘ signFlipEuc ε) : Euc k → ℝ) = fEuc := by
        ext x
        dsimp only [Function.comp_def, fEuc]
        rw [← (signFlipEuc ε).map_smul, (signFlipEuc ε).norm_map]
      have := (hmp.integrableOn_comp_preimage hemb (f := fEuc) (s := O ε)).mp
      rw [hcomp, hO_preimage ε] at this
      exact this hfEuc_PEuc_int
    have hO_integral_eq : ∀ ε, ∫ x in O ε, fEuc x = ∫ x in PEuc, fEuc x := by
      intro ε
      have hmp := (signFlipEuc ε).measurePreserving
      have hemb := (signFlipEuc ε).toHomeomorph.measurableEmbedding
      rw [← hmp.setIntegral_preimage_emb hemb fEuc (O ε), hO_preimage ε]
      refine setIntegral_congr_fun hPEuc_meas fun x _ => ?_
      dsimp only [fEuc]
      rw [← (signFlipEuc ε).map_smul, (signFlipEuc ε).norm_map]
    -- Show `(⋃ ε, O ε)ᶜ` has volume zero:
    have hcompl_null : volume ((⋃ ε : Fin k → Bool, O ε)ᶜ) = 0 := by
      have hsub : (⋃ ε : Fin k → Bool, O ε)ᶜ ⊆
          ⋃ i : Fin k, (fun x : Euc k => x i) ⁻¹' {(0 : ℝ)} := by
        intro x hx
        simp only [mem_compl_iff, mem_iUnion, not_exists] at hx
        by_contra hnot
        simp only [mem_iUnion, mem_preimage, mem_singleton_iff, not_exists] at hnot
        refine hx (fun i => decide (0 < x i)) fun i => ?_
        by_cases hpos : 0 < x i
        · simp [hpos]
        · have hne := hnot i
          have hlt : x i < 0 := lt_of_le_of_ne (not_lt.mp hpos) hne
          simp [hpos, hlt]
      refine measure_mono_null hsub (measure_iUnion_null fun i => ?_)
      rw [← (PiLp.volume_preserving_toLp (Fin k)).measure_preimage
        ((isClosed_singleton.preimage (PiLp.continuous_apply 2 _ i)).measurableSet.nullMeasurableSet)]
      have hpre : (@WithLp.toLp 2 (Fin k → ℝ)) ⁻¹' ((fun x : Euc k => x i) ⁻¹' {(0 : ℝ)}) =
          Set.pi univ fun j : Fin k => if j = i then {(0 : ℝ)} else univ := by
        ext x
        simp only [mem_preimage, mem_singleton_iff, mem_univ_pi]
        constructor
        · intro hx j
          split_ifs with hj
          · subst hj; simp [hx]
          · trivial
        · intro hx
          have := hx i
          simpa using this
      rw [hpre, volume_pi_pi]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp
    have hae_union : (⋃ ε : Fin k → Bool, O ε) =ᵐ[volume] (univ : Set (Euc k)) := by
      rw [ae_eq_univ]
      exact hcompl_null
    have huniv_eq : ∫ x : Euc k, fEuc x = (2 : ℝ) ^ k * ∫ x in PEuc, fEuc x := by
      rw [← MeasureTheory.setIntegral_univ,
        ← setIntegral_congr_set hae_union,
        integral_iUnion_fintype hO_meas hO_disj hfEuc_O_int]
      simp_rw [hO_integral_eq, Finset.sum_const, Finset.card_univ, Fintype.card_pi,
        Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat]
    -- Apply Haar dilation `x ↦ π • x` on `Euc k`:
    have hdil :
        ∫ x : Euc k, fEuc x =
          (Real.pi ^ k)⁻¹ * ∫ ξ : Euc k, (gFunc E l ‖ξ‖) ^ q := by
      dsimp only [fEuc]
      have h := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure (Euc k)))
        (fun ξ : Euc k => (gFunc E l ‖ξ‖) ^ q) Real.pi (hR := Real.pi_pos.le)
      have hfin : Module.finrank ℝ (Euc k) = k := by
        simp [Euc]
      rw [hfin, smul_eq_mul] at h
      exact h
    rw [htoLp_eq]
    have h2k_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
    have hpeuc_val :
        ∫ x in PEuc, fEuc x =
          ((2 : ℝ) ^ k)⁻¹ * ((Real.pi ^ k)⁻¹ * ∫ ξ : Euc k, (gFunc E l ‖ξ‖) ^ q) := by
      rw [← hdil, huniv_eq, inv_mul_cancel_left₀ h2k_ne]
    rw [hpeuc_val, ← mul_assoc]
    dsimp only [freeSchattenConst]
    congr 1
    rw [← mul_inv, ← mul_pow, ← Real.rpow_natCast (2 * Real.pi) k,
      ← Real.rpow_neg (by positivity : 0 ≤ 2 * Real.pi)]
  rw [← hlim_eq]
  refine Tendsto.congr' ?_ htend_step
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  exact hstep_integral hR

end SlabTransmission.EulerTail
end
