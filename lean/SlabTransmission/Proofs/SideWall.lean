-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SlabTransmission.Defs.Statements
public import SlabTransmission.Proofs.EulerTail
public import SlabTransmission.Proofs.BadMatrix
public import SlabTransmission.Proofs.EndOperators
public import SlabTransmission.Proofs.BoxPairing
public import SlabTransmission.Proofs.BoxFreeLimit
public import SlabTransmission.Proofs.EndComparison
public import SlabTransmission.Proofs.EndPositivity
public import SlabTransmission.Proofs.FreeSlab
public import SlabTransmission.Proofs.SingularValuesBasic
public import SlabTransmission.Proofs.SingularValuesFinDim
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

open MeasureTheory Set Filter Topology Real Matrix Classical
open scoped ENNReal ContDiff RealInnerProductSpace FourierTransform

noncomputable section

namespace SlabTransmission.SideWall

open SlabTransmission.EulerTail SlabTransmission.BadMatrix
open SlabTransmission.EndOperators SlabTransmission.BoxPairing
open SlabTransmission.BoxEigenbasis SlabTransmission.BoxFreeLimit
open SlabTransmission.EndComparison SlabTransmission.EndPositivity
open SlabTransmission.FreeSlab SlabTransmission.SingularValuesBasic
open SlabTransmission.SingularValuesFinDim

/-! ## Section 1: Radiality, Exponential Decay, and Fourier Inversion for `freeKernel` -/

private lemma continuous_finset_sum_loc {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    convert h1.add h2 using 1; ext x; simp [Finset.sum_insert ha]

private lemma continuous_finset_prod_loc {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∏ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    convert h1.mul h2 using 1; ext x; simp [Finset.prod_insert ha]

private lemma finset_prod_le_prod_loc {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private lemma finset_prod_le_one_loc {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 := hf1 a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => hf1 i (Finset.mem_insert_of_mem hi))
    have hnn : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => hf0 i (Finset.mem_insert_of_mem hi)
    nlinarith [hf0 a (Finset.mem_insert_self a s)]

private lemma integral_finset_sum_loc {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  have hint : ∀ t : Finset ι, (∀ i ∈ t, Integrable (f i) μ) → Integrable (fun x => ∑ i ∈ t, f i x) μ := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; simp
    | @insert b t hb iht =>
      intro ht
      exact ((ht b (Finset.mem_insert_self b t)).add
        (iht fun i hi => ht i (Finset.mem_insert_of_mem hi))).congr
          (.of_forall fun x => by simp [Finset.sum_insert hb])
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := hint s (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [heq, integral_add h1 h2, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha]

private lemma tendsto_finset_sum_loc {α ι : Type*} {l : Filter α}
    (s : Finset ι) (f : ι → α → ℝ) (g : ι → ℝ) (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, g i)) := by
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    simpa [Finset.sum_insert ha] using h1.add h2

/-- Sign-flip linear isometry equivalence on `Euc k`. -/
private def signFlip {k : ℕ} (ε : Fin k → Bool) : Euc k ≃ₗᵢ[ℝ] Euc k := by
  let f : Euc k →ₗ[ℝ] Euc k :=
    { toFun := fun x => WithLp.toLp 2 fun i => if ε i then x i else -x i
      map_add' := fun x y => by ext i; simp only [PiLp.add_apply]; split_ifs <;> ring
      map_smul' := fun c x => by
        ext i; simp only [PiLp.smul_apply, RingHom.id_apply, smul_eq_mul]; split_ifs <;> ring }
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

@[simp]
private lemma signFlip_apply {k : ℕ} (ε : Fin k → Bool) (x : Euc k) (i : Fin k) :
    (signFlip ε x) i = if ε i then x i else -x i := rfl

/-- `freeKernel` is invariant under every orthogonal transformation `U : Euc k ≃ₗᵢ[ℝ] Euc k`. -/
private lemma freeKernel_comp_isometry {k : ℕ} (E l : ℝ)
    (U : Euc k ≃ₗᵢ[ℝ] Euc k) (y : Euc k) :
    freeKernel k E l (U y) = freeKernel k E l y := by
  unfold freeKernel
  congr 1
  have hmp := U.measurePreserving
  have hemb := U.toHomeomorph.measurableEmbedding
  rw [← hmp.integral_comp hemb (fun ξ : Euc k => Real.cos ⟪U y, ξ⟫ * gFunc E l ‖ξ‖)]
  congr 1; ext ξ
  simp [U.inner_map_map, U.norm_map]

private lemma freeKernel_signFlip {k : ℕ} (E l : ℝ) (ε : Fin k → Bool) (y : Euc k) :
    freeKernel k E l (signFlip ε y) = freeKernel k E l y :=
  freeKernel_comp_isometry E l (signFlip ε) y

private def householderFun {k : ℕ} (v z : Euc k) : Euc k :=
  z - ((2 * ⟪v, z⟫) / ‖v‖ ^ 2) • v

/-- Householder reflection across the hyperplane orthogonal to a nonzero vector `v`. -/
private def householderReflection {k : ℕ} (v : Euc k) (hv : v ≠ 0) : Euc k ≃ₗᵢ[ℝ] Euc k where
  toFun := householderFun v
  invFun := householderFun v
  map_add' := fun a b => by
    unfold householderFun
    rw [inner_add_right, mul_add, add_div, add_smul]; abel
  map_smul' := fun c a => by
    unfold householderFun
    simp only [RingHom.id_apply]
    have hcoef : (2 * ⟪v, c • a⟫) / ‖v‖ ^ 2 = c * ((2 * ⟪v, a⟫) / ‖v‖ ^ 2) := by
      rw [real_inner_smul_right]; ring
    rw [hcoef, mul_smul, ← smul_sub]
  left_inv := fun z => by
    have hv2_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    unfold householderFun
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have h1 : 2 * (⟪v, z⟫ - 2 * ⟪v, z⟫ / ‖v‖ ^ 2 * ‖v‖ ^ 2) / ‖v‖ ^ 2 = -(2 * ⟪v, z⟫ / ‖v‖ ^ 2) := by
      field_simp [hv2_pos.ne']; ring
    rw [h1, neg_smul, sub_neg_eq_add, sub_add_cancel]
  right_inv := fun z => by
    have hv2_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    unfold householderFun
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have h1 : 2 * (⟪v, z⟫ - 2 * ⟪v, z⟫ / ‖v‖ ^ 2 * ‖v‖ ^ 2) / ‖v‖ ^ 2 = -(2 * ⟪v, z⟫ / ‖v‖ ^ 2) := by
      field_simp [hv2_pos.ne']; ring
    rw [h1, neg_smul, sub_neg_eq_add, sub_add_cancel]
  norm_map' := fun z => by
    have hv2_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    have hsq : ‖householderFun v z‖ ^ 2 = ‖z‖ ^ 2 := by
      unfold householderFun
      set c : ℝ := (2 * ⟪v, z⟫) / ‖v‖ ^ 2
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_smul_right, show ⟪z, v⟫ = ⟪v, z⟫ from real_inner_comm v z]
      have hcancel : c ^ 2 * ‖v‖ ^ 2 = 2 * (c * ⟪v, z⟫) := by
        dsimp only [c]; field_simp [hv2_pos.ne']
      linarith
    change ‖householderFun v z‖ = ‖z‖
    nlinarith [norm_nonneg (householderFun v z), norm_nonneg z]

/-- Householder reflection sending `‖y‖ • e₁` to `y` (when `y ≠ ‖y‖ • e₁`). -/
private lemma exists_isometry_norm_smul_e1 {k : ℕ} (hk : 1 ≤ k) (y : Euc k) :
    ∃ U : Euc k ≃ₗᵢ[ℝ] Euc k, U (‖y‖ • EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)) = y := by
  set e₁ : Euc k := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  set x : Euc k := ‖y‖ • e₁
  have he₁ : ‖e₁‖ = 1 := by simp [e₁, PiLp.norm_single]
  have hx_norm : ‖x‖ = ‖y‖ := by
    rw [norm_smul, Real.norm_of_nonneg (norm_nonneg y), he₁, mul_one]
  by_cases hxy : x = y
  · exact ⟨LinearIsometryEquiv.refl ℝ (Euc k), hxy⟩
  · have hv_ne : x - y ≠ 0 := sub_ne_zero.mpr hxy
    have hv2_pos : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
    refine ⟨householderReflection (x - y) hv_ne, ?_⟩
    change x - ((2 * ⟪x - y, x⟫) / ‖x - y‖ ^ 2) • (x - y) = y
    have hvx : 2 * ⟪x - y, x⟫ = ‖x - y‖ ^ 2 := by
      have h1 : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, y⟫ + ‖y‖ ^ 2 := by
        rw [norm_sub_sq_real]
      have h2 : ⟪x - y, x⟫ = ‖x‖ ^ 2 - ⟪x, y⟫ := by
        rw [inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm y x]
      rw [h1, h2, hx_norm]; ring
    rw [hvx, div_self hv2_pos.ne', one_smul]; abel

/-- `freeKernel` is radial: `freeKernel k E l y = freeKernel k E l (‖y‖ • e₁)`. -/
private lemma freeKernel_eq_norm_e1 {k : ℕ} (hk : 1 ≤ k) (E l : ℝ) (y : Euc k) :
    freeKernel k E l y =
      freeKernel k E l (‖y‖ • EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)) := by
  obtain ⟨U, hU⟩ := exists_isometry_norm_smul_e1 hk y
  conv_lhs => rw [← hU]
  exact freeKernel_comp_isometry E l U _

/-- Global exponential decay bound for `freeKernel k E 1`:
`|freeKernel k E 1 y| ≤ C * exp(-(α / 2) * ‖y‖)` where `α = √(π² - E)`. -/
private lemma freeKernel_exp_decay_unit {k : ℕ} (hk : 1 ≤ k) {E : ℝ} (hE : E < Real.pi ^ 2) :
    let α := Real.sqrt (Real.pi ^ 2 - E)
    ∃ C > 0, ∀ y : Euc k, freeKernel k E 1 y ≤ C * Real.exp (-(α / 2) * ‖y‖) := by
  intro α
  have hα : 0 < α := Real.sqrt_pos.mpr (by linarith)
  have hE1 : E < Real.pi ^ 2 / (1 : ℝ) ^ 2 := by simpa using hE
  obtain ⟨c, hc_pos, hlim⟩ := freeKernel_tail_asymptotic hk hE
  set γ : ℝ := ((k : ℝ) - 1) / 2
  have hγ_nn : 0 ≤ γ := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    dsimp only [γ]; linarith
  have hev := (Metric.tendsto_atTop.mp hlim) 1 one_pos
  obtain ⟨R₀, hR₀⟩ := hev
  set R₁ := max R₀ 1
  have hR₁_pos : 0 < R₁ := lt_of_lt_of_le one_pos (le_max_right _ _)
  set C₀ : ℝ := max (2 * c) (freeKernel k E 1 0 * Real.exp ((α / 2) * R₁))
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C₀, hC₀_pos, fun y => ?_⟩
  by_cases hy : R₁ ≤ ‖y‖
  · have hnorm_ge1 : 1 ≤ ‖y‖ := (le_max_right R₀ 1).trans hy
    have hnorm_pos : 0 < ‖y‖ := lt_of_lt_of_le one_pos hnorm_ge1
    have hdist := hR₀ ‖y‖ ((le_max_left R₀ 1).trans hy)
    rw [Real.dist_eq] at hdist
    have hquot_le :
        freeKernel k E 1 (‖y‖ • EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)) /
          (c * ‖y‖ ^ (-γ) * Real.exp (-α * ‖y‖)) ≤ 2 := by
      linarith [(abs_lt.mp hdist).2]
    have hden_pos : 0 < c * ‖y‖ ^ (-γ) * Real.exp (-α * ‖y‖) := by
      have := Real.rpow_pos_of_pos hnorm_pos (-γ)
      positivity
    have hle1 : freeKernel k E 1 y ≤ 2 * (c * ‖y‖ ^ (-γ) * Real.exp (-α * ‖y‖)) := by
      rw [freeKernel_eq_norm_e1 hk E 1 y]
      exact (div_le_iff₀ hden_pos).mp hquot_le
    have hrpow_le1 : ‖y‖ ^ (-γ) ≤ 1 := by
      rw [Real.rpow_neg hnorm_pos.le]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow hnorm_ge1 hγ_nn)
    have hexp_le : Real.exp (-α * ‖y‖) ≤ Real.exp (-(α / 2) * ‖y‖) :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc freeKernel k E 1 y
        ≤ 2 * c * ‖y‖ ^ (-γ) * Real.exp (-α * ‖y‖) := by linarith
      _ ≤ 2 * c * 1 * Real.exp (-(α / 2) * ‖y‖) := by
          have h1 : 2 * c * ‖y‖ ^ (-γ) ≤ 2 * c * 1 :=
            mul_le_mul_of_nonneg_left hrpow_le1 (by positivity)
          exact mul_le_mul h1 hexp_le (Real.exp_pos _).le (by positivity)
      _ = (2 * c) * Real.exp (-(α / 2) * ‖y‖) := by ring
      _ ≤ C₀ * Real.exp (-(α / 2) * ‖y‖) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  · push Not at hy
    have hK0 : freeKernel k E 1 y ≤ freeKernel k E 1 0 :=
      (le_abs_self _).trans (freeKernel_le_zero one_pos hE1 y)
    have hexp_ge : 1 ≤ Real.exp ((α / 2) * R₁) * Real.exp (-(α / 2) * ‖y‖) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    have hK0_nn : 0 ≤ freeKernel k E 1 0 := (freeKernel_zero_pos one_pos hE1).le
    calc freeKernel k E 1 y
        ≤ freeKernel k E 1 0 := hK0
      _ ≤ freeKernel k E 1 0 * (Real.exp ((α / 2) * R₁) * Real.exp (-(α / 2) * ‖y‖)) :=
          le_mul_of_one_le_right hK0_nn hexp_ge
      _ = (freeKernel k E 1 0 * Real.exp ((α / 2) * R₁)) * Real.exp (-(α / 2) * ‖y‖) := by ring
      _ ≤ C₀ * Real.exp (-(α / 2) * ‖y‖) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

private lemma integrable_exp_neg_norm_loc {k : ℕ} {c : ℝ} (hc : 0 < c) :
    Integrable (fun ξ : Euc k => Real.exp (-c * ‖ξ‖)) := by
  set α : ℝ := c / ((k : ℝ) + 1)
  have hα : 0 < α := by positivity
  have h1d : Integrable (fun t : ℝ => Real.exp (-α * |t|)) := by
    have h1 : IntegrableOn (fun t : ℝ => Real.exp (-α * |t|)) (Set.Ioi (0 : ℝ)) := by
      refine (integrableOn_exp_mul_Ioi (by linarith : -α < 0) 0).congr_fun ?_ measurableSet_Ioi
      intro t ht; dsimp only; rw [abs_of_pos ht]
    have h2 : IntegrableOn (fun t : ℝ => Real.exp (-α * |t|)) (Set.Iic (0 : ℝ)) := by
      refine (integrableOn_exp_mul_Iic hα 0).congr_fun ?_ measurableSet_Iic
      intro t ht; dsimp only; rw [abs_of_nonpos ht]; ring_nf
    have hu := h2.union h1
    rwa [Set.Iic_union_Ioi, integrableOn_univ] at hu
  have hprod_pi : Integrable (fun x : Fin k → ℝ => ∏ i : Fin k, Real.exp (-α * |x i|)) :=
    Integrable.fintype_prod (f := fun (_ : Fin k) (t : ℝ) => Real.exp (-α * |t|)) fun _ => h1d
  have hprod_euc : Integrable (fun ξ : Euc k => ∏ i : Fin k, Real.exp (-α * |ξ i|)) := by
    have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin k)
    exact (hmp.integrable_comp_emb (MeasurableEquiv.toLp 2 (Fin k → ℝ)).symm.measurableEmbedding).mpr
      hprod_pi
  refine Integrable.mono' hprod_euc
    (Real.continuous_exp.comp (continuous_const.mul continuous_norm)).aestronglyMeasurable ?_
  refine Eventually.of_forall fun ξ => ?_
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_sum]
  refine Real.exp_le_exp.mpr ?_
  have hsum_le : ∑ i : Fin k, |ξ i| ≤ ((k : ℝ) + 1) * ‖ξ‖ := by
    calc ∑ i : Fin k, |ξ i|
        ≤ ∑ _i : Fin k, ‖ξ‖ := Finset.sum_le_sum fun i _ => by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ i
      _ = (k : ℝ) * ‖ξ‖ := by simp
      _ ≤ ((k : ℝ) + 1) * ‖ξ‖ := by nlinarith [norm_nonneg ξ]
  rw [← Finset.mul_sum]
  have hmul : α * (((k : ℝ) + 1) * ‖ξ‖) = c * ‖ξ‖ := by
    dsimp only [α]; field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]
  have hle : α * ∑ i : Fin k, |ξ i| ≤ c * ‖ξ‖ := by
    rw [← hmul]; exact mul_le_mul_of_nonneg_left hsum_le hα.le
  linarith

private lemma integrable_freeKernel_unit {k : ℕ} (hk : 1 ≤ k) {E : ℝ} (hE : E < Real.pi ^ 2) :
    Integrable (freeKernel k E 1) := by
  have hE1 : E < Real.pi ^ 2 / (1 : ℝ) ^ 2 := by simpa using hE
  obtain ⟨C, hC_pos, hC⟩ := freeKernel_exp_decay_unit (k := k) hk hE
  have hα : 0 < Real.sqrt (Real.pi ^ 2 - E) := Real.sqrt_pos.mpr (by linarith)
  refine Integrable.mono' ((integrable_exp_neg_norm_loc (k := k) (by positivity : 0 < Real.sqrt (Real.pi ^ 2 - E) / 2)).const_mul C)
    (continuous_freeKernel one_pos hE1).aestronglyMeasurable ?_
  refine Eventually.of_forall fun y => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (freeKernel_nonneg hk one_pos hE1 y)]
  exact hC y

/-- Fourier inversion for `freeKernel k E 1`:
`∫ w : Euc k, freeKernel k E 1 w * Real.cos ⟪w, ω⟫ = gFunc E 1 ‖ω‖`. -/
private lemma integral_freeKernel_cos {k : ℕ} (hk : 1 ≤ k) {E : ℝ} (hE : E < Real.pi ^ 2)
    (freq : Euc k) :
    ∫ w : Euc k, freeKernel k E 1 w * Real.cos ⟪w, freq⟫ = gFunc E 1 ‖freq‖ := by
  have hE1 : E < Real.pi ^ 2 / (1 : ℝ) ^ 2 := by simpa using hE
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  let f : Euc k → ℂ := fun ξ => ((gFunc E 1 (2 * Real.pi * ‖ξ‖) : ℝ) : ℂ)
  have hf_cont : Continuous f := by
    refine Complex.continuous_ofReal.comp ?_
    exact (FreeSlab.continuousOn_gFunc one_pos hE1).comp_continuous
      (continuous_const.mul continuous_norm) fun ξ => mul_nonneg h2pi_pos.le (norm_nonneg ξ)
  have hf_int_real : Integrable (fun ξ : Euc k => gFunc E 1 (2 * Real.pi * ‖ξ‖)) := by
    have h1 := (freeKernel_integrable_gFunc (k := k) one_pos hE1).comp_smul h2pi_pos.ne'
    refine h1.congr (Eventually.of_forall fun ξ => ?_)
    simp [norm_smul, Real.norm_of_nonneg h2pi_pos.le]
  have hf_int : Integrable f := hf_int_real.ofReal
  -- Identify 𝓕 f y = (freeKernel k E 1 y : ℂ)
  have hFf : ∀ y : Euc k, (𝓕 f) y = ((freeKernel k E 1 y : ℝ) : ℂ) := by
    intro y
    rw [Real.fourier_eq']
    have hsub :
        ∫ ξ : Euc k, Complex.exp (↑(-2 * Real.pi * ⟪ξ, y⟫) * Complex.I) • f ξ =
        (2 * Real.pi) ^ (-(k : ℝ)) •
          ∫ η : Euc k, Complex.exp (↑(-⟪η, y⟫) * Complex.I) • ((gFunc E 1 ‖η‖ : ℝ) : ℂ) := by
      have hcov := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure (Euc k)))
        (fun η : Euc k => Complex.exp (↑(-⟪η, y⟫) * Complex.I) • ((gFunc E 1 ‖η‖ : ℝ) : ℂ))
        (2 * Real.pi) (hR := h2pi_pos.le)
      have hfin : Module.finrank ℝ (Euc k) = k := by simp [Euc]
      rw [hfin] at hcov
      have hpow : ((2 * Real.pi) ^ k)⁻¹ = (2 * Real.pi) ^ (-(k : ℝ)) := by
        rw [Real.rpow_neg h2pi_pos.le, Real.rpow_natCast]
      rw [hpow] at hcov
      rw [← hcov]
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      simp only [f, real_inner_smul_left, norm_smul, Real.norm_of_nonneg h2pi_pos.le]
      congr 2; push_cast; ring
    rw [hsub]
    have hodd : ∫ η : Euc k, Real.sin (-⟪η, y⟫) * gFunc E 1 ‖η‖ = 0 := by
      have hneg := (signFlip (fun _ : Fin k => false)).measurePreserving.integral_comp
        (signFlip (fun _ : Fin k => false)).toHomeomorph.measurableEmbedding
        (fun η : Euc k => Real.sin (-⟪η, y⟫) * gFunc E 1 ‖η‖)
      have hsf_neg : ∀ η : Euc k, signFlip (fun _ : Fin k => false) η = -η := fun η => by
        ext i; simp
      have hpt : (fun η : Euc k => Real.sin (-⟪signFlip (fun _ : Fin k => false) η, y⟫) *
          gFunc E 1 ‖signFlip (fun _ : Fin k => false) η‖) =
          fun η => -(Real.sin (-⟪η, y⟫) * gFunc E 1 ‖η‖) := by
        ext η; rw [hsf_neg, inner_neg_left, norm_neg, neg_neg, Real.sin_neg]; ring
      rw [hpt, integral_neg] at hneg
      linarith
    have hint_re : Integrable (fun η : Euc k => Real.cos (-⟪η, y⟫) * gFunc E 1 ‖η‖) := by
      refine (freeKernel_integrable_cos_gFunc one_pos hE1 y).congr (Eventually.of_forall fun η => ?_)
      dsimp only; rw [Real.cos_neg, real_inner_comm]
    have hint_im : Integrable (fun η : Euc k => Real.sin (-⟪η, y⟫) * gFunc E 1 ‖η‖) := by
      have hcont : Continuous (fun η : Euc k => Real.sin (-⟪η, y⟫) * gFunc E 1 ‖η‖) :=
        (Real.continuous_sin.comp (continuous_id.inner continuous_const).neg).mul
          ((FreeSlab.continuousOn_gFunc one_pos hE1).comp_continuous continuous_norm fun _ => norm_nonneg _)
      refine Integrable.mono' (freeKernel_integrable_gFunc one_pos hE1) hcont.aestronglyMeasurable ?_
      refine Eventually.of_forall fun η => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (FreeSlab.gFunc_pos one_pos hE1 (norm_nonneg _))]
      exact mul_le_of_le_one_left (FreeSlab.gFunc_pos one_pos hE1 (norm_nonneg _)).le
        (Real.abs_sin_le_one _)
    have hsplit :
        ∫ η : Euc k, Complex.exp (↑(-⟪η, y⟫) * Complex.I) • ((gFunc E 1 ‖η‖ : ℝ) : ℂ) =
        ((∫ η : Euc k, Real.cos (-⟪η, y⟫) * gFunc E 1 ‖η‖ : ℝ) : ℂ) := by
      have hpt : (fun η : Euc k => Complex.exp (↑(-⟪η, y⟫) * Complex.I) • ((gFunc E 1 ‖η‖ : ℝ) : ℂ)) =
          fun η => ((Real.cos (-⟪η, y⟫) * gFunc E 1 ‖η‖ : ℝ) : ℂ) +
            ((Real.sin (-⟪η, y⟫) * gFunc E 1 ‖η‖ : ℝ) : ℂ) * Complex.I := by
        ext η
        rw [smul_eq_mul, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        push_cast; ring
      have hadd := integral_add (μ := (volume : Measure (Euc k)))
        hint_re.ofReal (hint_im.ofReal.mul_const Complex.I)
      have hmulc := integral_mul_const (μ := (volume : Measure (Euc k)))
        Complex.I (fun η : Euc k => ((Real.sin (-⟪η, y⟫) * gFunc E 1 ‖η‖ : ℝ) : ℂ))
      have hre_c : (∫ η : Euc k, ((Real.cos (-⟪η, y⟫) * gFunc E 1 ‖η‖ : ℝ) : ℂ)) =
          ((∫ η : Euc k, Real.cos (-⟪η, y⟫) * gFunc E 1 ‖η‖ : ℝ) : ℂ) :=
        Complex.ofRealCLM.integral_comp_comm hint_re
      have him_c : (∫ η : Euc k, ((Real.sin (-⟪η, y⟫) * gFunc E 1 ‖η‖ : ℝ) : ℂ)) =
          ((∫ η : Euc k, Real.sin (-⟪η, y⟫) * gFunc E 1 ‖η‖ : ℝ) : ℂ) :=
        Complex.ofRealCLM.integral_comp_comm hint_im
      rw [hpt]
      have hadd' :
          (∫ η : Euc k, ((Real.cos (-⟪η, y⟫) * gFunc E 1 ‖η‖ : ℝ) : ℂ) +
              ((Real.sin (-⟪η, y⟫) * gFunc E 1 ‖η‖ : ℝ) : ℂ) * Complex.I) =
          (∫ η : Euc k, ((Real.cos (-⟪η, y⟫) * gFunc E 1 ‖η‖ : ℝ) : ℂ)) +
          (∫ η : Euc k, ((Real.sin (-⟪η, y⟫) * gFunc E 1 ‖η‖ : ℝ) : ℂ) * Complex.I) := hadd
      rw [hadd', hmulc, hre_c, him_c, hodd]
      simp
    rw [hsplit, Complex.real_smul, ← Complex.ofReal_mul]
    congr 1
    unfold freeKernel
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun η => ?_)
    dsimp only; rw [Real.cos_neg, real_inner_comm]
  have hFf_eq : 𝓕 f = fun y : Euc k => ((freeKernel k E 1 y : ℝ) : ℂ) := funext hFf
  have hFf_int : Integrable (𝓕 f) := by
    rw [hFf_eq]; exact (integrable_freeKernel_unit hk hE).ofReal
  have hinv := hf_cont.fourierInv_fourier_eq hf_int hFf_int
  have hval := congrArg (fun g : Euc k → ℂ => (g ((2 * Real.pi)⁻¹ • freq)).re) hinv
  rw [hFf_eq] at hval
  have hlhs : (𝓕⁻ (fun y : Euc k => ((freeKernel k E 1 y : ℝ) : ℂ)) ((2 * Real.pi)⁻¹ • freq)).re =
      ∫ w : Euc k, freeKernel k E 1 w * Real.cos ⟪w, freq⟫ := by
    rw [Real.fourierInv_eq']
    have hre : (∫ w : Euc k, Complex.exp (↑(2 * Real.pi * ⟪w, (2 * Real.pi)⁻¹ • freq⟫) * Complex.I) •
        ((freeKernel k E 1 w : ℝ) : ℂ)).re =
        ∫ w : Euc k, (Complex.exp (↑(2 * Real.pi * ⟪w, (2 * Real.pi)⁻¹ • freq⟫) * Complex.I) •
          ((freeKernel k E 1 w : ℝ) : ℂ)).re := by
      have hint_c : Integrable (fun w : Euc k =>
          Complex.exp (↑(2 * Real.pi * ⟪w, (2 * Real.pi)⁻¹ • freq⟫) * Complex.I) •
            ((freeKernel k E 1 w : ℝ) : ℂ)) := by
        have h1 := (Real.fourierIntegral_convergent_iff (μ := (volume : Measure (Euc k)))
          (-((2 * Real.pi)⁻¹ • freq)) (f := fun w : Euc k => ((freeKernel k E 1 w : ℝ) : ℂ))).mpr
          (integrable_freeKernel_unit hk hE).ofReal
        refine h1.congr (Eventually.of_forall fun w => ?_)
        dsimp only
        rw [Circle.smul_def, Real.fourierChar_apply, inner_neg_right, neg_neg]
      exact (Complex.reCLM.integral_comp_comm hint_c).symm
    rw [hre]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    dsimp only
    have hangle : 2 * Real.pi * ⟪w, (2 * Real.pi)⁻¹ • freq⟫ = ⟪w, freq⟫ := by
      rw [real_inner_smul_right]; field_simp [h2pi_pos.ne']
    rw [hangle, smul_eq_mul, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have hrhs : (f ((2 * Real.pi)⁻¹ • freq)).re = gFunc E 1 ‖freq‖ := by
    simp only [f, Complex.ofReal_re, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h2pi_pos.le)]
    congr 1; field_simp [h2pi_pos.ne']
  rw [hlhs, hrhs] at hval
  exact hval

/-- Convolution of `freeKernel k E 1` with `boxSine a b j` is multiplication by
`gFunc E 1 (boxFreq a b j)`. -/
private lemma integral_freeKernel_boxSine {k : ℕ} (hk : 1 ≤ k) {E : ℝ} (hE : E < Real.pi ^ 2)
    {a b : Fin k → ℝ} (hab : ∀ i, a i < b i) (j : Fin k → ℕ) (y' : Euc k) :
    ∫ z : Euc k, freeKernel k E 1 (z - y') * boxSine a b j z =
      gFunc E 1 (boxFreq a b j) * boxSine a b j y' := by
  have hE1 : E < Real.pi ^ 2 / (1 : ℝ) ^ 2 := by simpa using hE
  -- Change variables w = z - y' (z = w + y')
  have hshift :
      ∫ z : Euc k, freeKernel k E 1 (z - y') * boxSine a b j z =
        ∫ w : Euc k, freeKernel k E 1 w * boxSine a b j (w + y') := by
    have h := integral_add_right_eq_self (μ := (volume : Measure (Euc k)))
      (fun z : Euc k => freeKernel k E 1 (z - y') * boxSine a b j z) y'
    simpa [add_sub_cancel_right] using h.symm
  rw [hshift]
  let freq : Fin k → ℝ := fun i => Real.pi * ((j i + 1 : ℕ) : ℝ) / (b i - a i)
  let c : Fin k → ℝ := fun i => Real.sqrt (2 / (b i - a i))
  let θ : Fin k → ℝ := fun i => freq i * (y' i - a i)
  have hsin_expand : ∀ w : Euc k,
      boxSine a b j (w + y') =
        (∏ i : Fin k, c i) *
          ∑ s : Fin k → Bool,
            (∏ i : Fin k, if s i then Real.sin (θ i) * Real.cos (freq i * w i)
              else Real.cos (θ i) * Real.sin (freq i * w i)) := by
    intro w
    unfold boxSine
    rw [Finset.prod_mul_distrib]
    congr 1
    have hstep : ∀ i : Fin k,
        Real.sin (Real.pi * ((j i + 1 : ℕ) : ℝ) * ((w + y') i - a i) / (b i - a i)) =
          Real.sin (θ i) * Real.cos (freq i * w i) + Real.cos (θ i) * Real.sin (freq i * w i) := by
      intro i
      have harg : Real.pi * ((j i + 1 : ℕ) : ℝ) * ((w + y') i - a i) / (b i - a i) =
          θ i + freq i * w i := by
        dsimp only [θ, freq]; simp only [PiLp.add_apply]; ring
      rw [harg, Real.sin_add]
    simp_rw [hstep]
    have hprod_add : ∀ (A B : Fin k → ℝ),
        ∏ i : Fin k, (A i + B i) = ∑ s : Fin k → Bool, ∏ i : Fin k, if s i then A i else B i := by
      intro A B
      have h1 := Fintype.prod_sum (fun (i : Fin k) (b : Bool) => if b then A i else B i)
      simpa [Fintype.sum_bool] using h1
    exact hprod_add _ _
  simp_rw [hsin_expand]
  have hterm_int : ∀ s : Fin k → Bool,
      Integrable (fun w : Euc k => freeKernel k E 1 w *
        ∏ i : Fin k, if s i then Real.sin (θ i) * Real.cos (freq i * w i)
          else Real.cos (θ i) * Real.sin (freq i * w i)) := by
    intro s
    refine Integrable.mono' (integrable_freeKernel_unit hk hE) ?_ ?_
    · refine ((continuous_freeKernel one_pos hE1).mul ?_).aestronglyMeasurable
      refine continuous_finset_prod_loc Finset.univ _ fun i _ => ?_
      cases s i
      · exact continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul (PiLp.continuous_apply 2 _ i)))
      · exact continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul (PiLp.continuous_apply 2 _ i)))
    · refine Eventually.of_forall fun w => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (freeKernel_nonneg hk one_pos hE1 w), Finset.abs_prod]
      have hle1 : ∏ i : Fin k, |if s i then Real.sin (θ i) * Real.cos (freq i * w i)
          else Real.cos (θ i) * Real.sin (freq i * w i)| ≤ 1 := by
        refine finset_prod_le_one_loc Finset.univ _ (fun _ _ => abs_nonneg _) fun i _ => ?_
        cases s i <;> simp only [Bool.false_eq_true, ↓reduceIte, abs_mul]
        · exact mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _) (Real.abs_sin_le_one _)
        · exact mul_le_one₀ (Real.abs_sin_le_one _) (abs_nonneg _) (Real.abs_cos_le_one _)
      exact mul_le_of_le_one_right (freeKernel_nonneg hk one_pos hE1 w) hle1
  have hpull : (fun w : Euc k => freeKernel k E 1 w *
      ((∏ i : Fin k, c i) * ∑ s : Fin k → Bool, ∏ i : Fin k,
        if s i then Real.sin (θ i) * Real.cos (freq i * w i)
        else Real.cos (θ i) * Real.sin (freq i * w i))) =
      fun w => (∏ i : Fin k, c i) * ∑ s : Fin k → Bool, freeKernel k E 1 w *
        ∏ i : Fin k, if s i then Real.sin (θ i) * Real.cos (freq i * w i)
          else Real.cos (θ i) * Real.sin (freq i * w i) := by
    ext w; rw [← Finset.mul_sum]; ring
  rw [hpull, integral_const_mul, integral_finset_sum_loc _ _ fun s _ => hterm_int s]
  -- Every s with some s i₀ = false integrates to 0 by flipping coordinate i₀!
  have hzero_ne : ∀ s : Fin k → Bool, s ≠ (fun _ => true) →
      ∫ w : Euc k, freeKernel k E 1 w *
        ∏ i : Fin k, (if s i then Real.sin (θ i) * Real.cos (freq i * w i)
          else Real.cos (θ i) * Real.sin (freq i * w i)) = 0 := by
    intro s hs
    have hex : ∃ i₀ : Fin k, s i₀ = false := by
      by_contra hall; push Not at hall; apply hs; ext i
      cases h : s i
      · exact (hall i h).elim
      · rfl
    obtain ⟨i₀, hi₀⟩ := hex
    let ε : Fin k → Bool := fun i => decide (i ≠ i₀)
    have hmp := (signFlip ε).measurePreserving
    have hemb := (signFlip ε).toHomeomorph.measurableEmbedding
    have hflip := hmp.integral_comp hemb (fun w : Euc k => freeKernel k E 1 w *
      ∏ i : Fin k, (if s i then Real.sin (θ i) * Real.cos (freq i * w i)
        else Real.cos (θ i) * Real.sin (freq i * w i)))
    have hneg_pt : ∀ w : Euc k,
        freeKernel k E 1 (signFlip ε w) *
          (∏ i : Fin k, (if s i then Real.sin (θ i) * Real.cos (freq i * (signFlip ε w) i)
            else Real.cos (θ i) * Real.sin (freq i * (signFlip ε w) i))) =
        -(freeKernel k E 1 w *
          ∏ i : Fin k, (if s i then Real.sin (θ i) * Real.cos (freq i * w i)
            else Real.cos (θ i) * Real.sin (freq i * w i))) := by
      intro w
      rw [freeKernel_signFlip]
      have hprod_neg :
          (∏ i : Fin k, (if s i then Real.sin (θ i) * Real.cos (freq i * (signFlip ε w) i)
            else Real.cos (θ i) * Real.sin (freq i * (signFlip ε w) i))) =
          -(∏ i : Fin k, (if s i then Real.sin (θ i) * Real.cos (freq i * w i)
            else Real.cos (θ i) * Real.sin (freq i * w i))) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
        have h0 : (if s i₀ then Real.sin (θ i₀) * Real.cos (freq i₀ * (signFlip ε w) i₀)
            else Real.cos (θ i₀) * Real.sin (freq i₀ * (signFlip ε w) i₀)) =
            -(if s i₀ then Real.sin (θ i₀) * Real.cos (freq i₀ * w i₀)
              else Real.cos (θ i₀) * Real.sin (freq i₀ * w i₀)) := by
          have hsf : (signFlip ε w) i₀ = -w i₀ := by simp [ε]
          rw [hi₀, hsf]; simp [mul_neg, Real.sin_neg]
        have hrest :
            ∏ i ∈ Finset.univ.erase i₀,
              (if s i then Real.sin (θ i) * Real.cos (freq i * (signFlip ε w) i)
                else Real.cos (θ i) * Real.sin (freq i * (signFlip ε w) i)) =
            ∏ i ∈ Finset.univ.erase i₀,
              (if s i then Real.sin (θ i) * Real.cos (freq i * w i)
                else Real.cos (θ i) * Real.sin (freq i * w i)) := by
          refine Finset.prod_congr rfl fun i hi => ?_
          have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
          have hsf : (signFlip ε w) i = w i := by simp [ε, hne]
          rw [hsf]
        rw [h0, hrest, neg_mul]
      rw [hprod_neg, mul_neg]
    simp_rw [hneg_pt] at hflip
    rw [integral_neg] at hflip
    linarith
  rw [Finset.sum_eq_single (fun _ : Fin k => true) (fun s _ hs => hzero_ne s hs)
    (fun h => absurd (Finset.mem_univ _) h)]
  simp only [↓reduceIte, Finset.prod_mul_distrib]
  have hpull2 : (fun w : Euc k => freeKernel k E 1 w *
      ((∏ i : Fin k, Real.sin (θ i)) * ∏ i : Fin k, Real.cos (freq i * w i))) =
      fun w => (∏ i : Fin k, Real.sin (θ i)) *
        (freeKernel k E 1 w * ∏ i : Fin k, Real.cos (freq i * w i)) := by
    ext w; ring
  rw [hpull2, integral_const_mul]
  have hcos_prod : ∀ w : Euc k,
      ∏ i : Fin k, Real.cos (freq i * w i) =
        (2 : ℝ)⁻¹ ^ k * ∑ ε : Fin k → Bool,
          Real.cos ⟪w, WithLp.toLp 2 fun i => (if ε i then (1 : ℝ) else -1) * freq i⟫ := by
    intro w
    have haux : ∀ (n : ℕ) (α : Fin n → ℝ),
        ∏ i : Fin n, Real.cos (α i) =
          (2 : ℝ)⁻¹ ^ n * ∑ ε : Fin n → Bool, Real.cos (∑ i : Fin n, (if ε i then (1 : ℝ) else -1) * α i) := by
      intro n
      induction n with
      | zero => intro _; simp
      | succ m ih =>
        intro α
        let e : (Bool × (Fin m → Bool)) ≃ (Fin (m + 1) → Bool) :=
          { toFun := fun p => Fin.cons p.1 p.2
            invFun := fun f => (f 0, fun i => f i.succ)
            left_inv := fun ⟨a, g⟩ => by ext <;> simp
            right_inv := fun f => by ext i; refine Fin.cases ?_ ?_ i <;> simp }
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right]
        have hinner : ∀ ε' : Fin m → Bool,
            ∑ b : Bool, Real.cos (∑ i : Fin (m + 1), (if e (b, ε') i then (1 : ℝ) else -1) * α i) =
              2 * Real.cos (α 0) * Real.cos (∑ i : Fin m, (if ε' i then (1 : ℝ) else -1) * α i.succ) := by
          intro ε'
          have hsp : ∀ b : Bool,
              (∑ i : Fin (m + 1), (if e (b, ε') i then (1 : ℝ) else -1) * α i) =
                (if b then (1 : ℝ) else -1) * α 0 +
                  ∑ i : Fin m, (if ε' i then (1 : ℝ) else -1) * α i.succ := fun b => by
            rw [Fin.sum_univ_succ]; simp [e]
          simp_rw [hsp, Fintype.sum_bool]
          simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_mul]
          rw [Real.cos_add, Real.cos_add, Real.cos_neg, Real.sin_neg]; ring
        simp_rw [hinner, ← Finset.mul_sum]
        rw [Fin.prod_univ_succ, ih (fun i => α i.succ)]; ring
    rw [haux k (fun i => freq i * w i)]
    congr 1; refine Finset.sum_congr rfl fun ε _ => ?_
    congr 1
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [star_trivial]; ring
  simp_rw [hcos_prod]
  have hpull3 : (fun w : Euc k => freeKernel k E 1 w *
      ((2 : ℝ)⁻¹ ^ k * ∑ ε : Fin k → Bool,
        Real.cos ⟪w, WithLp.toLp 2 fun i => (if ε i then (1 : ℝ) else -1) * freq i⟫)) =
      fun w => (2 : ℝ)⁻¹ ^ k * ∑ ε : Fin k → Bool,
        freeKernel k E 1 w * Real.cos ⟪w, WithLp.toLp 2 fun i => (if ε i then (1 : ℝ) else -1) * freq i⟫ := by
    ext w; rw [← Finset.mul_sum]; ring
  rw [hpull3, integral_const_mul, integral_finset_sum_loc]
  · have heach : ∀ ε : Fin k → Bool,
        ∫ w : Euc k, freeKernel k E 1 w *
          Real.cos ⟪w, WithLp.toLp 2 fun i => (if ε i then (1 : ℝ) else -1) * freq i⟫ =
        gFunc E 1 (boxFreq a b j) := by
      intro ε
      rw [integral_freeKernel_cos hk hE]
      congr 1
      rw [EuclideanSpace.norm_eq]
      unfold boxFreq
      congr 1; refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Real.norm_eq_abs, sq_abs, freq]
      cases ε i <;> simp <;> ring
    simp_rw [heach]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    have h2cancel : (2 : ℝ)⁻¹ ^ k * (2 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
    have hbox_eq : (∏ i : Fin k, c i) * (∏ i : Fin k, Real.sin (θ i)) = boxSine a b j y' := by
      unfold boxSine; rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      dsimp only [c, θ, freq]; congr 2; ring
    calc (∏ i : Fin k, c i) * ((∏ i : Fin k, Real.sin (θ i)) *
          ((2 : ℝ)⁻¹ ^ k * ((2 : ℝ) ^ k * gFunc E 1 (boxFreq a b j))))
        = ((∏ i : Fin k, c i) * (∏ i : Fin k, Real.sin (θ i))) *
          (((2 : ℝ)⁻¹ ^ k * (2 : ℝ) ^ k) * gFunc E 1 (boxFreq a b j)) := by ring
      _ = boxSine a b j y' * (1 * gFunc E 1 (boxFreq a b j)) := by rw [hbox_eq, h2cancel]
      _ = gFunc E 1 (boxFreq a b j) * boxSine a b j y' := by ring
  · intro ε _
    refine Integrable.mono' (integrable_freeKernel_unit hk hE) ?_ ?_
    · exact ((continuous_freeKernel one_pos hE1).mul
        (Real.continuous_cos.comp (continuous_id.inner continuous_const))).aestronglyMeasurable
    · refine Eventually.of_forall fun w => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (freeKernel_nonneg hk one_pos hE1 w)]
      exact mul_le_of_le_one_right (freeKernel_nonneg hk one_pos hE1 w) (Real.abs_cos_le_one _)

/-! ## Section 2: General Rectangular Box Kernel, `screenSlab`, and Method of Images -/

/-- Spectral transmission kernel on an arbitrary open rectangular box `openBox a b`. -/
def rectBoxKernel {k : ℕ} (E l : ℝ) (a b : Fin k → ℝ) (y y' : Euc k) : ℝ :=
  ∑' j : Fin k → ℕ, gFunc E l (boxFreq a b j) * boxSine a b j y * boxSine a b j y'

private lemma summable_pi_prod_loc {k : ℕ} {f : Fin k → ℕ → ℝ}
    (hnn : ∀ i n, 0 ≤ f i n) (hsum : ∀ i, Summable (f i)) :
    Summable (fun j : Fin k → ℕ => ∏ i : Fin k, f i (j i)) ∧
      ∑' j : Fin k → ℕ, ∏ i : Fin k, f i (j i) = ∏ i : Fin k, ∑' n : ℕ, f i n := by
  induction k with
  | zero =>
    refine ⟨Summable.of_finite, ?_⟩; rw [tsum_fintype]; simp
  | succ k ih =>
    obtain ⟨hsum', htsum'⟩ := ih (f := fun i => f i.succ) (fun i n => hnn i.succ n) (fun i => hsum i.succ)
    let e : (ℕ × (Fin k → ℕ)) ≃ (Fin (k + 1) → ℕ) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun g => (g 0, fun i => g i.succ)
        left_inv := fun ⟨a, g⟩ => by ext <;> simp
        right_inv := fun g => by ext i; refine Fin.cases ?_ ?_ i <;> simp }
    have hcomp : ∀ p : ℕ × (Fin k → ℕ),
        (∏ i : Fin (k + 1), f i (e p i)) = f 0 p.1 * ∏ i : Fin k, f i.succ (p.2 i) := fun p => by
      rw [Fin.prod_univ_succ]; simp [e]
    have hmul : Summable (fun p : ℕ × (Fin k → ℕ) => f 0 p.1 * ∏ i : Fin k, f i.succ (p.2 i)) :=
      Summable.mul_of_nonneg (hsum 0) hsum' (fun n => hnn 0 n)
        (fun j => Finset.prod_nonneg fun i _ => hnn i.succ (j i))
    have hsum_e : Summable (fun j : Fin (k + 1) → ℕ => ∏ i : Fin (k + 1), f i (j i)) := by
      rw [← e.summable_iff]; exact hmul.congr fun p => (hcomp p).symm
    refine ⟨hsum_e, ?_⟩
    rw [← e.tsum_eq]; simp_rw [hcomp]
    rw [← tsum_mul_tsum_of_summable_norm (hsum 0).norm hsum'.norm, htsum', Fin.prod_univ_succ]

private lemma summable_rectBox_exp {k : ℕ} {a b : Fin k → ℝ} (hab : ∀ i, a i < b i)
    {c : ℝ} (hc : 0 < c) :
    Summable (fun j : Fin k → ℕ => Real.exp (-c * boxFreq a b j)) := by
  let α : Fin k → ℝ := fun i => c * Real.pi / (((k : ℝ) + 1) * (b i - a i))
  have hα : ∀ i, 0 < α i := fun i => by
    have hL : 0 < b i - a i := sub_pos.mpr (hab i); dsimp only [α]; positivity
  let f : Fin k → ℕ → ℝ := fun i n => Real.exp (-α i * ((n : ℝ) + 1))
  have hf_sum : ∀ i, Summable (f i) := fun i => by
    have hq : Real.exp (-α i) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (hα i))
    have hrew : f i = fun n => Real.exp (-α i) * (Real.exp (-α i)) ^ n := by
      ext n; dsimp only [f]; rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; ring
    rw [hrew]
    exact (summable_geometric_of_lt_one (Real.exp_pos _).le hq).mul_left _
  obtain ⟨hprod_sum, _⟩ := summable_pi_prod_loc (fun _ _ => (Real.exp_pos _).le) hf_sum
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun j => ?_) hprod_sum
  rw [← Real.exp_sum]
  refine Real.exp_le_exp.mpr ?_
  have hcoord : ∀ i : Fin k, Real.pi * ((j i + 1 : ℕ) : ℝ) / (b i - a i) ≤ boxFreq a b j := fun i => by
    have hL : 0 < b i - a i := sub_pos.mpr (hab i)
    unfold boxFreq
    rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.pi * ((j i + 1 : ℕ) : ℝ) / (b i - a i))]
    exact Real.sqrt_le_sqrt
      (Finset.single_le_sum (f := fun r => (Real.pi * ((j r + 1 : ℕ) : ℝ) / (b r - a r)) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  have hterm : ∀ i : Fin k, α i * ((j i : ℝ) + 1) ≤ (c / ((k : ℝ) + 1)) * boxFreq a b j := fun i => by
    have hL : b i - a i ≠ 0 := (sub_pos.mpr (hab i)).ne'
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have heq : α i * ((j i : ℝ) + 1) = (c / ((k : ℝ) + 1)) * (Real.pi * ((j i + 1 : ℕ) : ℝ) / (b i - a i)) := by
      dsimp only [α]; push_cast; field_simp [hL, hk1]
    rw [heq]; exact mul_le_mul_of_nonneg_left (hcoord i) (by positivity)
  have hsum_le : ∑ i : Fin k, α i * ((j i : ℝ) + 1) ≤ c * boxFreq a b j := by
    have hbf_nn : 0 ≤ (c / ((k : ℝ) + 1)) * boxFreq a b j :=
      mul_nonneg (by positivity) (boxFreq_nonneg a b j)
    calc ∑ i : Fin k, α i * ((j i : ℝ) + 1)
        ≤ ∑ _i : Fin k, (c / ((k : ℝ) + 1)) * boxFreq a b j := Finset.sum_le_sum fun i _ => hterm i
      _ = (k : ℝ) * ((c / ((k : ℝ) + 1)) * boxFreq a b j) := by simp
      _ ≤ ((k : ℝ) + 1) * ((c / ((k : ℝ) + 1)) * boxFreq a b j) := by linarith
      _ = c * boxFreq a b j := by field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]
  have hneg : ∑ i : Fin k, -α i * ((j i : ℝ) + 1) = -∑ i : Fin k, α i * ((j i : ℝ) + 1) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
  rw [hneg]; linarith

private lemma rectBoxKernel_term_bound {k : ℕ} {E l : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) {a b : Fin k → ℝ} (hab : ∀ i, a i < b i) :
    let P := (∏ i : Fin k, Real.sqrt (2 / (b i - a i))) ^ 2
    Summable (fun j : Fin k → ℕ => P * gFunc E l (boxFreq a b j)) ∧
      ∀ (j : Fin k → ℕ) (y y' : Euc k),
        ‖gFunc E l (boxFreq a b j) * boxSine a b j y * boxSine a b j y'‖ ≤
          P * gFunc E l (boxFreq a b j) := by
  intro P
  obtain ⟨C, hC_pos, hC⟩ := FreeSlab.gFunc_exp_decay hl hE
  have hP_nn : 0 ≤ P := sq_nonneg _
  have hsum : Summable (fun j : Fin k → ℕ => P * gFunc E l (boxFreq a b j)) := by
    refine Summable.of_nonneg_of_le
      (fun j => mul_nonneg hP_nn (FreeSlab.gFunc_pos hl hE (boxFreq_nonneg a b j)).le)
      (fun j => by
        have h1 := hC (boxFreq a b j) (boxFreq_nonneg a b j)
        calc P * gFunc E l (boxFreq a b j)
            ≤ P * (C * Real.exp (-(l / 2) * boxFreq a b j)) := mul_le_mul_of_nonneg_left h1 hP_nn
          _ = (P * C) * Real.exp (-(l / 2) * boxFreq a b j) := by ring)
      ((summable_rectBox_exp hab (by positivity : 0 < l / 2)).mul_left (P * C))
  refine ⟨hsum, fun j y y' => ?_⟩
  rw [Real.norm_eq_abs, mul_assoc, abs_mul,
    abs_of_pos (FreeSlab.gFunc_pos hl hE (boxFreq_nonneg a b j)), mul_comm P]
  refine mul_le_mul_of_nonneg_left ?_ (FreeSlab.gFunc_pos hl hE (boxFreq_nonneg a b j)).le
  dsimp only [P]
  rw [abs_mul, sq]
  exact mul_le_mul (abs_boxSine_le a b j y) (abs_boxSine_le a b j y')
    (abs_nonneg _) (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _)

private lemma continuous_rectBoxKernel {k : ℕ} {E l : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) {a b : Fin k → ℝ} (hab : ∀ i, a i < b i) :
    Continuous (fun p : Euc k × Euc k => rectBoxKernel E l a b p.1 p.2) := by
  obtain ⟨hsum, hbd⟩ := rectBoxKernel_term_bound hl hE hab
  exact continuous_tsum
    (fun j => (continuous_const.mul ((contDiff_boxSine a b j).continuous.comp continuous_fst)).mul
      ((contDiff_boxSine a b j).continuous.comp continuous_snd))
    hsum (fun j p => hbd j p.1 p.2)

private lemma rectBoxKernel_bdry_zero {k : ℕ} (E l : ℝ) {a b : Fin k → ℝ} (hab : ∀ i, a i < b i)
    (y y' : Euc k) (hi : ∃ i : Fin k, y i = a i ∨ y i = b i) :
    rectBoxKernel E l a b y y' = 0 := by
  obtain ⟨i₀, hi₀⟩ := hi
  unfold rectBoxKernel
  have hzero : (fun j : Fin k → ℕ => gFunc E l (boxFreq a b j) * boxSine a b j y * boxSine a b j y') = fun _ => 0 := by
    ext j
    have hsin0 : boxSine a b j y = 0 := by
      unfold boxSine
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      have hL : b i₀ - a i₀ ≠ 0 := (sub_pos.mpr (hab i₀)).ne'
      rcases hi₀ with ha | hb
      · rw [ha, sub_self, mul_zero, zero_div, Real.sin_zero, mul_zero]
      · rw [hb, mul_div_cancel_right₀ _ hL, mul_comm Real.pi, Real.sin_nat_mul_pi, mul_zero]
    simp [hsin0]
  rw [hzero, tsum_zero]

private lemma rectBoxKernel_boxCoeff {k : ℕ} {E l : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) {a b : Fin k → ℝ} (hab : ∀ i, a i < b i)
    (y' : Euc k) (j : Fin k → ℕ) :
    ∫ y in openBox a b, rectBoxKernel E l a b y y' * boxSine a b j y =
      gFunc E l (boxFreq a b j) * boxSine a b j y' := by
  obtain ⟨hsum, hbd⟩ := rectBoxKernel_term_bound hl hE hab
  set P : ℝ := (∏ i : Fin k, Real.sqrt (2 / (b i - a i))) ^ 2
  set Q : ℝ := ∏ i : Fin k, Real.sqrt (2 / (b i - a i))
  have hvol_fin : volume (openBox a b) < ⊤ := by
    have hK : IsCompact (WithLp.toLp 2 '' Set.univ.pi (fun i : Fin k => Set.Icc (a i) (b i))) :=
      (isCompact_univ_pi fun i => isCompact_Icc).image (PiLp.continuous_toLp 2 (fun _ : Fin k => ℝ))
    have hsub : openBox a b ⊆ WithLp.toLp 2 '' Set.univ.pi (fun i : Fin k => Set.Icc (a i) (b i)) :=
      fun y hy => ⟨WithLp.ofLp y, fun i _ => ⟨(hy i).1.le, (hy i).2.le⟩, rfl⟩
    exact lt_of_le_of_lt (measure_mono hsub) hK.measure_lt_top
  have hrew : (fun y : Euc k => rectBoxKernel E l a b y y' * boxSine a b j y) =
      fun y => ∑' m : Fin k → ℕ,
        (gFunc E l (boxFreq a b m) * boxSine a b m y * boxSine a b m y') * boxSine a b j y := by
    ext y; unfold rectBoxKernel; exact (tsum_mul_right).symm
  rw [hrew]
  rw [MeasureTheory.integral_tsum]
  · rw [tsum_eq_single j]
    · have hpull : (fun y : Euc k =>
          (gFunc E l (boxFreq a b j) * boxSine a b j y * boxSine a b j y') * boxSine a b j y) =
          fun y => (gFunc E l (boxFreq a b j) * boxSine a b j y') *
            (boxSine a b j y * boxSine a b j y) := by ext y; ring
      rw [hpull, integral_const_mul, integral_boxSine_mul hab j j, if_pos rfl, mul_one]
    · intro m hm
      have hpull : (fun y : Euc k =>
          (gFunc E l (boxFreq a b m) * boxSine a b m y * boxSine a b m y') * boxSine a b j y) =
          fun y => (gFunc E l (boxFreq a b m) * boxSine a b m y') *
            (boxSine a b m y * boxSine a b j y) := by ext y; ring
      rw [hpull, integral_const_mul, integral_boxSine_mul hab m j, if_neg hm, mul_zero]
  · intro m
    exact (((continuous_const.mul (contDiff_boxSine a b m).continuous).mul continuous_const).mul
      (contDiff_boxSine a b j).continuous).aestronglyMeasurable
  · have hle : ∑' m : Fin k → ℕ, ∫⁻ y : Euc k in openBox a b,
          ‖(gFunc E l (boxFreq a b m) * boxSine a b m y * boxSine a b m y') * boxSine a b j y‖ₑ ≤
        (∑' m : Fin k → ℕ, ENNReal.ofReal (P * gFunc E l (boxFreq a b m) * Q)) *
          volume (openBox a b) := by
      rw [← ENNReal.tsum_mul_right]
      refine tsum_le_tsum fun m => ?_
      calc ∫⁻ y in openBox a b,
              ‖(gFunc E l (boxFreq a b m) * boxSine a b m y * boxSine a b m y') * boxSine a b j y‖ₑ
          ≤ ∫⁻ _y in openBox a b, ENNReal.ofReal (P * gFunc E l (boxFreq a b m) * Q) := by
            refine lintegral_mono fun y => ?_
            rw [Real.eNorm_eq_ofReal_abs]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [abs_mul]
            exact mul_le_mul (by simpa [Real.norm_eq_abs, P] using hbd m y y')
              (abs_boxSine_le a b j y) (abs_nonneg _)
              (mul_nonneg (sq_nonneg _) (FreeSlab.gFunc_pos hl hE (boxFreq_nonneg a b m)).le)
        _ = ENNReal.ofReal (P * gFunc E l (boxFreq a b m) * Q) * volume (openBox a b) := by
            simp [Measure.restrict_apply_univ]
    refine (lt_of_le_of_lt hle (ENNReal.mul_lt_top ?_ hvol_fin)).ne
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun m => mul_nonneg (mul_nonneg (sq_nonneg _) (FreeSlab.gFunc_pos hl hE (boxFreq_nonneg a b m)).le)
        (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _))
      (hsum.mul_right Q)]
    exact ENNReal.ofReal_lt_top

/-- Properties of `screenSlab l (openBox a b) S₀ Sₗ []` when `S₀, Sₗ ⊆ openBox a b` are open. -/
private lemma screenSlab_empty_eq {k : ℕ} {l : ℝ} (hl : 0 < l)
    {B S₀ Sₗ : Set (Euc k)} (hS₀ : S₀ ⊆ B) (hSₗ : Sₗ ⊆ B) :
    screenSlab l B S₀ Sₗ [] =
      (Set.Ioo (-1) l ×ˢ S₀) ∪ (Set.Ioo 0 (l + 1) ×ˢ Sₗ) ∪ (Set.Ioo 0 l ×ˢ B) := by
  ext ⟨t, y⟩
  simp only [screenSlab, List.not_mem_nil, Set.iUnion_of_empty, Set.iUnion_empty, Set.diff_empty,
    Set.mem_union, Set.mem_prod, Set.mem_Ioo, Set.mem_singleton_iff]
  constructor
  · rintro ((((⟨ht, hy⟩ | ⟨ht, hy⟩) | ⟨rfl, hy⟩) | ⟨rfl, hy⟩) | ⟨ht, hy⟩)
    · exact Or.inl (Or.inl ⟨⟨ht.1, ht.2.trans hl⟩, hy⟩)
    · exact Or.inl (Or.inr ⟨⟨hl.trans ht.1, ht.2⟩, hy⟩)
    · exact Or.inl (Or.inl ⟨⟨by norm_num, hl⟩, hy⟩)
    · exact Or.inl (Or.inr ⟨⟨hl, by linarith⟩, hy⟩)
    · exact Or.inr ⟨ht, hy⟩
  · rintro ((⟨⟨ht1, ht2⟩, hy⟩ | ⟨⟨ht1, ht2⟩, hy⟩) | ⟨ht, hy⟩)
    · rcases lt_trichotomy t 0 with hlt | rfl | hgt
      · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨⟨ht1, hlt⟩, hy⟩)))
      · exact Or.inl (Or.inl (Or.inr ⟨rfl, hy⟩))
      · exact Or.inr ⟨⟨hgt, ht2⟩, hS₀ hy⟩
    · rcases lt_trichotomy t l with hlt | rfl | hgt
      · exact Or.inr ⟨⟨ht1, hlt⟩, hSₗ hy⟩
      · exact Or.inl (Or.inr ⟨rfl, hy⟩)
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨hgt, ht2⟩, hy⟩)))
    · exact Or.inr ⟨ht, hy⟩

private lemma isBoundedOpenSlab_screenSlab_empty {k : ℕ} {l : ℝ} (hl : 0 < l)
    {a b : Fin k → ℝ} (hab : ∀ i, a i < b i)
    {S₀ Sₗ : Set (Euc k)} (hS₀o : IsOpen S₀) (hSₗo : IsOpen Sₗ)
    (hS₀ : S₀ ⊆ openBox a b) (hSₗ : Sₗ ⊆ openBox a b) :
    IsBoundedOpenSlab k l (screenSlab l (openBox a b) S₀ Sₗ []) := by
  rw [screenSlab_empty_eq hl hS₀ hSₗ]
  refine ⟨((isOpen_Ioo.prod hS₀o).union (isOpen_Ioo.prod hSₗo)).union
    (isOpen_Ioo.prod (isOpen_openBox a b)), ?_⟩
  have hsub : ((Set.Ioo (-1) l ×ˢ S₀) ∪ (Set.Ioo 0 (l + 1) ×ˢ Sₗ) ∪ (Set.Ioo 0 l ×ˢ openBox a b)) ⊆
      boxSlab l a b := by
    rintro ⟨t, y⟩ ((⟨ht, hy⟩ | ⟨ht, hy⟩) | ⟨ht, hy⟩)
    · exact ⟨⟨ht.1, by linarith [ht.2]⟩, hS₀ hy⟩
    · exact ⟨⟨by linarith [ht.1], ht.2⟩, hSₗ hy⟩
    · exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, hy⟩
  exact (isBoundedOpenSlab_boxSlab hl hab).2.subset (Set.inter_subset_inter_left _ hsub)

private lemma sectionAt_screenSlab_zero {k : ℕ} {l : ℝ} (hl : 0 < l)
    {B S₀ Sₗ : Set (Euc k)} (hS₀ : S₀ ⊆ B) (hSₗ : Sₗ ⊆ B) :
    sectionAt (screenSlab l B S₀ Sₗ []) 0 = S₀ := by
  ext y
  rw [sectionAt, Set.mem_setOf_eq, screenSlab_empty_eq hl hS₀ hSₗ]
  simp [hl, show (-1 : ℝ) < 0 by norm_num]

private lemma sectionAt_screenSlab_top {k : ℕ} {l : ℝ} (hl : 0 < l)
    {B S₀ Sₗ : Set (Euc k)} (hS₀ : S₀ ⊆ B) (hSₗ : Sₗ ⊆ B) :
    sectionAt (screenSlab l B S₀ Sₗ []) l = Sₗ := by
  ext y
  rw [sectionAt, Set.mem_setOf_eq, screenSlab_empty_eq hl hS₀ hSₗ]
  simp [hl]

private lemma slabInterior_screenSlab_empty {k : ℕ} {l : ℝ} (hl : 0 < l)
    {a b : Fin k → ℝ} {S₀ Sₗ : Set (Euc k)} (hS₀ : S₀ ⊆ openBox a b) (hSₗ : Sₗ ⊆ openBox a b) :
    slabInterior l (screenSlab l (openBox a b) S₀ Sₗ []) = slabInterior l (boxSlab l a b) := by
  rw [slabInterior_boxSlab hl a b]
  ext ⟨t, y⟩
  simp only [slabInterior, screenSlab_empty_eq hl hS₀ hSₗ, Set.mem_inter_iff, Set.mem_union,
    Set.mem_prod, Set.mem_Ioo, Set.mem_univ, and_true]
  constructor
  · rintro ⟨((⟨_, hy⟩ | ⟨_, hy⟩) | ⟨_, hy⟩), ht⟩
    · exact ⟨ht, hS₀ hy⟩
    · exact ⟨ht, hSₗ hy⟩
    · exact ⟨ht, hy⟩
  · rintro ⟨ht, hy⟩
    exact ⟨Or.inr ⟨ht, hy⟩, ht⟩

/-- Double-integral kernel representation of `transmissionOp` on `screenSlab l (openBox a b) S₀ Sₗ []`. -/
private lemma transmissionOp_screenSlab_inner_eq {k : ℕ} (hk : 1 ≤ k) {E l : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) {a b : Fin k → ℝ} (hab : ∀ i, a i < b i)
    {S₀ Sₗ : Set (Euc k)} (hS₀o : IsOpen S₀) (hSₗo : IsOpen Sₗ)
    (hS₀ : S₀ ⊆ openBox a b) (hSₗ : Sₗ ⊆ openBox a b)
    (f : TestFnPlane k (sectionAt (screenSlab l (openBox a b) S₀ Sₗ []) 0))
    (g : TestFnPlane k (sectionAt (screenSlab l (openBox a b) S₀ Sₗ []) l)) :
    ⟪toL2Section g, transmissionOp k E l (screenSlab l (openBox a b) S₀ Sₗ []) (toL2Section f)⟫ =
      ∫ y : Euc k, g.toFun y * ∫ y' : Euc k, rectBoxKernel E l a b y y' * f.toFun y' := by
  have hO := isBoundedOpenSlab_screenSlab_empty hl hab hS₀o hSₗo hS₀ hSₗ
  rw [transmissionOp_inner_eq_endPairing hk hl hE hO f g]
  have hO_sub : screenSlab l (openBox a b) S₀ Sₗ [] ⊆ boxSlab l a b := by
    rw [screenSlab_empty_eq hl hS₀ hSₗ]
    rintro ⟨t, y⟩ ((⟨ht, hy⟩ | ⟨ht, hy⟩) | ⟨ht, hy⟩)
    · exact ⟨⟨ht.1, by linarith [ht.2]⟩, hS₀ hy⟩
    · exact ⟨⟨by linarith [ht.1], ht.2⟩, hSₗ hy⟩
    · exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, hy⟩
  have hf_box : tsupport f.toFun ⊆ openBox a b :=
    f.tsupport_subset.trans (by rw [sectionAt_screenSlab_zero hl hS₀ hSₗ]; exact hS₀)
  have hg_box : tsupport g.toFun ⊆ openBox a b :=
    g.tsupport_subset.trans (by rw [sectionAt_screenSlab_top hl hS₀ hSₗ]; exact hSₗ)
  let fB : TestFnPlane k (openBox a b) := ⟨f.toFun, f.contDiff, f.hasCompactSupport, hf_box⟩
  let gB : TestFnPlane k (openBox a b) := ⟨g.toFun, g.contDiff, g.hasCompactSupport, hg_box⟩
  -- Identify endPairing on O with endPairing on boxSlab l a b using identical slabInterior!
  have hpair_eq : endPairing hl hE hO.1 f g =
      ∑' j : Fin k → ℕ, gFunc E l (boxFreq a b j) * boxCoeff a b f.toFun j * boxCoeff a b g.toFun j := by
    rw [← box_endPairing_eq_tsum hl hE hab fB gB]
    obtain ⟨η₀, hη₀⟩ := SobolevTrace.exists_endLifting hl (Or.inl rfl) hO.1 f
    obtain ⟨ηₗ, hηₗ⟩ := SobolevTrace.exists_endLifting hl (Or.inr rfl) hO.1 g
    let u₀ := SobolevTrace.dirichletCorrOf hl hE ⟨η₀, hη₀.1, hη₀.2.1, hη₀.2.2.1⟩
    let uₗ := SobolevTrace.dirichletCorrOf hl hE ⟨ηₗ, hηₗ.1, hηₗ.2.1, hηₗ.2.2.1⟩
    have hu₀ := SobolevTrace.dirichletCorrOf_spec hl hE ⟨η₀, hη₀.1, hη₀.2.1, hη₀.2.2.1⟩
    have huₗ := SobolevTrace.dirichletCorrOf_spec hl hE ⟨ηₗ, hηₗ.1, hηₗ.2.1, hηₗ.2.2.1⟩
    have hη₀' : IsEndLifting k l (boxSlab l a b) 0 fB.toFun η₀ :=
      ⟨hη₀.1, hη₀.2.1, hη₀.2.2.1.trans hO_sub, hη₀.2.2.2⟩
    have hηₗ' : IsEndLifting k l (boxSlab l a b) l gB.toFun ηₗ :=
      ⟨hηₗ.1, hηₗ.2.1, hηₗ.2.2.1.trans hO_sub, hηₗ.2.2.2⟩
    have hint_eq : slabInterior l (screenSlab l (openBox a b) S₀ Sₗ []) = slabInterior l (boxSlab l a b) :=
      slabInterior_screenSlab_empty hl hS₀ hSₗ
    have hu₀' : IsDirichletCorrection k E l (boxSlab l a b) η₀ (embedH10CLM hO_sub u₀) := by
      intro v
      let vO : SlabTestFn k (slabInterior l (screenSlab l (openBox a b) S₀ Sₗ [])) :=
        ⟨v.toFun, v.contDiff, v.hasCompactSupport, by rw [hint_eq]; exact v.tsupport_subset⟩
      have hv_emb : toH10 v = embedH10CLM hO_sub (toH10 vO) := by
        rw [embedH10CLM_toH10]; rfl
      rw [hv_emb, energyForm_embedH10CLM hO_sub]; exact hu₀ vO
    have huₗ' : IsDirichletCorrection k E l (boxSlab l a b) ηₗ (embedH10CLM hO_sub uₗ) := by
      intro v
      let vO : SlabTestFn k (slabInterior l (screenSlab l (openBox a b) S₀ Sₗ [])) :=
        ⟨v.toFun, v.contDiff, v.hasCompactSupport, by rw [hint_eq]; exact v.tsupport_subset⟩
      have hv_emb : toH10 v = embedH10CLM hO_sub (toH10 vO) := by
        rw [embedH10CLM_toH10]; rfl
      rw [hv_emb, energyForm_embedH10CLM hO_sub]; exact huₗ vO
    rw [endPairing_eq hl hE hO.1 f g hη₀ hηₗ hu₀ huₗ,
      endPairing_eq hl hE (isOpen_boxSlab l a b) _ _ hη₀' hηₗ' hu₀' huₗ',
      energyForm_embedH10CLM hO_sub]
  rw [hpair_eq]
  -- Swap integrals and tsum for rectBoxKernel
  obtain ⟨hsum_dom, hbd⟩ := rectBoxKernel_term_bound hl hE hab
  set P : ℝ := (∏ i : Fin k, Real.sqrt (2 / (b i - a i))) ^ 2
  have hf_int : Integrable f.toFun := f.contDiff.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  have hg_int : Integrable g.toFun := g.contDiff.continuous.integrable_of_hasCompactSupport g.hasCompactSupport
  have hcoeff_f : ∀ j, boxCoeff a b f.toFun j = ∫ y' : Euc k, f.toFun y' * boxSine a b j y' := fun j => by
    unfold boxCoeff; rw [← integral_indicator (measurableSet_openBox a b)]
    congr 1; ext y'
    by_cases hy : y' ∈ openBox a b
    · simp [hy]
    · simp only [Set.indicator_of_notMem hy]
      have : f.toFun y' = 0 := by by_contra hne; exact hy (hf_box (subset_tsupport _ hne))
      simp [this]
  have hcoeff_g : ∀ j, boxCoeff a b g.toFun j = ∫ y : Euc k, g.toFun y * boxSine a b j y := fun j => by
    unfold boxCoeff; rw [← integral_indicator (measurableSet_openBox a b)]
    congr 1; ext y
    by_cases hy : y ∈ openBox a b
    · simp [hy]
    · simp only [Set.indicator_of_notMem hy]
      have : g.toFun y = 0 := by by_contra hne; exact hy (hg_box (subset_tsupport _ hne))
      simp [this]
  have hinner : ∀ y : Euc k,
      ∫ y' : Euc k, rectBoxKernel E l a b y y' * f.toFun y' =
        ∑' j : Fin k → ℕ, (gFunc E l (boxFreq a b j) * boxCoeff a b f.toFun j) * boxSine a b j y := by
    intro y
    have hrew : (fun y' : Euc k => rectBoxKernel E l a b y y' * f.toFun y') =
        fun y' => ∑' j : Fin k → ℕ,
          (gFunc E l (boxFreq a b j) * boxSine a b j y * boxSine a b j y') * f.toFun y' := by
      ext y'; unfold rectBoxKernel; exact (tsum_mul_right).symm
    rw [hrew, MeasureTheory.integral_tsum]
    · refine tsum_congr fun j => ?_
      have hpull : (fun y' : Euc k =>
          (gFunc E l (boxFreq a b j) * boxSine a b j y * boxSine a b j y') * f.toFun y') =
          fun y' => (gFunc E l (boxFreq a b j) * boxSine a b j y) * (f.toFun y' * boxSine a b j y') := by
        ext y'; ring
      rw [hpull, integral_const_mul, ← hcoeff_f j]; ring
    · intro j
      exact ((continuous_const.mul (contDiff_boxSine a b j).continuous).mul
        f.contDiff.continuous).aestronglyMeasurable
    · have hle : ∑' j : Fin k → ℕ, ∫⁻ y' : Euc k,
            ‖(gFunc E l (boxFreq a b j) * boxSine a b j y * boxSine a b j y') * f.toFun y'‖ₑ ≤
          (∑' j : Fin k → ℕ, ENNReal.ofReal (P * gFunc E l (boxFreq a b j))) *
            ∫⁻ y' : Euc k, ‖f.toFun y'‖ₑ := by
        rw [← ENNReal.tsum_mul_right]
        refine tsum_le_tsum fun j => ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono fun y' => ?_
        rw [eNorm_mul]
        refine mul_le_mul_of_nonneg_right ?_ zero_le
        rw [Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (by simpa [Real.norm_eq_abs, P] using hbd j y y')
      refine (lt_of_le_of_lt hle (ENNReal.mul_lt_top ?_ hf_int.2)).ne
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun j => mul_nonneg (sq_nonneg _) (FreeSlab.gFunc_pos hl hE (boxFreq_nonneg a b j)).le)
        hsum_dom]
      exact ENNReal.ofReal_lt_top
  simp_rw [hinner]
  have houter : (fun y : Euc k => g.toFun y * ∑' j : Fin k → ℕ,
      (gFunc E l (boxFreq a b j) * boxCoeff a b f.toFun j) * boxSine a b j y) =
      fun y => ∑' j : Fin k → ℕ,
        g.toFun y * ((gFunc E l (boxFreq a b j) * boxCoeff a b f.toFun j) * boxSine a b j y) := by
    ext y; rw [tsum_mul_left]
  rw [houter, MeasureTheory.integral_tsum]
  · refine tsum_congr fun j => ?_
    have hpull : (fun y : Euc k =>
        g.toFun y * ((gFunc E l (boxFreq a b j) * boxCoeff a b f.toFun j) * boxSine a b j y)) =
        fun y => (gFunc E l (boxFreq a b j) * boxCoeff a b f.toFun j) *
          (g.toFun y * boxSine a b j y) := by ext y; ring
    rw [hpull, integral_const_mul, ← hcoeff_g j]
  · intro j
    exact (g.contDiff.continuous.mul
      (continuous_const.mul (contDiff_boxSine a b j).continuous)).aestronglyMeasurable
  · have hterm_bd : ∀ (j : Fin k → ℕ) (y : Euc k),
        ‖(gFunc E l (boxFreq a b j) * boxCoeff a b f.toFun j) * boxSine a b j y‖ ≤
          P * gFunc E l (boxFreq a b j) * ∫ y' : Euc k, |f.toFun y'| := fun j y => by
      rw [hcoeff_f j]
      have hrew : (gFunc E l (boxFreq a b j) * ∫ y' : Euc k, f.toFun y' * boxSine a b j y') *
          boxSine a b j y =
          ∫ y' : Euc k, (gFunc E l (boxFreq a b j) * boxSine a b j y * boxSine a b j y') *
            f.toFun y' := by
        rw [mul_assoc, mul_comm (∫ y', _), ← mul_assoc, ← integral_const_mul]
        congr 1; ext y'; ring
      rw [hrew]
      calc ‖∫ y' : Euc k, (gFunc E l (boxFreq a b j) * boxSine a b j y * boxSine a b j y') *
              f.toFun y'‖
          ≤ ∫ y' : Euc k, ‖(gFunc E l (boxFreq a b j) * boxSine a b j y * boxSine a b j y') *
              f.toFun y'‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ y' : Euc k, (P * gFunc E l (boxFreq a b j)) * |f.toFun y'| := by
            refine integral_mono ?_ (hf_int.norm.const_mul _) fun y' => ?_
            · exact (((continuous_const.mul (contDiff_boxSine a b j).continuous).mul
                f.contDiff.continuous).integrable_of_hasCompactSupport
                f.hasCompactSupport.mul_left).norm
            · rw [norm_mul, Real.norm_eq_abs (f.toFun y')]
              exact mul_le_mul_of_nonneg_right (by simpa [P] using hbd j y y') (abs_nonneg _)
        _ = P * gFunc E l (boxFreq a b j) * ∫ y' : Euc k, |f.toFun y'| := integral_const_mul _ _
    have hle : ∑' j : Fin k → ℕ, ∫⁻ y : Euc k,
          ‖g.toFun y * ((gFunc E l (boxFreq a b j) * boxCoeff a b f.toFun j) * boxSine a b j y)‖ₑ ≤
        (∑' j : Fin k → ℕ, ENNReal.ofReal (P * gFunc E l (boxFreq a b j) * ∫ y', |f.toFun y'|)) *
          ∫⁻ y : Euc k, ‖g.toFun y‖ₑ := by
      rw [← ENNReal.tsum_mul_right]
      refine tsum_le_tsum fun j => ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun y => ?_
      rw [eNorm_mul, mul_comm ‖g.toFun y‖ₑ]
      refine mul_le_mul_of_nonneg_right ?_ zero_le
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (by simpa [Real.norm_eq_abs] using hterm_bd j y)
    refine (lt_of_le_of_lt hle (ENNReal.mul_lt_top ?_ hg_int.2)).ne
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun j => mul_nonneg (mul_nonneg (sq_nonneg _) (FreeSlab.gFunc_pos hl hE (boxFreq_nonneg a b j)).le)
        (integral_nonneg fun _ => abs_nonneg _))
      (hsum_dom.mul_right _)]
    exact ENNReal.ofReal_lt_top

/-! ### Method of images for `rectBoxKernel E 1 a b` -/

/-- 1D rectangular image of `t` under `(m, σ) : ℤ × Bool`:
`σ = false` translates by `2 m (b - a)`; `σ = true` reflects across `a` and translates by `2 m (b - a)`. -/
def boxImage1d (a b : ℝ) (m : ℤ) (σ : Bool) (t : ℝ) : ℝ :=
  if σ then 2 * a - t + 2 * (m : ℝ) * (b - a) else t + 2 * (m : ℝ) * (b - a)

/-- `k`-dimensional rectangular image of `y'` under `(m, σ)`. -/
def boxImage {k : ℕ} (a b : Fin k → ℝ) (m : Fin k → ℤ) (σ : Fin k → Bool) (y' : Euc k) : Euc k :=
  WithLp.toLp 2 fun i : Fin k => boxImage1d (a i) (b i) (m i) (σ i) (y' i)

/-- Alternating reflection sign `∏ i, (if σ i then -1 else 1)`. -/
def boxSign {k : ℕ} (σ : Fin k → Bool) : ℝ :=
  ∏ i : Fin k, if σ i then (-1 : ℝ) else 1

private lemma abs_boxSign {k : ℕ} (σ : Fin k → Bool) : |boxSign σ| = 1 := by
  unfold boxSign; rw [Finset.abs_prod]
  refine Finset.prod_eq_one fun i _ => by cases σ i <;> simp

private lemma boxImage_flip_swap {k : ℕ} (E l : ℝ) (a b : Fin k → ℝ)
    (m : Fin k → ℤ) (σ : Fin k → Bool) (y y' : Euc k) :
    freeKernel k E l (boxImage a b m σ y - y') =
      freeKernel k E l (y - boxImage a b (fun i => if σ i then m i else -m i) σ y') := by
  have heq : boxImage a b m σ y - y' =
      signFlip (fun i => !(σ i)) (y - boxImage a b (fun i => if σ i then m i else -m i) σ y') := by
    ext i
    simp only [boxImage, boxImage1d, signFlip_apply, PiLp.sub_apply]
    cases σ i <;> simp <;> ring
  rw [heq, freeKernel_signFlip]

private lemma boxSine_boxImage {k : ℕ} {a b : Fin k → ℝ} (hab : ∀ i, a i < b i)
    (m : Fin k → ℤ) (σ : Fin k → Bool) (j : Fin k → ℕ) (y : Euc k) :
    boxSine a b j (boxImage a b m σ y) = boxSign σ * boxSine a b j y := by
  unfold boxSine boxSign
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hL : b i - a i ≠ 0 := (sub_pos.mpr (hab i)).ne'
  simp only [boxImage, boxImage1d]
  cases σ i
  · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    congr 1
    have harg : Real.pi * ((j i + 1 : ℕ) : ℝ) * (y i + 2 * (m i : ℝ) * (b i - a i) - a i) / (b i - a i) =
        Real.pi * ((j i + 1 : ℕ) : ℝ) * (y i - a i) / (b i - a i) +
          (((m i : ℤ) * ((j i + 1 : ℕ) : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast; field_simp [hL]; ring
    rw [harg, Real.sin_add_int_mul_two_pi]
  · simp only [↓reduceIte]
    have harg : Real.pi * ((j i + 1 : ℕ) : ℝ) * (2 * a i - y i + 2 * (m i : ℝ) * (b i - a i) - a i) / (b i - a i) =
        -(Real.pi * ((j i + 1 : ℕ) : ℝ) * (y i - a i) / (b i - a i)) +
          (((m i : ℤ) * ((j i + 1 : ℕ) : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast; field_simp [hL]; ring
    rw [harg, Real.sin_add_int_mul_two_pi, Real.sin_neg]; ring

private lemma summable_exp_neg_abs_int {c : ℝ} (hc : 0 < c) :
    Summable (fun m : ℤ => Real.exp (-c * |(m : ℝ)|)) := by
  have hq : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc)
  have hnat : Summable (fun n : ℕ => Real.exp (-c * (n : ℝ))) := by
    have hrew : (fun n : ℕ => Real.exp (-c * (n : ℝ))) = fun n => (Real.exp (-c)) ^ n := by
      ext n; rw [← Real.exp_natCast_mul]; congr 1; ring
    rw [hrew]; exact summable_geometric_of_lt_one (Real.exp_pos _).le hq
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨hnat.congr fun n => by simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)],
    hnat.congr fun n => by simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]⟩

private lemma summable_pi_prod_int {k : ℕ} {f : Fin k → ℤ → ℝ}
    (hnn : ∀ i m, 0 ≤ f i m) (hsum : ∀ i, Summable (f i)) :
    Summable (fun m : Fin k → ℤ => ∏ i : Fin k, f i (m i)) ∧
      ∑' m : Fin k → ℤ, ∏ i : Fin k, f i (m i) = ∏ i : Fin k, ∑' n : ℤ, f i n := by
  induction k with
  | zero =>
    refine ⟨Summable.of_finite, ?_⟩; rw [tsum_fintype]; simp
  | succ k ih =>
    obtain ⟨hsum', htsum'⟩ := ih (f := fun i => f i.succ) (fun i n => hnn i.succ n) (fun i => hsum i.succ)
    let e : (ℤ × (Fin k → ℤ)) ≃ (Fin (k + 1) → ℤ) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun g => (g 0, fun i => g i.succ)
        left_inv := fun ⟨a, g⟩ => by ext <;> simp
        right_inv := fun g => by ext i; refine Fin.cases ?_ ?_ i <;> simp }
    have hcomp : ∀ p : ℤ × (Fin k → ℤ),
        (∏ i : Fin (k + 1), f i (e p i)) = f 0 p.1 * ∏ i : Fin k, f i.succ (p.2 i) := fun p => by
      rw [Fin.prod_univ_succ]; simp [e]
    have hmul : Summable (fun p : ℤ × (Fin k → ℤ) => f 0 p.1 * ∏ i : Fin k, f i.succ (p.2 i)) :=
      Summable.mul_of_nonneg (hsum 0) hsum' (fun n => hnn 0 n)
        (fun j => Finset.prod_nonneg fun i _ => hnn i.succ (j i))
    have hsum_e : Summable (fun m : Fin (k + 1) → ℤ => ∏ i : Fin (k + 1), f i (m i)) := by
      rw [← e.summable_iff]; exact hmul.congr fun p => (hcomp p).symm
    refine ⟨hsum_e, ?_⟩
    rw [← e.tsum_eq]; simp_rw [hcomp]
    rw [← tsum_mul_tsum_of_summable_norm (hsum 0).norm hsum'.norm, htsum', Fin.prod_univ_succ]

/-- Uniform summable domination of image terms on bounded sets of `y` (for fixed `y'`). -/
private lemma image_term_dom {k : ℕ} (hk : 1 ≤ k) {E : ℝ} (hE : E < Real.pi ^ 2)
    {a b : Fin k → ℝ} (hab : ∀ i, a i < b i) (y' : Euc k) (R : ℝ) :
    ∃ g : (Fin k → ℤ) → ℝ, Summable g ∧
      ∀ (m : Fin k → ℤ) (σ : Fin k → Bool) (y : Euc k), ‖y‖ ≤ R →
        |boxSign σ * freeKernel k E 1 (y - boxImage a b m σ y')| ≤ g m := by
  have hE1 : E < Real.pi ^ 2 / (1 : ℝ) ^ 2 := by simpa using hE
  set α := Real.sqrt (Real.pi ^ 2 - E)
  have hα : 0 < α := Real.sqrt_pos.mpr (by linarith)
  obtain ⟨C, hC_pos, hC⟩ := freeKernel_exp_decay_unit (k := k) hk hE
  set c : ℝ := α / (2 * ((k : ℝ) + 1))
  have hc : 0 < c := by positivity
  let M : Fin k → ℝ := fun i => max R 0 + 2 * |a i| + |y' i|
  let f : Fin k → ℤ → ℝ := fun i n =>
    Real.exp (c * M i) * Real.exp (-(c * (2 * (b i - a i))) * |(n : ℝ)|)
  have hf_sum : ∀ i, Summable (f i) := fun i => by
    have hpos : 0 < c * (2 * (b i - a i)) := by
      have : 0 < b i - a i := sub_pos.mpr (hab i); positivity
    exact (summable_exp_neg_abs_int hpos).mul_left _
  obtain ⟨hprod_sum, _⟩ := summable_pi_prod_int (fun _ _ => by positivity) hf_sum
  refine ⟨fun m => C * ∏ i : Fin k, f i (m i), hprod_sum.mul_left C, fun m σ y hy => ?_⟩
  rw [abs_mul, abs_boxSign, one_mul, abs_of_nonneg (freeKernel_nonneg hk one_pos hE1 _)]
  refine (hC _).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ hC_pos.le
  have hprod_eq : ∏ i : Fin k, f i (m i) =
      Real.exp (∑ i : Fin k, (c * M i - c * (2 * (b i - a i)) * |(m i : ℝ)|)) := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    dsimp only [f]; rw [← Real.exp_add]; congr 1; ring
  rw [hprod_eq]
  refine Real.exp_le_exp.mpr ?_
  have hcoord : ∀ i : Fin k,
      2 * (b i - a i) * |(m i : ℝ)| - M i ≤ ‖y - boxImage a b m σ y'‖ := by
    intro i
    have hL : 0 < b i - a i := sub_pos.mpr (hab i)
    have h1 : |(y - boxImage a b m σ y') i| ≤ ‖y - boxImage a b m σ y'‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - boxImage a b m σ y') i
    have hyi : |y i| ≤ max R 0 := by
      have h0 : |y i| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y i
      exact h0.trans (hy.trans (le_max_left R 0))
    have h2 : 2 * (b i - a i) * |(m i : ℝ)| - M i ≤ |(y - boxImage a b m σ y') i| := by
      simp only [PiLp.sub_apply, boxImage, boxImage1d]
      cases σ i <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · have htri : |2 * (m i : ℝ) * (b i - a i)| ≤ |y i - (y' i + 2 * (m i : ℝ) * (b i - a i))| + |y i - y' i| := by
          have hrew : 2 * (m i : ℝ) * (b i - a i) = (y i - y' i) - (y i - (y' i + 2 * (m i : ℝ) * (b i - a i))) := by ring
          have h1 := abs_sub (y i - y' i) (y i - (y' i + 2 * (m i : ℝ) * (b i - a i)))
          rw [← hrew] at h1; linarith
        rw [abs_mul, abs_mul, abs_of_pos (two_pos (α := ℝ)), abs_of_pos hL] at htri
        have h3 : |y i - y' i| ≤ M i := by
          dsimp only [M]; linarith [abs_sub (y i) (y' i), abs_nonneg (a i)]
        linarith
      · have htri : |2 * (m i : ℝ) * (b i - a i)| ≤
            |y i - (2 * a i - y' i + 2 * (m i : ℝ) * (b i - a i))| + |y i - 2 * a i + y' i| := by
          have hrew : 2 * (m i : ℝ) * (b i - a i) =
              (y i - 2 * a i + y' i) - (y i - (2 * a i - y' i + 2 * (m i : ℝ) * (b i - a i))) := by ring
          have h1 := abs_sub (y i - 2 * a i + y' i) (y i - (2 * a i - y' i + 2 * (m i : ℝ) * (b i - a i)))
          rw [← hrew] at h1; linarith
        rw [abs_mul, abs_mul, abs_of_pos (two_pos (α := ℝ)), abs_of_pos hL] at htri
        have h3 : |y i - 2 * a i + y' i| ≤ M i := by
          have h4 : |y i - 2 * a i + y' i| ≤ |y i| + |2 * a i| + |y' i| := by
            have ha := abs_add_le (y i - 2 * a i) (y' i)
            have hb := abs_sub (y i) (2 * a i)
            linarith
          rw [abs_mul, abs_of_pos (two_pos (α := ℝ))] at h4
          dsimp only [M]; linarith
        linarith
    linarith
  have hsum_le : ∑ i : Fin k, (c * (2 * (b i - a i)) * |(m i : ℝ)| - c * M i) ≤
      (α / 2) * ‖y - boxImage a b m σ y'‖ := by
    calc ∑ i : Fin k, (c * (2 * (b i - a i)) * |(m i : ℝ)| - c * M i)
        ≤ ∑ _i : Fin k, c * ‖y - boxImage a b m σ y'‖ := by
          refine Finset.sum_le_sum fun i _ => ?_
          have := mul_le_mul_of_nonneg_left (hcoord i) hc.le; linarith
      _ = (k : ℝ) * (c * ‖y - boxImage a b m σ y'‖) := by simp
      _ ≤ ((k : ℝ) + 1) * (c * ‖y - boxImage a b m σ y'‖) := by
          nlinarith [norm_nonneg (y - boxImage a b m σ y')]
      _ = (α / 2) * ‖y - boxImage a b m σ y'‖ := by
          dsimp only [c]; field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]
  have hneg : ∑ i : Fin k, (c * M i - c * (2 * (b i - a i)) * |(m i : ℝ)|) =
      -∑ i : Fin k, (c * (2 * (b i - a i)) * |(m i : ℝ)| - c * M i) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
  rw [hneg]; linarith

/-- **Method of images for a rectangular box**: for `k ≥ 1`, `E < π²`, `a i < b i`,
and `y, y' ∈ openBox a b`, the spectral box kernel equals the alternating sum of free kernels
over all rectangular reflections/translations of `y'`. -/
theorem rectBoxKernel_eq_image_tsum {k : ℕ} (hk : 1 ≤ k) {E : ℝ} (hE : E < Real.pi ^ 2)
    {a b : Fin k → ℝ} (hab : ∀ i, a i < b i) (y y' : Euc k) (hy : y ∈ openBox a b) :
    rectBoxKernel E 1 a b y y' =
      ∑' m : Fin k → ℤ, ∑ σ : Fin k → Bool,
        boxSign σ * freeKernel k E 1 (y - boxImage a b m σ y') := by
  have hE1 : E < Real.pi ^ 2 / (1 : ℝ) ^ 2 := by simpa using hE
  let H : Euc k → ℝ := fun z =>
    ∑' m : Fin k → ℤ, ∑ σ : Fin k → Bool,
      boxSign σ * freeKernel k E 1 (z - boxImage a b m σ y')
  -- Step 1: Continuity of H on all of Euc k (locally uniform M-test on balls of radius R)
  have hH_cont : Continuous H := by
    rw [continuous_iff_continuousAt]
    intro z₀
    obtain ⟨g, hg_sum, hg_bd⟩ := image_term_dom hk hE hab y' (‖z₀‖ + 1)
    have hcont_ball : ContinuousOn H (Metric.ball z₀ 1) := by
      refine (continuousOn_tsum (u := fun m => (2 : ℝ) ^ k * g m)
        (fun m => (continuous_finset_sum_loc Finset.univ _ fun σ _ =>
          continuous_const.mul ((continuous_freeKernel one_pos hE1).comp
            (continuous_id.sub continuous_const))).continuousOn)
        (hg_sum.mul_left _) fun m z hz => ?_)
      have hz_norm : ‖z‖ ≤ ‖z₀‖ + 1 := by
        have h1 : ‖z - z₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
        have h2 : ‖z‖ ≤ ‖z - z₀‖ + ‖z₀‖ := by simpa using norm_add_le (z - z₀) z₀
        linarith
      rw [Real.norm_eq_abs]
      calc |∑ σ : Fin k → Bool, boxSign σ * freeKernel k E 1 (z - boxImage a b m σ y')|
          ≤ ∑ σ : Fin k → Bool, |boxSign σ * freeKernel k E 1 (z - boxImage a b m σ y')| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _σ : Fin k → Bool, g m := Finset.sum_le_sum fun σ _ => hg_bd m σ z hz_norm
        _ = (2 : ℝ) ^ k * g m := by
            simp [Finset.sum_const, Fintype.card_pi, Fintype.card_bool, Fintype.card_fin]
    exact hcont_ball.continuousAt (Metric.ball_mem_nhds z₀ one_pos)
  -- Step 2: H vanishes on every face z i₀ = a i₀ or z i₀ = b i₀
  have hH_bdry : ∀ z : Euc k, (∀ i, z i ∈ Set.Icc (a i) (b i)) →
      (∃ i, z i = a i ∨ z i = b i) → H z = 0 := by
    intro z _ ⟨i₀, hi₀⟩
    obtain ⟨g, hg_sum, hg_bd⟩ := image_term_dom hk hE hab y' ‖z‖
    have hsum_m : ∀ σ : Fin k → Bool,
        Summable (fun m : Fin k → ℤ => boxSign σ * freeKernel k E 1 (z - boxImage a b m σ y')) :=
      fun σ => Summable.of_norm_bounded hg_sum fun m => by
        rw [Real.norm_eq_abs]; exact hg_bd m σ z le_rfl
    have hH_swap : H z = ∑ σ : Fin k → Bool, ∑' m : Fin k → ℤ,
        boxSign σ * freeKernel k E 1 (z - boxImage a b m σ y') := by
      dsimp only [H]
      exact Summable.tsum_finsetSum fun σ _ => hsum_m σ
    rw [hH_swap]
    -- Pair σ with flip_σ = Function.update σ i₀ (!(σ i₀))
    let flipS : (Fin k → Bool) ≃ (Fin k → Bool) :=
      { toFun := fun σ => Function.update σ i₀ (!(σ i₀))
        invFun := fun σ => Function.update σ i₀ (!(σ i₀))
        left_inv := fun σ => by ext i; by_cases h : i = i₀ <;> simp [h]
        right_inv := fun σ => by ext i; by_cases h : i = i₀ <;> simp [h] }
    have hsign_flip : ∀ σ : Fin k → Bool, boxSign (flipS σ) = -boxSign σ := fun σ => by
      unfold boxSign
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
      have h1 : (if flipS σ i₀ then (-1 : ℝ) else 1) = -(if σ i₀ then (-1 : ℝ) else 1) := by
        dsimp [flipS]; simp; cases σ i₀ <;> simp
      have h2 : ∏ i ∈ Finset.univ.erase i₀, (if flipS σ i then (-1 : ℝ) else 1) =
          ∏ i ∈ Finset.univ.erase i₀, (if σ i then (-1 : ℝ) else 1) :=
        Finset.prod_congr rfl fun i hi => by dsimp [flipS]; simp [Finset.ne_of_mem_erase hi]
      rw [h1, h2, neg_mul]
    rcases hi₀ with hza | hzb
    · let flipM : (Fin k → ℤ) ≃ (Fin k → ℤ) :=
        { toFun := fun m => Function.update m i₀ (-m i₀)
          invFun := fun m => Function.update m i₀ (-m i₀)
          left_inv := fun m => by ext i; by_cases h : i = i₀ <;> simp [h]
          right_inv := fun m => by ext i; by_cases h : i = i₀ <;> simp [h] }
      have hpair_neg : ∀ σ : Fin k → Bool,
          (∑' m : Fin k → ℤ, boxSign (flipS σ) * freeKernel k E 1 (z - boxImage a b m (flipS σ) y')) =
          -(∑' m : Fin k → ℤ, boxSign σ * freeKernel k E 1 (z - boxImage a b m σ y')) := by
        intro σ
        rw [← Equiv.tsum_eq flipM, ← tsum_neg]
        refine tsum_congr fun m => ?_
        have hker : freeKernel k E 1 (z - boxImage a b (flipM m) (flipS σ) y') =
            freeKernel k E 1 (z - boxImage a b m σ y') := by
          have heq : z - boxImage a b (flipM m) (flipS σ) y' =
              signFlip (fun i => decide (i ≠ i₀)) (z - boxImage a b m σ y') := by
            ext i
            simp only [PiLp.sub_apply, boxImage, boxImage1d, signFlip_apply, flipM, flipS,
              Equiv.coe_fn_mk]
            by_cases hi : i = i₀
            · subst hi
              simp only [Function.update_self, hza]
              cases σ i <;> simp <;> ring
            · simp [hi]
          rw [heq, freeKernel_signFlip]
        rw [hsign_flip σ, hker, neg_mul]
      have h1 := Equiv.sum_comp flipS (fun σ : Fin k → Bool =>
        ∑' m : Fin k → ℤ, boxSign σ * freeKernel k E 1 (z - boxImage a b m σ y'))
      simp_rw [hpair_neg, Finset.sum_neg_distrib] at h1
      linarith
    · let flipM : (Fin k → ℤ) ≃ (Fin k → ℤ) :=
        { toFun := fun m => Function.update m i₀ (1 - m i₀)
          invFun := fun m => Function.update m i₀ (1 - m i₀)
          left_inv := fun m => by ext i; by_cases h : i = i₀ <;> simp [h]
          right_inv := fun m => by ext i; by_cases h : i = i₀ <;> simp [h] }
      have hpair_neg : ∀ σ : Fin k → Bool,
          (∑' m : Fin k → ℤ, boxSign (flipS σ) * freeKernel k E 1 (z - boxImage a b m (flipS σ) y')) =
          -(∑' m : Fin k → ℤ, boxSign σ * freeKernel k E 1 (z - boxImage a b m σ y')) := by
        intro σ
        rw [← Equiv.tsum_eq flipM, ← tsum_neg]
        refine tsum_congr fun m => ?_
        have hker : freeKernel k E 1 (z - boxImage a b (flipM m) (flipS σ) y') =
            freeKernel k E 1 (z - boxImage a b m σ y') := by
          have heq : z - boxImage a b (flipM m) (flipS σ) y' =
              signFlip (fun i => decide (i ≠ i₀)) (z - boxImage a b m σ y') := by
            ext i
            simp only [PiLp.sub_apply, boxImage, boxImage1d, signFlip_apply, flipM, flipS,
              Equiv.coe_fn_mk]
            by_cases hi : i = i₀
            · subst hi
              simp only [Function.update_self, hzb]
              cases σ i <;> simp <;> ring
            · simp [hi]
          rw [heq, freeKernel_signFlip]
        rw [hsign_flip σ, hker, neg_mul]
      have h1 := Equiv.sum_comp flipS (fun σ : Fin k → Bool =>
        ∑' m : Fin k → ℤ, boxSign σ * freeKernel k E 1 (z - boxImage a b m σ y'))
      simp_rw [hpair_neg, Finset.sum_neg_distrib] at h1
      linarith
  -- Step 3: boxCoeff of H equals gFunc E 1 (boxFreq a b j) * boxSine a b j y'
  have hH_coeff : ∀ j : Fin k → ℕ,
      ∫ z in openBox a b, H z * boxSine a b j z = gFunc E 1 (boxFreq a b j) * boxSine a b j y' := by
    intro j
    have hK_cpt : IsCompact (WithLp.toLp 2 '' Set.univ.pi (fun i : Fin k => Set.Icc (a i) (b i))) :=
      (isCompact_univ_pi fun i => isCompact_Icc).image (PiLp.continuous_toLp 2 (fun _ : Fin k => ℝ))
    obtain ⟨R, hR⟩ := hK_cpt.isBounded.subset_closedBall (0 : Euc k)
    have hbox_subK : openBox a b ⊆ WithLp.toLp 2 '' Set.univ.pi (fun i : Fin k => Set.Icc (a i) (b i)) :=
      fun z hz => ⟨WithLp.ofLp z, fun i _ => ⟨(hz i).1.le, (hz i).2.le⟩, rfl⟩
    have hbox_R : ∀ z ∈ openBox a b, ‖z‖ ≤ R := fun z hz => by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR (hbox_subK hz)
    have hvol_fin : volume (openBox a b) < ⊤ :=
      lt_of_le_of_lt (measure_mono hbox_subK) hK_cpt.measure_lt_top
    obtain ⟨g, hg_sum, hg_bd⟩ := image_term_dom hk hE hab y' R
    set Q : ℝ := ∏ i : Fin k, Real.sqrt (2 / (b i - a i))
    have hQ_nn : 0 ≤ Q := Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _
    have hrew : (fun z : Euc k => H z * boxSine a b j z) =
        fun z => ∑' m : Fin k → ℤ,
          (∑ σ : Fin k → Bool, boxSign σ * freeKernel k E 1 (z - boxImage a b m σ y')) *
            boxSine a b j z := by
      ext z; dsimp only [H]; exact (tsum_mul_right).symm
    rw [hrew, MeasureTheory.integral_tsum]
    · have hswap_σ : ∀ m : Fin k → ℤ,
          ∫ z in openBox a b,
              (∑ σ : Fin k → Bool, boxSign σ * freeKernel k E 1 (z - boxImage a b m σ y')) *
                boxSine a b j z =
            ∑ σ : Fin k → Bool, ∫ z in openBox a b,
              boxSign σ * freeKernel k E 1 (z - boxImage a b m σ y') * boxSine a b j z := by
        intro m
        simp_rw [Finset.sum_mul]
        refine integral_finset_sum_loc _ _ fun σ _ => ?_
        have hcont : Continuous (fun z : Euc k =>
            boxSign σ * freeKernel k E 1 (z - boxImage a b m σ y') * boxSine a b j z) :=
          (continuous_const.mul ((continuous_freeKernel one_pos hE1).comp
            (continuous_id.sub continuous_const))).mul (contDiff_boxSine a b j).continuous
        exact (hcont.continuousOn.integrableOn_compact hK_cpt).mono_set hbox_subK
      simp_rw [hswap_σ]
      have hterm_summ_m : ∀ σ : Fin k → Bool, Summable (fun m : Fin k → ℤ =>
          ∫ z in openBox a b, boxSign σ * freeKernel k E 1 (z - boxImage a b m σ y') *
            boxSine a b j z) := by
        intro σ
        refine Summable.of_norm_bounded (hg_sum.mul_left (Q * (volume (openBox a b)).toReal)) fun m => ?_
        calc ‖∫ z in openBox a b, boxSign σ * freeKernel k E 1 (z - boxImage a b m σ y') * boxSine a b j z‖
            ≤ ∫ z in openBox a b, ‖boxSign σ * freeKernel k E 1 (z - boxImage a b m σ y') * boxSine a b j z‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ _z in openBox a b, g m * Q := by
              refine setIntegral_mono_on ?_ (integrableOn_const hvol_fin.ne) (measurableSet_openBox a b) fun z hz => ?_
              · have hcont : Continuous (fun z : Euc k =>
                    ‖boxSign σ * freeKernel k E 1 (z - boxImage a b m σ y') * boxSine a b j z‖) :=
                  ((continuous_const.mul ((continuous_freeKernel one_pos hE1).comp
                    (continuous_id.sub continuous_const))).mul (contDiff_boxSine a b j).continuous).norm
                exact (hcont.continuousOn.integrableOn_compact hK_cpt).mono_set hbox_subK
              · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
                exact mul_le_mul (hg_bd m σ z (hbox_R z hz)) (abs_boxSine_le a b j z)
                  (abs_nonneg _) (le_trans (abs_nonneg _) (hg_bd m σ z (hbox_R z hz)))
          _ = Q * (volume (openBox a b)).toReal * g m := by
              rw [setIntegral_const, smul_eq_mul, Measure.real]; ring
      -- Swap tsum_m and sum_σ!
      rw [Summable.tsum_finsetSum fun σ _ => hterm_summ_m σ]
      -- For each fixed σ, reindex m by the involution ψ_σ m i = if σ i then m i else -m i!
      let cell : ((Fin k → ℤ) × (Fin k → Bool)) → Set (Euc k) := fun p =>
        {w : Euc k | ∀ i : Fin k,
          let q : ℤ := if p.2 i then 2 * p.1 i - 1 else 2 * p.1 i
          a i + (q : ℝ) * (b i - a i) < w i ∧ w i < a i + ((q : ℝ) + 1) * (b i - a i)}
      have hcell_int : ∀ (σ : Fin k → Bool) (m : Fin k → ℤ),
          ∫ z in openBox a b,
              boxSign σ * freeKernel k E 1 (z - boxImage a b (fun i => if σ i then m i else -m i) σ y') *
                boxSine a b j z =
            ∫ w in cell (m, σ), freeKernel k E 1 (w - y') * boxSine a b j w := by
        intro σ m
        let φ : Euc k → Euc k := fun z => boxImage a b m σ z
        let cVec : Euc k := WithLp.toLp 2 fun i =>
          if σ i then 2 * a i + 2 * (m i : ℝ) * (b i - a i) else 2 * (m i : ℝ) * (b i - a i)
        have hφ_eq : φ = (fun v => v + cVec) ∘ (signFlip (fun i => !(σ i))) := by
          ext z i
          simp only [φ, boxImage, boxImage1d, Function.comp_apply, PiLp.add_apply, cVec,
            signFlip_apply]
          cases σ i <;> simp <;> ring
        have hφ_mp : MeasurePreserving φ volume volume := by
          rw [hφ_eq]
          exact (measurePreserving_add_right volume cVec).comp (signFlip (fun i => !(σ i))).measurePreserving
        have hφ_emb : MeasurableEmbedding φ := by
          rw [hφ_eq]
          exact (Homeomorph.addRight cVec).measurableEmbedding.comp
            (signFlip (fun i => !(σ i))).toHomeomorph.measurableEmbedding
        have hpre : φ ⁻¹' cell (m, σ) = openBox a b := by
          ext z
          simp only [mem_preimage, cell, openBox, mem_setOf_eq, φ, boxImage, boxImage1d]
          refine forall_congr' fun i => ?_
          cases σ i <;> simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_sub, Int.cast_mul,
            Int.cast_ofNat, Int.cast_one] <;> constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
        rw [← hφ_mp.setIntegral_preimage_emb hφ_emb (fun w => freeKernel k E 1 (w - y') * boxSine a b j w) (cell (m, σ)),
          hpre]
        refine setIntegral_congr_fun (measurableSet_openBox a b) fun z _ => ?_
        dsimp only [φ]
        rw [boxSine_boxImage hab m σ j z, boxImage_flip_swap E 1 a b m σ z y']
        ring
      have hreindex : ∀ σ : Fin k → Bool,
          (∑' m : Fin k → ℤ,
            ∫ z in openBox a b, boxSign σ * freeKernel k E 1 (z - boxImage a b m σ y') * boxSine a b j z) =
          ∑' m : Fin k → ℤ, ∫ w in cell (m, σ), freeKernel k E 1 (w - y') * boxSine a b j w := by
        intro σ
        let ψσ : (Fin k → ℤ) ≃ (Fin k → ℤ) :=
          { toFun := fun m i => if σ i then m i else -m i
            invFun := fun m i => if σ i then m i else -m i
            left_inv := fun m => by ext i; cases h : σ i <;> simp [h]
            right_inv := fun m => by ext i; cases h : σ i <;> simp [h] }
        rw [← Equiv.tsum_eq ψσ]
        exact tsum_congr fun m => hcell_int σ m
      simp_rw [hreindex]
      have hcell_meas : ∀ p : (Fin k → ℤ) × (Fin k → Bool), MeasurableSet (cell p) := by
        intro p
        have hopen : IsOpen (cell p) := by
          have heq : cell p = ⋂ i : Fin k, (fun w : Euc k => w i) ⁻¹'
              Set.Ioo (a i + ((if p.2 i then 2 * p.1 i - 1 else 2 * p.1 i : ℤ) : ℝ) * (b i - a i))
                      (a i + (((if p.2 i then 2 * p.1 i - 1 else 2 * p.1 i : ℤ) : ℝ) + 1) * (b i - a i)) := by
            ext w; simp [cell]
          rw [heq]
          exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ i)
        exact hopen.measurableSet
      have hcell_disj : Pairwise (Function.onFun Disjoint cell) := by
        intro p₁ p₂ hne
        rw [Function.onFun, Set.disjoint_left]
        intro w hw₁ hw₂
        apply hne
        have hcoord_eq : ∀ i : Fin k,
            (if p₁.2 i then 2 * p₁.1 i - 1 else 2 * p₁.1 i : ℤ) =
            (if p₂.2 i then 2 * p₂.1 i - 1 else 2 * p₂.1 i : ℤ) := by
          intro i
          set q₁ : ℤ := if p₁.2 i then 2 * p₁.1 i - 1 else 2 * p₁.1 i
          set q₂ : ℤ := if p₂.2 i then 2 * p₂.1 i - 1 else 2 * p₂.1 i
          have h1 := hw₁ i
          have h2 := hw₂ i
          have hL : 0 < b i - a i := sub_pos.mpr (hab i)
          by_contra hqne
          rcases lt_or_gt_of_ne hqne with hlt | hgt
          · have hle : (q₁ : ℝ) + 1 ≤ (q₂ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
            have : a i + ((q₁ : ℝ) + 1) * (b i - a i) ≤ a i + (q₂ : ℝ) * (b i - a i) := by nlinarith
            linarith [h1.2, h2.1]
          · have hle : (q₂ : ℝ) + 1 ≤ (q₁ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
            have : a i + ((q₂ : ℝ) + 1) * (b i - a i) ≤ a i + (q₁ : ℝ) * (b i - a i) := by nlinarith
            linarith [h2.2, h1.1]
        ext i
        · have hi := hcoord_eq i
          cases h1 : p₁.2 i <;> cases h2 : p₂.2 i <;> simp [h1, h2] at hi <;> omega
        · have hi := hcoord_eq i
          cases h1 : p₁.2 i <;> cases h2 : p₂.2 i <;> simp [h1, h2] at hi ⊢ <;> omega
      have hfull_int : Integrable (fun w : Euc k => freeKernel k E 1 (w - y') * boxSine a b j w) := by
        have hK_shift : Integrable (fun w : Euc k => freeKernel k E 1 (w - y')) :=
          (integrable_freeKernel_unit hk hE).comp_sub_right y'
        refine Integrable.mono' (hK_shift.mul_const Q)
          (((continuous_freeKernel one_pos hE1).comp (continuous_id.sub continuous_const)).mul
            (contDiff_boxSine a b j).continuous).aestronglyMeasurable ?_
        refine Eventually.of_forall fun w => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (freeKernel_nonneg hk one_pos hE1 _)]
        exact mul_le_mul_of_nonneg_left (abs_boxSine_le a b j w)
          (freeKernel_nonneg hk one_pos hE1 _)
      have hunion_ae : (⋃ σ : Fin k → Bool, ⋃ m : Fin k → ℤ, cell (m, σ)) =ᵐ[volume]
          (Set.univ : Set (Euc k)) := by
        rw [ae_eq_univ]
        have hsub : (⋃ σ : Fin k → Bool, ⋃ m : Fin k → ℤ, cell (m, σ))ᶜ ⊆
            ⋃ i : Fin k, ⋃ q : ℤ, (fun w : Euc k => w i) ⁻¹' {a i + (q : ℝ) * (b i - a i)} := by
          intro w hw
          simp only [mem_compl_iff, mem_iUnion, not_exists] at hw
          by_contra hnot
          simp only [mem_iUnion, mem_preimage, mem_singleton_iff, not_exists] at hnot
          let q : Fin k → ℤ := fun i => ⌊(w i - a i) / (b i - a i)⌋
          let m : Fin k → ℤ := fun i => if q i % 2 = 0 then q i / 2 else (q i + 1) / 2
          let σ : Fin k → Bool := fun i => decide (q i % 2 ≠ 0)
          refine hw σ m fun i => ?_
          have hL : 0 < b i - a i := sub_pos.mpr (hab i)
          have hqp : (if σ i then 2 * m i - 1 else 2 * m i) = q i := by
            dsimp only [m, σ]
            by_cases hmod : q i % 2 = 0
            · simp [hmod]; omega
            · simp [hmod]; omega
          rw [hqp]
          have hle : (q i : ℝ) ≤ (w i - a i) / (b i - a i) := Int.floor_le _
          have hlt : (w i - a i) / (b i - a i) < (q i : ℝ) + 1 := Int.lt_floor_add_one _
          have h1 : a i + (q i : ℝ) * (b i - a i) ≤ w i := by
            have := (le_div_iff₀ hL).mp hle; linarith
          have h2 : w i < a i + ((q i : ℝ) + 1) * (b i - a i) := by
            have := (div_lt_iff₀ hL).mp hlt; linarith
          have hne : w i ≠ a i + (q i : ℝ) * (b i - a i) := hnot i (q i)
          exact ⟨lt_of_le_of_ne h1 hne.symm, h2⟩
        refine measure_mono_null hsub (measure_iUnion_null fun i => measure_iUnion_null fun q => ?_)
        rw [← (PiLp.volume_preserving_toLp (Fin k)).measure_preimage
          ((isClosed_singleton.preimage (PiLp.continuous_apply 2 _ i)).measurableSet.nullMeasurableSet)]
        have hpre : (@WithLp.toLp 2 (Fin k → ℝ)) ⁻¹'
            ((fun w : Euc k => w i) ⁻¹' {a i + (q : ℝ) * (b i - a i)}) =
            Set.pi Set.univ fun r : Fin k =>
              if r = i then {a i + (q : ℝ) * (b i - a i)} else Set.univ := by
          ext x; simp only [mem_preimage, mem_singleton_iff, mem_univ_pi]
          constructor
          · intro hx r; split_ifs with hr
            · subst hr; simpa using hx
            · trivial
          · intro hx; simpa using hx i
        rw [hpre, volume_pi_pi]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
      have hinner_union : ∀ σ : Fin k → Bool,
          (∑' m : Fin k → ℤ, ∫ w in cell (m, σ), freeKernel k E 1 (w - y') * boxSine a b j w) =
          ∫ w in ⋃ m : Fin k → ℤ, cell (m, σ), freeKernel k E 1 (w - y') * boxSine a b j w := fun σ => by
        rw [MeasureTheory.integral_iUnion (fun m => hcell_meas (m, σ))
          (fun m₁ m₂ hm => hcell_disj (fun h => hm (congrArg Prod.fst h))) hfull_int.integrableOn]
      simp_rw [hinner_union]
      rw [← MeasureTheory.integral_iUnion_fintype
        (fun σ => MeasurableSet.iUnion fun m => hcell_meas (m, σ))
        (fun σ₁ σ₂ hσ => Set.disjoint_iUnion_left.mpr fun m₁ => Set.disjoint_iUnion_right.mpr fun m₂ =>
          hcell_disj (fun h => hσ (congrArg Prod.snd h)))
        (fun _ => hfull_int.integrableOn),
        setIntegral_congr_set hunion_ae, setIntegral_univ]
      exact integral_freeKernel_boxSine hk hE hab j y'
    · intro m
      exact ((continuous_finset_sum_loc Finset.univ _ fun σ _ =>
        continuous_const.mul ((continuous_freeKernel one_pos hE1).comp
          (continuous_id.sub continuous_const))).mul (contDiff_boxSine a b j).continuous).aestronglyMeasurable
    · have hle : ∑' m : Fin k → ℤ, ∫⁻ z in openBox a b,
            ‖(∑ σ : Fin k → Bool, boxSign σ * freeKernel k E 1 (z - boxImage a b m σ y')) *
              boxSine a b j z‖ₑ ≤
          (∑' m : Fin k → ℤ, ENNReal.ofReal ((2 : ℝ) ^ k * g m * Q)) * volume (openBox a b) := by
        rw [← ENNReal.tsum_mul_right]
        refine tsum_le_tsum fun m => ?_
        calc ∫⁻ z in openBox a b,
                ‖(∑ σ : Fin k → Bool, boxSign σ * freeKernel k E 1 (z - boxImage a b m σ y')) *
                  boxSine a b j z‖ₑ
            ≤ ∫⁻ _z in openBox a b, ENNReal.ofReal ((2 : ℝ) ^ k * g m * Q) := by
              refine setLIntegral_mono' (measurableSet_openBox a b) fun z hz => ?_
              rw [Real.eNorm_eq_ofReal_abs]
              refine ENNReal.ofReal_le_ofReal ?_
              rw [abs_mul]
              have hsum_le : |∑ σ : Fin k → Bool, boxSign σ * freeKernel k E 1 (z - boxImage a b m σ y')| ≤
                  (2 : ℝ) ^ k * g m := by
                calc |∑ σ : Fin k → Bool, boxSign σ * freeKernel k E 1 (z - boxImage a b m σ y')|
                    ≤ ∑ σ : Fin k → Bool, |boxSign σ * freeKernel k E 1 (z - boxImage a b m σ y')| :=
                      Finset.abs_sum_le_sum_abs _ _
                  _ ≤ ∑ _σ : Fin k → Bool, g m := Finset.sum_le_sum fun σ _ => hg_bd m σ z (hbox_R z hz)
                  _ = (2 : ℝ) ^ k * g m := by
                      simp [Finset.sum_const, Fintype.card_pi, Fintype.card_bool, Fintype.card_fin]
              exact mul_le_mul hsum_le (abs_boxSine_le a b j z) (abs_nonneg _)
                (le_trans (abs_nonneg _) hsum_le)
          _ = ENNReal.ofReal ((2 : ℝ) ^ k * g m * Q) * volume (openBox a b) := by
              simp [Measure.restrict_apply_univ]
      refine (lt_of_le_of_lt hle (ENNReal.mul_lt_top ?_ hvol_fin)).ne
      have hg_nn : ∀ m, 0 ≤ (2 : ℝ) ^ k * g m * Q := fun m => by
        have hgm : 0 ≤ g m := le_trans (abs_nonneg _) (hg_bd m (fun _ => false) 0 (by
          have h0 : (0 : ℝ) ≤ R := by
            have := hbox_R y hy; exact le_trans (norm_nonneg y) this
          simpa using h0))
        positivity
      rw [← ENNReal.ofReal_tsum_of_nonneg hg_nn ((hg_sum.mul_left _).mul_right Q)]
      exact ENNReal.ofReal_lt_top
  -- Step 4: Apply BoxEigenbasis.eq_zero_of_integral_boxSine_eq_zero to rectBoxKernel - H!
  have hdiff_zero := eq_zero_of_integral_boxSine_eq_zero hab
    (φ := fun z => rectBoxKernel E 1 a b z y' - H z)
    (((continuous_rectBoxKernel one_pos hE1 hab).comp (continuous_id.prodMk continuous_const)).sub hH_cont)
    (fun z hz hbdry => by rw [rectBoxKernel_bdry_zero E 1 hab z y' hbdry, hH_bdry z hz hbdry, sub_self])
    (fun j => by
      have hint1 : IntegrableOn (fun z => rectBoxKernel E 1 a b z y' * boxSine a b j z) (openBox a b) := by
        have hK : IsCompact (WithLp.toLp 2 '' Set.univ.pi (fun i : Fin k => Set.Icc (a i) (b i))) :=
          (isCompact_univ_pi fun i => isCompact_Icc).image (PiLp.continuous_toLp 2 (fun _ : Fin k => ℝ))
        exact ((((continuous_rectBoxKernel one_pos hE1 hab).comp (continuous_id.prodMk continuous_const)).mul
          (contDiff_boxSine a b j).continuous).continuousOn.integrableOn_compact hK).mono_set
          fun z hz => ⟨WithLp.ofLp z, fun i _ => ⟨(hz i).1.le, (hz i).2.le⟩, rfl⟩
      have hint2 : IntegrableOn (fun z => H z * boxSine a b j z) (openBox a b) := by
        have hK : IsCompact (WithLp.toLp 2 '' Set.univ.pi (fun i : Fin k => Set.Icc (a i) (b i))) :=
          (isCompact_univ_pi fun i => isCompact_Icc).image (PiLp.continuous_toLp 2 (fun _ : Fin k => ℝ))
        exact ((hH_cont.mul (contDiff_boxSine a b j).continuous).continuousOn.integrableOn_compact hK).mono_set
          fun z hz => ⟨WithLp.ofLp z, fun i _ => ⟨(hz i).1.le, (hz i).2.le⟩, rfl⟩
      simp_rw [sub_mul]
      rw [integral_sub hint1 hint2, rectBoxKernel_boxCoeff one_pos hE1 hab y' j, hH_coeff j, sub_self])
    y hy
  exact sub_eq_zero.mp hdiff_zero

/-! ## Section 3: Matrix Schatten `C¹` Perturbation and Large-`R` Strict Inequality -/

private def frobNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2)

private lemma frobNorm_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ frobNorm A :=
  Real.sqrt_nonneg _

private lemma frobNorm_sq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (frobNorm A) ^ 2 = ∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

private lemma frobNorm_transpose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    frobNorm Aᵀ = frobNorm A := by
  unfold frobNorm
  congr 1
  rw [Finset.sum_comm]
  rfl

private lemma abs_entry_le_frobNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    |A i j| ≤ frobNorm A := by
  have h1 : (A i j) ^ 2 ≤ ∑ a : Fin n, ∑ b : Fin n, (A a b) ^ 2 :=
    (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h1

private lemma frobNorm_le_of_entry_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ i j : Fin n, |A i j| ≤ M) : frobNorm A ≤ (n : ℝ) * M := by
  have hsq : ∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2 ≤ ((n : ℝ) * M) ^ 2 := by
    calc ∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2
        ≤ ∑ _i : Fin n, ∑ _j : Fin n, M ^ 2 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h i j) 2
      _ = ((n : ℝ) * M) ^ 2 := by simp; ring
  unfold frobNorm
  calc Real.sqrt (∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2)
      ≤ Real.sqrt (((n : ℝ) * M) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = (n : ℝ) * M := Real.sqrt_sq (by positivity)

private lemma abs_trace_transpose_mul_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    |Matrix.trace (Aᵀ * B)| ≤ frobNorm A * frobNorm B := by
  have htr : Matrix.trace (Aᵀ * B) = ∑ p : Fin n × Fin n, A p.1 p.2 * B p.1 p.2 := by
    rw [Fintype.sum_prod_type]
    unfold Matrix.trace Matrix.diag
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm]
  rw [htr]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n × Fin n))
    (fun p => A p.1 p.2) (fun p => B p.1 p.2)
  have hA2 : ∑ p : Fin n × Fin n, (A p.1 p.2) ^ 2 = ∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2 :=
    Fintype.sum_prod_type _
  have hB2 : ∑ p : Fin n × Fin n, (B p.1 p.2) ^ 2 = ∑ i : Fin n, ∑ j : Fin n, (B i j) ^ 2 :=
    Fintype.sum_prod_type _
  rw [hA2, hB2] at hcs
  have hnn : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [← Real.sqrt_sq_eq_abs, frobNorm, frobNorm, ← Real.sqrt_mul hnn]
  exact Real.sqrt_le_sqrt hcs

private lemma frobNorm_add_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    frobNorm (A + B) ≤ frobNorm A + frobNorm B := by
  have hcross : ∑ i : Fin n, ∑ j : Fin n, A i j * B i j ≤ frobNorm A * frobNorm B := by
    have h1 := abs_trace_transpose_mul_le A B
    have htr : Matrix.trace (Aᵀ * B) = ∑ i : Fin n, ∑ j : Fin n, A i j * B i j := by
      unfold Matrix.trace Matrix.diag
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      rw [Finset.sum_comm]
    rw [htr] at h1
    exact (le_abs_self _).trans h1
  have hsq : ∑ i : Fin n, ∑ j : Fin n, ((A + B) i j) ^ 2 ≤ (frobNorm A + frobNorm B) ^ 2 := by
    have hexp : ∑ i : Fin n, ∑ j : Fin n, (A i j + B i j) ^ 2 =
        frobNorm A ^ 2 + 2 * (∑ i : Fin n, ∑ j : Fin n, A i j * B i j) + frobNorm B ^ 2 := by
      rw [frobNorm_sq A, frobNorm_sq B]
      simp_rw [add_sq, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    simpa [Matrix.add_apply, hexp] using (show frobNorm A ^ 2 + 2 * (∑ i, ∑ j, A i j * B i j) + frobNorm B ^ 2 ≤
      (frobNorm A + frobNorm B) ^ 2 by nlinarith)
  calc frobNorm (A + B) ≤ Real.sqrt ((frobNorm A + frobNorm B) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = frobNorm A + frobNorm B := Real.sqrt_sq (add_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B))

private lemma frobNorm_sub_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    frobNorm (A - B) ≤ frobNorm A + frobNorm B := by
  have hneg : frobNorm (-B) = frobNorm B := by
    unfold frobNorm; congr 1; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp
  rw [sub_eq_add_neg, ← hneg]; exact frobNorm_add_le A (-B)

private lemma frobNorm_smul {n : ℕ} (c : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    frobNorm (c • A) = |c| * frobNorm A := by
  unfold frobNorm
  have heq : ∑ i : Fin n, ∑ j : Fin n, (c * A i j) ^ 2 = c ^ 2 * ∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
  simp only [Matrix.smul_apply, smul_eq_mul, heq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private lemma frobNorm_mul_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    frobNorm (A * B) ≤ frobNorm A * frobNorm B := by
  unfold frobNorm
  have hnnA : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [← Real.sqrt_mul hnnA]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i : Fin n, ∑ j : Fin n, ((A * B) i j) ^ 2
      ≤ ∑ i : Fin n, ∑ j : Fin n, (∑ r : Fin n, (A i r) ^ 2) * (∑ r : Fin n, (B r j) ^ 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
          simpa [Matrix.mul_apply] using
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun r => A i r) (fun r => B r j)
    _ = (∑ i : Fin n, ∑ r : Fin n, (A i r) ^ 2) * (∑ r : Fin n, ∑ j : Fin n, (B r j) ^ 2) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.mul_sum, Finset.sum_comm]

private lemma frobNorm_pow_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ∀ m : ℕ, 1 ≤ m → frobNorm (A ^ m) ≤ (frobNorm A) ^ m := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m' =>
      rw [pow_succ, pow_succ]
      exact (frobNorm_mul_le (A ^ (m' + 1)) A).trans
        (mul_le_mul_of_nonneg_right (ih (by omega)) (frobNorm_nonneg A))

private lemma abs_trace_le_frobNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    |Matrix.trace A| ≤ (n : ℝ) * frobNorm A := by
  unfold Matrix.trace Matrix.diag
  calc |∑ i : Fin n, A i i|
      ≤ ∑ i : Fin n, |A i i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, frobNorm A := Finset.sum_le_sum fun i _ => abs_entry_le_frobNorm A i i
    _ = (n : ℝ) * frobNorm A := by simp

private lemma ring_choose_ofReal_loc (a : ℝ) (m : ℕ) :
    Ring.choose (a : ℂ) m = ((Ring.choose a m : ℝ) : ℂ) := by
  have hpoch : (descPochhammer ℤ m).smeval (a : ℂ) = (((descPochhammer ℤ m).smeval a : ℝ) : ℂ) := by
    induction m with
    | zero => simp
    | succ j ihj =>
      simp [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
        Polynomial.smeval_X, Polynomial.smeval_natCast, ihj]
  have h1 := Ring.descPochhammer_eq_factorial_smul_choose (a : ℂ) m
  have h2 := Ring.descPochhammer_eq_factorial_smul_choose a m
  have hfac : ((Nat.factorial m : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [nsmul_eq_mul] at h1 h2
  have h2C : ((Nat.factorial m : ℂ)) * ((Ring.choose a m : ℝ) : ℂ) =
      (((descPochhammer ℤ m).smeval a : ℝ) : ℂ) := by exact_mod_cast h2.symm
  rw [← hpoch, h1] at h2C
  exact (mul_left_cancel₀ hfac h2C).symm

private lemma summable_abs_choose_mul_pow_loc (a : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun m : ℕ => |Ring.choose a m| * r ^ m) := by
  have hC := Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := (a : ℂ))
  let rNN : NNReal := ⟨r, hr0⟩
  have hlt1 : ENNReal.ofNNReal rNN < (binomialSeries ℂ (a : ℂ)).radius := by
    refine lt_of_lt_of_le ?_ hC.r_le
    rw [← ENNReal.coe_one, ENNReal.coe_lt_coe]
    exact NNReal.coe_lt_coe.mp hr1
  refine ((binomialSeries ℂ (a : ℂ)).summable_norm_mul_pow hlt1).congr fun m => ?_
  rw [binomialSeries, FormalMultilinearSeries.ofScalars_norm, ring_choose_ofReal_loc,
    Complex.norm_real, Real.norm_eq_abs]; rfl

private lemma hasSum_one_add_rpow_loc {a x : ℝ} (hx : |x| < 1) :
    HasSum (fun m : ℕ => Ring.choose a m * x ^ m) ((1 + x) ^ a) := by
  have hC := Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := (a : ℂ))
  have hx_ball : (x : ℂ) ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    exact ENNReal.ofReal_lt_one.mpr hx
  have hre := Complex.reCLM.hasSum (hC.hasSum hx_ball)
  have hrhs : Complex.re ((1 + (x : ℂ)) ^ (a : ℂ)) = (1 + x) ^ a := by
    have hpos : (0 : ℝ) < 1 + x := by linarith [(abs_lt.mp hx).1]
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_cpow hpos.le, Complex.ofReal_re]
  simp only [zero_add, Complex.reCLM_apply, hrhs] at hre
  refine hre.congr_fun fun m => ?_
  symm
  change ((binomialSeries ℂ (a : ℂ) m) (fun _ => (x : ℂ))).re = Ring.choose a m * x ^ m
  rw [binomialSeries_apply]
  have hprod : (List.ofFn (fun _ : Fin m => (x : ℂ))).prod = ((x ^ m : ℝ) : ℂ) := by simp
  rw [hprod, ring_choose_ofReal_loc, smul_eq_mul, ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma toEuclideanLin_adjoint_comp_self_loc {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    (Matrix.toEuclideanLin M).adjoint ∘ₗ Matrix.toEuclideanLin M =
      Matrix.toEuclideanLin (Mᵀ * M) := by
  have hadj : (Matrix.toEuclideanLin M).adjoint = Matrix.toEuclideanLin Mᵀ := by
    apply LinearMap.ext; intro y; apply ext_inner_right ℝ; intro x
    rw [LinearMap.adjoint_inner_left]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, Matrix.transpose_apply]
    simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hadj]
  exact (Matrix.toLpLin_mul 2 2 2 Mᵀ M).symm

private lemma hasSum_matrixSchattenSum_binomial_loc {n : ℕ} {q : ℝ} (hq : 0 < q)
    (X : Matrix (Fin n) (Fin n) ℝ) (hB : frobNorm (Xᵀ * X - 1) < 1) :
    HasSum (fun m : ℕ => Ring.choose (q / 2) m * Matrix.trace ((Xᵀ * X - 1) ^ m))
      (matrixSchattenSum q X) := by
  let T := (Matrix.toEuclideanLin X).toContinuousLinearMap
  set hS := T.toLinearMap.isSymmetric_adjoint_comp_self
  have hS_eq : T.toLinearMap.adjoint ∘ₗ T.toLinearMap = Matrix.toEuclideanLin (Xᵀ * X) :=
    toEuclideanLin_adjoint_comp_self_loc X
  set b := hS.eigenvectorBasis (by simp : Module.finrank ℝ (Euc n) = n)
  have heig_sub : ∀ i : Fin n, |hS.eigenvalues (by simp) i - 1| < 1 := by
    intro i
    have hv_norm : ‖b i‖ = 1 := b.orthonormal.1 i
    have h1 : Matrix.toEuclideanLin (Xᵀ * X - 1) (b i) = (hS.eigenvalues (by simp) i - 1) • b i := by
      have he : Matrix.toEuclideanLin (Xᵀ * X) (b i) = hS.eigenvalues (by simp) i • b i := by
        rw [← hS_eq]
        exact hS.apply_eigenvectorBasis (by simp : Module.finrank ℝ (Euc n) = n) i
      ext a
      have hea := congrArg (fun u : Euc n => u a) he
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.sub_mulVec,
        Matrix.one_mulVec, Pi.sub_apply, PiLp.smul_apply, smul_eq_mul,
        RCLike.ofReal_real_eq_id, id_eq] at hea ⊢
      linarith
    have h2 : ‖Matrix.toEuclideanLin (Xᵀ * X - 1) (b i)‖ ≤ frobNorm (Xᵀ * X - 1) := by
      have hsq : ‖Matrix.toEuclideanLin (Xᵀ * X - 1) (b i)‖ ^ 2 ≤ (frobNorm (Xᵀ * X - 1)) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, frobNorm_sq]
        have hbn : ∑ c : Fin n, ((b i) c) ^ 2 = 1 := by
          have := congrArg (· ^ 2) hv_norm
          rw [EuclideanSpace.norm_sq_eq] at this
          simpa [Real.norm_eq_abs, sq_abs] using this
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec,
          dotProduct, Real.norm_eq_abs, sq_abs]
        calc ∑ a : Fin n, (∑ c : Fin n, (Xᵀ * X - 1) a c * (b i) c) ^ 2
            ≤ ∑ a : Fin n, (∑ c : Fin n, ((Xᵀ * X - 1) a c) ^ 2) * (∑ c : Fin n, ((b i) c) ^ 2) :=
              Finset.sum_le_sum fun a _ => Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
                (fun c => (Xᵀ * X - 1) a c) (fun c => (b i) c)
          _ = ∑ a : Fin n, ∑ c : Fin n, ((Xᵀ * X - 1) a c) ^ 2 := by simp [hbn]
      nlinarith [norm_nonneg (Matrix.toEuclideanLin (Xᵀ * X - 1) (b i)), frobNorm_nonneg (Xᵀ * X - 1)]
    rw [h1, norm_smul, Real.norm_eq_abs, hv_norm, mul_one] at h2
    linarith
  have htr_pow : ∀ m : ℕ, Matrix.trace ((Xᵀ * X - 1) ^ m) = ∑ i : Fin n, (hS.eigenvalues (by simp) i - 1) ^ m := by
    intro m
    let e := EuclideanSpace.basisFun (Fin n) ℝ
    have horth : ∀ a c : Fin n, ∑ i : Fin n, (b i) a * (b i) c = if a = c then 1 else 0 := by
      intro a c
      have h1 : ⟪e a, e c⟫ = ∑ i : Fin n, ⟪e a, b i⟫ * ⟪b i, e c⟫ := by
        have hea : e a = ∑ i, ⟪b i, e a⟫ • b i := by
          simpa [OrthonormalBasis.repr_apply_apply] using (b.sum_repr' (e a)).symm
        conv_lhs => rw [hea]
        simp only [sum_inner, real_inner_smul_left]
        refine Finset.sum_congr rfl fun i _ => by rw [real_inner_comm (e a) (b i)]
      have h2 : ⟪e a, e c⟫ = if a = c then 1 else 0 := by
        simpa using orthonormal_iff_ite.mp e.orthonormal a c
      have h3 : ∀ i, ⟪e a, b i⟫ = (b i) a := fun i => by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, e, EuclideanSpace.basisFun_apply, Pi.single_apply]
      have h4 : ∀ i, ⟪b i, e c⟫ = (b i) c := fun i => by
        rw [real_inner_comm]
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, e, EuclideanSpace.basisFun_apply, Pi.single_apply]
      rw [← h2, h1]; exact Finset.sum_congr rfl fun i _ => by rw [h3 i, h4 i]
    have htr_b : ∀ M : Matrix (Fin n) (Fin n) ℝ, Matrix.trace M = ∑ i : Fin n, ⟪b i, Matrix.toEuclideanLin M (b i)⟫ := by
      intro M
      have htr_e : Matrix.trace M = ∑ a : Fin n, ∑ c : Fin n, M a c * (if a = c then 1 else 0) := by
        unfold Matrix.trace Matrix.diag; exact Finset.sum_congr rfl fun a _ => by simp
      calc Matrix.trace M
          = ∑ a, ∑ c, M a c * (∑ i, (b i) a * (b i) c) := by
            rw [htr_e]; exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by rw [horth a c]
        _ = ∑ i, ∑ a, ∑ c, (b i) a * (M a c * (b i) c) := by
            simp_rw [Finset.mul_sum]; conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ =>
              Finset.sum_congr rfl fun c _ => by ring
        _ = ∑ i, ⟪b i, Matrix.toEuclideanLin M (b i)⟫ := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
              Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, Finset.sum_mul]
            exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by ring
    rw [htr_b]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hpow : ∀ r : ℕ, Matrix.toEuclideanLin ((Xᵀ * X - 1) ^ r) (b i) =
        (hS.eigenvalues (by simp) i - 1) ^ r • b i := by
      intro r; induction r with
      | zero => simp [Matrix.toEuclideanLin]
      | succ r ih =>
        rw [pow_succ, pow_succ]
        have hc : Matrix.toEuclideanLin ((Xᵀ * X - 1) ^ r * (Xᵀ * X - 1)) (b i) =
            Matrix.toEuclideanLin ((Xᵀ * X - 1) ^ r) (Matrix.toEuclideanLin (Xᵀ * X - 1) (b i)) := by
          simp [Matrix.toEuclideanLin]
        have hs : Matrix.toEuclideanLin (Xᵀ * X - 1) (b i) = (hS.eigenvalues (by simp) i - 1) • b i := by
          have he : Matrix.toEuclideanLin (Xᵀ * X) (b i) = hS.eigenvalues (by simp) i • b i := by
            rw [← hS_eq]
            exact hS.apply_eigenvectorBasis (by simp : Module.finrank ℝ (Euc n) = n) i
          ext a
          have hea := congrArg (fun u : Euc n => u a) he
          simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.sub_mulVec,
            Matrix.one_mulVec, Pi.sub_apply, PiLp.smul_apply, smul_eq_mul,
            RCLike.ofReal_real_eq_id, id_eq] at hea ⊢
          linarith
        rw [hc, hs, map_smul, ih, smul_smul]; ring_nf
    rw [hpow m, real_inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one]
  rw [matrixSchattenSum_eq_sum_eigenvalues hq X]
  have hsum := hasSum_sum (s := (Finset.univ : Finset (Fin n))) fun i _ =>
    (by simpa [add_sub_cancel] using hasSum_one_add_rpow_loc (a := q / 2) (heig_sub i) :
      HasSum (fun m : ℕ => Ring.choose (q / 2) m * (hS.eigenvalues (by simp) i - 1) ^ m)
        ((hS.eigenvalues (by simp) i) ^ (q / 2)))
  refine hsum.congr_fun fun m => ?_
  rw [htr_pow m, Finset.mul_sum]

/-- Gradient matrix `G_q(X) = q * X * (Xᵀ X)^{q/2 - 1}` expanded as a binomial series around `Xᵀ X = 1`. -/
private def gradMatrix {n : ℕ} (q : ℝ) (X : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => q * ∑' m : ℕ, Ring.choose (q / 2 - 1) m * (X * (Xᵀ * X - 1) ^ m) i j

/-- Directional derivative of `t ↦ matrixSchattenSum q (X + t • H)` at `t = 0` for any direction `H`. -/
private lemma hasDerivAt_matrixSchattenSum_dir {n : ℕ} {q : ℝ} (hq : 0 < q)
    (X H : Matrix (Fin n) (Fin n) ℝ) (hX : frobNorm (Xᵀ * X - 1) < 1 / 4) :
    HasDerivAt (fun t : ℝ => matrixSchattenSum q (X + t • H))
      (Matrix.trace (Hᵀ * gradMatrix q X)) 0 := by
  set r : ℝ := q / 2 - 1
  set B := Xᵀ * X - 1
  let S (t : ℝ) := (X + t • H)ᵀ * (X + t • H) - 1
  -- Auxiliary derivative of tr ((S t)^m) at t = 0 for arbitrary direction H
  have htr_deriv : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (m : ℕ),
      HasDerivAt (fun t : ℝ => Matrix.trace (((M + t • H)ᵀ * (M + t • H) - 1) ^ m))
        (match m with
          | 0 => 0
          | j + 1 => 2 * ((j + 1 : ℕ) : ℝ) * Matrix.trace (Hᵀ * (M * (Mᵀ * M - 1) ^ j))) 0 := by
    intro M m
    let Bm := Mᵀ * M - 1
    let Sm (t : ℝ) := (M + t • H)ᵀ * (M + t • H) - 1
    let S' := Mᵀ * H + Hᵀ * M
    have hSm_exp : ∀ t : ℝ, Sm t = Bm + t • S' + (t ^ 2) • (Hᵀ * H) := fun t => by
      simp only [Sm, Bm, S', Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mul,
        Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, sq]
      ext a b; simp [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply]; ring
    have hSm_deriv : ∀ a b : Fin n, HasDerivAt (fun t => Sm t a b) (S' a b) 0 := fun a b => by
      have hfun : (fun t => Sm t a b) = fun t => Bm a b + t * S' a b + t ^ 2 * (Hᵀ * H) a b := by
        ext t; rw [hSm_exp t]; simp [Matrix.add_apply, Matrix.smul_apply]
      rw [hfun]
      have h1 := ((hasDerivAt_id (0 : ℝ)).mul_const (S' a b)).const_add (Bm a b)
      have h2 := (hasDerivAt_pow 2 (0 : ℝ)).mul_const ((Hᵀ * H) a b)
      simpa using h1.fun_add h2
    have hpow_d : ∀ l : ℕ, ∀ a b : Fin n,
        HasDerivAt (fun t => ((Sm t) ^ l) a b)
          ((∑ u ∈ Finset.range l, Bm ^ u * S' * Bm ^ (l - 1 - u)) a b) 0 := by
      intro l; induction l with
      | zero =>
        intro a b
        simp only [pow_zero, Finset.range_zero, Finset.sum_empty, Matrix.zero_apply]
        exact hasDerivAt_const 0 _
      | succ l ih =>
        intro a b
        have hmul : (fun t => ((Sm t) ^ (l + 1)) a b) = fun t => ∑ c : Fin n, ((Sm t) ^ l) a c * Sm t c b := by
          ext t; rw [pow_succ]; rfl
        rw [hmul]
        have hterm : ∀ c : Fin n,
            HasDerivAt (fun t => ((Sm t) ^ l) a c * Sm t c b)
              (((∑ u ∈ Finset.range l, Bm ^ u * S' * Bm ^ (l - 1 - u)) a c) * Bm c b +
                (Bm ^ l) a c * S' c b) 0 := fun c => by
          have hS0 : Sm 0 = Bm := by rw [hSm_exp 0]; simp
          simpa [hS0] using (ih a c).fun_mul (hSm_deriv c b)
        convert HasDerivAt.fun_sum (u := Finset.univ) (fun c _ => hterm c) using 1
        rw [Finset.sum_range_succ, Matrix.add_apply, Matrix.sum_apply, Finset.sum_add_distrib]
        have h1 : (∑ c : Fin n, (∑ u ∈ Finset.range l, Bm ^ u * S' * Bm ^ (l - 1 - u)) a c * Bm c b) =
            ∑ u ∈ Finset.range l, (Bm ^ u * S' * Bm ^ (l - u)) a b := by
          simp_rw [Matrix.sum_apply, Finset.sum_mul]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u hu => ?_
          have hul : u < l := Finset.mem_range.mp hu
          calc ∑ c : Fin n, (Bm ^ u * S' * Bm ^ (l - 1 - u)) a c * Bm c b
              = ((Bm ^ u * S' * Bm ^ (l - 1 - u)) * Bm) a b := rfl
            _ = (Bm ^ u * S' * Bm ^ (l - u)) a b := by
                rw [Matrix.mul_assoc, ← pow_succ, show l - 1 - u + 1 = l - u by omega]
        have h2 : ∑ c : Fin n, (Bm ^ l) a c * S' c b = (Bm ^ l * S' * Bm ^ (l - l)) a b := by
          rw [Nat.sub_self, pow_zero, Matrix.mul_one]; rfl
        rw [h1, h2]; simp
    cases m with
    | zero => simp only [pow_zero, Matrix.trace_one]; exact hasDerivAt_const 0 _
    | succ j =>
      have htr : HasDerivAt (fun t => Matrix.trace ((Sm t) ^ (j + 1)))
          (∑ a : Fin n, (∑ u ∈ Finset.range (j + 1), Bm ^ u * S' * Bm ^ (j - u)) a a) 0 := by
        unfold Matrix.trace Matrix.diag
        exact HasDerivAt.fun_sum (u := Finset.univ) fun a _ => hpow_d (j + 1) a a
      convert htr using 1
      have hsum_tr : ∑ a : Fin n, (∑ u ∈ Finset.range (j + 1), Bm ^ u * S' * Bm ^ (j - u)) a a =
          ∑ u ∈ Finset.range (j + 1), Matrix.trace (Bm ^ u * S' * Bm ^ (j - u)) := by
        simp_rw [Matrix.sum_apply]; rw [Finset.sum_comm]; rfl
      rw [hsum_tr]
      have hBm_symm : Bmᵀ = Bm := by simp [Bm, Matrix.transpose_sub, Matrix.transpose_mul]
      have hBmj_symm : (Bm ^ j)ᵀ = Bm ^ j := by rw [Matrix.transpose_pow, hBm_symm]
      have hcyc : ∀ u ∈ Finset.range (j + 1), Matrix.trace (Bm ^ u * S' * Bm ^ (j - u)) =
          2 * Matrix.trace (Hᵀ * (M * Bm ^ j)) := by
        intro u hu
        have huj : u ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← pow_add, Nat.sub_add_cancel huj]
        dsimp only [S']
        rw [Matrix.mul_add, Matrix.trace_add]
        have h1 : Matrix.trace (Bm ^ j * (Mᵀ * H)) = Matrix.trace (Hᵀ * (M * Bm ^ j)) := by
          rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
            Matrix.transpose_transpose, hBmj_symm, Matrix.mul_assoc]
        have h2 : Matrix.trace (Bm ^ j * (Hᵀ * M)) = Matrix.trace (Hᵀ * (M * Bm ^ j)) := by
          rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
        rw [h1, h2]; ring
      rw [Finset.sum_congr rfl hcyc, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  -- Termwise differentiation on a small ball around t = 0
  have hS_cont : Continuous (fun t => frobNorm (S t)) := by
    unfold frobNorm
    simp only [S, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]
    fun_prop
  have hS0 : frobNorm (S 0) < 1 / 2 := by
    have : S 0 = B := by simp [S, B]
    rw [this]; linarith
  obtain ⟨δt, hδt_pos, hδt_sub⟩ := Metric.eventually_nhds_iff.mp
    ((hS_cont.continuousAt (x := (0 : ℝ))).eventually (isOpen_Iio.mem_nhds hS0))
  set ρ := min δt 1
  have hρ_pos : 0 < ρ := lt_min hδt_pos one_pos
  have hchoose_summ : Summable (fun m : ℕ => |Ring.choose (q / 2) m| * (m : ℝ) * (1 / 2 : ℝ) ^ (m - 1)) := by
    have hrad := summable_abs_choose_mul_pow_loc (q / 2) (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num)
    refine (hrad.mul_left 16).of_nonneg_of_le (fun _ => by positivity) fun m => ?_
    have hratio : (m : ℝ) * (1 / 2 : ℝ) ^ (m - 1) ≤ 16 * (3 / 4 : ℝ) ^ m := by
      cases m with
      | zero => simp
      | succ j =>
        simp only [Nat.add_sub_cancel]
        have hpow : ((j + 1 : ℕ) : ℝ) ≤ 12 * (3 / 2 : ℝ) ^ j := by
          induction j with
          | zero => norm_num
          | succ l ih =>
            push_cast at ih ⊢; rw [pow_succ]
            have hge1 : (1 : ℝ) ≤ (3 / 2 : ℝ) ^ l := one_le_pow₀ (by norm_num)
            nlinarith
        have hrew : 16 * (3 / 4 : ℝ) ^ (j + 1) = (12 * (3 / 2 : ℝ) ^ j) * (1 / 2 : ℝ) ^ j := by
          rw [pow_succ, mul_assoc (12 : ℝ), ← mul_pow]; norm_num; ring
        rw [hrew]; exact mul_le_mul_of_nonneg_right hpow (by positivity)
    have hnn : 0 ≤ |Ring.choose (q / 2) m| := abs_nonneg _
    nlinarith
  set C_Sp : ℝ := 2 * frobNorm H * (frobNorm X + frobNorm H + 1) + 1
  have hCSp_pos : 0 < C_Sp := by
    have := frobNorm_nonneg H; have := frobNorm_nonneg X; dsimp [C_Sp]; positivity
  let u (m : ℕ) (t : ℝ) : ℝ := Ring.choose (q / 2) m * Matrix.trace ((S t) ^ m)
  let u' (m : ℕ) (t : ℝ) : ℝ :=
    match m with
    | 0 => 0
    | j + 1 => Ring.choose (q / 2) (j + 1) *
        (2 * ((j + 1 : ℕ) : ℝ) * Matrix.trace (Hᵀ * ((X + t • H) * (S t) ^ j)))
  have hu_deriv : ∀ m : ℕ, ∀ t ∈ Metric.ball (0 : ℝ) ρ, HasDerivAt (u m) (u' m t) t := by
    intro m t _
    let Mt := X + t • H
    have h1 := htr_deriv Mt m
    have h1' : HasDerivAt (fun s : ℝ => Matrix.trace ((((Mt + s • H)ᵀ * (Mt + s • H) - 1)) ^ m))
        (match m with | 0 => 0 | j + 1 => 2 * ((j + 1 : ℕ) : ℝ) * Matrix.trace (Hᵀ * (Mt * (Mtᵀ * Mt - 1) ^ j)))
        (t - t) := by simpa [sub_self] using h1
    have hshift := HasDerivAt.comp (h := fun x : ℝ => x - t) t h1' ((hasDerivAt_id t).sub_const t)
    change HasDerivAt (fun x => Matrix.trace ((((Mt + (x - t) • H)ᵀ * (Mt + (x - t) • H) - 1)) ^ m)) _ t at hshift
    have hfun_eq : (fun x => Matrix.trace ((((Mt + (x - t) • H)ᵀ * (Mt + (x - t) • H) - 1)) ^ m)) =
        fun x => Matrix.trace ((S x) ^ m) := by
      ext x; have hx : Mt + (x - t) • H = X + x • H := by simp only [Mt, sub_smul]; abel
      simp only [S, hx]
    rw [hfun_eq, mul_one] at hshift
    have hmul := hshift.const_mul (Ring.choose (q / 2) m)
    convert hmul using 1
    cases m with
    | zero => simp [u']
    | succ j => simp [u', S, Mt]
  have hu'_bound : ∀ m : ℕ, ∀ t ∈ Metric.ball (0 : ℝ) ρ,
      ‖u' m t‖ ≤ C_Sp * (|Ring.choose (q / 2) m| * (m : ℝ) * (1 / 2 : ℝ) ^ (m - 1)) := by
    intro m t ht
    cases m with
    | zero => simp [u']
    | succ j =>
      have hSt_le : frobNorm (S t) ≤ 1 / 2 := (hδt_sub (Metric.ball_subset_ball (min_le_left _ _) ht)).le
      have ht_lt1 : |t| < 1 := by
        simpa [Metric.mem_ball, Real.dist_eq] using Metric.ball_subset_ball (min_le_right _ _) ht
      have hMt_le : frobNorm (X + t • H) ≤ frobNorm X + frobNorm H := by
        calc frobNorm (X + t • H) ≤ frobNorm X + frobNorm (t • H) := frobNorm_add_le _ _
          _ = frobNorm X + |t| * frobNorm H := by rw [frobNorm_smul]
          _ ≤ frobNorm X + 1 * frobNorm H := by nlinarith [frobNorm_nonneg H]
          _ = frobNorm X + frobNorm H := by ring
      have htr_le : |Matrix.trace (Hᵀ * ((X + t • H) * (S t) ^ j))| ≤
          frobNorm H * (frobNorm X + frobNorm H) * (1 / 2 : ℝ) ^ j := by
        refine (abs_trace_transpose_mul_le H ((X + t • H) * (S t) ^ j)).trans ?_
        cases j with
        | zero =>
          simp only [pow_zero, Matrix.mul_one, mul_one]
          exact mul_le_mul_of_nonneg_left hMt_le (frobNorm_nonneg H)
        | succ j' =>
          have hpow : frobNorm ((S t) ^ (j' + 1)) ≤ (1 / 2 : ℝ) ^ (j' + 1) :=
            (frobNorm_pow_le (S t) (j' + 1) (by omega)).trans
              (pow_le_pow_left₀ (frobNorm_nonneg _) hSt_le _)
          calc frobNorm H * frobNorm ((X + t • H) * (S t) ^ (j' + 1))
              ≤ frobNorm H * (frobNorm (X + t • H) * frobNorm ((S t) ^ (j' + 1))) :=
                mul_le_mul_of_nonneg_left (frobNorm_mul_le _ _) (frobNorm_nonneg H)
            _ ≤ frobNorm H * ((frobNorm X + frobNorm H) * (1 / 2 : ℝ) ^ (j' + 1)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul hMt_le hpow (frobNorm_nonneg _)
                  (add_nonneg (frobNorm_nonneg X) (frobNorm_nonneg H))) (frobNorm_nonneg H)
            _ = frobNorm H * (frobNorm X + frobNorm H) * (1 / 2 : ℝ) ^ (j' + 1) := by ring
      simp only [u', Real.norm_eq_abs, abs_mul, abs_of_pos (two_pos (α := ℝ)), Nat.abs_cast,
        Nat.add_sub_cancel]
      have h2C : 2 * (frobNorm H * (frobNorm X + frobNorm H)) ≤ C_Sp := by
        dsimp only [C_Sp]; nlinarith [frobNorm_nonneg H, frobNorm_nonneg X]
      calc |Ring.choose (q / 2) (j + 1)| * (2 * ((j + 1 : ℕ) : ℝ) *
            |Matrix.trace (Hᵀ * ((X + t • H) * (S t) ^ j))|)
          ≤ |Ring.choose (q / 2) (j + 1)| * (2 * ((j + 1 : ℕ) : ℝ) *
            (frobNorm H * (frobNorm X + frobNorm H) * (1 / 2 : ℝ) ^ j)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htr_le (by positivity)) (abs_nonneg _)
        _ = (2 * (frobNorm H * (frobNorm X + frobNorm H))) *
            (|Ring.choose (q / 2) (j + 1)| * ((j + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ j) := by ring
        _ ≤ C_Sp * (|Ring.choose (q / 2) (j + 1)| * ((j + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ j) :=
            mul_le_mul_of_nonneg_right h2C (by positivity)
  have htsum_d : HasDerivAt (fun t => ∑' m : ℕ, u m t) (∑' m : ℕ, u' m 0) 0 := by
    have hS0_eq : S 0 = Xᵀ * X - 1 := by simp [S]
    have hsumm0 : Summable (fun m => u m 0) := by
      simpa [u, hS0_eq] using (hasSum_matrixSchattenSum_binomial_loc hq X (by linarith)).summable
    exact hasDerivAt_tsum_of_isPreconnected (hchoose_summ.mul_left C_Sp) Metric.isOpen_ball
      (convex_ball 0 ρ).isPreconnected (fun m t ht => hu_deriv m t ht)
      (fun m t ht => hu'_bound m t ht) (Metric.mem_ball_self hρ_pos) hsumm0 (Metric.mem_ball_self hρ_pos)
  have hev_eq : (fun t => matrixSchattenSum q (X + t • H)) =ᶠ[𝓝 (0 : ℝ)] fun t => ∑' m, u m t := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hρ_pos] with t ht
    have hlt : frobNorm ((X + t • H)ᵀ * (X + t • H) - 1) < 1 :=
      lt_trans (hδt_sub (Metric.ball_subset_ball (min_le_left _ _) ht)) (by norm_num)
    exact (hasSum_matrixSchattenSum_binomial_loc hq (X + t • H) hlt).tsum_eq.symm
  have hd_main := htsum_d.congr_of_eventuallyEq hev_eq
  -- Identify ∑' m, u' m 0 = Matrix.trace (Hᵀ * gradMatrix q X)
  have hu'_summ : Summable (fun m => u' m 0) :=
    Summable.of_norm_bounded (hchoose_summ.mul_left C_Sp) fun m => hu'_bound m 0 (Metric.mem_ball_self hρ_pos)
  have hch_id : ∀ j : ℕ, Ring.choose (q / 2) (j + 1) * ((j + 1 : ℕ) : ℝ) = (q / 2) * Ring.choose r j := by
    intro j
    have h1 := Ring.descPochhammer_eq_factorial_smul_choose (q / 2) (j + 1)
    have h2 := Ring.descPochhammer_eq_factorial_smul_choose r j
    rw [nsmul_eq_mul] at h1 h2
    have hpoch : ∀ l : ℕ, (descPochhammer ℤ (l + 1)).smeval (q / 2) =
        (q / 2) * (descPochhammer ℤ l).smeval (q / 2 - 1) := by
      intro l; induction l with
      | zero => simp
      | succ l ih =>
        rw [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
          Polynomial.smeval_X, Polynomial.smeval_natCast, ih,
          descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
          Polynomial.smeval_X, Polynomial.smeval_natCast]; ring
    have hfac : ((Nat.factorial (j + 1) : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) * (Nat.factorial j : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hfac_ne : (Nat.factorial j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hcomb : ((j + 1 : ℕ) : ℝ) * (Nat.factorial j : ℝ) * Ring.choose (q / 2) (j + 1) =
        (q / 2) * ((Nat.factorial j : ℝ) * Ring.choose r j) := by
      rw [← hfac, ← h1, hpoch j, ← h2]
    exact mul_left_cancel₀ hfac_ne (by linarith)
  have hD_eq : ∑' m : ℕ, u' m 0 = Matrix.trace (Hᵀ * gradMatrix q X) := by
    rw [hu'_summ.tsum_eq_zero_add]
    simp only [u', zero_add, zero_smul, add_zero]
    have hS0 : S 0 = B := by simp [S, B]
    simp_rw [hS0]
    have hterm_summ : ∀ i j : Fin n, Summable (fun m : ℕ => Ring.choose r m * (X * B ^ m) i j) := by
      intro i j
      have hrad := summable_abs_choose_mul_pow_loc r (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
      refine Summable.of_norm_bounded (hrad.mul_left (frobNorm X + 1)) fun m => ?_
      rw [Real.norm_eq_abs, abs_mul]
      have hXB : |(X * B ^ m) i j| ≤ (frobNorm X + 1) * (1 / 4 : ℝ) ^ m := by
        cases m with
        | zero =>
          simp only [pow_zero, Matrix.mul_one, mul_one]
          linarith [abs_entry_le_frobNorm X i j]
        | succ m' =>
          calc |(X * B ^ (m' + 1)) i j| ≤ frobNorm (X * B ^ (m' + 1)) := abs_entry_le_frobNorm _ _ _
            _ ≤ frobNorm X * frobNorm (B ^ (m' + 1)) := frobNorm_mul_le _ _
            _ ≤ frobNorm X * (1 / 4 : ℝ) ^ (m' + 1) :=
                mul_le_mul_of_nonneg_left ((frobNorm_pow_le B (m' + 1) (by omega)).trans
                  (pow_le_pow_left₀ (frobNorm_nonneg B) hX.le _)) (frobNorm_nonneg X)
            _ ≤ (frobNorm X + 1) * (1 / 4 : ℝ) ^ (m' + 1) := by
                have : 0 ≤ (1 / 4 : ℝ) ^ (m' + 1) := by positivity
                nlinarith
      calc |Ring.choose r m| * |(X * B ^ m) i j|
          ≤ |Ring.choose r m| * ((frobNorm X + 1) * (1 / 4 : ℝ) ^ m) :=
            mul_le_mul_of_nonneg_left hXB (abs_nonneg _)
        _ = (frobNorm X + 1) * (|Ring.choose r m| * (1 / 4 : ℝ) ^ m) := by ring
    have hrew : (fun m : ℕ => Ring.choose (q / 2) (m + 1) * (2 * ((m + 1 : ℕ) : ℝ) * Matrix.trace (Hᵀ * (X * B ^ m)))) =
        fun m => ∑ i : Fin n, ∑ j : Fin n, H i j * (q * (Ring.choose r m * (X * B ^ m) i j)) := by
      ext m
      have htr : Matrix.trace (Hᵀ * (X * B ^ m)) = ∑ i : Fin n, ∑ j : Fin n, H i j * (X * B ^ m) i j := by
        unfold Matrix.trace Matrix.diag
        simp only [Matrix.mul_apply, Matrix.transpose_apply]
        rw [Finset.sum_comm]
      rw [htr]
      have hcoef : Ring.choose (q / 2) (m + 1) * (2 * ((m + 1 : ℕ) : ℝ)) = q * Ring.choose r m := by
        have := hch_id m; linarith
      calc Ring.choose (q / 2) (m + 1) * (2 * ((m + 1 : ℕ) : ℝ) * ∑ i, ∑ j, H i j * (X * B ^ m) i j)
          = (q * Ring.choose r m) * ∑ i, ∑ j, H i j * (X * B ^ m) i j := by rw [← mul_assoc, hcoef]
        _ = ∑ i, ∑ j, H i j * (q * (Ring.choose r m * (X * B ^ m) i j)) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [hrew, Summable.tsum_finsetSum fun i _ => summable_sum fun j _ => ((hterm_summ i j).mul_left q).mul_left (H i j)]
    have htrG : Matrix.trace (Hᵀ * gradMatrix q X) = ∑ i : Fin n, ∑ j : Fin n, H i j * gradMatrix q X i j := by
      unfold Matrix.trace Matrix.diag
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      rw [Finset.sum_comm]
    rw [htrG]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Summable.tsum_finsetSum fun j _ => ((hterm_summ i j).mul_left q).mul_left (H i j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [gradMatrix, Matrix.of_apply, B, r, tsum_mul_left]
  rwa [hD_eq] at hd_main

/-- Continuity of `gradMatrix q` at any `M` with `frobNorm (Mᵀ * M - 1) < 1 / 4`. -/
private lemma exists_gradMatrix_nhds_bound {n : ℕ} {q : ℝ}
    (M : Matrix (Fin n) (Fin n) ℝ) (hM : frobNorm (Mᵀ * M - 1) < 1 / 4)
    (i0 j0 : Fin n) {D : ℝ} (hD : D < 0) (hGM : gradMatrix q M i0 j0 = D) :
    ∃ δ > 0, ∃ C_G > 0, ∀ X : Matrix (Fin n) (Fin n) ℝ, frobNorm (X - M) < δ →
      frobNorm (Xᵀ * X - 1) < 1 / 4 ∧
      gradMatrix q X i0 j0 < D / 2 ∧
      frobNorm (gradMatrix q X) ≤ C_G := by
  set r : ℝ := q / 2 - 1
  -- First pick δ₁ > 0 so frobNorm (X - M) < δ₁ implies frobNorm (Xᵀ X - 1) < 1 / 4 and frobNorm X ≤ frobNorm M + 1
  set δ₁ : ℝ := min 1 ((1 / 4 - frobNorm (Mᵀ * M - 1)) / (2 * frobNorm M + 2))
  have hδ₁_pos : 0 < δ₁ := lt_min one_pos (div_pos (by linarith) (by linarith [frobNorm_nonneg M]))
  have hB_lt : ∀ X : Matrix (Fin n) (Fin n) ℝ, frobNorm (X - M) < δ₁ →
      frobNorm X ≤ frobNorm M + 1 ∧ frobNorm (Xᵀ * X - 1) < 1 / 4 := by
    intro X hX
    have hX1 : frobNorm (X - M) < 1 := lt_of_lt_of_le hX (min_le_left _ _)
    have hXf : frobNorm X ≤ frobNorm M + 1 := by
      have h1 : X = M + (X - M) := by abel
      rw [h1]; linarith [frobNorm_add_le M (X - M)]
    refine ⟨hXf, ?_⟩
    set E := X - M
    have hdiff : Xᵀ * X - 1 = (Mᵀ * M - 1) + (Mᵀ * E + Eᵀ * M + Eᵀ * E) := by
      have hXeq : X = M + E := by dsimp [E]; abel
      rw [hXeq, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
      ext a b; simp [Matrix.add_apply, Matrix.sub_apply]; ring
    have hE_bd : frobNorm (Mᵀ * E + Eᵀ * M + Eᵀ * E) ≤ (2 * frobNorm M + 1) * frobNorm E := by
      calc frobNorm (Mᵀ * E + Eᵀ * M + Eᵀ * E)
          ≤ frobNorm (Mᵀ * E + Eᵀ * M) + frobNorm (Eᵀ * E) := frobNorm_add_le _ _
        _ ≤ frobNorm (Mᵀ * E) + frobNorm (Eᵀ * M) + frobNorm (Eᵀ * E) :=
            add_le_add (frobNorm_add_le _ _) le_rfl
        _ ≤ frobNorm Mᵀ * frobNorm E + frobNorm Eᵀ * frobNorm M + frobNorm Eᵀ * frobNorm E :=
            add_le_add (add_le_add (frobNorm_mul_le _ _) (frobNorm_mul_le _ _)) (frobNorm_mul_le _ _)
        _ = 2 * frobNorm M * frobNorm E + frobNorm E * frobNorm E := by
            rw [frobNorm_transpose, frobNorm_transpose]; ring
        _ ≤ 2 * frobNorm M * frobNorm E + 1 * frobNorm E := by
            nlinarith [frobNorm_nonneg E, hX1]
        _ = (2 * frobNorm M + 1) * frobNorm E := by ring
    have hE_lt : (2 * frobNorm M + 1) * frobNorm E < 1 / 4 - frobNorm (Mᵀ * M - 1) := by
      have hlt2 : frobNorm E < (1 / 4 - frobNorm (Mᵀ * M - 1)) / (2 * frobNorm M + 2) :=
        lt_of_lt_of_le hX (min_le_right _ _)
      have hden : 0 < 2 * frobNorm M + 2 := by linarith [frobNorm_nonneg M]
      have h1 := (lt_div_iff₀ hden).mp hlt2
      nlinarith [frobNorm_nonneg E]
    rw [hdiff]
    linarith [frobNorm_add_le (Mᵀ * M - 1) (Mᵀ * E + Eᵀ * M + Eᵀ * E)]
  -- Uniform bound C_G on frobNorm (gradMatrix q X) for frobNorm (X - M) < δ₁
  have hrad_sum : Summable (fun m : ℕ => |Ring.choose r m| * (1 / 4 : ℝ) ^ m) :=
    summable_abs_choose_mul_pow_loc r (by norm_num) (by norm_num)
  set S_r : ℝ := ∑' m : ℕ, |Ring.choose r m| * (1 / 4 : ℝ) ^ m
  have hSr_nn : 0 ≤ S_r := tsum_nonneg fun _ => by positivity
  have hM2_nn : 0 ≤ frobNorm M + 2 := by linarith [frobNorm_nonneg M]
  set C_G : ℝ := (n : ℝ) * (|q| * (frobNorm M + 2) * S_r) + 1
  have hCG_pos : 0 < C_G := by positivity
  have hgrad_bd : ∀ X : Matrix (Fin n) (Fin n) ℝ, frobNorm (X - M) < δ₁ →
      frobNorm (gradMatrix q X) ≤ C_G := by
    intro X hX
    obtain ⟨hXf, hXB⟩ := hB_lt X hX
    have hM_bound_nn : 0 ≤ |q| * (frobNorm M + 2) * S_r :=
      mul_nonneg (mul_nonneg (abs_nonneg q) hM2_nn) hSr_nn
    refine (frobNorm_le_of_entry_le _ hM_bound_nn fun i j => ?_).trans (by dsimp [C_G]; linarith)
    simp only [gradMatrix, Matrix.of_apply, abs_mul]
    have hterm : ∀ m : ℕ, |Ring.choose r m * (X * (Xᵀ * X - 1) ^ m) i j| ≤
        (frobNorm M + 2) * (|Ring.choose r m| * (1 / 4 : ℝ) ^ m) := fun m => by
      rw [abs_mul]
      have h1 : |(X * (Xᵀ * X - 1) ^ m) i j| ≤ (frobNorm M + 2) * (1 / 4 : ℝ) ^ m := by
        cases m with
        | zero =>
          simp only [pow_zero, Matrix.mul_one, mul_one]
          linarith [abs_entry_le_frobNorm X i j]
        | succ m' =>
          calc |(X * (Xᵀ * X - 1) ^ (m' + 1)) i j|
              ≤ frobNorm (X * (Xᵀ * X - 1) ^ (m' + 1)) := abs_entry_le_frobNorm _ _ _
            _ ≤ frobNorm X * frobNorm ((Xᵀ * X - 1) ^ (m' + 1)) := frobNorm_mul_le _ _
            _ ≤ (frobNorm M + 1) * (1 / 4 : ℝ) ^ (m' + 1) :=
                mul_le_mul hXf ((frobNorm_pow_le _ (m' + 1) (by omega)).trans
                  (pow_le_pow_left₀ (frobNorm_nonneg _) hXB.le _)) (frobNorm_nonneg _) (by linarith [frobNorm_nonneg M])
            _ ≤ (frobNorm M + 2) * (1 / 4 : ℝ) ^ (m' + 1) := by
                have : 0 ≤ (1 / 4 : ℝ) ^ (m' + 1) := by positivity
                nlinarith
      calc |Ring.choose r m| * |(X * (Xᵀ * X - 1) ^ m) i j|
          ≤ |Ring.choose r m| * ((frobNorm M + 2) * (1 / 4 : ℝ) ^ m) :=
            mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ = (frobNorm M + 2) * (|Ring.choose r m| * (1 / 4 : ℝ) ^ m) := by ring
    have htsum_le : |∑' m : ℕ, Ring.choose r m * (X * (Xᵀ * X - 1) ^ m) i j| ≤ (frobNorm M + 2) * S_r := by
      have hsumm : Summable (fun m => ‖Ring.choose r m * (X * (Xᵀ * X - 1) ^ m) i j‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
          (fun m => by rw [Real.norm_eq_abs]; exact hterm m) (hrad_sum.mul_left _)
      calc |∑' m : ℕ, Ring.choose r m * (X * (Xᵀ * X - 1) ^ m) i j|
          ≤ ∑' m : ℕ, ‖Ring.choose r m * (X * (Xᵀ * X - 1) ^ m) i j‖ := by
            simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsumm
        _ ≤ ∑' m : ℕ, (frobNorm M + 2) * (|Ring.choose r m| * (1 / 4 : ℝ) ^ m) :=
            Summable.tsum_le_tsum (fun m => by rw [Real.norm_eq_abs]; exact hterm m) hsumm (hrad_sum.mul_left _)
        _ = (frobNorm M + 2) * S_r := tsum_mul_left
    calc |q| * |∑' m : ℕ, Ring.choose r m * (X * (Xᵀ * X - 1) ^ m) i j|
        ≤ |q| * ((frobNorm M + 2) * S_r) := mul_le_mul_of_nonneg_left htsum_le (abs_nonneg q)
      _ = |q| * (frobNorm M + 2) * S_r := by ring
  -- Continuity of X ↦ gradMatrix q X i0 j0 on the open ball {X | frobNorm (X - M) < δ₁}
  have hcont_G : ContinuousOn (fun X : Matrix (Fin n) (Fin n) ℝ => gradMatrix q X i0 j0)
      {X : Matrix (Fin n) (Fin n) ℝ | frobNorm (X - M) < δ₁} := by
    have hfun : (fun X : Matrix (Fin n) (Fin n) ℝ => gradMatrix q X i0 j0) =
        fun X => q * ∑' m : ℕ, Ring.choose r m * (X * (Xᵀ * X - 1) ^ m) i0 j0 := by
      ext X; simp [gradMatrix, r]
    rw [hfun]
    refine continuousOn_const.mul (continuousOn_tsum (u := fun m => (frobNorm M + 2) * (|Ring.choose r m| * (1 / 4 : ℝ) ^ m))
      (fun m => ?_) (hrad_sum.mul_left _) fun m X hX => ?_)
    · have hc : Continuous (fun X : Matrix (Fin n) (Fin n) ℝ => Ring.choose r m * (X * (Xᵀ * X - 1) ^ m) i0 j0) := by
        have hmat : Continuous (fun X : Matrix (Fin n) (Fin n) ℝ => X * (Xᵀ * X - 1) ^ m) :=
          continuous_id.mul (((continuous_id.matrix_transpose.mul continuous_id).sub continuous_const).pow m)
        exact continuous_const.mul ((continuous_apply j0).comp ((continuous_apply i0).comp hmat))
      exact hc.continuousOn
    · obtain ⟨hXf, hXB⟩ := hB_lt X hX
      rw [Real.norm_eq_abs, abs_mul]
      have h1 : |(X * (Xᵀ * X - 1) ^ m) i0 j0| ≤ (frobNorm M + 2) * (1 / 4 : ℝ) ^ m := by
        cases m with
        | zero => simp only [pow_zero, Matrix.mul_one, mul_one]; linarith [abs_entry_le_frobNorm X i0 j0]
        | succ m' =>
          calc |(X * (Xᵀ * X - 1) ^ (m' + 1)) i0 j0|
              ≤ frobNorm (X * (Xᵀ * X - 1) ^ (m' + 1)) := abs_entry_le_frobNorm _ _ _
            _ ≤ frobNorm X * frobNorm ((Xᵀ * X - 1) ^ (m' + 1)) := frobNorm_mul_le _ _
            _ ≤ (frobNorm M + 1) * (1 / 4 : ℝ) ^ (m' + 1) :=
                mul_le_mul hXf ((frobNorm_pow_le _ (m' + 1) (by omega)).trans
                  (pow_le_pow_left₀ (frobNorm_nonneg _) hXB.le _)) (frobNorm_nonneg _) (by linarith [frobNorm_nonneg M])
            _ ≤ (frobNorm M + 2) * (1 / 4 : ℝ) ^ (m' + 1) := by
                have : 0 ≤ (1 / 4 : ℝ) ^ (m' + 1) := by positivity
                nlinarith
      calc |Ring.choose r m| * |(X * (Xᵀ * X - 1) ^ m) i0 j0|
          ≤ |Ring.choose r m| * ((frobNorm M + 2) * (1 / 4 : ℝ) ^ m) :=
            mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ = (frobNorm M + 2) * (|Ring.choose r m| * (1 / 4 : ℝ) ^ m) := by ring
  have hopen_ball : IsOpen {X : Matrix (Fin n) (Fin n) ℝ | frobNorm (X - M) < δ₁} := by
    have hc : Continuous (fun X : Matrix (Fin n) (Fin n) ℝ => frobNorm (X - M)) := by
      unfold frobNorm
      refine Real.continuous_sqrt.comp (continuous_finset_sum_loc Finset.univ _ fun i _ =>
        continuous_finset_sum_loc Finset.univ _ fun j _ => ?_)
      have he : Continuous (fun X : Matrix (Fin n) (Fin n) ℝ => (X - M) i j) :=
        ((continuous_apply j).comp ((continuous_apply i).comp (continuous_id.sub continuous_const)))
      exact he.pow 2
    exact isOpen_lt hc continuous_const
  have hM_mem : M ∈ {X : Matrix (Fin n) (Fin n) ℝ | frobNorm (X - M) < δ₁} := by
    change frobNorm (M - M) < δ₁
    have h0 : frobNorm (M - M) = 0 := by simp [frobNorm]
    rwa [h0]
  have hcontAt : ContinuousAt (fun X : Matrix (Fin n) (Fin n) ℝ => gradMatrix q X i0 j0) M :=
    hcont_G.continuousAt (hopen_ball.mem_nhds hM_mem)
  -- Pull back continuity along the Frobenius-isometric map EuclideanSpace ℝ (Fin n × Fin n) → Matrix!
  let toMat : EuclideanSpace ℝ (Fin n × Fin n) → Matrix (Fin n) (Fin n) ℝ :=
    fun v => Matrix.of fun i j => v (i, j)
  let M_euc : EuclideanSpace ℝ (Fin n × Fin n) := WithLp.toLp 2 fun p : Fin n × Fin n => M p.1 p.2
  have htoMat_cont : Continuous toMat :=
    continuous_pi fun i => continuous_pi fun j => PiLp.continuous_apply 2 (fun _ : Fin n × Fin n => ℝ) (i, j)
  have htoMat_M : toMat M_euc = M := by ext i j; rfl
  have hcomp_cont : ContinuousAt (fun v : EuclideanSpace ℝ (Fin n × Fin n) => gradMatrix q (toMat v) i0 j0) M_euc :=
    (htoMat_M ▸ hcontAt).comp htoMat_cont.continuousAt
  have hev_euc := hcomp_cont.eventually
    (isOpen_Iio.mem_nhds (show gradMatrix q (toMat M_euc) i0 j0 < D / 2 by rw [htoMat_M]; linarith))
  rw [Metric.eventually_nhds_iff] at hev_euc
  obtain ⟨ε, hε_pos, hε_sub⟩ := hev_euc
  refine ⟨min δ₁ ε, lt_min hδ₁_pos hε_pos, C_G, hCG_pos, fun X hX => ?_⟩
  have hX1 : frobNorm (X - M) < δ₁ := lt_of_lt_of_le hX (min_le_left _ _)
  have hX2 : frobNorm (X - M) < ε := lt_of_lt_of_le hX (min_le_right _ _)
  let X_euc : EuclideanSpace ℝ (Fin n × Fin n) := WithLp.toLp 2 fun p : Fin n × Fin n => X p.1 p.2
  have hdist_eq : dist X_euc M_euc = frobNorm (X - M) := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq, frobNorm, Fintype.sum_prod_type]
    congr 1; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [X_euc, M_euc, Real.norm_eq_abs, sq_abs]
  have hX_mem : gradMatrix q X i0 j0 < D / 2 := by
    have h1 := hε_sub (by rwa [hdist_eq] : dist X_euc M_euc < ε)
    have htoX : toMat X_euc = X := by ext i j; rfl
    rwa [htoX] at h1
  exact ⟨(hB_lt X hX1).2, hX_mem, hgrad_bd X hX1⟩

/-- MVT perturbation lemma: if `M = badMatrix n p` has negative `(i0, j0)` derivative,
and `M_R → M`, `M_{R,+} = M_R + o(τ_R)`, `M_{R,-} = M_R - τ_R E_{i0,j0} + o(τ_R)` with `τ_R > 0, τ_R → 0`,
then eventually `max (F(M_{R,+})) (F(M_R)) < F(M_{R,-})`. -/
private lemma eventually_strict_matrixSchatten_of_asymptotics
    {q : ℝ} (hq : 0 < q) {n : ℕ} (hn : 2 ≤ n)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : frobNorm (Mᵀ * M - 1) < 1 / 4)
    {D : ℝ} (hD : D < 0)
    (hderiv : HasDerivAt (fun t : ℝ => matrixSchattenSum q (M + t • matrixUnit ⟨0, by omega⟩ ⟨n - 1, by omega⟩)) D 0)
    {M_free M_plus M_minus : ℝ → Matrix (Fin n) (Fin n) ℝ} {tau : ℝ → ℝ}
    (hfree_lim : ∀ i j, Tendsto (fun R => M_free R i j) atTop (𝓝 (M i j)))
    (htau_pos : ∀ᶠ R in atTop, 0 < tau R)
    (htau_zero : Tendsto tau atTop (𝓝 0))
    (hplus_err : ∀ i j, Tendsto (fun R => (M_plus R i j - M_free R i j) / tau R) atTop (𝓝 0))
    (hminus_err : ∀ i j, Tendsto (fun R => (M_minus R i j - (M_free R i j - tau R * matrixUnit ⟨0, by omega⟩ ⟨n - 1, by omega⟩ i j)) / tau R) atTop (𝓝 0)) :
    ∀ᶠ R in atTop,
      max (matrixSchattenSum q (M_plus R)) (matrixSchattenSum q (M_free R)) <
        matrixSchattenSum q (M_minus R) := by
  let i0 : Fin n := ⟨0, by omega⟩
  let j0 : Fin n := ⟨n - 1, by omega⟩
  let E0 := matrixUnit i0 j0
  -- Identify gradMatrix q M i0 j0 = D
  have htrE : ∀ A : Matrix (Fin n) (Fin n) ℝ, Matrix.trace (E0ᵀ * A) = A i0 j0 := fun A => by
    unfold Matrix.trace Matrix.diag
    rw [Finset.sum_eq_single j0]
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, E0, matrixUnit, Matrix.of_apply]
      rw [Finset.sum_eq_single i0] <;> simp
    · intro b _ hb
      simp only [Matrix.mul_apply, Matrix.transpose_apply, E0, matrixUnit, Matrix.of_apply]
      exact Finset.sum_eq_zero fun a _ => by simp [hb]
    · intro hj; exact absurd (Finset.mem_univ j0) hj
  have hGM : gradMatrix q M i0 j0 = D := by
    have h1 := hasDerivAt_matrixSchattenSum_dir hq M E0 hM
    rw [htrE] at h1
    exact h1.unique hderiv
  obtain ⟨δ, hδ_pos, C_G, hCG_pos, hnhds⟩ := exists_gradMatrix_nhds_bound M hM i0 j0 hD hGM
  -- Helper: entrywise → 0 implies frobNorm → 0
  have hfrob_tendsto : ∀ (A : ℝ → Matrix (Fin n) (Fin n) ℝ),
      (∀ i j, Tendsto (fun R => A R i j) atTop (𝓝 0)) →
      Tendsto (fun R => frobNorm (A R)) atTop (𝓝 0) := by
    intro A hA
    have hsum : Tendsto (fun R => ∑ i : Fin n, ∑ j : Fin n, (A R i j) ^ 2) atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ∑ _i : Fin n, ∑ _j : Fin n, (0 : ℝ) ^ 2 := by simp
      rw [h0]
      exact tendsto_finset_sum_loc _ _ _ fun i _ => tendsto_finset_sum_loc _ _ _ fun j _ => (hA i j).pow 2
    simpa [Function.comp_def, frobNorm] using (Real.continuous_sqrt.tendsto 0).comp hsum
  have hf_frob : Tendsto (fun R => frobNorm (M_free R - M)) atTop (𝓝 0) :=
    hfrob_tendsto (fun R => M_free R - M) fun i j => by
      have h1 := (hfree_lim i j).sub (tendsto_const_nhds (x := M i j))
      simpa [sub_self] using h1
  have hp_frob : Tendsto (fun R => frobNorm ((tau R)⁻¹ • (M_plus R - M_free R))) atTop (𝓝 0) :=
    hfrob_tendsto (fun R => (tau R)⁻¹ • (M_plus R - M_free R)) fun i j => by
      refine (hplus_err i j).congr fun R => ?_
      simp [Matrix.smul_apply, Matrix.sub_apply, div_eq_inv_mul]
  have hm_frob : Tendsto (fun R => frobNorm ((tau R)⁻¹ • (M_minus R - (M_free R - tau R • E0)))) atTop (𝓝 0) :=
    hfrob_tendsto (fun R => (tau R)⁻¹ • (M_minus R - (M_free R - tau R • E0))) fun i j => by
      refine (hminus_err i j).congr fun R => ?_
      simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, E0]
      rw [div_eq_inv_mul]
  set ε₀ : ℝ := (-D) / (8 * C_G)
  have hε₀_pos : 0 < ε₀ := div_pos (neg_pos.mpr hD) (by positivity)
  have hE0_frob : frobNorm E0 = 1 := by
    unfold frobNorm
    have hsum : ∑ i : Fin n, ∑ j : Fin n, (E0 i j) ^ 2 = 1 := by
      rw [Finset.sum_eq_single i0]
      · rw [Finset.sum_eq_single j0]
        · simp [E0, matrixUnit]
        · intro j _ hj; simp [E0, matrixUnit, hj]
        · intro hj; exact absurd (Finset.mem_univ j0) hj
      · intro i _ hi
        exact Finset.sum_eq_zero fun j _ => by simp [E0, matrixUnit, hi]
      · intro hi; exact absurd (Finset.mem_univ i0) hi
    rw [hsum, Real.sqrt_one]
  -- Segment MVT helper: if X₀ and X₀ + H stay in {X | frobNorm (X - M) < δ}, then
  -- F(X₀ + H) - F(X₀) = tr(Hᵀ * gradMatrix q (X₀ + θ • H)) for some θ ∈ (0, 1)!
  have hmvt : ∀ (X₀ H : Matrix (Fin n) (Fin n) ℝ),
      frobNorm (X₀ - M) < δ / 2 → frobNorm H < δ / 2 →
      ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
        matrixSchattenSum q (X₀ + H) - matrixSchattenSum q X₀ =
          Matrix.trace (Hᵀ * gradMatrix q (X₀ + θ • H)) := by
    intro X₀ H hX₀ hH
    have hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => matrixSchattenSum q (X₀ + t • H))
          (Matrix.trace (Hᵀ * gradMatrix q (X₀ + s • H))) s := by
      intro s hs
      have hXs : frobNorm ((X₀ + s • H) - M) < δ := by
        have hrew : (X₀ + s • H) - M = (X₀ - M) + s • H := by abel
        rw [hrew]
        calc frobNorm ((X₀ - M) + s • H)
            ≤ frobNorm (X₀ - M) + frobNorm (s • H) := frobNorm_add_le _ _
          _ = frobNorm (X₀ - M) + |s| * frobNorm H := by rw [frobNorm_smul]
          _ ≤ frobNorm (X₀ - M) + 1 * frobNorm H := by
              rw [abs_of_nonneg hs.1]; nlinarith [hs.2, frobNorm_nonneg H]
          _ < δ := by linarith
      have h1 := hasDerivAt_matrixSchattenSum_dir hq (X₀ + s • H) H (hnhds _ hXs).1
      have h1' : HasDerivAt (fun u : ℝ => matrixSchattenSum q ((X₀ + s • H) + u • H))
          (Matrix.trace (Hᵀ * gradMatrix q (X₀ + s • H))) (s - s) := by simpa [sub_self] using h1
      have hcomp := HasDerivAt.comp (h := fun t : ℝ => t - s) s h1' ((hasDerivAt_id s).sub_const s)
      change HasDerivAt (fun t : ℝ => matrixSchattenSum q ((X₀ + s • H) + (t - s) • H)) _ s at hcomp
      have hfun : (fun t : ℝ => matrixSchattenSum q ((X₀ + s • H) + (t - s) • H)) =
          fun t => matrixSchattenSum q (X₀ + t • H) := by
        ext t; congr 1; rw [sub_smul]; abel
      rwa [hfun, mul_one] at hcomp
    obtain ⟨θ, hθ, hslope⟩ := exists_hasDerivAt_eq_slope
      (fun t => matrixSchattenSum q (X₀ + t • H))
      (fun t => Matrix.trace (Hᵀ * gradMatrix q (X₀ + t • H)))
      zero_lt_one
      (fun s hs => (hseg s hs).continuousAt.continuousWithinAt)
      (fun s hs => hseg s ⟨hs.1.le, hs.2.le⟩)
    refine ⟨θ, hθ, ?_⟩
    simp only [one_smul, zero_smul, add_zero, sub_zero, div_one] at hslope
    exact hslope.symm
  filter_upwards [htau_pos,
    hf_frob.eventually (Iio_mem_nhds (show (0 : ℝ) < δ / 2 by positivity)),
    hp_frob.eventually (Iio_mem_nhds hε₀_pos),
    hm_frob.eventually (Iio_mem_nhds hε₀_pos),
    htau_zero.eventually (Iio_mem_nhds (show (0 : ℝ) < δ / (4 * (ε₀ + 1)) by positivity))] with
    R htau hfree_d hplus_e hminus_e htau_small
  have htau_lt : tau R * (ε₀ + 1) < δ / 4 := by
    have := (lt_div_iff₀ (show (0 : ℝ) < 4 * (ε₀ + 1) by positivity)).mp htau_small
    linarith
  have hHp_frob : frobNorm (M_plus R - M_free R) < ε₀ * tau R := by
    have h1 := hplus_e
    rw [frobNorm_smul, abs_inv, abs_of_pos htau] at h1
    exact (inv_mul_lt_iff₀ htau).mp h1 |> fun h => by linarith
  set E_err := M_minus R - (M_free R - tau R • E0)
  have hEerr_frob : frobNorm E_err < ε₀ * tau R := by
    have h1 := hminus_e
    rw [frobNorm_smul, abs_inv, abs_of_pos htau] at h1
    exact (inv_mul_lt_iff₀ htau).mp h1 |> fun h => by linarith
  have hHp_small : frobNorm (M_plus R - M_free R) < δ / 2 := by
    nlinarith [htau, hε₀_pos, htau_lt]
  have hHm_small : frobNorm (M_minus R - M_free R) < δ / 2 := by
    have hrew : M_minus R - M_free R = (-(tau R)) • E0 + E_err := by
      dsimp only [E_err]; rw [neg_smul]; abel
    rw [hrew]
    have h1 : frobNorm ((-(tau R)) • E0 + E_err) ≤ tau R + ε₀ * tau R := by
      calc frobNorm ((-(tau R)) • E0 + E_err)
          ≤ frobNorm ((-(tau R)) • E0) + frobNorm E_err := frobNorm_add_le _ _
        _ = tau R + frobNorm E_err := by rw [frobNorm_smul, abs_neg, abs_of_pos htau, hE0_frob, mul_one]
        _ ≤ tau R + ε₀ * tau R := by linarith
    nlinarith [htau_lt]
  -- Apply MVT to M_plus - M_free and M_minus - M_free
  obtain ⟨θp, hθp, hdiff_p⟩ := hmvt (M_free R) (M_plus R - M_free R) hfree_d hHp_small
  obtain ⟨θm, hθm, hdiff_m⟩ := hmvt (M_free R) (M_minus R - M_free R) hfree_d hHm_small
  rw [add_sub_cancel] at hdiff_p hdiff_m
  have hXp_nhds : frobNorm ((M_free R + θp • (M_plus R - M_free R)) - M) < δ := by
    have hrew : (M_free R + θp • (M_plus R - M_free R)) - M = (M_free R - M) + θp • (M_plus R - M_free R) := by abel
    rw [hrew]
    calc frobNorm ((M_free R - M) + θp • (M_plus R - M_free R))
        ≤ frobNorm (M_free R - M) + |θp| * frobNorm (M_plus R - M_free R) := by
          rw [← frobNorm_smul]; exact frobNorm_add_le _ _
      _ < δ / 2 + 1 * (δ / 2) := by
          rw [abs_of_pos hθp.1]; nlinarith [hθp.2, frobNorm_nonneg (M_plus R - M_free R)]
      _ = δ := by ring
  have hXm_nhds : frobNorm ((M_free R + θm • (M_minus R - M_free R)) - M) < δ := by
    have hrew : (M_free R + θm • (M_minus R - M_free R)) - M = (M_free R - M) + θm • (M_minus R - M_free R) := by abel
    rw [hrew]
    calc frobNorm ((M_free R - M) + θm • (M_minus R - M_free R))
        ≤ frobNorm (M_free R - M) + |θm| * frobNorm (M_minus R - M_free R) := by
          rw [← frobNorm_smul]; exact frobNorm_add_le _ _
      _ < δ / 2 + 1 * (δ / 2) := by
          rw [abs_of_pos hθm.1]; nlinarith [hθm.2, frobNorm_nonneg (M_minus R - M_free R)]
      _ = δ := by ring
  have hG_p := hnhds _ hXp_nhds
  have hG_m := hnhds _ hXm_nhds
  -- Bound |F(M_plus) - F(M_free)| ≤ C_G * ε₀ * tau = (-D / 8) * tau
  have hplus_bd : matrixSchattenSum q (M_plus R) - matrixSchattenSum q (M_free R) ≤ (-D / 8) * tau R := by
    rw [hdiff_p]
    have h1 : |Matrix.trace ((M_plus R - M_free R)ᵀ * gradMatrix q (M_free R + θp • (M_plus R - M_free R)))| ≤
        frobNorm (M_plus R - M_free R) * C_G :=
      (abs_trace_transpose_mul_le _ _).trans (mul_le_mul_of_nonneg_left hG_p.2.2 (frobNorm_nonneg _))
    have h2 : frobNorm (M_plus R - M_free R) * C_G ≤ (-D / 8) * tau R := by
      have hCε : ε₀ * C_G = -D / 8 := by dsimp [ε₀]; field_simp [hCG_pos.ne']
      nlinarith [hHp_frob, hCG_pos]
    linarith [(abs_le.mp h1).2]
  -- Lower bound F(M_minus) - F(M_free) ≥ (-D / 2) * tau - (-D / 8) * tau = (3 * (-D) / 8) * tau
  have hminus_bd : (3 * (-D) / 8) * tau R ≤ matrixSchattenSum q (M_minus R) - matrixSchattenSum q (M_free R) := by
    rw [hdiff_m]
    set G_m := gradMatrix q (M_free R + θm • (M_minus R - M_free R))
    have hrew : M_minus R - M_free R = (-(tau R)) • E0 + E_err := by
      dsimp only [E_err]; rw [neg_smul]; abel
    rw [hrew, Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mul, Matrix.smul_mul,
      Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, htrE]
    have hmain : (-D / 2) * tau R ≤ -(tau R) * G_m i0 j0 := by
      nlinarith [hG_m.2.1, htau]
    have herr : |Matrix.trace (E_errᵀ * G_m)| ≤ (-D / 8) * tau R := by
      have h1 := (abs_trace_transpose_mul_le E_err G_m).trans
        (mul_le_mul_of_nonneg_left hG_m.2.2 (frobNorm_nonneg _))
      have hCε : ε₀ * C_G = -D / 8 := by dsimp [ε₀]; field_simp [hCG_pos.ne']
      nlinarith [hEerr_frob, hCG_pos]
    linarith [(abs_le.mp herr).1]
  have hpos_gap : 0 < (-D / 8) * tau R := by nlinarith [hD, htau]
  rw [max_lt_iff]
  constructor <;> linarith

/-- Helper: remaining rectangular image sum outside `exc` is `O(exp(-4 α R))`. -/
private lemma wall_rem_image_bound {k : ℕ} (hk : 2 ≤ k) {E : ℝ} (hE : E < Real.pi ^ 2)
    {C_K : ℝ} (hCK_pos : 0 < C_K)
    (hCK : ∀ y : Euc k, freeKernel k E 1 y ≤ C_K * Real.exp (-(Real.sqrt (Real.pi ^ 2 - E) / 2) * ‖y‖))
    (a : ℝ → Fin k → ℝ) (exc : (Fin k → ℤ) → (Fin k → Bool) → Prop)
    (ha_form : ∀ R > 0, ∀ r : Fin k, a R r = -10 * R ∨ (r.1 = 0 ∧ a R r = -R))
    (hdist16 : ∀ R > 0, ∀ (m : Fin k → ℤ) (σ : Fin k → Bool) (x y : Euc k),
      (∀ r, |x r| ≤ R) → (∀ r, |y r| ≤ R) → ¬ exc m σ →
      16 * R ≤ ‖x - boxImage (a R) (fun _ => 10 * R) m σ y‖) :
    let α := Real.sqrt (Real.pi ^ 2 - E)
    ∀ R ≥ max 1 ((k : ℝ) / (4 * α)), ∀ (x y : Euc k),
      (∀ r, |x r| ≤ R) → (∀ r, |y r| ≤ R) →
      ∑' m : Fin k → ℤ, ∑ σ : Fin k → Bool,
        (if exc m σ then 0 else |boxSign σ * freeKernel k E 1 (x - boxImage (a R) (fun _ => 10 * R) m σ y)|) ≤
      (2 : ℝ) ^ k * 3 ^ k * C_K * Real.exp (-4 * α * R) := by
  intro α R hR x y hx hy
  have hk1 : 1 ≤ k := by omega
  have hE1 : E < Real.pi ^ 2 / (1 : ℝ) ^ 2 := by simpa using hE
  have hα : 0 < α := Real.sqrt_pos.mpr (by linarith)
  have hR_pos : 0 < R := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hR)
  have h4aR : 1 ≤ 4 * α * R / (k : ℝ) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    rw [one_le_div hk_pos]
    have h1 : (k : ℝ) / (4 * α) ≤ R := (le_max_right _ _).trans hR
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * α)).mp h1
    linarith
  set β : ℝ := 4 * α * R / (k : ℝ)
  have hβ_pos : 0 < β := lt_of_lt_of_le one_pos h4aR
  have hcoord_m : ∀ (m : Fin k → ℤ) (σ : Fin k → Bool) (r : Fin k),
      16 * |(m r : ℝ)| * R ≤ |(x - boxImage (a R) (fun _ => 10 * R) m σ y) r| := by
    intro m σ r
    by_cases hm0 : m r = 0
    · simp [hm0]
    · have hm_ge1 : (1 : ℝ) ≤ |(m r : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
      simp only [PiLp.sub_apply, boxImage, boxImage1d]
      rcases ha_form R hR_pos r with h10 | ⟨_, h1⟩
      · rw [h10]
        have hL : 10 * R - -10 * R = 20 * R := by ring
        rw [hL]
        cases σ r <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · have h1 := abs_sub (x r - (y r + 2 * (m r : ℝ) * (20 * R))) (x r - y r)
          have hrew : x r - (y r + 2 * (m r : ℝ) * (20 * R)) - (x r - y r) = -(40 * (m r : ℝ) * R) := by ring
          rw [hrew, abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 40), abs_of_pos hR_pos] at h1
          have hxy : |x r - y r| ≤ 2 * R := by linarith [abs_sub (x r) (y r), hx r, hy r]
          nlinarith
        · have h1 := abs_sub (x r - (2 * (-10 * R) - y r + 2 * (m r : ℝ) * (20 * R))) (x r + y r)
          have hrew : x r - (2 * (-10 * R) - y r + 2 * (m r : ℝ) * (20 * R)) - (x r + y r) =
              -(20 * (2 * (m r : ℝ) - 1) * R) := by ring
          rw [hrew, abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 20), abs_of_pos hR_pos] at h1
          have h2m : |(m r : ℝ)| ≤ |2 * (m r : ℝ) - 1| := by
            have htri := abs_sub (2 * (m r : ℝ) - 1) (-1)
            have : 2 * (m r : ℝ) - 1 - (-1) = 2 * (m r : ℝ) := by ring
            rw [this, abs_mul, abs_of_pos (two_pos (α := ℝ)), abs_neg, abs_one] at htri
            linarith
          have hxy : |x r + y r| ≤ 2 * R := by linarith [abs_add_le (x r) (y r), hx r, hy r]
          nlinarith
      · rw [h1]
        have hL : 10 * R - -R = 11 * R := by ring
        rw [hL]
        cases σ r <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · have h1 := abs_sub (x r - (y r + 2 * (m r : ℝ) * (11 * R))) (x r - y r)
          have hrew : x r - (y r + 2 * (m r : ℝ) * (11 * R)) - (x r - y r) = -(22 * (m r : ℝ) * R) := by ring
          rw [hrew, abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 22), abs_of_pos hR_pos] at h1
          have hxy : |x r - y r| ≤ 2 * R := by linarith [abs_sub (x r) (y r), hx r, hy r]
          nlinarith
        · have h1 := abs_sub (x r - (2 * (-R) - y r + 2 * (m r : ℝ) * (11 * R))) (x r + y r)
          have hrew : x r - (2 * (-R) - y r + 2 * (m r : ℝ) * (11 * R)) - (x r + y r) =
              -(2 * (11 * (m r : ℝ) - 1) * R) := by ring
          rw [hrew, abs_neg, abs_mul, abs_mul, abs_of_pos (two_pos (α := ℝ)), abs_of_pos hR_pos] at h1
          have h11m : 10 * |(m r : ℝ)| ≤ |11 * (m r : ℝ) - 1| := by
            have htri := abs_sub (11 * (m r : ℝ) - 1) (-1)
            have : 11 * (m r : ℝ) - 1 - (-1) = 11 * (m r : ℝ) := by ring
            rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 11), abs_neg, abs_one] at htri
            linarith
          have hxy : |x r + y r| ≤ 2 * R := by linarith [abs_add_le (x r) (y r), hx r, hy r]
          nlinarith
  have hnorm_ge : ∀ (m : Fin k → ℤ) (σ : Fin k → Bool), ¬ exc m σ →
      8 * R + (8 * R / (k : ℝ)) * ∑ r : Fin k, |(m r : ℝ)| ≤
        ‖x - boxImage (a R) (fun _ => 10 * R) m σ y‖ := by
    intro m σ hne_exc
    have h16 := hdist16 R hR_pos m σ x y hx hy hne_exc
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hsum_le : 16 * R * ∑ r : Fin k, |(m r : ℝ)| ≤ (k : ℝ) * ‖x - boxImage (a R) (fun _ => 10 * R) m σ y‖ := by
      rw [Finset.mul_sum]
      calc ∑ r : Fin k, 16 * R * |(m r : ℝ)|
          ≤ ∑ r : Fin k, |(x - boxImage (a R) (fun _ => 10 * R) m σ y) r| :=
            Finset.sum_le_sum fun r _ => by linarith [hcoord_m m σ r]
        _ ≤ ∑ _r : Fin k, ‖x - boxImage (a R) (fun _ => 10 * R) m σ y‖ :=
            Finset.sum_le_sum fun r _ => by
              simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - boxImage (a R) (fun _ => 10 * R) m σ y) r
        _ = (k : ℝ) * ‖x - boxImage (a R) (fun _ => 10 * R) m σ y‖ := by simp
    have hdiv_le : (16 * R / (k : ℝ)) * ∑ r : Fin k, |(m r : ℝ)| ≤
        ‖x - boxImage (a R) (fun _ => 10 * R) m σ y‖ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hk_pos]; linarith
    have hhalf : 8 * R + (8 * R / (k : ℝ)) * ∑ r : Fin k, |(m r : ℝ)| =
        (16 * R + (16 * R / (k : ℝ)) * ∑ r : Fin k, |(m r : ℝ)|) / 2 := by ring
    linarith
  have h1d_sum : ∑' n : ℤ, Real.exp (-β * |(n : ℝ)|) ≤ 3 := by
    have hq : Real.exp (-β) ≤ 1 / 2 := by
      have h1 : (2 : ℝ) ≤ Real.exp β := by linarith [Real.add_one_le_exp β, h4aR]
      rw [Real.exp_neg]; exact (inv_le_comm₀ (Real.exp_pos β) (by norm_num)).mpr (by linarith)
    have hnat_val : ∑' n : ℕ, (Real.exp (-β)) ^ n ≤ 2 := by
      rw [tsum_geometric_of_lt_one (Real.exp_pos _).le (by linarith)]
      have : (1 / 2 : ℝ) ≤ 1 - Real.exp (-β) := by linarith
      exact (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by linarith)
    have hpos_eq : ∑' n : ℕ, Real.exp (-β * |(n : ℝ)|) = ∑' n : ℕ, (Real.exp (-β)) ^ n := by
      refine tsum_congr fun n => ?_
      rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), ← Real.exp_natCast_mul]; congr 1; ring
    have hneg_eq : ∑' n : ℕ, Real.exp (-β * |((-(n + 1 : ℕ) : ℤ) : ℝ)|) =
        Real.exp (-β) * ∑' n : ℕ, (Real.exp (-β)) ^ n := by
      rw [← tsum_mul_left]; refine tsum_congr fun n => ?_
      push_cast; rw [abs_neg, abs_of_nonneg (by positivity), ← Real.exp_natCast_mul, ← Real.exp_add]
      congr 1; ring
    have hint_eq : ∑' n : ℤ, Real.exp (-β * |(n : ℝ)|) =
        (∑' n : ℕ, Real.exp (-β * |(n : ℝ)|)) + ∑' n : ℕ, Real.exp (-β * |((-(n + 1 : ℕ) : ℤ) : ℝ)|) := by
      let f : ℤ → ℝ := fun z => Real.exp (-β * |(z : ℝ)|)
      let S : Set ℤ := {z : ℤ | 0 ≤ z}
      have hs1 : Summable (f ∘ (Subtype.val : S → ℤ)) :=
        (summable_exp_neg_abs_int hβ_pos).comp_injective Subtype.val_injective
      have hs2 : Summable (f ∘ (Subtype.val : (Sᶜ : Set ℤ) → ℤ)) :=
        (summable_exp_neg_abs_int hβ_pos).comp_injective Subtype.val_injective
      have hsplit := hs1.tsum_add_tsum_compl hs2
      rw [← hsplit]
      congr 1
      · let e1 : ℕ ≃ S :=
          { toFun := fun n => ⟨(n : ℤ), Int.natCast_nonneg n⟩
            invFun := fun z => z.1.toNat
            left_inv := fun n => by simp
            right_inv := fun z => Subtype.ext (Int.toNat_of_nonneg z.2) }
        exact (Equiv.tsum_eq e1 (f ∘ (Subtype.val : S → ℤ))).symm
      · let e2 : ℕ ≃ (Sᶜ : Set ℤ) :=
          { toFun := fun n => ⟨-((n + 1 : ℕ) : ℤ), by simp only [S, mem_compl_iff, mem_setOf_eq]; omega⟩
            invFun := fun z => (-z.1 - 1).toNat
            left_inv := fun n => by dsimp only; omega
            right_inv := fun z => by
              apply Subtype.ext; dsimp only
              have hz : ¬ (0 : ℤ) ≤ z.1 := z.2
              omega }
        exact (Equiv.tsum_eq e2 (f ∘ (Subtype.val : (Sᶜ : Set ℤ) → ℤ))).symm
    rw [hint_eq, hpos_eq, hneg_eq]
    nlinarith [Real.exp_pos (-β)]
  obtain ⟨hprod_sum, hprod_eq⟩ := summable_pi_prod_int (k := k)
    (f := fun _ n => Real.exp (-β * |(n : ℝ)|)) (fun _ _ => (Real.exp_pos _).le)
    (fun _ => summable_exp_neg_abs_int hβ_pos)
  have hterm_le : ∀ m : Fin k → ℤ,
      (∑ σ : Fin k → Bool,
        if exc m σ then 0 else |boxSign σ * freeKernel k E 1 (x - boxImage (a R) (fun _ => 10 * R) m σ y)|) ≤
      ((2 : ℝ) ^ k * C_K * Real.exp (-4 * α * R)) * ∏ r : Fin k, Real.exp (-β * |(m r : ℝ)|) := by
    intro m
    have heach : ∀ σ : Fin k → Bool,
        (if exc m σ then 0 else |boxSign σ * freeKernel k E 1 (x - boxImage (a R) (fun _ => 10 * R) m σ y)|) ≤
        C_K * Real.exp (-4 * α * R) * ∏ r : Fin k, Real.exp (-β * |(m r : ℝ)|) := by
      intro σ
      split_ifs with he
      · positivity
      · rw [abs_mul, abs_boxSign, one_mul, abs_of_nonneg (freeKernel_nonneg hk1 one_pos hE1 _)]
        refine (hCK _).trans ?_
        rw [mul_assoc, ← Real.exp_sum, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hCK_pos.le
        have hng := hnorm_ge m σ he
        have hsum_β : ∑ r : Fin k, -β * |(m r : ℝ)| = -(4 * α * R / (k : ℝ)) * ∑ r : Fin k, |(m r : ℝ)| := by
          rw [Finset.mul_sum]
        rw [hsum_β]
        have hmul := mul_le_mul_of_nonneg_left hng (by positivity : 0 ≤ α / 2)
        have hsimp : α / 2 * (8 * R + 8 * R / (k : ℝ) * ∑ r : Fin k, |(m r : ℝ)|) =
            4 * α * R + 4 * α * R / (k : ℝ) * ∑ r : Fin k, |(m r : ℝ)| := by ring
        linarith
    calc ∑ σ : Fin k → Bool, (if exc m σ then 0 else |boxSign σ * freeKernel k E 1 (x - boxImage (a R) (fun _ => 10 * R) m σ y)|)
        ≤ ∑ _σ : Fin k → Bool, C_K * Real.exp (-4 * α * R) * ∏ r : Fin k, Real.exp (-β * |(m r : ℝ)|) :=
          Finset.sum_le_sum fun σ _ => heach σ
      _ = ((2 : ℝ) ^ k * C_K * Real.exp (-4 * α * R)) * ∏ r : Fin k, Real.exp (-β * |(m r : ℝ)|) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
            Finset.prod_const, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
          ring
  have hsum_lhs : Summable (fun m : Fin k → ℤ => ∑ σ : Fin k → Bool,
      if exc m σ then 0 else |boxSign σ * freeKernel k E 1 (x - boxImage (a R) (fun _ => 10 * R) m σ y)|) :=
    Summable.of_nonneg_of_le (fun m => Finset.sum_nonneg fun σ _ => by split_ifs <;> positivity)
      hterm_le (hprod_sum.mul_left _)
  calc ∑' m : Fin k → ℤ, ∑ σ : Fin k → Bool,
          (if exc m σ then 0 else |boxSign σ * freeKernel k E 1 (x - boxImage (a R) (fun _ => 10 * R) m σ y)|)
      ≤ ∑' m : Fin k → ℤ, ((2 : ℝ) ^ k * C_K * Real.exp (-4 * α * R)) *
          ∏ r : Fin k, Real.exp (-β * |(m r : ℝ)|) :=
        Summable.tsum_le_tsum hterm_le hsum_lhs (hprod_sum.mul_left _)
    _ = ((2 : ℝ) ^ k * C_K * Real.exp (-4 * α * R)) * ∏ _r : Fin k, ∑' n : ℤ, Real.exp (-β * |(n : ℝ)|) := by
        rw [tsum_mul_left, hprod_eq]
    _ ≤ ((2 : ℝ) ^ k * C_K * Real.exp (-4 * α * R)) * ∏ _r : Fin k, (3 : ℝ) :=
        mul_le_mul_of_nonneg_left
          (finset_prod_le_prod_loc Finset.univ _ _
            (fun _ _ => tsum_nonneg fun _ => (Real.exp_pos _).le) fun _ _ => h1d_sum)
          (by positivity)
    _ = (2 : ℝ) ^ k * 3 ^ k * C_K * Real.exp (-4 * α * R) := by
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; ring

/-- Helper: pick `p ∈ (0, 1)` from `lemma_badmatrix` with `frobNorm (Mᵀ M - 1) < 1 / 4`. -/
private lemma exists_badMatrix_small_frob {q : ℝ} (hq : 0 < q)
    (hne : ∀ m : ℕ, 1 ≤ m → q ≠ 2 * (m : ℝ)) :
    let n : ℕ := Nat.floor (q / 2) + 2
    ∃ p ∈ Set.Ioo (0 : ℝ) 1,
      frobNorm ((badMatrix n p)ᵀ * badMatrix n p - 1) < 1 / 4 ∧
      ∃ D < 0, HasDerivAt
        (fun t : ℝ => matrixSchattenSum q (badMatrix n p + t • matrixUnit ⟨0, by omega⟩ ⟨n - 1, by omega⟩))
        D 0 := by
  intro n
  have hbad := lemma_badmatrix hq hne
  have hMtM_tend : Tendsto (fun p : ℝ => frobNorm ((badMatrix n p)ᵀ * badMatrix n p - 1)) (𝓝[>] 0) (𝓝 0) := by
    have hent : ∀ i j : Fin n, Tendsto (fun p : ℝ => badMatrix n p i j) (𝓝[>] 0)
        (𝓝 ((1 : Matrix (Fin n) (Fin n) ℝ) i j)) := by
      intro i j
      by_cases hij : i = j
      · subst hij; simp [badMatrix]
      · simp only [badMatrix, Matrix.of_apply, Matrix.one_apply_ne hij]
        set e : ℤ := 2 * ((i : ℤ) - (j : ℤ)) ^ 2 - ((i : ℤ) - (j : ℤ))
        have he : 1 ≤ e := by
          set diff : ℤ := (i : ℤ) - (j : ℤ)
          have hd : diff ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Fin.val_ne_of_ne hij)
          by_cases hpos : 0 < diff
          · nlinarith
          · have hneg : diff ≤ -1 := by omega
            nlinarith
        have hrew : (fun p : ℝ => p ^ e) = fun p => p ^ e.toNat := by
          ext p; rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
        rw [hrew]
        have h0 : (0 : ℝ) ^ e.toNat = 0 := zero_pow (by omega)
        have hlim := ((continuous_pow e.toNat).continuousAt (x := (0 : ℝ))).tendsto
        rw [h0] at hlim; exact hlim.mono_left nhdsWithin_le_nhds
    have hdiff : ∀ i j : Fin n, Tendsto (fun p : ℝ => ((badMatrix n p)ᵀ * badMatrix n p - 1) i j) (𝓝[>] 0) (𝓝 0) := by
      intro i j
      simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply]
      have h1 : Tendsto (fun p => (∑ r : Fin n, badMatrix n p r i * badMatrix n p r j) -
          (1 : Matrix (Fin n) (Fin n) ℝ) i j) (𝓝[>] 0)
          (𝓝 ((∑ r : Fin n, (1 : Matrix (Fin n) (Fin n) ℝ) r i * (1 : Matrix (Fin n) (Fin n) ℝ) r j) -
            (1 : Matrix (Fin n) (Fin n) ℝ) i j)) :=
        (tendsto_finset_sum_loc _ _ _ fun r _ => (hent r i).mul (hent r j)).sub tendsto_const_nhds
      have hzero : (∑ r : Fin n, (1 : Matrix (Fin n) (Fin n) ℝ) r i * (1 : Matrix (Fin n) (Fin n) ℝ) r j) -
          (1 : Matrix (Fin n) (Fin n) ℝ) i j = 0 := by
        have : ∑ r : Fin n, (1 : Matrix (Fin n) (Fin n) ℝ) r i * (1 : Matrix (Fin n) (Fin n) ℝ) r j =
            ((1 : Matrix (Fin n) (Fin n) ℝ)ᵀ * (1 : Matrix (Fin n) (Fin n) ℝ)) i j := rfl
        rw [this, Matrix.transpose_one, Matrix.one_mul, sub_self]
      rwa [hzero] at h1
    have hsum : Tendsto (fun p => ∑ i : Fin n, ∑ j : Fin n, (((badMatrix n p)ᵀ * badMatrix n p - 1) i j) ^ 2)
        (𝓝[>] 0) (𝓝 0) := by
      have h0 : (0 : ℝ) = ∑ _i : Fin n, ∑ _j : Fin n, (0 : ℝ) ^ 2 := by simp
      conv_rhs => rw [h0]
      exact tendsto_finset_sum_loc _ _ _ fun i _ => tendsto_finset_sum_loc _ _ _ fun j _ => (hdiff i j).pow 2
    simpa [Function.comp_def, frobNorm] using (Real.continuous_sqrt.tendsto 0).comp hsum
  have hp_Ioo : ∀ᶠ (p : ℝ) in 𝓝[>] 0, p ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  have hp_all := hbad.and (hp_Ioo.and (hMtM_tend.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))))
  obtain ⟨p, ⟨_, hD⟩, hpIoo, hMp⟩ := hp_all.exists
  exact ⟨p, hpIoo, hMp, hD⟩

set_option maxHeartbeats 800000 in
/-- **Main Section 3 geometric existence theorem**: for `k ≥ 2`, `E < π²`, `q > 0` not an even integer,
there exist `n ≥ 2`, boxes `Q_- ⊂ Q_+` differing only in face `a_0`, distinct interior points
`x : Fin n → Euc k` and `y : Fin n → Euc k` in `Q_-`, and positive weights `wₗ, w₀ : Fin n → ℝ`
and scale `d_R > 0` such that the three scaled kernel matrices satisfy
`max (F(M_+)) (F(M_free)) < F(M_-)`. -/
theorem exists_large_R_strict_matrix {k : ℕ} (hk : 2 ≤ k) {E q : ℝ}
    (hE : E < Real.pi ^ 2) (hq : 0 < q) (hne : ∀ m : ℕ, 1 ≤ m → q ≠ 2 * (m : ℝ)) :
    ∃ (n : ℕ) (aMinus aPlus b : Fin k → ℝ)
      (x y : Fin n → Euc k) (wₗ w₀ : Fin n → ℝ) (d_R : ℝ),
      2 ≤ n ∧ 0 < d_R ∧
      (∀ i, 0 < wₗ i) ∧ (∀ j, 0 < w₀ j) ∧
      aPlus ⟨0, by omega⟩ < aMinus ⟨0, by omega⟩ ∧
      (∀ r : Fin k, r.1 ≠ 0 → aMinus r = aPlus r) ∧
      (∀ r : Fin k, aMinus r < b r) ∧
      (∀ i, x i ∈ openBox aMinus b) ∧ (∀ j, y j ∈ openBox aMinus b) ∧
      Function.Injective x ∧ Function.Injective y ∧
      let M_free : Matrix (Fin n) (Fin n) ℝ :=
        Matrix.of fun i j => d_R⁻¹ * wₗ i * w₀ j * freeKernel k E 1 (x i - y j)
      let M_plus : Matrix (Fin n) (Fin n) ℝ :=
        Matrix.of fun i j => d_R⁻¹ * wₗ i * w₀ j * rectBoxKernel E 1 aPlus b (x i) (y j)
      let M_minus : Matrix (Fin n) (Fin n) ℝ :=
        Matrix.of fun i j => d_R⁻¹ * wₗ i * w₀ j * rectBoxKernel E 1 aMinus b (x i) (y j)
      max (matrixSchattenSum q M_plus) (matrixSchattenSum q M_free) <
        matrixSchattenSum q M_minus := by
  have hk1 : 1 ≤ k := by omega
  have hE1 : E < Real.pi ^ 2 / (1 : ℝ) ^ 2 := by simpa using hE
  set n : ℕ := Nat.floor (q / 2) + 2
  have hn2 : 2 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  let i0 : Fin n := ⟨0, by omega⟩
  let j0 : Fin n := ⟨n - 1, by omega⟩
  obtain ⟨p, ⟨hp0, hp1⟩, hMp_frob, D, hD, hderiv⟩ := exists_badMatrix_small_frob hq hne
  set M := badMatrix n p
  -- Step 2: Geometric parameters α, γ, c, c₁, points x_i(R), y_j(R), boxes Q_±(R)
  set α : ℝ := Real.sqrt (Real.pi ^ 2 - E)
  have hα : 0 < α := Real.sqrt_pos.mpr (by linarith)
  set γ : ℝ := ((k : ℝ) - 1) / 2
  obtain ⟨c_tail, hctail_pos, htail⟩ := freeKernel_tail_asymptotic hk1 hE
  have hlogp_neg : Real.log p < 0 := Real.log_neg hp0 hp1
  have hc1_arg_pos : 0 < -4 * Real.log p / α := div_pos (by linarith) hα
  set c₁ : ℝ := Real.sqrt (-4 * Real.log p / α)
  have hc₁_sq : c₁ ^ 2 = -4 * Real.log p / α := Real.sq_sqrt hc1_arg_pos.le
  have hc₁_pos : 0 < c₁ := Real.sqrt_pos.mpr hc1_arg_pos
  have hexp_c1 : Real.exp (-α * c₁ ^ 2 / 4) = p := by
    have harg : -α * c₁ ^ 2 / 4 = Real.log p := by rw [hc₁_sq]; field_simp [hα.ne']
    rw [harg, Real.exp_log hp0]
  let e₁ : Euc k := EuclideanSpace.single ⟨0, by omega⟩ 1
  let e₂ : Euc k := EuclideanSpace.single ⟨1, by omega⟩ 1
  let u : Fin n → ℝ := fun i => if i.1 = 0 then 0 else 1
  let v : Fin n → ℝ := fun j => if j.1 + 1 = n then 0 else 1
  let xPt (R : ℝ) (i : Fin n) : Euc k :=
    (c₁ * ((i.1 : ℝ) + 1 - 1 / 4) * Real.sqrt R) • e₁ + (R - R ^ (3 / 4 : ℝ) * u i) • e₂
  let yPt (R : ℝ) (j : Fin n) : Euc k :=
    (c₁ * ((j.1 : ℝ) + 1) * Real.sqrt R) • e₁ + (R ^ (3 / 4 : ℝ) * v j) • e₂
  let yRefl (R : ℝ) (j : Fin n) : Euc k :=
    (-2 * R - c₁ * ((j.1 : ℝ) + 1) * Real.sqrt R) • e₁ + (R ^ (3 / 4 : ℝ) * v j) • e₂
  let wₗ (R : ℝ) (i : Fin n) : ℝ := Real.exp (-α * R ^ (3 / 4 : ℝ) * u i)
  let w₀ (R : ℝ) (j : Fin n) : ℝ := Real.exp (-α * R ^ (3 / 4 : ℝ) * v j)
  let dR (R : ℝ) : ℝ := c_tail * R ^ (-γ) * Real.exp (-α * R) * Real.exp (-α * c₁ ^ 2 / 32)
  let aPlusR (R : ℝ) : Fin k → ℝ := fun _ => -10 * R
  let bBoxR (R : ℝ) : Fin k → ℝ := fun _ => 10 * R
  let aMinusR (R : ℝ) : Fin k → ℝ := fun r => if r.1 = 0 then -R else -10 * R
  let M_free (R : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j => (dR R)⁻¹ * wₗ R i * w₀ R j * freeKernel k E 1 (xPt R i - yPt R j)
  let M_plus (R : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j => (dR R)⁻¹ * wₗ R i * w₀ R j * rectBoxKernel E 1 (aPlusR R) (bBoxR R) (xPt R i) (yPt R j)
  let M_minus (R : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j => (dR R)⁻¹ * wₗ R i * w₀ R j * rectBoxKernel E 1 (aMinusR R) (bBoxR R) (xPt R i) (yPt R j)
  let tau (R : ℝ) : ℝ := (dR R)⁻¹ * freeKernel k E 1 (xPt R i0 - yRefl R j0)
  have h34_over_R : Tendsto (fun R : ℝ => R ^ (3 / 4 : ℝ) / R) atTop (𝓝 0) := by
    have h1 : Tendsto (fun R : ℝ => R ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) := tendsto_rpow_neg_atTop (by norm_num)
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    rw [show R ^ (3 / 4 : ℝ) / R = R ^ (3 / 4 : ℝ) * R ^ (-1 : ℝ) by rw [Real.rpow_neg_one, div_eq_mul_inv],
      ← Real.rpow_add hR]; congr 1; norm_num
  have h12_over_34 : Tendsto (fun R : ℝ => Real.sqrt R / R ^ (3 / 4 : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun R : ℝ => R ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) := tendsto_rpow_neg_atTop (by norm_num)
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hR]; congr 1; norm_num
  have h12_over_R : Tendsto (fun R : ℝ => Real.sqrt R / R) atTop (𝓝 0) := by
    have h1 : Tendsto (fun R : ℝ => R ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := tendsto_rpow_neg_atTop (by norm_num)
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    rw [Real.sqrt_eq_rpow,
      show R ^ (1 / 2 : ℝ) / R = R ^ (1 / 2 : ℝ) * R ^ (-1 : ℝ) by rw [Real.rpow_neg_one, div_eq_mul_inv],
      ← Real.rpow_add hR]; congr 1; norm_num
  -- Step 3: M_free R i j → M i j as R → ∞
  have hfree_lim : ∀ i j : Fin n, Tendsto (fun R => M_free R i j) atTop (𝓝 (M i j)) := by
    intro i j
    set δij : ℝ := (1 / 2) * c₁ ^ 2 * (((i.1 : ℝ) - (j.1 : ℝ) - 1 / 4) ^ 2)
    have hdist : Tendsto (fun R : ℝ => ‖xPt R i - yPt R j‖ - (R - R ^ (3 / 4 : ℝ) * (u i + v j) + δij))
        atTop (𝓝 0) := (wall_distance_expansions hk hn1 hc₁_pos i j).1
    have hratio_R : Tendsto (fun R : ℝ => ‖xPt R i - yPt R j‖ / R) atTop (𝓝 1) := by
      have hsub : Tendsto (fun R : ℝ => (‖xPt R i - yPt R j‖ - (R - R ^ (3 / 4 : ℝ) * (u i + v j) + δij)) / R)
          atTop (𝓝 0) := by
        have h0 := hdist.mul tendsto_inv_atTop_zero
        rw [mul_zero] at h0
        exact h0.congr fun R => (div_eq_mul_inv _ R).symm
      have h1 : Tendsto (fun R : ℝ => 1 - (R ^ (3 / 4 : ℝ) / R) * (u i + v j) + δij * R⁻¹) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds.sub (h34_over_R.mul_const (u i + v j))).add (tendsto_inv_atTop_zero.const_mul δij)
      have h2 := hsub.add h1
      rw [zero_add] at h2
      refine h2.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      field_simp [hR.ne']; ring
    have hnorm_atTop : Tendsto (fun R : ℝ => ‖xPt R i - yPt R j‖) atTop atTop := by
      have h1 : Tendsto (fun R : ℝ => (‖xPt R i - yPt R j‖ / R) * R) atTop atTop :=
        Filter.Tendsto.pos_mul_atTop one_pos hratio_R tendsto_id
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      exact div_mul_cancel₀ _ hR.ne'
    have htail_ij : Tendsto (fun R : ℝ =>
        freeKernel k E 1 (‖xPt R i - yPt R j‖ • EuclideanSpace.single ⟨0, by omega⟩ 1) /
          (c_tail * ‖xPt R i - yPt R j‖ ^ (-γ) * Real.exp (-α * ‖xPt R i - yPt R j‖)))
        atTop (𝓝 1) := htail.comp hnorm_atTop
    have hrpow_ratio : Tendsto (fun R : ℝ => (‖xPt R i - yPt R j‖ / R) ^ (-γ)) atTop (𝓝 1) := by
      simpa using (hratio_R.rpow_const (p := -γ) (Or.inl one_ne_zero))
    have hexp_diff : Tendsto (fun R : ℝ =>
        Real.exp (-α * (‖xPt R i - yPt R j‖ - (R - R ^ (3 / 4 : ℝ) * (u i + v j) + δij)))) atTop (𝓝 1) := by
      have h0 : Tendsto (fun R : ℝ => -α * (‖xPt R i - yPt R j‖ - (R - R ^ (3 / 4 : ℝ) * (u i + v j) + δij)))
          atTop (𝓝 0) := by simpa using hdist.const_mul (-α)
      simpa [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp h0
    have hM_eq : Real.exp (-α * δij) / Real.exp (-α * c₁ ^ 2 / 32) = M i j := by
      have hexp_alg : -α * δij - (-α * c₁ ^ 2 / 32) =
          (-α * c₁ ^ 2 / 4) * ((2 * ((i : ℤ) - (j : ℤ)) ^ 2 - ((i : ℤ) - (j : ℤ)) : ℤ) : ℝ) := by
        dsimp only [δij]; push_cast; ring
      rw [← Real.exp_sub, hexp_alg, Real.exp_mul, hexp_c1, Real.rpow_intCast]; rfl
    have hprod : Tendsto (fun R : ℝ =>
        (freeKernel k E 1 (‖xPt R i - yPt R j‖ • EuclideanSpace.single ⟨0, by omega⟩ 1) /
          (c_tail * ‖xPt R i - yPt R j‖ ^ (-γ) * Real.exp (-α * ‖xPt R i - yPt R j‖))) *
        ((‖xPt R i - yPt R j‖ / R) ^ (-γ)) *
        Real.exp (-α * (‖xPt R i - yPt R j‖ - (R - R ^ (3 / 4 : ℝ) * (u i + v j) + δij))) *
        (Real.exp (-α * δij) / Real.exp (-α * c₁ ^ 2 / 32))) atTop (𝓝 (M i j)) := by
      have h0 := ((htail_ij.mul hrpow_ratio).mul hexp_diff).mul_const (Real.exp (-α * δij) / Real.exp (-α * c₁ ^ 2 / 32))
      have hlim : 1 * 1 * 1 * (Real.exp (-α * δij) / Real.exp (-α * c₁ ^ 2 / 32)) = M i j := by
        rw [one_mul, one_mul, one_mul, hM_eq]
      rwa [hlim] at h0
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), hnorm_atTop.eventually_gt_atTop (0 : ℝ)] with R hR hnorm_pos
    simp only [M_free, Matrix.of_apply, dR, wₗ, w₀]
    rw [freeKernel_eq_norm_e1 hk1 E 1 (xPt R i - yPt R j), Real.div_rpow hnorm_pos.le hR.le]
    set nr := ‖xPt R i - yPt R j‖
    have hc_ne : c_tail ≠ 0 := hctail_pos.ne'
    have hr1 : R ^ (-γ) ≠ 0 := (Real.rpow_pos_of_pos hR (-γ)).ne'
    have hr2 : nr ^ (-γ) ≠ 0 := (Real.rpow_pos_of_pos hnorm_pos (-γ)).ne'
    have he1 : Real.exp (-α * R) ≠ 0 := (Real.exp_pos _).ne'
    have he2 : Real.exp (-α * nr) ≠ 0 := (Real.exp_pos _).ne'
    have he3 : Real.exp (-α * c₁ ^ 2 / 32) ≠ 0 := (Real.exp_pos _).ne'
    have hcancel :
        Real.exp (-α * (nr - (R - R ^ (3 / 4 : ℝ) * (u i + v j) + δij))) * Real.exp (-α * δij) =
        Real.exp (-α * R ^ (3 / 4 : ℝ) * u i) * Real.exp (-α * R ^ (3 / 4 : ℝ) * v j) *
          Real.exp (-α * nr) * (Real.exp (-α * R))⁻¹ := by
      rw [← Real.exp_neg, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    have hstep1 :
        (freeKernel k E 1 (nr • EuclideanSpace.single ⟨0, by omega⟩ 1) /
          (c_tail * nr ^ (-γ) * Real.exp (-α * nr))) *
        (nr ^ (-γ) / R ^ (-γ)) *
        Real.exp (-α * (nr - (R - R ^ (3 / 4 : ℝ) * (u i + v j) + δij))) *
        (Real.exp (-α * δij) / Real.exp (-α * c₁ ^ 2 / 32)) =
        freeKernel k E 1 (nr • EuclideanSpace.single ⟨0, by omega⟩ 1) *
        (Real.exp (-α * (nr - (R - R ^ (3 / 4 : ℝ) * (u i + v j) + δij))) * Real.exp (-α * δij)) *
        (c_tail * R ^ (-γ) * Real.exp (-α * nr) * Real.exp (-α * c₁ ^ 2 / 32))⁻¹ := by
      field_simp [hc_ne, hr1, hr2, he1, he2, he3]
    rw [hstep1, hcancel]
    field_simp [hc_ne, hr1, he1, he2, he3]
  -- Step 4: Bounds on tau R and reflected ratios
  have hu0 : u i0 = 0 := by simp [u, i0]
  have hv0 : v j0 = 0 := by simp [v, j0]; omega
  obtain ⟨C_r0, hCr0_pos, hCr0⟩ := (wall_distance_expansions hk hn1 hc₁_pos i0 j0).2
  have hCr0' : ∀ᶠ R : ℝ in atTop, |‖xPt R i0 - yRefl R j0‖ - Real.sqrt 5 * R| ≤ C_r0 * Real.sqrt R := by
    filter_upwards [hCr0] with R hR
    have hR' : |‖xPt R i0 - yRefl R j0‖ - (Real.sqrt 5 * R - R ^ (3 / 4 : ℝ) / Real.sqrt 5 * (u i0 + v j0))| ≤
        C_r0 * Real.sqrt R := hR
    rw [hu0, hv0] at hR'
    simpa using hR'
  have hnorm_refl0_atTop : Tendsto (fun R => ‖xPt R i0 - yRefl R j0‖) atTop atTop := by
    have h1 : Tendsto (fun R : ℝ => Real.sqrt 5 * R - C_r0 * Real.sqrt R) atTop atTop := by
      have hmul : Tendsto (fun R : ℝ => (Real.sqrt 5 - C_r0 * (Real.sqrt R / R)) * R) atTop atTop :=
        Filter.Tendsto.pos_mul_atTop (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5))
          (by simpa using tendsto_const_nhds.sub (h12_over_R.const_mul C_r0)) tendsto_id
      refine hmul.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      field_simp [hR.ne']
    refine tendsto_atTop_mono' atTop ?_ h1
    filter_upwards [hCr0'] with R hR
    linarith [(abs_le.mp hR).1]
  have htau_asymp : ∀ᶠ R : ℝ in atTop,
      (1 / 2 : ℝ) * (Real.sqrt 5 + 1) ^ (-γ) * Real.exp (α * c₁ ^ 2 / 32) *
          Real.exp (-α * (Real.sqrt 5 - 1) * R - α * C_r0 * Real.sqrt R) ≤ tau R ∧
      tau R ≤ 2 * (1 : ℝ) ^ (-γ) * Real.exp (α * c₁ ^ 2 / 32) *
          Real.exp (-α * (Real.sqrt 5 - 1) * R + α * C_r0 * Real.sqrt R) := by
    have htail0 := (Metric.tendsto_atTop.mp (htail.comp hnorm_refl0_atTop)) (1 / 2) (by norm_num)
    obtain ⟨R₁, hR₁⟩ := htail0
    have hC12_zero : Tendsto (fun R : ℝ => C_r0 * (Real.sqrt R / R)) atTop (𝓝 0) := by
      simpa using h12_over_R.const_mul C_r0
    have hmin_pos : (0 : ℝ) < min 1 (Real.sqrt 5 - 1) := by
      refine lt_min one_pos ?_
      have : (1 : ℝ) < Real.sqrt 5 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
      linarith
    filter_upwards [eventually_ge_atTop (max R₁ 1), hCr0',
      hC12_zero.eventually (Iio_mem_nhds hmin_pos)] with R hR1 hRdist hsmall
    set r0 : ℝ := ‖xPt R i0 - yRefl R j0‖
    have hR_ge1 : 1 ≤ R := (le_max_right R₁ 1).trans hR1
    have hR_pos : 0 < R := lt_of_lt_of_le one_pos hR_ge1
    have hCr_lt1 : C_r0 * Real.sqrt R < R := by
      have h1 : C_r0 * (Real.sqrt R / R) < 1 := lt_of_lt_of_le hsmall (min_le_left _ _)
      have h2 : C_r0 * Real.sqrt R / R < 1 := by simpa [mul_div_assoc] using h1
      exact (div_lt_one hR_pos).mp h2
    have hCr_lt5 : C_r0 * Real.sqrt R < (Real.sqrt 5 - 1) * R := by
      have h1 : C_r0 * (Real.sqrt R / R) < Real.sqrt 5 - 1 := lt_of_lt_of_le hsmall (min_le_right _ _)
      have h2 : C_r0 * Real.sqrt R / R < Real.sqrt 5 - 1 := by simpa [mul_div_assoc] using h1
      exact (div_lt_iff₀ hR_pos).mp h2
    have hnorm_lo : R ≤ r0 := by linarith [(abs_le.mp hRdist).1]
    have hnorm_hi : r0 ≤ (Real.sqrt 5 + 1) * R := by linarith [(abs_le.mp hRdist).2]
    have hnorm_pos : 0 < r0 := lt_of_lt_of_le hR_pos hnorm_lo
    have hqt : |freeKernel k E 1 (r0 • EuclideanSpace.single ⟨0, by omega⟩ 1) /
        (c_tail * r0 ^ (-γ) * Real.exp (-α * r0)) - 1| < 1 / 2 := by
      have h := hR₁ R ((le_max_left R₁ 1).trans hR1)
      rw [Real.dist_eq] at h
      exact h
    have hden_pos : 0 < c_tail * r0 ^ (-γ) * Real.exp (-α * r0) := by
      have := Real.rpow_pos_of_pos hnorm_pos (-γ); positivity
    have hK_lo : (1 / 2) * (c_tail * r0 ^ (-γ) * Real.exp (-α * r0)) ≤
        freeKernel k E 1 (xPt R i0 - yRefl R j0) := by
      rw [freeKernel_eq_norm_e1 hk1 E 1]
      exact (le_div_iff₀ hden_pos).mp (by linarith [(abs_lt.mp hqt).1])
    have hK_hi : freeKernel k E 1 (xPt R i0 - yRefl R j0) ≤
        2 * (c_tail * r0 ^ (-γ) * Real.exp (-α * r0)) := by
      rw [freeKernel_eq_norm_e1 hk1 E 1]
      exact (div_le_iff₀ hden_pos).mp (by linarith [(abs_lt.mp hqt).2])
    have hdR_pos : 0 < dR R := by
      dsimp only [dR]; have := Real.rpow_pos_of_pos hR_pos (-γ); positivity
    have hγ_nn : 0 ≤ γ := by
      have hk1' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      dsimp only [γ]; linarith
    have hratio_lo : (Real.sqrt 5 + 1) ^ (-γ) ≤ (r0 / R) ^ (-γ) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg (div_nonneg hnorm_pos.le hR_pos.le)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (div_pos hnorm_pos hR_pos) γ)
        (Real.rpow_le_rpow (div_nonneg hnorm_pos.le hR_pos.le) ((div_le_iff₀ hR_pos).mpr hnorm_hi) hγ_nn)
    have hratio_hi : (r0 / R) ^ (-γ) ≤ (1 : ℝ) ^ (-γ) := by
      rw [Real.rpow_neg (div_nonneg hnorm_pos.le hR_pos.le), Real.rpow_neg zero_le_one]
      exact inv_anti₀ (Real.rpow_pos_of_pos zero_lt_one γ)
        (Real.rpow_le_rpow zero_le_one ((one_le_div hR_pos).mpr hnorm_lo) hγ_nn)
    have hsimp_tau :
        (dR R)⁻¹ * (c_tail * r0 ^ (-γ) * Real.exp (-α * r0)) =
        (r0 / R) ^ (-γ) * Real.exp (α * c₁ ^ 2 / 32) * Real.exp (-α * (r0 - R)) := by
      dsimp only [dR]
      rw [Real.div_rpow hnorm_pos.le hR_pos.le]
      have hc_ne : c_tail ≠ 0 := hctail_pos.ne'
      have hr1 : R ^ (-γ) ≠ 0 := (Real.rpow_pos_of_pos hR_pos (-γ)).ne'
      have he1 : Real.exp (-α * R) ≠ 0 := (Real.exp_pos _).ne'
      have he3 : Real.exp (-α * c₁ ^ 2 / 32) ≠ 0 := (Real.exp_pos _).ne'
      have hexp_all : Real.exp (-α * r0) =
          Real.exp (-α * R) * Real.exp (-α * c₁ ^ 2 / 32) *
            Real.exp (α * c₁ ^ 2 / 32) * Real.exp (-α * (r0 - R)) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [hexp_all]; field_simp [hc_ne, hr1, he1, he3]
    have hpref_nn1 : 0 ≤ (1 / 2 : ℝ) * ((r0 / R) ^ (-γ) * Real.exp (α * c₁ ^ 2 / 32)) :=
      mul_nonneg (by norm_num) (mul_nonneg (Real.rpow_nonneg (div_nonneg hnorm_pos.le hR_pos.le) _) (Real.exp_pos _).le)
    have hpref_nn2 : 0 ≤ (2 : ℝ) * (1 : ℝ) ^ (-γ) * Real.exp (α * c₁ ^ 2 / 32) :=
      mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg zero_le_one _)) (Real.exp_pos _).le
    constructor
    · have h1 : (1 / 2) * ((r0 / R) ^ (-γ) * Real.exp (α * c₁ ^ 2 / 32) * Real.exp (-α * (r0 - R))) ≤ tau R := by
        have hm := mul_le_mul_of_nonneg_left hK_lo (inv_nonneg.mpr hdR_pos.le)
        have h2 : (dR R)⁻¹ * (1 / 2 * (c_tail * r0 ^ (-γ) * Real.exp (-α * r0))) =
            (1 / 2) * ((r0 / R) ^ (-γ) * Real.exp (α * c₁ ^ 2 / 32) * Real.exp (-α * (r0 - R))) := by
          rw [← hsimp_tau]; ring
        rwa [h2] at hm
      have hexp_le : Real.exp (-α * (Real.sqrt 5 - 1) * R - α * C_r0 * Real.sqrt R) ≤
          Real.exp (-α * (r0 - R)) := by
        refine Real.exp_le_exp.mpr ?_
        have h1 : r0 - R ≤ (Real.sqrt 5 - 1) * R + C_r0 * Real.sqrt R := by linarith [(abs_le.mp hRdist).2]
        have h2 := mul_le_mul_of_nonneg_left h1 hα.le
        linarith
      have hpref : (1 / 2) * (Real.sqrt 5 + 1) ^ (-γ) * Real.exp (α * c₁ ^ 2 / 32) ≤
          (1 / 2) * ((r0 / R) ^ (-γ) * Real.exp (α * c₁ ^ 2 / 32)) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hratio_lo (Real.exp_pos _).le) (by norm_num)
      have hmul := mul_le_mul hpref hexp_le (Real.exp_pos _).le hpref_nn1
      linarith
    · have h1 : tau R ≤ 2 * ((r0 / R) ^ (-γ) * Real.exp (α * c₁ ^ 2 / 32) * Real.exp (-α * (r0 - R))) := by
        have hm := mul_le_mul_of_nonneg_left hK_hi (inv_nonneg.mpr hdR_pos.le)
        have h2 : (dR R)⁻¹ * (2 * (c_tail * r0 ^ (-γ) * Real.exp (-α * r0))) =
            2 * ((r0 / R) ^ (-γ) * Real.exp (α * c₁ ^ 2 / 32) * Real.exp (-α * (r0 - R))) := by
          rw [← hsimp_tau]; ring
        rwa [h2] at hm
      have hexp_le : Real.exp (-α * (r0 - R)) ≤
          Real.exp (-α * (Real.sqrt 5 - 1) * R + α * C_r0 * Real.sqrt R) := by
        refine Real.exp_le_exp.mpr ?_
        have h1 : (Real.sqrt 5 - 1) * R - C_r0 * Real.sqrt R ≤ r0 - R := by linarith [(abs_le.mp hRdist).1]
        have h2 := mul_le_mul_of_nonneg_left h1 hα.le
        linarith
      have hpref : 2 * ((r0 / R) ^ (-γ) * Real.exp (α * c₁ ^ 2 / 32)) ≤
          2 * (1 : ℝ) ^ (-γ) * Real.exp (α * c₁ ^ 2 / 32) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hratio_hi (Real.exp_pos _).le) (by norm_num)
      have hmul := mul_le_mul hpref hexp_le (Real.exp_pos _).le hpref_nn2
      linarith
  have htau_pos : ∀ᶠ R in atTop, 0 < tau R := by
    filter_upwards [htau_asymp] with R hR
    have hpos : 0 < (1 / 2 : ℝ) * (Real.sqrt 5 + 1) ^ (-γ) * Real.exp (α * c₁ ^ 2 / 32) *
        Real.exp (-α * (Real.sqrt 5 - 1) * R - α * C_r0 * Real.sqrt R) := by
      have := Real.rpow_pos_of_pos (show 0 < Real.sqrt 5 + 1 by positivity) (-γ); positivity
    exact lt_of_lt_of_le hpos hR.1
  have htau_zero : Tendsto tau atTop (𝓝 0) := by
    have hsqrt5_gt1 : 1 < Real.sqrt 5 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    have hupper_lim : Tendsto (fun R : ℝ =>
        2 * (1 : ℝ) ^ (-γ) * Real.exp (α * c₁ ^ 2 / 32) *
          Real.exp (-α * (Real.sqrt 5 - 1) * R + α * C_r0 * Real.sqrt R)) atTop (𝓝 0) := by
      have hexp_lim : Tendsto (fun R : ℝ => -α * (Real.sqrt 5 - 1) * R + α * C_r0 * Real.sqrt R)
          atTop atBot := by
        have hneg_lead : -α * (Real.sqrt 5 - 1) < 0 := by nlinarith [hα, hsqrt5_gt1]
        have h1 : Tendsto (fun R : ℝ => (-α * (Real.sqrt 5 - 1) + α * C_r0 * (Real.sqrt R / R)) * R)
            atTop atBot :=
          Filter.Tendsto.neg_mul_atTop hneg_lead
            (by simpa using tendsto_const_nhds.add (h12_over_R.const_mul (α * C_r0))) tendsto_id
        refine h1.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
        field_simp [hR.ne']
      simpa using (Real.tendsto_exp_atBot.comp hexp_lim).const_mul _
    refine squeeze_zero' ?_ ?_ hupper_lim
    · filter_upwards [htau_pos] with R hR; exact hR.le
    · filter_upwards [htau_asymp] with R hR; exact hR.2
  -- Step 5: Reflected off-(i0, j0) ratios → 0
  have hrefl_ratio : ∀ i j : Fin n, (i, j) ≠ (i0, j0) →
      Tendsto (fun R => ((dR R)⁻¹ * wₗ R i * w₀ R j * freeKernel k E 1 (xPt R i - yRefl R j)) / tau R)
        atTop (𝓝 0) := by
    intro i j hne_ij
    have huv_ge1 : 1 ≤ u i + v j := by
      have hne_or : i.1 ≠ 0 ∨ j.1 + 1 ≠ n := by
        by_contra h; push Not at h
        apply hne_ij; exact Prod.ext (Fin.ext h.1) (Fin.ext (by dsimp [j0]; omega))
      dsimp only [u, v]
      rcases hne_or with hi | hj
      · simp [hi]; split_ifs <;> norm_num
      · simp [hj]; split_ifs <;> norm_num
    obtain ⟨C_ij, hCij_pos, hCij⟩ := (wall_distance_expansions hk hn1 hc₁_pos i j).2
    have hnorm_ij_atTop : Tendsto (fun R => ‖xPt R i - yRefl R j‖) atTop atTop := by
      have h1 : Tendsto (fun R : ℝ => (Real.sqrt 5 - ((u i + v j) / Real.sqrt 5) * (R ^ (3 / 4 : ℝ) / R) -
          C_ij * (Real.sqrt R / R)) * R) atTop atTop :=
        Filter.Tendsto.pos_mul_atTop (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5))
          (by simpa using (tendsto_const_nhds.sub (h34_over_R.const_mul _)).sub (h12_over_R.const_mul C_ij))
          tendsto_id
      refine tendsto_atTop_mono' atTop ?_ h1
      filter_upwards [hCij, eventually_gt_atTop (0 : ℝ)] with R hR hRpos
      have hrew : (Real.sqrt 5 - (u i + v j) / Real.sqrt 5 * (R ^ (3 / 4 : ℝ) / R) - C_ij * (Real.sqrt R / R)) * R =
          Real.sqrt 5 * R - R ^ (3 / 4 : ℝ) / Real.sqrt 5 * (u i + v j) - C_ij * Real.sqrt R := by
        field_simp [hRpos.ne']
      have hR' : |‖xPt R i - yRefl R j‖ - (Real.sqrt 5 * R - R ^ (3 / 4 : ℝ) / Real.sqrt 5 * (u i + v j))| ≤
          C_ij * Real.sqrt R := hR
      linarith [(abs_le.mp hR').1]
    have htail_ij := (Metric.tendsto_atTop.mp (htail.comp hnorm_ij_atTop)) (1 / 2) (by norm_num)
    obtain ⟨R₁, hR₁⟩ := htail_ij
    have htail_0 := (Metric.tendsto_atTop.mp (htail.comp hnorm_refl0_atTop)) (1 / 2) (by norm_num)
    obtain ⟨R₂, hR₂⟩ := htail_0
    set c_rate : ℝ := α * (1 - 1 / Real.sqrt 5)
    have hcrate_pos : 0 < c_rate := by
      have hgt1 : 1 < Real.sqrt 5 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
      have hlt1 : 1 / Real.sqrt 5 < 1 := (div_lt_one (by positivity)).mpr hgt1
      dsimp only [c_rate]; nlinarith [hα]
    have hdom_lim : Tendsto (fun R : ℝ =>
        4 * (Real.sqrt 5 + 1) ^ γ *
          Real.exp (-c_rate * R ^ (3 / 4 : ℝ) + α * (C_ij + C_r0) * Real.sqrt R)) atTop (𝓝 0) := by
      have hexp_bot : Tendsto (fun R : ℝ => -c_rate * R ^ (3 / 4 : ℝ) + α * (C_ij + C_r0) * Real.sqrt R)
          atTop atBot := by
        have h34_atTop : Tendsto (fun R : ℝ => R ^ (3 / 4 : ℝ)) atTop atTop :=
          tendsto_rpow_atTop (by norm_num)
        have h1 : Tendsto (fun R : ℝ => (-c_rate + α * (C_ij + C_r0) * (Real.sqrt R / R ^ (3 / 4 : ℝ))) * R ^ (3 / 4 : ℝ))
            atTop atBot :=
          Filter.Tendsto.neg_mul_atTop (neg_lt_zero.mpr hcrate_pos)
            (by simpa using tendsto_const_nhds.add (h12_over_34.const_mul (α * (C_ij + C_r0)))) h34_atTop
        refine h1.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
        have hpos34 : (0 : ℝ) < R ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hR _
        field_simp [hpos34.ne']
      simpa using (Real.tendsto_exp_atBot.comp hexp_bot).const_mul _
    refine squeeze_zero' ?_ ?_ hdom_lim
    · filter_upwards [htau_pos, eventually_gt_atTop (0 : ℝ)] with R htau hR
      have hdR_pos : 0 < dR R := by
        dsimp only [dR]; have := Real.rpow_pos_of_pos hR (-γ); positivity
      exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr hdR_pos.le)
        (Real.exp_pos _).le) (Real.exp_pos _).le) (freeKernel_nonneg hk1 one_pos hE1 _)) htau.le
    · have hcomb_zero : Tendsto (fun R : ℝ =>
          ((u i + v j) / Real.sqrt 5) * (R ^ (3 / 4 : ℝ) / R) + max C_ij C_r0 * (Real.sqrt R / R))
          atTop (𝓝 0) := by
        simpa using (h34_over_R.const_mul ((u i + v j) / Real.sqrt 5)).add (h12_over_R.const_mul (max C_ij C_r0))
      have hmin_pos : (0 : ℝ) < min 1 (Real.sqrt 5 - 1) := by
        refine lt_min one_pos ?_
        have : (1 : ℝ) < Real.sqrt 5 := by
          rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
        linarith
      filter_upwards [eventually_ge_atTop (max (max R₁ R₂) 1), hCij, hCr0', htau_pos,
        hcomb_zero.eventually (Iio_mem_nhds hmin_pos)] with R hR12 hRij hRr0 htau hsm
      set r_ij : ℝ := ‖xPt R i - yRefl R j‖
      set r_0 : ℝ := ‖xPt R i0 - yRefl R j0‖
      have hR_pos : 0 < R := lt_of_lt_of_le one_pos ((le_max_right _ 1).trans hR12)
      have hsm1 : ((u i + v j) / Real.sqrt 5) * (R ^ (3 / 4 : ℝ) / R) + max C_ij C_r0 * (Real.sqrt R / R) <
          Real.sqrt 5 - 1 := lt_of_lt_of_le hsm (min_le_right _ _)
      have hsm2 : ((u i + v j) / Real.sqrt 5) * (R ^ (3 / 4 : ℝ) / R) + max C_ij C_r0 * (Real.sqrt R / R) < 1 :=
        lt_of_lt_of_le hsm (min_le_left _ _)
      have hCij_sm : (R ^ (3 / 4 : ℝ) / Real.sqrt 5) * (u i + v j) + C_ij * Real.sqrt R < (Real.sqrt 5 - 1) * R := by
        have h1 : C_ij * (Real.sqrt R / R) ≤ max C_ij C_r0 * (Real.sqrt R / R) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        have hmul := mul_lt_mul_of_pos_right (show ((u i + v j) / Real.sqrt 5) * (R ^ (3 / 4 : ℝ) / R) +
            C_ij * (Real.sqrt R / R) < Real.sqrt 5 - 1 by linarith) hR_pos
        have hrew : (((u i + v j) / Real.sqrt 5) * (R ^ (3 / 4 : ℝ) / R) + C_ij * (Real.sqrt R / R)) * R =
            (R ^ (3 / 4 : ℝ) / Real.sqrt 5) * (u i + v j) + C_ij * Real.sqrt R := by
          field_simp [hR_pos.ne']
        linarith
      have hCr0_sm : C_r0 * Real.sqrt R < R := by
        have h1 : C_r0 * (Real.sqrt R / R) < 1 := by
          have hnn : 0 ≤ ((u i + v j) / Real.sqrt 5) * (R ^ (3 / 4 : ℝ) / R) := by positivity
          have hle : C_r0 * (Real.sqrt R / R) ≤ max C_ij C_r0 * (Real.sqrt R / R) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
          linarith
        have := mul_lt_mul_of_pos_right h1 hR_pos
        rwa [one_mul, mul_assoc, div_mul_cancel₀ _ hR_pos.ne'] at this
      have hRij' : |r_ij - (Real.sqrt 5 * R - R ^ (3 / 4 : ℝ) / Real.sqrt 5 * (u i + v j))| ≤
          C_ij * Real.sqrt R := hRij
      have hnorm_ij_lo : R ≤ r_ij := by linarith [(abs_le.mp hRij').1]
      have hnorm_0_hi : r_0 ≤ (Real.sqrt 5 + 1) * R := by linarith [(abs_le.mp hRr0).2]
      have hnorm_0_lo : R ≤ r_0 := by
        have h1 : C_r0 * Real.sqrt R < (Real.sqrt 5 - 1) * R := by
          have hnn : 0 ≤ ((u i + v j) / Real.sqrt 5) * (R ^ (3 / 4 : ℝ) / R) := by positivity
          have hle : C_r0 * (Real.sqrt R / R) ≤ max C_ij C_r0 * (Real.sqrt R / R) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
          have hlt := mul_lt_mul_of_pos_right (show C_r0 * (Real.sqrt R / R) < Real.sqrt 5 - 1 by linarith) hR_pos
          rwa [mul_assoc, div_mul_cancel₀ _ hR_pos.ne'] at hlt
        linarith [(abs_le.mp hRr0).1]
      have hnorm_ij_pos : 0 < r_ij := lt_of_lt_of_le hR_pos hnorm_ij_lo
      have hnorm_0_pos : 0 < r_0 := lt_of_lt_of_le hR_pos hnorm_0_lo
      have hqt_ij : |freeKernel k E 1 (r_ij • EuclideanSpace.single ⟨0, by omega⟩ 1) /
          (c_tail * r_ij ^ (-γ) * Real.exp (-α * r_ij)) - 1| < 1 / 2 := by
        have h := hR₁ R ((le_max_left R₁ R₂).trans ((le_max_left _ 1).trans hR12))
        rw [Real.dist_eq] at h; exact h
      have hqt_0 : |freeKernel k E 1 (r_0 • EuclideanSpace.single ⟨0, by omega⟩ 1) /
          (c_tail * r_0 ^ (-γ) * Real.exp (-α * r_0)) - 1| < 1 / 2 := by
        have h := hR₂ R ((le_max_right R₁ R₂).trans ((le_max_left _ 1).trans hR12))
        rw [Real.dist_eq] at h; exact h
      have hden_ij : 0 < c_tail * r_ij ^ (-γ) * Real.exp (-α * r_ij) := by
        have := Real.rpow_pos_of_pos hnorm_ij_pos (-γ); positivity
      have hden_0 : 0 < c_tail * r_0 ^ (-γ) * Real.exp (-α * r_0) := by
        have := Real.rpow_pos_of_pos hnorm_0_pos (-γ); positivity
      have hK_ij : freeKernel k E 1 (xPt R i - yRefl R j) ≤
          2 * (c_tail * r_ij ^ (-γ) * Real.exp (-α * r_ij)) := by
        rw [freeKernel_eq_norm_e1 hk1 E 1]
        exact (div_le_iff₀ hden_ij).mp (by linarith [(abs_lt.mp hqt_ij).2])
      have hK_0 : (1 / 2) * (c_tail * r_0 ^ (-γ) * Real.exp (-α * r_0)) ≤
          freeKernel k E 1 (xPt R i0 - yRefl R j0) := by
        rw [freeKernel_eq_norm_e1 hk1 E 1]
        exact (le_div_iff₀ hden_0).mp (by linarith [(abs_lt.mp hqt_0).1])
      have hK0_pos : 0 < freeKernel k E 1 (xPt R i0 - yRefl R j0) :=
        lt_of_lt_of_le (mul_pos (by norm_num) hden_0) hK_0
      have hdR_pos : 0 < dR R := by
        dsimp only [dR]; have := Real.rpow_pos_of_pos hR_pos (-γ); positivity
      have hcancel_dR : ((dR R)⁻¹ * wₗ R i * w₀ R j * freeKernel k E 1 (xPt R i - yRefl R j)) / tau R =
          wₗ R i * w₀ R j * (freeKernel k E 1 (xPt R i - yRefl R j) / freeKernel k E 1 (xPt R i0 - yRefl R j0)) := by
        dsimp only [tau]; field_simp [hdR_pos.ne', hK0_pos.ne']
      rw [hcancel_dR]
      have hγ_nn : 0 ≤ γ := by
        have hk1' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        dsimp only [γ]; linarith
      have hrpow_le : r_ij ^ (-γ) / r_0 ^ (-γ) ≤ (Real.sqrt 5 + 1) ^ γ := by
        rw [Real.rpow_neg hnorm_ij_pos.le, Real.rpow_neg hnorm_0_pos.le, div_inv_eq_mul, inv_mul_eq_div,
          ← Real.div_rpow hnorm_0_pos.le hnorm_ij_pos.le]
        refine Real.rpow_le_rpow (div_nonneg hnorm_0_pos.le hnorm_ij_pos.le) ?_ hγ_nn
        rw [div_le_iff₀ hnorm_ij_pos]
        exact hnorm_0_hi.trans (mul_le_mul_of_nonneg_left hnorm_ij_lo (by positivity))
      have hexp_le : wₗ R i * w₀ R j * (Real.exp (-α * r_ij) / Real.exp (-α * r_0)) ≤
          Real.exp (-c_rate * R ^ (3 / 4 : ℝ) + α * (C_ij + C_r0) * Real.sqrt R) := by
        dsimp only [wₗ, w₀]
        rw [← Real.exp_add, ← Real.exp_sub, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hdiff_norm : -(r_ij - r_0) ≤
            (R ^ (3 / 4 : ℝ) / Real.sqrt 5) * (u i + v j) + (C_ij + C_r0) * Real.sqrt R := by
          linarith [(abs_le.mp hRij').1, (abs_le.mp hRr0).2]
        have h1 : -α * R ^ (3 / 4 : ℝ) * u i + -α * R ^ (3 / 4 : ℝ) * v j +
            (-α * r_ij - -α * r_0) =
            -α * R ^ (3 / 4 : ℝ) * (u i + v j) + α * (-(r_ij - r_0)) := by ring
        rw [h1]
        have h2 : -α * R ^ (3 / 4 : ℝ) * (u i + v j) + α * ((R ^ (3 / 4 : ℝ) / Real.sqrt 5) * (u i + v j)) =
            -c_rate * R ^ (3 / 4 : ℝ) * (u i + v j) := by
          dsimp only [c_rate]; ring
        have h3 : -c_rate * R ^ (3 / 4 : ℝ) * (u i + v j) ≤ -c_rate * R ^ (3 / 4 : ℝ) := by
          have hpos : 0 ≤ c_rate * R ^ (3 / 4 : ℝ) := mul_nonneg hcrate_pos.le (Real.rpow_nonneg hR_pos.le _)
          have := mul_le_mul_of_nonneg_left huv_ge1 hpos
          linarith
        have h4 := mul_le_mul_of_nonneg_left hdiff_norm hα.le
        linarith
      have hdiv_le : freeKernel k E 1 (xPt R i - yRefl R j) / freeKernel k E 1 (xPt R i0 - yRefl R j0) ≤
          4 * (r_ij ^ (-γ) / r_0 ^ (-γ)) * (Real.exp (-α * r_ij) / Real.exp (-α * r_0)) := by
        have h1 := div_le_div₀ (mul_nonneg (by norm_num) hden_ij.le) hK_ij (mul_pos (by norm_num) hden_0) hK_0
        have hrew : (2 * (c_tail * r_ij ^ (-γ) * Real.exp (-α * r_ij))) /
            ((1 / 2) * (c_tail * r_0 ^ (-γ) * Real.exp (-α * r_0))) =
            4 * (r_ij ^ (-γ) / r_0 ^ (-γ)) * (Real.exp (-α * r_ij) / Real.exp (-α * r_0)) := by
          have hc_ne : c_tail ≠ 0 := hctail_pos.ne'
          have hr0_ne : r_0 ^ (-γ) ≠ 0 := (Real.rpow_pos_of_pos hnorm_0_pos (-γ)).ne'
          have he0_ne : Real.exp (-α * r_0) ≠ 0 := (Real.exp_pos _).ne'
          field_simp [hc_ne, hr0_ne, he0_ne]
          ring
        rwa [hrew] at h1
      have hw_nn : 0 ≤ wₗ R i * w₀ R j := mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
      have hrr_nn : 0 ≤ wₗ R i * w₀ R j * (Real.exp (-α * r_ij) / Real.exp (-α * r_0)) :=
        mul_nonneg hw_nn (div_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      have h4_nn : 0 ≤ 4 * (Real.sqrt 5 + 1) ^ γ :=
        mul_nonneg (by norm_num) (Real.rpow_nonneg (by positivity) γ)
      have hstep_a := mul_le_mul_of_nonneg_left hdiv_le hw_nn
      have hstep_b := mul_le_mul (mul_le_mul_of_nonneg_left hrpow_le (by norm_num : (0 : ℝ) ≤ 4))
        hexp_le hrr_nn h4_nn
      have hreassoc : wₗ R i * w₀ R j * (4 * (r_ij ^ (-γ) / r_0 ^ (-γ)) * (Real.exp (-α * r_ij) / Real.exp (-α * r_0))) =
          4 * (r_ij ^ (-γ) / r_0 ^ (-γ)) * (wₗ R i * w₀ R j * (Real.exp (-α * r_ij) / Real.exp (-α * r_0))) := by ring
      exact hstep_a.trans (hreassoc ▸ hstep_b)
  -- Step 6: Tail of all remaining images in Q_+ and Q_- is O(exp(-4 α R)) = o(dR * tau)
  obtain ⟨C_K, hCK_pos, hCK⟩ := freeKernel_exp_decay_unit (k := k) hk1 hE
  have hpts_in_box : ∀ᶠ R : ℝ in atTop,
      0 < R ∧
      (∀ i : Fin n, xPt R i ∈ openBox (aMinusR R) (bBoxR R)) ∧
      (∀ j : Fin n, yPt R j ∈ openBox (aMinusR R) (bBoxR R)) ∧
      (∀ i : Fin n, ∀ r : Fin k, |xPt R i r| ≤ R) ∧
      (∀ j : Fin n, ∀ r : Fin k, |yPt R j r| ≤ R) := by
    have hc1_zero : Tendsto (fun R : ℝ => (c₁ * ((n : ℝ) + 1)) * (Real.sqrt R / R)) atTop (𝓝 0) := by
      simpa using h12_over_R.const_mul (c₁ * ((n : ℝ) + 1))
    filter_upwards [eventually_gt_atTop (1 : ℝ),
      hc1_zero.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      h34_over_R.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with R hR1 hsm1 hsm2
    have hR : 0 < R := by linarith
    have hc1_bd : c₁ * ((n : ℝ) + 1) * Real.sqrt R < R / 2 := by
      have := mul_lt_mul_of_pos_right hsm1 hR
      rw [mul_assoc, div_mul_cancel₀ _ hR.ne'] at this
      linarith
    have h34_bd : R ^ (3 / 4 : ℝ) < R / 2 := by
      have := mul_lt_mul_of_pos_right hsm2 hR
      rw [div_mul_cancel₀ _ hR.ne'] at this
      linarith
    have h34_pos : 0 < R ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hR _
    have hx_coord : ∀ i : Fin n, ∀ r : Fin k,
        xPt R i r = if r.1 = 0 then c₁ * ((i.1 : ℝ) + 1 - 1 / 4) * Real.sqrt R
          else if r.1 = 1 then R - R ^ (3 / 4 : ℝ) * u i else 0 := fun i r => by
      dsimp only [xPt, e₁, e₂]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
      by_cases h0 : r.1 = 0
      · have hr0 : r = ⟨0, by omega⟩ := Fin.ext h0
        have hr1 : r ≠ ⟨1, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this; omega
        simp [h0, hr0, hr1]
      · by_cases h1 : r.1 = 1
        · have hr0 : r ≠ ⟨0, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this; omega
          have hr1 : r = ⟨1, by omega⟩ := Fin.ext h1
          simp [h0, h1, hr0, hr1]
        · have hr0 : r ≠ ⟨0, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this; omega
          have hr1 : r ≠ ⟨1, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this; omega
          simp [h0, h1, hr0, hr1]
    have hy_coord : ∀ j : Fin n, ∀ r : Fin k,
        yPt R j r = if r.1 = 0 then c₁ * ((j.1 : ℝ) + 1) * Real.sqrt R
          else if r.1 = 1 then R ^ (3 / 4 : ℝ) * v j else 0 := fun j r => by
      dsimp only [yPt, e₁, e₂]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
      by_cases h0 : r.1 = 0
      · have hr0 : r = ⟨0, by omega⟩ := Fin.ext h0
        have hr1 : r ≠ ⟨1, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this; omega
        simp [h0, hr0, hr1]
      · by_cases h1 : r.1 = 1
        · have hr0 : r ≠ ⟨0, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this; omega
          have hr1 : r = ⟨1, by omega⟩ := Fin.ext h1
          simp [h0, h1, hr0, hr1]
        · have hr0 : r ≠ ⟨0, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this; omega
          have hr1 : r ≠ ⟨1, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this; omega
          simp [h0, h1, hr0, hr1]
    have hx_abs : ∀ i r, |xPt R i r| ≤ R := fun i r => by
      rw [hx_coord i r]
      split_ifs with h0 h1
      · have hi : (i.1 : ℝ) + 1 - 1 / 4 ≤ (n : ℝ) + 1 := by
          have : (i.1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast i.2.le
          linarith
        have hnn : 0 ≤ c₁ * ((i.1 : ℝ) + 1 - 1 / 4) * Real.sqrt R := by
          have : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg _
          have : 0 < (i.1 : ℝ) + 1 - 1 / 4 := by linarith
          positivity
        rw [abs_of_nonneg hnn]
        have : c₁ * ((i.1 : ℝ) + 1 - 1 / 4) * Real.sqrt R ≤ c₁ * ((n : ℝ) + 1) * Real.sqrt R := by
          nlinarith [hc₁_pos, Real.sqrt_nonneg R]
        linarith
      · have hu_le : 0 ≤ u i ∧ u i ≤ 1 := by dsimp [u]; split_ifs <;> norm_num
        rw [abs_of_nonneg (by nlinarith [h34_bd, h34_pos])]
        nlinarith [h34_pos]
      · simp [hR.le]
    have hy_abs : ∀ j r, |yPt R j r| ≤ R := fun j r => by
      rw [hy_coord j r]
      split_ifs with h0 h1
      · have hj : (j.1 : ℝ) + 1 ≤ (n : ℝ) + 1 := by
          have : (j.1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast j.2.le
          linarith
        have hnn : 0 ≤ c₁ * ((j.1 : ℝ) + 1) * Real.sqrt R := by positivity
        rw [abs_of_nonneg hnn]
        have : c₁ * ((j.1 : ℝ) + 1) * Real.sqrt R ≤ c₁ * ((n : ℝ) + 1) * Real.sqrt R := by
          nlinarith [hc₁_pos, Real.sqrt_nonneg R]
        linarith
      · have hv_le : 0 ≤ v j ∧ v j ≤ 1 := by dsimp [v]; split_ifs <;> norm_num
        rw [abs_of_nonneg (by nlinarith [h34_pos])]
        nlinarith [h34_bd]
      · simp [hR.le]
    refine ⟨hR, fun i r => ?_, fun j r => ?_, hx_abs, hy_abs⟩
    · rw [hx_coord i r]; dsimp only [aMinusR, bBoxR]
      split_ifs with h0 h1
      · have hpos : 0 < c₁ * ((i.1 : ℝ) + 1 - 1 / 4) * Real.sqrt R := by
          have : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg _
          have : 0 < (i.1 : ℝ) + 1 - 1 / 4 := by linarith
          positivity
        have hle : c₁ * ((i.1 : ℝ) + 1 - 1 / 4) * Real.sqrt R ≤ R := by
          have := hx_abs i r; rw [hx_coord i r, if_pos h0, abs_of_pos hpos] at this; exact this
        exact ⟨by linarith, by linarith⟩
      · have := hx_abs i r; rw [hx_coord i r, if_neg h0, if_pos h1] at this
        exact ⟨by linarith [(abs_le.mp this).1], by linarith [(abs_le.mp this).2]⟩
      · exact ⟨by linarith, by linarith⟩
    · rw [hy_coord j r]; dsimp only [aMinusR, bBoxR]
      split_ifs with h0 h1
      · have hpos : 0 < c₁ * ((j.1 : ℝ) + 1) * Real.sqrt R := by positivity
        have hle : c₁ * ((j.1 : ℝ) + 1) * Real.sqrt R ≤ R := by
          have := hy_abs j r; rw [hy_coord j r, if_pos h0, abs_of_pos hpos] at this; exact this
        exact ⟨by linarith, by linarith⟩
      · have := hy_abs j r; rw [hy_coord j r, if_neg h0, if_pos h1] at this
        exact ⟨by linarith [(abs_le.mp this).1], by linarith [(abs_le.mp this).2]⟩
      · exact ⟨by linarith, by linarith⟩
  -- Helper: (dR R)⁻¹ * exp(-4 α R) / tau R → 0 as R → ∞!
  have htail_over_tau : Tendsto (fun R : ℝ =>
      (dR R)⁻¹ * ((2 : ℝ) ^ k * 3 ^ k * C_K * Real.exp (-4 * α * R)) / tau R) atTop (𝓝 0) := by
    set A_c : ℝ := ((2 : ℝ) ^ k * 3 ^ k * C_K) / (c_tail * ((1 / 2) * (Real.sqrt 5 + 1) ^ (-γ)))
    have hAc_pos : 0 < A_c := by
      have := Real.rpow_pos_of_pos (show 0 < Real.sqrt 5 + 1 by positivity) (-γ); positivity
    have h4_sub : 0 < 4 - Real.sqrt 5 := by
      have : Real.sqrt 5 < 3 := by
        have h3 : (3 : ℝ) = Real.sqrt 9 := by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [h3]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
    have hdom_lim : Tendsto (fun R : ℝ =>
        A_c * R ^ γ * Real.exp (-α * (4 - Real.sqrt 5) * R + α * C_r0 * Real.sqrt R)) atTop (𝓝 0) := by
      set c_gap : ℝ := α * (4 - Real.sqrt 5)
      have hcgap_pos : 0 < c_gap := mul_pos hα h4_sub
      have hexp_lim : Tendsto (fun R : ℝ => -(c_gap / 2) * R + α * C_r0 * Real.sqrt R) atTop atBot := by
        have hneg : Tendsto (fun R : ℝ => -(c_gap / 2) + α * C_r0 * (Real.sqrt R / R)) atTop (𝓝 (-(c_gap / 2))) := by
          simpa using tendsto_const_nhds.add (h12_over_R.const_mul (α * C_r0))
        have h1 : Tendsto (fun R : ℝ => (-(c_gap / 2) + α * C_r0 * (Real.sqrt R / R)) * R) atTop atBot :=
          hneg.neg_mul_atTop (by linarith) tendsto_id
        refine h1.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR; field_simp [hR.ne']
      have hpow_lim : Tendsto (fun R : ℝ => R ^ γ * Real.exp (-(c_gap / 2) * R)) atTop (𝓝 0) := by
        have h1 := tendsto_pow_mul_exp_neg_atTop_nhds_zero (Nat.ceil γ)
        have h2 : Tendsto (fun R : ℝ => ((c_gap / 2) * R) ^ (Nat.ceil γ) * Real.exp (-((c_gap / 2) * R))) atTop (𝓝 0) :=
          h1.comp (tendsto_id.const_mul_atTop (by positivity))
        have h3 := h2.const_mul ((c_gap / 2) ^ (Nat.ceil γ))⁻¹
        rw [mul_zero] at h3
        refine squeeze_zero' ?_ ?_ h3
        · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
          exact mul_nonneg (Real.rpow_nonneg (by linarith) γ) (Real.exp_pos _).le
        · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
          have hle_ceil : R ^ γ ≤ R ^ (Nat.ceil γ) := by
            rw [← Real.rpow_natCast]
            exact Real.rpow_le_rpow_of_exponent_le hR (Nat.le_ceil γ)
          have hmul_eq : ((c_gap / 2) ^ (Nat.ceil γ))⁻¹ * (((c_gap / 2) * R) ^ (Nat.ceil γ) *
              Real.exp (-((c_gap / 2) * R))) = R ^ (Nat.ceil γ) * Real.exp (-(c_gap / 2) * R) := by
            rw [mul_pow, ← mul_assoc, inv_mul_cancel_left₀ (by positivity)]
            congr 2; ring
          rw [hmul_eq]
          exact mul_le_mul_of_nonneg_right hle_ceil (Real.exp_pos _).le
      have hprod : Tendsto (fun R : ℝ => A_c * (R ^ γ * Real.exp (-(c_gap / 2) * R)) *
          Real.exp (-(c_gap / 2) * R + α * C_r0 * Real.sqrt R)) atTop (𝓝 0) := by
        simpa using (hpow_lim.const_mul A_c).mul (Real.tendsto_exp_atBot.comp hexp_lim)
      refine hprod.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R _
      have hre : A_c * (R ^ γ * Real.exp (-(c_gap / 2) * R)) *
          Real.exp (-(c_gap / 2) * R + α * C_r0 * Real.sqrt R) =
          A_c * R ^ γ * (Real.exp (-(c_gap / 2) * R) *
            Real.exp (-(c_gap / 2) * R + α * C_r0 * Real.sqrt R)) := by ring
      rw [hre, ← Real.exp_add]
      congr 2; dsimp only [c_gap]; ring
    refine squeeze_zero' ?_ ?_ hdom_lim
    · filter_upwards [htau_pos, eventually_gt_atTop (0 : ℝ)] with R htau hR
      have hdR_pos : 0 < dR R := by
        dsimp only [dR]; have := Real.rpow_pos_of_pos hR (-γ); positivity
      exact div_nonneg (mul_nonneg (inv_nonneg.mpr hdR_pos.le) (by positivity)) htau.le
    · filter_upwards [htau_asymp, htau_pos, eventually_gt_atTop (0 : ℝ)] with R hta htau hR
      have htau_lo_pos : 0 < (1 / 2 : ℝ) * (Real.sqrt 5 + 1) ^ (-γ) * Real.exp (α * c₁ ^ 2 / 32) *
          Real.exp (-α * (Real.sqrt 5 - 1) * R - α * C_r0 * Real.sqrt R) := by
        have := Real.rpow_pos_of_pos (show 0 < Real.sqrt 5 + 1 by positivity) (-γ); positivity
      have hdR_pos : 0 < dR R := by
        dsimp only [dR]; have := Real.rpow_pos_of_pos hR (-γ); positivity
      have hnum_nn : 0 ≤ (dR R)⁻¹ * ((2 : ℝ) ^ k * 3 ^ k * C_K * Real.exp (-4 * α * R)) :=
        mul_nonneg (inv_nonneg.mpr hdR_pos.le) (by positivity)
      have h1 := div_le_div_of_nonneg_left hnum_nn htau_lo_pos hta.1
      refine h1.trans_eq ?_
      dsimp only [A_c, dR]
      rw [Real.rpow_neg hR.le]
      have hne1 : c_tail ≠ 0 := hctail_pos.ne'
      have hne2 : (Real.sqrt 5 + 1) ^ (-γ) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) (-γ)).ne'
      have hne3 : Real.exp (-α * R) ≠ 0 := (Real.exp_pos _).ne'
      have hne4 : Real.exp (-α * c₁ ^ 2 / 32) ≠ 0 := (Real.exp_pos _).ne'
      have hne5 : Real.exp (α * c₁ ^ 2 / 32) ≠ 0 := (Real.exp_pos _).ne'
      have hne6 : Real.exp (-α * (Real.sqrt 5 - 1) * R - α * C_r0 * Real.sqrt R) ≠ 0 := (Real.exp_pos _).ne'
      have hne7 : R ^ γ ≠ 0 := (Real.rpow_pos_of_pos hR γ).ne'
      field_simp [hne1, hne2, hne3, hne4, hne5, hne6, hne7]
      simp_rw [← Real.exp_add]; congr 1; ring
  -- Step 7: Verify hplus_err and hminus_err using rectBoxKernel_eq_image_tsum!
  have hrem_exp := wall_rem_image_bound hk hE hCK_pos hCK
  have hplus_err : ∀ i j : Fin n, Tendsto (fun R => (M_plus R i j - M_free R i j) / tau R) atTop (𝓝 0) := by
    intro i j
    refine squeeze_zero_norm' ?_ htail_over_tau
    filter_upwards [hpts_in_box, htau_pos, eventually_ge_atTop (max 1 ((k : ℝ) / (4 * α)))] with
      R ⟨hR, hx_in, _, hx_abs, hy_abs⟩ htau hRbig
    have hab_plus : ∀ r : Fin k, aPlusR R r < bBoxR R r := fun _ => by dsimp [aPlusR, bBoxR]; linarith
    have hx_plus : xPt R i ∈ openBox (aPlusR R) (bBoxR R) := fun r => by
      have h := hx_in i r; dsimp [aMinusR, aPlusR, bBoxR] at h ⊢
      split_ifs at h with h0 <;> exact ⟨by linarith [h.1], h.2⟩
    have himg := rectBoxKernel_eq_image_tsum hk1 hE hab_plus (xPt R i) (yPt R j) hx_plus
    have hdiff_eq : rectBoxKernel E 1 (aPlusR R) (bBoxR R) (xPt R i) (yPt R j) -
        freeKernel k E 1 (xPt R i - yPt R j) =
        ∑' m : Fin k → ℤ, ∑ σ : Fin k → Bool,
          if (m = 0 ∧ σ = fun _ => false) then 0
          else boxSign σ * freeKernel k E 1 (xPt R i - boxImage (aPlusR R) (bBoxR R) m σ (yPt R j)) := by
      rw [himg]
      have h0_term : boxSign (fun _ : Fin k => false) *
          freeKernel k E 1 (xPt R i - boxImage (aPlusR R) (bBoxR R) 0 (fun _ => false) (yPt R j)) =
          freeKernel k E 1 (xPt R i - yPt R j) := by
        have hs : boxSign (fun _ : Fin k => false) = 1 := by simp [boxSign]
        have hi : boxImage (aPlusR R) (bBoxR R) 0 (fun _ => false) (yPt R j) = yPt R j := by
          ext r; simp [boxImage, boxImage1d]
        rw [hs, one_mul, hi]
      rw [← h0_term]
      obtain ⟨g, hg_sum, hg_bd⟩ := image_term_dom hk1 hE hab_plus (yPt R j) ‖xPt R i‖
      have hsum_all : Summable (fun m : Fin k → ℤ => ∑ σ : Fin k → Bool,
          boxSign σ * freeKernel k E 1 (xPt R i - boxImage (aPlusR R) (bBoxR R) m σ (yPt R j))) :=
        Summable.of_norm_bounded (hg_sum.mul_left ((2 : ℝ) ^ k)) fun m => by
          rw [Real.norm_eq_abs]
          calc |∑ σ : Fin k → Bool, boxSign σ * freeKernel k E 1 (xPt R i - boxImage (aPlusR R) (bBoxR R) m σ (yPt R j))|
              ≤ ∑ σ : Fin k → Bool, |boxSign σ * freeKernel k E 1 (xPt R i - boxImage (aPlusR R) (bBoxR R) m σ (yPt R j))| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _σ : Fin k → Bool, g m := Finset.sum_le_sum fun σ _ => hg_bd m σ _ le_rfl
            _ = (2 : ℝ) ^ k * g m := by
                simp [Finset.sum_const, Fintype.card_pi, Fintype.card_bool, Fintype.card_fin]
      have hsum_pt : Summable (fun m : Fin k → ℤ =>
          if m = 0 then boxSign (fun _ : Fin k => false) *
            freeKernel k E 1 (xPt R i - boxImage (aPlusR R) (bBoxR R) 0 (fun _ => false) (yPt R j))
          else 0) := summable_of_ne_finset_zero (s := {0}) fun m hm => by simp [Finset.mem_singleton.not.mp hm]
      have hpt_tsum : ∑' m : Fin k → ℤ,
          (if m = 0 then boxSign (fun _ : Fin k => false) *
            freeKernel k E 1 (xPt R i - boxImage (aPlusR R) (bBoxR R) 0 (fun _ => false) (yPt R j))
          else 0) =
          boxSign (fun _ : Fin k => false) *
            freeKernel k E 1 (xPt R i - boxImage (aPlusR R) (bBoxR R) 0 (fun _ => false) (yPt R j)) :=
        tsum_ite_eq 0 _
      rw [← hpt_tsum, ← hsum_all.tsum_sub hsum_pt]
      refine tsum_congr fun m => ?_
      by_cases hm : m = 0
      · subst hm; simp only [↓reduceIte, true_and]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (fun _ : Fin k => false)),
          add_sub_cancel_left]
        rw [← Finset.add_sum_erase Finset.univ (fun σ => if σ = fun _ => false then 0 else _)
          (Finset.mem_univ (fun _ : Fin k => false))]
        simp only [↓reduceIte, zero_add]
        exact Finset.sum_congr rfl fun σ hσ => by simp [Finset.ne_of_mem_erase hσ]
      · simp [hm]
    have hrem := hrem_exp aPlusR (fun m σ => m = 0 ∧ σ = fun _ => false)
      (fun _ _ _ => Or.inl rfl)
      (fun R' hR' m σ x' y' hx' hy' hne_exc => by
        have hex : ∃ r : Fin k, m r ≠ 0 ∨ σ r = true := by
          by_contra hall; push Not at hall; apply hne_exc
          exact ⟨funext fun r => (hall r).1, funext fun r => Bool.eq_false_iff.mpr (hall r).2⟩
        obtain ⟨r, hr⟩ := hex
        have h1 : |(x' - boxImage (aPlusR R') (bBoxR R') m σ y') r| ≤ ‖x' - boxImage (aPlusR R') (bBoxR R') m σ y'‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x' - boxImage (aPlusR R') (bBoxR R') m σ y') r
        refine le_trans ?_ h1
        simp only [PiLp.sub_apply, boxImage, boxImage1d, aPlusR, bBoxR]
        have hL : 10 * R' - -10 * R' = 20 * R' := by ring
        rw [hL]
        cases hσ : σ r
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hmne : m r ≠ 0 := hr.resolve_right (by simp [hσ])
          have hm1 : (1 : ℝ) ≤ |(m r : ℝ)| := by exact_mod_cast Int.one_le_abs hmne
          have htri := abs_sub (x' r - (y' r + 2 * (m r : ℝ) * (20 * R'))) (x' r - y' r)
          have hrew : x' r - (y' r + 2 * (m r : ℝ) * (20 * R')) - (x' r - y' r) = -(40 * (m r : ℝ) * R') := by ring
          rw [hrew, abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 40), abs_of_pos hR'] at htri
          have hxy : |x' r - y' r| ≤ 2 * R' := by linarith [abs_sub (x' r) (y' r), hx' r, hy' r]
          nlinarith
        · simp only [↓reduceIte]
          have htri := abs_sub (x' r - (2 * (-10 * R') - y' r + 2 * (m r : ℝ) * (20 * R'))) (x' r + y' r)
          have hrew : x' r - (2 * (-10 * R') - y' r + 2 * (m r : ℝ) * (20 * R')) - (x' r + y' r) =
              -(20 * (2 * (m r : ℝ) - 1) * R') := by ring
          rw [hrew, abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 20), abs_of_pos hR'] at htri
          have h2m1 : (1 : ℝ) ≤ |2 * (m r : ℝ) - 1| := by
            have hne0 : (2 * m r - 1 : ℤ) ≠ 0 := by omega
            have h1z : (1 : ℤ) ≤ |2 * m r - 1| := Int.one_le_abs hne0
            exact_mod_cast h1z
          have hxy : |x' r + y' r| ≤ 2 * R' := by linarith [abs_add_le (x' r) (y' r), hx' r, hy' r]
          nlinarith)
      R hRbig (xPt R i) (yPt R j) (hx_abs i) (hy_abs j)
    have hdiff_abs : |rectBoxKernel E 1 (aPlusR R) (bBoxR R) (xPt R i) (yPt R j) -
        freeKernel k E 1 (xPt R i - yPt R j)| ≤ (2 : ℝ) ^ k * 3 ^ k * C_K * Real.exp (-4 * α * R) := by
      rw [hdiff_eq]
      obtain ⟨g, hg_sum, hg_bd⟩ := image_term_dom hk1 hE hab_plus (yPt R j) ‖xPt R i‖
      have hsum_norm : Summable (fun m : Fin k → ℤ => ‖∑ σ : Fin k → Bool,
          if (m = 0 ∧ σ = fun _ => false) then 0
          else boxSign σ * freeKernel k E 1 (xPt R i - boxImage (aPlusR R) (bBoxR R) m σ (yPt R j))‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => by
          rw [Real.norm_eq_abs]
          calc |∑ σ : Fin k → Bool, if (m = 0 ∧ σ = fun _ => false) then 0
                  else boxSign σ * freeKernel k E 1 (xPt R i - boxImage (aPlusR R) (bBoxR R) m σ (yPt R j))|
              ≤ ∑ σ : Fin k → Bool, |if (m = 0 ∧ σ = fun _ => false) then 0
                  else boxSign σ * freeKernel k E 1 (xPt R i - boxImage (aPlusR R) (bBoxR R) m σ (yPt R j))| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _σ : Fin k → Bool, g m := Finset.sum_le_sum fun σ _ => by
                split_ifs
                · rw [abs_zero]; exact le_trans (abs_nonneg _) (hg_bd m σ _ le_rfl)
                · exact hg_bd m σ _ le_rfl
            _ = (2 : ℝ) ^ k * g m := by
                simp [Finset.sum_const, Fintype.card_pi, Fintype.card_bool, Fintype.card_fin]) (hg_sum.mul_left _)
      have hsum_rhs : Summable (fun m : Fin k → ℤ => ∑ σ : Fin k → Bool,
          if (m = 0 ∧ σ = fun _ => false) then 0
          else |boxSign σ * freeKernel k E 1 (xPt R i - boxImage (aPlusR R) (bBoxR R) m σ (yPt R j))|) :=
        Summable.of_nonneg_of_le (fun _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
          (fun m => by
            calc ∑ σ : Fin k → Bool, (if (m = 0 ∧ σ = fun _ => false) then 0
                    else |boxSign σ * freeKernel k E 1 (xPt R i - boxImage (aPlusR R) (bBoxR R) m σ (yPt R j))|)
                ≤ ∑ _σ : Fin k → Bool, g m := Finset.sum_le_sum fun σ _ => by
                  split_ifs
                  · exact le_trans (abs_nonneg _) (hg_bd m σ _ le_rfl)
                  · exact hg_bd m σ _ le_rfl
              _ = (2 : ℝ) ^ k * g m := by
                  simp [Finset.sum_const, Fintype.card_pi, Fintype.card_bool, Fintype.card_fin]) (hg_sum.mul_left _)
      calc |∑' m : Fin k → ℤ, ∑ σ : Fin k → Bool,
              if (m = 0 ∧ σ = fun _ => false) then 0
              else boxSign σ * freeKernel k E 1 (xPt R i - boxImage (aPlusR R) (bBoxR R) m σ (yPt R j))|
          ≤ ∑' m : Fin k → ℤ, ‖∑ σ : Fin k → Bool,
              if (m = 0 ∧ σ = fun _ => false) then 0
              else boxSign σ * freeKernel k E 1 (xPt R i - boxImage (aPlusR R) (bBoxR R) m σ (yPt R j))‖ := by
            simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_norm
        _ ≤ ∑' m : Fin k → ℤ, ∑ σ : Fin k → Bool,
              if (m = 0 ∧ σ = fun _ => false) then 0
              else |boxSign σ * freeKernel k E 1 (xPt R i - boxImage (aPlusR R) (bBoxR R) m σ (yPt R j))| :=
            Summable.tsum_le_tsum (fun m => by
              rw [Real.norm_eq_abs]
              exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => by split_ifs <;> simp))
              hsum_norm hsum_rhs
        _ ≤ (2 : ℝ) ^ k * 3 ^ k * C_K * Real.exp (-4 * α * R) := by
            refine (le_of_eq ?_).trans hrem
            refine tsum_congr fun m => Finset.sum_congr rfl fun σ _ => ?_
            dsimp only [bBoxR]; split_ifs <;> rfl
    -- Multiply by (dR R)⁻¹ * wₗ * w₀ / tau ≤ (dR R)⁻¹ / tau (since wₗ, w₀ ≤ 1!)
    have hw_le1 : wₗ R i * w₀ R j ≤ 1 := by
      dsimp only [wₗ, w₀]
      rw [← Real.exp_add, Real.exp_le_one_iff]
      have hu0' : 0 ≤ u i := by dsimp [u]; split_ifs <;> norm_num
      have hv0' : 0 ≤ v j := by dsimp [v]; split_ifs <;> norm_num
      have h34 : 0 ≤ R ^ (3 / 4 : ℝ) := Real.rpow_nonneg hR.le _
      have h1 : 0 ≤ α * R ^ (3 / 4 : ℝ) * u i := by positivity
      have h2 : 0 ≤ α * R ^ (3 / 4 : ℝ) * v j := by positivity
      linarith
    have hdR_pos : 0 < dR R := by
      dsimp only [dR]; have := Real.rpow_pos_of_pos hR (-γ); positivity
    rw [Real.norm_eq_abs, abs_div, abs_of_pos htau]
    simp only [M_plus, M_free, Matrix.of_apply]
    rw [← mul_sub, abs_mul, abs_of_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr hdR_pos.le)
      (Real.exp_pos _).le) (Real.exp_pos _).le)]
    refine div_le_div_of_nonneg_right ?_ htau.le
    calc (dR R)⁻¹ * wₗ R i * w₀ R j *
          |rectBoxKernel E 1 (aPlusR R) (bBoxR R) (xPt R i) (yPt R j) - freeKernel k E 1 (xPt R i - yPt R j)|
        = (dR R)⁻¹ * (wₗ R i * w₀ R j) *
          |rectBoxKernel E 1 (aPlusR R) (bBoxR R) (xPt R i) (yPt R j) - freeKernel k E 1 (xPt R i - yPt R j)| := by ring
      _ ≤ (dR R)⁻¹ * 1 * ((2 : ℝ) ^ k * 3 ^ k * C_K * Real.exp (-4 * α * R)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hw_le1 (inv_nonneg.mpr hdR_pos.le)) hdiff_abs
            (abs_nonneg _) (by positivity)
      _ = (dR R)⁻¹ * ((2 : ℝ) ^ k * 3 ^ k * C_K * Real.exp (-4 * α * R)) := by ring
  have hminus_err : ∀ i j : Fin n,
      Tendsto (fun R => (M_minus R i j - (M_free R i j - tau R * matrixUnit i0 j0 i j)) / tau R)
        atTop (𝓝 0) := by
    intro i j
    -- Split M_minus - M_free + tau * E0 into:
    -- (M_minus - (M_free - wRefl)) / tau + (tau * E0 - wRefl) / tau!
    let σRefl : Fin k → Bool := fun r => decide (r.1 = 0)
    have hrem_minus_tend : Tendsto (fun R =>
        (M_minus R i j - (M_free R i j - (dR R)⁻¹ * wₗ R i * w₀ R j * freeKernel k E 1 (xPt R i - yRefl R j))) / tau R)
        atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ htail_over_tau
      filter_upwards [hpts_in_box, htau_pos, eventually_ge_atTop (max 1 ((k : ℝ) / (4 * α)))] with
        R ⟨hR, hx_in, _, hx_abs, hy_abs⟩ htau hRbig
      have hab_minus : ∀ r : Fin k, aMinusR R r < bBoxR R r := fun r => by
        dsimp [aMinusR, bBoxR]; split_ifs <;> linarith
      have himg := rectBoxKernel_eq_image_tsum hk1 hE hab_minus (xPt R i) (yPt R j) (hx_in i)
      have h0_term : boxSign (fun _ : Fin k => false) *
          freeKernel k E 1 (xPt R i - boxImage (aMinusR R) (bBoxR R) 0 (fun _ => false) (yPt R j)) =
          freeKernel k E 1 (xPt R i - yPt R j) := by
        have hs : boxSign (fun _ : Fin k => false) = 1 := by simp [boxSign]
        have hi : boxImage (aMinusR R) (bBoxR R) 0 (fun _ => false) (yPt R j) = yPt R j := by
          ext r; simp [boxImage, boxImage1d]
        rw [hs, one_mul, hi]
      have h1_term : boxSign σRefl *
          freeKernel k E 1 (xPt R i - boxImage (aMinusR R) (bBoxR R) 0 σRefl (yPt R j)) =
          -freeKernel k E 1 (xPt R i - yRefl R j) := by
        have hs : boxSign σRefl = -1 := by
          unfold boxSign
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin k))]
          have h0 : (if σRefl ⟨0, by omega⟩ then (-1 : ℝ) else 1) = -1 := by simp [σRefl]
          have hrest : ∏ r ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin k), (if σRefl r then (-1 : ℝ) else 1) = 1 :=
            Finset.prod_eq_one fun r hr => by
              have hne : r.1 ≠ 0 := fun h => Finset.ne_of_mem_erase hr (Fin.ext h)
              simp [σRefl, hne]
          rw [h0, hrest, mul_one]
        have hi : boxImage (aMinusR R) (bBoxR R) 0 σRefl (yPt R j) = yRefl R j := by
          ext r
          simp only [boxImage, boxImage1d, σRefl, aMinusR, Pi.zero_apply, Int.cast_zero, mul_zero,
            zero_mul, add_zero, yPt, yRefl, e₁, e₂, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            PiLp.single_apply]
          by_cases h0 : r.1 = 0
          · have hr0 : r = ⟨0, by omega⟩ := Fin.ext h0
            have hr1 : r ≠ ⟨1, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this; omega
            simp [h0, hr0, hr1]
          · have hr0 : r ≠ ⟨0, by omega⟩ := fun h => by have := congrArg Fin.val h; simp at this; omega
            simp [h0, hr0]
        rw [hs, hi]; ring
      have hσ_ne : σRefl ≠ fun _ => false := fun h => by
        have := congrFun h ⟨0, by omega⟩; simp [σRefl] at this
      have hdiff_eq : rectBoxKernel E 1 (aMinusR R) (bBoxR R) (xPt R i) (yPt R j) -
          (freeKernel k E 1 (xPt R i - yPt R j) - freeKernel k E 1 (xPt R i - yRefl R j)) =
          ∑' m : Fin k → ℤ, ∑ σ : Fin k → Bool,
            if (m = 0 ∧ (σ = (fun _ => false) ∨ σ = σRefl)) then 0
            else boxSign σ * freeKernel k E 1 (xPt R i - boxImage (aMinusR R) (bBoxR R) m σ (yPt R j)) := by
        rw [himg]
        obtain ⟨g, hg_sum, hg_bd⟩ := image_term_dom hk1 hE hab_minus (yPt R j) ‖xPt R i‖
        have hsum_all : Summable (fun m : Fin k → ℤ => ∑ σ : Fin k → Bool,
            boxSign σ * freeKernel k E 1 (xPt R i - boxImage (aMinusR R) (bBoxR R) m σ (yPt R j))) :=
          Summable.of_norm_bounded (hg_sum.mul_left ((2 : ℝ) ^ k)) fun m => by
            rw [Real.norm_eq_abs]
            calc |∑ σ : Fin k → Bool, boxSign σ * freeKernel k E 1 (xPt R i - boxImage (aMinusR R) (bBoxR R) m σ (yPt R j))|
                ≤ ∑ σ : Fin k → Bool, |boxSign σ * freeKernel k E 1 (xPt R i - boxImage (aMinusR R) (bBoxR R) m σ (yPt R j))| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _σ : Fin k → Bool, g m := Finset.sum_le_sum fun σ _ => hg_bd m σ _ le_rfl
              _ = (2 : ℝ) ^ k * g m := by
                  simp [Finset.sum_const, Fintype.card_pi, Fintype.card_bool, Fintype.card_fin]
        set c0 := freeKernel k E 1 (xPt R i - yPt R j) - freeKernel k E 1 (xPt R i - yRefl R j)
        have hsum_pt : Summable (fun m : Fin k → ℤ => if m = 0 then c0 else 0) :=
          summable_of_ne_finset_zero (s := {0}) fun m hm => by simp [Finset.mem_singleton.not.mp hm]
        have hpt_val : ∑' m : Fin k → ℤ, (if m = 0 then c0 else 0) = c0 :=
          tsum_ite_eq (0 : Fin k → ℤ) (fun _ => c0)
        rw [← hpt_val, ← hsum_all.tsum_sub hsum_pt]
        refine tsum_congr fun m => ?_
        by_cases hm : m = 0
        · subst hm; simp only [↓reduceIte, true_and]
          let s2 : Finset (Fin k → Bool) := {fun _ => false, σRefl}
          have hs2_sub : s2 ⊆ Finset.univ := Finset.subset_univ _
          rw [← Finset.sum_sdiff hs2_sub, ← Finset.sum_sdiff hs2_sub]
          have h1 : ∑ σ ∈ s2, boxSign σ * freeKernel k E 1 (xPt R i - boxImage (aMinusR R) (bBoxR R) 0 σ (yPt R j)) = c0 := by
            dsimp only [s2]
            rw [Finset.sum_pair hσ_ne.symm, h0_term, h1_term]; dsimp [c0]; ring
          have h2 : ∑ σ ∈ s2, (if (σ = (fun _ => false) ∨ σ = σRefl) then (0 : ℝ) else
              boxSign σ * freeKernel k E 1 (xPt R i - boxImage (aMinusR R) (bBoxR R) 0 σ (yPt R j))) = 0 := by
            dsimp only [s2]; rw [Finset.sum_pair hσ_ne.symm]; simp
          rw [h1, h2, add_sub_cancel_right, add_zero]
          refine Finset.sum_congr rfl fun σ hσ => ?_
          have hnot : σ ∉ s2 := (Finset.mem_sdiff.mp hσ).2
          simp only [s2, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          simp [hnot.1, hnot.2]
        · simp [hm]
      have hrem := hrem_exp aMinusR (fun m σ => m = 0 ∧ (σ = (fun _ => false) ∨ σ = σRefl))
        (fun R' _ r => by
          dsimp [aMinusR]; split_ifs with h0
          · exact Or.inr ⟨h0, rfl⟩
          · exact Or.inl rfl)
        (fun R' hR' m σ x' y' hx' hy' hne_exc => by
          -- Either some r has m r ≠ 0, OR m = 0 and some r ≥ 1 has σ r = true!
          have hex : (∃ r : Fin k, m r ≠ 0) ∨ (∃ r : Fin k, r.1 ≠ 0 ∧ σ r = true) := by
            by_contra hall; push Not at hall; apply hne_exc
            refine ⟨funext hall.1, ?_⟩
            cases h0 : σ ⟨0, by omega⟩
            · left; ext r
              by_cases hr0 : r.1 = 0
              · have : r = ⟨0, by omega⟩ := Fin.ext hr0; rwa [this]
              · exact Bool.eq_false_iff.mpr (hall.2 r hr0)
            · right; ext r
              by_cases hr0 : r.1 = 0
              · have : r = ⟨0, by omega⟩ := Fin.ext hr0; rw [this, h0]; simp [σRefl]
              · simp [σRefl, hr0, Bool.eq_false_iff.mpr (hall.2 r hr0)]
          rcases hex with ⟨r, hr⟩ | ⟨r, hr0, hσr⟩
          · have h1 : |(x' - boxImage (aMinusR R') (bBoxR R') m σ y') r| ≤ ‖x' - boxImage (aMinusR R') (bBoxR R') m σ y'‖ := by
              simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x' - boxImage (aMinusR R') (bBoxR R') m σ y') r
            refine le_trans ?_ h1
            have hm1 : (1 : ℝ) ≤ |(m r : ℝ)| := by exact_mod_cast Int.one_le_abs hr
            simp only [PiLp.sub_apply, boxImage, boxImage1d, aMinusR, bBoxR]
            by_cases hr0 : r.1 = 0
            · simp only [hr0, ↓reduceIte]
              have hL : 10 * R' - -R' = 11 * R' := by ring
              rw [hL]
              cases σ r <;> simp only [Bool.false_eq_true, ↓reduceIte]
              · have htri := abs_sub (x' r - (y' r + 2 * (m r : ℝ) * (11 * R'))) (x' r - y' r)
                have hrew : x' r - (y' r + 2 * (m r : ℝ) * (11 * R')) - (x' r - y' r) = -(22 * (m r : ℝ) * R') := by ring
                rw [hrew, abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 22), abs_of_pos hR'] at htri
                have hxy : |x' r - y' r| ≤ 2 * R' := by linarith [abs_sub (x' r) (y' r), hx' r, hy' r]
                nlinarith
              · have htri := abs_sub (x' r - (2 * (-R') - y' r + 2 * (m r : ℝ) * (11 * R'))) (x' r + y' r)
                have hrew : x' r - (2 * (-R') - y' r + 2 * (m r : ℝ) * (11 * R')) - (x' r + y' r) =
                    -(2 * (11 * (m r : ℝ) - 1) * R') := by ring
                rw [hrew, abs_neg, abs_mul, abs_mul, abs_of_pos (two_pos (α := ℝ)), abs_of_pos hR'] at htri
                have h11m : 10 * |(m r : ℝ)| ≤ |11 * (m r : ℝ) - 1| := by
                  have ht := abs_sub (11 * (m r : ℝ) - 1) (-1)
                  have : 11 * (m r : ℝ) - 1 - (-1) = 11 * (m r : ℝ) := by ring
                  rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 11), abs_neg, abs_one] at ht
                  linarith
                have hxy : |x' r + y' r| ≤ 2 * R' := by linarith [abs_add_le (x' r) (y' r), hx' r, hy' r]
                nlinarith
            · simp only [hr0, ↓reduceIte]
              have hL : 10 * R' - -10 * R' = 20 * R' := by ring
              rw [hL]
              cases σ r <;> simp only [Bool.false_eq_true, ↓reduceIte]
              · have htri := abs_sub (x' r - (y' r + 2 * (m r : ℝ) * (20 * R'))) (x' r - y' r)
                have hrew : x' r - (y' r + 2 * (m r : ℝ) * (20 * R')) - (x' r - y' r) = -(40 * (m r : ℝ) * R') := by ring
                rw [hrew, abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 40), abs_of_pos hR'] at htri
                have hxy : |x' r - y' r| ≤ 2 * R' := by linarith [abs_sub (x' r) (y' r), hx' r, hy' r]
                nlinarith
              · have htri := abs_sub (x' r - (2 * (-10 * R') - y' r + 2 * (m r : ℝ) * (20 * R'))) (x' r + y' r)
                have hrew : x' r - (2 * (-10 * R') - y' r + 2 * (m r : ℝ) * (20 * R')) - (x' r + y' r) =
                    -(20 * (2 * (m r : ℝ) - 1) * R') := by ring
                rw [hrew, abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 20), abs_of_pos hR'] at htri
                have h2m1 : (1 : ℝ) ≤ |2 * (m r : ℝ) - 1| := by
                  have hne0 : (2 * m r - 1 : ℤ) ≠ 0 := by omega
                  exact_mod_cast Int.one_le_abs hne0
                have hxy : |x' r + y' r| ≤ 2 * R' := by linarith [abs_add_le (x' r) (y' r), hx' r, hy' r]
                nlinarith
          · have h1 : |(x' - boxImage (aMinusR R') (bBoxR R') m σ y') r| ≤ ‖x' - boxImage (aMinusR R') (bBoxR R') m σ y'‖ := by
              simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x' - boxImage (aMinusR R') (bBoxR R') m σ y') r
            refine le_trans ?_ h1
            simp only [PiLp.sub_apply, boxImage, boxImage1d, aMinusR, bBoxR, hr0, ↓reduceIte, hσr]
            have hL : 10 * R' - -10 * R' = 20 * R' := by ring
            rw [hL]
            have htri := abs_sub (x' r - (2 * (-10 * R') - y' r + 2 * (m r : ℝ) * (20 * R'))) (x' r + y' r)
            have hrew : x' r - (2 * (-10 * R') - y' r + 2 * (m r : ℝ) * (20 * R')) - (x' r + y' r) =
                -(20 * (2 * (m r : ℝ) - 1) * R') := by ring
            rw [hrew, abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 20), abs_of_pos hR'] at htri
            have h2m1 : (1 : ℝ) ≤ |2 * (m r : ℝ) - 1| := by
              have hne0 : (2 * m r - 1 : ℤ) ≠ 0 := by omega
              exact_mod_cast Int.one_le_abs hne0
            have hxy : |x' r + y' r| ≤ 2 * R' := by linarith [abs_add_le (x' r) (y' r), hx' r, hy' r]
            nlinarith)
        R hRbig (xPt R i) (yPt R j) (hx_abs i) (hy_abs j)
      have hdiff_abs : |rectBoxKernel E 1 (aMinusR R) (bBoxR R) (xPt R i) (yPt R j) -
          (freeKernel k E 1 (xPt R i - yPt R j) - freeKernel k E 1 (xPt R i - yRefl R j))| ≤
          (2 : ℝ) ^ k * 3 ^ k * C_K * Real.exp (-4 * α * R) := by
        rw [hdiff_eq]
        obtain ⟨g, hg_sum, hg_bd⟩ := image_term_dom hk1 hE hab_minus (yPt R j) ‖xPt R i‖
        have hsum_norm : Summable (fun m : Fin k → ℤ => ‖∑ σ : Fin k → Bool,
            if (m = 0 ∧ (σ = (fun _ => false) ∨ σ = σRefl)) then 0
            else boxSign σ * freeKernel k E 1 (xPt R i - boxImage (aMinusR R) (bBoxR R) m σ (yPt R j))‖) :=
          Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => by
            rw [Real.norm_eq_abs]
            calc |∑ σ : Fin k → Bool,
                    if (m = 0 ∧ (σ = (fun _ => false) ∨ σ = σRefl)) then 0
                    else boxSign σ * freeKernel k E 1 (xPt R i - boxImage (aMinusR R) (bBoxR R) m σ (yPt R j))|
                ≤ ∑ σ : Fin k → Bool,
                    |if (m = 0 ∧ (σ = (fun _ => false) ∨ σ = σRefl)) then 0
                    else boxSign σ * freeKernel k E 1 (xPt R i - boxImage (aMinusR R) (bBoxR R) m σ (yPt R j))| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _σ : Fin k → Bool, g m :=
                  Finset.sum_le_sum fun σ _ => by
                    split_ifs
                    · rw [abs_zero]; exact le_trans (abs_nonneg _) (hg_bd m σ _ le_rfl)
                    · exact hg_bd m σ _ le_rfl
              _ = (2 : ℝ) ^ k * g m := by
                  simp [Finset.sum_const, Fintype.card_pi, Fintype.card_bool, Fintype.card_fin])
            (hg_sum.mul_left _)
        have hsum_rhs : Summable (fun m : Fin k → ℤ => ∑ σ : Fin k → Bool,
            if (m = 0 ∧ (σ = (fun _ => false) ∨ σ = σRefl)) then 0
            else |boxSign σ * freeKernel k E 1 (xPt R i - boxImage (aMinusR R) (bBoxR R) m σ (yPt R j))|) :=
          Summable.of_nonneg_of_le (fun _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
            (fun m => by
              calc (∑ σ : Fin k → Bool,
                    if (m = 0 ∧ (σ = (fun _ => false) ∨ σ = σRefl)) then 0
                    else |boxSign σ * freeKernel k E 1 (xPt R i - boxImage (aMinusR R) (bBoxR R) m σ (yPt R j))|)
                  ≤ ∑ _σ : Fin k → Bool, g m :=
                    Finset.sum_le_sum fun σ _ => by
                      split_ifs
                      · exact le_trans (abs_nonneg _) (hg_bd m σ _ le_rfl)
                      · exact hg_bd m σ _ le_rfl
                _ = (2 : ℝ) ^ k * g m := by
                    simp [Finset.sum_const, Fintype.card_pi, Fintype.card_bool, Fintype.card_fin])
            (hg_sum.mul_left _)
        calc |∑' m : Fin k → ℤ, ∑ σ : Fin k → Bool,
                if (m = 0 ∧ (σ = (fun _ => false) ∨ σ = σRefl)) then 0
                else boxSign σ * freeKernel k E 1 (xPt R i - boxImage (aMinusR R) (bBoxR R) m σ (yPt R j))|
            ≤ ∑' m : Fin k → ℤ, ‖∑ σ : Fin k → Bool,
                if (m = 0 ∧ (σ = (fun _ => false) ∨ σ = σRefl)) then 0
                else boxSign σ * freeKernel k E 1 (xPt R i - boxImage (aMinusR R) (bBoxR R) m σ (yPt R j))‖ := by
              simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_norm
          _ ≤ ∑' m : Fin k → ℤ, ∑ σ : Fin k → Bool,
                if (m = 0 ∧ (σ = (fun _ => false) ∨ σ = σRefl)) then 0
                else |boxSign σ * freeKernel k E 1 (xPt R i - boxImage (aMinusR R) (bBoxR R) m σ (yPt R j))| :=
              Summable.tsum_le_tsum (fun m => by
                rw [Real.norm_eq_abs]
                exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ => by split_ifs <;> simp))
                hsum_norm hsum_rhs
          _ ≤ (2 : ℝ) ^ k * 3 ^ k * C_K * Real.exp (-4 * α * R) := by
              refine (le_of_eq ?_).trans hrem
              refine tsum_congr fun m => Finset.sum_congr rfl fun σ _ => ?_
              dsimp only [bBoxR]; split_ifs <;> rfl
      have hw_le1 : wₗ R i * w₀ R j ≤ 1 := by
        dsimp only [wₗ, w₀]; rw [← Real.exp_add, Real.exp_le_one_iff]
        have hu0' : 0 ≤ u i := by dsimp [u]; split_ifs <;> norm_num
        have hv0' : 0 ≤ v j := by dsimp [v]; split_ifs <;> norm_num
        have h34 : 0 ≤ R ^ (3 / 4 : ℝ) := Real.rpow_nonneg hR.le _
        have h1 : 0 ≤ α * R ^ (3 / 4 : ℝ) * u i := by positivity
        have h2 : 0 ≤ α * R ^ (3 / 4 : ℝ) * v j := by positivity
        linarith
      have hdR_pos : 0 < dR R := by
        dsimp only [dR]; have := Real.rpow_pos_of_pos hR (-γ); positivity
      rw [Real.norm_eq_abs, abs_div, abs_of_pos htau]
      simp only [M_minus, M_free, Matrix.of_apply]
      have hfac : (dR R)⁻¹ * wₗ R i * w₀ R j * rectBoxKernel E 1 (aMinusR R) (bBoxR R) (xPt R i) (yPt R j) -
          ((dR R)⁻¹ * wₗ R i * w₀ R j * freeKernel k E 1 (xPt R i - yPt R j) -
            (dR R)⁻¹ * wₗ R i * w₀ R j * freeKernel k E 1 (xPt R i - yRefl R j)) =
          (dR R)⁻¹ * (wₗ R i * w₀ R j) *
            (rectBoxKernel E 1 (aMinusR R) (bBoxR R) (xPt R i) (yPt R j) -
              (freeKernel k E 1 (xPt R i - yPt R j) - freeKernel k E 1 (xPt R i - yRefl R j))) := by ring
      rw [hfac, abs_mul, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hdR_pos.le)
        (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))]
      refine div_le_div_of_nonneg_right ?_ htau.le
      calc (dR R)⁻¹ * (wₗ R i * w₀ R j) *
            |rectBoxKernel E 1 (aMinusR R) (bBoxR R) (xPt R i) (yPt R j) -
              (freeKernel k E 1 (xPt R i - yPt R j) - freeKernel k E 1 (xPt R i - yRefl R j))|
          ≤ (dR R)⁻¹ * 1 * ((2 : ℝ) ^ k * 3 ^ k * C_K * Real.exp (-4 * α * R)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hw_le1 (inv_nonneg.mpr hdR_pos.le)) hdiff_abs
              (abs_nonneg _) (by positivity)
        _ = (dR R)⁻¹ * ((2 : ℝ) ^ k * 3 ^ k * C_K * Real.exp (-4 * α * R)) := by ring
    by_cases hij : (i, j) = (i0, j0)
    · rcases Prod.mk.inj hij with ⟨rfl, rfl⟩
      refine hrem_minus_tend.congr' ?_
      filter_upwards [htau_pos] with R _
      simp only [wₗ, w₀, hu0, hv0, mul_zero, Real.exp_zero, mul_one, matrixUnit, Matrix.of_apply,
        and_self, ↓reduceIte, tau]
    · have hzero_E : matrixUnit i0 j0 i j = 0 := by
        simp only [matrixUnit, Matrix.of_apply]
        rw [if_neg]; intro ⟨h1, h2⟩; exact hij (Prod.ext h1 h2)
      have hcomb := hrem_minus_tend.sub (hrefl_ratio i j hij)
      rw [sub_zero] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [htau_pos] with R htau
      rw [hzero_E, mul_zero, sub_zero]
      field_simp [htau.ne']; ring
  -- Step 8: Combine with eventually_strict_matrixSchatten_of_asymptotics and pick R!
  have hstrict := eventually_strict_matrixSchatten_of_asymptotics hq hn2 hMp_frob hD hderiv
    hfree_lim htau_pos htau_zero hplus_err hminus_err
  obtain ⟨R, ⟨hR, hx_in, hy_in, _, _⟩, hstr⟩ := (hpts_in_box.and hstrict).exists
  have hdR_pos : 0 < dR R := by
    dsimp only [dR]; have := Real.rpow_pos_of_pos hR (-γ); positivity
  have hx_inj : Function.Injective (xPt R) := by
    intro i₁ i₂ h
    have h0 := congrArg (fun z : Euc k => z ⟨0, by omega⟩) h
    have h1 : xPt R i₁ ⟨0, by omega⟩ = c₁ * ((i₁.1 : ℝ) + 1 - 1 / 4) * Real.sqrt R := by
      dsimp [xPt, e₁, e₂]
      simp [PiLp.single_apply, show (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ by
        intro heq; have := congrArg Fin.val heq; simp at this]
    have h2 : xPt R i₂ ⟨0, by omega⟩ = c₁ * ((i₂.1 : ℝ) + 1 - 1 / 4) * Real.sqrt R := by
      dsimp [xPt, e₁, e₂]
      simp [PiLp.single_apply, show (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ by
        intro heq; have := congrArg Fin.val heq; simp at this]
    rw [h1, h2] at h0
    have hmul_ne : c₁ * Real.sqrt R ≠ 0 := mul_ne_zero hc₁_pos.ne' (Real.sqrt_pos.mpr hR).ne'
    have hval : (i₁.1 : ℝ) = (i₂.1 : ℝ) := by
      have : (c₁ * Real.sqrt R) * ((i₁.1 : ℝ) + 1 - 1 / 4) = (c₁ * Real.sqrt R) * ((i₂.1 : ℝ) + 1 - 1 / 4) := by linarith
      linarith [mul_left_cancel₀ hmul_ne this]
    exact Fin.ext (by exact_mod_cast hval)
  have hy_inj : Function.Injective (yPt R) := by
    intro j₁ j₂ h
    have h0 := congrArg (fun z : Euc k => z ⟨0, by omega⟩) h
    have h1 : yPt R j₁ ⟨0, by omega⟩ = c₁ * ((j₁.1 : ℝ) + 1) * Real.sqrt R := by
      dsimp [yPt, e₁, e₂]
      simp [PiLp.single_apply, show (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ by
        intro heq; have := congrArg Fin.val heq; simp at this]
    have h2 : yPt R j₂ ⟨0, by omega⟩ = c₁ * ((j₂.1 : ℝ) + 1) * Real.sqrt R := by
      dsimp [yPt, e₁, e₂]
      simp [PiLp.single_apply, show (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ by
        intro heq; have := congrArg Fin.val heq; simp at this]
    rw [h1, h2] at h0
    have hmul_ne : c₁ * Real.sqrt R ≠ 0 := mul_ne_zero hc₁_pos.ne' (Real.sqrt_pos.mpr hR).ne'
    have hval : (j₁.1 : ℝ) = (j₂.1 : ℝ) := by
      have : (c₁ * Real.sqrt R) * ((j₁.1 : ℝ) + 1) = (c₁ * Real.sqrt R) * ((j₂.1 : ℝ) + 1) := by linarith
      linarith [mul_left_cancel₀ hmul_ne this]
    exact Fin.ext (by exact_mod_cast hval)
  refine ⟨n, aMinusR R, aPlusR R, bBoxR R, xPt R, yPt R, wₗ R, w₀ R, dR R,
    hn2, hdR_pos, fun _ => Real.exp_pos _, fun _ => Real.exp_pos _,
    by dsimp [aPlusR, aMinusR]; linarith,
    fun r hr => by dsimp [aMinusR, aPlusR]; simp [hr],
    fun r => by dsimp [aMinusR, bBoxR]; split_ifs <;> linarith,
    hx_in, hy_in, hx_inj, hy_inj, hstr⟩

/-! ## Section 4: Uniform Rank-`≤ (2D)^k` Exponential Separable Approximations -/

/-- `K : Euc k → Euc k → ℝ` admits uniform exponential-rate separable approximations on `U × U`:
for every `D ≥ 1`, there are `N ≤ (2 * D) ^ k` continuous functions `φ, ψ : Fin N → Euc k → ℝ`
approximating `K` uniformly on `U × U` to error `C * exp(-c * D)`. -/
private def HasExpSeparableApprox {k : ℕ} (U : Set (Euc k)) (K : Euc k → Euc k → ℝ) : Prop :=
  ∃ C > 0, ∃ c > 0, ∀ D : ℕ, 1 ≤ D →
    ∃ (N : ℕ) (φ ψ : Fin N → Euc k → ℝ),
      N ≤ (2 * D) ^ k ∧
      (∀ s, Continuous (φ s)) ∧ (∀ s, Continuous (ψ s)) ∧
      ∀ y ∈ U, ∀ y' ∈ U,
        |K y y' - ∑ s : Fin N, φ s y * ψ s y'| ≤ C * Real.exp (-c * (D : ℝ))

/-- Exponential separable approximation for `rectBoxKernel E l a b` via its sine expansion. -/
private lemma rectBoxKernel_hasExpSeparableApprox {k : ℕ} (hk : 1 ≤ k) {E l : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) {a b : Fin k → ℝ} (hab : ∀ i, a i < b i)
    (U : Set (Euc k)) :
    HasExpSeparableApprox U (rectBoxKernel E l a b) := by
  obtain ⟨C_g, hCg_pos, hCg⟩ := FreeSlab.gFunc_exp_decay hl hE
  have hsum_exp := summable_rectBox_exp hab (by positivity : 0 < l / 4)
  set S_exp : ℝ := ∑' j : Fin k → ℕ, Real.exp (-(l / 4) * boxFreq a b j)
  have hSexp_nn : 0 ≤ S_exp := tsum_nonneg fun _ => (Real.exp_pos _).le
  set P : ℝ := (∏ i : Fin k, Real.sqrt (2 / (b i - a i))) ^ 2
  have hP_nn : 0 ≤ P := sq_nonneg _
  set L_max : ℝ := ∑ i : Fin k, (b i - a i)
  have hLmax_pos : 0 < L_max := by
    have h0 : 0 < b ⟨0, by omega⟩ - a ⟨0, by omega⟩ := sub_pos.mpr (hab ⟨0, by omega⟩)
    exact lt_of_lt_of_le h0 (Finset.single_le_sum (fun i _ => (sub_pos.mpr (hab i)).le) (Finset.mem_univ _))
  set C_tot : ℝ := P * C_g * S_exp + 1
  set c_rate : ℝ := (l / 4) * (Real.pi / L_max)
  have hCtot_pos : 0 < C_tot := by positivity
  have hcrate_pos : 0 < c_rate := by positivity
  refine ⟨C_tot, hCtot_pos, c_rate, hcrate_pos, fun D _hD => ?_⟩
  let e : Fin (D ^ k) ≃ (Fin k → Fin D) :=
    (Fintype.equivFinOfCardEq (show Fintype.card (Fin k → Fin D) = D ^ k by simp)).symm
  let liftIdx : Fin (D ^ k) → (Fin k → ℕ) := fun s r => (e s r).1
  refine ⟨D ^ k,
    fun s y => gFunc E l (boxFreq a b (liftIdx s)) * boxSine a b (liftIdx s) y,
    fun s y' => boxSine a b (liftIdx s) y',
    Nat.pow_le_pow_left (by omega : D ≤ 2 * D) k,
    fun s => continuous_const.mul (contDiff_boxSine a b (liftIdx s)).continuous,
    fun s => (contDiff_boxSine a b (liftIdx s)).continuous,
    fun y _ y' _ => ?_⟩
  obtain ⟨hsum_all, hbd_all⟩ := rectBoxKernel_term_bound hl hE hab
  let term : (Fin k → ℕ) → ℝ := fun j => gFunc E l (boxFreq a b j) * boxSine a b j y * boxSine a b j y'
  have hterm_summ : Summable term :=
    Summable.of_norm_bounded hsum_all fun j => hbd_all j y y'
  -- The finite sum over Fin (D ^ k) equals the sum over the finite set sD = {j | ∀ r, j r < D}
  letI : DecidableEq (Fin k → ℕ) := Classical.decEq _
  let sD : Finset (Fin k → ℕ) := Finset.univ.image liftIdx
  have hlift_inj : Function.Injective liftIdx := by
    intro s₁ s₂ h
    apply e.injective; ext r
    exact congrFun h r
  have hsum_eq : (∑ s : Fin (D ^ k), gFunc E l (boxFreq a b (liftIdx s)) * boxSine a b (liftIdx s) y *
      boxSine a b (liftIdx s) y') = ∑ j ∈ sD, term j := by
    change (∑ s ∈ Finset.univ, term (liftIdx s)) = ∑ j ∈ Finset.univ.image liftIdx, term j
    exact (Finset.sum_image (f := term) fun a _ b _ h => hlift_inj h).symm
  have hdiff_eq : rectBoxKernel E l a b y y' - ∑ j ∈ sD, term j =
      ∑' j : Fin k → ℕ, if j ∈ sD then 0 else term j := by
    unfold rectBoxKernel
    have hfin_sum : Summable (fun j : Fin k → ℕ => if j ∈ sD then term j else 0) :=
      summable_of_ne_finset_zero (s := sD) fun j hj => by simp [hj]
    have hfin_tsum : ∑' j : Fin k → ℕ, (if j ∈ sD then term j else 0) = ∑ j ∈ sD, term j := by
      trans ∑ j ∈ sD, (if j ∈ sD then term j else 0)
      · exact tsum_eq_sum fun j hj => if_neg hj
      · exact Finset.sum_congr rfl fun j hj => if_pos hj
    rw [← hfin_tsum, ← hterm_summ.tsum_sub hfin_sum]
    refine tsum_congr fun j => ?_
    by_cases hj : j ∈ sD <;> simp [hj, term]
  rw [hsum_eq, hdiff_eq]
  have hdom : ∀ j : Fin k → ℕ,
      ‖if j ∈ sD then 0 else term j‖ ≤
        (P * C_g * Real.exp (-c_rate * (D : ℝ))) * Real.exp (-(l / 4) * boxFreq a b j) := by
    intro j
    split_ifs with hj
    · rw [norm_zero]; positivity
    · have hex : ∃ r : Fin k, D ≤ j r := by
        by_contra hall; push Not at hall
        apply hj; dsimp only [sD]; rw [Finset.mem_image]
        refine ⟨e.symm (fun r => ⟨j r, hall r⟩), Finset.mem_univ _, ?_⟩
        ext r; simp [liftIdx]
      obtain ⟨r, hr⟩ := hex
      have hL_le : b r - a r ≤ L_max :=
        Finset.single_le_sum (fun i _ => (sub_pos.mpr (hab i)).le) (Finset.mem_univ r)
      have hLr_pos : 0 < b r - a r := sub_pos.mpr (hab r)
      have hfreq_ge : (Real.pi / L_max) * (D : ℝ) ≤ boxFreq a b j := by
        have hcoord : Real.pi * ((j r + 1 : ℕ) : ℝ) / (b r - a r) ≤ boxFreq a b j := by
          unfold boxFreq
          rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.pi * ((j r + 1 : ℕ) : ℝ) / (b r - a r))]
          exact Real.sqrt_le_sqrt
            (Finset.single_le_sum (f := fun i => (Real.pi * ((j i + 1 : ℕ) : ℝ) / (b i - a i)) ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ r))
        have hD_le : (D : ℝ) ≤ ((j r + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : D ≤ j r + 1)
        have h1 : Real.pi * (D : ℝ) / L_max ≤ Real.pi * ((j r + 1 : ℕ) : ℝ) / (b r - a r) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hD_le Real.pi_pos.le) hLr_pos hL_le
        linarith [show (Real.pi / L_max) * (D : ℝ) = Real.pi * (D : ℝ) / L_max by ring]
      have hterm_le := hbd_all j y y'
      have hg_le := hCg (boxFreq a b j) (boxFreq_nonneg a b j)
      have hexp_split : Real.exp (-(l / 2) * boxFreq a b j) =
          Real.exp (-(l / 4) * boxFreq a b j) * Real.exp (-(l / 4) * boxFreq a b j) := by
        rw [← Real.exp_add]; congr 1; ring
      have hexp_D : Real.exp (-(l / 4) * boxFreq a b j) ≤ Real.exp (-c_rate * (D : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_
        have hmul := mul_le_mul_of_nonneg_left hfreq_ge (by positivity : 0 ≤ l / 4)
        dsimp only [c_rate]; linarith
      calc ‖term j‖ ≤ P * gFunc E l (boxFreq a b j) := hterm_le
        _ ≤ P * (C_g * Real.exp (-(l / 2) * boxFreq a b j)) := mul_le_mul_of_nonneg_left hg_le hP_nn
        _ = P * C_g * (Real.exp (-(l / 4) * boxFreq a b j) * Real.exp (-(l / 4) * boxFreq a b j)) := by
            rw [hexp_split]; ring
        _ ≤ P * C_g * (Real.exp (-c_rate * (D : ℝ)) * Real.exp (-(l / 4) * boxFreq a b j)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hexp_D (Real.exp_pos _).le) (by positivity)
        _ = (P * C_g * Real.exp (-c_rate * (D : ℝ))) * Real.exp (-(l / 4) * boxFreq a b j) := by ring
  have hsum_norm : Summable (fun j : Fin k → ℕ => ‖if j ∈ sD then 0 else term j‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hdom (hsum_exp.mul_left _)
  calc |∑' j : Fin k → ℕ, if j ∈ sD then 0 else term j|
      ≤ ∑' j : Fin k → ℕ, ‖if j ∈ sD then 0 else term j‖ := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' j : Fin k → ℕ, (P * C_g * Real.exp (-c_rate * (D : ℝ))) * Real.exp (-(l / 4) * boxFreq a b j) :=
        Summable.tsum_le_tsum hdom hsum_norm (hsum_exp.mul_left _)
    _ = (P * C_g * Real.exp (-c_rate * (D : ℝ))) * S_exp := tsum_mul_left
    _ = (P * C_g * S_exp) * Real.exp (-c_rate * (D : ℝ)) := by ring
    _ ≤ C_tot * Real.exp (-c_rate * (D : ℝ)) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        dsimp only [C_tot]; linarith

/-- Elementary alternating Taylor remainder bound for `cos` and `sin`. -/
private lemma abs_cos_sin_sub_taylor_le (D : ℕ) :
    ∀ x : ℝ,
      |Real.cos x - ∑ m ∈ Finset.range D, (-1 : ℝ) ^ m * x ^ (2 * m) / ((2 * m).factorial : ℝ)| ≤
        |x| ^ (2 * D) / ((2 * D).factorial : ℝ) ∧
      |Real.sin x - ∑ m ∈ Finset.range D, (-1 : ℝ) ^ m * x ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ)| ≤
        |x| ^ (2 * D + 1) / ((2 * D + 1).factorial : ℝ) := by
  have hint_pow : ∀ (n : ℕ) (x : ℝ),
      |∫ t in (0 : ℝ)..x, |t| ^ n / (n.factorial : ℝ)| ≤ |x| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
    intro n x
    have hcont : Continuous (fun t : ℝ => |t| ^ n / (n.factorial : ℝ)) := by fun_prop
    by_cases hx : 0 ≤ x
    · rw [abs_of_nonneg hx]
      have hpos_int : 0 ≤ ∫ t in (0 : ℝ)..x, |t| ^ n / (n.factorial : ℝ) :=
        intervalIntegral.integral_nonneg hx fun t _ => by positivity
      rw [abs_of_nonneg hpos_int]
      have hcongr : ∫ t in (0 : ℝ)..x, |t| ^ n / (n.factorial : ℝ) =
          ∫ t in (0 : ℝ)..x, t ^ n / (n.factorial : ℝ) :=
        intervalIntegral.integral_congr fun t ht => by
          have ht0 : 0 ≤ t := by rwa [Set.uIcc_of_le hx] at ht |> And.left
          rw [abs_of_nonneg ht0]
      rw [hcongr, intervalIntegral.integral_div, integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero]
      rw [div_div, ← Nat.cast_add_one, ← Nat.cast_mul, ← Nat.factorial_succ]
    · push Not at hx
      rw [intervalIntegral.integral_symm, abs_neg, abs_of_neg hx]
      have hpos_int : 0 ≤ ∫ t in x..(0 : ℝ), |t| ^ n / (n.factorial : ℝ) :=
        intervalIntegral.integral_nonneg hx.le fun t _ => by positivity
      rw [abs_of_nonneg hpos_int]
      have hcongr : ∫ t in x..(0 : ℝ), |t| ^ n / (n.factorial : ℝ) =
          ∫ t in x..(0 : ℝ), (-t) ^ n / (n.factorial : ℝ) :=
        intervalIntegral.integral_congr fun t ht => by
          have ht0 : t ≤ 0 := by rwa [Set.uIcc_of_le hx.le] at ht |> And.right
          rw [abs_of_nonpos ht0]
      rw [hcongr, intervalIntegral.integral_div]
      have hftc : ∫ t in x..(0 : ℝ), (-t) ^ n = (-x) ^ (n + 1) / ((n + 1 : ℕ) : ℝ) := by
        have hd : ∀ t ∈ Set.uIcc x (0 : ℝ),
            HasDerivAt (fun u : ℝ => -((-u) ^ (n + 1) / ((n + 1 : ℕ) : ℝ))) ((-t) ^ n) t := by
          intro t _
          have h1 : HasDerivAt (fun u : ℝ => -u) (-1) t := (hasDerivAt_id t).neg
          have h2 : HasDerivAt (fun u : ℝ => (-u) ^ (n + 1)) (((n + 1 : ℕ) : ℝ) * (-t) ^ n * (-1)) t :=
            (hasDerivAt_pow (n + 1) (-t)).comp t h1
          have h3 := (h2.div_const ((n + 1 : ℕ) : ℝ)).neg
          convert h3 using 1
          have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [hne]
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) _ _)]
        simp [zero_pow (Nat.succ_ne_zero n)]
      rw [hftc, div_div, ← Nat.cast_mul, ← Nat.factorial_succ]
  have hint_bound : ∀ (n : ℕ) (f : ℝ → ℝ) (hf : Continuous f),
      (∀ t : ℝ, |f t| ≤ |t| ^ n / (n.factorial : ℝ)) →
      ∀ x : ℝ, |∫ t in (0 : ℝ)..x, f t| ≤ |x| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
    intro n f hf hfb x
    by_cases hx : 0 ≤ x
    · calc |∫ t in (0 : ℝ)..x, f t|
          ≤ ∫ t in (0 : ℝ)..x, |f t| := intervalIntegral.abs_integral_le_integral_abs hx
        _ ≤ ∫ t in (0 : ℝ)..x, |t| ^ n / (n.factorial : ℝ) :=
            intervalIntegral.integral_mono_on hx (hf.abs.intervalIntegrable _ _)
              ((by fun_prop : Continuous fun t : ℝ => |t| ^ n / (n.factorial : ℝ)).intervalIntegrable _ _)
              fun t _ => hfb t
        _ ≤ |∫ t in (0 : ℝ)..x, |t| ^ n / (n.factorial : ℝ)| := le_abs_self _
        _ ≤ |x| ^ (n + 1) / ((n + 1).factorial : ℝ) := hint_pow n x
    · push Not at hx
      rw [intervalIntegral.integral_symm, abs_neg]
      calc |∫ t in x..(0 : ℝ), f t|
          ≤ ∫ t in x..(0 : ℝ), |f t| := intervalIntegral.abs_integral_le_integral_abs hx.le
        _ ≤ ∫ t in x..(0 : ℝ), |t| ^ n / (n.factorial : ℝ) :=
            intervalIntegral.integral_mono_on hx.le (hf.abs.intervalIntegrable _ _)
              ((by fun_prop : Continuous fun t : ℝ => |t| ^ n / (n.factorial : ℝ)).intervalIntegrable _ _)
              fun t _ => hfb t
        _ ≤ |∫ t in x..(0 : ℝ), |t| ^ n / (n.factorial : ℝ)| := le_abs_self _
        _ = |∫ t in (0 : ℝ)..x, |t| ^ n / (n.factorial : ℝ)| := by rw [intervalIntegral.integral_symm, abs_neg]
        _ ≤ |x| ^ (n + 1) / ((n + 1).factorial : ℝ) := hint_pow n x
  induction D with
  | zero =>
    intro x
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, mul_zero, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, zero_add, pow_one, Nat.factorial_one]
    exact ⟨Real.abs_cos_le_one x, Real.abs_sin_le_abs⟩
  | succ D ih =>
    intro x
    let R_c (u : ℝ) : ℝ := Real.cos u - ∑ m ∈ Finset.range (D + 1), (-1 : ℝ) ^ m * u ^ (2 * m) / ((2 * m).factorial : ℝ)
    let R_s0 (u : ℝ) : ℝ := Real.sin u - ∑ m ∈ Finset.range D, (-1 : ℝ) ^ m * u ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ)
    let R_s (u : ℝ) : ℝ := Real.sin u - ∑ m ∈ Finset.range (D + 1), (-1 : ℝ) ^ m * u ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ)
    have hRc_deriv : ∀ u : ℝ, HasDerivAt R_c (-R_s0 u) u := by
      intro u
      have hsum_d : HasDerivAt (fun t : ℝ => ∑ m ∈ Finset.range (D + 1), (-1 : ℝ) ^ m * t ^ (2 * m) / ((2 * m).factorial : ℝ))
          (∑ m ∈ Finset.range D, (-1 : ℝ) ^ (m + 1) * u ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ)) u := by
        have hsplit : (fun t : ℝ => ∑ m ∈ Finset.range (D + 1), (-1 : ℝ) ^ m * t ^ (2 * m) / ((2 * m).factorial : ℝ)) =
            fun t => (1 : ℝ) + ∑ m ∈ Finset.range D, (-1 : ℝ) ^ (m + 1) * t ^ (2 * (m + 1)) / ((2 * (m + 1)).factorial : ℝ) := by
          ext t; rw [Finset.sum_range_succ']; simp [add_comm]
        rw [hsplit]
        have hterm : ∀ m ∈ Finset.range D,
            HasDerivAt (fun t : ℝ => (-1 : ℝ) ^ (m + 1) * t ^ (2 * (m + 1)) / ((2 * (m + 1)).factorial : ℝ))
              ((-1 : ℝ) ^ (m + 1) * u ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ)) u := by
          intro m _
          have h1 := ((hasDerivAt_pow (2 * (m + 1)) u).const_mul ((-1 : ℝ) ^ (m + 1))).div_const ((2 * (m + 1)).factorial : ℝ)
          convert h1 using 1
          have hfac : ((2 * (m + 1)).factorial : ℝ) = ((2 * m + 2 : ℕ) : ℝ) * ((2 * m + 1).factorial : ℝ) := by
            rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
          have hne1 : ((2 * m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
          have hne2 : ((2 * m + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          rw [hfac, show 2 * (m + 1) - 1 = 2 * m + 1 by omega, show (2 * (m + 1) : ℕ) = 2 * m + 2 by omega]
          field_simp [hne1, hne2]
        simpa using (hasDerivAt_const u (1 : ℝ)).fun_add (HasDerivAt.fun_sum hterm)
      convert (Real.hasDerivAt_cos u).sub hsum_d using 1
      dsimp only [R_s0]
      have hneg_sum : ∑ m ∈ Finset.range D, (-1 : ℝ) ^ (m + 1) * u ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ) =
          -(∑ m ∈ Finset.range D, (-1 : ℝ) ^ m * u ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [pow_succ]; ring
      rw [hneg_sum]; ring
    have hRc_0 : R_c 0 = 0 := by
      dsimp only [R_c]; rw [Finset.sum_range_succ']
      have h0 : ∑ m ∈ Finset.range D, (-1 : ℝ) ^ (m + 1) * (0 : ℝ) ^ (2 * (m + 1)) / ((2 * (m + 1)).factorial : ℝ) = 0 :=
        Finset.sum_eq_zero fun m _ => by rw [zero_pow (by omega)]; simp
      simp [h0]
    have hRs0_cont : Continuous R_s0 :=
      Real.continuous_sin.sub (continuous_finset_sum_loc _ _ fun m _ =>
        (continuous_const.mul (continuous_pow (2 * m + 1))).div_const _)
    have hRc_cont : Continuous R_c :=
      Real.continuous_cos.sub (continuous_finset_sum_loc _ _ fun m _ =>
        (continuous_const.mul (continuous_pow (2 * m))).div_const _)
    have hRc_int : ∀ u : ℝ, R_c u = ∫ t in (0 : ℝ)..u, (-R_s0 t) := fun u => by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := u)
        (fun t _ => hRc_deriv t) (hRs0_cont.neg.intervalIntegrable _ _)
      linarith [h, hRc_0]
    have hRc_le : ∀ u : ℝ, |R_c u| ≤ |u| ^ (2 * (D + 1)) / ((2 * (D + 1)).factorial : ℝ) := fun u => by
      rw [hRc_int u, show 2 * (D + 1) = (2 * D + 1) + 1 by omega]
      exact hint_bound (2 * D + 1) (fun t => -R_s0 t) hRs0_cont.neg
        (fun t => by rw [abs_neg]; exact (ih t).2) u
    have hRs_deriv : ∀ u : ℝ, HasDerivAt R_s (R_c u) u := by
      intro u
      have hterm : ∀ m ∈ Finset.range (D + 1),
          HasDerivAt (fun t : ℝ => (-1 : ℝ) ^ m * t ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ))
            ((-1 : ℝ) ^ m * u ^ (2 * m) / ((2 * m).factorial : ℝ)) u := by
        intro m _
        have h1 := ((hasDerivAt_pow (2 * m + 1) u).const_mul ((-1 : ℝ) ^ m)).div_const ((2 * m + 1).factorial : ℝ)
        convert h1 using 1
        have hfac : ((2 * m + 1).factorial : ℝ) = ((2 * m + 1 : ℕ) : ℝ) * ((2 * m).factorial : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul]
        have hne1 : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hne2 : ((2 * m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        rw [hfac, Nat.add_sub_cancel]; field_simp [hne1, hne2]
      exact (Real.hasDerivAt_sin u).sub (HasDerivAt.fun_sum hterm)
    have hRs_0 : R_s 0 = 0 := by
      dsimp only [R_s]
      have h0 : ∑ m ∈ Finset.range (D + 1), (-1 : ℝ) ^ m * (0 : ℝ) ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ) = 0 :=
        Finset.sum_eq_zero fun m _ => by rw [zero_pow (by omega)]; simp
      simp [h0]
    have hRs_int : R_s x = ∫ t in (0 : ℝ)..x, R_c t := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := x)
        (fun t _ => hRs_deriv t) (hRc_cont.intervalIntegrable _ _)
      linarith [h, hRs_0]
    refine ⟨hRc_le x, ?_⟩
    change |R_s x| ≤ _
    rw [hRs_int]
    exact hint_bound (2 * (D + 1)) R_c hRc_cont hRc_le x

/-- Exponential separable approximation for `freeKernel k E 1 (y - y')` on any bounded set `U`,
obtained by truncating the Fourier integral at `‖ξ‖ ≤ Λ = D / (4 * A_box)` and expanding
`cos ⟪y - y', ξ⟫` to Taylor degree `< 2 * D` in monomials `y^α` (`α : Fin k → Fin (2 * D)`). -/
private lemma freeKernel_hasExpSeparableApprox {k : ℕ} (hk : 1 ≤ k) {E : ℝ} (hE : E < Real.pi ^ 2)
    {U : Set (Euc k)} {A_box : ℝ} (hA : 1 ≤ A_box) (hU : ∀ y ∈ U, ∀ y' ∈ U, ‖y - y'‖ ≤ A_box) :
    HasExpSeparableApprox U (fun y y' => freeKernel k E 1 (y - y')) := by
  have hE1 : E < Real.pi ^ 2 / (1 : ℝ) ^ 2 := by simpa using hE
  obtain ⟨C_g, hCg_pos, hCg⟩ := FreeSlab.gFunc_exp_decay one_pos hE1
  have hint_exp4 : Integrable (fun ξ : Euc k => Real.exp (-(1 / 4 : ℝ) * ‖ξ‖)) :=
    integrable_exp_neg_norm_loc (by norm_num)
  set I_exp4 : ℝ := ∫ ξ : Euc k, Real.exp (-(1 / 4 : ℝ) * ‖ξ‖)
  have hIexp4_nn : 0 ≤ I_exp4 := integral_nonneg fun _ => (Real.exp_pos _).le
  set I_g : ℝ := ∫ ξ : Euc k, gFunc E 1 ‖ξ‖
  have hIg_nn : 0 ≤ I_g := integral_nonneg fun ξ => (FreeSlab.gFunc_pos one_pos hE1 (norm_nonneg ξ)).le
  set pref : ℝ := (2 * Real.pi) ^ (-(k : ℝ))
  have hpref_pos : 0 < pref := Real.rpow_pos_of_pos (by positivity) _
  set C_tot : ℝ := pref * (C_g * I_exp4 + I_g) + 1
  set c_rate : ℝ := min (1 / (16 * A_box)) (2 * Real.log 2)
  have hCtot_pos : 0 < C_tot := by positivity
  have hcrate_pos : 0 < c_rate := lt_min (by positivity) (mul_pos two_pos (Real.log_pos one_lt_two))
  refine ⟨C_tot, hCtot_pos, c_rate, hcrate_pos, fun D hD => ?_⟩
  set Λ : ℝ := (D : ℝ) / (4 * A_box)
  have hΛ_pos : 0 < Λ := by
    have : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
    positivity
  let BΛ : Set (Euc k) := Metric.closedBall (0 : Euc k) Λ
  have hBΛ_cpt : IsCompact BΛ := isCompact_closedBall (0 : Euc k) Λ
  have hBΛ_meas : MeasurableSet BΛ := hBΛ_cpt.isClosed.measurableSet
  -- Define monomial basis indexed by α : Fin k → Fin (2 * D)
  let e : Fin ((2 * D) ^ k) ≃ (Fin k → Fin (2 * D)) :=
    (Fintype.equivFinOfCardEq (show Fintype.card (Fin k → Fin (2 * D)) = (2 * D) ^ k by simp)).symm
  -- Degree map degOf g : Fin k → Fin (2 * D) for g : Fin (2 * m) → Option (Fin k) (m < D)
  let degOf {m : ℕ} (hm : m < D) (g : Fin (2 * m) → Option (Fin k)) : Fin k → Fin (2 * D) :=
    fun r => ⟨(Finset.univ.filter (fun p : Fin (2 * m) => g p = some r)).card, by
      calc (Finset.univ.filter (fun p : Fin (2 * m) => g p = some r)).card
          ≤ (Finset.univ : Finset (Fin (2 * m))).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = 2 * m := by simp
        _ < 2 * D := by omega⟩
  -- Coefficient of y^α in ∏ p, F(g p): depends only on (y', ξ, g)!
  let coeffG {m : ℕ} (hm : m < D) (g : Fin (2 * m) → Option (Fin k)) (y' ξ : Euc k) : ℝ :=
    (∏ r : Fin k, (ξ r) ^ (degOf hm g r).1) *
      (-⟪y', ξ⟫) ^ (Finset.univ.filter (fun p : Fin (2 * m) => g p = none)).card
  have hprod_factor : ∀ (m : ℕ) (hm : m < D) (g : Fin (2 * m) → Option (Fin k)) (y y' ξ : Euc k),
      (∏ p : Fin (2 * m), match g p with | some r => y r * ξ r | none => -⟪y', ξ⟫) =
        (∏ r : Fin k, (y r) ^ (degOf hm g r).1) * coeffG hm g y' ξ := by
    intro m hm g y y' ξ
    let f : Option (Fin k) → ℝ := fun o => match o with | some r => y r * ξ r | none => -⟪y', ξ⟫
    have hfib := Finset.prod_fiberwise_of_maps_to (s := Finset.univ)
      (t := (Finset.univ : Finset (Option (Fin k)))) (g := g) (f := fun p => f (g p))
      (fun _ _ => Finset.mem_univ _)
    rw [← hfib]
    have heach : ∀ o : Option (Fin k),
        ∏ p ∈ Finset.univ.filter (fun p : Fin (2 * m) => g p = o), f (g p) =
          (f o) ^ (Finset.univ.filter (fun p : Fin (2 * m) => g p = o)).card := fun o => by
      rw [← Finset.prod_const]
      exact Finset.prod_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
    simp_rw [heach]
    rw [Fintype.prod_option]
    dsimp only [f, coeffG, degOf]
    simp_rw [mul_pow]
    rw [Finset.prod_mul_distrib]
    ring
  -- Define φ_s(y) = ∏ r, (y r)^(e s r) and ψ_s(y') = pref * ∫_{BΛ} gFunc(‖ξ‖) * (∑ m < D, (-1)^m/(2m)! * ∑_{degOf g = e s} coeffG g y' ξ)
  let φ : Fin ((2 * D) ^ k) → Euc k → ℝ := fun s y => ∏ r : Fin k, (y r) ^ (e s r).1
  let ψ_integrand (s : Fin ((2 * D) ^ k)) (y' ξ : Euc k) : ℝ :=
    gFunc E 1 ‖ξ‖ *
      ∑ m : Fin D, ((-1 : ℝ) ^ m.1 / ((2 * m.1).factorial : ℝ)) *
        ∑ g ∈ Finset.univ.filter (fun g : Fin (2 * m.1) → Option (Fin k) => degOf m.2 g = e s),
          coeffG m.2 g y' ξ
  let ψ : Fin ((2 * D) ^ k) → Euc k → ℝ := fun s y' => pref * ∫ ξ in BΛ, ψ_integrand s y' ξ
  have hφ_cont : ∀ s, Continuous (φ s) := fun s =>
    continuous_finset_prod_loc Finset.univ _ fun r _ => (PiLp.continuous_apply 2 _ r).pow (e s r).1
  have hψ_cont : ∀ s, Continuous (ψ s) := by
    intro s
    refine continuous_const.mul ?_
    rw [continuous_iff_continuousAt]
    intro y₀
    have hcont_joint : Continuous (fun p : Euc k × Euc k => ψ_integrand s p.1 p.2) := by
      dsimp only [ψ_integrand]
      refine ((FreeSlab.continuousOn_gFunc one_pos hE1).comp_continuous
        (continuous_norm.comp continuous_snd) fun _ => norm_nonneg _).mul ?_
      refine continuous_finset_sum_loc Finset.univ _ fun m _ => continuous_const.mul ?_
      refine continuous_finset_sum_loc _ _ fun g _ => ?_
      dsimp only [coeffG]
      refine (continuous_finset_prod_loc Finset.univ _ fun r _ =>
        ((PiLp.continuous_apply 2 _ r).comp continuous_snd).pow _).mul ?_
      exact ((continuous_fst.inner continuous_snd).neg).pow _
    obtain ⟨M_bd, hMbd⟩ := (isCompact_closedBall y₀ 1 |>.prod hBΛ_cpt).exists_bound_of_continuousOn
      hcont_joint.continuousOn
    have hcont_ball : ContinuousOn (fun y' : Euc k => ∫ ξ in BΛ, ψ_integrand s y' ξ)
        (Metric.ball y₀ 1) := by
      refine MeasureTheory.continuousOn_of_dominated
        (bound := fun _ : Euc k => max M_bd 0) ?_ ?_
        (integrableOn_const hBΛ_cpt.measure_lt_top.ne) ?_
      · intro y' _
        exact (hcont_joint.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      · intro y' hy'
        refine (ae_restrict_mem hBΛ_meas).mono fun ξ hξ => ?_
        exact (hMbd (y', ξ) ⟨Metric.ball_subset_closedBall hy', hξ⟩).trans (le_max_left _ _)
      · refine Eventually.of_forall fun ξ => ?_
        exact (hcont_joint.comp (continuous_id.prodMk continuous_const)).continuousOn
    exact hcont_ball.continuousAt (Metric.ball_mem_nhds y₀ one_pos)
  refine ⟨(2 * D) ^ k, φ, ψ, le_rfl, hφ_cont, hψ_cont, fun y hy y' hy' => ?_⟩
  -- Identify ∑ s, φ s y * ψ s y' = pref * ∫_{BΛ} (∑ m < D, (-1)^m ⟪y - y', ξ⟫^(2m) / (2m)!) * gFunc(‖ξ‖) dξ
  have hinner_eq : ∀ ξ : Euc k,
      ∑ s : Fin ((2 * D) ^ k), φ s y * ψ_integrand s y' ξ =
        (∑ m ∈ Finset.range D, (-1 : ℝ) ^ m * ⟪y - y', ξ⟫ ^ (2 * m) / ((2 * m).factorial : ℝ)) *
          gFunc E 1 ‖ξ‖ := by
    intro ξ
    have hrew : ∀ m : Fin D,
        ⟪y - y', ξ⟫ ^ (2 * m.1) =
          ∑ α : Fin k → Fin (2 * D), (∏ r : Fin k, (y r) ^ (α r).1) *
            ∑ g ∈ Finset.univ.filter (fun g : Fin (2 * m.1) → Option (Fin k) => degOf m.2 g = α),
              coeffG m.2 g y' ξ := by
      intro m
      have hdot : ⟪y - y', ξ⟫ = ∑ o : Option (Fin k), match o with | some r => y r * ξ r | none => -⟪y', ξ⟫ := by
        rw [inner_sub_left, Fintype.sum_option, add_comm]
        congr 1
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        refine Finset.sum_congr rfl fun r _ => by simp [mul_comm]
      rw [hdot, Fintype.sum_pow]
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
        (t := (Finset.univ : Finset (Fin k → Fin (2 * D)))) (g := degOf m.2)
        (fun _ _ => Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g hg => ?_
      rw [hprod_factor m.1 m.2 g y y' ξ, (Finset.mem_filter.mp hg).2]
    rw [mul_comm _ (gFunc E 1 ‖ξ‖), ← Fin.sum_univ_eq_sum_range]
    dsimp only [ψ_integrand, φ]
    simp_rw [← mul_assoc (∏ r : Fin k, (y r) ^ (e _ r).1), mul_comm (∏ r : Fin k, (y r) ^ (e _ r).1) (gFunc E 1 ‖ξ‖),
      mul_assoc (gFunc E 1 ‖ξ‖), ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hrew m, ← Equiv.sum_comp e, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [mul_div_assoc, Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    ring
  have hsum_int_eq : ∑ s : Fin ((2 * D) ^ k), φ s y * ψ s y' =
      pref * ∫ ξ in BΛ,
        (∑ m ∈ Finset.range D, (-1 : ℝ) ^ m * ⟪y - y', ξ⟫ ^ (2 * m) / ((2 * m).factorial : ℝ)) *
          gFunc E 1 ‖ξ‖ := by
    dsimp only [ψ]
    simp_rw [← mul_assoc, mul_comm (φ _ y) pref, mul_assoc pref, ← Finset.mul_sum]
    congr 1
    simp_rw [← integral_const_mul]
    rw [← integral_finset_sum_loc]
    · refine setIntegral_congr_fun hBΛ_meas fun ξ _ => hinner_eq ξ
    · intro s _
      have hc : Continuous (fun ξ : Euc k => φ s y * ψ_integrand s y' ξ) := by
        dsimp only [ψ_integrand]
        refine continuous_const.mul (((FreeSlab.continuousOn_gFunc one_pos hE1).comp_continuous
          continuous_norm fun _ => norm_nonneg _).mul ?_)
        refine continuous_finset_sum_loc Finset.univ _ fun m _ => continuous_const.mul ?_
        refine continuous_finset_sum_loc _ _ fun g _ => ?_
        dsimp only [coeffG]
        exact (continuous_finset_prod_loc Finset.univ _ fun r _ =>
          (PiLp.continuous_apply 2 _ r).pow _).mul ((continuous_const.inner continuous_id).neg.pow _)
      exact hc.continuousOn.integrableOn_compact hBΛ_cpt
  -- Split freeKernel = pref * ∫_{BΛ} + pref * ∫_{BΛᶜ}
  rw [hsum_int_eq]
  dsimp only
  unfold freeKernel
  rw [show (2 * Real.pi) ^ (-(k : ℝ)) = pref from rfl]
  have hint_full := freeKernel_integrable_cos_gFunc (k := k) one_pos hE1 (y - y')
  have hsplit_full : ∫ ξ : Euc k, Real.cos ⟪y - y', ξ⟫ * gFunc E 1 ‖ξ‖ =
      (∫ ξ in BΛ, Real.cos ⟪y - y', ξ⟫ * gFunc E 1 ‖ξ‖) +
      (∫ ξ in BΛᶜ, Real.cos ⟪y - y', ξ⟫ * gFunc E 1 ‖ξ‖) :=
    (integral_add_compl hBΛ_meas hint_full).symm
  have hint_tay : IntegrableOn (fun ξ : Euc k =>
      (∑ m ∈ Finset.range D, (-1 : ℝ) ^ m * ⟪y - y', ξ⟫ ^ (2 * m) / ((2 * m).factorial : ℝ)) *
        gFunc E 1 ‖ξ‖) BΛ := by
    have hc : Continuous (fun ξ : Euc k =>
        (∑ m ∈ Finset.range D, (-1 : ℝ) ^ m * ⟪y - y', ξ⟫ ^ (2 * m) / ((2 * m).factorial : ℝ)) *
          gFunc E 1 ‖ξ‖) :=
      (continuous_finset_sum_loc _ _ fun m _ =>
        (continuous_const.mul ((continuous_const.inner continuous_id).pow (2 * m))).div_const _).mul
        ((FreeSlab.continuousOn_gFunc one_pos hE1).comp_continuous continuous_norm fun _ => norm_nonneg _)
    exact hc.continuousOn.integrableOn_compact hBΛ_cpt
  rw [← mul_sub, abs_mul, abs_of_pos hpref_pos, hsplit_full,
    show (∫ ξ in BΛ, Real.cos ⟪y - y', ξ⟫ * gFunc E 1 ‖ξ‖) + (∫ ξ in BΛᶜ, Real.cos ⟪y - y', ξ⟫ * gFunc E 1 ‖ξ‖) -
        (∫ ξ in BΛ, (∑ m ∈ Finset.range D, (-1 : ℝ) ^ m * ⟪y - y', ξ⟫ ^ (2 * m) / ((2 * m).factorial : ℝ)) * gFunc E 1 ‖ξ‖) =
      (∫ ξ in BΛ, (Real.cos ⟪y - y', ξ⟫ - ∑ m ∈ Finset.range D, (-1 : ℝ) ^ m * ⟪y - y', ξ⟫ ^ (2 * m) / ((2 * m).factorial : ℝ)) *
        gFunc E 1 ‖ξ‖) +
      (∫ ξ in BΛᶜ, Real.cos ⟪y - y', ξ⟫ * gFunc E 1 ‖ξ‖) by
    rw [add_sub_right_comm, ← integral_sub hint_full.integrableOn hint_tay]; simp_rw [sub_mul]]
  -- Bound the core integral on BΛ: |⟪y - y', ξ⟫| ≤ A_box * Λ = D / 4 ⇒ Taylor error ≤ (1/2)^(2D) = exp(-(2 log 2) D)
  have hcore_bd : |∫ ξ in BΛ, (Real.cos ⟪y - y', ξ⟫ -
      ∑ m ∈ Finset.range D, (-1 : ℝ) ^ m * ⟪y - y', ξ⟫ ^ (2 * m) / ((2 * m).factorial : ℝ)) *
      gFunc E 1 ‖ξ‖| ≤ I_g * Real.exp (-c_rate * (D : ℝ)) := by
    have h2D_err : ((D : ℝ) / 4) ^ (2 * D) / ((2 * D).factorial : ℝ) ≤ Real.exp (-c_rate * (D : ℝ)) := by
      have hfac_exp : (2 * (D : ℝ)) ^ (2 * D) / ((2 * D).factorial : ℝ) ≤ Real.exp (2 * (D : ℝ)) :=
        Real.pow_div_factorial_le_exp (2 * (D : ℝ)) (by positivity) (2 * D)
      have he1_lt4 : Real.exp 1 ≤ 4 := by
        have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
        have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
          rw [Real.exp_neg] at h1
          have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
          have := mul_le_mul_of_nonneg_right h1 hpos.le
          rw [inv_mul_cancel₀ hpos.ne'] at this; linarith
        have h3 : Real.exp (1 : ℝ) = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
          rw [← Real.exp_add]; norm_num
        rw [h3]; nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      have hrew : ((D : ℝ) / 4) ^ (2 * D) / ((2 * D).factorial : ℝ) =
          (1 / 8 : ℝ) ^ (2 * D) * ((2 * (D : ℝ)) ^ (2 * D) / ((2 * D).factorial : ℝ)) := by
        rw [← mul_div_assoc, ← mul_pow]; congr 2; ring
      have hexp_2D : Real.exp (2 * (D : ℝ)) = (Real.exp 1) ^ (2 * D) := by
        rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
      have hpow_le : (1 / 8 : ℝ) ^ (2 * D) * (Real.exp 1) ^ (2 * D) ≤ (1 / 2 : ℝ) ^ (2 * D) := by
        rw [← mul_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ (2 * D)
        linarith
      have hhalf_eq : (1 / 2 : ℝ) ^ (2 * D) = Real.exp (-(2 * Real.log 2) * (D : ℝ)) := by
        rw [show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by
          rw [Real.exp_neg, Real.exp_log two_pos]; ring, ← Real.exp_natCast_mul]
        congr 1; push_cast; ring
      have hcr_le : Real.exp (-(2 * Real.log 2) * (D : ℝ)) ≤ Real.exp (-c_rate * (D : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_
        have hle : c_rate ≤ 2 * Real.log 2 := min_le_right _ _
        nlinarith [show (0 : ℝ) ≤ (D : ℝ) from Nat.cast_nonneg D]
      calc ((D : ℝ) / 4) ^ (2 * D) / ((2 * D).factorial : ℝ)
          = (1 / 8 : ℝ) ^ (2 * D) * ((2 * (D : ℝ)) ^ (2 * D) / ((2 * D).factorial : ℝ)) := hrew
        _ ≤ (1 / 8 : ℝ) ^ (2 * D) * Real.exp (2 * (D : ℝ)) :=
            mul_le_mul_of_nonneg_left hfac_exp (by positivity)
        _ = (1 / 8 : ℝ) ^ (2 * D) * (Real.exp 1) ^ (2 * D) := by rw [hexp_2D]
        _ ≤ (1 / 2 : ℝ) ^ (2 * D) := hpow_le
        _ = Real.exp (-(2 * Real.log 2) * (D : ℝ)) := hhalf_eq
        _ ≤ Real.exp (-c_rate * (D : ℝ)) := hcr_le
    calc |∫ ξ in BΛ, (Real.cos ⟪y - y', ξ⟫ -
            ∑ m ∈ Finset.range D, (-1 : ℝ) ^ m * ⟪y - y', ξ⟫ ^ (2 * m) / ((2 * m).factorial : ℝ)) * gFunc E 1 ‖ξ‖|
        ≤ ∫ ξ in BΛ, ‖(Real.cos ⟪y - y', ξ⟫ -
            ∑ m ∈ Finset.range D, (-1 : ℝ) ^ m * ⟪y - y', ξ⟫ ^ (2 * m) / ((2 * m).factorial : ℝ)) * gFunc E 1 ‖ξ‖‖ := by
          rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      _ ≤ ∫ ξ in BΛ, Real.exp (-c_rate * (D : ℝ)) * gFunc E 1 ‖ξ‖ := by
          refine setIntegral_mono_on ?_
            ((freeKernel_integrable_gFunc one_pos hE1).const_mul _).integrableOn hBΛ_meas fun ξ hξ => ?_
          · exact ((hint_full.integrableOn.sub hint_tay).congr_fun
              (fun ξ _ => by simp [sub_mul]) hBΛ_meas).norm
          · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (FreeSlab.gFunc_pos one_pos hE1 (norm_nonneg ξ))]
            refine mul_le_mul_of_nonneg_right ?_ (FreeSlab.gFunc_pos one_pos hE1 (norm_nonneg ξ)).le
            have hξ_le : ‖ξ‖ ≤ Λ := by simpa [BΛ, Metric.mem_closedBall, dist_zero_right] using hξ
            have hdot_le : |⟪y - y', ξ⟫| ≤ (D : ℝ) / 4 := by
              calc |⟪y - y', ξ⟫| ≤ ‖y - y'‖ * ‖ξ‖ := abs_real_inner_le_norm _ _
                _ ≤ A_box * Λ := mul_le_mul (hU y hy y' hy') hξ_le (norm_nonneg ξ) (by linarith)
                _ = (D : ℝ) / 4 := by dsimp only [Λ]; field_simp [show A_box ≠ 0 by linarith]
            exact ((abs_cos_sin_sub_taylor_le D ⟪y - y', ξ⟫).1).trans
              ((div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hdot_le (2 * D))
                (Nat.cast_nonneg _)).trans h2D_err)
      _ ≤ ∫ ξ : Euc k, Real.exp (-c_rate * (D : ℝ)) * gFunc E 1 ‖ξ‖ :=
          setIntegral_le_integral ((freeKernel_integrable_gFunc one_pos hE1).const_mul _)
            (Eventually.of_forall fun ξ => mul_nonneg (Real.exp_pos _).le (FreeSlab.gFunc_pos one_pos hE1 (norm_nonneg _)).le)
      _ = I_g * Real.exp (-c_rate * (D : ℝ)) := by rw [integral_const_mul]; ring
  -- Bound the tail integral on BΛᶜ: ‖ξ‖ > Λ ⇒ gFunc(‖ξ‖) ≤ C_g * exp(-Λ/4) * exp(-‖ξ‖/4)
  have htail_bd : |∫ ξ in BΛᶜ, Real.cos ⟪y - y', ξ⟫ * gFunc E 1 ‖ξ‖| ≤
      C_g * I_exp4 * Real.exp (-c_rate * (D : ℝ)) := by
    have hΛ4 : Real.exp (-(1 / 4 : ℝ) * Λ) ≤ Real.exp (-c_rate * (D : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      have hle : c_rate ≤ 1 / (16 * A_box) := min_le_left _ _
      have h1 : (1 / 4 : ℝ) * Λ = (1 / (16 * A_box)) * (D : ℝ) := by dsimp only [Λ]; ring
      nlinarith [show (0 : ℝ) ≤ (D : ℝ) from Nat.cast_nonneg D]
    calc |∫ ξ in BΛᶜ, Real.cos ⟪y - y', ξ⟫ * gFunc E 1 ‖ξ‖|
        ≤ ∫ ξ in BΛᶜ, ‖Real.cos ⟪y - y', ξ⟫ * gFunc E 1 ‖ξ‖‖ := by
          rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      _ ≤ ∫ ξ in BΛᶜ, (C_g * Real.exp (-c_rate * (D : ℝ))) * Real.exp (-(1 / 4 : ℝ) * ‖ξ‖) := by
          refine setIntegral_mono_on hint_full.integrableOn.norm
            (hint_exp4.const_mul _).integrableOn hBΛ_meas.compl fun ξ hξ => ?_
          have hξ_gt : Λ < ‖ξ‖ := by
            simpa [BΛ, Metric.mem_closedBall, dist_zero_right] using hξ
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (FreeSlab.gFunc_pos one_pos hE1 (norm_nonneg ξ))]
          have h1 : |Real.cos ⟪y - y', ξ⟫| * gFunc E 1 ‖ξ‖ ≤ gFunc E 1 ‖ξ‖ :=
            mul_le_of_le_one_left (FreeSlab.gFunc_pos one_pos hE1 (norm_nonneg ξ)).le (Real.abs_cos_le_one _)
          have h2 : gFunc E 1 ‖ξ‖ ≤ C_g * Real.exp (-(1 / 2 : ℝ) * ‖ξ‖) := hCg ‖ξ‖ (norm_nonneg ξ)
          have hsplit : Real.exp (-(1 / 2 : ℝ) * ‖ξ‖) =
              Real.exp (-(1 / 4 : ℝ) * ‖ξ‖) * Real.exp (-(1 / 4 : ℝ) * ‖ξ‖) := by
            rw [← Real.exp_add]; congr 1; ring
          have h3 : Real.exp (-(1 / 4 : ℝ) * ‖ξ‖) ≤ Real.exp (-(1 / 4 : ℝ) * Λ) :=
            Real.exp_le_exp.mpr (by linarith)
          calc |Real.cos ⟪y - y', ξ⟫| * gFunc E 1 ‖ξ‖
              ≤ C_g * (Real.exp (-(1 / 4 : ℝ) * ‖ξ‖) * Real.exp (-(1 / 4 : ℝ) * ‖ξ‖)) := by
                rw [← hsplit]; exact h1.trans h2
            _ ≤ C_g * (Real.exp (-c_rate * (D : ℝ)) * Real.exp (-(1 / 4 : ℝ) * ‖ξ‖)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right (h3.trans hΛ4) (Real.exp_pos _).le) hCg_pos.le
            _ = (C_g * Real.exp (-c_rate * (D : ℝ))) * Real.exp (-(1 / 4 : ℝ) * ‖ξ‖) := by ring
      _ ≤ ∫ ξ : Euc k, (C_g * Real.exp (-c_rate * (D : ℝ))) * Real.exp (-(1 / 4 : ℝ) * ‖ξ‖) :=
          setIntegral_le_integral (hint_exp4.const_mul _)
            (Eventually.of_forall fun _ => by positivity)
      _ = C_g * I_exp4 * Real.exp (-c_rate * (D : ℝ)) := by rw [integral_const_mul]; ring
  calc pref * |(∫ ξ in BΛ, (Real.cos ⟪y - y', ξ⟫ -
          ∑ m ∈ Finset.range D, (-1 : ℝ) ^ m * ⟪y - y', ξ⟫ ^ (2 * m) / ((2 * m).factorial : ℝ)) * gFunc E 1 ‖ξ‖) +
          (∫ ξ in BΛᶜ, Real.cos ⟪y - y', ξ⟫ * gFunc E 1 ‖ξ‖)|
      ≤ pref * (|∫ ξ in BΛ, (Real.cos ⟪y - y', ξ⟫ -
          ∑ m ∈ Finset.range D, (-1 : ℝ) ^ m * ⟪y - y', ξ⟫ ^ (2 * m) / ((2 * m).factorial : ℝ)) * gFunc E 1 ‖ξ‖| +
          |∫ ξ in BΛᶜ, Real.cos ⟪y - y', ξ⟫ * gFunc E 1 ‖ξ‖|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) hpref_pos.le
    _ ≤ pref * (I_g * Real.exp (-c_rate * (D : ℝ)) + C_g * I_exp4 * Real.exp (-c_rate * (D : ℝ))) :=
        mul_le_mul_of_nonneg_left (add_le_add hcore_bd htail_bd) hpref_pos.le
    _ = (pref * (C_g * I_exp4 + I_g)) * Real.exp (-c_rate * (D : ℝ)) := by ring
    _ ≤ C_tot * Real.exp (-c_rate * (D : ℝ)) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        dsimp only [C_tot]; linarith

/-! ## Section 5: Ball-Rescaling Limit (`η → 0⁺`), `schattenSum` Convergence, and `l = 1` Theorem -/

private lemma singularValue_comp_linearIsometryEquiv
    {H₁ H₁' H₂ H₂' : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₁'] [InnerProductSpace ℝ H₁']
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    [NormedAddCommGroup H₂'] [InnerProductSpace ℝ H₂']
    (U₁ : H₁' ≃ₗᵢ[ℝ] H₁) (U₂ : H₂ ≃ₗᵢ[ℝ] H₂') (T : H₁ →L[ℝ] H₂) (m : ℕ) :
    singularValue (U₂.toLinearIsometry.toContinuousLinearMap.comp
      (T.comp U₁.toLinearIsometry.toContinuousLinearMap)) m =
      singularValue T m := by
  have hU₁ : ‖U₁.toLinearIsometry.toContinuousLinearMap‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by rw [one_mul]; exact (U₁.norm_map x).le
  have hU₂ : ‖U₂.toLinearIsometry.toContinuousLinearMap‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by rw [one_mul]; exact (U₂.norm_map x).le
  have hU₁s : ‖U₁.symm.toLinearIsometry.toContinuousLinearMap‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by rw [one_mul]; exact (U₁.symm.norm_map x).le
  have hU₂s : ‖U₂.symm.toLinearIsometry.toContinuousLinearMap‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by rw [one_mul]; exact (U₂.symm.norm_map x).le
  apply le_antisymm
  · calc singularValue (U₂.toLinearIsometry.toContinuousLinearMap.comp
            (T.comp U₁.toLinearIsometry.toContinuousLinearMap)) m
        ≤ ‖U₂.toLinearIsometry.toContinuousLinearMap‖ *
            singularValue (T.comp U₁.toLinearIsometry.toContinuousLinearMap) m :=
          singularValue_ideal_le _ _ m
      _ ≤ 1 * (singularValue T m * ‖U₁.toLinearIsometry.toContinuousLinearMap‖) :=
          mul_le_mul hU₂
            (singularValue_comp_right_le T U₁.toLinearIsometry.toContinuousLinearMap m)
            (singularValue_nonneg _ m) zero_le_one
      _ ≤ 1 * (singularValue T m * 1) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hU₁ (singularValue_nonneg T m)) zero_le_one
      _ = singularValue T m := by ring
  · have hback : T = U₂.symm.toLinearIsometry.toContinuousLinearMap.comp
        ((U₂.toLinearIsometry.toContinuousLinearMap.comp
          (T.comp U₁.toLinearIsometry.toContinuousLinearMap)).comp
          U₁.symm.toLinearIsometry.toContinuousLinearMap) := by
      ext x; simp
    conv_lhs => rw [hback]
    calc singularValue (U₂.symm.toLinearIsometry.toContinuousLinearMap.comp
            ((U₂.toLinearIsometry.toContinuousLinearMap.comp
              (T.comp U₁.toLinearIsometry.toContinuousLinearMap)).comp
              U₁.symm.toLinearIsometry.toContinuousLinearMap)) m
        ≤ ‖U₂.symm.toLinearIsometry.toContinuousLinearMap‖ *
            singularValue ((U₂.toLinearIsometry.toContinuousLinearMap.comp
              (T.comp U₁.toLinearIsometry.toContinuousLinearMap)).comp
              U₁.symm.toLinearIsometry.toContinuousLinearMap) m :=
          singularValue_ideal_le _ _ m
      _ ≤ 1 * (singularValue (U₂.toLinearIsometry.toContinuousLinearMap.comp
              (T.comp U₁.toLinearIsometry.toContinuousLinearMap)) m *
            ‖U₁.symm.toLinearIsometry.toContinuousLinearMap‖) :=
          mul_le_mul hU₂s (singularValue_comp_right_le _ _ m)
            (singularValue_nonneg _ m) zero_le_one
      _ ≤ 1 * (singularValue (U₂.toLinearIsometry.toContinuousLinearMap.comp
              (T.comp U₁.toLinearIsometry.toContinuousLinearMap)) m * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hU₁s
            (singularValue_nonneg _ m)) zero_le_one
      _ = singularValue (U₂.toLinearIsometry.toContinuousLinearMap.comp
            (T.comp U₁.toLinearIsometry.toContinuousLinearMap)) m := by ring

private lemma schattenSum_smul_pos {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {c q : ℝ} (hc : 0 < c) (T : H₁ →L[ℝ] H₂) :
    schattenSum (c • T) q = c ^ q * schattenSum T q := by
  unfold schattenSum
  simp_rw [singularValue_smul, abs_of_pos hc,
    Real.mul_rpow hc.le (singularValue_nonneg T _), tsum_mul_left]

/-- Embedding a finite matrix `A : Matrix (Fin n) (Fin n) ℝ` into any Hilbert space `V` via an
orthonormal system `e : Fin n → V` preserves all singular values and hence `schattenSum`. -/
private lemma exists_embedMatrix_clm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {n : ℕ} (e : Fin n → V) (he : Orthonormal ℝ e) (A : Matrix (Fin n) (Fin n) ℝ) :
    ∃ B₀ : V →L[ℝ] V,
      (∀ f g : V, ⟪g, B₀ f⟫ = ∑ i : Fin n, ∑ j : Fin n, A i j * ⟪g, e i⟫ * ⟪e j, f⟫) ∧
      (∀ m : ℕ, singularValue B₀ m = singularValue (Matrix.toEuclideanLin A).toContinuousLinearMap m) ∧
      ∀ q : ℝ, schattenSum B₀ q = matrixSchattenSum q A := by
  have he_ip : ∀ i j : Fin n, ⟪e i, e j⟫ = if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp he
  let P_lin : Euc n →ₗ[ℝ] V :=
    { toFun := fun v => ∑ j : Fin n, v j • e j
      map_add' := fun u v => by
        simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum] }
  have hP_norm : ∀ v : Euc n, ‖P_lin v‖ = ‖v‖ := fun v => by
    have hsq : ‖P_lin v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
      dsimp only [P_lin, LinearMap.coe_mk, AddHom.coe_mk]
      simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, he_ip]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · simp [Real.norm_eq_abs, sq]
      · intro j _ hji; simp [hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    nlinarith [norm_nonneg (P_lin v), norm_nonneg v]
  let P : Euc n →L[ℝ] V := P_lin.mkContinuous 1 fun v => by rw [one_mul, hP_norm v]
  let Q_lin : V →ₗ[ℝ] Euc n :=
    { toFun := fun f => WithLp.toLp 2 fun j : Fin n => ⟪e j, f⟫
      map_add' := fun f g => by ext j; simp [inner_add_right]
      map_smul' := fun c f => by ext j; simp [real_inner_smul_right] }
  have hQ_norm : ∀ f : V, ‖Q_lin f‖ ≤ ‖f‖ := fun f => by
    have hbes : ‖Q_lin f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
      have hnn : 0 ≤ ‖f - P_lin (Q_lin f)‖ ^ 2 := sq_nonneg _
      have hexp : ‖f - P_lin (Q_lin f)‖ ^ 2 = ‖f‖ ^ 2 - ‖Q_lin f‖ ^ 2 := by
        rw [norm_sub_sq_real, hP_norm (Q_lin f)]
        have hcross : ⟪f, P_lin (Q_lin f)⟫ = ‖Q_lin f‖ ^ 2 := by
          dsimp only [P_lin, Q_lin, LinearMap.coe_mk, AddHom.coe_mk]
          rw [inner_sum, EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [real_inner_smul_right, real_inner_comm (e j) f]
          simp [Real.norm_eq_abs, sq, real_inner_comm]
        linarith
      linarith
    nlinarith [norm_nonneg (Q_lin f), norm_nonneg f]
  let Q : V →L[ℝ] Euc n := Q_lin.mkContinuous 1 fun f => by rw [one_mul]; exact hQ_norm f
  have hQP : Q.comp P = ContinuousLinearMap.id ℝ (Euc n) := by
    ext v i
    change ⟪e i, ∑ j : Fin n, v j • e j⟫ = v i
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [real_inner_smul_right, he_ip i i, if_pos rfl, mul_one]
    · intro j _ hji; rw [real_inner_smul_right, he_ip i j, if_neg (Ne.symm hji), mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hP_le1 : ‖P‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  have hQ_le1 : ‖Q‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  let MA : Euc n →L[ℝ] Euc n := (Matrix.toEuclideanLin A).toContinuousLinearMap
  let B₀ : V →L[ℝ] V := P.comp (MA.comp Q)
  have hB₀_ip : ∀ f g : V, ⟪g, B₀ f⟫ = ∑ i : Fin n, ∑ j : Fin n, A i j * ⟪g, e i⟫ * ⟪e j, f⟫ := by
    intro f g
    change ⟪g, ∑ i : Fin n, ((MA (Q f)) i) • e i⟫ = _
    rw [inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_right]
    have hMA_i : (MA (Q f)) i = ∑ j : Fin n, A i j * ⟪e j, f⟫ := by
      simp [MA, Q, Q_lin, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [hMA_i, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hsv : ∀ m : ℕ, singularValue B₀ m = singularValue MA m := fun m => by
    apply le_antisymm
    · calc singularValue (P.comp (MA.comp Q)) m
          ≤ ‖P‖ * singularValue (MA.comp Q) m := singularValue_ideal_le P _ m
        _ ≤ 1 * (singularValue MA m * ‖Q‖) :=
            mul_le_mul hP_le1 (singularValue_comp_right_le MA Q m) (singularValue_nonneg _ m) zero_le_one
        _ ≤ 1 * (singularValue MA m * 1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hQ_le1 (singularValue_nonneg MA m)) zero_le_one
        _ = singularValue MA m := by ring
    · have hback : MA = Q.comp (B₀.comp P) := by
        ext1 v; change MA v = Q (P (MA (Q (P v))))
        have h1 : Q (P v) = v := congrArg (fun L : Euc n →L[ℝ] Euc n => L v) hQP
        have h2 : Q (P (MA v)) = MA v := congrArg (fun L : Euc n →L[ℝ] Euc n => L (MA v)) hQP
        rw [h1, h2]
      conv_lhs => rw [hback]
      calc singularValue (Q.comp (B₀.comp P)) m
          ≤ ‖Q‖ * singularValue (B₀.comp P) m := singularValue_ideal_le Q _ m
        _ ≤ 1 * (singularValue B₀ m * ‖P‖) :=
            mul_le_mul hQ_le1 (singularValue_comp_right_le B₀ P m) (singularValue_nonneg _ m) zero_le_one
        _ ≤ 1 * (singularValue B₀ m * 1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hP_le1 (singularValue_nonneg B₀ m)) zero_le_one
        _ = singularValue B₀ m := by ring
  refine ⟨B₀, hB₀_ip, hsv, fun q => ?_⟩
  unfold matrixSchattenSum schattenSum
  exact tsum_congr fun m => by rw [hsv m]

private lemma unitBallVol_pos (k : ℕ) : 0 < unitBallVol k := by
  unfold unitBallVol
  have hpos : (0 : ℝ≥0∞) < volume (Metric.ball (0 : Euc k) 1) :=
    Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self one_pos⟩
  have hlt : volume (Metric.ball (0 : Euc k) 1) < ⊤ :=
    Metric.isBounded_ball.measure_lt_top
  exact ENNReal.toReal_pos hpos.ne' hlt.ne

open scoped Pointwise in
private lemma map_affineScale_volume {k : ℕ} (c : Euc k) {r : ℝ} (hr : 0 < r) :
    Measure.map (fun z : Euc k => r⁻¹ • (z - c)) (volume : Measure (Euc k)) =
      ENNReal.ofReal (r ^ k) • (volume : Measure (Euc k)) := by
  have hfin : Module.finrank ℝ (Euc k) = k := by simp [Euc]
  have h1 : (fun z : Euc k => r⁻¹ • (z - c)) = (fun u => r⁻¹ • u) ∘ (fun z => z + (-c)) := by
    ext z; simp [sub_eq_add_neg]
  have hm1 : Measurable (fun u : Euc k => r⁻¹ • u) := (continuous_const_smul r⁻¹).measurable
  have hm2 : Measurable (fun z : Euc k => z + (-c)) := (continuous_id.add continuous_const).measurable
  rw [h1, ← Measure.map_map hm1 hm2, map_add_right_eq_self volume (-c)]
  ext s hs
  rw [Measure.map_apply hm1 hs, smul_apply, smul_eq_mul]
  have hpre : (fun u : Euc k => r⁻¹ • u) ⁻¹' s = r • s := by
    ext u; simp only [Set.mem_preimage, Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne']
  rw [hpre, Measure.addHaar_smul_of_nonneg volume hr.le, hfin]

/-- Affine rescaling `f ↦ r^{-k/2} * f (r⁻¹ • (z - c))` as a linear isometry equivalence
`L2Section k S ≃ₗᵢ[ℝ] L2Section k ((fun w => c + r • w) '' S)`. -/
private lemma memLp_affineScale {k : ℕ} (c : Euc k) {r : ℝ} (hr : 0 < r)
    {f : Euc k → ℝ} (hf : MemLp f 2 (volume : Measure (Euc k))) :
    MemLp (fun z : Euc k => r ^ (-(k : ℝ) / 2) * f (r⁻¹ • (z - c))) 2 (volume : Measure (Euc k)) := by
  let A : Euc k ≃ₜ Euc k := (Homeomorph.subRight c).trans (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr.ne'))
  have hmap : Measure.map A volume = ENNReal.ofReal (r ^ k) • (volume : Measure (Euc k)) :=
    map_affineScale_volume c hr
  have hm : AEStronglyMeasurable (fun z : Euc k => f (r⁻¹ • (z - c))) volume := by
    have hqmp : QuasiMeasurePreserving A volume volume := by
      refine ⟨A.measurable.aemeasurable, ?_⟩
      rw [hmap]
      exact Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _
    exact hf.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp
  have hcomp_mem : MemLp (fun z : Euc k => f (r⁻¹ • (z - c))) 2 volume := by
    rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num),
      eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) hm]
    simp only [ENNReal.toReal_ofNat]
    have hae_map : AEMeasurable (fun w : Euc k => ‖f w‖ₑ ^ (2 : ℝ)) (Measure.map A volume) := by
      rw [hmap]
      exact (hf.aestronglyMeasurable.eNorm.pow_const (2 : ℝ)).smul_measure _
    have hlint : ∫⁻ z : Euc k, ‖f (A z)‖ₑ ^ (2 : ℝ) =
        ENNReal.ofReal (r ^ k) * ∫⁻ w : Euc k, ‖f w‖ₑ ^ (2 : ℝ) := by
      rw [← lintegral_map' hae_map A.measurable.aemeasurable,
        hmap, lintegral_smul_measure, smul_eq_mul]
    rw [show (fun z => ‖f (r⁻¹ • (z - c))‖ₑ ^ (2 : ℝ)) = fun z => ‖f (A z)‖ₑ ^ (2 : ℝ) from rfl, hlint]
    have hf_lt : ∫⁻ w : Euc k, ‖f w‖ₑ ^ (2 : ℝ) < ⊤ := by
      have h1 := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
        hf.aestronglyMeasurable).mp ((memLp_iff_eLpNorm_of_ne_zero (by norm_num)).mp hf)
      simpa only [ENNReal.toReal_ofNat] using h1
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf_lt
  exact hcomp_mem.const_mul _

private lemma integral_affineScale {k : ℕ} (c : Euc k) {r : ℝ} (hr : 0 < r) (F : Euc k → ℝ) :
    ∫ z : Euc k, F (r⁻¹ • (z - c)) = r ^ k * ∫ w : Euc k, F w := by
  have h1 : ∫ z : Euc k, F (r⁻¹ • (z - c)) = ∫ u : Euc k, F (r⁻¹ • u) :=
    integral_sub_right_eq_self (fun u : Euc k => F (r⁻¹ • u)) c
  have h2 := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure (Euc k)))
    F r⁻¹ (hR := inv_nonneg.mpr hr.le)
  have hfin : Module.finrank ℝ (Euc k) = k := by simp [Euc]
  rw [hfin, inv_pow, inv_inv, smul_eq_mul] at h2
  rw [h1, h2]

private lemma affineScale_ae_comp {k : ℕ} (c : Euc k) {r : ℝ} (hr : 0 < r)
    {p : Euc k → Prop} (hp : ∀ᵐ w ∂(volume : Measure (Euc k)), p w) :
    ∀ᵐ z ∂(volume : Measure (Euc k)), p (r⁻¹ • (z - c)) := by
  let A : Euc k ≃ₜ Euc k := (Homeomorph.subRight c).trans (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr.ne'))
  have hmap : Measure.map A volume = ENNReal.ofReal (r ^ k) • (volume : Measure (Euc k)) :=
    map_affineScale_volume c hr
  have hqmp : QuasiMeasurePreserving A volume volume := by
    refine ⟨A.measurable.aemeasurable, ?_⟩
    rw [hmap]
    exact Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _
  exact QuasiMeasurePreserving.ae hqmp hp

/-- Surjective linear isometry `L2Section k S ≃ₗᵢ[ℝ] L2Section k ((fun w => c + r • w) '' S)`. -/
private def affineSectionIso {k : ℕ} (c : Euc k) {r : ℝ} (hr : 0 < r) (S : Set (Euc k)) :
    L2Section k S ≃ₗᵢ[ℝ] L2Section k ((fun w : Euc k => c + r • w) '' S) := by
  let T_set : Set (Euc k) := (fun w : Euc k => c + r • w) '' S
  have hmem_iff : ∀ z : Euc k, z ∈ T_set ↔ r⁻¹ • (z - c) ∈ S := fun z => by
    constructor
    · rintro ⟨w, hw, rfl⟩; simpa [add_sub_cancel_left, inv_smul_smul₀ hr.ne'] using hw
    · intro hz; refine ⟨r⁻¹ • (z - c), hz, ?_⟩
      dsimp only
      rw [smul_inv_smul₀ hr.ne', add_sub_cancel]
  have hmem_inv : ∀ w : Euc k, w ∈ S ↔ c + r • w ∈ T_set := fun w => by
    rw [hmem_iff]; simp [add_sub_cancel_left, inv_smul_smul₀ hr.ne']
  let fwd (f : L2Section k S) : L2Section k T_set :=
    ⟨(memLp_affineScale c hr (Lp.memLp (f : L2Plane k))).toLp _, by
      show ∀ᵐ z ∂volume, z ∉ T_set →
        ((memLp_affineScale c hr (Lp.memLp (f : L2Plane k))).toLp _ : Euc k → ℝ) z = 0
      filter_upwards [MemLp.coeFn_toLp (memLp_affineScale c hr (Lp.memLp (f : L2Plane k))),
        affineScale_ae_comp c hr f.2] with z hz hf0 hzT
      rw [hz, hf0 (fun hw => hzT ((hmem_iff z).mpr hw)), mul_zero]⟩
  have hinv_memLp : ∀ g : L2Section k T_set,
      MemLp (fun w : Euc k => r ^ ((k : ℝ) / 2) * (g : Euc k → ℝ) (c + r • w)) 2 volume := fun g => by
    have h1 := memLp_affineScale (-(r⁻¹ • c)) (inv_pos.mpr hr) (Lp.memLp (g : L2Plane k))
    refine h1.ae_eq (Eventually.of_forall fun w => ?_)
    have hrew1 : (r⁻¹) ^ (-(k : ℝ) / 2) = r ^ ((k : ℝ) / 2) := by
      rw [Real.inv_rpow hr.le, ← Real.rpow_neg hr.le]; congr 1; ring
    have hrew2 : (r⁻¹)⁻¹ • (w - -(r⁻¹ • c)) = c + r • w := by
      rw [inv_inv, sub_neg_eq_add, smul_add, smul_inv_smul₀ hr.ne', add_comm]
    rw [hrew1, hrew2]
  let bwd (g : L2Section k T_set) : L2Section k S :=
    ⟨(hinv_memLp g).toLp _, by
      show ∀ᵐ w ∂volume, w ∉ S → ((hinv_memLp g).toLp _ : Euc k → ℝ) w = 0
      have hae_g : ∀ᵐ w ∂volume, c + r • w ∉ T_set → (g : Euc k → ℝ) (c + r • w) = 0 := by
        have h1 := affineScale_ae_comp (-(r⁻¹ • c)) (inv_pos.mpr hr) g.2
        filter_upwards [h1] with w hw
        have hrew : (r⁻¹)⁻¹ • (w - -(r⁻¹ • c)) = c + r • w := by
          rw [inv_inv, sub_neg_eq_add, smul_add, smul_inv_smul₀ hr.ne', add_comm]
        rwa [hrew] at hw
      filter_upwards [MemLp.coeFn_toLp (hinv_memLp g), hae_g] with w hw hg0 hwS
      rw [hw, hg0 (fun ht => hwS ((hmem_inv w).mpr ht)), mul_zero]⟩
  have hfwd_ae : ∀ f : L2Section k S,
      ((fwd f : L2Section k T_set) : Euc k → ℝ) =ᵐ[volume]
        fun z => r ^ (-(k : ℝ) / 2) * (f : Euc k → ℝ) (r⁻¹ • (z - c)) := fun f =>
    MemLp.coeFn_toLp (memLp_affineScale c hr (Lp.memLp (f : L2Plane k)))
  have hbwd_ae : ∀ g : L2Section k T_set,
      ((bwd g : L2Section k S) : Euc k → ℝ) =ᵐ[volume]
        fun w => r ^ ((k : ℝ) / 2) * (g : Euc k → ℝ) (c + r • w) := fun g =>
    MemLp.coeFn_toLp (hinv_memLp g)
  have hr_pow : (r ^ (-(k : ℝ) / 2)) ^ 2 * r ^ k = 1 := by
    rw [← Real.rpow_natCast r k, ← Real.rpow_natCast (r ^ (-(k : ℝ) / 2)) 2,
      ← Real.rpow_mul hr.le, ← Real.rpow_add hr]
    have : -(k : ℝ) / 2 * (2 : ℕ) + (k : ℝ) = 0 := by push_cast; ring
    rw [this, Real.rpow_zero]
  have hr_cancel : r ^ ((k : ℝ) / 2) * r ^ (-(k : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hr]; ring_nf; exact Real.rpow_zero r
  refine
    { toFun := fwd
      invFun := bwd
      map_add' := fun f₁ f₂ => by
        apply Subtype.ext; rw [Lp.ext_iff]
        filter_upwards [hfwd_ae (f₁ + f₂), Lp.coeFn_add (fwd f₁ : L2Plane k) (fwd f₂ : L2Plane k),
          hfwd_ae f₁, hfwd_ae f₂, affineScale_ae_comp c hr (Lp.coeFn_add (f₁ : L2Plane k) (f₂ : L2Plane k))]
          with z h12 hadd h1 h2 hfa
        change ((fwd (f₁ + f₂) : L2Section k T_set) : Euc k → ℝ) z =
          ((fwd f₁ : L2Plane k) + (fwd f₂ : L2Plane k)) z
        rw [h12, hadd, Pi.add_apply, h1, h2]
        change r ^ (-(k : ℝ) / 2) * ((f₁ : L2Plane k) + (f₂ : L2Plane k)) (r⁻¹ • (z - c)) = _
        rw [hfa, Pi.add_apply]; ring
      map_smul' := fun a f => by
        apply Subtype.ext; rw [Lp.ext_iff]
        filter_upwards [hfwd_ae (a • f), Lp.coeFn_smul a (fwd f : L2Plane k),
          hfwd_ae f, affineScale_ae_comp c hr (Lp.coeFn_smul a (f : L2Plane k))]
          with z h1 h2 h3 h4
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at h2 h4 ⊢
        change ((fwd (a • f) : L2Section k T_set) : Euc k → ℝ) z = (a • (fwd f : L2Plane k)) z
        rw [h1, h2, h3]
        change r ^ (-(k : ℝ) / 2) * (a • (f : L2Plane k)) (r⁻¹ • (z - c)) = _
        rw [h4]; ring
      left_inv := fun f => by
        apply Subtype.ext; apply Lp.ext_iff.mpr
        have hcomp : ∀ᵐ w ∂volume,
            ((fwd f : L2Section k T_set) : Euc k → ℝ) (c + r • w) =
              r ^ (-(k : ℝ) / 2) * (f : Euc k → ℝ) w := by
          have h1 := affineScale_ae_comp (-(r⁻¹ • c)) (inv_pos.mpr hr) (hfwd_ae f)
          filter_upwards [h1] with w hw
          have hrew : (r⁻¹)⁻¹ • (w - -(r⁻¹ • c)) = c + r • w := by
            rw [inv_inv, sub_neg_eq_add, smul_add, smul_inv_smul₀ hr.ne', add_comm]
          rw [hrew, add_sub_cancel_left, inv_smul_smul₀ hr.ne'] at hw
          exact hw
        filter_upwards [hbwd_ae (fwd f), hcomp] with w h1 h2
        rw [h1, h2, ← mul_assoc, hr_cancel, one_mul]
      right_inv := fun g => by
        apply Subtype.ext; apply Lp.ext_iff.mpr
        have hcomp : ∀ᵐ z ∂volume,
            ((bwd g : L2Section k S) : Euc k → ℝ) (r⁻¹ • (z - c)) =
              r ^ ((k : ℝ) / 2) * (g : Euc k → ℝ) z := by
          filter_upwards [affineScale_ae_comp c hr (hbwd_ae g)] with z hz
          rw [smul_inv_smul₀ hr.ne', add_sub_cancel] at hz
          exact hz
        filter_upwards [hfwd_ae (bwd g), hcomp] with z h1 h2
        rw [h1, h2, ← mul_assoc, mul_comm (r ^ (-(k : ℝ) / 2)), hr_cancel, one_mul]
      norm_map' := fun f => by
        change ‖fwd f‖ = ‖f‖
        have hsq : ‖fwd f‖ ^ 2 = ‖f‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
            inner_L2Section_eq, inner_L2Section_eq]
          have hae : (fun z : Euc k => ((fwd f : L2Section k T_set) : Euc k → ℝ) z *
              ((fwd f : L2Section k T_set) : Euc k → ℝ) z) =ᵐ[volume]
              fun z => (r ^ (-(k : ℝ) / 2)) ^ 2 *
                ((f : Euc k → ℝ) (r⁻¹ • (z - c)) * (f : Euc k → ℝ) (r⁻¹ • (z - c))) := by
            filter_upwards [hfwd_ae f] with z hz; rw [hz]; ring
          rw [integral_congr_ae hae, integral_const_mul,
            integral_affineScale c hr (F := fun w => (f : Euc k → ℝ) w * (f : Euc k → ℝ) w),
            ← mul_assoc, hr_pow, one_mul]
        nlinarith [norm_nonneg (fwd f), norm_nonneg f] }

private lemma affineSectionIso_coeFn {k : ℕ} (c : Euc k) {r : ℝ} (hr : 0 < r)
    (S : Set (Euc k)) (f : L2Section k S) :
    ((affineSectionIso c hr S f : L2Section k ((fun w : Euc k => c + r • w) '' S)) : Euc k → ℝ) =ᵐ[volume]
      fun z => r ^ (-(k : ℝ) / 2) * (f : Euc k → ℝ) (r⁻¹ • (z - c)) :=
  MemLp.coeFn_toLp (memLp_affineScale c hr (Lp.memLp (f : L2Plane k)))

private lemma image_ball_unit {k : ℕ} (c : Euc k) {r : ℝ} (hr : 0 < r) :
    (fun w : Euc k => c + r • w) '' Metric.ball (0 : Euc k) 1 = Metric.ball c r := by
  ext z; simp only [Set.mem_image, Metric.mem_ball, dist_eq_norm, sub_zero]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
    nlinarith
  · intro hz
    refine ⟨r⁻¹ • (z - c), ?_, by rw [smul_inv_smul₀ hr.ne', add_sub_cancel]⟩
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr).le]
    exact (inv_mul_lt_one₀ hr).mpr hz

/-- Surjective linear isometry between `PiLp 2 (fun _ : Fin n => L2Section k (ball 0 1))`
and `L2Section k (⋃ i, ball (c i) (r i))` when the balls are pairwise disjoint. -/
private def ballSystemIso {k n : ℕ} (c : Fin n → Euc k) (r : Fin n → ℝ)
    (hr : ∀ i, 0 < r i)
    (hdisj : Pairwise fun i j => Disjoint (Metric.ball (c i) (r i)) (Metric.ball (c j) (r j))) :
    PiLp 2 (fun _ : Fin n => L2Section k (Metric.ball (0 : Euc k) 1)) ≃ₗᵢ[ℝ]
      L2Section k (⋃ i : Fin n, Metric.ball (c i) (r i)) := by
  let B₁ : Set (Euc k) := Metric.ball (0 : Euc k) 1
  let S : Set (Euc k) := ⋃ i : Fin n, Metric.ball (c i) (r i)
  let emb (i : Fin n) : L2Section k B₁ →ₗᵢ[ℝ] L2Section k S :=
    { toLinearMap :=
        (inclusionL2 (show ((fun w : Euc k => c i + r i • w) '' B₁) ⊆ S by
          rw [image_ball_unit (c i) (hr i)]
          exact Set.subset_iUnion (fun i => Metric.ball (c i) (r i)) i)).toLinearMap.comp
          (affineSectionIso (c i) (hr i) B₁).toLinearEquiv.toLinearMap
      norm_map' := fun f => by
        change ‖(affineSectionIso (c i) (hr i) B₁ f : L2Plane k)‖ = ‖f‖
        exact (affineSectionIso (c i) (hr i) B₁).norm_map f }
  have hemb_ae : ∀ (i : Fin n) (f : L2Section k B₁),
      ((emb i f : L2Section k S) : Euc k → ℝ) =ᵐ[volume]
        fun z => (r i) ^ (-(k : ℝ) / 2) * (f : Euc k → ℝ) ((r i)⁻¹ • (z - c i)) := fun i f =>
    affineSectionIso_coeFn (c i) (hr i) B₁ f
  have hemb_zero_out : ∀ (i : Fin n) (f : L2Section k B₁),
      ∀ᵐ z ∂volume, z ∉ Metric.ball (c i) (r i) → ((emb i f : L2Section k S) : Euc k → ℝ) z = 0 := by
    intro i f
    filter_upwards [(affineSectionIso (c i) (hr i) B₁ f).2] with z hz hnot
    exact hz (by rwa [image_ball_unit (c i) (hr i)])
  have hemb_orth : ∀ {i j : Fin n} (hij : i ≠ j) (f g : L2Section k B₁),
      ⟪emb i f, emb j g⟫ = 0 := by
    intro i j hij f g
    rw [inner_L2Section_eq]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hemb_zero_out i f, hemb_zero_out j g] with z hi hj
    change ((emb i f : L2Section k S) : Euc k → ℝ) z * ((emb j g : L2Section k S) : Euc k → ℝ) z = 0
    by_cases hzi : z ∈ Metric.ball (c i) (r i)
    · have hzj : z ∉ Metric.ball (c j) (r j) := Set.disjoint_left.mp (hdisj hij) hzi
      rw [hj hzj, mul_zero]
    · rw [hi hzi, zero_mul]
  let fwd (f : PiLp 2 (fun _ : Fin n => L2Section k B₁)) : L2Section k S :=
    ∑ i : Fin n, emb i (f i)
  have hfwd_norm : ∀ f : PiLp 2 (fun _ : Fin n => L2Section k B₁), ‖fwd f‖ = ‖f‖ := fun f => by
    have hsq : ‖fwd f‖ ^ 2 = ‖f‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.norm_sq_eq_of_L2]
      dsimp only [fwd]
      simp only [sum_inner, inner_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · rw [real_inner_self_eq_norm_sq, (emb i).norm_map]
      · intro j _ hji; exact hemb_orth hji (f j) (f i)
      · intro hi; exact absurd (Finset.mem_univ i) hi
    nlinarith [norm_nonneg (fwd f), norm_nonneg f]
  -- Inverse map: restrict g to each ball and pull back via affineSectionIso.symm
  let restrictBall (g : L2Section k S) (i : Fin n) :
      L2Section k ((fun w : Euc k => c i + r i • w) '' B₁) :=
    ⟨((Lp.memLp (g : L2Plane k)).indicator
      (Metric.isOpen_ball.measurableSet.nullMeasurableSet)).toLp _, by
      show ∀ᵐ z ∂volume, z ∉ (fun w : Euc k => c i + r i • w) '' B₁ →
        (((Lp.memLp (g : L2Plane k)).indicator
          (Metric.isOpen_ball.measurableSet.nullMeasurableSet)).toLp _ : Euc k → ℝ) z = 0
      filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (g : L2Plane k)).indicator
        (Metric.isOpen_ball.measurableSet.nullMeasurableSet))] with z hz hnot
      rw [hz, image_ball_unit (c i) (hr i)] at *
      exact Set.indicator_of_notMem hnot _⟩
  let bwd (g : L2Section k S) : PiLp 2 (fun _ : Fin n => L2Section k B₁) :=
    WithLp.toLp 2 fun i : Fin n => (affineSectionIso (c i) (hr i) B₁).symm (restrictBall g i)
  have hsum_coeFn : ∀ (u : Fin n → L2Section k S),
      ((∑ i : Fin n, u i : L2Section k S) : Euc k → ℝ) =ᵐ[volume]
        fun z => ∑ i : Fin n, (u i : Euc k → ℝ) z := by
    intro u
    have haux : ∀ s : Finset (Fin n),
        ((∑ i ∈ s, u i : L2Section k S) : Euc k → ℝ) =ᵐ[volume]
          fun z => ∑ i ∈ s, (u i : Euc k → ℝ) z := by
      intro s; induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact Lp.coeFn_zero ℝ 2 (volume : Measure (Euc k))
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        filter_upwards [Lp.coeFn_add (u a : L2Plane k) ((∑ i ∈ s, u i : L2Section k S) : L2Plane k), ih]
          with z hadd hs
        change ((u a : L2Plane k) + ((∑ i ∈ s, u i : L2Section k S) : L2Plane k)) z = _
        rw [hadd, Pi.add_apply, hs]
    exact haux Finset.univ
  refine
    { toFun := fwd
      invFun := bwd
      map_add' := fun f₁ f₂ => by
        dsimp only [fwd]; simp_rw [PiLp.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := fun a f => by
        dsimp only [fwd]; simp only [RingHom.id_apply, PiLp.smul_apply, map_smul, Finset.smul_sum]
      left_inv := fun f => by
        ext1 i
        change (affineSectionIso (c i) (hr i) B₁).symm (restrictBall (fwd f) i) = f i
        rw [LinearIsometryEquiv.symm_apply_eq]
        refine Subtype.ext (Lp.ext_iff.mpr ?_)
        have hrb : ((restrictBall (fwd f) i : L2Section k _) : Euc k → ℝ) =ᵐ[volume]
            (Metric.ball (c i) (r i)).indicator ((fwd f : L2Section k S) : Euc k → ℝ) :=
          MemLp.coeFn_toLp ((Lp.memLp (fwd f : L2Plane k)).indicator
            (Metric.isOpen_ball.measurableSet.nullMeasurableSet))
        have hall_zero : ∀ᵐ z ∂volume, ∀ j : Fin n,
            z ∉ Metric.ball (c j) (r j) → ((emb j (f j) : L2Section k S) : Euc k → ℝ) z = 0 :=
          ae_all_iff.mpr fun j => hemb_zero_out j (f j)
        filter_upwards [hrb, hsum_coeFn (fun j => emb j (f j)), hall_zero] with z h1 h2 h3
        rw [h1]
        by_cases hzi : z ∈ Metric.ball (c i) (r i)
        · rw [Set.indicator_of_mem hzi,
            show ((fwd f : L2Section k S) : Euc k → ℝ) z =
              ∑ j : Fin n, ((emb j (f j) : L2Section k S) : Euc k → ℝ) z from h2,
            Finset.sum_eq_single i]
          · rfl
          · intro j _ hji; exact h3 j (Set.disjoint_left.mp (hdisj hji.symm) hzi)
          · intro hi; exact absurd (Finset.mem_univ i) hi
        · rw [Set.indicator_of_notMem hzi]
          exact (h3 i hzi).symm
      right_inv := fun g => by
        refine Subtype.ext (Lp.ext_iff.mpr ?_)
        have hterm : ∀ i : Fin n,
            ((emb i ((bwd g) i) : L2Section k S) : Euc k → ℝ) =ᵐ[volume]
              (Metric.ball (c i) (r i)).indicator (g : Euc k → ℝ) := by
          intro i
          have hsub : ((fun w : Euc k => c i + r i • w) '' B₁) ⊆ S := by
            rw [image_ball_unit (c i) (hr i)]
            exact Set.subset_iUnion (fun i => Metric.ball (c i) (r i)) i
          have hcancel : emb i ((bwd g) i) = inclusionL2 hsub (restrictBall g i) := by
            change inclusionL2 hsub ((affineSectionIso (c i) (hr i) B₁)
              ((affineSectionIso (c i) (hr i) B₁).symm (restrictBall g i))) = _
            rw [LinearIsometryEquiv.apply_symm_apply]
          rw [hcancel]
          exact MemLp.coeFn_toLp ((Lp.memLp (g : L2Plane k)).indicator
            (Metric.isOpen_ball.measurableSet.nullMeasurableSet))
        have hall : ∀ᵐ z ∂volume, ∀ i : Fin n,
            ((emb i ((bwd g) i) : L2Section k S) : Euc k → ℝ) z =
              (Metric.ball (c i) (r i)).indicator (g : Euc k → ℝ) z :=
          ae_all_iff.mpr hterm
        filter_upwards [hsum_coeFn (fun i => emb i ((bwd g) i)), hall, g.2] with z hsum hball hg0
        rw [hsum]
        simp_rw [hball]
        by_cases hzS : z ∈ S
        · obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp hzS
          rw [Finset.sum_eq_single i₀]
          · exact Set.indicator_of_mem hi₀ _
          · intro j _ hji
            exact Set.indicator_of_notMem (Set.disjoint_left.mp (hdisj hji.symm) hi₀) _
          · intro hi; exact absurd (Finset.mem_univ i₀) hi
        · rw [hg0 hzS]
          refine Finset.sum_eq_zero fun i _ => ?_
          exact Set.indicator_of_notMem (fun hzi => hzS (Set.mem_iUnion.mpr ⟨i, hzi⟩)) _
      norm_map' := hfwd_norm }

private lemma integrableOn_of_memLp_two {k : ℕ} {S : Set (Euc k)} (hSf : volume S < ⊤)
    (u : L2Plane k) : IntegrableOn (u : Euc k → ℝ) S := by
  haveI : Fact (volume S < ⊤) := ⟨hSf⟩
  exact ((Lp.memLp u).restrict S).integrable one_le_two

private lemma aestronglyMeasurable_kernel_integral {k : ℕ} {Sₗ S₀ : Set (Euc k)}
    {K : Euc k → Euc k → ℝ} (hK : Continuous (fun p : Euc k × Euc k => K p.1 p.2))
    (u : L2Plane k) :
    AEStronglyMeasurable (fun y : Euc k => ∫ y' in S₀, K y y' * (u : Euc k → ℝ) y')
      (volume.restrict Sₗ) := by
  have h1 : AEStronglyMeasurable (fun p : Euc k × Euc k => K p.1 p.2)
      ((volume.restrict Sₗ).prod (volume.restrict S₀)) :=
    hK.aestronglyMeasurable
  have h2 : AEStronglyMeasurable (fun p : Euc k × Euc k => (u : Euc k → ℝ) p.2)
      ((volume.restrict Sₗ).prod (volume.restrict S₀)) :=
    (Lp.aestronglyMeasurable u).restrict.comp_snd
  exact (h1.mul h2).integral_prod_right'

/-- Extension of a continuous bounded kernel pairing from `TestFnPlane` to all of `L2Section`. -/
private lemma kernelPairing_L2_of_testFn {k : ℕ} {S₀ Sₗ : Set (Euc k)}
    (hS₀o : IsOpen S₀) (hSₗo : IsOpen Sₗ)
    (hS₀f : volume S₀ < ⊤) (hSₗf : volume Sₗ < ⊤)
    {K : Euc k → Euc k → ℝ} (hK_cont : Continuous (fun p : Euc k × Euc k => K p.1 p.2))
    {M_K : ℝ} (hMK_nn : 0 ≤ M_K) (hK_bd : ∀ y ∈ Sₗ, ∀ y' ∈ S₀, |K y y'| ≤ M_K)
    (T : L2Section k S₀ →L[ℝ] L2Section k Sₗ)
    (hT_test : ∀ (f : TestFnPlane k S₀) (g : TestFnPlane k Sₗ),
      ⟪toL2Section g, T (toL2Section f)⟫ = ∫ y : Euc k, g.toFun y * ∫ y' : Euc k, K y y' * f.toFun y')
    (f : L2Section k S₀) (g : L2Section k Sₗ) :
    ⟪g, T f⟫ = ∫ y in Sₗ, (g : Euc k → ℝ) y * ∫ y' in S₀, K y y' * (f : Euc k → ℝ) y' := by
  have hS₀m : MeasurableSet S₀ := hS₀o.measurableSet
  have hSₗm : MeasurableSet Sₗ := hSₗo.measurableSet
  -- First show that for any f₁ ∈ L2Section S₀, g₁ ∈ L2Section Sₗ, the double integral is bounded by M_K * √|Sₗ| * √|S₀| * ‖g₁‖ * ‖f₁‖
  have hI_int_in : ∀ (u : L2Section k S₀) (y : Euc k), y ∈ Sₗ →
      IntegrableOn (fun y' : Euc k => K y y' * (u : Euc k → ℝ) y') S₀ := by
    intro u y hy
    have hu_int : IntegrableOn (fun y' : Euc k => |(u : Euc k → ℝ) y'|) S₀ :=
      (integrableOn_of_memLp_two hS₀f (u : L2Plane k)).norm
    have hK_meas : AEStronglyMeasurable (fun y' : Euc k => K y y') (volume.restrict S₀) :=
      (hK_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    refine (hu_int.const_mul M_K).mono' (hK_meas.mul (Lp.aestronglyMeasurable (u : L2Plane k)).restrict) ?_
    refine (ae_restrict_mem hS₀m).mono fun y' hy' => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hK_bd y hy y' hy') (abs_nonneg _)
  have hI_inner_bd : ∀ (u : L2Section k S₀) (y : Euc k), y ∈ Sₗ →
      |∫ y' in S₀, K y y' * (u : Euc k → ℝ) y'| ≤ M_K * Real.sqrt (volume S₀).toReal * ‖u‖ := by
    intro u y hy
    have hu_l1 : ∫ y' in S₀, |(u : Euc k → ℝ) y'| ≤ Real.sqrt (volume S₀).toReal * ‖u‖ := by
      have h1 := (integral_abs_le_sqrt_area_mul_norm hS₀f hS₀m u).2
      have heq : ∫ y' in S₀, |(u : Euc k → ℝ) y'| = ∫ y' : Euc k, |(u : Euc k → ℝ) y'| := by
        rw [← integral_indicator hS₀m]
        refine integral_congr_ae ?_
        filter_upwards [u.2] with y' hy'
        by_cases hm : y' ∈ S₀
        · exact Set.indicator_of_mem hm _
        · rw [Set.indicator_of_notMem hm, hy' hm, abs_zero]
      rwa [heq]
    calc |∫ y' in S₀, K y y' * (u : Euc k → ℝ) y'|
        ≤ ∫ y' in S₀, ‖K y y' * (u : Euc k → ℝ) y'‖ := by
          rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      _ ≤ ∫ y' in S₀, M_K * |(u : Euc k → ℝ) y'| := by
          refine setIntegral_mono_on (hI_int_in u y hy).norm
            (((integrableOn_of_memLp_two hS₀f (u : L2Plane k)).norm).const_mul M_K)
            hS₀m fun y' hy' => ?_
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (hK_bd y hy y' hy') (abs_nonneg _)
      _ = M_K * ∫ y' in S₀, |(u : Euc k → ℝ) y'| := integral_const_mul _ _
      _ ≤ M_K * (Real.sqrt (volume S₀).toReal * ‖u‖) := mul_le_mul_of_nonneg_left hu_l1 hMK_nn
      _ = M_K * Real.sqrt (volume S₀).toReal * ‖u‖ := by ring
  have hI_outer_bd : ∀ (u : L2Section k S₀) (v : L2Section k Sₗ),
      |∫ y in Sₗ, (v : Euc k → ℝ) y * ∫ y' in S₀, K y y' * (u : Euc k → ℝ) y'| ≤
        M_K * Real.sqrt (volume S₀).toReal * Real.sqrt (volume Sₗ).toReal * ‖u‖ * ‖v‖ := by
    intro u v
    have hv_l1 : ∫ y in Sₗ, |(v : Euc k → ℝ) y| ≤ Real.sqrt (volume Sₗ).toReal * ‖v‖ := by
      have h1 := (integral_abs_le_sqrt_area_mul_norm hSₗf hSₗm v).2
      have heq : ∫ y in Sₗ, |(v : Euc k → ℝ) y| = ∫ y : Euc k, |(v : Euc k → ℝ) y| := by
        rw [← integral_indicator hSₗm]
        refine integral_congr_ae ?_
        filter_upwards [v.2] with y hy
        by_cases hm : y ∈ Sₗ
        · exact Set.indicator_of_mem hm _
        · rw [Set.indicator_of_notMem hm, hy hm, abs_zero]
      rwa [heq]
    have houter_int : IntegrableOn (fun y : Euc k =>
        (v : Euc k → ℝ) y * ∫ y' in S₀, K y y' * (u : Euc k → ℝ) y') Sₗ := by
      have hinner_meas : AEStronglyMeasurable (fun y : Euc k => ∫ y' in S₀, K y y' * (u : Euc k → ℝ) y')
          (volume.restrict Sₗ) :=
        aestronglyMeasurable_kernel_integral hK_cont (u : L2Plane k)
      refine (((integrableOn_of_memLp_two hSₗf (v : L2Plane k)).norm).const_mul
        (M_K * Real.sqrt (volume S₀).toReal * ‖u‖)).mono'
        ((Lp.aestronglyMeasurable (v : L2Plane k)).restrict.mul hinner_meas) ?_
      refine (ae_restrict_mem hSₗm).mono fun y hy => ?_
      rw [Real.norm_eq_abs, abs_mul, mul_comm (M_K * Real.sqrt (volume S₀).toReal * ‖u‖)]
      exact mul_le_mul_of_nonneg_left (hI_inner_bd u y hy) (abs_nonneg _)
    calc |∫ y in Sₗ, (v : Euc k → ℝ) y * ∫ y' in S₀, K y y' * (u : Euc k → ℝ) y'|
        ≤ ∫ y in Sₗ, ‖(v : Euc k → ℝ) y * ∫ y' in S₀, K y y' * (u : Euc k → ℝ) y'‖ := by
          rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      _ ≤ ∫ y in Sₗ, (M_K * Real.sqrt (volume S₀).toReal * ‖u‖) * |(v : Euc k → ℝ) y| := by
          refine setIntegral_mono_on houter_int.norm
            (((integrableOn_of_memLp_two hSₗf (v : L2Plane k)).norm).const_mul _)
            hSₗm fun y hy => ?_
          rw [Real.norm_eq_abs, abs_mul, mul_comm (M_K * Real.sqrt (volume S₀).toReal * ‖u‖)]
          exact mul_le_mul_of_nonneg_left (hI_inner_bd u y hy) (abs_nonneg _)
      _ = (M_K * Real.sqrt (volume S₀).toReal * ‖u‖) * ∫ y in Sₗ, |(v : Euc k → ℝ) y| :=
          integral_const_mul _ _
      _ ≤ (M_K * Real.sqrt (volume S₀).toReal * ‖u‖) * (Real.sqrt (volume Sₗ).toReal * ‖v‖) :=
          mul_le_mul_of_nonneg_left hv_l1 (by positivity)
      _ = M_K * Real.sqrt (volume S₀).toReal * Real.sqrt (volume Sₗ).toReal * ‖u‖ * ‖v‖ := by ring
  -- Now approximate f and g by TestFnPlane sequences!
  choose fn _ hfn using fun n : ℕ => exists_testFnPlane_approx hS₀o f (ε := 1 / ((n : ℝ) + 1)) (by positivity)
  choose gn _ hgn using fun n : ℕ => exists_testFnPlane_approx hSₗo g (ε := 1 / ((n : ℝ) + 1)) (by positivity)
  have hfn_t : Tendsto (fun n => toL2Section (fn n)) atTop (𝓝 f) := by
    rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun n hn => ?_⟩; rw [dist_eq_norm]
    exact (hfn n).trans (by
      have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
      have h2 : 1 / ε < (N : ℝ) + 1 := lt_trans hN (by linarith)
      exact h1.trans_lt ((div_lt_iff₀ (by positivity)).mpr (by have := (div_lt_iff₀ hε).mp h2; linarith)))
  have hgn_t : Tendsto (fun n => toL2Section (gn n)) atTop (𝓝 g) := by
    rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun n hn => ?_⟩; rw [dist_eq_norm]
    exact (hgn n).trans (by
      have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
      have h2 : 1 / ε < (N : ℝ) + 1 := lt_trans hN (by linarith)
      exact h1.trans_lt ((div_lt_iff₀ (by positivity)).mpr (by have := (div_lt_iff₀ hε).mp h2; linarith)))
  have hlim_L := Filter.Tendsto.inner (𝕜 := ℝ) hgn_t ((T.continuous.tendsto f).comp hfn_t)
  -- For each n, ⟪toL2Section (gn n), T (toL2Section (fn n))⟫ = double integral for toL2Section (gn n), toL2Section (fn n)
  let I (u : L2Section k S₀) (v : L2Section k Sₗ) : ℝ :=
    ∫ y in Sₗ, (v : Euc k → ℝ) y * ∫ y' in S₀, K y y' * (u : Euc k → ℝ) y'
  have hI_eq_n : ∀ n, ⟪toL2Section (gn n), T (toL2Section (fn n))⟫ = I (toL2Section (fn n)) (toL2Section (gn n)) := by
    intro n
    rw [hT_test (fn n) (gn n)]
    dsimp only [I]
    have hinner : ∀ y : Euc k,
        ∫ y' : Euc k, K y y' * (fn n).toFun y' =
          ∫ y' in S₀, K y y' * ((toL2Section (fn n) : L2Section k S₀) : Euc k → ℝ) y' := fun y => by
      rw [← integral_indicator hS₀m]
      refine integral_congr_ae ?_
      filter_upwards [toL2Section_coeFn (fn n)] with y' hy'
      by_cases hm : y' ∈ S₀
      · rw [Set.indicator_of_mem hm, hy']
      · rw [Set.indicator_of_notMem hm]
        have : (fn n).toFun y' = 0 := by by_contra hne; exact hm ((fn n).tsupport_subset (subset_tsupport _ hne))
        simp [this]
    simp_rw [hinner]
    rw [← integral_indicator hSₗm]
    refine integral_congr_ae ?_
    filter_upwards [toL2Section_coeFn (gn n)] with y hy
    by_cases hm : y ∈ Sₗ
    · rw [Set.indicator_of_mem hm, hy]
    · rw [Set.indicator_of_notMem hm]
      have : (gn n).toFun y = 0 := by by_contra hne; exact hm ((gn n).tsupport_subset (subset_tsupport _ hne))
      simp [this]
  -- Bilinearity of I (mod a.e. equality): I u v - I f g = I (u - f) v + I f (v - g)
  have hI_diff : ∀ (u : L2Section k S₀) (v : L2Section k Sₗ),
      I u v - I f g = I (u - f) v + I f (v - g) := by
    intro u v
    have hsub_u : ∀ y ∈ Sₗ,
        (∫ y' in S₀, K y y' * (u : Euc k → ℝ) y') - (∫ y' in S₀, K y y' * (f : Euc k → ℝ) y') =
        ∫ y' in S₀, K y y' * ((u - f : L2Section k S₀) : Euc k → ℝ) y' := fun y hy => by
      rw [← integral_sub (hI_int_in u y hy) (hI_int_in f y hy)]
      refine setIntegral_congr_ae hS₀m ?_
      filter_upwards [Lp.coeFn_sub (u : L2Plane k) (f : L2Plane k)] with y' hy' _
      change K y y' * (u : Euc k → ℝ) y' - K y y' * (f : Euc k → ℝ) y' =
        K y y' * ((u : L2Plane k) - (f : L2Plane k)) y'
      rw [hy', Pi.sub_apply]; ring
    have houter_int : ∀ (u' : L2Section k S₀) (v' : L2Section k Sₗ),
        IntegrableOn (fun y : Euc k => (v' : Euc k → ℝ) y * ∫ y' in S₀, K y y' * (u' : Euc k → ℝ) y') Sₗ := by
      intro u' v'
      have hinner_meas : AEStronglyMeasurable (fun y : Euc k => ∫ y' in S₀, K y y' * (u' : Euc k → ℝ) y')
          (volume.restrict Sₗ) :=
        aestronglyMeasurable_kernel_integral hK_cont (u' : L2Plane k)
      refine (((integrableOn_of_memLp_two hSₗf (v' : L2Plane k)).norm).const_mul
        (M_K * Real.sqrt (volume S₀).toReal * ‖u'‖)).mono'
        ((Lp.aestronglyMeasurable (v' : L2Plane k)).restrict.mul hinner_meas) ?_
      refine (ae_restrict_mem hSₗm).mono fun y hy => ?_
      rw [Real.norm_eq_abs, abs_mul, mul_comm (M_K * Real.sqrt (volume S₀).toReal * ‖u'‖)]
      exact mul_le_mul_of_nonneg_left (hI_inner_bd u' y hy) (abs_nonneg _)
    have h1 : I u v - I f v = I (u - f) v := by
      dsimp only [I]
      rw [← integral_sub (houter_int u v) (houter_int f v)]
      refine setIntegral_congr_fun hSₗm fun y hy => ?_
      rw [← mul_sub, hsub_u y hy]
    have h2 : I f v - I f g = I f (v - g) := by
      dsimp only [I]
      rw [← integral_sub (houter_int f v) (houter_int f g)]
      refine setIntegral_congr_ae hSₗm ?_
      filter_upwards [Lp.coeFn_sub (v : L2Plane k) (g : L2Plane k)] with y hy _
      change (v : Euc k → ℝ) y * _ - (g : Euc k → ℝ) y * _ = ((v : L2Plane k) - (g : L2Plane k)) y * _
      rw [hy, Pi.sub_apply]; ring
    linarith
  have hlim_R : Tendsto (fun n => I (toL2Section (fn n)) (toL2Section (gn n))) atTop (𝓝 (I f g)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    set C₀ := M_K * Real.sqrt (volume S₀).toReal * Real.sqrt (volume Sₗ).toReal
    have hbound_zero : Tendsto (fun n => C₀ * (‖toL2Section (fn n) - f‖ * ‖toL2Section (gn n)‖ +
        ‖f‖ * ‖toL2Section (gn n) - g‖)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => ‖toL2Section (fn n) - f‖) atTop (𝓝 0) := by
        simpa [sub_self] using (hfn_t.sub (tendsto_const_nhds (x := f))).norm
      have h2 : Tendsto (fun n => ‖toL2Section (gn n) - g‖) atTop (𝓝 0) := by
        simpa [sub_self] using (hgn_t.sub (tendsto_const_nhds (x := g))).norm
      simpa using ((h1.mul hgn_t.norm).add (tendsto_const_nhds.mul h2)).const_mul C₀
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hbound_zero
    rw [Real.norm_eq_abs, hI_diff]
    have ha := hI_outer_bd (toL2Section (fn n) - f) (toL2Section (gn n))
    have hb := hI_outer_bd f (toL2Section (gn n) - g)
    have htri := abs_add_le (I (toL2Section (fn n) - f) (toL2Section (gn n))) (I f (toL2Section (gn n) - g))
    dsimp only [C₀]; linarith
  exact tendsto_nhds_unique hlim_L (hlim_R.congr fun n => (hI_eq_n n).symm)

set_option maxHeartbeats 1200000 in
/-- **Uniform ball-rescaling Schatten convergence**: for fixed `k ≥ 1`, `n ≥ 1`, `q > 0`,
bounded open box `U = openBox a b`, distinct interior centers `x, y : Fin n → Euc k` in `U`,
positive weights `wₗ, w₀ : Fin n → ℝ`, scale `d_R > 0`, and any continuous bounded kernel
`K : Euc k → Euc k → ℝ` admitting exponential rank-`(2D)^k` separable approximations on `U × U`:
if for small `η > 0` the operators `T_η : L2Section k (S₀ η) →L[ℝ] L2Section k (Sₗ η)`
are represented by `K`, then
`schattenSum ((η * d_R)⁻¹ • T_η) q → matrixSchattenSum q A` as `η → 0⁺`,
where `A i j = d_R⁻¹ * wₗ i * w₀ j * K (x i) (y j)`. -/
private lemma tendsto_schattenSum_ballRescale {k n : ℕ} (hk : 1 ≤ k) {q : ℝ} (hq : 0 < q)
    {U : Set (Euc k)} (hUo : IsOpen U)
    (x y : Fin n → Euc k) (hx_in : ∀ i, x i ∈ U) (hy_in : ∀ j, y j ∈ U)
    (hx_inj : Function.Injective x) (hy_inj : Function.Injective y)
    (wₗ w₀ : Fin n → ℝ) (hwₗ : ∀ i, 0 < wₗ i) (hw₀ : ∀ j, 0 < w₀ j)
    {d_R : ℝ} (hdR : 0 < d_R)
    {K : Euc k → Euc k → ℝ} (hK_cont : Continuous (fun p : Euc k × Euc k => K p.1 p.2))
    {M_K : ℝ} (hMK_nn : 0 ≤ M_K) (hK_bd : ∀ z ∈ U, ∀ z' ∈ U, |K z z'| ≤ M_K)
    (hK_sep : HasExpSeparableApprox U K)
    (rₗ r₀ : ℝ → Fin n → ℝ)
    (hrₗ_def : ∀ η > 0, ∀ i, rₗ η i = (η * (wₗ i) ^ 2 / unitBallVol k) ^ (1 / (k : ℝ)))
    (hr₀_def : ∀ η > 0, ∀ j, r₀ η j = (η * (w₀ j) ^ 2 / unitBallVol k) ^ (1 / (k : ℝ)))
    (T : ∀ η : ℝ,
      L2Section k (⋃ j : Fin n, Metric.ball (y j) (r₀ η j)) →L[ℝ]
      L2Section k (⋃ i : Fin n, Metric.ball (x i) (rₗ η i)))
    (hT_test : ∀ᶠ η in 𝓝[>] (0 : ℝ),
      ∀ (f : TestFnPlane k (⋃ j : Fin n, Metric.ball (y j) (r₀ η j)))
        (g : TestFnPlane k (⋃ i : Fin n, Metric.ball (x i) (rₗ η i))),
        ⟪toL2Section g, T η (toL2Section f)⟫ =
          ∫ z : Euc k, g.toFun z * ∫ z' : Euc k, K z z' * f.toFun z') :
    let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => d_R⁻¹ * wₗ i * w₀ j * K (x i) (y j)
    Tendsto (fun η : ℝ => schattenSum ((η * d_R)⁻¹ • T η) q) (𝓝[>] 0) (𝓝 (matrixSchattenSum q A)) := by
  intro A
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hω_pos : 0 < unitBallVol k := unitBallVol_pos k
  let B₁ : Set (Euc k) := Metric.ball (0 : Euc k) 1
  have hcont_aff : ∀ (c : Euc k) (r : ℝ), Continuous (fun z : Euc k => c + r • z) :=
    fun _ r => continuous_const.add (continuous_const_smul r)
  have hB₁_open : IsOpen B₁ := Metric.isOpen_ball
  have hB₁_meas : MeasurableSet B₁ := hB₁_open.measurableSet
  have hB₁_fin : volume B₁ < ⊤ := Metric.isBounded_ball.measure_lt_top
  -- Fixed Hilbert space V = PiLp 2 (fun _ : Fin n => L2Section k B₁)
  let V := PiLp 2 (fun _ : Fin n => L2Section k B₁)
  -- Constant normalized ball indicator e₁ ∈ L2Section k B₁ and orthonormal family e : Fin n → V
  have h1_memLp : MemLp (B₁.indicator (fun _ : Euc k => (Real.sqrt (unitBallVol k))⁻¹)) 2 volume :=
    memLp_indicator_const 2 hB₁_meas.nullMeasurableSet _ (Or.inr hB₁_fin.ne)
  let e₁_ball : L2Section k B₁ := ⟨h1_memLp.toLp _, by
    show ∀ᵐ z ∂volume, z ∉ B₁ → (h1_memLp.toLp _ : Euc k → ℝ) z = 0
    filter_upwards [MemLp.coeFn_toLp h1_memLp] with z hz hnot
    rw [hz, Set.indicator_of_notMem hnot]⟩
  have he₁_inner : ∀ u : L2Section k B₁,
      ⟪e₁_ball, u⟫ = (Real.sqrt (unitBallVol k))⁻¹ * ∫ z in B₁, (u : Euc k → ℝ) z := fun u => by
    rw [inner_L2Section_eq, ← integral_const_mul, ← integral_indicator hB₁_meas]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp h1_memLp] with z hz
    change (h1_memLp.toLp _ : Euc k → ℝ) z * (u : Euc k → ℝ) z = _
    rw [hz]
    by_cases hm : z ∈ B₁
    · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm]
    · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, zero_mul]
  have he₁_norm : ‖e₁_ball‖ = 1 := by
    have hsq : ‖e₁_ball‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, he₁_inner e₁_ball]
      have hint : ∫ z in B₁, (e₁_ball : Euc k → ℝ) z = (Real.sqrt (unitBallVol k))⁻¹ * unitBallVol k := by
        have hae : ∀ᵐ z ∂(volume.restrict B₁), (e₁_ball : Euc k → ℝ) z = (Real.sqrt (unitBallVol k))⁻¹ := by
          filter_upwards [ae_restrict_of_ae (MemLp.coeFn_toLp h1_memLp), ae_restrict_mem hB₁_meas] with z hz hm
          change (h1_memLp.toLp _ : Euc k → ℝ) z = _
          rw [hz, Set.indicator_of_mem hm]
        rw [setIntegral_congr_ae hB₁_meas (ae_imp_of_ae_restrict hae), setIntegral_const, smul_eq_mul,
          Measure.real]
        change (unitBallVol k) * (Real.sqrt (unitBallVol k))⁻¹ = _
        ring
      rw [hint]
      have hsq_ω : Real.sqrt (unitBallVol k) * Real.sqrt (unitBallVol k) = unitBallVol k :=
        Real.mul_self_sqrt hω_pos.le
      have hne : Real.sqrt (unitBallVol k) ≠ 0 := (Real.sqrt_pos.mpr hω_pos).ne'
      field_simp [hne]; linarith
    nlinarith [norm_nonneg e₁_ball]
  let eV : Fin n → V := fun i => WithLp.toLp 2 fun j : Fin n => if j = i then e₁_ball else 0
  have heV_orth : Orthonormal ℝ eV := by
    rw [orthonormal_iff_ite]; intro i j
    rw [PiLp.inner_apply, Finset.sum_eq_single i]
    · by_cases hij : i = j
      · subst hij; simp [eV, real_inner_self_eq_norm_sq, he₁_norm]
      · simp [eV, hij]
    · intro r _ hri; simp [eV, hri]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have heV_inner : ∀ (i : Fin n) (f : V),
      ⟪eV i, f⟫ = (Real.sqrt (unitBallVol k))⁻¹ * ∫ z in B₁, (f i : Euc k → ℝ) z := fun i f => by
    rw [PiLp.inner_apply, Finset.sum_eq_single i]
    · simp only [eV, ↓reduceIte]; exact he₁_inner (f i)
    · intro r _ hri; simp [eV, hri]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  obtain ⟨B₀, hB₀_ip, _, hB₀_schatten⟩ := exists_embedMatrix_clm eV heV_orth A
  -- Radii tend to 0 as η → 0⁺, so eventually balls are disjoint and contained in U!
  have hrₗ_tend : ∀ i : Fin n, Tendsto (fun η => rₗ η i) (𝓝[>] 0) (𝓝 0) := fun i => by
    have h1 : Tendsto (fun η : ℝ => (η * (wₗ i) ^ 2 / unitBallVol k) ^ (1 / (k : ℝ))) (𝓝[>] 0) (𝓝 0) := by
      have harg : Tendsto (fun η : ℝ => η * (wₗ i) ^ 2 / unitBallVol k) (𝓝[>] 0) (𝓝 0) := by
        simpa using (((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds).mul_const ((wₗ i) ^ 2)).div_const (unitBallVol k)
      have hpow := (Real.continuous_rpow_const (by positivity : 0 ≤ 1 / (k : ℝ))).tendsto 0 |>.comp harg
      simpa [Function.comp_def, one_div, Real.zero_rpow (inv_ne_zero hk_pos.ne')] using hpow
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
    exact (hrₗ_def η hη i).symm
  have hr₀_tend : ∀ j : Fin n, Tendsto (fun η => r₀ η j) (𝓝[>] 0) (𝓝 0) := fun j => by
    have h1 : Tendsto (fun η : ℝ => (η * (w₀ j) ^ 2 / unitBallVol k) ^ (1 / (k : ℝ))) (𝓝[>] 0) (𝓝 0) := by
      have harg : Tendsto (fun η : ℝ => η * (w₀ j) ^ 2 / unitBallVol k) (𝓝[>] 0) (𝓝 0) := by
        simpa using (((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds).mul_const ((w₀ j) ^ 2)).div_const (unitBallVol k)
      have hpow := (Real.continuous_rpow_const (by positivity : 0 ≤ 1 / (k : ℝ))).tendsto 0 |>.comp harg
      simpa [Function.comp_def, one_div, Real.zero_rpow (inv_ne_zero hk_pos.ne')] using hpow
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
    exact (hr₀_def η hη j).symm
  -- Find a positive radius ρ_safe such that ball (x i) ρ_safe ⊆ U, ball (y j) ρ_safe ⊆ U, and pairwise disjoint!
  have hsafe : ∃ ρ > 0,
      (∀ i, Metric.ball (x i) ρ ⊆ U) ∧ (∀ j, Metric.ball (y j) ρ ⊆ U) ∧
      (Pairwise fun i₁ i₂ => Disjoint (Metric.ball (x i₁) ρ) (Metric.ball (x i₂) ρ)) ∧
      (Pairwise fun j₁ j₂ => Disjoint (Metric.ball (y j₁) ρ) (Metric.ball (y j₂) ρ)) := by
    have hxU : ∀ i, ∃ δ > 0, Metric.ball (x i) δ ⊆ U := fun i => Metric.isOpen_iff.mp hUo (x i) (hx_in i)
    have hyU : ∀ j, ∃ δ > 0, Metric.ball (y j) δ ⊆ U := fun j => Metric.isOpen_iff.mp hUo (y j) (hy_in j)
    choose δx hδx_pos hδx_sub using hxU
    choose δy hδy_pos hδy_sub using hyU
    let δ_all : Fin n → ℝ := fun i => min (δx i) (δy i)
    let δ_pair : (Fin n × Fin n) → ℝ := fun p =>
      min (if p.1 = p.2 then 1 else dist (x p.1) (x p.2) / 3)
          (if p.1 = p.2 then 1 else dist (y p.1) (y p.2) / 3)
    by_cases hn0 : n = 0
    · subst hn0; exact ⟨1, one_pos, fun i => i.elim0, fun j => j.elim0, fun i => i.elim0, fun j => j.elim0⟩
    · have hne_n : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      have hne_p : (Finset.univ : Finset (Fin n × Fin n)).Nonempty := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), Finset.mem_univ _⟩
      set ρ₁ := Finset.univ.inf' hne_n δ_all
      set ρ₂ := Finset.univ.inf' hne_p δ_pair
      have hρ₁ : 0 < ρ₁ := (Finset.lt_inf'_iff hne_n).mpr fun i _ => lt_min (hδx_pos i) (hδy_pos i)
      have hρ₂ : 0 < ρ₂ := (Finset.lt_inf'_iff hne_p).mpr fun p _ => by
        dsimp only [δ_pair]
        refine lt_min ?_ ?_
        · split_ifs with h; · exact one_pos
          · exact div_pos (dist_pos.mpr fun heq => h (hx_inj heq)) (by norm_num)
        · split_ifs with h; · exact one_pos
          · exact div_pos (dist_pos.mpr fun heq => h (hy_inj heq)) (by norm_num)
      refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, ?_, ?_, ?_, ?_⟩
      · intro i; refine (Metric.ball_subset_ball ?_).trans (hδx_sub i)
        exact (min_le_left _ _).trans ((Finset.inf'_le δ_all (Finset.mem_univ i)).trans (min_le_left _ _))
      · intro j; refine (Metric.ball_subset_ball ?_).trans (hδy_sub j)
        exact (min_le_left _ _).trans ((Finset.inf'_le δ_all (Finset.mem_univ j)).trans (min_le_right _ _))
      · intro i₁ i₂ hne; rw [Set.disjoint_left]; intro z hz₁ hz₂
        have hle : min ρ₁ ρ₂ ≤ dist (x i₁) (x i₂) / 3 :=
          (min_le_right _ _).trans ((Finset.inf'_le δ_pair (Finset.mem_univ (i₁, i₂))).trans
            (by simpa [δ_pair, hne] using min_le_left _ _))
        have hd1 : dist z (x i₁) < min ρ₁ ρ₂ := Metric.mem_ball.mp hz₁
        have hd2 : dist z (x i₂) < min ρ₁ ρ₂ := Metric.mem_ball.mp hz₂
        have htri : dist (x i₁) (x i₂) ≤ dist (x i₁) z + dist z (x i₂) := dist_triangle _ _ _
        rw [dist_comm (x i₁) z] at htri
        have hpos_d : 0 < dist (x i₁) (x i₂) := dist_pos.mpr fun h => hne (hx_inj h)
        linarith
      · intro j₁ j₂ hne; rw [Set.disjoint_left]; intro z hz₁ hz₂
        have hle : min ρ₁ ρ₂ ≤ dist (y j₁) (y j₂) / 3 :=
          (min_le_right _ _).trans ((Finset.inf'_le δ_pair (Finset.mem_univ (j₁, j₂))).trans
            (by simpa [δ_pair, hne] using min_le_right _ _))
        have hd1 : dist z (y j₁) < min ρ₁ ρ₂ := Metric.mem_ball.mp hz₁
        have hd2 : dist z (y j₂) < min ρ₁ ρ₂ := Metric.mem_ball.mp hz₂
        have htri : dist (y j₁) (y j₂) ≤ dist (y j₁) z + dist z (y j₂) := dist_triangle _ _ _
        rw [dist_comm (y j₁) z] at htri
        have hpos_d : 0 < dist (y j₁) (y j₂) := dist_pos.mpr fun h => hne (hy_inj h)
        linarith
  obtain ⟨ρ_safe, hρ_pos, hBxU, hByU, hBx_disj, hBy_disj⟩ := hsafe
  -- Eventually η > 0 has all radii < ρ_safe and hT_test holds!
  have hgood_ev : ∀ᶠ η : ℝ in 𝓝[>] 0,
      0 < η ∧ (∀ i, 0 < rₗ η i ∧ rₗ η i < ρ_safe) ∧ (∀ j, 0 < r₀ η j ∧ r₀ η j < ρ_safe) ∧
      (∀ (f : TestFnPlane k (⋃ j : Fin n, Metric.ball (y j) (r₀ η j)))
         (g : TestFnPlane k (⋃ i : Fin n, Metric.ball (x i) (rₗ η i))),
        ⟪toL2Section g, T η (toL2Section f)⟫ =
          ∫ z : Euc k, g.toFun z * ∫ z' : Euc k, K z z' * f.toFun z') := by
    have hrₗ_all : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ i : Fin n, rₗ η i < ρ_safe :=
      eventually_all.mpr fun i => (hrₗ_tend i).eventually (Iio_mem_nhds hρ_pos)
    have hr₀_all : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ j : Fin n, r₀ η j < ρ_safe :=
      eventually_all.mpr fun j => (hr₀_tend j).eventually (Iio_mem_nhds hρ_pos)
    filter_upwards [self_mem_nhdsWithin, hrₗ_all, hr₀_all, hT_test] with η (hη : 0 < η) hl_lt h0_lt hTη
    refine ⟨hη, fun i => ⟨?_, hl_lt i⟩, fun j => ⟨?_, h0_lt j⟩, hTη⟩
    · rw [hrₗ_def η hη i]; exact Real.rpow_pos_of_pos (div_pos (mul_pos hη (sq_pos_of_pos (hwₗ i))) hω_pos) _
    · rw [hr₀_def η hη j]; exact Real.rpow_pos_of_pos (div_pos (mul_pos hη (sq_pos_of_pos (hw₀ j))) hω_pos) _
  -- Helper: compute the rescaled operator B η : V →L[ℝ] V for good η, and its exact kernel pairing!
  have hgood_op : ∀ η : ℝ,
      0 < η → (∀ i, 0 < rₗ η i ∧ rₗ η i < ρ_safe) → (∀ j, 0 < r₀ η j ∧ r₀ η j < ρ_safe) →
      (∀ (f : TestFnPlane k (⋃ j : Fin n, Metric.ball (y j) (r₀ η j)))
         (g : TestFnPlane k (⋃ i : Fin n, Metric.ball (x i) (rₗ η i))),
        ⟪toL2Section g, T η (toL2Section f)⟫ =
          ∫ z : Euc k, g.toFun z * ∫ z' : Euc k, K z z' * f.toFun z') →
      ∃ B : V →L[ℝ] V,
        (∀ m : ℕ, singularValue B m = singularValue ((η * d_R)⁻¹ • T η) m) ∧
        (∀ f g : V,
          ⟪g, B f⟫ = ∑ i : Fin n, ∑ j : Fin n,
            (unitBallVol k)⁻¹ * d_R⁻¹ * wₗ i * w₀ j *
              ∫ z in B₁, (g i : Euc k → ℝ) z *
                ∫ z' in B₁, K (x i + rₗ η i • z) (y j + r₀ η j • z') * (f j : Euc k → ℝ) z') := by
    intro η hη hrₗ_g hr₀_g hTη
    have hd_l : Pairwise fun i₁ i₂ => Disjoint (Metric.ball (x i₁) (rₗ η i₁)) (Metric.ball (x i₂) (rₗ η i₂)) :=
      fun i₁ i₂ hne => (hBx_disj hne).mono (Metric.ball_subset_ball (hrₗ_g i₁).2.le)
        (Metric.ball_subset_ball (hrₗ_g i₂).2.le)
    have hd_0 : Pairwise fun j₁ j₂ => Disjoint (Metric.ball (y j₁) (r₀ η j₁)) (Metric.ball (y j₂) (r₀ η j₂)) :=
      fun j₁ j₂ hne => (hBy_disj hne).mono (Metric.ball_subset_ball (hr₀_g j₁).2.le)
        (Metric.ball_subset_ball (hr₀_g j₂).2.le)
    let Φₗ := ballSystemIso x (rₗ η) (fun i => (hrₗ_g i).1) hd_l
    let Φ₀ := ballSystemIso y (r₀ η) (fun j => (hr₀_g j).1) hd_0
    let B : V →L[ℝ] V := Φₗ.symm.toLinearIsometry.toContinuousLinearMap.comp
      (((η * d_R)⁻¹ • T η).comp Φ₀.toLinearIsometry.toContinuousLinearMap)
    refine ⟨B, fun m => singularValue_comp_linearIsometryEquiv Φ₀ Φₗ.symm ((η * d_R)⁻¹ • T η) m, fun f g => ?_⟩
    have hS₀_open : IsOpen (⋃ j : Fin n, Metric.ball (y j) (r₀ η j)) :=
      isOpen_iUnion fun _ => Metric.isOpen_ball
    have hSₗ_open : IsOpen (⋃ i : Fin n, Metric.ball (x i) (rₗ η i)) :=
      isOpen_iUnion fun _ => Metric.isOpen_ball
    have hS₀_fin : volume (⋃ j : Fin n, Metric.ball (y j) (r₀ η j)) < ⊤ :=
      (measure_iUnion_fintype_le _ _).trans_lt (ENNReal.sum_lt_top.mpr fun _ _ => Metric.isBounded_ball.measure_lt_top)
    have hSₗ_fin : volume (⋃ i : Fin n, Metric.ball (x i) (rₗ η i)) < ⊤ :=
      (measure_iUnion_fintype_le _ _).trans_lt (ENNReal.sum_lt_top.mpr fun _ _ => Metric.isBounded_ball.measure_lt_top)
    have hS₀_subU : (⋃ j : Fin n, Metric.ball (y j) (r₀ η j)) ⊆ U :=
      Set.iUnion_subset fun j => (Metric.ball_subset_ball (hr₀_g j).2.le).trans (hByU j)
    have hSₗ_subU : (⋃ i : Fin n, Metric.ball (x i) (rₗ η i)) ⊆ U :=
      Set.iUnion_subset fun i => (Metric.ball_subset_ball (hrₗ_g i).2.le).trans (hBxU i)
    have hK_bd' : ∀ z ∈ ⋃ i, Metric.ball (x i) (rₗ η i), ∀ z' ∈ ⋃ j, Metric.ball (y j) (r₀ η j), |K z z'| ≤ M_K :=
      fun z hz z' hz' => hK_bd z (hSₗ_subU hz) z' (hS₀_subU hz')
    have hpair_full := kernelPairing_L2_of_testFn hS₀_open hSₗ_open hS₀_fin hSₗ_fin hK_cont hMK_nn hK_bd' (T η) hTη
    have hB_ip : ⟪g, B f⟫ = (η * d_R)⁻¹ * ⟪Φₗ g, T η (Φ₀ f)⟫ := by
      change ⟪g, Φₗ.symm (((η * d_R)⁻¹ • T η) (Φ₀ f))⟫ = _
      rw [← Φₗ.inner_map_map g _, LinearIsometryEquiv.apply_symm_apply]
      simp [real_inner_smul_right]
    rw [hB_ip, hpair_full (Φ₀ f) (Φₗ g)]
    -- Break the integrals over the disjoint unions of balls and rescale each ball to B₁!
    have hΦ₀_on : ∀ j : Fin n, ∀ᵐ z' ∂(volume.restrict (Metric.ball (y j) (r₀ η j))),
        ((Φ₀ f : L2Section k _) : Euc k → ℝ) z' =
          (r₀ η j) ^ (-(k : ℝ) / 2) * (f j : Euc k → ℝ) ((r₀ η j)⁻¹ • (z' - y j)) := by
      intro j
      -- Φ₀ f is the sum of emb_r (f r), and on ball (y j) (r₀ η j) all r ≠ j vanish a.e.
      have h1 : ∀ r : Fin n, ((affineSectionIso (y r) (hr₀_g r).1 B₁ (f r) : L2Section k _) : Euc k → ℝ) =ᵐ[volume]
          fun z' => (r₀ η r) ^ (-(k : ℝ) / 2) * (f r : Euc k → ℝ) ((r₀ η r)⁻¹ • (z' - y r)) := fun r =>
        affineSectionIso_coeFn (y r) (hr₀_g r).1 B₁ (f r)
      have h2 : ∀ r : Fin n, ∀ᵐ z' ∂volume, z' ∉ Metric.ball (y r) (r₀ η r) →
          ((affineSectionIso (y r) (hr₀_g r).1 B₁ (f r) : L2Section k _) : Euc k → ℝ) z' = 0 := fun r => by
        filter_upwards [(affineSectionIso (y r) (hr₀_g r).1 B₁ (f r)).2] with z' hz' hnot
        exact hz' (by rwa [image_ball_unit (y r) (hr₀_g r).1])
      let u0 : Fin n → L2Section k (⋃ r : Fin n, Metric.ball (y r) (r₀ η r)) := fun r =>
        inclusionL2 (show ((fun w : Euc k => y r + r₀ η r • w) '' B₁) ⊆ _ by
          rw [image_ball_unit (y r) (hr₀_g r).1]
          exact Set.subset_iUnion (fun r => Metric.ball (y r) (r₀ η r)) r)
          (affineSectionIso (y r) (hr₀_g r).1 B₁ (f r))
      have hsum_ae : ∀ s : Finset (Fin n),
          ((∑ r ∈ s, u0 r : L2Section k _) : Euc k → ℝ) =ᵐ[volume]
          fun z' => ∑ r ∈ s, ((affineSectionIso (y r) (hr₀_g r).1 B₁ (f r) : L2Section k _) : Euc k → ℝ) z' := by
        intro s; induction s using Finset.induction_on with
        | empty => simp only [Finset.sum_empty]; exact Lp.coeFn_zero ℝ 2 (volume : Measure (Euc k))
        | @insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          filter_upwards [Lp.coeFn_add (u0 a : L2Plane k) ((∑ r ∈ s, u0 r : L2Section k _) : L2Plane k), ih]
            with z' hadd hs
          change ((u0 a : L2Plane k) + ((∑ r ∈ s, u0 r : L2Section k _) : L2Plane k)) z' = _
          rw [hadd, Pi.add_apply, hs]; rfl
      filter_upwards [ae_restrict_of_ae (hsum_ae Finset.univ), ae_restrict_of_ae (h1 j),
        ae_restrict_of_ae (ae_all_iff.mpr h2), ae_restrict_mem Metric.isOpen_ball.measurableSet]
        with z' hsum hj hall hzj
      change ((∑ r : Fin n, u0 r : L2Section k _) : Euc k → ℝ) z' = _
      rw [hsum, Finset.sum_eq_single j]
      · exact hj
      · intro r _ hrj; exact hall r (Set.disjoint_left.mp (hd_0 hrj.symm) hzj)
      · intro hj'; exact absurd (Finset.mem_univ j) hj'
    have hΦₗ_on : ∀ i : Fin n, ∀ᵐ z ∂(volume.restrict (Metric.ball (x i) (rₗ η i))),
        ((Φₗ g : L2Section k _) : Euc k → ℝ) z =
          (rₗ η i) ^ (-(k : ℝ) / 2) * (g i : Euc k → ℝ) ((rₗ η i)⁻¹ • (z - x i)) := by
      intro i
      have h1 : ∀ r : Fin n, ((affineSectionIso (x r) (hrₗ_g r).1 B₁ (g r) : L2Section k _) : Euc k → ℝ) =ᵐ[volume]
          fun z => (rₗ η r) ^ (-(k : ℝ) / 2) * (g r : Euc k → ℝ) ((rₗ η r)⁻¹ • (z - x r)) := fun r =>
        affineSectionIso_coeFn (x r) (hrₗ_g r).1 B₁ (g r)
      have h2 : ∀ r : Fin n, ∀ᵐ z ∂volume, z ∉ Metric.ball (x r) (rₗ η r) →
          ((affineSectionIso (x r) (hrₗ_g r).1 B₁ (g r) : L2Section k _) : Euc k → ℝ) z = 0 := fun r => by
        filter_upwards [(affineSectionIso (x r) (hrₗ_g r).1 B₁ (g r)).2] with z hz hnot
        exact hz (by rwa [image_ball_unit (x r) (hrₗ_g r).1])
      let ul : Fin n → L2Section k (⋃ r : Fin n, Metric.ball (x r) (rₗ η r)) := fun r =>
        inclusionL2 (show ((fun w : Euc k => x r + rₗ η r • w) '' B₁) ⊆ _ by
          rw [image_ball_unit (x r) (hrₗ_g r).1]
          exact Set.subset_iUnion (fun r => Metric.ball (x r) (rₗ η r)) r)
          (affineSectionIso (x r) (hrₗ_g r).1 B₁ (g r))
      have hsum_ae : ∀ s : Finset (Fin n),
          ((∑ r ∈ s, ul r : L2Section k _) : Euc k → ℝ) =ᵐ[volume]
          fun z => ∑ r ∈ s, ((affineSectionIso (x r) (hrₗ_g r).1 B₁ (g r) : L2Section k _) : Euc k → ℝ) z := by
        intro s; induction s using Finset.induction_on with
        | empty => simp only [Finset.sum_empty]; exact Lp.coeFn_zero ℝ 2 (volume : Measure (Euc k))
        | @insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          filter_upwards [Lp.coeFn_add (ul a : L2Plane k) ((∑ r ∈ s, ul r : L2Section k _) : L2Plane k), ih]
            with z hadd hs
          change ((ul a : L2Plane k) + ((∑ r ∈ s, ul r : L2Section k _) : L2Plane k)) z = _
          rw [hadd, Pi.add_apply, hs]; rfl
      filter_upwards [ae_restrict_of_ae (hsum_ae Finset.univ), ae_restrict_of_ae (h1 i),
        ae_restrict_of_ae (ae_all_iff.mpr h2), ae_restrict_mem Metric.isOpen_ball.measurableSet]
        with z hsum hi hall hzi
      change ((∑ r : Fin n, ul r : L2Section k _) : Euc k → ℝ) z = _
      rw [hsum, Finset.sum_eq_single i]
      · exact hi
      · intro r _ hri; exact hall r (Set.disjoint_left.mp (hd_l hri.symm) hzi)
      · intro hi'; exact absurd (Finset.mem_univ i) hi'
    -- Rescale inner integral over each ball B(y j, r₀ η j) to B₁
    have hinner_split : ∀ z ∈ ⋃ i : Fin n, Metric.ball (x i) (rₗ η i),
        ∫ z' in ⋃ j : Fin n, Metric.ball (y j) (r₀ η j), K z z' * ((Φ₀ f : L2Section k _) : Euc k → ℝ) z' =
          ∑ j : Fin n, (r₀ η j) ^ ((k : ℝ) / 2) *
            ∫ w' in B₁, K z (y j + r₀ η j • w') * (f j : Euc k → ℝ) w' := by
      intro z hz
      have hint_j : ∀ j : Fin n, IntegrableOn (fun z' => K z z' * ((Φ₀ f : L2Section k _) : Euc k → ℝ) z')
          (Metric.ball (y j) (r₀ η j)) := fun j => by
        refine (((integrableOn_of_memLp_two Metric.isBounded_ball.measure_lt_top (Φ₀ f : L2Plane k)).norm).const_mul M_K).mono'
          (((hK_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable).mul
            (Lp.aestronglyMeasurable (Φ₀ f : L2Plane k)).restrict) ?_
        refine (ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun z' hz' => ?_
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hK_bd' z hz z' (Set.mem_iUnion.mpr ⟨j, hz'⟩)) (abs_nonneg _)
      rw [MeasureTheory.integral_iUnion_fintype (fun _ => Metric.isOpen_ball.measurableSet) hd_0 hint_j]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hcongr : ∫ z' in Metric.ball (y j) (r₀ η j), K z z' * ((Φ₀ f : L2Section k _) : Euc k → ℝ) z' =
          ∫ z' in Metric.ball (y j) (r₀ η j),
            (r₀ η j) ^ (-(k : ℝ) / 2) * (K z z' * (f j : Euc k → ℝ) ((r₀ η j)⁻¹ • (z' - y j))) := by
        refine setIntegral_congr_ae Metric.isOpen_ball.measurableSet ?_
        filter_upwards [ae_imp_of_ae_restrict (hΦ₀_on j)] with z' hz' hmem
        rw [hz' hmem]; ring
      rw [hcongr, integral_const_mul, ← integral_indicator Metric.isOpen_ball.measurableSet]
      have hcov : ∫ z' : Euc k, (Metric.ball (y j) (r₀ η j)).indicator
            (fun z' => K z z' * (f j : Euc k → ℝ) ((r₀ η j)⁻¹ • (z' - y j))) z' =
          (r₀ η j) ^ k * ∫ w' in B₁, K z (y j + r₀ η j • w') * (f j : Euc k → ℝ) w' := by
        rw [← integral_indicator hB₁_meas, ← integral_affineScale (y j) (hr₀_g j).1]
        refine integral_congr_ae (Eventually.of_forall fun z' => ?_)
        have hmem_iff : z' ∈ Metric.ball (y j) (r₀ η j) ↔ (r₀ η j)⁻¹ • (z' - y j) ∈ B₁ := by
          simp only [B₁, Metric.mem_ball, dist_eq_norm, sub_zero, norm_smul,
            Real.norm_of_nonneg (inv_pos.mpr (hr₀_g j).1).le]
          exact (inv_mul_lt_one₀ (hr₀_g j).1).symm
        by_cases hm : z' ∈ Metric.ball (y j) (r₀ η j)
        · dsimp only
          rw [Set.indicator_of_mem hm, Set.indicator_of_mem (hmem_iff.mp hm),
            smul_inv_smul₀ (hr₀_g j).1.ne', add_sub_cancel]
        · dsimp only
          rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem (fun h => hm (hmem_iff.mpr h))]
      rw [hcov, ← mul_assoc]
      have hr_comb : (r₀ η j) ^ (-(k : ℝ) / 2) * (r₀ η j) ^ k = (r₀ η j) ^ ((k : ℝ) / 2) := by
        rw [← Real.rpow_natCast (r₀ η j) k, ← Real.rpow_add (hr₀_g j).1]; congr 1; ring
      rw [hr_comb]
    -- Now split outer integral over ⋃ i, B(x i, rₗ η i) and rescale each ball to B₁!
    have houter_i : ∀ i : Fin n, IntegrableOn (fun z : Euc k =>
        ((Φₗ g : L2Section k _) : Euc k → ℝ) z *
          ∫ z' in ⋃ j : Fin n, Metric.ball (y j) (r₀ η j), K z z' * ((Φ₀ f : L2Section k _) : Euc k → ℝ) z')
        (Metric.ball (x i) (rₗ η i)) := fun i => by
      have hinner_m : AEStronglyMeasurable
          (fun z => ∫ z' in ⋃ j, Metric.ball (y j) (r₀ η j), K z z' * ((Φ₀ f : L2Section k _) : Euc k → ℝ) z')
          (volume.restrict (Metric.ball (x i) (rₗ η i))) :=
        aestronglyMeasurable_kernel_integral hK_cont (Φ₀ f : L2Plane k)
      have hbd_in : ∀ z ∈ Metric.ball (x i) (rₗ η i),
          |∫ z' in ⋃ j, Metric.ball (y j) (r₀ η j), K z z' * ((Φ₀ f : L2Section k _) : Euc k → ℝ) z'| ≤
            M_K * Real.sqrt (volume (⋃ j, Metric.ball (y j) (r₀ η j))).toReal * ‖Φ₀ f‖ := by
        intro z hz
        have h1 : ∫ z' in ⋃ j, Metric.ball (y j) (r₀ η j), |((Φ₀ f : L2Section k _) : Euc k → ℝ) z'| ≤
            Real.sqrt (volume (⋃ j, Metric.ball (y j) (r₀ η j))).toReal * ‖Φ₀ f‖ := by
          have hl1 := (integral_abs_le_sqrt_area_mul_norm hS₀_fin hS₀_open.measurableSet (Φ₀ f)).2
          have heq : ∫ z' in ⋃ j, Metric.ball (y j) (r₀ η j), |((Φ₀ f : L2Section k _) : Euc k → ℝ) z'| =
              ∫ z' : Euc k, |((Φ₀ f : L2Section k _) : Euc k → ℝ) z'| := by
            rw [← integral_indicator hS₀_open.measurableSet]
            refine integral_congr_ae ?_
            filter_upwards [(Φ₀ f).2] with z' hz'
            by_cases hm : z' ∈ ⋃ j, Metric.ball (y j) (r₀ η j)
            · exact Set.indicator_of_mem hm _
            · rw [Set.indicator_of_notMem hm, hz' hm, abs_zero]
          rwa [heq]
        calc |∫ z' in ⋃ j, Metric.ball (y j) (r₀ η j), K z z' * ((Φ₀ f : L2Section k _) : Euc k → ℝ) z'|
            ≤ ∫ z' in ⋃ j, Metric.ball (y j) (r₀ η j), ‖K z z' * ((Φ₀ f : L2Section k _) : Euc k → ℝ) z'‖ := by
              rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
          _ ≤ ∫ z' in ⋃ j, Metric.ball (y j) (r₀ η j), M_K * |((Φ₀ f : L2Section k _) : Euc k → ℝ) z'| := by
              refine setIntegral_mono_on ?_
                (((integrableOn_of_memLp_two hS₀_fin (Φ₀ f : L2Plane k)).norm).const_mul M_K)
                hS₀_open.measurableSet fun z' hz' => ?_
              · refine (((integrableOn_of_memLp_two hS₀_fin (Φ₀ f : L2Plane k)).norm).const_mul M_K).mono'
                  (((hK_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable).mul
                    (Lp.aestronglyMeasurable (Φ₀ f : L2Plane k)).restrict).norm ?_
                refine (ae_restrict_mem hS₀_open.measurableSet).mono fun z' hz' => ?_
                rw [norm_norm, Real.norm_eq_abs, abs_mul]
                exact mul_le_mul_of_nonneg_right (hK_bd' z (Set.mem_iUnion.mpr ⟨i, hz⟩) z' hz') (abs_nonneg _)
              · rw [Real.norm_eq_abs, abs_mul]
                exact mul_le_mul_of_nonneg_right (hK_bd' z (Set.mem_iUnion.mpr ⟨i, hz⟩) z' hz') (abs_nonneg _)
          _ = M_K * ∫ z' in ⋃ j, Metric.ball (y j) (r₀ η j), |((Φ₀ f : L2Section k _) : Euc k → ℝ) z'| :=
              integral_const_mul _ _
          _ ≤ M_K * (Real.sqrt (volume (⋃ j, Metric.ball (y j) (r₀ η j))).toReal * ‖Φ₀ f‖) :=
              mul_le_mul_of_nonneg_left h1 hMK_nn
          _ = _ := by ring
      refine (((integrableOn_of_memLp_two Metric.isBounded_ball.measure_lt_top (Φₗ g : L2Plane k)).norm).const_mul
        (M_K * Real.sqrt (volume (⋃ j, Metric.ball (y j) (r₀ η j))).toReal * ‖Φ₀ f‖)).mono'
        ((Lp.aestronglyMeasurable (Φₗ g : L2Plane k)).restrict.mul hinner_m) ?_
      refine (ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun z hz => ?_
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul_of_nonneg_left (hbd_in z hz) (abs_nonneg _)).trans_eq (mul_comm _ _)
    rw [MeasureTheory.integral_iUnion_fintype (fun _ => Metric.isOpen_ball.measurableSet) hd_l houter_i,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hcongr_i : ∫ z in Metric.ball (x i) (rₗ η i),
          ((Φₗ g : L2Section k _) : Euc k → ℝ) z *
            ∫ z' in ⋃ j, Metric.ball (y j) (r₀ η j), K z z' * ((Φ₀ f : L2Section k _) : Euc k → ℝ) z' =
        ∫ z in Metric.ball (x i) (rₗ η i),
          ∑ j : Fin n, ((rₗ η i) ^ (-(k : ℝ) / 2) * (r₀ η j) ^ ((k : ℝ) / 2)) *
            ((g i : Euc k → ℝ) ((rₗ η i)⁻¹ • (z - x i)) *
              ∫ w' in B₁, K z (y j + r₀ η j • w') * (f j : Euc k → ℝ) w') := by
      refine setIntegral_congr_ae Metric.isOpen_ball.measurableSet ?_
      filter_upwards [ae_imp_of_ae_restrict (hΦₗ_on i)] with z hz hzi
      rw [hz hzi, hinner_split z (Set.mem_iUnion.mpr ⟨i, hzi⟩), Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hcongr_i, integral_finset_sum_loc]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_const_mul, ← integral_indicator Metric.isOpen_ball.measurableSet]
      have hcov_i : ∫ z : Euc k, (Metric.ball (x i) (rₗ η i)).indicator
            (fun z => (g i : Euc k → ℝ) ((rₗ η i)⁻¹ • (z - x i)) *
              ∫ w' in B₁, K z (y j + r₀ η j • w') * (f j : Euc k → ℝ) w') z =
          (rₗ η i) ^ k * ∫ w in B₁, (g i : Euc k → ℝ) w *
            ∫ w' in B₁, K (x i + rₗ η i • w) (y j + r₀ η j • w') * (f j : Euc k → ℝ) w' := by
        rw [← integral_indicator hB₁_meas, ← integral_affineScale (x i) (hrₗ_g i).1]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        have hmem_iff : z ∈ Metric.ball (x i) (rₗ η i) ↔ (rₗ η i)⁻¹ • (z - x i) ∈ B₁ := by
          simp only [B₁, Metric.mem_ball, dist_eq_norm, sub_zero, norm_smul,
            Real.norm_of_nonneg (inv_pos.mpr (hrₗ_g i).1).le]
          exact (inv_mul_lt_one₀ (hrₗ_g i).1).symm
        by_cases hm : z ∈ Metric.ball (x i) (rₗ η i)
        · dsimp only
          rw [Set.indicator_of_mem hm, Set.indicator_of_mem (hmem_iff.mp hm),
            smul_inv_smul₀ (hrₗ_g i).1.ne', add_sub_cancel]
        · dsimp only
          rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem (fun h => hm (hmem_iff.mpr h))]
      rw [hcov_i]
      -- Simplify the Jacobian prefactor: (η * d_R)⁻¹ * (rₗ η i)^(-k/2) * (r₀ η j)^(k/2) * (rₗ η i)^k = ω_k⁻¹ * d_R⁻¹ * wₗ i * w₀ j!
      have hrₗ_pow : (rₗ η i) ^ ((k : ℝ) / 2) = Real.sqrt (η / unitBallVol k) * wₗ i := by
        rw [hrₗ_def η hη i, ← Real.rpow_mul (by positivity : 0 ≤ η * (wₗ i) ^ 2 / unitBallVol k)]
        have hexp : 1 / (k : ℝ) * ((k : ℝ) / 2) = 1 / 2 := by field_simp [hk_pos.ne']
        rw [hexp, ← Real.sqrt_eq_rpow, mul_div_right_comm, Real.sqrt_mul (by positivity),
          Real.sqrt_sq (hwₗ i).le]
      have hr₀_pow : (r₀ η j) ^ ((k : ℝ) / 2) = Real.sqrt (η / unitBallVol k) * w₀ j := by
        rw [hr₀_def η hη j, ← Real.rpow_mul (by positivity : 0 ≤ η * (w₀ j) ^ 2 / unitBallVol k)]
        have hexp : 1 / (k : ℝ) * ((k : ℝ) / 2) = 1 / 2 := by field_simp [hk_pos.ne']
        rw [hexp, ← Real.sqrt_eq_rpow, mul_div_right_comm, Real.sqrt_mul (by positivity),
          Real.sqrt_sq (hw₀ j).le]
      have hr_comb_i : (rₗ η i) ^ (-(k : ℝ) / 2) * (rₗ η i) ^ k = (rₗ η i) ^ ((k : ℝ) / 2) := by
        rw [← Real.rpow_natCast (rₗ η i) k, ← Real.rpow_add (hrₗ_g i).1]; congr 1; ring
      have hpref_eq : (η * d_R)⁻¹ * ((rₗ η i) ^ (-(k : ℝ) / 2) * (r₀ η j) ^ ((k : ℝ) / 2) * (rₗ η i) ^ k) =
          (unitBallVol k)⁻¹ * d_R⁻¹ * wₗ i * w₀ j := by
        have h1 : (rₗ η i) ^ (-(k : ℝ) / 2) * (r₀ η j) ^ ((k : ℝ) / 2) * (rₗ η i) ^ k =
            (rₗ η i) ^ ((k : ℝ) / 2) * (r₀ η j) ^ ((k : ℝ) / 2) := by
          rw [mul_right_comm, hr_comb_i]
        rw [h1, hrₗ_pow, hr₀_pow]
        have hsq : Real.sqrt (η / unitBallVol k) * Real.sqrt (η / unitBallVol k) = η / unitBallVol k :=
          Real.mul_self_sqrt (by positivity)
        calc (η * d_R)⁻¹ * (Real.sqrt (η / unitBallVol k) * wₗ i * (Real.sqrt (η / unitBallVol k) * w₀ j))
            = (η * d_R)⁻¹ * ((Real.sqrt (η / unitBallVol k) * Real.sqrt (η / unitBallVol k)) * wₗ i * w₀ j) := by ring
          _ = (η * d_R)⁻¹ * ((η / unitBallVol k) * wₗ i * w₀ j) := by rw [hsq]
          _ = (unitBallVol k)⁻¹ * d_R⁻¹ * wₗ i * w₀ j := by
              field_simp [hη.ne', hdR.ne', hω_pos.ne']
      calc (η * d_R)⁻¹ * ((rₗ η i) ^ (-(k : ℝ) / 2) * (r₀ η j) ^ ((k : ℝ) / 2) *
            ((rₗ η i) ^ k * ∫ w in B₁, (g i : Euc k → ℝ) w *
              ∫ w' in B₁, K (x i + rₗ η i • w) (y j + r₀ η j • w') * (f j : Euc k → ℝ) w'))
          = ((η * d_R)⁻¹ * ((rₗ η i) ^ (-(k : ℝ) / 2) * (r₀ η j) ^ ((k : ℝ) / 2) * (rₗ η i) ^ k)) *
            ∫ w in B₁, (g i : Euc k → ℝ) w *
              ∫ w' in B₁, K (x i + rₗ η i • w) (y j + r₀ η j • w') * (f j : Euc k → ℝ) w' := by ring
        _ = _ := by rw [hpref_eq]
    · intro j _
      -- Integrability of each summand on Metric.ball (x i) (rₗ η i)
      have hinner_m : AEStronglyMeasurable
          (fun z => ∫ w' in B₁, K z (y j + r₀ η j • w') * (f j : Euc k → ℝ) w')
          (volume.restrict (Metric.ball (x i) (rₗ η i))) :=
        aestronglyMeasurable_kernel_integral (K := fun z w' => K z (y j + r₀ η j • w'))
          (hK_cont.comp (continuous_fst.prodMk ((hcont_aff (y j) (r₀ η j)).comp continuous_snd)))
          (f j : L2Plane k)
      have hfj_l1 : ∫ w' in B₁, |(f j : Euc k → ℝ) w'| ≤ Real.sqrt (unitBallVol k) * ‖f j‖ := by
        have hl1 := (integral_abs_le_sqrt_area_mul_norm hB₁_fin hB₁_meas (f j)).2
        have heq : ∫ w' in B₁, |(f j : Euc k → ℝ) w'| = ∫ w' : Euc k, |(f j : Euc k → ℝ) w'| := by
          rw [← integral_indicator hB₁_meas]; refine integral_congr_ae ?_
          filter_upwards [(f j).2] with w' hw'
          by_cases hm : w' ∈ B₁
          · exact Set.indicator_of_mem hm _
          · rw [Set.indicator_of_notMem hm, hw' hm, abs_zero]
        rwa [heq]
      have hbd_in : ∀ z ∈ Metric.ball (x i) (rₗ η i),
          |∫ w' in B₁, K z (y j + r₀ η j • w') * (f j : Euc k → ℝ) w'| ≤ M_K * Real.sqrt (unitBallVol k) * ‖f j‖ := by
        intro z hz
        calc |∫ w' in B₁, K z (y j + r₀ η j • w') * (f j : Euc k → ℝ) w'|
            ≤ ∫ w' in B₁, ‖K z (y j + r₀ η j • w') * (f j : Euc k → ℝ) w'‖ := by
              rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
          _ ≤ ∫ w' in B₁, M_K * |(f j : Euc k → ℝ) w'| := by
              refine setIntegral_mono_on ?_
                (((integrableOn_of_memLp_two hB₁_fin (f j : L2Plane k)).norm).const_mul M_K)
                hB₁_meas fun w' hw' => ?_
              · refine (((integrableOn_of_memLp_two hB₁_fin (f j : L2Plane k)).norm).const_mul M_K).mono'
                  (((hK_cont.comp (continuous_const.prodMk (hcont_aff (y j) (r₀ η j)))).aestronglyMeasurable).mul
                    (Lp.aestronglyMeasurable (f j : L2Plane k)).restrict).norm ?_
                refine (ae_restrict_mem hB₁_meas).mono fun w' hw' => ?_
                rw [norm_norm, Real.norm_eq_abs, abs_mul]
                have hw'_mem : y j + r₀ η j • w' ∈ Metric.ball (y j) (r₀ η j) := by
                  rw [← image_ball_unit (y j) (hr₀_g j).1]; exact ⟨w', hw', rfl⟩
                exact mul_le_mul_of_nonneg_right (hK_bd' z (Set.mem_iUnion.mpr ⟨i, hz⟩) _
                  (Set.mem_iUnion.mpr ⟨j, hw'_mem⟩)) (abs_nonneg _)
              · rw [Real.norm_eq_abs, abs_mul]
                have hw'_mem : y j + r₀ η j • w' ∈ Metric.ball (y j) (r₀ η j) := by
                  rw [← image_ball_unit (y j) (hr₀_g j).1]; exact ⟨w', hw', rfl⟩
                exact mul_le_mul_of_nonneg_right (hK_bd' z (Set.mem_iUnion.mpr ⟨i, hz⟩) _
                  (Set.mem_iUnion.mpr ⟨j, hw'_mem⟩)) (abs_nonneg _)
          _ = M_K * ∫ w' in B₁, |(f j : Euc k → ℝ) w'| := integral_const_mul _ _
          _ ≤ M_K * (Real.sqrt (unitBallVol k) * ‖f j‖) := mul_le_mul_of_nonneg_left hfj_l1 hMK_nn
          _ = _ := by ring
      have hgi_mem : MemLp (fun z => (rₗ η i) ^ (-(k : ℝ) / 2) * (g i : Euc k → ℝ) ((rₗ η i)⁻¹ • (z - x i))) 2 volume :=
        memLp_affineScale (x i) (hrₗ_g i).1 (Lp.memLp (g i : L2Plane k))
      have hgi_int : IntegrableOn (fun z => |(g i : Euc k → ℝ) ((rₗ η i)⁻¹ • (z - x i))|) (Metric.ball (x i) (rₗ η i)) := by
        have : Fact (volume (Metric.ball (x i) (rₗ η i)) < ⊤) := ⟨Metric.isBounded_ball.measure_lt_top⟩
        have h1 := ((hgi_mem.restrict (Metric.ball (x i) (rₗ η i))).integrable one_le_two).norm.const_mul
          ((rₗ η i) ^ ((k : ℝ) / 2))
        refine h1.congr (Eventually.of_forall fun z => ?_)
        dsimp only
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (hrₗ_g i).1 _), ← mul_assoc,
          ← Real.rpow_add (hrₗ_g i).1]; ring_nf; rw [Real.rpow_zero, one_mul]
      refine ((hgi_int.const_mul (M_K * Real.sqrt (unitBallVol k) * ‖f j‖)).const_mul
        |(rₗ η i) ^ (-(k : ℝ) / 2) * (r₀ η j) ^ ((k : ℝ) / 2)|).mono' ?_ ?_
      · have hm_g : AEStronglyMeasurable (fun z => (g i : Euc k → ℝ) ((rₗ η i)⁻¹ • (z - x i)))
            (volume.restrict (Metric.ball (x i) (rₗ η i))) := by
          have h1 := hgi_mem.aestronglyMeasurable.const_mul ((rₗ η i) ^ ((k : ℝ) / 2))
          refine (h1.restrict).congr (Eventually.of_forall fun z => ?_)
          dsimp only; rw [← mul_assoc, ← Real.rpow_add (hrₗ_g i).1]; ring_nf; rw [Real.rpow_zero, one_mul]
        exact (hm_g.mul hinner_m).const_mul _
      · refine (ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun z hz => ?_
        rw [Real.norm_eq_abs, abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_left (hbd_in z hz) (abs_nonneg _)).trans_eq (mul_comm _ _)
  -- Cauchy-Schwarz operator norm bound for kernel operators on V = PiLp 2 (Fin n → L²(B₁))!
  set W_sum : ℝ := ∑ i : Fin n, ∑ j : Fin n, d_R⁻¹ * wₗ i * w₀ j
  have hWsum_nn : 0 ≤ W_sum := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (inv_nonneg.mpr hdR.le) (hwₗ i).le) (hw₀ j).le
  have hop_bound_of_kernel_diff : ∀ (L : V →L[ℝ] V) (E_ker : Fin n → Fin n → Euc k → Euc k → ℝ)
      (ε : ℝ), 0 ≤ ε →
      (∀ i j, Continuous (fun p : Euc k × Euc k => E_ker i j p.1 p.2)) →
      (∀ i j, ∀ z ∈ B₁, ∀ z' ∈ B₁, |E_ker i j z z'| ≤ ε) →
      (∀ f g : V, ⟪g, L f⟫ = ∑ i : Fin n, ∑ j : Fin n,
        (unitBallVol k)⁻¹ * d_R⁻¹ * wₗ i * w₀ j *
          ∫ z in B₁, (g i : Euc k → ℝ) z * ∫ z' in B₁, E_ker i j z z' * (f j : Euc k → ℝ) z') →
      ‖L‖ ≤ W_sum * ε := by
    intro L E_ker ε hε hE_cont hE_bd hL_ip
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hWsum_nn hε) fun f => ?_
    by_cases hLf : L f = 0
    · rw [hLf, norm_zero]; exact mul_nonneg (mul_nonneg hWsum_nn hε) (norm_nonneg f)
    · have hLf_pos : 0 < ‖L f‖ := norm_pos_iff.mpr hLf
      have hsq : ‖L f‖ ^ 2 ≤ W_sum * ε * ‖f‖ * ‖L f‖ := by
        rw [← real_inner_self_eq_norm_sq, hL_ip f (L f)]
        have hcomp_le : ∀ (u : V) (r : Fin n), ∫ z in B₁, |(u r : Euc k → ℝ) z| ≤ Real.sqrt (unitBallVol k) * ‖u‖ := by
          intro u r
          have hl1 := (integral_abs_le_sqrt_area_mul_norm hB₁_fin hB₁_meas (u r)).2
          have heq : ∫ z in B₁, |(u r : Euc k → ℝ) z| = ∫ z : Euc k, |(u r : Euc k → ℝ) z| := by
            rw [← integral_indicator hB₁_meas]; refine integral_congr_ae ?_
            filter_upwards [(u r).2] with z hz
            by_cases hm : z ∈ B₁
            · exact Set.indicator_of_mem hm _
            · rw [Set.indicator_of_notMem hm, hz hm, abs_zero]
          rw [heq]
          exact hl1.trans (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le u r) (Real.sqrt_nonneg _))
        have hterm_le : ∀ i j : Fin n,
            (unitBallVol k)⁻¹ * d_R⁻¹ * wₗ i * w₀ j *
              (∫ z in B₁, ((L f) i : Euc k → ℝ) z * ∫ z' in B₁, E_ker i j z z' * (f j : Euc k → ℝ) z') ≤
            (d_R⁻¹ * wₗ i * w₀ j) * ε * ‖f‖ * ‖L f‖ := by
          intro i j
          have hpref_nn : 0 ≤ (unitBallVol k)⁻¹ * d_R⁻¹ * wₗ i * w₀ j := by
            have := hwₗ i; have := hw₀ j; positivity
          have hin_bd : ∀ z ∈ B₁, |∫ z' in B₁, E_ker i j z z' * (f j : Euc k → ℝ) z'| ≤
              ε * (Real.sqrt (unitBallVol k) * ‖f‖) := by
            intro z hz
            calc |∫ z' in B₁, E_ker i j z z' * (f j : Euc k → ℝ) z'|
                ≤ ∫ z' in B₁, ‖E_ker i j z z' * (f j : Euc k → ℝ) z'‖ := by
                  rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
              _ ≤ ∫ z' in B₁, ε * |(f j : Euc k → ℝ) z'| := by
                  refine setIntegral_mono_on ?_
                    (((integrableOn_of_memLp_two hB₁_fin (f j : L2Plane k)).norm).const_mul ε)
                    hB₁_meas fun z' hz' => ?_
                  · refine (((integrableOn_of_memLp_two hB₁_fin (f j : L2Plane k)).norm).const_mul ε).mono'
                      ((((hE_cont i j).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable).mul
                        (Lp.aestronglyMeasurable (f j : L2Plane k)).restrict).norm ?_
                    refine (ae_restrict_mem hB₁_meas).mono fun z' hz' => ?_
                    rw [norm_norm, Real.norm_eq_abs, abs_mul]
                    exact mul_le_mul_of_nonneg_right (hE_bd i j z hz z' hz') (abs_nonneg _)
                  · rw [Real.norm_eq_abs, abs_mul]
                    exact mul_le_mul_of_nonneg_right (hE_bd i j z hz z' hz') (abs_nonneg _)
              _ = ε * ∫ z' in B₁, |(f j : Euc k → ℝ) z'| := integral_const_mul _ _
              _ ≤ ε * (Real.sqrt (unitBallVol k) * ‖f‖) := mul_le_mul_of_nonneg_left (hcomp_le f j) hε
          have hout_bd : ∫ z in B₁, ((L f) i : Euc k → ℝ) z * ∫ z' in B₁, E_ker i j z z' * (f j : Euc k → ℝ) z' ≤
              unitBallVol k * ε * ‖f‖ * ‖L f‖ := by
            have hinner_m : AEStronglyMeasurable (fun z => ∫ z' in B₁, E_ker i j z z' * (f j : Euc k → ℝ) z')
                (volume.restrict B₁) :=
              aestronglyMeasurable_kernel_integral (hE_cont i j) (f j : L2Plane k)
            calc ∫ z in B₁, ((L f) i : Euc k → ℝ) z * ∫ z' in B₁, E_ker i j z z' * (f j : Euc k → ℝ) z'
                ≤ |∫ z in B₁, ((L f) i : Euc k → ℝ) z * ∫ z' in B₁, E_ker i j z z' * (f j : Euc k → ℝ) z'| :=
                  le_abs_self _
              _ ≤ ∫ z in B₁, ‖((L f) i : Euc k → ℝ) z * ∫ z' in B₁, E_ker i j z z' * (f j : Euc k → ℝ) z'‖ := by
                  rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
              _ ≤ ∫ z in B₁, (ε * (Real.sqrt (unitBallVol k) * ‖f‖)) * |((L f) i : Euc k → ℝ) z| := by
                  refine setIntegral_mono_on ?_
                    (((integrableOn_of_memLp_two hB₁_fin ((L f) i : L2Plane k)).norm).const_mul
                      (ε * (Real.sqrt (unitBallVol k) * ‖f‖)))
                    hB₁_meas fun z hz => ?_
                  · refine (((integrableOn_of_memLp_two hB₁_fin ((L f) i : L2Plane k)).norm).const_mul
                      (ε * (Real.sqrt (unitBallVol k) * ‖f‖))).mono'
                      ((Lp.aestronglyMeasurable ((L f) i : L2Plane k)).restrict.mul hinner_m).norm ?_
                    refine (ae_restrict_mem hB₁_meas).mono fun z hz => ?_
                    simp only [Real.norm_eq_abs, abs_abs, abs_mul]
                    exact (mul_le_mul_of_nonneg_left (hin_bd z hz) (abs_nonneg _)).trans_eq (mul_comm _ _)
                  · simp only [Real.norm_eq_abs, abs_mul]
                    exact (mul_le_mul_of_nonneg_left (hin_bd z hz) (abs_nonneg _)).trans_eq (mul_comm _ _)
              _ = (ε * (Real.sqrt (unitBallVol k) * ‖f‖)) * ∫ z in B₁, |((L f) i : Euc k → ℝ) z| :=
                  integral_const_mul _ _
              _ ≤ (ε * (Real.sqrt (unitBallVol k) * ‖f‖)) * (Real.sqrt (unitBallVol k) * ‖L f‖) :=
                  mul_le_mul_of_nonneg_left (hcomp_le (L f) i) (by positivity)
              _ = (Real.sqrt (unitBallVol k) * Real.sqrt (unitBallVol k)) * ε * ‖f‖ * ‖L f‖ := by ring
              _ = unitBallVol k * ε * ‖f‖ * ‖L f‖ := by rw [Real.mul_self_sqrt hω_pos.le]
          calc (unitBallVol k)⁻¹ * d_R⁻¹ * wₗ i * w₀ j *
                (∫ z in B₁, ((L f) i : Euc k → ℝ) z * ∫ z' in B₁, E_ker i j z z' * (f j : Euc k → ℝ) z')
              ≤ (unitBallVol k)⁻¹ * d_R⁻¹ * wₗ i * w₀ j * (unitBallVol k * ε * ‖f‖ * ‖L f‖) :=
                mul_le_mul_of_nonneg_left hout_bd hpref_nn
            _ = (d_R⁻¹ * wₗ i * w₀ j) * ε * ‖f‖ * ‖L f‖ := by field_simp [hω_pos.ne']
        calc ∑ i : Fin n, ∑ j : Fin n,
              (unitBallVol k)⁻¹ * d_R⁻¹ * wₗ i * w₀ j *
                ∫ z in B₁, ((L f) i : Euc k → ℝ) z * ∫ z' in B₁, E_ker i j z z' * (f j : Euc k → ℝ) z'
            ≤ ∑ i : Fin n, ∑ j : Fin n, (d_R⁻¹ * wₗ i * w₀ j) * ε * ‖f‖ * ‖L f‖ :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm_le i j
          _ = W_sum * ε * ‖f‖ * ‖L f‖ := by
              dsimp only [W_sum]; simp_rw [← Finset.sum_mul]
      have : ‖L f‖ * ‖L f‖ ≤ (W_sum * ε * ‖f‖) * ‖L f‖ := by linarith [sq ‖L f‖]
      exact le_of_mul_le_mul_right this hLf_pos
  -- Step A: Uniform sub-exponential singular-value tail bound from HasExpSeparableApprox!
  obtain ⟨C_sep, hCsep_pos, c_sep, hcsep_pos, hsep⟩ := hK_sep
  set c_sv : ℝ := c_sep / 4
  have hcsv_pos : 0 < c_sv := by positivity
  set C_sv : ℝ := max (W_sum * M_K + 1) ((W_sum * C_sep + 1) * Real.exp c_sep) * Real.exp (2 * c_sv)
  have hCsv_pos : 0 < C_sv := by positivity
  have hsv_tail : ∀ η : ℝ,
      0 < η → (∀ i, 0 < rₗ η i ∧ rₗ η i < ρ_safe) → (∀ j, 0 < r₀ η j ∧ r₀ η j < ρ_safe) →
      (∀ (f : TestFnPlane k (⋃ j : Fin n, Metric.ball (y j) (r₀ η j)))
         (g : TestFnPlane k (⋃ i : Fin n, Metric.ball (x i) (rₗ η i))),
        ⟪toL2Section g, T η (toL2Section f)⟫ =
          ∫ z : Euc k, g.toFun z * ∫ z' : Euc k, K z z' * f.toFun z') →
      ∀ m : ℕ, singularValue ((η * d_R)⁻¹ • T η) m ≤ C_sv * Real.exp (-c_sv * (m : ℝ) ^ (1 / (k : ℝ))) := by
    intro η hη hrₗ_g hr₀_g hTη m
    obtain ⟨B, hB_sv, hB_ip⟩ := hgood_op η hη hrₗ_g hr₀_g hTη
    rw [← hB_sv m]
    have hB_op : ‖B‖ ≤ W_sum * M_K :=
      hop_bound_of_kernel_diff B (fun i j z z' => K (x i + rₗ η i • z) (y j + r₀ η j • z')) M_K hMK_nn
        (fun i j => hK_cont.comp (((hcont_aff (x i) (rₗ η i)).comp continuous_fst).prodMk
          ((hcont_aff (y j) (r₀ η j)).comp continuous_snd)))
        (fun i j z hz z' hz' => by
          have hz_in : x i + rₗ η i • z ∈ U :=
            hBxU i (Metric.ball_subset_ball (hrₗ_g i).2.le (by rw [← image_ball_unit (x i) (hrₗ_g i).1]; exact ⟨z, hz, rfl⟩))
          have hz'_in : y j + r₀ η j • z' ∈ U :=
            hByU j (Metric.ball_subset_ball (hr₀_g j).2.le (by rw [← image_ball_unit (y j) (hr₀_g j).1]; exact ⟨z', hz', rfl⟩))
          exact hK_bd _ hz_in _ hz'_in)
        hB_ip
    by_cases hm : m < 2 ^ k
    · have hm_rpow : (m : ℝ) ^ (1 / (k : ℝ)) ≤ 2 := by
        have hm_le : (m : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast hm.le
        calc (m : ℝ) ^ (1 / (k : ℝ)) ≤ ((2 : ℝ) ^ k) ^ (1 / (k : ℝ)) :=
              Real.rpow_le_rpow (Nat.cast_nonneg m) hm_le (by positivity)
          _ = 2 := by
              rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num), mul_one_div_cancel hk_pos.ne',
                Real.rpow_one]
      have hexp_ge : 1 ≤ Real.exp (2 * c_sv) * Real.exp (-c_sv * (m : ℝ) ^ (1 / (k : ℝ))) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
      calc singularValue B m ≤ ‖B‖ := singularValue_le_opNorm B m
        _ ≤ W_sum * M_K := hB_op
        _ ≤ max (W_sum * M_K + 1) ((W_sum * C_sep + 1) * Real.exp c_sep) :=
            (show W_sum * M_K ≤ W_sum * M_K + 1 by linarith).trans (le_max_left _ _)
        _ ≤ max (W_sum * M_K + 1) ((W_sum * C_sep + 1) * Real.exp c_sep) *
              (Real.exp (2 * c_sv) * Real.exp (-c_sv * (m : ℝ) ^ (1 / (k : ℝ)))) :=
            le_mul_of_one_le_right (by positivity) hexp_ge
        _ = C_sv * Real.exp (-c_sv * (m : ℝ) ^ (1 / (k : ℝ))) := by dsimp only [C_sv]; ring
    · push Not at hm
      set D : ℕ := Nat.floor ((m : ℝ) ^ (1 / (k : ℝ)) / 2)
      have hD_ge1 : 1 ≤ D := by
        have h2 : (2 : ℝ) ≤ (m : ℝ) ^ (1 / (k : ℝ)) := by
          have hm_ge : (2 : ℝ) ^ k ≤ (m : ℝ) := by exact_mod_cast hm
          calc (2 : ℝ) = ((2 : ℝ) ^ k) ^ (1 / (k : ℝ)) := by
                rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num), mul_one_div_cancel hk_pos.ne',
                  Real.rpow_one]
            _ ≤ (m : ℝ) ^ (1 / (k : ℝ)) := Real.rpow_le_rpow (by positivity) hm_ge (by positivity)
        exact Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr (by linarith)).ne'
      have h2Dk_le : (2 * D) ^ k ≤ m := by
        have h1 : (D : ℝ) ≤ (m : ℝ) ^ (1 / (k : ℝ)) / 2 := Nat.floor_le (by positivity)
        have h2 : (2 * (D : ℝ)) ^ k ≤ ((m : ℝ) ^ (1 / (k : ℝ))) ^ k :=
          pow_le_pow_left₀ (by positivity) (by linarith) k
        have h3 : ((m : ℝ) ^ (1 / (k : ℝ))) ^ k = (m : ℝ) := by
          rw [← Real.rpow_natCast _ k, ← Real.rpow_mul (Nat.cast_nonneg m), one_div_mul_cancel hk_pos.ne',
            Real.rpow_one]
        rw [h3] at h2
        exact_mod_cast (by simpa [Nat.cast_mul, Nat.cast_pow] using h2 : ((2 * D) ^ k : ℝ) ≤ (m : ℝ))
      obtain ⟨N, φ, ψ, hN_le, hφ_cont, hψ_cont, hsep_bd⟩ := hsep D hD_ge1
      -- Build rank-≤ N operator F : V →L[ℝ] V from φ, ψ!
      have hφ_mem : ∀ (s : Fin N) (i : Fin n),
          MemLp (B₁.indicator fun z => (Real.sqrt (unitBallVol k))⁻¹ * d_R⁻¹ * wₗ i * φ s (x i + rₗ η i • z)) 2 volume :=
        fun s i => by
          obtain ⟨Mφ, hMφ⟩ := (isCompact_closedBall (0 : Euc k) 1).exists_bound_of_continuousOn
            (continuous_const.mul ((hφ_cont s).comp (hcont_aff (x i) (rₗ η i)))).continuousOn
          refine (memLp_indicator_const 2 hB₁_meas.nullMeasurableSet (max Mφ 0) (Or.inr hB₁_fin.ne)).mono'
            ((continuous_const.mul ((hφ_cont s).comp (hcont_aff (x i) (rₗ η i)))).aestronglyMeasurable.indicator hB₁_meas) ?_
          refine Eventually.of_forall fun z => ?_
          by_cases hz : z ∈ B₁
          · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
            exact (hMφ z (Metric.ball_subset_closedBall hz)).trans (le_max_left _ _)
          · simp [hz]
      have hψ_mem : ∀ (s : Fin N) (j : Fin n),
          MemLp (B₁.indicator fun z' => (Real.sqrt (unitBallVol k))⁻¹ * w₀ j * ψ s (y j + r₀ η j • z')) 2 volume :=
        fun s j => by
          obtain ⟨Mψ, hMψ⟩ := (isCompact_closedBall (0 : Euc k) 1).exists_bound_of_continuousOn
            (continuous_const.mul ((hψ_cont s).comp (hcont_aff (y j) (r₀ η j)))).continuousOn
          refine (memLp_indicator_const 2 hB₁_meas.nullMeasurableSet (max Mψ 0) (Or.inr hB₁_fin.ne)).mono'
            ((continuous_const.mul ((hψ_cont s).comp (hcont_aff (y j) (r₀ η j)))).aestronglyMeasurable.indicator hB₁_meas) ?_
          refine Eventually.of_forall fun z' => ?_
          by_cases hz : z' ∈ B₁
          · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
            exact (hMψ z' (Metric.ball_subset_closedBall hz)).trans (le_max_left _ _)
          · simp [hz]
      let uV (s : Fin N) : V := WithLp.toLp 2 fun i : Fin n =>
        ⟨(hφ_mem s i).toLp _, by
          show ∀ᵐ z ∂volume, z ∉ B₁ → ((hφ_mem s i).toLp _ : Euc k → ℝ) z = 0
          filter_upwards [MemLp.coeFn_toLp (hφ_mem s i)] with z hz hnot
          rw [hz, Set.indicator_of_notMem hnot]⟩
      let vV (s : Fin N) : V := WithLp.toLp 2 fun j : Fin n =>
        ⟨(hψ_mem s j).toLp _, by
          show ∀ᵐ z' ∂volume, z' ∉ B₁ → ((hψ_mem s j).toLp _ : Euc k → ℝ) z' = 0
          filter_upwards [MemLp.coeFn_toLp (hψ_mem s j)] with z' hz hnot
          rw [hz, Set.indicator_of_notMem hnot]⟩
      let F : V →L[ℝ] V := ∑ s : Fin N, (innerSL ℝ (vV s)).smulRight (uV s)
      have hF_range : LinearMap.range F.toLinearMap ≤ Submodule.span ℝ (Set.range uV) := by
        rintro _ ⟨f, rfl⟩
        change (∑ s : Fin N, (innerSL ℝ (vV s)).smulRight (uV s)) f ∈ Submodule.span ℝ (Set.range uV)
        have happly : ∀ (t : Finset (Fin N)),
            (∑ s ∈ t, (innerSL ℝ (vV s)).smulRight (uV s)) f = ∑ s ∈ t, ⟪vV s, f⟫ • uV s := by
          intro t; induction t using Finset.induction_on with
          | empty => simp
          | @insert a t ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha]
            change ((innerSL ℝ (vV a)).smulRight (uV a)) f + (∑ s ∈ t, (innerSL ℝ (vV s)).smulRight (uV s)) f = _
            rw [ih]; rfl
        rw [happly Finset.univ]
        exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
      have hspan_fin : FiniteDimensional ℝ (Submodule.span ℝ (Set.range uV)) :=
        FiniteDimensional.span_of_finite ℝ (Set.finite_range uV)
      have hF_fin : FiniteDimensional ℝ (LinearMap.range F.toLinearMap) :=
        Submodule.finiteDimensional_of_le hF_range
      have hF_rank : Module.finrank ℝ (LinearMap.range F.toLinearMap) ≤ m := by
        have h1 : Module.finrank ℝ (LinearMap.range F.toLinearMap) ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range uV)) :=
          Submodule.finrank_mono hF_range
        have h2 : Module.finrank ℝ (Submodule.span ℝ (Set.range uV)) ≤ N := by
          classical
          refine (finrank_span_le_card (Set.range uV)).trans ?_
          rw [Set.toFinset_range]
          exact Finset.card_image_le.trans (by simp)
        exact h1.trans (h2.trans (hN_le.trans h2Dk_le))
      have hF_ip : ∀ f g : V, ⟪g, F f⟫ = ∑ i : Fin n, ∑ j : Fin n,
          (unitBallVol k)⁻¹ * d_R⁻¹ * wₗ i * w₀ j *
            ∫ z in B₁, (g i : Euc k → ℝ) z *
              ∫ z' in B₁, (∑ s : Fin N, φ s (x i + rₗ η i • z) * ψ s (y j + r₀ η j • z')) * (f j : Euc k → ℝ) z' := by
        intro f g
        have happly : ∀ (t : Finset (Fin N)),
            (∑ s ∈ t, (innerSL ℝ (vV s)).smulRight (uV s)) f = ∑ s ∈ t, ⟪vV s, f⟫ • uV s := by
          intro t; induction t using Finset.induction_on with
          | empty => simp
          | @insert a t ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha]
            change ((innerSL ℝ (vV a)).smulRight (uV a)) f + (∑ s ∈ t, (innerSL ℝ (vV s)).smulRight (uV s)) f = _
            rw [ih]; rfl
        change ⟪g, (∑ s : Fin N, (innerSL ℝ (vV s)).smulRight (uV s)) f⟫ = _
        rw [happly Finset.univ, inner_sum]
        have heach_s : ∀ s : Fin N, ⟪g, ⟪vV s, f⟫ • uV s⟫ =
            ∑ i : Fin n, ∑ j : Fin n,
              (unitBallVol k)⁻¹ * d_R⁻¹ * wₗ i * w₀ j *
                ∫ z in B₁, (g i : Euc k → ℝ) z *
                  ∫ z' in B₁, (φ s (x i + rₗ η i • z) * ψ s (y j + r₀ η j • z')) * (f j : Euc k → ℝ) z' := by
          intro s
          rw [real_inner_smul_right g (uV s) ⟪vV s, f⟫, PiLp.inner_apply, PiLp.inner_apply]
          have hgu : ∀ i : Fin n, ⟪g i, uV s i⟫ =
              (Real.sqrt (unitBallVol k))⁻¹ * d_R⁻¹ * wₗ i *
                ∫ z in B₁, (g i : Euc k → ℝ) z * φ s (x i + rₗ η i • z) := fun i => by
            rw [inner_L2Section_eq, ← integral_const_mul, ← integral_indicator hB₁_meas]
            refine integral_congr_ae ?_
            filter_upwards [MemLp.coeFn_toLp (hφ_mem s i)] with z hz
            change (g i : Euc k → ℝ) z * ((hφ_mem s i).toLp _ : Euc k → ℝ) z = _
            rw [hz]
            by_cases hm : z ∈ B₁
            · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm]; ring
            · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, mul_zero]
          have hvf : ∀ j : Fin n, ⟪vV s j, f j⟫ =
              (Real.sqrt (unitBallVol k))⁻¹ * w₀ j *
                ∫ z' in B₁, ψ s (y j + r₀ η j • z') * (f j : Euc k → ℝ) z' := fun j => by
            rw [inner_L2Section_eq, ← integral_const_mul, ← integral_indicator hB₁_meas]
            refine integral_congr_ae ?_
            filter_upwards [MemLp.coeFn_toLp (hψ_mem s j)] with z' hz
            change ((hψ_mem s j).toLp _ : Euc k → ℝ) z' * (f j : Euc k → ℝ) z' = _
            rw [hz]
            by_cases hm : z' ∈ B₁
            · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm]; ring
            · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, zero_mul]
          simp_rw [hgu, hvf, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          have hpull : ∫ z in B₁, (g i : Euc k → ℝ) z *
                ∫ z' in B₁, (φ s (x i + rₗ η i • z) * ψ s (y j + r₀ η j • z')) * (f j : Euc k → ℝ) z' =
              (∫ z in B₁, (g i : Euc k → ℝ) z * φ s (x i + rₗ η i • z)) *
                (∫ z' in B₁, ψ s (y j + r₀ η j • z') * (f j : Euc k → ℝ) z') := by
            have h1 : ∀ z : Euc k,
                ∫ z' in B₁, (φ s (x i + rₗ η i • z) * ψ s (y j + r₀ η j • z')) * (f j : Euc k → ℝ) z' =
                  φ s (x i + rₗ η i • z) * ∫ z' in B₁, ψ s (y j + r₀ η j • z') * (f j : Euc k → ℝ) z' := fun z => by
              rw [← integral_const_mul]; congr 1; ext z'; ring
            simp_rw [h1, ← mul_assoc]
            rw [integral_mul_const]
          rw [hpull]
          have hsq : (Real.sqrt (unitBallVol k))⁻¹ * (Real.sqrt (unitBallVol k))⁻¹ = (unitBallVol k)⁻¹ := by
            rw [← mul_inv, Real.mul_self_sqrt hω_pos.le]
          calc (Real.sqrt (unitBallVol k))⁻¹ * w₀ j * (∫ z' in B₁, ψ s (y j + r₀ η j • z') * (f j : Euc k → ℝ) z') *
                ((Real.sqrt (unitBallVol k))⁻¹ * d_R⁻¹ * wₗ i * (∫ z in B₁, (g i : Euc k → ℝ) z * φ s (x i + rₗ η i • z)))
              = ((Real.sqrt (unitBallVol k))⁻¹ * (Real.sqrt (unitBallVol k))⁻¹) * d_R⁻¹ * wₗ i * w₀ j *
                ((∫ z in B₁, (g i : Euc k → ℝ) z * φ s (x i + rₗ η i • z)) *
                  (∫ z' in B₁, ψ s (y j + r₀ η j • z') * (f j : Euc k → ℝ) z')) := by ring
            _ = _ := by rw [hsq]
        simp_rw [heach_s]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.mul_sum]
        congr 1
        rw [← integral_finset_sum_loc]
        · refine setIntegral_congr_fun hB₁_meas fun z _ => ?_
          rw [← Finset.mul_sum]
          congr 1
          rw [← integral_finset_sum_loc]
          · refine setIntegral_congr_fun hB₁_meas fun z' _ => by rw [Finset.sum_mul]
          · intro s _
            obtain ⟨Mψ, hMψ⟩ := (isCompact_closedBall (0 : Euc k) 1).exists_bound_of_continuousOn
              ((hψ_cont s).comp (hcont_aff (y j) (r₀ η j))).continuousOn
            refine (((integrableOn_of_memLp_two hB₁_fin (f j : L2Plane k)).norm).const_mul
              (|φ s (x i + rₗ η i • z)| * max Mψ 0)).mono'
              ((continuous_const.mul ((hψ_cont s).comp (hcont_aff (y j) (r₀ η j)))).aestronglyMeasurable.mul
                (Lp.aestronglyMeasurable (f j : L2Plane k)).restrict) ?_
            refine (ae_restrict_mem hB₁_meas).mono fun z' hz' => ?_
            rw [Real.norm_eq_abs, abs_mul, abs_mul]
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              ((by simpa [Real.norm_eq_abs] using hMψ z' (Metric.ball_subset_closedBall hz') : |ψ s (y j + r₀ η j • z')| ≤ Mψ).trans (le_max_left _ _))
              (abs_nonneg _)) (abs_nonneg _)
        · intro s _
          obtain ⟨Mφ, hMφ⟩ := (isCompact_closedBall (0 : Euc k) 1).exists_bound_of_continuousOn
            ((hφ_cont s).comp (hcont_aff (x i) (rₗ η i))).continuousOn
          obtain ⟨Mψ, hMψ⟩ := (isCompact_closedBall (0 : Euc k) 1).exists_bound_of_continuousOn
            ((hψ_cont s).comp (hcont_aff (y j) (r₀ η j))).continuousOn
          have hinner_m : AEStronglyMeasurable
              (fun z => ∫ z' in B₁, (φ s (x i + rₗ η i • z) * ψ s (y j + r₀ η j • z')) * (f j : Euc k → ℝ) z')
              (volume.restrict B₁) :=
            aestronglyMeasurable_kernel_integral
              (K := fun z z' => φ s (x i + rₗ η i • z) * ψ s (y j + r₀ η j • z'))
              (((hφ_cont s).comp ((hcont_aff (x i) (rₗ η i)).comp continuous_fst)).mul
                ((hψ_cont s).comp ((hcont_aff (y j) (r₀ η j)).comp continuous_snd)))
              (f j : L2Plane k)
          have hfj_l1 : ∫ z' in B₁, |(f j : Euc k → ℝ) z'| ≤ Real.sqrt (unitBallVol k) * ‖f j‖ := by
            have hl1 := (integral_abs_le_sqrt_area_mul_norm hB₁_fin hB₁_meas (f j)).2
            have heq : ∫ z' in B₁, |(f j : Euc k → ℝ) z'| = ∫ z' : Euc k, |(f j : Euc k → ℝ) z'| := by
              rw [← integral_indicator hB₁_meas]; refine integral_congr_ae ?_
              filter_upwards [(f j).2] with z' hz'
              by_cases hm : z' ∈ B₁
              · exact Set.indicator_of_mem hm _
              · rw [Set.indicator_of_notMem hm, hz' hm, abs_zero]
            rwa [heq]
          refine (((integrableOn_of_memLp_two hB₁_fin (g i : L2Plane k)).norm).const_mul
            (max Mφ 0 * max Mψ 0 * (Real.sqrt (unitBallVol k) * ‖f j‖))).mono'
            ((Lp.aestronglyMeasurable (g i : L2Plane k)).restrict.mul hinner_m) ?_
          refine (ae_restrict_mem hB₁_meas).mono fun z hz => ?_
          rw [Real.norm_eq_abs, abs_mul]
          refine (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)).trans_eq (mul_comm _ _)
          calc |∫ z' in B₁, (φ s (x i + rₗ η i • z) * ψ s (y j + r₀ η j • z')) * (f j : Euc k → ℝ) z'|
              ≤ ∫ z' in B₁, ‖(φ s (x i + rₗ η i • z) * ψ s (y j + r₀ η j • z')) * (f j : Euc k → ℝ) z'‖ := by
                rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
            _ ≤ ∫ z' in B₁, (max Mφ 0 * max Mψ 0) * |(f j : Euc k → ℝ) z'| := by
                refine setIntegral_mono_on ?_
                  (((integrableOn_of_memLp_two hB₁_fin (f j : L2Plane k)).norm).const_mul (max Mφ 0 * max Mψ 0))
                  hB₁_meas fun z' hz' => ?_
                · refine (((integrableOn_of_memLp_two hB₁_fin (f j : L2Plane k)).norm).const_mul (max Mφ 0 * max Mψ 0)).mono'
                    ((continuous_const.mul ((hψ_cont s).comp (hcont_aff (y j) (r₀ η j)))).aestronglyMeasurable.mul
                      (Lp.aestronglyMeasurable (f j : L2Plane k)).restrict).norm ?_
                  refine (ae_restrict_mem hB₁_meas).mono fun z' hz' => ?_
                  simp only [Real.norm_eq_abs, abs_abs, abs_mul]
                  exact mul_le_mul_of_nonneg_right
                    (mul_le_mul ((by simpa [Real.norm_eq_abs] using hMφ z (Metric.ball_subset_closedBall hz) : |φ s (x i + rₗ η i • z)| ≤ Mφ).trans (le_max_left _ _))
                      ((by simpa [Real.norm_eq_abs] using hMψ z' (Metric.ball_subset_closedBall hz') : |ψ s (y j + r₀ η j • z')| ≤ Mψ).trans (le_max_left _ _))
                      (abs_nonneg _) (le_max_right _ _)) (abs_nonneg _)
                · rw [Real.norm_eq_abs, abs_mul, abs_mul]
                  exact mul_le_mul_of_nonneg_right
                    (mul_le_mul ((by simpa [Real.norm_eq_abs] using hMφ z (Metric.ball_subset_closedBall hz) : |φ s (x i + rₗ η i • z)| ≤ Mφ).trans (le_max_left _ _))
                      ((by simpa [Real.norm_eq_abs] using hMψ z' (Metric.ball_subset_closedBall hz') : |ψ s (y j + r₀ η j • z')| ≤ Mψ).trans (le_max_left _ _))
                      (abs_nonneg _) (le_max_right _ _)) (abs_nonneg _)
            _ = (max Mφ 0 * max Mψ 0) * ∫ z' in B₁, |(f j : Euc k → ℝ) z'| := integral_const_mul _ _
            _ ≤ (max Mφ 0 * max Mψ 0) * (Real.sqrt (unitBallVol k) * ‖f j‖) :=
                mul_le_mul_of_nonneg_left hfj_l1 (by positivity)
      have hBF_op : ‖B - F‖ ≤ W_sum * (C_sep * Real.exp (-c_sep * (D : ℝ))) := by
        refine hop_bound_of_kernel_diff (B - F)
          (fun i j z z' => K (x i + rₗ η i • z) (y j + r₀ η j • z') -
            ∑ s : Fin N, φ s (x i + rₗ η i • z) * ψ s (y j + r₀ η j • z'))
          (C_sep * Real.exp (-c_sep * (D : ℝ))) (by positivity)
          (fun i j =>
            (hK_cont.comp (((hcont_aff (x i) (rₗ η i)).comp continuous_fst).prodMk
              ((hcont_aff (y j) (r₀ η j)).comp continuous_snd))).sub
            (continuous_finset_sum_loc Finset.univ _ fun s _ =>
              ((hφ_cont s).comp ((hcont_aff (x i) (rₗ η i)).comp continuous_fst)).mul
                ((hψ_cont s).comp ((hcont_aff (y j) (r₀ η j)).comp continuous_snd))))
          (fun i j z hz z' hz' => by
            have hz_in : x i + rₗ η i • z ∈ U :=
              hBxU i (Metric.ball_subset_ball (hrₗ_g i).2.le (by rw [← image_ball_unit (x i) (hrₗ_g i).1]; exact ⟨z, hz, rfl⟩))
            have hz'_in : y j + r₀ η j • z' ∈ U :=
              hByU j (Metric.ball_subset_ball (hr₀_g j).2.le (by rw [← image_ball_unit (y j) (hr₀_g j).1]; exact ⟨z', hz', rfl⟩))
            exact hsep_bd _ hz_in _ hz'_in)
          (fun f g => by
            change ⟪g, B f - F f⟫ = _
            rw [inner_sub_right, hB_ip f g, hF_ip f g,
              ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← mul_sub]
            congr 1
            have hint_K : IntegrableOn (fun z => (g i : Euc k → ℝ) z *
                ∫ z' in B₁, K (x i + rₗ η i • z) (y j + r₀ η j • z') * (f j : Euc k → ℝ) z') B₁ := by
              have hinner_m : AEStronglyMeasurable (fun z => ∫ z' in B₁, K (x i + rₗ η i • z) (y j + r₀ η j • z') * (f j : Euc k → ℝ) z')
                  (volume.restrict B₁) :=
                aestronglyMeasurable_kernel_integral
                  (K := fun z z' => K (x i + rₗ η i • z) (y j + r₀ η j • z'))
                  (hK_cont.comp (((hcont_aff (x i) (rₗ η i)).comp continuous_fst).prodMk
                    ((hcont_aff (y j) (r₀ η j)).comp continuous_snd)))
                  (f j : L2Plane k)
              have hfj_l1 : ∫ z' in B₁, |(f j : Euc k → ℝ) z'| ≤ Real.sqrt (unitBallVol k) * ‖f j‖ := by
                have hl1 := (integral_abs_le_sqrt_area_mul_norm hB₁_fin hB₁_meas (f j)).2
                have heq : ∫ z' in B₁, |(f j : Euc k → ℝ) z'| = ∫ z' : Euc k, |(f j : Euc k → ℝ) z'| := by
                  rw [← integral_indicator hB₁_meas]; refine integral_congr_ae ?_
                  filter_upwards [(f j).2] with z' hz'
                  by_cases hm : z' ∈ B₁
                  · exact Set.indicator_of_mem hm _
                  · rw [Set.indicator_of_notMem hm, hz' hm, abs_zero]
                rwa [heq]
              refine (((integrableOn_of_memLp_two hB₁_fin (g i : L2Plane k)).norm).const_mul
                (M_K * Real.sqrt (unitBallVol k) * ‖f j‖)).mono'
                ((Lp.aestronglyMeasurable (g i : L2Plane k)).restrict.mul hinner_m) ?_
              refine (ae_restrict_mem hB₁_meas).mono fun z hz => ?_
              rw [Real.norm_eq_abs, abs_mul]
              refine (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)).trans_eq (mul_comm _ _)
              calc |∫ z' in B₁, K (x i + rₗ η i • z) (y j + r₀ η j • z') * (f j : Euc k → ℝ) z'|
                  ≤ ∫ z' in B₁, ‖K (x i + rₗ η i • z) (y j + r₀ η j • z') * (f j : Euc k → ℝ) z'‖ := by
                    rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
                _ ≤ ∫ z' in B₁, M_K * |(f j : Euc k → ℝ) z'| := by
                    refine setIntegral_mono_on ?_
                      (((integrableOn_of_memLp_two hB₁_fin (f j : L2Plane k)).norm).const_mul M_K)
                      hB₁_meas fun z' hz' => ?_
                    · refine (((integrableOn_of_memLp_two hB₁_fin (f j : L2Plane k)).norm).const_mul M_K).mono'
                        (((hK_cont.comp (continuous_const.prodMk (hcont_aff (y j) (r₀ η j)))).aestronglyMeasurable).mul
                          (Lp.aestronglyMeasurable (f j : L2Plane k)).restrict).norm ?_
                      refine (ae_restrict_mem hB₁_meas).mono fun z' hz' => ?_
                      rw [norm_norm, Real.norm_eq_abs, abs_mul]
                      have hz_in : x i + rₗ η i • z ∈ U := hBxU i (Metric.ball_subset_ball (hrₗ_g i).2.le (by rw [← image_ball_unit (x i) (hrₗ_g i).1]; exact ⟨z, hz, rfl⟩))
                      have hz'_in : y j + r₀ η j • z' ∈ U := hByU j (Metric.ball_subset_ball (hr₀_g j).2.le (by rw [← image_ball_unit (y j) (hr₀_g j).1]; exact ⟨z', hz', rfl⟩))
                      exact mul_le_mul_of_nonneg_right (hK_bd _ hz_in _ hz'_in) (abs_nonneg _)
                    · rw [Real.norm_eq_abs, abs_mul]
                      have hz_in : x i + rₗ η i • z ∈ U := hBxU i (Metric.ball_subset_ball (hrₗ_g i).2.le (by rw [← image_ball_unit (x i) (hrₗ_g i).1]; exact ⟨z, hz, rfl⟩))
                      have hz'_in : y j + r₀ η j • z' ∈ U := hByU j (Metric.ball_subset_ball (hr₀_g j).2.le (by rw [← image_ball_unit (y j) (hr₀_g j).1]; exact ⟨z', hz', rfl⟩))
                      exact mul_le_mul_of_nonneg_right (hK_bd _ hz_in _ hz'_in) (abs_nonneg _)
                _ = M_K * ∫ z' in B₁, |(f j : Euc k → ℝ) z'| := integral_const_mul _ _
                _ ≤ M_K * (Real.sqrt (unitBallVol k) * ‖f j‖) := mul_le_mul_of_nonneg_left hfj_l1 hMK_nn
                _ = _ := by ring
            have hint_F : IntegrableOn (fun z => (g i : Euc k → ℝ) z *
                ∫ z' in B₁, (∑ s : Fin N, φ s (x i + rₗ η i • z) * ψ s (y j + r₀ η j • z')) * (f j : Euc k → ℝ) z') B₁ := by
              have hcont_F : Continuous (fun p : Euc k × Euc k =>
                  ∑ s : Fin N, φ s (x i + rₗ η i • p.1) * ψ s (y j + r₀ η j • p.2)) :=
                continuous_finset_sum_loc Finset.univ _ fun s _ =>
                  ((hφ_cont s).comp ((hcont_aff (x i) (rₗ η i)).comp continuous_fst)).mul
                    ((hψ_cont s).comp ((hcont_aff (y j) (r₀ η j)).comp continuous_snd))
              obtain ⟨MF, hMF⟩ := (isCompact_closedBall (0 : Euc k) 1 |>.prod (isCompact_closedBall (0 : Euc k) 1)).exists_bound_of_continuousOn hcont_F.continuousOn
              have hinner_m : AEStronglyMeasurable (fun z => ∫ z' in B₁, (∑ s : Fin N, φ s (x i + rₗ η i • z) * ψ s (y j + r₀ η j • z')) * (f j : Euc k → ℝ) z')
                  (volume.restrict B₁) :=
                aestronglyMeasurable_kernel_integral
                  (K := fun z z' => ∑ s : Fin N, φ s (x i + rₗ η i • z) * ψ s (y j + r₀ η j • z'))
                  hcont_F (f j : L2Plane k)
              have hfj_l1 : ∫ z' in B₁, |(f j : Euc k → ℝ) z'| ≤ Real.sqrt (unitBallVol k) * ‖f j‖ := by
                have hl1 := (integral_abs_le_sqrt_area_mul_norm hB₁_fin hB₁_meas (f j)).2
                have heq : ∫ z' in B₁, |(f j : Euc k → ℝ) z'| = ∫ z' : Euc k, |(f j : Euc k → ℝ) z'| := by
                  rw [← integral_indicator hB₁_meas]; refine integral_congr_ae ?_
                  filter_upwards [(f j).2] with z' hz'
                  by_cases hm : z' ∈ B₁
                  · exact Set.indicator_of_mem hm _
                  · rw [Set.indicator_of_notMem hm, hz' hm, abs_zero]
                rwa [heq]
              refine (((integrableOn_of_memLp_two hB₁_fin (g i : L2Plane k)).norm).const_mul
                (max MF 0 * Real.sqrt (unitBallVol k) * ‖f j‖)).mono'
                ((Lp.aestronglyMeasurable (g i : L2Plane k)).restrict.mul hinner_m) ?_
              refine (ae_restrict_mem hB₁_meas).mono fun z hz => ?_
              rw [Real.norm_eq_abs, abs_mul]
              refine (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)).trans_eq (mul_comm _ _)
              calc |∫ z' in B₁, (∑ s : Fin N, φ s (x i + rₗ η i • z) * ψ s (y j + r₀ η j • z')) * (f j : Euc k → ℝ) z'|
                  ≤ ∫ z' in B₁, ‖(∑ s : Fin N, φ s (x i + rₗ η i • z) * ψ s (y j + r₀ η j • z')) * (f j : Euc k → ℝ) z'‖ := by
                    rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
                _ ≤ ∫ z' in B₁, max MF 0 * |(f j : Euc k → ℝ) z'| := by
                    refine setIntegral_mono_on ?_
                      (((integrableOn_of_memLp_two hB₁_fin (f j : L2Plane k)).norm).const_mul (max MF 0))
                      hB₁_meas fun z' hz' => ?_
                    · refine (((integrableOn_of_memLp_two hB₁_fin (f j : L2Plane k)).norm).const_mul (max MF 0)).mono'
                        ((hcont_F.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.mul
                          (Lp.aestronglyMeasurable (f j : L2Plane k)).restrict).norm ?_
                      refine (ae_restrict_mem hB₁_meas).mono fun z' hz' => ?_
                      simp only [Real.norm_eq_abs, abs_abs, abs_mul]
                      exact mul_le_mul_of_nonneg_right
                        ((by simpa [Real.norm_eq_abs] using hMF (z, z') ⟨Metric.ball_subset_closedBall hz, Metric.ball_subset_closedBall hz'⟩ : |∑ s : Fin N, φ s (x i + rₗ η i • z) * ψ s (y j + r₀ η j • z')| ≤ MF).trans (le_max_left _ _))
                        (abs_nonneg _)
                    · rw [Real.norm_eq_abs, abs_mul]
                      exact mul_le_mul_of_nonneg_right
                        ((by simpa [Real.norm_eq_abs] using hMF (z, z') ⟨Metric.ball_subset_closedBall hz, Metric.ball_subset_closedBall hz'⟩ : |∑ s : Fin N, φ s (x i + rₗ η i • z) * ψ s (y j + r₀ η j • z')| ≤ MF).trans (le_max_left _ _))
                        (abs_nonneg _)
                _ = max MF 0 * ∫ z' in B₁, |(f j : Euc k → ℝ) z'| := integral_const_mul _ _
                _ ≤ max MF 0 * (Real.sqrt (unitBallVol k) * ‖f j‖) := mul_le_mul_of_nonneg_left hfj_l1 (le_max_right _ _)
                _ = _ := by ring
            rw [← integral_sub hint_K hint_F]
            refine setIntegral_congr_fun hB₁_meas fun z hz => ?_
            rw [← mul_sub]
            congr 1
            have hi1 : IntegrableOn (fun z' => K (x i + rₗ η i • z) (y j + r₀ η j • z') * (f j : Euc k → ℝ) z') B₁ := by
              refine (((integrableOn_of_memLp_two hB₁_fin (f j : L2Plane k)).norm).const_mul M_K).mono'
                (((hK_cont.comp (continuous_const.prodMk (hcont_aff (y j) (r₀ η j)))).aestronglyMeasurable).mul
                  (Lp.aestronglyMeasurable (f j : L2Plane k)).restrict) ?_
              refine (ae_restrict_mem hB₁_meas).mono fun z' hz' => ?_
              rw [Real.norm_eq_abs, abs_mul]
              have hz_in : x i + rₗ η i • z ∈ U := hBxU i (Metric.ball_subset_ball (hrₗ_g i).2.le (by rw [← image_ball_unit (x i) (hrₗ_g i).1]; exact ⟨z, hz, rfl⟩))
              have hz'_in : y j + r₀ η j • z' ∈ U := hByU j (Metric.ball_subset_ball (hr₀_g j).2.le (by rw [← image_ball_unit (y j) (hr₀_g j).1]; exact ⟨z', hz', rfl⟩))
              exact mul_le_mul_of_nonneg_right (hK_bd _ hz_in _ hz'_in) (abs_nonneg _)
            have hi2 : IntegrableOn (fun z' => (∑ s : Fin N, φ s (x i + rₗ η i • z) * ψ s (y j + r₀ η j • z')) * (f j : Euc k → ℝ) z') B₁ := by
              have hcont_z : Continuous (fun z' => ∑ s : Fin N, φ s (x i + rₗ η i • z) * ψ s (y j + r₀ η j • z')) :=
                continuous_finset_sum_loc Finset.univ _ fun s _ =>
                  continuous_const.mul ((hψ_cont s).comp (hcont_aff (y j) (r₀ η j)))
              obtain ⟨Mz, hMz⟩ := (isCompact_closedBall (0 : Euc k) 1).exists_bound_of_continuousOn hcont_z.continuousOn
              refine (((integrableOn_of_memLp_two hB₁_fin (f j : L2Plane k)).norm).const_mul (max Mz 0)).mono'
                (hcont_z.aestronglyMeasurable.mul (Lp.aestronglyMeasurable (f j : L2Plane k)).restrict) ?_
              refine (ae_restrict_mem hB₁_meas).mono fun z' hz' => ?_
              rw [Real.norm_eq_abs, abs_mul]
              exact mul_le_mul_of_nonneg_right
                ((by simpa [Real.norm_eq_abs] using hMz z' (Metric.ball_subset_closedBall hz') : |∑ s : Fin N, φ s (x i + rₗ η i • z) * ψ s (y j + r₀ η j • z')| ≤ Mz).trans (le_max_left _ _)) (abs_nonneg _)
            rw [← integral_sub hi1 hi2]
            refine setIntegral_congr_fun hB₁_meas fun z' _ => by ring)
      have hD_lb : (m : ℝ) ^ (1 / (k : ℝ)) / 2 - 1 ≤ (D : ℝ) := by
        have := Nat.lt_floor_add_one ((m : ℝ) ^ (1 / (k : ℝ)) / 2)
        linarith
      have hexp_D : Real.exp (-c_sep * (D : ℝ)) ≤ Real.exp c_sep * Real.exp (-c_sv * (m : ℝ) ^ (1 / (k : ℝ))) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hmr_nn : 0 ≤ (m : ℝ) ^ (1 / (k : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg m) _
        dsimp only [c_sv]; nlinarith [hcsep_pos]
      calc singularValue B m ≤ ‖B - F‖ := singularValue_le_opNorm_sub hF_fin hF_rank
        _ ≤ W_sum * (C_sep * Real.exp (-c_sep * (D : ℝ))) := hBF_op
        _ ≤ (W_sum * C_sep + 1) * (Real.exp c_sep * Real.exp (-c_sv * (m : ℝ) ^ (1 / (k : ℝ)))) := by
            have h1 : W_sum * (C_sep * Real.exp (-c_sep * (D : ℝ))) = (W_sum * C_sep) * Real.exp (-c_sep * (D : ℝ)) := by ring
            rw [h1]
            exact mul_le_mul (by linarith) hexp_D (Real.exp_pos _).le (by positivity)
        _ = ((W_sum * C_sep + 1) * Real.exp c_sep) * Real.exp (-c_sv * (m : ℝ) ^ (1 / (k : ℝ))) := by ring
        _ ≤ C_sv * Real.exp (-c_sv * (m : ℝ) ^ (1 / (k : ℝ))) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            have h1 : (W_sum * C_sep + 1) * Real.exp c_sep ≤ max (W_sum * M_K + 1) ((W_sum * C_sep + 1) * Real.exp c_sep) :=
              le_max_right _ _
            have h2 : (1 : ℝ) ≤ Real.exp (2 * c_sv) := Real.one_le_exp (by positivity)
            dsimp only [C_sv]; nlinarith [h1, h2]
  -- Step B: Pointwise singular-value convergence singularValue ((η * d_R)⁻¹ • T η) m → singularValue B₀ m
  have hsv_pt : ∀ m : ℕ, Tendsto (fun η => singularValue ((η * d_R)⁻¹ • T η) m) (𝓝[>] 0) (𝓝 (singularValue B₀ m)) := by
    intro m
    rw [Metric.tendsto_nhds]
    intro ε hε
    set ε₁ : ℝ := ε / (W_sum + 1)
    have hε₁_pos : 0 < ε₁ := by positivity
    -- By continuity of K at each (x i, y j), pick δ > 0 so |K(z, z') - K(x i, y j)| < ε₁ for z ∈ B(x i, δ), z' ∈ B(y j, δ)
    have hδ_each : ∀ p : Fin n × Fin n, ∃ δ > 0,
        ∀ z z' : Euc k, ‖z - x p.1‖ < δ → ‖z' - y p.2‖ < δ → |K z z' - K (x p.1) (y p.2)| < ε₁ := by
      intro p
      have hcont_at : ContinuousAt (fun p : Euc k × Euc k => K p.1 p.2) (x p.1, y p.2) := hK_cont.continuousAt
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.continuousAt_iff.mp hcont_at ε₁ hε₁_pos
      refine ⟨δ, hδ_pos, fun z z' hz hz' => ?_⟩
      have hdist : dist (z, z') (x p.1, y p.2) < δ := by
        rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]; exact max_lt hz hz'
      simpa [Real.dist_eq] using hδ_sub hdist
    choose δp hδp_pos hδp_sub using hδ_each
    by_cases hn0 : n = 0
    · filter_upwards [hgood_ev] with η ⟨hη, hrₗ_g, hr₀_g, hTη⟩
      obtain ⟨B, hB_sv, hB_ip⟩ := hgood_op η hη hrₗ_g hr₀_g hTη
      have hB_eq : B = B₀ := by
        ext1 f; apply ext_inner_left ℝ; intro g
        rw [hB_ip f g, hB₀_ip f g]; subst hn0; simp
      rw [← hB_sv m, hB_eq, dist_self]; exact hε
    · have hne_p : (Finset.univ : Finset (Fin n × Fin n)).Nonempty := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), Finset.mem_univ _⟩
      set δ_unif : ℝ := Finset.univ.inf' hne_p δp
      have hδ_pos : 0 < δ_unif := (Finset.lt_inf'_iff hne_p).mpr fun p _ => hδp_pos p
      have hrₗ_sm : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ i : Fin n, rₗ η i < δ_unif :=
        eventually_all.mpr fun i => (hrₗ_tend i).eventually (Iio_mem_nhds hδ_pos)
      have hr₀_sm : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ j : Fin n, r₀ η j < δ_unif :=
        eventually_all.mpr fun j => (hr₀_tend j).eventually (Iio_mem_nhds hδ_pos)
      filter_upwards [hgood_ev, hrₗ_sm, hr₀_sm] with η ⟨hη, hrₗ_g, hr₀_g, hTη⟩ hl_d h0_d
      obtain ⟨B, hB_sv, hB_ip⟩ := hgood_op η hη hrₗ_g hr₀_g hTη
      have hB₀_ker : ∀ f g : V, ⟪g, B₀ f⟫ = ∑ i : Fin n, ∑ j : Fin n,
          (unitBallVol k)⁻¹ * d_R⁻¹ * wₗ i * w₀ j *
            ∫ z in B₁, (g i : Euc k → ℝ) z * ∫ z' in B₁, K (x i) (y j) * (f j : Euc k → ℝ) z' := by
        intro f g
        rw [hB₀_ip f g]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [real_inner_comm (eV i) g, heV_inner i g, heV_inner j f]
        have hpull : ∫ z in B₁, (g i : Euc k → ℝ) z * ∫ z' in B₁, K (x i) (y j) * (f j : Euc k → ℝ) z' =
            K (x i) (y j) * (∫ z in B₁, (g i : Euc k → ℝ) z) * (∫ z' in B₁, (f j : Euc k → ℝ) z') := by
          rw [integral_const_mul, integral_mul_const]; ring
        rw [hpull]
        have hsq : (Real.sqrt (unitBallVol k))⁻¹ * (Real.sqrt (unitBallVol k))⁻¹ = (unitBallVol k)⁻¹ := by
          rw [← mul_inv, Real.mul_self_sqrt hω_pos.le]
        dsimp only [A, Matrix.of_apply]
        calc d_R⁻¹ * wₗ i * w₀ j * K (x i) (y j) *
              ((Real.sqrt (unitBallVol k))⁻¹ * ∫ z in B₁, (g i : Euc k → ℝ) z) *
              ((Real.sqrt (unitBallVol k))⁻¹ * ∫ z' in B₁, (f j : Euc k → ℝ) z')
            = ((Real.sqrt (unitBallVol k))⁻¹ * (Real.sqrt (unitBallVol k))⁻¹) * d_R⁻¹ * wₗ i * w₀ j *
              (K (x i) (y j) * (∫ z in B₁, (g i : Euc k → ℝ) z) * (∫ z' in B₁, (f j : Euc k → ℝ) z')) := by ring
          _ = _ := by rw [hsq]
      have hnorm_diff : ‖B - B₀‖ ≤ W_sum * ε₁ := by
        refine hop_bound_of_kernel_diff (B - B₀)
          (fun i j z z' => K (x i + rₗ η i • z) (y j + r₀ η j • z') - K (x i) (y j))
          ε₁ hε₁_pos.le
          (fun i j => (hK_cont.comp (((hcont_aff (x i) (rₗ η i)).comp continuous_fst).prodMk
            ((hcont_aff (y j) (r₀ η j)).comp continuous_snd))).sub continuous_const)
          (fun i j z hz z' hz' => by
            have h1 : ‖(x i + rₗ η i • z) - x i‖ < δp (i, j) := by
              rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hrₗ_g i).1.le]
              have hz1 : ‖z‖ < 1 := by simpa [B₁, Metric.mem_ball, dist_zero_right] using hz
              have hlt : rₗ η i * ‖z‖ < rₗ η i := by nlinarith [(hrₗ_g i).1]
              exact hlt.trans ((hl_d i).trans_le (Finset.inf'_le δp (Finset.mem_univ (i, j))))
            have h2 : ‖(y j + r₀ η j • z') - y j‖ < δp (i, j) := by
              rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hr₀_g j).1.le]
              have hz1 : ‖z'‖ < 1 := by simpa [B₁, Metric.mem_ball, dist_zero_right] using hz'
              have hlt : r₀ η j * ‖z'‖ < r₀ η j := by nlinarith [(hr₀_g j).1]
              exact hlt.trans ((h0_d j).trans_le (Finset.inf'_le δp (Finset.mem_univ (i, j))))
            exact (hδp_sub (i, j) _ _ h1 h2).le)
          (fun f g => by
            change ⟪g, B f - B₀ f⟫ = _
            rw [inner_sub_right, hB_ip f g, hB₀_ker f g, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← mul_sub]; congr 1
            have hiK : IntegrableOn (fun z => (g i : Euc k → ℝ) z *
                ∫ z' in B₁, K (x i + rₗ η i • z) (y j + r₀ η j • z') * (f j : Euc k → ℝ) z') B₁ := by
              have hinner_m : AEStronglyMeasurable (fun z => ∫ z' in B₁, K (x i + rₗ η i • z) (y j + r₀ η j • z') * (f j : Euc k → ℝ) z')
                  (volume.restrict B₁) :=
                aestronglyMeasurable_kernel_integral
                  (K := fun z z' => K (x i + rₗ η i • z) (y j + r₀ η j • z'))
                  (hK_cont.comp (((hcont_aff (x i) (rₗ η i)).comp continuous_fst).prodMk
                    ((hcont_aff (y j) (r₀ η j)).comp continuous_snd)))
                  (f j : L2Plane k)
              have hfj_l1 : ∫ z' in B₁, |(f j : Euc k → ℝ) z'| ≤ Real.sqrt (unitBallVol k) * ‖f j‖ := by
                have hl1 := (integral_abs_le_sqrt_area_mul_norm hB₁_fin hB₁_meas (f j)).2
                have heq : ∫ z' in B₁, |(f j : Euc k → ℝ) z'| = ∫ z' : Euc k, |(f j : Euc k → ℝ) z'| := by
                  rw [← integral_indicator hB₁_meas]; refine integral_congr_ae ?_
                  filter_upwards [(f j).2] with z' hz'
                  by_cases hm : z' ∈ B₁
                  · exact Set.indicator_of_mem hm _
                  · rw [Set.indicator_of_notMem hm, hz' hm, abs_zero]
                rwa [heq]
              refine (((integrableOn_of_memLp_two hB₁_fin (g i : L2Plane k)).norm).const_mul
                (M_K * Real.sqrt (unitBallVol k) * ‖f j‖)).mono'
                ((Lp.aestronglyMeasurable (g i : L2Plane k)).restrict.mul hinner_m) ?_
              refine (ae_restrict_mem hB₁_meas).mono fun z hz => ?_
              rw [Real.norm_eq_abs, abs_mul]
              refine (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)).trans_eq (mul_comm _ _)
              calc |∫ z' in B₁, K (x i + rₗ η i • z) (y j + r₀ η j • z') * (f j : Euc k → ℝ) z'|
                  ≤ ∫ z' in B₁, ‖K (x i + rₗ η i • z) (y j + r₀ η j • z') * (f j : Euc k → ℝ) z'‖ := by
                    rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
                _ ≤ ∫ z' in B₁, M_K * |(f j : Euc k → ℝ) z'| := by
                    refine setIntegral_mono_on ?_
                      (((integrableOn_of_memLp_two hB₁_fin (f j : L2Plane k)).norm).const_mul M_K)
                      hB₁_meas fun z' hz' => ?_
                    · refine (((integrableOn_of_memLp_two hB₁_fin (f j : L2Plane k)).norm).const_mul M_K).mono'
                        (((hK_cont.comp (continuous_const.prodMk (hcont_aff (y j) (r₀ η j)))).aestronglyMeasurable).mul
                          (Lp.aestronglyMeasurable (f j : L2Plane k)).restrict).norm ?_
                      refine (ae_restrict_mem hB₁_meas).mono fun z' hz' => ?_
                      rw [norm_norm, Real.norm_eq_abs, abs_mul]
                      have hz_in : x i + rₗ η i • z ∈ U := hBxU i (Metric.ball_subset_ball (hrₗ_g i).2.le (by rw [← image_ball_unit (x i) (hrₗ_g i).1]; exact ⟨z, hz, rfl⟩))
                      have hz'_in : y j + r₀ η j • z' ∈ U := hByU j (Metric.ball_subset_ball (hr₀_g j).2.le (by rw [← image_ball_unit (y j) (hr₀_g j).1]; exact ⟨z', hz', rfl⟩))
                      exact mul_le_mul_of_nonneg_right (hK_bd _ hz_in _ hz'_in) (abs_nonneg _)
                    · rw [Real.norm_eq_abs, abs_mul]
                      have hz_in : x i + rₗ η i • z ∈ U := hBxU i (Metric.ball_subset_ball (hrₗ_g i).2.le (by rw [← image_ball_unit (x i) (hrₗ_g i).1]; exact ⟨z, hz, rfl⟩))
                      have hz'_in : y j + r₀ η j • z' ∈ U := hByU j (Metric.ball_subset_ball (hr₀_g j).2.le (by rw [← image_ball_unit (y j) (hr₀_g j).1]; exact ⟨z', hz', rfl⟩))
                      exact mul_le_mul_of_nonneg_right (hK_bd _ hz_in _ hz'_in) (abs_nonneg _)
                _ = M_K * ∫ z' in B₁, |(f j : Euc k → ℝ) z'| := integral_const_mul _ _
                _ ≤ M_K * (Real.sqrt (unitBallVol k) * ‖f j‖) := mul_le_mul_of_nonneg_left hfj_l1 hMK_nn
                _ = _ := by ring
            have hi0 : IntegrableOn (fun z => (g i : Euc k → ℝ) z *
                ∫ z' in B₁, K (x i) (y j) * (f j : Euc k → ℝ) z') B₁ :=
              (integrableOn_of_memLp_two hB₁_fin (g i : L2Plane k)).mul_const _
            rw [← integral_sub hiK hi0]
            refine setIntegral_congr_fun hB₁_meas fun z hz => ?_
            rw [← mul_sub]; congr 1
            have hi1 : IntegrableOn (fun z' => K (x i + rₗ η i • z) (y j + r₀ η j • z') * (f j : Euc k → ℝ) z') B₁ := by
              refine (((integrableOn_of_memLp_two hB₁_fin (f j : L2Plane k)).norm).const_mul M_K).mono'
                (((hK_cont.comp (continuous_const.prodMk (hcont_aff (y j) (r₀ η j)))).aestronglyMeasurable).mul
                  (Lp.aestronglyMeasurable (f j : L2Plane k)).restrict) ?_
              refine (ae_restrict_mem hB₁_meas).mono fun z' hz' => ?_
              rw [Real.norm_eq_abs, abs_mul]
              have hz_in : x i + rₗ η i • z ∈ U := hBxU i (Metric.ball_subset_ball (hrₗ_g i).2.le (by rw [← image_ball_unit (x i) (hrₗ_g i).1]; exact ⟨z, hz, rfl⟩))
              have hz'_in : y j + r₀ η j • z' ∈ U := hByU j (Metric.ball_subset_ball (hr₀_g j).2.le (by rw [← image_ball_unit (y j) (hr₀_g j).1]; exact ⟨z', hz', rfl⟩))
              exact mul_le_mul_of_nonneg_right (hK_bd _ hz_in _ hz'_in) (abs_nonneg _)
            have hi2 : IntegrableOn (fun z' => K (x i) (y j) * (f j : Euc k → ℝ) z') B₁ :=
              (integrableOn_of_memLp_two hB₁_fin (f j : L2Plane k)).const_mul _
            rw [← integral_sub hi1 hi2]
            refine setIntegral_congr_fun hB₁_meas fun z' _ => by ring)
      rw [Real.dist_eq, ← hB_sv m]
      calc |singularValue B m - singularValue B₀ m| ≤ ‖B - B₀‖ := abs_singularValue_sub_le B B₀ m
        _ ≤ W_sum * ε₁ := hnorm_diff
        _ < ε := by
            dsimp only [ε₁]
            rw [mul_div_assoc', div_lt_iff₀ (by linarith : 0 < W_sum + 1)]
            nlinarith [hε]
  -- Step C: Dominated convergence on the tsum for schattenSum!
  let bound : ℕ → ℝ := fun m => (C_sv * Real.exp (-c_sv * (m : ℝ) ^ (1 / (k : ℝ)))) ^ q
  have hbound_sum : Summable bound := by
    set β : ℝ := c_sv * q
    have hβ_pos : 0 < β := mul_pos hcsv_pos hq
    have hpow2 : Summable (fun m : ℕ => ((m : ℝ) ^ 2)⁻¹) := by
      simpa using Real.summable_nat_pow_inv.mpr (by norm_num : (1 : ℕ) < 2)
    have hconst_sum : Summable (fun m : ℕ =>
        if m = 0 then C_sv ^ q else (C_sv ^ q * ((2 * k).factorial : ℝ) / β ^ (2 * k)) * ((m : ℝ) ^ 2)⁻¹) := by
      have h1 : Summable (fun m : ℕ => (C_sv ^ q * ((2 * k).factorial : ℝ) / β ^ (2 * k)) * ((m : ℝ) ^ 2)⁻¹) :=
        hpow2.mul_left _
      have h2 : Summable (fun m : ℕ => if m = 0 then C_sv ^ q - (C_sv ^ q * ((2 * k).factorial : ℝ) / β ^ (2 * k)) * ((0 : ℝ) ^ 2)⁻¹ else 0) :=
        summable_of_ne_finset_zero (s := {0}) fun m hm => by simp [Finset.mem_singleton.not.mp hm]
      refine (h1.add h2).congr fun m => ?_
      by_cases hm : m = 0 <;> simp [hm]
    refine Summable.of_nonneg_of_le (fun m => Real.rpow_nonneg (by positivity) q) (fun m => ?_) hconst_sum
    dsimp only [bound]
    rw [Real.mul_rpow hCsv_pos.le (Real.exp_pos _).le, ← Real.exp_mul]
    by_cases hm : m = 0
    · subst hm; simp [Real.zero_rpow (inv_ne_zero hk_pos.ne')]
    · simp only [hm, ↓reduceIte]
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
      set t : ℝ := β * (m : ℝ) ^ (1 / (k : ℝ))
      have ht_pos : 0 < t := mul_pos hβ_pos (Real.rpow_pos_of_pos hm_pos _)
      have hfac := Real.pow_div_factorial_le_exp t ht_pos.le (2 * k)
      have hexp_le : Real.exp (-t) ≤ ((2 * k).factorial : ℝ) / t ^ (2 * k) := by
        rw [Real.exp_neg, le_div_iff₀ (pow_pos ht_pos _), inv_mul_le_iff₀ (Real.exp_pos t)]
        have h1 := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos (2 * k)))).mp hfac
        linarith
      have ht_pow : t ^ (2 * k) = β ^ (2 * k) * (m : ℝ) ^ 2 := by
        dsimp only [t]; rw [mul_pow]
        congr 1
        rw [← Real.rpow_natCast _ (2 * k), ← Real.rpow_mul hm_pos.le]
        have : 1 / (k : ℝ) * ((2 * k : ℕ) : ℝ) = (2 : ℝ) := by push_cast; field_simp [hk_pos.ne']
        rw [this, Real.rpow_two]
      have hexp_eq : -c_sv * (m : ℝ) ^ (1 / (k : ℝ)) * q = -t := by dsimp [t, β]; ring
      rw [hexp_eq]
      calc C_sv ^ q * Real.exp (-t)
          ≤ C_sv ^ q * (((2 * k).factorial : ℝ) / t ^ (2 * k)) :=
            mul_le_mul_of_nonneg_left hexp_le (Real.rpow_nonneg hCsv_pos.le q)
        _ = (C_sv ^ q * ((2 * k).factorial : ℝ) / β ^ (2 * k)) * ((m : ℝ) ^ 2)⁻¹ := by
            rw [ht_pow]; field_simp [pow_ne_zero (2 * k) hβ_pos.ne', hm_pos.ne']
  rw [← hB₀_schatten q]
  unfold schattenSum
  refine tendsto_tsum_of_dominated_convergence hbound_sum
    (fun m => ((Real.continuous_rpow_const hq.le).tendsto _).comp (hsv_pt m)) ?_
  filter_upwards [hgood_ev] with η ⟨hη, hrₗ_g, hr₀_g, hTη⟩ m
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (singularValue_nonneg _ m) q)]
  exact Real.rpow_le_rpow (singularValue_nonneg _ m) (hsv_tail η hη hrₗ_g hr₀_g hTη m) hq.le

/-- **Theorem 7.1 at unit slab height `l = 1`**: for `k ≥ 2`, `E < π²`, `q > 0` not an even integer,
there exist boxes `Q_- ⊂ Q_+` differing only in face `a_0` and nonempty finite unions of open balls
`S_0, S_1 ⊆ Q_-` such that `max (𝒮_q(T_+)) (𝒮_q(U)) < 𝒮_q(T_-)`. -/
private theorem theorem_7_1_wall_unit {k : ℕ} (hk : 2 ≤ k) {E q : ℝ}
    (hE : E < Real.pi ^ 2) (hq : 0 < q) (hne : ∀ m : ℕ, 1 ≤ m → q ≠ 2 * (m : ℝ)) :
    ∃ (aMinus aPlus b : Fin k → ℝ) (m₀ mₗ : ℕ)
      (c₀ : Fin m₀ → Euc k) (r₀ : Fin m₀ → ℝ)
      (cₗ : Fin mₗ → Euc k) (rₗ : Fin mₗ → ℝ),
      1 ≤ m₀ ∧ 1 ≤ mₗ ∧
      (∀ i, 0 < r₀ i) ∧ (∀ j, 0 < rₗ j) ∧
      aPlus ⟨0, by omega⟩ < aMinus ⟨0, by omega⟩ ∧
      (∀ i : Fin k, i.1 ≠ 0 → aMinus i = aPlus i) ∧
      (∀ i : Fin k, aMinus i < b i) ∧
      let S₀ : Set (Euc k) := ⋃ i : Fin m₀, Metric.ball (c₀ i) (r₀ i)
      let Sₗ : Set (Euc k) := ⋃ j : Fin mₗ, Metric.ball (cₗ j) (rₗ j)
      S₀ ⊆ openBox aMinus b ∧ Sₗ ⊆ openBox aMinus b ∧
      let OMinus := screenSlab 1 (openBox aMinus b) S₀ Sₗ []
      let OPlus := screenSlab 1 (openBox aPlus b) S₀ Sₗ []
      max (schattenSum (transmissionOp k E 1 OPlus) q)
          (schattenSum (fullSlabRestrictionOp k E 1 OMinus) q) <
        schattenSum (transmissionOp k E 1 OMinus) q := by
  have hk1 : 1 ≤ k := by omega
  have hE1 : E < Real.pi ^ 2 / (1 : ℝ) ^ 2 := by simpa using hE
  obtain ⟨n, aMinus, aPlus, b, x, y, wₗ, w₀, d_R, hn2, hdR, hwₗ, hw₀,
    ha0_lt, ha_eq, hab_m, hx_in, hy_in, hx_inj, hy_inj, hmat_strict⟩ :=
    exists_large_R_strict_matrix hk hE hq hne
  have hab_p : ∀ r : Fin k, aPlus r < b r := fun r => by
    by_cases h0 : r.1 = 0
    · have hr : r = ⟨0, by omega⟩ := Fin.ext h0; rw [hr]; linarith [hab_m ⟨0, by omega⟩]
    · rw [← ha_eq r h0]; exact hab_m r
  have hbox_sub : openBox aMinus b ⊆ openBox aPlus b := fun z hz r => by
    have h := hz r
    by_cases h0 : r.1 = 0
    · have hr : r = ⟨0, by omega⟩ := Fin.ext h0; rw [hr] at h ⊢; exact ⟨ha0_lt.trans h.1, h.2⟩
    · rw [← ha_eq r h0]; exact h
  let rₗ (η : ℝ) (i : Fin n) : ℝ := (η * (wₗ i) ^ 2 / unitBallVol k) ^ (1 / (k : ℝ))
  let r₀ (η : ℝ) (j : Fin n) : ℝ := (η * (w₀ j) ^ 2 / unitBallVol k) ^ (1 / (k : ℝ))
  let Sₗ (η : ℝ) : Set (Euc k) := ⋃ i : Fin n, Metric.ball (x i) (rₗ η i)
  let S₀ (η : ℝ) : Set (Euc k) := ⋃ j : Fin n, Metric.ball (y j) (r₀ η j)
  -- Eventually S₀ η, Sₗ η ⊆ openBox aMinus b and all radii > 0
  have hω_pos : 0 < unitBallVol k := unitBallVol_pos k
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hrₗ_tend : ∀ i, Tendsto (fun η => rₗ η i) (𝓝[>] 0) (𝓝 0) := fun i => by
    have harg : Tendsto (fun η : ℝ => η * (wₗ i) ^ 2 / unitBallVol k) (𝓝[>] 0) (𝓝 0) := by
      simpa using (((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds).mul_const ((wₗ i) ^ 2)).div_const (unitBallVol k)
    have hpow := (Real.continuous_rpow_const (by positivity : 0 ≤ 1 / (k : ℝ))).tendsto 0 |>.comp harg
    simpa [rₗ, Function.comp_def, one_div, Real.zero_rpow (inv_ne_zero hk_pos.ne')] using hpow
  have hr₀_tend : ∀ j, Tendsto (fun η => r₀ η j) (𝓝[>] 0) (𝓝 0) := fun j => by
    have harg : Tendsto (fun η : ℝ => η * (w₀ j) ^ 2 / unitBallVol k) (𝓝[>] 0) (𝓝 0) := by
      simpa using (((tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds).mul_const ((w₀ j) ^ 2)).div_const (unitBallVol k)
    have hpow := (Real.continuous_rpow_const (by positivity : 0 ≤ 1 / (k : ℝ))).tendsto 0 |>.comp harg
    simpa [r₀, Function.comp_def, one_div, Real.zero_rpow (inv_ne_zero hk_pos.ne')] using hpow
  have hsub_ev : ∀ᶠ η : ℝ in 𝓝[>] 0,
      0 < η ∧ (∀ i, 0 < rₗ η i) ∧ (∀ j, 0 < r₀ η j) ∧
      S₀ η ⊆ openBox aMinus b ∧ Sₗ η ⊆ openBox aMinus b := by
    have hxU : ∀ i, ∃ δ > 0, Metric.ball (x i) δ ⊆ openBox aMinus b :=
      fun i => Metric.isOpen_iff.mp (isOpen_openBox aMinus b) (x i) (hx_in i)
    have hyU : ∀ j, ∃ δ > 0, Metric.ball (y j) δ ⊆ openBox aMinus b :=
      fun j => Metric.isOpen_iff.mp (isOpen_openBox aMinus b) (y j) (hy_in j)
    choose δx hδx_pos hδx_sub using hxU
    choose δy hδy_pos hδy_sub using hyU
    have hl_ev : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ i, rₗ η i < δx i :=
      eventually_all.mpr fun i => (hrₗ_tend i).eventually (Iio_mem_nhds (hδx_pos i))
    have h0_ev : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ j, r₀ η j < δy j :=
      eventually_all.mpr fun j => (hr₀_tend j).eventually (Iio_mem_nhds (hδy_pos j))
    filter_upwards [self_mem_nhdsWithin, hl_ev, h0_ev] with η (hη : 0 < η) hl h0
    refine ⟨hη,
      fun i => Real.rpow_pos_of_pos (div_pos (mul_pos hη (sq_pos_of_pos (hwₗ i))) hω_pos) _,
      fun j => Real.rpow_pos_of_pos (div_pos (mul_pos hη (sq_pos_of_pos (hw₀ j))) hω_pos) _,
      Set.iUnion_subset fun j => (Metric.ball_subset_ball (h0 j).le).trans (hδy_sub j),
      Set.iUnion_subset fun i => (Metric.ball_subset_ball (hl i).le).trans (hδx_sub i)⟩
  -- Define the three families of operators on L2Section k (S₀ η) →L[ℝ] L2Section k (Sₗ η)
  let OMinus (η : ℝ) := screenSlab 1 (openBox aMinus b) (S₀ η) (Sₗ η) []
  let OPlus (η : ℝ) := screenSlab 1 (openBox aPlus b) (S₀ η) (Sₗ η) []
  -- Helper to cast between L2Section k (sectionAt O 0) and L2Section k (S₀ η) when they are equal
  let castSec {S₁ S₂ : Set (Euc k)} (h : S₁ = S₂) : L2Section k S₁ ≃ₗᵢ[ℝ] L2Section k S₂ :=
    { toFun := fun f => ⟨f.1, h ▸ f.2⟩
      invFun := fun g => ⟨g.1, h.symm ▸ g.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      norm_map' := fun _ => rfl }
  let T_minus (η : ℝ) : L2Section k (S₀ η) →L[ℝ] L2Section k (Sₗ η) :=
    if h : S₀ η ⊆ openBox aMinus b ∧ Sₗ η ⊆ openBox aMinus b then
      (castSec (sectionAt_screenSlab_top one_pos h.1 h.2)).toLinearIsometry.toContinuousLinearMap.comp
        ((transmissionOp k E 1 (OMinus η)).comp
          (castSec (sectionAt_screenSlab_zero one_pos h.1 h.2).symm).toLinearIsometry.toContinuousLinearMap)
    else 0
  let T_plus (η : ℝ) : L2Section k (S₀ η) →L[ℝ] L2Section k (Sₗ η) :=
    if h : S₀ η ⊆ openBox aMinus b ∧ Sₗ η ⊆ openBox aMinus b then
      (castSec (sectionAt_screenSlab_top one_pos (h.1.trans hbox_sub) (h.2.trans hbox_sub))).toLinearIsometry.toContinuousLinearMap.comp
        ((transmissionOp k E 1 (OPlus η)).comp
          (castSec (sectionAt_screenSlab_zero one_pos (h.1.trans hbox_sub) (h.2.trans hbox_sub)).symm).toLinearIsometry.toContinuousLinearMap)
    else 0
  let U_op (η : ℝ) : L2Section k (S₀ η) →L[ℝ] L2Section k (Sₗ η) :=
    if h : S₀ η ⊆ openBox aMinus b ∧ Sₗ η ⊆ openBox aMinus b then
      (castSec (sectionAt_screenSlab_top one_pos h.1 h.2)).toLinearIsometry.toContinuousLinearMap.comp
        ((fullSlabRestrictionOp k E 1 (OMinus η)).comp
          (castSec (sectionAt_screenSlab_zero one_pos h.1 h.2).symm).toLinearIsometry.toContinuousLinearMap)
    else 0
  -- Boundedness of openBox aMinus b for freeKernel_hasExpSeparableApprox and kernel bounds
  have hK_cpt : IsCompact (WithLp.toLp 2 '' Set.univ.pi (fun r : Fin k => Set.Icc (aMinus r) (b r))) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).image (PiLp.continuous_toLp 2 (fun _ : Fin k => ℝ))
  have hbox_subK : openBox aMinus b ⊆ WithLp.toLp 2 '' Set.univ.pi (fun r : Fin k => Set.Icc (aMinus r) (b r)) :=
    fun z hz => ⟨WithLp.ofLp z, fun r _ => ⟨(hz r).1.le, (hz r).2.le⟩, rfl⟩
  obtain ⟨R_box, hRbox⟩ := hK_cpt.isBounded.subset_closedBall (0 : Euc k)
  set A_box : ℝ := max (2 * R_box) 1
  have hU_diam : ∀ z ∈ openBox aMinus b, ∀ z' ∈ openBox aMinus b, ‖z - z'‖ ≤ A_box := fun z hz z' hz' => by
    have h1 : ‖z‖ ≤ R_box := by simpa [Metric.mem_closedBall, dist_zero_right] using hRbox (hbox_subK hz)
    have h2 : ‖z'‖ ≤ R_box := by simpa [Metric.mem_closedBall, dist_zero_right] using hRbox (hbox_subK hz')
    exact (norm_sub_le z z').trans ((add_le_add h1 h2).trans (by dsimp [A_box]; linarith [le_max_left (2 * R_box) 1]))
  obtain ⟨M_m, hMm⟩ := (hK_cpt.prod hK_cpt).exists_bound_of_continuousOn (continuous_rectBoxKernel one_pos hE1 hab_m).continuousOn
  obtain ⟨M_p, hMp⟩ := (hK_cpt.prod hK_cpt).exists_bound_of_continuousOn (continuous_rectBoxKernel one_pos hE1 hab_p).continuousOn
  -- Apply tendsto_schattenSum_ballRescale to all three operators!
  have hlim_minus := tendsto_schattenSum_ballRescale hk1 hq (isOpen_openBox aMinus b)
    x y hx_in hy_in hx_inj hy_inj wₗ w₀ hwₗ hw₀ hdR
    (K := rectBoxKernel E 1 aMinus b)
    (continuous_rectBoxKernel one_pos hE1 hab_m) (le_max_right M_m 0)
    (fun z hz z' hz' => (by simpa [Real.norm_eq_abs] using hMm (z, z') ⟨hbox_subK hz, hbox_subK hz'⟩ :
      |rectBoxKernel E 1 aMinus b z z'| ≤ M_m).trans (le_max_left _ _))
    (rectBoxKernel_hasExpSeparableApprox hk1 one_pos hE1 hab_m (openBox aMinus b))
    rₗ r₀ (fun _ _ _ => rfl) (fun _ _ _ => rfl) T_minus
    (by
      filter_upwards [hsub_ev] with η ⟨_, _, _, hS₀m, hSₗm⟩ f g
      dsimp only [T_minus]; rw [dif_pos ⟨hS₀m, hSₗm⟩]
      have h0eq := sectionAt_screenSlab_zero one_pos hS₀m hSₗm
      have hleq := sectionAt_screenSlab_top one_pos hS₀m hSₗm
      let f' : TestFnPlane k (sectionAt (OMinus η) 0) :=
        ⟨f.toFun, f.contDiff, f.hasCompactSupport, by rw [h0eq]; exact f.tsupport_subset⟩
      let g' : TestFnPlane k (sectionAt (OMinus η) 1) :=
        ⟨g.toFun, g.contDiff, g.hasCompactSupport, by rw [hleq]; exact g.tsupport_subset⟩
      have hcast_f : (castSec h0eq.symm) (toL2Section f) = toL2Section f' := rfl
      have hcast_g : ⟪toL2Section g, (castSec hleq) (transmissionOp k E 1 (OMinus η) (toL2Section f'))⟫ =
          ⟪toL2Section g', transmissionOp k E 1 (OMinus η) (toL2Section f')⟫ := rfl
      change ⟪toL2Section g, (castSec hleq) (transmissionOp k E 1 (OMinus η) ((castSec h0eq.symm) (toL2Section f)))⟫ = _
      rw [hcast_f, hcast_g]
      exact transmissionOp_screenSlab_inner_eq hk1 one_pos hE1 hab_m
        (isOpen_iUnion fun _ => Metric.isOpen_ball) (isOpen_iUnion fun _ => Metric.isOpen_ball)
        hS₀m hSₗm f' g')
  have hlim_plus := tendsto_schattenSum_ballRescale hk1 hq (isOpen_openBox aMinus b)
    x y hx_in hy_in hx_inj hy_inj wₗ w₀ hwₗ hw₀ hdR
    (K := rectBoxKernel E 1 aPlus b)
    (continuous_rectBoxKernel one_pos hE1 hab_p) (le_max_right M_p 0)
    (fun z hz z' hz' => (by simpa [Real.norm_eq_abs] using hMp (z, z') ⟨hbox_subK hz, hbox_subK hz'⟩ :
      |rectBoxKernel E 1 aPlus b z z'| ≤ M_p).trans (le_max_left _ _))
    (rectBoxKernel_hasExpSeparableApprox hk1 one_pos hE1 hab_p (openBox aMinus b))
    rₗ r₀ (fun _ _ _ => rfl) (fun _ _ _ => rfl) T_plus
    (by
      filter_upwards [hsub_ev] with η ⟨_, _, _, hS₀m, hSₗm⟩ f g
      dsimp only [T_plus]; rw [dif_pos ⟨hS₀m, hSₗm⟩]
      have h0eq := sectionAt_screenSlab_zero one_pos (hS₀m.trans hbox_sub) (hSₗm.trans hbox_sub)
      have hleq := sectionAt_screenSlab_top one_pos (hS₀m.trans hbox_sub) (hSₗm.trans hbox_sub)
      let f' : TestFnPlane k (sectionAt (OPlus η) 0) :=
        ⟨f.toFun, f.contDiff, f.hasCompactSupport, by rw [h0eq]; exact f.tsupport_subset⟩
      let g' : TestFnPlane k (sectionAt (OPlus η) 1) :=
        ⟨g.toFun, g.contDiff, g.hasCompactSupport, by rw [hleq]; exact g.tsupport_subset⟩
      have hcast_f : (castSec h0eq.symm) (toL2Section f) = toL2Section f' := rfl
      have hcast_g : ⟪toL2Section g, (castSec hleq) (transmissionOp k E 1 (OPlus η) (toL2Section f'))⟫ =
          ⟪toL2Section g', transmissionOp k E 1 (OPlus η) (toL2Section f')⟫ := rfl
      change ⟪toL2Section g, (castSec hleq) (transmissionOp k E 1 (OPlus η) ((castSec h0eq.symm) (toL2Section f)))⟫ = _
      rw [hcast_f, hcast_g]
      exact transmissionOp_screenSlab_inner_eq hk1 one_pos hE1 hab_p
        (isOpen_iUnion fun _ => Metric.isOpen_ball) (isOpen_iUnion fun _ => Metric.isOpen_ball)
        (hS₀m.trans hbox_sub) (hSₗm.trans hbox_sub) f' g')
  have hlim_free := tendsto_schattenSum_ballRescale hk1 hq (isOpen_openBox aMinus b)
    x y hx_in hy_in hx_inj hy_inj wₗ w₀ hwₗ hw₀ hdR
    (K := fun z z' => freeKernel k E 1 (z - z'))
    ((continuous_freeKernel one_pos hE1).comp (continuous_fst.sub continuous_snd))
    (freeKernel_zero_pos one_pos hE1).le
    (fun z _ z' _ => freeKernel_le_zero one_pos hE1 (z - z'))
    (freeKernel_hasExpSeparableApprox hk1 hE (le_max_right _ _) hU_diam)
    rₗ r₀ (fun _ _ _ => rfl) (fun _ _ _ => rfl) U_op
    (by
      filter_upwards [hsub_ev] with η ⟨_, _, _, hS₀m, hSₗm⟩ f g
      dsimp only [U_op]; rw [dif_pos ⟨hS₀m, hSₗm⟩]
      have h0eq := sectionAt_screenSlab_zero one_pos hS₀m hSₗm
      have hleq := sectionAt_screenSlab_top one_pos hS₀m hSₗm
      let f' : TestFnPlane k (sectionAt (OMinus η) 0) :=
        ⟨f.toFun, f.contDiff, f.hasCompactSupport, by rw [h0eq]; exact f.tsupport_subset⟩
      let g' : TestFnPlane k (sectionAt (OMinus η) 1) :=
        ⟨g.toFun, g.contDiff, g.hasCompactSupport, by rw [hleq]; exact g.tsupport_subset⟩
      change ⟪toL2Section g', fullSlabRestrictionOp k E 1 (OMinus η) (toL2Section f')⟫ = _
      simp only [fullSlabRestrictionOp, ContinuousLinearMap.comp_apply]
      rw [ContinuousLinearMap.adjoint_inner_right]
      exact fullSlabOp_spec hk1 one_pos hE1
        ⟨f.toFun, f.contDiff, f.hasCompactSupport, Set.subset_univ _⟩
        ⟨g.toFun, g.contDiff, g.hasCompactSupport, Set.subset_univ _⟩)
  -- Since the limiting strict inequality holds, it holds for some small η > 0!
  have hmax_lim := hlim_plus.max hlim_free
  have hev_lt : ∀ᶠ η in 𝓝[>] (0 : ℝ),
      max (schattenSum ((η * d_R)⁻¹ • T_plus η) q) (schattenSum ((η * d_R)⁻¹ • U_op η) q) <
        schattenSum ((η * d_R)⁻¹ • T_minus η) q :=
    Filter.Tendsto.eventually_lt hmax_lim hlim_minus hmat_strict
  obtain ⟨η, ⟨hη, hrₗ_pos, hr₀_pos, hS₀m, hSₗm⟩, hlt_η⟩ := (hsub_ev.and hev_lt).exists
  -- Cancel the positive scalar factor (η * d_R)^(-q) and the cast isometries!
  have hsc_m : schattenSum ((η * d_R)⁻¹ • T_minus η) q =
      ((η * d_R)⁻¹) ^ q * schattenSum (transmissionOp k E 1 (OMinus η)) q := by
    rw [schattenSum_smul_pos (inv_pos.mpr (mul_pos hη hdR))]
    congr 1; unfold schattenSum
    refine tsum_congr fun m => by
      dsimp only [T_minus]; rw [dif_pos ⟨hS₀m, hSₗm⟩]
      rw [singularValue_comp_linearIsometryEquiv]
  have hsc_p : schattenSum ((η * d_R)⁻¹ • T_plus η) q =
      ((η * d_R)⁻¹) ^ q * schattenSum (transmissionOp k E 1 (OPlus η)) q := by
    rw [schattenSum_smul_pos (inv_pos.mpr (mul_pos hη hdR))]
    congr 1; unfold schattenSum
    refine tsum_congr fun m => by
      dsimp only [T_plus]; rw [dif_pos ⟨hS₀m, hSₗm⟩]
      rw [singularValue_comp_linearIsometryEquiv]
  have hsc_u : schattenSum ((η * d_R)⁻¹ • U_op η) q =
      ((η * d_R)⁻¹) ^ q * schattenSum (fullSlabRestrictionOp k E 1 (OMinus η)) q := by
    rw [schattenSum_smul_pos (inv_pos.mpr (mul_pos hη hdR))]
    congr 1; unfold schattenSum
    refine tsum_congr fun m => by
      dsimp only [U_op]; rw [dif_pos ⟨hS₀m, hSₗm⟩]
      rw [singularValue_comp_linearIsometryEquiv]
  rw [hsc_m, hsc_p, hsc_u] at hlt_η
  have hfac_pos : 0 < ((η * d_R)⁻¹) ^ q := Real.rpow_pos_of_pos (inv_pos.mpr (mul_pos hη hdR)) q
  have hstrict_unit : max (schattenSum (transmissionOp k E 1 (OPlus η)) q)
      (schattenSum (fullSlabRestrictionOp k E 1 (OMinus η)) q) <
      schattenSum (transmissionOp k E 1 (OMinus η)) q := by
    rw [max_lt_iff] at hlt_η ⊢
    exact ⟨lt_of_mul_lt_mul_left hlt_η.1 hfac_pos.le, lt_of_mul_lt_mul_left hlt_η.2 hfac_pos.le⟩
  exact ⟨aMinus, aPlus, b, n, n, y, r₀ η, x, rₗ η,
    by omega, by omega, hr₀_pos, hrₗ_pos, ha0_lt, ha_eq, hab_m, hS₀m, hSₗm, hstrict_unit⟩

/-! ## Section 6: Dilation Scaling to General `l > 0` and Final `theorem_7_1_wall` -/

private lemma gFunc_dilation {E l r : ℝ} (hl : 0 < l) :
    gFunc E l (r / l) = l⁻¹ * gFunc (l ^ 2 * E) 1 r := by
  unfold gFunc
  have hl2 : 0 < l ^ 2 := sq_pos_of_pos hl
  have hlt_iff : (r / l) ^ 2 < E ↔ r ^ 2 < l ^ 2 * E := by
    rw [div_pow, div_lt_iff₀ hl2]; ring_nf
  have heq_iff : (r / l) ^ 2 = E ↔ r ^ 2 = l ^ 2 * E := by
    rw [div_pow, div_eq_iff hl2.ne']; ring_nf
  by_cases h1 : (r / l) ^ 2 < E
  · have h1' : r ^ 2 < l ^ 2 * E := hlt_iff.mp h1
    simp only [h1, h1', ↓reduceIte]
    have hsqrt : Real.sqrt (E - (r / l) ^ 2) = Real.sqrt (l ^ 2 * E - r ^ 2) / l := by
      have heq : E - (r / l) ^ 2 = (l ^ 2 * E - r ^ 2) / l ^ 2 := by field_simp [hl.ne']
      rw [heq, Real.sqrt_div (by linarith), Real.sqrt_sq hl.le]
    show Real.sqrt (E - (r / l) ^ 2) / Real.sin (l * Real.sqrt (E - (r / l) ^ 2)) =
      l⁻¹ * (Real.sqrt (l ^ 2 * E - r ^ 2) / Real.sin (1 * Real.sqrt (l ^ 2 * E - r ^ 2)))
    rw [hsqrt, mul_div_cancel₀ _ hl.ne', one_mul]; ring
  · have h1' : ¬ r ^ 2 < l ^ 2 * E := fun h => h1 (hlt_iff.mpr h)
    by_cases h2 : (r / l) ^ 2 = E
    · have h2' : r ^ 2 = l ^ 2 * E := heq_iff.mp h2
      simp only [h1, h1', h2, h2', lt_irrefl, ↓reduceIte, div_one, one_div, mul_one]
    · have h2' : ¬ r ^ 2 = l ^ 2 * E := fun h => h2 (heq_iff.mpr h)
      simp only [h1, h1', h2, h2', ↓reduceIte]
      have hsqrt : Real.sqrt ((r / l) ^ 2 - E) = Real.sqrt (r ^ 2 - l ^ 2 * E) / l := by
        have heq : (r / l) ^ 2 - E = (r ^ 2 - l ^ 2 * E) / l ^ 2 := by field_simp [hl.ne']
        have hge : l ^ 2 * E ≤ r ^ 2 := not_lt.mp h1'
        rw [heq, Real.sqrt_div (by linarith), Real.sqrt_sq hl.le]
      show Real.sqrt ((r / l) ^ 2 - E) / Real.sinh (l * Real.sqrt ((r / l) ^ 2 - E)) =
        l⁻¹ * (Real.sqrt (r ^ 2 - l ^ 2 * E) / Real.sinh (1 * Real.sqrt (r ^ 2 - l ^ 2 * E)))
      rw [hsqrt, mul_div_cancel₀ _ hl.ne', one_mul]; ring

private lemma freeKernel_dilation {k : ℕ} {E l : ℝ} (hl : 0 < l) (y : Euc k) :
    freeKernel k E l (l • y) = l ^ (-(k : ℝ) - 1) * freeKernel k (l ^ 2 * E) 1 y := by
  unfold freeKernel
  have hcov := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure (Euc k)))
    (fun ξ : Euc k => Real.cos ⟪l • y, ξ⟫ * gFunc E l ‖ξ‖) l⁻¹ (hR := inv_nonneg.mpr hl.le)
  have hfin : Module.finrank ℝ (Euc k) = k := by simp [Euc]
  rw [hfin, inv_pow, inv_inv, smul_eq_mul] at hcov
  have hl_k_ne : l ^ k ≠ 0 := pow_ne_zero k hl.ne'
  have hint_eq : ∫ ξ : Euc k, Real.cos ⟪l • y, ξ⟫ * gFunc E l ‖ξ‖ =
      (l ^ k)⁻¹ * ∫ η : Euc k, Real.cos ⟪l • y, l⁻¹ • η⟫ * gFunc E l ‖l⁻¹ • η‖ := by
    rw [hcov, inv_mul_cancel_left₀ hl_k_ne]
  rw [hint_eq]
  have hpt : (fun η : Euc k => Real.cos ⟪l • y, l⁻¹ • η⟫ * gFunc E l ‖l⁻¹ • η‖) =
      fun η => l⁻¹ * (Real.cos ⟪y, η⟫ * gFunc (l ^ 2 * E) 1 ‖η‖) := by
    ext η
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hl.ne', one_mul,
      norm_smul, Real.norm_of_nonneg (inv_pos.mpr hl).le, inv_mul_eq_div, gFunc_dilation hl]
    ring
  rw [hpt, integral_const_mul]
  have hpow : (l ^ k)⁻¹ * l⁻¹ = l ^ (-(k : ℝ) - 1) := by
    rw [← Real.rpow_natCast l k, ← Real.rpow_neg hl.le, ← Real.rpow_neg_one l, ← Real.rpow_add hl,
      sub_eq_add_neg]
  calc (2 * Real.pi) ^ (-(k : ℝ)) * ((l ^ k)⁻¹ * (l⁻¹ * ∫ η : Euc k, Real.cos ⟪y, η⟫ * gFunc (l ^ 2 * E) 1 ‖η‖))
      = ((l ^ k)⁻¹ * l⁻¹) * ((2 * Real.pi) ^ (-(k : ℝ)) * ∫ η : Euc k, Real.cos ⟪y, η⟫ * gFunc (l ^ 2 * E) 1 ‖η‖) := by ring
    _ = _ := by rw [hpow]

private lemma rectBoxKernel_dilation {k : ℕ} {E l : ℝ} (hl : 0 < l)
    (a b : Fin k → ℝ) (y y' : Euc k) :
    rectBoxKernel E l (fun i => l * a i) (fun i => l * b i) (l • y) (l • y') =
      l ^ (-(k : ℝ) - 1) * rectBoxKernel (l ^ 2 * E) 1 a b y y' := by
  unfold rectBoxKernel
  rw [← tsum_mul_left]
  refine tsum_congr fun j => ?_
  have hfreq : boxFreq (fun i => l * a i) (fun i => l * b i) j = boxFreq a b j / l := by
    unfold boxFreq
    conv_rhs => rw [← Real.sqrt_sq hl.le]
    rw [← Real.sqrt_div (Finset.sum_nonneg fun _ _ => sq_nonneg _), Finset.sum_div]
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    rw [← div_pow]; congr 1
    have hsub : l * b i - l * a i = l * (b i - a i) := by ring
    rw [hsub]; field_simp [hl.ne']
  have hsine : ∀ z : Euc k,
      boxSine (fun i => l * a i) (fun i => l * b i) j (l • z) =
        l ^ (-(k : ℝ) / 2) * boxSine a b j z := fun z => by
    unfold boxSine
    have hpow : l ^ (-(k : ℝ) / 2) = ∏ _i : Fin k, (Real.sqrt l)⁻¹ := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.sqrt_eq_rpow,
        ← Real.rpow_neg hl.le, ← Real.rpow_natCast _ k, ← Real.rpow_mul hl.le]
      congr 1; ring
    rw [hpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hsub : l * b i - l * a i = l * (b i - a i) := by ring
    have harg : Real.pi * ((j i + 1 : ℕ) : ℝ) * ((l • z) i - l * a i) / (l * b i - l * a i) =
        Real.pi * ((j i + 1 : ℕ) : ℝ) * (z i - a i) / (b i - a i) := by
      simp only [PiLp.smul_apply, smul_eq_mul, hsub]
      have : l * z i - l * a i = l * (z i - a i) := by ring
      rw [this]; field_simp [hl.ne']
    have hrt : Real.sqrt (2 / (l * b i - l * a i)) = (Real.sqrt l)⁻¹ * Real.sqrt (2 / (b i - a i)) := by
      have hdiv : 2 / (l * (b i - a i)) = l⁻¹ * (2 / (b i - a i)) := by field_simp [hl.ne']
      rw [hsub, hdiv, Real.sqrt_mul (inv_nonneg.mpr hl.le), Real.sqrt_inv]
    rw [harg, hrt]; ring
  rw [hfreq, gFunc_dilation hl, hsine y, hsine y']
  have hpow : l⁻¹ * (l ^ (-(k : ℝ) / 2) * l ^ (-(k : ℝ) / 2)) = l ^ (-(k : ℝ) - 1) := by
    rw [← Real.rpow_add hl, ← Real.rpow_neg_one l, ← Real.rpow_add hl]
    congr 1; ring
  calc l⁻¹ * gFunc (l ^ 2 * E) 1 (boxFreq a b j) * (l ^ (-(k : ℝ) / 2) * boxSine a b j y) *
        (l ^ (-(k : ℝ) / 2) * boxSine a b j y')
      = (l⁻¹ * (l ^ (-(k : ℝ) / 2) * l ^ (-(k : ℝ) / 2))) *
        (gFunc (l ^ 2 * E) 1 (boxFreq a b j) * boxSine a b j y * boxSine a b j y') := by ring
    _ = _ := by rw [hpow]

/-- Scaling a kernel operator by `z ↦ l • z` scales its Schatten `q`-sum by `l ^ (-q)`. -/
private lemma schattenSum_kernel_dilation {k : ℕ} {l q : ℝ} (hl : 0 < l)
    {S₀ Sₗ : Set (Euc k)} (hS₀o : IsOpen S₀) (hSₗo : IsOpen Sₗ)
    {K₁ Kₗ : Euc k → Euc k → ℝ}
    (hK_dil : ∀ y y' : Euc k, Kₗ (l • y) (l • y') = l ^ (-(k : ℝ) - 1) * K₁ y y')
    (T₁ : L2Section k S₀ →L[ℝ] L2Section k Sₗ)
    (Tₗ : L2Section k ((fun w : Euc k => 0 + l • w) '' S₀) →L[ℝ]
      L2Section k ((fun w : Euc k => 0 + l • w) '' Sₗ))
    (hT₁ : ∀ (f : TestFnPlane k S₀) (g : TestFnPlane k Sₗ),
      ⟪toL2Section g, T₁ (toL2Section f)⟫ = ∫ y : Euc k, g.toFun y * ∫ y' : Euc k, K₁ y y' * f.toFun y')
    (hTₗ : ∀ (f : TestFnPlane k ((fun w : Euc k => 0 + l • w) '' S₀))
        (g : TestFnPlane k ((fun w : Euc k => 0 + l • w) '' Sₗ)),
      ⟪toL2Section g, Tₗ (toL2Section f)⟫ = ∫ z : Euc k, g.toFun z * ∫ z' : Euc k, Kₗ z z' * f.toFun z') :
    schattenSum Tₗ q = l ^ (-q) * schattenSum T₁ q := by
  let U₀ := affineSectionIso (0 : Euc k) hl S₀
  let Uₗ := affineSectionIso (0 : Euc k) hl Sₗ
  have hconj : Uₗ.symm.toLinearIsometry.toContinuousLinearMap.comp (Tₗ.comp U₀.toLinearIsometry.toContinuousLinearMap) = l⁻¹ • T₁ := by
    apply clm_ext_on_testFnPlane hS₀o
    intro f
    apply ext_inner_left ℝ
    intro g_all
    -- Suffices to check on dense TestFnPlane k Sₗ!
    have heq_test : ∀ g : TestFnPlane k Sₗ,
        ⟪toL2Section g, (Uₗ.symm.toLinearIsometry.toContinuousLinearMap.comp (Tₗ.comp U₀.toLinearIsometry.toContinuousLinearMap)) (toL2Section f)⟫ =
        ⟪toL2Section g, (l⁻¹ • T₁) (toL2Section f)⟫ := by
      intro g
      let f_dil : TestFnPlane k ((fun w : Euc k => 0 + l • w) '' S₀) :=
        { toFun := fun z => l ^ (-(k : ℝ) / 2) * f.toFun (l⁻¹ • z)
          contDiff := contDiff_const.mul (f.contDiff.comp (contDiff_id.const_smul l⁻¹))
          hasCompactSupport := (f.hasCompactSupport.comp_homeomorph
            (Homeomorph.smulOfNeZero l⁻¹ (inv_ne_zero hl.ne'))).mul_left
          tsupport_subset := by
            intro z hz
            have h1 : l⁻¹ • z ∈ tsupport f.toFun :=
              tsupport_comp_subset_preimage f.toFun (continuous_const_smul l⁻¹)
                (tsupport_mul_subset_right hz)
            exact ⟨l⁻¹ • z, f.tsupport_subset h1, by simp [smul_inv_smul₀ hl.ne']⟩ }
      let g_dil : TestFnPlane k ((fun w : Euc k => 0 + l • w) '' Sₗ) :=
        { toFun := fun z => l ^ (-(k : ℝ) / 2) * g.toFun (l⁻¹ • z)
          contDiff := contDiff_const.mul (g.contDiff.comp (contDiff_id.const_smul l⁻¹))
          hasCompactSupport := (g.hasCompactSupport.comp_homeomorph
            (Homeomorph.smulOfNeZero l⁻¹ (inv_ne_zero hl.ne'))).mul_left
          tsupport_subset := by
            intro z hz
            have h1 : l⁻¹ • z ∈ tsupport g.toFun :=
              tsupport_comp_subset_preimage g.toFun (continuous_const_smul l⁻¹)
                (tsupport_mul_subset_right hz)
            exact ⟨l⁻¹ • z, g.tsupport_subset h1, by simp [smul_inv_smul₀ hl.ne']⟩ }
      have hUf : U₀ (toL2Section f) = toL2Section f_dil := by
        apply Subtype.ext; apply Lp.ext_iff.mpr
        filter_upwards [affineSectionIso_coeFn (0 : Euc k) hl S₀ (toL2Section f),
          toL2Section_coeFn f_dil, affineScale_ae_comp (0 : Euc k) hl (toL2Section_coeFn f)]
          with z h1 h2 h3
        rw [h1, h2, h3, sub_zero]
      have hUg : Uₗ (toL2Section g) = toL2Section g_dil := by
        apply Subtype.ext; apply Lp.ext_iff.mpr
        filter_upwards [affineSectionIso_coeFn (0 : Euc k) hl Sₗ (toL2Section g),
          toL2Section_coeFn g_dil, affineScale_ae_comp (0 : Euc k) hl (toL2Section_coeFn g)]
          with z h1 h2 h3
        rw [h1, h2, h3, sub_zero]
      change ⟪toL2Section g, Uₗ.symm (Tₗ (U₀ (toL2Section f)))⟫ = ⟪toL2Section g, l⁻¹ • T₁ (toL2Section f)⟫
      rw [← Uₗ.inner_map_map (toL2Section g) _, LinearIsometryEquiv.apply_symm_apply, hUf, hUg,
        hTₗ f_dil g_dil, real_inner_smul_right (toL2Section g) (T₁ (toL2Section f)) l⁻¹, hT₁ f g]
      -- Change variables z = l • y, z' = l • y' in the double integral!
      have hcov_in : ∀ z : Euc k,
          ∫ z' : Euc k, Kₗ z z' * f_dil.toFun z' =
            l ^ ((k : ℝ) / 2) * ∫ y' : Euc k, Kₗ z (l • y') * f.toFun y' := fun z => by
        have h1 := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure (Euc k)))
          (fun z' : Euc k => Kₗ z z' * f_dil.toFun z') l (hR := hl.le)
        have hfin : Module.finrank ℝ (Euc k) = k := by simp [Euc]
        rw [hfin, smul_eq_mul] at h1
        have h2 : ∫ z' : Euc k, Kₗ z z' * f_dil.toFun z' =
            l ^ k * ∫ y' : Euc k, Kₗ z (l • y') * f_dil.toFun (l • y') := by
          rw [h1, mul_inv_cancel_left₀ (pow_ne_zero k hl.ne')]
        rw [h2]
        have hpt : (fun y' : Euc k => Kₗ z (l • y') * f_dil.toFun (l • y')) =
            fun y' => l ^ (-(k : ℝ) / 2) * (Kₗ z (l • y') * f.toFun y') := by
          ext y'; dsimp only [f_dil]; rw [inv_smul_smul₀ hl.ne']; ring
        rw [hpt, integral_const_mul, ← mul_assoc]
        have hpow : l ^ k * l ^ (-(k : ℝ) / 2) = l ^ ((k : ℝ) / 2) := by
          rw [← Real.rpow_natCast l k, ← Real.rpow_add hl]; congr 1; ring
        rw [hpow]
      simp_rw [hcov_in]
      have hcov_out := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure (Euc k)))
        (fun z : Euc k => g_dil.toFun z * (l ^ ((k : ℝ) / 2) * ∫ y' : Euc k, Kₗ z (l • y') * f.toFun y')) l (hR := hl.le)
      have hfin : Module.finrank ℝ (Euc k) = k := by simp [Euc]
      rw [hfin, smul_eq_mul] at hcov_out
      have hout : ∫ z : Euc k, g_dil.toFun z * (l ^ ((k : ℝ) / 2) * ∫ y' : Euc k, Kₗ z (l • y') * f.toFun y') =
          l ^ k * ∫ y : Euc k, g_dil.toFun (l • y) * (l ^ ((k : ℝ) / 2) * ∫ y' : Euc k, Kₗ (l • y) (l • y') * f.toFun y') := by
        rw [hcov_out, mul_inv_cancel_left₀ (pow_ne_zero k hl.ne')]
      rw [hout]
      have hpt2 : (fun y : Euc k => g_dil.toFun (l • y) * (l ^ ((k : ℝ) / 2) * ∫ y' : Euc k, Kₗ (l • y) (l • y') * f.toFun y')) =
          fun y => l ^ (-(k : ℝ) - 1) * (g.toFun y * ∫ y' : Euc k, K₁ y y' * f.toFun y') := by
        ext y
        dsimp only [g_dil]; rw [inv_smul_smul₀ hl.ne']
        have hin : ∫ y' : Euc k, Kₗ (l • y) (l • y') * f.toFun y' =
            l ^ (-(k : ℝ) - 1) * ∫ y' : Euc k, K₁ y y' * f.toFun y' := by
          simp_rw [hK_dil y, mul_assoc]; exact integral_const_mul _ _
        rw [hin]
        have hc : l ^ (-(k : ℝ) / 2) * l ^ ((k : ℝ) / 2) = 1 := by
          rw [← Real.rpow_add hl]; ring_nf; exact Real.rpow_zero l
        calc l ^ (-(k : ℝ) / 2) * g.toFun y * (l ^ ((k : ℝ) / 2) * (l ^ (-(k : ℝ) - 1) * ∫ y', K₁ y y' * f.toFun y'))
            = (l ^ (-(k : ℝ) / 2) * l ^ ((k : ℝ) / 2)) * l ^ (-(k : ℝ) - 1) * (g.toFun y * ∫ y', K₁ y y' * f.toFun y') := by ring
          _ = _ := by rw [hc, one_mul]
      rw [hpt2, integral_const_mul, ← mul_assoc]
      have hpow2 : l ^ k * l ^ (-(k : ℝ) - 1) = l⁻¹ := by
        rw [← Real.rpow_natCast l k, ← Real.rpow_add hl, ← Real.rpow_neg_one l]; congr 1; ring
      rw [hpow2]
    -- Extend from dense TestFnPlane k Sₗ to g_all
    let L1 : L2Section k Sₗ →L[ℝ] ℝ :=
      innerSL ℝ ((Uₗ.symm.toLinearIsometry.toContinuousLinearMap.comp (Tₗ.comp U₀.toLinearIsometry.toContinuousLinearMap)) (toL2Section f))
    let L2 : L2Section k Sₗ →L[ℝ] ℝ := innerSL ℝ ((l⁻¹ • T₁) (toL2Section f))
    have hL : L1 = L2 := clm_ext_on_testFnPlane hSₗo fun g => by
      change ⟪_, toL2Section g⟫ = ⟪_, toL2Section g⟫
      rw [real_inner_comm (toL2Section g), real_inner_comm (toL2Section g)]
      exact heq_test g
    have hval := congrArg (fun L : L2Section k Sₗ →L[ℝ] ℝ => L g_all) hL
    change ⟪_, g_all⟫ = ⟪_, g_all⟫ at hval
    rwa [real_inner_comm g_all, real_inner_comm g_all] at hval
  have hsv : ∀ m : ℕ, singularValue Tₗ m = singularValue (l⁻¹ • T₁) m := fun m => by
    rw [← hconj, singularValue_comp_linearIsometryEquiv U₀ Uₗ.symm Tₗ m]
  have hsc : schattenSum Tₗ q = schattenSum (l⁻¹ • T₁) q := by
    unfold schattenSum; exact tsum_congr fun m => by rw [hsv m]
  rw [hsc, schattenSum_smul_pos (inv_pos.mpr hl), Real.inv_rpow hl.le, Real.rpow_neg hl.le]

/-- **Theorem 7.1 (`SlabTransmission.Statements.Theorem_7_1_Wall_Prop`)**:
for `k ≥ 2`, `l > 0`, `E < π² / l²`, and `q > 0` outside the positive even integers,
there exist rectangular boxes `Q_- ⊂ Q_+` differing in coordinate `0` and nonempty finite unions
of open balls `S_0, S_l ⊆ Q_-` such that
`max (𝒮_q(T_+)) (𝒮_q(U)) < 𝒮_q(T_-)`. -/
theorem theorem_7_1_wall : SlabTransmission.Statements.Theorem_7_1_Wall_Prop := by
  intro k hk l E q hl hE hq hne
  have hk1 : 1 ≤ k := by omega
  have hE_scaled : l ^ 2 * E < Real.pi ^ 2 := by
    have h := (lt_div_iff₀ (sq_pos_of_pos hl)).mp hE; linarith
  have hE_scaled1 : l ^ 2 * E < Real.pi ^ 2 / (1 : ℝ) ^ 2 := by simpa using hE_scaled
  obtain ⟨aMinus, aPlus, b, m₀, mₗ, c₀, r₀, cₗ, rₗ, hm₀, hmₗ, hr₀, hrₗ,
    ha0_lt, ha_eq, hab_m, hS₀m, hSₗm, hstrict1⟩ :=
    theorem_7_1_wall_unit hk hE_scaled hq hne
  let aMinusL : Fin k → ℝ := fun i => l * aMinus i
  let aPlusL : Fin k → ℝ := fun i => l * aPlus i
  let bL : Fin k → ℝ := fun i => l * b i
  let c₀L : Fin m₀ → Euc k := fun i => l • c₀ i
  let r₀L : Fin m₀ → ℝ := fun i => l * r₀ i
  let cₗL : Fin mₗ → Euc k := fun j => l • cₗ j
  let rₗL : Fin mₗ → ℝ := fun j => l * rₗ j
  let S₀ : Set (Euc k) := ⋃ i : Fin m₀, Metric.ball (c₀ i) (r₀ i)
  let Sₗ : Set (Euc k) := ⋃ j : Fin mₗ, Metric.ball (cₗ j) (rₗ j)
  let S₀L : Set (Euc k) := ⋃ i : Fin m₀, Metric.ball (c₀L i) (r₀L i)
  let SₗL : Set (Euc k) := ⋃ j : Fin mₗ, Metric.ball (cₗL j) (rₗL j)
  have hS₀_open : IsOpen S₀ := isOpen_iUnion fun _ => Metric.isOpen_ball
  have hSₗ_open : IsOpen Sₗ := isOpen_iUnion fun _ => Metric.isOpen_ball
  have hS₀L_open : IsOpen S₀L := isOpen_iUnion fun _ => Metric.isOpen_ball
  have hSₗL_open : IsOpen SₗL := isOpen_iUnion fun _ => Metric.isOpen_ball
  have hS₀_img : (fun w : Euc k => 0 + l • w) '' S₀ = S₀L := by
    ext z
    simp only [Set.mem_image, zero_add, S₀, S₀L, Set.mem_iUnion, Metric.mem_ball, dist_eq_norm]
    constructor
    · rintro ⟨w, ⟨i, hi⟩, rfl⟩
      refine ⟨i, ?_⟩
      dsimp only [c₀L, r₀L]
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg hl.le]
      exact mul_lt_mul_of_pos_left hi hl
    · rintro ⟨i, hi⟩
      refine ⟨l⁻¹ • z, ⟨i, ?_⟩, smul_inv_smul₀ hl.ne' z⟩
      dsimp only [c₀L, r₀L] at hi
      have h1 : ‖l • (l⁻¹ • z - c₀ i)‖ < l * r₀ i := by
        rwa [smul_sub, smul_inv_smul₀ hl.ne']
      rw [norm_smul, Real.norm_of_nonneg hl.le] at h1
      exact lt_of_mul_lt_mul_left h1 hl.le
  have hSₗ_img : (fun w : Euc k => 0 + l • w) '' Sₗ = SₗL := by
    ext z
    simp only [Set.mem_image, zero_add, Sₗ, SₗL, Set.mem_iUnion, Metric.mem_ball, dist_eq_norm]
    constructor
    · rintro ⟨w, ⟨j, hj⟩, rfl⟩
      refine ⟨j, ?_⟩
      dsimp only [cₗL, rₗL]
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg hl.le]
      exact mul_lt_mul_of_pos_left hj hl
    · rintro ⟨j, hj⟩
      refine ⟨l⁻¹ • z, ⟨j, ?_⟩, smul_inv_smul₀ hl.ne' z⟩
      dsimp only [cₗL, rₗL] at hj
      have h1 : ‖l • (l⁻¹ • z - cₗ j)‖ < l * rₗ j := by
        rwa [smul_sub, smul_inv_smul₀ hl.ne']
      rw [norm_smul, Real.norm_of_nonneg hl.le] at h1
      exact lt_of_mul_lt_mul_left h1 hl.le
  have hS₀L_sub : S₀L ⊆ openBox aMinusL bL := by
    rw [← hS₀_img]; rintro _ ⟨w, hw, rfl⟩ i
    have h := hS₀m hw i
    simp only [zero_add, PiLp.smul_apply, smul_eq_mul, aMinusL, bL]
    exact ⟨mul_lt_mul_of_pos_left h.1 hl, mul_lt_mul_of_pos_left h.2 hl⟩
  have hSₗL_sub : SₗL ⊆ openBox aMinusL bL := by
    rw [← hSₗ_img]; rintro _ ⟨w, hw, rfl⟩ i
    have h := hSₗm hw i
    simp only [zero_add, PiLp.smul_apply, smul_eq_mul, aMinusL, bL]
    exact ⟨mul_lt_mul_of_pos_left h.1 hl, mul_lt_mul_of_pos_left h.2 hl⟩
  have ha0L_lt : aPlusL ⟨0, by omega⟩ < aMinusL ⟨0, by omega⟩ := mul_lt_mul_of_pos_left ha0_lt hl
  have haL_eq : ∀ i : Fin k, i.1 ≠ 0 → aMinusL i = aPlusL i := fun i hi => by
    dsimp [aMinusL, aPlusL]; rw [ha_eq i hi]
  have habL_m : ∀ i : Fin k, aMinusL i < bL i := fun i => mul_lt_mul_of_pos_left (hab_m i) hl
  have hab_p : ∀ i : Fin k, aPlus i < b i := fun i => by
    by_cases h0 : i.1 = 0
    · have hi : i = ⟨0, by omega⟩ := Fin.ext h0; rw [hi]; linarith [hab_m ⟨0, by omega⟩]
    · rw [← ha_eq i h0]; exact hab_m i
  have habL_p : ∀ i : Fin k, aPlusL i < bL i := fun i => mul_lt_mul_of_pos_left (hab_p i) hl
  have hbox_sub : openBox aMinus b ⊆ openBox aPlus b := fun z hz i => by
    have h := hz i
    by_cases h0 : i.1 = 0
    · have hi : i = ⟨0, by omega⟩ := Fin.ext h0; rw [hi] at h ⊢; exact ⟨ha0_lt.trans h.1, h.2⟩
    · rw [← ha_eq i h0]; exact h
  have hboxL_sub : openBox aMinusL bL ⊆ openBox aPlusL bL := fun z hz i => by
    have h := hz i
    by_cases h0 : i.1 = 0
    · have hi : i = ⟨0, by omega⟩ := Fin.ext h0; rw [hi] at h ⊢; exact ⟨ha0L_lt.trans h.1, h.2⟩
    · rw [← haL_eq i h0]; exact h
  let castSec {S₁ S₂ : Set (Euc k)} (h : S₁ = S₂) : L2Section k S₁ ≃ₗᵢ[ℝ] L2Section k S₂ :=
    { toFun := fun f => ⟨f.1, h ▸ f.2⟩
      invFun := fun g => ⟨g.1, h.symm ▸ g.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      norm_map' := fun _ => rfl }
  -- Compare schattenSum at height l with l^(-q) * schattenSum at height 1 for all three operators!
  let OMinus1 := screenSlab 1 (openBox aMinus b) S₀ Sₗ []
  let OPlus1 := screenSlab 1 (openBox aPlus b) S₀ Sₗ []
  let OMinusL := screenSlab l (openBox aMinusL bL) S₀L SₗL []
  let OPlusL := screenSlab l (openBox aPlusL bL) S₀L SₗL []
  have hsc_cast : ∀ {S₁ S₂ S₁' S₂' : Set (Euc k)} (h1 : S₁ = S₁') (h2 : S₂ = S₂')
      (T : L2Section k S₁ →L[ℝ] L2Section k S₂),
      schattenSum ((castSec h2).toLinearIsometry.toContinuousLinearMap.comp
        (T.comp (castSec h1.symm).toLinearIsometry.toContinuousLinearMap)) q =
        schattenSum T q := by
    intro S₁ S₂ S₁' S₂' h1 h2 T
    unfold schattenSum; exact tsum_congr fun m => by rw [singularValue_comp_linearIsometryEquiv]
  have hsc_minus : schattenSum (transmissionOp k E l OMinusL) q =
      l ^ (-q) * schattenSum (transmissionOp k (l ^ 2 * E) 1 OMinus1) q := by
    have h1 := schattenSum_kernel_dilation (q := q) hl hS₀_open hSₗ_open
      (rectBoxKernel_dilation hl aMinus b)
      ((castSec (sectionAt_screenSlab_top one_pos hS₀m hSₗm)).toLinearIsometry.toContinuousLinearMap.comp
        ((transmissionOp k (l ^ 2 * E) 1 OMinus1).comp
          (castSec (sectionAt_screenSlab_zero one_pos hS₀m hSₗm).symm).toLinearIsometry.toContinuousLinearMap))
      ((castSec ((sectionAt_screenSlab_top hl hS₀L_sub hSₗL_sub).trans hSₗ_img.symm)).toLinearIsometry.toContinuousLinearMap.comp
        ((transmissionOp k E l OMinusL).comp
          (castSec ((sectionAt_screenSlab_zero hl hS₀L_sub hSₗL_sub).trans hS₀_img.symm).symm).toLinearIsometry.toContinuousLinearMap))
      (fun f g => by
        let f' : TestFnPlane k (sectionAt OMinus1 0) :=
          ⟨f.toFun, f.contDiff, f.hasCompactSupport, by rw [sectionAt_screenSlab_zero one_pos hS₀m hSₗm]; exact f.tsupport_subset⟩
        let g' : TestFnPlane k (sectionAt OMinus1 1) :=
          ⟨g.toFun, g.contDiff, g.hasCompactSupport, by rw [sectionAt_screenSlab_top one_pos hS₀m hSₗm]; exact g.tsupport_subset⟩
        exact transmissionOp_screenSlab_inner_eq hk1 one_pos hE_scaled1 hab_m hS₀_open hSₗ_open hS₀m hSₗm f' g')
      (fun f g => by
        let f' : TestFnPlane k (sectionAt OMinusL 0) :=
          ⟨f.toFun, f.contDiff, f.hasCompactSupport, by rw [sectionAt_screenSlab_zero hl hS₀L_sub hSₗL_sub, ← hS₀_img]; exact f.tsupport_subset⟩
        let g' : TestFnPlane k (sectionAt OMinusL l) :=
          ⟨g.toFun, g.contDiff, g.hasCompactSupport, by rw [sectionAt_screenSlab_top hl hS₀L_sub hSₗL_sub, ← hSₗ_img]; exact g.tsupport_subset⟩
        exact transmissionOp_screenSlab_inner_eq hk1 hl hE habL_m hS₀L_open hSₗL_open hS₀L_sub hSₗL_sub f' g')
    rw [hsc_cast (sectionAt_screenSlab_zero one_pos hS₀m hSₗm) (sectionAt_screenSlab_top one_pos hS₀m hSₗm),
      hsc_cast ((sectionAt_screenSlab_zero hl hS₀L_sub hSₗL_sub).trans hS₀_img.symm)
        ((sectionAt_screenSlab_top hl hS₀L_sub hSₗL_sub).trans hSₗ_img.symm)] at h1
    exact h1
  have hsc_plus : schattenSum (transmissionOp k E l OPlusL) q =
      l ^ (-q) * schattenSum (transmissionOp k (l ^ 2 * E) 1 OPlus1) q := by
    have h1 := schattenSum_kernel_dilation (q := q) hl hS₀_open hSₗ_open
      (rectBoxKernel_dilation hl aPlus b)
      ((castSec (sectionAt_screenSlab_top one_pos (hS₀m.trans hbox_sub) (hSₗm.trans hbox_sub))).toLinearIsometry.toContinuousLinearMap.comp
        ((transmissionOp k (l ^ 2 * E) 1 OPlus1).comp
          (castSec (sectionAt_screenSlab_zero one_pos (hS₀m.trans hbox_sub) (hSₗm.trans hbox_sub)).symm).toLinearIsometry.toContinuousLinearMap))
      ((castSec ((sectionAt_screenSlab_top hl (hS₀L_sub.trans hboxL_sub) (hSₗL_sub.trans hboxL_sub)).trans hSₗ_img.symm)).toLinearIsometry.toContinuousLinearMap.comp
        ((transmissionOp k E l OPlusL).comp
          (castSec ((sectionAt_screenSlab_zero hl (hS₀L_sub.trans hboxL_sub) (hSₗL_sub.trans hboxL_sub)).trans hS₀_img.symm).symm).toLinearIsometry.toContinuousLinearMap))
      (fun f g => by
        let f' : TestFnPlane k (sectionAt OPlus1 0) :=
          ⟨f.toFun, f.contDiff, f.hasCompactSupport, by rw [sectionAt_screenSlab_zero one_pos (hS₀m.trans hbox_sub) (hSₗm.trans hbox_sub)]; exact f.tsupport_subset⟩
        let g' : TestFnPlane k (sectionAt OPlus1 1) :=
          ⟨g.toFun, g.contDiff, g.hasCompactSupport, by rw [sectionAt_screenSlab_top one_pos (hS₀m.trans hbox_sub) (hSₗm.trans hbox_sub)]; exact g.tsupport_subset⟩
        exact transmissionOp_screenSlab_inner_eq hk1 one_pos hE_scaled1 hab_p hS₀_open hSₗ_open (hS₀m.trans hbox_sub) (hSₗm.trans hbox_sub) f' g')
      (fun f g => by
        let f' : TestFnPlane k (sectionAt OPlusL 0) :=
          ⟨f.toFun, f.contDiff, f.hasCompactSupport, by rw [sectionAt_screenSlab_zero hl (hS₀L_sub.trans hboxL_sub) (hSₗL_sub.trans hboxL_sub), ← hS₀_img]; exact f.tsupport_subset⟩
        let g' : TestFnPlane k (sectionAt OPlusL l) :=
          ⟨g.toFun, g.contDiff, g.hasCompactSupport, by rw [sectionAt_screenSlab_top hl (hS₀L_sub.trans hboxL_sub) (hSₗL_sub.trans hboxL_sub), ← hSₗ_img]; exact g.tsupport_subset⟩
        exact transmissionOp_screenSlab_inner_eq hk1 hl hE habL_p hS₀L_open hSₗL_open (hS₀L_sub.trans hboxL_sub) (hSₗL_sub.trans hboxL_sub) f' g')
    rw [hsc_cast (sectionAt_screenSlab_zero one_pos (hS₀m.trans hbox_sub) (hSₗm.trans hbox_sub))
        (sectionAt_screenSlab_top one_pos (hS₀m.trans hbox_sub) (hSₗm.trans hbox_sub)),
      hsc_cast ((sectionAt_screenSlab_zero hl (hS₀L_sub.trans hboxL_sub) (hSₗL_sub.trans hboxL_sub)).trans hS₀_img.symm)
        ((sectionAt_screenSlab_top hl (hS₀L_sub.trans hboxL_sub) (hSₗL_sub.trans hboxL_sub)).trans hSₗ_img.symm)] at h1
    exact h1
  have hsc_free : schattenSum (fullSlabRestrictionOp k E l OMinusL) q =
      l ^ (-q) * schattenSum (fullSlabRestrictionOp k (l ^ 2 * E) 1 OMinus1) q := by
    have h1 := schattenSum_kernel_dilation (q := q)
      (K₁ := fun y y' => freeKernel k (l ^ 2 * E) 1 (y - y'))
      (Kₗ := fun y y' => freeKernel k E l (y - y'))
      hl hS₀_open hSₗ_open
      (fun y y' => by rw [← smul_sub]; exact freeKernel_dilation hl (y - y'))
      ((castSec (sectionAt_screenSlab_top one_pos hS₀m hSₗm)).toLinearIsometry.toContinuousLinearMap.comp
        ((fullSlabRestrictionOp k (l ^ 2 * E) 1 OMinus1).comp
          (castSec (sectionAt_screenSlab_zero one_pos hS₀m hSₗm).symm).toLinearIsometry.toContinuousLinearMap))
      ((castSec ((sectionAt_screenSlab_top hl hS₀L_sub hSₗL_sub).trans hSₗ_img.symm)).toLinearIsometry.toContinuousLinearMap.comp
        ((fullSlabRestrictionOp k E l OMinusL).comp
          (castSec ((sectionAt_screenSlab_zero hl hS₀L_sub hSₗL_sub).trans hS₀_img.symm).symm).toLinearIsometry.toContinuousLinearMap))
      (fun f g => by
        let f' : TestFnPlane k (sectionAt OMinus1 0) :=
          ⟨f.toFun, f.contDiff, f.hasCompactSupport, by rw [sectionAt_screenSlab_zero one_pos hS₀m hSₗm]; exact f.tsupport_subset⟩
        let g' : TestFnPlane k (sectionAt OMinus1 1) :=
          ⟨g.toFun, g.contDiff, g.hasCompactSupport, by rw [sectionAt_screenSlab_top one_pos hS₀m hSₗm]; exact g.tsupport_subset⟩
        change ⟪toL2Section g', fullSlabRestrictionOp k (l ^ 2 * E) 1 OMinus1 (toL2Section f')⟫ = _
        simp only [fullSlabRestrictionOp, ContinuousLinearMap.comp_apply]
        rw [ContinuousLinearMap.adjoint_inner_right]
        exact fullSlabOp_spec hk1 one_pos hE_scaled1
          ⟨f.toFun, f.contDiff, f.hasCompactSupport, Set.subset_univ _⟩
          ⟨g.toFun, g.contDiff, g.hasCompactSupport, Set.subset_univ _⟩)
      (fun f g => by
        let f' : TestFnPlane k (sectionAt OMinusL 0) :=
          ⟨f.toFun, f.contDiff, f.hasCompactSupport, by rw [sectionAt_screenSlab_zero hl hS₀L_sub hSₗL_sub, ← hS₀_img]; exact f.tsupport_subset⟩
        let g' : TestFnPlane k (sectionAt OMinusL l) :=
          ⟨g.toFun, g.contDiff, g.hasCompactSupport, by rw [sectionAt_screenSlab_top hl hS₀L_sub hSₗL_sub, ← hSₗ_img]; exact g.tsupport_subset⟩
        change ⟪toL2Section g', fullSlabRestrictionOp k E l OMinusL (toL2Section f')⟫ = _
        simp only [fullSlabRestrictionOp, ContinuousLinearMap.comp_apply]
        rw [ContinuousLinearMap.adjoint_inner_right]
        exact fullSlabOp_spec hk1 hl hE
          ⟨f.toFun, f.contDiff, f.hasCompactSupport, Set.subset_univ _⟩
          ⟨g.toFun, g.contDiff, g.hasCompactSupport, Set.subset_univ _⟩)
    rw [hsc_cast (sectionAt_screenSlab_zero one_pos hS₀m hSₗm) (sectionAt_screenSlab_top one_pos hS₀m hSₗm),
      hsc_cast ((sectionAt_screenSlab_zero hl hS₀L_sub hSₗL_sub).trans hS₀_img.symm)
        ((sectionAt_screenSlab_top hl hS₀L_sub hSₗL_sub).trans hSₗ_img.symm)] at h1
    exact h1
  refine ⟨aMinusL, aPlusL, bL, m₀, mₗ, c₀L, r₀L, cₗL, rₗL,
    hm₀, hmₗ, fun i => mul_pos hl (hr₀ i), fun j => mul_pos hl (hrₗ j),
    ha0L_lt, haL_eq, habL_m, hS₀L_sub, hSₗL_sub, ?_⟩
  change max (schattenSum (transmissionOp k E l OPlusL) q)
      (schattenSum (fullSlabRestrictionOp k E l OMinusL) q) <
    schattenSum (transmissionOp k E l OMinusL) q
  rw [hsc_plus, hsc_free, hsc_minus, max_lt_iff]
  rw [max_lt_iff] at hstrict1
  have hlq_pos : 0 < l ^ (-q) := Real.rpow_pos_of_pos hl (-q)
  exact ⟨mul_lt_mul_of_pos_left hstrict1.1 hlq_pos, mul_lt_mul_of_pos_left hstrict1.2 hlq_pos⟩

end SlabTransmission.SideWall
end
