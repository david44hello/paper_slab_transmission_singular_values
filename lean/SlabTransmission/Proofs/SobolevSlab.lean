-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SlabTransmission.Defs.Core
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

open MeasureTheory Set Filter Topology Real Classical
open scoped ENNReal ContDiff RealInnerProductSpace

noncomputable section

namespace SlabTransmission.SobolevSlab

/-! ## 1. One-dimensional Wirtinger inequality and vertical Poincaré on a slab -/

/-- One-dimensional Wirtinger / Dirichlet Poincaré inequality on `(0, l)`:
for any smooth function `u : ℝ → ℝ` with compact support inside `(0, l)` (`l > 0`),
`(π / l)² ∫_0^l u(t)² dt ≤ ∫_0^l u'(t)² dt`.
Proved by factoring `u(t) = sin(π t / l) v(t)` and integrating the exact derivative identity. -/
theorem wirtinger_1d {l : ℝ} (hl : 0 < l) {u : ℝ → ℝ}
    (hu_cd : ContDiff ℝ (∞ : WithTop ℕ∞) u)
    (hu_cs : HasCompactSupport u)
    (hu_supp : tsupport u ⊆ Set.Ioo 0 l) :
    (Real.pi / l) ^ 2 * ∫ t in (0 : ℝ)..l, (u t) ^ 2 ≤
      ∫ t in (0 : ℝ)..l, (deriv u t) ^ 2 := by
  let a0 : ℝ := Real.pi / l
  have ha0 : 0 < a0 := div_pos Real.pi_pos hl
  let s : ℝ → ℝ := fun t => Real.sin (a0 * t)
  let c : ℝ → ℝ := fun t => Real.cos (a0 * t)
  let v : ℝ → ℝ := fun t => if t ∈ Set.Ioo 0 l then u t / s t else 0
  have hs_pos : ∀ t ∈ Set.Ioo 0 l, 0 < s t := fun t ht => by
    apply Real.sin_pos_of_pos_of_lt_pi
    · exact mul_pos ha0 ht.1
    · have : a0 * t < a0 * l := mul_lt_mul_of_pos_left ht.2 ha0
      simpa [a0, div_mul_cancel₀ _ hl.ne'] using this
  have hs_ne : ∀ t ∈ Set.Ioo 0 l, s t ≠ 0 := fun t ht => (hs_pos t ht).ne'
  have hu_zero_out : ∀ t, t ∉ Set.Ioo 0 l → u t = 0 := fun t ht =>
    by_contra fun hne => ht (hu_supp (subset_tsupport u hne))
  have hv_eq_u_div : ∀ t ∈ Set.Ioo 0 l, v t = u t / s t := fun t ht => if_pos ht
  have hv_zero_out : ∀ t, t ∉ tsupport u → v t = 0 := fun t ht => by
    have hu0 : u t = 0 := image_eq_zero_of_notMem_tsupport ht
    simp only [v, hu0, zero_div, ite_self]
  have hv_deriv : ∀ t : ℝ, HasDerivAt v (if t ∈ Set.Ioo 0 l then
      (deriv u t * s t - u t * (a0 * c t)) / (s t) ^ 2 else 0) t := by
    intro t
    by_cases ht : t ∈ tsupport u
    · have hI : t ∈ Set.Ioo 0 l := hu_supp ht
      have hnhds : Set.Ioo 0 l ∈ 𝓝 t := isOpen_Ioo.mem_nhds hI
      have hvu : v =ᶠ[𝓝 t] fun x => u x / s x :=
        Filter.eventually_of_mem hnhds fun x hx => if_pos hx
      have hdu : HasDerivAt u (deriv u t) t :=
        ((hu_cd.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).differentiable
          one_ne_zero t).hasDerivAt
      have hds : HasDerivAt s (a0 * c t) t := by
        have h1 : HasDerivAt (fun x : ℝ => a0 * x) a0 t := by
          simpa using (hasDerivAt_id t).const_mul a0
        have h2 := (Real.hasDerivAt_sin (a0 * t)).comp t h1
        simpa [s, c, Function.comp_def, mul_comm] using h2
      have hdiv := hdu.div hds (hs_ne t hI)
      simpa [hI] using hdiv.congr_of_eventuallyEq hvu
    · have hnhds : (tsupport u)ᶜ ∈ 𝓝 t := (isClosed_tsupport u).isOpen_compl.mem_nhds ht
      have hv0 : v =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem hnhds fun x hx => hv_zero_out x hx
      have hu0 : u =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem hnhds fun x hx => image_eq_zero_of_notMem_tsupport hx
      have hdu0 : deriv u t = 0 := by
        simpa using (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hu0 |>.deriv
      have hut0 : u t = 0 := image_eq_zero_of_notMem_tsupport ht
      have hzero : (if t ∈ Set.Ioo 0 l then (deriv u t * s t - u t * (a0 * c t)) / (s t) ^ 2 else 0) = 0 := by
        split_ifs <;> simp [hdu0, hut0]
      rw [hzero]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hv0
  -- Define boundary flux F(t) = a0 * s(t) * c(t) * v(t)^2
  let F : ℝ → ℝ := fun t => a0 * s t * c t * (v t) ^ 2
  have hF_deriv : ∀ t : ℝ, HasDerivAt F
      ((deriv u t) ^ 2 - a0 ^ 2 * (u t) ^ 2 - (s t * deriv v t) ^ 2) t := by
    intro t
    have hdv := hv_deriv t
    have hdv_eq : deriv v t = if t ∈ Set.Ioo 0 l then
        (deriv u t * s t - u t * (a0 * c t)) / (s t) ^ 2 else 0 := hdv.deriv
    have hds : HasDerivAt s (a0 * c t) t := by
      have h1 : HasDerivAt (fun x : ℝ => a0 * x) a0 t := by
        simpa using (hasDerivAt_id t).const_mul a0
      have h2 := (Real.hasDerivAt_sin (a0 * t)).comp t h1
      simpa [s, c, Function.comp_def, mul_comm] using h2
    have hdc : HasDerivAt c (-(a0 * s t)) t := by
      have h1 : HasDerivAt (fun x : ℝ => a0 * x) a0 t := by
        simpa using (hasDerivAt_id t).const_mul a0
      have h2 := (Real.hasDerivAt_cos (a0 * t)).comp t h1
      simpa [c, s, Function.comp_def, mul_comm, mul_neg, neg_mul] using h2
    have hF' : HasDerivAt F
        (((a0 * (a0 * c t)) * c t + a0 * s t * (-(a0 * s t))) * (v t) ^ 2 +
          a0 * s t * c t * (2 * v t * deriv v t)) t := by
      have h1 : HasDerivAt (fun x => a0 * s x) (a0 * (a0 * c t)) t := hds.const_mul a0
      have h2 : HasDerivAt (fun x => a0 * s x * c x)
          ((a0 * (a0 * c t)) * c t + a0 * s t * (-(a0 * s t))) t := h1.mul hdc
      have h3 : HasDerivAt (fun x => (v x) ^ 2) (2 * v t * deriv v t) t := by
        have hdv' : HasDerivAt v (deriv v t) t := hdv_eq ▸ hdv
        have hm := hdv'.mul hdv'
        convert hm using 1
        · ext x; simp [Pi.mul_apply, sq]
        · ring
      exact h2.mul h3
    convert hF' using 1
    by_cases hI : t ∈ Set.Ioo 0 l
    · have hsne : s t ≠ 0 := hs_ne t hI
      have hvt : v t = u t / s t := if_pos hI
      have hdvt : deriv v t = (deriv u t * s t - u t * (a0 * c t)) / (s t) ^ 2 := by
        rw [hdv_eq, if_pos hI]
      have hsc : (c t) ^ 2 + (s t) ^ 2 = 1 := Real.cos_sq_add_sin_sq (a0 * t)
      rw [hvt, hdvt]
      field_simp [hsne]
      nlinarith [hsc]
    · have ht_not : t ∉ tsupport u := fun h => hI (hu_supp h)
      have hnhds : (tsupport u)ᶜ ∈ 𝓝 t := (isClosed_tsupport u).isOpen_compl.mem_nhds ht_not
      have hu0 : u =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem hnhds fun x hx => image_eq_zero_of_notMem_tsupport hx
      have hdu0 : deriv u t = 0 := by
        simpa using (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hu0 |>.deriv
      have hut0 : u t = 0 := image_eq_zero_of_notMem_tsupport ht_not
      have hvt0 : v t = 0 := if_neg hI
      have hdvt0 : deriv v t = 0 := by rw [hdv_eq, if_neg hI]
      simp [hdu0, hut0, hvt0, hdvt0]
  have hF0 : F 0 = 0 := by simp [F, v]
  have hFl : F l = 0 := by simp [F, v]
  have hcont_du : Continuous (deriv u) :=
    (hu_cd.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).continuous_deriv le_rfl
  have hcont_v' : Continuous (deriv v) := by
    rw [continuous_iff_continuousAt]
    intro t
    by_cases ht : t ∈ tsupport u
    · have hI : t ∈ Set.Ioo 0 l := hu_supp ht
      have hnhds : Set.Ioo 0 l ∈ 𝓝 t := isOpen_Ioo.mem_nhds hI
      have heq : deriv v =ᶠ[𝓝 t] fun x => (deriv u x * s x - u x * (a0 * c x)) / (s x) ^ 2 :=
        Filter.eventually_of_mem hnhds fun x hx => by rw [(hv_deriv x).deriv, if_pos hx]
      refine ContinuousAt.congr ?_ heq.symm
      have hc1 : Continuous (fun x => deriv u x * s x - u x * (a0 * c x)) :=
        (hcont_du.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).sub
          (hu_cd.continuous.mul (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))))
      have hc2 : Continuous (fun x => (s x) ^ 2) :=
        (Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2
      exact (hc1.continuousAt.div hc2.continuousAt (pow_ne_zero 2 (hs_ne t hI)))
    · have hnhds : (tsupport u)ᶜ ∈ 𝓝 t := (isClosed_tsupport u).isOpen_compl.mem_nhds ht
      have heq : deriv v =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem hnhds fun x hx => by
          have hv0 : v =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
            Filter.eventually_of_mem ((isClosed_tsupport u).isOpen_compl.mem_nhds hx)
              fun z hz => hv_zero_out z hz
          simpa using (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hv0 |>.deriv
      exact continuousAt_const.congr heq.symm
  have hcont_integrand : Continuous (fun t => (deriv u t) ^ 2 - a0 ^ 2 * (u t) ^ 2 - (s t * deriv v t) ^ 2) :=
    ((hcont_du.pow 2).sub (continuous_const.mul (hu_cd.continuous.pow 2))).sub
      (((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul hcont_v').pow 2)
  have hFTC : ∫ t in (0 : ℝ)..l, ((deriv u t) ^ 2 - a0 ^ 2 * (u t) ^ 2 - (s t * deriv v t) ^ 2) =
      F l - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF_deriv t)
      (hcont_integrand.intervalIntegrable 0 l)
  rw [hFl, hF0, sub_zero] at hFTC
  have hi1 : IntervalIntegrable (fun t => (deriv u t) ^ 2) volume 0 l :=
    (hcont_du.pow 2).intervalIntegrable 0 l
  have hi2 : IntervalIntegrable (fun t => a0 ^ 2 * (u t) ^ 2) volume 0 l :=
    (continuous_const.mul (hu_cd.continuous.pow 2)).intervalIntegrable 0 l
  have hi3 : IntervalIntegrable (fun t => (s t * deriv v t) ^ 2) volume 0 l :=
    (((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul hcont_v').pow 2).intervalIntegrable 0 l
  have hsplit : (∫ t in (0 : ℝ)..l, (deriv u t) ^ 2) -
      a0 ^ 2 * (∫ t in (0 : ℝ)..l, (u t) ^ 2) -
      (∫ t in (0 : ℝ)..l, (s t * deriv v t) ^ 2) = 0 := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hi1 hi2,
      ← intervalIntegral.integral_sub (hi1.sub hi2) hi3]
    exact hFTC
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..l, (s t * deriv v t) ^ 2 :=
    intervalIntegral.integral_nonneg hl.le fun t _ => sq_nonneg _
  linarith

/-- Vertical Poincaré inequality on an open slab `G = slabInterior l O`:
`(π / l)² ∫_G u² ≤ ∫_G (∂_t u)²` for every `u ∈ C_c^∞(G)`. -/
theorem vertical_poincare_testFn {k : ℕ} {l : ℝ} (hl : 0 < l) {O : Set (SlabPoint k)}
    (u : SlabTestFn k (slabInterior l O)) :
    (Real.pi / l) ^ 2 * ∫ p : SlabPoint k, (u.toFun p) ^ 2 ≤
      ∫ p : SlabPoint k, (pdT u.toFun p) ^ 2 := by
  have hInt_u : Integrable (fun p : SlabPoint k => (u.toFun p) ^ 2) :=
    ((u.contDiff.continuous.mul u.contDiff.continuous).integrable_of_hasCompactSupport
      u.hasCompactSupport.mul_right).congr (.of_forall fun p => by simp [Pi.mul_apply, sq])
  have hcd1 : ContDiff ℝ (1 : WithTop ℕ∞) u.toFun :=
    u.contDiff.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)
  have hcont_pdT : Continuous (pdT u.toFun) :=
    (hcd1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hcs_pdT : HasCompactSupport (pdT u.toFun) :=
    HasCompactSupport.comp_left (u.hasCompactSupport.fderiv ℝ)
      (g := fun L : SlabPoint k →L[ℝ] ℝ => L (1, 0)) rfl
  have hInt_dt : Integrable (fun p : SlabPoint k => (pdT u.toFun p) ^ 2) :=
    ((hcont_pdT.mul hcont_pdT).integrable_of_hasCompactSupport
      hcs_pdT.mul_right).congr (.of_forall fun p => by simp [Pi.mul_apply, sq])
  change (Real.pi / l) ^ 2 * ∫ p : SlabPoint k, (u.toFun p) ^ 2 ∂(volume.prod volume) ≤
    ∫ p : SlabPoint k, (pdT u.toFun p) ^ 2 ∂(volume.prod volume)
  rw [MeasureTheory.integral_prod_symm _ hInt_u, MeasureTheory.integral_prod_symm _ hInt_dt,
    ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_mono
    (hInt_u.integral_prod_right.const_mul _) (hInt_dt.integral_prod_right) fun y => ?_
  let uy : ℝ → ℝ := fun t => u.toFun (t, y)
  have huy_cd : ContDiff ℝ (∞ : WithTop ℕ∞) uy :=
    u.contDiff.comp (contDiff_id.prodMk contDiff_const)
  have huy_supp : tsupport uy ⊆ Set.Ioo 0 l := by
    intro t ht
    have hmem : (t, y) ∈ tsupport u.toFun := by
      have hsub : Function.support uy ⊆ (fun t => (t, y)) ⁻¹' Function.support u.toFun := fun x hx => hx
      exact closure_minimal (hsub.trans (preimage_mono subset_closure))
        ((isClosed_tsupport u.toFun).preimage (continuous_id.prodMk continuous_const)) ht
    exact (u.tsupport_subset hmem).2.1
  have huy_cs : HasCompactSupport uy :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      (subset_closure.trans (huy_supp.trans Set.Ioo_subset_Icc_self))
  have huy_deriv : ∀ t, deriv uy t = pdT u.toFun (t, y) := fun t => by
    have hd : HasFDerivAt u.toFun (fderiv ℝ u.toFun (t, y)) (t, y) :=
      (hcd1.differentiable one_ne_zero (t, y)).hasFDerivAt
    have hcomp : HasDerivAt uy (fderiv ℝ u.toFun (t, y) (1, 0)) t := by
      have h1 : HasDerivAt (fun x : ℝ => (x, y)) (1, 0) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
      exact hd.comp_hasDerivAt t h1
    exact hcomp.deriv
  have hEq1 : ∫ t : ℝ, (uy t) ^ 2 = ∫ t in (0 : ℝ)..l, (uy t) ^ 2 := by
    rw [intervalIntegral.integral_of_le hl.le]
    symm
    refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
    have hnt : t ∉ tsupport uy := fun h => ht (Set.Ioo_subset_Ioc_self (huy_supp h))
    simp [image_eq_zero_of_notMem_tsupport hnt]
  have hEq2 : ∫ t : ℝ, (pdT u.toFun (t, y)) ^ 2 = ∫ t in (0 : ℝ)..l, (deriv uy t) ^ 2 := by
    simp_rw [← huy_deriv]
    rw [intervalIntegral.integral_of_le hl.le]
    symm
    refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
    have hnt : t ∉ tsupport uy := fun h => ht (Set.Ioo_subset_Ioc_self (huy_supp h))
    have hnhds : (tsupport uy)ᶜ ∈ 𝓝 t := (isClosed_tsupport uy).isOpen_compl.mem_nhds hnt
    have h0 : uy =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem hnhds fun x hx => image_eq_zero_of_notMem_tsupport hx
    have hd0 : deriv uy t = 0 := by
      simpa using (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq h0 |>.deriv
    simp [hd0]
  dsimp only [uy] at hEq1 hEq2
  rw [hEq1, hEq2]
  exact wirtinger_1d hl huy_cd huy_cs huy_supp

/-! ## 2. Symmetry, coercivity, and Lax–Milgram well-posedness of `energyForm` -/

/-- The energy form `Q` on `H¹₀(G)` agrees with `slabForm E` on test functions. -/
theorem energyForm_toH10 {k : ℕ} {E l : ℝ} {O : Set (SlabPoint k)}
    (u v : SlabTestFn k (slabInterior l O)) :
    energyForm k E l O (toH10 u) (toH10 v) = slabForm E u.toFun v.toFun := by
  change (extendToCompletion (F := H10Space k l O →L[ℝ] ℝ) _ (u : H10Space k l O))
    (v : H10Space k l O) = slabForm E u.toFun v.toFun
  simp only [extendToCompletion, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [UniformSpace.Completion.extension_coe (ContinuousLinearMap.uniformContinuous _)]
  simp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [UniformSpace.Completion.extension_coe (ContinuousLinearMap.uniformContinuous _)]
  rfl

/-- Symmetry of the energy form `Q(u, v) = Q(v, u)` on `H¹₀(G)`. -/
theorem energyForm_symm {k : ℕ} {E l : ℝ} {O : Set (SlabPoint k)}
    (u v : H10Space k l O) :
    energyForm k E l O u v = energyForm k E l O v u := by
  induction u, v using UniformSpace.Completion.induction_on₂ with
  | hp =>
    have hc1 : Continuous (fun p : H10Space k l O × H10Space k l O => energyForm k E l O p.1 p.2) :=
      (energyForm k E l O).continuous₂
    have hc2 : Continuous (fun p : H10Space k l O × H10Space k l O => energyForm k E l O p.2 p.1) :=
      hc1.comp continuous_swap
    exact isClosed_eq hc1 hc2
  | ih a b =>
    change energyForm k E l O (toH10 a) (toH10 b) = energyForm k E l O (toH10 b) (toH10 a)
    rw [energyForm_toH10, energyForm_toH10]
    simp only [slabForm, gradInner]
    congr 1; ext p
    have h1 : pdT a.toFun p * pdT b.toFun p = pdT b.toFun p * pdT a.toFun p := mul_comm _ _
    have h2 : ∑ i : Fin k, pdY i a.toFun p * pdY i b.toFun p =
        ∑ i : Fin k, pdY i b.toFun p * pdY i a.toFun p :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    have h3 : a.toFun p * b.toFun p = b.toFun p * a.toFun p := mul_comm _ _
    rw [h1, h2, h3]

/-- Coercivity of `energyForm k E l O` on `H¹₀(G)` whenever `0 < l` and `E < π² / l²`. -/
theorem energyForm_isCoercive {k : ℕ} {E l : ℝ} (hl : 0 < l) (hE : E < Real.pi ^ 2 / l ^ 2)
    (O : Set (SlabPoint k)) :
    IsCoercive (energyForm k E l O) := by
  set Λ : ℝ := (Real.pi / l) ^ 2
  have hΛ_eq : Λ = Real.pi ^ 2 / l ^ 2 := div_pow Real.pi l 2
  have hΛ_pos : 0 < Λ := by rw [hΛ_eq]; positivity
  set δ : ℝ := min 1 (1 - E / Λ)
  have hδ_pos : 0 < δ := by
    refine lt_min zero_lt_one ?_
    have h1 : E / Λ < 1 := (div_lt_one hΛ_pos).mpr (hΛ_eq ▸ hE)
    linarith
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδ_le2 : δ ≤ 1 - E / Λ := min_le_right _ _
  set C : ℝ := min (δ / 2) ((δ / 2) * Λ)
  have hC_pos : 0 < C := lt_min (by positivity) (by positivity)
  refine ⟨C, hC_pos, fun x => ?_⟩
  induction x using UniformSpace.Completion.induction_on with
  | hp =>
    have hc1 : Continuous (fun y : H10Space k l O => C * ‖y‖ * ‖y‖) :=
      (continuous_const.mul continuous_norm).mul continuous_norm
    have hc2 : Continuous (fun y : H10Space k l O => energyForm k E l O y y) :=
      (energyForm k E l O).continuous₂.comp (continuous_id.prodMk continuous_id)
    exact isClosed_le hc1 hc2
  | ih u =>
    change C * ‖(u : H10Space k l O)‖ * ‖(u : H10Space k l O)‖ ≤
      energyForm k E l O (toH10 u) (toH10 u)
    rw [UniformSpace.Completion.norm_coe, energyForm_toH10]
    have hnorm : ‖u‖ * ‖u‖ = h1Inner u.toFun u.toFun := by
      rw [← sq, ← real_inner_self_eq_norm_sq]; rfl
    rw [mul_assoc, hnorm]
    have hP : Λ * ∫ p : SlabPoint k, (u.toFun p) ^ 2 ≤ ∫ p : SlabPoint k, (pdT u.toFun p) ^ 2 :=
      vertical_poincare_testFn hl u
    have hcd1 : ContDiff ℝ (1 : WithTop ℕ∞) u.toFun :=
      u.contDiff.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)
    have hcont_pdT : Continuous (pdT u.toFun) :=
      (hcd1.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hcs_pdT : HasCompactSupport (pdT u.toFun) :=
      HasCompactSupport.comp_left (u.hasCompactSupport.fderiv ℝ)
        (g := fun L : SlabPoint k →L[ℝ] ℝ => L (1, 0)) rfl
    have hInt_dt : Integrable (fun p : SlabPoint k => (pdT u.toFun p) ^ 2) :=
      ((hcont_pdT.mul hcont_pdT).integrable_of_hasCompactSupport
        hcs_pdT.mul_right).congr (.of_forall fun p => by simp [Pi.mul_apply, sq])
    have hInt_u2 : Integrable (fun p : SlabPoint k => (u.toFun p) ^ 2) :=
      ((u.contDiff.continuous.mul u.contDiff.continuous).integrable_of_hasCompactSupport
        u.hasCompactSupport.mul_right).congr (.of_forall fun p => by simp [Pi.mul_apply, sq])
    have hInt_grad : Integrable (fun p : SlabPoint k => gradInner u.toFun u.toFun p) := by
      have h1 : Integrable (fun p => pdT u.toFun p * pdT u.toFun p) := by
        simpa [sq] using hInt_dt
      refine h1.add ?_
      have hsum : ∀ s : Finset (Fin k),
          Integrable (fun p => ∑ i ∈ s, pdY i u.toFun p * pdY i u.toFun p) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          have hcont_a : Continuous (pdY a u.toFun) :=
            (hcd1.continuous_fderiv one_ne_zero).clm_apply continuous_const
          have hcs_a : HasCompactSupport (pdY a u.toFun) :=
            HasCompactSupport.comp_left (u.hasCompactSupport.fderiv ℝ)
              (g := fun L : SlabPoint k →L[ℝ] ℝ => L (0, EuclideanSpace.single a 1)) rfl
          have hterm : Integrable (fun p => pdY a u.toFun p * pdY a u.toFun p) :=
            (hcont_a.mul hcont_a).integrable_of_hasCompactSupport (hcs_a.mul_right)
          exact (hterm.add ih).congr (.of_forall fun p => by simp [Finset.sum_insert ha])
      exact hsum Finset.univ
    have hdt_le_grad : ∫ p : SlabPoint k, (pdT u.toFun p) ^ 2 ≤
        ∫ p : SlabPoint k, gradInner u.toFun u.toFun p := by
      refine integral_mono hInt_dt hInt_grad fun p => ?_
      simp only [gradInner, sq]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
    have hP_grad : Λ * ∫ p : SlabPoint k, (u.toFun p) ^ 2 ≤
        ∫ p : SlabPoint k, gradInner u.toFun u.toFun p := hP.trans hdt_le_grad
    have hu2_eq : ∫ p : SlabPoint k, u.toFun p * u.toFun p =
        ∫ p : SlabPoint k, (u.toFun p) ^ 2 := by congr 1; ext p; ring
    have hQ_eq : slabForm E u.toFun u.toFun =
        (∫ p : SlabPoint k, gradInner u.toFun u.toFun p) -
          E * (∫ p : SlabPoint k, (u.toFun p) ^ 2) := by
      simp only [slabForm]
      rw [integral_sub hInt_grad ((hInt_u2.congr (.of_forall fun p => by ring)).const_mul E),
        integral_const_mul, hu2_eq]
    have hH1_eq : h1Inner u.toFun u.toFun =
        (∫ p : SlabPoint k, gradInner u.toFun u.toFun p) +
          (∫ p : SlabPoint k, (u.toFun p) ^ 2) := by
      simp only [h1Inner]
      rw [integral_add hInt_grad (hInt_u2.congr (.of_forall fun p => by ring)), hu2_eq]
    rw [hQ_eq, hH1_eq]
    set Gint := ∫ p : SlabPoint k, gradInner u.toFun u.toFun p
    set Mint := ∫ p : SlabPoint k, (u.toFun p) ^ 2
    have hMint_nn : 0 ≤ Mint := integral_nonneg fun p => sq_nonneg _
    have hGint_nn : 0 ≤ Gint := integral_nonneg fun p =>
      add_nonneg (mul_self_nonneg _) (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
    have h1 : δ * Gint ≤ Gint - E * Mint := by
      have hE_le : E ≤ (1 - δ) * Λ := by
        have := (le_sub_iff_add_le.mp hδ_le2)
        have h2 : E / Λ ≤ 1 - δ := by linarith
        exact (div_le_iff₀ hΛ_pos).mp h2
      nlinarith
    have hC1 : C ≤ δ / 2 := min_le_left _ _
    have hC2 : C ≤ (δ / 2) * Λ := min_le_right _ _
    nlinarith

/-- Lax–Milgram existence and uniqueness of the weak Dirichlet correction `u ∈ H¹₀(G)` for any
smooth compactly supported lifting `η ∈ C_c^∞(O)` when `0 < l` and `E < π² / l²`. -/
theorem existsUnique_dirichletCorrection {k : ℕ} {E l : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) {O : Set (SlabPoint k)}
    (η : SlabTestFn k O) :
    ∃! u : H10Space k l O, IsDirichletCorrection k E l O η.toFun u := by
  have hcoerc : IsCoercive (energyForm k E l O) := energyForm_isCoercive hl hE O
  -- Build the continuous linear functional v ↦ -(slabForm E v η) on SlabTestFn k (slabInterior l O)
  have hsub : slabInterior l O ⊆ O := Set.inter_subset_left
  let incl : SlabTestFn k (slabInterior l O) →L[ℝ] SlabTestFn k O :=
    LinearMap.mkContinuous
      { toFun := fun v => ⟨v.toFun, v.contDiff, v.hasCompactSupport, v.tsupport_subset.trans hsub⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      1
      (fun v => by
        rw [one_mul]
        change ‖(⟨v.toFun, v.contDiff, v.hasCompactSupport,
          v.tsupport_subset.trans hsub⟩ : SlabTestFn k O)‖ ≤ ‖v‖
        have heq : ‖(⟨v.toFun, v.contDiff, v.hasCompactSupport,
            v.tsupport_subset.trans hsub⟩ : SlabTestFn k O)‖ ^ 2 = ‖v‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]; rfl
        have hnn1 : 0 ≤ ‖(⟨v.toFun, v.contDiff, v.hasCompactSupport,
            v.tsupport_subset.trans hsub⟩ : SlabTestFn k O)‖ := norm_nonneg _
        have hnn2 : 0 ≤ ‖v‖ := norm_nonneg _
        nlinarith)
  let rhsTest : SlabTestFn k (slabInterior l O) →L[ℝ] ℝ :=
    -(ContinuousLinearMap.flip (slabFormCLM k O E) η).comp incl
  let rhs : H10Space k l O →L[ℝ] ℝ := extendToCompletion rhsTest
  -- Riesz representation gives w ∈ H10Space with ⟪w, v⟫ = rhs v
  let w : H10Space k l O := (InnerProductSpace.toDual ℝ (H10Space k l O)).symm rhs
  let e : H10Space k l O ≃L[ℝ] H10Space k l O := hcoerc.continuousLinearEquivOfBilin
  -- Lax-Milgram gives u = e⁻¹ w such that energyForm u v = ⟪w, v⟫ = rhs v, hence by symmetry energyForm v u = rhs v
  let u : H10Space k l O := e.symm w
  refine ⟨u, ?_, ?_⟩
  · intro v
    have h1 : energyForm k E l O u (toH10 v) = ⟪w, toH10 v⟫ := by
      have heq := hcoerc.continuousLinearEquivOfBilin_apply u (toH10 v)
      simpa [u, e] using heq.symm
    rw [energyForm_symm, h1]
    have h2 : ⟪w, toH10 v⟫ = rhs (toH10 v) := by
      simp [w]
    rw [h2]
    change UniformSpace.Completion.extension rhsTest (v : H10Space k l O) = -(slabForm E v.toFun η.toFun)
    rw [UniformSpace.Completion.extension_coe rhsTest.uniformContinuous]
    rfl
  · intro u' hu'
    have hdiff : ∀ v : H10Space k l O, energyForm k E l O v (u' - u) = 0 := by
      intro v
      induction v using UniformSpace.Completion.induction_on with
      | hp => exact isClosed_eq (by fun_prop) continuous_const
      | ih t =>
        have h1 := hu' t
        have h2 : energyForm k E l O (toH10 t) u = -(slabForm E t.toFun η.toFun) := by
          have ha : energyForm k E l O u (toH10 t) = ⟪w, toH10 t⟫ := by
            have heq := hcoerc.continuousLinearEquivOfBilin_apply u (toH10 t)
            simpa [u, e] using heq.symm
          rw [energyForm_symm, ha]
          have hb : ⟪w, toH10 t⟫ = rhs (toH10 t) := by
            simp [w]
          rw [hb]
          change UniformSpace.Completion.extension rhsTest (t : H10Space k l O) = _
          rw [UniformSpace.Completion.extension_coe rhsTest.uniformContinuous]
          rfl
        change energyForm k E l O (toH10 t) (u' - u) = 0
        rw [map_sub, h1, h2, sub_self]
    rcases hcoerc with ⟨C, hC, hbound⟩
    have h0 := hdiff (u' - u)
    have hle := hbound (u' - u)
    rw [h0] at hle
    have hn : ‖u' - u‖ = 0 := by
      by_contra hne
      have hgt : 0 < ‖u' - u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
      have hpos : 0 < C * ‖u' - u‖ * ‖u' - u‖ := by positivity
      linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp hn)

end SlabTransmission.SobolevSlab
end
