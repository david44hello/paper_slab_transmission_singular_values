-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SlabTransmission.Proofs.SobolevTrace
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Haar.Unique

@[expose] public section

open MeasureTheory Set Filter Topology Real Classical
open scoped ENNReal ContDiff RealInnerProductSpace Pointwise

noncomputable section

namespace SlabTransmission.WindowCapacity

/-! ## 1. Middle-slice Riesz map, quadratic form, variational bounds, and uniform coercivity -/

/-- Riesz representative in `H¹₀(G)` of the middle-slice trace functional `v ↦ ⟪ψ, trace_a v⟫`. -/
def midRiesz {k : ℕ} {E l a : ℝ} (hl : 0 < l) (hE : E < Real.pi ^ 2 / l ^ 2)
    (ha0 : 0 ≤ a) (hal : a ≤ l) (O : Set (SlabPoint k)) :
    L2Plane k →L[ℝ] H10Space k l O :=
  let hcoerc := SobolevSlab.energyForm_isCoercive hl hE O
  hcoerc.continuousLinearEquivOfBilin.symm.toContinuousLinearMap.comp
    (SobolevTrace.traceAtCLM hl O ha0 hal).adjoint

/-- Middle-slice dual pairing `Q_E(midRiesz ψ, midRiesz φ)`. -/
def midInner {k : ℕ} {E l a : ℝ} (hl : 0 < l) (hE : E < Real.pi ^ 2 / l ^ 2)
    (ha0 : 0 ≤ a) (hal : a ≤ l) (O : Set (SlabPoint k)) (ψ φ : L2Plane k) : ℝ :=
  energyForm k E l O (midRiesz hl hE ha0 hal O ψ) (midRiesz hl hE ha0 hal O φ)

lemma midRiesz_spec {k : ℕ} {E l a : ℝ} (hl : 0 < l) (hE : E < Real.pi ^ 2 / l ^ 2)
    (ha0 : 0 ≤ a) (hal : a ≤ l) (O : Set (SlabPoint k))
    (φ : L2Plane k) (v : H10Space k l O) :
    energyForm k E l O v (midRiesz hl hE ha0 hal O φ) =
      ⟪φ, SobolevTrace.traceAtCLM hl O ha0 hal v⟫ := by
  let hcoerc := SobolevSlab.energyForm_isCoercive hl hE O
  let e := hcoerc.continuousLinearEquivOfBilin
  rw [SobolevSlab.energyForm_symm]
  have h1 := hcoerc.continuousLinearEquivOfBilin_apply (midRiesz hl hE ha0 hal O φ) v
  have h2 : e (midRiesz hl hE ha0 hal O φ) = (SobolevTrace.traceAtCLM hl O ha0 hal).adjoint φ := by
    simp [midRiesz, e]
  rw [← h1, h2, ContinuousLinearMap.adjoint_inner_left]

lemma midInner_symm {k : ℕ} {E l a : ℝ} (hl : 0 < l) (hE : E < Real.pi ^ 2 / l ^ 2)
    (ha0 : 0 ≤ a) (hal : a ≤ l) (O : Set (SlabPoint k)) (ψ φ : L2Plane k) :
    midInner hl hE ha0 hal O ψ φ = midInner hl hE ha0 hal O φ ψ :=
  SobolevSlab.energyForm_symm _ _

lemma midInner_self_nonneg {k : ℕ} {E l a : ℝ} (hl : 0 < l) (hE : E < Real.pi ^ 2 / l ^ 2)
    (ha0 : 0 ≤ a) (hal : a ≤ l) (O : Set (SlabPoint k)) (φ : L2Plane k) :
    0 ≤ midInner hl hE ha0 hal O φ φ := by
  obtain ⟨C, hC, hcoer⟩ := SobolevSlab.energyForm_isCoercive hl hE O
  exact le_trans (by positivity) (hcoer (midRiesz hl hE ha0 hal O φ))

lemma midInner_polarize {k : ℕ} {E l a : ℝ} (hl : 0 < l) (hE : E < Real.pi ^ 2 / l ^ 2)
    (ha0 : 0 ≤ a) (hal : a ≤ l) (O : Set (SlabPoint k)) (ψ φ : L2Plane k) :
    midInner hl hE ha0 hal O ψ φ =
      (1 / 4 : ℝ) * (midInner hl hE ha0 hal O (ψ + φ) (ψ + φ) -
        midInner hl hE ha0 hal O (ψ - φ) (ψ - φ)) := by
  let u := midRiesz hl hE ha0 hal O ψ
  let v := midRiesz hl hE ha0 hal O φ
  have hLadd : ∀ x y z : H10Space k l O, energyForm k E l O (x + y) z =
      energyForm k E l O x z + energyForm k E l O y z := fun x y z => by rw [map_add]; rfl
  have hLsub : ∀ x y z : H10Space k l O, energyForm k E l O (x - y) z =
      energyForm k E l O x z - energyForm k E l O y z := fun x y z => by rw [map_sub]; rfl
  have hadd : midInner hl hE ha0 hal O (ψ + φ) (ψ + φ) =
      energyForm k E l O u u + energyForm k E l O u v +
        energyForm k E l O v u + energyForm k E l O v v := by
    have hm : midRiesz hl hE ha0 hal O (ψ + φ) = u + v := map_add _ _ _
    change energyForm k E l O (midRiesz hl hE ha0 hal O (ψ + φ)) (midRiesz hl hE ha0 hal O (ψ + φ)) = _
    rw [hm, hLadd, map_add, map_add]
    ring
  have hsub : midInner hl hE ha0 hal O (ψ - φ) (ψ - φ) =
      energyForm k E l O u u - energyForm k E l O u v -
        energyForm k E l O v u + energyForm k E l O v v := by
    have hm : midRiesz hl hE ha0 hal O (ψ - φ) = u - v := map_sub _ _ _
    change energyForm k E l O (midRiesz hl hE ha0 hal O (ψ - φ)) (midRiesz hl hE ha0 hal O (ψ - φ)) = _
    rw [hm, hLsub, map_sub, map_sub]
    ring
  have hsym : energyForm k E l O v u = energyForm k E l O u v := SobolevSlab.energyForm_symm v u
  change energyForm k E l O u v = _
  rw [hadd, hsub, hsym]
  ring

lemma inner_traceAtCLM_toH10 {k : ℕ} {l a : ℝ} (hl : 0 < l)
    (ha0 : 0 ≤ a) (hal : a ≤ l) (O : Set (SlabPoint k))
    {φ : Euc k → ℝ} (hφ : MemLp φ 2 volume) (v : SlabTestFn k (slabInterior l O)) :
    ⟪hφ.toLp φ, SobolevTrace.traceAtCLM hl O ha0 hal (toH10 v)⟫ =
      ∫ y : Euc k, φ y * v.toFun (a, y) := by
  have htr : SobolevTrace.traceAtCLM hl O ha0 hal (toH10 v) = SobolevTrace.testTraceAt a v := by
    change UniformSpace.Completion.extension (SobolevTrace.testTraceCLM hl O ha0 hal)
      (v : H10Space k l O) = SobolevTrace.testTraceAt a v
    rw [UniformSpace.Completion.extension_coe (SobolevTrace.testTraceCLM hl O ha0 hal).uniformContinuous]
    rfl
  rw [htr, L2.inner_def]
  have hcd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun y : Euc k => v.toFun (a, y)) :=
    v.contDiff.comp (contDiff_const.prodMk contDiff_id)
  have hcs : HasCompactSupport (fun y : Euc k => v.toFun (a, y)) := by
    have hsub : Function.support (fun y : Euc k => v.toFun (a, y)) ⊆
        Prod.snd '' tsupport v.toFun := fun y hy => ⟨(a, y), subset_tsupport v.toFun hy, rfl⟩
    exact HasCompactSupport.of_support_subset_isCompact
      (v.hasCompactSupport.image continuous_snd) hsub
  have hv_ae := MemLp.coeFn_toLp (p := 2) (μ := (volume : Measure (Euc k)))
    (hcd.continuous.memLp_of_hasCompactSupport hcs)
  have hφ_ae := MemLp.coeFn_toLp (p := 2) (μ := (volume : Measure (Euc k))) hφ
  refine integral_congr_ae ?_
  filter_upwards [hφ_ae, hv_ae] with y hyφ hyv
  simp only [SobolevTrace.testTraceAt, RCLike.inner_apply, conj_trivial] at hyv ⊢
  rw [hyφ, hyv, mul_comm]

/-- Variational lower bound for `midInner φ φ` via any test function with positive energy. -/
lemma midInner_ge_of_testFn {k : ℕ} {E l a : ℝ} (hl : 0 < l) (hE : E < Real.pi ^ 2 / l ^ 2)
    (ha0 : 0 ≤ a) (hal : a ≤ l) (O : Set (SlabPoint k))
    {φ : Euc k → ℝ} (hφ : MemLp φ 2 volume)
    (v : SlabTestFn k (slabInterior l O)) (hv_pos : 0 < slabForm E v.toFun v.toFun) :
    (∫ y : Euc k, φ y * v.toFun (a, y)) ^ 2 / slabForm E v.toFun v.toFun ≤
      midInner hl hE ha0 hal O (hφ.toLp φ) (hφ.toLp φ) := by
  let u := midRiesz hl hE ha0 hal O (hφ.toLp φ)
  let t : ℝ := (∫ y : Euc k, φ y * v.toFun (a, y)) / slabForm E v.toFun v.toFun
  obtain ⟨C, hC, hcoer⟩ := SobolevSlab.energyForm_isCoercive hl hE O
  have hnn : 0 ≤ energyForm k E l O (u - t • toH10 v) (u - t • toH10 v) :=
    le_trans (by positivity) (hcoer _)
  have h1 : energyForm k E l O (toH10 v) u = ∫ y : Euc k, φ y * v.toFun (a, y) := by
    rw [midRiesz_spec, inner_traceAtCLM_toH10 hl ha0 hal O hφ v]
  have h2 : energyForm k E l O u (toH10 v) = ∫ y : Euc k, φ y * v.toFun (a, y) := by
    rw [SobolevSlab.energyForm_symm, h1]
  have h3 : energyForm k E l O (toH10 v) (toH10 v) = slabForm E v.toFun v.toFun :=
    SobolevSlab.energyForm_toH10 v v
  have hexp : energyForm k E l O (u - t • toH10 v) (u - t • toH10 v) =
      midInner hl hE ha0 hal O (hφ.toLp φ) (hφ.toLp φ) -
        2 * t * (∫ y : Euc k, φ y * v.toFun (a, y)) + t ^ 2 * slabForm E v.toFun v.toFun := by
    have hLsub : ∀ x y z : H10Space k l O, energyForm k E l O (x - y) z =
        energyForm k E l O x z - energyForm k E l O y z := fun x y z => by rw [map_sub]; rfl
    have hLsmul : ∀ (c : ℝ) (x z : H10Space k l O), energyForm k E l O (c • x) z =
        c * energyForm k E l O x z := fun c x z => by rw [map_smul]; rfl
    rw [hLsub, hLsmul, map_sub, map_smul, map_sub, map_smul, smul_eq_mul, smul_eq_mul, h1, h2, h3]
    dsimp only [midInner, u]
    ring
  have hsimp : -2 * t * (∫ y : Euc k, φ y * v.toFun (a, y)) + t ^ 2 * slabForm E v.toFun v.toFun =
      -((∫ y : Euc k, φ y * v.toFun (a, y)) ^ 2 / slabForm E v.toFun v.toFun) := by
    simp only [t]
    field_simp [hv_pos.ne']
    ring
  linarith

/-- Variational upper bound for `midInner φ φ` via density of `SlabTestFn`. -/
lemma midInner_le_of_testFn_bound {k : ℕ} {E l a : ℝ} (hl : 0 < l) (hE : E < Real.pi ^ 2 / l ^ 2)
    (ha0 : 0 ≤ a) (hal : a ≤ l) (O : Set (SlabPoint k))
    {φ : Euc k → ℝ} (hφ : MemLp φ 2 volume) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ v : SlabTestFn k (slabInterior l O),
      (∫ y : Euc k, φ y * v.toFun (a, y)) ^ 2 ≤ M * slabForm E v.toFun v.toFun) :
    midInner hl hE ha0 hal O (hφ.toLp φ) (hφ.toLp φ) ≤ M := by
  have hall : ∀ u : H10Space k l O,
      (⟪hφ.toLp φ, SobolevTrace.traceAtCLM hl O ha0 hal u⟫) ^ 2 ≤
        M * energyForm k E l O u u := by
    intro u
    induction u using UniformSpace.Completion.induction_on with
    | hp =>
      have hc1 : Continuous (fun x : H10Space k l O =>
          (⟪hφ.toLp φ, SobolevTrace.traceAtCLM hl O ha0 hal x⟫) ^ 2) :=
        ((continuous_const.inner (SobolevTrace.traceAtCLM hl O ha0 hal).continuous).pow 2)
      have hc2 : Continuous (fun x : H10Space k l O => M * energyForm k E l O x x) :=
        continuous_const.mul ((energyForm k E l O).continuous₂.comp (continuous_id.prodMk continuous_id))
      exact isClosed_le hc1 hc2
    | ih v =>
      change (⟪hφ.toLp φ, SobolevTrace.traceAtCLM hl O ha0 hal (toH10 v)⟫) ^ 2 ≤
        M * energyForm k E l O (toH10 v) (toH10 v)
      rw [inner_traceAtCLM_toH10 hl ha0 hal O hφ v, SobolevSlab.energyForm_toH10]
      exact hbound v
  let u := midRiesz hl hE ha0 hal O (hφ.toLp φ)
  have hu := hall u
  have hspec : ⟪hφ.toLp φ, SobolevTrace.traceAtCLM hl O ha0 hal u⟫ =
      midInner hl hE ha0 hal O (hφ.toLp φ) (hφ.toLp φ) := by
    rw [← midRiesz_spec hl hE ha0 hal O (hφ.toLp φ) u]
    rfl
  rw [hspec] at hu
  change (midInner hl hE ha0 hal O (hφ.toLp φ) (hφ.toLp φ)) ^ 2 ≤
    M * midInner hl hE ha0 hal O (hφ.toLp φ) (hφ.toLp φ) at hu
  have hnn := midInner_self_nonneg hl hE ha0 hal O (hφ.toLp φ)
  by_cases h0 : midInner hl hE ha0 hal O (hφ.toLp φ) (hφ.toLp φ) = 0
  · rw [h0]; exact hM
  · have hpos : 0 < midInner hl hE ha0 hal O (hφ.toLp φ) (hφ.toLp φ) :=
      lt_of_le_of_ne hnn (Ne.symm h0)
    nlinarith

/-- Integrability of `gradSq` for any smooth compactly supported function on `SlabPoint k`. -/
lemma integrable_gradSq {k : ℕ} {u : SlabPoint k → ℝ}
    (hu_cd : ContDiff ℝ (∞ : WithTop ℕ∞) u) (hu_cs : HasCompactSupport u) :
    Integrable (gradSq u) := by
  have hcd1 : ContDiff ℝ (1 : WithTop ℕ∞) u :=
    hu_cd.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)
  have hcont_t : Continuous (pdT u) :=
    (hcd1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hcs_t : HasCompactSupport (pdT u) :=
    HasCompactSupport.comp_left (hu_cs.fderiv ℝ)
      (g := fun L : SlabPoint k →L[ℝ] ℝ => L (1, 0)) rfl
  refine (hcont_t.mul hcont_t).integrable_of_hasCompactSupport hcs_t.mul_right |>.add ?_
  have hsum : ∀ s : Finset (Fin k), Integrable (fun p => ∑ i ∈ s, pdY i u p * pdY i u p) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have hc : Continuous (pdY a u) :=
        (hcd1.continuous_fderiv one_ne_zero).clm_apply continuous_const
      have hcs : HasCompactSupport (pdY a u) :=
        HasCompactSupport.comp_left (hu_cs.fderiv ℝ)
          (g := fun L : SlabPoint k →L[ℝ] ℝ => L (0, EuclideanSpace.single a 1)) rfl
      have ht : Integrable (fun p => pdY a u p * pdY a u p) :=
        (hc.mul hc).integrable_of_hasCompactSupport hcs.mul_right
      exact (ht.add ih).congr (.of_forall fun p => by simp [Finset.sum_insert ha])
  exact hsum Finset.univ

lemma gradSq_nonneg {k : ℕ} (u : SlabPoint k → ℝ) (p : SlabPoint k) : 0 ≤ gradSq u p :=
  add_nonneg (mul_self_nonneg _) (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)

/-- Explicit domain-independent coercivity constant for `slabForm E` on any open slab of height `l`. -/
def coercConst (l E : ℝ) : ℝ :=
  (min 1 (1 - E / (Real.pi / l) ^ 2))⁻¹

lemma coercConst_pos {l E : ℝ} (hl : 0 < l) (hE : E < Real.pi ^ 2 / l ^ 2) :
    0 < coercConst l E := by
  unfold coercConst
  have hΛ : 0 < (Real.pi / l) ^ 2 := by positivity
  have hΛ_eq : (Real.pi / l) ^ 2 = Real.pi ^ 2 / l ^ 2 := div_pow Real.pi l 2
  have h1 : E / (Real.pi / l) ^ 2 < 1 := (div_lt_one hΛ).mpr (hΛ_eq ▸ hE)
  exact inv_pos.mpr (lt_min zero_lt_one (by linarith))

lemma uniform_coercivity_testFn {k : ℕ} {l E : ℝ} (hl : 0 < l) (hE : E < Real.pi ^ 2 / l ^ 2)
    {O : Set (SlabPoint k)} (u : SlabTestFn k (slabInterior l O)) :
    0 ≤ slabForm E u.toFun u.toFun ∧
      ∫ p : SlabPoint k, gradSq u.toFun p ≤ coercConst l E * slabForm E u.toFun u.toFun := by
  set Λ : ℝ := (Real.pi / l) ^ 2
  have hΛ_eq : Λ = Real.pi ^ 2 / l ^ 2 := div_pow Real.pi l 2
  have hΛ_pos : 0 < Λ := by rw [hΛ_eq]; positivity
  set δ : ℝ := min 1 (1 - E / Λ)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by have := (div_lt_one hΛ_pos).mpr (hΛ_eq ▸ hE); linarith)
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδ_le2 : δ ≤ 1 - E / Λ := min_le_right _ _
  have hP : Λ * ∫ p : SlabPoint k, (u.toFun p) ^ 2 ≤ ∫ p : SlabPoint k, (pdT u.toFun p) ^ 2 :=
    SobolevSlab.vertical_poincare_testFn hl u
  have hcd1 : ContDiff ℝ (1 : WithTop ℕ∞) u.toFun :=
    u.contDiff.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)
  have hcont_t : Continuous (pdT u.toFun) :=
    (hcd1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hcs_t : HasCompactSupport (pdT u.toFun) :=
    HasCompactSupport.comp_left (u.hasCompactSupport.fderiv ℝ)
      (g := fun L : SlabPoint k →L[ℝ] ℝ => L (1, 0)) rfl
  have hInt_dt : Integrable (fun p : SlabPoint k => (pdT u.toFun p) ^ 2) :=
    ((hcont_t.mul hcont_t).integrable_of_hasCompactSupport hcs_t.mul_right).congr
      (.of_forall fun p => by simp [Pi.mul_apply, sq])
  have hInt_g : Integrable (gradSq u.toFun) := integrable_gradSq u.contDiff u.hasCompactSupport
  have hInt_u2 : Integrable (fun p : SlabPoint k => u.toFun p * u.toFun p) :=
    (u.contDiff.continuous.mul u.contDiff.continuous).integrable_of_hasCompactSupport
      u.hasCompactSupport.mul_right
  have hdt_le : ∫ p : SlabPoint k, (pdT u.toFun p) ^ 2 ≤ ∫ p : SlabPoint k, gradSq u.toFun p := by
    refine integral_mono hInt_dt hInt_g fun p => ?_
    simp only [gradSq, gradInner, sq]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
  have hQ_eq : slabForm E u.toFun u.toFun =
      (∫ p : SlabPoint k, gradSq u.toFun p) - E * ∫ p : SlabPoint k, (u.toFun p) ^ 2 := by
    change ∫ p : SlabPoint k, (gradSq u.toFun p - E * (u.toFun p * u.toFun p)) = _
    rw [integral_sub hInt_g (hInt_u2.const_mul E), integral_const_mul]
    have hu2 : ∫ p : SlabPoint k, u.toFun p * u.toFun p = ∫ p : SlabPoint k, (u.toFun p) ^ 2 := by
      congr 1; ext p; ring
    rw [hu2]
  have hGnn : 0 ≤ ∫ p : SlabPoint k, gradSq u.toFun p := integral_nonneg (gradSq_nonneg u.toFun)
  have hMnn : 0 ≤ ∫ p : SlabPoint k, (u.toFun p) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hE_le : E ≤ (1 - δ) * Λ := by
    have : E / Λ ≤ 1 - δ := by linarith
    exact (div_le_iff₀ hΛ_pos).mp this
  have hmain : δ * ∫ p : SlabPoint k, gradSq u.toFun p ≤ slabForm E u.toFun u.toFun := by
    rw [hQ_eq]
    have hP_g : Λ * ∫ p : SlabPoint k, (u.toFun p) ^ 2 ≤ ∫ p : SlabPoint k, gradSq u.toFun p :=
      hP.trans hdt_le
    have h1 : E * ∫ p : SlabPoint k, (u.toFun p) ^ 2 ≤
        (1 - δ) * (Λ * ∫ p : SlabPoint k, (u.toFun p) ^ 2) := by
      have := mul_le_mul_of_nonneg_right hE_le hMnn
      linarith
    have h2 : (1 - δ) * (Λ * ∫ p : SlabPoint k, (u.toFun p) ^ 2) ≤
        (1 - δ) * ∫ p : SlabPoint k, gradSq u.toFun p :=
      mul_le_mul_of_nonneg_left hP_g (by linarith)
    linarith
  refine ⟨le_trans (mul_nonneg hδ_pos.le hGnn) hmain, ?_⟩
  change ∫ p : SlabPoint k, gradSq u.toFun p ≤ δ⁻¹ * slabForm E u.toFun u.toFun
  have hmul := mul_le_mul_of_nonneg_left hmain (inv_pos.mpr hδ_pos).le
  simpa [inv_mul_cancel_left₀ hδ_pos.ne'] using hmul

/-! ## 2. Integration by parts and regularized Hardy inequality in `ℝ^{k+1}` (`k ≥ 2`) -/

/-- 1D integration by parts: the integral of the derivative of a `C¹` compactly supported function
on `ℝ` is zero. -/
lemma integral_deriv_eq_zero_of_hasCompactSupport {f : ℝ → ℝ}
    (hf_cd : ContDiff ℝ (1 : WithTop ℕ∞) f) (hf_cs : HasCompactSupport f) :
    ∫ t : ℝ, deriv f t = 0 := by
  obtain ⟨R, hR⟩ := hf_cs.isBounded.subset_ball (0 : ℝ)
  set M : ℝ := max R 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hsupp : ∀ t : ℝ, M ≤ |t| → f t = 0 := by
    intro t ht
    by_contra hne
    have hmem := hR (subset_tsupport f hne)
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hmem
    have : R ≤ |t| := (le_max_left R 1).trans ht
    linarith
  have hderiv_supp : ∀ t : ℝ, t ∉ Set.Ioc (-M) M → deriv f t = 0 := by
    intro t ht
    have habs : M ≤ |t| := by
      rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
      rcases ht with h1 | h2
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    by_cases hstrict : M < |t|
    · have hopen : IsOpen {x : ℝ | M < |x|} := isOpen_lt continuous_const continuous_abs
      have h0 : f =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (hopen.mem_nhds hstrict) fun x hx => hsupp x (le_of_lt hx)
      simpa using (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq h0 |>.deriv
    · have heq : |t| = M := le_antisymm (not_lt.mp hstrict) habs
      have hcont : Continuous (deriv f) := hf_cd.continuous_deriv le_rfl
      have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      let sgn : ℝ := if 0 ≤ t then 1 else -1
      have hlim : Tendsto (fun n : ℕ => t + sgn * ((n : ℝ) + 1)⁻¹) atTop (𝓝 t) := by
        have h1 : Tendsto (fun n : ℕ => t + sgn * ((n : ℝ) + 1)⁻¹) atTop (𝓝 (t + sgn * 0)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)
        simpa using h1
      have hzero_seq : ∀ n : ℕ, deriv f (t + sgn * ((n : ℝ) + 1)⁻¹) = 0 := by
        intro n
        have hpos_n : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
        have hstr : M < |t + sgn * ((n : ℝ) + 1)⁻¹| := by
          by_cases ht0 : 0 ≤ t
          · have hsgn : sgn = 1 := by simp [sgn, ht0]
            rw [hsgn, one_mul]
            rw [abs_of_nonneg ht0] at heq
            rw [abs_of_pos (by linarith)]; linarith
          · have hsgn : sgn = -1 := by simp [sgn, ht0]
            rw [hsgn]
            have hlt : t < 0 := not_le.mp ht0
            rw [abs_of_neg hlt] at heq
            rw [abs_of_neg (by linarith)]; linarith
        have hopen : IsOpen {x : ℝ | M < |x|} := isOpen_lt continuous_const continuous_abs
        have h0 : f =ᶠ[𝓝 (t + sgn * ((n : ℝ) + 1)⁻¹)] fun _ => (0 : ℝ) :=
          Filter.eventually_of_mem (hopen.mem_nhds hstr) fun x hx => hsupp x (le_of_lt hx)
        simpa using (hasDerivAt_const _ (0 : ℝ)).congr_of_eventuallyEq h0 |>.deriv
      have h1 : Tendsto (fun n : ℕ => deriv f (t + sgn * ((n : ℝ) + 1)⁻¹))
          atTop (𝓝 (deriv f t)) := (hcont.tendsto t).comp hlim
      have h2 : Tendsto (fun n : ℕ => deriv f (t + sgn * ((n : ℝ) + 1)⁻¹))
          atTop (𝓝 (0 : ℝ)) := by simp_rw [hzero_seq]; exact tendsto_const_nhds
      exact tendsto_nhds_unique h1 h2
  have hEq : ∫ t : ℝ, deriv f t = ∫ t in (-M)..M, deriv f t := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    symm
    exact MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hderiv_supp
  rw [hEq]
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => (hf_cd.differentiable one_ne_zero t).hasDerivAt)
    ((hf_cd.continuous_deriv le_rfl).intervalIntegrable (-M) M)
  rw [hFTC, hsupp M (by rw [abs_of_pos hM_pos]), hsupp (-M) (by rw [abs_neg, abs_of_pos hM_pos]),
    sub_self]

/-- Integration of `pdT F` over `ℝ × ℝ^k` vanishes for smooth compactly supported `F`. -/
lemma integral_pdT_eq_zero {k : ℕ} {F : SlabPoint k → ℝ}
    (hF_cd : ContDiff ℝ (1 : WithTop ℕ∞) F) (hF_cs : HasCompactSupport F) :
    ∫ p : SlabPoint k, pdT F p = 0 := by
  have hcont : Continuous (pdT F) := (hF_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hcs : HasCompactSupport (pdT F) :=
    HasCompactSupport.comp_left (hF_cs.fderiv ℝ)
      (g := fun L : SlabPoint k →L[ℝ] ℝ => L (1, 0)) rfl
  have hInt : Integrable (pdT F) := hcont.integrable_of_hasCompactSupport hcs
  change ∫ p : SlabPoint k, pdT F p ∂(volume.prod volume) = 0
  rw [MeasureTheory.integral_prod_symm _ hInt]
  refine integral_eq_zero_of_ae (.of_forall fun y => ?_)
  let fy : ℝ → ℝ := fun t => F (t, y)
  have hfy_cd : ContDiff ℝ (1 : WithTop ℕ∞) fy :=
    hF_cd.comp (contDiff_id.prodMk contDiff_const)
  have hfy_cs : HasCompactSupport fy := by
    have hsub : Function.support fy ⊆ Prod.fst '' tsupport F :=
      fun t ht => ⟨(t, y), subset_tsupport F ht, rfl⟩
    exact HasCompactSupport.of_support_subset_isCompact (hF_cs.image continuous_fst) hsub
  have hderiv : ∀ t : ℝ, pdT F (t, y) = deriv fy t := fun t => by
    have hd := (hF_cd.differentiable one_ne_zero (t, y)).hasFDerivAt
    have h1 : HasDerivAt (fun s : ℝ => (s, y)) (1, 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
    exact (hd.comp_hasDerivAt t h1).deriv.symm
  simp_rw [hderiv]
  exact integral_deriv_eq_zero_of_hasCompactSupport hfy_cd hfy_cs

/-- Integration of `pdY i F` over `ℝ × ℝ^k` vanishes for smooth compactly supported `F`. -/
lemma integral_pdY_eq_zero {k : ℕ} (i : Fin k) {F : SlabPoint k → ℝ}
    (hF_cd : ContDiff ℝ (1 : WithTop ℕ∞) F) (hF_cs : HasCompactSupport F) :
    ∫ p : SlabPoint k, pdY i F p = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos i).ne'
  have hcont : Continuous (pdY i F) := (hF_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hcs : HasCompactSupport (pdY i F) :=
    HasCompactSupport.comp_left (hF_cs.fderiv ℝ)
      (g := fun L : SlabPoint (n + 1) →L[ℝ] ℝ => L (0, EuclideanSpace.single i 1)) rfl
  have hInt : Integrable (pdY i F) := hcont.integrable_of_hasCompactSupport hcs
  change ∫ p : SlabPoint (n + 1), pdY i F p ∂(volume.prod volume) = 0
  rw [MeasureTheory.integral_prod _ hInt]
  refine integral_eq_zero_of_ae (.of_forall fun t => ?_)
  let e1 := (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).symm
  let e2 : (Fin (n + 1) → ℝ) ≃ᵐ ℝ × (Fin n → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  have hmp1 : MeasurePreserving e1 volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (n + 1))
  have hmp2 : MeasurePreserving e2 volume volume :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  have hmp : MeasurePreserving (e1.trans e2).symm volume volume := (hmp1.trans hmp2).symm
  change ∫ y : Euc (n + 1), pdY i F (t, y) = 0
  rw [← hmp.integral_comp']
  have hInt_slice : Integrable (fun y : Euc (n + 1) => pdY i F (t, y)) := by
    have hcs_y : HasCompactSupport (fun y : Euc (n + 1) => pdY i F (t, y)) := by
      have hsub : Function.support (fun y => pdY i F (t, y)) ⊆ Prod.snd '' tsupport (pdY i F) :=
        fun y hy => ⟨(t, y), subset_tsupport (pdY i F) hy, rfl⟩
      exact HasCompactSupport.of_support_subset_isCompact (hcs.image continuous_snd) hsub
    exact (hcont.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport hcs_y
  have hInt_q : Integrable (fun q : ℝ × (Fin n → ℝ) => pdY i F (t, (e1.trans e2).symm q)) :=
    hmp.integrable_comp_emb (e1.trans e2).symm.measurableEmbedding |>.mpr hInt_slice
  change ∫ q : ℝ × (Fin n → ℝ), pdY i F (t, (e1.trans e2).symm q) ∂(volume.prod volume) = 0
  rw [MeasureTheory.integral_prod_symm _ hInt_q]
  refine integral_eq_zero_of_ae (.of_forall fun y' => ?_)
  let g : ℝ → ℝ := fun s => F (t, (e1.trans e2).symm (s, y'))
  have hline : ∀ s : ℝ, (e1.trans e2).symm (s, y') =
      (e1.trans e2).symm (0, y') + s • EuclideanSpace.single i (1 : ℝ) := by
    intro s
    ext j
    change (i.insertNth s y' : Fin (n + 1) → ℝ) j =
      (i.insertNth (0 : ℝ) y' : Fin (n + 1) → ℝ) j + s * ((Pi.single i (1 : ℝ) : Fin (n + 1) → ℝ) j)
    by_cases hj : j = i
    · subst hj; simp
    · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hj
      simp [Fin.succAbove_ne]
  have hpath_eq : (fun s : ℝ => (t, (e1.trans e2).symm (s, y'))) =
      fun s => (t, (e1.trans e2).symm (0, y') + s • EuclideanSpace.single i (1 : ℝ)) :=
    funext fun s => by rw [hline s]
  have hg_cd : ContDiff ℝ (1 : WithTop ℕ∞) g := by
    have hpath : ContDiff ℝ (1 : WithTop ℕ∞) (fun s : ℝ => (t, (e1.trans e2).symm (s, y'))) := by
      rw [hpath_eq]
      exact contDiff_const.prodMk (contDiff_const.add (contDiff_id.smul contDiff_const))
    exact hF_cd.comp hpath
  have hg_cs : HasCompactSupport g := by
    have hsub : Function.support g ⊆ (fun y : Euc (n + 1) => y i) '' (Prod.snd '' tsupport F) := by
      intro s hs
      refine ⟨(e1.trans e2).symm (s, y'), ⟨(t, (e1.trans e2).symm (s, y')), subset_tsupport F hs, rfl⟩, ?_⟩
      change (i.insertNth s y' : Fin (n + 1) → ℝ) i = s
      simp
    have hcomp : IsCompact ((fun y : Euc (n + 1) => y i) '' (Prod.snd '' tsupport F)) :=
      (hF_cs.image continuous_snd).image (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
    exact HasCompactSupport.of_support_subset_isCompact hcomp hsub
  have hg_deriv : ∀ s : ℝ, pdY i F (t, (e1.trans e2).symm (s, y')) = deriv g s := fun s => by
    have hd := (hF_cd.differentiable one_ne_zero (t, (e1.trans e2).symm (s, y'))).hasFDerivAt
    have hpath : HasDerivAt (fun x : ℝ => (t, (e1.trans e2).symm (x, y')))
        (0, EuclideanSpace.single i (1 : ℝ)) s := by
      rw [hpath_eq]
      have h1 : HasDerivAt (fun x : ℝ => x • EuclideanSpace.single i (1 : ℝ))
          ((1 : ℝ) • EuclideanSpace.single i (1 : ℝ)) s :=
        (hasDerivAt_id s).smul_const (EuclideanSpace.single i (1 : ℝ))
      rw [one_smul] at h1
      exact (hasDerivAt_const s t).prodMk (h1.const_add _)
    exact (hd.comp_hasDerivAt s hpath).deriv.symm
  simp_rw [hg_deriv]
  exact integral_deriv_eq_zero_of_hasCompactSupport hg_cd hg_cs

/-- Squared Euclidean radius `t² + ‖y‖²` on `SlabPoint k = ℝ × ℝ^k`. -/
def rSq {k : ℕ} (p : SlabPoint k) : ℝ :=
  p.1 ^ 2 + ‖p.2‖ ^ 2

lemma rSq_nonneg {k : ℕ} (p : SlabPoint k) : 0 ≤ rSq p :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

lemma rSq_eq_sum {k : ℕ} (p : SlabPoint k) :
    rSq p = p.1 ^ 2 + ∑ i : Fin k, (p.2 i) ^ 2 := by
  simp only [rSq, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]

lemma contDiff_rSq {k : ℕ} : ContDiff ℝ (∞ : WithTop ℕ∞) (rSq (k := k)) := by
  have heq : (rSq (k := k)) = fun p : SlabPoint k => p.1 ^ 2 + ∑ i : Fin k, (p.2 i) ^ 2 := by
    ext p; exact rSq_eq_sum p
  rw [heq]
  refine (contDiff_fst.pow 2).add ?_
  refine ContDiff.sum fun i _ => ?_
  exact (((EuclideanSpace.proj (𝕜 := ℝ) i : Euc k →L[ℝ] ℝ).contDiff).comp contDiff_snd).pow 2

lemma hasDerivAt_comp_pdT {k : ℕ} {f : SlabPoint k → ℝ} {p : SlabPoint k}
    (hf : DifferentiableAt ℝ f p) :
    HasDerivAt (fun s : ℝ => f (s, p.2)) (pdT f p) p.1 :=
  hf.hasFDerivAt.comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))

lemma hasDerivAt_comp_pdY {k : ℕ} (i : Fin k) {f : SlabPoint k → ℝ} {p : SlabPoint k}
    (hf : DifferentiableAt ℝ f p) :
    HasDerivAt (fun s : ℝ => f (p.1, p.2 + s • EuclideanSpace.single i (1 : ℝ))) (pdY i f p) (0 : ℝ) := by
  let path : ℝ → SlabPoint k := fun s => (p.1, p.2 + s • EuclideanSpace.single i (1 : ℝ))
  have hp0 : path 0 = p := by simp [path]
  have hpath : HasDerivAt path (0, EuclideanSpace.single i (1 : ℝ)) (0 : ℝ) := by
    have hsc := (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))
    rw [one_smul] at hsc
    exact (hasDerivAt_const (0 : ℝ) p.1).prodMk (hsc.const_add p.2)
  have hc := (hp0.symm ▸ hf).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hpath
  change HasDerivAt (fun s => f (path s)) ((fderiv ℝ f (path 0)) (0, EuclideanSpace.single i 1)) 0 at hc
  rwa [hp0] at hc

lemma pdT_rSq {k : ℕ} (p : SlabPoint k) : pdT rSq p = 2 * p.1 := by
  have h1 : HasDerivAt (fun s : ℝ => rSq (s, p.2)) (2 * p.1) p.1 := by
    simp only [rSq]; simpa using ((hasDerivAt_id p.1).pow 2).add_const (‖p.2‖ ^ 2)
  have h2 := hasDerivAt_comp_pdT
    ((contDiff_rSq.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).differentiable one_ne_zero p)
  exact h2.unique h1

lemma pdY_rSq {k : ℕ} (i : Fin k) (p : SlabPoint k) : pdY i rSq p = 2 * p.2 i := by
  have h1 : HasDerivAt (fun s : ℝ => rSq (p.1, p.2 + s • EuclideanSpace.single i (1 : ℝ)))
      (2 * p.2 i) (0 : ℝ) := by
    have hrew : (fun s : ℝ => rSq (p.1, p.2 + s • EuclideanSpace.single i (1 : ℝ))) =
        fun s : ℝ => rSq p + 2 * p.2 i * s + s ^ 2 := by
      ext s
      simp only [rSq_eq_sum]
      have hterm : ∀ j : Fin k,
          ((p.2 + s • EuclideanSpace.single i (1 : ℝ)) j) ^ 2 =
            (p.2 j) ^ 2 + if j = i then 2 * p.2 i * s + s ^ 2 else 0 := by
        intro j
        change (p.2 j + s * ((Pi.single i (1 : ℝ) : Fin k → ℝ) j)) ^ 2 = _
        by_cases hj : j = i
        · subst hj; simp; ring
        · simp [hj]
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
    rw [hrew]
    have ha : HasDerivAt (fun s : ℝ => rSq p + 2 * p.2 i * s) (2 * p.2 i) (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 * p.2 i)).const_add (rSq p)
    have hb : HasDerivAt (fun s : ℝ => s ^ 2) 0 (0 : ℝ) := by
      convert (hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ)) using 1
      · ext s; simp [Pi.mul_apply, sq]
      · norm_num
    convert ha.add hb using 1
    ring
  let path : ℝ → SlabPoint k := fun s => (p.1, p.2 + s • EuclideanSpace.single i (1 : ℝ))
  have hp0 : path 0 = p := by simp [path]
  have hd : HasFDerivAt rSq (fderiv ℝ rSq (path 0)) (path 0) :=
    (contDiff_rSq.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).differentiable
      one_ne_zero (path 0) |>.hasFDerivAt
  have hpath : HasDerivAt path (0, EuclideanSpace.single i (1 : ℝ)) (0 : ℝ) := by
    have hsc := (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))
    rw [one_smul] at hsc
    exact (hasDerivAt_const (0 : ℝ) p.1).prodMk (hsc.const_add p.2)
  have h2 : HasDerivAt (fun s : ℝ => rSq (path s)) (pdY i rSq p) (0 : ℝ) := by
    have hc := hd.comp_hasDerivAt (0 : ℝ) hpath
    change HasDerivAt (fun s : ℝ => rSq (path s)) ((fderiv ℝ rSq (path 0)) (0, EuclideanSpace.single i 1)) 0 at hc
    rwa [hp0] at hc
  exact h2.unique h1

/-- Regularized Hardy inequality in `ℝ^{k+1}` (`k ≥ 2`) centered at the origin:
for every `δ > 0` and smooth compactly supported `u : SlabPoint k → ℝ`,
`∫ u² / (r² + δ²) ≤ (2 / (k - 1))² ∫ |∇u|²`. -/
theorem hardy_reg_origin {k : ℕ} (hk : 2 ≤ k) {δ : ℝ} (hδ : 0 < δ)
    {u : SlabPoint k → ℝ} (hu_cd : ContDiff ℝ (∞ : WithTop ℕ∞) u)
    (hu_cs : HasCompactSupport u) :
    ∫ p : SlabPoint k, (u p) ^ 2 / (rSq p + δ ^ 2) ≤
      (2 / ((k : ℝ) - 1)) ^ 2 * ∫ p : SlabPoint k, gradSq u p := by
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hcd1 : ContDiff ℝ (1 : WithTop ℕ∞) u :=
    hu_cd.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)
  let w : SlabPoint k → ℝ := fun p => rSq p + δ ^ 2
  have hw_pos : ∀ p, 0 < w p := fun p => add_pos_of_nonneg_of_pos (rSq_nonneg p) (sq_pos_of_pos hδ)
  have hw_ne : ∀ p, w p ≠ 0 := fun p => (hw_pos p).ne'
  have hw_cd : ContDiff ℝ (1 : WithTop ℕ∞) w :=
    (contDiff_rSq.add contDiff_const).of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)
  let F0 : SlabPoint k → ℝ := fun p => p.1 * (u p) ^ 2 / w p
  let Fi : Fin k → SlabPoint k → ℝ := fun i p => p.2 i * (u p) ^ 2 / w p
  have hF0_cd : ContDiff ℝ (1 : WithTop ℕ∞) F0 :=
    ((contDiff_fst.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).mul
      (hcd1.pow 2)).div hw_cd hw_ne
  have hF0_cs : HasCompactSupport F0 := by
    have hsub : Function.support F0 ⊆ tsupport u := fun p hp =>
      subset_tsupport u (fun hu0 => hp (by simp [F0, hu0]))
    exact HasCompactSupport.of_support_subset_isCompact hu_cs hsub
  have hFi_cd : ∀ i : Fin k, ContDiff ℝ (1 : WithTop ℕ∞) (Fi i) := fun i =>
    (((((EuclideanSpace.proj (𝕜 := ℝ) i : Euc k →L[ℝ] ℝ).contDiff).comp contDiff_snd).of_le
      (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).mul (hcd1.pow 2)).div hw_cd hw_ne
  have hFi_cs : ∀ i : Fin k, HasCompactSupport (Fi i) := fun i => by
    have hsub : Function.support (Fi i) ⊆ tsupport u := fun p hp =>
      subset_tsupport u (fun hu0 => hp (by simp [Fi, hu0]))
    exact HasCompactSupport.of_support_subset_isCompact hu_cs hsub
  have hpdT_F0 : ∀ p, pdT F0 p =
      (1 / w p - 2 * p.1 ^ 2 / (w p) ^ 2) * (u p) ^ 2 +
        2 * p.1 * u p * pdT u p / w p := by
    intro p
    have hu_d := hasDerivAt_comp_pdT (hcd1.differentiable one_ne_zero p)
    have hw_d : HasDerivAt (fun s : ℝ => w (s, p.2)) (2 * p.1) p.1 := by
      have h1 := hasDerivAt_comp_pdT
        ((contDiff_rSq.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).differentiable one_ne_zero p)
      rw [pdT_rSq] at h1; simpa [w] using h1.add_const (δ ^ 2)
    have hsq : HasDerivAt (fun s : ℝ => (u (s, p.2)) ^ 2) (2 * u p * pdT u p) p.1 := by
      convert hu_d.mul hu_d using 1
      · ext s; simp [Pi.mul_apply, sq]
      · ring
    have hnum : HasDerivAt (fun s : ℝ => s * (u (s, p.2)) ^ 2)
        (1 * (u p) ^ 2 + p.1 * (2 * u p * pdT u p)) p.1 :=
      (hasDerivAt_id p.1).mul hsq
    have hq := hnum.div hw_d (hw_ne p)
    have hF0_d := hasDerivAt_comp_pdT (hF0_cd.differentiable one_ne_zero p)
    have heq := hF0_d.unique hq
    rw [heq]; field_simp [hw_ne p]; ring
  have hpdY_Fi : ∀ (i : Fin k) (p : SlabPoint k), pdY i (Fi i) p =
      (1 / w p - 2 * (p.2 i) ^ 2 / (w p) ^ 2) * (u p) ^ 2 +
        2 * p.2 i * u p * pdY i u p / w p := by
    intro i p
    let path : ℝ → SlabPoint k := fun s => (p.1, p.2 + s • EuclideanSpace.single i (1 : ℝ))
    have hp0 : path 0 = p := by simp [path]
    have hcoord : HasDerivAt (fun s : ℝ => (path s).2 i) 1 (0 : ℝ) := by
      have hrew : (fun s : ℝ => (path s).2 i) = fun s : ℝ => p.2 i + s := by
        ext s; change p.2 i + s * ((Pi.single i (1 : ℝ) : Fin k → ℝ) i) = p.2 i + s; simp
      rw [hrew]; simpa using (hasDerivAt_id (0 : ℝ)).const_add (p.2 i)
    have hu_d : HasDerivAt (fun s : ℝ => u (path s)) (pdY i u p) (0 : ℝ) :=
      hasDerivAt_comp_pdY i (hcd1.differentiable one_ne_zero p)
    have hw_d : HasDerivAt (fun s : ℝ => w (path s)) (2 * p.2 i) (0 : ℝ) := by
      have h1 := hasDerivAt_comp_pdY i
        ((contDiff_rSq.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).differentiable one_ne_zero p)
      rw [pdY_rSq] at h1; simpa [w, path] using h1.add_const (δ ^ 2)
    have hsq : HasDerivAt (fun s : ℝ => (u (path s)) ^ 2) (2 * u p * pdY i u p) (0 : ℝ) := by
      convert hu_d.mul hu_d using 1
      · ext s; simp [Pi.mul_apply, sq]
      · simp [hp0]; ring
    have hnum : HasDerivAt (fun s : ℝ => (path s).2 i * (u (path s)) ^ 2)
        (1 * (u p) ^ 2 + p.2 i * (2 * u p * pdY i u p)) (0 : ℝ) := by
      convert hcoord.mul hsq using 1; simp [hp0]
    have hq : HasDerivAt (fun s : ℝ => Fi i (path s))
        (((1 * (u p) ^ 2 + p.2 i * (2 * u p * pdY i u p)) * w p -
          (p.2 i * (u p) ^ 2) * (2 * p.2 i)) / (w p) ^ 2) (0 : ℝ) := by
      convert hnum.div hw_d (by simpa [hp0] using hw_ne p) using 1; simp [hp0]
    have hFi_d : HasDerivAt (fun s : ℝ => Fi i (path s)) (pdY i (Fi i) p) (0 : ℝ) :=
      hasDerivAt_comp_pdY i ((hFi_cd i).differentiable one_ne_zero p)
    rw [hFi_d.unique hq]; field_simp [hw_ne p]; ring
  have hInt_F0 : Integrable (pdT F0) :=
    ((hF0_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.comp_left (hF0_cs.fderiv ℝ)
        (g := fun L : SlabPoint k →L[ℝ] ℝ => L (1, 0)) rfl)
  have hInt_Fi : ∀ i : Fin k, Integrable (pdY i (Fi i)) := fun i =>
    (((hFi_cd i).continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.comp_left ((hFi_cs i).fderiv ℝ)
        (g := fun L : SlabPoint k →L[ℝ] ℝ => L (0, EuclideanSpace.single i 1)) rfl)
  have hInt_sum_Fi : ∀ s : Finset (Fin k), Integrable (fun p => ∑ i ∈ s, pdY i (Fi i) p) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      exact ((hInt_Fi a).add ih).congr (.of_forall fun p => by simp [Finset.sum_insert ha])
  have hdiv_int : Integrable (fun p => pdT F0 p + ∑ i : Fin k, pdY i (Fi i) p) :=
    hInt_F0.add (hInt_sum_Fi Finset.univ)
  have hint_sum_eq : ∀ s : Finset (Fin k),
      ∫ p : SlabPoint k, (∑ i ∈ s, pdY i (Fi i) p) = ∑ i ∈ s, ∫ p : SlabPoint k, pdY i (Fi i) p := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have hrew : (fun p => ∑ i ∈ insert a s, pdY i (Fi i) p) =
          fun p => pdY a (Fi a) p + ∑ i ∈ s, pdY i (Fi i) p := by
        ext p; simp [Finset.sum_insert ha]
      rw [hrew, integral_add (hInt_Fi a) (hInt_sum_Fi s), ih, Finset.sum_insert ha]
  have hdiv_zero : ∫ p : SlabPoint k, (pdT F0 p + ∑ i : Fin k, pdY i (Fi i) p) = 0 := by
    rw [integral_add hInt_F0 (hInt_sum_Fi Finset.univ), hint_sum_eq Finset.univ,
      integral_pdT_eq_zero hF0_cd hF0_cs]
    simp_rw [fun i => integral_pdY_eq_zero i (hFi_cd i) (hFi_cs i)]
    simp
  have hpt : ∀ p : SlabPoint k,
      ((k : ℝ) - 1) / 2 * ((u p) ^ 2 / w p) - (2 / ((k : ℝ) - 1)) * gradSq u p ≤
        pdT F0 p + ∑ i : Fin k, pdY i (Fi i) p := by
    intro p
    rw [hpdT_F0 p]
    simp_rw [hpdY_Fi _ p]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsum_sq : ∑ i : Fin k, 2 * (p.2 i) ^ 2 / (w p) ^ 2 =
        2 * (∑ i : Fin k, (p.2 i) ^ 2) / (w p) ^ 2 := by
      rw [← Finset.sum_div, ← Finset.mul_sum]
    rw [hsum_sq]
    have hcoeff : (1 / w p - 2 * p.1 ^ 2 / (w p) ^ 2) +
        ((k : ℝ) * (1 / w p) - 2 * (∑ i : Fin k, (p.2 i) ^ 2) / (w p) ^ 2) =
        ((k : ℝ) - 1) / w p + 2 * δ ^ 2 / (w p) ^ 2 := by
      have hr : p.1 ^ 2 + ∑ i : Fin k, (p.2 i) ^ 2 = rSq p := (rSq_eq_sum p).symm
      have hw : w p = rSq p + δ ^ 2 := rfl
      field_simp [hw_ne p]
      nlinarith [hr, hw]
    have hdot_sq : (p.1 * pdT u p + ∑ i : Fin k, p.2 i * pdY i u p) ^ 2 ≤
        rSq p * gradSq u p := by
      let a : Fin (k + 1) → ℝ := Fin.cons p.1 (fun i => p.2 i)
      let b : Fin (k + 1) → ℝ := Fin.cons (pdT u p) (fun i => pdY i u p)
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (k + 1))) a b
      simpa [a, b, rSq_eq_sum, gradSq, gradInner, Fin.sum_univ_succ, sq] using hcs
    set dot := p.1 * pdT u p + ∑ i : Fin k, p.2 i * pdY i u p
    have hdot_sum : 2 * p.1 * u p * pdT u p / w p +
        ∑ i : Fin k, 2 * p.2 i * u p * pdY i u p / w p = 2 * u p * dot / w p := by
      rw [← Finset.sum_div]
      have hfactor : ∑ i : Fin k, 2 * p.2 i * u p * pdY i u p =
          2 * u p * ∑ i : Fin k, p.2 i * pdY i u p := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hfactor]
      simp only [dot]
      ring
    have hdot_le : |dot| ≤ Real.sqrt (w p) * Real.sqrt (gradSq u p) := by
      have h1 : dot ^ 2 ≤ w p * gradSq u p :=
        hdot_sq.trans (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right (sq_nonneg δ)) (gradSq_nonneg u p))
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (hw_pos p).le]
      exact Real.sqrt_le_sqrt h1
    have hcross : -((k : ℝ) - 1) / 2 * ((u p) ^ 2 / w p) - (2 / ((k : ℝ) - 1)) * gradSq u p ≤
        2 * u p * dot / w p := by
      have h1 : |2 * u p * dot / w p| ≤ 2 * (|u p| / Real.sqrt (w p)) * Real.sqrt (gradSq u p) := by
        rw [abs_div, abs_of_pos (hw_pos p), abs_mul, abs_mul, abs_of_pos zero_lt_two]
        have hsqrt_pos : 0 < Real.sqrt (w p) := Real.sqrt_pos.mpr (hw_pos p)
        have hmul := mul_le_mul_of_nonneg_left hdot_le (mul_nonneg zero_le_two (abs_nonneg (u p)))
        have hdiv := div_le_div_of_nonneg_right hmul (hw_pos p).le
        have hrew : 2 * |u p| * (Real.sqrt (w p) * Real.sqrt (gradSq u p)) / w p =
            2 * (|u p| / Real.sqrt (w p)) * Real.sqrt (gradSq u p) := by
          have hsq : Real.sqrt (w p) * Real.sqrt (w p) = w p := Real.mul_self_sqrt (hw_pos p).le
          calc 2 * |u p| * (Real.sqrt (w p) * Real.sqrt (gradSq u p)) / w p
              = 2 * |u p| * (Real.sqrt (w p) * Real.sqrt (gradSq u p)) /
                  (Real.sqrt (w p) * Real.sqrt (w p)) := by rw [hsq]
            _ = 2 * (|u p| / Real.sqrt (w p)) * Real.sqrt (gradSq u p) := by
                  field_simp [hsqrt_pos.ne']
        rwa [hrew] at hdiv
      set A := |u p| / Real.sqrt (w p)
      set B := Real.sqrt (gradSq u p)
      set c := ((k : ℝ) - 1) / 2
      have hc_pos : 0 < c := by positivity
      have hamgm : 2 * A * B ≤ c * A ^ 2 + c⁻¹ * B ^ 2 := by
        have hsq : 0 ≤ (Real.sqrt c * A - (Real.sqrt c)⁻¹ * B) ^ 2 := sq_nonneg _
        have hsc : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc_pos).ne'
        have h1' : (Real.sqrt c * A) ^ 2 = c * A ^ 2 := by rw [mul_pow, Real.sq_sqrt hc_pos.le]
        have h2' : ((Real.sqrt c)⁻¹ * B) ^ 2 = c⁻¹ * B ^ 2 := by
          rw [mul_pow, inv_pow, Real.sq_sqrt hc_pos.le]
        have h3' : 2 * (Real.sqrt c * A) * ((Real.sqrt c)⁻¹ * B) = 2 * A * B := by
          field_simp [hsc]
        nlinarith
      have hA2 : A ^ 2 = (u p) ^ 2 / w p := by
        simp only [A, div_pow, sq_abs, Real.sq_sqrt (hw_pos p).le]
      have hB2 : B ^ 2 = gradSq u p := Real.sq_sqrt (gradSq_nonneg u p)
      have hc_inv : c⁻¹ = 2 / ((k : ℝ) - 1) := by simp [c]
      have hneg := neg_abs_le (2 * u p * dot / w p)
      rw [hA2, hB2, hc_inv] at hamgm
      have hneg_c : -((k : ℝ) - 1) / 2 = -c := by simp [c]; ring
      rw [hneg_c]
      linarith
    have hdelta_nn : 0 ≤ 2 * δ ^ 2 / (w p) ^ 2 * (u p) ^ 2 := by positivity
    calc ((k : ℝ) - 1) / 2 * ((u p) ^ 2 / w p) - (2 / ((k : ℝ) - 1)) * gradSq u p
        = ((k : ℝ) - 1) / w p * (u p) ^ 2 +
            (-((k : ℝ) - 1) / 2 * ((u p) ^ 2 / w p) - (2 / ((k : ℝ) - 1)) * gradSq u p) := by ring
      _ ≤ (((k : ℝ) - 1) / w p + 2 * δ ^ 2 / (w p) ^ 2) * (u p) ^ 2 + 2 * u p * dot / w p := by
            nlinarith [hcross, hdelta_nn]
      _ = ((1 / w p - 2 * p.1 ^ 2 / (w p) ^ 2) * (u p) ^ 2 +
            ((k : ℝ) * (1 / w p) - 2 * (∑ i : Fin k, (p.2 i) ^ 2) / (w p) ^ 2) * (u p) ^ 2) +
            (2 * p.1 * u p * pdT u p / w p + ∑ i : Fin k, 2 * p.2 i * u p * pdY i u p / w p) := by
            rw [← hcoeff, hdot_sum]; ring
      _ = (1 / w p - 2 * p.1 ^ 2 / (w p) ^ 2) * (u p) ^ 2 + 2 * p.1 * u p * pdT u p / w p +
            (((k : ℝ) * (1 / w p) - 2 * (∑ i : Fin k, (p.2 i) ^ 2) / (w p) ^ 2) * (u p) ^ 2 +
              ∑ i : Fin k, 2 * p.2 i * u p * pdY i u p / w p) := by ring
  have hInt_lhs1 : Integrable (fun p => (u p) ^ 2 / w p) := by
    have hcont : Continuous (fun p => (u p) ^ 2 / w p) :=
      (hu_cd.continuous.pow 2).div hw_cd.continuous hw_ne
    have hcs : HasCompactSupport (fun p => (u p) ^ 2 / w p) :=
      HasCompactSupport.of_support_subset_isCompact hu_cs fun p hp =>
        subset_tsupport u (fun hu0 => hp (by simp [hu0]))
    exact hcont.integrable_of_hasCompactSupport hcs
  have hInt_g : Integrable (gradSq u) := integrable_gradSq hu_cd hu_cs
  have hInt_lhs : Integrable (fun p =>
      ((k : ℝ) - 1) / 2 * ((u p) ^ 2 / w p) - (2 / ((k : ℝ) - 1)) * gradSq u p) :=
    (hInt_lhs1.const_mul _).sub (hInt_g.const_mul _)
  have hineq := integral_mono hInt_lhs hdiv_int hpt
  rw [hdiv_zero, integral_sub (hInt_lhs1.const_mul _) (hInt_g.const_mul _),
    integral_const_mul, integral_const_mul] at hineq
  have hmul : ((k : ℝ) - 1) / 2 * ∫ p, (u p) ^ 2 / w p ≤
      2 / ((k : ℝ) - 1) * ∫ p, gradSq u p := by linarith
  have hdiv := mul_le_mul_of_nonneg_left hmul (show (0 : ℝ) ≤ 2 / ((k : ℝ) - 1) by positivity)
  have hleft : 2 / ((k : ℝ) - 1) * (((k : ℝ) - 1) / 2 * ∫ p, (u p) ^ 2 / w p) =
      ∫ p, (u p) ^ 2 / w p := by
    field_simp [hk1.ne']
  have hright : 2 / ((k : ℝ) - 1) * (2 / ((k : ℝ) - 1) * ∫ p, gradSq u p) =
      (2 / ((k : ℝ) - 1)) ^ 2 * ∫ p, gradSq u p := by ring
  linarith

/-- Translation invariance of the slab integral on `SlabPoint k = ℝ × ℝ^k`. -/
lemma integral_slab_add_right {k : ℕ} (f : SlabPoint k → ℝ) (p₀ : SlabPoint k) :
    ∫ p : SlabPoint k, f (p + p₀) = ∫ p : SlabPoint k, f p := by
  have hmp : MeasurePreserving (fun p : SlabPoint k => (p.1 + p₀.1, p.2 + p₀.2)) volume volume :=
    (measurePreserving_add_right volume p₀.1).prod
      (measurePreserving_add_right volume p₀.2)
  let e : SlabPoint k ≃ᵐ SlabPoint k :=
    (MeasurableEquiv.addRight p₀.1).prodCongr (MeasurableEquiv.addRight p₀.2)
  exact hmp.integral_comp' (f := e) f

lemma integral_slab_add_left {k : ℕ} (f : SlabPoint k → ℝ) (p₀ : SlabPoint k) :
    ∫ p : SlabPoint k, f (p₀ + p) = ∫ p : SlabPoint k, f p := by
  have hrew : (fun p : SlabPoint k => f (p₀ + p)) = fun p => f (p + p₀) := by
    ext p; rw [add_comm]
  rw [hrew]
  exact integral_slab_add_right f p₀

/-- Translation invariance of `gradSq` on `SlabPoint k`. -/
lemma gradSq_translate {k : ℕ} (p₀ : SlabPoint k) {u : SlabPoint k → ℝ}
    (hu : Differentiable ℝ u) (p : SlabPoint k) :
    gradSq (fun q => u (q + p₀)) p = gradSq u (p + p₀) := by
  have hpdT : pdT (fun q => u (q + p₀)) p = pdT u (p + p₀) := by
    have h1 : HasFDerivAt (fun q : SlabPoint k => q + p₀) (ContinuousLinearMap.id ℝ (SlabPoint k)) p :=
      (hasFDerivAt_id p).add_const p₀
    have hc := (hu (p + p₀)).hasFDerivAt.comp p h1
    change fderiv ℝ (u ∘ fun q => q + p₀) p (1, 0) = fderiv ℝ u (p + p₀) (1, 0)
    rw [hc.fderiv]; rfl
  have hpdY : ∀ i : Fin k, pdY i (fun q => u (q + p₀)) p = pdY i u (p + p₀) := fun i => by
    have h1 : HasFDerivAt (fun q : SlabPoint k => q + p₀) (ContinuousLinearMap.id ℝ (SlabPoint k)) p :=
      (hasFDerivAt_id p).add_const p₀
    have hc := (hu (p + p₀)).hasFDerivAt.comp p h1
    change fderiv ℝ (u ∘ fun q => q + p₀) p (0, EuclideanSpace.single i 1) =
      fderiv ℝ u (p + p₀) (0, EuclideanSpace.single i 1)
    rw [hc.fderiv]; rfl
  simp only [gradSq, gradInner, hpdT, hpdY]

/-- Shifted regularized Hardy inequality centered at any point `p₀ : SlabPoint k`. -/
theorem hardy_reg_shift {k : ℕ} (hk : 2 ≤ k) (p₀ : SlabPoint k) {δ : ℝ} (hδ : 0 < δ)
    {u : SlabPoint k → ℝ} (hu_cd : ContDiff ℝ (∞ : WithTop ℕ∞) u) (hu_cs : HasCompactSupport u) :
    ∫ p : SlabPoint k, (u p) ^ 2 / (rSq (p - p₀) + δ ^ 2) ≤
      (2 / ((k : ℝ) - 1)) ^ 2 * ∫ p : SlabPoint k, gradSq u p := by
  let v : SlabPoint k → ℝ := fun q => u (q + p₀)
  have h0 := hardy_reg_origin hk hδ (u := v) (hu_cd.comp (contDiff_id.add contDiff_const))
    (hu_cs.comp_homeomorph (Homeomorph.addRight p₀))
  have h1 : ∫ q, (v q) ^ 2 / (rSq q + δ ^ 2) = ∫ p, (u p) ^ 2 / (rSq (p - p₀) + δ ^ 2) := by
    simpa [v] using integral_slab_add_right (fun p => (u p) ^ 2 / (rSq (p - p₀) + δ ^ 2)) p₀
  have h2 : ∫ q, gradSq v q = ∫ p, gradSq u p := by
    have heq : (fun q => gradSq v q) = fun q => gradSq u (q + p₀) := funext fun q =>
      gradSq_translate p₀ ((hu_cd.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).differentiable one_ne_zero) q
    rw [heq]; exact integral_slab_add_right (gradSq u) p₀
  rwa [h1, h2] at h0

/-- Poincaré inequality on a Euclidean ball `{p | rSq (p - p₀) < r²}` via regularized Hardy. -/
theorem poincare_euclBall {k : ℕ} (hk : 2 ≤ k) (p₀ : SlabPoint k) {r : ℝ} (hr : 0 < r)
    {w : SlabPoint k → ℝ} (hw_cd : ContDiff ℝ (∞ : WithTop ℕ∞) w)
    (hw_cs : HasCompactSupport w)
    (hw_supp : tsupport w ⊆ {p : SlabPoint k | rSq (p - p₀) < r ^ 2}) :
    ∫ p : SlabPoint k, (w p) ^ 2 ≤
      2 * r ^ 2 * (2 / ((k : ℝ) - 1)) ^ 2 * ∫ p : SlabPoint k, gradSq w p := by
  have hInt_w2 : Integrable (fun p => (w p) ^ 2) :=
    ((hw_cd.continuous.mul hw_cd.continuous).integrable_of_hasCompactSupport
      hw_cs.mul_right).congr (.of_forall fun p => by simp [Pi.mul_apply, sq])
  have hw_pos : ∀ p, 0 < rSq (p - p₀) + r ^ 2 := fun p =>
    add_pos_of_nonneg_of_pos (rSq_nonneg _) (sq_pos_of_pos hr)
  have hInt_hardy : Integrable (fun p => (w p) ^ 2 / (rSq (p - p₀) + r ^ 2)) := by
    have hc : Continuous (fun p => (w p) ^ 2 / (rSq (p - p₀) + r ^ 2)) :=
      (hw_cd.continuous.pow 2).div
        ((contDiff_rSq.continuous.comp (continuous_id.sub continuous_const)).add continuous_const)
        (fun p => (hw_pos p).ne')
    exact hc.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hw_cs fun p hp =>
        subset_tsupport w fun h0 => hp (by simp [h0]))
  have hpt : ∀ p : SlabPoint k,
      (w p) ^ 2 ≤ (2 * r ^ 2) * ((w p) ^ 2 / (rSq (p - p₀) + r ^ 2)) := by
    intro p
    by_cases h0 : w p = 0
    · simp [h0]
    · have hmem : rSq (p - p₀) < r ^ 2 := hw_supp (subset_tsupport w h0)
      have hden : rSq (p - p₀) + r ^ 2 ≤ 2 * r ^ 2 := by linarith
      have hdiv : 1 ≤ (2 * r ^ 2) / (rSq (p - p₀) + r ^ 2) :=
        (one_le_div (hw_pos p)).mpr hden
      calc (w p) ^ 2 = 1 * (w p) ^ 2 := (one_mul _).symm
        _ ≤ ((2 * r ^ 2) / (rSq (p - p₀) + r ^ 2)) * (w p) ^ 2 :=
            mul_le_mul_of_nonneg_right hdiv (sq_nonneg _)
        _ = (2 * r ^ 2) * ((w p) ^ 2 / (rSq (p - p₀) + r ^ 2)) := by ring
  calc ∫ p : SlabPoint k, (w p) ^ 2
      ≤ ∫ p : SlabPoint k, (2 * r ^ 2) * ((w p) ^ 2 / (rSq (p - p₀) + r ^ 2)) :=
        integral_mono hInt_w2 (hInt_hardy.const_mul _) hpt
    _ = (2 * r ^ 2) * ∫ p : SlabPoint k, (w p) ^ 2 / (rSq (p - p₀) + r ^ 2) :=
        integral_const_mul _ _
    _ ≤ (2 * r ^ 2) * ((2 / ((k : ℝ) - 1)) ^ 2 * ∫ p : SlabPoint k, gradSq w p) :=
        mul_le_mul_of_nonneg_left (hardy_reg_shift hk p₀ hr hw_cd hw_cs) (by positivity)
    _ = 2 * r ^ 2 * (2 / ((k : ℝ) - 1)) ^ 2 * ∫ p : SlabPoint k, gradSq w p := by ring

/-! ## 3. Affine scaling of integrals and trace `L²` bound -/

/-- Horizontal integral change of variables `y ↦ z + ρ • y` (`ρ > 0`). -/
lemma integral_euc_affine {k : ℕ} (z : Euc k) {ρ : ℝ} (hρ : 0 < ρ) (f : Euc k → ℝ) :
    ∫ y : Euc k, f (z + ρ • y) = ρ ^ (-(k : ℤ)) * ∫ y : Euc k, f y := by
  have h1 : ∫ y : Euc k, f (z + ρ • y) = ∫ y : Euc k, (fun x => f (z + x)) (ρ • y) := rfl
  rw [h1, Measure.integral_comp_smul_of_nonneg (μ := volume) (f := fun x => f (z + x)) ρ]
  · have hdim : Module.finrank ℝ (Euc k) = k := finrank_euclideanSpace_fin
    rw [hdim, integral_add_left_eq_self f z, smul_eq_mul, zpow_neg, zpow_natCast]
  · exact hρ.le

/-- Full slab integral change of variables `(t, y) ↦ (a + ρ * t, z + ρ • y)` (`ρ > 0`). -/
lemma integral_slab_affine {k : ℕ} (a : ℝ) (z : Euc k) {ρ : ℝ} (hρ : 0 < ρ)
    (f : SlabPoint k → ℝ) :
    ∫ p : SlabPoint k, f (a + ρ * p.1, z + ρ • p.2) =
      ρ ^ (-((k + 1 : ℕ) : ℤ)) * ∫ p : SlabPoint k, f p := by
  have hrew : (fun p : SlabPoint k => f (a + ρ * p.1, z + ρ • p.2)) =
      fun p : SlabPoint k => (fun q : SlabPoint k => f ((a, z) + q)) (ρ • p) := by
    ext ⟨t, y⟩; rfl
  rw [hrew]
  have : (volume : Measure (SlabPoint k)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure volume volume
  rw [Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure (SlabPoint k)))
    (f := fun q : SlabPoint k => f ((a, z) + q)) ρ]
  · have hdim : Module.finrank ℝ (SlabPoint k) = k + 1 := by
      rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin, add_comm]
    rw [hdim, integral_slab_add_left f (a, z), smul_eq_mul, zpow_neg, zpow_natCast]
  · exact hρ.le

/-- Gradient squared under rescaling `v(t, y) = u(a + ρ * t, z + ρ • y)`. -/
lemma gradSq_affine {k : ℕ} (a : ℝ) (z : Euc k) (ρ : ℝ) {u : SlabPoint k → ℝ}
    (hu : Differentiable ℝ u) (p : SlabPoint k) :
    gradSq (fun q : SlabPoint k => u (a + ρ * q.1, z + ρ • q.2)) p =
      ρ ^ 2 * gradSq u (a + ρ * p.1, z + ρ • p.2) := by
  let Φ : SlabPoint k → SlabPoint k := fun q => (a, z) + ρ • q
  have hΦ : HasFDerivAt Φ (ρ • ContinuousLinearMap.id ℝ (SlabPoint k)) p :=
    ((hasFDerivAt_id p).const_smul ρ).const_add (a, z)
  have hc := (hu (Φ p)).hasFDerivAt.comp p hΦ
  have hpdT : pdT (u ∘ Φ) p = ρ * pdT u (Φ p) := by
    change fderiv ℝ (u ∘ Φ) p (1, 0) = ρ * fderiv ℝ u (Φ p) (1, 0)
    rw [hc.fderiv]
    change (fderiv ℝ u (Φ p)) (ρ • ((1 : ℝ), (0 : Euc k))) = _
    rw [map_smul, smul_eq_mul]
  have hpdY : ∀ i : Fin k, pdY i (u ∘ Φ) p = ρ * pdY i u (Φ p) := fun i => by
    change fderiv ℝ (u ∘ Φ) p (0, EuclideanSpace.single i 1) =
      ρ * fderiv ℝ u (Φ p) (0, EuclideanSpace.single i 1)
    rw [hc.fderiv]
    change (fderiv ℝ u (Φ p)) (ρ • ((0 : ℝ), EuclideanSpace.single i (1 : ℝ))) = _
    rw [map_smul, smul_eq_mul]
  change gradSq (u ∘ Φ) p = ρ ^ 2 * gradSq u (Φ p)
  simp only [gradSq, gradInner, hpdT, hpdY]
  rw [mul_add, Finset.mul_sum]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun i _ => by ring

/-- Integral of `gradSq` under `v(t, y) = u(a + ρ * t, z + ρ • y)` for `k ≥ 2`, `ρ > 0`. -/
lemma integral_gradSq_affine {k : ℕ} (hk : 2 ≤ k) (a : ℝ) (z : Euc k) {ρ : ℝ} (hρ : 0 < ρ)
    {u : SlabPoint k → ℝ} (hu : Differentiable ℝ u) :
    ∫ p : SlabPoint k, gradSq (fun q => u (a + ρ * q.1, z + ρ • q.2)) p =
      ρ ^ (-((k - 1 : ℕ) : ℤ)) * ∫ p : SlabPoint k, gradSq u p := by
  have heq : (fun p : SlabPoint k => gradSq (fun q => u (a + ρ * q.1, z + ρ • q.2)) p) =
      fun p : SlabPoint k => ρ ^ 2 * gradSq u (a + ρ * p.1, z + ρ • p.2) := by
    ext p; exact gradSq_affine a z ρ hu p
  rw [heq, integral_const_mul, integral_slab_affine a z hρ (gradSq u), ← mul_assoc]
  congr 1
  rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast]
  have hk2 : k - 1 + 2 = k + 1 := by omega
  have hpow : ρ ^ (k + 1) = ρ ^ (k - 1) * ρ ^ 2 := by rw [← pow_add, hk2]
  rw [hpow]
  field_simp [hρ.ne']

/-- Trace `L²` constant `C_tr(k) = 2 + 6 * (2 / (k - 1))²`. -/
def traceL2Const (k : ℕ) : ℝ :=
  2 + 6 * (2 / ((k : ℝ) - 1)) ^ 2

lemma traceL2Const_pos (k : ℕ) : 0 < traceL2Const k := by
  unfold traceL2Const; positivity

/-- Unit-ball horizontal trace `L²` estimate controlled by `∫ |∇u|²` via Hardy's inequality (`k ≥ 2`). -/
theorem trace_L2_unitBall_le_gradSq {k : ℕ} (hk : 2 ≤ k)
    {u : SlabPoint k → ℝ} (hu_cd : ContDiff ℝ (∞ : WithTop ℕ∞) u)
    (hu_cs : HasCompactSupport u) :
    ∫ y in Metric.ball (0 : Euc k) 1, (u (0, y)) ^ 2 ≤
      traceL2Const k * ∫ p : SlabPoint k, gradSq u p := by
  have hcd1 : ContDiff ℝ (1 : WithTop ℕ∞) u :=
    hu_cd.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)
  have hcont_t : Continuous (pdT u) :=
    (hcd1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hpt : ∀ y : Euc k,
      (u (0, y)) ^ 2 ≤ ∫ t in Set.Ioo (0 : ℝ) 1, (2 * (pdT u (t, y)) ^ 2 + 2 * (u (t, y)) ^ 2) := by
    intro y
    let g : ℝ → ℝ := fun t => (1 - t) * u (t, y)
    have hdg : ∀ t : ℝ, HasDerivAt g ((1 - t) * pdT u (t, y) - u (t, y)) t := fun t => by
      have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
      have hpath : HasDerivAt (fun s : ℝ => (s, y)) (1, 0) t :=
        (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
      have h2 : HasDerivAt (fun s : ℝ => u (s, y)) (pdT u (t, y)) t :=
        (hcd1.differentiable one_ne_zero (t, y)).hasFDerivAt.comp_hasDerivAt t hpath
      convert h1.mul h2 using 1
      ring
    let h : ℝ → ℝ := fun t => (1 - t) * pdT u (t, y) - u (t, y)
    have hh_cont : Continuous h :=
      ((continuous_const.sub continuous_id).mul (hcont_t.comp (continuous_id.prodMk continuous_const))).sub
        (hu_cd.continuous.comp (continuous_id.prodMk continuous_const))
    have hFTC : ∫ t in (0 : ℝ)..1, h t = -u (0, y) := by
      have := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hdg t)
        (hh_cont.intervalIntegrable 0 1)
      simpa [g] using this
    have hCS : (∫ t in (0 : ℝ)..1, h t) ^ 2 ≤ ∫ t in (0 : ℝ)..1, (h t) ^ 2 := by
      set m := ∫ t in (0 : ℝ)..1, h t
      have hnn : 0 ≤ ∫ t in (0 : ℝ)..1, (h t - m) ^ 2 :=
        intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
      have hi1 : IntervalIntegrable (fun t => (h t) ^ 2) volume 0 1 :=
        (hh_cont.pow 2).intervalIntegrable 0 1
      have hi2 : IntervalIntegrable (fun t => 2 * m * h t) volume 0 1 :=
        (continuous_const.mul hh_cont).intervalIntegrable 0 1
      have hi3 : IntervalIntegrable (fun _ : ℝ => m ^ 2) volume 0 1 :=
        continuous_const.intervalIntegrable 0 1
      have hrew : (fun t => (h t - m) ^ 2) = fun t => (h t) ^ 2 - 2 * m * h t + m ^ 2 := by
        ext t; ring
      rw [hrew, intervalIntegral.integral_add (hi1.sub hi2) hi3,
        intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const] at hnn
      simp only [sub_zero, one_smul] at hnn
      nlinarith
    have hbd : ∫ t in (0 : ℝ)..1, (h t) ^ 2 ≤
        ∫ t in (0 : ℝ)..1, (2 * (pdT u (t, y)) ^ 2 + 2 * (u (t, y)) ^ 2) := by
      refine intervalIntegral.integral_mono_on zero_le_one ((hh_cont.pow 2).intervalIntegrable 0 1) ?_ ?_
      · exact (((continuous_const.mul ((hcont_t.comp (continuous_id.prodMk continuous_const)).pow 2)).add
          (continuous_const.mul ((hu_cd.continuous.comp (continuous_id.prodMk continuous_const)).pow 2)))).intervalIntegrable 0 1
      · intro t ht
        have h1t : (1 - t) ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
        have hsq : ((1 - t) * pdT u (t, y) - u (t, y)) ^ 2 ≤
            2 * ((1 - t) * pdT u (t, y)) ^ 2 + 2 * (u (t, y)) ^ 2 := by
          nlinarith [sq_nonneg ((1 - t) * pdT u (t, y) + u (t, y))]
        have h2 : ((1 - t) * pdT u (t, y)) ^ 2 ≤ (pdT u (t, y)) ^ 2 := by
          rw [mul_pow]; nlinarith [sq_nonneg (pdT u (t, y))]
        dsimp only [h]
        linarith
    have hIoo : ∫ t in (0 : ℝ)..1, (2 * (pdT u (t, y)) ^ 2 + 2 * (u (t, y)) ^ 2) =
        ∫ t in Set.Ioo (0 : ℝ) 1, (2 * (pdT u (t, y)) ^ 2 + 2 * (u (t, y)) ^ 2) := by
      rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    rw [← hIoo]
    calc (u (0, y)) ^ 2 = (-u (0, y)) ^ 2 := by ring
      _ = (∫ t in (0 : ℝ)..1, h t) ^ 2 := by rw [hFTC]
      _ ≤ ∫ t in (0 : ℝ)..1, (h t) ^ 2 := hCS
      _ ≤ ∫ t in (0 : ℝ)..1, (2 * (pdT u (t, y)) ^ 2 + 2 * (u (t, y)) ^ 2) := hbd
  have hInt_slice : IntegrableOn (fun y : Euc k => (u (0, y)) ^ 2) (Metric.ball 0 1) := by
    have hcont : Continuous (fun y : Euc k => (u (0, y)) ^ 2) :=
      (hu_cd.continuous.comp (continuous_const.prodMk continuous_id)).pow 2
    exact (hcont.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Euc k) 1)).mono_set
      Metric.ball_subset_closedBall
  have hInt_box : IntegrableOn (fun p : SlabPoint k => 2 * (pdT u p) ^ 2 + 2 * (u p) ^ 2)
      (Set.Ioo (0 : ℝ) 1 ×ˢ Metric.ball (0 : Euc k) 1) := by
    have hcont : Continuous (fun p : SlabPoint k => 2 * (pdT u p) ^ 2 + 2 * (u p) ^ 2) :=
      (continuous_const.mul (hcont_t.pow 2)).add (continuous_const.mul (hu_cd.continuous.pow 2))
    exact (hcont.continuousOn.integrableOn_compact
      (isCompact_Icc.prod (isCompact_closedBall (0 : Euc k) 1))).mono_set
      (Set.prod_mono Set.Ioo_subset_Icc_self Metric.ball_subset_closedBall)
  have hFub : ∫ y in Metric.ball (0 : Euc k) 1,
      ∫ t in Set.Ioo (0 : ℝ) 1, (2 * (pdT u (t, y)) ^ 2 + 2 * (u (t, y)) ^ 2) =
      ∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Metric.ball (0 : Euc k) 1,
        (2 * (pdT u p) ^ 2 + 2 * (u p) ^ 2) := by
    have hInt_prod : Integrable (fun p : SlabPoint k => 2 * (pdT u p) ^ 2 + 2 * (u p) ^ 2)
        ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Metric.ball (0 : Euc k) 1))) := by
      rw [Measure.prod_restrict]; exact hInt_box
    change _ = ∫ p : SlabPoint k, (2 * (pdT u p) ^ 2 + 2 * (u p) ^ 2)
      ∂((volume.prod volume).restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Metric.ball (0 : Euc k) 1))
    rw [← Measure.prod_restrict]
    exact (MeasureTheory.integral_prod_symm _ hInt_prod).symm
  have hstep1 : ∫ y in Metric.ball (0 : Euc k) 1, (u (0, y)) ^ 2 ≤
      ∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Metric.ball (0 : Euc k) 1,
        (2 * (pdT u p) ^ 2 + 2 * (u p) ^ 2) := by
    rw [← hFub]
    refine setIntegral_mono_on hInt_slice ?_ measurableSet_ball (fun y _ => hpt y)
    have hInt_prod : Integrable (fun p : SlabPoint k => 2 * (pdT u p) ^ 2 + 2 * (u p) ^ 2)
        ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Metric.ball (0 : Euc k) 1))) := by
      rw [Measure.prod_restrict]; exact hInt_box
    exact hInt_prod.integral_prod_right
  have hInt_hardy : Integrable (fun p : SlabPoint k => (u p) ^ 2 / (rSq p + 1 ^ 2)) := by
    have hc : Continuous (fun p : SlabPoint k => (u p) ^ 2 / (rSq p + 1 ^ 2)) :=
      (hu_cd.continuous.pow 2).div (contDiff_rSq.continuous.add continuous_const)
        (fun p => (add_pos_of_nonneg_of_pos (rSq_nonneg p) (by positivity)).ne')
    exact hc.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hu_cs fun p hp =>
        subset_tsupport u fun h0 => hp (by simp [h0]))
  have hInt_dom : Integrable (fun p : SlabPoint k =>
      2 * gradSq u p + 6 * ((u p) ^ 2 / (rSq p + 1 ^ 2))) :=
    ((integrable_gradSq hu_cd hu_cs).const_mul 2).add (hInt_hardy.const_mul 6)
  have hbox_le : ∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Metric.ball (0 : Euc k) 1,
      (2 * (pdT u p) ^ 2 + 2 * (u p) ^ 2) ≤
      ∫ p : SlabPoint k, (2 * gradSq u p + 6 * ((u p) ^ 2 / (rSq p + 1 ^ 2))) := by
    have hmono1 : ∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Metric.ball (0 : Euc k) 1,
        (2 * (pdT u p) ^ 2 + 2 * (u p) ^ 2) ≤
        ∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Metric.ball (0 : Euc k) 1,
          (2 * gradSq u p + 6 * ((u p) ^ 2 / (rSq p + 1 ^ 2))) := by
      refine setIntegral_mono_on hInt_box hInt_dom.integrableOn
        (measurableSet_Ioo.prod measurableSet_ball) fun p hp => ?_
      have h1 : (pdT u p) ^ 2 ≤ gradSq u p := by
        simp only [gradSq, gradInner, sq]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
      have ht1 : p.1 ^ 2 ≤ 1 := by nlinarith [hp.1.1, hp.1.2]
      have hy1 : ‖p.2‖ ^ 2 ≤ 1 := by
        have hlt : ‖p.2‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hp.2
        nlinarith [norm_nonneg p.2]
      have hr3 : rSq p + 1 ^ 2 ≤ 3 := by simp only [rSq]; linarith
      have hpos : 0 < rSq p + 1 ^ 2 := add_pos_of_nonneg_of_pos (rSq_nonneg p) (by positivity)
      have h2 : (u p) ^ 2 ≤ 3 * ((u p) ^ 2 / (rSq p + 1 ^ 2)) := by
        have hdiv : 1 ≤ 3 / (rSq p + 1 ^ 2) := (one_le_div hpos).mpr hr3
        calc (u p) ^ 2 = 1 * (u p) ^ 2 := (one_mul _).symm
          _ ≤ (3 / (rSq p + 1 ^ 2)) * (u p) ^ 2 := mul_le_mul_of_nonneg_right hdiv (sq_nonneg _)
          _ = 3 * ((u p) ^ 2 / (rSq p + 1 ^ 2)) := by ring
      linarith
    have hmono2 : ∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ Metric.ball (0 : Euc k) 1,
        (2 * gradSq u p + 6 * ((u p) ^ 2 / (rSq p + 1 ^ 2))) ≤
        ∫ p : SlabPoint k, (2 * gradSq u p + 6 * ((u p) ^ 2 / (rSq p + 1 ^ 2))) :=
      setIntegral_le_integral hInt_dom (.of_forall fun p =>
        add_nonneg (mul_nonneg zero_le_two (gradSq_nonneg u p))
          (mul_nonneg (by norm_num) (div_nonneg (sq_nonneg _) (by linarith [rSq_nonneg p]))))
    exact hmono1.trans hmono2
  have hhardy := hardy_reg_origin hk zero_lt_one hu_cd hu_cs
  calc ∫ y in Metric.ball (0 : Euc k) 1, (u (0, y)) ^ 2
      ≤ ∫ p : SlabPoint k, (2 * gradSq u p + 6 * ((u p) ^ 2 / (rSq p + 1 ^ 2))) :=
        hstep1.trans hbox_le
    _ = 2 * (∫ p, gradSq u p) + 6 * (∫ p, (u p) ^ 2 / (rSq p + 1 ^ 2)) := by
        rw [integral_add ((integrable_gradSq hu_cd hu_cs).const_mul 2) (hInt_hardy.const_mul 6),
          integral_const_mul, integral_const_mul]
    _ ≤ 2 * (∫ p, gradSq u p) + 6 * ((2 / ((k : ℝ) - 1)) ^ 2 * ∫ p, gradSq u p) := by
        linarith
    _ = traceL2Const k * ∫ p, gradSq u p := by unfold traceL2Const; ring

/-- Scaled horizontal trace `L²` bound on `Metric.ball z ρ` at height `a`:
`∫_{B(z, ρ)} u(a, y)² dy ≤ traceL2Const k * ρ * ∫ |∇u|²`. -/
theorem trace_L2_ball_le_gradSq {k : ℕ} (hk : 2 ≤ k) (a : ℝ) (z : Euc k) {ρ : ℝ} (hρ : 0 < ρ)
    {u : SlabPoint k → ℝ} (hu_cd : ContDiff ℝ (∞ : WithTop ℕ∞) u)
    (hu_cs : HasCompactSupport u) :
    ∫ y in Metric.ball z ρ, (u (a, y)) ^ 2 ≤
      traceL2Const k * ρ * ∫ p : SlabPoint k, gradSq u p := by
  let v : SlabPoint k → ℝ := fun p => u (a + ρ * p.1, z + ρ • p.2)
  have hv_cd : ContDiff ℝ (∞ : WithTop ℕ∞) v :=
    hu_cd.comp ((contDiff_const.add (contDiff_const.mul contDiff_fst)).prodMk
      (contDiff_const.add (contDiff_snd.const_smul ρ)))
  have hv_cs : HasCompactSupport v := by
    let Φ : SlabPoint k ≃ₜ SlabPoint k :=
      (Homeomorph.smulOfNeZero ρ hρ.ne').trans (Homeomorph.addLeft (a, z))
    exact hu_cs.comp_homeomorph Φ
  have h0 := trace_L2_unitBall_le_gradSq hk hv_cd hv_cs
  have hLHS : ∫ y in Metric.ball (0 : Euc k) 1, (v (0, y)) ^ 2 =
      ρ ^ (-(k : ℤ)) * ∫ y in Metric.ball z ρ, (u (a, y)) ^ 2 := by
    rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
    have hpre : ∀ y : Euc k,
        (Metric.ball (0 : Euc k) 1).indicator (fun y => (v (0, y)) ^ 2) y =
          (Metric.ball z ρ).indicator (fun x => (u (a, x)) ^ 2) (z + ρ • y) := by
      intro y
      have hiff : y ∈ Metric.ball (0 : Euc k) 1 ↔ z + ρ • y ∈ Metric.ball z ρ := by
        simp only [Metric.mem_ball, dist_eq_norm, sub_zero, add_sub_cancel_left,
          norm_smul, Real.norm_of_nonneg hρ.le]
        constructor
        · intro h; calc ρ * ‖y‖ < ρ * 1 := mul_lt_mul_of_pos_left h hρ
            _ = ρ := mul_one ρ
        · intro h; nlinarith
      by_cases hy : y ∈ Metric.ball (0 : Euc k) 1
      · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (hiff.mp hy)]
        simp [v]
      · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (mt hiff.mpr hy)]
    simp_rw [hpre]
    exact integral_euc_affine z hρ _
  have hdiff : Differentiable ℝ u :=
    (hu_cd.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).differentiable one_ne_zero
  have hRHS := integral_gradSq_affine hk a z hρ hdiff
  rw [hLHS, hRHS] at h0
  have hmul := mul_le_mul_of_nonneg_left h0 (pow_nonneg hρ.le k)
  have hL : ρ ^ k * (ρ ^ (-(k : ℤ)) * ∫ y in Metric.ball z ρ, (u (a, y)) ^ 2) =
      ∫ y in Metric.ball z ρ, (u (a, y)) ^ 2 := by
    rw [← mul_assoc, zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero k hρ.ne'), one_mul]
  have hR : ρ ^ k * (traceL2Const k * (ρ ^ (-((k - 1 : ℕ) : ℤ)) * ∫ p, gradSq u p)) =
      traceL2Const k * ρ * ∫ p, gradSq u p := by
    rw [zpow_neg, zpow_natCast]
    have hk1 : k - 1 + 1 = k := by omega
    have hpow : ρ ^ k = ρ ^ (k - 1) * ρ := by rw [← pow_succ, hk1]
    rw [hpow]
    field_simp [hρ.ne']
  linarith

/-- Volume of `Metric.ball z ρ` in `Euc k` equals `ρ^k * unitBallVol k`. -/
lemma volume_ball_toReal {k : ℕ} (z : Euc k) {ρ : ℝ} (hρ : 0 < ρ) :
    (volume (Metric.ball z ρ)).toReal = ρ ^ k * unitBallVol k := by
  have htrans : Metric.ball z ρ = (fun x : Euc k => (-z) + x) ⁻¹' Metric.ball (0 : Euc k) ρ := by
    ext x
    simp only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm, sub_zero]
    rw [show -z + x = x - z by abel]
  have hscale : Metric.ball (0 : Euc k) ρ = ρ • Metric.ball (0 : Euc k) 1 := by
    ext x
    simp only [Set.mem_smul_set, Metric.mem_ball, dist_eq_norm, sub_zero]
    constructor
    · intro hx
      refine ⟨ρ⁻¹ • x, ?_, smul_inv_smul₀ hρ.ne' x⟩
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le)]
      exact (inv_mul_lt_one₀ hρ).mpr hx
    · rintro ⟨y, hy, rfl⟩
      rw [norm_smul, Real.norm_of_nonneg hρ.le]
      calc ρ * ‖y‖ < ρ * 1 := mul_lt_mul_of_pos_left hy hρ
        _ = ρ := mul_one ρ
  rw [htrans, measure_preimage_add, hscale, Measure.addHaar_smul_of_nonneg volume hρ.le]
  have hdim : Module.finrank ℝ (Euc k) = k := finrank_euclideanSpace_fin
  rw [hdim, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hρ.le k)]
  rfl

/-- Cauchy–Schwarz on `Metric.ball z ρ` combined with `trace_L2_ball_le_gradSq`. -/
lemma abs_integral_mul_trace_le {k : ℕ} (hk : 2 ≤ k) (a : ℝ) (z : Euc k) {ρ : ℝ} (hρ : 0 < ρ)
    {f : Euc k → ℝ} {M : ℝ} (hM : 0 ≤ M)
    {u : SlabPoint k → ℝ} (hu_cd : ContDiff ℝ (∞ : WithTop ℕ∞) u)
    (hu_cs : HasCompactSupport u)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Metric.ball z ρ)))
    (hf_bd : ∀ y ∈ Metric.ball z ρ, |f y| ≤ M) :
    (∫ y in Metric.ball z ρ, f y * u (a, y)) ^ 2 ≤
      M ^ 2 * (unitBallVol k * traceL2Const k) * ρ ^ (k + 1) * ∫ p : SlabPoint k, gradSq u p := by
  have hInt_u2 : IntegrableOn (fun y : Euc k => (u (a, y)) ^ 2) (Metric.ball z ρ) := by
    have hc : Continuous (fun y : Euc k => (u (a, y)) ^ 2) :=
      (hu_cd.continuous.comp (continuous_const.prodMk continuous_id)).pow 2
    exact (hc.continuousOn.integrableOn_compact (isCompact_closedBall z ρ)).mono_set
      Metric.ball_subset_closedBall
  have hInt_abs_u : IntegrableOn (fun y : Euc k => |u (a, y)|) (Metric.ball z ρ) := by
    have hc : Continuous (fun y : Euc k => |u (a, y)|) :=
      (hu_cd.continuous.comp (continuous_const.prodMk continuous_id)).abs
    exact (hc.continuousOn.integrableOn_compact (isCompact_closedBall z ρ)).mono_set
      Metric.ball_subset_closedBall
  have hInt_fu : IntegrableOn (fun y : Euc k => f y * u (a, y)) (Metric.ball z ρ) := by
    refine Integrable.mono' (hInt_abs_u.const_mul M)
      (hf_meas.mul (hu_cd.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hf_bd y hy) (abs_nonneg _)
  have hvol_fin : volume (Metric.ball z ρ) ≠ ⊤ := measure_ball_lt_top.ne
  have h1 : |∫ y in Metric.ball z ρ, f y * u (a, y)| ≤ M * ∫ y in Metric.ball z ρ, |u (a, y)| := by
    calc |∫ y in Metric.ball z ρ, f y * u (a, y)|
        ≤ ∫ y in Metric.ball z ρ, |f y * u (a, y)| := abs_integral_le_integral_abs
      _ ≤ ∫ y in Metric.ball z ρ, M * |u (a, y)| := by
          refine setIntegral_mono_on hInt_fu.norm (hInt_abs_u.const_mul M) measurableSet_ball
            fun y hy => ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hf_bd y hy) (abs_nonneg _)
      _ = M * ∫ y in Metric.ball z ρ, |u (a, y)| := integral_const_mul _ _
  have hCS : (∫ y in Metric.ball z ρ, |u (a, y)|) ^ 2 ≤
      (volume (Metric.ball z ρ)).toReal * ∫ y in Metric.ball z ρ, (u (a, y)) ^ 2 := by
    set V := (volume (Metric.ball z ρ)).toReal
    have hV_pos : 0 < V := ENNReal.toReal_pos (Metric.measure_ball_pos volume z hρ).ne' hvol_fin
    set m := (∫ y in Metric.ball z ρ, |u (a, y)|) / V
    have hnn : 0 ≤ ∫ y in Metric.ball z ρ, (|u (a, y)| - m) ^ 2 :=
      setIntegral_nonneg measurableSet_ball fun _ _ => sq_nonneg _
    have hi1 : IntegrableOn (fun y : Euc k => |u (a, y)| ^ 2) (Metric.ball z ρ) := by
      simpa [sq_abs] using hInt_u2
    have hi2 : IntegrableOn (fun y : Euc k => 2 * m * |u (a, y)|) (Metric.ball z ρ) :=
      hInt_abs_u.const_mul _
    have hi12 : IntegrableOn (fun y : Euc k => |u (a, y)| ^ 2 - 2 * m * |u (a, y)|) (Metric.ball z ρ) :=
      hi1.sub hi2
    have hi3 : IntegrableOn (fun _ : Euc k => m ^ 2) (Metric.ball z ρ) :=
      integrableOn_const (hs := measure_ball_lt_top.ne)
    have hrew : (fun y : Euc k => (|u (a, y)| - m) ^ 2) =
        fun y => (|u (a, y)| ^ 2 - 2 * m * |u (a, y)|) + m ^ 2 := by ext y; ring
    rw [hrew, integral_add hi12 hi3, integral_sub hi1 hi2,
      integral_const_mul, setIntegral_const, smul_eq_mul] at hnn
    simp_rw [sq_abs] at hnn
    have hV_eq : volume.real (Metric.ball z ρ) = V := rfl
    rw [hV_eq] at hnn
    have hsimp : -2 * m * (∫ y in Metric.ball z ρ, |u (a, y)|) + V * m ^ 2 =
        -((∫ y in Metric.ball z ρ, |u (a, y)|) ^ 2 / V) := by
      simp only [m]; field_simp [hV_pos.ne']; ring
    have hsub : (∫ y in Metric.ball z ρ, |u (a, y)|) ^ 2 / V ≤
        ∫ y in Metric.ball z ρ, (u (a, y)) ^ 2 := by linarith
    have hmul := (div_le_iff₀ hV_pos).mp hsub
    linarith
  have htr := trace_L2_ball_le_gradSq hk a z hρ hu_cd hu_cs
  have hvol := volume_ball_toReal z hρ
  have h1sq : (∫ y in Metric.ball z ρ, f y * u (a, y)) ^ 2 ≤
      M ^ 2 * (∫ y in Metric.ball z ρ, |u (a, y)|) ^ 2 := by
    have hnn : 0 ≤ M * ∫ y in Metric.ball z ρ, |u (a, y)| :=
      mul_nonneg hM (setIntegral_nonneg measurableSet_ball fun _ _ => abs_nonneg _)
    have hle := abs_le.mp h1
    nlinarith
  calc (∫ y in Metric.ball z ρ, f y * u (a, y)) ^ 2
      ≤ M ^ 2 * (∫ y in Metric.ball z ρ, |u (a, y)|) ^ 2 := h1sq
    _ ≤ M ^ 2 * ((volume (Metric.ball z ρ)).toReal * ∫ y in Metric.ball z ρ, (u (a, y)) ^ 2) :=
        mul_le_mul_of_nonneg_left hCS (sq_nonneg M)
    _ ≤ M ^ 2 * ((ρ ^ k * unitBallVol k) * (traceL2Const k * ρ * ∫ p, gradSq u p)) := by
        rw [hvol]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left htr (mul_nonneg (pow_nonneg hρ.le k) ENNReal.toReal_nonneg))
          (sq_nonneg M)
    _ = M ^ 2 * (unitBallVol k * traceL2Const k) * ρ ^ (k + 1) * ∫ p, gradSq u p := by
        rw [pow_succ]; ring

/-! ## 4. Model domain, universal capacity constant `windowCapacityConst`, and exact scaling -/

/-- Model symmetric window domain `((-s, 0) ∪ (0, s)) × B(0, s) ∪ {0} × B(0, 1)`. -/
def modelWindowDomain (k : ℕ) (s : ℝ) : Set (SlabPoint k) :=
  ((Set.Ioo (-s) 0 ∪ Set.Ioo 0 s) ×ˢ Metric.ball (0 : Euc k) s) ∪
    ({(0 : ℝ)} ×ˢ Metric.ball (0 : Euc k) 1)

/-- Shifted and scaled window domain around `(a, z)` with outer radius `r` and window radius `ρ`. -/
def windowDomain (k : ℕ) (a : ℝ) (z : Euc k) (r ρ : ℝ) : Set (SlabPoint k) :=
  ((Set.Ioo (a - r) a ∪ Set.Ioo a (a + r)) ×ˢ Metric.ball z r) ∪
    ({a} ×ˢ Metric.ball z ρ)

/-- Set of normalized window-flux Rayleigh quotients on `modelWindowDomain k s`. -/
def capSet (k : ℕ) (s : ℝ) : Set ℝ :=
  { c : ℝ | ∃ u : SlabTestFn k (modelWindowDomain k s),
      0 < ∫ p : SlabPoint k, gradSq u.toFun p ∧
      c = (∫ y : Euc k, u.toFun (0, y)) ^ 2 / (∫ p : SlabPoint k, gradSq u.toFun p) }

/-- Window capacity at outer truncation radius `s`. -/
def capAt (k : ℕ) (s : ℝ) : ℝ :=
  sSup (capSet k s)

/-- Universal sharp small-window capacity constant `κ_k = sup_{s > 1} capAt k s`. -/
def windowCapacityConst (k : ℕ) : ℝ :=
  sSup ((capAt k) '' Set.Ioi (1 : ℝ))

lemma integral_slice_eq_ball_of_modelWindowDomain {k : ℕ} {s : ℝ}
    (u : SlabTestFn k (modelWindowDomain k s)) :
    ∫ y : Euc k, u.toFun (0, y) = ∫ y in Metric.ball (0 : Euc k) 1, u.toFun (0, y) := by
  symm
  refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
  by_contra hne
  have hmem := u.tsupport_subset (subset_tsupport u.toFun hne)
  rcases hmem with ⟨ht, _⟩ | ⟨_, hyb⟩
  · rcases ht with h1 | h2
    · exact lt_irrefl 0 h1.2
    · exact lt_irrefl 0 h2.1
  · exact hy hyb

lemma capSet_bddAbove {k : ℕ} (hk : 2 ≤ k) (s : ℝ) :
    ∀ c ∈ capSet k s, c ≤ unitBallVol k * traceL2Const k := by
  rintro c ⟨u, hg_pos, rfl⟩
  rw [div_le_iff₀ hg_pos, integral_slice_eq_ball_of_modelWindowDomain u]
  have hbd := abs_integral_mul_trace_le hk 0 (0 : Euc k) zero_lt_one (f := fun _ => (1 : ℝ))
    zero_le_one u.contDiff u.hasCompactSupport aestronglyMeasurable_const (fun _ _ => by norm_num)
  simpa using hbd

/-- Concrete positive test function supported inside `(-1/2, 1/2) × B(0, 1/2) ⊆ modelWindowDomain k s`. -/
lemma exists_pos_mem_capSet {k : ℕ} (hk : 2 ≤ k) {s : ℝ} (hs : 1 < s) :
    ∃ c ∈ capSet k s, 0 < c := by
  let χ₁ : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let χ₂ : ContDiffBump (0 : Euc k) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let f : SlabPoint k → ℝ := fun p => χ₁ p.1 * χ₂ p.2
  have hf_cd : ContDiff ℝ (∞ : WithTop ℕ∞) f :=
    (χ₁.contDiff.comp contDiff_fst).mul (χ₂.contDiff.comp contDiff_snd)
  have hf_supp : tsupport f ⊆ Metric.closedBall (0 : ℝ) (1 / 2) ×ˢ Metric.closedBall (0 : Euc k) (1 / 2) := by
    refine closure_minimal ?_ (Metric.isClosed_closedBall.prod Metric.isClosed_closedBall)
    intro ⟨t, y⟩ hne
    have h1 : χ₁ t ≠ 0 := fun h => hne (by simp [f, h])
    have h2 : χ₂ y ≠ 0 := fun h => hne (by simp [f, h])
    exact ⟨χ₁.tsupport_eq ▸ subset_tsupport χ₁ h1, χ₂.tsupport_eq ▸ subset_tsupport χ₂ h2⟩
  have hf_cs : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact
      ((isCompact_closedBall (0 : ℝ) (1 / 2)).prod (isCompact_closedBall (0 : Euc k) (1 / 2)))
      (subset_closure.trans hf_supp)
  have hf_dom : tsupport f ⊆ modelWindowDomain k s := by
    intro ⟨t, y⟩ hmem
    have ⟨ht, hy⟩ := hf_supp hmem
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at ht
    rw [Metric.mem_closedBall, dist_zero_right] at hy
    by_cases ht0 : t = 0
    · right
      refine ⟨ht0, ?_⟩
      rw [Metric.mem_ball, dist_zero_right]; linarith
    · left
      refine ⟨?_, ?_⟩
      · rcases lt_or_gt_of_ne ht0 with hlt | hgt
        · left; exact ⟨by linarith [neg_abs_le t], hlt⟩
        · right; exact ⟨hgt, by linarith [le_abs_self t]⟩
      · rw [Metric.mem_ball, dist_zero_right]; linarith
  let u : SlabTestFn k (modelWindowDomain k s) := ⟨f, hf_cd, hf_cs, hf_dom⟩
  have hslice_pos : 0 < ∫ y : Euc k, u.toFun (0, y) := by
    have hχ1 : χ₁ 0 = 1 := χ₁.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))
    have hEq : (fun y : Euc k => u.toFun (0, y)) = fun y => χ₂ y := by
      ext y; simp [u, f, hχ1]
    rw [hEq]
    have hInt : Integrable (fun y : Euc k => χ₂ y) :=
      χ₂.continuous.integrable_of_hasCompactSupport χ₂.hasCompactSupport
    have hge : ∫ y in Metric.ball (0 : Euc k) (1 / 4), (1 : ℝ) ≤ ∫ y : Euc k, χ₂ y := by
      calc ∫ y in Metric.ball (0 : Euc k) (1 / 4), (1 : ℝ)
          = ∫ y in Metric.ball (0 : Euc k) (1 / 4), χ₂ y := by
            refine setIntegral_congr_fun measurableSet_ball fun y hy => ?_
            exact (χ₂.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)).symm
        _ ≤ ∫ y : Euc k, χ₂ y := setIntegral_le_integral hInt (.of_forall fun y => χ₂.nonneg)
    have hvol : 0 < ∫ y in Metric.ball (0 : Euc k) (1 / 4), (1 : ℝ) := by
      rw [setIntegral_const, smul_eq_mul, mul_one]
      exact ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : Euc k) (by norm_num)).ne'
        measure_ball_lt_top.ne
    linarith
  have hg_pos : 0 < ∫ p : SlabPoint k, gradSq u.toFun p := by
    have hbd := abs_integral_mul_trace_le hk 0 (0 : Euc k) zero_lt_one (f := fun _ => (1 : ℝ))
      zero_le_one u.contDiff u.hasCompactSupport aestronglyMeasurable_const (fun _ _ => by norm_num)
    simp only [one_mul, one_pow, mul_one] at hbd
    rw [← integral_slice_eq_ball_of_modelWindowDomain u] at hbd
    have hC_pos : 0 < unitBallVol k * traceL2Const k := by
      have hv : 0 < unitBallVol k :=
        ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : Euc k) zero_lt_one).ne'
          measure_ball_lt_top.ne
      exact mul_pos hv (traceL2Const_pos k)
    have hsq_pos : 0 < (∫ y : Euc k, u.toFun (0, y)) ^ 2 := sq_pos_of_pos hslice_pos
    nlinarith
  exact ⟨(∫ y : Euc k, u.toFun (0, y)) ^ 2 / (∫ p : SlabPoint k, gradSq u.toFun p),
    ⟨u, hg_pos, rfl⟩, div_pos (sq_pos_of_pos hslice_pos) hg_pos⟩

lemma capAt_le_bound {k : ℕ} (hk : 2 ≤ k) {s : ℝ} (hs : 1 < s) :
    capAt k s ≤ unitBallVol k * traceL2Const k := by
  obtain ⟨c, hc, _⟩ := exists_pos_mem_capSet hk hs
  exact csSup_le ⟨c, hc⟩ (capSet_bddAbove hk s)

lemma capAt_pos {k : ℕ} (hk : 2 ≤ k) {s : ℝ} (hs : 1 < s) :
    0 < capAt k s := by
  obtain ⟨c, hc, hpos⟩ := exists_pos_mem_capSet hk hs
  exact lt_of_lt_of_le hpos (le_csSup ⟨unitBallVol k * traceL2Const k, capSet_bddAbove hk s⟩ hc)

lemma capAt_le_windowCapacityConst {k : ℕ} (hk : 2 ≤ k) {s : ℝ} (hs : 1 < s) :
    capAt k s ≤ windowCapacityConst k := by
  refine le_csSup ?_ ⟨s, hs, rfl⟩
  refine ⟨unitBallVol k * traceL2Const k, ?_⟩
  rintro _ ⟨s', hs', rfl⟩
  exact capAt_le_bound hk hs'

/-- Positivity of the universal small-window capacity constant `windowCapacityConst k` for `k ≥ 2`. -/
theorem windowCapacityConst_pos {k : ℕ} (hk : 2 ≤ k) : 0 < windowCapacityConst k :=
  lt_of_lt_of_le (capAt_pos hk (show (1 : ℝ) < 2 by norm_num))
    (capAt_le_windowCapacityConst hk (show (1 : ℝ) < 2 by norm_num))

/-- Exact scaling upper bound on `windowDomain k a z r ρ` (`0 < ρ < r`):
`(∫ y, w(a, y))² ≤ windowCapacityConst k * ρ^(k+1) * ∫ |∇w|²`. -/
theorem integral_slice_sq_le_windowCapacityConst {k : ℕ} (hk : 2 ≤ k)
    (a : ℝ) (z : Euc k) {r ρ : ℝ} (hρ : 0 < ρ) (hρr : ρ < r)
    (w : SlabTestFn k (windowDomain k a z r ρ)) :
    (∫ y : Euc k, w.toFun (a, y)) ^ 2 ≤
      windowCapacityConst k * ρ ^ (k + 1) * ∫ p : SlabPoint k, gradSq w.toFun p := by
  set s : ℝ := r / ρ
  have hs : 1 < s := (one_lt_div hρ).mpr hρr
  let u_fun : SlabPoint k → ℝ := fun p => w.toFun (a + ρ * p.1, z + ρ • p.2)
  have hu_cd : ContDiff ℝ (∞ : WithTop ℕ∞) u_fun :=
    w.contDiff.comp ((contDiff_const.add (contDiff_const.mul contDiff_fst)).prodMk
      (contDiff_const.add (contDiff_snd.const_smul ρ)))
  have hu_cs : HasCompactSupport u_fun := by
    let Φ : SlabPoint k ≃ₜ SlabPoint k :=
      (Homeomorph.smulOfNeZero ρ hρ.ne').trans (Homeomorph.addLeft (a, z))
    exact w.hasCompactSupport.comp_homeomorph Φ
  have hu_supp : tsupport u_fun ⊆ modelWindowDomain k s := by
    let Φ : SlabPoint k ≃ₜ SlabPoint k :=
      (Homeomorph.smulOfNeZero ρ hρ.ne').trans (Homeomorph.addLeft (a, z))
    intro ⟨t, y⟩ hmem
    have hpre : Φ (t, y) ∈ tsupport w.toFun := by
      have hsub : Function.support u_fun ⊆ Φ ⁻¹' Function.support w.toFun := fun _ h => h
      exact closure_minimal (hsub.trans (preimage_mono subset_closure))
        ((isClosed_tsupport w.toFun).preimage Φ.continuous) hmem
    have hw := w.tsupport_subset hpre
    change (a + ρ * t, z + ρ • y) ∈ windowDomain k a z r ρ at hw
    rcases hw with ⟨ht, hy⟩ | ⟨ht, hy⟩
    · left
      dsimp only at ht hy
      refine ⟨?_, ?_⟩
      · rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; dsimp only [s]; exact ⟨by rw [← neg_div, div_lt_iff₀ hρ]; linarith, by nlinarith⟩
        · right; dsimp only [s]; exact ⟨by nlinarith, by rw [lt_div_iff₀ hρ]; linarith⟩
      · dsimp only [s]
        rw [Metric.mem_ball, dist_zero_right]
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hρ.le] at hy
        exact (lt_div_iff₀ hρ).mpr (by linarith)
    · right
      dsimp only at ht hy
      rw [Set.mem_singleton_iff] at ht
      refine ⟨by change t = 0; nlinarith, ?_⟩
      rw [Metric.mem_ball, dist_zero_right]
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hρ.le] at hy
      nlinarith
  let u : SlabTestFn k (modelWindowDomain k s) := ⟨u_fun, hu_cd, hu_cs, hu_supp⟩
  have hslice : ∫ y : Euc k, u.toFun (0, y) = ρ ^ (-(k : ℤ)) * ∫ y : Euc k, w.toFun (a, y) := by
    have := integral_euc_affine z hρ (fun y => w.toFun (a, y))
    simpa [u, u_fun] using this
  have hdiff : Differentiable ℝ w.toFun :=
    (w.contDiff.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).differentiable one_ne_zero
  have hgrad : ∫ p : SlabPoint k, gradSq u.toFun p =
      ρ ^ (-((k - 1 : ℕ) : ℤ)) * ∫ p : SlabPoint k, gradSq w.toFun p :=
    integral_gradSq_affine hk a z hρ hdiff
  have hgnn : 0 ≤ ∫ p : SlabPoint k, gradSq u.toFun p := integral_nonneg (gradSq_nonneg u.toFun)
  by_cases hg0 : ∫ p : SlabPoint k, gradSq u.toFun p = 0
  · have htr := abs_integral_mul_trace_le hk 0 (0 : Euc k) zero_lt_one (f := fun _ => (1 : ℝ))
      zero_le_one u.contDiff u.hasCompactSupport aestronglyMeasurable_const (fun _ _ => by norm_num)
    simp only [one_mul, one_pow, mul_one] at htr
    rw [← integral_slice_eq_ball_of_modelWindowDomain u, hg0, mul_zero] at htr
    have hu0 : ∫ y : Euc k, u.toFun (0, y) = 0 :=
      sq_eq_zero_iff.mp (le_antisymm htr (sq_nonneg _))
    rw [hu0] at hslice
    have hw0 : ∫ y : Euc k, w.toFun (a, y) = 0 := by
      rcases mul_eq_zero.mp hslice.symm with h1 | h2
      · exfalso; exact (zpow_ne_zero _ hρ.ne') h1
      · exact h2
    rw [hw0, zero_pow two_ne_zero]
    exact mul_nonneg (mul_nonneg (windowCapacityConst_pos hk).le (pow_nonneg hρ.le _))
      (integral_nonneg (gradSq_nonneg w.toFun))
  · have hg_pos : 0 < ∫ p : SlabPoint k, gradSq u.toFun p := lt_of_le_of_ne hgnn (Ne.symm hg0)
    have hcap : (∫ y : Euc k, u.toFun (0, y)) ^ 2 / (∫ p : SlabPoint k, gradSq u.toFun p) ≤
        windowCapacityConst k := by
      refine le_trans ?_ (capAt_le_windowCapacityConst hk hs)
      exact le_csSup ⟨unitBallVol k * traceL2Const k, capSet_bddAbove hk s⟩ ⟨u, hg_pos, rfl⟩
    have hmul := (div_le_iff₀ hg_pos).mp hcap
    rw [hslice, hgrad, mul_pow] at hmul
    have hmul2 := mul_le_mul_of_nonneg_left hmul (pow_nonneg hρ.le (2 * k))
    have hL : ρ ^ (2 * k) * ((ρ ^ (-(k : ℤ))) ^ 2 * (∫ y : Euc k, w.toFun (a, y)) ^ 2) =
        (∫ y : Euc k, w.toFun (a, y)) ^ 2 := by
      rw [← mul_assoc, zpow_neg, zpow_natCast, inv_pow, ← pow_mul, mul_comm k 2,
        mul_inv_cancel₀ (pow_ne_zero (2 * k) hρ.ne'), one_mul]
    have hR : ρ ^ (2 * k) * (windowCapacityConst k * (ρ ^ (-((k - 1 : ℕ) : ℤ)) *
        ∫ p : SlabPoint k, gradSq w.toFun p)) =
        windowCapacityConst k * ρ ^ (k + 1) * ∫ p : SlabPoint k, gradSq w.toFun p := by
      rw [zpow_neg, zpow_natCast]
      have hk_eq : k - 1 + (k + 1) = 2 * k := by omega
      have hpow : ρ ^ (2 * k) = ρ ^ (k - 1) * ρ ^ (k + 1) := by rw [← pow_add, hk_eq]
      rw [hpow]
      field_simp [hρ.ne']
    linarith

/-! ## 5. Smooth radial cutoff, dyadic-annulus pigeonhole, and energy splitting -/

private lemma slabForm_self_eq {k : ℕ} (E : ℝ) {U : Set (SlabPoint k)} (u : SlabTestFn k U) :
    slabForm E u.toFun u.toFun =
      (∫ p : SlabPoint k, gradSq u.toFun p) - E * ∫ p : SlabPoint k, (u.toFun p) ^ 2 := by
  have hInt_g := integrable_gradSq u.contDiff u.hasCompactSupport
  have hInt_u2 : Integrable (fun p => u.toFun p * u.toFun p) :=
    (u.contDiff.continuous.mul u.contDiff.continuous).integrable_of_hasCompactSupport
      u.hasCompactSupport.mul_right
  change ∫ p, (gradSq u.toFun p - E * (u.toFun p * u.toFun p)) = _
  rw [integral_sub hInt_g (hInt_u2.const_mul E), integral_const_mul]
  have hu2 : ∫ p, u.toFun p * u.toFun p = ∫ p, (u.toFun p) ^ 2 := by congr 1; ext p; ring
  rw [hu2]

private lemma slabForm_symm_test {k : ℕ} (E : ℝ) {U : Set (SlabPoint k)} (u v : SlabTestFn k U) :
    slabForm E u.toFun v.toFun = slabForm E v.toFun u.toFun := by
  simp only [slabForm, gradInner]; congr 1; ext p
  rw [mul_comm (pdT u.toFun p), mul_comm (u.toFun p)]
  congr 1; congr 1; exact Finset.sum_congr rfl fun j _ => mul_comm _ _

private lemma slabForm_sum_right {k : ℕ} (E : ℝ) {U : Set (SlabPoint k)} {α : Type*} [DecidableEq α]
    (s : Finset α) (u : SlabTestFn k U) (f : α → SlabTestFn k U) :
    slabForm E u.toFun (∑ i ∈ s, f i).toFun = ∑ i ∈ s, slabForm E u.toFun (f i).toFun := by
  change slabFormCLM k U E u (∑ i ∈ s, f i) = ∑ i ∈ s, slabFormCLM k U E u (f i)
  exact map_sum (slabFormCLM k U E u) f s

private lemma slabForm_sum_left {k : ℕ} (E : ℝ) {U : Set (SlabPoint k)} {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → SlabTestFn k U) (v : SlabTestFn k U) :
    slabForm E (∑ i ∈ s, f i).toFun v.toFun = ∑ i ∈ s, slabForm E (f i).toFun v.toFun := by
  rw [slabForm_symm_test, slabForm_sum_right]
  exact Finset.sum_congr rfl fun i _ => slabForm_symm_test E _ _

private lemma slabForm_smul_right {k : ℕ} (E : ℝ) {U : Set (SlabPoint k)}
    (c : ℝ) (u v : SlabTestFn k U) :
    slabForm E u.toFun (c • v).toFun = c * slabForm E u.toFun v.toFun := by
  change slabFormCLM k U E u (c • v) = c * slabFormCLM k U E u v
  rw [map_smul, smul_eq_mul]

private lemma slabForm_smul_left {k : ℕ} (E : ℝ) {U : Set (SlabPoint k)}
    (c : ℝ) (u v : SlabTestFn k U) :
    slabForm E (c • u).toFun v.toFun = c * slabForm E u.toFun v.toFun := by
  rw [slabForm_symm_test, slabForm_smul_right, slabForm_symm_test]

private lemma slabTestFn_finset_sum_toFun {k : ℕ} {U : Set (SlabPoint k)} {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → SlabTestFn k U) (p : SlabPoint k) :
    (∑ i ∈ s, f i).toFun p = ∑ i ∈ s, (f i).toFun p := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, slabTestFn_toFun_add, Pi.add_apply, Finset.sum_insert hj, ih]

private lemma integrable_finset_sum_euc {k : ℕ} {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → Euc k → ℝ) (hf : ∀ i ∈ s, Integrable (f i)) :
    Integrable (fun y : Euc k => ∑ i ∈ s, f i y) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    have h1 := hf j (Finset.mem_insert_self j s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact (h1.add h2).congr (.of_forall fun y => by simp [Finset.sum_insert hj])

private lemma integral_finset_sum_euc {k : ℕ} {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → Euc k → ℝ) (hf : ∀ i ∈ s, Integrable (f i)) :
    ∫ y : Euc k, (∑ i ∈ s, f i y) = ∑ i ∈ s, ∫ y : Euc k, f i y := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    have hrew : (fun y : Euc k => ∑ i ∈ insert j s, f i y) =
        fun y => f j y + ∑ i ∈ s, f i y := by ext y; simp [Finset.sum_insert hj]
    have hs_int := integrable_finset_sum_euc s f (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rw [hrew, integral_add (hf j (Finset.mem_insert_self j s)) hs_int, Finset.sum_insert hj,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private lemma integrable_hardy_reg {k : ℕ} (p₀ : SlabPoint k) {δ : ℝ} (hδ : 0 < δ)
    {u : SlabPoint k → ℝ} (hu_cd : ContDiff ℝ (∞ : WithTop ℕ∞) u) (hu_cs : HasCompactSupport u) :
    Integrable (fun p : SlabPoint k => (u p) ^ 2 / (rSq (p - p₀) + δ ^ 2)) := by
  have hc : Continuous (fun p : SlabPoint k => (u p) ^ 2 / (rSq (p - p₀) + δ ^ 2)) :=
    (hu_cd.continuous.pow 2).div
      ((contDiff_rSq.continuous.comp (continuous_id.sub continuous_const)).add continuous_const)
      (fun p => (add_pos_of_nonneg_of_pos (rSq_nonneg _) (sq_pos_of_pos hδ)).ne')
  exact hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact hu_cs fun p hp =>
      subset_tsupport u fun h0 => hp (by simp [h0]))

private lemma gradSq_neg {k : ℕ} (u : SlabPoint k → ℝ) (p : SlabPoint k) :
    gradSq (-u) p = gradSq u p := by
  have hfd : fderiv ℝ (-u) p = -fderiv ℝ u p := fderiv_neg
  have h1 : pdT (-u) p = -pdT u p := by change (fderiv ℝ (-u) p) (1, 0) = _; rw [hfd]; rfl
  have h2 : ∀ i : Fin k, pdY i (-u) p = -pdY i u p := fun i => by
    change (fderiv ℝ (-u) p) (0, EuclideanSpace.single i 1) = _; rw [hfd]; rfl
  simp only [gradSq, gradInner, h1, h2, neg_mul_neg]

/-- Universal smooth 1D radial cutoff profile equal to `1` on `[-1/4, 1/4]` and `0` outside `(-3/4, 3/4)`. -/
def radialBump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 4, 3 / 4, by norm_num, by norm_num⟩

lemma exists_radialBump_deriv_bound :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℝ, |deriv radialBump s| ≤ M := by
  have hcont : Continuous (fun s : ℝ => |deriv radialBump s|) :=
    ((radialBump.contDiff.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).continuous_deriv le_rfl).abs
  obtain ⟨s₀, _, hs₀⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_isMaxOn
    ⟨(0 : ℝ), by norm_num, by norm_num⟩ hcont.continuousOn
  refine ⟨|deriv radialBump s₀|, abs_nonneg _, fun s => ?_⟩
  by_cases hs : s ∈ Set.Icc (-1 : ℝ) 1
  · exact hs₀ hs
  · have hgt : (3 / 4 : ℝ) < |s| := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hs
      rcases hs with h1 | h2
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have h0 : (radialBump : ℝ → ℝ) =ᶠ[𝓝 s] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_abs).mem_nhds hgt) fun x hx =>
        radialBump.zero_of_le_dist (by dsimp only [radialBump]; simpa [Real.dist_eq] using le_of_lt hx)
    have hd0 : deriv radialBump s = 0 := by
      simpa using (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq h0 |>.deriv
    rw [hd0, abs_zero]; exact abs_nonneg _

def radialBumpDerivBound : ℝ := Classical.choose exists_radialBump_deriv_bound

lemma radialBumpDerivBound_nonneg : 0 ≤ radialBumpDerivBound :=
  (Classical.choose_spec exists_radialBump_deriv_bound).1

lemma abs_deriv_radialBump_le (s : ℝ) : |deriv radialBump s| ≤ radialBumpDerivBound :=
  (Classical.choose_spec exists_radialBump_deriv_bound).2 s

/-- Smooth radial cutoff around `p₀` at radius `r > 0`. -/
def radialCutoff {k : ℕ} (p₀ : SlabPoint k) (r : ℝ) (p : SlabPoint k) : ℝ :=
  radialBump (rSq (p - p₀) / r ^ 2)

def euclBall {k : ℕ} (p₀ : SlabPoint k) (r : ℝ) : Set (SlabPoint k) :=
  {p : SlabPoint k | rSq (p - p₀) < r ^ 2}

def euclAnnulus {k : ℕ} (p₀ : SlabPoint k) (r : ℝ) : Set (SlabPoint k) :=
  {p : SlabPoint k | r ^ 2 / 4 ≤ rSq (p - p₀) ∧ rSq (p - p₀) < r ^ 2}

lemma isOpen_euclBall {k : ℕ} (p₀ : SlabPoint k) (r : ℝ) : IsOpen (euclBall p₀ r) :=
  isOpen_lt (contDiff_rSq.continuous.comp (continuous_id.sub continuous_const)) continuous_const

lemma measurableSet_euclAnnulus {k : ℕ} (p₀ : SlabPoint k) (r : ℝ) :
    MeasurableSet (euclAnnulus p₀ r) :=
  (isClosed_le continuous_const
    (contDiff_rSq.continuous.comp (continuous_id.sub continuous_const))).measurableSet.inter
    (isOpen_euclBall p₀ r).measurableSet

lemma contDiff_radialCutoff {k : ℕ} (p₀ : SlabPoint k) (r : ℝ) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (radialCutoff p₀ r) :=
  radialBump.contDiff.comp ((contDiff_rSq.comp (contDiff_id.sub contDiff_const)).div_const (r ^ 2))

lemma radialCutoff_nonneg {k : ℕ} (p₀ : SlabPoint k) (r : ℝ) (p : SlabPoint k) :
    0 ≤ radialCutoff p₀ r p := radialBump.nonneg

lemma radialCutoff_le_one {k : ℕ} (p₀ : SlabPoint k) (r : ℝ) (p : SlabPoint k) :
    radialCutoff p₀ r p ≤ 1 := radialBump.le_one

lemma radialCutoff_eq_one {k : ℕ} (p₀ : SlabPoint k) {r : ℝ} (hr : 0 < r) {p : SlabPoint k}
    (hp : rSq (p - p₀) ≤ r ^ 2 / 4) : radialCutoff p₀ r p = 1 := by
  refine radialBump.one_of_mem_closedBall ?_
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero,
    abs_of_nonneg (div_nonneg (rSq_nonneg _) (sq_nonneg _))]
  dsimp only [radialBump]
  exact (div_le_iff₀ (sq_pos_of_pos hr)).mpr (by linarith)

lemma radialCutoff_eq_zero {k : ℕ} (p₀ : SlabPoint k) {r : ℝ} (hr : 0 < r) {p : SlabPoint k}
    (hp : 3 / 4 * r ^ 2 ≤ rSq (p - p₀)) : radialCutoff p₀ r p = 0 := by
  refine radialBump.zero_of_le_dist ?_
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (rSq_nonneg _) (sq_nonneg _))]
  dsimp only [radialBump]
  exact (le_div_iff₀ (sq_pos_of_pos hr)).mpr (by linarith)

lemma tsupport_radialCutoff_subset {k : ℕ} (p₀ : SlabPoint k) {r : ℝ} (hr : 0 < r) :
    tsupport (radialCutoff p₀ r) ⊆ euclBall p₀ r := by
  have hcl : IsClosed {p : SlabPoint k | rSq (p - p₀) ≤ 3 / 4 * r ^ 2} :=
    isClosed_le (contDiff_rSq.continuous.comp (continuous_id.sub continuous_const)) continuous_const
  have hsub : Function.support (radialCutoff p₀ r) ⊆ {p : SlabPoint k | rSq (p - p₀) ≤ 3 / 4 * r ^ 2} := by
    intro p hp; by_contra hlt; exact hp (radialCutoff_eq_zero p₀ hr (le_of_not_ge hlt))
  refine (closure_minimal hsub hcl).trans fun p hp => ?_
  change rSq (p - p₀) ≤ 3 / 4 * r ^ 2 at hp
  show rSq (p - p₀) < r ^ 2
  linarith [sq_pos_of_pos hr]

lemma pdT_mul {k : ℕ} {f g : SlabPoint k → ℝ} {p : SlabPoint k}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    pdT (fun q => f q * g q) p = pdT f p * g p + f p * pdT g p :=
  (hasDerivAt_comp_pdT (hf.mul hg)).unique ((hasDerivAt_comp_pdT hf).mul (hasDerivAt_comp_pdT hg))

lemma pdY_mul {k : ℕ} (i : Fin k) {f g : SlabPoint k → ℝ} {p : SlabPoint k}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    pdY i (fun q => f q * g q) p = pdY i f p * g p + f p * pdY i g p := by
  have hprod : HasDerivAt (fun s : ℝ => f (p.1, p.2 + s • EuclideanSpace.single i (1 : ℝ)) *
      g (p.1, p.2 + s • EuclideanSpace.single i (1 : ℝ))) (pdY i f p * g p + f p * pdY i g p) (0 : ℝ) := by
    convert (hasDerivAt_comp_pdY i hf).mul (hasDerivAt_comp_pdY i hg) using 1
    simp
  exact (hasDerivAt_comp_pdY i (hf.mul hg)).unique hprod

lemma gradSq_radialCutoff_eq {k : ℕ} (p₀ : SlabPoint k) {r : ℝ} (hr : 0 < r) (p : SlabPoint k) :
    gradSq (radialCutoff p₀ r) p =
      (deriv radialBump (rSq (p - p₀) / r ^ 2)) ^ 2 * (4 * rSq (p - p₀) / r ^ 4) := by
  have hb_diff : Differentiable ℝ (radialBump : ℝ → ℝ) :=
    (radialBump.contDiff.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).differentiable one_ne_zero
  have hr_diff : Differentiable ℝ (rSq (k := k)) :=
    (contDiff_rSq.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).differentiable one_ne_zero
  have hpdT : pdT (radialCutoff p₀ r) p =
      deriv radialBump (rSq (p - p₀) / r ^ 2) * (2 * (p.1 - p₀.1) / r ^ 2) := by
    have hsub : HasDerivAt (fun s : ℝ => (s, p.2) - p₀) (1, 0) p.1 :=
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)).sub_const p₀
    have hr1 : HasDerivAt (fun s : ℝ => rSq ((s, p.2) - p₀)) (2 * (p.1 - p₀.1)) p.1 := by
      have hc := (hr_diff (p - p₀)).hasFDerivAt.comp_hasDerivAt p.1 hsub
      change HasDerivAt (fun s => rSq ((s, p.2) - p₀)) (pdT rSq (p - p₀)) p.1 at hc
      rwa [pdT_rSq] at hc
    have hcomp := (hb_diff (rSq (p - p₀) / r ^ 2)).hasDerivAt.comp p.1 (hr1.div_const (r ^ 2))
    have hleft := hasDerivAt_comp_pdT (((contDiff_radialCutoff p₀ r).of_le
      (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).differentiable one_ne_zero p)
    exact hleft.unique hcomp
  have hpdY : ∀ i : Fin k, pdY i (radialCutoff p₀ r) p =
      deriv radialBump (rSq (p - p₀) / r ^ 2) * (2 * (p.2 i - p₀.2 i) / r ^ 2) := fun i => by
    let path : ℝ → SlabPoint k := fun s => (p.1, p.2 + s • EuclideanSpace.single i (1 : ℝ))
    have hp0 : path 0 = p := by simp [path]
    have hpath : HasDerivAt path (0, EuclideanSpace.single i (1 : ℝ)) (0 : ℝ) := by
      have hsc := (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))
      rw [one_smul] at hsc; exact (hasDerivAt_const (0 : ℝ) p.1).prodMk (hsc.const_add p.2)
    have hr1 : HasDerivAt (fun s : ℝ => rSq (path s - p₀)) (2 * (p.2 i - p₀.2 i)) (0 : ℝ) := by
      have hc := (hr_diff (path 0 - p₀)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hpath.sub_const p₀)
      change HasDerivAt (fun s => rSq (path s - p₀)) (pdY i rSq (path 0 - p₀)) 0 at hc
      rw [hp0, pdY_rSq] at hc; exact hc
    have hcomp : HasDerivAt (fun s : ℝ => radialCutoff p₀ r (path s))
        (deriv radialBump (rSq (p - p₀) / r ^ 2) * (2 * (p.2 i - p₀.2 i) / r ^ 2)) (0 : ℝ) := by
      have hc := (hb_diff (rSq (path 0 - p₀) / r ^ 2)).hasDerivAt.comp (0 : ℝ) (hr1.div_const (r ^ 2))
      rwa [hp0] at hc
    have hleft := hasDerivAt_comp_pdY i (((contDiff_radialCutoff p₀ r).of_le
      (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).differentiable one_ne_zero p)
    exact hleft.unique hcomp
  simp only [gradSq, gradInner, hpdT, hpdY]
  have hsum : ∑ i : Fin k,
      (deriv radialBump (rSq (p - p₀) / r ^ 2) * (2 * (p.2 i - p₀.2 i) / r ^ 2)) *
        (deriv radialBump (rSq (p - p₀) / r ^ 2) * (2 * (p.2 i - p₀.2 i) / r ^ 2)) =
      (deriv radialBump (rSq (p - p₀) / r ^ 2)) ^ 2 * (4 / r ^ 4) *
        ∑ i : Fin k, (p.2 i - p₀.2 i) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsum]
  have hr_eq : (p.1 - p₀.1) ^ 2 + ∑ i : Fin k, (p.2 i - p₀.2 i) ^ 2 = rSq (p - p₀) :=
    (rSq_eq_sum (p - p₀)).symm
  field_simp [hr.ne']; nlinarith [hr_eq]

lemma gradSq_radialCutoff_le_on_annulus {k : ℕ} (p₀ : SlabPoint k) {r : ℝ} (hr : 0 < r)
    {p : SlabPoint k} (hp : p ∈ euclAnnulus p₀ r) :
    gradSq (radialCutoff p₀ r) p ≤ 4 * radialBumpDerivBound ^ 2 / rSq (p - p₀) := by
  rw [gradSq_radialCutoff_eq p₀ hr p]
  have hrSq_pos : 0 < rSq (p - p₀) := lt_of_lt_of_le (by positivity) hp.1
  have hderiv : (deriv radialBump (rSq (p - p₀) / r ^ 2)) ^ 2 ≤ radialBumpDerivBound ^ 2 := by
    have ha := abs_deriv_radialBump_le (rSq (p - p₀) / r ^ 2)
    have hb := radialBumpDerivBound_nonneg; nlinarith [abs_le.mp ha]
  have hgeom : 4 * rSq (p - p₀) / r ^ 4 ≤ 4 / rSq (p - p₀) := by
    rw [div_le_div_iff₀ (pow_pos hr 4) hrSq_pos]
    have : rSq (p - p₀) ^ 2 ≤ (r ^ 2) ^ 2 := by nlinarith [hp.2, rSq_nonneg (p - p₀)]
    nlinarith
  calc (deriv radialBump (rSq (p - p₀) / r ^ 2)) ^ 2 * (4 * rSq (p - p₀) / r ^ 4)
      ≤ radialBumpDerivBound ^ 2 * (4 * rSq (p - p₀) / r ^ 4) :=
        mul_le_mul_of_nonneg_right hderiv (by positivity)
    _ ≤ radialBumpDerivBound ^ 2 * (4 / rSq (p - p₀)) :=
        mul_le_mul_of_nonneg_left hgeom (sq_nonneg _)
    _ = 4 * radialBumpDerivBound ^ 2 / rSq (p - p₀) := by ring

lemma slabForm_eq_zero_of_disjoint_tsupport {k : ℕ} (E : ℝ) {u v : SlabPoint k → ℝ}
    (hdisj : Disjoint (tsupport u) (tsupport v)) : slabForm E u v = 0 := by
  refine integral_eq_zero_of_ae (.of_forall fun p => ?_)
  have hnot : p ∉ tsupport u ∨ p ∉ tsupport v := by
    by_contra h; push Not at h; exact Set.disjoint_left.mp hdisj h.1 h.2
  rcases hnot with hu | hv
  · have hu0 : u =ᶠ[𝓝 p] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem ((isClosed_tsupport u).isOpen_compl.mem_nhds hu) fun q hq =>
        image_eq_zero_of_notMem_tsupport hq
    have hfd : fderiv ℝ u p = 0 := by
      simpa using (hasFDerivAt_const (0 : ℝ) p).congr_of_eventuallyEq hu0 |>.fderiv
    simp [gradInner, pdT, pdY, hfd, image_eq_zero_of_notMem_tsupport hu]
  · have hv0 : v =ᶠ[𝓝 p] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem ((isClosed_tsupport v).isOpen_compl.mem_nhds hv) fun q hq =>
        image_eq_zero_of_notMem_tsupport hq
    have hfd : fderiv ℝ v p = 0 := by
      simpa using (hasFDerivAt_const (0 : ℝ) p).congr_of_eventuallyEq hv0 |>.fderiv
    simp [gradInner, pdT, pdY, hfd, image_eq_zero_of_notMem_tsupport hv]

lemma exists_fin_le_avg {K : ℕ} (hK : 0 < K) (f : Fin K → ℝ) :
    ∃ m : Fin K, (K : ℝ) * f m ≤ ∑ j : Fin K, f j := by
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  obtain ⟨m, _, hm⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  refine ⟨m, ?_⟩
  calc (K : ℝ) * f m = ∑ _j : Fin K, f m := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ j : Fin K, f j := Finset.sum_le_sum fun j _ => hm j (Finset.mem_univ j)

lemma abs_two_mul_gradInner_le {k : ℕ} (u v : SlabPoint k → ℝ) (s : ℝ) (p : SlabPoint k) :
    |2 * s * gradInner u v p| ≤ gradSq u p + s ^ 2 * gradSq v p := by
  have h1 : 0 ≤ (pdT u p - s * pdT v p) ^ 2 + ∑ i : Fin k, (pdY i u p - s * pdY i v p) ^ 2 :=
    add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have h2 : 0 ≤ (pdT u p + s * pdT v p) ^ 2 + ∑ i : Fin k, (pdY i u p + s * pdY i v p) ^ 2 :=
    add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hexp1 : (pdT u p - s * pdT v p) ^ 2 + ∑ i : Fin k, (pdY i u p - s * pdY i v p) ^ 2 =
      gradSq u p - 2 * s * gradInner u v p + s ^ 2 * gradSq v p := by
    have hs : ∑ i : Fin k, (pdY i u p - s * pdY i v p) ^ 2 =
        (∑ i : Fin k, pdY i u p * pdY i u p) - 2 * s * (∑ i : Fin k, pdY i u p * pdY i v p) +
          s ^ 2 * (∑ i : Fin k, pdY i v p * pdY i v p) := by
      have ht : ∀ i : Fin k, (pdY i u p - s * pdY i v p) ^ 2 =
          pdY i u p * pdY i u p - 2 * s * (pdY i u p * pdY i v p) + s ^ 2 * (pdY i v p * pdY i v p) :=
        fun _ => by ring
      simp_rw [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [gradSq, gradInner]; rw [hs]; ring
  have hexp2 : (pdT u p + s * pdT v p) ^ 2 + ∑ i : Fin k, (pdY i u p + s * pdY i v p) ^ 2 =
      gradSq u p + 2 * s * gradInner u v p + s ^ 2 * gradSq v p := by
    have hs : ∑ i : Fin k, (pdY i u p + s * pdY i v p) ^ 2 =
        (∑ i : Fin k, pdY i u p * pdY i u p) + 2 * s * (∑ i : Fin k, pdY i u p * pdY i v p) +
          s ^ 2 * (∑ i : Fin k, pdY i v p * pdY i v p) := by
      have ht : ∀ i : Fin k, (pdY i u p + s * pdY i v p) ^ 2 =
          pdY i u p * pdY i u p + 2 * s * (pdY i u p * pdY i v p) + s ^ 2 * (pdY i v p * pdY i v p) :=
        fun _ => by ring
      simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [gradSq, gradInner]; rw [hs]; ring
  rw [abs_le]; constructor <;> linarith

def cutCrossConst (E r₀ : ℝ) : ℝ :=
  max (3 / 2 : ℝ) (6 * radialBumpDerivBound ^ 2 + |E| * r₀ ^ 2)

lemma cutCrossConst_pos (E r₀ : ℝ) : 0 < cutCrossConst E r₀ :=
  lt_of_lt_of_le (by norm_num) (le_max_left _ _)

/-- Dyadic-annulus energy splitting lemma:
given `v ∈ C_c^∞(slabInterior l O)`, pairwise disjoint Euclidean balls `euclBall (a, z i) r₀`
for `i ∈ I`, and `K > 0`, there exist `m : ι → Fin K` giving radii `r i = r₀ * 2^{-(m i)}`
and cutoffs `w i = radialCutoff (a, z i) (r i) * v` with `∑ i ∈ I, Q_E(w i, w i) ≤ (1 + O(1/K)) Q_E(v, v)`. -/
theorem dyadic_annulus_energy_split {k : ℕ} (hk : 2 ≤ k) {l E a r₀ : ℝ}
    (hl : 0 < l) (hE : E < Real.pi ^ 2 / l ^ 2) (hr₀ : 0 < r₀)
    {ι : Type*} [DecidableEq ι] (I : Finset ι) (z : ι → Euc k)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (euclBall (a, z i) r₀) (euclBall (a, z j) r₀))
    {K : ℕ} (hK : 0 < K)
    {O : Set (SlabPoint k)} (v : SlabTestFn k (slabInterior l O)) :
    ∃ m : ι → Fin K,
      let r : ι → ℝ := fun i => r₀ * (1 / 2 : ℝ) ^ (m i : ℕ)
      let w : ι → SlabTestFn k (slabInterior l O) := fun i =>
        ⟨fun p => radialCutoff (a, z i) (r i) p * v.toFun p,
          (contDiff_radialCutoff (a, z i) (r i)).mul v.contDiff,
          v.hasCompactSupport.mul_left,
          (show tsupport (radialCutoff (a, z i) (r i) * v.toFun) ⊆ tsupport v.toFun from
            tsupport_mul_subset_right).trans v.tsupport_subset⟩
      (∀ i ∈ I, tsupport (w i).toFun ⊆ euclBall (a, z i) (r i)) ∧
      (∑ i ∈ I, slabForm E (w i).toFun (w i).toFun) ≤
        (1 + 2 * (I.card : ℝ) * cutCrossConst E r₀ *
          (1 + 2 * (2 / ((k : ℝ) - 1)) ^ 2) * coercConst l E / (K : ℝ)) *
          slabForm E v.toFun v.toFun := by
  set rK : ℝ := r₀ * (1 / 2 : ℝ) ^ K
  have hrK_pos : 0 < rK := by positivity
  have hrm_pos : ∀ j : Fin K, 0 < r₀ * (1 / 2 : ℝ) ^ (j : ℕ) := fun j => by positivity
  have hrm_le : ∀ j : Fin K, r₀ * (1 / 2 : ℝ) ^ (j : ℕ) ≤ r₀ := fun j => by
    have : (1 / 2 : ℝ) ^ (j : ℕ) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num); nlinarith
  have hrK_le_half : ∀ j : Fin K, rK ^ 2 ≤ (r₀ * (1 / 2 : ℝ) ^ (j : ℕ)) ^ 2 / 4 := fun j => by
    have hpow : (1 / 2 : ℝ) ^ K ≤ (1 / 2 : ℝ) ^ ((j : ℕ) + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) j.isLt
    have hsq : rK ≤ r₀ * (1 / 2 : ℝ) ^ ((j : ℕ) + 1) := mul_le_mul_of_nonneg_left hpow hr₀.le
    have heq : (r₀ * (1 / 2 : ℝ) ^ ((j : ℕ) + 1)) ^ 2 = (r₀ * (1 / 2 : ℝ) ^ (j : ℕ)) ^ 2 / 4 := by
      rw [pow_succ]; ring
    nlinarith [hrK_pos]
  have hex_m : ∀ i : ι, ∃ mi : Fin K,
      ∫ p in euclAnnulus (a, z i) (r₀ * (1 / 2 : ℝ) ^ (mi : ℕ)),
        (gradSq v.toFun p + 2 * ((v.toFun p) ^ 2 / (rSq (p - (a, z i)) + rK ^ 2))) ≤
      ((1 + 2 * (2 / ((k : ℝ) - 1)) ^ 2) / (K : ℝ)) * ∫ p : SlabPoint k, gradSq v.toFun p := by
    intro i
    let g : SlabPoint k → ℝ := fun p =>
      gradSq v.toFun p + 2 * ((v.toFun p) ^ 2 / (rSq (p - (a, z i)) + rK ^ 2))
    have hInt_h := integrable_hardy_reg (a, z i) hrK_pos v.contDiff v.hasCompactSupport
    have hg_int : Integrable g := (integrable_gradSq v.contDiff v.hasCompactSupport).add (hInt_h.const_mul 2)
    let A : Fin K → Set (SlabPoint k) := fun j => euclAnnulus (a, z i) (r₀ * (1 / 2 : ℝ) ^ (j : ℕ))
    have hA_disj : Pairwise (Function.onFun Disjoint A) := by
      intro j₁ j₂ hne
      rw [Function.onFun, Set.disjoint_left]
      intro p hp₁ hp₂
      have hsep : ∀ a₁ a₂ : Fin K, (a₁ : ℕ) < (a₂ : ℕ) → p ∈ A a₁ → p ∈ A a₂ → False := by
        intro a₁ a₂ hlt ha₁ ha₂
        have hpow : (1 / 2 : ℝ) ^ (a₂ : ℕ) ≤ (1 / 2 : ℝ) ^ ((a₁ : ℕ) + 1) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hlt
        have h1 : r₀ * (1 / 2 : ℝ) ^ (a₂ : ℕ) ≤ r₀ * (1 / 2 : ℝ) ^ ((a₁ : ℕ) + 1) :=
          mul_le_mul_of_nonneg_left hpow hr₀.le
        have heq : (r₀ * (1 / 2 : ℝ) ^ ((a₁ : ℕ) + 1)) ^ 2 = (r₀ * (1 / 2 : ℝ) ^ (a₁ : ℕ)) ^ 2 / 4 := by
          rw [pow_succ]; ring
        have h2 : (r₀ * (1 / 2 : ℝ) ^ (a₂ : ℕ)) ^ 2 ≤ (r₀ * (1 / 2 : ℝ) ^ (a₁ : ℕ)) ^ 2 / 4 := by
          nlinarith [hrm_pos a₂]
        linarith [ha₁.1, ha₂.2]
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact hsep j₁ j₂ hlt hp₁ hp₂
      · exact hsep j₂ j₁ hgt hp₂ hp₁
    have hsum_eq : ∑ j : Fin K, ∫ p in A j, g p = ∫ p in ⋃ j ∈ (Finset.univ : Finset (Fin K)), A j, g p :=
      (MeasureTheory.integral_biUnion_finset Finset.univ (fun j _ => measurableSet_euclAnnulus _ _)
        (fun j₁ _ j₂ _ hne => hA_disj hne) (fun j _ => hg_int.integrableOn)).symm
    have hsum_le : ∑ j : Fin K, ∫ p in A j, g p ≤
        (1 + 2 * (2 / ((k : ℝ) - 1)) ^ 2) * ∫ p : SlabPoint k, gradSq v.toFun p := by
      rw [hsum_eq]
      calc ∫ p in ⋃ j ∈ (Finset.univ : Finset (Fin K)), A j, g p
          ≤ ∫ p : SlabPoint k, g p := setIntegral_le_integral hg_int (.of_forall fun p =>
            add_nonneg (gradSq_nonneg _ p) (mul_nonneg zero_le_two
              (div_nonneg (sq_nonneg _) (add_nonneg (rSq_nonneg _) (sq_nonneg _)))))
        _ = (∫ p, gradSq v.toFun p) + 2 * ∫ p, (v.toFun p) ^ 2 / (rSq (p - (a, z i)) + rK ^ 2) := by
            rw [integral_add (integrable_gradSq v.contDiff v.hasCompactSupport) (hInt_h.const_mul 2),
              integral_const_mul]
        _ ≤ (∫ p, gradSq v.toFun p) + 2 * ((2 / ((k : ℝ) - 1)) ^ 2 * ∫ p, gradSq v.toFun p) := by
            linarith [hardy_reg_shift hk (a, z i) hrK_pos v.contDiff v.hasCompactSupport]
        _ = (1 + 2 * (2 / ((k : ℝ) - 1)) ^ 2) * ∫ p, gradSq v.toFun p := by ring
    obtain ⟨mi, hmi⟩ := exists_fin_le_avg hK (fun j : Fin K => ∫ p in A j, g p)
    refine ⟨mi, ?_⟩
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    have hle := hmi.trans hsum_le
    calc ∫ p in A mi, g p = ((K : ℝ) * ∫ p in A mi, g p) / (K : ℝ) := by field_simp [hK_pos.ne']
      _ ≤ ((1 + 2 * (2 / ((k : ℝ) - 1)) ^ 2) * ∫ p, gradSq v.toFun p) / (K : ℝ) :=
          div_le_div_of_nonneg_right hle hK_pos.le
      _ = ((1 + 2 * (2 / ((k : ℝ) - 1)) ^ 2) / (K : ℝ)) * ∫ p, gradSq v.toFun p := by ring
  choose m hm using hex_m
  refine ⟨m, ?_, ?_⟩
  · intro i _
    exact (show tsupport (radialCutoff (a, z i) (r₀ * (1 / 2 : ℝ) ^ (m i : ℕ)) * v.toFun) ⊆
      tsupport (radialCutoff (a, z i) (r₀ * (1 / 2 : ℝ) ^ (m i : ℕ))) from tsupport_mul_subset_left).trans
      (tsupport_radialCutoff_subset (a, z i) (hrm_pos (m i)))
  let r : ι → ℝ := fun i => r₀ * (1 / 2 : ℝ) ^ (m i : ℕ)
  let w : ι → SlabTestFn k (slabInterior l O) := fun i =>
    ⟨fun p => radialCutoff (a, z i) (r i) p * v.toFun p,
      (contDiff_radialCutoff (a, z i) (r i)).mul v.contDiff,
      v.hasCompactSupport.mul_left,
      (show tsupport (radialCutoff (a, z i) (r i) * v.toFun) ⊆ tsupport v.toFun from
        tsupport_mul_subset_right).trans v.tsupport_subset⟩
  let W : SlabTestFn k (slabInterior l O) := ∑ i ∈ I, w i
  let rem : SlabTestFn k (slabInterior l O) := v - W
  have hQ_v : slabForm E v.toFun v.toFun =
      slabForm E rem.toFun rem.toFun + 2 * slabForm E W.toFun rem.toFun + slabForm E W.toFun W.toFun := by
    have hv_eq : v = rem + W := (sub_add_cancel v W).symm
    change slabFormCLM k (slabInterior l O) E v v = _
    rw [hv_eq]
    have hLadd : ∀ x y z' : SlabTestFn k (slabInterior l O),
        slabFormCLM k (slabInterior l O) E (x + y) z' =
          slabFormCLM k (slabInterior l O) E x z' + slabFormCLM k (slabInterior l O) E y z' :=
      fun x y z' => by rw [map_add]; rfl
    rw [hLadd, map_add, map_add]
    have hsym : slabFormCLM k (slabInterior l O) E rem W = slabFormCLM k (slabInterior l O) E W rem :=
      slabForm_symm_test E rem W
    rw [hsym]; change _ = slabFormCLM k (slabInterior l O) E rem rem +
      2 * slabFormCLM k (slabInterior l O) E W rem + slabFormCLM k (slabInterior l O) E W W; ring
  have hQ_W_rem : slabForm E W.toFun rem.toFun = ∑ i ∈ I, slabForm E (w i).toFun rem.toFun :=
    slabForm_sum_left E I w rem
  have hw_supp : ∀ i ∈ I, tsupport (w i).toFun ⊆ euclBall (a, z i) r₀ := fun i _ => by
    refine ((show tsupport (radialCutoff (a, z i) (r i) * v.toFun) ⊆
      tsupport (radialCutoff (a, z i) (r i)) from tsupport_mul_subset_left).trans
      (tsupport_radialCutoff_subset (a, z i) (hrm_pos (m i)))).trans fun p hp => ?_
    change rSq (p - (a, z i)) < (r i) ^ 2 at hp
    show rSq (p - (a, z i)) < r₀ ^ 2
    have := hrm_le (m i); nlinarith [hrm_pos (m i)]
  have hQ_WW : slabForm E W.toFun W.toFun = ∑ i ∈ I, slabForm E (w i).toFun (w i).toFun := by
    rw [slabForm_sum_left E I w W]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [slabForm_sum_right E I (w i) w, Finset.sum_eq_single i]
    · intro j hj hji
      exact slabForm_eq_zero_of_disjoint_tsupport E
        ((hdisj i hi j hj hji.symm).mono (hw_supp i hi) (hw_supp j hj))
    · intro hi'; exact (hi' hi).elim
  have hrem_nn : 0 ≤ slabForm E rem.toFun rem.toFun := (uniform_coercivity_testFn hl hE rem).1
  have hcross : ∀ i ∈ I, |slabForm E (w i).toFun rem.toFun| ≤
      cutCrossConst E r₀ * ((1 + 2 * (2 / ((k : ℝ) - 1)) ^ 2) / (K : ℝ)) *
        ∫ p : SlabPoint k, gradSq v.toFun p := by
    intro i hi
    have hrem_loc : ∀ q ∈ euclBall (a, z i) (r i),
        rem.toFun q = (1 - radialCutoff (a, z i) (r i) q) * v.toFun q := by
      intro q hq
      change v.toFun q + -(W.toFun q) = _
      rw [slabTestFn_finset_sum_toFun I w q]
      have hq_r0 : q ∈ euclBall (a, z i) r₀ := by
        change rSq (q - (a, z i)) < (r i) ^ 2 at hq
        show rSq (q - (a, z i)) < r₀ ^ 2
        have := hrm_le (m i); nlinarith [hrm_pos (m i)]
      have hsum_single : ∑ j ∈ I, (w j).toFun q = (w i).toFun q :=
        Finset.sum_eq_single i (fun j hj hji => image_eq_zero_of_notMem_tsupport fun hmem =>
          Set.disjoint_left.mp (hdisj i hi j hj hji.symm) hq_r0 (hw_supp j hj hmem)) (fun h => (h hi).elim)
      rw [hsum_single]; change v.toFun q + -(radialCutoff (a, z i) (r i) q * v.toFun q) = _; ring
    have hzero_out : ∀ p : SlabPoint k, p ∉ euclAnnulus (a, z i) (r i) →
        gradInner (w i).toFun rem.toFun p - E * ((w i).toFun p * rem.toFun p) = 0 := by
      intro p hp
      simp only [euclAnnulus, Set.mem_ofPred_eq, not_and_or, not_le, not_lt] at hp
      rcases hp with hlt | hge
      · have hopen : IsOpen {q : SlabPoint k | rSq (q - (a, z i)) < (r i) ^ 2 / 4} :=
          isOpen_lt (contDiff_rSq.continuous.comp (continuous_id.sub continuous_const)) continuous_const
        have hrem0 : rem.toFun =ᶠ[𝓝 p] fun _ => (0 : ℝ) :=
          Filter.eventually_of_mem (hopen.mem_nhds hlt) fun q hq => by
            change rSq (q - (a, z i)) < (r i) ^ 2 / 4 at hq
            have hq_ball : q ∈ euclBall (a, z i) (r i) := by
              show rSq (q - (a, z i)) < (r i) ^ 2; linarith [sq_pos_of_pos (hrm_pos (m i))]
            rw [hrem_loc q hq_ball, radialCutoff_eq_one (a, z i) (hrm_pos (m i)) hq.le]; ring
        have hfd : fderiv ℝ rem.toFun p = 0 := by
          simpa using (hasFDerivAt_const (0 : ℝ) p).congr_of_eventuallyEq hrem0 |>.fderiv
        simp [gradInner, pdT, pdY, hfd, hrem0.eq_of_nhds]
      · have hgt : 3 / 4 * (r i) ^ 2 < rSq (p - (a, z i)) := by linarith [sq_pos_of_pos (hrm_pos (m i))]
        have hopen : IsOpen {q : SlabPoint k | 3 / 4 * (r i) ^ 2 < rSq (q - (a, z i))} :=
          isOpen_lt continuous_const (contDiff_rSq.continuous.comp (continuous_id.sub continuous_const))
        have hw0 : (w i).toFun =ᶠ[𝓝 p] fun _ => (0 : ℝ) :=
          Filter.eventually_of_mem (hopen.mem_nhds hgt) fun q hq => by
            change radialCutoff (a, z i) (r i) q * v.toFun q = 0
            rw [radialCutoff_eq_zero (a, z i) (hrm_pos (m i)) (le_of_lt hq), zero_mul]
        have hfd : fderiv ℝ (w i).toFun p = 0 := by
          simpa using (hasFDerivAt_const (0 : ℝ) p).congr_of_eventuallyEq hw0 |>.fderiv
        simp [gradInner, pdT, pdY, hfd, hw0.eq_of_nhds]
    have hpt_in : ∀ p ∈ euclAnnulus (a, z i) (r i),
        |gradInner (w i).toFun rem.toFun p - E * ((w i).toFun p * rem.toFun p)| ≤
          cutCrossConst E r₀ *
            (gradSq v.toFun p + 2 * ((v.toFun p) ^ 2 / (rSq (p - (a, z i)) + rK ^ 2))) := by
      intro p hp
      set χ := radialCutoff (a, z i) (r i)
      have hχ_diff : DifferentiableAt ℝ χ p :=
        ((contDiff_radialCutoff (a, z i) (r i)).of_le
          (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).differentiable one_ne_zero p
      have hv_diff : DifferentiableAt ℝ v.toFun p :=
        (v.contDiff.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).differentiable one_ne_zero p
      have hrem_eq_nhds : rem.toFun =ᶠ[𝓝 p] fun q => (1 - χ q) * v.toFun q :=
        Filter.eventually_of_mem ((isOpen_euclBall (a, z i) (r i)).mem_nhds hp.2) fun q hq =>
          hrem_loc q hq
      have hrem_fderiv : fderiv ℝ rem.toFun p = fderiv ℝ (fun q => (1 - χ q) * v.toFun q) p :=
        hrem_eq_nhds.fderiv_eq
      have h1χ_diff : DifferentiableAt ℝ (fun q => 1 - χ q) p := (differentiableAt_const 1).sub hχ_diff
      have hpdT_1χ : pdT (fun q => 1 - χ q) p = -pdT χ p := by
        change fderiv ℝ (fun q => (1 : ℝ) - χ q) p (1, 0) = _; rw [fderiv_const_sub]; rfl
      have hpdY_1χ : ∀ j : Fin k, pdY j (fun q => 1 - χ q) p = -pdY j χ p := fun j => by
        change fderiv ℝ (fun q => (1 : ℝ) - χ q) p (0, EuclideanSpace.single j 1) = _
        rw [fderiv_const_sub]; rfl
      have hpdT_w : pdT (w i).toFun p = pdT χ p * v.toFun p + χ p * pdT v.toFun p := pdT_mul hχ_diff hv_diff
      have hpdY_w : ∀ j : Fin k, pdY j (w i).toFun p = pdY j χ p * v.toFun p + χ p * pdY j v.toFun p :=
        fun j => pdY_mul j hχ_diff hv_diff
      have hpdT_rem : pdT rem.toFun p = -pdT χ p * v.toFun p + (1 - χ p) * pdT v.toFun p := by
        change fderiv ℝ rem.toFun p (1, 0) = _; rw [hrem_fderiv]
        change pdT (fun q => (1 - χ q) * v.toFun q) p = _; rw [pdT_mul h1χ_diff hv_diff, hpdT_1χ]
      have hpdY_rem : ∀ j : Fin k, pdY j rem.toFun p = -pdY j χ p * v.toFun p + (1 - χ p) * pdY j v.toFun p := fun j => by
        change fderiv ℝ rem.toFun p (0, EuclideanSpace.single j 1) = _; rw [hrem_fderiv]
        change pdY j (fun q => (1 - χ q) * v.toFun q) p = _; rw [pdY_mul j h1χ_diff hv_diff, hpdY_1χ]
      have hgrad_id : gradInner (w i).toFun rem.toFun p =
          χ p * (1 - χ p) * gradSq v.toFun p + (1 - 2 * χ p) * (v.toFun p * gradInner v.toFun χ p) -
            (v.toFun p) ^ 2 * gradSq χ p := by
        simp only [gradInner, gradSq, hpdT_w, hpdT_rem, hpdY_w, hpdY_rem]
        have hsum_id : ∑ j : Fin k,
            (pdY j χ p * v.toFun p + χ p * pdY j v.toFun p) *
              (-pdY j χ p * v.toFun p + (1 - χ p) * pdY j v.toFun p) =
            χ p * (1 - χ p) * (∑ j : Fin k, pdY j v.toFun p * pdY j v.toFun p) +
              (1 - 2 * χ p) * (v.toFun p * ∑ j : Fin k, pdY j v.toFun p * pdY j χ p) -
              (v.toFun p) ^ 2 * (∑ j : Fin k, pdY j χ p * pdY j χ p) := by
          have ht : ∀ j : Fin k,
              (pdY j χ p * v.toFun p + χ p * pdY j v.toFun p) *
                (-pdY j χ p * v.toFun p + (1 - χ p) * pdY j v.toFun p) =
              χ p * (1 - χ p) * (pdY j v.toFun p * pdY j v.toFun p) +
                ((1 - 2 * χ p) * v.toFun p) * (pdY j v.toFun p * pdY j χ p) -
                (v.toFun p) ^ 2 * (pdY j χ p * pdY j χ p) := fun _ => by ring
          simp_rw [ht, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
        rw [hsum_id]; ring
      have hχ0 := radialCutoff_nonneg (a, z i) (r i) p
      have hχ1 := radialCutoff_le_one (a, z i) (r i) p
      have hχprod_nn : 0 ≤ χ p * (1 - χ p) := mul_nonneg hχ0 (by linarith)
      have hχprod_le : χ p * (1 - χ p) ≤ 1 := by nlinarith
      have h12χ : |1 - 2 * χ p| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hcross_amgm : |v.toFun p * gradInner v.toFun χ p| ≤
          (1 / 2 : ℝ) * (gradSq v.toFun p + (v.toFun p) ^ 2 * gradSq χ p) := by
        have h := abs_two_mul_gradInner_le v.toFun χ (v.toFun p) p
        rw [mul_assoc, abs_mul, abs_of_pos zero_lt_two] at h; linarith
      have hgradχ := gradSq_radialCutoff_le_on_annulus (a, z i) (hrm_pos (m i)) hp
      have hrSq_pos : 0 < rSq (p - (a, z i)) := lt_of_lt_of_le (by positivity) hp.1
      have hreg_v : (v.toFun p) ^ 2 / rSq (p - (a, z i)) ≤
          2 * ((v.toFun p) ^ 2 / (rSq (p - (a, z i)) + rK ^ 2)) := by
        have hreg : 1 / rSq (p - (a, z i)) ≤ 2 / (rSq (p - (a, z i)) + rK ^ 2) := by
          rw [div_le_div_iff₀ hrSq_pos (add_pos hrSq_pos (sq_pos_of_pos hrK_pos))]
          linarith [hrK_le_half (m i), hp.1]
        calc (v.toFun p) ^ 2 / rSq (p - (a, z i))
            = (v.toFun p) ^ 2 * (1 / rSq (p - (a, z i))) := by ring
          _ ≤ (v.toFun p) ^ 2 * (2 / (rSq (p - (a, z i)) + rK ^ 2)) :=
              mul_le_mul_of_nonneg_left hreg (sq_nonneg _)
          _ = 2 * ((v.toFun p) ^ 2 / (rSq (p - (a, z i)) + rK ^ 2)) := by ring
      have hv2_le : (v.toFun p) ^ 2 ≤ r₀ ^ 2 * ((v.toFun p) ^ 2 / rSq (p - (a, z i))) := by
        have hr_le_r0 : rSq (p - (a, z i)) ≤ r₀ ^ 2 := by
          have := hrm_le (m i); nlinarith [hp.2, hrm_pos (m i)]
        calc (v.toFun p) ^ 2 = 1 * (v.toFun p) ^ 2 := (one_mul _).symm
          _ ≤ (r₀ ^ 2 / rSq (p - (a, z i))) * (v.toFun p) ^ 2 :=
              mul_le_mul_of_nonneg_right ((one_le_div hrSq_pos).mpr hr_le_r0) (sq_nonneg _)
          _ = r₀ ^ 2 * ((v.toFun p) ^ 2 / rSq (p - (a, z i))) := by ring
      have hv_gradχ : (v.toFun p) ^ 2 * gradSq χ p ≤
          4 * radialBumpDerivBound ^ 2 * ((v.toFun p) ^ 2 / rSq (p - (a, z i))) := by
        calc (v.toFun p) ^ 2 * gradSq χ p
            ≤ (v.toFun p) ^ 2 * (4 * radialBumpDerivBound ^ 2 / rSq (p - (a, z i))) :=
              mul_le_mul_of_nonneg_left hgradχ (sq_nonneg _)
          _ = 4 * radialBumpDerivBound ^ 2 * ((v.toFun p) ^ 2 / rSq (p - (a, z i))) := by ring
      have hterm1 : |χ p * (1 - χ p) * gradSq v.toFun p| ≤ gradSq v.toFun p := by
        rw [abs_of_nonneg (mul_nonneg hχprod_nn (gradSq_nonneg v.toFun p))]
        nlinarith [gradSq_nonneg v.toFun p]
      have hterm2 : |(1 - 2 * χ p) * (v.toFun p * gradInner v.toFun χ p)| ≤
          (1 / 2 : ℝ) * (gradSq v.toFun p + (v.toFun p) ^ 2 * gradSq χ p) := by
        rw [abs_mul]
        calc |1 - 2 * χ p| * |v.toFun p * gradInner v.toFun χ p|
            ≤ 1 * |v.toFun p * gradInner v.toFun χ p| := mul_le_mul_of_nonneg_right h12χ (abs_nonneg _)
          _ ≤ (1 / 2 : ℝ) * (gradSq v.toFun p + (v.toFun p) ^ 2 * gradSq χ p) := by linarith
      have hterm3 : |(v.toFun p) ^ 2 * gradSq χ p| = (v.toFun p) ^ 2 * gradSq χ p :=
        abs_of_nonneg (mul_nonneg (sq_nonneg _) (gradSq_nonneg χ p))
      have hterm4 : |E * ((w i).toFun p * rem.toFun p)| ≤
          |E| * r₀ ^ 2 * ((v.toFun p) ^ 2 / rSq (p - (a, z i))) := by
        have hwr : (w i).toFun p * rem.toFun p = χ p * (1 - χ p) * (v.toFun p) ^ 2 := by
          rw [hrem_loc p hp.2]; change (χ p * v.toFun p) * ((1 - χ p) * v.toFun p) = _; ring
        rw [hwr, abs_mul, abs_mul, abs_of_nonneg hχprod_nn, abs_of_nonneg (sq_nonneg (v.toFun p))]
        calc |E| * (χ p * (1 - χ p) * (v.toFun p) ^ 2)
            ≤ |E| * (v.toFun p) ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (v.toFun p)]) (abs_nonneg E)
          _ ≤ |E| * (r₀ ^ 2 * ((v.toFun p) ^ 2 / rSq (p - (a, z i)))) := mul_le_mul_of_nonneg_left hv2_le (abs_nonneg E)
          _ = |E| * r₀ ^ 2 * ((v.toFun p) ^ 2 / rSq (p - (a, z i))) := by ring
      have htri : |gradInner (w i).toFun rem.toFun p - E * ((w i).toFun p * rem.toFun p)| ≤
          |χ p * (1 - χ p) * gradSq v.toFun p| + |(1 - 2 * χ p) * (v.toFun p * gradInner v.toFun χ p)| +
            |(v.toFun p) ^ 2 * gradSq χ p| + |E * ((w i).toFun p * rem.toFun p)| := by
        rw [hgrad_id]
        have h1 := abs_sub (χ p * (1 - χ p) * gradSq v.toFun p +
          (1 - 2 * χ p) * (v.toFun p * gradInner v.toFun χ p) - (v.toFun p) ^ 2 * gradSq χ p)
          (E * ((w i).toFun p * rem.toFun p))
        have h2 := abs_sub (χ p * (1 - χ p) * gradSq v.toFun p +
          (1 - 2 * χ p) * (v.toFun p * gradInner v.toFun χ p)) ((v.toFun p) ^ 2 * gradSq χ p)
        have h3 := abs_add_le (χ p * (1 - χ p) * gradSq v.toFun p)
          ((1 - 2 * χ p) * (v.toFun p * gradInner v.toFun χ p))
        linarith
      have h1 : (3 / 2 : ℝ) * gradSq v.toFun p ≤ cutCrossConst E r₀ * gradSq v.toFun p :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (gradSq_nonneg v.toFun p)
      have h2 : (6 * radialBumpDerivBound ^ 2 + |E| * r₀ ^ 2) * ((v.toFun p) ^ 2 / rSq (p - (a, z i))) ≤
          cutCrossConst E r₀ * (2 * ((v.toFun p) ^ 2 / (rSq (p - (a, z i)) + rK ^ 2))) :=
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (div_nonneg (sq_nonneg _) hrSq_pos.le)).trans
          (mul_le_mul_of_nonneg_left hreg_v (cutCrossConst_pos E r₀).le)
      linarith
    have hInt_wr : Integrable (fun p => gradInner (w i).toFun rem.toFun p - E * ((w i).toFun p * rem.toFun p)) := by
      have hw1 : ContDiff ℝ (1 : WithTop ℕ∞) (w i).toFun :=
        (w i).contDiff.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)
      have hr1 : ContDiff ℝ (1 : WithTop ℕ∞) rem.toFun :=
        rem.contDiff.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)
      have h1 : Integrable (gradInner (w i).toFun rem.toFun) := by
        refine (((hw1.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
          ((hr1.continuous_fderiv one_ne_zero).clm_apply continuous_const)).integrable_of_hasCompactSupport
          ((HasCompactSupport.comp_left ((w i).hasCompactSupport.fderiv ℝ)
            (g := fun L : SlabPoint k →L[ℝ] ℝ => L (1, 0)) rfl).mul_right) |>.add ?_
        have hsum : ∀ s : Finset (Fin k),
            Integrable (fun p => ∑ j ∈ s, pdY j (w i).toFun p * pdY j rem.toFun p) := by
          intro s; induction s using Finset.induction_on with
          | empty => simp
          | @insert j s hj ih =>
            have ht : Integrable (fun p => pdY j (w i).toFun p * pdY j rem.toFun p) :=
              (((hw1.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
                ((hr1.continuous_fderiv one_ne_zero).clm_apply continuous_const)).integrable_of_hasCompactSupport
                ((HasCompactSupport.comp_left ((w i).hasCompactSupport.fderiv ℝ)
                  (g := fun L : SlabPoint k →L[ℝ] ℝ => L (0, EuclideanSpace.single j 1)) rfl).mul_right)
            exact (ht.add ih).congr (.of_forall fun p => by simp [Finset.sum_insert hj])
        exact hsum Finset.univ
      exact h1.sub ((((w i).contDiff.continuous.mul rem.contDiff.continuous).integrable_of_hasCompactSupport
        (w i).hasCompactSupport.mul_right).const_mul E)
    have hInt_rhs : Integrable (fun p =>
        cutCrossConst E r₀ * (gradSq v.toFun p + 2 * ((v.toFun p) ^ 2 / (rSq (p - (a, z i)) + rK ^ 2)))) :=
      ((integrable_gradSq v.contDiff v.hasCompactSupport).add
        ((integrable_hardy_reg (a, z i) hrK_pos v.contDiff v.hasCompactSupport).const_mul 2)).const_mul _
    calc |slabForm E (w i).toFun rem.toFun|
        = |∫ p in euclAnnulus (a, z i) (r i),
            (gradInner (w i).toFun rem.toFun p - E * ((w i).toFun p * rem.toFun p))| := by
          rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hzero_out]; rfl
      _ ≤ ∫ p in euclAnnulus (a, z i) (r i),
            |gradInner (w i).toFun rem.toFun p - E * ((w i).toFun p * rem.toFun p)| := abs_integral_le_integral_abs
      _ ≤ ∫ p in euclAnnulus (a, z i) (r i),
            cutCrossConst E r₀ *
              (gradSq v.toFun p + 2 * ((v.toFun p) ^ 2 / (rSq (p - (a, z i)) + rK ^ 2))) :=
          setIntegral_mono_on hInt_wr.norm.integrableOn hInt_rhs.integrableOn
            (measurableSet_euclAnnulus _ _) hpt_in
      _ = cutCrossConst E r₀ * ∫ p in euclAnnulus (a, z i) (r i),
            (gradSq v.toFun p + 2 * ((v.toFun p) ^ 2 / (rSq (p - (a, z i)) + rK ^ 2))) := integral_const_mul _ _
      _ ≤ cutCrossConst E r₀ * (((1 + 2 * (2 / ((k : ℝ) - 1)) ^ 2) / (K : ℝ)) * ∫ p, gradSq v.toFun p) :=
          mul_le_mul_of_nonneg_left (hm i) (cutCrossConst_pos E r₀).le
      _ = cutCrossConst E r₀ * ((1 + 2 * (2 / ((k : ℝ) - 1)) ^ 2) / (K : ℝ)) * ∫ p, gradSq v.toFun p := by ring
  have hsum_cross : |∑ i ∈ I, slabForm E (w i).toFun rem.toFun| ≤
      (I.card : ℝ) * (cutCrossConst E r₀ * ((1 + 2 * (2 / ((k : ℝ) - 1)) ^ 2) / (K : ℝ)) *
        ∫ p : SlabPoint k, gradSq v.toFun p) :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hcross).trans (by simp [Finset.sum_const, nsmul_eq_mul]))
  have h2cross : -2 * (∑ i ∈ I, slabForm E (w i).toFun rem.toFun) ≤
      2 * (I.card : ℝ) * cutCrossConst E r₀ * (1 + 2 * (2 / ((k : ℝ) - 1)) ^ 2) *
        coercConst l E / (K : ℝ) * slabForm E v.toFun v.toFun := by
    have hC_nn : 0 ≤ (I.card : ℝ) * (cutCrossConst E r₀ * ((1 + 2 * (2 / ((k : ℝ) - 1)) ^ 2) / (K : ℝ))) := by
      have := (cutCrossConst_pos E r₀).le; positivity
    have h1 : -(∑ i ∈ I, slabForm E (w i).toFun rem.toFun) ≤
        ((I.card : ℝ) * (cutCrossConst E r₀ * ((1 + 2 * (2 / ((k : ℝ) - 1)) ^ 2) / (K : ℝ)))) *
          (coercConst l E * slabForm E v.toFun v.toFun) := by
      calc -(∑ i ∈ I, slabForm E (w i).toFun rem.toFun)
          ≤ |∑ i ∈ I, slabForm E (w i).toFun rem.toFun| := neg_le_abs _
        _ ≤ ((I.card : ℝ) * (cutCrossConst E r₀ * ((1 + 2 * (2 / ((k : ℝ) - 1)) ^ 2) / (K : ℝ)))) *
              ∫ p, gradSq v.toFun p := by linarith [hsum_cross]
        _ ≤ ((I.card : ℝ) * (cutCrossConst E r₀ * ((1 + 2 * (2 / ((k : ℝ) - 1)) ^ 2) / (K : ℝ)))) *
              (coercConst l E * slabForm E v.toFun v.toFun) :=
            mul_le_mul_of_nonneg_left (uniform_coercivity_testFn hl hE v).2 hC_nn
    have hrew : 2 * (((I.card : ℝ) * (cutCrossConst E r₀ * ((1 + 2 * (2 / ((k : ℝ) - 1)) ^ 2) / (K : ℝ)))) *
        (coercConst l E * slabForm E v.toFun v.toFun)) =
        2 * (I.card : ℝ) * cutCrossConst E r₀ * (1 + 2 * (2 / ((k : ℝ) - 1)) ^ 2) *
          coercConst l E / (K : ℝ) * slabForm E v.toFun v.toFun := by ring
    linarith
  have heq_final : ∑ i ∈ I, slabForm E (w i).toFun (w i).toFun =
      slabForm E v.toFun v.toFun - slabForm E rem.toFun rem.toFun -
        2 * ∑ i ∈ I, slabForm E (w i).toFun rem.toFun := by
    rw [hQ_v, hQ_W_rem, hQ_WW]; ring
  linarith

/-! ## 6. Lower bound, upper bound, and sharp small-window capacity asymptotic -/

lemma rpow_neg_mul_pow_eq_one {k : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ε ^ (-(k + 1 : ℝ)) * ε ^ (k + 1) = 1 := by
  rw [← Real.rpow_natCast ε (k + 1), ← Real.rpow_add hε]
  have h0 : -(k + 1 : ℝ) + ((k + 1 : ℕ) : ℝ) = 0 := by push_cast; ring
  rw [h0, Real.rpow_zero]

/-- Sharp lower bound on the diagonal quadratic form `midInner φ φ` as `ε → 0⁺`. -/
lemma eventually_lower_bound_diag {k : ℕ} (hk : 2 ≤ k)
    {l E a : ℝ} (hl : 0 < l) (hE : E < Real.pi ^ 2 / l ^ 2) (ha0 : 0 < a) (hal : a < l)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : ι → Euc k) (b : ι → ℝ) (hb : ∀ i, 0 ≤ b i)
    {R : ℝ} (hR : 0 < R) (_hRa : R < min a (l - a))
    (hdisj : Pairwise (fun i j => Disjoint (Metric.ball (z i) R) (Metric.ball (z j) R)))
    (O : ℝ → Set (SlabPoint k))
    (hO_sub : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i : ι,
      windowDomain k a (z i) R (ε * b i) ⊆ slabInterior l (O ε))
    {φ : Euc k → ℝ} (hφ : MemLp φ 2 volume) (hφ_cont : ∀ i : ι, ContinuousAt φ (z i))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      windowCapacityConst k * (∑ i : ι, (b i) ^ (k + 1) * (φ (z i)) ^ 2) - η ≤
        ε ^ (-(k + 1 : ℝ)) * midInner hl hE ha0.le hal.le (O ε) (hφ.toLp φ) (hφ.toLp φ) := by
  set S : ℝ := ∑ i : ι, (b i) ^ (k + 1) * (φ (z i)) ^ 2
  set κ := windowCapacityConst k
  have hκ_pos : 0 < κ := windowCapacityConst_pos hk
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ => mul_nonneg (pow_nonneg (hb i) _) (sq_nonneg _)
  by_cases hS0 : S = 0
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have hnn := mul_nonneg (Real.rpow_nonneg (le_of_lt hε) (-(k + 1 : ℝ)))
      (midInner_self_nonneg hl hE ha0.le hal.le (O ε) (hφ.toLp φ))
    change κ * S - η ≤ _; rw [hS0, mul_zero]; linarith
  have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
  let I_nz : Finset ι := Finset.univ.filter fun i => 0 < b i ∧ φ (z i) ≠ 0
  have hS_eq : ∑ i ∈ I_nz, (b i) ^ (k + 1) * (φ (z i)) ^ 2 = S := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
    simp only [I_nz, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_lt, not_not] at hi
    rcases hi with hbi | hφi
    · simp [le_antisymm hbi (hb i)]
    · simp [hφi]
  have hInz_ne : I_nz.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hS_eq; linarith
  have hex_δ₁ : ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ < 1 / 2 ∧ δ₁ < κ ∧
      κ * S - η ≤ ((1 - δ₁) ^ 2 / (1 + δ₁)) * (κ - δ₁) * S := by
    have hcont : ContinuousAt (fun x : ℝ => ((1 - x) ^ 2 / (1 + x)) * (κ - x) * S) 0 := by
      fun_prop (disch := norm_num)
    have hval : ((1 - (0 : ℝ)) ^ 2 / (1 + 0)) * (κ - 0) * S = κ * S := by norm_num
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp
      (hcont.preimage_mem_nhds (Ioi_mem_nhds (show κ * S - η < _ by rw [hval]; linarith)))
    set δ₁ := min (r / 2) (min (1 / 4) (κ / 2))
    have hδ₁_pos : 0 < δ₁ := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
    refine ⟨δ₁, hδ₁_pos, lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num),
      lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by linarith), le_of_lt (hr_sub ?_)⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ₁_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  obtain ⟨δ₁, hδ₁_pos, hδ₁_half, hδ₁_κ, hδ₁_ineq⟩ := hex_δ₁
  have hex_u : ∃ (s : ℝ) (_hs : 1 < s) (u : SlabTestFn k (modelWindowDomain k s)),
      0 < ∫ p : SlabPoint k, gradSq u.toFun p ∧ 0 < ∫ y : Euc k, u.toFun (0, y) ∧
      κ - δ₁ ≤ (∫ y : Euc k, u.toFun (0, y)) ^ 2 / (∫ p : SlabPoint k, gradSq u.toFun p) := by
    obtain ⟨_, ⟨s, hs, rfl⟩, hlt_s⟩ := exists_lt_of_lt_csSup
      (⟨capAt k 2, 2, by norm_num, rfl⟩ : ((capAt k) '' Set.Ioi (1 : ℝ)).Nonempty) (by linarith : κ - δ₁ < κ)
    obtain ⟨c0, hc0, _⟩ := exists_pos_mem_capSet hk hs
    obtain ⟨_, ⟨u0, hg0, rfl⟩, hlt_u⟩ := exists_lt_of_lt_csSup ⟨c0, hc0⟩ hlt_s
    have hI_ne : ∫ y : Euc k, u0.toFun (0, y) ≠ 0 := by
      intro h0; rw [h0, zero_pow two_ne_zero, zero_div] at hlt_u; linarith
    rcases lt_or_gt_of_ne hI_ne with hneg | hpos
    · have hGneg : ∫ p, gradSq (-u0).toFun p = ∫ p, gradSq u0.toFun p := by
        congr 1; ext p; exact gradSq_neg u0.toFun p
      have hIneg : ∫ y : Euc k, (-u0).toFun (0, y) = -(∫ y : Euc k, u0.toFun (0, y)) := by
        change ∫ y, -(u0.toFun (0, y)) = _; exact integral_neg _
      exact ⟨s, hs, -u0, hGneg ▸ hg0, by linarith, by rw [hGneg, hIneg, neg_sq]; exact hlt_u.le⟩
    · exact ⟨s, hs, u0, hg0, hpos, hlt_u.le⟩
  obtain ⟨s, hs, u, hG_pos, hIu_pos, hcap_u⟩ := hex_u
  set G := ∫ p : SlabPoint k, gradSq u.toFun p
  set Iu := ∫ y : Euc k, u.toFun (0, y)
  set Mu := ∫ p : SlabPoint k, (u.toFun p) ^ 2
  set Lu := ∫ y : Euc k, |u.toFun (0, y)|
  have hMu_nn : 0 ≤ Mu := integral_nonneg fun _ => sq_nonneg _
  have hLu_pos : 0 < Lu := by
    have hInt_u0 : Integrable (fun y : Euc k => u.toFun (0, y)) :=
      (u.contDiff.continuous.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (u.hasCompactSupport.image continuous_snd)
          fun y hy => ⟨(0, y), subset_tsupport u.toFun hy, rfl⟩)
    have hle : Iu ≤ Lu := integral_mono hInt_u0 hInt_u0.norm fun y => le_abs_self _
    linarith
  have hex_ε₀ : ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀, ∀ i ∈ I_nz,
      ε * b i * s < R ∧ |E| * (ε * b i) ^ 2 * Mu ≤ δ₁ * G ∧
      ∀ y ∈ Metric.ball (z i) (ε * b i), |φ y - φ (z i)| * Lu ≤ δ₁ * |φ (z i)| * Iu := by
    have hper : ∀ i ∈ I_nz, ∃ ε_i > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε_i,
        ε * b i * s < R ∧ |E| * (ε * b i) ^ 2 * Mu ≤ δ₁ * G ∧
        ∀ y ∈ Metric.ball (z i) (ε * b i), |φ y - φ (z i)| * Lu ≤ δ₁ * |φ (z i)| * Iu := by
      intro i hi
      simp only [I_nz, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hbi : 0 < b i := hi.1
      have hφi : 0 < |φ (z i)| := abs_pos.mpr hi.2
      set D := |E| * (b i) ^ 2 * Mu + 1
      have hD_pos : 0 < D := by positivity
      obtain ⟨r3, hr3, hball⟩ := Metric.continuousAt_iff.mp (hφ_cont i) (δ₁ * |φ (z i)| * Iu / Lu) (by positivity)
      refine ⟨min (R / (b i * s)) (min (Real.sqrt (δ₁ * G / D)) (r3 / b i)),
        lt_min (by positivity) (lt_min (Real.sqrt_pos.mpr (by positivity)) (div_pos hr3 hbi)), fun ε hε => ?_⟩
      refine ⟨?_, ?_, ?_⟩
      · have := (lt_div_iff₀ (mul_pos hbi (by linarith))).mp (lt_of_lt_of_le hε.2 (min_le_left _ _)); linarith
      · have hle := lt_of_lt_of_le hε.2 ((min_le_right _ _).trans (min_le_left _ _))
        have hsq : ε ^ 2 ≤ δ₁ * G / D := by
          have := Real.sq_sqrt (show 0 ≤ δ₁ * G / D by positivity); nlinarith [hε.1]
        have h1 : |E| * (ε * b i) ^ 2 * Mu ≤ D * ε ^ 2 := by
          have : |E| * (ε * b i) ^ 2 * Mu = (|E| * (b i) ^ 2 * Mu) * ε ^ 2 := by ring
          nlinarith [sq_nonneg ε]
        have h2 : D * ε ^ 2 ≤ D * (δ₁ * G / D) := mul_le_mul_of_nonneg_left hsq hD_pos.le
        rw [mul_div_cancel₀ _ hD_pos.ne'] at h2; linarith
      · intro y hy
        have hlt := (lt_div_iff₀ hbi).mp (lt_of_lt_of_le hε.2 ((min_le_right _ _).trans (min_le_right _ _)))
        have h1 := hball (Metric.ball_subset_ball hlt.le hy)
        rw [Real.dist_eq] at h1
        exact (le_div_iff₀ hLu_pos).mp h1.le
    choose ε_of hε_pos hε_spec using fun i : {x // x ∈ I_nz} => hper i.1 i.2
    obtain ⟨i0, hi0⟩ := hInz_ne
    obtain ⟨imin, _, hmin⟩ := Finset.exists_min_image Finset.univ ε_of ⟨⟨i0, hi0⟩, Finset.mem_univ _⟩
    exact ⟨ε_of imin, hε_pos imin, fun ε hε i hi =>
      hε_spec ⟨i, hi⟩ ε ⟨hε.1, lt_of_lt_of_le hε.2 (hmin ⟨i, hi⟩ (Finset.mem_univ _))⟩⟩
  obtain ⟨ε₀, hε₀, hε_props⟩ := hex_ε₀
  filter_upwards [hO_sub, Ioo_mem_nhdsGT hε₀] with ε hOε hε
  have hε_pos : 0 < ε := hε.1
  have hv_build : ∀ i ∈ I_nz, ∃ vi : SlabTestFn k (slabInterior l (O ε)),
      tsupport vi.toFun ⊆ Set.Ioo (a - R) (a + R) ×ˢ Metric.ball (z i) R ∧
      (∀ y : Euc k, y ∉ Metric.ball (z i) (ε * b i) → vi.toFun (a, y) = 0) ∧
      (∫ y : Euc k, vi.toFun (a, y) = (ε * b i) ^ k * Iu) ∧
      (∫ y : Euc k, |vi.toFun (a, y)| = (ε * b i) ^ k * Lu) ∧
      (slabForm E vi.toFun vi.toFun = (ε * b i) ^ (k - 1) * (G - E * (ε * b i) ^ 2 * Mu)) := by
    intro i hi
    have hbi : 0 < b i := (Finset.mem_filter.mp hi).2.1
    set ρ := ε * b i
    have hρ : 0 < ρ := mul_pos hε_pos hbi
    have hρs : ρ * s < R := (hε_props ε hε i hi).1
    let f : SlabPoint k → ℝ := fun p => u.toFun ((p.1 - a) / ρ, ρ⁻¹ • (p.2 - z i))
    have hf_cd : ContDiff ℝ (∞ : WithTop ℕ∞) f :=
      u.contDiff.comp (((contDiff_fst.sub contDiff_const).div_const ρ).prodMk
        ((contDiff_snd.sub contDiff_const).const_smul ρ⁻¹))
    let Ψ : SlabPoint k ≃ₜ SlabPoint k :=
      (Homeomorph.addRight (-(a, z i))).trans (Homeomorph.smulOfNeZero ρ⁻¹ (inv_ne_zero hρ.ne'))
    have hΨ_eval : ∀ p : SlabPoint k, Ψ p = ((p.1 - a) / ρ, ρ⁻¹ • (p.2 - z i)) := fun ⟨t, y⟩ => by
      change (ρ⁻¹ * (t + -a), ρ⁻¹ • (y + -z i)) = _
      simp [div_eq_inv_mul, sub_eq_add_neg]
    have hf_eq_Ψ : f = u.toFun ∘ Ψ := funext fun p => by simp [f, hΨ_eval]
    have hf_cs : HasCompactSupport f := by rw [hf_eq_Ψ]; exact u.hasCompactSupport.comp_homeomorph Ψ
    have hf_dom : tsupport f ⊆ windowDomain k a (z i) R ρ := by
      intro ⟨t, y⟩ hmem
      have hpre : Ψ (t, y) ∈ tsupport u.toFun :=
        closure_minimal ((show Function.support f ⊆ Ψ ⁻¹' Function.support u.toFun by rw [hf_eq_Ψ]; exact fun _ h => h).trans
          (preimage_mono subset_closure)) ((isClosed_tsupport u.toFun).preimage Ψ.continuous) hmem
      have hu_mem := u.tsupport_subset hpre
      rw [hΨ_eval] at hu_mem
      rcases hu_mem with ⟨ht, hy⟩ | ⟨ht, hy⟩
      · left; dsimp only at ht hy
        refine ⟨?_, ?_⟩
        · rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left
            have h1' := (lt_div_iff₀ hρ).mp h1
            have h2' := (div_lt_iff₀ hρ).mp h2
            exact ⟨by nlinarith, by linarith⟩
          · right
            have h1' := (lt_div_iff₀ hρ).mp h1
            have h2' := (div_lt_iff₀ hρ).mp h2
            exact ⟨by linarith, by nlinarith⟩
        · rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le)] at hy
          rw [Metric.mem_ball, dist_eq_norm]
          have := (inv_mul_lt_iff₀ hρ).mp hy; linarith
      · right; dsimp only at ht hy; rw [Set.mem_singleton_iff] at ht
        refine ⟨show t = a by have := (div_eq_zero_iff.mp ht).resolve_right hρ.ne'; linarith, ?_⟩
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le)] at hy
        rw [Metric.mem_ball, dist_eq_norm]; exact (inv_mul_lt_one₀ hρ).mp hy
    let vi : SlabTestFn k (slabInterior l (O ε)) := ⟨f, hf_cd, hf_cs, hf_dom.trans (hOε i)⟩
    have hvi_box : tsupport vi.toFun ⊆ Set.Ioo (a - R) (a + R) ×ˢ Metric.ball (z i) R :=
      hf_dom.trans fun ⟨t, y⟩ hp => by
        rcases hp with ⟨ht, hy⟩ | ⟨ht, hy⟩
        · exact ⟨by rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩, hy⟩
        · rw [Set.mem_singleton_iff] at ht
          exact ⟨⟨by linarith, by linarith⟩, Metric.ball_subset_ball (by nlinarith) hy⟩
    have hvi_slice : ∀ y : Euc k, vi.toFun (a, y) = u.toFun (0, ρ⁻¹ • (y - z i)) := fun y => by simp [vi, f]
    have hvi_out : ∀ y : Euc k, y ∉ Metric.ball (z i) ρ → vi.toFun (a, y) = 0 := fun y hy => by
      by_contra hne
      rcases hf_dom (subset_tsupport f hne) with ⟨ht, _⟩ | ⟨_, hyb⟩
      · rcases ht with h1 | h2 <;> exact lt_irrefl a (by first | exact h1.2 | exact h2.1)
      · exact hy hyb
    have hIu_eq : ∫ y : Euc k, vi.toFun (a, y) = ρ ^ k * Iu := by
      have h := integral_euc_affine (z i) hρ (fun y => vi.toFun (a, y))
      have hlhs : (fun y : Euc k => vi.toFun (a, z i + ρ • y)) = fun y => u.toFun (0, y) := by
        ext y; rw [hvi_slice, add_sub_cancel_left, inv_smul_smul₀ hρ.ne']
      rw [hlhs] at h
      have hmul := congrArg (ρ ^ k * ·) h
      rw [← mul_assoc, zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero k hρ.ne'), one_mul] at hmul
      exact hmul.symm
    have hLu_eq : ∫ y : Euc k, |vi.toFun (a, y)| = ρ ^ k * Lu := by
      have h := integral_euc_affine (z i) hρ (fun y => |vi.toFun (a, y)|)
      have hlhs : (fun y : Euc k => |vi.toFun (a, z i + ρ • y)|) = fun y => |u.toFun (0, y)| := by
        ext y; rw [hvi_slice, add_sub_cancel_left, inv_smul_smul₀ hρ.ne']
      rw [hlhs] at h
      have hmul := congrArg (ρ ^ k * ·) h
      rw [← mul_assoc, zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero k hρ.ne'), one_mul] at hmul
      exact hmul.symm
    have hvi_back : (fun p : SlabPoint k => vi.toFun (a + ρ * p.1, z i + ρ • p.2)) = u.toFun := by
      ext ⟨t, y⟩; simp only [vi, f, add_sub_cancel_left, mul_div_cancel_left₀ _ hρ.ne', inv_smul_smul₀ hρ.ne']
    have hG_eq : ∫ p : SlabPoint k, gradSq vi.toFun p = ρ ^ (k - 1) * G := by
      have h := integral_gradSq_affine hk a (z i) hρ
        ((vi.contDiff.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).differentiable one_ne_zero)
      rw [hvi_back] at h
      have hmul := congrArg (ρ ^ (k - 1) * ·) h
      rw [← mul_assoc, zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero (k - 1) hρ.ne'), one_mul] at hmul
      exact hmul.symm
    have hM_eq : ∫ p : SlabPoint k, (vi.toFun p) ^ 2 = ρ ^ (k + 1) * Mu := by
      have h := integral_slab_affine a (z i) hρ (fun p => (vi.toFun p) ^ 2)
      have hlhs : (fun p : SlabPoint k => (vi.toFun (a + ρ * p.1, z i + ρ • p.2)) ^ 2) = fun p => (u.toFun p) ^ 2 :=
        funext fun p => by rw [congrFun hvi_back p]
      rw [hlhs] at h
      have hmul := congrArg (ρ ^ (k + 1) * ·) h
      rw [← mul_assoc, zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero (k + 1) hρ.ne'), one_mul] at hmul
      exact hmul.symm
    have hQ_eq : slabForm E vi.toFun vi.toFun = ρ ^ (k - 1) * (G - E * ρ ^ 2 * Mu) := by
      rw [slabForm_self_eq, hG_eq, hM_eq]
      have hk2 : k - 1 + 2 = k + 1 := by omega
      have hpow : ρ ^ (k + 1) = ρ ^ (k - 1) * ρ ^ 2 := by rw [← pow_add, hk2]
      rw [hpow]; ring
    exact ⟨vi, hvi_box, hvi_out, hIu_eq, hLu_eq, hQ_eq⟩
  choose v_sub hv_box hv_out hv_Iu hv_Lu hv_Q using fun i : {x // x ∈ I_nz} => hv_build i.1 i.2
  let v_of : ι → SlabTestFn k (slabInterior l (O ε)) := fun i => if h : i ∈ I_nz then v_sub ⟨i, h⟩ else 0
  let V : SlabTestFn k (slabInterior l (O ε)) := ∑ i ∈ I_nz, (φ (z i) * b i) • v_of i
  have hQ_V : slabForm E V.toFun V.toFun =
      ∑ i ∈ I_nz, (φ (z i) * b i) ^ 2 * slabForm E (v_of i).toFun (v_of i).toFun := by
    rw [slabForm_sum_left E I_nz _ V]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [slabForm_sum_right E I_nz _ _, Finset.sum_eq_single i]
    · rw [slabForm_smul_left, slabForm_smul_right]; ring
    · intro j hj hji
      refine slabForm_eq_zero_of_disjoint_tsupport E ?_
      have hsi : tsupport ((φ (z i) * b i) • v_of i).toFun ⊆ Set.Ioo (a - R) (a + R) ×ˢ Metric.ball (z i) R := by
        have hv_eq : v_of i = v_sub ⟨i, hi⟩ := by simp [v_of, hi]
        exact (tsupport_smul_subset_right (fun _ => φ (z i) * b i) _).trans (hv_eq ▸ hv_box ⟨i, hi⟩)
      have hsj : tsupport ((φ (z j) * b j) • v_of j).toFun ⊆ Set.Ioo (a - R) (a + R) ×ˢ Metric.ball (z j) R := by
        have hv_eq : v_of j = v_sub ⟨j, hj⟩ := by simp [v_of, hj]
        exact (tsupport_smul_subset_right (fun _ => φ (z j) * b j) _).trans (hv_eq ▸ hv_box ⟨j, hj⟩)
      exact Set.disjoint_left.mpr fun p hpi hpj => Set.disjoint_left.mp (hdisj hji.symm) (hsi hpi).2 (hsj hpj).2
    · intro hi'; exact (hi' hi).elim
  have hQ_V_pos : 0 < slabForm E V.toFun V.toFun := by
    rw [hQ_V]
    refine Finset.sum_pos (fun i hi => ?_) hInz_ne
    have hv_eq : v_of i = v_sub ⟨i, hi⟩ := by simp [v_of, hi]
    rw [hv_eq, hv_Q ⟨i, hi⟩]
    have hbi : 0 < b i := (Finset.mem_filter.mp hi).2.1
    have hφi : φ (z i) ≠ 0 := (Finset.mem_filter.mp hi).2.2
    have hE_bd := (hε_props ε hε i hi).2.1
    have h1 : E * (ε * b i) ^ 2 * Mu ≤ |E| * (ε * b i) ^ 2 * Mu :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self E) (sq_nonneg _)) hMu_nn
    have hdiff_pos : 0 < G - E * (ε * b i) ^ 2 * Mu := by nlinarith
    exact mul_pos (sq_pos_of_ne_zero (mul_ne_zero hφi hbi.ne')) (mul_pos (pow_pos (mul_pos hε_pos hbi) _) hdiff_pos)
  have hQ_V_le : slabForm E V.toFun V.toFun ≤ (1 + δ₁) * ε ^ (k - 1) * G * S := by
    rw [hQ_V, ← hS_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hv_eq : v_of i = v_sub ⟨i, hi⟩ := by simp [v_of, hi]
    rw [hv_eq, hv_Q ⟨i, hi⟩]
    have hbi : 0 < b i := (Finset.mem_filter.mp hi).2.1
    have hE_bd := (hε_props ε hε i hi).2.1
    have hterm : G - E * (ε * b i) ^ 2 * Mu ≤ (1 + δ₁) * G := by
      have := neg_le_abs E; have : 0 ≤ (ε * b i) ^ 2 * Mu := mul_nonneg (sq_nonneg _) hMu_nn; nlinarith
    have hmul := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hterm (pow_nonneg (mul_pos hε_pos hbi).le (k - 1))) (sq_nonneg (φ (z i) * b i))
    have hk2 : k - 1 + 2 = k + 1 := by omega
    have hpow : (b i) ^ 2 * (b i) ^ (k - 1) = (b i) ^ (k + 1) := by rw [mul_comm, ← pow_add, hk2]
    have heq : (φ (z i) * b i) ^ 2 * ((ε * b i) ^ (k - 1) * ((1 + δ₁) * G)) =
        (1 + δ₁) * ε ^ (k - 1) * G * ((b i) ^ (k + 1) * (φ (z i)) ^ 2) := by
      rw [mul_pow, mul_pow]
      calc (φ (z i)) ^ 2 * (b i) ^ 2 * (ε ^ (k - 1) * (b i) ^ (k - 1) * ((1 + δ₁) * G))
          = (1 + δ₁) * ε ^ (k - 1) * G * (((b i) ^ 2 * (b i) ^ (k - 1)) * (φ (z i)) ^ 2) := by ring
        _ = (1 + δ₁) * ε ^ (k - 1) * G * ((b i) ^ (k + 1) * (φ (z i)) ^ 2) := by rw [hpow]
    linarith
  have hNum_ge : (1 - δ₁) * ε ^ k * Iu * S ≤ ∫ y : Euc k, φ y * V.toFun (a, y) := by
    have hV_sum : ∀ y : Euc k, φ y * V.toFun (a, y) =
        ∑ i ∈ I_nz, (φ (z i) * b i) * (φ y * (v_of i).toFun (a, y)) := fun y => by
      rw [slabTestFn_finset_sum_toFun I_nz _ (a, y), Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [slabTestFn_toFun_smul, Pi.smul_apply, smul_eq_mul]; ring
    have hInt_term : ∀ i ∈ I_nz, Integrable (fun y : Euc k => φ y * (v_of i).toFun (a, y)) := fun i _ => by
      have hv_l2 : MemLp (fun y : Euc k => (v_of i).toFun (a, y)) 2 volume :=
        ((v_of i).contDiff.continuous.comp (continuous_const.prodMk continuous_id)).memLp_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact ((v_of i).hasCompactSupport.image continuous_snd)
            fun y hy => ⟨(a, y), subset_tsupport (v_of i).toFun hy, rfl⟩)
      exact hφ.integrable_mul hv_l2
    simp_rw [hV_sum]
    rw [integral_finset_sum_euc I_nz _ (fun i hi => (hInt_term i hi).const_mul _), ← hS_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [integral_const_mul]
    have hbi : 0 < b i := (Finset.mem_filter.mp hi).2.1
    have hv_eq : v_of i = v_sub ⟨i, hi⟩ := by simp [v_of, hi]
    have hInt_vi : Integrable (fun y : Euc k => (v_of i).toFun (a, y)) :=
      ((v_of i).contDiff.continuous.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact ((v_of i).hasCompactSupport.image continuous_snd)
          fun y hy => ⟨(a, y), subset_tsupport (v_of i).toFun hy, rfl⟩)
    have hInt_diff : Integrable (fun y : Euc k => (φ y - φ (z i)) * (v_of i).toFun (a, y)) := by
      have hrew : (fun y => (φ y - φ (z i)) * (v_of i).toFun (a, y)) =
          fun y => φ y * (v_of i).toFun (a, y) - φ (z i) * (v_of i).toFun (a, y) := by ext y; ring
      rw [hrew]; exact (hInt_term i hi).sub (hInt_vi.const_mul _)
    have hsplit : ∫ y : Euc k, φ y * (v_of i).toFun (a, y) =
        φ (z i) * ((ε * b i) ^ k * Iu) + ∫ y : Euc k, (φ y - φ (z i)) * (v_of i).toFun (a, y) := by
      have hrew : (fun y => φ y * (v_of i).toFun (a, y)) =
          fun y => φ (z i) * (v_of i).toFun (a, y) + (φ y - φ (z i)) * (v_of i).toFun (a, y) := by ext y; ring
      rw [hrew, integral_add (hInt_vi.const_mul _) hInt_diff, integral_const_mul, hv_eq, hv_Iu ⟨i, hi⟩]
    have herr : |∫ y : Euc k, (φ y - φ (z i)) * (v_of i).toFun (a, y)| ≤ δ₁ * |φ (z i)| * (ε * b i) ^ k * Iu := by
      have hpt : ∀ y : Euc k, |(φ y - φ (z i)) * (v_of i).toFun (a, y)| ≤
          (δ₁ * |φ (z i)| * Iu / Lu) * |(v_of i).toFun (a, y)| := fun y => by
        by_cases hy : y ∈ Metric.ball (z i) (ε * b i)
        · rw [abs_mul]
          exact mul_le_mul_of_nonneg_right ((le_div_iff₀ hLu_pos).mpr ((hε_props ε hε i hi).2.2 y hy)) (abs_nonneg _)
        · rw [hv_eq, hv_out ⟨i, hi⟩ y hy, mul_zero, abs_zero, mul_zero]
      calc |∫ y, (φ y - φ (z i)) * (v_of i).toFun (a, y)|
          ≤ ∫ y, |(φ y - φ (z i)) * (v_of i).toFun (a, y)| := abs_integral_le_integral_abs
        _ ≤ ∫ y, (δ₁ * |φ (z i)| * Iu / Lu) * |(v_of i).toFun (a, y)| :=
            integral_mono hInt_diff.norm (hInt_vi.norm.const_mul _) hpt
        _ = (δ₁ * |φ (z i)| * Iu / Lu) * ((ε * b i) ^ k * Lu) := by rw [integral_const_mul, hv_eq, hv_Lu ⟨i, hi⟩]
        _ = δ₁ * |φ (z i)| * (ε * b i) ^ k * Iu := by field_simp [hLu_pos.ne']
    rw [hsplit]
    have h1 : -(|φ (z i) * b i| * (δ₁ * |φ (z i)| * (ε * b i) ^ k * Iu)) ≤
        (φ (z i) * b i) * ∫ y : Euc k, (φ y - φ (z i)) * (v_of i).toFun (a, y) := by
      have habs : |(φ (z i) * b i) * ∫ y, (φ y - φ (z i)) * (v_of i).toFun (a, y)| ≤
          |φ (z i) * b i| * (δ₁ * |φ (z i)| * (ε * b i) ^ k * Iu) := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left herr (abs_nonneg _)
      exact (abs_le.mp habs).1
    have hsimp_err : |φ (z i) * b i| * (δ₁ * |φ (z i)| * (ε * b i) ^ k * Iu) =
        δ₁ * ε ^ k * Iu * ((b i) ^ (k + 1) * (φ (z i)) ^ 2) := by
      rw [abs_mul, abs_of_pos hbi, mul_pow, pow_succ]
      have hsq : |φ (z i)| * |φ (z i)| = (φ (z i)) ^ 2 := by rw [← sq, sq_abs]
      calc |φ (z i)| * b i * (δ₁ * |φ (z i)| * (ε ^ k * (b i) ^ k) * Iu)
          = δ₁ * ε ^ k * Iu * ((b i) ^ k * b i * (|φ (z i)| * |φ (z i)|)) := by ring
        _ = δ₁ * ε ^ k * Iu * ((b i) ^ k * b i * (φ (z i)) ^ 2) := by rw [hsq]
    have hsimp_main : (φ (z i) * b i) * (φ (z i) * ((ε * b i) ^ k * Iu)) =
        ε ^ k * Iu * ((b i) ^ (k + 1) * (φ (z i)) ^ 2) := by rw [mul_pow, pow_succ]; ring
    linarith
  have hvar := midInner_ge_of_testFn hl hE ha0.le hal.le (O ε) hφ V hQ_V_pos
  have hNum_nn : 0 ≤ (1 - δ₁) * ε ^ k * Iu * S :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (pow_nonneg hε_pos.le _)) hIu_pos.le) hS_pos.le
  have hquot : ((1 - δ₁) * ε ^ k * Iu * S) ^ 2 / ((1 + δ₁) * ε ^ (k - 1) * G * S) ≤
      midInner hl hE ha0.le hal.le (O ε) (hφ.toLp φ) (hφ.toLp φ) :=
    (div_le_div_of_nonneg_right (by nlinarith) (by positivity)).trans
      ((div_le_div_of_nonneg_left (sq_nonneg _) hQ_V_pos hQ_V_le).trans hvar)
  have hmul := mul_le_mul_of_nonneg_left hquot (Real.rpow_nonneg hε_pos.le (-(k + 1 : ℝ)))
  have hsimp : ε ^ (-(k + 1 : ℝ)) * (((1 - δ₁) * ε ^ k * Iu * S) ^ 2 / ((1 + δ₁) * ε ^ (k - 1) * G * S)) =
      ((1 - δ₁) ^ 2 / (1 + δ₁)) * (Iu ^ 2 / G) * S := by
    have hk_eq : k - 1 + (k + 1) = 2 * k := by omega
    have hpow2 : (ε ^ k) ^ 2 = ε ^ (k - 1) * ε ^ (k + 1) := by rw [← pow_mul, mul_comm k 2, ← hk_eq, pow_add]
    have h1 : ((1 - δ₁) * ε ^ k * Iu * S) ^ 2 / ((1 + δ₁) * ε ^ (k - 1) * G * S) =
        ε ^ (k + 1) * (((1 - δ₁) ^ 2 / (1 + δ₁)) * (Iu ^ 2 / G) * S) := by
      have h1d : (1 + δ₁) ≠ 0 := by linarith
      calc ((1 - δ₁) * ε ^ k * Iu * S) ^ 2 / ((1 + δ₁) * ε ^ (k - 1) * G * S)
          = (1 - δ₁) ^ 2 * (ε ^ k) ^ 2 * Iu ^ 2 * S ^ 2 / ((1 + δ₁) * ε ^ (k - 1) * G * S) := by ring
        _ = (1 - δ₁) ^ 2 * (ε ^ (k - 1) * ε ^ (k + 1)) * Iu ^ 2 * S ^ 2 / ((1 + δ₁) * ε ^ (k - 1) * G * S) := by rw [hpow2]
        _ = ε ^ (k + 1) * (((1 - δ₁) ^ 2 / (1 + δ₁)) * (Iu ^ 2 / G) * S) := by
              field_simp [hG_pos.ne', hS_pos.ne', pow_ne_zero (k - 1) hε_pos.ne', h1d]
    rw [h1, ← mul_assoc, rpow_neg_mul_pow_eq_one hε_pos, one_mul]
  rw [hsimp] at hmul
  have hstep2 : ((1 - δ₁) ^ 2 / (1 + δ₁)) * (κ - δ₁) * S ≤ ((1 - δ₁) ^ 2 / (1 + δ₁)) * (Iu ^ 2 / G) * S :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcap_u (by positivity)) hS_pos.le
  change κ * S - η ≤ _
  linarith

/-- Per-test-function upper bound for fixed cutoff parameters `(δ, r₀, K, werr)` and window scale `ε > 0`. -/
private lemma upper_bound_testFn_of_params {k : ℕ} (hk : 2 ≤ k)
    {l E a R : ℝ} (hl : 0 < l) (hE : E < Real.pi ^ 2 / l ^ 2)
    {ι : Type*} [DecidableEq ι] (Ipos : Finset ι) (z : ι → Euc k) (b : ι → ℝ)
    (hIpos_pos : ∀ i ∈ Ipos, 0 < b i) (hIpos_zero : ∀ i, i ∉ Ipos → b i = 0)
    (hdisj : Pairwise (fun i j => Disjoint (Metric.ball (z i) R) (Metric.ball (z j) R)))
    {δ r₀ werr S η ε : ℝ} {K : ℕ}
    (hδ_pos : 0 < δ) (hδ_half : δ < 1 / 2) (hS_nn : 0 ≤ S) (hε_pos : 0 < ε)
    (hr₀_pos : 0 < r₀) (hr₀_lt_R : r₀ < R) (hK_pos : 0 < K) (hwerr_pos : 0 < werr)
    (hδ_ineq : (windowCapacityConst k * S + δ) * ((1 + δ) / (1 - δ)) ≤ windowCapacityConst k * S + η)
    (hr₀_poinc : 2 * |E| * (2 / ((k : ℝ) - 1)) ^ 2 * r₀ ^ 2 ≤ δ)
    (hK_err : 2 * (Ipos.card : ℝ) * cutCrossConst E r₀ * (1 + 2 * (2 / ((k : ℝ) - 1)) ^ 2) *
      coercConst l E / (K : ℝ) ≤ δ)
    {φ : Euc k → ℝ} (hφ : MemLp φ 2 volume)
    (hwerr_ineq : ∑ i ∈ Ipos, (|φ (z i)| * Real.sqrt (windowCapacityConst k) +
      werr * Real.sqrt (unitBallVol k * traceL2Const k)) ^ 2 * (b i) ^ (k + 1) ≤
      windowCapacityConst k * S + δ)
    (hε_all : ∀ i : ι, ε * b i < R)
    (hε_pos_i : ∀ i ∈ Ipos, 2 * (ε * b i) < r₀ * (1 / 2 : ℝ) ^ K ∧
      ∀ y ∈ Metric.ball (z i) (ε * b i), |φ y - φ (z i)| ≤ werr)
    {Oε : Set (SlabPoint k)} (hsec : sectionAt Oε a ⊆ ⋃ i : ι, Metric.ball (z i) (ε * b i))
    (v : SlabTestFn k (slabInterior l Oε)) :
    (∫ y : Euc k, φ y * v.toFun (a, y)) ^ 2 ≤
      ε ^ (k + 1) * (windowCapacityConst k * S + η) * slabForm E v.toFun v.toFun := by
  have hκ_pos : 0 < windowCapacityConst k := windowCapacityConst_pos hk
  have hdisj_eucl : ∀ i ∈ Ipos, ∀ j ∈ Ipos, i ≠ j → Disjoint (euclBall (a, z i) r₀) (euclBall (a, z j) r₀) := by
    intro i _ j _ hij
    refine Set.disjoint_left.mpr fun p hpi hpj => ?_
    have hyi : p.2 ∈ Metric.ball (z i) R := by
      rw [Metric.mem_ball, dist_eq_norm]
      change (p.1 - a) ^ 2 + ‖p.2 - z i‖ ^ 2 < r₀ ^ 2 at hpi
      have : ‖p.2 - z i‖ ^ 2 < r₀ ^ 2 := by nlinarith [sq_nonneg (p.1 - a)]
      nlinarith [norm_nonneg (p.2 - z i), hr₀_pos]
    have hyj : p.2 ∈ Metric.ball (z j) R := by
      rw [Metric.mem_ball, dist_eq_norm]
      change (p.1 - a) ^ 2 + ‖p.2 - z j‖ ^ 2 < r₀ ^ 2 at hpj
      have : ‖p.2 - z j‖ ^ 2 < r₀ ^ 2 := by nlinarith [sq_nonneg (p.1 - a)]
      nlinarith [norm_nonneg (p.2 - z j), hr₀_pos]
    exact Set.disjoint_left.mp (hdisj hij) hyi hyj
  obtain ⟨m, hm_supp, hm_energy⟩ := dyadic_annulus_energy_split hk hl hE hr₀_pos Ipos z hdisj_eucl hK_pos v
  let r : ι → ℝ := fun i => r₀ * (1 / 2 : ℝ) ^ (m i : ℕ)
  let w : ι → SlabTestFn k (slabInterior l Oε) := fun i =>
    ⟨fun p => radialCutoff (a, z i) (r i) p * v.toFun p,
      (contDiff_radialCutoff (a, z i) (r i)).mul v.contDiff, v.hasCompactSupport.mul_left,
      (show tsupport (radialCutoff (a, z i) (r i) * v.toFun) ⊆ tsupport v.toFun from
        tsupport_mul_subset_right).trans v.tsupport_subset⟩
  have hgrad_sum : ∑ i ∈ Ipos, ∫ p : SlabPoint k, gradSq (w i).toFun p ≤
      ((1 + δ) / (1 - δ)) * slabForm E v.toFun v.toFun := by
    have hper_w : ∀ i ∈ Ipos, (1 - δ) * ∫ p : SlabPoint k, gradSq (w i).toFun p ≤
        slabForm E (w i).toFun (w i).toFun := by
      intro i hi
      have hri_le : r i ≤ r₀ := by
        have : (1 / 2 : ℝ) ^ (m i : ℕ) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num); dsimp only [r]; nlinarith
      have hri_pos : 0 < r i := by dsimp only [r]; positivity
      have hw_ball : tsupport (w i).toFun ⊆ {p | rSq (p - (a, z i)) < r₀ ^ 2} :=
        (hm_supp i hi).trans fun p hp => by change rSq (p - (a, z i)) < (r i) ^ 2 at hp; show rSq (p - (a, z i)) < r₀ ^ 2; nlinarith
      have hpoinc := poincare_euclBall hk (a, z i) hr₀_pos (w i).contDiff (w i).hasCompactSupport hw_ball
      rw [slabForm_self_eq]
      have hgnn : 0 ≤ ∫ p, gradSq (w i).toFun p := integral_nonneg (gradSq_nonneg _)
      have hwnn : 0 ≤ ∫ p, ((w i).toFun p) ^ 2 := integral_nonneg fun _ => sq_nonneg _
      have hEbd : E * ∫ p, ((w i).toFun p) ^ 2 ≤ δ * ∫ p, gradSq (w i).toFun p :=
        (mul_le_mul_of_nonneg_right (le_abs_self E) hwnn).trans
          ((mul_le_mul_of_nonneg_left hpoinc (abs_nonneg E)).trans
            (by rw [show |E| * (2 * r₀ ^ 2 * (2 / ((k : ℝ) - 1)) ^ 2 * ∫ p, gradSq (w i).toFun p) =
                  (2 * |E| * (2 / ((k : ℝ) - 1)) ^ 2 * r₀ ^ 2) * ∫ p, gradSq (w i).toFun p by ring]
                exact mul_le_mul_of_nonneg_right hr₀_poinc hgnn))
      linarith
    have hsum1 : (1 - δ) * ∑ i ∈ Ipos, ∫ p, gradSq (w i).toFun p ≤ ∑ i ∈ Ipos, slabForm E (w i).toFun (w i).toFun := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum hper_w
    have hQv_nn : 0 ≤ slabForm E v.toFun v.toFun := (uniform_coercivity_testFn hl hE v).1
    have hsum2 : ∑ i ∈ Ipos, slabForm E (w i).toFun (w i).toFun ≤ (1 + δ) * slabForm E v.toFun v.toFun :=
      hm_energy.trans (mul_le_mul_of_nonneg_right (by linarith) hQv_nn)
    have h1d : 0 < 1 - δ := by linarith
    have hdiv := (le_div_iff₀ h1d).mpr (by linarith : (∑ i ∈ Ipos, ∫ p, gradSq (w i).toFun p) * (1 - δ) ≤ (1 + δ) * slabForm E v.toFun v.toFun)
    calc ∑ i ∈ Ipos, ∫ p, gradSq (w i).toFun p ≤ (1 + δ) * slabForm E v.toFun v.toFun / (1 - δ) := hdiv
      _ = ((1 + δ) / (1 - δ)) * slabForm E v.toFun v.toFun := by ring
  have hw_win : ∀ i ∈ Ipos, tsupport (w i).toFun ⊆ windowDomain k a (z i) r₀ (ε * b i) := by
    intro i hi ⟨t, y⟩ hmem
    have hball : (t - a) ^ 2 + ‖y - z i‖ ^ 2 < r₀ ^ 2 := by
      have h1 := hm_supp i hi hmem
      change (t - a) ^ 2 + ‖y - z i‖ ^ 2 < (r i) ^ 2 at h1
      have hri_le : r i ≤ r₀ := by
        have : (1 / 2 : ℝ) ^ (m i : ℕ) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num); dsimp only [r]; nlinarith
      have hri_pos : 0 < r i := by dsimp only [r]; positivity
      nlinarith
    have ht_lt : |t - a| < r₀ := by
      have h1 : (t - a) ^ 2 < r₀ ^ 2 := by nlinarith [sq_nonneg ‖y - z i‖]
      rw [← sq_abs] at h1; nlinarith [abs_nonneg (t - a), hr₀_pos]
    have hy_lt : ‖y - z i‖ < r₀ := by
      have h1 : ‖y - z i‖ ^ 2 < r₀ ^ 2 := by nlinarith [sq_nonneg (t - a)]
      nlinarith [norm_nonneg (y - z i), hr₀_pos]
    by_cases hta : t = a
    · subst hta; right; refine ⟨rfl, ?_⟩
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hsec ((w i).tsupport_subset hmem).1)
      have hjeq : j = i := by
        by_contra hne
        exact Set.disjoint_left.mp (hdisj hne) (Metric.ball_subset_ball (hε_all j).le hj)
          (by rw [Metric.mem_ball, dist_eq_norm]; linarith)
      rwa [← hjeq]
    · left; refine ⟨?_, by rw [Metric.mem_ball, dist_eq_norm]; exact hy_lt⟩
      rcases lt_or_gt_of_ne hta with hlt | hgt
      · left; exact ⟨by linarith [(abs_lt.mp ht_lt).1], hlt⟩
      · right; exact ⟨hgt, by linarith [(abs_lt.mp ht_lt).2]⟩
  have hw_eq_v : ∀ i ∈ Ipos, ∀ y ∈ Metric.ball (z i) (ε * b i), (w i).toFun (a, y) = v.toFun (a, y) := by
    intro i hi y hy
    have hri_pos : 0 < r i := by dsimp only [r]; positivity
    have h2rK : 2 * (r₀ * (1 / 2 : ℝ) ^ K) ≤ r i := by
      have hpow : (1 / 2 : ℝ) ^ K ≤ (1 / 2 : ℝ) ^ ((m i : ℕ) + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (m i).isLt
      dsimp only [r]; rw [pow_succ] at hpow; nlinarith [hr₀_pos]
    have hdist : rSq ((a, y) - (a, z i)) ≤ (r i) ^ 2 / 4 := by
      rw [Metric.mem_ball, dist_eq_norm] at hy
      have hnorm : ‖y - z i‖ < r i / 2 := by linarith [(hε_pos_i i hi).1]
      change (a - a) ^ 2 + ‖y - z i‖ ^ 2 ≤ (r i) ^ 2 / 4
      rw [sub_self, zero_pow two_ne_zero, zero_add]; nlinarith [norm_nonneg (y - z i), hri_pos]
    change radialCutoff (a, z i) (r i) (a, y) * v.toFun (a, y) = v.toFun (a, y)
    rw [radialCutoff_eq_one (a, z i) hri_pos hdist, one_mul]
  have hInt_φv : Integrable (fun y : Euc k => φ y * v.toFun (a, y)) := by
    have hv_l2 : MemLp (fun y : Euc k => v.toFun (a, y)) 2 volume :=
      (v.contDiff.continuous.comp (continuous_const.prodMk continuous_id)).memLp_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact (v.hasCompactSupport.image continuous_snd)
          fun y hy => ⟨(a, y), subset_tsupport v.toFun hy, rfl⟩)
    exact hφ.integrable_mul hv_l2
  have hslice_split : ∫ y : Euc k, φ y * v.toFun (a, y) =
      ∑ i ∈ Ipos, ∫ y in Metric.ball (z i) (ε * b i), φ y * (w i).toFun (a, y) := by
    have hzero_out : ∀ y : Euc k, y ∉ ⋃ i ∈ Ipos, Metric.ball (z i) (ε * b i) → φ y * v.toFun (a, y) = 0 := by
      intro y hy
      have hv0 : v.toFun (a, y) = 0 := by
        by_contra hne
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hsec (v.tsupport_subset (subset_tsupport v.toFun hne)).1)
        by_cases hiP : i ∈ Ipos
        · exact hy (Set.mem_biUnion hiP hi)
        · rw [hIpos_zero i hiP, mul_zero, Metric.ball_zero] at hi; exact Set.notMem_empty y hi
      rw [hv0, mul_zero]
    rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hzero_out,
      MeasureTheory.integral_biUnion_finset Ipos (fun _ _ => measurableSet_ball)
        (fun i _ j _ hij => (hdisj hij).mono (Metric.ball_subset_ball (hε_all i).le)
          (Metric.ball_subset_ball (hε_all j).le))
        (fun _ _ => hInt_φv.integrableOn)]
    exact Finset.sum_congr rfl fun i hi => setIntegral_congr_fun measurableSet_ball fun y hy => by rw [hw_eq_v i hi y hy]
  let A : ι → ℝ := fun i => |φ (z i)| * Real.sqrt (windowCapacityConst k) + werr * Real.sqrt (unitBallVol k * traceL2Const k)
  have hper_term : ∀ i ∈ Ipos,
      |∫ y in Metric.ball (z i) (ε * b i), φ y * (w i).toFun (a, y)| ≤
        A i * Real.sqrt ((ε * b i) ^ (k + 1)) * Real.sqrt (∫ p : SlabPoint k, gradSq (w i).toFun p) := by
    intro i hi
    have hbi : 0 < b i := hIpos_pos i hi
    set ρ := ε * b i
    have hρ : 0 < ρ := mul_pos hε_pos hbi
    have hρ_lt_r0 : ρ < r₀ := by
      have : (1 / 2 : ℝ) ^ K ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith [(hε_pos_i i hi).1, hr₀_pos]
    have hInt_wi : IntegrableOn (fun y : Euc k => (w i).toFun (a, y)) (Metric.ball (z i) ρ) :=
      (((w i).contDiff.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
        (isCompact_closedBall (z i) ρ)).mono_set Metric.ball_subset_closedBall
    have hInt_φwi : IntegrableOn (fun y : Euc k => φ y * (w i).toFun (a, y)) (Metric.ball (z i) ρ) :=
      hInt_φv.integrableOn.congr_fun (fun y hy => by rw [hw_eq_v i hi y hy]) measurableSet_ball
    have hInt_diff : IntegrableOn (fun y : Euc k => (φ y - φ (z i)) * (w i).toFun (a, y)) (Metric.ball (z i) ρ) := by
      have hrew : (fun y => (φ y - φ (z i)) * (w i).toFun (a, y)) =
          fun y => φ y * (w i).toFun (a, y) - φ (z i) * (w i).toFun (a, y) := by ext y; ring
      rw [hrew]; exact hInt_φwi.sub (hInt_wi.const_mul _)
    have hsplit_i : ∫ y in Metric.ball (z i) ρ, φ y * (w i).toFun (a, y) =
        φ (z i) * (∫ y in Metric.ball (z i) ρ, (w i).toFun (a, y)) +
          ∫ y in Metric.ball (z i) ρ, (φ y - φ (z i)) * (w i).toFun (a, y) := by
      have hrew : (fun y => φ y * (w i).toFun (a, y)) =
          fun y => φ (z i) * (w i).toFun (a, y) + (φ y - φ (z i)) * (w i).toFun (a, y) := by ext y; ring
      rw [hrew, integral_add (hInt_wi.const_mul _) hInt_diff, integral_const_mul]
    let wi_win : SlabTestFn k (windowDomain k a (z i) r₀ ρ) :=
      ⟨(w i).toFun, (w i).contDiff, (w i).hasCompactSupport, hw_win i hi⟩
    have hslice_wi : ∫ y in Metric.ball (z i) ρ, (w i).toFun (a, y) = ∫ y : Euc k, wi_win.toFun (a, y) :=
      MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
        by_contra hne
        rcases wi_win.tsupport_subset (subset_tsupport wi_win.toFun hne) with ⟨ht, _⟩ | ⟨_, hyb⟩
        · rcases ht with h1 | h2 <;> exact lt_irrefl a (by first | exact h1.2 | exact h2.1)
        · exact hy hyb
    have hcap_bd : |∫ y in Metric.ball (z i) ρ, (w i).toFun (a, y)| ≤
        Real.sqrt (windowCapacityConst k) * Real.sqrt (ρ ^ (k + 1)) * Real.sqrt (∫ p, gradSq (w i).toFun p) := by
      rw [hslice_wi, ← Real.sqrt_sq_eq_abs]
      calc Real.sqrt ((∫ y, wi_win.toFun (a, y)) ^ 2)
          ≤ Real.sqrt (windowCapacityConst k * ρ ^ (k + 1) * ∫ p, gradSq (w i).toFun p) :=
            Real.sqrt_le_sqrt (integral_slice_sq_le_windowCapacityConst hk a (z i) hρ hρ_lt_r0 wi_win)
        _ = Real.sqrt (windowCapacityConst k) * Real.sqrt (ρ ^ (k + 1)) * Real.sqrt (∫ p, gradSq (w i).toFun p) := by
            rw [Real.sqrt_mul (mul_nonneg hκ_pos.le (pow_nonneg hρ.le _)), Real.sqrt_mul hκ_pos.le]
    have hCcap_nn : 0 ≤ unitBallVol k * traceL2Const k := mul_nonneg ENNReal.toReal_nonneg (traceL2Const_pos k).le
    have herr_bd : |∫ y in Metric.ball (z i) ρ, (φ y - φ (z i)) * (w i).toFun (a, y)| ≤
        werr * Real.sqrt (unitBallVol k * traceL2Const k) * Real.sqrt (ρ ^ (k + 1)) * Real.sqrt (∫ p, gradSq (w i).toFun p) := by
      rw [← Real.sqrt_sq_eq_abs]
      calc Real.sqrt ((∫ y in Metric.ball (z i) ρ, (φ y - φ (z i)) * (w i).toFun (a, y)) ^ 2)
          ≤ Real.sqrt (werr ^ 2 * (unitBallVol k * traceL2Const k) * ρ ^ (k + 1) * ∫ p, gradSq (w i).toFun p) :=
            Real.sqrt_le_sqrt (abs_integral_mul_trace_le hk a (z i) hρ hwerr_pos.le (w i).contDiff
              (w i).hasCompactSupport (hφ.aestronglyMeasurable.sub aestronglyMeasurable_const).restrict (hε_pos_i i hi).2)
        _ = werr * Real.sqrt (unitBallVol k * traceL2Const k) * Real.sqrt (ρ ^ (k + 1)) * Real.sqrt (∫ p, gradSq (w i).toFun p) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
              Real.sqrt_mul (sq_nonneg werr), Real.sqrt_sq hwerr_pos.le]
    rw [hsplit_i]
    calc |φ (z i) * (∫ y in Metric.ball (z i) ρ, (w i).toFun (a, y)) +
            ∫ y in Metric.ball (z i) ρ, (φ y - φ (z i)) * (w i).toFun (a, y)|
        ≤ |φ (z i)| * |∫ y in Metric.ball (z i) ρ, (w i).toFun (a, y)| +
            |∫ y in Metric.ball (z i) ρ, (φ y - φ (z i)) * (w i).toFun (a, y)| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ |φ (z i)| * (Real.sqrt (windowCapacityConst k) * Real.sqrt (ρ ^ (k + 1)) * Real.sqrt (∫ p, gradSq (w i).toFun p)) +
            werr * Real.sqrt (unitBallVol k * traceL2Const k) * Real.sqrt (ρ ^ (k + 1)) * Real.sqrt (∫ p, gradSq (w i).toFun p) :=
          add_le_add (mul_le_mul_of_nonneg_left hcap_bd (abs_nonneg _)) herr_bd
      _ = A i * Real.sqrt (ρ ^ (k + 1)) * Real.sqrt (∫ p, gradSq (w i).toFun p) := by dsimp only [A]; ring
  have hsum_abs : |∫ y : Euc k, φ y * v.toFun (a, y)| ≤
      ∑ i ∈ Ipos, (A i * Real.sqrt ((ε * b i) ^ (k + 1))) * Real.sqrt (∫ p : SlabPoint k, gradSq (w i).toFun p) := by
    rw [hslice_split]; exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hper_term)
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Ipos
    (fun i => A i * Real.sqrt ((ε * b i) ^ (k + 1)))
    (fun i => Real.sqrt (∫ p : SlabPoint k, gradSq (w i).toFun p))
  have hsum1 : ∑ i ∈ Ipos, (A i * Real.sqrt ((ε * b i) ^ (k + 1))) ^ 2 ≤ ε ^ (k + 1) * (windowCapacityConst k * S + δ) := by
    have heq : ∑ i ∈ Ipos, (A i * Real.sqrt ((ε * b i) ^ (k + 1))) ^ 2 =
        ε ^ (k + 1) * ∑ i ∈ Ipos, (A i) ^ 2 * (b i) ^ (k + 1) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi => ?_
      rw [mul_pow, Real.sq_sqrt (pow_nonneg (mul_pos hε_pos (hIpos_pos i hi)).le _), mul_pow]; ring
    rw [heq]; exact mul_le_mul_of_nonneg_left hwerr_ineq (pow_nonneg hε_pos.le _)
  have hsum2 : ∑ i ∈ Ipos, (Real.sqrt (∫ p : SlabPoint k, gradSq (w i).toFun p)) ^ 2 =
      ∑ i ∈ Ipos, ∫ p : SlabPoint k, gradSq (w i).toFun p :=
    Finset.sum_congr rfl fun i _ => Real.sq_sqrt (integral_nonneg (gradSq_nonneg _))
  have hsq_le : (∫ y : Euc k, φ y * v.toFun (a, y)) ^ 2 ≤
      (∑ i ∈ Ipos, (A i * Real.sqrt ((ε * b i) ^ (k + 1))) *
        Real.sqrt (∫ p : SlabPoint k, gradSq (w i).toFun p)) ^ 2 := by
    have hnn : 0 ≤ ∑ i ∈ Ipos, (A i * Real.sqrt ((ε * b i) ^ (k + 1))) *
        Real.sqrt (∫ p : SlabPoint k, gradSq (w i).toFun p) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (add_nonneg (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
        (mul_nonneg hwerr_pos.le (Real.sqrt_nonneg _))) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    have hmul := mul_le_mul hsum_abs hsum_abs (abs_nonneg _) hnn
    simpa [sq, sq_abs] using hmul
  calc (∫ y : Euc k, φ y * v.toFun (a, y)) ^ 2
      ≤ (∑ i ∈ Ipos, (A i * Real.sqrt ((ε * b i) ^ (k + 1))) ^ 2) *
          (∑ i ∈ Ipos, ∫ p : SlabPoint k, gradSq (w i).toFun p) := by rw [← hsum2]; exact hsq_le.trans hCS
    _ ≤ (ε ^ (k + 1) * (windowCapacityConst k * S + δ)) * (((1 + δ) / (1 - δ)) * slabForm E v.toFun v.toFun) :=
        mul_le_mul hsum1 hgrad_sum (Finset.sum_nonneg fun i _ => integral_nonneg (gradSq_nonneg _))
          (mul_nonneg (pow_nonneg hε_pos.le _) (add_nonneg (mul_nonneg hκ_pos.le hS_nn) hδ_pos.le))
    _ = ε ^ (k + 1) * ((windowCapacityConst k * S + δ) * ((1 + δ) / (1 - δ))) * slabForm E v.toFun v.toFun := by ring
    _ ≤ ε ^ (k + 1) * (windowCapacityConst k * S + η) * slabForm E v.toFun v.toFun :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ_ineq (pow_nonneg hε_pos.le _))
          (uniform_coercivity_testFn hl hE v).1

/-- Sharp upper bound on the diagonal quadratic form `midInner φ φ` as `ε → 0⁺`. -/
lemma eventually_upper_bound_diag {k : ℕ} (hk : 2 ≤ k)
    {l E a : ℝ} (hl : 0 < l) (hE : E < Real.pi ^ 2 / l ^ 2) (ha0 : 0 < a) (hal : a < l)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : ι → Euc k) (b : ι → ℝ) (hb : ∀ i, 0 ≤ b i)
    {R : ℝ} (hR : 0 < R) (_hRa : R < min a (l - a))
    (hdisj : Pairwise (fun i j => Disjoint (Metric.ball (z i) R) (Metric.ball (z j) R)))
    (O : ℝ → Set (SlabPoint k))
    (hO_sec : ∀ᶠ ε in 𝓝[>] (0 : ℝ), sectionAt (O ε) a ⊆ ⋃ i : ι, Metric.ball (z i) (ε * b i))
    {φ : Euc k → ℝ} (hφ : MemLp φ 2 volume) (hφ_cont : ∀ i : ι, ContinuousAt φ (z i))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ε ^ (-(k + 1 : ℝ)) * midInner hl hE ha0.le hal.le (O ε) (hφ.toLp φ) (hφ.toLp φ) ≤
        windowCapacityConst k * (∑ i : ι, (b i) ^ (k + 1) * (φ (z i)) ^ 2) + η := by
  set S : ℝ := ∑ i : ι, (b i) ^ (k + 1) * (φ (z i)) ^ 2
  set κ := windowCapacityConst k
  have hκ_pos : 0 < κ := windowCapacityConst_pos hk
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ => mul_nonneg (pow_nonneg (hb i) _) (sq_nonneg _)
  let Ipos : Finset ι := Finset.univ.filter fun i => 0 < b i
  have hS_eq : ∑ i ∈ Ipos, (b i) ^ (k + 1) * (φ (z i)) ^ 2 = S := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
    simp only [Ipos, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
    simp [le_antisymm hi (hb i)]
  by_cases hIpos : Ipos = ∅
  · filter_upwards [hO_sec, self_mem_nhdsWithin] with ε hsec hε
    have hmid0 : midInner hl hE ha0.le hal.le (O ε) (hφ.toLp φ) (hφ.toLp φ) ≤ 0 := by
      refine midInner_le_of_testFn_bound hl hE ha0.le hal.le (O ε) hφ le_rfl fun v => ?_
      have hv0 : ∀ y : Euc k, v.toFun (a, y) = 0 := fun y => by
        by_contra hne
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hsec (v.tsupport_subset (subset_tsupport v.toFun hne)).1)
        have hbi0 : b i = 0 := by
          by_contra hne0
          have : i ∈ Ipos := Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne (hb i) (Ne.symm hne0)⟩
          rw [hIpos] at this; exact Finset.notMem_empty i this
        rw [hbi0, mul_zero, Metric.ball_zero] at hi; exact Set.notMem_empty y hi
      simp [hv0]
    have hle0 := mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (le_of_lt hε) (-(k + 1 : ℝ))) hmid0
    change _ ≤ κ * S + η; nlinarith [mul_nonneg hκ_pos.le hS_nn]
  have hIpos_ne : Ipos.Nonempty := Finset.ne_empty_iff_nonempty.mp hIpos
  have hex_δ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 2 ∧ (κ * S + δ) * ((1 + δ) / (1 - δ)) ≤ κ * S + η := by
    have hcont : ContinuousAt (fun x : ℝ => (κ * S + x) * ((1 + x) / (1 - x))) 0 := by
      fun_prop (disch := norm_num)
    have hval : (κ * S + (0 : ℝ)) * ((1 + 0) / (1 - 0)) = κ * S := by norm_num
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp
      (hcont.preimage_mem_nhds (Iio_mem_nhds (show (κ * S + (0 : ℝ)) * ((1 + 0) / (1 - 0)) < κ * S + η by rw [hval]; linarith)))
    set δ := min (r / 2) (1 / 4)
    refine ⟨δ, lt_min (by positivity) (by norm_num),
      lt_of_le_of_lt (min_le_right _ _) (by norm_num), le_of_lt (hr_sub ?_)⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (lt_min (by positivity) (by norm_num))]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  obtain ⟨δ, hδ_pos, hδ_half, hδ_ineq⟩ := hex_δ
  set D_P := 2 * |E| * (2 / ((k : ℝ) - 1)) ^ 2 + 1
  have hDP_pos : 0 < D_P := by positivity
  set r₀ : ℝ := min (R / 2) (Real.sqrt (δ / D_P))
  have hr₀_pos : 0 < r₀ := lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity))
  have hr₀_lt_R : r₀ < R := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hr₀_poinc : 2 * |E| * (2 / ((k : ℝ) - 1)) ^ 2 * r₀ ^ 2 ≤ δ := by
    have hsq : r₀ ^ 2 ≤ δ / D_P := by
      have := Real.sq_sqrt (show 0 ≤ δ / D_P by positivity); nlinarith [min_le_right (R / 2) (Real.sqrt (δ / D_P)), hr₀_pos]
    have h1 : 2 * |E| * (2 / ((k : ℝ) - 1)) ^ 2 * r₀ ^ 2 ≤ D_P * r₀ ^ 2 := by nlinarith [sq_nonneg r₀]
    have h2 : D_P * r₀ ^ 2 ≤ D_P * (δ / D_P) := mul_le_mul_of_nonneg_left hsq hDP_pos.le
    rw [mul_div_cancel₀ _ hDP_pos.ne'] at h2; linarith
  set C_err := 2 * (Ipos.card : ℝ) * cutCrossConst E r₀ *
    (1 + 2 * (2 / ((k : ℝ) - 1)) ^ 2) * coercConst l E
  obtain ⟨K0, hK0⟩ := exists_nat_gt (C_err / δ)
  set K : ℕ := K0 + 1
  have hK_pos : 0 < K := Nat.succ_pos K0
  have hK_err : C_err / (K : ℝ) ≤ δ := by
    have hK_gt : C_err / δ < (K : ℝ) := lt_of_lt_of_le hK0 (by exact_mod_cast Nat.le_succ K0)
    have hKr : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
    rw [div_le_iff₀ hKr]; linarith [(div_lt_iff₀ hδ_pos).mp hK_gt]
  set C_cap := unitBallVol k * traceL2Const k
  have hCcap_pos : 0 < C_cap := mul_pos
    (ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : Euc k) zero_lt_one).ne' measure_ball_lt_top.ne)
    (traceL2Const_pos k)
  have hex_werr : ∃ (werr : ℝ), 0 < werr ∧
      ∑ i ∈ Ipos, (|φ (z i)| * Real.sqrt κ + werr * Real.sqrt C_cap) ^ 2 * (b i) ^ (k + 1) ≤ κ * S + δ := by
    let F : ℝ → ℝ := fun x =>
      ∑ i ∈ Ipos, (|φ (z i)| * Real.sqrt κ + x * Real.sqrt C_cap) ^ 2 * (b i) ^ (k + 1)
    have hF_cont : Continuous F := by
      have h : ∀ s : Finset ι, Continuous (fun x : ℝ =>
          ∑ i ∈ s, (|φ (z i)| * Real.sqrt κ + x * Real.sqrt C_cap) ^ 2 * (b i) ^ (k + 1)) := by
        intro s; induction s using Finset.induction_on with
        | empty => simp [continuous_const]
        | @insert j s hj ih =>
          have ht : Continuous (fun x : ℝ => (|φ (z j)| * Real.sqrt κ + x * Real.sqrt C_cap) ^ 2 * (b j) ^ (k + 1)) :=
            ((continuous_const.add (continuous_id.mul continuous_const)).pow 2).mul continuous_const
          convert ht.add ih using 1; ext x; simp [Finset.sum_insert hj]
      exact h Ipos
    have hF0 : F 0 = κ * S := by
      simp only [F, zero_mul, add_zero, mul_pow, sq_abs, Real.sq_sqrt hκ_pos.le]
      rw [← hS_eq, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp
      (hF_cont.continuousAt.preimage_mem_nhds (Iio_mem_nhds (show F 0 < κ * S + δ by rw [hF0]; linarith)))
    refine ⟨r / 2, by positivity, le_of_lt (hr_sub ?_)⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith
  obtain ⟨werr, hwerr_pos, hwerr_ineq⟩ := hex_werr
  set rK : ℝ := r₀ * (1 / 2 : ℝ) ^ K
  have hrK_pos : 0 < rK := by positivity
  have hex_ε₀ : ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
      (∀ i : ι, ε * b i < R) ∧
      (∀ i ∈ Ipos, 2 * (ε * b i) < rK ∧ ∀ y ∈ Metric.ball (z i) (ε * b i), |φ y - φ (z i)| ≤ werr) := by
    have hper : ∀ i : ι, ∃ ε_i > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) ε_i,
        ε * b i < R ∧ (i ∈ Ipos → 2 * (ε * b i) < rK ∧ ∀ y ∈ Metric.ball (z i) (ε * b i), |φ y - φ (z i)| ≤ werr) := by
      intro i
      by_cases hi : i ∈ Ipos
      · have hbi : 0 < b i := (Finset.mem_filter.mp hi).2
        obtain ⟨rc, hrc, hball⟩ := Metric.continuousAt_iff.mp (hφ_cont i) werr hwerr_pos
        refine ⟨min (R / b i) (min (rK / (2 * b i)) (rc / b i)),
          lt_min (div_pos hR hbi) (lt_min (by positivity) (div_pos hrc hbi)), fun ε hε => ?_⟩
        have h1 : ε * b i < R := (lt_div_iff₀ hbi).mp (lt_of_lt_of_le hε.2 (min_le_left _ _))
        have h2 : 2 * (ε * b i) < rK := by
          have := (lt_div_iff₀ (mul_pos zero_lt_two hbi)).mp (lt_of_lt_of_le hε.2 ((min_le_right _ _).trans (min_le_left _ _)))
          linarith
        have h3 : ε * b i < rc := (lt_div_iff₀ hbi).mp (lt_of_lt_of_le hε.2 ((min_le_right _ _).trans (min_le_right _ _)))
        exact ⟨h1, fun _ => ⟨h2, fun y hy => by have := hball (Metric.ball_subset_ball h3.le hy); rw [Real.dist_eq] at this; exact this.le⟩⟩
      · have hbi0 : b i = 0 := by
          simp only [Ipos, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi; exact le_antisymm hi (hb i)
        exact ⟨1, zero_lt_one, fun _ _ => ⟨by simpa [hbi0] using hR, fun h => (hi h).elim⟩⟩
    choose ε_of hε_pos hε_spec using hper
    obtain ⟨i0, _⟩ := hIpos_ne
    obtain ⟨imin, _, hmin⟩ := Finset.exists_min_image Finset.univ ε_of ⟨i0, Finset.mem_univ i0⟩
    exact ⟨ε_of imin, hε_pos imin, fun ε hε => ⟨fun i =>
      (hε_spec i ε ⟨hε.1, lt_of_lt_of_le hε.2 (hmin i (Finset.mem_univ i))⟩).1,
      fun i hi => (hε_spec i ε ⟨hε.1, lt_of_lt_of_le hε.2 (hmin i (Finset.mem_univ i))⟩).2 hi⟩⟩
  obtain ⟨ε₀, hε₀, hε_props⟩ := hex_ε₀
  filter_upwards [hO_sec, Ioo_mem_nhdsGT hε₀] with ε hsec hε
  have hε_pos : 0 < ε := hε.1
  have hmid_le : midInner hl hE ha0.le hal.le (O ε) (hφ.toLp φ) (hφ.toLp φ) ≤ ε ^ (k + 1) * (κ * S + η) :=
    midInner_le_of_testFn_bound hl hE ha0.le hal.le (O ε) hφ
      (mul_nonneg (pow_nonneg hε_pos.le _) (by nlinarith [mul_nonneg hκ_pos.le hS_nn]))
      fun v => upper_bound_testFn_of_params hk hl hE Ipos z b
        (fun i hi => (Finset.mem_filter.mp hi).2)
        (fun i hi => le_antisymm (by simp only [Ipos, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi; exact hi) (hb i))
        hdisj hδ_pos hδ_half hS_nn hε_pos hr₀_pos hr₀_lt_R hK_pos hwerr_pos
        hδ_ineq hr₀_poinc hK_err hφ hwerr_ineq (hε_props ε hε).1 (hε_props ε hε).2 hsec v
  have hmul := mul_le_mul_of_nonneg_left hmid_le (Real.rpow_nonneg hε_pos.le (-(k + 1 : ℝ)))
  rw [← mul_assoc, rpow_neg_mul_pow_eq_one hε_pos, one_mul] at hmul
  exact hmul

/-- Diagonal case (`ψ = φ`) of the sharp small-window capacity asymptotic. -/
lemma tendsto_midInner_small_windows_diag {k : ℕ} (hk : 2 ≤ k)
    {l E a : ℝ} (hl : 0 < l) (hE : E < Real.pi ^ 2 / l ^ 2) (ha0 : 0 < a) (hal : a < l)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : ι → Euc k) (b : ι → ℝ) (hb : ∀ i, 0 ≤ b i)
    {R : ℝ} (hR : 0 < R) (hRa : R < min a (l - a))
    (hdisj : Pairwise (fun i j => Disjoint (Metric.ball (z i) R) (Metric.ball (z j) R)))
    (O : ℝ → Set (SlabPoint k))
    (hO_sub : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i : ι,
      windowDomain k a (z i) R (ε * b i) ⊆ slabInterior l (O ε))
    (hO_sec : ∀ᶠ ε in 𝓝[>] (0 : ℝ), sectionAt (O ε) a ⊆ ⋃ i : ι, Metric.ball (z i) (ε * b i))
    {φ : Euc k → ℝ} (hφ : MemLp φ 2 volume) (hφ_cont : ∀ i : ι, ContinuousAt φ (z i)) :
    Tendsto (fun ε : ℝ => ε ^ (-(k + 1 : ℝ)) *
        midInner hl hE ha0.le hal.le (O ε) (hφ.toLp φ) (hφ.toLp φ))
      (𝓝[>] 0) (𝓝 (windowCapacityConst k * ∑ i : ι, (b i) ^ (k + 1) * (φ (z i)) ^ 2)) := by
  rw [tendsto_order]
  set L := windowCapacityConst k * ∑ i : ι, (b i) ^ (k + 1) * (φ (z i)) ^ 2
  refine ⟨fun c hc => ?_, fun c hc => ?_⟩
  · filter_upwards [eventually_lower_bound_diag hk hl hE ha0 hal z b hb hR hRa hdisj O hO_sub hφ hφ_cont (show 0 < (L - c) / 2 by linarith)]
      with ε hε; linarith
  · filter_upwards [eventually_upper_bound_diag hk hl hE ha0 hal z b hb hR hRa hdisj O hO_sec hφ hφ_cont (show 0 < (c - L) / 2 by linarith)]
      with ε hε; linarith

/-- Sharp small-window capacity asymptotic `(C)` for `k ≥ 2`:
as `ε → 0⁺`, for finitely many shrinking circular windows `B(z i, ε b i)` in the mid-plane `t = a`,
`ε^{-(k+1)} * midInner (O ε) ψ φ → windowCapacityConst k * ∑ i, (b i)^(k+1) * ψ(z i) * φ(z i)`. -/
theorem tendsto_midInner_small_windows {k : ℕ} (hk : 2 ≤ k)
    {l E a : ℝ} (hl : 0 < l) (hE : E < Real.pi ^ 2 / l ^ 2) (ha0 : 0 < a) (hal : a < l)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : ι → Euc k) (b : ι → ℝ) (hb : ∀ i, 0 ≤ b i)
    {R : ℝ} (hR : 0 < R) (hRa : R < min a (l - a))
    (hdisj : Pairwise (fun i j => Disjoint (Metric.ball (z i) R) (Metric.ball (z j) R)))
    (O : ℝ → Set (SlabPoint k)) (_hO_open : ∀ ε > 0, IsOpen (O ε))
    (hO_sub : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i : ι,
      ((Set.Ioo (a - R) a ∪ Set.Ioo a (a + R)) ×ˢ Metric.ball (z i) R) ∪
        ({a} ×ˢ Metric.ball (z i) (ε * b i)) ⊆ slabInterior l (O ε))
    (hO_sec : ∀ᶠ ε in 𝓝[>] (0 : ℝ), sectionAt (O ε) a ⊆ ⋃ i : ι, Metric.ball (z i) (ε * b i))
    {φ ψ : Euc k → ℝ} (hφ : MemLp φ 2 volume) (hψ : MemLp ψ 2 volume)
    (hφ_cont : ∀ i : ι, ContinuousAt φ (z i)) (hψ_cont : ∀ i : ι, ContinuousAt ψ (z i)) :
    Tendsto (fun ε : ℝ => ε ^ (-(k + 1 : ℝ)) *
        midInner hl hE ha0.le hal.le (O ε) (hψ.toLp ψ) (hφ.toLp φ))
      (𝓝[>] 0) (𝓝 (windowCapacityConst k * ∑ i : ι, (b i) ^ (k + 1) * ψ (z i) * φ (z i))) := by
  have hadd := tendsto_midInner_small_windows_diag hk hl hE ha0 hal z b hb hR hRa hdisj O hO_sub hO_sec
    (hψ.add hφ) (fun i => (hψ_cont i).add (hφ_cont i))
  have hsub := tendsto_midInner_small_windows_diag hk hl hE ha0 hal z b hb hR hRa hdisj O hO_sub hO_sec
    (hψ.sub hφ) (fun i => (hψ_cont i).sub (hφ_cont i))
  have hcomb := (hadd.sub hsub).const_mul (1 / 4 : ℝ)
  have hlim : (1 / 4 : ℝ) *
      (windowCapacityConst k * ∑ i : ι, (b i) ^ (k + 1) * ((ψ + φ) (z i)) ^ 2 -
        windowCapacityConst k * ∑ i : ι, (b i) ^ (k + 1) * ((ψ - φ) (z i)) ^ 2) =
      windowCapacityConst k * ∑ i : ι, (b i) ^ (k + 1) * ψ (z i) * φ (z i) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, ← mul_assoc, mul_comm (1 / 4 : ℝ), mul_assoc, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply, Pi.sub_apply]; ring
  rw [hlim] at hcomb
  refine hcomb.congr fun ε => ?_
  rw [MemLp.toLp_add hψ hφ, MemLp.toLp_sub hψ hφ,
    midInner_polarize hl hE ha0.le hal.le (O ε) (hψ.toLp ψ) (hφ.toLp φ)]
  ring

end SlabTransmission.WindowCapacity
end
