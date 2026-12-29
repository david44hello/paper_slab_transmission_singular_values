-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SlabTransmission.Proofs.LiftingAndSymmetry
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

open MeasureTheory Set Filter Topology Real Classical
open scoped ENNReal ContDiff RealInnerProductSpace

noncomputable section

namespace SlabTransmission.EndComparison

private lemma integrable_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact (h1.add h2).congr (.of_forall fun x => by simp [Finset.sum_insert ha])

private lemma continuous_finset_sum' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    convert h1.add h2 using 1
    ext x; simp [Finset.sum_insert ha]

/-! ## 1. Smooth Stampacchia positive-part truncation `smoothPosPart δ` -/

/-- Smooth `C^∞` approximation `h_δ(t) = ∫_0^t smoothTransition (r / δ) dr` to `max(t, 0)`. -/
def smoothPosPart (δ t : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..t, Real.smoothTransition (r / δ)

lemma contDiff_smoothTransition_infty :
    ContDiff ℝ (∞ : WithTop ℕ∞) Real.smoothTransition :=
  Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))

lemma hasDerivAt_smoothPosPart (δ t : ℝ) :
    HasDerivAt (smoothPosPart δ) (Real.smoothTransition (t / δ)) t := by
  have hcont : Continuous (fun r : ℝ => Real.smoothTransition (r / δ)) :=
    contDiff_smoothTransition_infty.continuous.comp (continuous_id.div_const δ)
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 t)) hcont.continuousAt

lemma deriv_smoothPosPart (δ t : ℝ) :
    deriv (smoothPosPart δ) t = Real.smoothTransition (t / δ) :=
  (hasDerivAt_smoothPosPart δ t).deriv

lemma contDiff_smoothPosPart (δ : ℝ) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (smoothPosPart δ) := by
  rw [contDiff_infty]
  intro n
  cases n with
  | zero =>
    change ContDiff ℝ (0 : WithTop ℕ∞) (smoothPosPart δ)
    rw [contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun t => (hasDerivAt_smoothPosPart δ t).continuousAt
  | succ k =>
    change ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (smoothPosPart δ)
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    refine ⟨fun t => (hasDerivAt_smoothPosPart δ t).differentiableAt, by simp, ?_⟩
    have hfun : deriv (smoothPosPart δ) = fun t => Real.smoothTransition (t / δ) := by
      ext t; exact deriv_smoothPosPart δ t
    rw [hfun]
    exact (contDiff_smoothTransition_infty.of_le (by simp)).comp (contDiff_id.div_const δ)

lemma smoothPosPart_eq_zero_of_nonpos {δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ 0) :
    smoothPosPart δ t = 0 := by
  unfold smoothPosPart
  rw [intervalIntegral.integral_symm]
  have hzero : ∫ r in t..0, Real.smoothTransition (r / δ) = ∫ _r in t..0, (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [Set.uIcc_of_le ht] at hr
    exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hr.2 hδ.le)
  rw [hzero, intervalIntegral.integral_zero, neg_zero]

lemma smoothPosPart_nonneg {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    0 ≤ smoothPosPart δ t := by
  by_cases ht : t ≤ 0
  · rw [smoothPosPart_eq_zero_of_nonpos hδ ht]
  · push Not at ht
    exact intervalIntegral.integral_nonneg ht.le fun r _ => Real.smoothTransition.nonneg _

lemma smoothPosPart_le_self {δ : ℝ} (hδ : 0 < δ) {t : ℝ} (ht : 0 ≤ t) :
    smoothPosPart δ t ≤ t := by
  calc smoothPosPart δ t = ∫ r in (0 : ℝ)..t, Real.smoothTransition (r / δ) := rfl
    _ ≤ ∫ _r in (0 : ℝ)..t, (1 : ℝ) :=
        intervalIntegral.integral_mono_on ht
          ((contDiff_smoothTransition_infty.continuous.comp (continuous_id.div_const δ)).intervalIntegrable _ _)
          intervalIntegrable_const
          (fun r _ => Real.smoothTransition.le_one _)
    _ = t := by simp

lemma self_sub_smoothPosPart_le {δ : ℝ} (hδ : 0 < δ) {t : ℝ} (ht : 0 ≤ t) :
    t - smoothPosPart δ t ≤ δ := by
  have hcont : Continuous (fun r : ℝ => Real.smoothTransition (r / δ)) :=
    contDiff_smoothTransition_infty.continuous.comp (continuous_id.div_const δ)
  have hsub : t - smoothPosPart δ t = ∫ r in (0 : ℝ)..t, (1 - Real.smoothTransition (r / δ)) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hcont.intervalIntegrable 0 t)]
    simp [smoothPosPart]
  rw [hsub]
  by_cases htd : t ≤ δ
  · calc ∫ r in (0 : ℝ)..t, (1 - Real.smoothTransition (r / δ))
        ≤ ∫ _r in (0 : ℝ)..t, (1 : ℝ) :=
          intervalIntegral.integral_mono_on ht
            (intervalIntegrable_const.sub (hcont.intervalIntegrable 0 t))
            intervalIntegrable_const
            (fun r _ => by linarith [Real.smoothTransition.nonneg (r / δ)])
      _ = t := by simp
      _ ≤ δ := htd
  · push Not at htd
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_const.sub (hcont.intervalIntegrable 0 δ))
      (intervalIntegrable_const.sub (hcont.intervalIntegrable δ t))]
    have htail : ∫ r in δ..t, (1 - Real.smoothTransition (r / δ)) = ∫ _r in δ..t, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [Set.uIcc_of_le htd.le] at hr
      have hge1 : 1 ≤ r / δ := (one_le_div hδ).mpr hr.1
      rw [Real.smoothTransition.one_of_one_le hge1, sub_self]
    rw [htail, intervalIntegral.integral_zero, add_zero]
    calc ∫ r in (0 : ℝ)..δ, (1 - Real.smoothTransition (r / δ))
        ≤ ∫ _r in (0 : ℝ)..δ, (1 : ℝ) :=
          intervalIntegral.integral_mono_on hδ.le
            (intervalIntegrable_const.sub (hcont.intervalIntegrable 0 δ))
            intervalIntegrable_const
            (fun r _ => by linarith [Real.smoothTransition.nonneg (r / δ)])
      _ = δ := by simp

lemma abs_smoothPosPart_sub_le (δ a b : ℝ) :
    |smoothPosPart δ a - smoothPosPart δ b| ≤ |a - b| := by
  have hlip : LipschitzWith 1 (smoothPosPart δ) := by
    refine lipschitzWith_of_nnnorm_deriv_le
      (fun x => (hasDerivAt_smoothPosPart δ x).differentiableAt) fun x => ?_
    rw [deriv_smoothPosPart, Real.nnnorm_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  simpa [Real.dist_eq] using hlip.dist_le_mul a b

/-! ## 2. Continuous `L²(ℝ × ℝ^k)` embedding of `H¹₀(G)` and nested-slab inclusion -/

/-- Ambient `L²(ℝ × ℝ^k; ℝ)` Hilbert space. -/
abbrev L2Slab (k : ℕ) : Type := Lp ℝ 2 (volume : Measure (SlabPoint k))

def toL2SlabOnTest (k : ℕ) (l : ℝ) (O : Set (SlabPoint k)) :
    SlabTestFn k (slabInterior l O) →L[ℝ] L2Slab k :=
  LinearMap.mkContinuous
    { toFun := fun u =>
        MemLp.toLp u.toFun (u.contDiff.continuous.memLp_of_hasCompactSupport u.hasCompactSupport)
      map_add' := fun u v => by
        ext1
        filter_upwards [MemLp.coeFn_toLp ((u + v).contDiff.continuous.memLp_of_hasCompactSupport
            (u + v).hasCompactSupport),
          Lp.coeFn_add
            (MemLp.toLp u.toFun (u.contDiff.continuous.memLp_of_hasCompactSupport u.hasCompactSupport))
            (MemLp.toLp v.toFun (v.contDiff.continuous.memLp_of_hasCompactSupport v.hasCompactSupport)),
          MemLp.coeFn_toLp (u.contDiff.continuous.memLp_of_hasCompactSupport u.hasCompactSupport),
          MemLp.coeFn_toLp (v.contDiff.continuous.memLp_of_hasCompactSupport v.hasCompactSupport)]
          with p hp hadd hu hv
        rw [hp, hadd, Pi.add_apply, hu, hv]; rfl
      map_smul' := fun c u => by
        ext1
        simp only [RingHom.id_apply]
        filter_upwards [MemLp.coeFn_toLp ((c • u).contDiff.continuous.memLp_of_hasCompactSupport
            (c • u).hasCompactSupport),
          Lp.coeFn_smul c
            (MemLp.toLp u.toFun (u.contDiff.continuous.memLp_of_hasCompactSupport u.hasCompactSupport)),
          MemLp.coeFn_toLp (u.contDiff.continuous.memLp_of_hasCompactSupport u.hasCompactSupport)]
          with p hp hsmul hu
        rw [hp, hsmul, Pi.smul_apply, hu]; rfl }
    1
    (fun u => by
      rw [one_mul]
      let hu_mem : MemLp u.toFun 2 (volume : Measure (SlabPoint k)) :=
        u.contDiff.continuous.memLp_of_hasCompactSupport u.hasCompactSupport
      have hsq : ‖(hu_mem.toLp u.toFun : L2Slab k)‖ ^ 2 ≤ ‖u‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← real_inner_self_eq_norm_sq]
        change ∫ p, _ ≤ h1Inner u.toFun u.toFun
        have heq : (fun p => ⟪(hu_mem.toLp u.toFun : SlabPoint k → ℝ) p,
            (hu_mem.toLp u.toFun : SlabPoint k → ℝ) p⟫) =ᵐ[volume]
            (fun p => u.toFun p * u.toFun p) := by
          filter_upwards [MemLp.coeFn_toLp hu_mem] with p hp
          rw [hp, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, sq]
        rw [integral_congr_ae heq]
        have hint1 : Integrable (fun p => u.toFun p * u.toFun p) :=
          (u.contDiff.continuous.mul u.contDiff.continuous).integrable_of_hasCompactSupport
            u.hasCompactSupport.mul_right
        have hint2 : Integrable (fun p => gradInner u.toFun u.toFun p + u.toFun p * u.toFun p) := by
          have h1 := ((u.contDiff.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).continuous_fderiv
            one_ne_zero)
          have hpdT : Integrable (fun p => pdT u.toFun p * pdT u.toFun p) :=
            ((h1.clm_apply continuous_const).mul (h1.clm_apply continuous_const)).integrable_of_hasCompactSupport
              (HasCompactSupport.comp_left (u.hasCompactSupport.fderiv ℝ)
                (g := fun L : SlabPoint k →L[ℝ] ℝ => L (1, 0)) rfl).mul_right
          have hpdY : Integrable (fun p => ∑ i : Fin k, pdY i u.toFun p * pdY i u.toFun p)
              (volume : Measure (SlabPoint k)) :=
            integrable_finset_sum' (μ := (volume : Measure (SlabPoint k))) (Finset.univ : Finset (Fin k)) fun i _ =>
              ((h1.clm_apply continuous_const).mul (h1.clm_apply continuous_const)).integrable_of_hasCompactSupport
                (μ := (volume : Measure (SlabPoint k)))
                (HasCompactSupport.comp_left (u.hasCompactSupport.fderiv ℝ)
                  (g := fun L : SlabPoint k →L[ℝ] ℝ => L (0, EuclideanSpace.single i 1)) rfl).mul_right
          exact (hpdT.add hpdY).add hint1
        refine integral_mono hint1 hint2 fun p => ?_
        have hgnn : 0 ≤ gradInner u.toFun u.toFun p :=
          add_nonneg (mul_self_nonneg _) (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
        linarith
      change ‖(hu_mem.toLp u.toFun : L2Slab k)‖ ≤ ‖u‖
      have hn1 : 0 ≤ ‖(hu_mem.toLp u.toFun : L2Slab k)‖ := norm_nonneg _
      have hn2 : 0 ≤ ‖u‖ := norm_nonneg _
      nlinarith)

/-- Canonical bounded embedding `H¹₀(G) →L[ℝ] L²(ℝ × ℝ^k)` of operator norm `≤ 1`. -/
def toL2SlabCLM (k : ℕ) (l : ℝ) (O : Set (SlabPoint k)) :
    H10Space k l O →L[ℝ] L2Slab k :=
  extendToCompletion (toL2SlabOnTest k l O)

lemma toL2SlabCLM_toH10 {k : ℕ} {l : ℝ} {O : Set (SlabPoint k)}
    (u : SlabTestFn k (slabInterior l O)) :
    (toL2SlabCLM k l O (toH10 u) : SlabPoint k → ℝ) =ᵐ[volume] u.toFun := by
  have h1 : toL2SlabCLM k l O (toH10 u) = toL2SlabOnTest k l O u := by
    change UniformSpace.Completion.extension (toL2SlabOnTest k l O) (u : H10Space k l O) = _
    rw [UniformSpace.Completion.extension_coe (toL2SlabOnTest k l O).uniformContinuous]
  rw [h1]
  exact MemLp.coeFn_toLp (u.contDiff.continuous.memLp_of_hasCompactSupport u.hasCompactSupport)

lemma toL2SlabCLM_norm_le {k : ℕ} {l : ℝ} {O : Set (SlabPoint k)} (u : H10Space k l O) :
    ‖toL2SlabCLM k l O u‖ ≤ ‖u‖ := by
  induction u using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_le (continuous_norm.comp (toL2SlabCLM k l O).continuous) continuous_norm
  | ih w =>
    have h1 : ‖toL2SlabCLM k l O (toH10 w)‖ ≤ ‖w‖ := by
      change ‖UniformSpace.Completion.extension (toL2SlabOnTest k l O) (w : H10Space k l O)‖ ≤ _
      rw [UniformSpace.Completion.extension_coe (toL2SlabOnTest k l O).uniformContinuous]
      have hle : ‖toL2SlabOnTest k l O‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
      calc ‖toL2SlabOnTest k l O w‖ ≤ ‖toL2SlabOnTest k l O‖ * ‖w‖ := (toL2SlabOnTest k l O).le_opNorm w
        _ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg w)
        _ = ‖w‖ := one_mul _
    simpa [toH10, UniformSpace.Completion.norm_coe] using h1

lemma toL2SlabCLM_zero_outside {k : ℕ} {l : ℝ} {O : Set (SlabPoint k)} (u : H10Space k l O) :
    ∀ᵐ p ∂(volume : Measure (SlabPoint k)), p ∉ slabInterior l O →
      (toL2SlabCLM k l O u : SlabPoint k → ℝ) p = 0 := by
  let S : Set (L2Slab k) := {f | ∀ᵐ p ∂volume, p ∉ slabInterior l O → (f : SlabPoint k → ℝ) p = 0}
  have hS_closed : IsClosed S := by
    rw [← isSeqClosed_iff_isClosed]
    intro seq f hseq hlim
    obtain ⟨φ, _, hφ_ae⟩ := MeasureTheory.TendstoInMeasure.exists_seq_tendsto_ae
      (MeasureTheory.tendstoInMeasure_of_tendsto_Lp hlim)
    have hall : ∀ᵐ p ∂volume, ∀ n, p ∉ slabInterior l O → (seq (φ n) : SlabPoint k → ℝ) p = 0 :=
      ae_all_iff.mpr fun n => hseq (φ n)
    filter_upwards [hφ_ae, hall] with p hp hpn hpG
    exact tendsto_nhds_unique hp (by simp [hpn _ hpG])
  have hmem : toL2SlabCLM k l O u ∈ S := by
    induction u using UniformSpace.Completion.induction_on with
    | hp => exact hS_closed.preimage (toL2SlabCLM k l O).continuous
    | ih w =>
      show ∀ᵐ p ∂volume, p ∉ slabInterior l O → (toL2SlabCLM k l O (toH10 w) : SlabPoint k → ℝ) p = 0
      filter_upwards [toL2SlabCLM_toH10 w] with p hp hpG
      rw [hp]
      by_contra hne
      exact hpG (w.tsupport_subset (subset_tsupport w.toFun hne))
  exact hmem

def embedTestFn {k : ℕ} {l : ℝ} {O O' : Set (SlabPoint k)} (hOO' : O ⊆ O')
    (u : SlabTestFn k (slabInterior l O)) : SlabTestFn k (slabInterior l O') :=
  ⟨u.toFun, u.contDiff, u.hasCompactSupport,
    u.tsupport_subset.trans (Set.inter_subset_inter_left _ hOO')⟩

def embedH10OnTest {k : ℕ} {l : ℝ} {O O' : Set (SlabPoint k)} (hOO' : O ⊆ O') :
    SlabTestFn k (slabInterior l O) →L[ℝ] H10Space k l O' :=
  LinearMap.mkContinuous
    { toFun := fun u => toH10 (embedTestFn hOO' u)
      map_add' := fun u v => by
        have heq : embedTestFn hOO' (u + v) = embedTestFn hOO' u + embedTestFn hOO' v := by
          ext p; rfl
        rw [heq]; exact UniformSpace.Completion.coe_add _ _
      map_smul' := fun c u => by
        have heq : embedTestFn hOO' (c • u) = c • embedTestFn hOO' u := by
          ext p; rfl
        rw [heq]; exact UniformSpace.Completion.coe_smul c _ }
    1
    (fun u => by
      rw [one_mul]
      change ‖(embedTestFn hOO' u : H10Space k l O')‖ ≤ ‖u‖
      rw [UniformSpace.Completion.norm_coe]
      have hsq : ‖embedTestFn hOO' u‖ ^ 2 = ‖u‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]; rfl
      have hn1 : 0 ≤ ‖embedTestFn hOO' u‖ := norm_nonneg _
      have hn2 : 0 ≤ ‖u‖ := norm_nonneg _
      nlinarith)

/-- Inclusion `H¹₀(G) →L[ℝ] H¹₀(G')` for nested open slabs `O ⊆ O'`. -/
def embedH10CLM {k : ℕ} {l : ℝ} {O O' : Set (SlabPoint k)} (hOO' : O ⊆ O') :
    H10Space k l O →L[ℝ] H10Space k l O' :=
  extendToCompletion (embedH10OnTest hOO')

lemma embedH10CLM_toH10 {k : ℕ} {l : ℝ} {O O' : Set (SlabPoint k)} (hOO' : O ⊆ O')
    (u : SlabTestFn k (slabInterior l O)) :
    embedH10CLM hOO' (toH10 u) = toH10 (embedTestFn hOO' u) := by
  change UniformSpace.Completion.extension (embedH10OnTest hOO') (u : H10Space k l O) = _
  rw [UniformSpace.Completion.extension_coe (embedH10OnTest hOO').uniformContinuous]
  rfl

lemma toL2SlabCLM_embedH10CLM {k : ℕ} {l : ℝ} {O O' : Set (SlabPoint k)} (hOO' : O ⊆ O')
    (u : H10Space k l O) :
    toL2SlabCLM k l O' (embedH10CLM hOO' u) = toL2SlabCLM k l O u := by
  induction u using UniformSpace.Completion.induction_on with
  | hp =>
    exact isClosed_eq ((toL2SlabCLM k l O').continuous.comp (embedH10CLM hOO').continuous)
      (toL2SlabCLM k l O).continuous
  | ih w =>
    change toL2SlabCLM k l O' (embedH10CLM hOO' (toH10 w)) = toL2SlabCLM k l O (toH10 w)
    rw [embedH10CLM_toH10]
    ext1
    filter_upwards [toL2SlabCLM_toH10 (O := O') (embedTestFn hOO' w),
      toL2SlabCLM_toH10 (O := O) w] with p hp1 hp2
    rw [hp1, hp2]; rfl

lemma energyForm_embedH10CLM {k : ℕ} {E l : ℝ} {O O' : Set (SlabPoint k)} (hOO' : O ⊆ O')
    (u v : H10Space k l O) :
    energyForm k E l O' (embedH10CLM hOO' u) (embedH10CLM hOO' v) = energyForm k E l O u v := by
  induction u, v using UniformSpace.Completion.induction_on₂ with
  | hp =>
    exact isClosed_eq
      ((energyForm k E l O').continuous₂.comp
        (((embedH10CLM hOO').continuous.comp continuous_fst).prodMk
          ((embedH10CLM hOO').continuous.comp continuous_snd)))
      (energyForm k E l O).continuous₂
  | ih a b =>
    change energyForm k E l O' (embedH10CLM hOO' (toH10 a)) (embedH10CLM hOO' (toH10 b)) =
      energyForm k E l O (toH10 a) (toH10 b)
    rw [embedH10CLM_toH10, embedH10CLM_toH10, SobolevSlab.energyForm_toH10,
      SobolevSlab.energyForm_toH10]
    rfl

/-! ## 3. Lifting independence via MVT vertical cutoff -/

lemma abs_slabForm_le_general {k : ℕ} {U : Set (SlabPoint k)} (E : ℝ)
    (v : SlabTestFn k U) {r : SlabPoint k → ℝ}
    (hr_cd : ContDiff ℝ (1 : WithTop ℕ∞) r) (hr_cs : HasCompactSupport r) :
    |slabForm E v.toFun r| ≤
      (1 + |E|) * ‖v‖ * Real.sqrt (∫ p : SlabPoint k, (gradInner r r p + r p * r p)) := by
  have hr_cont : Continuous r := hr_cd.continuous
  have hr_fderiv : Continuous (fderiv ℝ r) := hr_cd.continuous_fderiv one_ne_zero
  have hpdT_r : Continuous (pdT r) := hr_fderiv.clm_apply continuous_const
  have hpdY_r : ∀ i : Fin k, Continuous (pdY i r) := fun i => hr_fderiv.clm_apply continuous_const
  have hcs_pdT_r : HasCompactSupport (pdT r) :=
    HasCompactSupport.comp_left (hr_cs.fderiv ℝ) (g := fun L : SlabPoint k →L[ℝ] ℝ => L (1, 0)) rfl
  have hcs_pdY_r : ∀ i : Fin k, HasCompactSupport (pdY i r) := fun i =>
    HasCompactSupport.comp_left (hr_cs.fderiv ℝ)
      (g := fun L : SlabPoint k →L[ℝ] ℝ => L (0, EuclideanSpace.single i 1)) rfl
  have hint_r : Integrable (fun p : SlabPoint k => gradInner r r p + r p * r p) := by
    have h1 : Integrable (fun p => pdT r p * pdT r p) :=
      (hpdT_r.mul hpdT_r).integrable_of_hasCompactSupport hcs_pdT_r.mul_right
    have h2 : Integrable (fun p => ∑ i : Fin k, pdY i r p * pdY i r p) :=
      integrable_finset_sum' _ fun i _ =>
        ((hpdY_r i).mul (hpdY_r i)).integrable_of_hasCompactSupport (hcs_pdY_r i).mul_right
    have h3 : Integrable (fun p => r p * r p) :=
      (hr_cont.mul hr_cont).integrable_of_hasCompactSupport hr_cs.mul_right
    exact (h1.add h2).add h3
  have hv_cd : ContDiff ℝ (1 : WithTop ℕ∞) v.toFun :=
    v.contDiff.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)
  have hpdT_v : Continuous (pdT v.toFun) := (hv_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hpdY_v : ∀ i : Fin k, Continuous (pdY i v.toFun) := fun i =>
    (hv_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hcs_pdT_v : HasCompactSupport (pdT v.toFun) :=
    HasCompactSupport.comp_left (v.hasCompactSupport.fderiv ℝ)
      (g := fun L : SlabPoint k →L[ℝ] ℝ => L (1, 0)) rfl
  have hcs_pdY_v : ∀ i : Fin k, HasCompactSupport (pdY i v.toFun) := fun i =>
    HasCompactSupport.comp_left (v.hasCompactSupport.fderiv ℝ)
      (g := fun L : SlabPoint k →L[ℝ] ℝ => L (0, EuclideanSpace.single i 1)) rfl
  have hint_v : Integrable (fun p : SlabPoint k => gradInner v.toFun v.toFun p + v.toFun p * v.toFun p) := by
    have h1 : Integrable (fun p => pdT v.toFun p * pdT v.toFun p) :=
      (hpdT_v.mul hpdT_v).integrable_of_hasCompactSupport hcs_pdT_v.mul_right
    have h2 : Integrable (fun p => ∑ i : Fin k, pdY i v.toFun p * pdY i v.toFun p) :=
      integrable_finset_sum' _ fun i _ =>
        ((hpdY_v i).mul (hpdY_v i)).integrable_of_hasCompactSupport (hcs_pdY_v i).mul_right
    have h3 : Integrable (fun p => v.toFun p * v.toFun p) :=
      (v.contDiff.continuous.mul v.contDiff.continuous).integrable_of_hasCompactSupport
        v.hasCompactSupport.mul_right
    exact (h1.add h2).add h3
  have hint_vr : Integrable (fun p : SlabPoint k => gradInner v.toFun r p - E * (v.toFun p * r p)) := by
    have h1 : Integrable (fun p => pdT v.toFun p * pdT r p) :=
      (hpdT_v.mul hpdT_r).integrable_of_hasCompactSupport hcs_pdT_v.mul_right
    have h2 : Integrable (fun p => ∑ i : Fin k, pdY i v.toFun p * pdY i r p) :=
      integrable_finset_sum' _ fun i _ =>
        ((hpdY_v i).mul (hpdY_r i)).integrable_of_hasCompactSupport (hcs_pdY_v i).mul_right
    have h3 : Integrable (fun p => v.toFun p * r p) :=
      (v.contDiff.continuous.mul hr_cont).integrable_of_hasCompactSupport v.hasCompactSupport.mul_right
    exact (h1.add h2).sub (h3.const_mul E)
  set A := ‖v‖
  set B := Real.sqrt (∫ p : SlabPoint k, (gradInner r r p + r p * r p))
  have hgnn : ∀ u : SlabPoint k → ℝ, ∀ p, 0 ≤ gradInner u u p := fun u p =>
    add_nonneg (mul_self_nonneg _) (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
  have hpoint : ∀ p : SlabPoint k,
      |gradInner v.toFun r p - E * (v.toFun p * r p)| ≤
        (1 + |E|) * (Real.sqrt (gradInner v.toFun v.toFun p + v.toFun p * v.toFun p) *
          Real.sqrt (gradInner r r p + r p * r p)) := by
    intro p
    have hcs1 : |gradInner v.toFun r p| ≤
        Real.sqrt (gradInner v.toFun v.toFun p) * Real.sqrt (gradInner r r p) := by
      have h1 : (gradInner v.toFun r p) ^ 2 ≤ gradInner v.toFun v.toFun p * gradInner r r p := by
        let a : Fin (k + 1) → ℝ := Fin.cons (pdT v.toFun p) (fun i => pdY i v.toFun p)
        let b : Fin (k + 1) → ℝ := Fin.cons (pdT r p) (fun i => pdY i r p)
        simpa [a, b, gradInner, Fin.sum_univ_succ, sq] using
          Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (k + 1))) a b
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (hgnn v.toFun p)]
      exact Real.sqrt_le_sqrt h1
    have hle1 := Real.sqrt_le_sqrt (le_add_of_nonneg_right (mul_self_nonneg (v.toFun p)) :
      gradInner v.toFun v.toFun p ≤ _)
    have hle2 := Real.sqrt_le_sqrt (le_add_of_nonneg_right (mul_self_nonneg (r p)) :
      gradInner r r p ≤ _)
    have hle3 : |v.toFun p| ≤ Real.sqrt (gradInner v.toFun v.toFun p + v.toFun p * v.toFun p) := by
      rw [← Real.sqrt_mul_self_eq_abs]; exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (hgnn v.toFun p))
    have hle4 : |r p| ≤ Real.sqrt (gradInner r r p + r p * r p) := by
      rw [← Real.sqrt_mul_self_eq_abs]; exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (hgnn r p))
    calc |gradInner v.toFun r p - E * (v.toFun p * r p)|
        ≤ |gradInner v.toFun r p| + |E| * (|v.toFun p| * |r p|) := by
          simpa [abs_mul] using abs_sub (gradInner v.toFun r p) (E * (v.toFun p * r p))
      _ ≤ Real.sqrt (gradInner v.toFun v.toFun p + v.toFun p * v.toFun p) *
            Real.sqrt (gradInner r r p + r p * r p) +
          |E| * (Real.sqrt (gradInner v.toFun v.toFun p + v.toFun p * v.toFun p) *
            Real.sqrt (gradInner r r p + r p * r p)) := by
          gcongr
          exact hcs1.trans (mul_le_mul hle1 hle2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      _ = (1 + |E|) * _ := by ring
  have hAM : ∀ t > 0, |slabForm E v.toFun r| ≤ ((1 + |E|) / 2) * (t * A ^ 2 + t⁻¹ * B ^ 2) := by
    intro t ht
    have hA2 : ∫ p, (gradInner v.toFun v.toFun p + v.toFun p * v.toFun p) = A ^ 2 := by
      change h1Inner v.toFun v.toFun = ‖v‖ ^ 2
      rw [← real_inner_self_eq_norm_sq]; rfl
    have hB2 : ∫ p, (gradInner r r p + r p * r p) = B ^ 2 := by
      rw [Real.sq_sqrt (integral_nonneg fun p => add_nonneg (hgnn r p) (mul_self_nonneg _))]
    have hpt : ∀ p, |gradInner v.toFun r p - E * (v.toFun p * r p)| ≤
        ((1 + |E|) / 2) * (t * (gradInner v.toFun v.toFun p + v.toFun p * v.toFun p) +
          t⁻¹ * (gradInner r r p + r p * r p)) := by
      intro p
      set a := Real.sqrt (gradInner v.toFun v.toFun p + v.toFun p * v.toFun p)
      set b := Real.sqrt (gradInner r r p + r p * r p)
      have ha2 : a ^ 2 = gradInner v.toFun v.toFun p + v.toFun p * v.toFun p :=
        Real.sq_sqrt (add_nonneg (hgnn v.toFun p) (mul_self_nonneg _))
      have hb2 : b ^ 2 = gradInner r r p + r p * r p :=
        Real.sq_sqrt (add_nonneg (hgnn r p) (mul_self_nonneg _))
      have hsq : 0 ≤ (Real.sqrt t * a - Real.sqrt t⁻¹ * b) ^ 2 := sq_nonneg _
      have h1 : (Real.sqrt t * a) ^ 2 = t * a ^ 2 := by rw [mul_pow, Real.sq_sqrt ht.le]
      have h2 : (Real.sqrt t⁻¹ * b) ^ 2 = t⁻¹ * b ^ 2 := by rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr ht.le)]
      have h3 : Real.sqrt t * Real.sqrt t⁻¹ = 1 := by
        rw [← Real.sqrt_mul ht.le, mul_inv_cancel₀ ht.ne', Real.sqrt_one]
      have hab : 2 * (a * b) ≤ t * a ^ 2 + t⁻¹ * b ^ 2 := by nlinarith
      have h1E : 0 ≤ 1 + |E| := by positivity
      calc |gradInner v.toFun r p - E * (v.toFun p * r p)|
          ≤ (1 + |E|) * (a * b) := hpoint p
        _ ≤ ((1 + |E|) / 2) * (t * a ^ 2 + t⁻¹ * b ^ 2) := by nlinarith
        _ = _ := by rw [ha2, hb2]
    calc |slabForm E v.toFun r|
        ≤ ∫ p, |gradInner v.toFun r p - E * (v.toFun p * r p)| := abs_integral_le_integral_abs
      _ ≤ ∫ p, ((1 + |E|) / 2) * (t * (gradInner v.toFun v.toFun p + v.toFun p * v.toFun p) +
            t⁻¹ * (gradInner r r p + r p * r p)) :=
          integral_mono hint_vr.norm (((hint_v.const_mul t).add (hint_r.const_mul t⁻¹)).const_mul _) hpt
      _ = ((1 + |E|) / 2) * (t * A ^ 2 + t⁻¹ * B ^ 2) := by
          rw [integral_const_mul, integral_add (hint_v.const_mul t) (hint_r.const_mul t⁻¹),
            integral_const_mul, integral_const_mul, hA2, hB2]
  by_cases hA0 : A = 0
  · have hlim : ∀ ε > 0, |slabForm E v.toFun r| ≤ ε := by
      intro ε hε
      set t := ((1 + |E|) * B ^ 2 + 1) / (2 * ε)
      have ht : 0 < t := by positivity
      have h1 := hAM t ht
      rw [hA0, zero_pow two_ne_zero, mul_zero, zero_add] at h1
      have h2 : ((1 + |E|) / 2) * (t⁻¹ * B ^ 2) ≤ ε := by
        have hmul : ((1 + |E|) / 2) * (t⁻¹ * B ^ 2) = ((1 + |E|) * B ^ 2) / (2 * t) := by
          field_simp
        rw [hmul, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * t)]
        have h2t : 2 * t * ε = (1 + |E|) * B ^ 2 + 1 := by
          dsimp [t]; field_simp
        linarith
      exact h1.trans h2
    have h0 : |slabForm E v.toFun r| = 0 := by
      by_contra hne
      have hpos : 0 < |slabForm E v.toFun r| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
      linarith [hlim (|slabForm E v.toFun r| / 2) (by linarith)]
    rw [h0, hA0]; simp
  · by_cases hB0 : B = 0
    · have hlim : ∀ ε > 0, |slabForm E v.toFun r| ≤ ε := by
        intro ε hε
        set t := (2 * ε) / ((1 + |E|) * A ^ 2 + 1)
        have ht : 0 < t := by positivity
        have h1 := hAM t ht
        rw [hB0, zero_pow two_ne_zero, mul_zero, add_zero] at h1
        have h2 : ((1 + |E|) / 2) * (t * A ^ 2) ≤ ε := by
          have hden : 0 < (1 + |E|) * A ^ 2 + 1 := by positivity
          have hmul : ((1 + |E|) / 2) * (t * A ^ 2) =
              ((1 + |E|) * A ^ 2) * ε / ((1 + |E|) * A ^ 2 + 1) := by
            dsimp [t]; field_simp
          rw [hmul, div_le_iff₀ hden]
          nlinarith [sq_nonneg A, abs_nonneg E]
        exact h1.trans h2
      have h0 : |slabForm E v.toFun r| = 0 := by
        by_contra hne
        have hpos : 0 < |slabForm E v.toFun r| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
        linarith [hlim (|slabForm E v.toFun r| / 2) (by linarith)]
      rw [h0, hB0]; simp
    · have hApos : 0 < A := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hA0)
      have hBpos : 0 < B := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hB0)
      have h1 := hAM (B / A) (div_pos hBpos hApos)
      have hsimp : ((1 + |E|) / 2) * ((B / A) * A ^ 2 + (B / A)⁻¹ * B ^ 2) = (1 + |E|) * A * B := by
        field_simp; ring
      linarith

/-- Lifting independence at `t = 0`: `energyForm uₗ u₀` does not depend on the choice of lifting `η₀`. -/
theorem lifting_independent_left {k : ℕ} {E l : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) {O : Set (SlabPoint k)}
    {f : TestFnPlane k (sectionAt O 0)} {g : TestFnPlane k (sectionAt O l)}
    {η₀ η₀' ηₗ : SlabPoint k → ℝ} {u₀ u₀' uₗ : H10Space k l O}
    (hη₀ : IsEndLifting k l O 0 f.toFun η₀)
    (hη₀' : IsEndLifting k l O 0 f.toFun η₀')
    (hηₗ : IsEndLifting k l O l g.toFun ηₗ)
    (hu₀ : IsDirichletCorrection k E l O η₀ u₀)
    (hu₀' : IsDirichletCorrection k E l O η₀' u₀')
    (huₗ : IsDirichletCorrection k E l O ηₗ uₗ) :
    energyForm k E l O uₗ u₀ = energyForm k E l O uₗ u₀' := by
  let φ : SlabPoint k → ℝ := fun p => η₀ p - η₀' p
  have hφ_cd : ContDiff ℝ (∞ : WithTop ℕ∞) φ := hη₀.1.sub hη₀'.1
  have hφ_cd1 : ContDiff ℝ (1 : WithTop ℕ∞) φ :=
    hφ_cd.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)
  have hφ_cs : HasCompactSupport φ := hη₀.2.1.sub hη₀'.2.1
  have hφ_tsupp : tsupport φ ⊆ tsupport η₀ ∪ tsupport η₀' := tsupport_sub _ _
  have hφ_O : tsupport φ ⊆ O := hφ_tsupp.trans (Set.union_subset hη₀.2.2.1 hη₀'.2.2.1)
  have hφ_0 : ∀ y : Euc k, φ (0, y) = 0 := fun y => by
    simp [φ, hη₀.2.2.2.1 y, hη₀'.2.2.2.1 y]
  have hφ_dist : ∀ p ∈ tsupport φ, |p.1| < l / 3 := fun p hp => by
    rcases hφ_tsupp hp with h1 | h2
    · simpa using hη₀.2.2.2.2.2 p h1
    · simpa using hη₀'.2.2.2.2.2 p h2
  have hK_y_cpt : IsCompact (Prod.snd '' tsupport φ) := hφ_cs.image continuous_snd
  obtain ⟨M₀, hM₀_nn, hM₀⟩ : ∃ M ≥ 0, ∀ p, |φ p| ≤ M := by
    obtain ⟨C, hC⟩ := hφ_cd.continuous.bounded_above_of_compact_support hφ_cs
    exact ⟨max C 0, le_max_right _ _, fun p => (hC p).trans (le_max_left _ _)⟩
  have hpdT_cont : Continuous (pdT φ) := (hφ_cd1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hpdT_cs : HasCompactSupport (pdT φ) :=
    HasCompactSupport.comp_left (hφ_cs.fderiv ℝ) (g := fun L : SlabPoint k →L[ℝ] ℝ => L (1, 0)) rfl
  obtain ⟨M₁, hM₁_nn, hM₁⟩ : ∃ M ≥ 0, ∀ p, |pdT φ p| ≤ M := by
    obtain ⟨C, hC⟩ := hpdT_cont.bounded_above_of_compact_support hpdT_cs
    exact ⟨max C 0, le_max_right _ _, fun p => (hC p).trans (le_max_left _ _)⟩
  obtain ⟨My, hMy_nn, hMy⟩ : ∃ M ≥ 0, ∀ p, ∑ i : Fin k, (pdY i φ p) ^ 2 ≤ M := by
    have hsum_cont : Continuous (fun p => ∑ i : Fin k, (pdY i φ p) ^ 2) :=
      continuous_finset_sum' _ fun i _ =>
        ((hφ_cd1.continuous_fderiv one_ne_zero).clm_apply continuous_const).pow 2
    have hsum_cs : HasCompactSupport (fun p => ∑ i : Fin k, (pdY i φ p) ^ 2) := by
      have h : ∀ s : Finset (Fin k), HasCompactSupport (fun p => ∑ i ∈ s, (pdY i φ p) ^ 2) := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          have h0 : (fun p : SlabPoint k => ∑ i ∈ (∅ : Finset (Fin k)), (pdY i φ p) ^ 2) = 0 := by
            ext p; simp
          rw [h0]; exact HasCompactSupport.zero
        | @insert a s ha ih =>
          have hcs_a : HasCompactSupport (fun p => (pdY a φ p) ^ 2) := by
            have hcs_i : HasCompactSupport (pdY a φ) :=
              HasCompactSupport.comp_left (hφ_cs.fderiv ℝ)
                (g := fun L : SlabPoint k →L[ℝ] ℝ => L (0, EuclideanSpace.single a 1)) rfl
            have hsq : (fun p => (pdY a φ p) ^ 2) = fun p => pdY a φ p * pdY a φ p := by
              ext p; rw [sq]
            rw [hsq]; exact hcs_i.mul_right
          have heq : (fun p => ∑ i ∈ insert a s, (pdY i φ p) ^ 2) =
              (fun p => (pdY a φ p) ^ 2) + (fun p => ∑ i ∈ s, (pdY i φ p) ^ 2) := by
            ext p; simp [Finset.sum_insert ha]
          rw [heq]
          exact hcs_a.add ih
      exact h Finset.univ
    obtain ⟨C, hC⟩ := hsum_cont.bounded_above_of_compact_support hsum_cs
    refine ⟨max C 0, le_max_right _ _, fun p => ?_⟩
    have h1 := hC p
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h1
    exact h1.trans (le_max_left _ _)
  obtain ⟨Mχ, hMχ_nn, hMχ⟩ : ∃ M ≥ 0, ∀ x : ℝ, |deriv Real.smoothTransition x| ≤ M := by
    have hcont : Continuous (deriv Real.smoothTransition) :=
      (contDiff_smoothTransition_infty.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).continuous_deriv le_rfl
    obtain ⟨C, hC⟩ := (isCompact_Icc.image (continuous_abs.comp hcont)).bddAbove
    refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
    by_cases hx0 : x < 0
    · have hev : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds hx0] with y hy
        exact Real.smoothTransition.zero_of_nonpos hy.le
      rw [hev.deriv_eq, deriv_const, abs_zero]; exact le_max_right _ _
    · by_cases hx1 : 1 < x
      · have hev : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
          filter_upwards [Ioi_mem_nhds hx1] with y hy
          exact Real.smoothTransition.one_of_one_le hy.le
        rw [hev.deriv_eq, deriv_const, abs_zero]; exact le_max_right _ _
      · exact (hC ⟨x, ⟨not_lt.mp hx0, not_lt.mp hx1⟩, rfl⟩).trans (le_max_left _ _)
  have hMVT : ∀ t : ℝ, ∀ y : Euc k, |φ (t, y)| ≤ M₁ * |t| := by
    intro t y
    let g1 : ℝ → ℝ := fun s => φ (s, y)
    have hg1_deriv : ∀ s : ℝ, HasDerivAt g1 (pdT φ (s, y)) s := fun s => by
      have hf : HasFDerivAt φ (fderiv ℝ φ (s, y)) (s, y) :=
        (hφ_cd1.differentiable one_ne_zero (s, y)).hasFDerivAt
      have hline : HasDerivAt (fun r : ℝ => (r, y)) (1, (0 : Euc k)) s :=
        (hasDerivAt_id s).prodMk (hasDerivAt_const s y)
      exact hf.comp_hasDerivAt s hline
    have hlip : LipschitzWith ⟨M₁, hM₁_nn⟩ g1 :=
      lipschitzWith_of_nnnorm_deriv_le (fun s => (hg1_deriv s).differentiableAt) fun s => by
        change ‖deriv g1 s‖ ≤ M₁
        rw [Real.norm_eq_abs, (hg1_deriv s).deriv]
        exact hM₁ (s, y)
    have hdist : dist (g1 t) (g1 0) ≤ M₁ * dist t 0 := hlip.dist_le_mul t 0
    simpa [g1, hφ_0 y, Real.dist_eq] using hdist
  obtain ⟨c_coer, hc_pos, hcoer⟩ := SobolevSlab.energyForm_isCoercive (k := k) (O := O) hl hE
  set Ky := Prod.snd '' tsupport φ
  set Cval : ℝ := (6 * Mχ * M₁ + M₁) ^ 2 + My + M₀ ^ 2
  have hKy_meas : MeasurableSet Ky := hK_y_cpt.isClosed.measurableSet
  have hsmall : ∀ ε > 0, ε < l / 6 →
      |energyForm k E l O uₗ (u₀ - u₀')| ≤
        ‖energyForm k E l O uₗ‖ * ((1 + |E|) / c_coer) *
          Real.sqrt (Cval * (5 * ε * (volume Ky).toReal)) := by
    intro ε hε _hεl
    let χ : ℝ → ℝ := fun t => Real.smoothTransition (t / ε - 1)
    let ζ : ℝ → ℝ := fun t => Real.smoothTransition (t / ε + 1)
    let β : ℝ → ℝ := fun t => ζ t * (1 - χ t)
    have hχ_cd : ContDiff ℝ (∞ : WithTop ℕ∞) χ :=
      contDiff_smoothTransition_infty.comp ((contDiff_id.div_const ε).sub contDiff_const)
    have hζ_cd : ContDiff ℝ (∞ : WithTop ℕ∞) ζ :=
      contDiff_smoothTransition_infty.comp ((contDiff_id.div_const ε).add contDiff_const)
    have hβ_cd : ContDiff ℝ (∞ : WithTop ℕ∞) β := hζ_cd.mul (contDiff_const.sub hχ_cd)
    let ψ : SlabTestFn k (slabInterior l O) :=
      { toFun := fun p => χ p.1 * φ p
        contDiff := (hχ_cd.comp contDiff_fst).mul hφ_cd
        hasCompactSupport := hφ_cs.mul_left
        tsupport_subset := by
          intro p hp
          have hp_φ : p ∈ tsupport φ :=
            (tsupport_mul_subset_right (f := fun q : SlabPoint k => χ q.1) (g := φ)) hp
          refine ⟨hφ_O hp_φ, ?_, Set.mem_univ _⟩
          have hlt : |p.1| < l / 3 := hφ_dist p hp_φ
          have hp_lt_l : p.1 < l := by linarith [(abs_lt.mp hlt).2]
          have hp_pos : 0 < p.1 := by
            by_contra hle
            push Not at hle
            have hopen : IsOpen {q : SlabPoint k | q.1 < ε} := isOpen_lt continuous_fst continuous_const
            have hvan : ∀ q ∈ {q : SlabPoint k | q.1 < ε}, χ q.1 * φ q = 0 := fun q hq => by
              have hq1 : q.1 / ε - 1 ≤ 0 := by have := (div_lt_one hε).mpr hq; linarith
              rw [show χ q.1 = 0 from Real.smoothTransition.zero_of_nonpos hq1, zero_mul]
            exact (notMem_tsupport_iff_eventuallyEq.mpr
              (Filter.eventuallyEq_of_mem (hopen.mem_nhds (lt_of_le_of_lt hle hε)) hvan)) hp
          exact ⟨hp_pos, hp_lt_l⟩ }
    have hψ_orth : energyForm k E l O uₗ (toH10 ψ) = 0 := by
      rw [SobolevSlab.energyForm_symm, huₗ ψ]
      suffices h0 : slabForm E ψ.toFun ηₗ = 0 by rw [h0, neg_zero]
      unfold slabForm
      refine integral_eq_zero_of_ae (Eventually.of_forall fun p => ?_)
      by_cases hp : p.1 < l / 2
      · have hη0 : p ∉ tsupport ηₗ := fun h => by linarith [(abs_lt.mp (hηₗ.2.2.2.2.2 p h)).1]
        have hev : ηₗ =ᶠ[𝓝 p] fun _ => (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp hη0
        have hval : ηₗ p = 0 := hev.eq_of_nhds
        have hfder : fderiv ℝ ηₗ p = 0 := by rw [hev.fderiv_eq, fderiv_const_apply]
        simp [gradInner, pdT, pdY, hval, hfder]
      · push Not at hp
        have hψ0 : p ∉ tsupport ψ.toFun := fun h => by
          have hmem_φ : p ∈ tsupport φ :=
            (tsupport_mul_subset_right (f := fun q : SlabPoint k => χ q.1) (g := φ)) h
          linarith [(abs_lt.mp (hφ_dist p hmem_φ)).2]
        have hev : ψ.toFun =ᶠ[𝓝 p] fun _ => (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp hψ0
        have hval : ψ.toFun p = 0 := hev.eq_of_nhds
        have hfder : fderiv ℝ ψ.toFun p = 0 := by rw [hev.fderiv_eq, fderiv_const_apply]
        simp [gradInner, pdT, pdY, hval, hfder]
    let r : SlabPoint k → ℝ := fun p => β p.1 * φ p
    have hr_cd : ContDiff ℝ (∞ : WithTop ℕ∞) r := (hβ_cd.comp contDiff_fst).mul hφ_cd
    have hr_cd1 : ContDiff ℝ (1 : WithTop ℕ∞) r :=
      hr_cd.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)
    have hr_cs : HasCompactSupport r := hφ_cs.mul_left
    have hpair_r : ∀ v : SlabTestFn k (slabInterior l O),
        energyForm k E l O (toH10 v) ((u₀ - u₀') + toH10 ψ) = -slabForm E v.toFun r := by
      intro v
      rw [map_add, map_sub, hu₀ v, hu₀' v, SobolevSlab.energyForm_toH10]
      have hpt : ∀ p : SlabPoint k,
          -(gradInner v.toFun η₀ p - E * (v.toFun p * η₀ p)) -
          -(gradInner v.toFun η₀' p - E * (v.toFun p * η₀' p)) +
          (gradInner v.toFun ψ.toFun p - E * (v.toFun p * ψ.toFun p)) =
          -(gradInner v.toFun r p - E * (v.toFun p * r p)) := by
        intro p
        by_cases hp : p.1 > 0
        · have hopen : IsOpen {q : SlabPoint k | 0 < q.1} := isOpen_lt continuous_const continuous_fst
          have hev_r : r =ᶠ[𝓝 p] fun q => η₀ q - η₀' q - ψ.toFun q := by
            filter_upwards [hopen.mem_nhds hp] with q hq
            have hζ1 : ζ q.1 = 1 := Real.smoothTransition.one_of_one_le (by
              have : 0 < q.1 / ε := div_pos hq hε; linarith)
            simp only [r, β, hζ1, one_mul, ψ, φ]; ring
          have hval : r p = η₀ p - η₀' p - ψ.toFun p := hev_r.eq_of_nhds
          have hfd : fderiv ℝ r p = fderiv ℝ η₀ p - fderiv ℝ η₀' p - fderiv ℝ ψ.toFun p := by
            rw [hev_r.fderiv_eq]
            have h1 := (hη₀.1.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).differentiable one_ne_zero p
            have h2 := (hη₀'.1.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).differentiable one_ne_zero p
            have h3 := (ψ.contDiff.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).differentiable one_ne_zero p
            rw [fderiv_fun_sub (h1.fun_sub h2) h3, fderiv_fun_sub h1 h2]
          have hpdT : pdT r p = pdT η₀ p - pdT η₀' p - pdT ψ.toFun p := by simp [pdT, hfd]
          have hpdY : ∀ i, pdY i r p = pdY i η₀ p - pdY i η₀' p - pdY i ψ.toFun p := fun i => by
            simp [pdY, hfd]
          have hgi : gradInner v.toFun r p =
              gradInner v.toFun η₀ p - gradInner v.toFun η₀' p - gradInner v.toFun ψ.toFun p := by
            simp only [gradInner, hpdT, hpdY, mul_sub, Finset.sum_sub_distrib]; ring
          rw [hgi, hval]; ring
        · have hv0 : p ∉ tsupport v.toFun := fun h => hp (v.tsupport_subset h).2.1.1
          have hev : v.toFun =ᶠ[𝓝 p] fun _ => (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp hv0
          have hval : v.toFun p = 0 := hev.eq_of_nhds
          have hfd : fderiv ℝ v.toFun p = 0 := by rw [hev.fderiv_eq, fderiv_const_apply]
          simp [gradInner, pdT, pdY, hval, hfd]
      have hint : ∀ (u : SlabPoint k → ℝ), ContDiff ℝ (1 : WithTop ℕ∞) u → HasCompactSupport u →
          Integrable (fun p => gradInner v.toFun u p - E * (v.toFun p * u p)) := by
        intro u hu1 _
        have hv1 := v.contDiff.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)
        have h1 : Integrable (fun p => pdT v.toFun p * pdT u p) :=
          (((hv1.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
            ((hu1.continuous_fderiv one_ne_zero).clm_apply continuous_const)).integrable_of_hasCompactSupport
            (HasCompactSupport.comp_left (v.hasCompactSupport.fderiv ℝ)
              (g := fun L : SlabPoint k →L[ℝ] ℝ => L (1, 0)) rfl).mul_right
        have h2 : Integrable (fun p => ∑ i : Fin k, pdY i v.toFun p * pdY i u p) :=
          integrable_finset_sum' _ fun i _ =>
            (((hv1.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
              ((hu1.continuous_fderiv one_ne_zero).clm_apply continuous_const)).integrable_of_hasCompactSupport
              (HasCompactSupport.comp_left (v.hasCompactSupport.fderiv ℝ)
                (g := fun L : SlabPoint k →L[ℝ] ℝ => L (0, EuclideanSpace.single i 1)) rfl).mul_right
        have h3 : Integrable (fun p => v.toFun p * u p) :=
          (v.contDiff.continuous.mul hu1.continuous).integrable_of_hasCompactSupport
            v.hasCompactSupport.mul_right
        exact (h1.add h2).sub (h3.const_mul E)
      have hI1 := hint η₀ (hη₀.1.of_le (by simp)) hη₀.2.1
      have hI2 := hint η₀' (hη₀'.1.of_le (by simp)) hη₀'.2.1
      have hI3 := hint ψ.toFun (ψ.contDiff.of_le (by simp)) ψ.hasCompactSupport
      unfold slabForm
      have hLHS :
          -(∫ p, (gradInner v.toFun η₀ p - E * (v.toFun p * η₀ p))) -
          -(∫ p, (gradInner v.toFun η₀' p - E * (v.toFun p * η₀' p))) +
          (∫ p, (gradInner v.toFun ψ.toFun p - E * (v.toFun p * ψ.toFun p))) =
          ∫ p, (-(gradInner v.toFun η₀ p - E * (v.toFun p * η₀ p)) -
            -(gradInner v.toFun η₀' p - E * (v.toFun p * η₀' p)) +
            (gradInner v.toFun ψ.toFun p - E * (v.toFun p * ψ.toFun p))) := by
        have hI1n : Integrable (fun p => -(gradInner v.toFun η₀ p - E * (v.toFun p * η₀ p))) := hI1.neg
        have hI2n : Integrable (fun p => -(gradInner v.toFun η₀' p - E * (v.toFun p * η₀' p))) := hI2.neg
        have hI12 : Integrable (fun p =>
            -(gradInner v.toFun η₀ p - E * (v.toFun p * η₀ p)) -
            -(gradInner v.toFun η₀' p - E * (v.toFun p * η₀' p))) := hI1n.sub hI2n
        symm
        rw [integral_add hI12 hI3, integral_sub hI1n hI2n, integral_neg, integral_neg]
      rw [hLHS, ← integral_neg]
      exact integral_congr_ae (Eventually.of_forall hpt)
    have hr_int_le : ∫ p : SlabPoint k, (gradInner r r p + r p * r p) ≤
        Cval * (5 * ε * (volume Ky).toReal) := by
      have hβ_bd : ∀ t : ℝ, 0 ≤ β t ∧ β t ≤ 1 := fun t =>
        ⟨mul_nonneg (Real.smoothTransition.nonneg _) (by linarith [Real.smoothTransition.le_one (t / ε - 1)]),
         mul_le_one₀ (Real.smoothTransition.le_one _) (by linarith [Real.smoothTransition.le_one (t / ε - 1)])
           (by linarith [Real.smoothTransition.nonneg (t / ε - 1)])⟩
      have hβ_deriv : ∀ t : ℝ, |deriv β t| ≤ 2 * Mχ / ε := by
        intro t
        have hζd : HasDerivAt ζ (deriv Real.smoothTransition (t / ε + 1) * ε⁻¹) t := by
          have h1 : HasDerivAt (fun s => s / ε + 1) ε⁻¹ t := by
            simpa using ((hasDerivAt_id t).div_const ε).add_const (1 : ℝ)
          have h2 : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (t / ε + 1)) (t / ε + 1) :=
            ((contDiff_smoothTransition_infty.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).differentiable
              one_ne_zero _).hasDerivAt
          exact h2.comp t h1
        have hχd : HasDerivAt χ (deriv Real.smoothTransition (t / ε - 1) * ε⁻¹) t := by
          have h1 : HasDerivAt (fun s => s / ε - 1) ε⁻¹ t := by
            simpa using ((hasDerivAt_id t).div_const ε).sub_const (1 : ℝ)
          have h2 : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (t / ε - 1)) (t / ε - 1) :=
            ((contDiff_smoothTransition_infty.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).differentiable
              one_ne_zero _).hasDerivAt
          exact h2.comp t h1
        have hβd : HasDerivAt β
            ((deriv Real.smoothTransition (t / ε + 1) * ε⁻¹) * (1 - χ t) +
              ζ t * -(deriv Real.smoothTransition (t / ε - 1) * ε⁻¹)) t :=
          hζd.mul (hχd.const_sub 1)
        rw [hβd.deriv]
        have h1 : |1 - χ t| ≤ 1 := by
          rw [abs_of_nonneg (by linarith [Real.smoothTransition.le_one (t / ε - 1)])]
          linarith [Real.smoothTransition.nonneg (t / ε - 1)]
        have h2 : |ζ t| ≤ 1 := by
          rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
          exact Real.smoothTransition.le_one _
        calc |(deriv Real.smoothTransition (t / ε + 1) * ε⁻¹) * (1 - χ t) +
              ζ t * -(deriv Real.smoothTransition (t / ε - 1) * ε⁻¹)|
            ≤ |(deriv Real.smoothTransition (t / ε + 1) * ε⁻¹) * (1 - χ t)| +
              |ζ t * -(deriv Real.smoothTransition (t / ε - 1) * ε⁻¹)| := abs_add_le _ _
          _ = |deriv Real.smoothTransition (t / ε + 1)| * ε⁻¹ * |1 - χ t| +
              |ζ t| * (|deriv Real.smoothTransition (t / ε - 1)| * ε⁻¹) := by
              rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_mul, abs_of_pos (inv_pos.mpr hε)]
          _ ≤ Mχ * ε⁻¹ * 1 + 1 * (Mχ * ε⁻¹) := by
              have hεinv : 0 ≤ ε⁻¹ := inv_nonneg.mpr hε.le
              gcongr
              · exact hMχ _
              · exact hMχ _
          _ = 2 * Mχ / ε := by rw [div_eq_mul_inv]; ring
      have hpt_bd : ∀ p : SlabPoint k,
          gradInner r r p + r p * r p ≤
            (Set.Icc (-2 * ε) (3 * ε) ×ˢ Ky).indicator (fun _ => Cval) p := by
        intro p
        by_cases hmem : p ∈ Set.Icc (-2 * ε) (3 * ε) ×ˢ Ky
        · rw [Set.indicator_of_mem hmem]
          have habs_t : |p.1| ≤ 3 * ε := abs_le.mpr ⟨by linarith [hmem.1.1], hmem.1.2⟩
          have hφ_bd : |φ p| ≤ 3 * M₁ * ε := by
            have := hMVT p.1 p.2
            have h1 : M₁ * |p.1| ≤ M₁ * (3 * ε) := mul_le_mul_of_nonneg_left habs_t hM₁_nn
            linarith
          have hr_fderiv : fderiv ℝ r p =
              β p.1 • fderiv ℝ φ p + φ p • ((deriv β p.1) • ContinuousLinearMap.fst ℝ ℝ (Euc k)) := by
            have hβ_diff : DifferentiableAt ℝ (fun q : SlabPoint k => β q.1) p :=
              (((hβ_cd.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).differentiable one_ne_zero p.1).comp
                p differentiableAt_fst)
            have hφ_diff : DifferentiableAt ℝ φ p := hφ_cd1.differentiable one_ne_zero p
            have hmul : fderiv ℝ r p =
                β p.1 • fderiv ℝ φ p + φ p • fderiv ℝ (fun q : SlabPoint k => β q.1) p := by
              change fderiv ℝ (fun q : SlabPoint k => β q.1 * φ q) p = _
              rw [fderiv_fun_mul hβ_diff hφ_diff, add_comm]
            have hβ_fd : fderiv ℝ (fun q : SlabPoint k => β q.1) p =
                (deriv β p.1) • ContinuousLinearMap.fst ℝ ℝ (Euc k) := by
              have h1 : HasDerivAt β (deriv β p.1) p.1 :=
                ((hβ_cd.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).differentiable one_ne_zero p.1).hasDerivAt
              have h2 : HasFDerivAt (fun q : SlabPoint k => β q.1)
                  ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv β p.1)).comp
                    (ContinuousLinearMap.fst ℝ ℝ (Euc k))) p :=
                h1.hasFDerivAt.comp p (ContinuousLinearMap.fst ℝ ℝ (Euc k)).hasFDerivAt
              rw [h2.fderiv]
              apply ContinuousLinearMap.ext
              rintro ⟨t, y⟩; simp [mul_comm]
            rw [hmul, hβ_fd]
          have hpdT_r : pdT r p = deriv β p.1 * φ p + β p.1 * pdT φ p := by
            simp [pdT, hr_fderiv]; ring
          have hpdY_r : ∀ i : Fin k, pdY i r p = β p.1 * pdY i φ p := fun i => by
            simp [pdY, hr_fderiv]
          have hpdT_bd : |pdT r p| ≤ 6 * Mχ * M₁ + M₁ := by
            rw [hpdT_r]
            calc |deriv β p.1 * φ p + β p.1 * pdT φ p|
                ≤ |deriv β p.1| * |φ p| + |β p.1| * |pdT φ p| := by
                  simpa [abs_mul] using abs_add_le (deriv β p.1 * φ p) (β p.1 * pdT φ p)
              _ ≤ (2 * Mχ / ε) * (3 * M₁ * ε) + 1 * M₁ := by
                  have h1 : |deriv β p.1| * |φ p| ≤ (2 * Mχ / ε) * (3 * M₁ * ε) :=
                    mul_le_mul (hβ_deriv p.1) hφ_bd (abs_nonneg _) (by positivity)
                  have h2 : |β p.1| * |pdT φ p| ≤ 1 * M₁ := by
                    rw [abs_of_nonneg (hβ_bd p.1).1]
                    exact mul_le_mul (hβ_bd p.1).2 (hM₁ p) (abs_nonneg _) zero_le_one
                  linarith
              _ = 6 * Mχ * M₁ + M₁ := by field_simp; ring
          have h1 : pdT r p * pdT r p ≤ (6 * Mχ * M₁ + M₁) ^ 2 := by
            rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hpdT_bd 2
          have h2 : ∑ i : Fin k, pdY i r p * pdY i r p ≤ My := by
            have heq : ∑ i : Fin k, pdY i r p * pdY i r p =
                (β p.1) ^ 2 * ∑ i : Fin k, (pdY i φ p) ^ 2 := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [hpdY_r i]; ring
            rw [heq]
            have hβ2 : (β p.1) ^ 2 ≤ 1 := by nlinarith [(hβ_bd p.1).1, (hβ_bd p.1).2]
            calc (β p.1) ^ 2 * ∑ i : Fin k, (pdY i φ p) ^ 2
                ≤ 1 * My := mul_le_mul hβ2 (hMy p) (Finset.sum_nonneg fun _ _ => sq_nonneg _) zero_le_one
              _ = My := one_mul My
          have h3 : r p * r p ≤ M₀ ^ 2 := by
            have habs : |r p| ≤ M₀ := by
              simp only [r, abs_mul, abs_of_nonneg (hβ_bd p.1).1]
              calc β p.1 * |φ p| ≤ 1 * M₀ := mul_le_mul (hβ_bd p.1).2 (hM₀ p) (abs_nonneg _) zero_le_one
                _ = M₀ := one_mul M₀
            rw [← sq, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
          unfold gradInner Cval; linarith
        · rw [Set.indicator_of_notMem hmem]
          have hev : r =ᶠ[𝓝 p] fun _ => (0 : ℝ) := by
            by_cases ht1 : p.1 < -2 * ε
            · have hopen : IsOpen {q : SlabPoint k | q.1 < -ε} := isOpen_lt continuous_fst continuous_const
              filter_upwards [hopen.mem_nhds (by linarith : p.1 < -ε)] with q hq
              have hq' : q.1 / ε + 1 ≤ 0 := by
                have : q.1 / ε < -1 := (div_lt_iff₀ hε).mpr (by linarith)
                linarith
              simp [r, β, ζ, Real.smoothTransition.zero_of_nonpos hq']
            · by_cases ht2 : 3 * ε < p.1
              · have hopen : IsOpen {q : SlabPoint k | 2 * ε < q.1} := isOpen_lt continuous_const continuous_fst
                filter_upwards [hopen.mem_nhds (by linarith : 2 * ε < p.1)] with q hq
                have hq' : 1 ≤ q.1 / ε - 1 := by
                  have : 2 < q.1 / ε := (lt_div_iff₀ hε).mpr (by linarith)
                  linarith
                simp [r, β, χ, Real.smoothTransition.one_of_one_le hq']
              · have hy : p.2 ∉ Ky := fun hy' => hmem ⟨⟨not_lt.mp ht1, not_lt.mp ht2⟩, hy'⟩
                have hopen : IsOpen {q : SlabPoint k | q.2 ∉ Ky} :=
                  (hK_y_cpt.isClosed.isOpen_compl).preimage continuous_snd
                filter_upwards [hopen.mem_nhds hy] with q hq
                have hq_not : q ∉ tsupport φ := fun h => hq ⟨q, h, rfl⟩
                have hφ0 : φ q = 0 := image_eq_zero_of_notMem_tsupport hq_not
                simp [r, hφ0]
          have hval : r p = 0 := hev.eq_of_nhds
          have hfd : fderiv ℝ r p = 0 := by rw [hev.fderiv_eq, fderiv_const_apply]
          simp [gradInner, pdT, pdY, hval, hfd]
      have hint_r : Integrable (fun p : SlabPoint k => gradInner r r p + r p * r p) := by
        have hpdT : Integrable (fun p => pdT r p * pdT r p) :=
          (((hr_cd1.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
            ((hr_cd1.continuous_fderiv one_ne_zero).clm_apply continuous_const)).integrable_of_hasCompactSupport
            (HasCompactSupport.comp_left (hr_cs.fderiv ℝ)
              (g := fun L : SlabPoint k →L[ℝ] ℝ => L (1, 0)) rfl).mul_right
        have hpdY : Integrable (fun p => ∑ i : Fin k, pdY i r p * pdY i r p) :=
          integrable_finset_sum' _ fun i _ =>
            (((hr_cd1.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
              ((hr_cd1.continuous_fderiv one_ne_zero).clm_apply continuous_const)).integrable_of_hasCompactSupport
              (HasCompactSupport.comp_left (hr_cs.fderiv ℝ)
                (g := fun L : SlabPoint k →L[ℝ] ℝ => L (0, EuclideanSpace.single i 1)) rfl).mul_right
        have hr2 : Integrable (fun p => r p * r p) :=
          (hr_cd.continuous.mul hr_cd.continuous).integrable_of_hasCompactSupport hr_cs.mul_right
        exact (hpdT.add hpdY).add hr2
      have hset_meas : MeasurableSet (Set.Icc (-2 * ε) (3 * ε) ×ˢ Ky) :=
        measurableSet_Icc.prod hKy_meas
      have hset_fin : volume (Set.Icc (-2 * ε) (3 * ε) ×ˢ Ky) < ⊤ := by
        rw [Measure.volume_eq_prod, Measure.prod_prod]
        exact ENNReal.mul_lt_top measure_Icc_lt_top hK_y_cpt.measure_lt_top
      have hint_ind : Integrable ((Set.Icc (-2 * ε) (3 * ε) ×ˢ Ky).indicator (fun _ => Cval)) :=
        (integrableOn_const hset_fin.ne).integrable_indicator hset_meas
      calc ∫ p : SlabPoint k, (gradInner r r p + r p * r p)
          ≤ ∫ p : SlabPoint k, (Set.Icc (-2 * ε) (3 * ε) ×ˢ Ky).indicator (fun _ => Cval) p :=
            integral_mono hint_r hint_ind hpt_bd
        _ = (volume (Set.Icc (-2 * ε) (3 * ε) ×ˢ Ky)).toReal * Cval := by
            rw [integral_indicator_const _ hset_meas, smul_eq_mul, Measure.real]
        _ = Cval * (5 * ε * (volume Ky).toReal) := by
            rw [Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul, Real.volume_Icc,
              ENNReal.toReal_ofReal (by linarith)]
            ring
    set w : H10Space k l O := (u₀ - u₀') + toH10 ψ
    set B := Real.sqrt (Cval * (5 * ε * (volume Ky).toReal))
    have hpair_bound : ∀ x : H10Space k l O, |energyForm k E l O x w| ≤ (1 + |E|) * ‖x‖ * B := by
      intro x
      induction x using UniformSpace.Completion.induction_on with
      | hp =>
        exact isClosed_le
          (continuous_abs.comp ((energyForm k E l O).continuous₂.comp
            (continuous_id.prodMk continuous_const)))
          ((continuous_const.mul continuous_norm).mul continuous_const)
      | ih v =>
        change |energyForm k E l O (toH10 v) w| ≤ (1 + |E|) * ‖(v : H10Space k l O)‖ * B
        rw [hpair_r v, abs_neg, UniformSpace.Completion.norm_coe]
        exact (abs_slabForm_le_general E v hr_cd1 hr_cs).trans (by
          gcongr
          exact Real.sqrt_le_sqrt hr_int_le)
    have hw_norm : ‖w‖ ≤ ((1 + |E|) / c_coer) * B := by
      have h1 : c_coer * ‖w‖ * ‖w‖ ≤ energyForm k E l O w w := hcoer w
      have h2 : energyForm k E l O w w ≤ (1 + |E|) * ‖w‖ * B :=
        (le_abs_self _).trans (hpair_bound w)
      by_cases hw0 : ‖w‖ = 0
      · rw [hw0]; positivity
      · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0)
        have h3 : c_coer * ‖w‖ ≤ (1 + |E|) * B := by nlinarith
        rw [div_mul_eq_mul_div, le_div_iff₀ hc_pos]
        linarith
    have heq_form : energyForm k E l O uₗ (u₀ - u₀') = energyForm k E l O uₗ w := by
      simp only [w, map_add, hψ_orth, add_zero]
    rw [heq_form]
    calc |energyForm k E l O uₗ w|
        ≤ ‖energyForm k E l O uₗ‖ * ‖w‖ := (energyForm k E l O uₗ).le_opNorm w
      _ ≤ ‖energyForm k E l O uₗ‖ * (((1 + |E|) / c_coer) * B) :=
          mul_le_mul_of_nonneg_left hw_norm (norm_nonneg (energyForm k E l O uₗ))
      _ = ‖energyForm k E l O uₗ‖ * ((1 + |E|) / c_coer) * B := by ring
  have hzero : energyForm k E l O uₗ (u₀ - u₀') = 0 := by
    by_contra hne
    set δ := |energyForm k E l O uₗ (u₀ - u₀')|
    have hδ_pos : 0 < δ := abs_pos.mpr hne
    set K := ‖energyForm k E l O uₗ‖ * ((1 + |E|) / c_coer) + 1
    set A := Cval * (5 * (volume Ky).toReal) + 1
    have hK_pos : 0 < K := by positivity
    have hA_pos : 0 < A := by positivity
    set ε := min (l / 12) ((δ / (2 * K)) ^ 2 / A)
    have hε_pos : 0 < ε := lt_min (by linarith) (by positivity)
    have hε_lt : ε < l / 6 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hε_le : ε ≤ (δ / (2 * K)) ^ 2 / A := min_le_right _ _
    have hbound := hsmall ε hε_pos hε_lt
    have hsq : Cval * (5 * ε * (volume Ky).toReal) ≤ (δ / (2 * K)) ^ 2 := by
      have h1 : Cval * (5 * ε * (volume Ky).toReal) ≤ A * ε := by
        have hring : Cval * (5 * ε * (volume Ky).toReal) = (Cval * (5 * (volume Ky).toReal)) * ε := by ring
        rw [hring]; nlinarith
      have h2 : A * ε ≤ (δ / (2 * K)) ^ 2 := by
        have := (le_div_iff₀' hA_pos).mp hε_le
        linarith
      exact h1.trans h2
    have hsqrt : Real.sqrt (Cval * (5 * ε * (volume Ky).toReal)) ≤ δ / (2 * K) := by
      calc Real.sqrt (Cval * (5 * ε * (volume Ky).toReal))
          ≤ Real.sqrt ((δ / (2 * K)) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = δ / (2 * K) := Real.sqrt_sq (by positivity)
    have hfinal : δ ≤ K * (δ / (2 * K)) := by
      have h1 : ‖energyForm k E l O uₗ‖ * ((1 + |E|) / c_coer) ≤ K := by dsimp [K]; linarith
      calc δ ≤ ‖energyForm k E l O uₗ‖ * ((1 + |E|) / c_coer) *
              Real.sqrt (Cval * (5 * ε * (volume Ky).toReal)) := hbound
        _ ≤ K * (δ / (2 * K)) := mul_le_mul h1 hsqrt (Real.sqrt_nonneg _) hK_pos.le
    have hhalf : K * (δ / (2 * K)) = δ / 2 := by field_simp
    linarith
  rw [map_sub, sub_eq_zero] at hzero
  exact hzero

/-- Lifting independence at `t = l` (by reflection + `lifting_independent_left`). -/
theorem lifting_independent_right {k : ℕ} {E l : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) {O : Set (SlabPoint k)}
    {f : TestFnPlane k (sectionAt O 0)} {g : TestFnPlane k (sectionAt O l)}
    {η₀ ηₗ ηₗ' : SlabPoint k → ℝ} {u₀ uₗ uₗ' : H10Space k l O}
    (hη₀ : IsEndLifting k l O 0 f.toFun η₀)
    (hηₗ : IsEndLifting k l O l g.toFun ηₗ)
    (hηₗ' : IsEndLifting k l O l g.toFun ηₗ')
    (hu₀ : IsDirichletCorrection k E l O η₀ u₀)
    (huₗ : IsDirichletCorrection k E l O ηₗ uₗ)
    (huₗ' : IsDirichletCorrection k E l O ηₗ' uₗ') :
    energyForm k E l O uₗ u₀ = energyForm k E l O uₗ' u₀ := by
  let f' : TestFnPlane k (sectionAt (reflectSlab l O) l) :=
    ⟨f.toFun, f.contDiff, f.hasCompactSupport, fun y hy => by
      simpa [sectionAt, reflectSlab] using f.tsupport_subset hy⟩
  let g' : TestFnPlane k (sectionAt (reflectSlab l O) 0) :=
    ⟨g.toFun, g.contDiff, g.hasCompactSupport, fun y hy => by
      simpa [sectionAt, reflectSlab] using g.tsupport_subset hy⟩
  have h1 := LiftingAndSymmetry.energyForm_reflectH10 (E := E) (l := l) (O := O) uₗ u₀
  have h2 := LiftingAndSymmetry.energyForm_reflectH10 (E := E) (l := l) (O := O) uₗ' u₀
  rw [← h1, ← h2, SobolevSlab.energyForm_symm (u := LiftingAndSymmetry.reflectH10CLM l O uₗ),
    SobolevSlab.energyForm_symm (u := LiftingAndSymmetry.reflectH10CLM l O uₗ')]
  exact lifting_independent_left hl hE
    (f := g') (g := f')
    (LiftingAndSymmetry.isEndLifting_reflect_top hηₗ)
    (LiftingAndSymmetry.isEndLifting_reflect_top hηₗ')
    (LiftingAndSymmetry.isEndLifting_reflect_zero hη₀)
    (LiftingAndSymmetry.isDirichletCorrection_reflect hηₗ.1 huₗ)
    (LiftingAndSymmetry.isDirichletCorrection_reflect hηₗ'.1 huₗ')
    (LiftingAndSymmetry.isDirichletCorrection_reflect hη₀.1 hu₀)

/-- Canonical weak transmission pairing `B_O(g, f) = energyForm uₗ u₀` on smooth compact end data. -/
def endPairing {k : ℕ} {E l : ℝ} (hl : 0 < l) (hE : E < Real.pi ^ 2 / l ^ 2)
    {O : Set (SlabPoint k)} (hO : IsOpen O)
    (f : TestFnPlane k (sectionAt O 0)) (g : TestFnPlane k (sectionAt O l)) : ℝ :=
  let η₀ := Classical.choose (SobolevTrace.exists_endLifting hl (Or.inl rfl) hO f)
  let hη₀ := Classical.choose_spec (SobolevTrace.exists_endLifting hl (Or.inl rfl) hO f)
  let ηₗ := Classical.choose (SobolevTrace.exists_endLifting hl (Or.inr rfl) hO g)
  let hηₗ := Classical.choose_spec (SobolevTrace.exists_endLifting hl (Or.inr rfl) hO g)
  let u₀ := SobolevTrace.dirichletCorrOf hl hE ⟨η₀, hη₀.1, hη₀.2.1, hη₀.2.2.1⟩
  let uₗ := SobolevTrace.dirichletCorrOf hl hE ⟨ηₗ, hηₗ.1, hηₗ.2.1, hηₗ.2.2.1⟩
  energyForm k E l O uₗ u₀

/-- `endPairing` agrees with `energyForm uₗ u₀` for ANY end liftings and Dirichlet corrections. -/
theorem endPairing_eq {k : ℕ} {E l : ℝ} (hl : 0 < l) (hE : E < Real.pi ^ 2 / l ^ 2)
    {O : Set (SlabPoint k)} (hO : IsOpen O)
    (f : TestFnPlane k (sectionAt O 0)) (g : TestFnPlane k (sectionAt O l))
    {η₀ ηₗ : SlabPoint k → ℝ} {u₀ uₗ : H10Space k l O}
    (hη₀ : IsEndLifting k l O 0 f.toFun η₀)
    (hηₗ : IsEndLifting k l O l g.toFun ηₗ)
    (hu₀ : IsDirichletCorrection k E l O η₀ u₀)
    (huₗ : IsDirichletCorrection k E l O ηₗ uₗ) :
    endPairing hl hE hO f g = energyForm k E l O uₗ u₀ := by
  unfold endPairing
  set η₀' := Classical.choose (SobolevTrace.exists_endLifting hl (Or.inl rfl) hO f)
  set hη₀' := Classical.choose_spec (SobolevTrace.exists_endLifting hl (Or.inl rfl) hO f)
  set ηₗ' := Classical.choose (SobolevTrace.exists_endLifting hl (Or.inr rfl) hO g)
  set hηₗ' := Classical.choose_spec (SobolevTrace.exists_endLifting hl (Or.inr rfl) hO g)
  set u₀' := SobolevTrace.dirichletCorrOf hl hE ⟨η₀', hη₀'.1, hη₀'.2.1, hη₀'.2.2.1⟩
  set uₗ' := SobolevTrace.dirichletCorrOf hl hE ⟨ηₗ', hηₗ'.1, hηₗ'.2.1, hηₗ'.2.2.1⟩
  have hu₀' : IsDirichletCorrection k E l O η₀' u₀' :=
    SobolevTrace.dirichletCorrOf_spec hl hE ⟨η₀', hη₀'.1, hη₀'.2.1, hη₀'.2.2.1⟩
  have huₗ' : IsDirichletCorrection k E l O ηₗ' uₗ' :=
    SobolevTrace.dirichletCorrOf_spec hl hE ⟨ηₗ', hηₗ'.1, hηₗ'.2.1, hηₗ'.2.2.1⟩
  exact (lifting_independent_left hl hE hη₀' hη₀ hηₗ' hu₀' hu₀ huₗ').trans
    (lifting_independent_right hl hE hη₀ hηₗ' hηₗ hu₀ huₗ' huₗ)

end SlabTransmission.EndComparison
end
