-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SlabTransmission.Proofs.BoxEigenbasis
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.Algebra.InfiniteSum.Ring

@[expose] public section

open MeasureTheory Set Filter Topology Real Classical
open scoped ENNReal ContDiff RealInnerProductSpace

noncomputable section

namespace SlabTransmission.BoxFreeLimit

open SlabTransmission.FreeSlab SlabTransmission.BoxEigenbasis

/-! ## 0. Elementary helper lemmas -/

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

private lemma finset_prod_le_one_nn {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  calc ∏ i ∈ s, f i ≤ ∏ _i ∈ s, (1 : ℝ) := finset_prod_le_prod_nn s f (fun _ => 1) hf0 hf1
    _ = 1 := by simp

private lemma continuous_prod_finset {ι X : Type*} [TopologicalSpace X]
    (s : Finset ι) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∏ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    convert h1.mul h2 using 1
    ext x; simp [Finset.prod_insert ha]

private lemma integrable_finset_sum_euc {ι : Type*} {k : ℕ} (s : Finset ι)
    (F : ι → Euc k → ℝ) (hF : ∀ i ∈ s, Integrable (F i)) :
    Integrable (fun ξ : Euc k => ∑ i ∈ s, F i ξ) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := hF a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hF i (Finset.mem_insert_of_mem hi))
    exact (h1.add h2).congr (.of_forall fun ξ => by simp [Finset.sum_insert ha])

private lemma integral_finset_sum_euc {ι : Type*} {k : ℕ} (s : Finset ι)
    (F : ι → Euc k → ℝ) (hF : ∀ i ∈ s, Integrable (F i)) :
    ∫ ξ : Euc k, ∑ i ∈ s, F i ξ = ∑ i ∈ s, ∫ ξ : Euc k, F i ξ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := hF a (Finset.mem_insert_self a s)
    have h2 := integrable_finset_sum_euc s F (fun i hi => hF i (Finset.mem_insert_of_mem hi))
    have hrew : (fun ξ : Euc k => ∑ i ∈ insert a s, F i ξ) =
        fun ξ => F a ξ + ∑ i ∈ s, F i ξ := by
      ext ξ; simp [Finset.sum_insert ha]
    rw [hrew, integral_add h1 h2, ih (fun i hi => hF i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha]

private lemma tsum_comp_le_tsum_of_inj' {α β : Type*} {f : β → ℝ} {g : α → β}
    (hf : Summable f) (hnn : ∀ b, 0 ≤ f b) (hg : Function.Injective g) :
    ∑' a, f (g a) ≤ ∑' b, f b := by
  have hcomp : Summable (fun a => f (g a)) := hf.comp_injective hg
  refine le_of_tendsto hcomp.hasSum (Eventually.of_forall fun s => ?_)
  rw [← Finset.sum_image (f := f) (fun x _ y _ h => hg h)]
  exact hf.sum_le_tsum (s.image g) fun b _ => hnn b

private lemma tendsto_finset_sum' {ι α : Type*} {l : Filter α} (s : Finset ι)
    (f : ι → α → ℝ) (a : ι → ℝ) (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    simpa [Finset.sum_insert hi] using h1.add h2

private def finSuccEquiv (α : Type*) (k : ℕ) : (α × (Fin k → α)) ≃ (Fin (k + 1) → α) where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, fun i => f i.succ)
  left_inv := fun ⟨a, g⟩ => by
    ext
    · simp
    · simp
  right_inv := fun f => by
    ext i
    refine Fin.cases ?_ ?_ i <;> simp

/-! ## 1. Integrability of `gFunc E l ‖ξ‖` and bounds on `freeKernel` -/

private lemma integrable_exp_neg_abs {α : ℝ} (hα : 0 < α) :
    Integrable (fun t : ℝ => Real.exp (-α * |t|)) := by
  have h1 : IntegrableOn (fun t : ℝ => Real.exp (-α * |t|)) (Set.Ioi (0 : ℝ)) := by
    refine (integrableOn_exp_mul_Ioi (by linarith : -α < 0) 0).congr_fun ?_ measurableSet_Ioi
    intro t ht
    dsimp only
    rw [abs_of_pos ht]
  have h2 : IntegrableOn (fun t : ℝ => Real.exp (-α * |t|)) (Set.Iic (0 : ℝ)) := by
    refine (integrableOn_exp_mul_Iic hα 0).congr_fun ?_ measurableSet_Iic
    intro t ht
    dsimp only
    rw [abs_of_nonpos ht]
    ring_nf
  have hunion : IntegrableOn (fun t : ℝ => Real.exp (-α * |t|)) (Set.Iic (0 : ℝ) ∪ Set.Ioi (0 : ℝ)) :=
    h2.union h1
  rwa [Set.Iic_union_Ioi, integrableOn_univ] at hunion

private lemma integrable_exp_neg_norm {k : ℕ} {c : ℝ} (hc : 0 < c) :
    Integrable (fun ξ : Euc k => Real.exp (-c * ‖ξ‖)) := by
  set α : ℝ := c / ((k : ℝ) + 1)
  have hα : 0 < α := by positivity
  have h1d : Integrable (fun t : ℝ => Real.exp (-α * |t|)) := integrable_exp_neg_abs hα
  have hprod_pi : Integrable (fun x : Fin k → ℝ => ∏ i : Fin k, Real.exp (-α * |x i|)) := by
    exact Integrable.fintype_prod (f := fun (_ : Fin k) (t : ℝ) => Real.exp (-α * |t|)) fun _ => h1d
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
  have hα_mul : ∑ i : Fin k, -α * |ξ i| = -α * ∑ i : Fin k, |ξ i| := by
    rw [Finset.mul_sum]
  rw [hα_mul]
  have hmul : α * (((k : ℝ) + 1) * ‖ξ‖) = c * ‖ξ‖ := by
    dsimp only [α]
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hk1]
  have hle : α * ∑ i : Fin k, |ξ i| ≤ c * ‖ξ‖ := by
    rw [← hmul]
    exact mul_le_mul_of_nonneg_left hsum_le hα.le
  linarith

/-- For `l > 0` and `E < π² / l²`, `ξ ↦ gFunc E l ‖ξ‖` is integrable on `Euc k`. -/
theorem freeKernel_integrable_gFunc {k : ℕ} {E l : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) :
    Integrable (fun ξ : Euc k => gFunc E l ‖ξ‖) := by
  obtain ⟨C, hC_pos, hC⟩ := FreeSlab.gFunc_exp_decay hl hE
  have hcont : Continuous (fun ξ : Euc k => gFunc E l ‖ξ‖) :=
    (FreeSlab.continuousOn_gFunc hl hE).comp_continuous continuous_norm fun ξ => norm_nonneg ξ
  refine Integrable.mono' ((integrable_exp_neg_norm (k := k) (by positivity : 0 < l / 2)).const_mul C)
    hcont.aestronglyMeasurable ?_
  refine Eventually.of_forall fun ξ => ?_
  rw [Real.norm_eq_abs, abs_of_pos (FreeSlab.gFunc_pos hl hE (norm_nonneg ξ))]
  have hbound := hC ‖ξ‖ (norm_nonneg ξ)
  simpa [neg_mul] using hbound

/-- For every `y : Euc k`, `ξ ↦ cos ⟪y, ξ⟫ * gFunc E l ‖ξ‖` is integrable on `Euc k`. -/
theorem freeKernel_integrable_cos_gFunc {k : ℕ} {E l : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) (y : Euc k) :
    Integrable (fun ξ : Euc k => Real.cos ⟪y, ξ⟫ * gFunc E l ‖ξ‖) := by
  have hcont : Continuous (fun ξ : Euc k => Real.cos ⟪y, ξ⟫ * gFunc E l ‖ξ‖) :=
    (Real.continuous_cos.comp (continuous_const.inner continuous_id)).mul
      ((FreeSlab.continuousOn_gFunc hl hE).comp_continuous continuous_norm fun ξ => norm_nonneg ξ)
  refine Integrable.mono' (freeKernel_integrable_gFunc hl hE) hcont.aestronglyMeasurable ?_
  refine Eventually.of_forall fun ξ => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (FreeSlab.gFunc_pos hl hE (norm_nonneg ξ))]
  exact mul_le_of_le_one_left (FreeSlab.gFunc_pos hl hE (norm_nonneg ξ)).le (Real.abs_cos_le_one _)

/-- At the origin `y = 0`, the free-slab transmission kernel is strictly positive. -/
theorem freeKernel_zero_pos {k : ℕ} {E l : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) :
    0 < freeKernel k E l 0 := by
  unfold freeKernel
  have hpref : 0 < (2 * Real.pi) ^ (-(k : ℝ)) := Real.rpow_pos_of_pos (by positivity) _
  refine mul_pos hpref ?_
  have hrew : (fun ξ : Euc k => Real.cos ⟪(0 : Euc k), ξ⟫ * gFunc E l ‖ξ‖) =
      fun ξ : Euc k => gFunc E l ‖ξ‖ := by
    ext ξ; simp
  rw [hrew]
  have hcont : Continuous (fun ξ : Euc k => gFunc E l ‖ξ‖) :=
    (FreeSlab.continuousOn_gFunc hl hE).comp_continuous continuous_norm fun ξ => norm_nonneg ξ
  exact integral_pos_of_integrable_nonneg_ne_zero hcont (freeKernel_integrable_gFunc hl hE)
    (fun ξ => (FreeSlab.gFunc_pos hl hE (norm_nonneg ξ)).le)
    (ne_of_gt (FreeSlab.gFunc_pos hl hE (norm_nonneg (0 : Euc k))))

/-- Global supremum bound: `|freeKernel k E l y| ≤ freeKernel k E l 0` for all `y : Euc k`. -/
theorem freeKernel_le_zero {k : ℕ} {E l : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) (y : Euc k) :
    |freeKernel k E l y| ≤ freeKernel k E l 0 := by
  unfold freeKernel
  have hpref : 0 < (2 * Real.pi) ^ (-(k : ℝ)) := Real.rpow_pos_of_pos (by positivity) _
  rw [abs_mul, abs_of_pos hpref]
  refine mul_le_mul_of_nonneg_left ?_ hpref.le
  have hrew : (fun ξ : Euc k => Real.cos ⟪(0 : Euc k), ξ⟫ * gFunc E l ‖ξ‖) =
      fun ξ : Euc k => gFunc E l ‖ξ‖ := by
    ext ξ; simp
  rw [hrew]
  calc |∫ ξ : Euc k, Real.cos ⟪y, ξ⟫ * gFunc E l ‖ξ‖|
      = ‖∫ ξ : Euc k, Real.cos ⟪y, ξ⟫ * gFunc E l ‖ξ‖‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ ξ : Euc k, ‖Real.cos ⟪y, ξ⟫ * gFunc E l ‖ξ‖‖ :=
        MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ ξ : Euc k, gFunc E l ‖ξ‖ := by
        refine integral_mono (freeKernel_integrable_cos_gFunc hl hE y).norm
          (freeKernel_integrable_gFunc hl hE) fun ξ => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (FreeSlab.gFunc_pos hl hE (norm_nonneg ξ))]
        exact mul_le_of_le_one_left (FreeSlab.gFunc_pos hl hE (norm_nonneg ξ)).le
          (Real.abs_cos_le_one _)

/-! ## 2. Multi-index product sums and uniform grid decay bounds -/

private lemma summable_pi_prod {k : ℕ} {f : Fin k → ℕ → ℝ}
    (hnn : ∀ i n, 0 ≤ f i n) (hsum : ∀ i, Summable (f i)) :
    Summable (fun j : Fin k → ℕ => ∏ i : Fin k, f i (j i)) ∧
      ∑' j : Fin k → ℕ, ∏ i : Fin k, f i (j i) = ∏ i : Fin k, ∑' n : ℕ, f i n := by
  induction k with
  | zero =>
    refine ⟨Summable.of_finite, ?_⟩
    rw [tsum_fintype]
    simp
  | succ k ih =>
    let f' : Fin k → ℕ → ℝ := fun i n => f i.succ n
    obtain ⟨hsum', htsum'⟩ := ih (f := f') (fun i n => hnn i.succ n) (fun i => hsum i.succ)
    let e : (ℕ × (Fin k → ℕ)) ≃ (Fin (k + 1) → ℕ) := finSuccEquiv ℕ k
    have hcomp : ∀ p : ℕ × (Fin k → ℕ),
        (∏ i : Fin (k + 1), f i (e p i)) = f 0 p.1 * ∏ i : Fin k, f' i (p.2 i) := fun p => by
      rw [Fin.prod_univ_succ]
      simp [e, finSuccEquiv, f']
    have hmul_sum : Summable (fun p : ℕ × (Fin k → ℕ) => f 0 p.1 * ∏ i : Fin k, f' i (p.2 i)) :=
      Summable.mul_of_nonneg (hsum 0) hsum' (fun n => hnn 0 n)
        (fun j => Finset.prod_nonneg fun i _ => hnn i.succ (j i))
    have hsum_e : Summable (fun j : Fin (k + 1) → ℕ => ∏ i : Fin (k + 1), f i (j i)) := by
      rw [← e.summable_iff]
      refine hmul_sum.congr fun p => (hcomp p).symm
    refine ⟨hsum_e, ?_⟩
    rw [← e.tsum_eq]
    simp_rw [hcomp]
    rw [← tsum_mul_tsum_of_summable_norm ((hsum 0).norm) (hsum'.norm), htsum', Fin.prod_univ_succ]

private lemma geom_grid_1d_bound {α R : ℝ} (hα : 0 < α) (hR : 0 < R) :
    Summable (fun n : ℕ => (1 / R) * Real.exp (-(α / R) * ((n + 1 : ℕ) : ℝ))) ∧
      ∑' n : ℕ, (1 / R) * Real.exp (-(α / R) * ((n + 1 : ℕ) : ℝ)) ≤ 1 / α := by
  set q : ℝ := Real.exp (-(α / R))
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_lt1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (div_pos hα hR))
  have hrew : (fun n : ℕ => (1 / R) * Real.exp (-(α / R) * ((n + 1 : ℕ) : ℝ))) =
      fun n : ℕ => ((1 / R) * q) * q ^ n := by
    ext n
    rw [mul_assoc, ← Real.exp_natCast_mul, ← Real.exp_add]
    congr 2
    push_cast
    ring
  rw [hrew]
  have hgeom : Summable (fun n : ℕ => q ^ n) :=
    summable_geometric_of_lt_one hq_pos.le hq_lt1
  refine ⟨hgeom.mul_left _, ?_⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one hq_pos.le hq_lt1]
  have hq_inv : q⁻¹ = Real.exp (α / R) := (Real.exp_neg (α / R)) ▸ inv_inv _ |>.symm |> fun _ => by
    dsimp only [q]
    rw [Real.exp_neg, inv_inv]
  have h1mq_pos : 0 < 1 - q := by linarith
  have hexp_sub : α / R ≤ Real.exp (α / R) - 1 := by
    linarith [Real.add_one_le_exp (α / R)]
  have hmul_eq : q * (Real.exp (α / R) - 1) = 1 - q := by
    dsimp only [q]
    rw [mul_sub, mul_one, ← Real.exp_add]
    simp
  have hquot : q * (1 - q)⁻¹ = (Real.exp (α / R) - 1)⁻¹ := by
    have hexp_pos : 0 < Real.exp (α / R) - 1 := by linarith [div_pos hα hR]
    field_simp [h1mq_pos.ne', hexp_pos.ne']
    linarith
  rw [mul_assoc, hquot]
  have hinv_le : (Real.exp (α / R) - 1)⁻¹ ≤ (α / R)⁻¹ :=
    inv_anti₀ (div_pos hα hR) hexp_sub
  calc (1 / R) * (Real.exp (α / R) - 1)⁻¹
      ≤ (1 / R) * (α / R)⁻¹ := mul_le_mul_of_nonneg_left hinv_le (by positivity)
    _ = 1 / α := by field_simp [hR.ne', hα.ne']

/-- Frequency grid point `ξ(R, j) ∈ ℝ^k` with `i`-th coordinate `(π / (2 R)) * (j i + 1)`. -/
def gridPt {k : ℕ} (R : ℝ) (j : Fin k → ℕ) : Euc k :=
  WithLp.toLp 2 fun i : Fin k => (Real.pi / (2 * R)) * ((j i + 1 : ℕ) : ℝ)

lemma gridPt_apply {k : ℕ} (R : ℝ) (j : Fin k → ℕ) (i : Fin k) :
    gridPt R j i = (Real.pi / (2 * R)) * ((j i + 1 : ℕ) : ℝ) := rfl

lemma norm_gridPt {k : ℕ} {R : ℝ} (_hR : 0 < R) (j : Fin k → ℕ) :
    ‖gridPt R j‖ = boxFreq (fun _ => -R) (fun _ => R) j := by
  rw [EuclideanSpace.norm_eq]
  unfold boxFreq
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [gridPt_apply, Real.norm_eq_abs, sq_abs]
  have hsub : R - -R = 2 * R := by ring
  rw [hsub]
  congr 1
  ring

private lemma grid_exp_summable_bound {k : ℕ} {c : ℝ} (hc : 0 < c) :
    ∃ B > 0, ∀ {R : ℝ}, 0 < R →
      Summable (fun j : Fin k → ℕ => (1 / R) ^ k * Real.exp (-c * ‖gridPt R j‖)) ∧
        ∑' j : Fin k → ℕ, (1 / R) ^ k * Real.exp (-c * ‖gridPt R j‖) ≤ B := by
  set α : ℝ := c * Real.pi / (2 * ((k : ℝ) + 1))
  have hα : 0 < α := by positivity
  refine ⟨(1 / α) ^ k, by positivity, fun {R} hR => ?_⟩
  let f : Fin k → ℕ → ℝ := fun _ n => (1 / R) * Real.exp (-(α / R) * ((n + 1 : ℕ) : ℝ))
  have hf_nn : ∀ i n, 0 ≤ f i n := fun _ _ => by positivity
  have hf_1d : ∀ i : Fin k, Summable (f i) ∧ ∑' n : ℕ, f i n ≤ 1 / α :=
    fun _ => geom_grid_1d_bound hα hR
  obtain ⟨hprod_sum, hprod_eq⟩ := summable_pi_prod hf_nn fun i => (hf_1d i).1
  have hle_pt : ∀ j : Fin k → ℕ,
      (1 / R) ^ k * Real.exp (-c * ‖gridPt R j‖) ≤ ∏ i : Fin k, f i (j i) := by
    intro j
    have hprod_rew : ∏ i : Fin k, f i (j i) =
        (1 / R) ^ k * Real.exp (-(α / R) * ∑ i : Fin k, ((j i + 1 : ℕ) : ℝ)) := by
      dsimp only [f]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Real.exp_sum, ← Finset.mul_sum]
    rw [hprod_rew]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hcoord : ∀ i : Fin k, (Real.pi / (2 * R)) * ((j i + 1 : ℕ) : ℝ) ≤ ‖gridPt R j‖ := fun i => by
      have h1 := PiLp.norm_apply_le (gridPt R j) i
      rw [gridPt_apply, Real.norm_eq_abs, abs_of_pos (by positivity)] at h1
      exact h1
    have hsum_le : (Real.pi / (2 * R)) * ∑ i : Fin k, ((j i + 1 : ℕ) : ℝ) ≤
        ((k : ℝ) + 1) * ‖gridPt R j‖ := by
      rw [Finset.mul_sum]
      calc ∑ i : Fin k, (Real.pi / (2 * R)) * ((j i + 1 : ℕ) : ℝ)
          ≤ ∑ _i : Fin k, ‖gridPt R j‖ := Finset.sum_le_sum fun i _ => hcoord i
        _ = (k : ℝ) * ‖gridPt R j‖ := by simp
        _ ≤ ((k : ℝ) + 1) * ‖gridPt R j‖ := by nlinarith [norm_nonneg (gridPt R j)]
    have hα_eq : α / R = (c / ((k : ℝ) + 1)) * (Real.pi / (2 * R)) := by
      dsimp only [α]
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hk1, hR.ne']
    have hmul := mul_le_mul_of_nonneg_left hsum_le (show 0 ≤ c / ((k : ℝ) + 1) by positivity)
    have hsimp : c / ((k : ℝ) + 1) * (((k : ℝ) + 1) * ‖gridPt R j‖) = c * ‖gridPt R j‖ := by
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hk1]
    have hrew_lhs : (α / R) * ∑ i : Fin k, ((j i + 1 : ℕ) : ℝ) =
        c / ((k : ℝ) + 1) * ((Real.pi / (2 * R)) * ∑ i : Fin k, ((j i + 1 : ℕ) : ℝ)) := by
      rw [hα_eq]; ring
    linarith
  have hsum : Summable (fun j : Fin k → ℕ => (1 / R) ^ k * Real.exp (-c * ‖gridPt R j‖)) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hle_pt hprod_sum
  refine ⟨hsum, ?_⟩
  calc ∑' j : Fin k → ℕ, (1 / R) ^ k * Real.exp (-c * ‖gridPt R j‖)
      ≤ ∑' j : Fin k → ℕ, ∏ i : Fin k, f i (j i) :=
        Summable.tsum_le_tsum hle_pt hsum hprod_sum
    _ = ∏ i : Fin k, ∑' n : ℕ, f i n := hprod_eq
    _ ≤ ∏ _i : Fin k, (1 / α) :=
        finset_prod_le_prod_nn Finset.univ _ _
          (fun i _ => tsum_nonneg fun n => hf_nn i n) fun i _ => (hf_1d i).2
    _ = (1 / α) ^ k := by simp

private lemma grid_gFunc_summable_tail {k : ℕ} {E l : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) :
    ∃ B > 0, ∀ (M : ℝ), 0 ≤ M → ∀ {R : ℝ}, 0 < R →
      Summable (fun j : Fin k → ℕ => (1 / R) ^ k * gFunc E l ‖gridPt R j‖) ∧
        ∑' j : Fin k → ℕ,
          (if M < ‖gridPt R j‖ then (1 / R) ^ k * gFunc E l ‖gridPt R j‖ else 0) ≤
            B * Real.exp (-(l / 4) * M) := by
  obtain ⟨C, hC_pos, hC⟩ := FreeSlab.gFunc_exp_decay hl hE
  obtain ⟨B₀, hB₀_pos, hB₀⟩ := grid_exp_summable_bound (k := k) (by positivity : 0 < l / 4)
  refine ⟨C * B₀, mul_pos hC_pos hB₀_pos, fun M _hM {R} hR => ?_⟩
  obtain ⟨hsum_exp, hle_exp⟩ := hB₀ hR
  have hdom_all : ∀ j : Fin k → ℕ,
      (1 / R) ^ k * gFunc E l ‖gridPt R j‖ ≤
        C * ((1 / R) ^ k * Real.exp (-(l / 4) * ‖gridPt R j‖)) := fun j => by
    have h1 := hC ‖gridPt R j‖ (norm_nonneg _)
    have h2 : Real.exp (-(l / 2) * ‖gridPt R j‖) ≤ Real.exp (-(l / 4) * ‖gridPt R j‖) :=
      Real.exp_le_exp.mpr (by nlinarith [norm_nonneg (gridPt R j)])
    calc (1 / R) ^ k * gFunc E l ‖gridPt R j‖
        ≤ (1 / R) ^ k * (C * Real.exp (-(l / 2) * ‖gridPt R j‖)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ (1 / R) ^ k * (C * Real.exp (-(l / 4) * ‖gridPt R j‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hC_pos.le) (by positivity)
      _ = C * ((1 / R) ^ k * Real.exp (-(l / 4) * ‖gridPt R j‖)) := by ring
  have hsum_all : Summable (fun j : Fin k → ℕ => (1 / R) ^ k * gFunc E l ‖gridPt R j‖) :=
    Summable.of_nonneg_of_le
      (fun j => mul_nonneg (by positivity) (FreeSlab.gFunc_pos hl hE (norm_nonneg _)).le)
      hdom_all (hsum_exp.mul_left C)
  refine ⟨hsum_all, ?_⟩
  have hdom_tail : ∀ j : Fin k → ℕ,
      (if M < ‖gridPt R j‖ then (1 / R) ^ k * gFunc E l ‖gridPt R j‖ else 0) ≤
        (C * Real.exp (-(l / 4) * M)) * ((1 / R) ^ k * Real.exp (-(l / 4) * ‖gridPt R j‖)) := by
    intro j
    split_ifs with hgt
    · have h1 := hC ‖gridPt R j‖ (norm_nonneg _)
      have hsplit : Real.exp (-(l / 2) * ‖gridPt R j‖) =
          Real.exp (-(l / 4) * ‖gridPt R j‖) * Real.exp (-(l / 4) * ‖gridPt R j‖) := by
        rw [← Real.exp_add]; congr 1; ring
      have hMle : Real.exp (-(l / 4) * ‖gridPt R j‖) ≤ Real.exp (-(l / 4) * M) :=
        Real.exp_le_exp.mpr (by nlinarith)
      calc (1 / R) ^ k * gFunc E l ‖gridPt R j‖
          ≤ (1 / R) ^ k * (C * Real.exp (-(l / 2) * ‖gridPt R j‖)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (1 / R) ^ k * (C * (Real.exp (-(l / 4) * ‖gridPt R j‖) *
              Real.exp (-(l / 4) * ‖gridPt R j‖))) := by rw [hsplit]
        _ ≤ (1 / R) ^ k * (C * (Real.exp (-(l / 4) * M) * Real.exp (-(l / 4) * ‖gridPt R j‖))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hMle (Real.exp_pos _).le) hC_pos.le)
              (by positivity)
        _ = (C * Real.exp (-(l / 4) * M)) * ((1 / R) ^ k * Real.exp (-(l / 4) * ‖gridPt R j‖)) := by
            ring
    · positivity
  have hsum_tail : Summable (fun j : Fin k → ℕ =>
      if M < ‖gridPt R j‖ then (1 / R) ^ k * gFunc E l ‖gridPt R j‖ else 0) :=
    Summable.of_nonneg_of_le (fun j => by
      split_ifs
      · exact mul_nonneg (by positivity) (FreeSlab.gFunc_pos hl hE (norm_nonneg _)).le
      · exact le_rfl) hdom_tail (hsum_exp.mul_left _)
  calc ∑' j : Fin k → ℕ, (if M < ‖gridPt R j‖ then (1 / R) ^ k * gFunc E l ‖gridPt R j‖ else 0)
      ≤ ∑' j : Fin k → ℕ, (C * Real.exp (-(l / 4) * M)) *
          ((1 / R) ^ k * Real.exp (-(l / 4) * ‖gridPt R j‖)) :=
        Summable.tsum_le_tsum hdom_tail hsum_tail (hsum_exp.mul_left _)
    _ = (C * Real.exp (-(l / 4) * M)) *
          ∑' j : Fin k → ℕ, (1 / R) ^ k * Real.exp (-(l / 4) * ‖gridPt R j‖) := tsum_mul_left
    _ ≤ (C * Real.exp (-(l / 4) * M)) * B₀ :=
        mul_le_mul_of_nonneg_left hle_exp (by positivity)
    _ = C * B₀ * Real.exp (-(l / 4) * M) := by ring

/-! ## 3. Finite-box kernel `boxKernel` and double-integral representation -/

/-- Finite-box Green-type transmission kernel on `(-R, R)^k`. -/
def boxKernel {k : ℕ} (E l R : ℝ) (y y' : Euc k) : ℝ :=
  ∑' j : Fin k → ℕ,
    gFunc E l (boxFreq (fun _ => -R) (fun _ => R) j) *
      boxSine (fun _ => -R) (fun _ => R) j y *
      boxSine (fun _ => -R) (fun _ => R) j y'

private lemma abs_boxSine_symm_mul_le {k : ℕ} {R : ℝ} (hR : 0 < R)
    (j : Fin k → ℕ) (y y' : Euc k) :
    |boxSine (fun _ => -R) (fun _ => R) j y * boxSine (fun _ => -R) (fun _ => R) j y'| ≤
      (1 / R) ^ k := by
  have h1 := abs_boxSine_le (fun _ : Fin k => -R) (fun _ : Fin k => R) j y
  have h2 := abs_boxSine_le (fun _ : Fin k => -R) (fun _ : Fin k => R) j y'
  have hsimp : ∏ _i : Fin k, Real.sqrt (2 / (R - -R)) = Real.sqrt (1 / R) ^ k := by
    have hdiv : 2 / (R - -R) = 1 / R := by
      have : R - -R = 2 * R := by ring
      rw [this]; field_simp [hR.ne']
    rw [hdiv]
    simp
  rw [hsimp] at h1 h2
  rw [abs_mul]
  calc |boxSine (fun _ => -R) (fun _ => R) j y| * |boxSine (fun _ => -R) (fun _ => R) j y'|
      ≤ Real.sqrt (1 / R) ^ k * Real.sqrt (1 / R) ^ k :=
        mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    _ = (Real.sqrt (1 / R) * Real.sqrt (1 / R)) ^ k := (mul_pow _ _ k).symm
    _ = (1 / R) ^ k := by rw [Real.mul_self_sqrt (by positivity)]

private lemma boxKernel_term_bound {k : ℕ} {E l R : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) (hR : 0 < R)
    (j : Fin k → ℕ) (y y' : Euc k) :
    ‖gFunc E l (boxFreq (fun _ => -R) (fun _ => R) j) *
        boxSine (fun _ => -R) (fun _ => R) j y *
        boxSine (fun _ => -R) (fun _ => R) j y'‖ ≤
      (1 / R) ^ k * gFunc E l ‖gridPt R j‖ := by
  rw [Real.norm_eq_abs, mul_assoc, abs_mul,
    ← norm_gridPt hR j,
    abs_of_pos (FreeSlab.gFunc_pos hl hE (norm_nonneg _)), mul_comm ((1 / R) ^ k)]
  exact mul_le_mul_of_nonneg_left (abs_boxSine_symm_mul_le hR j y y')
    (FreeSlab.gFunc_pos hl hE (norm_nonneg _)).le

private lemma boxKernel_uniform_bound {k : ℕ} {E l : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) :
    ∃ M > 0, ∀ {R : ℝ}, 0 < R → ∀ y y' : Euc k, |boxKernel E l R y y'| ≤ M := by
  obtain ⟨C, hC_pos, hC⟩ := FreeSlab.gFunc_exp_decay hl hE
  obtain ⟨B₀, hB₀_pos, hB₀⟩ := grid_exp_summable_bound (k := k) (by positivity : 0 < l / 2)
  refine ⟨C * B₀, mul_pos hC_pos hB₀_pos, fun {R} hR y y' => ?_⟩
  obtain ⟨hsum_exp, hle_exp⟩ := hB₀ hR
  have hterm : ∀ j : Fin k → ℕ,
      ‖gFunc E l (boxFreq (fun _ => -R) (fun _ => R) j) *
          boxSine (fun _ => -R) (fun _ => R) j y *
          boxSine (fun _ => -R) (fun _ => R) j y'‖ ≤
        C * ((1 / R) ^ k * Real.exp (-(l / 2) * ‖gridPt R j‖)) := fun j => by
    calc ‖gFunc E l (boxFreq (fun _ => -R) (fun _ => R) j) *
            boxSine (fun _ => -R) (fun _ => R) j y *
            boxSine (fun _ => -R) (fun _ => R) j y'‖
        ≤ (1 / R) ^ k * gFunc E l ‖gridPt R j‖ := boxKernel_term_bound hl hE hR j y y'
      _ ≤ (1 / R) ^ k * (C * Real.exp (-(l / 2) * ‖gridPt R j‖)) :=
          mul_le_mul_of_nonneg_left (hC ‖gridPt R j‖ (norm_nonneg _)) (by positivity)
      _ = C * ((1 / R) ^ k * Real.exp (-(l / 2) * ‖gridPt R j‖)) := by ring
  have hsum_norm : Summable (fun j : Fin k → ℕ =>
      ‖gFunc E l (boxFreq (fun _ => -R) (fun _ => R) j) *
        boxSine (fun _ => -R) (fun _ => R) j y *
        boxSine (fun _ => -R) (fun _ => R) j y'‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm (hsum_exp.mul_left C)
  unfold boxKernel
  calc |∑' j : Fin k → ℕ, gFunc E l (boxFreq (fun _ => -R) (fun _ => R) j) *
          boxSine (fun _ => -R) (fun _ => R) j y *
          boxSine (fun _ => -R) (fun _ => R) j y'|
      = ‖∑' j : Fin k → ℕ, gFunc E l (boxFreq (fun _ => -R) (fun _ => R) j) *
          boxSine (fun _ => -R) (fun _ => R) j y *
          boxSine (fun _ => -R) (fun _ => R) j y'‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' j : Fin k → ℕ, ‖gFunc E l (boxFreq (fun _ => -R) (fun _ => R) j) *
          boxSine (fun _ => -R) (fun _ => R) j y *
          boxSine (fun _ => -R) (fun _ => R) j y'‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' j : Fin k → ℕ, C * ((1 / R) ^ k * Real.exp (-(l / 2) * ‖gridPt R j‖)) :=
        Summable.tsum_le_tsum hterm hsum_norm (hsum_exp.mul_left C)
    _ = C * ∑' j : Fin k → ℕ, (1 / R) ^ k * Real.exp (-(l / 2) * ‖gridPt R j‖) := tsum_mul_left
    _ ≤ C * B₀ := mul_le_mul_of_nonneg_left hle_exp hC_pos.le

private lemma continuous_boxKernel_right {k : ℕ} {E l R : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) (hR : 0 < R) (y : Euc k) :
    Continuous (fun y' : Euc k => boxKernel E l R y y') := by
  obtain ⟨B, _, hB⟩ := grid_gFunc_summable_tail (k := k) hl hE
  obtain ⟨hsum_dom, _⟩ := hB 0 le_rfl hR
  exact continuous_tsum
    (fun j => continuous_const.mul (contDiff_boxSine (fun _ => -R) (fun _ => R) j).continuous)
    hsum_dom (fun j y' => boxKernel_term_bound hl hE hR j y y')

private lemma boxCoeff_eq_integral_univ {k : ℕ} {a b : Fin k → ℝ}
    (f : TestFnPlane k Set.univ) (hsub : tsupport f.toFun ⊆ openBox a b) (j : Fin k → ℕ) :
    boxCoeff a b f.toFun j = ∫ y : Euc k, f.toFun y * boxSine a b j y := by
  unfold boxCoeff
  rw [← integral_indicator (measurableSet_openBox a b)]
  congr 1; ext y
  by_cases hy : y ∈ openBox a b
  · simp [hy]
  · simp only [Set.indicator_of_notMem hy]
    have h0 : f.toFun y = 0 := by
      by_contra hne
      exact hy (hsub (subset_tsupport f.toFun hne))
    simp [h0]

private lemma box_endPairing_eq_double_integral {k : ℕ} {E l R : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) (hR : 0 < R)
    (f g : TestFnPlane k Set.univ)
    (hf_sub : tsupport f.toFun ⊆ openBox (fun _ => -R) (fun _ => R))
    (hg_sub : tsupport g.toFun ⊆ openBox (fun _ => -R) (fun _ => R)) :
    (∑' j : Fin k → ℕ,
      gFunc E l (boxFreq (fun _ => -R) (fun _ => R) j) *
        boxCoeff (fun _ => -R) (fun _ => R) f.toFun j *
        boxCoeff (fun _ => -R) (fun _ => R) g.toFun j) =
      (∫ y : Euc k, g.toFun y * ∫ y' : Euc k, boxKernel E l R y y' * f.toFun y') ∧
      Continuous (fun y : Euc k => ∫ y' : Euc k, boxKernel E l R y y' * f.toFun y') := by
  obtain ⟨B, _, hB⟩ := grid_gFunc_summable_tail (k := k) hl hE
  obtain ⟨hsum_dom, _⟩ := hB 0 le_rfl hR
  let aR : Fin k → ℝ := fun _ => -R
  let bR : Fin k → ℝ := fun _ => R
  let dom : (Fin k → ℕ) → ℝ := fun j => (1 / R) ^ k * gFunc E l ‖gridPt R j‖
  have hdom_nn : ∀ j, 0 ≤ dom j := fun j =>
    mul_nonneg (by positivity) (FreeSlab.gFunc_pos hl hE (norm_nonneg _)).le
  have hf_int : Integrable f.toFun := f.contDiff.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  have hg_int : Integrable g.toFun := g.contDiff.continuous.integrable_of_hasCompactSupport g.hasCompactSupport
  have hinner : ∀ y : Euc k,
      ∫ y' : Euc k, boxKernel E l R y y' * f.toFun y' =
        ∑' j : Fin k → ℕ,
          (gFunc E l (boxFreq aR bR j) * boxCoeff aR bR f.toFun j) * boxSine aR bR j y := by
    intro y
    have hrew : (fun y' : Euc k => boxKernel E l R y y' * f.toFun y') =
        fun y' => ∑' j : Fin k → ℕ,
          (gFunc E l (boxFreq aR bR j) * boxSine aR bR j y * boxSine aR bR j y') * f.toFun y' := by
      ext y'; unfold boxKernel; exact (tsum_mul_right).symm
    rw [hrew]
    have hswap :
        ∫ y' : Euc k, ∑' j : Fin k → ℕ,
            (gFunc E l (boxFreq aR bR j) * boxSine aR bR j y * boxSine aR bR j y') * f.toFun y' =
          ∑' j : Fin k → ℕ, ∫ y' : Euc k,
            (gFunc E l (boxFreq aR bR j) * boxSine aR bR j y * boxSine aR bR j y') * f.toFun y' := by
      refine MeasureTheory.integral_tsum ?_ ?_
      · intro j
        exact ((continuous_const.mul (contDiff_boxSine aR bR j).continuous).mul
          f.contDiff.continuous).aestronglyMeasurable
      · have hle : ∑' j : Fin k → ℕ, ∫⁻ y' : Euc k,
              ‖(gFunc E l (boxFreq aR bR j) * boxSine aR bR j y * boxSine aR bR j y') * f.toFun y'‖ₑ ≤
            (∑' j : Fin k → ℕ, ENNReal.ofReal (dom j)) * ∫⁻ y' : Euc k, ‖f.toFun y'‖ₑ := by
          rw [← ENNReal.tsum_mul_right]
          refine tsum_le_tsum fun j => ?_
          rw [← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine MeasureTheory.lintegral_mono fun y' => ?_
          rw [eNorm_mul]
          refine mul_le_mul_of_nonneg_right ?_ zero_le
          rw [Real.eNorm_eq_ofReal_abs]
          have hb := boxKernel_term_bound hl hE hR j y y'
          rw [Real.norm_eq_abs] at hb
          exact ENNReal.ofReal_le_ofReal hb
        refine (lt_of_le_of_lt hle ?_).ne
        refine ENNReal.mul_lt_top ?_ hf_int.2
        rw [← ENNReal.ofReal_tsum_of_nonneg hdom_nn hsum_dom]
        exact ENNReal.ofReal_lt_top
    rw [hswap]
    refine tsum_congr fun j => ?_
    have hpull : (fun y' : Euc k =>
        (gFunc E l (boxFreq aR bR j) * boxSine aR bR j y * boxSine aR bR j y') * f.toFun y') =
        fun y' => (gFunc E l (boxFreq aR bR j) * boxSine aR bR j y) * (f.toFun y' * boxSine aR bR j y') := by
      ext y'; ring
    rw [hpull, integral_const_mul, ← boxCoeff_eq_integral_univ f hf_sub j]
    ring
  have hinner_term_bound : ∀ (j : Fin k → ℕ) (y : Euc k),
      ‖(gFunc E l (boxFreq aR bR j) * boxCoeff aR bR f.toFun j) * boxSine aR bR j y‖ ≤
        dom j * ∫ y' : Euc k, |f.toFun y'| := by
    intro j y
    rw [boxCoeff_eq_integral_univ f hf_sub j]
    have hrew : (gFunc E l (boxFreq aR bR j) * ∫ y' : Euc k, f.toFun y' * boxSine aR bR j y') *
        boxSine aR bR j y =
        ∫ y' : Euc k, (gFunc E l (boxFreq aR bR j) * boxSine aR bR j y * boxSine aR bR j y') *
          f.toFun y' := by
      rw [mul_assoc, mul_comm (∫ y', _), ← mul_assoc, ← integral_const_mul]
      congr 1; ext y'; ring
    rw [hrew]
    calc ‖∫ y' : Euc k, (gFunc E l (boxFreq aR bR j) * boxSine aR bR j y * boxSine aR bR j y') *
            f.toFun y'‖
        ≤ ∫ y' : Euc k, ‖(gFunc E l (boxFreq aR bR j) * boxSine aR bR j y * boxSine aR bR j y') *
            f.toFun y'‖ := MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ y' : Euc k, dom j * |f.toFun y'| := by
          refine integral_mono ?_ (hf_int.norm.const_mul (dom j)) fun y' => ?_
          · exact (((continuous_const.mul (contDiff_boxSine aR bR j).continuous).mul
              f.contDiff.continuous).integrable_of_hasCompactSupport
              f.hasCompactSupport.mul_left).norm
          · rw [norm_mul, Real.norm_eq_abs (f.toFun y')]
            exact mul_le_mul_of_nonneg_right
              (by simpa [dom] using boxKernel_term_bound hl hE hR j y y') (abs_nonneg _)
      _ = dom j * ∫ y' : Euc k, |f.toFun y'| := integral_const_mul _ _
  have hcont_inner : Continuous (fun y : Euc k => ∫ y' : Euc k, boxKernel E l R y y' * f.toFun y') := by
    simp_rw [hinner]
    exact continuous_tsum
      (fun j => continuous_const.mul (contDiff_boxSine aR bR j).continuous)
      (hsum_dom.mul_right (∫ y' : Euc k, |f.toFun y'|))
      hinner_term_bound
  refine ⟨?_, hcont_inner⟩
  have houter_rew : (fun y : Euc k => g.toFun y * ∫ y' : Euc k, boxKernel E l R y y' * f.toFun y') =
      fun y => ∑' j : Fin k → ℕ,
        g.toFun y * ((gFunc E l (boxFreq aR bR j) * boxCoeff aR bR f.toFun j) * boxSine aR bR j y) := by
    ext y; rw [hinner y, tsum_mul_left]
  rw [houter_rew]
  have houter_swap :
      ∫ y : Euc k, ∑' j : Fin k → ℕ,
          g.toFun y * ((gFunc E l (boxFreq aR bR j) * boxCoeff aR bR f.toFun j) * boxSine aR bR j y) =
        ∑' j : Fin k → ℕ, ∫ y : Euc k,
          g.toFun y * ((gFunc E l (boxFreq aR bR j) * boxCoeff aR bR f.toFun j) * boxSine aR bR j y) := by
    refine MeasureTheory.integral_tsum ?_ ?_
    · intro j
      exact (g.contDiff.continuous.mul
        (continuous_const.mul (contDiff_boxSine aR bR j).continuous)).aestronglyMeasurable
    · have hle : ∑' j : Fin k → ℕ, ∫⁻ y : Euc k,
            ‖g.toFun y * ((gFunc E l (boxFreq aR bR j) * boxCoeff aR bR f.toFun j) *
              boxSine aR bR j y)‖ₑ ≤
          (∑' j : Fin k → ℕ, ENNReal.ofReal (dom j * ∫ y' : Euc k, |f.toFun y'|)) *
            ∫⁻ y : Euc k, ‖g.toFun y‖ₑ := by
        rw [← ENNReal.tsum_mul_right]
        refine tsum_le_tsum fun j => ?_
        rw [← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine MeasureTheory.lintegral_mono fun y => ?_
        rw [eNorm_mul, mul_comm (‖g.toFun y‖ₑ)]
        refine mul_le_mul_of_nonneg_right ?_ zero_le
        rw [Real.eNorm_eq_ofReal_abs]
        have hb := hinner_term_bound j y
        rw [Real.norm_eq_abs] at hb
        exact ENNReal.ofReal_le_ofReal hb
      refine (lt_of_le_of_lt hle ?_).ne
      refine ENNReal.mul_lt_top ?_ hg_int.2
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun j => mul_nonneg (hdom_nn j) (integral_nonneg fun _ => abs_nonneg _))
        (hsum_dom.mul_right _)]
      exact ENNReal.ofReal_lt_top
  rw [houter_swap]
  symm
  refine tsum_congr fun j => ?_
  have hpull : (fun y : Euc k =>
      g.toFun y * ((gFunc E l (boxFreq aR bR j) * boxCoeff aR bR f.toFun j) * boxSine aR bR j y)) =
      fun y => (gFunc E l (boxFreq aR bR j) * boxCoeff aR bR f.toFun j) *
        (g.toFun y * boxSine aR bR j y) := by
    ext y; ring
  rw [hpull, integral_const_mul, ← boxCoeff_eq_integral_univ g hg_sub j]

/-! ## 4. Sign-flips, orthant reduction of `freeKernel`, and grid cells -/

private def signFlipEuc {k : ℕ} (ε : Fin k → Bool) : Euc k ≃ₗᵢ[ℝ] Euc k := by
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

private def posOrthant (k : ℕ) : Set (Euc k) :=
  {ξ : Euc k | ∀ i : Fin k, 0 < ξ i}

private lemma measurableSet_posOrthant (k : ℕ) : MeasurableSet (posOrthant k) := by
  have h : posOrthant k = ⋂ i : Fin k, (fun ξ : Euc k => ξ i) ⁻¹' Set.Ioi (0 : ℝ) := by
    ext ξ; simp [posOrthant]
  rw [h]
  exact (isOpen_iInter_of_finite fun i => isOpen_Ioi.preimage (PiLp.continuous_apply 2 _ i)).measurableSet

private lemma prod_cos_eq_avg_cos_sum {k : ℕ} (θ : Fin k → ℝ) :
    ∏ i : Fin k, Real.cos (θ i) =
      (2 : ℝ)⁻¹ ^ k *
        ∑ ε : Fin k → Bool, Real.cos (∑ i : Fin k, (if ε i then (1 : ℝ) else -1) * θ i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    let e : (Bool × (Fin k → Bool)) ≃ (Fin (k + 1) → Bool) := finSuccEquiv Bool k
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right]
    have hsplit : ∀ (ε' : Fin k → Bool) (b : Bool),
        (∑ i : Fin (k + 1), (if e (b, ε') i then (1 : ℝ) else -1) * θ i) =
          (if b then (1 : ℝ) else -1) * θ 0 +
            ∑ i : Fin k, (if ε' i then (1 : ℝ) else -1) * θ i.succ := fun ε' b => by
      rw [Fin.sum_univ_succ]
      simp [e, finSuccEquiv]
    have hinner : ∀ ε' : Fin k → Bool,
        (∑ b : Bool, Real.cos (∑ i : Fin (k + 1), (if e (b, ε') i then (1 : ℝ) else -1) * θ i)) =
          2 * Real.cos (θ 0) * Real.cos (∑ i : Fin k, (if ε' i then (1 : ℝ) else -1) * θ i.succ) := by
      intro ε'
      simp_rw [hsplit ε']
      rw [Fintype.sum_bool]
      simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_mul]
      rw [Real.cos_add, Real.cos_add, Real.cos_neg, Real.sin_neg]
      ring
    simp_rw [hinner, ← Finset.mul_sum]
    rw [Fin.prod_univ_succ, ih (fun i => θ i.succ)]
    ring

private lemma freeKernel_eq_posOrthant_integral {k : ℕ} {E l : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) (v : Euc k) :
    freeKernel k E l v =
      Real.pi⁻¹ ^ k * ∫ ξ in posOrthant k, gFunc E l ‖ξ‖ * ∏ i : Fin k, Real.cos (v i * ξ i) := by
  let F : Euc k → ℝ := fun ξ => gFunc E l ‖ξ‖ * ∏ i : Fin k, Real.cos (v i * ξ i)
  have hF_even : ∀ (ε : Fin k → Bool) (ξ : Euc k), F (signFlipEuc ε ξ) = F ξ := fun ε ξ => by
    dsimp only [F]
    rw [(signFlipEuc ε).norm_map]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    change Real.cos (v i * (if ε i then ξ i else -ξ i)) = Real.cos (v i * ξ i)
    cases ε i <;> simp [Real.cos_neg]
  have hF_int : Integrable F := by
    have hcont : Continuous F :=
      ((FreeSlab.continuousOn_gFunc hl hE).comp_continuous continuous_norm fun ξ => norm_nonneg ξ).mul
        (continuous_prod_finset Finset.univ _ fun i _ =>
          Real.continuous_cos.comp (continuous_const.mul (PiLp.continuous_apply 2 _ i)))
    refine Integrable.mono' (freeKernel_integrable_gFunc hl hE) hcont.aestronglyMeasurable ?_
    refine Eventually.of_forall fun ξ => ?_
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (FreeSlab.gFunc_pos hl hE (norm_nonneg ξ)),
      Finset.abs_prod]
    have hprod_le : ∏ i : Fin k, |Real.cos (v i * ξ i)| ≤ 1 :=
      finset_prod_le_one_nn Finset.univ _ (fun _ _ => abs_nonneg _) (fun _ _ => Real.abs_cos_le_one _)
    exact mul_le_of_le_one_right (FreeSlab.gFunc_pos hl hE (norm_nonneg ξ)).le hprod_le
  -- Step 1: ∫ cos ⟪v, ξ⟫ g(‖ξ‖) = ∫ F(ξ) by averaging over sign flips
  have havg : ∫ ξ : Euc k, Real.cos ⟪v, ξ⟫ * gFunc E l ‖ξ‖ = ∫ ξ : Euc k, F ξ := by
    have hflip : ∀ ε : Fin k → Bool,
        ∫ ξ : Euc k, Real.cos ⟪v, ξ⟫ * gFunc E l ‖ξ‖ =
          ∫ ξ : Euc k, Real.cos ⟪v, signFlipEuc ε ξ⟫ * gFunc E l ‖ξ‖ := fun ε => by
      have hmp := (signFlipEuc ε).measurePreserving
      have hemb := (signFlipEuc ε).toHomeomorph.measurableEmbedding
      rw [← hmp.integral_comp hemb (fun ξ => Real.cos ⟪v, ξ⟫ * gFunc E l ‖ξ‖)]
      congr 1; ext ξ
      simp [(signFlipEuc ε).norm_map]
    have hsum_eq :
        ((2 : ℝ) ^ k) * ∫ ξ : Euc k, Real.cos ⟪v, ξ⟫ * gFunc E l ‖ξ‖ =
          ∑ ε : Fin k → Bool, ∫ ξ : Euc k, Real.cos ⟪v, signFlipEuc ε ξ⟫ * gFunc E l ‖ξ‖ := by
      simp_rw [← hflip]
      simp [Finset.sum_const, Fintype.card_pi, Fintype.card_bool, Fintype.card_fin]
    have hterm_int : ∀ ε : Fin k → Bool,
        Integrable (fun ξ : Euc k => Real.cos ⟪v, signFlipEuc ε ξ⟫ * gFunc E l ‖ξ‖) := fun ε => by
      have hmp := (signFlipEuc ε).measurePreserving
      have hemb := (signFlipEuc ε).toHomeomorph.measurableEmbedding
      have h1 := (hmp.integrable_comp_emb hemb
        (g := fun ξ => Real.cos ⟪v, ξ⟫ * gFunc E l ‖ξ‖)).mpr
        (freeKernel_integrable_cos_gFunc hl hE v)
      refine h1.congr (Eventually.of_forall fun ξ => ?_)
      simp [(signFlipEuc ε).norm_map]
    rw [← integral_finset_sum_euc Finset.univ _ fun ε _ => hterm_int ε] at hsum_eq
    have hpt : ∀ ξ : Euc k,
        (2 : ℝ)⁻¹ ^ k * ∑ ε : Fin k → Bool, Real.cos ⟪v, signFlipEuc ε ξ⟫ * gFunc E l ‖ξ‖ = F ξ := by
      intro ξ
      rw [← Finset.sum_mul, ← mul_assoc, mul_comm ((2 : ℝ)⁻¹ ^ k * _)]
      dsimp only [F]
      congr 1
      rw [prod_cos_eq_avg_cos_sum (fun i => v i * ξ i)]
      congr 1
      refine Finset.sum_congr rfl fun ε _ => ?_
      congr 1
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun i _ => ?_
      change (if ε i then ξ i else -ξ i) * v i = (if ε i then (1 : ℝ) else -1) * (v i * ξ i)
      cases ε i <;> simp <;> ring
    have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
    calc ∫ ξ : Euc k, Real.cos ⟪v, ξ⟫ * gFunc E l ‖ξ‖
        = (2 : ℝ)⁻¹ ^ k * (((2 : ℝ) ^ k) * ∫ ξ : Euc k, Real.cos ⟪v, ξ⟫ * gFunc E l ‖ξ‖) := by
          rw [inv_pow]; field_simp [h2k]
      _ = (2 : ℝ)⁻¹ ^ k * ∫ ξ : Euc k,
            ∑ ε : Fin k → Bool, Real.cos ⟪v, signFlipEuc ε ξ⟫ * gFunc E l ‖ξ‖ := by rw [hsum_eq]
      _ = ∫ ξ : Euc k, (2 : ℝ)⁻¹ ^ k *
            ∑ ε : Fin k → Bool, Real.cos ⟪v, signFlipEuc ε ξ⟫ * gFunc E l ‖ξ‖ :=
          (integral_const_mul _ _).symm
      _ = ∫ ξ : Euc k, F ξ := by congr 1; ext ξ; exact hpt ξ
  -- Step 2: ∫ F(ξ) = 2^k * ∫_{posOrthant} F(ξ) by orthant decomposition
  let O : (Fin k → Bool) → Set (Euc k) := fun ε =>
    {ξ : Euc k | ∀ i : Fin k, if ε i then 0 < ξ i else ξ i < 0}
  have hO_meas : ∀ ε, MeasurableSet (O ε) := fun ε => by
    have h : O ε = ⋂ i : Fin k, (fun ξ : Euc k => ξ i) ⁻¹'
        (if ε i then Set.Ioi (0 : ℝ) else Set.Iio (0 : ℝ)) := by
      ext ξ
      simp only [O, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage]
      refine forall_congr' fun i => ?_
      cases ε i <;> simp
    rw [h]
    refine (isOpen_iInter_of_finite fun i => IsOpen.preimage (PiLp.continuous_apply 2 _ i) ?_).measurableSet
    cases ε i <;> simp [isOpen_Ioi, isOpen_Iio]
  have hO_disj : Pairwise fun ε₁ ε₂ => Disjoint (O ε₁) (O ε₂) := by
    intro ε₁ ε₂ hne
    rw [Set.disjoint_left]
    intro ξ h1 h2
    apply hne; ext i
    have hi1 := h1 i; have hi2 := h2 i
    cases hε1 : ε₁ i <;> cases hε2 : ε₂ i
    · rfl
    · simp [hε1, hε2] at hi1 hi2; linarith
    · simp [hε1, hε2] at hi1 hi2; linarith
    · rfl
  have hO_pre : ∀ ε, signFlipEuc ε ⁻¹' O ε = posOrthant k := fun ε => by
    ext ξ
    change (∀ i : Fin k, if ε i then 0 < (if ε i then ξ i else -ξ i) else
      (if ε i then ξ i else -ξ i) < 0) ↔ ∀ i : Fin k, 0 < ξ i
    refine forall_congr' fun i => ?_
    cases ε i <;> simp
  have hO_int_eq : ∀ ε, ∫ ξ in O ε, F ξ = ∫ ξ in posOrthant k, F ξ := fun ε => by
    have hmp := (signFlipEuc ε).measurePreserving
    have hemb := (signFlipEuc ε).toHomeomorph.measurableEmbedding
    rw [← hmp.setIntegral_preimage_emb hemb F (O ε), hO_pre ε]
    refine setIntegral_congr_fun (measurableSet_posOrthant k) fun ξ _ => hF_even ε ξ
  have hcompl_null : volume ((⋃ ε : Fin k → Bool, O ε)ᶜ) = 0 := by
    have hsub : (⋃ ε : Fin k → Bool, O ε)ᶜ ⊆
        ⋃ i : Fin k, (fun ξ : Euc k => ξ i) ⁻¹' {(0 : ℝ)} := by
      intro ξ hξ
      simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists] at hξ
      by_contra hnot
      simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff, not_exists] at hnot
      refine hξ (fun i => decide (0 < ξ i)) fun i => ?_
      by_cases hpos : 0 < ξ i
      · simp [hpos]
      · have hlt : ξ i < 0 := lt_of_le_of_ne (not_lt.mp hpos) (hnot i)
        simp [hpos, hlt]
    refine measure_mono_null hsub (measure_iUnion_null fun i => ?_)
    rw [← (PiLp.volume_preserving_toLp (Fin k)).measure_preimage
      ((isClosed_singleton.preimage (PiLp.continuous_apply 2 _ i)).measurableSet.nullMeasurableSet)]
    have hpre : (@WithLp.toLp 2 (Fin k → ℝ)) ⁻¹' ((fun ξ : Euc k => ξ i) ⁻¹' {(0 : ℝ)}) =
        Set.pi Set.univ fun j : Fin k => if j = i then {(0 : ℝ)} else Set.univ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ_pi]
      constructor
      · intro hx j; split_ifs with hj
        · subst hj; simpa using hx
        · trivial
      · intro hx; simpa using hx i
    rw [hpre, MeasureTheory.volume_pi_pi]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hae_union : (⋃ ε : Fin k → Bool, O ε) =ᵐ[volume] (Set.univ : Set (Euc k)) := by
    rw [ae_eq_univ]; exact hcompl_null
  have horth : ∫ ξ : Euc k, F ξ = (2 : ℝ) ^ k * ∫ ξ in posOrthant k, F ξ := by
    rw [← MeasureTheory.setIntegral_univ, ← setIntegral_congr_set hae_union,
      integral_iUnion_fintype hO_meas hO_disj fun ε => hF_int.integrableOn]
    simp_rw [hO_int_eq, Finset.sum_const, Finset.card_univ, Fintype.card_pi,
      Fintype.card_bool, Finset.prod_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_ofNat]
  unfold freeKernel
  rw [havg, horth, ← mul_assoc]
  congr 1
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, mul_pow, mul_inv, inv_pow]
  field_simp

/-- Grid cell `∏_i (δ * j_i, δ * (j_i + 1)]` in `posOrthant k`. -/
private def gridCell {k : ℕ} (δ : ℝ) (j : Fin k → ℕ) : Set (Euc k) :=
  {ξ : Euc k | ∀ i : Fin k, δ * (j i : ℝ) < ξ i ∧ ξ i ≤ δ * ((j i + 1 : ℕ) : ℝ)}

private lemma measurableSet_gridCell {k : ℕ} (δ : ℝ) (j : Fin k → ℕ) :
    MeasurableSet (gridCell δ j) := by
  have h : gridCell δ j =
      ⋂ i : Fin k, (fun ξ : Euc k => ξ i) ⁻¹'
        Set.Ioc (δ * (j i : ℝ)) (δ * ((j i + 1 : ℕ) : ℝ)) := by
    ext ξ; simp [gridCell, Set.mem_Ioc]
  rw [h]
  exact MeasurableSet.iInter fun i =>
    measurableSet_Ioc.preimage (PiLp.continuous_apply 2 _ i).measurable

private lemma pairwise_disjoint_gridCell {k : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    Pairwise fun j₁ j₂ : Fin k → ℕ => Disjoint (gridCell δ j₁) (gridCell δ j₂) := by
  intro j₁ j₂ hne
  rw [Set.disjoint_left]
  intro ξ h1 h2
  apply hne; ext i
  have ha1 := (h1 i).1; have hb1 := (h1 i).2
  have ha2 := (h2 i).1; have hb2 := (h2 i).2
  have hlt1 : (j₁ i : ℝ) < ((j₂ i + 1 : ℕ) : ℝ) := by
    have : δ * (j₁ i : ℝ) < δ * ((j₂ i + 1 : ℕ) : ℝ) := ha1.trans_le hb2
    exact (mul_lt_mul_iff_right₀ hδ).mp this
  have hlt2 : (j₂ i : ℝ) < ((j₁ i + 1 : ℕ) : ℝ) := by
    have : δ * (j₂ i : ℝ) < δ * ((j₁ i + 1 : ℕ) : ℝ) := ha2.trans_le hb1
    exact (mul_lt_mul_iff_right₀ hδ).mp this
  have hn1 : j₁ i < j₂ i + 1 := Nat.cast_lt.mp hlt1
  have hn2 : j₂ i < j₁ i + 1 := Nat.cast_lt.mp hlt2
  omega

private lemma iUnion_gridCell_eq_posOrthant {k : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    (⋃ j : Fin k → ℕ, gridCell δ j) = posOrthant k := by
  ext ξ
  simp only [Set.mem_iUnion, gridCell, posOrthant, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨j, hj⟩ i
    have h0 : (0 : ℝ) ≤ δ * (j i : ℝ) := mul_nonneg hδ.le (Nat.cast_nonneg _)
    exact lt_of_le_of_lt h0 (hj i).1
  · intro hpos
    refine ⟨fun i => Nat.ceil (ξ i / δ) - 1, fun i => ?_⟩
    have hdiv : 0 < ξ i / δ := div_pos (hpos i) hδ
    have hceil_pos : 1 ≤ Nat.ceil (ξ i / δ) := Nat.ceil_pos.mpr hdiv
    have hcast_sub : ((Nat.ceil (ξ i / δ) - 1 : ℕ) : ℝ) = (Nat.ceil (ξ i / δ) : ℝ) - 1 := by
      rw [Nat.cast_sub hceil_pos, Nat.cast_one]
    have hcast_add : ((Nat.ceil (ξ i / δ) - 1 + 1 : ℕ) : ℝ) = (Nat.ceil (ξ i / δ) : ℝ) := by
      rw [Nat.sub_add_cancel hceil_pos]
    constructor
    · rw [hcast_sub]
      have hlt : (Nat.ceil (ξ i / δ) : ℝ) - 1 < ξ i / δ := by
        have := Nat.ceil_lt_add_one hdiv.le
        linarith
      have hmul := mul_lt_mul_of_pos_left hlt hδ
      rwa [mul_div_cancel₀ _ hδ.ne'] at hmul
    · rw [hcast_add]
      have hle : ξ i / δ ≤ (Nat.ceil (ξ i / δ) : ℝ) := Nat.le_ceil _
      have hmul := mul_le_mul_of_nonneg_left hle hδ.le
      rwa [mul_div_cancel₀ _ hδ.ne'] at hmul

private lemma volume_gridCell {k : ℕ} {δ : ℝ} (hδ : 0 < δ) (j : Fin k → ℕ) :
    volume (gridCell δ j) = ENNReal.ofReal (δ ^ k) := by
  rw [← (PiLp.volume_preserving_toLp (Fin k)).measure_preimage
    (measurableSet_gridCell δ j).nullMeasurableSet]
  have hpre : (@WithLp.toLp 2 (Fin k → ℝ)) ⁻¹' gridCell δ j =
      Set.pi Set.univ fun i : Fin k => Set.Ioc (δ * (j i : ℝ)) (δ * ((j i + 1 : ℕ) : ℝ)) := by
    ext x; simp [gridCell, Set.mem_Ioc]
  rw [hpre, MeasureTheory.volume_pi_pi]
  have hfac : ∀ i : Fin k,
      volume (Set.Ioc (δ * (j i : ℝ)) (δ * ((j i + 1 : ℕ) : ℝ))) = ENNReal.ofReal δ := fun i => by
    rw [Real.volume_Ioc]
    congr 1; push_cast; ring
  simp_rw [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.ofReal_pow hδ.le]

private lemma norm_le_gridPt_of_mem_gridCell {k : ℕ} {R : ℝ} (hR : 0 < R)
    {j : Fin k → ℕ} {ξ : Euc k} (hξ : ξ ∈ gridCell (Real.pi / (2 * R)) j) :
    ‖ξ‖ ≤ ‖gridPt R j‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  have hi := hξ i
  have h0 : 0 < ξ i := lt_of_le_of_lt (by positivity) hi.1
  rw [gridPt_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos h0,
    abs_of_pos (lt_of_lt_of_le h0 hi.2)]
  exact pow_le_pow_left₀ h0.le hi.2 2

private lemma norm_sub_gridPt_le_of_mem_gridCell {k : ℕ} {R : ℝ} (hR : 0 < R)
    {j : Fin k → ℕ} {ξ : Euc k} (hξ : ξ ∈ gridCell (Real.pi / (2 * R)) j) :
    ‖ξ - gridPt R j‖ ≤ ((k : ℝ) + 1) * (Real.pi / (2 * R)) := by
  set δ : ℝ := Real.pi / (2 * R)
  have hδ : 0 < δ := by positivity
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin k, ‖(ξ - gridPt R j) i‖ ^ 2 ≤ (((k : ℝ) + 1) * δ) ^ 2 := by
    have hcoord : ∀ i : Fin k, ‖(ξ - gridPt R j) i‖ ^ 2 ≤ δ ^ 2 := fun i => by
      have hi := hξ i
      have hdiff : 0 ≤ gridPt R j i - ξ i ∧ gridPt R j i - ξ i ≤ δ := by
        rw [gridPt_apply]
        constructor
        · linarith [hi.2]
        · have : δ * ((j i + 1 : ℕ) : ℝ) - δ * (j i : ℝ) = δ := by push_cast; ring
          linarith [hi.1]
      rw [PiLp.sub_apply, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg hdiff.1]
      exact pow_le_pow_left₀ hdiff.1 hdiff.2 2
    calc ∑ i : Fin k, ‖(ξ - gridPt R j) i‖ ^ 2
        ≤ ∑ _i : Fin k, δ ^ 2 := Finset.sum_le_sum fun i _ => hcoord i
      _ = (k : ℝ) * δ ^ 2 := by simp
      _ ≤ ((k : ℝ) + 1) ^ 2 * δ ^ 2 := by
          have hk : (k : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
          exact mul_le_mul_of_nonneg_right hk (sq_nonneg δ)
      _ = (((k : ℝ) + 1) * δ) ^ 2 := by ring
  calc Real.sqrt (∑ i : Fin k, ‖(ξ - gridPt R j) i‖ ^ 2)
      ≤ Real.sqrt ((((k : ℝ) + 1) * δ) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = ((k : ℝ) + 1) * δ := Real.sqrt_sq (by positivity)

private lemma sum_delta_pow_le_volume_closedBall {k : ℕ} {R M : ℝ} (hR : 0 < R) (_hM : 0 ≤ M) :
    Summable (fun j : Fin k → ℕ =>
      if ‖gridPt R j‖ ≤ M then (Real.pi / (2 * R)) ^ k else 0) ∧
      ∑' j : Fin k → ℕ, (if ‖gridPt R j‖ ≤ M then (Real.pi / (2 * R)) ^ k else 0) ≤
        (volume (Metric.closedBall (0 : Euc k) M)).toReal := by
  set δ : ℝ := Real.pi / (2 * R)
  have hδ : 0 < δ := by positivity
  obtain ⟨B, _, hB⟩ := grid_exp_summable_bound (k := k) one_pos
  obtain ⟨hsum_exp, _⟩ := hB hR
  have hsum : Summable (fun j : Fin k → ℕ => if ‖gridPt R j‖ ≤ M then δ ^ k else 0) := by
    refine Summable.of_nonneg_of_le (fun j => by split_ifs <;> positivity) ?_
      (hsum_exp.mul_left ((Real.pi / 2) ^ k * Real.exp M))
    intro j
    split_ifs with hle
    · have hδ_eq : δ ^ k = (Real.pi / 2) ^ k * (1 / R) ^ k := by
        dsimp only [δ]; rw [← mul_pow]; congr 1; ring
      have hexp : 1 ≤ Real.exp M * Real.exp (-1 * ‖gridPt R j‖) := by
        rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
      rw [hδ_eq]
      calc (Real.pi / 2) ^ k * (1 / R) ^ k
          = (Real.pi / 2) ^ k * (1 / R) ^ k * 1 := (mul_one _).symm
        _ ≤ (Real.pi / 2) ^ k * (1 / R) ^ k * (Real.exp M * Real.exp (-1 * ‖gridPt R j‖)) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = (Real.pi / 2) ^ k * Real.exp M * ((1 / R) ^ k * Real.exp (-1 * ‖gridPt R j‖)) := by
            ring
    · positivity
  refine ⟨hsum, ?_⟩
  let U : (Fin k → ℕ) → Set (Euc k) := fun j => if ‖gridPt R j‖ ≤ M then gridCell δ j else ∅
  have hU_meas : ∀ j, MeasurableSet (U j) := fun j => by
    dsimp only [U]; split_ifs
    · exact measurableSet_gridCell δ j
    · exact MeasurableSet.empty
  have hU_disj : Pairwise fun j₁ j₂ => Disjoint (U j₁) (U j₂) := fun j₁ j₂ hne => by
    dsimp only [U]
    split_ifs
    · exact pairwise_disjoint_gridCell hδ hne
    · exact disjoint_empty _
    · exact empty_disjoint _
    · exact disjoint_empty _
  have hU_sub : (⋃ j : Fin k → ℕ, U j) ⊆ Metric.closedBall (0 : Euc k) M := by
    refine Set.iUnion_subset fun j ξ hξ => ?_
    dsimp only [U] at hξ
    split_ifs at hξ with hle
    · rw [Metric.mem_closedBall, dist_zero_right]
      exact (norm_le_gridPt_of_mem_gridCell hR hξ).trans hle
    · exact False.elim hξ
  have hvol_eq : ∀ j : Fin k → ℕ,
      ENNReal.ofReal (if ‖gridPt R j‖ ≤ M then δ ^ k else 0) = volume (U j) := fun j => by
    dsimp only [U]
    split_ifs
    · exact (volume_gridCell hδ j).symm
    · simp
  have hle_enn : ENNReal.ofReal (∑' j : Fin k → ℕ, if ‖gridPt R j‖ ≤ M then δ ^ k else 0) ≤
      volume (Metric.closedBall (0 : Euc k) M) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun j => by split_ifs <;> positivity) hsum]
    simp_rw [hvol_eq]
    rw [← MeasureTheory.measure_iUnion hU_disj hU_meas]
    exact measure_mono hU_sub
  have hfin : volume (Metric.closedBall (0 : Euc k) M) ≠ ⊤ :=
    (MeasureTheory.measure_closedBall_lt_top).ne
  have htoReal := ENNReal.toReal_mono hfin hle_enn
  rwa [ENNReal.toReal_ofReal (tsum_nonneg fun j => by split_ifs <;> positivity)] at htoReal

/-! ## 5. Pointwise convergence `boxKernel E l R y y' → freeKernel k E l (y - y')` -/

private lemma cos_add_nat_mul_pi (θ : ℝ) (n : ℕ) :
    Real.cos (θ + (n : ℝ) * Real.pi) = (-1 : ℝ) ^ n * Real.cos θ := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    rw [show θ + ((n : ℝ) + 1) * Real.pi = (θ + (n : ℝ) * Real.pi) + Real.pi by ring,
      Real.cos_add_pi, ih, pow_succ]
    ring

private lemma sine1d_symm_mul {R : ℝ} (hR : 0 < R) (n : ℕ) (x x' : ℝ) :
    sine1d (-R) R n x * sine1d (-R) R n x' =
      (2 * R)⁻¹ *
        (Real.cos ((Real.pi / (2 * R)) * ((n + 1 : ℕ) : ℝ) * (x - x')) +
          (-1 : ℝ) ^ n * Real.cos ((Real.pi / (2 * R)) * ((n + 1 : ℕ) : ℝ) * (x + x'))) := by
  unfold sine1d
  set ξ : ℝ := (Real.pi / (2 * R)) * ((n + 1 : ℕ) : ℝ)
  have hsub : R - -R = 2 * R := by ring
  have hdiv : 2 / (R - -R) = 1 / R := by rw [hsub]; field_simp [hR.ne']
  have harg : ∀ z : ℝ, Real.pi * ((n + 1 : ℕ) : ℝ) * (z - -R) / (R - -R) = ξ * (z + R) := fun z => by
    rw [hsub]; dsimp only [ξ]; ring
  rw [hdiv, harg x, harg x']
  have hsq : Real.sqrt (1 / R) * Real.sqrt (1 / R) = 1 / R := Real.mul_self_sqrt (by positivity)
  have hprod : 2 * (Real.sin (ξ * (x + R)) * Real.sin (ξ * (x' + R))) =
      Real.cos (ξ * (x + R) - ξ * (x' + R)) - Real.cos (ξ * (x + R) + ξ * (x' + R)) := by
    rw [Real.cos_sub, Real.cos_add]; ring
  have hdiff : ξ * (x + R) - ξ * (x' + R) = ξ * (x - x') := by ring
  have hsum : ξ * (x + R) + ξ * (x' + R) = ξ * (x + x') + ((n + 1 : ℕ) : ℝ) * Real.pi := by
    dsimp only [ξ]
    have h2R : (Real.pi / (2 * R)) * ((n + 1 : ℕ) : ℝ) * (2 * R) = ((n + 1 : ℕ) : ℝ) * Real.pi := by
      field_simp [hR.ne']
    linarith [show (Real.pi / (2 * R)) * ((n + 1 : ℕ) : ℝ) * (x + R) +
        (Real.pi / (2 * R)) * ((n + 1 : ℕ) : ℝ) * (x' + R) =
        (Real.pi / (2 * R)) * ((n + 1 : ℕ) : ℝ) * (x + x') +
        (Real.pi / (2 * R)) * ((n + 1 : ℕ) : ℝ) * (2 * R) by ring]
  rw [hdiff, hsum, cos_add_nat_mul_pi] at hprod
  have hstep : (Real.sqrt (1 / R) * Real.sin (ξ * (x + R))) *
      (Real.sqrt (1 / R) * Real.sin (ξ * (x' + R))) =
      (2 * R)⁻¹ * (2 * (Real.sin (ξ * (x + R)) * Real.sin (ξ * (x' + R)))) := by
    have : (Real.sqrt (1 / R) * Real.sin (ξ * (x + R))) *
        (Real.sqrt (1 / R) * Real.sin (ξ * (x' + R))) =
        (Real.sqrt (1 / R) * Real.sqrt (1 / R)) *
          (Real.sin (ξ * (x + R)) * Real.sin (ξ * (x' + R))) := by ring
    rw [this, hsq]
    field_simp [hR.ne']
  rw [hstep, hprod, pow_succ]
  congr 1; ring

/-- The `s`-subset term in the cosine expansion of `boxKernel E l R y y'`. -/
private def boxKernelSubset {k : ℕ} (E l R : ℝ) (y y' : Euc k) (s : Finset (Fin k)) : ℝ :=
  ∑' j : Fin k → ℕ,
    (2 * R)⁻¹ ^ k * gFunc E l ‖gridPt R j‖ *
      (∏ i ∈ s, (-1 : ℝ) ^ (j i) * Real.cos (gridPt R j i * (y i + y' i))) *
      (∏ i ∈ sᶜ, Real.cos (gridPt R j i * (y i - y' i)))

private lemma boxKernel_eq_sum_subsets {k : ℕ} {E l R : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) (hR : 0 < R) (y y' : Euc k) :
    boxKernel E l R y y' = ∑ s : Finset (Fin k), boxKernelSubset E l R y y' s := by
  obtain ⟨B, _, hB⟩ := grid_gFunc_summable_tail (k := k) hl hE
  obtain ⟨hsum_dom, _⟩ := hB 0 le_rfl hR
  have hterm_eq : ∀ j : Fin k → ℕ,
      gFunc E l (boxFreq (fun _ => -R) (fun _ => R) j) *
        boxSine (fun _ => -R) (fun _ => R) j y *
        boxSine (fun _ => -R) (fun _ => R) j y' =
      ∑ s : Finset (Fin k),
        (2 * R)⁻¹ ^ k * gFunc E l ‖gridPt R j‖ *
          (∏ i ∈ s, (-1 : ℝ) ^ (j i) * Real.cos (gridPt R j i * (y i + y' i))) *
          (∏ i ∈ sᶜ, Real.cos (gridPt R j i * (y i - y' i))) := by
    intro j
    rw [mul_assoc, ← norm_gridPt hR j, boxSine_eq_prod_sine1d, boxSine_eq_prod_sine1d,
      ← Finset.prod_mul_distrib]
    have hprod_sine :
        (∏ i : Fin k, sine1d (-R) R (j i) (y i) * sine1d (-R) R (j i) (y' i)) =
        (2 * R)⁻¹ ^ k *
          ∏ i : Fin k,
            ((-1 : ℝ) ^ (j i) * Real.cos (gridPt R j i * (y i + y' i)) +
              Real.cos (gridPt R j i * (y i - y' i))) := by
      have hfac : ∀ i : Fin k,
          sine1d (-R) R (j i) (y i) * sine1d (-R) R (j i) (y' i) =
            (2 * R)⁻¹ *
              ((-1 : ℝ) ^ (j i) * Real.cos (gridPt R j i * (y i + y' i)) +
                Real.cos (gridPt R j i * (y i - y' i))) := fun i => by
        rw [sine1d_symm_mul hR (j i) (y i) (y' i), gridPt_apply]; ring
      simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hprod_sine, Finset.prod_add]
    have hpowerset : (Finset.univ : Finset (Fin k)).powerset = Finset.univ := by
      ext s; simp
    rw [hpowerset, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hsdiff : Finset.univ \ s = sᶜ := by ext i; simp
    rw [hsdiff]; ring
  have hs_sum : ∀ s : Finset (Fin k),
      Summable (fun j : Fin k → ℕ =>
        (2 * R)⁻¹ ^ k * gFunc E l ‖gridPt R j‖ *
          (∏ i ∈ s, (-1 : ℝ) ^ (j i) * Real.cos (gridPt R j i * (y i + y' i))) *
          (∏ i ∈ sᶜ, Real.cos (gridPt R j i * (y i - y' i)))) := fun s => by
    refine Summable.of_norm_bounded hsum_dom fun j => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ (2 * R)⁻¹ ^ k),
      abs_of_pos (FreeSlab.gFunc_pos hl hE (norm_nonneg _)),
      Finset.abs_prod, Finset.abs_prod]
    have h1 : ∏ i ∈ s, |(-1 : ℝ) ^ (j i) * Real.cos (gridPt R j i * (y i + y' i))| ≤ 1 :=
      finset_prod_le_one_nn s _ (fun _ _ => abs_nonneg _) fun i _ => by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        exact Real.abs_cos_le_one _
    have h2 : ∏ i ∈ sᶜ, |Real.cos (gridPt R j i * (y i - y' i))| ≤ 1 :=
      finset_prod_le_one_nn sᶜ _ (fun _ _ => abs_nonneg _) fun i _ => Real.abs_cos_le_one _
    have h2R : (2 * R)⁻¹ ^ k ≤ (1 / R) ^ k := by
      refine pow_le_pow_left₀ (by positivity) ?_ k
      rw [one_div]
      exact inv_anti₀ hR (by linarith)
    have hpre_nn : 0 ≤ (2 * R)⁻¹ ^ k * gFunc E l ‖gridPt R j‖ :=
      mul_nonneg (by positivity) (FreeSlab.gFunc_pos hl hE (norm_nonneg _)).le
    calc (2 * R)⁻¹ ^ k * gFunc E l ‖gridPt R j‖ *
          (∏ i ∈ s, |(-1 : ℝ) ^ (j i) * Real.cos (gridPt R j i * (y i + y' i))|) *
          (∏ i ∈ sᶜ, |Real.cos (gridPt R j i * (y i - y' i))|)
        ≤ (2 * R)⁻¹ ^ k * gFunc E l ‖gridPt R j‖ * 1 * 1 := by
          gcongr
      _ = (2 * R)⁻¹ ^ k * gFunc E l ‖gridPt R j‖ := by ring
      _ ≤ (1 / R) ^ k * gFunc E l ‖gridPt R j‖ :=
          mul_le_mul_of_nonneg_right h2R (FreeSlab.gFunc_pos hl hE (norm_nonneg _)).le
  unfold boxKernel boxKernelSubset
  simp_rw [hterm_eq]
  exact Summable.tsum_finsetSum fun s _ => hs_sum s

/-- Convergence of the `s = ∅` Riemann sum term to `freeKernel k E l (y - y')`. -/
private lemma tendsto_boxKernelSubset_empty {k : ℕ} {E l : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) (y y' : Euc k) :
    Tendsto (fun R : ℝ => boxKernelSubset E l R y y' ∅) atTop
      (𝓝 (freeKernel k E l (y - y'))) := by
  set v : Euc k := y - y'
  let F : Euc k → ℝ := fun ξ => gFunc E l ‖ξ‖ * ∏ i : Fin k, Real.cos (v i * ξ i)
  have hF_cont : Continuous F :=
    ((FreeSlab.continuousOn_gFunc hl hE).comp_continuous continuous_norm fun ξ => norm_nonneg ξ).mul
      (continuous_prod_finset Finset.univ _ fun i _ =>
        Real.continuous_cos.comp (continuous_const.mul (PiLp.continuous_apply 2 _ i)))
  have hF_le_g : ∀ ξ : Euc k, |F ξ| ≤ gFunc E l ‖ξ‖ := fun ξ => by
    dsimp only [F]
    rw [abs_mul, abs_of_pos (FreeSlab.gFunc_pos hl hE (norm_nonneg ξ)), Finset.abs_prod]
    exact mul_le_of_le_one_right (FreeSlab.gFunc_pos hl hE (norm_nonneg ξ)).le
      (finset_prod_le_one_nn Finset.univ _ (fun _ _ => abs_nonneg _) fun _ _ => Real.abs_cos_le_one _)
  have hF_int : Integrable F :=
    Integrable.mono' (freeKernel_integrable_gFunc hl hE) hF_cont.aestronglyMeasurable
      (Eventually.of_forall fun ξ => by simpa [Real.norm_eq_abs] using hF_le_g ξ)
  -- Express `boxKernelSubset ... ∅` as `π⁻¹^k * ∑' j, δ^k * F(gridPt R j)`
  have hrew_empty : ∀ {R : ℝ}, 0 < R →
      boxKernelSubset E l R y y' ∅ =
        Real.pi⁻¹ ^ k * ∑' j : Fin k → ℕ, (Real.pi / (2 * R)) ^ k * F (gridPt R j) := by
    intro R hR
    unfold boxKernelSubset
    rw [← tsum_mul_left]
    refine tsum_congr fun j => ?_
    have hcoeff : Real.pi⁻¹ ^ k * (Real.pi / (2 * R)) ^ k = (2 * R)⁻¹ ^ k := by
      rw [← mul_pow]; congr 1; field_simp [Real.pi_ne_zero, hR.ne']
    have hprod : ∏ i ∈ (∅ : Finset (Fin k))ᶜ, Real.cos (gridPt R j i * (y i - y' i)) =
        ∏ i : Fin k, Real.cos (v i * gridPt R j i) := by
      rw [Finset.compl_empty]
      refine Finset.prod_congr rfl fun i _ => ?_
      change Real.cos (gridPt R j i * (y i - y' i)) = Real.cos ((y i - y' i) * gridPt R j i)
      rw [mul_comm]
    simp only [Finset.prod_empty, mul_one, hprod]
    dsimp only [F]
    rw [← mul_assoc, ← mul_assoc, hcoeff]
  rw [freeKernel_eq_posOrthant_integral hl hE v]
  -- It suffices to show `∑' j, δ^k * F(gridPt R j) → ∫ in posOrthant k, F`
  suffices hmain : Tendsto
      (fun R : ℝ => ∑' j : Fin k → ℕ, (Real.pi / (2 * R)) ^ k * F (gridPt R j))
      atTop (𝓝 (∫ ξ in posOrthant k, F ξ)) by
    have hmul := hmain.const_mul (Real.pi⁻¹ ^ k)
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    exact (hrew_empty hR).symm
  -- Prove convergence by ε/3 split into interior `‖gridPt R j‖ ≤ M` and tail `M < ‖gridPt R j‖`
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨B, hB_pos, hB⟩ := grid_gFunc_summable_tail (k := k) hl hE
  obtain ⟨C, hC_pos, hC⟩ := FreeSlab.gFunc_exp_decay hl hE
  have hint_exp4 : Integrable (fun ξ : Euc k => Real.exp (-(l / 4) * ‖ξ‖)) :=
    integrable_exp_neg_norm (by positivity : 0 < l / 4)
  set I_exp4 : ℝ := ∫ ξ : Euc k, Real.exp (-(l / 4) * ‖ξ‖)
  have hI_exp4_nn : 0 ≤ I_exp4 := integral_nonneg fun _ => (Real.exp_pos _).le
  -- Choose M ≥ k + 1 large enough that both discrete tail and integral tail are < ε / 3
  have hlim_disc : Tendsto (fun M : ℝ => Real.pi ^ k * B * Real.exp (-(l / 4) * M)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun M : ℝ => -(l / 4) * M) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith : -(l / 4) < 0) tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (Real.pi ^ k * B)
  have hlim_cont : Tendsto (fun M : ℝ => C * I_exp4 * Real.exp (-(l / 4) * (M - ((k : ℝ) + 1))))
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun M : ℝ => M - ((k : ℝ) + 1)) atTop atTop :=
      tendsto_id.atTop_add tendsto_const_nhds
    have h1 : Tendsto (fun M : ℝ => -(l / 4) * (M - ((k : ℝ) + 1))) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith : -(l / 4) < 0) h0
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (C * I_exp4)
  have hev_M : ∀ᶠ M : ℝ in atTop,
      ((k : ℝ) + 1) ≤ M ∧
        Real.pi ^ k * B * Real.exp (-(l / 4) * M) < ε / 3 ∧
        C * I_exp4 * Real.exp (-(l / 4) * (M - ((k : ℝ) + 1))) < ε / 3 := by
    filter_upwards [eventually_ge_atTop ((k : ℝ) + 1),
      hlim_disc.eventually (Metric.ball_mem_nhds 0 (show 0 < ε / 3 by positivity)),
      hlim_cont.eventually (Metric.ball_mem_nhds 0 (show 0 < ε / 3 by positivity))] with M hM h1 h2
    refine ⟨hM, ?_, ?_⟩
    · have := Metric.mem_ball.mp h1; rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this; exact this
    · have := Metric.mem_ball.mp h2; rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this; exact this
  obtain ⟨M, hM_ge, hM_disc, hM_cont⟩ := hev_M.exists
  have hM_nn : 0 ≤ M := by linarith [Nat.cast_nonneg (α := ℝ) k]
  -- Uniform continuity of F on closedBall 0 M
  set V_M : ℝ := (volume (Metric.closedBall (0 : Euc k) M)).toReal
  have hVM_nn : 0 ≤ V_M := ENNReal.toReal_nonneg
  set η : ℝ := ε / (3 * (V_M + 1))
  have hη_pos : 0 < η := by positivity
  have huc : UniformContinuousOn F (Metric.closedBall (0 : Euc k) M) :=
    (isCompact_closedBall (0 : Euc k) M).uniformContinuousOn_of_continuous hF_cont.continuousOn
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.uniformContinuousOn_iff.mp huc η hη_pos
  -- Choose R₀ so that δ = π / (2 R) ≤ 1 and (k + 1) * δ < r₀
  set R₀ : ℝ := max (Real.pi / 2) (Real.pi * ((k : ℝ) + 1) / r₀ + 1)
  refine ⟨R₀, fun R hR_ge => ?_⟩
  have hR_pos : 0 < R := lt_of_lt_of_le (by positivity : 0 < Real.pi / 2)
    ((le_max_left _ _).trans hR_ge)
  set δ : ℝ := Real.pi / (2 * R)
  have hδ_pos : 0 < δ := by positivity
  have hδ_le1 : δ ≤ 1 := by
    have h1 : Real.pi / 2 ≤ R := (le_max_left _ _).trans hR_ge
    dsimp only [δ]
    rw [div_le_one (by positivity)]
    linarith
  have hδ_small : ((k : ℝ) + 1) * δ < r₀ := by
    have h1 : Real.pi * ((k : ℝ) + 1) / r₀ < R := by
      have := (le_max_right (Real.pi / 2) (Real.pi * ((k : ℝ) + 1) / r₀ + 1)).trans hR_ge
      linarith
    have h2 : Real.pi * ((k : ℝ) + 1) < R * r₀ := (div_lt_iff₀ hr₀_pos).mp h1
    dsimp only [δ]
    rw [show ((k : ℝ) + 1) * (Real.pi / (2 * R)) = Real.pi * ((k : ℝ) + 1) / (2 * R) by ring,
      div_lt_iff₀ (by positivity)]
    nlinarith [hr₀_pos]
  -- Decompose ∫_{posOrthant} F = ∑' j, ∫_{gridCell δ j} F
  have hF_orth_int : IntegrableOn F (posOrthant k) := hF_int.integrableOn
  have hint_split : ∫ ξ in posOrthant k, F ξ = ∑' j : Fin k → ℕ, ∫ ξ in gridCell δ j, F ξ := by
    rw [← iUnion_gridCell_eq_posOrthant hδ_pos]
    exact MeasureTheory.integral_iUnion (fun j => measurableSet_gridCell δ j)
      (pairwise_disjoint_gridCell hδ_pos)
      (by rwa [iUnion_gridCell_eq_posOrthant hδ_pos])
  -- Summability of both discrete and continuous cell series
  obtain ⟨hsum_g, htail_g⟩ := hB M hM_nn hR_pos
  have hsum_disc : Summable (fun j : Fin k → ℕ => δ ^ k * F (gridPt R j)) := by
    refine Summable.of_norm_bounded (hsum_g.mul_left (Real.pi ^ k)) fun j => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hδ_pos k)]
    have hδ_le : δ ^ k ≤ Real.pi ^ k * (1 / R) ^ k := by
      rw [← mul_pow]; refine pow_le_pow_left₀ hδ_pos.le ?_ k
      dsimp only [δ]; rw [mul_one_div]; exact div_le_div_of_nonneg_left Real.pi_pos.le hR_pos (by linarith)
    calc δ ^ k * |F (gridPt R j)|
        ≤ (Real.pi ^ k * (1 / R) ^ k) * gFunc E l ‖gridPt R j‖ :=
          mul_le_mul hδ_le (hF_le_g _) (abs_nonneg _) (by positivity)
      _ = Real.pi ^ k * ((1 / R) ^ k * gFunc E l ‖gridPt R j‖) := by ring
  have hsum_cell : Summable (fun j : Fin k → ℕ => ∫ ξ in gridCell δ j, F ξ) := by
    refine Summable.of_norm_bounded ?_ (fun j => MeasureTheory.norm_integral_le_integral_norm _)
    have hnorm_orth : IntegrableOn (fun ξ => ‖F ξ‖) (posOrthant k) := hF_int.norm.integrableOn
    have h1 := MeasureTheory.hasSum_integral_iUnion (fun j => measurableSet_gridCell δ j)
      (pairwise_disjoint_gridCell hδ_pos)
      (by rwa [iUnion_gridCell_eq_posOrthant hδ_pos])
    exact h1.summable
  have hcell_eq : ∀ j : Fin k → ℕ,
      δ ^ k * F (gridPt R j) - ∫ ξ in gridCell δ j, F ξ =
        ∫ ξ in gridCell δ j, (F (gridPt R j) - F ξ) := fun j => by
    have hconst : ∫ _ξ in gridCell δ j, F (gridPt R j) = δ ^ k * F (gridPt R j) := by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul,
        Measure.real, volume_gridCell hδ_pos j, ENNReal.toReal_ofReal (pow_nonneg hδ_pos.le k)]
    rw [← hconst, ← integral_sub (integrableOn_const (by rw [volume_gridCell hδ_pos j]; exact ENNReal.ofReal_ne_top))
      hF_int.integrableOn]
  -- Bound the difference cell-by-cell
  have hdiff_sum :
      (∑' j : Fin k → ℕ, δ ^ k * F (gridPt R j)) - ∫ ξ in posOrthant k, F ξ =
        ∑' j : Fin k → ℕ, ∫ ξ in gridCell δ j, (F (gridPt R j) - F ξ) := by
    rw [hint_split, ← hsum_disc.tsum_sub hsum_cell]
    exact tsum_congr hcell_eq
  -- Define the three nonnegative dominating series: interior, discrete tail, continuous tail
  let d_in : (Fin k → ℕ) → ℝ := fun j => if ‖gridPt R j‖ ≤ M then η * δ ^ k else 0
  let d_dt : (Fin k → ℕ) → ℝ := fun j =>
    if M < ‖gridPt R j‖ then Real.pi ^ k * ((1 / R) ^ k * gFunc E l ‖gridPt R j‖) else 0
  let d_ct : (Fin k → ℕ) → ℝ := fun j =>
    if M < ‖gridPt R j‖ then ∫ ξ in gridCell δ j, gFunc E l ‖ξ‖ else 0
  have hd_in_sum : Summable d_in := by
    have h1 := (sum_delta_pow_le_volume_closedBall (k := k) hR_pos hM_nn).1.mul_left η
    refine h1.congr fun j => ?_
    dsimp only [d_in]; split_ifs <;> ring
  have hd_dt_sum : Summable d_dt :=
    Summable.of_nonneg_of_le (fun j => by
      dsimp only [d_dt]; split_ifs
      · exact mul_nonneg (by positivity) (mul_nonneg (by positivity)
          (FreeSlab.gFunc_pos hl hE (norm_nonneg _)).le)
      · exact le_rfl)
      (fun j => by
        dsimp only [d_dt]; split_ifs
        · exact le_rfl
        · exact mul_nonneg (by positivity) (mul_nonneg (by positivity)
            (FreeSlab.gFunc_pos hl hE (norm_nonneg _)).le))
      (hsum_g.mul_left (Real.pi ^ k))
  have hsum_gcell : Summable (fun j : Fin k → ℕ => ∫ ξ in gridCell δ j, gFunc E l ‖ξ‖) := by
    have h1 := MeasureTheory.hasSum_integral_iUnion (f := fun ξ : Euc k => gFunc E l ‖ξ‖)
      (fun j => measurableSet_gridCell δ j)
      (pairwise_disjoint_gridCell hδ_pos)
      (by rw [iUnion_gridCell_eq_posOrthant (k := k) hδ_pos]; exact (freeKernel_integrable_gFunc hl hE).integrableOn)
    exact h1.summable
  have hd_ct_sum : Summable d_ct :=
    Summable.of_nonneg_of_le
      (fun j => by
        dsimp only [d_ct]; split_ifs
        · exact integral_nonneg fun _ => (FreeSlab.gFunc_pos hl hE (norm_nonneg _)).le
        · exact le_rfl)
      (fun j => by
        dsimp only [d_ct]; split_ifs
        · exact le_rfl
        · exact integral_nonneg fun _ => (FreeSlab.gFunc_pos hl hE (norm_nonneg _)).le)
      hsum_gcell
  have hcell_bound : ∀ j : Fin k → ℕ,
      ‖∫ ξ in gridCell δ j, (F (gridPt R j) - F ξ)‖ ≤ d_in j + d_dt j + d_ct j := by
    intro j
    by_cases hle : ‖gridPt R j‖ ≤ M
    · have hnotgt : ¬ M < ‖gridPt R j‖ := not_lt.mpr hle
      simp only [d_in, d_dt, d_ct, hle, hnotgt, ↓reduceIte, add_zero]
      have hfin : volume (gridCell δ j) ≠ ⊤ := by
        rw [volume_gridCell hδ_pos j]; exact ENNReal.ofReal_ne_top
      calc ‖∫ ξ in gridCell δ j, (F (gridPt R j) - F ξ)‖
          ≤ ∫ ξ in gridCell δ j, ‖F (gridPt R j) - F ξ‖ :=
            MeasureTheory.norm_integral_le_integral_norm _
        _ ≤ ∫ _ξ in gridCell δ j, η := by
            refine setIntegral_mono_on
              ((integrableOn_const hfin).sub hF_int.integrableOn).norm
              (integrableOn_const hfin) (measurableSet_gridCell δ j) fun ξ hξ => ?_
            have hξ_ball : ξ ∈ Metric.closedBall (0 : Euc k) M := by
              rw [Metric.mem_closedBall, dist_zero_right]
              exact (norm_le_gridPt_of_mem_gridCell hR_pos hξ).trans hle
            have hpt_ball : gridPt R j ∈ Metric.closedBall (0 : Euc k) M := by
              rw [Metric.mem_closedBall, dist_zero_right]; exact hle
            have hdist : dist (gridPt R j) ξ < r₀ := by
              rw [dist_comm, dist_eq_norm]
              exact (norm_sub_gridPt_le_of_mem_gridCell hR_pos hξ).trans_lt hδ_small
            have hclose := hr₀ (gridPt R j) hpt_ball ξ hξ_ball hdist
            rw [Real.dist_eq] at hclose
            exact (by simpa [Real.norm_eq_abs] using hclose.le)
        _ = η * δ ^ k := by
            rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real,
              volume_gridCell hδ_pos j, ENNReal.toReal_ofReal (pow_nonneg hδ_pos.le k), mul_comm]
    · have hgt : M < ‖gridPt R j‖ := lt_of_not_ge hle
      simp only [d_in, d_dt, d_ct, hle, hgt, ↓reduceIte, zero_add]
      rw [← hcell_eq j, Real.norm_eq_abs]
      have hδ_le : δ ^ k ≤ Real.pi ^ k * (1 / R) ^ k := by
        rw [← mul_pow]; refine pow_le_pow_left₀ hδ_pos.le ?_ k
        dsimp only [δ]; rw [mul_one_div]
        exact div_le_div_of_nonneg_left Real.pi_pos.le hR_pos (by linarith)
      have h1 : |δ ^ k * F (gridPt R j)| ≤ Real.pi ^ k * ((1 / R) ^ k * gFunc E l ‖gridPt R j‖) := by
        rw [abs_mul, abs_of_pos (pow_pos hδ_pos k)]
        calc δ ^ k * |F (gridPt R j)|
            ≤ (Real.pi ^ k * (1 / R) ^ k) * gFunc E l ‖gridPt R j‖ :=
              mul_le_mul hδ_le (hF_le_g _) (abs_nonneg _) (by positivity)
          _ = Real.pi ^ k * ((1 / R) ^ k * gFunc E l ‖gridPt R j‖) := by ring
      have h2 : |∫ ξ in gridCell δ j, F ξ| ≤ ∫ ξ in gridCell δ j, gFunc E l ‖ξ‖ := by
        calc |∫ ξ in gridCell δ j, F ξ|
            = ‖∫ ξ in gridCell δ j, F ξ‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∫ ξ in gridCell δ j, ‖F ξ‖ := MeasureTheory.norm_integral_le_integral_norm _
          _ ≤ ∫ ξ in gridCell δ j, gFunc E l ‖ξ‖ :=
              setIntegral_mono_on hF_int.norm.integrableOn
                (freeKernel_integrable_gFunc hl hE).integrableOn
                (measurableSet_gridCell δ j) fun ξ _ => by simpa [Real.norm_eq_abs] using hF_le_g ξ
      exact (abs_sub _ _).trans (add_le_add h1 h2)
  -- Bound each of the three sums
  have hsum_in_le : ∑' j : Fin k → ℕ, d_in j < ε / 3 := by
    have hrew : (∑' j : Fin k → ℕ, d_in j) =
        η * ∑' j : Fin k → ℕ, (if ‖gridPt R j‖ ≤ M then δ ^ k else 0) := by
      rw [← tsum_mul_left]; refine tsum_congr fun j => ?_; dsimp only [d_in]; split_ifs <;> ring
    rw [hrew]
    have hvol := (sum_delta_pow_le_volume_closedBall (k := k) hR_pos hM_nn).2
    calc η * ∑' j : Fin k → ℕ, (if ‖gridPt R j‖ ≤ M then δ ^ k else 0)
        ≤ η * V_M := mul_le_mul_of_nonneg_left hvol hη_pos.le
      _ < η * (V_M + 1) := mul_lt_mul_of_pos_left (by linarith) hη_pos
      _ = ε / 3 := by dsimp only [η]; field_simp [show V_M + 1 ≠ 0 by linarith]
  have hsum_dt_le : ∑' j : Fin k → ℕ, d_dt j < ε / 3 := by
    have hrew : (∑' j : Fin k → ℕ, d_dt j) =
        Real.pi ^ k * ∑' j : Fin k → ℕ,
          (if M < ‖gridPt R j‖ then (1 / R) ^ k * gFunc E l ‖gridPt R j‖ else 0) := by
      rw [← tsum_mul_left]; refine tsum_congr fun j => ?_; dsimp only [d_dt]; split_ifs <;> ring
    rw [hrew]
    calc Real.pi ^ k * ∑' j : Fin k → ℕ,
            (if M < ‖gridPt R j‖ then (1 / R) ^ k * gFunc E l ‖gridPt R j‖ else 0)
        ≤ Real.pi ^ k * (B * Real.exp (-(l / 4) * M)) :=
          mul_le_mul_of_nonneg_left htail_g (by positivity)
      _ = Real.pi ^ k * B * Real.exp (-(l / 4) * M) := by ring
      _ < ε / 3 := hM_disc
  have hsum_ct_le : ∑' j : Fin k → ℕ, d_ct j < ε / 3 := by
    let U_out : (Fin k → ℕ) → Set (Euc k) := fun j => if M < ‖gridPt R j‖ then gridCell δ j else ∅
    have hU_meas : ∀ j, MeasurableSet (U_out j) := fun j => by
      dsimp only [U_out]; split_ifs
      · exact measurableSet_gridCell δ j
      · exact MeasurableSet.empty
    have hU_disj : Pairwise fun j₁ j₂ => Disjoint (U_out j₁) (U_out j₂) := fun j₁ j₂ hne => by
      dsimp only [U_out]; split_ifs
      · exact pairwise_disjoint_gridCell hδ_pos hne
      · exact disjoint_empty _
      · exact empty_disjoint _
      · exact disjoint_empty _
    have hU_sub : ∀ j, U_out j ⊆ {ξ : Euc k | M - ((k : ℝ) + 1) < ‖ξ‖} := fun j ξ hξ => by
      dsimp only [U_out] at hξ
      split_ifs at hξ with hgt
      · have htri : ‖gridPt R j‖ ≤ ‖ξ‖ + ‖ξ - gridPt R j‖ := by
          simpa [sub_sub_cancel] using norm_sub_le ξ (ξ - gridPt R j)
        have hsub := norm_sub_gridPt_le_of_mem_gridCell hR_pos hξ
        have hstep : ((k : ℝ) + 1) * δ ≤ ((k : ℝ) + 1) := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
        show M - ((k : ℝ) + 1) < ‖ξ‖
        linarith
      · exact False.elim hξ
    have hd_ct_eq : ∀ j, d_ct j = ∫ ξ in U_out j, gFunc E l ‖ξ‖ := fun j => by
      dsimp only [d_ct, U_out]; split_ifs <;> simp
    simp_rw [hd_ct_eq]
    rw [← MeasureTheory.integral_iUnion hU_meas hU_disj
      (freeKernel_integrable_gFunc hl hE).integrableOn]
    have hle_tail_int :
        ∫ ξ in (⋃ j, U_out j), gFunc E l ‖ξ‖ ≤
          ∫ ξ : Euc k, C * Real.exp (-(l / 4) * (M - ((k : ℝ) + 1))) *
            Real.exp (-(l / 4) * ‖ξ‖) := by
      have hsub_all : (⋃ j, U_out j) ⊆ {ξ : Euc k | M - ((k : ℝ) + 1) < ‖ξ‖} :=
        Set.iUnion_subset hU_sub
      calc ∫ ξ in (⋃ j, U_out j), gFunc E l ‖ξ‖
          ≤ ∫ ξ in (⋃ j, U_out j),
              C * Real.exp (-(l / 4) * (M - ((k : ℝ) + 1))) * Real.exp (-(l / 4) * ‖ξ‖) := by
            refine setIntegral_mono_on (freeKernel_integrable_gFunc hl hE).integrableOn
              (hint_exp4.const_mul _).integrableOn (MeasurableSet.iUnion hU_meas) fun ξ hξ => ?_
            have hξ_gt : M - ((k : ℝ) + 1) < ‖ξ‖ := hsub_all hξ
            have h1 := hC ‖ξ‖ (norm_nonneg ξ)
            have hsplit : Real.exp (-(l / 2) * ‖ξ‖) =
                Real.exp (-(l / 4) * ‖ξ‖) * Real.exp (-(l / 4) * ‖ξ‖) := by
              rw [← Real.exp_add]; congr 1; ring
            have h2 : Real.exp (-(l / 4) * ‖ξ‖) ≤ Real.exp (-(l / 4) * (M - ((k : ℝ) + 1))) :=
              Real.exp_le_exp.mpr (by nlinarith)
            calc gFunc E l ‖ξ‖
                ≤ C * Real.exp (-(l / 2) * ‖ξ‖) := h1
              _ = C * (Real.exp (-(l / 4) * ‖ξ‖) * Real.exp (-(l / 4) * ‖ξ‖)) := by rw [hsplit]
              _ ≤ C * (Real.exp (-(l / 4) * (M - ((k : ℝ) + 1))) * Real.exp (-(l / 4) * ‖ξ‖)) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le) hC_pos.le
              _ = C * Real.exp (-(l / 4) * (M - ((k : ℝ) + 1))) * Real.exp (-(l / 4) * ‖ξ‖) := by
                  ring
        _ ≤ ∫ ξ : Euc k,
              C * Real.exp (-(l / 4) * (M - ((k : ℝ) + 1))) * Real.exp (-(l / 4) * ‖ξ‖) :=
            setIntegral_le_integral (hint_exp4.const_mul _)
              (Eventually.of_forall fun _ => by positivity)
    rw [integral_const_mul] at hle_tail_int
    calc ∫ ξ in (⋃ j, U_out j), gFunc E l ‖ξ‖
        ≤ C * Real.exp (-(l / 4) * (M - ((k : ℝ) + 1))) * I_exp4 := hle_tail_int
      _ = C * I_exp4 * Real.exp (-(l / 4) * (M - ((k : ℝ) + 1))) := by ring
      _ < ε / 3 := hM_cont
  -- Combine all three bounds
  rw [Real.dist_eq, hdiff_sum]
  have hsum_norm_diff : Summable (fun j : Fin k → ℕ =>
      ‖∫ ξ in gridCell δ j, (F (gridPt R j) - F ξ)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hcell_bound
      ((hd_in_sum.add hd_dt_sum).add hd_ct_sum)
  calc |∑' j : Fin k → ℕ, ∫ ξ in gridCell δ j, (F (gridPt R j) - F ξ)|
      = ‖∑' j : Fin k → ℕ, ∫ ξ in gridCell δ j, (F (gridPt R j) - F ξ)‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∑' j : Fin k → ℕ, ‖∫ ξ in gridCell δ j, (F (gridPt R j) - F ξ)‖ :=
        norm_tsum_le_tsum_norm hsum_norm_diff
    _ ≤ ∑' j : Fin k → ℕ, (d_in j + d_dt j + d_ct j) :=
        Summable.tsum_le_tsum hcell_bound hsum_norm_diff ((hd_in_sum.add hd_dt_sum).add hd_ct_sum)
    _ = (∑' j : Fin k → ℕ, d_in j) + (∑' j : Fin k → ℕ, d_dt j) + (∑' j : Fin k → ℕ, d_ct j) := by
        rw [(hd_in_sum.add hd_dt_sum).tsum_add hd_ct_sum, hd_in_sum.tsum_add hd_dt_sum]
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-- Pairing equivalence splitting coordinate `i₀` into `(2 m, 2 m + 1)`. -/
private def pairCoordEquiv {k : ℕ} (i₀ : Fin k) : ((Fin k → ℕ) × Bool) ≃ (Fin k → ℕ) where
  toFun p := Function.update p.1 i₀ (2 * p.1 i₀ + if p.2 then 1 else 0)
  invFun j := (Function.update j i₀ (j i₀ / 2), decide (j i₀ % 2 = 1))
  left_inv := fun ⟨m, b⟩ => by
    ext
    · rename_i i
      by_cases hi : i = i₀
      · subst hi
        cases b
        · simp
        · simp; omega
      · simp [hi]
    · simp only [Function.update_self]
      cases b <;> simp
  right_inv := fun j => by
    ext i
    by_cases hi : i = i₀
    · subst hi
      simp only [Function.update_self]
      by_cases hmod : j i % 2 = 1
      · simp [hmod]; omega
      · simp [hmod]; omega
    · simp [hi]

/-- Vanishing of every oscillating `s ≠ ∅` term as `R → ∞` by adjacent-pair cancellation. -/
private lemma tendsto_boxKernelSubset_nonempty {k : ℕ} {E l : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) (y y' : Euc k)
    {s : Finset (Fin k)} (hs : s.Nonempty) :
    Tendsto (fun R : ℝ => boxKernelSubset E l R y y' s) atTop (𝓝 0) := by
  obtain ⟨i₀, hi₀⟩ := hs
  let Φ : Euc k → ℝ := fun ξ =>
    gFunc E l ‖ξ‖ *
      (∏ i ∈ s, Real.cos (ξ i * (y i + y' i))) *
      (∏ i ∈ sᶜ, Real.cos (ξ i * (y i - y' i)))
  have hΦ_cont : Continuous Φ :=
    (((FreeSlab.continuousOn_gFunc hl hE).comp_continuous continuous_norm fun ξ => norm_nonneg ξ).mul
      (continuous_prod_finset s _ fun i _ =>
        Real.continuous_cos.comp ((PiLp.continuous_apply 2 _ i).mul continuous_const))).mul
      (continuous_prod_finset sᶜ _ fun i _ =>
        Real.continuous_cos.comp ((PiLp.continuous_apply 2 _ i).mul continuous_const))
  have hΦ_le_g : ∀ ξ : Euc k, |Φ ξ| ≤ gFunc E l ‖ξ‖ := fun ξ => by
    dsimp only [Φ]
    rw [abs_mul, abs_mul, abs_of_pos (FreeSlab.gFunc_pos hl hE (norm_nonneg ξ)),
      Finset.abs_prod, Finset.abs_prod]
    have h1 : ∏ i ∈ s, |Real.cos (ξ i * (y i + y' i))| ≤ 1 :=
      finset_prod_le_one_nn s _ (fun _ _ => abs_nonneg _) fun _ _ => Real.abs_cos_le_one _
    have h2 : ∏ i ∈ sᶜ, |Real.cos (ξ i * (y i - y' i))| ≤ 1 :=
      finset_prod_le_one_nn sᶜ _ (fun _ _ => abs_nonneg _) fun _ _ => Real.abs_cos_le_one _
    calc gFunc E l ‖ξ‖ * (∏ i ∈ s, |Real.cos (ξ i * (y i + y' i))|) *
          (∏ i ∈ sᶜ, |Real.cos (ξ i * (y i - y' i))|)
        ≤ gFunc E l ‖ξ‖ * 1 * 1 := by
          have hg := (FreeSlab.gFunc_pos hl hE (norm_nonneg ξ)).le
          gcongr
      _ = gFunc E l ‖ξ‖ := by ring
  let sgnOther : (Fin k → ℕ) → ℝ := fun j => ∏ i ∈ s.erase i₀, (-1 : ℝ) ^ (j i)
  have hsgn_abs : ∀ j, |sgnOther j| = 1 := fun j => by
    dsimp only [sgnOther]
    rw [Finset.abs_prod]
    exact Finset.prod_eq_one fun i _ => by rw [abs_pow, abs_neg, abs_one, one_pow]
  let jEven : (Fin k → ℕ) → (Fin k → ℕ) := fun m => Function.update m i₀ (2 * m i₀)
  let jOdd : (Fin k → ℕ) → (Fin k → ℕ) := fun m => Function.update m i₀ (2 * m i₀ + 1)
  have hjEven_inj : Function.Injective jEven := fun m₁ m₂ h => by
    have h0 := congr_fun h i₀
    simp only [jEven, Function.update_self] at h0
    ext i
    by_cases hi : i = i₀
    · subst hi; omega
    · have hi' := congr_fun h i
      simpa [jEven, hi] using hi'
  have hjOdd_inj : Function.Injective jOdd := fun m₁ m₂ h => by
    have h0 := congr_fun h i₀
    simp only [jOdd, Function.update_self] at h0
    ext i
    by_cases hi : i = i₀
    · subst hi; omega
    · have hi' := congr_fun h i
      simpa [jOdd, hi] using hi'
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨B, hB_pos, hB⟩ := grid_gFunc_summable_tail (k := k) hl hE
  -- Choose M ≥ 0 large enough that 2 * B * exp(-(l/4) * M) < ε / 2
  have hlim_tail : Tendsto (fun M : ℝ => 2 * B * Real.exp (-(l / 4) * M)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun M : ℝ => -(l / 4) * M) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith : -(l / 4) < 0) tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (2 * B)
  have hev_M : ∀ᶠ M : ℝ in atTop,
      (0 : ℝ) ≤ M ∧ 2 * B * Real.exp (-(l / 4) * M) < ε / 2 := by
    filter_upwards [eventually_ge_atTop (0 : ℝ),
      hlim_tail.eventually (Metric.ball_mem_nhds 0 (show 0 < ε / 2 by positivity))] with M hM h1
    have h1' := Metric.mem_ball.mp h1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1'
    exact ⟨hM, h1'⟩
  obtain ⟨M, hM_nn, hM_tail⟩ := hev_M.exists
  set V_M : ℝ := (volume (Metric.closedBall (0 : Euc k) M)).toReal
  have hVM_nn : 0 ≤ V_M := ENNReal.toReal_nonneg
  set η : ℝ := ε / (2 * (Real.pi⁻¹ ^ k * V_M + 1))
  have hη_pos : 0 < η := by positivity
  have huc : UniformContinuousOn Φ (Metric.closedBall (0 : Euc k) (M + 1)) :=
    (isCompact_closedBall (0 : Euc k) (M + 1)).uniformContinuousOn_of_continuous hΦ_cont.continuousOn
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.uniformContinuousOn_iff.mp huc η hη_pos
  set R₀ : ℝ := max (Real.pi / 2) (Real.pi / r₀ + 1)
  refine ⟨R₀, fun R hR_ge => ?_⟩
  have hR_pos : 0 < R := lt_of_lt_of_le (by positivity : 0 < Real.pi / 2)
    ((le_max_left _ _).trans hR_ge)
  set δ : ℝ := Real.pi / (2 * R)
  have hδ_pos : 0 < δ := by positivity
  have hδ_le1 : δ ≤ 1 := by
    have h1 : Real.pi / 2 ≤ R := (le_max_left _ _).trans hR_ge
    dsimp only [δ]; rw [div_le_one (by positivity)]; linarith
  have hδ_lt_r0 : δ < r₀ := by
    have h1 : Real.pi / r₀ < R := by
      have := (le_max_right (Real.pi / 2) (Real.pi / r₀ + 1)).trans hR_ge; linarith
    have h2 : Real.pi < R * r₀ := (div_lt_iff₀ hr₀_pos).mp h1
    dsimp only [δ]; rw [div_lt_iff₀ (by positivity)]; nlinarith
  obtain ⟨hsum_g, htail_g⟩ := hB M hM_nn hR_pos
  -- Rewrite `boxKernelSubset E l R y y' s` using the pairing equivalence
  let term : (Fin k → ℕ) → ℝ := fun j =>
    (2 * R)⁻¹ ^ k * gFunc E l ‖gridPt R j‖ *
      (∏ i ∈ s, (-1 : ℝ) ^ (j i) * Real.cos (gridPt R j i * (y i + y' i))) *
      (∏ i ∈ sᶜ, Real.cos (gridPt R j i * (y i - y' i)))
  have hterm_rew : ∀ j : Fin k → ℕ,
      term j = (2 * R)⁻¹ ^ k * (-1 : ℝ) ^ (j i₀) * sgnOther j * Φ (gridPt R j) := fun j => by
    dsimp only [term, sgnOther, Φ]
    rw [Finset.prod_mul_distrib, ← Finset.mul_prod_erase s _ hi₀]
    ring
  have hterm_norm : ∀ j : Fin k → ℕ, ‖term j‖ ≤ (1 / R) ^ k * gFunc E l ‖gridPt R j‖ := fun j => by
    rw [hterm_rew j, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_pos (by positivity : 0 < (2 * R)⁻¹ ^ k),
      abs_pow, abs_neg, abs_one, one_pow, mul_one, hsgn_abs j, mul_one]
    have h2R : (2 * R)⁻¹ ^ k ≤ (1 / R) ^ k := by
      refine pow_le_pow_left₀ (by positivity) ?_ k
      rw [one_div]; exact inv_anti₀ hR_pos (by linarith)
    exact mul_le_mul h2R (hΦ_le_g _) (abs_nonneg _) (by positivity)
  have hterm_sum : Summable term := Summable.of_norm_bounded hsum_g hterm_norm
  have hpair_eq : boxKernelSubset E l R y y' s =
      ∑' m : Fin k → ℕ, (term (jEven m) + term (jOdd m)) := by
    change ∑' j : Fin k → ℕ, term j = _
    rw [← (pairCoordEquiv i₀).tsum_eq]
    have hcomp_sum : Summable (fun p : (Fin k → ℕ) × Bool => term (pairCoordEquiv i₀ p)) :=
      (pairCoordEquiv i₀).summable_iff.mpr hterm_sum
    have hsum_even : Summable (fun m : Fin k → ℕ => term (jEven m)) :=
      hterm_sum.comp_injective hjEven_inj
    have hsum_odd : Summable (fun m : Fin k → ℕ => term (jOdd m)) :=
      hterm_sum.comp_injective hjOdd_inj
    have hp_false : ∀ m, pairCoordEquiv i₀ (m, false) = jEven m := fun m => by
      ext i; simp [pairCoordEquiv, jEven]
    have hp_true : ∀ m, pairCoordEquiv i₀ (m, true) = jOdd m := fun m => by
      ext i; simp [pairCoordEquiv, jOdd]
    have htsum_bool : (∑' p : (Fin k → ℕ) × Bool, term (pairCoordEquiv i₀ p)) =
        (∑' m : Fin k → ℕ, term (jEven m)) + (∑' m : Fin k → ℕ, term (jOdd m)) := by
      rw [hcomp_sum.tsum_prod' (fun _ => Summable.of_finite)]
      have hinner : ∀ m : Fin k → ℕ,
          (∑' b : Bool, term (pairCoordEquiv i₀ (m, b))) = term (jEven m) + term (jOdd m) := fun m => by
        rw [tsum_fintype, Fintype.sum_bool, hp_false, hp_true, add_comm]
      simp_rw [hinner]
      exact hsum_even.tsum_add hsum_odd
    rw [htsum_bool, ← hsum_even.tsum_add hsum_odd]
  have hpair_cancel : ∀ m : Fin k → ℕ,
      ‖term (jEven m) + term (jOdd m)‖ ≤
        (2 * R)⁻¹ ^ k * |Φ (gridPt R (jEven m)) - Φ (gridPt R (jOdd m))| := fun m => by
    have hsgn_eq : sgnOther (jOdd m) = sgnOther (jEven m) := by
      dsimp only [sgnOther, jOdd, jEven]
      refine Finset.prod_congr rfl fun i hi => ?_
      have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
      simp [hne]
    have hev_sign : (-1 : ℝ) ^ (jEven m i₀) = 1 := by
      simp [jEven, pow_mul]
    have hodd_sign : (-1 : ℝ) ^ (jOdd m i₀) = -1 := by
      simp [jOdd, pow_succ, pow_mul]
    rw [hterm_rew (jEven m), hterm_rew (jOdd m), hsgn_eq, hev_sign, hodd_sign]
    have halg :
        (2 * R)⁻¹ ^ k * 1 * sgnOther (jEven m) * Φ (gridPt R (jEven m)) +
          (2 * R)⁻¹ ^ k * (-1) * sgnOther (jEven m) * Φ (gridPt R (jOdd m)) =
        (2 * R)⁻¹ ^ k * sgnOther (jEven m) * (Φ (gridPt R (jEven m)) - Φ (gridPt R (jOdd m))) := by
      ring
    rw [halg, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (by positivity : 0 < (2 * R)⁻¹ ^ k), hsgn_abs _, mul_one]
  -- Distance between paired grid points equals δ
  have hpair_dist : ∀ m : Fin k → ℕ, dist (gridPt R (jEven m)) (gridPt R (jOdd m)) = δ := fun m => by
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    have hsum_sq : ∑ i : Fin k, ‖(gridPt R (jEven m) - gridPt R (jOdd m)) i‖ ^ 2 = δ ^ 2 := by
      rw [Finset.sum_eq_single i₀]
      · rw [PiLp.sub_apply, gridPt_apply, gridPt_apply]
        simp only [jEven, jOdd, Function.update_self]
        have hdiff : δ * ((2 * m i₀ + 1 : ℕ) : ℝ) - δ * ((2 * m i₀ + 1 + 1 : ℕ) : ℝ) = -δ := by
          push_cast; ring
        change ‖δ * ((2 * m i₀ + 1 : ℕ) : ℝ) - δ * ((2 * m i₀ + 1 + 1 : ℕ) : ℝ)‖ ^ 2 = δ ^ 2
        rw [hdiff, Real.norm_eq_abs, abs_neg, abs_of_pos hδ_pos]
      · intro i _ hne
        rw [PiLp.sub_apply, gridPt_apply, gridPt_apply]
        simp [jEven, jOdd, hne]
      · intro h; exact False.elim (h (Finset.mem_univ i₀))
    rw [hsum_sq, Real.sqrt_sq hδ_pos.le]
  have hnorm_even_le_odd : ∀ m : Fin k → ℕ, ‖gridPt R (jEven m)‖ ≤ ‖gridPt R (jOdd m)‖ := fun m => by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
    rw [gridPt_apply, gridPt_apply, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (by positivity), abs_of_pos (by positivity)]
    refine pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ?_ hδ_pos.le) 2
    by_cases hi : i = i₀
    · subst hi; simp only [jEven, jOdd, Function.update_self]; norm_cast; omega
    · simp [jEven, jOdd, hi]
  -- Split pairs into interior `‖gridPt R (jEven m)‖ ≤ M` and tail `M < ‖gridPt R (jEven m)‖`
  let p_in : (Fin k → ℕ) → ℝ := fun m =>
    if ‖gridPt R (jEven m)‖ ≤ M then (2 * R)⁻¹ ^ k * η else 0
  let p_tail_e : (Fin k → ℕ) → ℝ := fun m =>
    if M < ‖gridPt R (jEven m)‖ then (1 / R) ^ k * gFunc E l ‖gridPt R (jEven m)‖ else 0
  let p_tail_o : (Fin k → ℕ) → ℝ := fun m =>
    if M < ‖gridPt R (jOdd m)‖ then (1 / R) ^ k * gFunc E l ‖gridPt R (jOdd m)‖ else 0
  have hvol_ball := sum_delta_pow_le_volume_closedBall (k := k) hR_pos hM_nn
  have hp_in_sum : Summable p_in := by
    have hcomp := hvol_ball.1.comp_injective hjEven_inj
    have hrew : p_in = fun m => (Real.pi⁻¹ ^ k * η) *
        (if ‖gridPt R (jEven m)‖ ≤ M then δ ^ k else 0) := by
      ext m; dsimp only [p_in]; split_ifs
      · have hcoeff : Real.pi⁻¹ ^ k * δ ^ k = (2 * R)⁻¹ ^ k := by
          dsimp only [δ]; rw [← mul_pow]; congr 1; field_simp [Real.pi_ne_zero, hR_pos.ne']
        rw [← hcoeff]; ring
      · ring
    rw [hrew]
    exact hcomp.mul_left _
  have htail_all_sum : Summable (fun j : Fin k → ℕ =>
      if M < ‖gridPt R j‖ then (1 / R) ^ k * gFunc E l ‖gridPt R j‖ else 0) :=
    Summable.of_nonneg_of_le (fun j => by
      split_ifs
      · exact mul_nonneg (by positivity) (FreeSlab.gFunc_pos hl hE (norm_nonneg _)).le
      · exact le_rfl)
      (fun j => by
        split_ifs
        · exact le_rfl
        · exact mul_nonneg (by positivity) (FreeSlab.gFunc_pos hl hE (norm_nonneg _)).le)
      hsum_g
  have hp_te_sum : Summable p_tail_e := htail_all_sum.comp_injective hjEven_inj
  have hp_to_sum : Summable p_tail_o := htail_all_sum.comp_injective hjOdd_inj
  have hpair_dom : ∀ m : Fin k → ℕ,
      ‖term (jEven m) + term (jOdd m)‖ ≤ p_in m + p_tail_e m + p_tail_o m := by
    intro m
    by_cases hle : ‖gridPt R (jEven m)‖ ≤ M
    · have hnotgt : ¬ M < ‖gridPt R (jEven m)‖ := not_lt.mpr hle
      have hp_to_nn : 0 ≤ p_tail_o m := by
        dsimp only [p_tail_o]; split_ifs
        · exact mul_nonneg (by positivity) (FreeSlab.gFunc_pos hl hE (norm_nonneg _)).le
        · exact le_rfl
      have hball_e : gridPt R (jEven m) ∈ Metric.closedBall (0 : Euc k) (M + 1) := by
        rw [Metric.mem_closedBall, dist_zero_right]; linarith
      have hball_o : gridPt R (jOdd m) ∈ Metric.closedBall (0 : Euc k) (M + 1) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have htri : ‖gridPt R (jOdd m)‖ ≤ ‖gridPt R (jEven m)‖ +
            dist (gridPt R (jEven m)) (gridPt R (jOdd m)) := by
          rw [dist_comm, dist_eq_norm]
          simpa [add_sub_cancel] using
            norm_add_le (gridPt R (jEven m)) (gridPt R (jOdd m) - gridPt R (jEven m))
        rw [hpair_dist m] at htri
        linarith
      have hclose := hr₀ _ hball_e _ hball_o (by rw [hpair_dist m]; exact hδ_lt_r0)
      rw [Real.dist_eq] at hclose
      calc ‖term (jEven m) + term (jOdd m)‖
          ≤ (2 * R)⁻¹ ^ k * |Φ (gridPt R (jEven m)) - Φ (gridPt R (jOdd m))| := hpair_cancel m
        _ ≤ (2 * R)⁻¹ ^ k * η := mul_le_mul_of_nonneg_left hclose.le (by positivity)
        _ = p_in m := by simp [p_in, hle]
        _ ≤ p_in m + p_tail_e m + p_tail_o m := by
            simp only [p_tail_e, hnotgt, ↓reduceIte, add_zero]; linarith
    · have hgt_e : M < ‖gridPt R (jEven m)‖ := lt_of_not_ge hle
      have hgt_o : M < ‖gridPt R (jOdd m)‖ := lt_of_lt_of_le hgt_e (hnorm_even_le_odd m)
      have h2R : (2 * R)⁻¹ ^ k ≤ (1 / R) ^ k := by
        refine pow_le_pow_left₀ (by positivity) ?_ k
        rw [one_div]; exact inv_anti₀ hR_pos (by linarith)
      simp only [p_in, p_tail_e, p_tail_o, hle, hgt_e, hgt_o, ↓reduceIte, zero_add]
      calc ‖term (jEven m) + term (jOdd m)‖
          ≤ (2 * R)⁻¹ ^ k * |Φ (gridPt R (jEven m)) - Φ (gridPt R (jOdd m))| := hpair_cancel m
        _ ≤ (1 / R) ^ k * (|Φ (gridPt R (jEven m))| + |Φ (gridPt R (jOdd m))|) :=
            mul_le_mul h2R (abs_sub _ _) (abs_nonneg _) (by positivity)
        _ ≤ (1 / R) ^ k * (gFunc E l ‖gridPt R (jEven m)‖ + gFunc E l ‖gridPt R (jOdd m)‖) :=
            mul_le_mul_of_nonneg_left (add_le_add (hΦ_le_g _) (hΦ_le_g _)) (by positivity)
        _ = (1 / R) ^ k * gFunc E l ‖gridPt R (jEven m)‖ +
              (1 / R) ^ k * gFunc E l ‖gridPt R (jOdd m)‖ := by ring
  -- Bound the three sums
  have hsum_in_lt : ∑' m : Fin k → ℕ, p_in m < ε / 2 := by
    have hrew : (∑' m : Fin k → ℕ, p_in m) =
        (Real.pi⁻¹ ^ k * η) * ∑' m : Fin k → ℕ, (if ‖gridPt R (jEven m)‖ ≤ M then δ ^ k else 0) := by
      rw [← tsum_mul_left]; refine tsum_congr fun m => ?_; dsimp only [p_in]; split_ifs
      · have hcoeff : Real.pi⁻¹ ^ k * δ ^ k = (2 * R)⁻¹ ^ k := by
          dsimp only [δ]; rw [← mul_pow]; congr 1; field_simp [Real.pi_ne_zero, hR_pos.ne']
        rw [← hcoeff]; ring
      · ring
    rw [hrew]
    have hsub_le : (∑' m : Fin k → ℕ, if ‖gridPt R (jEven m)‖ ≤ M then δ ^ k else 0) ≤
        ∑' j : Fin k → ℕ, if ‖gridPt R j‖ ≤ M then δ ^ k else 0 :=
      tsum_comp_le_tsum_of_inj' hvol_ball.1 (fun j => by split_ifs <;> positivity) hjEven_inj
    calc (Real.pi⁻¹ ^ k * η) * ∑' m : Fin k → ℕ, (if ‖gridPt R (jEven m)‖ ≤ M then δ ^ k else 0)
        ≤ (Real.pi⁻¹ ^ k * η) * V_M :=
          mul_le_mul_of_nonneg_left (hsub_le.trans hvol_ball.2) (by positivity)
      _ = η * (Real.pi⁻¹ ^ k * V_M) := by ring
      _ < η * (Real.pi⁻¹ ^ k * V_M + 1) := mul_lt_mul_of_pos_left (by linarith) hη_pos
      _ = ε / 2 := by
          dsimp only [η]
          have hden : Real.pi⁻¹ ^ k * V_M + 1 ≠ 0 := by positivity
          field_simp [hden]
  have hsum_te_le : ∑' m : Fin k → ℕ, p_tail_e m ≤ B * Real.exp (-(l / 4) * M) :=
    (tsum_comp_le_tsum_of_inj' htail_all_sum
      (fun j => by
        split_ifs
        · exact mul_nonneg (by positivity) (FreeSlab.gFunc_pos hl hE (norm_nonneg _)).le
        · exact le_rfl) hjEven_inj).trans htail_g
  have hsum_to_le : ∑' m : Fin k → ℕ, p_tail_o m ≤ B * Real.exp (-(l / 4) * M) :=
    (tsum_comp_le_tsum_of_inj' htail_all_sum
      (fun j => by
        split_ifs
        · exact mul_nonneg (by positivity) (FreeSlab.gFunc_pos hl hE (norm_nonneg _)).le
        · exact le_rfl) hjOdd_inj).trans htail_g
  have hsum_norm_pair : Summable (fun m : Fin k → ℕ => ‖term (jEven m) + term (jOdd m)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpair_dom
      ((hp_in_sum.add hp_te_sum).add hp_to_sum)
  rw [Real.dist_eq, sub_zero, hpair_eq]
  calc |∑' m : Fin k → ℕ, (term (jEven m) + term (jOdd m))|
      = ‖∑' m : Fin k → ℕ, (term (jEven m) + term (jOdd m))‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' m : Fin k → ℕ, ‖term (jEven m) + term (jOdd m)‖ :=
        norm_tsum_le_tsum_norm hsum_norm_pair
    _ ≤ ∑' m : Fin k → ℕ, (p_in m + p_tail_e m + p_tail_o m) :=
        Summable.tsum_le_tsum hpair_dom hsum_norm_pair ((hp_in_sum.add hp_te_sum).add hp_to_sum)
    _ = (∑' m : Fin k → ℕ, p_in m) + (∑' m : Fin k → ℕ, p_tail_e m) +
          (∑' m : Fin k → ℕ, p_tail_o m) := by
        rw [(hp_in_sum.add hp_te_sum).tsum_add hp_to_sum, hp_in_sum.tsum_add hp_te_sum]
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := by ring

/-- Pointwise convergence of the finite-box kernel `K_R(y, y')` to `freeKernel k E l (y - y')`. -/
theorem tendsto_boxKernel {k : ℕ} {E l : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) (y y' : Euc k) :
    Tendsto (fun R : ℝ => boxKernel E l R y y') atTop (𝓝 (freeKernel k E l (y - y'))) := by
  have hsum_lim : Tendsto
      (fun R : ℝ => ∑ s : Finset (Fin k), boxKernelSubset E l R y y' s)
      atTop
      (𝓝 (∑ s : Finset (Fin k), if s = ∅ then freeKernel k E l (y - y') else 0)) := by
    refine tendsto_finset_sum' Finset.univ _ _ fun s _ => ?_
    by_cases hs : s = ∅
    · subst hs; simpa using tendsto_boxKernelSubset_empty hl hE y y'
    · simp only [hs, ↓reduceIte]
      exact tendsto_boxKernelSubset_nonempty hl hE y y' (Finset.ne_empty_iff_nonempty.mp hs)
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum_lim
  refine hsum_lim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  exact (boxKernel_eq_sum_subsets hl hE hR y y').symm

/-! ## 6. Dominated convergence and the main theorem `tendsto_box_endPairing_freeKernel` -/

/-- Infinite-box limit of the finite-box spectral end pairing to the free-slab convolution pairing. -/
theorem tendsto_box_endPairing_freeKernel {k : ℕ} (hk : 1 ≤ k) {E l : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2)
    (f g : TestFnPlane k Set.univ) :
    Tendsto
      (fun R : ℝ =>
        ∑' j : Fin k → ℕ,
          gFunc E l (boxFreq (fun _ => -R) (fun _ => R) j) *
            boxCoeff (fun _ => -R) (fun _ => R) f.toFun j *
            boxCoeff (fun _ => -R) (fun _ => R) g.toFun j)
      atTop
      (𝓝 (∫ y : Euc k, g.toFun y * ∫ y' : Euc k, freeKernel k E l (y - y') * f.toFun y')) := by
  have _ := hk
  obtain ⟨M_K, hMK_pos, hMK⟩ := boxKernel_uniform_bound (k := k) hl hE
  have hf_int : Integrable f.toFun := f.contDiff.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  have hg_int : Integrable g.toFun := g.contDiff.continuous.integrable_of_hasCompactSupport g.hasCompactSupport
  -- Compact supports of f and g lie inside openBox (-R) R for R sufficiently large
  obtain ⟨Rf, hRf⟩ := f.hasCompactSupport.isBounded.subset_closedBall (0 : Euc k)
  obtain ⟨Rg, hRg⟩ := g.hasCompactSupport.isBounded.subset_closedBall (0 : Euc k)
  set R_supp : ℝ := max (max Rf Rg) 0 + 1
  have hsub_of_gt : ∀ {R : ℝ}, R_supp ≤ R →
      0 < R ∧
        tsupport f.toFun ⊆ openBox (fun _ => -R) (fun _ => R) ∧
        tsupport g.toFun ⊆ openBox (fun _ => -R) (fun _ => R) := by
    intro R hR
    have hR_pos : 0 < R := by linarith [le_max_right (max Rf Rg) 0]
    refine ⟨hR_pos, ?_, ?_⟩
    · intro y hy i
      have hnorm : ‖y‖ ≤ Rf := by simpa [Metric.mem_closedBall, dist_zero_right] using hRf hy
      have hi : |y i| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y i
      have hRf_lt : Rf < R := by
        linarith [le_max_left Rf Rg, le_max_left (max Rf Rg) 0]
      have hlt : |y i| < R := (hi.trans hnorm).trans_lt hRf_lt
      exact abs_lt.mp hlt
    · intro y hy i
      have hnorm : ‖y‖ ≤ Rg := by simpa [Metric.mem_closedBall, dist_zero_right] using hRg hy
      have hi : |y i| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y i
      have hRg_lt : Rg < R := by
        linarith [le_max_right Rf Rg, le_max_left (max Rf Rg) 0]
      have hlt : |y i| < R := (hi.trans hnorm).trans_lt hRg_lt
      exact abs_lt.mp hlt
  -- Inner integral limit for each fixed y : Euc k
  have hinner_lim : ∀ y : Euc k,
      Tendsto (fun R : ℝ => ∫ y' : Euc k, boxKernel E l R y y' * f.toFun y')
        atTop (𝓝 (∫ y' : Euc k, freeKernel k E l (y - y') * f.toFun y')) := by
    intro y
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun y' : Euc k => M_K * |f.toFun y'|) ?_ ?_ (hf_int.norm.const_mul M_K) ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      exact ((continuous_boxKernel_right hl hE hR y).mul f.contDiff.continuous).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      refine Eventually.of_forall fun y' => ?_
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hMK hR y y') (abs_nonneg _)
    · refine Eventually.of_forall fun y' => ?_
      exact (tendsto_boxKernel hl hE y y').mul_const (f.toFun y')
  -- Outer integral limit by dominated convergence
  have houter_lim :
      Tendsto (fun R : ℝ => ∫ y : Euc k, g.toFun y * ∫ y' : Euc k, boxKernel E l R y y' * f.toFun y')
        atTop
        (𝓝 (∫ y : Euc k, g.toFun y * ∫ y' : Euc k, freeKernel k E l (y - y') * f.toFun y')) := by
    set C_f : ℝ := M_K * ∫ y' : Euc k, |f.toFun y'|
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun y : Euc k => C_f * |g.toFun y|) ?_ ?_ (hg_int.norm.const_mul C_f) ?_
    · filter_upwards [eventually_ge_atTop R_supp] with R hR
      obtain ⟨hR_pos, hf_sub, hg_sub⟩ := hsub_of_gt hR
      exact (g.contDiff.continuous.mul
        (box_endPairing_eq_double_integral hl hE hR_pos f g hf_sub hg_sub).2).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      refine Eventually.of_forall fun y => ?_
      rw [Real.norm_eq_abs, abs_mul, mul_comm C_f]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      calc |∫ y' : Euc k, boxKernel E l R y y' * f.toFun y'|
          = ‖∫ y' : Euc k, boxKernel E l R y y' * f.toFun y'‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ y' : Euc k, ‖boxKernel E l R y y' * f.toFun y'‖ :=
            MeasureTheory.norm_integral_le_integral_norm _
        _ ≤ ∫ y' : Euc k, M_K * |f.toFun y'| := by
            refine integral_mono ?_ (hf_int.norm.const_mul M_K) fun y' => ?_
            · exact (((continuous_boxKernel_right hl hE hR y).mul
                f.contDiff.continuous).integrable_of_hasCompactSupport
                f.hasCompactSupport.mul_left).norm
            · rw [Real.norm_eq_abs, abs_mul]
              exact mul_le_mul_of_nonneg_right (hMK hR y y') (abs_nonneg _)
        _ = C_f := integral_const_mul _ _
    · refine Eventually.of_forall fun y => ?_
      exact (hinner_lim y).const_mul (g.toFun y)
  refine houter_lim.congr' ?_
  filter_upwards [eventually_ge_atTop R_supp] with R hR
  obtain ⟨hR_pos, hf_sub, hg_sub⟩ := hsub_of_gt hR
  exact (box_endPairing_eq_double_integral hl hE hR_pos f g hf_sub hg_sub).1.symm

end SlabTransmission.BoxFreeLimit
end
