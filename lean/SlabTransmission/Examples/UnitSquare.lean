-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SlabTransmission.Defs.Core
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

noncomputable section

namespace SlabTransmission.Examples

/-- Concrete non-vacuous bounded open slab `(-1, 2) × (0, 1) ⊂ ℝ × ℝ¹` of height `l = 1`. -/
def unitSlab : Set (SlabPoint 1) :=
  Set.Ioo (-1 : ℝ) 2 ×ˢ openBox (fun _ : Fin 1 => (0 : ℝ)) (fun _ : Fin 1 => 1)

theorem unitSlab_isOpen : IsOpen unitSlab := by
  refine isOpen_Ioo.prod ?_
  have h : openBox (fun _ : Fin 1 => (0 : ℝ)) (fun _ : Fin 1 => 1) =
      ⋂ i : Fin 1, {y : Euc 1 | (0 : ℝ) < y i ∧ y i < 1} := by
    ext y; simp [openBox]
  rw [h]
  refine isOpen_iInter_of_finite fun i => ?_
  have hcont : Continuous (fun y : Euc 1 => y i) := EuclideanSpace.proj i |>.continuous
  exact (isOpen_lt continuous_const hcont).inter (isOpen_lt hcont continuous_const)

theorem unitSlab_isBoundedOpenSlab : IsBoundedOpenSlab 1 1 unitSlab := by
  refine ⟨unitSlab_isOpen, ?_⟩
  refine (Metric.isBounded_iff_subset_closedBall (0 : SlabPoint 1)).mpr ⟨10, ?_⟩
  rintro ⟨t, y⟩ ⟨⟨ht, hy⟩, _⟩
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
  have ht' : ‖t‖ ≤ 2 := by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hy' : ‖y‖ ≤ 1 := by
    rw [EuclideanSpace.norm_eq]
    have h0 := hy 0
    have habs : |y 0| ≤ 1 := abs_le.mpr ⟨by linarith [h0.1], by linarith [h0.2]⟩
    have hsq : ∑ i : Fin 1, ‖y i‖ ^ 2 ≤ 1 := by
      simp only [Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
      nlinarith [h0.1, h0.2]
    exact (Real.sqrt_le_sqrt hsq).trans_eq Real.sqrt_one
  exact max_le (by linarith) (by linarith)

theorem unitSlab_sectionAt (t : ℝ) (ht : t ∈ Set.Ioo (-1 : ℝ) 2) :
    sectionAt unitSlab t = openBox (fun _ : Fin 1 => (0 : ℝ)) (fun _ : Fin 1 => 1) := by
  ext y; simp [sectionAt, unitSlab, ht]

theorem gFunc_zero_one_zero : gFunc 0 1 0 = 1 := by
  simp [gFunc]

theorem dFunc_zero_one_zero : dFunc 0 1 0 = 1 := by
  simp [dFunc]

theorem hFunc_zero_one_zero : hFunc 0 1 0 = 0 := by
  simp [hFunc]

/-- Concrete witness that `SlabTestFn` (using `ContDiff ℝ ∞`, not `⊤`) is non-vacuous on
`slabInterior 1 unitSlab`. -/
theorem unitSlab_exists_nonzero_testFn :
    ∃ u : SlabTestFn 1 (slabInterior 1 unitSlab), u ≠ 0 := by
  let c₁ : ℝ := 1 / 2
  let c₂ : Euc 1 := WithLp.toLp 2 (fun _ : Fin 1 => (1 / 2 : ℝ))
  let b₁ : ContDiffBump c₁ := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  let b₂ : ContDiffBump c₂ := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  let f : SlabPoint 1 → ℝ := fun p => b₁ p.1 * b₂ p.2
  have hf_cd : ContDiff ℝ (∞ : WithTop ℕ∞) f :=
    (b₁.contDiff.comp contDiff_fst).mul (b₂.contDiff.comp contDiff_snd)
  have hf_supp : tsupport f ⊆ Metric.closedBall c₁ (1 / 4) ×ˢ Metric.closedBall c₂ (1 / 4) := by
    refine closure_minimal ?_ (Metric.isClosed_closedBall.prod Metric.isClosed_closedBall)
    intro ⟨t, y⟩ hne
    have h1 : b₁ t ≠ 0 := fun h => hne (by simp [f, h])
    have h2 : b₂ y ≠ 0 := fun h => hne (by simp [f, h])
    exact ⟨b₁.tsupport_eq ▸ subset_tsupport b₁ h1, b₂.tsupport_eq ▸ subset_tsupport b₂ h2⟩
  have hf_cs : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact
      ((isCompact_closedBall c₁ (1 / 4)).prod (isCompact_closedBall c₂ (1 / 4)))
      ((subset_closure).trans hf_supp)
  refine ⟨⟨f, hf_cd, hf_cs, ?_⟩, ?_⟩
  · intro ⟨t, y⟩ hmem
    have ⟨ht, hy⟩ := hf_supp hmem
    rw [Metric.mem_closedBall, Real.dist_eq] at ht
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    have ht_lo : 0 < t := by linarith [(abs_le.mp ht).1]
    have ht_hi : t < 1 := by linarith [(abs_le.mp ht).2]
    have hy0_dist : |y 0 - 1 / 2| ≤ 1 / 4 := by
      have hcoord : ‖(y - c₂) 0‖ ≤ ‖y - c₂‖ := PiLp.norm_apply_le (y - c₂) 0
      simpa [c₂, Real.norm_eq_abs] using hcoord.trans hy
    refine ⟨⟨⟨by linarith, by linarith⟩, fun i => ?_⟩, ⟨ht_lo, ht_hi⟩, trivial⟩
    fin_cases i
    change 0 < y.ofLp 0 ∧ y.ofLp 0 < 1
    exact ⟨by linarith [(abs_le.mp hy0_dist).1], by linarith [(abs_le.mp hy0_dist).2]⟩
  · intro hzero
    have h1 : b₁ c₁ = 1 := b₁.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))
    have h2 : b₂ c₂ = 1 := b₂.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))
    have h0 : f (c₁, c₂) = 0 := congr_fun (congr_arg SlabTestFn.toFun hzero) (c₁, c₂)
    dsimp [f] at h0
    rw [h1, h2, mul_one] at h0
    norm_num at h0

end SlabTransmission.Examples
end
