-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SlabTransmission.Proofs.BoxEigenbasis
public import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section

open MeasureTheory Set Filter Topology Real Classical
open scoped ENNReal ContDiff RealInnerProductSpace

noncomputable section

namespace SlabTransmission.BoxPairing

open SlabTransmission.EndComparison SlabTransmission.EndPositivity
open SlabTransmission.FreeSlab SlabTransmission.BoxEigenbasis

private lemma continuous_finset_prod_loc {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∏ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    convert h1.mul h2 using 1; ext x; simp [Finset.prod_insert ha]

private lemma continuous_finset_sum_loc {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    convert h1.add h2 using 1; ext x; simp [Finset.sum_insert ha]

private lemma tendsto_finset_prod_loc {α ι : Type*} {l : Filter α}
    (s : Finset ι) (f : ι → α → ℝ) (g : ι → ℝ) (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x => ∏ i ∈ s, f i x) l (𝓝 (∏ i ∈ s, g i)) := by
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    simpa [Finset.prod_insert ha] using h1.mul h2

private lemma tendsto_finset_sum_loc {α ι : Type*} {l : Filter α}
    (s : Finset ι) (f : ι → α → ℝ) (g : ι → ℝ) (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, g i)) := by
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    simpa [Finset.sum_insert ha] using h1.add h2

private lemma integrable_finset_sum_loc {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact (h1.add h2).congr (.of_forall fun x => by simp [Finset.sum_insert ha])

private lemma integral_finset_sum_loc {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := integrable_finset_sum_loc s f (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    simp_rw [Finset.sum_insert ha]
    rw [integral_add h1 h2, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private lemma hasCompactSupport_prod_mul_loc {k : ℕ} {f : ℝ → ℝ} {g : Euc k → ℝ}
    (hf : HasCompactSupport f) (hg : HasCompactSupport g) :
    HasCompactSupport (fun p : SlabPoint k => f p.1 * g p.2) := by
  refine HasCompactSupport.of_support_subset_isCompact (hf.prod hg) fun p hp => ?_
  rw [Function.mem_support] at hp
  exact ⟨subset_tsupport f (left_ne_zero_of_mul hp), subset_tsupport g (right_ne_zero_of_mul hp)⟩

private lemma hasDerivAt_slabT {k : ℕ} (p : SlabPoint k) :
    HasDerivAt (fun s : ℝ => (p.1 + s, p.2)) ((1 : ℝ), (0 : Euc k)) 0 := by
  have h1 : HasDerivAt (fun s : ℝ => p.1 + s) 1 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_add p.1
  have h2 : HasDerivAt (fun _ : ℝ => p.2) (0 : Euc k) 0 := hasDerivAt_const (0 : ℝ) p.2
  rw [hasDerivAt_iff_hasFDerivAt]
  convert h1.hasFDerivAt.prodMk h2.hasFDerivAt using 1
  ext s <;> simp

private lemma hasDerivAt_slabY {k : ℕ} (p : SlabPoint k) (i : Fin k) :
    HasDerivAt (fun s : ℝ => (p.1, p.2 + s • EuclideanSpace.single i (1 : ℝ)))
      ((0 : ℝ), EuclideanSpace.single i (1 : ℝ)) 0 := by
  have h1 : HasDerivAt (fun _ : ℝ => p.1) 0 0 := hasDerivAt_const (0 : ℝ) p.1
  have h2 : HasDerivAt (fun s : ℝ => p.2 + s • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add p.2
  rw [hasDerivAt_iff_hasFDerivAt]
  convert h1.hasFDerivAt.prodMk h2.hasFDerivAt using 1
  ext s <;> simp

/-! ## 1. Box slab geometry and derivative bound on `sFunc` -/

/-- Rectangular box slab `(-1, l + 1) × openBox a b`. -/
def boxSlab {k : ℕ} (l : ℝ) (a b : Fin k → ℝ) : Set (SlabPoint k) :=
  Set.Ioo (-1) (l + 1) ×ˢ openBox a b

lemma isOpen_boxSlab {k : ℕ} (l : ℝ) (a b : Fin k → ℝ) : IsOpen (boxSlab l a b) :=
  isOpen_Ioo.prod (isOpen_openBox a b)

lemma isBoundedOpenSlab_boxSlab {k : ℕ} {l : ℝ} (hl : 0 < l)
    {a b : Fin k → ℝ} (hab : ∀ i, a i < b i) : IsBoundedOpenSlab k l (boxSlab l a b) := by
  refine ⟨isOpen_boxSlab l a b, ?_⟩
  have hsub : boxSlab l a b ∩ (Set.Icc 0 l ×ˢ (Set.univ : Set (Euc k))) ⊆
      Set.Icc 0 l ×ˢ (WithLp.toLp 2 '' Set.univ.pi (fun i : Fin k => Set.Icc (a i) (b i))) := by
    rintro ⟨t, y⟩ ⟨⟨_, hy⟩, ⟨ht, _⟩⟩
    exact ⟨ht, WithLp.ofLp y, fun i _ => ⟨(hy i).1.le, (hy i).2.le⟩, rfl⟩
  refine ((isCompact_Icc.prod ((isCompact_univ_pi fun i => isCompact_Icc).image
    (PiLp.continuous_toLp 2 (fun _ : Fin k => ℝ)))).isBounded).subset hsub

lemma sectionAt_boxSlab_zero {k : ℕ} {l : ℝ} (hl : 0 < l) (a b : Fin k → ℝ) :
    sectionAt (boxSlab l a b) 0 = openBox a b := by
  ext y
  simp [sectionAt, boxSlab, show (-1 : ℝ) < 0 by norm_num, show (0 : ℝ) < l + 1 by linarith]

lemma sectionAt_boxSlab_top {k : ℕ} {l : ℝ} (hl : 0 < l) (a b : Fin k → ℝ) :
    sectionAt (boxSlab l a b) l = openBox a b := by
  ext y
  simp [sectionAt, boxSlab, show (-1 : ℝ) < l by linarith, show l < l + 1 by linarith]

lemma slabInterior_boxSlab {k : ℕ} {l : ℝ} (hl : 0 < l) (a b : Fin k → ℝ) :
    slabInterior l (boxSlab l a b) = Set.Ioo 0 l ×ˢ openBox a b := by
  ext ⟨t, y⟩
  simp only [slabInterior, boxSlab, Set.mem_inter_iff, Set.mem_prod, Set.mem_Ioo, Set.mem_univ,
    and_true]
  constructor
  · rintro ⟨⟨_, hy⟩, ht⟩; exact ⟨ht, hy⟩
  · rintro ⟨ht, hy⟩; exact ⟨⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, hy⟩, ht⟩

/-- Uniform linear-in-`|r|` bound on `|∂_t sFunc E l t r|` for `t ∈ [0, l]` and `r : ℝ`. -/
lemma abs_deriv_sFunc_le {E l : ℝ} (hl : 0 < l) (hE : E < Real.pi ^ 2 / l ^ 2) :
    ∃ C > 0, ∀ t ∈ Set.Icc (0 : ℝ) l, ∀ r : ℝ,
      |deriv (fun s => sFunc E l s r) t| ≤ C * (1 + |r|) := by
  have hcoth : ∀ x : ℝ, 0 < x → Real.cosh x ≤ (1 + 1 / x) * Real.sinh x := by
    intro x hx
    rw [Real.cosh_eq, Real.sinh_eq]
    have hexp : 1 + 2 * x ≤ Real.exp (2 * x) := by linarith [Real.add_one_le_exp (2 * x)]
    have hmul : Real.exp (2 * x) * Real.exp (-x) = Real.exp x := by
      rw [← Real.exp_add]; congr 1; ring
    have h1 : (1 + 2 * x) * Real.exp (-x) ≤ Real.exp x := by
      calc (1 + 2 * x) * Real.exp (-x) ≤ Real.exp (2 * x) * Real.exp (-x) :=
            mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
        _ = Real.exp x := hmul
    have h2 : 2 * x * Real.exp (-x) ≤ Real.exp x - Real.exp (-x) := by linarith
    have h3 : Real.exp (-x) ≤ (Real.exp x - Real.exp (-x)) / (2 * x) :=
      (le_div_iff₀ (by positivity : 0 < 2 * x)).mpr (by linarith)
    have h4 : (Real.exp x + Real.exp (-x)) / 2 - (Real.exp x - Real.exp (-x)) / 2 = Real.exp (-x) := by ring
    have h5 : (1 / x) * ((Real.exp x - Real.exp (-x)) / 2) = (Real.exp x - Real.exp (-x)) / (2 * x) := by
      field_simp [hx.ne']
    linarith
  have hsinh_le : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → Real.cosh x ≤ Real.cosh y := by
    intro x y hx hxy
    rw [Real.cosh_eq, Real.cosh_eq]
    have h1 : Real.exp (-y) ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp x - Real.exp (-x) ≤ Real.exp y - Real.exp (-y) := by
      have : Real.sinh x ≤ Real.sinh y := Real.sinh_le_sinh.mpr hxy
      rw [Real.sinh_eq, Real.sinh_eq] at this; linarith
    have h3 : Real.exp y - Real.exp x ≥ Real.exp (-x) - Real.exp (-y) := by
      have hprod : (Real.exp y - Real.exp x) * (Real.exp x * Real.exp y) =
          (Real.exp x * Real.exp y) * (Real.exp y - Real.exp x) := mul_comm _ _
      have hge1 : 1 ≤ Real.exp (x + y) := Real.one_le_exp (by linarith)
      have hdiff : Real.exp (-x) - Real.exp (-y) = (Real.exp y - Real.exp x) * Real.exp (-(x + y)) := by
        rw [sub_mul, ← Real.exp_add, ← Real.exp_add]
        have ha : y + -(x + y) = -x := by ring
        have hb : x + -(x + y) = -y := by ring
        rw [ha, hb]
      rw [hdiff]
      have hle1 : Real.exp (-(x + y)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hnn : 0 ≤ Real.exp y - Real.exp x := sub_nonneg.mpr (Real.exp_le_exp.mpr hxy)
      nlinarith
    linarith
  set C_hyp : ℝ := max (1 + Real.sqrt |E| + 1 / l) (1 / l + 1)
  have hChyp_pos : 0 < C_hyp := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  by_cases hEpos : 0 < E
  · set z₀ := Real.sqrt E
    have hz₀_pos : 0 < z₀ := Real.sqrt_pos.mpr hEpos
    have hz₀_lt : z₀ < Real.pi / l := by
      have h1 := Real.sqrt_lt_sqrt hEpos.le hE
      rwa [Real.sqrt_div (sq_nonneg Real.pi), Real.sqrt_sq Real.pi_pos.le, Real.sqrt_sq hl.le] at h1
    have hlz₀_pos : 0 < l * z₀ := mul_pos hl hz₀_pos
    have hlz₀_lt : l * z₀ < Real.pi := by have := (lt_div_iff₀' hl).mp hz₀_lt; linarith
    have hsin_pos : 0 < Real.sin (l * z₀) := Real.sin_pos_of_pos_of_lt_pi hlz₀_pos hlz₀_lt
    refine ⟨max C_hyp (z₀ / Real.sin (l * z₀)), lt_of_lt_of_le hChyp_pos (le_max_left _ _),
      fun t ht r => ?_⟩
    rw [(hasDerivAt_sFunc E l t r).deriv]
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
      rw [abs_div, abs_neg, abs_mul, abs_of_pos hz_pos, abs_of_pos hden_pos]
      have hnum : z * |Real.cos ((l - t) * z)| ≤ z := mul_le_of_le_one_right hz_pos.le (Real.abs_cos_le_one _)
      calc z * |Real.cos ((l - t) * z)| / Real.sin (l * z)
          ≤ z / ((z / z₀) * Real.sin (l * z₀)) :=
            div_le_div₀ hz_pos.le hnum (mul_pos (div_pos hz_pos hz₀_pos) hsin_pos) hconc
        _ = z₀ / Real.sin (l * z₀) := by field_simp
        _ ≤ max C_hyp (z₀ / Real.sin (l * z₀)) * (1 + |r|) := by
            have hle1 : z₀ / Real.sin (l * z₀) ≤ max C_hyp (z₀ / Real.sin (l * z₀)) := le_max_right _ _
            have hle2 : 1 ≤ 1 + |r| := by linarith [abs_nonneg r]
            nlinarith [lt_of_lt_of_le hChyp_pos (le_max_left C_hyp (z₀ / Real.sin (l * z₀)))]
    · rw [abs_neg, abs_of_pos (by positivity : 0 < 1 / l)]
      have hle1 : 1 / l ≤ max C_hyp (z₀ / Real.sin (l * z₀)) :=
        (by dsimp [C_hyp]; linarith [le_max_right (1 + Real.sqrt |E| + 1 / l) (1 / l + 1)] : 1 / l ≤ C_hyp).trans (le_max_left _ _)
      nlinarith [abs_nonneg r, lt_of_lt_of_le hChyp_pos (le_max_left C_hyp (z₀ / Real.sin (l * z₀)))]
    · set u := Real.sqrt (r ^ 2 - E)
      have hu_pos : 0 < u := Real.sqrt_pos.mpr (by
        have : E < r ^ 2 := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq); linarith)
      have hden_pos : 0 < Real.sinh (l * u) := Real.sinh_pos_iff.mpr (mul_pos hl hu_pos)
      rw [abs_div, abs_neg, abs_mul, abs_of_pos hu_pos, abs_of_pos (Real.cosh_pos _), abs_of_pos hden_pos]
      have hcosh_le : Real.cosh ((l - t) * u) ≤ Real.cosh (l * u) :=
        hsinh_le (mul_nonneg (by linarith [ht.2]) hu_pos.le) (mul_le_mul_of_nonneg_right (by linarith [ht.1]) hu_pos.le)
      have hcoth_u := hcoth (l * u) (mul_pos hl hu_pos)
      have hbound_u : u * Real.cosh ((l - t) * u) / Real.sinh (l * u) ≤ u + 1 / l := by
        calc u * Real.cosh ((l - t) * u) / Real.sinh (l * u)
            ≤ u * Real.cosh (l * u) / Real.sinh (l * u) := by gcongr
          _ ≤ u * ((1 + 1 / (l * u)) * Real.sinh (l * u)) / Real.sinh (l * u) := by gcongr
          _ = u + 1 / l := by field_simp [hden_pos.ne', hl.ne', hu_pos.ne']
      have hu_le : u ≤ |r| + Real.sqrt |E| := by
        have hsq : r ^ 2 - E ≤ (|r| + Real.sqrt |E|) ^ 2 := by
          have h1 : r ^ 2 = |r| ^ 2 := (sq_abs r).symm
          have h2 : -E ≤ |E| := neg_le_abs E
          have h3 : (Real.sqrt |E|) ^ 2 = |E| := Real.sq_sqrt (abs_nonneg E)
          nlinarith [abs_nonneg r, Real.sqrt_nonneg |E|]
        calc u = Real.sqrt (r ^ 2 - E) := rfl
          _ ≤ Real.sqrt ((|r| + Real.sqrt |E|) ^ 2) := Real.sqrt_le_sqrt hsq
          _ = |r| + Real.sqrt |E| := Real.sqrt_sq (by positivity)
      have hC_ge : 1 + Real.sqrt |E| + 1 / l ≤ max C_hyp (z₀ / Real.sin (l * z₀)) :=
        (le_max_left (1 + Real.sqrt |E| + 1 / l) (1 / l + 1)).trans (le_max_left _ _)
      have hC_ge1 : 1 ≤ max C_hyp (z₀ / Real.sin (l * z₀)) := by
        have : 1 ≤ 1 + Real.sqrt |E| + 1 / l := by
          linarith [Real.sqrt_nonneg |E|, show (0 : ℝ) < 1 / l by positivity]
        linarith
      nlinarith [abs_nonneg r]
  · refine ⟨C_hyp, hChyp_pos, fun t ht r => ?_⟩
    rw [(hasDerivAt_sFunc E l t r).deriv]
    split_ifs with hlt heq
    · linarith [sq_nonneg r]
    · rw [abs_neg, abs_of_pos (by positivity : 0 < 1 / l)]
      have hle1 : 1 / l ≤ C_hyp := by dsimp [C_hyp]; linarith [le_max_right (1 + Real.sqrt |E| + 1 / l) (1 / l + 1)]
      nlinarith [abs_nonneg r]
    · set u := Real.sqrt (r ^ 2 - E)
      have hu_pos : 0 < u := Real.sqrt_pos.mpr (by
        have : E < r ^ 2 := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq); linarith)
      have hden_pos : 0 < Real.sinh (l * u) := Real.sinh_pos_iff.mpr (mul_pos hl hu_pos)
      rw [abs_div, abs_neg, abs_mul, abs_of_pos hu_pos, abs_of_pos (Real.cosh_pos _), abs_of_pos hden_pos]
      have hcosh_le : Real.cosh ((l - t) * u) ≤ Real.cosh (l * u) :=
        hsinh_le (mul_nonneg (by linarith [ht.2]) hu_pos.le) (mul_le_mul_of_nonneg_right (by linarith [ht.1]) hu_pos.le)
      have hcoth_u := hcoth (l * u) (mul_pos hl hu_pos)
      have hbound_u : u * Real.cosh ((l - t) * u) / Real.sinh (l * u) ≤ u + 1 / l := by
        calc u * Real.cosh ((l - t) * u) / Real.sinh (l * u)
            ≤ u * Real.cosh (l * u) / Real.sinh (l * u) := by gcongr
          _ ≤ u * ((1 + 1 / (l * u)) * Real.sinh (l * u)) / Real.sinh (l * u) := by gcongr
          _ = u + 1 / l := by field_simp [hden_pos.ne', hl.ne', hu_pos.ne']
      have hu_le : u ≤ |r| + Real.sqrt |E| := by
        have hsq : r ^ 2 - E ≤ (|r| + Real.sqrt |E|) ^ 2 := by
          have h1 : r ^ 2 = |r| ^ 2 := (sq_abs r).symm
          have h2 : -E ≤ |E| := neg_le_abs E
          have h3 : (Real.sqrt |E|) ^ 2 = |E| := Real.sq_sqrt (abs_nonneg E)
          nlinarith [abs_nonneg r, Real.sqrt_nonneg |E|]
        calc u = Real.sqrt (r ^ 2 - E) := rfl
          _ ≤ Real.sqrt ((|r| + Real.sqrt |E|) ^ 2) := Real.sqrt_le_sqrt hsq
          _ = |r| + Real.sqrt |E| := Real.sqrt_sq (by positivity)
      have hC_ge : 1 + Real.sqrt |E| + 1 / l ≤ C_hyp := le_max_left _ _
      have hC_ge1 : 1 ≤ C_hyp := by
        have : 1 ≤ 1 + Real.sqrt |E| + 1 / l := by
          linarith [Real.sqrt_nonneg |E|, show (0 : ℝ) < 1 / l by positivity]
        linarith
      nlinarith [abs_nonneg r]

/-! ## 2. 1D smooth interior cutoff `cutoff1d` and `H¹₀((u, v))` approximation -/

/-- Smooth cutoff supported in `[u + δ, v - δ] ⊂ (u, v)`, equal to `1` on `[u + 2δ, v - 2δ]`. -/
def cutoff1d (u v δ x : ℝ) : ℝ :=
  Real.smoothTransition ((x - u) / δ - 1) * Real.smoothTransition ((v - x) / δ - 1)

lemma contDiff_cutoff1d (u v δ : ℝ) : ContDiff ℝ (∞ : WithTop ℕ∞) (cutoff1d u v δ) :=
  (contDiff_smoothTransition_infty.comp (((contDiff_id.sub contDiff_const).div_const δ).sub contDiff_const)).mul
    (contDiff_smoothTransition_infty.comp (((contDiff_const.sub contDiff_id).div_const δ).sub contDiff_const))

lemma cutoff1d_nonneg (u v δ x : ℝ) : 0 ≤ cutoff1d u v δ x :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

lemma cutoff1d_le_one (u v δ x : ℝ) : cutoff1d u v δ x ≤ 1 := by
  unfold cutoff1d
  calc Real.smoothTransition ((x - u) / δ - 1) * Real.smoothTransition ((v - x) / δ - 1)
      ≤ 1 * 1 := mul_le_mul (Real.smoothTransition.le_one _) (Real.smoothTransition.le_one _)
        (Real.smoothTransition.nonneg _) zero_le_one
    _ = 1 := one_mul 1

lemma cutoff1d_eq_zero_of_le {u v δ x : ℝ} (hδ : 0 < δ) (hx : x ≤ u + δ) :
    cutoff1d u v δ x = 0 := by
  have h1 : (x - u) / δ - 1 ≤ 0 := by
    rw [sub_nonpos, div_le_one hδ]; linarith
  simp [cutoff1d, Real.smoothTransition.zero_of_nonpos h1]

lemma cutoff1d_eq_zero_of_ge {u v δ x : ℝ} (hδ : 0 < δ) (hx : v - δ ≤ x) :
    cutoff1d u v δ x = 0 := by
  have h1 : (v - x) / δ - 1 ≤ 0 := by
    rw [sub_nonpos, div_le_one hδ]; linarith
  simp [cutoff1d, Real.smoothTransition.zero_of_nonpos h1]

lemma cutoff1d_eq_one_of_mem {u v δ x : ℝ} (hδ : 0 < δ)
    (hx1 : u + 2 * δ ≤ x) (hx2 : x ≤ v - 2 * δ) :
    cutoff1d u v δ x = 1 := by
  have h1 : 1 ≤ (x - u) / δ - 1 := by
    have : 2 ≤ (x - u) / δ := (le_div_iff₀ hδ).mpr (by linarith)
    linarith
  have h2 : 1 ≤ (v - x) / δ - 1 := by
    have : 2 ≤ (v - x) / δ := (le_div_iff₀ hδ).mpr (by linarith)
    linarith
  simp [cutoff1d, Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.one_of_one_le h2]

lemma tsupport_cutoff1d_subset {u v δ : ℝ} (hδ : 0 < δ) :
    tsupport (cutoff1d u v δ) ⊆ Set.Icc (u + δ) (v - δ) := by
  refine closure_minimal ?_ isClosed_Icc
  intro x hx
  rw [Function.mem_support] at hx
  constructor
  · by_contra hlt; push Not at hlt; exact hx (cutoff1d_eq_zero_of_le hδ hlt.le)
  · by_contra hgt; push Not at hgt; exact hx (cutoff1d_eq_zero_of_ge hδ hgt.le)

lemma hasCompactSupport_cutoff1d {u v δ : ℝ} (hδ : 0 < δ) :
    HasCompactSupport (cutoff1d u v δ) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    ((subset_closure).trans (tsupport_cutoff1d_subset hδ))

/-- Global derivative bound on `Real.smoothTransition`. -/
lemma exists_bound_deriv_smoothTransition :
    ∃ M > 0, ∀ s : ℝ, |deriv Real.smoothTransition s| ≤ M := by
  have hc1 : ContDiff ℝ (1 : WithTop ℕ∞) Real.smoothTransition :=
    contDiff_smoothTransition_infty.of_le (by simp)
  have hcont : Continuous (fun s => |deriv Real.smoothTransition s|) :=
    (hc1.continuous_deriv le_rfl).abs
  obtain ⟨M, hM⟩ := isCompact_Icc (a := (0 : ℝ)) (b := 1) |>.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max M 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun s => ?_⟩
  by_cases hs0 : s < 0
  · have hev : Real.smoothTransition =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hs0] with t ht
      exact Real.smoothTransition.zero_of_nonpos ht.le
    rw [hev.deriv_eq, deriv_const]; simp
  · by_cases hs1 : 1 < s
    · have hev : Real.smoothTransition =ᶠ[𝓝 s] fun _ => (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hs1] with t ht
        exact Real.smoothTransition.one_of_one_le ht.le
      rw [hev.deriv_eq, deriv_const]; simp
    · push Not at hs0 hs1
      have h1 := hM s ⟨hs0, hs1⟩
      rw [Real.norm_eq_abs, abs_abs] at h1
      exact h1.trans (le_max_left _ _)

/-- `H¹(u, v)` approximation of a smooth function vanishing at `u, v` by `cutoff1d u v δ * φ`. -/
lemma tendsto_cutoff1d_H1 {u v : ℝ} (huv : u < v) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ (∞ : WithTop ℕ∞) φ) (hφu : φ u = 0) (hφv : φ v = 0) :
    Tendsto (fun δ : ℝ => ∫ x in Set.Ioo u v, (cutoff1d u v δ x * φ x - φ x) ^ 2)
      (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun δ : ℝ => ∫ x in Set.Ioo u v,
        (deriv (fun t => cutoff1d u v δ t * φ t) x - deriv φ x) ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨M_tr, hMtr_pos, hMtr⟩ := exists_bound_deriv_smoothTransition
  have hφ1 : ContDiff ℝ (1 : WithTop ℕ∞) φ := hφ.of_le (by simp)
  obtain ⟨M_φ, hMφ⟩ := isCompact_Icc (a := u) (b := v) |>.exists_bound_of_continuousOn
    hφ.continuous.continuousOn
  obtain ⟨M_φ', hMφ'⟩ := isCompact_Icc (a := u) (b := v) |>.exists_bound_of_continuousOn
    (hφ1.continuous_deriv le_rfl).continuousOn
  set B₀ := max M_φ 1
  set B₁ := max M_φ' 1
  have hB₀_pos : 0 < B₀ := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hB₁_pos : 0 < B₁ := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hφ_bd : ∀ x ∈ Set.Icc u v, |φ x| ≤ B₀ := fun x hx => by
    have := hMφ x hx; rw [Real.norm_eq_abs] at this; exact this.trans (le_max_left _ _)
  have hφ'_bd : ∀ x ∈ Set.Icc u v, |deriv φ x| ≤ B₁ := fun x hx => by
    have := hMφ' x hx; rw [Real.norm_eq_abs] at this; exact this.trans (le_max_left _ _)
  -- MVT near u and v: |φ x| ≤ B₁ * (x - u) and |φ x| ≤ B₁ * (v - x) on [u, v]
  have hφ_mvt_u : ∀ x ∈ Set.Icc u v, |φ x| ≤ B₁ * (x - u) := fun x hx => by
    have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := φ) (f' := deriv φ) (s := Set.Icc u x) (C := B₁)
      (fun s _ => (hφ1.differentiable one_ne_zero s).hasDerivAt.hasDerivWithinAt)
      (fun s hs => by rw [Real.norm_eq_abs]; exact hφ'_bd s ⟨hs.1, hs.2.trans hx.2⟩)
      (convex_Icc u x) ⟨le_rfl, hx.1⟩ ⟨hx.1, le_rfl⟩
    rw [hφu, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hx.1)] at h1
    exact h1
  have hφ_mvt_v : ∀ x ∈ Set.Icc u v, |φ x| ≤ B₁ * (v - x) := fun x hx => by
    have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := φ) (f' := deriv φ) (s := Set.Icc x v) (C := B₁)
      (fun s _ => (hφ1.differentiable one_ne_zero s).hasDerivAt.hasDerivWithinAt)
      (fun s hs => by rw [Real.norm_eq_abs]; exact hφ'_bd s ⟨hx.1.trans hs.1, hs.2⟩)
      (convex_Icc x v) ⟨hx.2, le_rfl⟩ ⟨le_rfl, hx.2⟩
    rw [hφv, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr hx.2), neg_sub] at h1
    exact h1
  -- Derivative bound on cutoff1d: |deriv (cutoff1d u v δ) x| ≤ 2 * M_tr / δ
  have hcut_deriv : ∀ δ > 0, ∀ x : ℝ, |deriv (cutoff1d u v δ) x| ≤ 2 * M_tr / δ := by
    intro δ hδ x
    have hc1 : ContDiff ℝ (1 : WithTop ℕ∞) Real.smoothTransition :=
      contDiff_smoothTransition_infty.of_le (by simp)
    have h1 : HasDerivAt (fun t => Real.smoothTransition ((t - u) / δ - 1))
        (deriv Real.smoothTransition ((x - u) / δ - 1) * (1 / δ)) x := by
      have ha : HasDerivAt (fun t => (t - u) / δ - 1) (1 / δ) x := by
        simpa using (((hasDerivAt_id x).sub_const u).div_const δ).sub_const 1
      exact (hc1.differentiable one_ne_zero _).hasDerivAt.comp x ha
    have h2 : HasDerivAt (fun t => Real.smoothTransition ((v - t) / δ - 1))
        (deriv Real.smoothTransition ((v - x) / δ - 1) * (-(1 / δ))) x := by
      have hb : HasDerivAt (fun t => (v - t) / δ - 1) (-(1 / δ)) x := by
        have hb' := (((hasDerivAt_id x).const_sub v).div_const δ).sub_const 1
        simpa [neg_div] using hb'
      exact (hc1.differentiable one_ne_zero _).hasDerivAt.comp x hb
    have hprod : HasDerivAt (cutoff1d u v δ)
        (deriv Real.smoothTransition ((x - u) / δ - 1) * (1 / δ) * Real.smoothTransition ((v - x) / δ - 1) +
          Real.smoothTransition ((x - u) / δ - 1) * (deriv Real.smoothTransition ((v - x) / δ - 1) * -(1 / δ))) x :=
      h1.fun_mul h2
    rw [hprod.deriv]
    calc |deriv Real.smoothTransition ((x - u) / δ - 1) * (1 / δ) * Real.smoothTransition ((v - x) / δ - 1) +
          Real.smoothTransition ((x - u) / δ - 1) * (deriv Real.smoothTransition ((v - x) / δ - 1) * -(1 / δ))|
        ≤ |deriv Real.smoothTransition ((x - u) / δ - 1) * (1 / δ) * Real.smoothTransition ((v - x) / δ - 1)| +
          |Real.smoothTransition ((x - u) / δ - 1) * (deriv Real.smoothTransition ((v - x) / δ - 1) * -(1 / δ))| :=
          abs_add_le _ _
      _ ≤ M_tr * (1 / δ) * 1 + 1 * (M_tr * (1 / δ)) := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 1 / δ),
            abs_of_nonneg (Real.smoothTransition.nonneg _), abs_of_nonneg (Real.smoothTransition.nonneg _)]
          have hle1 : |deriv Real.smoothTransition ((x - u) / δ - 1)| * (1 / δ) ≤ M_tr * (1 / δ) :=
            mul_le_mul_of_nonneg_right (hMtr _) (by positivity)
          have hle2 : |deriv Real.smoothTransition ((v - x) / δ - 1)| * (1 / δ) ≤ M_tr * (1 / δ) :=
            mul_le_mul_of_nonneg_right (hMtr _) (by positivity)
          have ha := mul_le_mul hle1 (Real.smoothTransition.le_one ((v - x) / δ - 1))
            (Real.smoothTransition.nonneg ((v - x) / δ - 1)) (by positivity)
          have hb := mul_le_mul (Real.smoothTransition.le_one ((x - u) / δ - 1)) hle2 (by positivity) zero_le_one
          linarith
      _ = 2 * M_tr / δ := by ring
  -- Measure of boundary strip (u, u + 2δ) ∪ (v - 2δ, v) is ≤ 4 δ!
  have hstrip_bound : ∀ (F : ℝ → ℝ) (C : ℝ) (δ : ℝ), 0 < δ → 0 ≤ C →
      (∀ x ∈ Set.Ioo u v, 0 ≤ F x) →
      (∀ x ∈ Set.Ioo u v, F x ≤ C) →
      (∀ x ∈ Set.Ioo u v, u + 2 * δ ≤ x → x ≤ v - 2 * δ → F x = 0) →
      Continuous F →
      ∫ x in Set.Ioo u v, F x ≤ C * (4 * δ) := by
    intro F C δ hδ hC hF_nn hF_le hF_mid hF_cont
    let S := Set.Ioo u (u + 2 * δ) ∪ Set.Ioo (v - 2 * δ) v
    have hS_meas : MeasurableSet S := measurableSet_Ioo.union measurableSet_Ioo
    have hS_vol : (volume S).toReal ≤ 4 * δ := by
      have h1 : volume S ≤ volume (Set.Ioo u (u + 2 * δ)) + volume (Set.Ioo (v - 2 * δ) v) :=
        measure_union_le _ _
      rw [Real.volume_Ioo, Real.volume_Ioo] at h1
      have h2 : ENNReal.ofReal (u + 2 * δ - u) + ENNReal.ofReal (v - (v - 2 * δ)) =
          ENNReal.ofReal (4 * δ) := by
        rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; congr 1; ring
      rw [h2] at h1
      have h3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
      rwa [ENNReal.toReal_ofReal (by positivity)] at h3
    have hint_F : IntegrableOn F (Set.Ioo u v) :=
      (hF_cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    have hint_dom : IntegrableOn (S.indicator (fun _ => C)) (Set.Ioo u v) := by
      have hfin : volume (Set.Ioo u v) < ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
      refine (integrableOn_const (C := C) hfin.ne).mono' (aestronglyMeasurable_const.indicator hS_meas) ?_
      refine Eventually.of_forall fun x => ?_
      by_cases hx : x ∈ S
      · rw [Set.indicator_of_mem hx, Real.norm_of_nonneg hC]
      · rw [Set.indicator_of_notMem hx, norm_zero]; exact hC
    calc ∫ x in Set.Ioo u v, F x
        ≤ ∫ x in Set.Ioo u v, S.indicator (fun _ => C) x := by
          refine setIntegral_mono_on hint_F hint_dom measurableSet_Ioo fun x hx => ?_
          by_cases hmem : x ∈ S
          · rw [Set.indicator_of_mem hmem]; exact hF_le x hx
          · rw [Set.indicator_of_notMem hmem]
            have h1 : u + 2 * δ ≤ x := by
              by_contra hlt; push Not at hlt; exact hmem (Or.inl ⟨hx.1, hlt⟩)
            have h2 : x ≤ v - 2 * δ := by
              by_contra hgt; push Not at hgt; exact hmem (Or.inr ⟨hgt, hx.2⟩)
            rw [hF_mid x hx h1 h2]
      _ ≤ ∫ x : ℝ, S.indicator (fun _ => C) x :=
          setIntegral_le_integral
            ((integrableOn_const (by
              have hfin : volume S < ⊤ := lt_of_le_of_lt (measure_union_le _ _)
                (ENNReal.add_lt_top.mpr ⟨by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top,
                  by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩)
              exact hfin.ne)).integrable_indicator hS_meas)
            (Eventually.of_forall fun x => Set.indicator_nonneg (fun _ _ => hC) x)
      _ = (volume S).toReal * C := by
          rw [integral_indicator_const _ hS_meas, smul_eq_mul, Measure.real]
      _ ≤ (4 * δ) * C := mul_le_mul_of_nonneg_right hS_vol hC
      _ = C * (4 * δ) := mul_comm _ _
  constructor
  · -- Part 1: L² convergence
    refine squeeze_zero_norm' (a := fun δ => B₀ ^ 2 * (4 * δ)) ?_ (by
      have h : Tendsto (fun δ : ℝ => B₀ ^ 2 * (4 * δ)) (𝓝[>] 0) (𝓝 (B₀ ^ 2 * (4 * 0))) :=
        (continuous_const.mul (continuous_const.mul continuous_id)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      simpa using h)
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    rw [Real.norm_eq_abs, abs_of_nonneg (setIntegral_nonneg measurableSet_Ioo fun _ _ => sq_nonneg _)]
    refine hstrip_bound _ (B₀ ^ 2) δ hδ (sq_nonneg _)
      (fun _ _ => sq_nonneg _)
      (fun x hx => by
        have h1 : |cutoff1d u v δ x * φ x - φ x| ≤ B₀ := by
          have hrew : cutoff1d u v δ x * φ x - φ x = (cutoff1d u v δ x - 1) * φ x := by ring
          rw [hrew, abs_mul]
          have hle1 : |cutoff1d u v δ x - 1| ≤ 1 := by
            rw [abs_le]; constructor <;> linarith [cutoff1d_nonneg u v δ x, cutoff1d_le_one u v δ x]
          calc |cutoff1d u v δ x - 1| * |φ x| ≤ 1 * B₀ :=
                mul_le_mul hle1 (hφ_bd x ⟨hx.1.le, hx.2.le⟩) (abs_nonneg _) zero_le_one
            _ = B₀ := one_mul B₀
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2)
      (fun x _ h1 h2 => by rw [cutoff1d_eq_one_of_mem hδ h1 h2]; ring)
      (((contDiff_cutoff1d u v δ).continuous.mul hφ.continuous).sub hφ.continuous |>.pow 2)
  · -- Part 2: derivative L² convergence
    set C_d := (4 * M_tr * B₁ + B₁) ^ 2
    refine squeeze_zero_norm' (a := fun δ => C_d * (4 * δ)) ?_ (by
      have h : Tendsto (fun δ : ℝ => C_d * (4 * δ)) (𝓝[>] 0) (𝓝 (C_d * (4 * 0))) :=
        (continuous_const.mul (continuous_const.mul continuous_id)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      simpa using h)
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < (v - u) / 4 by linarith)] with δ hδ
    rw [Real.norm_eq_abs, abs_of_nonneg (setIntegral_nonneg measurableSet_Ioo fun _ _ => sq_nonneg _)]
    have hprod_deriv : ∀ x : ℝ, deriv (fun t => cutoff1d u v δ t * φ t) x =
        deriv (cutoff1d u v δ) x * φ x + cutoff1d u v δ x * deriv φ x := fun x => by
      have hd1 := ((contDiff_cutoff1d u v δ).of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).differentiable one_ne_zero x
      have hd2 := hφ1.differentiable one_ne_zero x
      exact (hd1.hasDerivAt.mul hd2.hasDerivAt).deriv
    have hcont_d : Continuous (fun x => (deriv (fun t => cutoff1d u v δ t * φ t) x - deriv φ x) ^ 2) := by
      have hc1 : ContDiff ℝ (1 : WithTop ℕ∞) (fun t => cutoff1d u v δ t * φ t) :=
        ((contDiff_cutoff1d u v δ).mul hφ).of_le (by simp)
      exact ((hc1.continuous_deriv le_rfl).sub (hφ1.continuous_deriv le_rfl)).pow 2
    refine hstrip_bound _ C_d δ hδ.1 (sq_nonneg _)
      (fun _ _ => sq_nonneg _)
      (fun x hx => by
        rw [hprod_deriv x]
        have h2Mδ_nn : 0 ≤ 2 * M_tr / δ := div_nonneg (by positivity) hδ.1.le
        have hterm1 : |deriv (cutoff1d u v δ) x * φ x| ≤ 4 * M_tr * B₁ := by
          by_cases hx1 : x ≤ u + 2 * δ
          · rw [abs_mul]
            calc |deriv (cutoff1d u v δ) x| * |φ x|
                ≤ (2 * M_tr / δ) * (B₁ * (x - u)) :=
                  mul_le_mul (hcut_deriv δ hδ.1 x) (hφ_mvt_u x ⟨hx.1.le, hx.2.le⟩) (abs_nonneg _) h2Mδ_nn
              _ ≤ (2 * M_tr / δ) * (B₁ * (2 * δ)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hB₁_pos.le) h2Mδ_nn
              _ = 4 * M_tr * B₁ := by field_simp [hδ.1.ne']; ring
          · push Not at hx1
            by_cases hx2 : v - 2 * δ ≤ x
            · rw [abs_mul]
              calc |deriv (cutoff1d u v δ) x| * |φ x|
                  ≤ (2 * M_tr / δ) * (B₁ * (v - x)) :=
                    mul_le_mul (hcut_deriv δ hδ.1 x) (hφ_mvt_v x ⟨hx.1.le, hx.2.le⟩) (abs_nonneg _) h2Mδ_nn
                _ ≤ (2 * M_tr / δ) * (B₁ * (2 * δ)) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hB₁_pos.le) h2Mδ_nn
                _ = 4 * M_tr * B₁ := by field_simp [hδ.1.ne']; ring
            · push Not at hx2
              have hev : cutoff1d u v δ =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
                filter_upwards [Ioo_mem_nhds hx1 hx2] with t ht
                exact cutoff1d_eq_one_of_mem hδ.1 ht.1.le ht.2.le
              rw [hev.deriv_eq, deriv_const, zero_mul, abs_zero]
              positivity
        have hterm2 : |(cutoff1d u v δ x - 1) * deriv φ x| ≤ B₁ := by
          rw [abs_mul]
          have hle1 : |cutoff1d u v δ x - 1| ≤ 1 := by
            rw [abs_le]; constructor <;> linarith [cutoff1d_nonneg u v δ x, cutoff1d_le_one u v δ x]
          calc |cutoff1d u v δ x - 1| * |deriv φ x| ≤ 1 * B₁ :=
                mul_le_mul hle1 (hφ'_bd x ⟨hx.1.le, hx.2.le⟩) (abs_nonneg _) zero_le_one
            _ = B₁ := one_mul B₁
        have hall : |deriv (cutoff1d u v δ) x * φ x + cutoff1d u v δ x * deriv φ x - deriv φ x| ≤
            4 * M_tr * B₁ + B₁ := by
          have hrew : deriv (cutoff1d u v δ) x * φ x + cutoff1d u v δ x * deriv φ x - deriv φ x =
              deriv (cutoff1d u v δ) x * φ x + (cutoff1d u v δ x - 1) * deriv φ x := by ring
          rw [hrew]
          exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hall 2)
      (fun x _ h1 h2 => by
        -- On the open interior (u + 2δ, v - 2δ), cutoff1d = 1 so the integrand = 0;
        -- Wait: hstrip_bound asks for closed [u + 2δ, v - 2δ]!
        -- At the two endpoints u + 2δ and v - 2δ, smoothTransition has derivative 0 too!
        -- Even simpler: for x ∈ [u + 2δ, v - 2δ], deriv (cutoff1d u v δ) x = 0 since
        -- smoothTransition has derivative 0 at 1!
        rw [hprod_deriv x, cutoff1d_eq_one_of_mem hδ.1 h1 h2]
        have hds : deriv Real.smoothTransition 1 = 0 := by
          have h1s : HasDerivWithinAt Real.smoothTransition 0 (Set.Ici 1) 1 := by
            have hev : Real.smoothTransition =ᶠ[𝓝[≥] 1] fun _ => (1 : ℝ) := by
              filter_upwards [self_mem_nhdsWithin] with t (ht : 1 ≤ t)
              exact Real.smoothTransition.one_of_one_le ht
            exact (hasDerivWithinAt_const 1 (Set.Ici 1) (1 : ℝ)).congr_of_eventuallyEq hev
              (Real.smoothTransition.one_of_one_le le_rfl)
          have hdiff := ((contDiff_smoothTransition_infty.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).differentiable one_ne_zero 1).hasDerivAt
          have hu : UniqueDiffWithinAt ℝ (Set.Ici (1 : ℝ)) 1 := uniqueDiffOn_Ici 1 1 Set.self_mem_Ici
          rw [← hdiff.hasDerivWithinAt.derivWithin hu, h1s.derivWithin hu]
        have hd0 : deriv (cutoff1d u v δ) x = 0 := by
          have hc1 : ContDiff ℝ (1 : WithTop ℕ∞) Real.smoothTransition :=
            contDiff_smoothTransition_infty.of_le (by simp)
          have ha : HasDerivAt (fun t => (t - u) / δ - 1) (1 / δ) x := by
            simpa using (((hasDerivAt_id x).sub_const u).div_const δ).sub_const 1
          have hb : HasDerivAt (fun t => (v - t) / δ - 1) (-(1 / δ)) x := by
            have hb' := (((hasDerivAt_id x).const_sub v).div_const δ).sub_const 1
            simpa [neg_div] using hb'
          have h1d : HasDerivAt (fun t => Real.smoothTransition ((t - u) / δ - 1))
              (deriv Real.smoothTransition ((x - u) / δ - 1) * (1 / δ)) x :=
            (hc1.differentiable one_ne_zero _).hasDerivAt.comp x ha
          have h2d : HasDerivAt (fun t => Real.smoothTransition ((v - t) / δ - 1))
              (deriv Real.smoothTransition ((v - x) / δ - 1) * (-(1 / δ))) x :=
            (hc1.differentiable one_ne_zero _).hasDerivAt.comp x hb
          have hprod : HasDerivAt (cutoff1d u v δ)
              (deriv Real.smoothTransition ((x - u) / δ - 1) * (1 / δ) * Real.smoothTransition ((v - x) / δ - 1) +
                Real.smoothTransition ((x - u) / δ - 1) * (deriv Real.smoothTransition ((v - x) / δ - 1) * -(1 / δ))) x :=
            h1d.fun_mul h2d
          rw [hprod.deriv]
          have hd_zero_of_ge : ∀ s : ℝ, 1 ≤ s → deriv Real.smoothTransition s = 0 := by
            intro s hs
            rcases eq_or_lt_of_le hs with rfl | hgt
            · exact hds
            · have hev : Real.smoothTransition =ᶠ[𝓝 s] fun _ => (1 : ℝ) := by
                filter_upwards [Ioi_mem_nhds hgt] with t ht
                exact Real.smoothTransition.one_of_one_le ht.le
              rw [hev.deriv_eq, deriv_const]
          have ha1 : 1 ≤ (x - u) / δ - 1 := by
            have : 2 ≤ (x - u) / δ := (le_div_iff₀ hδ.1).mpr (by linarith); linarith
          have hb1 : 1 ≤ (v - x) / δ - 1 := by
            have : 2 ≤ (v - x) / δ := (le_div_iff₀ hδ.1).mpr (by linarith); linarith
          rw [hd_zero_of_ge _ ha1, hd_zero_of_ge _ hb1]; ring
        rw [hd0]; ring)
      hcont_d

/-! ## 3. Product `L²` convergence, `boxModeH10`, and `box_endPairing_eq_tsum` -/

/-- Fubini factorization of a separable product integral over `G = (0, l) × openBox a b`. -/
lemma integral_slabInterior_boxSlab_prod {k : ℕ} {l : ℝ} (hl : 0 < l)
    {a b : Fin k → ℝ} (hab : ∀ i, a i < b i)
    (f₀ : ℝ → ℝ) (f : Fin k → ℝ → ℝ)
    (hf₀ : Continuous f₀) (hf : ∀ i, Continuous (f i)) :
    ∫ p in slabInterior l (boxSlab l a b), f₀ p.1 * ∏ i : Fin k, f i (p.2 i) =
      (∫ t in Set.Ioo (0 : ℝ) l, f₀ t) * ∏ i : Fin k, ∫ x in Set.Ioo (a i) (b i), f i x := by
  rw [slabInterior_boxSlab hl a b]
  have hK_cpt : IsCompact (WithLp.toLp 2 '' Set.univ.pi (fun i : Fin k => Set.Icc (a i) (b i))) :=
    (isCompact_univ_pi fun i => isCompact_Icc).image (PiLp.continuous_toLp 2 (fun _ : Fin k => ℝ))
  have hbox_sub : openBox a b ⊆ WithLp.toLp 2 '' Set.univ.pi (fun i : Fin k => Set.Icc (a i) (b i)) :=
    fun y hy => ⟨WithLp.ofLp y, fun i _ => ⟨(hy i).1.le, (hy i).2.le⟩, rfl⟩
  have hprod_cont : Continuous (fun y : Euc k => ∏ i : Fin k, f i (y i)) :=
    continuous_finset_prod_loc _ _ fun i _ => (hf i).comp (EuclideanSpace.proj i).continuous
  have hint_prod : Integrable ((Set.Ioo 0 l ×ˢ openBox a b).indicator
      (fun p : SlabPoint k => f₀ p.1 * ∏ i : Fin k, f i (p.2 i))) := by
    have hmeas : MeasurableSet (Set.Ioo 0 l ×ˢ openBox a b) :=
      measurableSet_Ioo.prod (measurableSet_openBox a b)
    have hsub : Set.Ioo 0 l ×ˢ openBox a b ⊆
        Set.Icc 0 l ×ˢ (WithLp.toLp 2 '' Set.univ.pi (fun i : Fin k => Set.Icc (a i) (b i))) :=
      Set.prod_mono Ioo_subset_Icc_self hbox_sub
    exact ((hf₀.comp continuous_fst |>.mul (hprod_cont.comp continuous_snd)).continuousOn.integrableOn_compact
      (isCompact_Icc.prod hK_cpt) |>.mono_set hsub).integrable_indicator hmeas
  rw [← integral_indicator (measurableSet_Ioo.prod (measurableSet_openBox a b)),
    Measure.volume_eq_prod, integral_prod _ hint_prod]
  have hinner : ∀ t : ℝ,
      ∫ y : Euc k, (Set.Ioo 0 l ×ˢ openBox a b).indicator
          (fun p : SlabPoint k => f₀ p.1 * ∏ i : Fin k, f i (p.2 i)) (t, y) =
      (Set.Ioo 0 l).indicator f₀ t * ∫ y in openBox a b, ∏ i : Fin k, f i (y i) := by
    intro t
    by_cases ht : t ∈ Set.Ioo 0 l
    · rw [Set.indicator_of_mem ht, ← integral_const_mul, ← integral_indicator (measurableSet_openBox a b)]
      congr 1; ext y
      by_cases hy : y ∈ openBox a b
      · have hmem : (t, y) ∈ Set.Ioo 0 l ×ˢ openBox a b := ⟨ht, hy⟩
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hy]
      · have hnot : (t, y) ∉ Set.Ioo 0 l ×ˢ openBox a b := fun h => hy h.2
        rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hy]
    · rw [Set.indicator_of_notMem ht, zero_mul]
      have h0 : (fun y : Euc k => (Set.Ioo 0 l ×ˢ openBox a b).indicator
          (fun p : SlabPoint k => f₀ p.1 * ∏ i : Fin k, f i (p.2 i)) (t, y)) = fun _ => 0 := by
        ext y
        have hnot : (t, y) ∉ Set.Ioo 0 l ×ˢ openBox a b := fun h => ht h.1
        exact Set.indicator_of_notMem hnot _
      rw [h0, integral_zero]
  simp_rw [hinner]
  rw [integral_mul_const, integral_indicator measurableSet_Ioo]
  congr 1
  -- Factor the `openBox a b` integral using `integral_fintype_prod_volume_eq_prod`
  rw [← integral_indicator (measurableSet_openBox a b)]
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin k)
  let F : (Fin k → ℝ) → ℝ := fun x =>
    ∏ i : Fin k, (Set.Ioo (a i) (b i)).indicator (f i) (x i)
  have hcomp : (openBox a b).indicator (fun y : Euc k => ∏ i : Fin k, f i (y i)) =
      F ∘ (MeasurableEquiv.toLp 2 (Fin k → ℝ)).symm := by
    ext y; simp only [Function.comp_apply, F]
    by_cases hy : y ∈ openBox a b
    · rw [Set.indicator_of_mem hy]
      refine Finset.prod_congr rfl fun i _ => ?_
      exact (Set.indicator_of_mem (s := Set.Ioo (a i) (b i)) (hy i) (f i)).symm
    · rw [Set.indicator_of_notMem hy]
      simp only [openBox, Set.mem_setOf_eq, not_forall] at hy
      obtain ⟨i₀, hi₀⟩ := hy
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i₀)
        (Set.indicator_of_notMem (s := Set.Ioo (a i₀) (b i₀)) hi₀ (f i₀))
  rw [hcomp]
  change ∫ y : Euc k, F ((MeasurableEquiv.toLp 2 (Fin k → ℝ)).symm y) = _
  rw [hmp.integral_comp']
  change ∫ x : Fin k → ℝ, ∏ i : Fin k, (Set.Ioo (a i) (b i)).indicator (f i) (x i) = _
  rw [MeasureTheory.integral_fintype_prod_volume_eq_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [integral_indicator measurableSet_Ioo]

/-- 1D `L²` convergence implies convergence of `∫ g_n² → ∫ g²` and `∫ g_n g → ∫ g²`. -/
lemma tendsto_sq_and_mul_of_tendsto_L2_1d {u v : ℝ} (huv : u < v)
    {g_n : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hg_n : ∀ n, Continuous (g_n n)) (hg : Continuous g)
    (hlim : Tendsto (fun n => ∫ x in Set.Ioo u v, (g_n n x - g x) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x in Set.Ioo u v, (g_n n x) ^ 2) atTop (𝓝 (∫ x in Set.Ioo u v, (g x) ^ 2)) ∧
    Tendsto (fun n => ∫ x in Set.Ioo u v, g_n n x * g x) atTop (𝓝 (∫ x in Set.Ioo u v, (g x) ^ 2)) := by
  have hInt : ∀ (h : ℝ → ℝ), Continuous h → IntegrableOn h (Set.Ioo u v) := fun h hc =>
    (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hCS : ∀ n : ℕ, |∫ x in Set.Ioo u v, (g_n n x - g x) * g x| ≤
      Real.sqrt (∫ x in Set.Ioo u v, (g_n n x - g x) ^ 2) *
      Real.sqrt (∫ x in Set.Ioo u v, (g x) ^ 2) := by
    intro n
    set A := Real.sqrt (∫ x in Set.Ioo u v, (g_n n x - g x) ^ 2)
    set B := Real.sqrt (∫ x in Set.Ioo u v, (g x) ^ 2)
    have hA_sq : A ^ 2 = ∫ x in Set.Ioo u v, (g_n n x - g x) ^ 2 :=
      Real.sq_sqrt (setIntegral_nonneg measurableSet_Ioo fun _ _ => sq_nonneg _)
    have hB_sq : B ^ 2 = ∫ x in Set.Ioo u v, (g x) ^ 2 :=
      Real.sq_sqrt (setIntegral_nonneg measurableSet_Ioo fun _ _ => sq_nonneg _)
    by_cases hA0 : A = 0
    · have h0 : ∫ x in Set.Ioo u v, (g_n n x - g x) ^ 2 = 0 := by rw [← hA_sq, hA0]; simp
      have hae : (fun x => (g_n n x - g x) ^ 2) =ᵐ[volume.restrict (Set.Ioo u v)] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) (hInt _ (((hg_n n).sub hg).pow 2))).mp h0
      have hprod0 : ∫ x in Set.Ioo u v, (g_n n x - g x) * g x = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hae] with x hx
        have : g_n n x - g x = 0 := sq_eq_zero_iff.mp hx
        simp [this]
      rw [hprod0, abs_zero, hA0, zero_mul]
    · by_cases hB0 : B = 0
      · have h0 : ∫ x in Set.Ioo u v, (g x) ^ 2 = 0 := by rw [← hB_sq, hB0]; simp
        have hae : (fun x => (g x) ^ 2) =ᵐ[volume.restrict (Set.Ioo u v)] 0 :=
          (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) (hInt _ (hg.pow 2))).mp h0
        have hprod0 : ∫ x in Set.Ioo u v, (g_n n x - g x) * g x = 0 := by
          refine integral_eq_zero_of_ae ?_
          filter_upwards [hae] with x hx
          have : g x = 0 := sq_eq_zero_iff.mp hx
          simp [this]
        rw [hprod0, abs_zero, hB0, mul_zero]
      · have hA_pos : 0 < A := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hA0)
        have hB_pos : 0 < B := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hB0)
        have hpt : ∀ x : ℝ, |(g_n n x - g x) * g x| ≤
            (B / (2 * A)) * (g_n n x - g x) ^ 2 + (A / (2 * B)) * (g x) ^ 2 := fun x => by
          have hsq : 0 ≤ (Real.sqrt (B / A) * |g_n n x - g x| - Real.sqrt (A / B) * |g x|) ^ 2 := sq_nonneg _
          have h1 : (Real.sqrt (B / A) * |g_n n x - g x|) ^ 2 = (B / A) * (g_n n x - g x) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (div_nonneg hB_pos.le hA_pos.le), sq_abs]
          have h2 : (Real.sqrt (A / B) * |g x|) ^ 2 = (A / B) * (g x) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (div_nonneg hA_pos.le hB_pos.le), sq_abs]
          have h3 : Real.sqrt (B / A) * Real.sqrt (A / B) = 1 := by
            rw [← Real.sqrt_mul (div_nonneg hB_pos.le hA_pos.le), show (B / A) * (A / B) = 1 by field_simp, Real.sqrt_one]
          have hcross : 2 * (Real.sqrt (B / A) * |g_n n x - g x|) * (Real.sqrt (A / B) * |g x|) =
              2 * (|g_n n x - g x| * |g x|) := by
            calc 2 * (Real.sqrt (B / A) * |g_n n x - g x|) * (Real.sqrt (A / B) * |g x|)
                = 2 * (Real.sqrt (B / A) * Real.sqrt (A / B)) * (|g_n n x - g x| * |g x|) := by ring
              _ = 2 * (|g_n n x - g x| * |g x|) := by rw [h3]; ring
          have hdiv1 : B / (2 * A) = (B / A) / 2 := by ring
          have hdiv2 : A / (2 * B) = (A / B) / 2 := by ring
          rw [abs_mul, hdiv1, hdiv2]
          nlinarith
        have hI1 : IntegrableOn (fun x => (B / (2 * A)) * (g_n n x - g x) ^ 2) (Set.Ioo u v) :=
          (hInt (fun x => (g_n n x - g x) ^ 2) (((hg_n n).sub hg).pow 2)).const_mul (B / (2 * A))
        have hI2 : IntegrableOn (fun x => (A / (2 * B)) * (g x) ^ 2) (Set.Ioo u v) :=
          (hInt (fun x => (g x) ^ 2) (hg.pow 2)).const_mul (A / (2 * B))
        calc |∫ x in Set.Ioo u v, (g_n n x - g x) * g x|
            ≤ ∫ x in Set.Ioo u v, |(g_n n x - g x) * g x| := abs_integral_le_integral_abs
          _ ≤ ∫ x in Set.Ioo u v, ((B / (2 * A)) * (g_n n x - g x) ^ 2 + (A / (2 * B)) * (g x) ^ 2) :=
              setIntegral_mono_on (hInt (fun x => |(g_n n x - g x) * g x|) ((((hg_n n).sub hg).mul hg).abs))
                (hI1.add hI2) measurableSet_Ioo fun x _ => hpt x
          _ = (B / (2 * A)) * A ^ 2 + (A / (2 * B)) * B ^ 2 := by
              rw [integral_add hI1 hI2, integral_const_mul, integral_const_mul, ← hA_sq, ← hB_sq]
          _ = A * B := by field_simp [hA_pos.ne', hB_pos.ne']; ring
  have hdiff_lim : Tendsto (fun n => ∫ x in Set.Ioo u v, (g_n n x - g x) * g x) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n => Real.sqrt (∫ x in Set.Ioo u v, (g_n n x - g x) ^ 2) *
      Real.sqrt (∫ x in Set.Ioo u v, (g x) ^ 2)) (fun n => by simpa [Real.norm_eq_abs] using hCS n) ?_
    have hsqrt : Tendsto (fun n => Real.sqrt (∫ x in Set.Ioo u v, (g_n n x - g x) ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp hlim
    simpa [Real.sqrt_zero] using hsqrt.mul_const (Real.sqrt (∫ x in Set.Ioo u v, (g x) ^ 2))
  have hmul_lim : Tendsto (fun n => ∫ x in Set.Ioo u v, g_n n x * g x) atTop (𝓝 (∫ x in Set.Ioo u v, (g x) ^ 2)) := by
    have heq : ∀ n, ∫ x in Set.Ioo u v, g_n n x * g x =
        (∫ x in Set.Ioo u v, (g_n n x - g x) * g x) + ∫ x in Set.Ioo u v, (g x) ^ 2 := fun n => by
      have h1 := hInt (fun x => (g_n n x - g x) * g x) (((hg_n n).sub hg).mul hg)
      have h2 := hInt (fun x => (g x) ^ 2) (hg.pow 2)
      rw [← integral_add h1 h2]
      congr 1; ext x; ring
    simp_rw [heq]
    simpa using hdiff_lim.add_const (∫ x in Set.Ioo u v, (g x) ^ 2)
  refine ⟨?_, hmul_lim⟩
  have hsq_eq : ∀ n, ∫ x in Set.Ioo u v, (g_n n x) ^ 2 =
      (∫ x in Set.Ioo u v, (g_n n x - g x) ^ 2) + 2 * (∫ x in Set.Ioo u v, g_n n x * g x) -
      ∫ x in Set.Ioo u v, (g x) ^ 2 := fun n => by
    have h1 := hInt (fun x => (g_n n x - g x) ^ 2) (((hg_n n).sub hg).pow 2)
    have h2 := (hInt (fun x => g_n n x * g x) ((hg_n n).mul hg)).const_mul 2
    have h12 : IntegrableOn (fun x => (g_n n x - g x) ^ 2 + 2 * (g_n n x * g x)) (Set.Ioo u v) := h1.add h2
    have h3 := hInt (fun x => (g x) ^ 2) (hg.pow 2)
    rw [← integral_const_mul, ← integral_add h1 h2, ← integral_sub h12 h3]
    congr 1; ext x; ring
  simp_rw [hsq_eq]
  have hlim2 := (hlim.add (hmul_lim.const_mul 2)).sub_const (∫ x in Set.Ioo u v, (g x) ^ 2)
  convert hlim2 using 2; ring

/-- Product `L²(G)` convergence from 1D `L²` convergence in each coordinate. -/
lemma tendsto_prod_L2_box {k : ℕ} {l : ℝ} (hl : 0 < l)
    {a b : Fin k → ℝ} (hab : ∀ i, a i < b i)
    (f₀_n : ℕ → ℝ → ℝ) (f₀ : ℝ → ℝ) (f_n : ℕ → Fin k → ℝ → ℝ) (f : Fin k → ℝ → ℝ)
    (hf₀_n : ∀ n, Continuous (f₀_n n)) (hf₀ : Continuous f₀)
    (hf_n : ∀ n i, Continuous (f_n n i)) (hf : ∀ i, Continuous (f i))
    (hlim₀ : Tendsto (fun n => ∫ t in Set.Ioo (0 : ℝ) l, (f₀_n n t - f₀ t) ^ 2) atTop (𝓝 0))
    (hlim : ∀ i, Tendsto (fun n => ∫ x in Set.Ioo (a i) (b i), (f_n n i x - f i x) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ p in slabInterior l (boxSlab l a b),
      (f₀_n n p.1 * (∏ i : Fin k, f_n n i (p.2 i)) - f₀ p.1 * (∏ i : Fin k, f i (p.2 i))) ^ 2)
      atTop (𝓝 0) := by
  have h0 := tendsto_sq_and_mul_of_tendsto_L2_1d hl hf₀_n hf₀ hlim₀
  have hi := fun i => tendsto_sq_and_mul_of_tendsto_L2_1d (hab i) (fun n => hf_n n i) (hf i) (hlim i)
  have hK_cpt : IsCompact (Set.Icc 0 l ×ˢ
      (WithLp.toLp 2 '' Set.univ.pi (fun i : Fin k => Set.Icc (a i) (b i)))) :=
    isCompact_Icc.prod ((isCompact_univ_pi fun i => isCompact_Icc).image
      (PiLp.continuous_toLp 2 (fun _ : Fin k => ℝ)))
  have hG_sub : slabInterior l (boxSlab l a b) ⊆ Set.Icc 0 l ×ˢ
      (WithLp.toLp 2 '' Set.univ.pi (fun i : Fin k => Set.Icc (a i) (b i))) := by
    rw [slabInterior_boxSlab hl a b]
    rintro ⟨t, y⟩ ⟨ht, hy⟩
    exact ⟨⟨ht.1.le, ht.2.le⟩, WithLp.ofLp y, fun i _ => ⟨(hy i).1.le, (hy i).2.le⟩, rfl⟩
  have hIntG : ∀ (H : SlabPoint k → ℝ), Continuous H → IntegrableOn H (slabInterior l (boxSlab l a b)) :=
    fun H hH => (hH.continuousOn.integrableOn_compact hK_cpt).mono_set hG_sub
  have hexpand : ∀ n : ℕ,
      ∫ p in slabInterior l (boxSlab l a b),
        (f₀_n n p.1 * (∏ i : Fin k, f_n n i (p.2 i)) - f₀ p.1 * (∏ i : Fin k, f i (p.2 i))) ^ 2 =
      (∫ t in Set.Ioo (0 : ℝ) l, (f₀_n n t) ^ 2) * (∏ i : Fin k, ∫ x in Set.Ioo (a i) (b i), (f_n n i x) ^ 2) -
      2 * ((∫ t in Set.Ioo (0 : ℝ) l, f₀_n n t * f₀ t) *
        (∏ i : Fin k, ∫ x in Set.Ioo (a i) (b i), f_n n i x * f i x)) +
      (∫ t in Set.Ioo (0 : ℝ) l, (f₀ t) ^ 2) * (∏ i : Fin k, ∫ x in Set.Ioo (a i) (b i), (f i x) ^ 2) := by
    intro n
    let A : SlabPoint k → ℝ := fun p => f₀_n n p.1 * ∏ i : Fin k, f_n n i (p.2 i)
    let B : SlabPoint k → ℝ := fun p => f₀ p.1 * ∏ i : Fin k, f i (p.2 i)
    have hA_cont : Continuous A :=
      ((hf₀_n n).comp continuous_fst).mul
        (continuous_finset_prod_loc _ _ fun i _ => (hf_n n i).comp ((EuclideanSpace.proj i).continuous.comp continuous_snd))
    have hB_cont : Continuous B :=
      (hf₀.comp continuous_fst).mul
        (continuous_finset_prod_loc _ _ fun i _ => (hf i).comp ((EuclideanSpace.proj i).continuous.comp continuous_snd))
    have hpt : (fun p : SlabPoint k => (A p - B p) ^ 2) = fun p => (A p) ^ 2 - 2 * (A p * B p) + (B p) ^ 2 := by
      ext p; ring
    have hIA2 := hIntG (fun p => (A p) ^ 2) (hA_cont.pow 2)
    have hI2AB := (hIntG (fun p => A p * B p) (hA_cont.mul hB_cont)).const_mul 2
    have hI12 : IntegrableOn (fun p => (A p) ^ 2 - 2 * (A p * B p)) (slabInterior l (boxSlab l a b)) := hIA2.sub hI2AB
    have hIB2 := hIntG (fun p => (B p) ^ 2) (hB_cont.pow 2)
    rw [show (fun p : SlabPoint k => (f₀_n n p.1 * (∏ i, f_n n i (p.2 i)) - f₀ p.1 * (∏ i, f i (p.2 i))) ^ 2) =
        fun p => (A p) ^ 2 - 2 * (A p * B p) + (B p) ^ 2 from hpt]
    rw [integral_add hI12 hIB2, integral_sub hIA2 hI2AB, integral_const_mul]
    have h1 : ∫ p in slabInterior l (boxSlab l a b), (A p) ^ 2 =
        (∫ t in Set.Ioo (0 : ℝ) l, (f₀_n n t) ^ 2) * ∏ i : Fin k, ∫ x in Set.Ioo (a i) (b i), (f_n n i x) ^ 2 := by
      have hrew : (fun p : SlabPoint k => (A p) ^ 2) = fun p => (f₀_n n p.1) ^ 2 * ∏ i : Fin k, (f_n n i (p.2 i)) ^ 2 := by
        ext p; dsimp [A]; rw [mul_pow, Finset.prod_pow]
      rw [hrew]
      exact integral_slabInterior_boxSlab_prod hl hab _ _ ((hf₀_n n).pow 2) (fun i => (hf_n n i).pow 2)
    have h2 : ∫ p in slabInterior l (boxSlab l a b), A p * B p =
        (∫ t in Set.Ioo (0 : ℝ) l, f₀_n n t * f₀ t) * ∏ i : Fin k, ∫ x in Set.Ioo (a i) (b i), f_n n i x * f i x := by
      have hrew : (fun p : SlabPoint k => A p * B p) =
          fun p => (f₀_n n p.1 * f₀ p.1) * ∏ i : Fin k, (f_n n i (p.2 i) * f i (p.2 i)) := by
        ext p; dsimp [A, B]; rw [Finset.prod_mul_distrib]; ring
      rw [hrew]
      exact integral_slabInterior_boxSlab_prod hl hab _ _ ((hf₀_n n).mul hf₀) (fun i => (hf_n n i).mul (hf i))
    have h3 : ∫ p in slabInterior l (boxSlab l a b), (B p) ^ 2 =
        (∫ t in Set.Ioo (0 : ℝ) l, (f₀ t) ^ 2) * ∏ i : Fin k, ∫ x in Set.Ioo (a i) (b i), (f i x) ^ 2 := by
      have hrew : (fun p : SlabPoint k => (B p) ^ 2) = fun p => (f₀ p.1) ^ 2 * ∏ i : Fin k, (f i (p.2 i)) ^ 2 := by
        ext p; dsimp [B]; rw [mul_pow, Finset.prod_pow]
      rw [hrew]
      exact integral_slabInterior_boxSlab_prod hl hab _ _ (hf₀.pow 2) (fun i => (hf i).pow 2)
    rw [h1, h2, h3]
  simp_rw [hexpand]
  have hp1 : Tendsto (fun n => (∫ t in Set.Ioo (0 : ℝ) l, (f₀_n n t) ^ 2) *
      ∏ i : Fin k, ∫ x in Set.Ioo (a i) (b i), (f_n n i x) ^ 2) atTop
      (𝓝 ((∫ t in Set.Ioo (0 : ℝ) l, (f₀ t) ^ 2) * ∏ i : Fin k, ∫ x in Set.Ioo (a i) (b i), (f i x) ^ 2)) :=
    h0.1.mul (tendsto_finset_prod_loc _ _ _ fun i _ => (hi i).1)
  have hp2 : Tendsto (fun n => (∫ t in Set.Ioo (0 : ℝ) l, f₀_n n t * f₀ t) *
      ∏ i : Fin k, ∫ x in Set.Ioo (a i) (b i), f_n n i x * f i x) atTop
      (𝓝 ((∫ t in Set.Ioo (0 : ℝ) l, (f₀ t) ^ 2) * ∏ i : Fin k, ∫ x in Set.Ioo (a i) (b i), (f i x) ^ 2)) :=
    h0.2.mul (tendsto_finset_prod_loc _ _ _ fun i _ => (hi i).2)
  have hall := (hp1.sub (hp2.const_mul 2)).add_const
    ((∫ t in Set.Ioo (0 : ℝ) l, (f₀ t) ^ 2) * ∏ i : Fin k, ∫ x in Set.Ioo (a i) (b i), (f i x) ^ 2)
  convert hall using 2; ring

set_option maxHeartbeats 800000 in
/-- Existence of the `H¹₀(G)` mode family `m_j` for `boxSlab l a b`, representing
`(sFunc E l t r_j - α t) * boxSine a b j y` with polynomial `H¹` norm growth `O(1 + r_j)`. -/
lemma exists_boxModes {k : ℕ} {E l : ℝ} (hl : 0 < l) (hE : E < Real.pi ^ 2 / l ^ 2)
    {a b : Fin k → ℝ} (hab : ∀ i, a i < b i) :
    let rα : ℝ := min (l / 4) (1 / 2)
    let α : ℝ → ℝ := fun t => etaCutoff (t / rα)
    ∃ (C_mode : ℝ) (m : (Fin k → ℕ) → H10Space k l (boxSlab l a b)),
      0 < C_mode ∧
      (∀ j, ‖m j‖ ≤ C_mode * (1 + boxFreq a b j)) ∧
      (∀ j, (toL2SlabCLM k l (boxSlab l a b) (m j) : SlabPoint k → ℝ) =ᵐ[volume]
        (slabInterior l (boxSlab l a b)).indicator
          (fun p => (sFunc E l p.1 (boxFreq a b j) - α p.1) * boxSine a b j p.2)) ∧
      (∀ j (v : SlabTestFn k (slabInterior l (boxSlab l a b))),
        energyForm k E l (boxSlab l a b) (toH10 v) (m j) =
          -slabForm E v.toFun (fun p => α p.1 * boxSine a b j p.2)) := by
  intro rα α
  have hrα_pos : 0 < rα := lt_min (by linarith) (by norm_num)
  have hα_cd : ContDiff ℝ (∞ : WithTop ℕ∞) α :=
    contDiff_etaCutoff.comp (contDiff_id.div_const rα)
  have hα0 : α 0 = 1 := by simp [α, etaCutoff_zero]
  have hαl : α l = 0 := by
    dsimp [α]
    exact etaCutoff_eq_zero_of_ge ((one_le_div hrα_pos).mpr (by
      have := min_le_left (l / 4) (1 / 2); linarith))
  -- Uniform bounds on α and α' on [0, l]
  obtain ⟨M_α, hMα⟩ := isCompact_Icc (a := (0 : ℝ)) (b := l) |>.exists_bound_of_continuousOn
    hα_cd.continuous.continuousOn
  obtain ⟨M_α', hMα'⟩ := isCompact_Icc (a := (0 : ℝ)) (b := l) |>.exists_bound_of_continuousOn
    ((hα_cd.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).continuous_deriv le_rfl).continuousOn
  obtain ⟨C_s, hCs_pos, hCs⟩ := sFunc_le_const hl hE
  obtain ⟨C_d, hCd_pos, hCd⟩ := abs_deriv_sFunc_le hl hE
  -- Choose positive δ₀ < min(l/4, min_i (b_i - a_i)/4)
  have hδ₀_ex : ∃ δ₀ > 0, δ₀ < l / 4 ∧ ∀ i : Fin k, δ₀ < (b i - a i) / 4 := by
    by_cases hk : Nonempty (Fin k)
    · let S : Finset ℝ := Finset.univ.image (fun i : Fin k => (b i - a i) / 4)
      have hSne : S.Nonempty := Finset.Nonempty.image Finset.univ_nonempty _
      set m_min := S.min' hSne
      have hm_pos : 0 < m_min := by
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.min'_mem S hSne)
        dsimp [m_min]; rw [← hi]; linarith [hab i]
      refine ⟨min (l / 8) (m_min / 2), lt_min (by linarith) (by linarith),
        lt_of_le_of_lt (min_le_left _ _) (by linarith), fun i => ?_⟩
      have hle : m_min ≤ (b i - a i) / 4 := Finset.min'_le S _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      linarith [min_le_right (l / 8) (m_min / 2)]
    · refine ⟨l / 8, by linarith, by linarith, fun i => False.elim (hk ⟨i⟩)⟩
  obtain ⟨δ₀, hδ₀_pos, hδ₀_l, hδ₀_b⟩ := hδ₀_ex
  -- For each j, construct the sequence of smooth test functions in G and take its H¹₀ limit
  have hex_j : ∀ j : Fin k → ℕ, ∃ mj : H10Space k l (boxSlab l a b),
      ‖mj‖ ^ 2 = ∫ t in Set.Ioo (0 : ℝ) l,
          ((sFunc E l t (boxFreq a b j) - α t) ^ 2 +
            (deriv (fun s => sFunc E l s (boxFreq a b j) - α s) t) ^ 2 +
            (boxFreq a b j) ^ 2 * (sFunc E l t (boxFreq a b j) - α t) ^ 2) ∧
      ((toL2SlabCLM k l (boxSlab l a b) mj : SlabPoint k → ℝ) =ᵐ[volume]
        (slabInterior l (boxSlab l a b)).indicator
          (fun p => (sFunc E l p.1 (boxFreq a b j) - α p.1) * boxSine a b j p.2)) ∧
      (∀ v : SlabTestFn k (slabInterior l (boxSlab l a b)),
        energyForm k E l (boxSlab l a b) (toH10 v) mj =
          -slabForm E v.toFun (fun p => α p.1 * boxSine a b j p.2)) := by
    intro j
    let r := boxFreq a b j
    let h₀ : ℝ → ℝ := fun t => sFunc E l t r - α t
    have hh₀_cd : ContDiff ℝ (∞ : WithTop ℕ∞) h₀ := (contDiff_sFunc E l r).sub hα_cd
    have hh₀_0 : h₀ 0 = 0 := by simp [h₀, sFunc_zero hl hE, hα0]
    have hh₀_l : h₀ l = 0 := by simp [h₀, sFunc_top, hαl]
    let φ : Fin k → ℝ → ℝ := fun i x => sine1d (a i) (b i) (j i) x
    have hφ_cd : ∀ i, ContDiff ℝ (∞ : WithTop ℕ∞) (φ i) := fun i => contDiff_sine1d (a i) (b i) (j i)
    have hφ_a : ∀ i, φ i (a i) = 0 := fun i => by simp [φ, sine1d]
    have hφ_b : ∀ i, φ i (b i) = 0 := fun i => by
      simp only [φ, sine1d]
      have hne : b i - a i ≠ 0 := (sub_pos.mpr (hab i)).ne'
      have harg : Real.pi * ((j i + 1 : ℕ) : ℝ) * (b i - a i) / (b i - a i) =
          ((j i + 1 : ℕ) : ℝ) * Real.pi := by field_simp [hne]
      rw [harg, Real.sin_nat_mul_pi, mul_zero]
    let δseq : ℕ → ℝ := fun n => δ₀ / ((n : ℝ) + 1)
    have hδseq_pos : ∀ n, 0 < δseq n := fun n => by dsimp [δseq]; positivity
    have hδseq_tendsto : Tendsto δseq atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ (Eventually.of_forall hδseq_pos)
      have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [δseq, div_eq_mul_inv] using h1.const_mul δ₀
    let g₀ : ℕ → ℝ → ℝ := fun n t => cutoff1d 0 l (δseq n) t * h₀ t
    let g : ℕ → Fin k → ℝ → ℝ := fun n i x => cutoff1d (a i) (b i) (δseq n) x * φ i x
    -- Bundle `F n : SlabTestFn k (slabInterior l (boxSlab l a b))`
    let F : ℕ → SlabTestFn k (slabInterior l (boxSlab l a b)) := fun n =>
      { toFun := fun p => g₀ n p.1 * ∏ i : Fin k, g n i (p.2 i)
        contDiff := by
          have hc0 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : SlabPoint k => g₀ n p.1) :=
            ((contDiff_cutoff1d 0 l (δseq n)).mul hh₀_cd).comp contDiff_fst
          have hcp : ∀ s : Finset (Fin k),
              ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : SlabPoint k => ∏ i ∈ s, g n i (p.2 i)) := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp [contDiff_const]
            | @insert i s hi ih =>
              have hgi : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : SlabPoint k => g n i (p.2 i)) :=
                ((contDiff_cutoff1d (a i) (b i) (δseq n)).mul (hφ_cd i)).comp
                  ((EuclideanSpace.proj i : Euc k →L[ℝ] ℝ).contDiff.comp contDiff_snd)
              convert hgi.mul ih using 1; ext p; simp [Finset.prod_insert hi]
          exact hc0.mul (hcp Finset.univ)
        hasCompactSupport := by
          let K : Set (SlabPoint k) := Set.Icc (δseq n) (l - δseq n) ×ˢ
            (WithLp.toLp 2 '' Set.univ.pi (fun i : Fin k => Set.Icc (a i + δseq n) (b i - δseq n)))
          have hK_cpt : IsCompact K :=
            isCompact_Icc.prod ((isCompact_univ_pi fun i => isCompact_Icc).image
              (PiLp.continuous_toLp 2 (fun _ : Fin k => ℝ)))
          refine HasCompactSupport.of_support_subset_isCompact hK_cpt fun p hp => ?_
          rw [Function.mem_support] at hp
          have h0_ne : g₀ n p.1 ≠ 0 := left_ne_zero_of_mul hp
          have hcut0 : cutoff1d 0 l (δseq n) p.1 ≠ 0 := left_ne_zero_of_mul h0_ne
          have ht_mem : p.1 ∈ Set.Icc (δseq n) (l - δseq n) := by
            have := tsupport_cutoff1d_subset (u := 0) (v := l) (hδseq_pos n) (subset_tsupport _ hcut0)
            simpa using this
          refine ⟨ht_mem, WithLp.ofLp p.2, fun i _ => ?_, rfl⟩
          have hprod_ne : (∏ m : Fin k, g n m (p.2 m)) ≠ 0 := right_ne_zero_of_mul hp
          have hgi_ne : g n i (p.2 i) ≠ 0 := fun h0 =>
            hprod_ne (Finset.prod_eq_zero (Finset.mem_univ i) h0)
          have hcuti : cutoff1d (a i) (b i) (δseq n) (p.2 i) ≠ 0 := left_ne_zero_of_mul hgi_ne
          exact tsupport_cutoff1d_subset (hδseq_pos n) (subset_tsupport _ hcuti)
        tsupport_subset := by
          let K : Set (SlabPoint k) := Set.Icc (δseq n) (l - δseq n) ×ˢ
            (WithLp.toLp 2 '' Set.univ.pi (fun i : Fin k => Set.Icc (a i + δseq n) (b i - δseq n)))
          have hK_closed : IsClosed K :=
            (isCompact_Icc.prod ((isCompact_univ_pi fun i => isCompact_Icc).image
              (PiLp.continuous_toLp 2 (fun _ : Fin k => ℝ)))).isClosed
          have hsubK : tsupport (fun p : SlabPoint k => g₀ n p.1 * ∏ i : Fin k, g n i (p.2 i)) ⊆ K := by
            refine closure_minimal (fun p hp => ?_) hK_closed
            rw [Function.mem_support] at hp
            have h0_ne : g₀ n p.1 ≠ 0 := left_ne_zero_of_mul hp
            have hcut0 : cutoff1d 0 l (δseq n) p.1 ≠ 0 := left_ne_zero_of_mul h0_ne
            have ht_mem : p.1 ∈ Set.Icc (δseq n) (l - δseq n) := by
              have := tsupport_cutoff1d_subset (u := 0) (v := l) (hδseq_pos n) (subset_tsupport _ hcut0)
              simpa using this
            refine ⟨ht_mem, WithLp.ofLp p.2, fun i _ => ?_, rfl⟩
            have hprod_ne : (∏ m : Fin k, g n m (p.2 m)) ≠ 0 := right_ne_zero_of_mul hp
            have hgi_ne : g n i (p.2 i) ≠ 0 := fun h0 =>
              hprod_ne (Finset.prod_eq_zero (Finset.mem_univ i) h0)
            have hcuti : cutoff1d (a i) (b i) (δseq n) (p.2 i) ≠ 0 := left_ne_zero_of_mul hgi_ne
            exact tsupport_cutoff1d_subset (hδseq_pos n) (subset_tsupport _ hcuti)
          refine hsubK.trans ?_
          rw [slabInterior_boxSlab hl a b]
          rintro ⟨t, y⟩ ⟨ht, ⟨x, hx, rfl⟩⟩
          exact ⟨⟨by linarith [ht.1, hδseq_pos n], by linarith [ht.2, hδseq_pos n]⟩,
            fun i => ⟨by linarith [(hx i (Set.mem_univ i)).1, hδseq_pos n],
              by linarith [(hx i (Set.mem_univ i)).2, hδseq_pos n]⟩⟩ }
    -- Partial derivatives of `F n`
    have hpdT_F : ∀ n (p : SlabPoint k), pdT (F n).toFun p = deriv (g₀ n) p.1 * ∏ i : Fin k, g n i (p.2 i) := by
      intro n p
      have hcd1 : ContDiff ℝ (1 : WithTop ℕ∞) (F n).toFun := (F n).contDiff.of_le (by simp)
      have hpath := hasDerivAt_slabT p
      have hfd : HasFDerivAt (F n).toFun (fderiv ℝ (F n).toFun p) (p.1 + (0 : ℝ), p.2) := by
        simpa using (hcd1.differentiable one_ne_zero p).hasFDerivAt
      have h1 : HasDerivAt (fun s : ℝ => (F n).toFun (p.1 + s, p.2)) (pdT (F n).toFun p) 0 :=
        hfd.comp_hasDerivAt (0 : ℝ) hpath
      have hg0_cd1 : ContDiff ℝ (1 : WithTop ℕ∞) (g₀ n) :=
        ((contDiff_cutoff1d 0 l (δseq n)).mul hh₀_cd).of_le (by simp)
      have h2 : HasDerivAt (fun s : ℝ => g₀ n (p.1 + s) * ∏ i : Fin k, g n i (p.2 i))
          (deriv (g₀ n) p.1 * ∏ i : Fin k, g n i (p.2 i)) 0 := by
        have ha : HasDerivAt (fun s : ℝ => p.1 + s) 1 (0 : ℝ) := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_add p.1
        have hb : HasDerivAt (g₀ n) (deriv (g₀ n) p.1) (p.1 + 0) := by
          simpa using (hg0_cd1.differentiable one_ne_zero p.1).hasDerivAt
        have hc := hb.comp (0 : ℝ) ha
        rw [mul_one] at hc
        exact hc.mul_const _
      exact h1.unique h2
    have hpdY_F : ∀ n (m : Fin k) (p : SlabPoint k),
        pdY m (F n).toFun p = g₀ n p.1 * (deriv (g n m) (p.2 m) *
          ∏ i ∈ Finset.univ.erase m, g n i (p.2 i)) := by
      intro n m p
      have hcd1 : ContDiff ℝ (1 : WithTop ℕ∞) (F n).toFun := (F n).contDiff.of_le (by simp)
      have hpath := hasDerivAt_slabY p m
      have hfd : HasFDerivAt (F n).toFun (fderiv ℝ (F n).toFun p)
          (p.1, p.2 + (0 : ℝ) • EuclideanSpace.single m (1 : ℝ)) := by
        simpa using (hcd1.differentiable one_ne_zero p).hasFDerivAt
      have h1 : HasDerivAt (fun s : ℝ => (F n).toFun (p.1, p.2 + s • EuclideanSpace.single m (1 : ℝ)))
          (pdY m (F n).toFun p) 0 := hfd.comp_hasDerivAt (0 : ℝ) hpath
      have hpeq : (fun s : ℝ => (F n).toFun (p.1, p.2 + s • EuclideanSpace.single m (1 : ℝ))) =
          fun s => g₀ n p.1 * (g n m (p.2 m + s) * ∏ i ∈ Finset.univ.erase m, g n i (p.2 i)) := by
        ext s; dsimp [F]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m)]
        congr 2
        · simp [EuclideanSpace.single]
        · refine Finset.prod_congr rfl fun i hi => ?_
          have him : i ≠ m := (Finset.mem_erase.mp hi).1
          simp [EuclideanSpace.single, him]
      have hgm_cd1 : ContDiff ℝ (1 : WithTop ℕ∞) (g n m) :=
        ((contDiff_cutoff1d (a m) (b m) (δseq n)).mul (hφ_cd m)).of_le (by simp)
      have h2 : HasDerivAt (fun s : ℝ => g₀ n p.1 * (g n m (p.2 m + s) * ∏ i ∈ Finset.univ.erase m, g n i (p.2 i)))
          (g₀ n p.1 * (deriv (g n m) (p.2 m) * ∏ i ∈ Finset.univ.erase m, g n i (p.2 i))) 0 := by
        have ha : HasDerivAt (fun s : ℝ => p.2 m + s) 1 (0 : ℝ) := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_add (p.2 m)
        have hb : HasDerivAt (g n m) (deriv (g n m) (p.2 m)) (p.2 m + 0) := by
          simpa using (hgm_cd1.differentiable one_ne_zero (p.2 m)).hasDerivAt
        have hc := hb.comp (0 : ℝ) ha
        rw [mul_one] at hc
        exact (hc.mul_const _).const_mul _
      rw [hpeq] at h1
      exact h1.unique h2
    -- 1D convergence for g₀ and g_i in L² and deriv L²
    have h1d_0 := tendsto_cutoff1d_H1 hl hh₀_cd hh₀_0 hh₀_l
    have h1d_0_L2 : Tendsto (fun n => ∫ t in Set.Ioo (0 : ℝ) l, (g₀ n t - h₀ t) ^ 2) atTop (𝓝 0) :=
      h1d_0.1.comp hδseq_tendsto
    have h1d_0_dL2 : Tendsto (fun n => ∫ t in Set.Ioo (0 : ℝ) l, (deriv (g₀ n) t - deriv h₀ t) ^ 2) atTop (𝓝 0) :=
      h1d_0.2.comp hδseq_tendsto
    have h1d_i := fun i => tendsto_cutoff1d_H1 (hab i) (hφ_cd i) (hφ_a i) (hφ_b i)
    have h1d_i_L2 : ∀ i, Tendsto (fun n => ∫ x in Set.Ioo (a i) (b i), (g n i x - φ i x) ^ 2) atTop (𝓝 0) :=
      fun i => (h1d_i i).1.comp hδseq_tendsto
    have h1d_i_dL2 : ∀ i, Tendsto (fun n => ∫ x in Set.Ioo (a i) (b i),
        (deriv (g n i) x - deriv (φ i) x) ^ 2) atTop (𝓝 0) :=
      fun i => (h1d_i i).2.comp hδseq_tendsto
    -- Product L² convergence for F, pdT F, pdY m F
    have hg₀_cont : ∀ n, Continuous (g₀ n) := fun n => ((contDiff_cutoff1d 0 l (δseq n)).mul hh₀_cd).continuous
    have hdg₀_cont : ∀ n, Continuous (deriv (g₀ n)) := fun n =>
      (((contDiff_cutoff1d 0 l (δseq n)).mul hh₀_cd).of_le (by simp)).continuous_deriv le_rfl
    have hdh₀_cont : Continuous (deriv h₀) := (hh₀_cd.of_le (by simp)).continuous_deriv le_rfl
    have hg_cont : ∀ n i, Continuous (g n i) := fun n i =>
      ((contDiff_cutoff1d (a i) (b i) (δseq n)).mul (hφ_cd i)).continuous
    have hdg_cont : ∀ n i, Continuous (deriv (g n i)) := fun n i =>
      (((contDiff_cutoff1d (a i) (b i) (δseq n)).mul (hφ_cd i)).of_le (by simp)).continuous_deriv le_rfl
    have hdφ_cont : ∀ i, Continuous (deriv (φ i)) := fun i =>
      ((hφ_cd i).of_le (by simp)).continuous_deriv le_rfl
    let LimF : SlabPoint k → ℝ := fun p => h₀ p.1 * ∏ i : Fin k, φ i (p.2 i)
    let LimT : SlabPoint k → ℝ := fun p => deriv h₀ p.1 * ∏ i : Fin k, φ i (p.2 i)
    let LimY : Fin k → SlabPoint k → ℝ := fun m p =>
      h₀ p.1 * ∏ i : Fin k, (if i = m then deriv (φ m) (p.2 i) else φ i (p.2 i))
    have hL2_F : Tendsto (fun n => ∫ p in slabInterior l (boxSlab l a b), ((F n).toFun p - LimF p) ^ 2) atTop (𝓝 0) :=
      tendsto_prod_L2_box hl hab g₀ h₀ g φ hg₀_cont hh₀_cd.continuous hg_cont (fun i => (hφ_cd i).continuous)
        h1d_0_L2 h1d_i_L2
    have hL2_T : Tendsto (fun n => ∫ p in slabInterior l (boxSlab l a b), (pdT (F n).toFun p - LimT p) ^ 2) atTop (𝓝 0) := by
      have hrew : ∀ n, (fun p => (pdT (F n).toFun p - LimT p) ^ 2) =
          fun p => (deriv (g₀ n) p.1 * (∏ i, g n i (p.2 i)) - deriv h₀ p.1 * (∏ i, φ i (p.2 i))) ^ 2 := by
        intro n; ext p; rw [hpdT_F n p]
      simp_rw [hrew]
      exact tendsto_prod_L2_box hl hab (fun n => deriv (g₀ n)) (deriv h₀) g φ
        hdg₀_cont hdh₀_cont hg_cont (fun i => (hφ_cd i).continuous) h1d_0_dL2 h1d_i_L2
    have hL2_Y : ∀ m : Fin k, Tendsto (fun n => ∫ p in slabInterior l (boxSlab l a b),
        (pdY m (F n).toFun p - LimY m p) ^ 2) atTop (𝓝 0) := by
      intro m
      let g_m : ℕ → Fin k → ℝ → ℝ := fun n i => if i = m then deriv (g n m) else g n i
      let φ_m : Fin k → ℝ → ℝ := fun i => if i = m then deriv (φ m) else φ i
      have hrew : ∀ n p, pdY m (F n).toFun p = g₀ n p.1 * ∏ i : Fin k, g_m n i (p.2 i) := by
        intro n p; rw [hpdY_F n m p, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m)]
        congr 1; simp only [g_m, ↓reduceIte]; congr 1
        refine Finset.prod_congr rfl fun i hi => ?_
        have him : i ≠ m := (Finset.mem_erase.mp hi).1
        simp [him]
      have hrew2 : ∀ p, LimY m p = h₀ p.1 * ∏ i : Fin k, φ_m i (p.2 i) := fun p => by
        dsimp [LimY, φ_m]; congr 1; refine Finset.prod_congr rfl fun i _ => by split_ifs <;> rfl
      simp_rw [hrew, hrew2]
      refine tendsto_prod_L2_box hl hab g₀ h₀ g_m φ_m hg₀_cont hh₀_cd.continuous
        (fun n i => by dsimp [g_m]; by_cases him : i = m <;> simp [him, hdg_cont, hg_cont])
        (fun i => by dsimp [φ_m]; by_cases him : i = m <;> simp [him, hdφ_cont, (hφ_cd i).continuous])
        h1d_0_L2 (fun i => by
          dsimp [g_m, φ_m]
          by_cases him : i = m
          · subst him; simpa using h1d_i_dL2 i
          · simpa [him] using h1d_i_L2 i)
    -- Helper: total H¹ err_n → 0
    let err : ℕ → ℝ := fun n =>
      (∫ p in slabInterior l (boxSlab l a b), ((F n).toFun p - LimF p) ^ 2) +
      (∫ p in slabInterior l (boxSlab l a b), (pdT (F n).toFun p - LimT p) ^ 2) +
      ∑ m : Fin k, ∫ p in slabInterior l (boxSlab l a b), (pdY m (F n).toFun p - LimY m p) ^ 2
    have herr_lim : Tendsto err atTop (𝓝 0) := by
      have hs : Tendsto (fun n => ∑ m : Fin k, ∫ p in slabInterior l (boxSlab l a b),
          (pdY m (F n).toFun p - LimY m p) ^ 2) atTop (𝓝 0) := by
        simpa using tendsto_finset_sum_loc Finset.univ _ _ fun m _ => hL2_Y m
      simpa [err] using (hL2_F.add hL2_T).add hs
    -- Show `‖F n - F m‖² ≤ 2 * err n + 2 * err m`
    have hK_cpt : IsCompact (Set.Icc 0 l ×ˢ
        (WithLp.toLp 2 '' Set.univ.pi (fun i : Fin k => Set.Icc (a i) (b i)))) :=
      isCompact_Icc.prod ((isCompact_univ_pi fun i => isCompact_Icc).image
        (PiLp.continuous_toLp 2 (fun _ : Fin k => ℝ)))
    have hG_sub : slabInterior l (boxSlab l a b) ⊆ Set.Icc 0 l ×ˢ
        (WithLp.toLp 2 '' Set.univ.pi (fun i : Fin k => Set.Icc (a i) (b i))) := by
      rw [slabInterior_boxSlab hl a b]
      rintro ⟨t, y⟩ ⟨ht, hy⟩
      exact ⟨⟨ht.1.le, ht.2.le⟩, WithLp.ofLp y, fun i _ => ⟨(hy i).1.le, (hy i).2.le⟩, rfl⟩
    have hIntG : ∀ (H : SlabPoint k → ℝ), Continuous H → IntegrableOn H (slabInterior l (boxSlab l a b)) :=
      fun H hH => (hH.continuousOn.integrableOn_compact hK_cpt).mono_set hG_sub
    have hLimF_cont : Continuous LimF :=
      (hh₀_cd.continuous.comp continuous_fst).mul
        (continuous_finset_prod_loc _ _ fun i _ => (hφ_cd i).continuous.comp ((EuclideanSpace.proj i).continuous.comp continuous_snd))
    have hLimT_cont : Continuous LimT :=
      (hdh₀_cont.comp continuous_fst).mul
        (continuous_finset_prod_loc _ _ fun i _ => (hφ_cd i).continuous.comp ((EuclideanSpace.proj i).continuous.comp continuous_snd))
    have hLimY_cont : ∀ m, Continuous (LimY m) := fun m =>
      (hh₀_cd.continuous.comp continuous_fst).mul
        (continuous_finset_prod_loc _ _ fun i _ => by
          by_cases him : i = m
          · subst him
            have hc : Continuous (fun p : SlabPoint k => deriv (φ i) (p.2 i)) :=
              (hdφ_cont i).comp ((EuclideanSpace.proj i).continuous.comp continuous_snd)
            simpa only [↓reduceIte] using hc
          · have hc : Continuous (fun p : SlabPoint k => φ i (p.2 i)) :=
              (hφ_cd i).continuous.comp ((EuclideanSpace.proj i).continuous.comp continuous_snd)
            simpa only [him, ↓reduceIte] using hc)
    have hnorm_diff_sq : ∀ n₁ n₂ : ℕ, ‖F n₁ - F n₂‖ ^ 2 ≤ 2 * err n₁ + 2 * err n₂ := by
      intro n₁ n₂
      have hsq : ‖F n₁ - F n₂‖ ^ 2 = h1Inner (F n₁ - F n₂).toFun (F n₁ - F n₂).toFun := by
        rw [← real_inner_self_eq_norm_sq]; rfl
      rw [hsq]; unfold h1Inner gradInner
      have hsupp : ∀ p : SlabPoint k, p ∉ slabInterior l (boxSlab l a b) →
          (F n₁ - F n₂).toFun p = 0 ∧ pdT (F n₁ - F n₂).toFun p = 0 ∧
          ∀ m : Fin k, pdY m (F n₁ - F n₂).toFun p = 0 := by
        intro p hp
        have h0 : (F n₁ - F n₂).toFun =ᶠ[𝓝 p] (0 : SlabPoint k → ℝ) := by
          have hcompl : (tsupport (F n₁ - F n₂).toFun)ᶜ ∈ 𝓝 p :=
            (isClosed_tsupport _).isOpen_compl.mem_nhds (fun hmem => hp ((F n₁ - F n₂).tsupport_subset hmem))
          filter_upwards [hcompl] with q hq
          by_contra hne; exact hq (subset_tsupport _ hne)
        refine ⟨h0.eq_of_nhds, ?_, fun m => ?_⟩
        · change fderiv ℝ (F n₁ - F n₂).toFun p (1, 0) = 0; rw [h0.fderiv_eq]; simp
        · change fderiv ℝ (F n₁ - F n₂).toFun p (0, EuclideanSpace.single m 1) = 0; rw [h0.fderiv_eq]; simp
      have hG_meas : MeasurableSet (slabInterior l (boxSlab l a b)) :=
        ((isOpen_boxSlab l a b).inter (isOpen_Ioo.prod isOpen_univ)).measurableSet
      have hset_eq : ∫ p : SlabPoint k, (pdT (F n₁ - F n₂).toFun p * pdT (F n₁ - F n₂).toFun p +
            (∑ m : Fin k, pdY m (F n₁ - F n₂).toFun p * pdY m (F n₁ - F n₂).toFun p) +
            (F n₁ - F n₂).toFun p * (F n₁ - F n₂).toFun p) =
          ∫ p in slabInterior l (boxSlab l a b), (pdT (F n₁ - F n₂).toFun p * pdT (F n₁ - F n₂).toFun p +
            (∑ m : Fin k, pdY m (F n₁ - F n₂).toFun p * pdY m (F n₁ - F n₂).toFun p) +
            (F n₁ - F n₂).toFun p * (F n₁ - F n₂).toFun p) := by
        rw [← integral_indicator hG_meas]; congr 1; ext p
        by_cases hp : p ∈ slabInterior l (boxSlab l a b)
        · rw [Set.indicator_of_mem hp]
        · rw [Set.indicator_of_notMem hp]
          obtain ⟨h1, h2, h3⟩ := hsupp p hp
          simp [h1, h2, h3]
      rw [hset_eq]
      have hpdT_sub : ∀ p, pdT (F n₁ - F n₂).toFun p = pdT (F n₁).toFun p - pdT (F n₂).toFun p := by
        intro p
        have hd1 := ((F n₁).contDiff.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).differentiable one_ne_zero p
        have hd2 := ((F n₂).contDiff.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).differentiable one_ne_zero p
        change fderiv ℝ ((F n₁).toFun + -(F n₂).toFun) p (1, 0) = _
        rw [fderiv_add hd1 hd2.neg, fderiv_neg]; simp [pdT, sub_eq_add_neg]
      have hpdY_sub : ∀ m p, pdY m (F n₁ - F n₂).toFun p = pdY m (F n₁).toFun p - pdY m (F n₂).toFun p := by
        intro m p
        have hd1 := ((F n₁).contDiff.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).differentiable one_ne_zero p
        have hd2 := ((F n₂).contDiff.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).differentiable one_ne_zero p
        change fderiv ℝ ((F n₁).toFun + -(F n₂).toFun) p (0, EuclideanSpace.single m 1) = _
        rw [fderiv_add hd1 hd2.neg, fderiv_neg]; simp [pdY, sub_eq_add_neg]
      have htri_int : ∀ (u₁ u₂ v : SlabPoint k → ℝ),
          Continuous u₁ → Continuous u₂ → Continuous v →
          ∫ p in slabInterior l (boxSlab l a b), (u₁ p - u₂ p) * (u₁ p - u₂ p) ≤
          2 * (∫ p in slabInterior l (boxSlab l a b), (u₁ p - v p) ^ 2) +
          2 * (∫ p in slabInterior l (boxSlab l a b), (u₂ p - v p) ^ 2) := by
        intro u₁ u₂ v hu₁ hu₂ hv
        have hI1 := (hIntG (fun p => (u₁ p - v p) ^ 2) ((hu₁.sub hv).pow 2)).const_mul 2
        have hI2 := (hIntG (fun p => (u₂ p - v p) ^ 2) ((hu₂.sub hv).pow 2)).const_mul 2
        rw [← integral_const_mul, ← integral_const_mul, ← integral_add hI1 hI2]
        refine setIntegral_mono_on (hIntG (fun p => (u₁ p - u₂ p) * (u₁ p - u₂ p)) ((hu₁.sub hu₂).mul (hu₁.sub hu₂)))
          (hI1.add hI2) hG_meas fun p _ => ?_
        have hsq_nn : 0 ≤ ((u₁ p - v p) + (u₂ p - v p)) ^ 2 := sq_nonneg _
        nlinarith
      have hcd1_sub : ContDiff ℝ (1 : WithTop ℕ∞) (F n₁ - F n₂).toFun := (F n₁ - F n₂).contDiff.of_le (by simp)
      have hIT : IntegrableOn (fun p => pdT (F n₁ - F n₂).toFun p * pdT (F n₁ - F n₂).toFun p)
          (slabInterior l (boxSlab l a b)) :=
        hIntG _ (((hcd1_sub.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
          ((hcd1_sub.continuous_fderiv one_ne_zero).clm_apply continuous_const))
      have hIYi : ∀ m : Fin k, IntegrableOn (fun p => pdY m (F n₁ - F n₂).toFun p * pdY m (F n₁ - F n₂).toFun p)
          (slabInterior l (boxSlab l a b)) := fun m =>
        hIntG _ (((hcd1_sub.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
          ((hcd1_sub.continuous_fderiv one_ne_zero).clm_apply continuous_const))
      have hIY : IntegrableOn (fun p => ∑ m : Fin k, pdY m (F n₁ - F n₂).toFun p * pdY m (F n₁ - F n₂).toFun p)
          (slabInterior l (boxSlab l a b)) :=
        hIntG _ (continuous_finset_sum_loc _ _ fun m _ =>
          ((hcd1_sub.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
            ((hcd1_sub.continuous_fderiv one_ne_zero).clm_apply continuous_const))
      have hIF : IntegrableOn (fun p => (F n₁ - F n₂).toFun p * (F n₁ - F n₂).toFun p)
          (slabInterior l (boxSlab l a b)) :=
        hIntG _ ((F n₁ - F n₂).contDiff.continuous.mul (F n₁ - F n₂).contDiff.continuous)
      have hITY : IntegrableOn (fun p => pdT (F n₁ - F n₂).toFun p * pdT (F n₁ - F n₂).toFun p +
          ∑ m : Fin k, pdY m (F n₁ - F n₂).toFun p * pdY m (F n₁ - F n₂).toFun p)
          (slabInterior l (boxSlab l a b)) := hIT.add hIY
      rw [integral_add hITY hIF, integral_add hIT hIY]
      have hsum_Y : ∫ p in slabInterior l (boxSlab l a b),
          ∑ m : Fin k, pdY m (F n₁ - F n₂).toFun p * pdY m (F n₁ - F n₂).toFun p =
          ∑ m : Fin k, ∫ p in slabInterior l (boxSlab l a b),
            pdY m (F n₁ - F n₂).toFun p * pdY m (F n₁ - F n₂).toFun p :=
        integral_finset_sum_loc Finset.univ _ fun m _ => hIYi m
      rw [hsum_Y]
      have hbT : ∫ p in slabInterior l (boxSlab l a b), pdT (F n₁ - F n₂).toFun p * pdT (F n₁ - F n₂).toFun p ≤
          2 * (∫ p in slabInterior l (boxSlab l a b), (pdT (F n₁).toFun p - LimT p) ^ 2) +
          2 * (∫ p in slabInterior l (boxSlab l a b), (pdT (F n₂).toFun p - LimT p) ^ 2) := by
        simp_rw [hpdT_sub]
        exact htri_int _ _ LimT
          (((F n₁).contDiff.of_le (by simp) |>.continuous_fderiv one_ne_zero).clm_apply continuous_const)
          (((F n₂).contDiff.of_le (by simp) |>.continuous_fderiv one_ne_zero).clm_apply continuous_const)
          hLimT_cont
      have hbF : ∫ p in slabInterior l (boxSlab l a b), (F n₁ - F n₂).toFun p * (F n₁ - F n₂).toFun p ≤
          2 * (∫ p in slabInterior l (boxSlab l a b), ((F n₁).toFun p - LimF p) ^ 2) +
          2 * (∫ p in slabInterior l (boxSlab l a b), ((F n₂).toFun p - LimF p) ^ 2) := by
        have heq_f : ∀ p, (F n₁ - F n₂).toFun p = (F n₁).toFun p - (F n₂).toFun p := fun p => by
          change (F n₁).toFun p + -(F n₂).toFun p = _; ring
        simp_rw [heq_f]
        exact htri_int _ _ LimF (F n₁).contDiff.continuous (F n₂).contDiff.continuous hLimF_cont
      have hbY : ∀ m : Fin k, ∫ p in slabInterior l (boxSlab l a b),
          pdY m (F n₁ - F n₂).toFun p * pdY m (F n₁ - F n₂).toFun p ≤
          2 * (∫ p in slabInterior l (boxSlab l a b), (pdY m (F n₁).toFun p - LimY m p) ^ 2) +
          2 * (∫ p in slabInterior l (boxSlab l a b), (pdY m (F n₂).toFun p - LimY m p) ^ 2) := by
        intro m; simp_rw [hpdY_sub]
        exact htri_int _ _ (LimY m)
          (((F n₁).contDiff.of_le (by simp) |>.continuous_fderiv one_ne_zero).clm_apply continuous_const)
          (((F n₂).contDiff.of_le (by simp) |>.continuous_fderiv one_ne_zero).clm_apply continuous_const)
          (hLimY_cont m)
      have hbY_sum : (∑ m : Fin k, ∫ p in slabInterior l (boxSlab l a b),
            pdY m (F n₁ - F n₂).toFun p * pdY m (F n₁ - F n₂).toFun p) ≤
          2 * (∑ m : Fin k, ∫ p in slabInterior l (boxSlab l a b), (pdY m (F n₁).toFun p - LimY m p) ^ 2) +
          2 * (∑ m : Fin k, ∫ p in slabInterior l (boxSlab l a b), (pdY m (F n₂).toFun p - LimY m p) ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun m _ => hbY m
      dsimp [err]; linarith
    -- Therefore `n ↦ toH10 (F n)` is Cauchy in `H10Space k l (boxSlab l a b)`!
    have hcauchy : CauchySeq (fun n => toH10 (F n)) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have hev := herr_lim.eventually (gt_mem_nhds (show (0 : ℝ) < ε ^ 2 / 4 by positivity))
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
      refine ⟨N, fun n₁ hn₁ n₂ hn₂ => ?_⟩
      rw [dist_eq_norm]
      have hdist : ‖toH10 (F n₁) - toH10 (F n₂)‖ = ‖F n₁ - F n₂‖ := by
        change ‖(F n₁ : H10Space k l (boxSlab l a b)) - (F n₂ : H10Space k l (boxSlab l a b))‖ = _
        rw [← UniformSpace.Completion.coe_sub, UniformSpace.Completion.norm_coe]
      rw [hdist]
      have hsq : ‖F n₁ - F n₂‖ ^ 2 < ε ^ 2 := by
        calc ‖F n₁ - F n₂‖ ^ 2 ≤ 2 * err n₁ + 2 * err n₂ := hnorm_diff_sq n₁ n₂
          _ < 2 * (ε ^ 2 / 4) + 2 * (ε ^ 2 / 4) := by linarith [hN n₁ hn₁, hN n₂ hn₂]
          _ = ε ^ 2 := by ring
      nlinarith [norm_nonneg (F n₁ - F n₂)]
    obtain ⟨mj, hmj_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
    refine ⟨mj, ?_, ?_, ?_⟩
    · -- Part A: `‖mj‖² = ∫_0^l (h₀² + (h₀')² + r² h₀²) dt`
      have hnorm_lim : Tendsto (fun n => ‖F n‖ ^ 2) atTop (𝓝 (‖mj‖ ^ 2)) := by
        have h1 : Tendsto (fun n => ‖toH10 (F n)‖ ^ 2) atTop (𝓝 (‖mj‖ ^ 2)) :=
          ((continuous_norm.pow 2).tendsto mj).comp hmj_lim
        simpa [toH10, UniformSpace.Completion.norm_coe] using h1
      -- Compute `lim_{n → ∞} ‖F n‖²` via 1D limits!
      have h1d_0_sq := (tendsto_sq_and_mul_of_tendsto_L2_1d hl hg₀_cont hh₀_cd.continuous h1d_0_L2).1
      have h1d_0_dsq := (tendsto_sq_and_mul_of_tendsto_L2_1d hl hdg₀_cont hdh₀_cont h1d_0_dL2).1
      have h1d_i_sq := fun i => (tendsto_sq_and_mul_of_tendsto_L2_1d (hab i) (fun n => hg_cont n i)
        (hφ_cd i).continuous (h1d_i_L2 i)).1
      have h1d_i_dsq := fun i => (tendsto_sq_and_mul_of_tendsto_L2_1d (hab i) (fun n => hdg_cont n i)
        (hdφ_cont i) (h1d_i_dL2 i)).1
      -- Each `∫_{a i}^{b i} (φ i)² = 1` and `∫_{a i}^{b i} (deriv (φ i))² = (π (j i + 1) / (b i - a i))²`!
      have hφ_L2 : ∀ i : Fin k, ∫ x in Set.Ioo (a i) (b i), (φ i x) ^ 2 = 1 := fun i => by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (hab i).le]
        have h1 := integral_sine_1d_ortho (hab i) (j i) (j i)
        simpa [φ, sine1d, sq] using h1
      have hφ_dL2 : ∀ i : Fin k, ∫ x in Set.Ioo (a i) (b i), (deriv (φ i) x) ^ 2 =
          (Real.pi * ((j i + 1 : ℕ) : ℝ) / (b i - a i)) ^ 2 := fun i => by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (hab i).le]
        -- Integrate by parts: ∫ (φ')² = [φ φ'] - ∫ φ φ'' = 0 + freq² * ∫ φ² = freq²!
        set freq := Real.pi * ((j i + 1 : ℕ) : ℝ) / (b i - a i)
        have hderiv_prod : ∀ x ∈ Set.uIcc (a i) (b i),
            HasDerivAt (fun t => φ i t * deriv (φ i) t)
              ((deriv (φ i) x) ^ 2 - freq ^ 2 * (φ i x) ^ 2) x := fun x _ => by
          have ha : HasDerivAt (φ i) (deriv (φ i) x) x :=
            ((hφ_cd i).of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).differentiable one_ne_zero x |>.hasDerivAt
          have hb : HasDerivAt (deriv (φ i)) (-(freq ^ 2) * φ i x) x := hasDerivAt_deriv_sine1d (a i) (b i) (j i) x
          have hm := ha.mul hb
          convert hm using 1; ring
        have hint : IntervalIntegrable (fun x => (deriv (φ i) x) ^ 2 - freq ^ 2 * (φ i x) ^ 2) volume (a i) (b i) :=
          (((hdφ_cont i).pow 2).sub (continuous_const.mul ((hφ_cd i).continuous.pow 2))).intervalIntegrable _ _
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_prod hint
        rw [hφ_b i, hφ_a i, zero_mul, zero_mul, sub_self] at hftc
        have hint1 : IntervalIntegrable (fun x => (deriv (φ i) x) ^ 2) volume (a i) (b i) :=
          ((hdφ_cont i).pow 2).intervalIntegrable _ _
        have hint2 : IntervalIntegrable (fun x => freq ^ 2 * (φ i x) ^ 2) volume (a i) (b i) :=
          (continuous_const.mul ((hφ_cd i).continuous.pow 2)).intervalIntegrable _ _
        rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul] at hftc
        have h1 : ∫ x in a i..b i, (φ i x) ^ 2 = 1 := by
          rw [intervalIntegral.integral_of_le (hab i).le, integral_Ioc_eq_integral_Ioo]; exact hφ_L2 i
        rw [h1, mul_one] at hftc
        linarith
      -- Express `‖F n‖²` via `integral_slabInterior_boxSlab_prod`
      have hFn_sq : ∀ n : ℕ, ‖F n‖ ^ 2 =
          (∫ t in Set.Ioo (0 : ℝ) l, (deriv (g₀ n) t) ^ 2) *
            (∏ i : Fin k, ∫ x in Set.Ioo (a i) (b i), (g n i x) ^ 2) +
          (∑ m : Fin k, (∫ t in Set.Ioo (0 : ℝ) l, (g₀ n t) ^ 2) *
            ∏ i : Fin k, ∫ x in Set.Ioo (a i) (b i), (if i = m then deriv (g n m) x else g n i x) ^ 2) +
          (∫ t in Set.Ioo (0 : ℝ) l, (g₀ n t) ^ 2) *
            (∏ i : Fin k, ∫ x in Set.Ioo (a i) (b i), (g n i x) ^ 2) := by
        intro n
        have hsq : ‖F n‖ ^ 2 = h1Inner (F n).toFun (F n).toFun := by
          rw [← real_inner_self_eq_norm_sq]; rfl
        rw [hsq]; unfold h1Inner gradInner
        have hG_meas : MeasurableSet (slabInterior l (boxSlab l a b)) :=
          ((isOpen_boxSlab l a b).inter (isOpen_Ioo.prod isOpen_univ)).measurableSet
        have hsupp : ∀ p : SlabPoint k, p ∉ slabInterior l (boxSlab l a b) →
            (F n).toFun p = 0 ∧ pdT (F n).toFun p = 0 ∧ ∀ m, pdY m (F n).toFun p = 0 := by
          intro p hp
          have h0 : (F n).toFun =ᶠ[𝓝 p] (0 : SlabPoint k → ℝ) := by
            have hcompl : (tsupport (F n).toFun)ᶜ ∈ 𝓝 p :=
              (isClosed_tsupport _).isOpen_compl.mem_nhds (fun hmem => hp ((F n).tsupport_subset hmem))
            filter_upwards [hcompl] with q hq
            by_contra hne; exact hq (subset_tsupport _ hne)
          refine ⟨h0.eq_of_nhds, ?_, fun m => ?_⟩
          · change fderiv ℝ (F n).toFun p (1, 0) = 0; rw [h0.fderiv_eq]; simp
          · change fderiv ℝ (F n).toFun p (0, EuclideanSpace.single m 1) = 0; rw [h0.fderiv_eq]; simp
        have hset_eq : ∫ p : SlabPoint k, (pdT (F n).toFun p * pdT (F n).toFun p +
              (∑ m : Fin k, pdY m (F n).toFun p * pdY m (F n).toFun p) + (F n).toFun p * (F n).toFun p) =
            ∫ p in slabInterior l (boxSlab l a b), (pdT (F n).toFun p * pdT (F n).toFun p +
              (∑ m : Fin k, pdY m (F n).toFun p * pdY m (F n).toFun p) + (F n).toFun p * (F n).toFun p) := by
          rw [← integral_indicator hG_meas]; congr 1; ext p
          by_cases hp : p ∈ slabInterior l (boxSlab l a b)
          · rw [Set.indicator_of_mem hp]
          · rw [Set.indicator_of_notMem hp]; obtain ⟨h1, h2, h3⟩ := hsupp p hp; simp [h1, h2, h3]
        rw [hset_eq]
        have hcd1 : ContDiff ℝ (1 : WithTop ℕ∞) (F n).toFun := (F n).contDiff.of_le (by simp)
        have hIT : IntegrableOn (fun p => pdT (F n).toFun p * pdT (F n).toFun p)
            (slabInterior l (boxSlab l a b)) :=
          hIntG _ (((hcd1.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
            ((hcd1.continuous_fderiv one_ne_zero).clm_apply continuous_const))
        have hIYi : ∀ m : Fin k, IntegrableOn (fun p => pdY m (F n).toFun p * pdY m (F n).toFun p)
            (slabInterior l (boxSlab l a b)) := fun m =>
          hIntG _ (((hcd1.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
            ((hcd1.continuous_fderiv one_ne_zero).clm_apply continuous_const))
        have hIY : IntegrableOn (fun p => ∑ m : Fin k, pdY m (F n).toFun p * pdY m (F n).toFun p)
            (slabInterior l (boxSlab l a b)) :=
          hIntG _ (continuous_finset_sum_loc _ _ fun m _ =>
            ((hcd1.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
              ((hcd1.continuous_fderiv one_ne_zero).clm_apply continuous_const))
        have hIF := hIntG (fun p => (F n).toFun p * (F n).toFun p) ((F n).contDiff.continuous.mul (F n).contDiff.continuous)
        have hITY : IntegrableOn (fun p => pdT (F n).toFun p * pdT (F n).toFun p +
            ∑ m : Fin k, pdY m (F n).toFun p * pdY m (F n).toFun p)
            (slabInterior l (boxSlab l a b)) := hIT.add hIY
        rw [integral_add hITY hIF, integral_add hIT hIY,
          integral_finset_sum_loc Finset.univ _ fun m _ => hIYi m]
        congr 1
        · congr 1
          · have hrew : (fun p => pdT (F n).toFun p * pdT (F n).toFun p) =
                fun p => (deriv (g₀ n) p.1) ^ 2 * ∏ i : Fin k, (g n i (p.2 i)) ^ 2 := by
              ext p; rw [hpdT_F n p, ← sq, mul_pow, Finset.prod_pow]
            rw [hrew]
            exact integral_slabInterior_boxSlab_prod hl hab _ _ ((hdg₀_cont n).pow 2) (fun i => (hg_cont n i).pow 2)
          · refine Finset.sum_congr rfl fun m _ => ?_
            have hrew : (fun p => pdY m (F n).toFun p * pdY m (F n).toFun p) =
                fun p => (g₀ n p.1) ^ 2 * ∏ i : Fin k, (if i = m then deriv (g n m) (p.2 i) else g n i (p.2 i)) ^ 2 := by
              ext p; rw [hpdY_F n m p, ← sq, mul_pow]
              congr 1
              rw [mul_pow, Finset.prod_pow]
              symm
              rw [← Finset.mul_prod_erase Finset.univ
                (fun i : Fin k => if i = m then deriv (g n m) (p.2 i) else g n i (p.2 i))
                (Finset.mem_univ m), if_pos rfl, mul_pow]
              congr 2; refine Finset.prod_congr rfl fun i hi => ?_
              have him : i ≠ m := (Finset.mem_erase.mp hi).1; simp [him]
            rw [hrew]
            exact integral_slabInterior_boxSlab_prod hl hab (fun t => (g₀ n t) ^ 2)
              (fun i x => (if i = m then deriv (g n m) x else g n i x) ^ 2)
              ((hg₀_cont n).pow 2)
              (fun i => by
                by_cases him : i = m
                · subst him; simp only [↓reduceIte]; exact (hdg_cont n i).pow 2
                · simp only [him, ↓reduceIte]; exact (hg_cont n i).pow 2)
        · have hrew : (fun p => (F n).toFun p * (F n).toFun p) =
              fun p => (g₀ n p.1) ^ 2 * ∏ i : Fin k, (g n i (p.2 i)) ^ 2 := by
            ext p; dsimp [F]; rw [← sq, mul_pow, Finset.prod_pow]
          rw [hrew]
          exact integral_slabInterior_boxSlab_prod hl hab _ _ ((hg₀_cont n).pow 2) (fun i => (hg_cont n i).pow 2)
      -- Take `n → ∞` in `hFn_sq`
      have hlim_rhs : Tendsto (fun n => ‖F n‖ ^ 2) atTop
          (𝓝 (∫ t in Set.Ioo (0 : ℝ) l,
            ((h₀ t) ^ 2 + (deriv h₀ t) ^ 2 + r ^ 2 * (h₀ t) ^ 2))) := by
        simp_rw [hFn_sq]
        have hT1 : Tendsto (fun n => (∫ t in Set.Ioo (0 : ℝ) l, (deriv (g₀ n) t) ^ 2) *
            ∏ i : Fin k, ∫ x in Set.Ioo (a i) (b i), (g n i x) ^ 2) atTop
            (𝓝 ((∫ t in Set.Ioo (0 : ℝ) l, (deriv h₀ t) ^ 2) * 1)) := by
          have hp := tendsto_finset_prod_loc Finset.univ _ _ fun i _ => h1d_i_sq i
          simp_rw [hφ_L2, Finset.prod_const_one] at hp
          exact h1d_0_dsq.mul hp
        have hT2 : Tendsto (fun n => ∑ m : Fin k, (∫ t in Set.Ioo (0 : ℝ) l, (g₀ n t) ^ 2) *
            ∏ i : Fin k, ∫ x in Set.Ioo (a i) (b i), (if i = m then deriv (g n m) x else g n i x) ^ 2) atTop
            (𝓝 (∑ m : Fin k, (∫ t in Set.Ioo (0 : ℝ) l, (h₀ t) ^ 2) *
              (Real.pi * ((j m + 1 : ℕ) : ℝ) / (b m - a m)) ^ 2)) := by
          refine tendsto_finset_sum_loc Finset.univ _ _ fun m _ => ?_
          have hp : Tendsto (fun n => ∏ i : Fin k, ∫ x in Set.Ioo (a i) (b i),
              (if i = m then deriv (g n m) x else g n i x) ^ 2) atTop
              (𝓝 (∏ i : Fin k, if i = m then (Real.pi * ((j m + 1 : ℕ) : ℝ) / (b m - a m)) ^ 2 else 1)) := by
            refine tendsto_finset_prod_loc Finset.univ _ _ fun i _ => ?_
            by_cases him : i = m
            · subst him; simp only [↓reduceIte]; rw [← hφ_dL2 i]; exact h1d_i_dsq i
            · simp only [him, ↓reduceIte]; rw [← hφ_L2 i]; exact h1d_i_sq i
          have hprod_val : (∏ i : Fin k, if i = m then (Real.pi * ((j m + 1 : ℕ) : ℝ) / (b m - a m)) ^ 2 else 1) =
              (Real.pi * ((j m + 1 : ℕ) : ℝ) / (b m - a m)) ^ 2 := by
            rw [Finset.prod_ite_eq' Finset.univ m]; simp
          rw [hprod_val] at hp
          exact h1d_0_sq.mul hp
        have hT3 : Tendsto (fun n => (∫ t in Set.Ioo (0 : ℝ) l, (g₀ n t) ^ 2) *
            ∏ i : Fin k, ∫ x in Set.Ioo (a i) (b i), (g n i x) ^ 2) atTop
            (𝓝 ((∫ t in Set.Ioo (0 : ℝ) l, (h₀ t) ^ 2) * 1)) := by
          have hp := tendsto_finset_prod_loc Finset.univ _ _ fun i _ => h1d_i_sq i
          simp_rw [hφ_L2, Finset.prod_const_one] at hp
          exact h1d_0_sq.mul hp
        have hall := (hT1.add hT2).add hT3
        convert hall using 2
        have hInt0 : ∀ (q : ℝ → ℝ), Continuous q → IntegrableOn q (Set.Ioo (0 : ℝ) l) := fun q hq =>
          (hq.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
        have hI0a := hInt0 (fun t => (h₀ t) ^ 2) (hh₀_cd.continuous.pow 2)
        have hI0b := hInt0 (fun t => (deriv h₀ t) ^ 2) (hdh₀_cont.pow 2)
        have hI0ab : IntegrableOn (fun t => (h₀ t) ^ 2 + (deriv h₀ t) ^ 2) (Set.Ioo (0 : ℝ) l) := hI0a.add hI0b
        have hI0c : IntegrableOn (fun t => r ^ 2 * (h₀ t) ^ 2) (Set.Ioo (0 : ℝ) l) := hI0a.const_mul (r ^ 2)
        rw [integral_add hI0ab hI0c, integral_add hI0a hI0b,
          integral_const_mul, ← Finset.mul_sum, mul_one, mul_one]
        dsimp [r]; rw [boxFreq_sq a b j]; ring
      exact tendsto_nhds_unique hnorm_lim hlim_rhs
    · -- Part B: `toL2SlabCLM mj =ᵐ G.indicator LimF`
      have hG_meas : MeasurableSet (slabInterior l (boxSlab l a b)) :=
        ((isOpen_boxSlab l a b).inter (isOpen_Ioo.prod isOpen_univ)).measurableSet
      have hLim_memLp : MemLp ((slabInterior l (boxSlab l a b)).indicator LimF) 2 (volume : Measure (SlabPoint k)) := by
        have hK_cpt2 : IsCompact (Set.Icc 0 l ×ˢ
            (WithLp.toLp 2 '' Set.univ.pi (fun i : Fin k => Set.Icc (a i) (b i)))) := hK_cpt
        obtain ⟨M_L, hML⟩ := hK_cpt2.exists_bound_of_continuousOn hLimF_cont.continuousOn
        have hG_fin : volume (slabInterior l (boxSlab l a b)) < ⊤ :=
          lt_of_le_of_lt (measure_mono hG_sub) hK_cpt2.measure_lt_top
        refine MemLp.mono' (g := (slabInterior l (boxSlab l a b)).indicator (fun _ => max M_L 0))
          (memLp_indicator_const 2 hG_meas.nullMeasurableSet (max M_L 0) (Or.inr hG_fin.ne))
          (hLimF_cont.aestronglyMeasurable.indicator hG_meas) ?_
        refine Eventually.of_forall fun p => ?_
        by_cases hp : p ∈ slabInterior l (boxSlab l a b)
        · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp]
          exact (hML p (hG_sub hp)).trans (le_max_left _ _)
        · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp, norm_zero]
      have hL2_lim1 : Tendsto (fun n => toL2SlabCLM k l (boxSlab l a b) (toH10 (F n))) atTop
          (𝓝 (toL2SlabCLM k l (boxSlab l a b) mj)) :=
        ((toL2SlabCLM k l (boxSlab l a b)).continuous.tendsto mj).comp hmj_lim
      have hL2_lim2 : Tendsto (fun n => toL2SlabCLM k l (boxSlab l a b) (toH10 (F n))) atTop
          (𝓝 (hLim_memLp.toLp _)) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        have hev := hL2_F.eventually (gt_mem_nhds (show (0 : ℝ) < ε ^ 2 by positivity))
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
        refine ⟨N, fun n hn => ?_⟩
        rw [dist_eq_norm]
        have hsq : ‖toL2SlabCLM k l (boxSlab l a b) (toH10 (F n)) - hLim_memLp.toLp _‖ ^ 2 =
            ∫ p in slabInterior l (boxSlab l a b), ((F n).toFun p - LimF p) ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          have hae1 : (toL2SlabCLM k l (boxSlab l a b) (toH10 (F n)) : SlabPoint k → ℝ) =ᵐ[volume] (F n).toFun :=
            toL2SlabCLM_toH10 (F n)
          have hae2 := MemLp.coeFn_toLp hLim_memLp
          have hsub_ae := Lp.coeFn_sub (toL2SlabCLM k l (boxSlab l a b) (toH10 (F n))) (hLim_memLp.toLp _)
          have heq : (fun p : SlabPoint k =>
              ⟪((toL2SlabCLM k l (boxSlab l a b) (toH10 (F n)) - hLim_memLp.toLp _ : Lp ℝ 2 (volume : Measure (SlabPoint k))) : SlabPoint k → ℝ) p,
                ((toL2SlabCLM k l (boxSlab l a b) (toH10 (F n)) - hLim_memLp.toLp _ : Lp ℝ 2 (volume : Measure (SlabPoint k))) : SlabPoint k → ℝ) p⟫) =ᵐ[volume]
              (slabInterior l (boxSlab l a b)).indicator (fun p => ((F n).toFun p - LimF p) ^ 2) := by
            filter_upwards [hsub_ae, hae1, hae2] with p hsp h1p h2p
            simp only [Pi.sub_apply] at hsp
            rw [hsp, h1p, h2p, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
            by_cases hp : p ∈ slabInterior l (boxSlab l a b)
            · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp]
            · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp]
              have hF0 : (F n).toFun p = 0 := by
                by_contra hne; exact hp ((F n).tsupport_subset (subset_tsupport _ hne))
              simp [hF0]
          rw [integral_congr_ae heq, integral_indicator hG_meas]
        have hlt : ‖toL2SlabCLM k l (boxSlab l a b) (toH10 (F n)) - hLim_memLp.toLp _‖ ^ 2 < ε ^ 2 := by
          rw [hsq]; exact hN n hn
        nlinarith [norm_nonneg (toL2SlabCLM k l (boxSlab l a b) (toH10 (F n)) - hLim_memLp.toLp _)]
      have heq_lp : toL2SlabCLM k l (boxSlab l a b) mj = hLim_memLp.toLp _ :=
        tendsto_nhds_unique hL2_lim1 hL2_lim2
      rw [heq_lp]
      exact MemLp.coeFn_toLp hLim_memLp
    · -- Part C: `energyForm (toH10 v) mj = -slabForm E v (α * boxSine j)`
      intro v
      -- Since `tsupport v ⊂ (0, l) × openBox a b` is compact, for large `n`, `F n = LimF` on a neighborhood of `tsupport v`!
      have hts_cpt : IsCompact (tsupport v.toFun) := v.hasCompactSupport
      have hts_sub : tsupport v.toFun ⊆ Set.Ioo 0 l ×ˢ openBox a b := by
        rw [← slabInterior_boxSlab hl a b]; exact v.tsupport_subset
      have hδ_small : ∃ δ₁ > 0, ∀ p ∈ tsupport v.toFun,
          2 * δ₁ < p.1 ∧ p.1 < l - 2 * δ₁ ∧
          ∀ i : Fin k, a i + 2 * δ₁ < p.2 i ∧ p.2 i < b i - 2 * δ₁ := by
        by_cases hne : (tsupport v.toFun).Nonempty
        · obtain ⟨p0, hp0, hp0_min⟩ := hts_cpt.exists_isMinOn hne continuous_fst.continuousOn
          obtain ⟨p1, hp1, hp1_max⟩ := hts_cpt.exists_isMaxOn hne continuous_fst.continuousOn
          have h0_pos : 0 < p0.1 := (hts_sub hp0).1.1
          have hl_pos : 0 < l - p1.1 := sub_pos.mpr (hts_sub hp1).1.2
          have hi_ex : ∀ i : Fin k, ∃ ε_i > 0, ∀ p ∈ tsupport v.toFun,
              a i + ε_i < p.2 i ∧ p.2 i < b i - ε_i := by
            intro i
            obtain ⟨qa, hqa, hqa_min⟩ := hts_cpt.exists_isMinOn hne
              ((EuclideanSpace.proj i).continuous.comp continuous_snd).continuousOn
            obtain ⟨qb, hqb, hqb_max⟩ := hts_cpt.exists_isMaxOn hne
              ((EuclideanSpace.proj i).continuous.comp continuous_snd).continuousOn
            have ha_p : 0 < qa.2 i - a i := sub_pos.mpr ((hts_sub hqa).2 i).1
            have hb_p : 0 < b i - qb.2 i := sub_pos.mpr ((hts_sub hqb).2 i).2
            refine ⟨min ((qa.2 i - a i) / 2) ((b i - qb.2 i) / 2), lt_min (by linarith) (by linarith), fun p hp => ?_⟩
            have hle1 : qa.2 i ≤ p.2 i := hqa_min hp
            have hle2 : p.2 i ≤ qb.2 i := hqb_max hp
            exact ⟨by linarith [min_le_left ((qa.2 i - a i) / 2) ((b i - qb.2 i) / 2)],
              by linarith [min_le_right ((qa.2 i - a i) / 2) ((b i - qb.2 i) / 2)]⟩
          choose ε_i hεi_pos hεi using hi_ex
          let S_vals : Finset ℝ := insert (p0.1 / 4) (insert ((l - p1.1) / 4)
            (Finset.univ.image fun i : Fin k => ε_i i / 4))
          have hSne : S_vals.Nonempty := Finset.insert_nonempty _ _
          set d := S_vals.min' hSne
          have hd_pos : 0 < d := by
            have hmem := Finset.min'_mem S_vals hSne
            simp only [S_vals, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hmem
            rcases hmem with h | h | ⟨i, hi⟩
            · dsimp [d]; rw [h]; linarith
            · dsimp [d]; rw [h]; linarith
            · dsimp [d]; rw [← hi]; linarith [hεi_pos i]
          refine ⟨d, hd_pos, fun p hp => ?_⟩
          have hd1 : d ≤ p0.1 / 4 := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
          have hd2 : d ≤ (l - p1.1) / 4 :=
            Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          have hp0_le : p0.1 ≤ p.1 := hp0_min hp
          have hp1_le : p.1 ≤ p1.1 := hp1_max hp
          refine ⟨by linarith, by linarith, fun i => ?_⟩
          have hdi : d ≤ ε_i i / 4 :=
            Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
          obtain ⟨ha1, hb1⟩ := hεi i p hp
          exact ⟨by linarith [hεi_pos i], by linarith [hεi_pos i]⟩
        · rw [Set.not_nonempty_iff_eq_empty] at hne
          exact ⟨1, one_pos, fun p hp => by rw [hne] at hp; exact False.elim hp⟩
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hδ_small
      -- For `δseq n ≤ δ₁`, `F n = LimF` on a neighborhood of every `p ∈ tsupport v`, hence `slabForm E v (F n) = slabForm E v LimF`!
      have hev_eq : ∀ᶠ n in atTop, energyForm k E l (boxSlab l a b) (toH10 v) (toH10 (F n)) =
          slabForm E v.toFun LimF := by
        filter_upwards [hδseq_tendsto.eventually (Ioo_mem_nhdsGT hδ₁_pos)] with n hn
        rw [SobolevSlab.energyForm_toH10]
        unfold slabForm gradInner
        congr 1; ext p
        by_cases hp : p ∈ tsupport v.toFun
        · obtain ⟨ht1, ht2, hy⟩ := hδ₁ p hp
          -- Neighborhood where `F n = LimF`
          let U : Set (SlabPoint k) := Set.Ioo (2 * δseq n) (l - 2 * δseq n) ×ˢ
            openBox (fun i => a i + 2 * δseq n) (fun i => b i - 2 * δseq n)
          have hU_open : IsOpen U := isOpen_Ioo.prod (isOpen_openBox _ _)
          have hpU : p ∈ U := ⟨⟨by linarith [hn.2], by linarith [hn.2]⟩,
            fun i => ⟨by linarith [(hy i).1, hn.2], by linarith [(hy i).2, hn.2]⟩⟩
          have hev_p : (F n).toFun =ᶠ[𝓝 p] LimF := by
            filter_upwards [hU_open.mem_nhds hpU] with q hq
            dsimp [F, g₀, g, LimF]
            rw [cutoff1d_eq_one_of_mem hn.1 (by linarith [hq.1.1]) (by linarith [hq.1.2]), one_mul]
            congr 1; refine Finset.prod_congr rfl fun i _ => ?_
            rw [cutoff1d_eq_one_of_mem hn.1 (hq.2 i).1.le (hq.2 i).2.le, one_mul]
          have hval : (F n).toFun p = LimF p := hev_p.eq_of_nhds
          have hpdT_eq : pdT (F n).toFun p = pdT LimF p := by
            change fderiv ℝ (F n).toFun p (1, 0) = fderiv ℝ LimF p (1, 0); rw [hev_p.fderiv_eq]
          have hpdY_eq : ∀ i, pdY i (F n).toFun p = pdY i LimF p := fun i => by
            change fderiv ℝ (F n).toFun p (0, EuclideanSpace.single i 1) =
              fderiv ℝ LimF p (0, EuclideanSpace.single i 1); rw [hev_p.fderiv_eq]
          simp_rw [hval, hpdT_eq, hpdY_eq]
        · have hv0 : v.toFun =ᶠ[𝓝 p] (0 : SlabPoint k → ℝ) := by
            filter_upwards [(isClosed_tsupport v.toFun).isOpen_compl.mem_nhds hp] with q hq
            by_contra hne; exact hq (subset_tsupport v.toFun hne)
          have hvp : v.toFun p = 0 := hv0.eq_of_nhds
          have hpdT0 : pdT v.toFun p = 0 := by
            change fderiv ℝ v.toFun p (1, 0) = 0; rw [hv0.fderiv_eq]; simp
          have hpdY0 : ∀ i, pdY i v.toFun p = 0 := fun i => by
            change fderiv ℝ v.toFun p (0, EuclideanSpace.single i 1) = 0; rw [hv0.fderiv_eq]; simp
          simp [hvp, hpdT0, hpdY0]
      have hlim_en : Tendsto (fun n => energyForm k E l (boxSlab l a b) (toH10 v) (toH10 (F n))) atTop
          (𝓝 (energyForm k E l (boxSlab l a b) (toH10 v) mj)) :=
        ((energyForm k E l (boxSlab l a b) (toH10 v)).continuous.tendsto mj).comp hmj_lim
      have heq_sf : energyForm k E l (boxSlab l a b) (toH10 v) mj = slabForm E v.toFun LimF :=
        tendsto_nhds_unique hlim_en (tendsto_const_nhds.congr' (hev_eq.mono fun _ h => h.symm))
      rw [heq_sf]
      -- Split `LimF = sFunc * boxSine - α * boxSine`, and show `slabForm E v (sFunc * boxSine) = 0`!
      let ws : SlabPoint k → ℝ := fun p => sFunc E l p.1 r * boxSine a b j p.2
      let wα : SlabPoint k → ℝ := fun p => α p.1 * boxSine a b j p.2
      have hws_cd : ContDiff ℝ (∞ : WithTop ℕ∞) ws :=
        ((contDiff_sFunc E l r).comp contDiff_fst).mul ((contDiff_boxSine a b j).comp contDiff_snd)
      have hwα_cd : ContDiff ℝ (∞ : WithTop ℕ∞) wα :=
        (hα_cd.comp contDiff_fst).mul ((contDiff_boxSine a b j).comp contDiff_snd)
      have hsplit_sf : slabForm E v.toFun LimF = slabForm E v.toFun ws - slabForm E v.toFun wα := by
        have hv1 : ContDiff ℝ (1 : WithTop ℕ∞) v.toFun := v.contDiff.of_le (by simp)
        have hws1 : ContDiff ℝ (1 : WithTop ℕ∞) ws := hws_cd.of_le (by simp)
        have hwα1 : ContDiff ℝ (1 : WithTop ℕ∞) wα := hwα_cd.of_le (by simp)
        have hint_of : ∀ (w : SlabPoint k → ℝ), ContDiff ℝ (1 : WithTop ℕ∞) w →
            Integrable (fun p => gradInner v.toFun w p - E * (v.toFun p * w p)) := by
          intro w hw
          have hT : Integrable (fun p => pdT v.toFun p * pdT w p) :=
            (((hv1.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
              ((hw.continuous_fderiv one_ne_zero).clm_apply continuous_const)).integrable_of_hasCompactSupport
              ((HasCompactSupport.comp_left (v.hasCompactSupport.fderiv ℝ)
                (g := fun L : SlabPoint k →L[ℝ] ℝ => L (1, 0)) rfl).mul_right)
          have hY : Integrable (fun p => ∑ i : Fin k, pdY i v.toFun p * pdY i w p) := by
            have hYi : ∀ i : Fin k, Integrable (fun p => pdY i v.toFun p * pdY i w p) := fun i =>
              (((hv1.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
                ((hw.continuous_fderiv one_ne_zero).clm_apply continuous_const)).integrable_of_hasCompactSupport
                ((HasCompactSupport.comp_left (v.hasCompactSupport.fderiv ℝ)
                  (g := fun L : SlabPoint k →L[ℝ] ℝ => L (0, EuclideanSpace.single i 1)) rfl).mul_right)
            exact integrable_finset_sum_loc Finset.univ _ fun i _ => hYi i
          have hM : Integrable (fun p => E * (v.toFun p * w p)) :=
            ((v.contDiff.continuous.mul hw.continuous).integrable_of_hasCompactSupport
              v.hasCompactSupport.mul_right).const_mul E
          exact (hT.add hY).sub hM
        unfold slabForm
        rw [← integral_sub (hint_of ws hws1) (hint_of wα hwα1)]
        congr 1; ext p
        have hLim_eq : LimF = fun q => ws q - wα q := by
          ext q; dsimp [LimF, h₀, ws, wα, φ]; rw [boxSine_eq_prod_sine1d]; ring
        have hpdT_l : pdT LimF p = pdT ws p - pdT wα p := by
          rw [hLim_eq]; change fderiv ℝ (fun q => ws q - wα q) p (1, 0) = _
          rw [fderiv_fun_sub (hws1.differentiable one_ne_zero p) (hwα1.differentiable one_ne_zero p)]; rfl
        have hpdY_l : ∀ i, pdY i LimF p = pdY i ws p - pdY i wα p := fun i => by
          rw [hLim_eq]; change fderiv ℝ (fun q => ws q - wα q) p (0, EuclideanSpace.single i 1) = _
          rw [fderiv_fun_sub (hws1.differentiable one_ne_zero p) (hwα1.differentiable one_ne_zero p)]; rfl
        simp only [gradInner, hpdT_l, hpdY_l]
        rw [hLim_eq]
        rw [Finset.sum_congr rfl (fun i _ => mul_sub (pdY i v.toFun p) (pdY i ws p) (pdY i wα p)),
          Finset.sum_sub_distrib]
        ring
      rw [hsplit_sf]
      -- Show `slabForm E v.toFun ws = 0` by IBP!
      have hws_zero : slabForm E v.toFun ws = 0 := by
        have hv1 : ContDiff ℝ (1 : WithTop ℕ∞) v.toFun := v.contDiff.of_le (by simp)
        have hws2 : ContDiff ℝ (2 : WithTop ℕ∞) ws := hws_cd.of_le (by simp)
        have hpdT_ws : pdT ws = fun p => deriv (fun s => sFunc E l s r) p.1 * boxSine a b j p.2 := by
          ext p
          have hpath := hasDerivAt_slabT p
          have hfd : HasFDerivAt ws (fderiv ℝ ws p) (p.1 + (0 : ℝ), p.2) := by
            simpa using (hws2.differentiable (by norm_num) p).hasFDerivAt
          have h1 := hfd.comp_hasDerivAt (0 : ℝ) hpath
          have h2 : HasDerivAt (fun s : ℝ => sFunc E l (p.1 + s) r * boxSine a b j p.2)
              (deriv (fun s => sFunc E l s r) p.1 * boxSine a b j p.2) 0 := by
            have ha : HasDerivAt (fun s : ℝ => p.1 + s) 1 (0 : ℝ) := by
              simpa using (hasDerivAt_id (0 : ℝ)).const_add p.1
            have hb : HasDerivAt (fun s => sFunc E l s r) (deriv (fun s => sFunc E l s r) p.1) (p.1 + 0) := by
              simpa using (((contDiff_sFunc E l r).of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).differentiable one_ne_zero p.1).hasDerivAt
            have hc := hb.comp (0 : ℝ) ha; rw [mul_one] at hc; exact hc.mul_const _
          exact h1.unique h2
        have hpdY_ws : ∀ i : Fin k, pdY i ws = fun p =>
            sFunc E l p.1 r * fderiv ℝ (boxSine a b j) p.2 (EuclideanSpace.single i 1) := by
          intro i; ext p
          have hpath := hasDerivAt_slabY p i
          have hfd : HasFDerivAt ws (fderiv ℝ ws p)
              (p.1, p.2 + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) := by
            simpa using (hws2.differentiable (by norm_num) p).hasFDerivAt
          have h1 := hfd.comp_hasDerivAt (0 : ℝ) hpath
          have h2 : HasDerivAt (fun s : ℝ => sFunc E l p.1 r * boxSine a b j (p.2 + s • EuclideanSpace.single i 1))
              (sFunc E l p.1 r * fderiv ℝ (boxSine a b j) p.2 (EuclideanSpace.single i 1)) 0 := by
            have ha : HasDerivAt (fun s : ℝ => p.2 + s • EuclideanSpace.single i (1 : ℝ))
                (EuclideanSpace.single i 1) 0 := by
              simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add p.2
            have hb : HasFDerivAt (boxSine a b j) (fderiv ℝ (boxSine a b j) p.2)
                (p.2 + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) := by
              simpa using (((contDiff_boxSine a b j).of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).differentiable one_ne_zero p.2).hasFDerivAt
            exact (hb.comp_hasDerivAt (0 : ℝ) ha).const_mul _
          exact h1.unique h2
        have hIBP_T : -(∫ p : SlabPoint k, pdT v.toFun p * pdT ws p) =
            ∫ p : SlabPoint k, v.toFun p * (deriv (deriv (fun s => sFunc E l s r)) p.1 * boxSine a b j p.2) := by
          have hcd_w : ContDiff ℝ (1 : WithTop ℕ∞) (pdT ws) :=
            (hws2.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const
          have hibp := ibp_slabPoint_dir hv1 v.hasCompactSupport hcd_w ((1 : ℝ), (0 : Euc k))
          have hrhs : ∀ p, fderiv ℝ (pdT ws) p (1, 0) =
              deriv (deriv (fun s => sFunc E l s r)) p.1 * boxSine a b j p.2 := fun p => by
            have hpath := hasDerivAt_slabT p
            have hfd : HasFDerivAt (pdT ws) (fderiv ℝ (pdT ws) p) (p.1 + (0 : ℝ), p.2) := by
              simpa using (hcd_w.differentiable one_ne_zero p).hasFDerivAt
            have h1 : HasDerivAt (fun s : ℝ => deriv (fun u => sFunc E l u r) (p.1 + s) * boxSine a b j p.2)
                (fderiv ℝ (pdT ws) p (1, 0)) 0 := by
              have h1' := hfd.comp_hasDerivAt (0 : ℝ) hpath
              simp only [Function.comp_def] at h1'
              have hfn : (fun s : ℝ => pdT ws (p.1 + s, p.2)) =
                  fun s => deriv (fun u => sFunc E l u r) (p.1 + s) * boxSine a b j p.2 := by
                ext s; exact congr_fun hpdT_ws (p.1 + s, p.2)
              rwa [hfn] at h1'
            have h2 : HasDerivAt (fun s : ℝ => deriv (fun u => sFunc E l u r) (p.1 + s) * boxSine a b j p.2)
                (deriv (deriv (fun u => sFunc E l u r)) p.1 * boxSine a b j p.2) 0 := by
              have hsc2 : ContDiff ℝ (2 : WithTop ℕ∞) (fun u => sFunc E l u r) := (contDiff_sFunc E l r).of_le (by simp)
              have hsd1 : ContDiff ℝ (1 : WithTop ℕ∞) (deriv (fun u => sFunc E l u r)) := by
                rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv] at hsc2; exact hsc2.2.2
              have ha : HasDerivAt (fun s : ℝ => p.1 + s) 1 (0 : ℝ) := by
                simpa using (hasDerivAt_id (0 : ℝ)).const_add p.1
              have hb : HasDerivAt (deriv (fun u => sFunc E l u r))
                  (deriv (deriv (fun u => sFunc E l u r)) p.1) (p.1 + 0) := by
                simpa using (hsd1.differentiable one_ne_zero p.1).hasDerivAt
              have hc := hb.comp (0 : ℝ) ha; rw [mul_one] at hc; exact hc.mul_const _
            exact h1.unique h2
          simp_rw [hrhs] at hibp
          change -(∫ p : SlabPoint k, fderiv ℝ v.toFun p (1, 0) * pdT ws p) = _
          linarith
        have hIBP_Y : ∀ i : Fin k, -(∫ p : SlabPoint k, pdY i v.toFun p * pdY i ws p) =
            ∫ p : SlabPoint k, v.toFun p * (sFunc E l p.1 r *
              fderiv ℝ (fun z => fderiv ℝ (boxSine a b j) z (EuclideanSpace.single i 1)) p.2
                (EuclideanSpace.single i 1)) := by
          intro i
          have hcd_w : ContDiff ℝ (1 : WithTop ℕ∞) (pdY i ws) :=
            (hws2.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const
          have hibp := ibp_slabPoint_dir hv1 v.hasCompactSupport hcd_w ((0 : ℝ), EuclideanSpace.single i 1)
          have hrhs : ∀ p, fderiv ℝ (pdY i ws) p (0, EuclideanSpace.single i 1) =
              sFunc E l p.1 r * fderiv ℝ (fun z => fderiv ℝ (boxSine a b j) z (EuclideanSpace.single i 1)) p.2
                (EuclideanSpace.single i 1) := fun p => by
            have hpath := hasDerivAt_slabY p i
            have hfd : HasFDerivAt (pdY i ws) (fderiv ℝ (pdY i ws) p)
                (p.1, p.2 + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) := by
              simpa using (hcd_w.differentiable one_ne_zero p).hasFDerivAt
            have h1 : HasDerivAt (fun s : ℝ => sFunc E l p.1 r *
                fderiv ℝ (boxSine a b j) (p.2 + s • EuclideanSpace.single i 1) (EuclideanSpace.single i 1))
                (fderiv ℝ (pdY i ws) p (0, EuclideanSpace.single i 1)) 0 := by
              have h1' := hfd.comp_hasDerivAt (0 : ℝ) hpath
              simp only [Function.comp_def] at h1'
              have hfn : (fun s : ℝ => pdY i ws (p.1, p.2 + s • EuclideanSpace.single i 1)) =
                  fun s => sFunc E l p.1 r *
                    fderiv ℝ (boxSine a b j) (p.2 + s • EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
                ext s; exact congr_fun (hpdY_ws i) (p.1, p.2 + s • EuclideanSpace.single i 1)
              rwa [hfn] at h1'
            have hφ1 : ContDiff ℝ (1 : WithTop ℕ∞) (fun z => fderiv ℝ (boxSine a b j) z (EuclideanSpace.single i 1)) :=
              (((contDiff_boxSine a b j).of_le (show (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).fderiv_right
                (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const
            have h2 : HasDerivAt (fun s : ℝ => sFunc E l p.1 r *
                fderiv ℝ (boxSine a b j) (p.2 + s • EuclideanSpace.single i 1) (EuclideanSpace.single i 1))
                (sFunc E l p.1 r * fderiv ℝ (fun z => fderiv ℝ (boxSine a b j) z (EuclideanSpace.single i 1)) p.2
                  (EuclideanSpace.single i 1)) 0 := by
              have ha : HasDerivAt (fun s : ℝ => p.2 + s • EuclideanSpace.single i (1 : ℝ))
                  (EuclideanSpace.single i 1) 0 := by
                simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add p.2
              have hb : HasFDerivAt (fun z => fderiv ℝ (boxSine a b j) z (EuclideanSpace.single i 1))
                  (fderiv ℝ (fun z => fderiv ℝ (boxSine a b j) z (EuclideanSpace.single i 1)) p.2)
                  (p.2 + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) := by
                simpa using (hφ1.differentiable one_ne_zero p.2).hasFDerivAt
              exact (hb.comp_hasDerivAt (0 : ℝ) ha).const_mul _
            exact h1.unique h2
          simp_rw [hrhs] at hibp
          change -(∫ p : SlabPoint k, fderiv ℝ v.toFun p (0, EuclideanSpace.single i 1) * pdY i ws p) = _
          linarith
        have hIT : Integrable (fun p => pdT v.toFun p * pdT ws p) :=
          (((hv1.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
            ((hws2.continuous_fderiv (by norm_num)).clm_apply continuous_const)).integrable_of_hasCompactSupport
            ((HasCompactSupport.comp_left (v.hasCompactSupport.fderiv ℝ)
              (g := fun L : SlabPoint k →L[ℝ] ℝ => L (1, 0)) rfl).mul_right)
        have hIYi : ∀ i : Fin k, Integrable (fun p => pdY i v.toFun p * pdY i ws p) := fun i =>
          (((hv1.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
            ((hws2.continuous_fderiv (by norm_num)).clm_apply continuous_const)).integrable_of_hasCompactSupport
            ((HasCompactSupport.comp_left (v.hasCompactSupport.fderiv ℝ)
              (g := fun L : SlabPoint k →L[ℝ] ℝ => L (0, EuclideanSpace.single i 1)) rfl).mul_right)
        have hIY : Integrable (fun p => ∑ i : Fin k, pdY i v.toFun p * pdY i ws p) :=
          integrable_finset_sum_loc Finset.univ _ fun i _ => hIYi i
        have hIM : Integrable (fun p => E * (v.toFun p * ws p)) :=
          ((v.contDiff.continuous.mul hws_cd.continuous).integrable_of_hasCompactSupport
            v.hasCompactSupport.mul_right).const_mul E
        have hRT : Integrable (fun p => v.toFun p * (deriv (deriv (fun s => sFunc E l s r)) p.1 * boxSine a b j p.2)) := by
          have hrew : (fun p : SlabPoint k => v.toFun p * (deriv (deriv (fun s => sFunc E l s r)) p.1 * boxSine a b j p.2)) =
              fun p => (r ^ 2 - E) * (v.toFun p * ws p) := by
            ext p; rw [deriv_deriv_sFunc]; dsimp [ws]; ring
          rw [hrew]
          exact ((v.contDiff.continuous.mul hws_cd.continuous).integrable_of_hasCompactSupport
            v.hasCompactSupport.mul_right).const_mul _
        have hRYi : ∀ i : Fin k, Integrable (fun p => v.toFun p * (sFunc E l p.1 r *
            fderiv ℝ (fun z => fderiv ℝ (boxSine a b j) z (EuclideanSpace.single i 1)) p.2
              (EuclideanSpace.single i 1))) := fun i => by
          have hφ1 : ContDiff ℝ (1 : WithTop ℕ∞) (fun z => fderiv ℝ (boxSine a b j) z (EuclideanSpace.single i 1)) :=
            (((contDiff_boxSine a b j).of_le (show (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).fderiv_right
              (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const
          exact (v.contDiff.continuous.mul (((contDiff_sFunc E l r).continuous.comp continuous_fst).mul
            (((hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const).comp continuous_snd))).integrable_of_hasCompactSupport
            v.hasCompactSupport.mul_right
        have hRY : Integrable (fun p => ∑ i : Fin k, v.toFun p * (sFunc E l p.1 r *
            fderiv ℝ (fun z => fderiv ℝ (boxSine a b j) z (EuclideanSpace.single i 1)) p.2
              (EuclideanSpace.single i 1))) :=
          integrable_finset_sum_loc Finset.univ _ fun i _ => hRYi i
        have hneg : -(slabForm E v.toFun ws) = 0 := by
          unfold slabForm gradInner
          have hITY : Integrable (fun p => pdT v.toFun p * pdT ws p + ∑ i : Fin k, pdY i v.toFun p * pdY i ws p) :=
            hIT.add hIY
          have hRTY : Integrable (fun p => v.toFun p * (deriv (deriv (fun s => sFunc E l s r)) p.1 * boxSine a b j p.2) +
              ∑ i : Fin k, v.toFun p * (sFunc E l p.1 r *
                fderiv ℝ (fun z => fderiv ℝ (boxSine a b j) z (EuclideanSpace.single i 1)) p.2
                  (EuclideanSpace.single i 1))) := hRT.add hRY
          rw [integral_sub hITY hIM, integral_add hIT hIY,
            integral_finset_sum_loc Finset.univ _ fun i _ => hIYi i]
          have hstep : -(((∫ p, pdT v.toFun p * pdT ws p) +
                (∑ i : Fin k, ∫ p, pdY i v.toFun p * pdY i ws p)) - ∫ p, E * (v.toFun p * ws p)) =
              (-(∫ p, pdT v.toFun p * pdT ws p)) + (∑ i : Fin k, -(∫ p, pdY i v.toFun p * pdY i ws p)) +
              ∫ p, E * (v.toFun p * ws p) := by
            rw [Finset.sum_neg_distrib]; ring
          rw [hstep, hIBP_T]
          simp_rw [hIBP_Y]
          rw [← integral_finset_sum_loc Finset.univ _ fun i _ => hRYi i,
            ← integral_add hRT hRY, ← integral_add hRTY hIM]
          have h0_pt : ∀ p : SlabPoint k,
              v.toFun p * (deriv (deriv (fun s => sFunc E l s r)) p.1 * boxSine a b j p.2) +
                (∑ i : Fin k, v.toFun p * (sFunc E l p.1 r *
                  fderiv ℝ (fun z => fderiv ℝ (boxSine a b j) z (EuclideanSpace.single i 1)) p.2
                    (EuclideanSpace.single i 1))) +
                E * (v.toFun p * ws p) = 0 := fun p => by
            have hsum_lap : (∑ i : Fin k, v.toFun p * (sFunc E l p.1 r *
                fderiv ℝ (fun z => fderiv ℝ (boxSine a b j) z (EuclideanSpace.single i 1)) p.2
                  (EuclideanSpace.single i 1))) =
                v.toFun p * (sFunc E l p.1 r * lapPlane (boxSine a b j) p.2) := by
              unfold lapPlane; rw [Finset.mul_sum, Finset.mul_sum]
            rw [hsum_lap, deriv_deriv_sFunc, lapPlane_boxSine]; dsimp [ws, r]; ring
          simp_rw [h0_pt, integral_zero]
        linarith
      rw [hws_zero, zero_sub]
  choose m hm_norm hm_L2 hm_en using hex_j
  -- Uniform polynomial norm bound `‖m j‖ ≤ C_mode * (1 + boxFreq a b j)`
  set M_h₀ := C_s + max M_α 0
  set M_dh₀ := C_d + max M_α' 0
  set C_mode := Real.sqrt (l * (M_h₀ ^ 2 + M_dh₀ ^ 2 + M_h₀ ^ 2)) + 1
  refine ⟨C_mode, m, by positivity, fun j => ?_, hm_L2, hm_en⟩
  have h1 : ‖m j‖ ^ 2 ≤ (C_mode * (1 + boxFreq a b j)) ^ 2 := by
    rw [hm_norm j]
    set r := boxFreq a b j
    have hr_nn : 0 ≤ r := boxFreq_nonneg a b j
    have hpt : ∀ t ∈ Set.Ioo (0 : ℝ) l,
        (sFunc E l t r - α t) ^ 2 + (deriv (fun s => sFunc E l s r - α s) t) ^ 2 +
          r ^ 2 * (sFunc E l t r - α t) ^ 2 ≤
        (M_h₀ ^ 2 + M_dh₀ ^ 2 + M_h₀ ^ 2) * (1 + r) ^ 2 := fun t ht => by
      have hsf_nn : 0 ≤ sFunc E l t r := sFunc_nonneg hl hE ht.1.le ht.2.le
      have hsf_le : sFunc E l t r ≤ C_s := hCs t ⟨ht.1.le, ht.2.le⟩ r
      have hα_le : |α t| ≤ max M_α 0 := by
        have := hMα t ⟨ht.1.le, ht.2.le⟩; rw [Real.norm_eq_abs] at this; exact this.trans (le_max_left _ _)
      have hh_abs : |sFunc E l t r - α t| ≤ M_h₀ := by
        calc |sFunc E l t r - α t| ≤ |sFunc E l t r| + |α t| := abs_sub _ _
          _ ≤ C_s + max M_α 0 := add_le_add (by rwa [abs_of_nonneg hsf_nn]) hα_le
      have hds_le : |deriv (fun s => sFunc E l s r) t| ≤ C_d * (1 + r) := by
        simpa [abs_of_nonneg hr_nn] using hCd t ⟨ht.1.le, ht.2.le⟩ r
      have hdα_le : |deriv α t| ≤ max M_α' 0 := by
        have := hMα' t ⟨ht.1.le, ht.2.le⟩; rw [Real.norm_eq_abs] at this; exact this.trans (le_max_left _ _)
      have hdh_abs : |deriv (fun s => sFunc E l s r - α s) t| ≤ M_dh₀ * (1 + r) := by
        have hd_sub : deriv (fun s => sFunc E l s r - α s) t = deriv (fun s => sFunc E l s r) t - deriv α t := by
          have ha := ((contDiff_sFunc E l r).of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).differentiable one_ne_zero t
          have hb := (hα_cd.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).differentiable one_ne_zero t
          exact (ha.hasDerivAt.sub hb.hasDerivAt).deriv
        rw [hd_sub]
        calc |deriv (fun s => sFunc E l s r) t - deriv α t|
            ≤ |deriv (fun s => sFunc E l s r) t| + |deriv α t| := abs_sub _ _
          _ ≤ C_d * (1 + r) + max M_α' 0 := add_le_add hds_le hdα_le
          _ ≤ (C_d + max M_α' 0) * (1 + r) := by nlinarith [le_max_right M_α' 0]
      have hsq1 : (sFunc E l t r - α t) ^ 2 ≤ M_h₀ ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hh_abs 2
      have hsq2 : (deriv (fun s => sFunc E l s r - α s) t) ^ 2 ≤ (M_dh₀ * (1 + r)) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdh_abs 2
      have h1_le : 1 ≤ (1 + r) ^ 2 := by nlinarith
      have hr2_le : r ^ 2 ≤ (1 + r) ^ 2 := by nlinarith
      nlinarith [sq_nonneg M_h₀, sq_nonneg M_dh₀]
    have hint_lhs : IntegrableOn (fun t => (sFunc E l t r - α t) ^ 2 +
        (deriv (fun s => sFunc E l s r - α s) t) ^ 2 + r ^ 2 * (sFunc E l t r - α t) ^ 2)
        (Set.Ioo (0 : ℝ) l) := by
      have hc : Continuous (fun t => (sFunc E l t r - α t) ^ 2 +
          (deriv (fun s => sFunc E l s r - α s) t) ^ 2 + r ^ 2 * (sFunc E l t r - α t) ^ 2) := by
        have hc1 : ContDiff ℝ (1 : WithTop ℕ∞) (fun s => sFunc E l s r - α s) :=
          ((contDiff_sFunc E l r).sub hα_cd).of_le (by simp)
        exact (((hc1.continuous.pow 2).add ((hc1.continuous_deriv le_rfl).pow 2)).add
          (continuous_const.mul (hc1.continuous.pow 2)))
      exact (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    have hfin : volume (Set.Ioo (0 : ℝ) l) < ⊤ := by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
    calc ∫ t in Set.Ioo (0 : ℝ) l, ((sFunc E l t r - α t) ^ 2 +
          (deriv (fun s => sFunc E l s r - α s) t) ^ 2 + r ^ 2 * (sFunc E l t r - α t) ^ 2)
        ≤ ∫ _t in Set.Ioo (0 : ℝ) l, (M_h₀ ^ 2 + M_dh₀ ^ 2 + M_h₀ ^ 2) * (1 + r) ^ 2 :=
          setIntegral_mono_on hint_lhs (integrableOn_const hfin.ne) measurableSet_Ioo hpt
      _ = l * (M_h₀ ^ 2 + M_dh₀ ^ 2 + M_h₀ ^ 2) * (1 + r) ^ 2 := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, sub_zero,
            ENNReal.toReal_ofReal hl.le]; ring
      _ ≤ (C_mode * (1 + r)) ^ 2 := by
          have hle : Real.sqrt (l * (M_h₀ ^ 2 + M_dh₀ ^ 2 + M_h₀ ^ 2)) ≤ C_mode := by dsimp [C_mode]; linarith
          have hsq_le : l * (M_h₀ ^ 2 + M_dh₀ ^ 2 + M_h₀ ^ 2) ≤ C_mode ^ 2 := by
            rw [← Real.sq_sqrt (by positivity : 0 ≤ l * (M_h₀ ^ 2 + M_dh₀ ^ 2 + M_h₀ ^ 2))]
            exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
          nlinarith [sq_nonneg (1 + r)]
  nlinarith [norm_nonneg (m j), show 0 ≤ C_mode * (1 + boxFreq a b j) by
    have := boxFreq_nonneg a b j; positivity]

/-- **Exact eigenfunction expansion of `endPairing` on a rectangular box slab**:
`endPairing_{boxSlab l a b} f g = ∑' j, gFunc E l (boxFreq a b j) * c_j(f) * c_j(g)`. -/
theorem box_endPairing_eq_tsum {k : ℕ} {E l : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) {a b : Fin k → ℝ} (hab : ∀ i, a i < b i)
    (f g : TestFnPlane k (openBox a b)) :
    endPairing hl hE (isOpen_boxSlab l a b)
      ⟨f.toFun, f.contDiff, f.hasCompactSupport, by simpa [sectionAt_boxSlab_zero hl] using f.tsupport_subset⟩
      ⟨g.toFun, g.contDiff, g.hasCompactSupport, by simpa [sectionAt_boxSlab_top hl] using g.tsupport_subset⟩ =
    ∑' j : Fin k → ℕ, gFunc E l (boxFreq a b j) * boxCoeff a b f.toFun j * boxCoeff a b g.toFun j := by
  let rα : ℝ := min (l / 4) (1 / 2)
  have hrα_pos : 0 < rα := lt_min (by linarith) (by norm_num)
  have hrα_l : rα ≤ l / 4 := min_le_left _ _
  have hrα_half : rα ≤ 1 / 2 := min_le_right _ _
  let α : ℝ → ℝ := fun t => etaCutoff (t / rα)
  have hα_cd : ContDiff ℝ (∞ : WithTop ℕ∞) α :=
    contDiff_etaCutoff.comp (contDiff_id.div_const rα)
  have hα_cs : HasCompactSupport α := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -rα) (b := rα)) fun t ht => ?_
    rw [Function.mem_support] at ht; constructor
    · by_contra hlt; push Not at hlt
      exact ht (etaCutoff_eq_zero_of_le ((div_le_iff₀ hrα_pos).mpr (by linarith)))
    · by_contra hgt; push Not at hgt
      exact ht (etaCutoff_eq_zero_of_ge ((le_div_iff₀ hrα_pos).mpr (by linarith)))
  let η₀ : SlabPoint k → ℝ := fun p => α p.1 * f.toFun p.2
  let f' : TestFnPlane k (sectionAt (boxSlab l a b) 0) :=
    ⟨f.toFun, f.contDiff, f.hasCompactSupport, by simpa [sectionAt_boxSlab_zero hl] using f.tsupport_subset⟩
  let g' : TestFnPlane k (sectionAt (boxSlab l a b) l) :=
    ⟨g.toFun, g.contDiff, g.hasCompactSupport, by simpa [sectionAt_boxSlab_top hl] using g.tsupport_subset⟩
  have hη₀ : IsEndLifting k l (boxSlab l a b) 0 f'.toFun η₀ := by
    refine ⟨(hα_cd.comp contDiff_fst).mul (f.contDiff.comp contDiff_snd),
      hasCompactSupport_prod_mul_loc hα_cs f.hasCompactSupport, ?_, ?_, ?_, ?_⟩
    · intro p hp
      have h1 : p.1 ∈ Set.Icc (-rα) rα := by
        have hsub : tsupport η₀ ⊆ Set.Icc (-rα) rα ×ˢ tsupport f.toFun := by
          refine closure_minimal (fun q hq => ?_) (isClosed_Icc.prod (isClosed_tsupport _))
          rw [Function.mem_support] at hq
          have ha : α q.1 ≠ 0 := left_ne_zero_of_mul hq
          have hf : f.toFun q.2 ≠ 0 := right_ne_zero_of_mul hq
          refine ⟨⟨?_, ?_⟩, subset_tsupport _ hf⟩
          · by_contra hlt; push Not at hlt
            exact ha (etaCutoff_eq_zero_of_le ((div_le_iff₀ hrα_pos).mpr (by linarith)))
          · by_contra hgt; push Not at hgt
            exact ha (etaCutoff_eq_zero_of_ge ((le_div_iff₀ hrα_pos).mpr (by linarith)))
        exact (hsub hp).1
      have h2 : p.2 ∈ openBox a b := by
        have hsub : tsupport η₀ ⊆ Set.univ ×ˢ tsupport f.toFun := by
          refine closure_minimal (fun q hq => ⟨trivial, subset_tsupport _ (right_ne_zero_of_mul hq)⟩)
            (isClosed_univ.prod (isClosed_tsupport _))
        exact f.tsupport_subset (hsub hp).2
      exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, h2⟩
    · intro y; simp [η₀, α, etaCutoff_zero, f']
    · intro y
      have hge : 1 ≤ l / rα := (one_le_div hrα_pos).mpr (by linarith)
      simp [η₀, α, etaCutoff_eq_zero_of_ge hge]
    · intro p hp
      have hsub : tsupport η₀ ⊆ Set.Icc (-rα) rα ×ˢ Set.univ := by
        refine closure_minimal (fun q hq => ⟨⟨?_, ?_⟩, trivial⟩) (isClosed_Icc.prod isClosed_univ)
        · have ha : α q.1 ≠ 0 := left_ne_zero_of_mul hq
          by_contra hlt; push Not at hlt
          exact ha (etaCutoff_eq_zero_of_le ((div_le_iff₀ hrα_pos).mpr (by linarith)))
        · have ha : α q.1 ≠ 0 := left_ne_zero_of_mul hq
          by_contra hgt; push Not at hgt
          exact ha (etaCutoff_eq_zero_of_ge ((le_div_iff₀ hrα_pos).mpr (by linarith)))
      have h1 := (hsub hp).1
      rw [sub_zero, abs_lt]; exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  obtain ⟨C_mode, m, hCmode_pos, hm_norm, hm_L2, hm_en⟩ := exists_boxModes (k := k) hl hE hab
  -- Norm-summability of `j ↦ boxCoeff a b f.toFun j • m j` in `H10Space`
  obtain ⟨C_dec, hCdec_nn, hCdec⟩ := boxCoeff_decay hab f (k + 2)
  have hsum_u₀ : Summable (fun j : Fin k → ℕ => ‖boxCoeff a b f.toFun j • m j‖) := by
    have hdom : Summable (fun j : Fin k → ℕ => (2 * C_dec * C_mode) * ((1 + (boxFreq a b j) ^ 2) ^ k)⁻¹) :=
      (summable_inv_one_add_boxFreq_pow hab).mul_left (2 * C_dec * C_mode)
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_) hdom
    rw [norm_smul, Real.norm_eq_abs]
    have hr_nn : 0 ≤ boxFreq a b j := boxFreq_nonneg a b j
    have h1r : 1 + boxFreq a b j ≤ 2 * (1 + (boxFreq a b j) ^ 2) := by nlinarith
    have hpos_pow : 0 < (1 + (boxFreq a b j) ^ 2) ^ (k + 2) := by positivity
    have hc_le : |boxCoeff a b f.toFun j| ≤ C_dec / (1 + (boxFreq a b j) ^ 2) ^ (k + 2) :=
      (le_div_iff₀ hpos_pow).mpr (hCdec j)
    have hpow_split : (1 + (boxFreq a b j) ^ 2) ^ (k + 2) =
        (1 + (boxFreq a b j) ^ 2) ^ k * (1 + (boxFreq a b j) ^ 2) ^ 2 := by ring
    have hge1 : 1 ≤ 1 + (boxFreq a b j) ^ 2 := by nlinarith
    calc |boxCoeff a b f.toFun j| * ‖m j‖
        ≤ (C_dec / (1 + (boxFreq a b j) ^ 2) ^ (k + 2)) * (C_mode * (1 + boxFreq a b j)) :=
          mul_le_mul hc_le (hm_norm j) (norm_nonneg _) (by positivity)
      _ ≤ (C_dec / (1 + (boxFreq a b j) ^ 2) ^ (k + 2)) * (C_mode * (2 * (1 + (boxFreq a b j) ^ 2))) := by
          gcongr
      _ = (2 * C_dec * C_mode) * ((1 + (boxFreq a b j) ^ 2) ^ k)⁻¹ * ((1 + (boxFreq a b j) ^ 2)⁻¹) := by
          rw [hpow_split]; field_simp [show (1 + (boxFreq a b j) ^ 2) ≠ 0 by positivity]
      _ ≤ (2 * C_dec * C_mode) * ((1 + (boxFreq a b j) ^ 2) ^ k)⁻¹ * 1 := by
          gcongr; exact inv_le_one_of_one_le₀ hge1
      _ = (2 * C_dec * C_mode) * ((1 + (boxFreq a b j) ^ 2) ^ k)⁻¹ := mul_one _
  let u₀ : H10Space k l (boxSlab l a b) := ∑' j : Fin k → ℕ, boxCoeff a b f.toFun j • m j
  have hu₀_hasSum : HasSum (fun j : Fin k → ℕ => boxCoeff a b f.toFun j • m j) u₀ :=
    hsum_u₀.of_norm.hasSum
  -- Verify `IsDirichletCorrection k E l (boxSlab l a b) η₀ u₀`
  have hu₀ : IsDirichletCorrection k E l (boxSlab l a b) η₀ u₀ := by
    intro v
    have h1 := hu₀_hasSum.map (energyForm k E l (boxSlab l a b) (toH10 v))
      (energyForm k E l (boxSlab l a b) (toH10 v)).continuous
    have hval : energyForm k E l (boxSlab l a b) (toH10 v) u₀ =
        ∑' j : Fin k → ℕ, boxCoeff a b f.toFun j *
          (-slabForm E v.toFun (fun p => α p.1 * boxSine a b j p.2)) := by
      have hterm : ∀ j, energyForm k E l (boxSlab l a b) (toH10 v) (boxCoeff a b f.toFun j • m j) =
          boxCoeff a b f.toFun j * (-slabForm E v.toFun (fun p => α p.1 * boxSine a b j p.2)) := fun j => by
        rw [map_smul, smul_eq_mul, hm_en j v]
      rw [← h1.tsum_eq]
      simp_rw [Function.comp_apply, hterm]
    rw [hval]
    -- Use IBP on `slabForm E v (α * boxSine j)` = `-∫ v * (α'' + (E - r_j²) α) * boxSine j`!
    have hsf_j : ∀ j : Fin k → ℕ,
        -slabForm E v.toFun (fun p => α p.1 * boxSine a b j p.2) =
        ∫ p : SlabPoint k, v.toFun p *
          ((deriv (deriv α) p.1 + E * α p.1 - (boxFreq a b j) ^ 2 * α p.1) * boxSine a b j p.2) := by
      intro j
      -- Same IBP as in `EndPositivity.neg_slabForm_prod_eq`!
      -- Even simpler: pick a smooth compact cutoff `χ` on `openBox a b` equal to `1` on the `y`-projection of `tsupport v`,
      -- so `g_j := χ * boxSine j : TestFnPlane k (openBox a b)` equals `boxSine j` near `tsupport v`,
      -- and apply `EndPositivity.neg_slabForm_prod_eq` directly!
      have hv1 : ContDiff ℝ (1 : WithTop ℕ∞) v.toFun := v.contDiff.of_le (by simp)
      let w : SlabPoint k → ℝ := fun p => α p.1 * boxSine a b j p.2
      have hw_cd : ContDiff ℝ (∞ : WithTop ℕ∞) w :=
        (hα_cd.comp contDiff_fst).mul ((contDiff_boxSine a b j).comp contDiff_snd)
      have hw2 : ContDiff ℝ (2 : WithTop ℕ∞) w := hw_cd.of_le (by simp)
      have hpdT_w : pdT w = fun p => deriv α p.1 * boxSine a b j p.2 := by
        ext p
        have hpath := hasDerivAt_slabT p
        have hfd : HasFDerivAt w (fderiv ℝ w p) (p.1 + (0 : ℝ), p.2) := by
          simpa using (hw2.differentiable (by norm_num) p).hasFDerivAt
        have h1 := hfd.comp_hasDerivAt (0 : ℝ) hpath
        have h2 : HasDerivAt (fun s : ℝ => α (p.1 + s) * boxSine a b j p.2)
            (deriv α p.1 * boxSine a b j p.2) 0 := by
          have ha : HasDerivAt (fun s : ℝ => p.1 + s) 1 (0 : ℝ) := by
            simpa using (hasDerivAt_id (0 : ℝ)).const_add p.1
          have hb : HasDerivAt α (deriv α p.1) (p.1 + 0) := by
            simpa using ((hα_cd.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).differentiable one_ne_zero p.1).hasDerivAt
          have hc := hb.comp (0 : ℝ) ha; rw [mul_one] at hc; exact hc.mul_const _
        exact h1.unique h2
      have hpdY_w : ∀ i : Fin k, pdY i w = fun p =>
          α p.1 * fderiv ℝ (boxSine a b j) p.2 (EuclideanSpace.single i 1) := by
        intro i; ext p
        have hpath := hasDerivAt_slabY p i
        have hfd : HasFDerivAt w (fderiv ℝ w p) (p.1, p.2 + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) := by
          simpa using (hw2.differentiable (by norm_num) p).hasFDerivAt
        have h1 := hfd.comp_hasDerivAt (0 : ℝ) hpath
        have h2 : HasDerivAt (fun s : ℝ => α p.1 * boxSine a b j (p.2 + s • EuclideanSpace.single i 1))
            (α p.1 * fderiv ℝ (boxSine a b j) p.2 (EuclideanSpace.single i 1)) 0 := by
          have ha : HasDerivAt (fun s : ℝ => p.2 + s • EuclideanSpace.single i (1 : ℝ))
              (EuclideanSpace.single i 1) 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add p.2
          have hb : HasFDerivAt (boxSine a b j) (fderiv ℝ (boxSine a b j) p.2)
              (p.2 + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) := by
            simpa using (((contDiff_boxSine a b j).of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).differentiable one_ne_zero p.2).hasFDerivAt
          exact (hb.comp_hasDerivAt (0 : ℝ) ha).const_mul _
        exact h1.unique h2
      have hIBP_T : -(∫ p : SlabPoint k, pdT v.toFun p * pdT w p) =
          ∫ p : SlabPoint k, v.toFun p * (deriv (deriv α) p.1 * boxSine a b j p.2) := by
        have hcd_w : ContDiff ℝ (1 : WithTop ℕ∞) (pdT w) :=
          (hw2.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const
        have hibp := ibp_slabPoint_dir hv1 v.hasCompactSupport hcd_w ((1 : ℝ), (0 : Euc k))
        have hrhs : ∀ p, fderiv ℝ (pdT w) p (1, 0) = deriv (deriv α) p.1 * boxSine a b j p.2 := fun p => by
          have hpath := hasDerivAt_slabT p
          have hfd : HasFDerivAt (pdT w) (fderiv ℝ (pdT w) p) (p.1 + (0 : ℝ), p.2) := by
            simpa using (hcd_w.differentiable one_ne_zero p).hasFDerivAt
          have h1 : HasDerivAt (fun s : ℝ => deriv α (p.1 + s) * boxSine a b j p.2)
              (fderiv ℝ (pdT w) p (1, 0)) 0 := by
            have h1' := hfd.comp_hasDerivAt (0 : ℝ) hpath
            simp only [Function.comp_def] at h1'
            have hfn : (fun s : ℝ => pdT w (p.1 + s, p.2)) =
                fun s => deriv α (p.1 + s) * boxSine a b j p.2 := by
              ext s; exact congr_fun hpdT_w (p.1 + s, p.2)
            rwa [hfn] at h1'
          have hα2 : ContDiff ℝ (2 : WithTop ℕ∞) α := hα_cd.of_le (by simp)
          have hαd1 : ContDiff ℝ (1 : WithTop ℕ∞) (deriv α) := by
            rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv] at hα2; exact hα2.2.2
          have h2 : HasDerivAt (fun s : ℝ => deriv α (p.1 + s) * boxSine a b j p.2)
              (deriv (deriv α) p.1 * boxSine a b j p.2) 0 := by
            have ha : HasDerivAt (fun s : ℝ => p.1 + s) 1 (0 : ℝ) := by
              simpa using (hasDerivAt_id (0 : ℝ)).const_add p.1
            have hb : HasDerivAt (deriv α) (deriv (deriv α) p.1) (p.1 + 0) := by
              simpa using (hαd1.differentiable one_ne_zero p.1).hasDerivAt
            have hc := hb.comp (0 : ℝ) ha; rw [mul_one] at hc; exact hc.mul_const _
          exact h1.unique h2
        simp_rw [hrhs] at hibp
        change -(∫ p : SlabPoint k, fderiv ℝ v.toFun p (1, 0) * pdT w p) = _
        linarith
      have hIBP_Y : ∀ i : Fin k, -(∫ p : SlabPoint k, pdY i v.toFun p * pdY i w p) =
          ∫ p : SlabPoint k, v.toFun p * (α p.1 *
            fderiv ℝ (fun z => fderiv ℝ (boxSine a b j) z (EuclideanSpace.single i 1)) p.2
              (EuclideanSpace.single i 1)) := by
        intro i
        have hcd_w : ContDiff ℝ (1 : WithTop ℕ∞) (pdY i w) :=
          (hw2.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const
        have hibp := ibp_slabPoint_dir hv1 v.hasCompactSupport hcd_w ((0 : ℝ), EuclideanSpace.single i 1)
        have hrhs : ∀ p, fderiv ℝ (pdY i w) p (0, EuclideanSpace.single i 1) =
            α p.1 * fderiv ℝ (fun z => fderiv ℝ (boxSine a b j) z (EuclideanSpace.single i 1)) p.2
              (EuclideanSpace.single i 1) := fun p => by
          have hpath := hasDerivAt_slabY p i
          have hfd : HasFDerivAt (pdY i w) (fderiv ℝ (pdY i w) p)
              (p.1, p.2 + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) := by
            simpa using (hcd_w.differentiable one_ne_zero p).hasFDerivAt
          have h1 : HasDerivAt (fun s : ℝ => α p.1 *
              fderiv ℝ (boxSine a b j) (p.2 + s • EuclideanSpace.single i 1) (EuclideanSpace.single i 1))
              (fderiv ℝ (pdY i w) p (0, EuclideanSpace.single i 1)) 0 := by
            have h1' := hfd.comp_hasDerivAt (0 : ℝ) hpath
            simp only [Function.comp_def] at h1'
            have hfn : (fun s : ℝ => pdY i w (p.1, p.2 + s • EuclideanSpace.single i 1)) =
                fun s => α p.1 *
                  fderiv ℝ (boxSine a b j) (p.2 + s • EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
              ext s; exact congr_fun (hpdY_w i) (p.1, p.2 + s • EuclideanSpace.single i 1)
            rwa [hfn] at h1'
          have hφ1 : ContDiff ℝ (1 : WithTop ℕ∞) (fun z => fderiv ℝ (boxSine a b j) z (EuclideanSpace.single i 1)) :=
            (((contDiff_boxSine a b j).of_le (show (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).fderiv_right
              (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const
          have h2 : HasDerivAt (fun s : ℝ => α p.1 *
              fderiv ℝ (boxSine a b j) (p.2 + s • EuclideanSpace.single i 1) (EuclideanSpace.single i 1))
              (α p.1 * fderiv ℝ (fun z => fderiv ℝ (boxSine a b j) z (EuclideanSpace.single i 1)) p.2
                (EuclideanSpace.single i 1)) 0 := by
            have ha : HasDerivAt (fun s : ℝ => p.2 + s • EuclideanSpace.single i (1 : ℝ))
                (EuclideanSpace.single i 1) 0 := by
              simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add p.2
            have hb : HasFDerivAt (fun z => fderiv ℝ (boxSine a b j) z (EuclideanSpace.single i 1))
                (fderiv ℝ (fun z => fderiv ℝ (boxSine a b j) z (EuclideanSpace.single i 1)) p.2)
                (p.2 + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) := by
              simpa using (hφ1.differentiable one_ne_zero p.2).hasFDerivAt
            exact (hb.comp_hasDerivAt (0 : ℝ) ha).const_mul _
          exact h1.unique h2
        simp_rw [hrhs] at hibp
        change -(∫ p : SlabPoint k, fderiv ℝ v.toFun p (0, EuclideanSpace.single i 1) * pdY i w p) = _
        linarith
      have hIT : Integrable (fun p => pdT v.toFun p * pdT w p) :=
        (((hv1.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
          ((hw2.continuous_fderiv (by norm_num)).clm_apply continuous_const)).integrable_of_hasCompactSupport
          ((HasCompactSupport.comp_left (v.hasCompactSupport.fderiv ℝ)
            (g := fun L : SlabPoint k →L[ℝ] ℝ => L (1, 0)) rfl).mul_right)
      have hIYi : ∀ i : Fin k, Integrable (fun p => pdY i v.toFun p * pdY i w p) := fun i =>
        (((hv1.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
          ((hw2.continuous_fderiv (by norm_num)).clm_apply continuous_const)).integrable_of_hasCompactSupport
          ((HasCompactSupport.comp_left (v.hasCompactSupport.fderiv ℝ)
            (g := fun L : SlabPoint k →L[ℝ] ℝ => L (0, EuclideanSpace.single i 1)) rfl).mul_right)
      have hIY : Integrable (fun p => ∑ i : Fin k, pdY i v.toFun p * pdY i w p) :=
        integrable_finset_sum_loc Finset.univ _ fun i _ => hIYi i
      have hIM : Integrable (fun p => E * (v.toFun p * w p)) :=
        ((v.contDiff.continuous.mul hw_cd.continuous).integrable_of_hasCompactSupport
          v.hasCompactSupport.mul_right).const_mul E
      have hα2 : ContDiff ℝ (2 : WithTop ℕ∞) α := hα_cd.of_le (by simp)
      have hα''_cont : Continuous (deriv (deriv α)) := by
        rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv] at hα2
        exact hα2.2.2.continuous_deriv le_rfl
      have hRT : Integrable (fun p => v.toFun p * (deriv (deriv α) p.1 * boxSine a b j p.2)) :=
        (v.contDiff.continuous.mul ((hα''_cont.comp continuous_fst).mul
          ((contDiff_boxSine a b j).continuous.comp continuous_snd))).integrable_of_hasCompactSupport
          v.hasCompactSupport.mul_right
      have hRYi : ∀ i : Fin k, Integrable (fun p => v.toFun p * (α p.1 *
          fderiv ℝ (fun z => fderiv ℝ (boxSine a b j) z (EuclideanSpace.single i 1)) p.2
            (EuclideanSpace.single i 1))) := fun i => by
        have hφ1 : ContDiff ℝ (1 : WithTop ℕ∞) (fun z => fderiv ℝ (boxSine a b j) z (EuclideanSpace.single i 1)) :=
          (((contDiff_boxSine a b j).of_le (show (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).fderiv_right
            (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const
        exact (v.contDiff.continuous.mul ((hα_cd.continuous.comp continuous_fst).mul
          (((hφ1.continuous_fderiv one_ne_zero).clm_apply continuous_const).comp continuous_snd))).integrable_of_hasCompactSupport
          v.hasCompactSupport.mul_right
      have hRY : Integrable (fun p => ∑ i : Fin k, v.toFun p * (α p.1 *
          fderiv ℝ (fun z => fderiv ℝ (boxSine a b j) z (EuclideanSpace.single i 1)) p.2
            (EuclideanSpace.single i 1))) :=
        integrable_finset_sum_loc Finset.univ _ fun i _ => hRYi i
      unfold slabForm gradInner
      have hITY : Integrable (fun p => pdT v.toFun p * pdT w p + ∑ i : Fin k, pdY i v.toFun p * pdY i w p) :=
        hIT.add hIY
      have hRTY : Integrable (fun p => v.toFun p * (deriv (deriv α) p.1 * boxSine a b j p.2) +
          ∑ i : Fin k, v.toFun p * (α p.1 *
            fderiv ℝ (fun z => fderiv ℝ (boxSine a b j) z (EuclideanSpace.single i 1)) p.2
              (EuclideanSpace.single i 1))) := hRT.add hRY
      rw [integral_sub hITY hIM, integral_add hIT hIY,
        integral_finset_sum_loc Finset.univ _ fun i _ => hIYi i]
      have hstep : -(((∫ p, pdT v.toFun p * pdT w p) +
            (∑ i : Fin k, ∫ p, pdY i v.toFun p * pdY i w p)) - ∫ p, E * (v.toFun p * w p)) =
          (-(∫ p, pdT v.toFun p * pdT w p)) + (∑ i : Fin k, -(∫ p, pdY i v.toFun p * pdY i w p)) +
          ∫ p, E * (v.toFun p * w p) := by
        rw [Finset.sum_neg_distrib]; ring
      rw [hstep, hIBP_T]
      simp_rw [hIBP_Y]
      rw [← integral_finset_sum_loc Finset.univ _ fun i _ => hRYi i,
        ← integral_add hRT hRY, ← integral_add hRTY hIM]
      congr 1; ext p
      have hsum_lap : (∑ i : Fin k, v.toFun p * (α p.1 *
          fderiv ℝ (fun z => fderiv ℝ (boxSine a b j) z (EuclideanSpace.single i 1)) p.2
            (EuclideanSpace.single i 1))) =
          v.toFun p * (α p.1 * lapPlane (boxSine a b j) p.2) := by
        unfold lapPlane; rw [Finset.mul_sum, Finset.mul_sum]
      rw [hsum_lap, lapPlane_boxSine]; dsimp [w]; ring
    simp_rw [hsf_j]
    rw [neg_slabForm_prod_eq E v hα_cd f]
    -- Swap `∑' j` and `∫ p`!
    have hα2 : ContDiff ℝ (2 : WithTop ℕ∞) α := hα_cd.of_le (by simp)
    have hα''_cont : Continuous (deriv (deriv α)) := by
      rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv] at hα2
      exact hα2.2.2.continuous_deriv le_rfl
    set M_sin : ℝ := ∏ i : Fin k, Real.sqrt (2 / (b i - a i))
    obtain ⟨M_v, hMv⟩ := v.hasCompactSupport.exists_bound_of_continuousOn
      (f := fun p : SlabPoint k => v.toFun p * (|deriv (deriv α) p.1| + |E * α p.1| + |α p.1|))
      ((v.contDiff.continuous.mul (((hα''_cont.comp continuous_fst).abs.add
        ((continuous_const.mul (hα_cd.continuous.comp continuous_fst)).abs)).add
          (hα_cd.continuous.comp continuous_fst).abs)).continuousOn)
    have hMv_nn : 0 ≤ max M_v 0 := le_max_right _ _
    have hswap : (∑' j : Fin k → ℕ, boxCoeff a b f.toFun j *
        ∫ p : SlabPoint k, v.toFun p *
          ((deriv (deriv α) p.1 + E * α p.1 - (boxFreq a b j) ^ 2 * α p.1) * boxSine a b j p.2)) =
        ∫ p : SlabPoint k, ∑' j : Fin k → ℕ, boxCoeff a b f.toFun j *
          (v.toFun p * ((deriv (deriv α) p.1 + E * α p.1 - (boxFreq a b j) ^ 2 * α p.1) * boxSine a b j p.2)) := by
      simp_rw [← integral_const_mul]
      symm
      refine MeasureTheory.integral_tsum ?_ ?_
      · intro j
        have hc : Continuous (fun p : SlabPoint k => boxCoeff a b f.toFun j *
            (v.toFun p * ((deriv (deriv α) p.1 + E * α p.1 - (boxFreq a b j) ^ 2 * α p.1) * boxSine a b j p.2))) :=
          continuous_const.mul (v.contDiff.continuous.mul
            ((((hα''_cont.comp continuous_fst).add (continuous_const.mul (hα_cd.continuous.comp continuous_fst))).sub
              (continuous_const.mul (hα_cd.continuous.comp continuous_fst))).mul
              ((contDiff_boxSine a b j).continuous.comp continuous_snd)))
        exact hc.aestronglyMeasurable
      · -- Bound `∑' j ∫⁻ p, ‖...‖ₑ < ⊤`
        have hts_meas : MeasurableSet (tsupport v.toFun) := (isClosed_tsupport _).measurableSet
        have hts_fin : volume (tsupport v.toFun) < ⊤ := v.hasCompactSupport.measure_lt_top
        have hle_j : ∀ j : Fin k → ℕ,
            ∫⁻ p : SlabPoint k, ‖boxCoeff a b f.toFun j *
              (v.toFun p * ((deriv (deriv α) p.1 + E * α p.1 - (boxFreq a b j) ^ 2 * α p.1) * boxSine a b j p.2))‖ₑ ≤
            ENNReal.ofReal (C_dec * (max M_v 0) * M_sin * ((1 + (boxFreq a b j) ^ 2) ^ k)⁻¹) *
              volume (tsupport v.toFun) := by
          intro j
          have hpos_pow : 0 < (1 + (boxFreq a b j) ^ 2) ^ (k + 2) := by positivity
          have hc_le : |boxCoeff a b f.toFun j| ≤ C_dec / (1 + (boxFreq a b j) ^ 2) ^ (k + 2) :=
            (le_div_iff₀ hpos_pow).mpr (hCdec j)
          calc ∫⁻ p : SlabPoint k, ‖boxCoeff a b f.toFun j *
                (v.toFun p * ((deriv (deriv α) p.1 + E * α p.1 - (boxFreq a b j) ^ 2 * α p.1) * boxSine a b j p.2))‖ₑ
              ≤ ∫⁻ p : SlabPoint k, (tsupport v.toFun).indicator
                  (fun _ => ENNReal.ofReal (C_dec * max M_v 0 * M_sin * ((1 + (boxFreq a b j) ^ 2) ^ k)⁻¹)) p := by
                refine lintegral_mono fun p => ?_
                by_cases hp : p ∈ tsupport v.toFun
                · rw [Set.indicator_of_mem hp, Real.eNorm_eq_ofReal_abs]
                  refine ENNReal.ofReal_le_ofReal ?_
                  have h1 : |v.toFun p * (deriv (deriv α) p.1 + E * α p.1 - (boxFreq a b j) ^ 2 * α p.1)| ≤
                      max M_v 0 * (1 + (boxFreq a b j) ^ 2) := by
                    have hbd := hMv p hp
                    rw [Real.norm_eq_abs, abs_mul] at hbd
                    have htri : |deriv (deriv α) p.1 + E * α p.1 - (boxFreq a b j) ^ 2 * α p.1| ≤
                        (|deriv (deriv α) p.1| + |E * α p.1| + |α p.1|) * (1 + (boxFreq a b j) ^ 2) := by
                      have ha1 : |deriv (deriv α) p.1 + E * α p.1 - (boxFreq a b j) ^ 2 * α p.1| ≤
                          |deriv (deriv α) p.1| + |E * α p.1| + (boxFreq a b j) ^ 2 * |α p.1| := by
                        calc |deriv (deriv α) p.1 + E * α p.1 - (boxFreq a b j) ^ 2 * α p.1|
                            ≤ |deriv (deriv α) p.1 + E * α p.1| + |(boxFreq a b j) ^ 2 * α p.1| := abs_sub _ _
                          _ ≤ |deriv (deriv α) p.1| + |E * α p.1| + (boxFreq a b j) ^ 2 * |α p.1| := by
                              rw [abs_mul (boxFreq a b j ^ 2) (α p.1), abs_of_nonneg (sq_nonneg (boxFreq a b j))]
                              gcongr; exact abs_add_le _ _
                      nlinarith [sq_nonneg (boxFreq a b j), abs_nonneg (deriv (deriv α) p.1),
                        abs_nonneg (E * α p.1), abs_nonneg (α p.1)]
                    have hsum_nn : 0 ≤ |deriv (deriv α) p.1| + |E * α p.1| + |α p.1| := by positivity
                    rw [abs_of_nonneg hsum_nn] at hbd
                    rw [abs_mul]
                    calc |v.toFun p| * |deriv (deriv α) p.1 + E * α p.1 - (boxFreq a b j) ^ 2 * α p.1|
                        ≤ |v.toFun p| * ((|deriv (deriv α) p.1| + |E * α p.1| + |α p.1|) * (1 + (boxFreq a b j) ^ 2)) :=
                          mul_le_mul_of_nonneg_left htri (abs_nonneg _)
                      _ = (|v.toFun p| * (|deriv (deriv α) p.1| + |E * α p.1| + |α p.1|)) * (1 + (boxFreq a b j) ^ 2) := by ring
                      _ ≤ max M_v 0 * (1 + (boxFreq a b j) ^ 2) :=
                          mul_le_mul_of_nonneg_right (hbd.trans (le_max_left _ _)) (by positivity)
                  have hpow_split : (1 + (boxFreq a b j) ^ 2) ^ (k + 2) =
                      (1 + (boxFreq a b j) ^ 2) ^ k * (1 + (boxFreq a b j) ^ 2) ^ 2 := by ring
                  have hge1 : 1 ≤ 1 + (boxFreq a b j) ^ 2 := by nlinarith [sq_nonneg (boxFreq a b j)]
                  calc |boxCoeff a b f.toFun j * (v.toFun p *
                        ((deriv (deriv α) p.1 + E * α p.1 - (boxFreq a b j) ^ 2 * α p.1) * boxSine a b j p.2))|
                      = |boxCoeff a b f.toFun j| *
                          (|v.toFun p * (deriv (deriv α) p.1 + E * α p.1 - (boxFreq a b j) ^ 2 * α p.1)| *
                            |boxSine a b j p.2|) := by
                        rw [abs_mul, abs_mul, abs_mul, abs_mul]; ring
                    _ ≤ (C_dec / (1 + (boxFreq a b j) ^ 2) ^ (k + 2)) *
                          ((max M_v 0 * (1 + (boxFreq a b j) ^ 2)) * M_sin) := by
                        refine mul_le_mul hc_le (mul_le_mul h1 (abs_boxSine_le a b j p.2) (abs_nonneg _) (by positivity))
                          (by positivity) (by positivity)
                    _ = C_dec * max M_v 0 * M_sin * ((1 + (boxFreq a b j) ^ 2) ^ k)⁻¹ * (1 + (boxFreq a b j) ^ 2)⁻¹ := by
                        rw [hpow_split]; field_simp [show (1 + (boxFreq a b j) ^ 2) ≠ 0 by positivity]
                    _ ≤ C_dec * max M_v 0 * M_sin * ((1 + (boxFreq a b j) ^ 2) ^ k)⁻¹ * 1 := by
                        gcongr; exact inv_le_one_of_one_le₀ hge1
                    _ = C_dec * max M_v 0 * M_sin * ((1 + (boxFreq a b j) ^ 2) ^ k)⁻¹ := mul_one _
                · rw [Set.indicator_of_notMem hp]
                  have hv0 : v.toFun p = 0 := by by_contra hne; exact hp (subset_tsupport _ hne)
                  simp [hv0]
            _ = ENNReal.ofReal (C_dec * max M_v 0 * M_sin * ((1 + (boxFreq a b j) ^ 2) ^ k)⁻¹) *
                  volume (tsupport v.toFun) := by
                rw [lintegral_indicator_const hts_meas]
        refine (lt_of_le_of_lt (ENNReal.tsum_le_tsum hle_j) ?_).ne
        rw [ENNReal.tsum_mul_right]
        refine ENNReal.mul_lt_top ?_ hts_fin
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
          ((summable_inv_one_add_boxFreq_pow hab).mul_left (C_dec * max M_v 0 * M_sin))]
        exact ENNReal.ofReal_lt_top
    rw [hswap]
    congr 1; ext p
    by_cases hp : p.2 ∈ openBox a b
    · have hsum_f := hasSum_boxSine hab f p.2 hp
      -- Also `lapPlane f` is a `TestFnPlane k (openBox a b)`!
      let lapF : TestFnPlane k (openBox a b) :=
        { toFun := fun y => f.toFun y - (oneSubLap f).toFun y
          contDiff := f.contDiff.sub (oneSubLap f).contDiff
          hasCompactSupport := f.hasCompactSupport.sub (oneSubLap f).hasCompactSupport
          tsupport_subset := (tsupport_sub _ _).trans (Set.union_subset f.tsupport_subset (oneSubLap f).tsupport_subset) }
      have hlapF_eq : lapF.toFun = lapPlane f.toFun := by
        ext y; dsimp [lapF, oneSubLap]; ring
      have hsum_lap := hasSum_boxSine hab lapF p.2 hp
      have hcoeff_lap : ∀ j, boxCoeff a b lapF.toFun j = -(boxFreq a b j) ^ 2 * boxCoeff a b f.toFun j := fun j => by
        rw [hlapF_eq]; exact boxCoeff_lapPlane f j
      have hsum_lap' : HasSum (fun j : Fin k → ℕ => (-(boxFreq a b j) ^ 2 * boxCoeff a b f.toFun j) * boxSine a b j p.2)
          (lapPlane f.toFun p.2) := by
        rw [hlapF_eq] at hsum_lap
        convert hsum_lap using 1; ext j; rw [boxCoeff_lapPlane f j]
      have hcomb := (hsum_f.mul_left (v.toFun p * (deriv (deriv α) p.1 + E * α p.1))).add
        (hsum_lap'.mul_left (v.toFun p * α p.1))
      have hrew_sum : (fun j : Fin k → ℕ =>
          v.toFun p * (deriv (deriv α) p.1 + E * α p.1) * (boxCoeff a b f.toFun j * boxSine a b j p.2) +
          v.toFun p * α p.1 * (-(boxFreq a b j) ^ 2 * boxCoeff a b f.toFun j * boxSine a b j p.2)) =
          fun j => boxCoeff a b f.toFun j * (v.toFun p *
            ((deriv (deriv α) p.1 + E * α p.1 - (boxFreq a b j) ^ 2 * α p.1) * boxSine a b j p.2)) := by
        ext j; ring
      rw [hrew_sum] at hcomb
      rw [hcomb.tsum_eq]; ring
    · have hv0 : v.toFun p = 0 := by
        by_contra hne
        have := v.tsupport_subset (subset_tsupport _ hne)
        rw [slabInterior_boxSlab hl a b] at this
        exact hp this.2
      simp [hv0]
  -- Plug `u₀` into `tendsto_endPairing_etaCutoff`!
  have hlim_ep := tendsto_endPairing_etaCutoff hl hE (isOpen_boxSlab l a b) f' g' hη₀ hu₀
  -- Compute the integral at `ε ∈ (0, l / 4)` using `toL2SlabCLM u₀ = ∑' j, c_j(f) • toL2SlabCLM (m j)`
  have hL2_u₀_hasSum : HasSum (fun j : Fin k → ℕ =>
      boxCoeff a b f.toFun j • toL2SlabCLM k l (boxSlab l a b) (m j))
      (toL2SlabCLM k l (boxSlab l a b) u₀) := by
    simpa [Function.comp_def] using
      hu₀_hasSum.map (toL2SlabCLM k l (boxSlab l a b)) (toL2SlabCLM k l (boxSlab l a b)).continuous
  -- Helper: for `0 < ε < l / 4`, evaluate `∫_G (toL2SlabCLM u₀) * W_ε` as `∑' j, c_j(f) * c_j(g) * I_j(ε)`
  let I_mode : (Fin k → ℕ) → ℝ → ℝ := fun j ε =>
    ∫ t in Set.Ioo (0 : ℝ) l, sFunc E l t (boxFreq a b j) * (ε⁻¹ ^ 2 * deriv (deriv etaCutoff) ((l - t) / ε))
  have hI_eq : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∫ p : SlabPoint k, (toL2SlabCLM k l (boxSlab l a b) u₀ : SlabPoint k → ℝ) p *
        (ε⁻¹ ^ 2 * deriv (deriv etaCutoff) ((l - p.1) / ε) * g'.toFun p.2)) =
      ∑' j : Fin k → ℕ, boxCoeff a b f.toFun j * boxCoeff a b g.toFun j * I_mode j ε := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < l / 4 by linarith)] with ε hε
    let W : SlabPoint k → ℝ := fun p => ε⁻¹ ^ 2 * deriv (deriv etaCutoff) ((l - p.1) / ε) * g.toFun p.2
    have hW_cont : Continuous W := by
      have hc2 : ContDiff ℝ (2 : WithTop ℕ∞) etaCutoff := contDiff_etaCutoff.of_le (by simp)
      have hc'' : Continuous (deriv (deriv etaCutoff)) := by
        rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv] at hc2
        exact hc2.2.2.continuous_deriv le_rfl
      exact (continuous_const.mul (hc''.comp ((continuous_const.sub continuous_fst).div_const ε))).mul
        (g.contDiff.continuous.comp continuous_snd)
    have hW_cs : HasCompactSupport W := by
      have hcs1 : HasCompactSupport (fun t : ℝ => ε⁻¹ ^ 2 * deriv (deriv etaCutoff) ((l - t) / ε)) := by
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := l - ε) (b := l + ε)) fun t ht => ?_
        rw [Function.mem_support] at ht; constructor
        · by_contra hlt; push Not at hlt
          have hgt1 : 1 < (l - t) / ε := (one_lt_div hε.1).mpr (by linarith)
          exact ht (by rw [deriv_deriv_etaCutoff_of_pos (by linarith), etaBump_zero_of_ge _ hgt1.le]; simp)
        · by_contra hgt; push Not at hgt
          have hlt_neg : (l - t) / ε < -1 := (div_lt_iff₀ hε.1).mpr (by linarith)
          have hev : etaCutoff =ᶠ[𝓝 ((l - t) / ε)] fun _ => (0 : ℝ) := by
            filter_upwards [Iio_mem_nhds hlt_neg] with s hs; exact etaCutoff_eq_zero_of_le hs.le
          have hev1 : deriv etaCutoff =ᶠ[𝓝 ((l - t) / ε)] fun _ => (0 : ℝ) := by
            filter_upwards [hev.eventuallyEq_nhds] with s hs; rw [hs.deriv_eq, deriv_const]
          exact ht (by rw [hev1.deriv_eq, deriv_const]; simp)
      exact hasCompactSupport_prod_mul_loc hcs1 g.hasCompactSupport
    have hW_memLp : MemLp W 2 (volume : Measure (SlabPoint k)) := hW_cont.memLp_of_hasCompactSupport hW_cs
    let W_lp : Lp ℝ 2 (volume : Measure (SlabPoint k)) := hW_memLp.toLp W
    have hinner_u₀ : (∫ p : SlabPoint k, (toL2SlabCLM k l (boxSlab l a b) u₀ : SlabPoint k → ℝ) p * W p) =
        ⟪W_lp, toL2SlabCLM k l (boxSlab l a b) u₀⟫ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp hW_memLp] with p hp
      rw [hp, real_inner_comm]; exact mul_comm _ _
    rw [show g'.toFun = g.toFun from rfl, hinner_u₀]
    have hsum_inner := hL2_u₀_hasSum.map (innerSL ℝ W_lp) (innerSL ℝ W_lp).continuous
    change (innerSL ℝ W_lp) (toL2SlabCLM k l (boxSlab l a b) u₀) = _
    rw [← hsum_inner.tsum_eq]
    congr 1; ext j
    simp only [Function.comp_apply, innerSL_apply_apply, inner_smul_right]
    have hinner_mj : ⟪W_lp, toL2SlabCLM k l (boxSlab l a b) (m j)⟫ = boxCoeff a b g.toFun j * I_mode j ε := by
      rw [L2.inner_def]
      have hG_meas : MeasurableSet (slabInterior l (boxSlab l a b)) :=
        ((isOpen_boxSlab l a b).inter (isOpen_Ioo.prod isOpen_univ)).measurableSet
      have heq_ae : (fun p : SlabPoint k =>
          ⟪(W_lp : SlabPoint k → ℝ) p, (toL2SlabCLM k l (boxSlab l a b) (m j) : SlabPoint k → ℝ) p⟫) =ᵐ[volume]
          (slabInterior l (boxSlab l a b)).indicator
            (fun p => (sFunc E l p.1 (boxFreq a b j) * (ε⁻¹ ^ 2 * deriv (deriv etaCutoff) ((l - p.1) / ε))) *
              (g.toFun p.2 * boxSine a b j p.2)) := by
        filter_upwards [MemLp.coeFn_toLp hW_memLp, hm_L2 j] with p hWp hmp
        rw [hWp, hmp]
        by_cases hp : p ∈ slabInterior l (boxSlab l a b)
        · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp]
          have hα_kill : α p.1 * (ε⁻¹ ^ 2 * deriv (deriv etaCutoff) ((l - p.1) / ε)) = 0 := by
            by_cases ht : p.1 < l - ε
            · have hgt1 : 1 < (l - p.1) / ε := (one_lt_div hε.1).mpr (by linarith)
              rw [deriv_deriv_etaCutoff_of_pos (by linarith), etaBump_zero_of_ge _ hgt1.le]; simp
            · push Not at ht
              have hge : 1 ≤ p.1 / rα := (one_le_div hrα_pos).mpr (by linarith [hε.2])
              rw [show α p.1 = 0 from etaCutoff_eq_zero_of_ge hge, zero_mul]
          dsimp [W]; change ((sFunc E l p.1 (boxFreq a b j) - α p.1) * boxSine a b j p.2) *
            (ε⁻¹ ^ 2 * deriv (deriv etaCutoff) ((l - p.1) / ε) * g.toFun p.2) = _
          have hcalc : ((sFunc E l p.1 (boxFreq a b j) - α p.1) * boxSine a b j p.2) *
              (ε⁻¹ ^ 2 * deriv (deriv etaCutoff) ((l - p.1) / ε) * g.toFun p.2) =
              sFunc E l p.1 (boxFreq a b j) * (ε⁻¹ ^ 2 * deriv (deriv etaCutoff) ((l - p.1) / ε)) *
                (g.toFun p.2 * boxSine a b j p.2) -
              (α p.1 * (ε⁻¹ ^ 2 * deriv (deriv etaCutoff) ((l - p.1) / ε))) * (g.toFun p.2 * boxSine a b j p.2) := by ring
          rw [hcalc, hα_kill, zero_mul, sub_zero]
        · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp, inner_zero_right]
      rw [integral_congr_ae heq_ae, integral_indicator hG_meas, slabInterior_boxSlab hl a b]
      -- Factor via Fubini on `(0, l) × openBox a b`
      have hc2 : ContDiff ℝ (2 : WithTop ℕ∞) etaCutoff := contDiff_etaCutoff.of_le (by simp)
      have hc'' : Continuous (deriv (deriv etaCutoff)) := by
        rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv] at hc2
        exact hc2.2.2.continuous_deriv le_rfl
      have hft_cont : Continuous (fun t => sFunc E l t (boxFreq a b j) *
          (ε⁻¹ ^ 2 * deriv (deriv etaCutoff) ((l - t) / ε))) :=
        (contDiff_sFunc E l _).continuous.mul
          (continuous_const.mul (hc''.comp ((continuous_const.sub continuous_id).div_const ε)))
      have hfy_cont : Continuous (fun y => g.toFun y * boxSine a b j y) :=
        g.contDiff.continuous.mul (contDiff_boxSine a b j).continuous
      have hK_cpt : IsCompact (Set.Icc 0 l ×ˢ
          (WithLp.toLp 2 '' Set.univ.pi (fun i : Fin k => Set.Icc (a i) (b i)))) :=
        isCompact_Icc.prod ((isCompact_univ_pi fun i => isCompact_Icc).image
          (PiLp.continuous_toLp 2 (fun _ : Fin k => ℝ)))
      have hsub : Set.Ioo 0 l ×ˢ openBox a b ⊆ Set.Icc 0 l ×ˢ
          (WithLp.toLp 2 '' Set.univ.pi (fun i : Fin k => Set.Icc (a i) (b i))) :=
        Set.prod_mono Ioo_subset_Icc_self
          (fun y hy => ⟨WithLp.ofLp y, fun i _ => ⟨(hy i).1.le, (hy i).2.le⟩, rfl⟩)
      have hint_p : Integrable ((Set.Ioo 0 l ×ˢ openBox a b).indicator
          (fun p : SlabPoint k => (sFunc E l p.1 (boxFreq a b j) *
            (ε⁻¹ ^ 2 * deriv (deriv etaCutoff) ((l - p.1) / ε))) * (g.toFun p.2 * boxSine a b j p.2))) :=
        (((hft_cont.comp continuous_fst).mul (hfy_cont.comp continuous_snd)).continuousOn.integrableOn_compact
          hK_cpt |>.mono_set hsub).integrable_indicator (measurableSet_Ioo.prod (measurableSet_openBox a b))
      rw [← integral_indicator (measurableSet_Ioo.prod (measurableSet_openBox a b)),
        Measure.volume_eq_prod, integral_prod _ hint_p]
      have hinner_t : ∀ t : ℝ,
          ∫ y : Euc k, (Set.Ioo 0 l ×ˢ openBox a b).indicator
            (fun p : SlabPoint k => (sFunc E l p.1 (boxFreq a b j) *
              (ε⁻¹ ^ 2 * deriv (deriv etaCutoff) ((l - p.1) / ε))) * (g.toFun p.2 * boxSine a b j p.2)) (t, y) =
          (Set.Ioo 0 l).indicator (fun t => sFunc E l t (boxFreq a b j) *
            (ε⁻¹ ^ 2 * deriv (deriv etaCutoff) ((l - t) / ε))) t * boxCoeff a b g.toFun j := by
        intro t
        by_cases ht : t ∈ Set.Ioo 0 l
        · rw [Set.indicator_of_mem ht, boxCoeff, ← integral_const_mul, ← integral_indicator (measurableSet_openBox a b)]
          congr 1; ext y
          by_cases hy : y ∈ openBox a b
          · have hmem : (t, y) ∈ Set.Ioo 0 l ×ˢ openBox a b := ⟨ht, hy⟩
            rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hy]
          · have hnot : (t, y) ∉ Set.Ioo 0 l ×ˢ openBox a b := fun h => hy h.2
            rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hy]
        · rw [Set.indicator_of_notMem ht, zero_mul]
          have h0 : (fun y : Euc k => (Set.Ioo 0 l ×ˢ openBox a b).indicator
              (fun p : SlabPoint k => (sFunc E l p.1 (boxFreq a b j) *
                (ε⁻¹ ^ 2 * deriv (deriv etaCutoff) ((l - p.1) / ε))) * (g.toFun p.2 * boxSine a b j p.2)) (t, y)) =
              fun _ => 0 := by
            ext y
            have hnot : (t, y) ∉ Set.Ioo 0 l ×ˢ openBox a b := fun h => ht h.1
            exact Set.indicator_of_notMem hnot _
          rw [h0, integral_zero]
      simp_rw [hinner_t]
      rw [integral_mul_const, integral_indicator measurableSet_Ioo, mul_comm]
    rw [hinner_mj]; ring
  -- Now prove `Tendsto (fun ε => ∑' j, c_j(f) * c_j(g) * I_mode j ε) (𝓝[>] 0) (𝓝 (∑' j, gFunc E l r_j * c_j(f) * c_j(g)))`!
  obtain ⟨C_d, hCd_pos, hCd⟩ := abs_deriv_sFunc_le hl hE
  -- 1D change of variable `s = (l - t) / ε` gives `I_mode j ε = ∫_0^1 (sFunc(l - ε s, r_j) / ε) * etaCutoff''(s) ds`!
  have hI_cov : ∀ j : Fin k → ℕ, ∀ ε ∈ Set.Ioo (0 : ℝ) (l / 4),
      I_mode j ε = ∫ s in (0 : ℝ)..1, (sFunc E l (l - ε * s) (boxFreq a b j) / ε) * deriv (deriv etaCutoff) s := by
    intro j ε hε
    dsimp [I_mode]
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hl.le]
    have hsplit : ∫ t in (0 : ℝ)..l, sFunc E l t (boxFreq a b j) * (ε⁻¹ ^ 2 * deriv (deriv etaCutoff) ((l - t) / ε)) =
        ∫ t in (l - ε)..l, sFunc E l t (boxFreq a b j) * (ε⁻¹ ^ 2 * deriv (deriv etaCutoff) ((l - t) / ε)) := by
      have hc2 : ContDiff ℝ (2 : WithTop ℕ∞) etaCutoff := contDiff_etaCutoff.of_le (by simp)
      have hc'' : Continuous (deriv (deriv etaCutoff)) := by
        rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv] at hc2
        exact hc2.2.2.continuous_deriv le_rfl
      have hcont : Continuous (fun t => sFunc E l t (boxFreq a b j) * (ε⁻¹ ^ 2 * deriv (deriv etaCutoff) ((l - t) / ε))) :=
        (contDiff_sFunc E l _).continuous.mul
          (continuous_const.mul (hc''.comp ((continuous_const.sub continuous_id).div_const ε)))
      rw [← intervalIntegral.integral_add_adjacent_intervals (b := l - ε)
        (hcont.intervalIntegrable 0 (l - ε)) (hcont.intervalIntegrable (l - ε) l)]
      have hzero : ∫ t in (0 : ℝ)..(l - ε),
          sFunc E l t (boxFreq a b j) * (ε⁻¹ ^ 2 * deriv (deriv etaCutoff) ((l - t) / ε)) = 0 := by
        have hcongr : ∫ t in (0 : ℝ)..(l - ε),
            sFunc E l t (boxFreq a b j) * (ε⁻¹ ^ 2 * deriv (deriv etaCutoff) ((l - t) / ε)) =
            ∫ _t in (0 : ℝ)..(l - ε), (0 : ℝ) := by
          refine intervalIntegral.integral_congr fun t ht => ?_
          rw [Set.uIcc_of_le (by linarith [hε.2])] at ht
          have hge : 1 ≤ (l - t) / ε := (one_le_div hε.1).mpr (by linarith [ht.2])
          have hpos_arg : 0 < (l - t) / ε := lt_of_lt_of_le one_pos hge
          rw [deriv_deriv_etaCutoff_of_pos hpos_arg, etaBump_zero_of_ge _ hge]; simp
        rw [hcongr, intervalIntegral.integral_zero]
      rw [hzero, zero_add]
    rw [hsplit]
    -- Substitute `t = l - ε * s` (`s ∈ [0, 1]`)
    have hcomp := intervalIntegral.integral_comp_mul_left
      (fun u => sFunc E l (l - u) (boxFreq a b j) * (ε⁻¹ ^ 2 * deriv (deriv etaCutoff) (u / ε)))
      (a := (0 : ℝ)) (b := 1) (c := ε)
    have hcomp2 := intervalIntegral.integral_comp_sub_left
      (fun t => sFunc E l t (boxFreq a b j) * (ε⁻¹ ^ 2 * deriv (deriv etaCutoff) ((l - t) / ε)))
      l (a := 0) (b := ε)
    simp only [sub_zero, sub_sub_cancel] at hcomp2
    rw [← hcomp2]
    have hε0 : ε * 0 = 0 := mul_zero ε
    have hε1 : ε * 1 = ε := mul_one ε
    rw [hε0, hε1] at hcomp
    have heq_f : ∀ s : ℝ, sFunc E l (l - ε * s) (boxFreq a b j) * (ε⁻¹ ^ 2 * deriv (deriv etaCutoff) (ε * s / ε)) =
        ε⁻¹ * ((sFunc E l (l - ε * s) (boxFreq a b j) / ε) * deriv (deriv etaCutoff) s) := fun s => by
      rw [mul_div_cancel_left₀ s hε.1.ne']; ring
    simp_rw [heq_f, intervalIntegral.integral_const_mul] at hcomp
    have hne : ε⁻¹ ≠ 0 := inv_ne_zero hε.1.ne'
    have hmul : ε * (ε⁻¹ * ∫ s in (0 : ℝ)..1, (sFunc E l (l - ε * s) (boxFreq a b j) / ε) * deriv (deriv etaCutoff) s) =
        ∫ s in (0 : ℝ)..1, (sFunc E l (l - ε * s) (boxFreq a b j) / ε) * deriv (deriv etaCutoff) s := by
      field_simp [hε.1.ne']
    have hmul2 : ε * (ε⁻¹ • ∫ u in (0 : ℝ)..ε, sFunc E l (l - u) (boxFreq a b j) *
        (ε⁻¹ ^ 2 * deriv (deriv etaCutoff) (u / ε))) =
        ∫ u in (0 : ℝ)..ε, sFunc E l (l - u) (boxFreq a b j) * (ε⁻¹ ^ 2 * deriv (deriv etaCutoff) (u / ε)) := by
      rw [smul_eq_mul]; field_simp [hε.1.ne']
    rw [← hmul2, ← hcomp hε.1.ne', hmul]
  -- Pointwise limit `I_mode j ε → gFunc E l (boxFreq a b j)` and uniform bound `|I_mode j ε| ≤ C_d * (1 + r_j)`
  have hI_bound : ∀ j : Fin k → ℕ, ∀ ε ∈ Set.Ioo (0 : ℝ) (l / 4),
      |I_mode j ε| ≤ C_d * (1 + boxFreq a b j) := by
    intro j ε hε
    rw [hI_cov j ε hε]
    set r := boxFreq a b j
    have hr_nn : 0 ≤ r := boxFreq_nonneg a b j
    have hmvt : ∀ s ∈ Set.Icc (0 : ℝ) 1, |sFunc E l (l - ε * s) r / ε| ≤ C_d * (1 + r) * s := fun s hs => by
      have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun t => sFunc E l t r) (f' := deriv (fun t => sFunc E l t r))
        (s := Set.Icc (l - ε * s) l) (C := C_d * (1 + r))
        (fun t _ => (((contDiff_sFunc E l r).of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).differentiable one_ne_zero t).hasDerivAt.hasDerivWithinAt)
        (fun t ht => by
          rw [Real.norm_eq_abs]
          simpa [abs_of_nonneg hr_nn] using hCd t ⟨by nlinarith [ht.1, hs.1, hs.2, hε.1, hε.2], ht.2⟩ r)
        (convex_Icc _ _) ⟨by nlinarith [hs.1, hε.1], le_rfl⟩ ⟨le_rfl, by nlinarith [hs.1, hε.1]⟩
      rw [sFunc_top, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
        show l - ε * s - l = -(ε * s) by ring, abs_neg, abs_of_nonneg (mul_nonneg hε.1.le hs.1)] at h1
      rw [abs_div, abs_of_pos hε.1, div_le_iff₀ hε.1]
      linarith [show C_d * (1 + r) * (ε * s) = C_d * (1 + r) * s * ε by ring]
    have hc2 : ContDiff ℝ (2 : WithTop ℕ∞) etaCutoff := contDiff_etaCutoff.of_le (by simp)
    have hc'' : Continuous (deriv (deriv etaCutoff)) := by
      rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv] at hc2
      exact hc2.2.2.continuous_deriv le_rfl
    have hnn_int : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ deriv (deriv etaCutoff) s := fun s hs =>
      deriv_deriv_etaCutoff_nonneg_of_pos hs.1
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    calc |∫ s in Set.Ioo (0 : ℝ) 1, (sFunc E l (l - ε * s) r / ε) * deriv (deriv etaCutoff) s|
        ≤ ∫ s in Set.Ioo (0 : ℝ) 1, |(sFunc E l (l - ε * s) r / ε) * deriv (deriv etaCutoff) s| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ s in Set.Ioo (0 : ℝ) 1, (C_d * (1 + r) * s) * deriv (deriv etaCutoff) s := by
          refine setIntegral_mono_on
            ((((((contDiff_sFunc E l r).continuous.comp (continuous_const.sub (continuous_const.mul continuous_id))).div_const ε).mul
              hc'').abs).continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Ioo_subset_Icc_self)
            (((continuous_const.mul continuous_id).mul hc'').continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Ioo_subset_Icc_self)
            measurableSet_Ioo fun s hs => ?_
          rw [abs_mul, abs_of_nonneg (hnn_int s hs)]
          exact mul_le_mul_of_nonneg_right (hmvt s ⟨hs.1.le, hs.2.le⟩) (hnn_int s hs)
      _ = C_d * (1 + r) * ∫ s in (0 : ℝ)..1, s * deriv (deriv etaCutoff) s := by
          have hrew : (fun s : ℝ => C_d * (1 + r) * s * deriv (deriv etaCutoff) s) =
              fun s => (C_d * (1 + r)) * (s * deriv (deriv etaCutoff) s) := by ext s; ring
          rw [hrew, integral_const_mul, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
      _ = C_d * (1 + r) := by rw [integral_mul_deriv_deriv_etaCutoff, mul_one]
  have hI_lim : ∀ j : Fin k → ℕ, Tendsto (I_mode j) (𝓝[>] 0) (𝓝 (gFunc E l (boxFreq a b j))) := by
    intro j
    set r := boxFreq a b j
    have hr_nn : 0 ≤ r := boxFreq_nonneg a b j
    have hc2 : ContDiff ℝ (2 : WithTop ℕ∞) etaCutoff := contDiff_etaCutoff.of_le (by simp)
    have hc'' : Continuous (deriv (deriv etaCutoff)) := by
      rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv] at hc2
      exact hc2.2.2.continuous_deriv le_rfl
    have hlim_int : Tendsto (fun ε : ℝ => ∫ s in Set.Ioo (0 : ℝ) 1,
          (sFunc E l (l - ε * s) r / ε) * deriv (deriv etaCutoff) s)
        (𝓝[>] 0) (𝓝 (∫ s in Set.Ioo (0 : ℝ) 1, (gFunc E l r * s) * deriv (deriv etaCutoff) s)) := by
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
        (fun s => (C_d * (1 + r) * s) * deriv (deriv etaCutoff) s) ?_ ?_ ?_ ?_
      · refine Eventually.of_forall fun ε => ?_
        exact (((((contDiff_sFunc E l r).continuous.comp
          (continuous_const.sub (continuous_const.mul continuous_id))).div_const ε).mul hc'').aestronglyMeasurable)
      · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < l / 4 by linarith)] with ε hε
        refine (ae_restrict_mem measurableSet_Ioo).mono fun s hs => ?_
        have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := fun t => sFunc E l t r) (f' := deriv (fun t => sFunc E l t r))
          (s := Set.Icc (l - ε * s) l) (C := C_d * (1 + r))
          (fun t _ => (((contDiff_sFunc E l r).of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).differentiable one_ne_zero t).hasDerivAt.hasDerivWithinAt)
          (fun t ht => by
            rw [Real.norm_eq_abs]
            simpa [abs_of_nonneg hr_nn] using hCd t ⟨by nlinarith [ht.1, hs.1, hs.2, hε.1, hε.2], ht.2⟩ r)
          (convex_Icc _ _) ⟨by nlinarith [hs.1, hε.1], le_rfl⟩ ⟨le_rfl, by nlinarith [hs.1, hε.1]⟩
        rw [sFunc_top, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
          show l - ε * s - l = -(ε * s) by ring, abs_neg, abs_of_nonneg (mul_nonneg hε.1.le hs.1.le)] at h1
        rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hε.1,
          abs_of_nonneg (deriv_deriv_etaCutoff_nonneg_of_pos hs.1)]
        refine mul_le_mul_of_nonneg_right ((div_le_iff₀ hε.1).mpr (by linarith [show C_d * (1 + r) * (ε * s) = C_d * (1 + r) * s * ε by ring]))
          (deriv_deriv_etaCutoff_nonneg_of_pos hs.1)
      · exact (((continuous_const.mul continuous_id).mul hc'').continuousOn.integrableOn_compact
          isCompact_Icc).mono_set Ioo_subset_Icc_self
      · refine (ae_restrict_mem measurableSet_Ioo).mono fun s hs => ?_
        have hdt := hasDerivAt_sFunc_top E l r
        rw [hasDerivAt_iff_tendsto_slope] at hdt
        have hpath : Tendsto (fun ε : ℝ => l - ε * s) (𝓝[>] 0) (𝓝[≠] l) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · have h1 : Tendsto (fun ε : ℝ => l - ε * s) (𝓝 0) (𝓝 (l - 0 * s)) :=
              (continuous_const.sub (continuous_id.mul continuous_const)).continuousAt.tendsto
            simpa using h1.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
            exact ne_of_lt (by nlinarith [hs.1])
        have hcomp := hdt.comp hpath
        have hmul := hcomp.mul_const (-s)
        have hrew : (fun ε : ℝ => slope (fun u => sFunc E l u r) l (l - ε * s) * (-s)) =ᶠ[𝓝[>] 0]
            fun ε => sFunc E l (l - ε * s) r / ε := by
          filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
          rw [slope_def_field, sFunc_top, sub_zero, show l - ε * s - l = -(ε * s) by ring]
          field_simp [hε.ne', hs.1.ne']
        have hq_lim : Tendsto (fun ε : ℝ => sFunc E l (l - ε * s) r / ε) (𝓝[>] 0) (𝓝 (gFunc E l r * s)) := by
          have htarget : -gFunc E l r * -s = gFunc E l r * s := by ring
          rw [htarget] at hmul
          exact hmul.congr' hrew
        exact hq_lim.mul_const _
    have hval_lim : ∫ s in Set.Ioo (0 : ℝ) 1, (gFunc E l r * s) * deriv (deriv etaCutoff) s = gFunc E l r := by
      have hrew : (fun s : ℝ => gFunc E l r * s * deriv (deriv etaCutoff) s) =
          fun s => gFunc E l r * (s * deriv (deriv etaCutoff) s) := by ext s; ring
      rw [hrew, integral_const_mul, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
        integral_mul_deriv_deriv_etaCutoff, mul_one]
    rw [hval_lim] at hlim_int
    refine hlim_int.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < l / 4 by linarith)] with ε hε
    rw [hI_cov j ε hε, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  -- Dominated convergence on the `j`-tsum!
  obtain ⟨Cg, hCg_nn, hCg⟩ := boxCoeff_decay hab g 0
  have hsum_lim : Tendsto (fun ε => ∑' j : Fin k → ℕ, boxCoeff a b f.toFun j * boxCoeff a b g.toFun j * I_mode j ε)
      (𝓝[>] 0) (𝓝 (∑' j : Fin k → ℕ, gFunc E l (boxFreq a b j) * boxCoeff a b f.toFun j * boxCoeff a b g.toFun j)) := by
    let bound : (Fin k → ℕ) → ℝ := fun j =>
      (2 * C_dec * Cg * C_d) * ((1 + (boxFreq a b j) ^ 2) ^ k)⁻¹
    have hbound_sum : Summable bound := (summable_inv_one_add_boxFreq_pow hab).mul_left _
    have htsum := tendsto_tsum_of_dominated_convergence
      (f := fun ε j => boxCoeff a b f.toFun j * boxCoeff a b g.toFun j * I_mode j ε)
      (g := fun j => boxCoeff a b f.toFun j * boxCoeff a b g.toFun j * gFunc E l (boxFreq a b j))
      (bound := bound) hbound_sum
      (fun j => (hI_lim j).const_mul _) ?_
    · convert htsum using 2; congr 1; ext j; ring
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < l / 4 by linarith)] with ε hε j
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have hpos_pow : 0 < (1 + (boxFreq a b j) ^ 2) ^ (k + 2) := by positivity
      have hc_le : |boxCoeff a b f.toFun j| ≤ C_dec / (1 + (boxFreq a b j) ^ 2) ^ (k + 2) :=
        (le_div_iff₀ hpos_pow).mpr (hCdec j)
      have hcg_le : |boxCoeff a b g.toFun j| ≤ Cg := by simpa using hCg j
      have h1r : 1 + boxFreq a b j ≤ 2 * (1 + (boxFreq a b j) ^ 2) := by
        have := boxFreq_nonneg a b j; nlinarith
      have hpow_split : (1 + (boxFreq a b j) ^ 2) ^ (k + 2) =
          (1 + (boxFreq a b j) ^ 2) ^ k * (1 + (boxFreq a b j) ^ 2) ^ 2 := by ring
      have hge1 : 1 ≤ 1 + (boxFreq a b j) ^ 2 := by nlinarith [sq_nonneg (boxFreq a b j)]
      calc |boxCoeff a b f.toFun j| * |boxCoeff a b g.toFun j| * |I_mode j ε|
          ≤ (C_dec / (1 + (boxFreq a b j) ^ 2) ^ (k + 2)) * Cg * (C_d * (1 + boxFreq a b j)) := by
            refine mul_le_mul (mul_le_mul hc_le hcg_le (abs_nonneg _) (by positivity))
              (hI_bound j ε hε) (abs_nonneg _) (by positivity)
        _ ≤ (C_dec / (1 + (boxFreq a b j) ^ 2) ^ (k + 2)) * Cg * (C_d * (2 * (1 + (boxFreq a b j) ^ 2))) := by
            gcongr
        _ = (2 * C_dec * Cg * C_d) * ((1 + (boxFreq a b j) ^ 2) ^ k)⁻¹ * (1 + (boxFreq a b j) ^ 2)⁻¹ := by
            rw [hpow_split]; field_simp [show (1 + (boxFreq a b j) ^ 2) ≠ 0 by positivity]
        _ ≤ (2 * C_dec * Cg * C_d) * ((1 + (boxFreq a b j) ^ 2) ^ k)⁻¹ * 1 := by
            gcongr; exact inv_le_one_of_one_le₀ hge1
        _ = bound j := by dsimp [bound]; ring
  exact tendsto_nhds_unique hlim_ep (hsum_lim.congr' (hI_eq.mono fun _ h => h.symm))

end SlabTransmission.BoxPairing
end