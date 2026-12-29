-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SlabTransmission.Defs.Core
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.LinearAlgebra.Dimension.Finrank

@[expose] public section

open MeasureTheory Set Filter Topology Real Classical
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace SlabTransmission.SingularValuesBasic

variable {H₁ H₂ H₃ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
  [NormedAddCommGroup H₃] [InnerProductSpace ℝ H₃]

private def approxSet (T : H₁ →L[ℝ] H₂) (n : ℕ) : Set ℝ :=
  {r : ℝ | ∃ F : H₁ →L[ℝ] H₂,
    FiniteDimensional ℝ (LinearMap.range F.toLinearMap) ∧
    Module.finrank ℝ (LinearMap.range F.toLinearMap) ≤ n ∧
    ‖T - F‖ ≤ r}

private lemma approxSet_nonempty (T : H₁ →L[ℝ] H₂) (n : ℕ) : (approxSet T n).Nonempty := by
  refine ⟨‖T‖, 0, ?_, ?_, by simp⟩
  · have hbot : LinearMap.range (0 : H₁ →L[ℝ] H₂).toLinearMap = ⊥ := by
      ext x; simp
    rw [hbot]; infer_instance
  · have hbot : LinearMap.range (0 : H₁ →L[ℝ] H₂).toLinearMap = ⊥ := by
      ext x; simp
    rw [hbot]; simp

private lemma approxSet_bddBelow (T : H₁ →L[ℝ] H₂) (n : ℕ) : BddBelow (approxSet T n) :=
  ⟨0, fun _ ⟨_, _, _, hle⟩ => (norm_nonneg _).trans hle⟩

theorem singularValue_nonneg (T : H₁ →L[ℝ] H₂) (n : ℕ) :
    0 ≤ singularValue T n :=
  Real.sInf_nonneg fun _ ⟨_, _, _, hle⟩ => (norm_nonneg _).trans hle

theorem singularValue_le_opNorm_sub {T F : H₁ →L[ℝ] H₂} {n : ℕ}
    (hfin : FiniteDimensional ℝ (LinearMap.range F.toLinearMap))
    (hrank : Module.finrank ℝ (LinearMap.range F.toLinearMap) ≤ n) :
    singularValue T n ≤ ‖T - F‖ :=
  csInf_le (approxSet_bddBelow T n) ⟨F, hfin, hrank, le_rfl⟩

theorem singularValue_antitone (T : H₁ →L[ℝ] H₂) :
    Antitone (singularValue T) := fun m n hmn =>
  csInf_le_csInf (approxSet_bddBelow T n) (approxSet_nonempty T m)
    fun _ ⟨F, hfin, hrank, hle⟩ => ⟨F, hfin, hrank.trans hmn, hle⟩

theorem singularValue_zero_eq_opNorm (T : H₁ →L[ℝ] H₂) :
    singularValue T 0 = ‖T‖ := by
  apply le_antisymm
  · exact csInf_le (approxSet_bddBelow T 0) (by
      refine ⟨0, ?_, ?_, by simp⟩
      · have hbot : LinearMap.range (0 : H₁ →L[ℝ] H₂).toLinearMap = ⊥ := by ext x; simp
        rw [hbot]; infer_instance
      · have hbot : LinearMap.range (0 : H₁ →L[ℝ] H₂).toLinearMap = ⊥ := by ext x; simp
        rw [hbot]; simp)
  · refine le_csInf (approxSet_nonempty T 0) fun r ⟨F, hfin, hrank, hle⟩ => ?_
    have hbot : LinearMap.range F.toLinearMap = ⊥ :=
      Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hrank)
    have hF0 : F = 0 := by
      ext x
      have hx : F x ∈ (⊥ : Submodule ℝ H₂) := hbot ▸ LinearMap.mem_range_self F.toLinearMap x
      simpa using hx
    simpa [hF0] using hle

theorem singularValue_le_opNorm (T : H₁ →L[ℝ] H₂) (n : ℕ) :
    singularValue T n ≤ ‖T‖ := by
  calc singularValue T n ≤ singularValue T 0 := singularValue_antitone T (Nat.zero_le n)
    _ = ‖T‖ := singularValue_zero_eq_opNorm T

theorem singularValue_smul (c : ℝ) (T : H₁ →L[ℝ] H₂) (n : ℕ) :
    singularValue (c • T) n = |c| * singularValue T n := by
  by_cases hc : c = 0
  · subst hc
    simp only [zero_smul, abs_zero, zero_mul]
    exact le_antisymm (by simpa using singularValue_le_opNorm (0 : H₁ →L[ℝ] H₂) n)
      (singularValue_nonneg _ n)
  · have hpos : 0 < |c| := abs_pos.mpr hc
    apply le_antisymm
    · rw [← div_le_iff₀' hpos]
      refine le_csInf (approxSet_nonempty T n) fun r ⟨F, hfin, hrank, hle⟩ => ?_
      rw [div_le_iff₀' hpos]
      have hsub : LinearMap.range (c • F).toLinearMap ≤ LinearMap.range F.toLinearMap := by
        rintro y ⟨x, rfl⟩
        exact ⟨c • x, by simp⟩
      have hfin' : FiniteDimensional ℝ (LinearMap.range (c • F).toLinearMap) :=
        Submodule.finiteDimensional_of_le hsub
      have hrank' : Module.finrank ℝ (LinearMap.range (c • F).toLinearMap) ≤ n :=
        (Submodule.finrank_mono hsub).trans hrank
      calc singularValue (c • T) n ≤ ‖c • T - c • F‖ := singularValue_le_opNorm_sub hfin' hrank'
        _ = |c| * ‖T - F‖ := by rw [← smul_sub, norm_smul, Real.norm_eq_abs]
        _ ≤ |c| * r := mul_le_mul_of_nonneg_left hle hpos.le
    · refine le_csInf (approxSet_nonempty (c • T) n) fun r ⟨F, hfin, hrank, hle⟩ => ?_
      let G : H₁ →L[ℝ] H₂ := c⁻¹ • F
      have hsub : LinearMap.range G.toLinearMap ≤ LinearMap.range F.toLinearMap := by
        rintro y ⟨x, rfl⟩
        exact ⟨c⁻¹ • x, by simp [G]⟩
      have hfin' : FiniteDimensional ℝ (LinearMap.range G.toLinearMap) :=
        Submodule.finiteDimensional_of_le hsub
      have hrank' : Module.finrank ℝ (LinearMap.range G.toLinearMap) ≤ n :=
        (Submodule.finrank_mono hsub).trans hrank
      have h1 : singularValue T n ≤ ‖T - G‖ := singularValue_le_opNorm_sub hfin' hrank'
      have h2 : |c| * ‖T - G‖ = ‖c • T - F‖ := by
        rw [← Real.norm_eq_abs, ← norm_smul, smul_sub, smul_smul, mul_inv_cancel₀ hc, one_smul]
      calc |c| * singularValue T n ≤ |c| * ‖T - G‖ := mul_le_mul_of_nonneg_left h1 hpos.le
        _ = ‖c • T - F‖ := h2
        _ ≤ r := hle

theorem singularValue_ideal_le (P : H₂ →L[ℝ] H₃) (T : H₁ →L[ℝ] H₂) (n : ℕ) :
    singularValue (P.comp T) n ≤ ‖P‖ * singularValue T n := by
  by_cases hP : ‖P‖ = 0
  · have hP0 : P = 0 := norm_eq_zero.mp hP
    subst hP0
    simp only [ContinuousLinearMap.zero_comp, norm_zero, zero_mul]
    simpa using singularValue_le_opNorm (0 : H₁ →L[ℝ] H₃) n
  · have hpos : 0 < ‖P‖ := lt_of_le_of_ne (norm_nonneg P) (Ne.symm hP)
    rw [← div_le_iff₀' hpos]
    refine le_csInf (approxSet_nonempty T n) fun r ⟨F, hfin, hrank, hle⟩ => ?_
    rw [div_le_iff₀' hpos]
    have hmap : LinearMap.range (P.comp F).toLinearMap =
        Submodule.map P.toLinearMap (LinearMap.range F.toLinearMap) := by
      ext y; simp [LinearMap.mem_range, Submodule.mem_map]
    have hfin' : FiniteDimensional ℝ (LinearMap.range (P.comp F).toLinearMap) := by
      rw [hmap]; exact inferInstance
    have hrank' : Module.finrank ℝ (LinearMap.range (P.comp F).toLinearMap) ≤ n := by
      rw [hmap]
      exact (Submodule.finrank_map_le P.toLinearMap (LinearMap.range F.toLinearMap)).trans hrank
    calc singularValue (P.comp T) n ≤ ‖P.comp T - P.comp F‖ :=
          singularValue_le_opNorm_sub hfin' hrank'
      _ = ‖P.comp (T - F)‖ := by rw [ContinuousLinearMap.comp_sub]
      _ ≤ ‖P‖ * ‖T - F‖ := ContinuousLinearMap.opNorm_comp_le P (T - F)
      _ ≤ ‖P‖ * r := mul_le_mul_of_nonneg_left hle hpos.le

theorem singularValue_comp_right_le (T : H₂ →L[ℝ] H₃) (Q : H₁ →L[ℝ] H₂) (n : ℕ) :
    singularValue (T.comp Q) n ≤ singularValue T n * ‖Q‖ := by
  by_cases hQ : ‖Q‖ = 0
  · have hQ0 : Q = 0 := norm_eq_zero.mp hQ
    subst hQ0
    simp only [ContinuousLinearMap.comp_zero, norm_zero, mul_zero]
    simpa using singularValue_le_opNorm (0 : H₁ →L[ℝ] H₃) n
  · have hpos : 0 < ‖Q‖ := lt_of_le_of_ne (norm_nonneg Q) (Ne.symm hQ)
    rw [← div_le_iff₀ hpos]
    refine le_csInf (approxSet_nonempty T n) fun r ⟨F, hfin, hrank, hle⟩ => ?_
    rw [div_le_iff₀ hpos]
    have hsub : LinearMap.range (F.comp Q).toLinearMap ≤ LinearMap.range F.toLinearMap := by
      rintro y ⟨x, rfl⟩; exact ⟨Q x, rfl⟩
    have hfin' : FiniteDimensional ℝ (LinearMap.range (F.comp Q).toLinearMap) :=
      Submodule.finiteDimensional_of_le hsub
    have hrank' : Module.finrank ℝ (LinearMap.range (F.comp Q).toLinearMap) ≤ n :=
      (Submodule.finrank_mono hsub).trans hrank
    calc singularValue (T.comp Q) n ≤ ‖T.comp Q - F.comp Q‖ :=
          singularValue_le_opNorm_sub hfin' hrank'
      _ = ‖(T - F).comp Q‖ := by rw [ContinuousLinearMap.sub_comp]
      _ ≤ ‖T - F‖ * ‖Q‖ := ContinuousLinearMap.opNorm_comp_le (T - F) Q
      _ ≤ r * ‖Q‖ := mul_le_mul_of_nonneg_right hle hpos.le

/-- Weyl multiplicative inequality `s_{r + s}(A ∘ B) ≤ s_r(A) * s_s(B)`. -/
theorem singularValue_comp_le_mul (A : H₂ →L[ℝ] H₃) (B : H₁ →L[ℝ] H₂) (r s : ℕ) :
    singularValue (A.comp B) (r + s) ≤ singularValue A r * singularValue B s := by
  -- Show for every a ∈ approxSet A r and b ∈ approxSet B s, s_{r+s}(AB) ≤ a * b
  have hpair : ∀ a ∈ approxSet A r, ∀ b ∈ approxSet B s,
      singularValue (A.comp B) (r + s) ≤ a * b := by
    rintro a ⟨FA, hfinA, hrankA, hleA⟩ b ⟨FB, hfinB, hrankB, hleB⟩
    let F : H₁ →L[ℝ] H₃ := A.comp FB + FA.comp (B - FB)
    have hsub : LinearMap.range F.toLinearMap ≤
        Submodule.map A.toLinearMap (LinearMap.range FB.toLinearMap) ⊔
          LinearMap.range FA.toLinearMap := by
      rintro y ⟨x, rfl⟩
      exact Submodule.add_mem_sup
        (Submodule.mem_map_of_mem (LinearMap.mem_range_self FB.toLinearMap x))
        (LinearMap.mem_range_self FA.toLinearMap ((B - FB) x))
    have hfin1 : FiniteDimensional ℝ ↥(Submodule.map A.toLinearMap (LinearMap.range FB.toLinearMap)) :=
      inferInstance
    have hfin_sup : FiniteDimensional ℝ
        ↥(Submodule.map A.toLinearMap (LinearMap.range FB.toLinearMap) ⊔
          LinearMap.range FA.toLinearMap) := inferInstance
    have hfinF : FiniteDimensional ℝ (LinearMap.range F.toLinearMap) :=
      Submodule.finiteDimensional_of_le hsub
    have hsup_le : Module.finrank ℝ ↥(Submodule.map A.toLinearMap (LinearMap.range FB.toLinearMap) ⊔
        LinearMap.range FA.toLinearMap) ≤
        Module.finrank ℝ ↥(Submodule.map A.toLinearMap (LinearMap.range FB.toLinearMap)) +
        Module.finrank ℝ (LinearMap.range FA.toLinearMap) := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq
        (Submodule.map A.toLinearMap (LinearMap.range FB.toLinearMap))
        (LinearMap.range FA.toLinearMap)
      omega
    have hrankF : Module.finrank ℝ (LinearMap.range F.toLinearMap) ≤ r + s := by
      calc Module.finrank ℝ (LinearMap.range F.toLinearMap)
          ≤ Module.finrank ℝ ↥(Submodule.map A.toLinearMap (LinearMap.range FB.toLinearMap) ⊔
              LinearMap.range FA.toLinearMap) := Submodule.finrank_mono hsub
        _ ≤ Module.finrank ℝ ↥(Submodule.map A.toLinearMap (LinearMap.range FB.toLinearMap)) +
              Module.finrank ℝ (LinearMap.range FA.toLinearMap) := hsup_le
        _ ≤ Module.finrank ℝ (LinearMap.range FB.toLinearMap) +
              Module.finrank ℝ (LinearMap.range FA.toLinearMap) :=
            Nat.add_le_add_right (Submodule.finrank_map_le _ _) _
        _ ≤ s + r := Nat.add_le_add hrankB hrankA
        _ = r + s := Nat.add_comm s r
    have hdiff : A.comp B - F = (A - FA).comp (B - FB) := by
      ext x; simp [F, sub_eq_add_neg]; abel
    calc singularValue (A.comp B) (r + s) ≤ ‖A.comp B - F‖ :=
          singularValue_le_opNorm_sub hfinF hrankF
      _ = ‖(A - FA).comp (B - FB)‖ := by rw [hdiff]
      _ ≤ ‖A - FA‖ * ‖B - FB‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ a * b := mul_le_mul hleA hleB (norm_nonneg _) ((norm_nonneg _).trans hleA)
  -- Take infimum over b, then over a
  have hstep1 : ∀ a ∈ approxSet A r, singularValue (A.comp B) (r + s) ≤ a * singularValue B s := by
    intro a ha
    have ha_nn : 0 ≤ a := by rcases ha with ⟨_, _, _, hle⟩; exact (norm_nonneg _).trans hle
    by_cases ha0 : a = 0
    · subst ha0
      obtain ⟨b, hb⟩ := approxSet_nonempty B s
      have h0 := hpair 0 ha b hb
      simpa using h0
    · have ha_pos : 0 < a := lt_of_le_of_ne ha_nn (Ne.symm ha0)
      rw [← div_le_iff₀' ha_pos]
      exact le_csInf (approxSet_nonempty B s) fun b hb =>
        (div_le_iff₀' ha_pos).mpr (hpair a ha b hb)
  by_cases hB0 : singularValue B s = 0
  · rw [hB0, mul_zero]
    obtain ⟨a, ha⟩ := approxSet_nonempty A r
    simpa [hB0] using hstep1 a ha
  · have hB_pos : 0 < singularValue B s :=
      lt_of_le_of_ne (singularValue_nonneg B s) (Ne.symm hB0)
    rw [← div_le_iff₀ hB_pos]
    exact le_csInf (approxSet_nonempty A r) fun a ha =>
      (div_le_iff₀ hB_pos).mpr (hstep1 a ha)

/-- Ky Fan additive inequality `s_{r + s}(A + B) ≤ s_r(A) + s_s(B)`. -/
theorem singularValue_add_le_add (A B : H₁ →L[ℝ] H₂) (r s : ℕ) :
    singularValue (A + B) (r + s) ≤ singularValue A r + singularValue B s := by
  have hpair : ∀ a ∈ approxSet A r, ∀ b ∈ approxSet B s,
      singularValue (A + B) (r + s) ≤ a + b := by
    rintro a ⟨FA, hfinA, hrankA, hleA⟩ b ⟨FB, hfinB, hrankB, hleB⟩
    let F : H₁ →L[ℝ] H₂ := FA + FB
    have hsub : LinearMap.range F.toLinearMap ≤
        LinearMap.range FA.toLinearMap ⊔ LinearMap.range FB.toLinearMap := by
      rintro y ⟨x, rfl⟩
      exact Submodule.add_mem_sup
        (LinearMap.mem_range_self FA.toLinearMap x)
        (LinearMap.mem_range_self FB.toLinearMap x)
    have hfinF : FiniteDimensional ℝ (LinearMap.range F.toLinearMap) :=
      Submodule.finiteDimensional_of_le hsub
    have hsup_le : Module.finrank ℝ ↥(LinearMap.range FA.toLinearMap ⊔ LinearMap.range FB.toLinearMap) ≤
        Module.finrank ℝ (LinearMap.range FA.toLinearMap) +
        Module.finrank ℝ (LinearMap.range FB.toLinearMap) := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq
        (LinearMap.range FA.toLinearMap) (LinearMap.range FB.toLinearMap)
      omega
    have hrankF : Module.finrank ℝ (LinearMap.range F.toLinearMap) ≤ r + s := by
      calc Module.finrank ℝ (LinearMap.range F.toLinearMap)
          ≤ Module.finrank ℝ ↥(LinearMap.range FA.toLinearMap ⊔ LinearMap.range FB.toLinearMap) :=
            Submodule.finrank_mono hsub
        _ ≤ Module.finrank ℝ (LinearMap.range FA.toLinearMap) +
              Module.finrank ℝ (LinearMap.range FB.toLinearMap) := hsup_le
        _ ≤ r + s := Nat.add_le_add hrankA hrankB
    have hdiff : A + B - F = (A - FA) + (B - FB) := by ext x; simp [F]; abel
    calc singularValue (A + B) (r + s) ≤ ‖A + B - F‖ := singularValue_le_opNorm_sub hfinF hrankF
      _ = ‖(A - FA) + (B - FB)‖ := by rw [hdiff]
      _ ≤ ‖A - FA‖ + ‖B - FB‖ := norm_add_le _ _
      _ ≤ a + b := add_le_add hleA hleB
  have hstep1 : ∀ a ∈ approxSet A r, singularValue (A + B) (r + s) - a ≤ singularValue B s :=
    fun a ha => le_csInf (approxSet_nonempty B s) fun b hb => sub_le_iff_le_add'.mpr (hpair a ha b hb)
  have hstep2 : singularValue (A + B) (r + s) - singularValue B s ≤ singularValue A r :=
    le_csInf (approxSet_nonempty A r) fun a ha => by linarith [hstep1 a ha]
  linarith

/-- Lipschitz stability `|s_n(A) - s_n(B)| ≤ ‖A - B‖`. -/
theorem abs_singularValue_sub_le (A B : H₁ →L[ℝ] H₂) (n : ℕ) :
    |singularValue A n - singularValue B n| ≤ ‖A - B‖ := by
  have h1 : singularValue A n ≤ singularValue B n + ‖A - B‖ := by
    have h := singularValue_add_le_add B (A - B) n 0
    simpa [singularValue_zero_eq_opNorm] using h
  have h2 : singularValue B n ≤ singularValue A n + ‖A - B‖ := by
    have h := singularValue_add_le_add A (B - A) n 0
    rw [add_sub_cancel, add_zero, singularValue_zero_eq_opNorm, norm_sub_rev] at h
    exact h
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

private lemma toEuclideanLin_apply_ofLp {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    ((Matrix.toEuclideanLin A) x).ofLp i = ∑ j : Fin n, A i j * x.ofLp j := by
  simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]

/-- For entrywise nonnegative matrices `0 ≤ A ≤ B`, the Euclidean operator norm satisfies
`‖A‖ ≤ ‖B‖`. -/
theorem opNorm_le_of_nonneg_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (hAB : ∀ i j, A i j ≤ B i j) :
    ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖ ≤
      ‖(Matrix.toEuclideanLin B).toContinuousLinearMap‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  let ax : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j => |x j|
  have hax_norm : ‖ax‖ = ‖x‖ := by
    simp only [EuclideanSpace.norm_eq, ax, Real.norm_eq_abs, abs_abs]
  have hcoord : ∀ i : Fin m,
      ‖((Matrix.toEuclideanLin A) x) i‖ ^ 2 ≤ ‖((Matrix.toEuclideanLin B) ax) i‖ ^ 2 := by
    intro i
    simp only [Real.norm_eq_abs]
    have hle1 : |((Matrix.toEuclideanLin A) x).ofLp i| ≤ ((Matrix.toEuclideanLin B) ax).ofLp i := by
      rw [toEuclideanLin_apply_ofLp, toEuclideanLin_apply_ofLp]
      calc |∑ j : Fin n, A i j * x.ofLp j|
          ≤ ∑ j : Fin n, |A i j * x.ofLp j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin n, A i j * |x.ofLp j| :=
            Finset.sum_congr rfl fun j _ => by rw [abs_mul, abs_of_nonneg (hA i j)]
        _ ≤ ∑ j : Fin n, B i j * |x.ofLp j| :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hAB i j) (abs_nonneg _)
    have hnn : 0 ≤ ((Matrix.toEuclideanLin B) ax).ofLp i := (abs_nonneg _).trans hle1
    rw [abs_of_nonneg hnn]
    nlinarith [abs_nonneg (((Matrix.toEuclideanLin A) x).ofLp i)]
  have hnorm_le : ‖(Matrix.toEuclideanLin A).toContinuousLinearMap x‖ ≤
      ‖(Matrix.toEuclideanLin B).toContinuousLinearMap ax‖ := by
    change ‖(Matrix.toEuclideanLin A) x‖ ≤ ‖(Matrix.toEuclideanLin B) ax‖
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => hcoord i)
  calc ‖(Matrix.toEuclideanLin A).toContinuousLinearMap x‖
      ≤ ‖(Matrix.toEuclideanLin B).toContinuousLinearMap ax‖ := hnorm_le
    _ ≤ ‖(Matrix.toEuclideanLin B).toContinuousLinearMap‖ * ‖ax‖ :=
        ContinuousLinearMap.le_opNorm _ ax
    _ = ‖(Matrix.toEuclideanLin B).toContinuousLinearMap‖ * ‖x‖ := by rw [hax_norm]

/-- Entrywise log-convexity of nonnegative matrices passes to the Euclidean operator norm:
if `0 ≤ M_θ(i, j) ≤ M_0(i, j)^{1-θ} M_1(i, j)^θ`, then `‖M_θ‖ ≤ ‖M_0‖^{1-θ} ‖M_1‖^θ`. -/
theorem opNorm_logConvex_of_entrywise {m n : ℕ} {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (M₀ M₁ Mθ : Matrix (Fin m) (Fin n) ℝ)
    (h0 : ∀ i j, 0 ≤ M₀ i j) (h1 : ∀ i j, 0 ≤ M₁ i j) (hθ : ∀ i j, 0 ≤ Mθ i j)
    (hle : ∀ i j, Mθ i j ≤ (M₀ i j) ^ (1 - θ) * (M₁ i j) ^ θ) :
    ‖(Matrix.toEuclideanLin Mθ).toContinuousLinearMap‖ ≤
      ‖(Matrix.toEuclideanLin M₀).toContinuousLinearMap‖ ^ (1 - θ) *
      ‖(Matrix.toEuclideanLin M₁).toContinuousLinearMap‖ ^ θ := by
  set α := 1 - θ
  have hα : 0 < α := by linarith
  have hpq : (1 / α).HolderConjugate (1 / θ) := by
    rw [Real.holderConjugate_iff]
    refine ⟨(one_lt_div hα).mpr (by linarith), ?_⟩
    simp only [one_div, inv_inv, α]; ring
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  by_cases hMx : ‖(Matrix.toEuclideanLin Mθ).toContinuousLinearMap x‖ = 0
  · rw [hMx]; positivity
  · let y_raw := (Matrix.toEuclideanLin Mθ).toContinuousLinearMap x
    have hy_pos : 0 < ‖y_raw‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hMx)
    let y : EuclideanSpace ℝ (Fin m) := (‖y_raw‖⁻¹) • y_raw
    have hy_norm : ‖y‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hy_pos), inv_mul_cancel₀ hy_pos.ne']
    have hinner_eq : ⟪y, y_raw⟫ = ‖y_raw‖ := by
      simp only [y, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
      field_simp [hy_pos.ne']
    let ax : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j => |x j|
    let ay : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun i => |y i|
    have hax_norm : ‖ax‖ = ‖x‖ := by
      simp only [EuclideanSpace.norm_eq, ax, WithLp.ofLp_toLp, Real.norm_eq_abs, abs_abs]
    have hay_norm : ‖ay‖ = 1 := by
      have : ‖ay‖ = ‖y‖ := by
        simp only [EuclideanSpace.norm_eq, ay, WithLp.ofLp_toLp, Real.norm_eq_abs, abs_abs]
      rw [this, hy_norm]
    -- Expand ⟪y, Mθ x⟫ ≤ ∑_{i, j} |y_i| Mθ_{ij} |x_j| and apply Hölder on Fin m × Fin n
    have hsum_le : ‖y_raw‖ ≤ ∑ p : Fin m × Fin n, |y.ofLp p.1| * Mθ p.1 p.2 * |x.ofLp p.2| := by
      rw [← hinner_eq]
      calc ⟪y, y_raw⟫ ≤ |⟪y, y_raw⟫| := le_abs_self _
        _ = |∑ i : Fin m, y.ofLp i * ∑ j : Fin n, Mθ i j * x.ofLp j| := by
            congr 1
            rw [PiLp.inner_apply]
            refine Finset.sum_congr rfl fun i _ => ?_
            change y_raw.ofLp i * y.ofLp i = _
            rw [mul_comm]
            congr 1
        _ ≤ ∑ i : Fin m, |y.ofLp i * ∑ j : Fin n, Mθ i j * x.ofLp j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin m, ∑ j : Fin n, |y.ofLp i| * Mθ i j * |x.ofLp j| := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [abs_mul]
            calc |y.ofLp i| * |∑ j : Fin n, Mθ i j * x.ofLp j|
                ≤ |y.ofLp i| * ∑ j : Fin n, |Mθ i j * x.ofLp j| :=
                  mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
              _ = ∑ j : Fin n, |y.ofLp i| * (Mθ i j * |x.ofLp j|) := by
                  rw [Finset.mul_sum]
                  exact Finset.sum_congr rfl fun j _ => by rw [abs_mul, abs_of_nonneg (hθ i j)]
              _ = ∑ j : Fin n, |y.ofLp i| * Mθ i j * |x.ofLp j| :=
                  Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ p : Fin m × Fin n, |y.ofLp p.1| * Mθ p.1 p.2 * |x.ofLp p.2| :=
            (Fintype.sum_prod_type (fun p : Fin m × Fin n => |y.ofLp p.1| * Mθ p.1 p.2 * |x.ofLp p.2|)).symm
    let f0 : Fin m × Fin n → ℝ := fun p => (|y.ofLp p.1| * M₀ p.1 p.2 * |x.ofLp p.2|) ^ α
    let f1 : Fin m × Fin n → ℝ := fun p => (|y.ofLp p.1| * M₁ p.1 p.2 * |x.ofLp p.2|) ^ θ
    have hpt : ∀ p : Fin m × Fin n, |y.ofLp p.1| * Mθ p.1 p.2 * |x.ofLp p.2| ≤ f0 p * f1 p := by
      intro p
      have hxy : 0 ≤ |y.ofLp p.1| * |x.ofLp p.2| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
      have hsplit : (|y.ofLp p.1| * |x.ofLp p.2|) ^ α * (|y.ofLp p.1| * |x.ofLp p.2|) ^ θ =
          |y.ofLp p.1| * |x.ofLp p.2| := by
        rw [← Real.rpow_add' hxy (by linarith)]
        have : α + θ = 1 := by simp [α]
        rw [this, Real.rpow_one]
      have hf0 : f0 p = (|y.ofLp p.1| * |x.ofLp p.2|) ^ α * (M₀ p.1 p.2) ^ α := by
        dsimp only [f0]
        rw [show |y.ofLp p.1| * M₀ p.1 p.2 * |x.ofLp p.2| = (|y.ofLp p.1| * |x.ofLp p.2|) * M₀ p.1 p.2 by ring,
          Real.mul_rpow hxy (h0 p.1 p.2)]
      have hf1 : f1 p = (|y.ofLp p.1| * |x.ofLp p.2|) ^ θ * (M₁ p.1 p.2) ^ θ := by
        dsimp only [f1]
        rw [show |y.ofLp p.1| * M₁ p.1 p.2 * |x.ofLp p.2| = (|y.ofLp p.1| * |x.ofLp p.2|) * M₁ p.1 p.2 by ring,
          Real.mul_rpow hxy (h1 p.1 p.2)]
      rw [hf0, hf1]
      calc |y.ofLp p.1| * Mθ p.1 p.2 * |x.ofLp p.2|
          = (|y.ofLp p.1| * |x.ofLp p.2|) * Mθ p.1 p.2 := by ring
        _ ≤ (|y.ofLp p.1| * |x.ofLp p.2|) * ((M₀ p.1 p.2) ^ α * (M₁ p.1 p.2) ^ θ) :=
            mul_le_mul_of_nonneg_left (hle p.1 p.2) hxy
        _ = ((|y.ofLp p.1| * |x.ofLp p.2|) ^ α * (|y.ofLp p.1| * |x.ofLp p.2|) ^ θ) *
              ((M₀ p.1 p.2) ^ α * (M₁ p.1 p.2) ^ θ) := by rw [hsplit]
        _ = ((|y.ofLp p.1| * |x.ofLp p.2|) ^ α * (M₀ p.1 p.2) ^ α) *
              ((|y.ofLp p.1| * |x.ofLp p.2|) ^ θ * (M₁ p.1 p.2) ^ θ) := by ring
    have hholder := Real.inner_le_Lp_mul_Lq Finset.univ f0 f1 hpq
    have hS0 : (∑ p : Fin m × Fin n, |f0 p| ^ (1 / α)) ^ (1 / (1 / α)) ≤
        (‖(Matrix.toEuclideanLin M₀).toContinuousLinearMap‖ * ‖x‖) ^ α := by
      have hrew : ∑ p : Fin m × Fin n, |f0 p| ^ (1 / α) =
          ∑ p : Fin m × Fin n, |y.ofLp p.1| * M₀ p.1 p.2 * |x.ofLp p.2| := by
        refine Finset.sum_congr rfl fun p _ => ?_
        have hnn : 0 ≤ |y.ofLp p.1| * M₀ p.1 p.2 * |x.ofLp p.2| :=
          mul_nonneg (mul_nonneg (abs_nonneg _) (h0 p.1 p.2)) (abs_nonneg _)
        rw [abs_of_nonneg (Real.rpow_nonneg hnn α), ← Real.rpow_mul hnn,
          mul_one_div_cancel hα.ne', Real.rpow_one]
      rw [hrew, one_div_one_div]
      have hpair0 : ∑ p : Fin m × Fin n, |y.ofLp p.1| * M₀ p.1 p.2 * |x.ofLp p.2| =
          ⟪ay, (Matrix.toEuclideanLin M₀).toContinuousLinearMap ax⟫ := by
        rw [Fintype.sum_prod_type, PiLp.inner_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        change ∑ j : Fin n, |y.ofLp i| * M₀ i j * |x.ofLp j| =
          ((Matrix.toEuclideanLin M₀) ax).ofLp i * ay.ofLp i
        rw [toEuclideanLin_apply_ofLp, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        change |y.ofLp i| * M₀ i j * |x.ofLp j| = M₀ i j * |x.ofLp j| * |y.ofLp i|
        ring
      have hle0 : ⟪ay, (Matrix.toEuclideanLin M₀).toContinuousLinearMap ax⟫ ≤
          ‖(Matrix.toEuclideanLin M₀).toContinuousLinearMap‖ * ‖x‖ := by
        calc ⟪ay, (Matrix.toEuclideanLin M₀).toContinuousLinearMap ax⟫
            ≤ ‖ay‖ * ‖(Matrix.toEuclideanLin M₀).toContinuousLinearMap ax‖ := real_inner_le_norm _ _
          _ ≤ 1 * (‖(Matrix.toEuclideanLin M₀).toContinuousLinearMap‖ * ‖ax‖) := by
              rw [hay_norm]; exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) zero_le_one
          _ = ‖(Matrix.toEuclideanLin M₀).toContinuousLinearMap‖ * ‖x‖ := by rw [one_mul, hax_norm]
      exact Real.rpow_le_rpow
        (Finset.sum_nonneg fun p _ => mul_nonneg (mul_nonneg (abs_nonneg _) (h0 p.1 p.2)) (abs_nonneg _))
        (hpair0.le.trans hle0) hα.le
    have hS1 : (∑ p : Fin m × Fin n, |f1 p| ^ (1 / θ)) ^ (1 / (1 / θ)) ≤
        (‖(Matrix.toEuclideanLin M₁).toContinuousLinearMap‖ * ‖x‖) ^ θ := by
      have hrew : ∑ p : Fin m × Fin n, |f1 p| ^ (1 / θ) =
          ∑ p : Fin m × Fin n, |y.ofLp p.1| * M₁ p.1 p.2 * |x.ofLp p.2| := by
        refine Finset.sum_congr rfl fun p _ => ?_
        have hnn : 0 ≤ |y.ofLp p.1| * M₁ p.1 p.2 * |x.ofLp p.2| :=
          mul_nonneg (mul_nonneg (abs_nonneg _) (h1 p.1 p.2)) (abs_nonneg _)
        rw [abs_of_nonneg (Real.rpow_nonneg hnn θ), ← Real.rpow_mul hnn,
          mul_one_div_cancel hθ0.ne', Real.rpow_one]
      rw [hrew, one_div_one_div]
      have hpair1 : ∑ p : Fin m × Fin n, |y.ofLp p.1| * M₁ p.1 p.2 * |x.ofLp p.2| =
          ⟪ay, (Matrix.toEuclideanLin M₁).toContinuousLinearMap ax⟫ := by
        rw [Fintype.sum_prod_type, PiLp.inner_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        change ∑ j : Fin n, |y.ofLp i| * M₁ i j * |x.ofLp j| =
          ((Matrix.toEuclideanLin M₁) ax).ofLp i * ay.ofLp i
        rw [toEuclideanLin_apply_ofLp, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        change |y.ofLp i| * M₁ i j * |x.ofLp j| = M₁ i j * |x.ofLp j| * |y.ofLp i|
        ring
      have hle1 : ⟪ay, (Matrix.toEuclideanLin M₁).toContinuousLinearMap ax⟫ ≤
          ‖(Matrix.toEuclideanLin M₁).toContinuousLinearMap‖ * ‖x‖ := by
        calc ⟪ay, (Matrix.toEuclideanLin M₁).toContinuousLinearMap ax⟫
            ≤ ‖ay‖ * ‖(Matrix.toEuclideanLin M₁).toContinuousLinearMap ax‖ := real_inner_le_norm _ _
          _ ≤ 1 * (‖(Matrix.toEuclideanLin M₁).toContinuousLinearMap‖ * ‖ax‖) := by
              rw [hay_norm]; exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) zero_le_one
          _ = ‖(Matrix.toEuclideanLin M₁).toContinuousLinearMap‖ * ‖x‖ := by rw [one_mul, hax_norm]
      exact Real.rpow_le_rpow
        (Finset.sum_nonneg fun p _ => mul_nonneg (mul_nonneg (abs_nonneg _) (h1 p.1 p.2)) (abs_nonneg _))
        (hpair1.le.trans hle1) hθ0.le
    calc ‖y_raw‖
        ≤ ∑ p : Fin m × Fin n, |y p.1| * Mθ p.1 p.2 * |x p.2| := hsum_le
      _ ≤ ∑ p : Fin m × Fin n, f0 p * f1 p := Finset.sum_le_sum fun p _ => hpt p
      _ ≤ (∑ p : Fin m × Fin n, |f0 p| ^ (1 / α)) ^ (1 / (1 / α)) *
            (∑ p : Fin m × Fin n, |f1 p| ^ (1 / θ)) ^ (1 / (1 / θ)) := hholder
      _ ≤ (‖(Matrix.toEuclideanLin M₀).toContinuousLinearMap‖ * ‖x‖) ^ α *
            (‖(Matrix.toEuclideanLin M₁).toContinuousLinearMap‖ * ‖x‖) ^ θ :=
          mul_le_mul hS0 hS1 (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) _)
            (Real.rpow_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) _)
      _ = ‖(Matrix.toEuclideanLin M₀).toContinuousLinearMap‖ ^ α *
            ‖(Matrix.toEuclideanLin M₁).toContinuousLinearMap‖ ^ θ * ‖x‖ := by
          rw [Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
            Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
          have hx_split : ‖x‖ ^ α * ‖x‖ ^ θ = ‖x‖ := by
            rw [← Real.rpow_add' (norm_nonneg x) (by linarith)]
            have : α + θ = 1 := by simp [α]
            rw [this, Real.rpow_one]
          calc _ = ‖(Matrix.toEuclideanLin M₀).toContinuousLinearMap‖ ^ α *
                    ‖(Matrix.toEuclideanLin M₁).toContinuousLinearMap‖ ^ θ * (‖x‖ ^ α * ‖x‖ ^ θ) := by ring
            _ = _ := by rw [hx_split]

end SlabTransmission.SingularValuesBasic
end
