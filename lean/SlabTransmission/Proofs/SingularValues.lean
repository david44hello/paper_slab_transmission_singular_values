-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SlabTransmission.Defs.Core
public import Mathlib.Analysis.InnerProductSpace.ExteriorPower
public import Mathlib.Analysis.InnerProductSpace.Rayleigh
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Normed.Lp.Matrix

@[expose] public section

open MeasureTheory Set Filter Topology Real
open scoped ENNReal RealInnerProductSpace Matrix

noncomputable section

namespace SlabTransmission.SingularValues

variable {H₁ H₂ H₃ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
  [NormedAddCommGroup H₃] [InnerProductSpace ℝ H₃]

private def approxSet (T : H₁ →L[ℝ] H₂) (n : ℕ) : Set ℝ :=
  {r : ℝ | ∃ F : H₁ →L[ℝ] H₂,
    FiniteDimensional ℝ (LinearMap.range F.toLinearMap) ∧
    Module.finrank ℝ (LinearMap.range F.toLinearMap) ≤ n ∧
    ‖T - F‖ ≤ r}

private lemma approxSet_bddBelow (T : H₁ →L[ℝ] H₂) (n : ℕ) :
    BddBelow (approxSet T n) := by
  refine ⟨0, ?_⟩
  rintro r ⟨F, _, _, hr⟩
  exact (norm_nonneg _).trans hr

private lemma zero_range_finDim :
    FiniteDimensional ℝ (LinearMap.range (0 : H₁ →L[ℝ] H₂).toLinearMap) ∧
    Module.finrank ℝ (LinearMap.range (0 : H₁ →L[ℝ] H₂).toLinearMap) = 0 := by
  have h : LinearMap.range (0 : H₁ →L[ℝ] H₂).toLinearMap = ⊥ := LinearMap.range_zero
  rw [h]
  exact ⟨inferInstance, finrank_bot ℝ H₂⟩

private lemma norm_mem_approxSet (T : H₁ →L[ℝ] H₂) (n : ℕ) :
    ‖T‖ ∈ approxSet T n := by
  refine ⟨0, (zero_range_finDim (H₁ := H₁) (H₂ := H₂)).1, ?_, by simp⟩
  rw [(zero_range_finDim (H₁ := H₁) (H₂ := H₂)).2]
  exact Nat.zero_le n

private lemma approxSet_nonempty (T : H₁ →L[ℝ] H₂) (n : ℕ) :
    (approxSet T n).Nonempty :=
  ⟨‖T‖, norm_mem_approxSet T n⟩

private lemma singularValue_le_of_witness (T F : H₁ →L[ℝ] H₂) (n : ℕ)
    (hfin : FiniteDimensional ℝ (LinearMap.range F.toLinearMap))
    (hrank : Module.finrank ℝ (LinearMap.range F.toLinearMap) ≤ n) :
    singularValue T n ≤ ‖T - F‖ :=
  csInf_le (approxSet_bddBelow T n) ⟨F, hfin, hrank, le_rfl⟩

private lemma finDim_of_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    {W₁ W₂ : Submodule ℝ E} (hle : W₁ ≤ W₂) (h₂ : FiniteDimensional ℝ W₂) :
    FiniteDimensional ℝ W₁ := by
  have := h₂
  let e : W₁ ≃ₗ[ℝ] W₁.comap W₂.subtype :=
    { toFun := fun x => ⟨⟨x.1, hle x.2⟩, x.2⟩
      invFun := fun y => ⟨y.1.1, y.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Module.Finite.equiv e.symm

private lemma finDim_map {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁]
    [AddCommGroup E₂] [Module ℝ E₂] (W : Submodule ℝ E₁) (f : E₁ →ₗ[ℝ] E₂)
    (hW : FiniteDimensional ℝ W) :
    FiniteDimensional ℝ (W.map f) ∧ Module.finrank ℝ (W.map f) ≤ Module.finrank ℝ W := by
  have := hW
  have heq : W.map f = LinearMap.range (f.domRestrict W) := by
    ext y
    simp only [Submodule.mem_map, LinearMap.mem_range, LinearMap.domRestrict_apply, Subtype.exists]
    tauto
  rw [heq]
  exact ⟨inferInstance, LinearMap.finrank_range_le (f.domRestrict W)⟩

private lemma finDim_sup {E : Type*} [AddCommGroup E] [Module ℝ E]
    {W₁ W₂ : Submodule ℝ E} (h₁ : FiniteDimensional ℝ W₁) (h₂ : FiniteDimensional ℝ W₂) :
    FiniteDimensional ℝ ↥(W₁ ⊔ W₂) ∧
    Module.finrank ℝ ↥(W₁ ⊔ W₂) ≤ Module.finrank ℝ W₁ + Module.finrank ℝ W₂ := by
  have hfg : (W₁ ⊔ W₂).FG :=
    (Module.Finite.iff_fg.mp h₁).sup (Module.Finite.iff_fg.mp h₂)
  have hfin : FiniteDimensional ℝ ↥(W₁ ⊔ W₂) := Module.Finite.iff_fg.mpr hfg
  have := h₁
  have := h₂
  have hle : Module.finrank ℝ ↥(W₁ ⊔ W₂) ≤
      Module.finrank ℝ W₁ + Module.finrank ℝ W₂ := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq W₁ W₂
    omega
  exact ⟨hfin, hle⟩

theorem singularValue_nonneg (T : H₁ →L[ℝ] H₂) (n : ℕ) :
    0 ≤ singularValue T n := by
  refine le_csInf (approxSet_nonempty T n) ?_
  rintro r ⟨F, _, _, hr⟩
  exact (norm_nonneg _).trans hr

theorem singularValue_antitone (T : H₁ →L[ℝ] H₂) :
    Antitone (singularValue T) := by
  intro m n hmn
  refine csInf_le_csInf (approxSet_bddBelow T n) (approxSet_nonempty T m) ?_
  rintro r ⟨F, hfin, hrank, hr⟩
  exact ⟨F, hfin, hrank.trans hmn, hr⟩

theorem singularValue_zero_eq_opNorm (T : H₁ →L[ℝ] H₂) :
    singularValue T 0 = ‖T‖ := by
  apply le_antisymm
  · simpa using singularValue_le_of_witness T 0 0
      (zero_range_finDim (H₁ := H₁) (H₂ := H₂)).1
      (by rw [(zero_range_finDim (H₁ := H₁) (H₂ := H₂)).2])
  · refine le_csInf (approxSet_nonempty T 0) ?_
    rintro r ⟨F, hfin, hrank, hr⟩
    have := hfin
    have hbot : LinearMap.range F.toLinearMap = ⊥ :=
      Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hrank)
    have hF0 : F = 0 := by
      ext x
      have hx : F.toLinearMap x ∈ (⊥ : Submodule ℝ H₂) := hbot ▸ LinearMap.mem_range_self _ x
      simpa using hx
    subst hF0
    simpa using hr

private lemma singularValue_zero_op (n : ℕ) :
    singularValue (0 : H₁ →L[ℝ] H₂) n = 0 := by
  apply le_antisymm
  · simpa using singularValue_le_of_witness (0 : H₁ →L[ℝ] H₂) 0 n
      (zero_range_finDim (H₁ := H₁) (H₂ := H₂)).1
      (by rw [(zero_range_finDim (H₁ := H₁) (H₂ := H₂)).2]; exact Nat.zero_le n)
  · exact singularValue_nonneg 0 n

private lemma singularValue_smul_le (c : ℝ) (T : H₁ →L[ℝ] H₂) (n : ℕ) :
    singularValue (c • T) n ≤ |c| * singularValue T n := by
  by_cases hc : c = 0
  · subst hc
    simp [singularValue_zero_op]
  · have hcp : 0 < |c| := abs_pos.mpr hc
    rw [← div_le_iff₀' hcp]
    refine le_csInf (approxSet_nonempty T n) ?_
    rintro r ⟨F, hfin, hrank, hr⟩
    rw [div_le_iff₀' hcp]
    have hsub : LinearMap.range (c • F).toLinearMap ≤ LinearMap.range F.toLinearMap := by
      rintro _ ⟨x, rfl⟩
      exact Submodule.smul_mem _ c (LinearMap.mem_range_self F.toLinearMap x)
    have hfin' : FiniteDimensional ℝ (LinearMap.range (c • F).toLinearMap) :=
      finDim_of_le hsub hfin
    have := hfin
    have hrank' : Module.finrank ℝ (LinearMap.range (c • F).toLinearMap) ≤ n :=
      (Submodule.finrank_mono hsub).trans hrank
    calc singularValue (c • T) n
        ≤ ‖c • T - c • F‖ := singularValue_le_of_witness (c • T) (c • F) n hfin' hrank'
      _ = ‖c • (T - F)‖ := by rw [smul_sub]
      _ = |c| * ‖T - F‖ := norm_smul c (T - F)
      _ ≤ |c| * r := mul_le_mul_of_nonneg_left hr (abs_nonneg c)

theorem singularValue_smul (c : ℝ) (T : H₁ →L[ℝ] H₂) (n : ℕ) :
    singularValue (c • T) n = |c| * singularValue T n := by
  by_cases hc : c = 0
  · subst hc
    simp [singularValue_zero_op]
  · apply le_antisymm (singularValue_smul_le c T n)
    have hcp : 0 < |c| := abs_pos.mpr hc
    have hinv := singularValue_smul_le c⁻¹ (c • T) n
    rw [inv_smul_smul₀ hc, abs_inv] at hinv
    calc |c| * singularValue T n
        ≤ |c| * (|c|⁻¹ * singularValue (c • T) n) := mul_le_mul_of_nonneg_left hinv hcp.le
      _ = singularValue (c • T) n := by field_simp

theorem singularValue_ideal_le (P : H₂ →L[ℝ] H₃) (T : H₁ →L[ℝ] H₂) (n : ℕ) :
    singularValue (P.comp T) n ≤ ‖P‖ * singularValue T n := by
  by_cases hP : ‖P‖ = 0
  · have hP0 : P = 0 := norm_eq_zero.mp hP
    subst hP0
    simp [singularValue_zero_op]
  · have hPp : 0 < ‖P‖ := lt_of_le_of_ne (norm_nonneg P) (Ne.symm hP)
    rw [← div_le_iff₀' hPp]
    refine le_csInf (approxSet_nonempty T n) ?_
    rintro r ⟨F, hfin, hrank, hr⟩
    rw [div_le_iff₀' hPp]
    have hsub : LinearMap.range (P.comp F).toLinearMap ≤
        (LinearMap.range F.toLinearMap).map P.toLinearMap := by
      rintro _ ⟨x, rfl⟩
      exact ⟨F x, LinearMap.mem_range_self F.toLinearMap x, rfl⟩
    obtain ⟨hfinM, hrankM⟩ := finDim_map (LinearMap.range F.toLinearMap) P.toLinearMap hfin
    have hfin' := finDim_of_le hsub hfinM
    have := hfinM
    have hrank' : Module.finrank ℝ (LinearMap.range (P.comp F).toLinearMap) ≤ n :=
      (Submodule.finrank_mono hsub).trans (hrankM.trans hrank)
    calc singularValue (P.comp T) n
        ≤ ‖P.comp T - P.comp F‖ := singularValue_le_of_witness _ (P.comp F) n hfin' hrank'
      _ = ‖P.comp (T - F)‖ := by rw [← ContinuousLinearMap.comp_sub]
      _ ≤ ‖P‖ * ‖T - F‖ := P.opNorm_comp_le (T - F)
      _ ≤ ‖P‖ * r := mul_le_mul_of_nonneg_left hr (norm_nonneg P)

theorem singularValue_comp_right_le (T : H₂ →L[ℝ] H₃) (Q : H₁ →L[ℝ] H₂) (n : ℕ) :
    singularValue (T.comp Q) n ≤ singularValue T n * ‖Q‖ := by
  by_cases hQ : ‖Q‖ = 0
  · have hQ0 : Q = 0 := norm_eq_zero.mp hQ
    subst hQ0
    simp [singularValue_zero_op]
  · have hQp : 0 < ‖Q‖ := lt_of_le_of_ne (norm_nonneg Q) (Ne.symm hQ)
    rw [← div_le_iff₀ hQp]
    refine le_csInf (approxSet_nonempty T n) ?_
    rintro r ⟨F, hfin, hrank, hr⟩
    rw [div_le_iff₀ hQp]
    have hsub : LinearMap.range (F.comp Q).toLinearMap ≤ LinearMap.range F.toLinearMap := by
      rintro _ ⟨x, rfl⟩
      exact LinearMap.mem_range_self F.toLinearMap (Q x)
    have hfin' := finDim_of_le hsub hfin
    have := hfin
    have hrank' : Module.finrank ℝ (LinearMap.range (F.comp Q).toLinearMap) ≤ n :=
      (Submodule.finrank_mono hsub).trans hrank
    calc singularValue (T.comp Q) n
        ≤ ‖T.comp Q - F.comp Q‖ := singularValue_le_of_witness _ (F.comp Q) n hfin' hrank'
      _ = ‖(T - F).comp Q‖ := by rw [← ContinuousLinearMap.sub_comp]
      _ ≤ ‖T - F‖ * ‖Q‖ := (T - F).opNorm_comp_le Q
      _ ≤ r * ‖Q‖ := mul_le_mul_of_nonneg_right hr (norm_nonneg Q)

/-- Weyl multiplicative inequality `s_{r + s}(A ∘ B) ≤ s_r(A) * s_s(B)`. -/
theorem singularValue_comp_le_mul (A : H₂ →L[ℝ] H₃) (B : H₁ →L[ℝ] H₂) (r s : ℕ) :
    singularValue (A.comp B) (r + s) ≤ singularValue A r * singularValue B s := by
  have hpair : ∀ a ∈ approxSet A r, ∀ b ∈ approxSet B s,
      singularValue (A.comp B) (r + s) ≤ a * b := by
    rintro a ⟨FA, hfinA, hrankA, ha⟩ b ⟨FB, hfinB, hrankB, hb⟩
    let F : H₁ →L[ℝ] H₃ := A.comp FB + FA.comp (B - FB)
    obtain ⟨hfinMB, hrankMB⟩ := finDim_map (LinearMap.range FB.toLinearMap) A.toLinearMap hfinB
    obtain ⟨hfinSup, hrankSup⟩ := finDim_sup hfinMB hfinA
    have hsub : LinearMap.range F.toLinearMap ≤
        (LinearMap.range FB.toLinearMap).map A.toLinearMap ⊔ LinearMap.range FA.toLinearMap := by
      rintro _ ⟨x, rfl⟩
      exact Submodule.add_mem_sup
        ⟨FB x, LinearMap.mem_range_self FB.toLinearMap x, rfl⟩
        (LinearMap.mem_range_self FA.toLinearMap ((B - FB) x))
    have hfinF := finDim_of_le hsub hfinSup
    have := hfinSup
    have hrankF : Module.finrank ℝ (LinearMap.range F.toLinearMap) ≤ r + s := by
      have h1 := Submodule.finrank_mono hsub
      omega
    have hdiff : A.comp B - F = (A - FA).comp (B - FB) := by
      ext x
      simp [F, sub_eq_add_neg, add_comm, add_left_comm, add_assoc]
    calc singularValue (A.comp B) (r + s)
        ≤ ‖A.comp B - F‖ := singularValue_le_of_witness _ F (r + s) hfinF hrankF
      _ = ‖(A - FA).comp (B - FB)‖ := by rw [hdiff]
      _ ≤ ‖A - FA‖ * ‖B - FB‖ := (A - FA).opNorm_comp_le (B - FB)
      _ ≤ a * b := mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha)
  have hb_all : ∀ b ∈ approxSet B s, singularValue (A.comp B) (r + s) ≤ singularValue A r * b := by
    intro b hb
    have hb_nn : 0 ≤ b := by
      rcases hb with ⟨_, _, _, h⟩
      exact (norm_nonneg _).trans h
    rcases eq_or_lt_of_le hb_nn with rfl | hbp
    · obtain ⟨a, ha⟩ := approxSet_nonempty A r
      simpa using hpair a ha 0 hb
    · rw [← div_le_iff₀ hbp]
      refine le_csInf (approxSet_nonempty A r) fun a ha => ?_
      rw [div_le_iff₀ hbp]
      exact hpair a ha b hb
  rcases eq_or_lt_of_le (singularValue_nonneg A r) with hA0 | hAp
  · obtain ⟨b, hb⟩ := approxSet_nonempty B s
    simpa [← hA0] using hb_all b hb
  · rw [← div_le_iff₀' hAp]
    refine le_csInf (approxSet_nonempty B s) fun b hb => ?_
    rw [div_le_iff₀' hAp]
    exact hb_all b hb

/-- Ky Fan additive inequality `s_{r + s}(A + B) ≤ s_r(A) + s_s(B)`. -/
theorem singularValue_add_le_add (A B : H₁ →L[ℝ] H₂) (r s : ℕ) :
    singularValue (A + B) (r + s) ≤ singularValue A r + singularValue B s := by
  have hpair : ∀ a ∈ approxSet A r, ∀ b ∈ approxSet B s,
      singularValue (A + B) (r + s) ≤ a + b := by
    rintro a ⟨FA, hfinA, hrankA, ha⟩ b ⟨FB, hfinB, hrankB, hb⟩
    let F : H₁ →L[ℝ] H₂ := FA + FB
    obtain ⟨hfinSup, hrankSup⟩ := finDim_sup hfinA hfinB
    have hsub : LinearMap.range F.toLinearMap ≤
        LinearMap.range FA.toLinearMap ⊔ LinearMap.range FB.toLinearMap := by
      rintro _ ⟨x, rfl⟩
      exact Submodule.add_mem_sup
        (LinearMap.mem_range_self FA.toLinearMap x)
        (LinearMap.mem_range_self FB.toLinearMap x)
    have hfinF := finDim_of_le hsub hfinSup
    have := hfinSup
    have hrankF : Module.finrank ℝ (LinearMap.range F.toLinearMap) ≤ r + s := by
      have h1 := Submodule.finrank_mono hsub
      omega
    have hdiff : (A + B) - F = (A - FA) + (B - FB) := by
      ext x
      simp [F, sub_eq_add_neg, add_comm, add_left_comm, add_assoc]
    calc singularValue (A + B) (r + s)
        ≤ ‖(A + B) - F‖ := singularValue_le_of_witness _ F (r + s) hfinF hrankF
      _ = ‖(A - FA) + (B - FB)‖ := by rw [hdiff]
      _ ≤ ‖A - FA‖ + ‖B - FB‖ := norm_add_le _ _
      _ ≤ a + b := add_le_add ha hb
  have hb_all : ∀ b ∈ approxSet B s, singularValue (A + B) (r + s) - b ≤ singularValue A r := by
    intro b hb
    refine le_csInf (approxSet_nonempty A r) fun a ha => ?_
    linarith [hpair a ha b hb]
  have hfinal : singularValue (A + B) (r + s) - singularValue A r ≤ singularValue B s := by
    refine le_csInf (approxSet_nonempty B s) fun b hb => ?_
    linarith [hb_all b hb]
  linarith

/-- Lipschitz stability `|s_n(A) - s_n(B)| ≤ ‖A - B‖`. -/
theorem abs_singularValue_sub_le (A B : H₁ →L[ℝ] H₂) (n : ℕ) :
    |singularValue A n - singularValue B n| ≤ ‖A - B‖ := by
  have h1 : singularValue A n ≤ singularValue B n + ‖A - B‖ := by
    have h := singularValue_add_le_add B (A - B) n 0
    simpa [singularValue_zero_eq_opNorm] using h
  have h2 : singularValue B n ≤ singularValue A n + ‖A - B‖ := by
    have h := singularValue_add_le_add A (B - A) n 0
    rw [add_sub_cancel, Nat.add_zero, singularValue_zero_eq_opNorm, norm_sub_rev] at h
    exact h
  rw [abs_sub_le_iff]
  exact ⟨by linarith, by linarith⟩

private lemma inner_apply_eigenvectorBasis
    [FiniteDimensional ℝ H₁] [FiniteDimensional ℝ H₂]
    (T : H₁ →L[ℝ] H₂) {d : ℕ} (hd : Module.finrank ℝ H₁ = d) (i j : Fin d) :
    let hS := T.toLinearMap.isSymmetric_adjoint_comp_self
    let e := hS.eigenvectorBasis hd
    ⟪T (e i), T (e j)⟫ = if i = j then hS.eigenvalues hd i else 0 := by
  intro hS e
  have h1 : ⟪T.toLinearMap (e i), T.toLinearMap (e j)⟫ =
      ⟪(T.toLinearMap.adjoint ∘ₗ T.toLinearMap) (e i), e j⟫ := by
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left]
  change ⟪T.toLinearMap (e i), T.toLinearMap (e j)⟫ = _
  rw [h1, hS.apply_eigenvectorBasis hd i, RCLike.ofReal_real_eq_id, id_eq, inner_smul_left,
    RCLike.conj_to_real]
  change hS.eigenvalues hd i * ⟪e i, e j⟫ = _
  rw [orthonormal_iff_ite.mp e.orthonormal i j, mul_ite, mul_one, mul_zero]

private lemma norm_sq_apply_eq_sum_eigenvalues
    [FiniteDimensional ℝ H₁] [FiniteDimensional ℝ H₂]
    (T : H₁ →L[ℝ] H₂) {d : ℕ} (hd : Module.finrank ℝ H₁ = d) (x : H₁) :
    let hS := T.toLinearMap.isSymmetric_adjoint_comp_self
    let e := hS.eigenvectorBasis hd
    ‖T x‖ ^ 2 = ∑ i : Fin d, (e.repr x i) ^ 2 * hS.eigenvalues hd i := by
  intro hS e
  rw [← real_inner_self_eq_norm_sq]
  conv_lhs => rw [← e.sum_repr x]
  simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · have hii : ⟪T (e i), T (e i)⟫ = hS.eigenvalues hd i := by
      simpa [e, hS] using inner_apply_eigenvectorBasis T hd i i
    rw [hii]
    ring
  · intro j _ hji
    have hij : ⟪T (e j), T (e i)⟫ = 0 := by
      simpa [e, hS, hji] using inner_apply_eigenvectorBasis T hd j i
    simp [hij]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Agreement in finite dimensions: our approximation-number `singularValue` coincides with
Mathlib's `LinearMap.singularValues` (square roots of eigenvalues of `T^* T`). -/
theorem singularValue_eq_linearMap_singularValues
    [FiniteDimensional ℝ H₁] [FiniteDimensional ℝ H₂]
    (T : H₁ →L[ℝ] H₂) (n : ℕ) :
    singularValue T n = T.toLinearMap.singularValues n := by
  set d := Module.finrank ℝ H₁
  have hd : Module.finrank ℝ H₁ = d := rfl
  let hS := T.toLinearMap.isSymmetric_adjoint_comp_self
  let e : OrthonormalBasis (Fin d) ℝ H₁ := hS.eigenvectorBasis hd
  let μ : Fin d → ℝ := hS.eigenvalues hd
  by_cases hnd : d ≤ n
  · rw [T.toLinearMap.singularValues_of_finrank_le hnd]
    apply le_antisymm _ (singularValue_nonneg T n)
    have hrankT : Module.finrank ℝ (LinearMap.range T.toLinearMap) ≤ n :=
      (LinearMap.finrank_range_le T.toLinearMap).trans hnd
    have hle := singularValue_le_of_witness T T n inferInstance hrankT
    simpa using hle
  · push Not at hnd
    apply le_antisymm
    · -- Upper bound: project onto first n eigenvectors of T^* T
      let P_lin : H₁ →ₗ[ℝ] H₁ :=
        { toFun := fun x => ∑ i : Fin d, (if (i : ℕ) < n then e.repr x i else 0) • e i
          map_add' := fun x y => by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            split_ifs <;> simp [add_smul]
          map_smul' := fun c x => by
            simp only [RingHom.id_apply, Finset.smul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            split_ifs <;> simp [mul_smul] }
      classical
      let F : H₁ →L[ℝ] H₂ := (T.toLinearMap ∘ₗ P_lin).toContinuousLinearMap
      let fGen : Fin n → H₂ := fun j => T (e ⟨j.1, j.2.trans hnd⟩)
      have hsub : LinearMap.range F.toLinearMap ≤ Submodule.span ℝ (Set.range fGen) := by
        rintro _ ⟨x, rfl⟩
        change T (∑ i : Fin d, (if (i : ℕ) < n then e.repr x i else 0) • e i) ∈ _
        rw [map_sum]
        refine Submodule.sum_mem _ fun i _ => ?_
        split_ifs with hi
        · rw [map_smul]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(⟨i.1, hi⟩ : Fin n), rfl⟩)
        · simp
      have hrankF : Module.finrank ℝ (LinearMap.range F.toLinearMap) ≤ n := by
        calc Module.finrank ℝ (LinearMap.range F.toLinearMap)
            ≤ Module.finrank ℝ ↥(Submodule.span ℝ (Set.range fGen)) :=
              Submodule.finrank_mono hsub
          _ ≤ (Set.range fGen).toFinset.card := finrank_span_le_card _
          _ = (Finset.univ.image fGen).card := by rw [Set.toFinset_range]
          _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
          _ = n := Finset.card_fin n
      have hnorm : ‖T - F‖ ≤ T.toLinearMap.singularValues n := by
        refine ContinuousLinearMap.opNorm_le_bound _ (T.toLinearMap.singularValues_nonneg n)
          fun x => ?_
        let y : H₁ := ∑ i : Fin d, (if n ≤ (i : ℕ) then e.repr x i else 0) • e i
        have hxy : x - P_lin x = y := by
          have hx_sum : x = ∑ i : Fin d, (e.repr x i) • e i := (e.sum_repr x).symm
          calc x - P_lin x
              = (∑ i : Fin d, (e.repr x i) • e i) -
                (∑ i : Fin d, (if (i : ℕ) < n then e.repr x i else 0) • e i) := by
                rw [← hx_sum]; rfl
            _ = y := by
                dsimp only [y]
                rw [← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun i _ => ?_
                by_cases hi : (i : ℕ) < n
                · have hni : ¬ n ≤ (i : ℕ) := Nat.not_le.mpr hi
                  simp only [hi, hni, ↓reduceIte, zero_smul, sub_self]
                · have hni : n ≤ (i : ℕ) := Nat.not_lt.mp hi
                  simp only [hi, hni, ↓reduceIte, zero_smul, sub_zero]
        have hTFx : (T - F) x = T y := by
          change T x - T (P_lin x) = T y
          rw [← map_sub, hxy]
        have hy_repr : ∀ i : Fin d, e.repr y i = if n ≤ (i : ℕ) then e.repr x i else 0 := by
          intro i
          have h1 : y = e.repr.symm (WithLp.toLp 2 fun j : Fin d =>
              if n ≤ (j : ℕ) then e.repr x j else 0) := by
            rw [← OrthonormalBasis.sum_repr_symm]
          rw [h1, LinearIsometryEquiv.apply_symm_apply]
        have hsq : ‖(T - F) x‖ ^ 2 ≤ (T.toLinearMap.singularValues n * ‖x‖) ^ 2 := by
          rw [hTFx, norm_sq_apply_eq_sum_eigenvalues T hd y, mul_pow,
            T.toLinearMap.sq_singularValues_of_lt hd hnd]
          have hx_sq : ‖x‖ ^ 2 = ∑ i : Fin d, (e.repr x i) ^ 2 := by
            rw [← e.repr.norm_map x, EuclideanSpace.real_norm_sq_eq]
          rw [hx_sq, Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ => ?_
          rw [hy_repr i]
          split_ifs with hni
          · have hμle : μ i ≤ μ ⟨n, hnd⟩ :=
              hS.eigenvalues_antitone hd (Fin.mk_le_mk.mpr hni)
            have hnn : 0 ≤ (e.repr x i) ^ 2 := sq_nonneg _
            nlinarith
          · rw [sq, zero_mul, zero_mul]
            exact mul_nonneg
              (T.toLinearMap.isPositive_adjoint_comp_self.nonneg_eigenvalues hd ⟨n, hnd⟩)
              (sq_nonneg _)
        exact le_of_sq_le_sq hsq (mul_nonneg (T.toLinearMap.singularValues_nonneg n) (norm_nonneg x))
      exact (singularValue_le_of_witness T F n inferInstance hrankF).trans hnorm
    · -- Lower bound: intersect ker F with span {e_0, ..., e_n}
      refine le_csInf (approxSet_nonempty T n) ?_
      rintro r ⟨F, _, hrank, hr⟩
      let vFam : Fin (n + 1) → H₁ := fun j => e ⟨j.1, Nat.lt_of_lt_of_le j.2 hnd⟩
      let V : Submodule ℝ H₁ := Submodule.span ℝ (Set.range vFam)
      have horthV : Orthonormal ℝ vFam :=
        e.orthonormal.comp _ fun a b hab => Fin.ext (by simpa using congr_arg Fin.val hab)
      have hdimV : Module.finrank ℝ V = n + 1 := by
        rw [finrank_span_eq_card horthV.linearIndependent, Fintype.card_fin]
      let FV : V →ₗ[ℝ] H₂ := F.toLinearMap.domRestrict V
      have hsubFV : LinearMap.range FV ≤ LinearMap.range F.toLinearMap := by
        rintro _ ⟨v, rfl⟩
        exact LinearMap.mem_range_self F.toLinearMap v.1
      have hrankFV : Module.finrank ℝ (LinearMap.range FV) ≤ n :=
        (Submodule.finrank_mono hsubFV).trans hrank
      have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker FV) := by
        have h := LinearMap.finrank_range_add_finrank_ker FV
        omega
      have hker_ne : LinearMap.ker FV ≠ ⊥ := by
        intro hbot
        rw [hbot, finrank_bot] at hker_pos
        omega
      obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
      let x : H₁ := v.1
      have hx_ne : x ≠ 0 := fun h => hv_ne (Subtype.ext h)
      have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
      have hFx : F x = 0 := LinearMap.mem_ker.mp hv_ker
      have hxV : x ∈ V := v.2
      have hrepr_zero : ∀ i : Fin d, n < (i : ℕ) → e.repr x i = 0 := by
        intro i hi
        rw [e.repr_apply_apply]
        have hperp : ∀ w ∈ V, ⟪e i, w⟫ = 0 := by
          intro w hw
          refine Submodule.span_induction ?_ (by simp)
            (fun a b _ _ ha hb => by rw [inner_add_right, ha, hb, add_zero])
            (fun c a _ ha => by rw [inner_smul_right, ha, mul_zero]) hw
          rintro _ ⟨j, rfl⟩
          have hne : i ≠ ⟨j.1, Nat.lt_of_lt_of_le j.2 hnd⟩ := by
            intro heq
            have : (i : ℕ) = j.1 := congr_arg Fin.val heq
            omega
          exact e.orthonormal.inner_eq_zero hne
        exact hperp x hxV
      have hsq : (T.toLinearMap.singularValues n * ‖x‖) ^ 2 ≤ ‖T x‖ ^ 2 := by
        rw [norm_sq_apply_eq_sum_eigenvalues T hd x, mul_pow,
          T.toLinearMap.sq_singularValues_of_lt hd hnd]
        have hx_sq : ‖x‖ ^ 2 = ∑ i : Fin d, (e.repr x i) ^ 2 := by
          rw [← e.repr.norm_map x, EuclideanSpace.real_norm_sq_eq]
        rw [hx_sq, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        by_cases hi : (i : ℕ) ≤ n
        · have hμ : μ ⟨n, hnd⟩ ≤ μ i :=
            hS.eigenvalues_antitone hd (Fin.mk_le_mk.mpr hi)
          have hnn : 0 ≤ (e.repr x i) ^ 2 := sq_nonneg _
          nlinarith
        · rw [hrepr_zero i (Nat.not_le.mp hi)]
          simp
      have hTx_le : T.toLinearMap.singularValues n * ‖x‖ ≤ ‖T x‖ :=
        le_of_sq_le_sq hsq (norm_nonneg _)
      have hTFx : (T - F) x = T x := by
        change T x - F x = T x
        rw [hFx, sub_zero]
      have hop : ‖T x‖ ≤ r * ‖x‖ := by
        calc ‖T x‖ = ‖(T - F) x‖ := by rw [hTFx]
          _ ≤ ‖T - F‖ * ‖x‖ := (T - F).le_opNorm x
          _ ≤ r * ‖x‖ := mul_le_mul_of_nonneg_right hr (norm_nonneg x)
      exact le_of_mul_le_mul_right (hTx_le.trans hop) hx_pos

private lemma strictMono_fin_le {n d : ℕ} (f : Fin n ↪o Fin d) (i : Fin n) :
    (i : ℕ) ≤ (f i : ℕ) := by
  obtain ⟨k, hk⟩ := i
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hk' : k < n := Nat.lt_of_succ_lt hk
    have h1 : k ≤ (f ⟨k, hk'⟩ : ℕ) := ih hk'
    have h2 : (f ⟨k, hk'⟩ : ℕ) < (f ⟨k + 1, hk⟩ : ℕ) :=
      f.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
    exact Nat.succ_le_of_lt (lt_of_le_of_lt h1 h2)

private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_cons_self a s)
    have hale : f a ≤ g a := hfg a (Finset.mem_cons_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => hf i (Finset.mem_cons_of_mem hi)
    have hsle : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => hf i (Finset.mem_cons_of_mem hi))
         (fun i hi => hfg i (Finset.mem_cons_of_mem hi))
    exact mul_le_mul hale hsle hs0 (ha0.trans hale)

/-- In finite dimensions, the operator norm of the `n`-th exterior power `⋀^n T` equals the
product `𝒫_n(T) = ∏_{j < n} s_j(T)` of the first `n` singular values. -/
theorem opNorm_exteriorPower_eq_singProd
    [FiniteDimensional ℝ H₁] [FiniteDimensional ℝ H₂]
    (T : H₁ →L[ℝ] H₂) (n : ℕ) :
    ‖(exteriorPower.map n T.toLinearMap).toContinuousLinearMap‖ = singProd T n := by
  set d := Module.finrank ℝ H₁
  have hd : Module.finrank ℝ H₁ = d := rfl
  let hS := T.toLinearMap.isSymmetric_adjoint_comp_self
  let e : OrthonormalBasis (Fin d) ℝ H₁ := hS.eigenvectorBasis hd
  let μ : Fin d → ℝ := hS.eigenvalues hd
  let b : OrthonormalBasis (Set.powersetCard (Fin d) n) ℝ (⋀[ℝ]^n H₁) := e.exteriorPower n
  let M : ⋀[ℝ]^n H₁ →L[ℝ] ⋀[ℝ]^n H₂ := (exteriorPower.map n T.toLinearMap).toContinuousLinearMap
  have hb_apply : ∀ s : Set.powersetCard (Fin d) n,
      b s = exteriorPower.ιMulti_family ℝ n e s := by
    intro s
    change (b.toBasis : _ → _) s = _
    rw [OrthonormalBasis.toBasis_exteriorPower, exteriorPower.coe_basis, OrthonormalBasis.coe_toBasis]
  have hM_inner : ∀ s t : Set.powersetCard (Fin d) n,
      ⟪M (b s), M (b t)⟫ =
        if s = t then
          (∏ i : Fin n, T.toLinearMap.singularValues
            ((Set.powersetCard.ofFinEmbEquiv.symm s i) : ℕ)) ^ 2
        else 0 := by
    intro s t
    change ⟪(exteriorPower.map n T.toLinearMap) (b s),
      (exteriorPower.map n T.toLinearMap) (b t)⟫ = _
    rw [hb_apply s, hb_apply t, exteriorPower.map_apply_ιMulti_family,
      exteriorPower.map_apply_ιMulti_family]
    simp only [exteriorPower.ιMulti_family, exteriorPower.inner_ιMulti_ιMulti, Function.comp_apply]
    split_ifs with hst
    · subst hst
      let fs := Set.powersetCard.ofFinEmbEquiv.symm s
      have hdiag : (Matrix.of fun i j : Fin n => ⟪T (e (fs j)), T (e (fs i))⟫) =
          Matrix.diagonal (fun i : Fin n => μ (fs i)) := by
        ext i j
        simp only [Matrix.of_apply, Matrix.diagonal_apply]
        by_cases h : i = j
        · subst h
          simpa [e, hS, μ] using inner_apply_eigenvectorBasis T hd (fs i) (fs i)
        · have hne : fs j ≠ fs i := fun h' => h (fs.injective h').symm
          simpa [e, hS, h, hne] using inner_apply_eigenvectorBasis T hd (fs j) (fs i)
      change (Matrix.of fun i j : Fin n => ⟪T (e (fs j)), T (e (fs i))⟫).det = _
      rw [hdiag, Matrix.det_diagonal, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ => ?_
      exact (T.toLinearMap.sq_singularValues_fin hd (fs i)).symm
    · obtain ⟨x, hxt, hxs⟩ := (Set.powersetCard.exists_mem_notMem_iff_ne t s).mp (.symm hst)
      simp only [Set.mem_range, not_exists,
        ← Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem] at hxs hxt
      obtain ⟨i, rfl⟩ := hxt
      refine Matrix.det_eq_zero_of_row_eq_zero i fun j => ?_
      simp only [Matrix.of_apply]
      change ⟪T (e (Set.powersetCard.ofFinEmbEquiv.symm s j)),
        T (e (Set.powersetCard.ofFinEmbEquiv.symm t i))⟫ = 0
      simpa [e, hS, hxs j] using inner_apply_eigenvectorBasis T hd
        (Set.powersetCard.ofFinEmbEquiv.symm s j)
        (Set.powersetCard.ofFinEmbEquiv.symm t i)
  have hM_norm_sq : ∀ w : ⋀[ℝ]^n H₁,
      ‖M w‖ ^ 2 = ∑ s : Set.powersetCard (Fin d) n,
        (b.repr w s) ^ 2 *
          (∏ i : Fin n, T.toLinearMap.singularValues
            ((Set.powersetCard.ofFinEmbEquiv.symm s i) : ℕ)) ^ 2 := by
    intro w
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => rw [← b.sum_repr w]
    simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_eq_single s]
    · have hss : ⟪M (b s), M (b s)⟫ =
          (∏ i : Fin n, T.toLinearMap.singularValues
            ((Set.powersetCard.ofFinEmbEquiv.symm s i) : ℕ)) ^ 2 := by
        simpa using hM_inner s s
      rw [hss]
      ring
    · intro t _ hts
      have hts' : ⟪M (b t), M (b s)⟫ = 0 := by
        simpa [hts] using hM_inner t s
      simp [hts']
    · intro hs
      exact absurd (Finset.mem_univ s) hs
  have hsingProd_eq : singProd T n = ∏ i : Fin n, T.toLinearMap.singularValues (i : ℕ) := by
    rw [singProd, ← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl fun i _ => ?_
    exact singularValue_eq_linearMap_singularValues T (i : ℕ)
  have hsingProd_nn : 0 ≤ singProd T n := by
    rw [hsingProd_eq]
    exact Finset.prod_nonneg fun i _ => T.toLinearMap.singularValues_nonneg _
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound M hsingProd_nn fun w => ?_
    have hsq : ‖M w‖ ^ 2 ≤ (singProd T n * ‖w‖) ^ 2 := by
      rw [hM_norm_sq w, mul_pow]
      have hw_sq : ‖w‖ ^ 2 = ∑ s : Set.powersetCard (Fin d) n, (b.repr w s) ^ 2 := by
        rw [← b.repr.norm_map w, EuclideanSpace.real_norm_sq_eq]
      rw [hw_sq, Finset.mul_sum]
      refine Finset.sum_le_sum fun s _ => ?_
      have hprod_le :
          ∏ i : Fin n, T.toLinearMap.singularValues
            ((Set.powersetCard.ofFinEmbEquiv.symm s i) : ℕ) ≤ singProd T n := by
        rw [hsingProd_eq]
        exact prod_le_prod_nonneg Finset.univ
          (fun i _ => T.toLinearMap.singularValues_nonneg _)
          (fun i _ => T.toLinearMap.singularValues_antitone
            (strictMono_fin_le (Set.powersetCard.ofFinEmbEquiv.symm s) i))
      have hprod_nn :
          0 ≤ ∏ i : Fin n, T.toLinearMap.singularValues
            ((Set.powersetCard.ofFinEmbEquiv.symm s i) : ℕ) :=
        Finset.prod_nonneg fun i _ => T.toLinearMap.singularValues_nonneg _
      have hsq_prod :
          (∏ i : Fin n, T.toLinearMap.singularValues
            ((Set.powersetCard.ofFinEmbEquiv.symm s i) : ℕ)) ^ 2 ≤ (singProd T n) ^ 2 :=
        pow_le_pow_left₀ hprod_nn hprod_le 2
      have hrepr_nn : 0 ≤ (b.repr w s) ^ 2 := sq_nonneg _
      nlinarith
    exact le_of_sq_le_sq hsq (mul_nonneg hsingProd_nn (norm_nonneg w))
  · by_cases hnd : n ≤ d
    · let f₀ : Fin n ↪o Fin d := Fin.castLEOrderEmb hnd
      let s₀ : Set.powersetCard (Fin d) n := Set.powersetCard.ofFinEmbEquiv f₀
      have hnorm_b : ‖b s₀‖ = 1 := b.orthonormal.1 s₀
      have hnorm_Mb : ‖M (b s₀)‖ = singProd T n := by
        have h1 : ‖M (b s₀)‖ ^ 2 = (singProd T n) ^ 2 := by
          have hs0 : ⟪M (b s₀), M (b s₀)⟫ =
              (∏ i : Fin n, T.toLinearMap.singularValues
                ((Set.powersetCard.ofFinEmbEquiv.symm s₀ i) : ℕ)) ^ 2 := by
            simpa using hM_inner s₀ s₀
          rw [← real_inner_self_eq_norm_sq, hs0, Equiv.symm_apply_apply, hsingProd_eq]
          rfl
        have h2 := sq_eq_sq₀ (norm_nonneg (M (b s₀))) hsingProd_nn
        exact h2.mp h1
      calc singProd T n = ‖M (b s₀)‖ := hnorm_Mb.symm
        _ ≤ ‖M‖ * ‖b s₀‖ := M.le_opNorm (b s₀)
        _ = ‖M‖ := by rw [hnorm_b, mul_one]
    · push Not at hnd
      have hzero : singProd T n = 0 := by
        rw [singProd]
        refine Finset.prod_eq_zero (Finset.mem_range.mpr hnd) ?_
        rw [singularValue_eq_linearMap_singularValues]
        exact T.toLinearMap.singularValues_of_finrank_le le_rfl
      rw [hzero]
      exact norm_nonneg M

/-- Horn product inequality in finite dimensions: `𝒫_n(A ∘ B) ≤ 𝒫_n(A) * 𝒫_n(B)`. -/
theorem singProd_comp_le_finDim
    [FiniteDimensional ℝ H₁] [FiniteDimensional ℝ H₂] [FiniteDimensional ℝ H₃]
    (A : H₂ →L[ℝ] H₃) (B : H₁ →L[ℝ] H₂) (n : ℕ) :
    singProd (A.comp B) n ≤ singProd A n * singProd B n := by
  rw [← opNorm_exteriorPower_eq_singProd (A.comp B) n,
    ← opNorm_exteriorPower_eq_singProd A n,
    ← opNorm_exteriorPower_eq_singProd B n]
  have hmap : exteriorPower.map n (A.comp B).toLinearMap =
      (exteriorPower.map n A.toLinearMap).comp (exteriorPower.map n B.toLinearMap) :=
    exteriorPower.map_comp B.toLinearMap A.toLinearMap
  have hcomp : (exteriorPower.map n (A.comp B).toLinearMap).toContinuousLinearMap =
      (exteriorPower.map n A.toLinearMap).toContinuousLinearMap.comp
        (exteriorPower.map n B.toLinearMap).toContinuousLinearMap := by
    rw [hmap]
    ext x
    rfl
  rw [hcomp]
  exact ContinuousLinearMap.opNorm_comp_le _ _

/-- For entrywise nonnegative matrices `0 ≤ A ≤ B`, the Euclidean operator norm satisfies
`‖A‖ ≤ ‖B‖`. -/
theorem opNorm_le_of_nonneg_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ)
    (hA : ∀ i j, 0 ≤ A i j) (hAB : ∀ i j, A i j ≤ B i j) :
    ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖ ≤
      ‖(Matrix.toEuclideanLin B).toContinuousLinearMap‖ := by
  let LA := (Matrix.toEuclideanLin A).toContinuousLinearMap
  let LB := (Matrix.toEuclideanLin B).toContinuousLinearMap
  refine ContinuousLinearMap.opNorm_le_bound LA (norm_nonneg LB) fun x => ?_
  let ax : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun j => |x j|)
  have hax_norm : ‖ax‖ = ‖x‖ := by
    have hsq : ‖ax‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ => sq_abs (x j)
    exact (sq_eq_sq₀ (norm_nonneg ax) (norm_nonneg x)).mp hsq
  have hcoord : ∀ i : Fin m, |(LA x) i| ≤ (LB ax) i := by
    intro i
    change |(A *ᵥ x.ofLp) i| ≤ (B *ᵥ ax.ofLp) i
    simp only [Matrix.mulVec, dotProduct]
    calc |∑ j : Fin n, A i j * x j|
        ≤ ∑ j : Fin n, |A i j * x j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin n, A i j * |x j| := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [abs_mul, abs_of_nonneg (hA i j)]
      _ ≤ ∑ j : Fin n, B i j * |x j| :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hAB i j) (abs_nonneg _)
  have hsq : ‖LA x‖ ^ 2 ≤ ‖LB ax‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← sq_abs ((LA x) i)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
  calc ‖LA x‖ ≤ ‖LB ax‖ := le_of_sq_le_sq hsq (norm_nonneg _)
    _ ≤ ‖LB‖ * ‖ax‖ := LB.le_opNorm ax
    _ = ‖LB‖ * ‖x‖ := by rw [hax_norm]

private lemma rpow_sub_one_mul_rpow_self {a θ : ℝ} (ha : 0 ≤ a) (hθ1 : θ < 1) :
    a ^ (1 - θ) * a ^ θ = a := by
  rcases eq_or_lt_of_le ha with rfl | ha'
  · rw [Real.zero_rpow (by linarith), zero_mul]
  · rw [← Real.rpow_add ha', sub_add_cancel, Real.rpow_one]

/-- Entrywise log-convexity of nonnegative matrices passes to the Euclidean operator norm:
if `0 ≤ M_θ(i, j) ≤ M_0(i, j)^{1-θ} M_1(i, j)^θ`, then `‖M_θ‖ ≤ ‖M_0‖^{1-θ} ‖M_1‖^θ`. -/
theorem opNorm_logConvex_of_entrywise {m n : ℕ} {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (M₀ M₁ Mθ : Matrix (Fin m) (Fin n) ℝ)
    (h0 : ∀ i j, 0 ≤ M₀ i j) (h1 : ∀ i j, 0 ≤ M₁ i j) (hθ : ∀ i j, 0 ≤ Mθ i j)
    (hle : ∀ i j, Mθ i j ≤ (M₀ i j) ^ (1 - θ) * (M₁ i j) ^ θ) :
    ‖(Matrix.toEuclideanLin Mθ).toContinuousLinearMap‖ ≤
      ‖(Matrix.toEuclideanLin M₀).toContinuousLinearMap‖ ^ (1 - θ) *
      ‖(Matrix.toEuclideanLin M₁).toContinuousLinearMap‖ ^ θ := by
  let L₀ := (Matrix.toEuclideanLin M₀).toContinuousLinearMap
  let L₁ := (Matrix.toEuclideanLin M₁).toContinuousLinearMap
  let Lθ := (Matrix.toEuclideanLin Mθ).toContinuousLinearMap
  have hC_nn : 0 ≤ ‖L₀‖ ^ (1 - θ) * ‖L₁‖ ^ θ :=
    mul_nonneg (Real.rpow_nonneg (norm_nonneg L₀) _) (Real.rpow_nonneg (norm_nonneg L₁) _)
  refine ContinuousLinearMap.opNorm_le_bound Lθ hC_nn fun x => ?_
  let y : EuclideanSpace ℝ (Fin m) := Lθ x
  by_cases hy0 : ‖y‖ = 0
  · change ‖y‖ ≤ _
    rw [hy0]
    exact mul_nonneg hC_nn (norm_nonneg x)
  · have hy_pos : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg y) (Ne.symm hy0)
    let ax : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun j => |x j|)
    let ay : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i => |y i|)
    have hax_norm : ‖ax‖ = ‖x‖ := by
      have hsq : ‖ax‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
        exact Finset.sum_congr rfl fun j _ => sq_abs (x j)
      exact (sq_eq_sq₀ (norm_nonneg ax) (norm_nonneg x)).mp hsq
    have hay_norm : ‖ay‖ = ‖y‖ := by
      have hsq : ‖ay‖ ^ 2 = ‖y‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
        exact Finset.sum_congr rfl fun i _ => sq_abs (y i)
      exact (sq_eq_sq₀ (norm_nonneg ay) (norm_nonneg y)).mp hsq
    have hstep1 : ‖y‖ ^ 2 ≤ ∑ p : Fin m × Fin n, |y p.1| * Mθ p.1 p.2 * |x p.2| := by
      have hinner : ‖y‖ ^ 2 = ∑ i : Fin m, ∑ j : Fin n, y i * (Mθ i j * x j) := by
        rw [← real_inner_self_eq_norm_sq]
        have h1 : ⟪y, Lθ x⟫ = ∑ i : Fin m, (Mθ *ᵥ x.ofLp) i * y i := by
          simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real]
          rfl
        rw [h1]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      rw [hinner]
      calc ∑ i : Fin m, ∑ j : Fin n, y i * (Mθ i j * x j)
          = ∑ p : Fin m × Fin n, y p.1 * (Mθ p.1 p.2 * x p.2) :=
            (Fintype.sum_prod_type (fun p : Fin m × Fin n => y p.1 * (Mθ p.1 p.2 * x p.2))).symm
        _ ≤ ∑ p : Fin m × Fin n, |y p.1 * (Mθ p.1 p.2 * x p.2)| :=
            Finset.sum_le_sum fun p _ => le_abs_self _
        _ = ∑ p : Fin m × Fin n, |y p.1| * Mθ p.1 p.2 * |x p.2| := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [abs_mul, abs_mul, abs_of_nonneg (hθ p.1 p.2)]
            ring
    let f : Fin m × Fin n → ℝ := fun p => (|y p.1| * M₀ p.1 p.2 * |x p.2|) ^ (1 - θ)
    let g : Fin m × Fin n → ℝ := fun p => (|y p.1| * M₁ p.1 p.2 * |x p.2|) ^ θ
    have hstep2 : ∑ p : Fin m × Fin n, |y p.1| * Mθ p.1 p.2 * |x p.2| ≤
        ∑ p : Fin m × Fin n, f p * g p := by
      refine Finset.sum_le_sum fun p _ => ?_
      have hy_split := rpow_sub_one_mul_rpow_self (abs_nonneg (y p.1)) hθ1
      have hx_split := rpow_sub_one_mul_rpow_self (abs_nonneg (x p.2)) hθ1
      calc |y p.1| * Mθ p.1 p.2 * |x p.2|
          ≤ |y p.1| * ((M₀ p.1 p.2) ^ (1 - θ) * (M₁ p.1 p.2) ^ θ) * |x p.2| := by
            have hmul1 : |y p.1| * Mθ p.1 p.2 ≤
                |y p.1| * ((M₀ p.1 p.2) ^ (1 - θ) * (M₁ p.1 p.2) ^ θ) :=
              mul_le_mul_of_nonneg_left (hle p.1 p.2) (abs_nonneg _)
            exact mul_le_mul_of_nonneg_right hmul1 (abs_nonneg _)
        _ = (|y p.1| ^ (1 - θ) * (M₀ p.1 p.2) ^ (1 - θ) * |x p.2| ^ (1 - θ)) *
            (|y p.1| ^ θ * (M₁ p.1 p.2) ^ θ * |x p.2| ^ θ) := by
            conv_lhs => rw [← hy_split, ← hx_split]
            ring
        _ = f p * g p := by
            dsimp [f, g]
            rw [Real.mul_rpow (mul_nonneg (abs_nonneg _) (h0 p.1 p.2)) (abs_nonneg _),
              Real.mul_rpow (abs_nonneg _) (h0 p.1 p.2),
              Real.mul_rpow (mul_nonneg (abs_nonneg _) (h1 p.1 p.2)) (abs_nonneg _),
              Real.mul_rpow (abs_nonneg _) (h1 p.1 p.2)]
    have hpq : (1 / (1 - θ)).HolderConjugate (1 / θ) := by
      rw [Real.holderConjugate_iff]
      refine ⟨?_, ?_⟩
      · rw [lt_div_iff₀ (by linarith)]
        linarith
      · simp
    have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg
      (Finset.univ : Finset (Fin m × Fin n)) (f := f) (g := g) hpq
      (fun p _ => Real.rpow_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (h0 p.1 p.2)) (abs_nonneg _)) _)
      (fun p _ => Real.rpow_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (h1 p.1 p.2)) (abs_nonneg _)) _)
    have hfp : ∀ p : Fin m × Fin n, f p ^ (1 / (1 - θ)) = |y p.1| * M₀ p.1 p.2 * |x p.2| := by
      intro p
      dsimp [f]
      rw [← Real.rpow_mul (mul_nonneg (mul_nonneg (abs_nonneg _) (h0 p.1 p.2)) (abs_nonneg _)),
        mul_one_div_cancel (by linarith), Real.rpow_one]
    have hgq : ∀ p : Fin m × Fin n, g p ^ (1 / θ) = |y p.1| * M₁ p.1 p.2 * |x p.2| := by
      intro p
      dsimp [g]
      rw [← Real.rpow_mul (mul_nonneg (mul_nonneg (abs_nonneg _) (h1 p.1 p.2)) (abs_nonneg _)),
        mul_one_div_cancel (by linarith), Real.rpow_one]
    have hsum_bound : ∀ (M : Matrix (Fin m) (Fin n) ℝ),
        let L := (Matrix.toEuclideanLin M).toContinuousLinearMap
        ∑ p : Fin m × Fin n, |y p.1| * M p.1 p.2 * |x p.2| ≤ ‖L‖ * (‖y‖ * ‖x‖) := by
      intro M L
      have heq : ∑ p : Fin m × Fin n, |y p.1| * M p.1 p.2 * |x p.2| = ⟪ay, L ax⟫ := by
        have h1 : ⟪ay, L ax⟫ = ∑ i : Fin m, (M *ᵥ ax.ofLp) i * |y i| := by
          simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real]
          rfl
        rw [h1, Fintype.sum_prod_type (fun p : Fin m × Fin n => |y p.1| * M p.1 p.2 * |x p.2|)]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        change |y i| * M i j * |x j| = M i j * |x j| * |y i|
        ring
      rw [heq]
      calc ⟪ay, L ax⟫ ≤ ‖ay‖ * ‖L ax‖ := real_inner_le_norm ay (L ax)
        _ ≤ ‖ay‖ * (‖L‖ * ‖ax‖) := mul_le_mul_of_nonneg_left (L.le_opNorm ax) (norm_nonneg ay)
        _ = ‖L‖ * (‖y‖ * ‖x‖) := by rw [hay_norm, hax_norm]; ring
    have hsum0_nn : 0 ≤ ∑ p : Fin m × Fin n, |y p.1| * M₀ p.1 p.2 * |x p.2| :=
      Finset.sum_nonneg fun p _ => mul_nonneg (mul_nonneg (abs_nonneg _) (h0 p.1 p.2)) (abs_nonneg _)
    have hsum1_nn : 0 ≤ ∑ p : Fin m × Fin n, |y p.1| * M₁ p.1 p.2 * |x p.2| :=
      Finset.sum_nonneg fun p _ => mul_nonneg (mul_nonneg (abs_nonneg _) (h1 p.1 p.2)) (abs_nonneg _)
    have hstep3 : ‖y‖ ^ 2 ≤ (‖L₀‖ ^ (1 - θ) * ‖L₁‖ ^ θ * ‖x‖) * ‖y‖ := by
      calc ‖y‖ ^ 2
          ≤ ∑ p : Fin m × Fin n, f p * g p := hstep1.trans hstep2
        _ ≤ (∑ p : Fin m × Fin n, f p ^ (1 / (1 - θ))) ^ (1 / (1 / (1 - θ))) *
            (∑ p : Fin m × Fin n, g p ^ (1 / θ)) ^ (1 / (1 / θ)) := hholder
        _ = (∑ p : Fin m × Fin n, |y p.1| * M₀ p.1 p.2 * |x p.2|) ^ (1 - θ) *
            (∑ p : Fin m × Fin n, |y p.1| * M₁ p.1 p.2 * |x p.2|) ^ θ := by
            simp_rw [hfp, hgq, one_div_one_div]
        _ ≤ (‖L₀‖ * (‖y‖ * ‖x‖)) ^ (1 - θ) * (‖L₁‖ * (‖y‖ * ‖x‖)) ^ θ := by
            exact mul_le_mul
              (Real.rpow_le_rpow hsum0_nn (hsum_bound M₀) (by linarith))
              (Real.rpow_le_rpow hsum1_nn (hsum_bound M₁) (by linarith))
              (Real.rpow_nonneg hsum1_nn _)
              (Real.rpow_nonneg (mul_nonneg (norm_nonneg L₀) (mul_nonneg (norm_nonneg y) (norm_nonneg x))) _)
        _ = (‖L₀‖ ^ (1 - θ) * ‖L₁‖ ^ θ) * ((‖y‖ * ‖x‖) ^ (1 - θ) * (‖y‖ * ‖x‖) ^ θ) := by
            rw [Real.mul_rpow (norm_nonneg L₀) (mul_nonneg (norm_nonneg y) (norm_nonneg x)),
              Real.mul_rpow (norm_nonneg L₁) (mul_nonneg (norm_nonneg y) (norm_nonneg x))]
            ring
        _ = (‖L₀‖ ^ (1 - θ) * ‖L₁‖ ^ θ * ‖x‖) * ‖y‖ := by
            rw [rpow_sub_one_mul_rpow_self (mul_nonneg (norm_nonneg y) (norm_nonneg x)) hθ1]
            ring
    have hstep4 : ‖y‖ * ‖y‖ ≤ (‖L₀‖ ^ (1 - θ) * ‖L₁‖ ^ θ * ‖x‖) * ‖y‖ := by
      simpa [sq] using hstep3
    exact le_of_mul_le_mul_right hstep4 hy_pos

end SlabTransmission.SingularValues
end
