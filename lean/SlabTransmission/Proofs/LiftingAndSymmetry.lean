-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SlabTransmission.Proofs.SobolevTrace

@[expose] public section

open MeasureTheory Set Filter Topology Real Classical
open scoped ENNReal ContDiff RealInnerProductSpace

noncomputable section

namespace SlabTransmission.LiftingAndSymmetry

/-! ## 1. Isometric reflection equivalence on `H¹₀(G)` and exact adjoint symmetry -/

/-- `reflectTestFn` preserves `h1Inner` (hence the `H¹` norm). -/
theorem reflectTestFn_norm {k : ℕ} (l : ℝ) (O : Set (SlabPoint k))
    (u : SlabTestFn k (slabInterior l O)) :
    ‖SobolevTrace.reflectTestFn l O u‖ = ‖u‖ := by
  have h1 : ‖SobolevTrace.reflectTestFn l O u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    change h1Inner (SobolevTrace.reflectTestFn l O u).toFun (SobolevTrace.reflectTestFn l O u).toFun =
      h1Inner u.toFun u.toFun
    have hEq : h1Inner (SobolevTrace.reflectTestFn l O u).toFun (SobolevTrace.reflectTestFn l O u).toFun =
        slabForm (-1) (SobolevTrace.reflectTestFn l O u).toFun (SobolevTrace.reflectTestFn l O u).toFun := by
      simp [h1Inner, slabForm]
    have hEq2 : h1Inner u.toFun u.toFun = slabForm (-1) u.toFun u.toFun := by
      simp [h1Inner, slabForm]
    rw [hEq, hEq2]
    have hdiff : Differentiable ℝ u.toFun :=
      (u.contDiff.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).differentiable one_ne_zero
    exact SobolevTrace.slabForm_reflect (-1) l hdiff hdiff
  have hn1 : 0 ≤ ‖SobolevTrace.reflectTestFn l O u‖ := norm_nonneg _
  have hn2 : 0 ≤ ‖u‖ := norm_nonneg _
  nlinarith

/-- Continuous linear map `H¹₀(G) →L[ℝ] H¹₀(G_rev)` induced by `(t, y) ↦ (l - t, y)`. -/
def reflectH10CLM {k : ℕ} (l : ℝ) (O : Set (SlabPoint k)) :
    H10Space k l O →L[ℝ] H10Space k l (reflectSlab l O) :=
  let onTest : SlabTestFn k (slabInterior l O) →L[ℝ] H10Space k l (reflectSlab l O) :=
    LinearMap.mkContinuous
      { toFun := fun u => toH10 (SobolevTrace.reflectTestFn l O u)
        map_add' := fun u v => by
          have h : SobolevTrace.reflectTestFn l O (u + v) =
              SobolevTrace.reflectTestFn l O u + SobolevTrace.reflectTestFn l O v := by
            ext p; rfl
          rw [h]; exact UniformSpace.Completion.coe_add _ _
        map_smul' := fun c u => by
          have h : SobolevTrace.reflectTestFn l O (c • u) =
              c • SobolevTrace.reflectTestFn l O u := by
            ext p; rfl
          rw [h]; exact UniformSpace.Completion.coe_smul c _ }
      1
      (fun u => by
        rw [one_mul]
        change ‖(SobolevTrace.reflectTestFn l O u : H10Space k l (reflectSlab l O))‖ ≤ ‖u‖
        rw [UniformSpace.Completion.norm_coe, reflectTestFn_norm])
  extendToCompletion onTest

theorem reflectH10CLM_toH10 {k : ℕ} (l : ℝ) (O : Set (SlabPoint k))
    (u : SlabTestFn k (slabInterior l O)) :
    reflectH10CLM l O (toH10 u) = toH10 (SobolevTrace.reflectTestFn l O u) := by
  change UniformSpace.Completion.extension _ (u : H10Space k l O) = _
  rw [UniformSpace.Completion.extension_coe (ContinuousLinearMap.uniformContinuous _)]
  rfl

/-- Vertical reflection preserves `energyForm` on `H¹₀(G)`. -/
theorem energyForm_reflectH10 {k : ℕ} (E l : ℝ) (O : Set (SlabPoint k))
    (u v : H10Space k l O) :
    energyForm k E l (reflectSlab l O) (reflectH10CLM l O u) (reflectH10CLM l O v) =
      energyForm k E l O u v := by
  induction u, v using UniformSpace.Completion.induction_on₂ with
  | hp =>
    have hc1 : Continuous (fun p : H10Space k l O × H10Space k l O =>
        energyForm k E l (reflectSlab l O) (reflectH10CLM l O p.1) (reflectH10CLM l O p.2)) :=
      (energyForm k E l (reflectSlab l O)).continuous₂.comp
        (((reflectH10CLM l O).continuous.comp continuous_fst).prodMk
          ((reflectH10CLM l O).continuous.comp continuous_snd))
    have hc2 : Continuous (fun p : H10Space k l O × H10Space k l O =>
        energyForm k E l O p.1 p.2) :=
      (energyForm k E l O).continuous₂
    exact isClosed_eq hc1 hc2
  | ih a b =>
    change energyForm k E l (reflectSlab l O) (reflectH10CLM l O (toH10 a))
      (reflectH10CLM l O (toH10 b)) = energyForm k E l O (toH10 a) (toH10 b)
    rw [reflectH10CLM_toH10, reflectH10CLM_toH10, SobolevSlab.energyForm_toH10,
      SobolevSlab.energyForm_toH10]
    have ha : Differentiable ℝ a.toFun :=
      (a.contDiff.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).differentiable one_ne_zero
    have hb : Differentiable ℝ b.toFun :=
      (b.contDiff.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).differentiable one_ne_zero
    exact SobolevTrace.slabForm_reflect E l ha hb

/-- Vertical reflection maps an end lifting at `0` for `O` to an end lifting at `l` for
`reflectSlab l O`, and vice versa. -/
theorem isEndLifting_reflect_zero {k : ℕ} {l : ℝ} {O : Set (SlabPoint k)}
    {f : Euc k → ℝ} {η : SlabPoint k → ℝ} (hη : IsEndLifting k l O 0 f η) :
    IsEndLifting k l (reflectSlab l O) l f (fun p => η (l - p.1, p.2)) := by
  rcases hη with ⟨hcd, hcs, hsupp, h0, hl', hdist⟩
  let φ : SlabPoint k ≃ₜ SlabPoint k :=
    { toFun := fun p => (l - p.1, p.2)
      invFun := fun p => (l - p.1, p.2)
      left_inv := fun ⟨t, y⟩ => by simp
      right_inv := fun ⟨t, y⟩ => by simp
      continuous_toFun := (continuous_const.sub continuous_fst).prodMk continuous_snd
      continuous_invFun := (continuous_const.sub continuous_fst).prodMk continuous_snd }
  have hpre : ∀ p ∈ tsupport (fun q : SlabPoint k => η (l - q.1, q.2)),
      (l - p.1, p.2) ∈ tsupport η := by
    intro p hp
    have hsub : Function.support (fun q : SlabPoint k => η (l - q.1, q.2)) ⊆
        (fun q : SlabPoint k => (l - q.1, q.2)) ⁻¹' Function.support η := fun _ h => h
    exact closure_minimal (hsub.trans (preimage_mono subset_closure))
      ((isClosed_tsupport η).preimage φ.continuous) hp
  refine ⟨hcd.comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd),
    hcs.comp_homeomorph φ, ?_, ?_, ?_, ?_⟩
  · intro p hp
    exact hsupp (hpre p hp)
  · intro y; simpa using h0 y
  · intro y; simpa using hl' y
  · intro p hp
    have h1 := hdist (l - p.1, p.2) (hpre p hp)
    simpa [abs_sub_comm] using h1

theorem isEndLifting_reflect_top {k : ℕ} {l : ℝ} {O : Set (SlabPoint k)}
    {g : Euc k → ℝ} {η : SlabPoint k → ℝ} (hη : IsEndLifting k l O l g η) :
    IsEndLifting k l (reflectSlab l O) 0 g (fun p => η (l - p.1, p.2)) := by
  rcases hη with ⟨hcd, hcs, hsupp, hl', h0, hdist⟩
  let φ : SlabPoint k ≃ₜ SlabPoint k :=
    { toFun := fun p => (l - p.1, p.2)
      invFun := fun p => (l - p.1, p.2)
      left_inv := fun ⟨t, y⟩ => by simp
      right_inv := fun ⟨t, y⟩ => by simp
      continuous_toFun := (continuous_const.sub continuous_fst).prodMk continuous_snd
      continuous_invFun := (continuous_const.sub continuous_fst).prodMk continuous_snd }
  have hpre : ∀ p ∈ tsupport (fun q : SlabPoint k => η (l - q.1, q.2)),
      (l - p.1, p.2) ∈ tsupport η := by
    intro p hp
    have hsub : Function.support (fun q : SlabPoint k => η (l - q.1, q.2)) ⊆
        (fun q : SlabPoint k => (l - q.1, q.2)) ⁻¹' Function.support η := fun _ h => h
    exact closure_minimal (hsub.trans (preimage_mono subset_closure))
      ((isClosed_tsupport η).preimage φ.continuous) hp
  refine ⟨hcd.comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd),
    hcs.comp_homeomorph φ, ?_, ?_, ?_, ?_⟩
  · intro p hp
    exact hsupp (hpre p hp)
  · intro y; simpa using hl' y
  · intro y; simpa using h0 y
  · intro p hp
    have h1 := hdist (l - p.1, p.2) (hpre p hp)
    simpa [sub_zero, abs_neg] using h1

/-- Reflection preserves Dirichlet corrections: if `u` is the Dirichlet correction for `η` on `O`,
then `reflectH10CLM l O u` is the Dirichlet correction for `η ∘ reflect` on `reflectSlab l O`. -/
theorem isDirichletCorrection_reflect {k : ℕ} {E l : ℝ} {O : Set (SlabPoint k)}
    {η : SlabPoint k → ℝ} (hη_cd : ContDiff ℝ (∞ : WithTop ℕ∞) η)
    {u : H10Space k l O} (hu : IsDirichletCorrection k E l O η u) :
    IsDirichletCorrection k E l (reflectSlab l O) (fun p => η (l - p.1, p.2))
      (reflectH10CLM l O u) := by
  intro v
  have hrev_eq : reflectSlab l (reflectSlab l O) = O := by
    ext ⟨t, y⟩; simp [reflectSlab]
  let v' : SlabTestFn k (slabInterior l O) :=
    { toFun := fun p => v.toFun (l - p.1, p.2)
      contDiff := (SobolevTrace.reflectTestFn l (reflectSlab l O) v).contDiff
      hasCompactSupport := (SobolevTrace.reflectTestFn l (reflectSlab l O) v).hasCompactSupport
      tsupport_subset := by
        simpa [SobolevTrace.reflectTestFn, hrev_eq] using
          (SobolevTrace.reflectTestFn l (reflectSlab l O) v).tsupport_subset }
  have hv_refl : SobolevTrace.reflectTestFn l O v' = v := by
    ext ⟨t, y⟩; simp [SobolevTrace.reflectTestFn, v']
  have h1 : toH10 v = reflectH10CLM l O (toH10 v') := by
    rw [reflectH10CLM_toH10, hv_refl]
  rw [h1, energyForm_reflectH10, hu v']
  congr 1
  have hv_diff : Differentiable ℝ v.toFun :=
    (v.contDiff.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).differentiable one_ne_zero
  have hη_diff : Differentiable ℝ η :=
    (hη_cd.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).differentiable one_ne_zero
  have href := SobolevTrace.slabForm_reflect E l hv_diff hη_diff
  -- Note: slabForm E (v ∘ r) (η ∘ r) = slabForm E v η; apply with η ∘ r instead!
  have hηr_diff : Differentiable ℝ (fun p : SlabPoint k => η (l - p.1, p.2)) :=
    (hη_cd.comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd) |>.of_le
      (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)).differentiable one_ne_zero
  have href2 := SobolevTrace.slabForm_reflect E l hv_diff hηr_diff
  have hηrr : (fun p : SlabPoint k => η (l - (l - p.1), p.2)) = η := by
    ext ⟨t, y⟩; simp
  simpa [v', hηrr] using href2

/-- **Exact Adjoint Symmetry of the Weak Transmission Pairing (Lemma 2.1 adjoint assertion)**:
if `T` is a transmission operator for `O` and `T_rev` is a transmission operator for
`reflectSlab l O`, then `⟪g, T f⟫ = ⟪f, T_rev g⟫` for all smooth compactly supported `f, g`!
Hence `T_rev = T^*`! -/
theorem transmission_adjoint_pairing {k : ℕ} {E l : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) {O : Set (SlabPoint k)} (hO : IsOpen O)
    {T : L2Section k (sectionAt O 0) →L[ℝ] L2Section k (sectionAt O l)}
    (hT : IsTransmissionOperator k E l O T)
    {Trev : L2Section k (sectionAt (reflectSlab l O) 0) →L[ℝ]
      L2Section k (sectionAt (reflectSlab l O) l)}
    (hTrev : IsTransmissionOperator k E l (reflectSlab l O) Trev)
    (f : TestFnPlane k (sectionAt O 0)) (g : TestFnPlane k (sectionAt O l)) :
    ⟪toL2Section g, T (toL2Section f)⟫ =
      ⟪toL2Section (⟨f.toFun, f.contDiff, f.hasCompactSupport, by
          intro y hy; simpa [sectionAt, reflectSlab] using f.tsupport_subset hy⟩ :
          TestFnPlane k (sectionAt (reflectSlab l O) l)),
        Trev (toL2Section (⟨g.toFun, g.contDiff, g.hasCompactSupport, by
          intro y hy; simpa [sectionAt, reflectSlab] using g.tsupport_subset hy⟩ :
          TestFnPlane k (sectionAt (reflectSlab l O) 0)))⟫ := by
  obtain ⟨η₀, hη₀⟩ := SobolevTrace.exists_endLifting hl (Or.inl rfl) hO f
  obtain ⟨ηₗ, hηₗ⟩ := SobolevTrace.exists_endLifting hl (Or.inr rfl) hO g
  let η₀' : SlabTestFn k O := ⟨η₀, hη₀.1, hη₀.2.1, hη₀.2.2.1⟩
  let ηₗ' : SlabTestFn k O := ⟨ηₗ, hηₗ.1, hηₗ.2.1, hηₗ.2.2.1⟩
  let u₀ := SobolevTrace.dirichletCorrOf hl hE η₀'
  let uₗ := SobolevTrace.dirichletCorrOf hl hE ηₗ'
  have hu₀ : IsDirichletCorrection k E l O η₀ u₀ := SobolevTrace.dirichletCorrOf_spec hl hE η₀'
  have huₗ : IsDirichletCorrection k E l O ηₗ uₗ := SobolevTrace.dirichletCorrOf_spec hl hE ηₗ'
  rw [hT f g η₀ ηₗ u₀ uₗ hη₀ hηₗ hu₀ huₗ]
  have hη₀r := isEndLifting_reflect_zero hη₀
  have hηₗr := isEndLifting_reflect_top hηₗ
  have hu₀r := isDirichletCorrection_reflect hη₀.1 hu₀
  have huₗr := isDirichletCorrection_reflect hηₗ.1 huₗ
  rw [hTrev _ _ _ _ _ _ hηₗr hη₀r huₗr hu₀r, energyForm_reflectH10, SobolevSlab.energyForm_symm]

end SlabTransmission.LiftingAndSymmetry
end
