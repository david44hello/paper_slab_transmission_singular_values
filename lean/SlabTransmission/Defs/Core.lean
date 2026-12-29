-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Algebra.Support

@[expose] public section

open MeasureTheory Set Filter Topology Classical
open scoped ENNReal ContDiff RealInnerProductSpace

noncomputable section

namespace SlabTransmission

/-! ## 1. Slab geometry, sections, and area profiles -/

/-- Horizontal Euclidean space `ℝ^k`. -/
abbrev Euc (k : ℕ) : Type := EuclideanSpace ℝ (Fin k)

/-- Ambient slab space `ℝ × ℝ^k` with coordinates `(t, y)`. -/
abbrev SlabPoint (k : ℕ) : Type := ℝ × Euc k

/-- `O ⊂ ℝ × ℝ^k` is an open set whose intersection with `[0, l] × ℝ^k` is bounded. -/
def IsBoundedOpenSlab (k : ℕ) (l : ℝ) (O : Set (SlabPoint k)) : Prop :=
  IsOpen O ∧ Bornology.IsBounded (O ∩ (Set.Icc 0 l ×ˢ (Set.univ : Set (Euc k))))

/-- The open interior slab `G = O ∩ ({0 < t < l} × ℝ^k)`. -/
def slabInterior {k : ℕ} (l : ℝ) (O : Set (SlabPoint k)) : Set (SlabPoint k) :=
  O ∩ (Set.Ioo 0 l ×ˢ (Set.univ : Set (Euc k)))

/-- The horizontal section `S_t = {y ∈ ℝ^k : (t, y) ∈ O}` at height `t`. -/
def sectionAt {k : ℕ} (O : Set (SlabPoint k)) (t : ℝ) : Set (Euc k) :=
  {y : Euc k | (t, y) ∈ O}

/-- The `k`-dimensional Lebesgue measure `A(t) = |S_t|` of the section at height `t`. -/
def sectionArea {k : ℕ} (O : Set (SlabPoint k)) (t : ℝ) : ℝ :=
  (volume (sectionAt O t)).toReal

/-- Essential supremum `A_* = ess sup_{0 < t < l} A(t)` of the intervening cross-section areas. -/
def essSupArea {k : ℕ} (l : ℝ) (O : Set (SlabPoint k)) : ℝ :=
  (essSup (fun t : ℝ => volume (sectionAt O t)) (volume.restrict (Set.Ioo 0 l))).toReal

/-- Volume `ω_k` of the open unit ball in `ℝ^k`. -/
def unitBallVol (k : ℕ) : ℝ :=
  (volume (Metric.ball (0 : Euc k) 1)).toReal

/-- Phase-space constant `L_k = ω_k / (2π)^k`. -/
def weylBallConst (k : ℕ) : ℝ :=
  unitBallVol k / (2 * Real.pi) ^ k

/-- Vertical reflection of a slab `O` across the mid-height `t = l / 2`: `(t, y) ↦ (l - t, y)`. -/
def reflectSlab {k : ℕ} (l : ℝ) (O : Set (SlabPoint k)) : Set (SlabPoint k) :=
  {p : SlabPoint k | (l - p.1, p.2) ∈ O}

/-! ## 2. Free-slab symbols, area-profile function `P(s)`, and free kernel `K_a` -/

/-- Free-slab transmission multiplier `g_a(r)`:
`z / sin(a z)` for `r² < E` (`z = √(E - r²)`), `1 / a` for `r² = E`,
and `u / sinh(a u)` for `r² > E` (`u = √(r² - E)`). -/
def gFunc (E a r : ℝ) : ℝ :=
  if r ^ 2 < E then
    let z := Real.sqrt (E - r ^ 2)
    z / Real.sin (a * z)
  else if r ^ 2 = E then
    1 / a
  else
    let u := Real.sqrt (r ^ 2 - E)
    u / Real.sinh (a * u)

/-- Free-slab Dirichlet-to-Neumann symbol `d_a(r)`:
`z cot(a z)` for `r² < E`, `1 / a` for `r² = E`, and `u coth(a u)` for `r² > E`. -/
def dFunc (E a r : ℝ) : ℝ :=
  if r ^ 2 < E then
    let z := Real.sqrt (E - r ^ 2)
    z * (Real.cos (a * z) / Real.sin (a * z))
  else if r ^ 2 = E then
    1 / a
  else
    let u := Real.sqrt (r ^ 2 - E)
    u * (Real.cosh (a * u) / Real.sinh (a * u))

/-- Free-slab energy shift `h_a(r) = d_a(r) - d_a(0)`. -/
def hFunc (E a r : ℝ) : ℝ :=
  dFunc E a r - dFunc E a 0

/-- Extended nonnegative energy shift `h_a(r) ∈ [0, ∞]`, with `h_a(+∞) = +∞`. -/
def hFuncExt (E a : ℝ) (r : ℝ≥0∞) : ℝ≥0∞ :=
  if r = ⊤ then ⊤ else ENNReal.ofReal (hFunc E a r.toReal)

/-- Effective frequency-ball radius `r(t, s) = (s / (L_k A(t)))^{1/k}` in `[0, ∞]`,
with `r(t, s) = +∞` when `A(t) = 0`. -/
def radiusProfile (k : ℕ) (O : Set (SlabPoint k)) (s t : ℝ) : ℝ≥0∞ :=
  if sectionArea O t = 0 then ⊤
  else ENNReal.ofReal ((s / (weylBallConst k * sectionArea O t)) ^ (1 / (k : ℝ)))

/-- Integrated energy-shift exponent `∫_0^l h_{l - t}(r(t, s)) dt ∈ [0, ∞]`. -/
def profileExponent (k : ℕ) (E l : ℝ) (O : Set (SlabPoint k)) (s : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Set.Ioo 0 l, hFuncExt E (l - t) (radiusProfile k O s t)

/-- Area-profile bound function `P(s) = g_l(0) exp(-∫_0^l h_{l-t}(r(t, s)) dt)`,
with `P(s) = 0` when the exponent is `+∞`. -/
def profileP (k : ℕ) (E l : ℝ) (O : Set (SlabPoint k)) (s : ℝ) : ℝ :=
  let I := profileExponent k E l O s
  if I = ⊤ then 0 else gFunc E l 0 * Real.exp (-I.toReal)

/-- Extended-real integral `∫_0^N log P(s) ds = N log g_l(0) - ∫_0^N ∫_0^l h_{l-t}(r(t, s)) dt ds`
in `[-∞, ∞)`, taking `⊥` (`-∞`) whenever the double `lintegral` diverges. -/
def intLogProfileP (k : ℕ) (E l : ℝ) (O : Set (SlabPoint k)) (N : ℕ) : EReal :=
  let J := ∫⁻ s in Set.Ioo (0 : ℝ) (N : ℝ), profileExponent k E l O s
  if J = ⊤ then ⊥ else (((N : ℝ) * Real.log (gFunc E l 0) - J.toReal : ℝ) : EReal)

/-- Constant-area benchmark integral `∫_0^N log g_l((s / (L_k A_*))^{1/k}) ds` in `[-∞, ∞)`,
taking `⊥` (`-∞`) when `A_* ≤ 0`. -/
def intLogConstProfile (k : ℕ) (E l : ℝ) (Astar : ℝ) (N : ℕ) : EReal :=
  if Astar ≤ 0 then ⊥
  else ((∫ s in Set.Ioo (0 : ℝ) (N : ℝ),
    Real.log (gFunc E l ((s / (weylBallConst k * Astar)) ^ (1 / (k : ℝ)))) : ℝ) : EReal)

/-- Free-slab transmission kernel `K_a(y) = (2π)^{-k} ∫_{ℝ^k} cos(y · ξ) g_a(|ξ|) dξ`
(equal to `(2π)^{-k} ∫ e^{i y · ξ} g_a(|ξ|) dξ` since `g_a(|ξ|)` is radial). -/
def freeKernel (k : ℕ) (E a : ℝ) (y : Euc k) : ℝ :=
  (2 * Real.pi) ^ (-(k : ℝ)) * ∫ ξ : Euc k, Real.cos (⟪y, ξ⟫) * gFunc E a ‖ξ‖

/-- Free-slab Schatten power constant `(2π)^{-k} ∫_{ℝ^k} g_l(|ξ|)^q dξ`. -/
def freeSchattenConst (k : ℕ) (E l q : ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(k : ℝ)) * ∫ ξ : Euc k, (gFunc E l ‖ξ‖) ^ q

/-! ## 3. Test functions, Sobolev space `H¹₀(G)`, and the energy form `Q` -/

/-- Vertical partial derivative `∂_t u(t, y)`. -/
def pdT {k : ℕ} (u : SlabPoint k → ℝ) (p : SlabPoint k) : ℝ :=
  fderiv ℝ u p (1, 0)

/-- Horizontal partial derivative `∂_{y_i} u(t, y)`. -/
def pdY {k : ℕ} (i : Fin k) (u : SlabPoint k → ℝ) (p : SlabPoint k) : ℝ :=
  fderiv ℝ u p (0, EuclideanSpace.single i 1)

/-- Pointwise gradient inner product `∇u(p) · ∇v(p)`. -/
def gradInner {k : ℕ} (u v : SlabPoint k → ℝ) (p : SlabPoint k) : ℝ :=
  pdT u p * pdT v p + ∑ i : Fin k, pdY i u p * pdY i v p

/-- Pointwise squared gradient norm `|∇u(p)|²`. -/
def gradSq {k : ℕ} (u : SlabPoint k → ℝ) (p : SlabPoint k) : ℝ :=
  gradInner u u p

/-- `H¹` inner product `∫ (∇u · ∇v + u v)` on smooth compactly supported functions. -/
def h1Inner {k : ℕ} (u v : SlabPoint k → ℝ) : ℝ :=
  ∫ p : SlabPoint k, (gradInner u v p + u p * v p)

/-- Bilinear energy form `Q(u, v) = ∫ (∇u · ∇v - E u v)` on smooth compactly supported functions. -/
def slabForm {k : ℕ} (E : ℝ) (u v : SlabPoint k → ℝ) : ℝ :=
  ∫ p : SlabPoint k, (gradInner u v p - E * (u p * v p))

/-- Smooth compactly supported real test functions `C_c^∞(U; ℝ)` on an open set `U ⊂ ℝ × ℝ^k`,
bundled as a dedicated type so its `H¹` norm topology has no diamond with pointwise convergence.
Uses `ContDiff ℝ ∞` (smooth), never `ContDiff ℝ ⊤` (analytic). -/
structure SlabTestFn (k : ℕ) (U : Set (SlabPoint k)) where
  toFun : SlabPoint k → ℝ
  contDiff : ContDiff ℝ (∞ : WithTop ℕ∞) toFun
  hasCompactSupport : HasCompactSupport toFun
  tsupport_subset : tsupport toFun ⊆ U

@[ext] lemma SlabTestFn.ext {k : ℕ} {U : Set (SlabPoint k)} {u v : SlabTestFn k U}
    (h : u.toFun = v.toFun) : u = v := by
  cases u; cases v; simp only [SlabTestFn.mk.injEq]; exact h

/-- Smooth compactly supported real test functions `C_c^∞(S; ℝ)` on a horizontal section `S ⊂ ℝ^k`. -/
structure TestFnPlane (k : ℕ) (S : Set (Euc k)) where
  toFun : Euc k → ℝ
  contDiff : ContDiff ℝ (∞ : WithTop ℕ∞) toFun
  hasCompactSupport : HasCompactSupport toFun
  tsupport_subset : tsupport toFun ⊆ S

@[ext] lemma TestFnPlane.ext {k : ℕ} {S : Set (Euc k)} {u v : TestFnPlane k S}
    (h : u.toFun = v.toFun) : u = v := by
  cases u; cases v; simp only [TestFnPlane.mk.injEq]; exact h

instance {k : ℕ} {U : Set (SlabPoint k)} : Zero (SlabTestFn k U) :=
  ⟨⟨0, contDiff_const, HasCompactSupport.zero, by simp⟩⟩

instance {k : ℕ} {U : Set (SlabPoint k)} : Add (SlabTestFn k U) :=
  ⟨fun u v => ⟨u.toFun + v.toFun, u.contDiff.add v.contDiff,
    u.hasCompactSupport.add v.hasCompactSupport,
    (tsupport_add _ _).trans (Set.union_subset u.tsupport_subset v.tsupport_subset)⟩⟩

instance {k : ℕ} {U : Set (SlabPoint k)} : Neg (SlabTestFn k U) :=
  ⟨fun u => ⟨-u.toFun, u.contDiff.neg, u.hasCompactSupport.neg,
    by simpa [tsupport_neg] using u.tsupport_subset⟩⟩

instance {k : ℕ} {U : Set (SlabPoint k)} : Sub (SlabTestFn k U) :=
  ⟨fun u v => u + (-v)⟩

instance {k : ℕ} {U : Set (SlabPoint k)} : SMul ℝ (SlabTestFn k U) :=
  ⟨fun c u => ⟨c • u.toFun, contDiff_const.smul u.contDiff,
    u.hasCompactSupport.smul_left (f := fun _ => c),
    (tsupport_smul_subset_right (fun _ => c) _).trans u.tsupport_subset⟩⟩

@[simp] lemma slabTestFn_toFun_zero {k : ℕ} {U : Set (SlabPoint k)} :
    (0 : SlabTestFn k U).toFun = 0 := rfl

@[simp] lemma slabTestFn_toFun_add {k : ℕ} {U : Set (SlabPoint k)} (u v : SlabTestFn k U) :
    (u + v).toFun = u.toFun + v.toFun := rfl

@[simp] lemma slabTestFn_toFun_neg {k : ℕ} {U : Set (SlabPoint k)} (u : SlabTestFn k U) :
    (-u).toFun = -u.toFun := rfl

@[simp] lemma slabTestFn_toFun_smul {k : ℕ} {U : Set (SlabPoint k)} (c : ℝ) (u : SlabTestFn k U) :
    (c • u).toFun = c • u.toFun := rfl

instance {k : ℕ} {U : Set (SlabPoint k)} : AddCommGroup (SlabTestFn k U) where
  add_assoc a b c := by ext p; exact add_assoc _ _ _
  zero_add a := by ext p; exact zero_add _
  add_zero a := by ext p; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext p; exact neg_add_cancel _
  add_comm a b := by ext p; exact add_comm _ _
  sub_eq_add_neg _ _ := rfl

instance {k : ℕ} {U : Set (SlabPoint k)} : Module ℝ (SlabTestFn k U) where
  one_smul a := by ext p; exact one_mul _
  mul_smul c d a := by ext p; exact mul_assoc _ _ _
  smul_zero c := by ext p; simp [mul_zero]
  smul_add c a b := by ext p; simp [mul_add]
  add_smul c d a := by ext p; simp [add_mul]
  zero_smul a := by ext p; simp [zero_mul]

lemma slabTestFn_contDiff_one {k : ℕ} {U : Set (SlabPoint k)} (u : SlabTestFn k U) :
    ContDiff ℝ (1 : WithTop ℕ∞) u.toFun :=
  u.contDiff.of_le (show (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) by simp)

lemma slabTestFn_continuous_pdT {k : ℕ} {U : Set (SlabPoint k)} (u : SlabTestFn k U) :
    Continuous (pdT u.toFun) :=
  ((slabTestFn_contDiff_one u).continuous_fderiv one_ne_zero).clm_apply continuous_const

lemma slabTestFn_continuous_pdY {k : ℕ} {U : Set (SlabPoint k)}
    (i : Fin k) (u : SlabTestFn k U) : Continuous (pdY i u.toFun) :=
  ((slabTestFn_contDiff_one u).continuous_fderiv one_ne_zero).clm_apply continuous_const

lemma slabTestFn_hasCompactSupport_pdT {k : ℕ} {U : Set (SlabPoint k)}
    (u : SlabTestFn k U) : HasCompactSupport (pdT u.toFun) :=
  HasCompactSupport.comp_left (u.hasCompactSupport.fderiv ℝ)
    (g := fun L : SlabPoint k →L[ℝ] ℝ => L (1, 0)) rfl

lemma slabTestFn_hasCompactSupport_pdY {k : ℕ} {U : Set (SlabPoint k)}
    (i : Fin k) (u : SlabTestFn k U) : HasCompactSupport (pdY i u.toFun) :=
  HasCompactSupport.comp_left (u.hasCompactSupport.fderiv ℝ)
    (g := fun L : SlabPoint k →L[ℝ] ℝ => L (0, EuclideanSpace.single i 1)) rfl

lemma slabTestFn_integrable_gradInner {k : ℕ} {U : Set (SlabPoint k)}
    (u v : SlabTestFn k U) : Integrable (gradInner u.toFun v.toFun) := by
  refine ((slabTestFn_continuous_pdT u).mul (slabTestFn_continuous_pdT v)).integrable_of_hasCompactSupport
    ((slabTestFn_hasCompactSupport_pdT u).mul_right) |>.add ?_
  have hsum : ∀ s : Finset (Fin k),
      Integrable (fun p => ∑ i ∈ s, pdY i u.toFun p * pdY i v.toFun p) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have hterm : Integrable (fun p => pdY a u.toFun p * pdY a v.toFun p) :=
        ((slabTestFn_continuous_pdY a u).mul (slabTestFn_continuous_pdY a v)).integrable_of_hasCompactSupport
          ((slabTestFn_hasCompactSupport_pdY a u).mul_right)
      exact (hterm.add ih).congr (.of_forall fun p => by simp [Finset.sum_insert ha])
  exact hsum Finset.univ

lemma slabTestFn_integrable_mul {k : ℕ} {U : Set (SlabPoint k)}
    (u v : SlabTestFn k U) : Integrable (fun p => u.toFun p * v.toFun p) :=
  (u.contDiff.continuous.mul v.contDiff.continuous).integrable_of_hasCompactSupport
    (u.hasCompactSupport.mul_right)

lemma slabTestFn_integrable_h1 {k : ℕ} {U : Set (SlabPoint k)}
    (u v : SlabTestFn k U) :
    Integrable (fun p => gradInner u.toFun v.toFun p + u.toFun p * v.toFun p) :=
  (slabTestFn_integrable_gradInner u v).add (slabTestFn_integrable_mul u v)

lemma slabTestFn_integrable_slabForm {k : ℕ} {U : Set (SlabPoint k)}
    (E : ℝ) (u v : SlabTestFn k U) :
    Integrable (fun p => gradInner u.toFun v.toFun p - E * (u.toFun p * v.toFun p)) :=
  (slabTestFn_integrable_gradInner u v).sub ((slabTestFn_integrable_mul u v).const_mul E)

lemma pdT_add_test {k : ℕ} {U : Set (SlabPoint k)} (u v : SlabTestFn k U)
    (p : SlabPoint k) : pdT (u + v).toFun p = pdT u.toFun p + pdT v.toFun p := by
  have hu : DifferentiableAt ℝ u.toFun p := (slabTestFn_contDiff_one u).differentiable one_ne_zero p
  have hv : DifferentiableAt ℝ v.toFun p := (slabTestFn_contDiff_one v).differentiable one_ne_zero p
  change fderiv ℝ (u.toFun + v.toFun) p (1, 0) = _
  rw [fderiv_add hu hv]; rfl

lemma pdY_add_test {k : ℕ} {U : Set (SlabPoint k)} (i : Fin k) (u v : SlabTestFn k U)
    (p : SlabPoint k) : pdY i (u + v).toFun p = pdY i u.toFun p + pdY i v.toFun p := by
  have hu : DifferentiableAt ℝ u.toFun p := (slabTestFn_contDiff_one u).differentiable one_ne_zero p
  have hv : DifferentiableAt ℝ v.toFun p := (slabTestFn_contDiff_one v).differentiable one_ne_zero p
  change fderiv ℝ (u.toFun + v.toFun) p (0, EuclideanSpace.single i 1) = _
  rw [fderiv_add hu hv]; rfl

lemma pdT_smul_test {k : ℕ} {U : Set (SlabPoint k)} (c : ℝ) (u : SlabTestFn k U)
    (p : SlabPoint k) : pdT (c • u).toFun p = c * pdT u.toFun p := by
  have hu : DifferentiableAt ℝ u.toFun p := (slabTestFn_contDiff_one u).differentiable one_ne_zero p
  change fderiv ℝ (c • u.toFun) p (1, 0) = _
  rw [fderiv_const_smul hu]; rfl

lemma pdY_smul_test {k : ℕ} {U : Set (SlabPoint k)} (i : Fin k) (c : ℝ)
    (u : SlabTestFn k U) (p : SlabPoint k) : pdY i (c • u).toFun p = c * pdY i u.toFun p := by
  have hu : DifferentiableAt ℝ u.toFun p := (slabTestFn_contDiff_one u).differentiable one_ne_zero p
  change fderiv ℝ (c • u.toFun) p (0, EuclideanSpace.single i 1) = _
  rw [fderiv_const_smul hu]; rfl

lemma gradInner_nonneg {k : ℕ} (u : SlabPoint k → ℝ) (p : SlabPoint k) :
    0 ≤ gradInner u u p :=
  add_nonneg (mul_self_nonneg _) (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)

lemma slabTestFnCore_definite {k : ℕ} {U : Set (SlabPoint k)} (u : SlabTestFn k U)
    (hu : h1Inner u.toFun u.toFun = 0) : u = 0 := by
  have hcont : Continuous (fun p => gradInner u.toFun u.toFun p + u.toFun p * u.toFun p) := by
    have hsum : Continuous (fun p => ∑ i : Fin k, pdY i u.toFun p * pdY i u.toFun p) := by
      have h : ∀ s : Finset (Fin k),
          Continuous (fun p => ∑ i ∈ s, pdY i u.toFun p * pdY i u.toFun p) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa only [Finset.sum_empty] using (continuous_const : Continuous fun _ : SlabPoint k => (0 : ℝ))
        | @insert a s ha ih =>
          have h1 : Continuous (fun p => pdY a u.toFun p * pdY a u.toFun p) :=
            (slabTestFn_continuous_pdY a u).mul (slabTestFn_continuous_pdY a u)
          convert h1.add ih using 1
          ext p; rw [Pi.add_apply, Finset.sum_insert ha]
      exact h Finset.univ
    exact (((slabTestFn_continuous_pdT u).mul (slabTestFn_continuous_pdT u)).add hsum).add
      (u.contDiff.continuous.mul u.contDiff.continuous)
  have hnn : ∀ p, 0 ≤ gradInner u.toFun u.toFun p + u.toFun p * u.toFun p := fun p =>
    add_nonneg (gradInner_nonneg u.toFun p) (mul_self_nonneg _)
  have hae : (fun p => gradInner u.toFun u.toFun p + u.toFun p * u.toFun p) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg hnn (slabTestFn_integrable_h1 u u)).mp hu
  have hzero : (fun p => gradInner u.toFun u.toFun p + u.toFun p * u.toFun p) = 0 :=
    hcont.ae_eq_iff_eq volume continuous_const |>.mp hae
  ext p
  have hp : gradInner u.toFun u.toFun p + u.toFun p * u.toFun p = 0 := congr_fun hzero p
  have h1 : 0 ≤ gradInner u.toFun u.toFun p := gradInner_nonneg u.toFun p
  have h2 : 0 ≤ u.toFun p * u.toFun p := mul_self_nonneg _
  have hu2 : u.toFun p * u.toFun p = 0 := by linarith
  exact mul_self_eq_zero.mp hu2

/-- Core `H¹` inner product structure on `SlabTestFn k U`. -/
@[instance_reducible]
def slabTestFnCore (k : ℕ) (U : Set (SlabPoint k)) :
    InnerProductSpace.Core ℝ (SlabTestFn k U) where
  inner u v := h1Inner u.toFun v.toFun
  conj_inner_symm u v := by
    simp only [h1Inner, gradInner, RCLike.conj_to_real]
    congr 1; ext p
    have h1 : pdT v.toFun p * pdT u.toFun p = pdT u.toFun p * pdT v.toFun p := mul_comm _ _
    have h2 : ∑ i : Fin k, pdY i v.toFun p * pdY i u.toFun p =
        ∑ i : Fin k, pdY i u.toFun p * pdY i v.toFun p :=
      Finset.sum_congr rfl fun i _ => mul_comm _ _
    have h3 : v.toFun p * u.toFun p = u.toFun p * v.toFun p := mul_comm _ _
    rw [h1, h2, h3]
  re_inner_nonneg u := by
    simp only [h1Inner, RCLike.re_to_real]
    exact integral_nonneg fun p => add_nonneg (gradInner_nonneg u.toFun p) (mul_self_nonneg _)
  definite u hu := slabTestFnCore_definite u hu
  add_left u v w := by
    simp only [h1Inner]
    rw [← integral_add (slabTestFn_integrable_h1 u w) (slabTestFn_integrable_h1 v w)]
    congr 1; ext p
    simp only [gradInner]
    rw [pdT_add_test]
    have hsum : ∑ i : Fin k, pdY i (u + v).toFun p * pdY i w.toFun p =
        (∑ i : Fin k, pdY i u.toFun p * pdY i w.toFun p) +
        ∑ i : Fin k, pdY i v.toFun p * pdY i w.toFun p := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [pdY_add_test, add_mul]
    rw [hsum]
    change (pdT u.toFun p + pdT v.toFun p) * pdT w.toFun p + _ +
      (u.toFun p + v.toFun p) * w.toFun p = _
    ring
  smul_left u v c := by
    simp only [h1Inner, RCLike.conj_to_real]
    rw [← integral_const_mul]
    congr 1; ext p
    simp only [gradInner]
    rw [pdT_smul_test]
    have hsum : ∑ i : Fin k, pdY i (c • u).toFun p * pdY i v.toFun p =
        c * ∑ i : Fin k, pdY i u.toFun p * pdY i v.toFun p := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [pdY_smul_test]; ring
    rw [hsum]
    change c * pdT u.toFun p * pdT v.toFun p + _ + (c * u.toFun p) * v.toFun p = _
    ring

instance slabTestFnNormedAddCommGroup (k : ℕ) (U : Set (SlabPoint k)) :
    NormedAddCommGroup (SlabTestFn k U) :=
  (slabTestFnCore k U).toNormedAddCommGroup

instance slabTestFnInnerProductSpace (k : ℕ) (U : Set (SlabPoint k)) :
    InnerProductSpace ℝ (SlabTestFn k U) :=
  InnerProductSpace.ofCore (slabTestFnCore k U).toCore

/-- The Sobolev Hilbert space `H¹₀(G)` defined as the `H¹`-completion of `C_c^∞(G)`. -/
abbrev H10Space (k : ℕ) (l : ℝ) (O : Set (SlabPoint k)) : Type :=
  UniformSpace.Completion (SlabTestFn k (slabInterior l O))

/-- Canonical dense isometric embedding `C_c^∞(G) ↪ H¹₀(G)`. -/
def toH10 {k : ℕ} {l : ℝ} {O : Set (SlabPoint k)}
    (u : SlabTestFn k (slabInterior l O)) : H10Space k l O :=
  (u : H10Space k l O)

lemma slabTestFn_norm_sq {k : ℕ} {U : Set (SlabPoint k)} (u : SlabTestFn k U) :
    ‖u‖ ^ 2 = h1Inner u.toFun u.toFun := by
  rw [← real_inner_self_eq_norm_sq]; rfl

lemma abs_slabForm_le {k : ℕ} {U : Set (SlabPoint k)} (E : ℝ) (u v : SlabTestFn k U) :
    |slabForm E u.toFun v.toFun| ≤ (1 + |E|) * ‖u‖ * ‖v‖ := by
  have hpoint : ∀ p : SlabPoint k,
      |gradInner u.toFun v.toFun p - E * (u.toFun p * v.toFun p)| ≤
        (1 + |E|) * (Real.sqrt (gradInner u.toFun u.toFun p + u.toFun p * u.toFun p) *
          Real.sqrt (gradInner v.toFun v.toFun p + v.toFun p * v.toFun p)) := by
    intro p
    have hcs1 : |gradInner u.toFun v.toFun p| ≤
        Real.sqrt (gradInner u.toFun u.toFun p) * Real.sqrt (gradInner v.toFun v.toFun p) := by
      have h1 : (gradInner u.toFun v.toFun p) ^ 2 ≤
          gradInner u.toFun u.toFun p * gradInner v.toFun v.toFun p := by
        let a : Fin (k + 1) → ℝ := Fin.cons (pdT u.toFun p) (fun i => pdY i u.toFun p)
        let b : Fin (k + 1) → ℝ := Fin.cons (pdT v.toFun p) (fun i => pdY i v.toFun p)
        have hsum := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (k + 1))) a b
        simpa [a, b, gradInner, Fin.sum_univ_succ, sq] using hsum
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (gradInner_nonneg u.toFun p)]
      exact Real.sqrt_le_sqrt h1
    have hle1 : Real.sqrt (gradInner u.toFun u.toFun p) ≤
        Real.sqrt (gradInner u.toFun u.toFun p + u.toFun p * u.toFun p) :=
      Real.sqrt_le_sqrt (le_add_of_nonneg_right (mul_self_nonneg _))
    have hle2 : Real.sqrt (gradInner v.toFun v.toFun p) ≤
        Real.sqrt (gradInner v.toFun v.toFun p + v.toFun p * v.toFun p) :=
      Real.sqrt_le_sqrt (le_add_of_nonneg_right (mul_self_nonneg _))
    have hle3 : |u.toFun p| ≤ Real.sqrt (gradInner u.toFun u.toFun p + u.toFun p * u.toFun p) := by
      rw [← Real.sqrt_mul_self_eq_abs]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (gradInner_nonneg u.toFun p))
    have hle4 : |v.toFun p| ≤ Real.sqrt (gradInner v.toFun v.toFun p + v.toFun p * v.toFun p) := by
      rw [← Real.sqrt_mul_self_eq_abs]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (gradInner_nonneg v.toFun p))
    calc |gradInner u.toFun v.toFun p - E * (u.toFun p * v.toFun p)|
        ≤ |gradInner u.toFun v.toFun p| + |E * (u.toFun p * v.toFun p)| := abs_sub _ _
      _ = |gradInner u.toFun v.toFun p| + |E| * (|u.toFun p| * |v.toFun p|) := by
            rw [abs_mul, abs_mul]
      _ ≤ Real.sqrt (gradInner u.toFun u.toFun p + u.toFun p * u.toFun p) *
            Real.sqrt (gradInner v.toFun v.toFun p + v.toFun p * v.toFun p) +
          |E| * (Real.sqrt (gradInner u.toFun u.toFun p + u.toFun p * u.toFun p) *
            Real.sqrt (gradInner v.toFun v.toFun p + v.toFun p * v.toFun p)) := by
          gcongr
          exact hcs1.trans (mul_le_mul hle1 hle2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      _ = (1 + |E|) * (Real.sqrt (gradInner u.toFun u.toFun p + u.toFun p * u.toFun p) *
            Real.sqrt (gradInner v.toFun v.toFun p + v.toFun p * v.toFun p)) := by ring
  by_cases hu : ‖u‖ = 0
  · have hu0 : u = 0 := norm_eq_zero.mp hu
    subst hu0
    simp [slabForm, gradInner, pdT, pdY]
  · by_cases hv : ‖v‖ = 0
    · have hv0 : v = 0 := norm_eq_zero.mp hv
      subst hv0
      simp [slabForm, gradInner, pdT, pdY]
    · have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu)
      have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv)
      have hInt : Integrable (fun p => gradInner u.toFun v.toFun p - E * (u.toFun p * v.toFun p)) :=
        (slabTestFn_integrable_gradInner u v).sub ((slabTestFn_integrable_mul u v).const_mul E)
      have hAMGM : ∀ p : SlabPoint k,
          |gradInner u.toFun v.toFun p - E * (u.toFun p * v.toFun p)| ≤
            ((1 + |E|) / 2) * ((‖v‖ / ‖u‖) * (gradInner u.toFun u.toFun p + u.toFun p * u.toFun p) +
              (‖u‖ / ‖v‖) * (gradInner v.toFun v.toFun p + v.toFun p * v.toFun p)) := by
        intro p
        set a := Real.sqrt (gradInner u.toFun u.toFun p + u.toFun p * u.toFun p)
        set b := Real.sqrt (gradInner v.toFun v.toFun p + v.toFun p * v.toFun p)
        have ha2 : a ^ 2 = gradInner u.toFun u.toFun p + u.toFun p * u.toFun p :=
          Real.sq_sqrt (add_nonneg (gradInner_nonneg u.toFun p) (mul_self_nonneg _))
        have hb2 : b ^ 2 = gradInner v.toFun v.toFun p + v.toFun p * v.toFun p :=
          Real.sq_sqrt (add_nonneg (gradInner_nonneg v.toFun p) (mul_self_nonneg _))
        have hsq : 0 ≤ (Real.sqrt (‖v‖ / ‖u‖) * a - Real.sqrt (‖u‖ / ‖v‖) * b) ^ 2 :=
          sq_nonneg _
        have hcross : Real.sqrt (‖v‖ / ‖u‖) * Real.sqrt (‖u‖ / ‖v‖) = 1 := by
          rw [← Real.sqrt_mul (div_nonneg hv_pos.le hu_pos.le)]
          have : (‖v‖ / ‖u‖) * (‖u‖ / ‖v‖) = 1 := by field_simp
          rw [this, Real.sqrt_one]
        have hab : 2 * (a * b) ≤ (‖v‖ / ‖u‖) * a ^ 2 + (‖u‖ / ‖v‖) * b ^ 2 := by
          have h1 : (Real.sqrt (‖v‖ / ‖u‖) * a) ^ 2 = (‖v‖ / ‖u‖) * a ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (div_nonneg hv_pos.le hu_pos.le)]
          have h2 : (Real.sqrt (‖u‖ / ‖v‖) * b) ^ 2 = (‖u‖ / ‖v‖) * b ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (div_nonneg hu_pos.le hv_pos.le)]
          have h3 : 2 * (Real.sqrt (‖v‖ / ‖u‖) * a) * (Real.sqrt (‖u‖ / ‖v‖) * b) = 2 * (a * b) := by
            calc 2 * (Real.sqrt (‖v‖ / ‖u‖) * a) * (Real.sqrt (‖u‖ / ‖v‖) * b)
                = 2 * (Real.sqrt (‖v‖ / ‖u‖) * Real.sqrt (‖u‖ / ‖v‖)) * (a * b) := by ring
              _ = 2 * (a * b) := by rw [hcross]; ring
          nlinarith
        have h1E : 0 ≤ 1 + |E| := by positivity
        calc |gradInner u.toFun v.toFun p - E * (u.toFun p * v.toFun p)|
            ≤ (1 + |E|) * (a * b) := hpoint p
          _ ≤ ((1 + |E|) / 2) * ((‖v‖ / ‖u‖) * a ^ 2 + (‖u‖ / ‖v‖) * b ^ 2) := by nlinarith
          _ = ((1 + |E|) / 2) * ((‖v‖ / ‖u‖) * (gradInner u.toFun u.toFun p + u.toFun p * u.toFun p) +
                (‖u‖ / ‖v‖) * (gradInner v.toFun v.toFun p + v.toFun p * v.toFun p)) := by rw [ha2, hb2]
      have hRHS_int : Integrable (fun p =>
          ((1 + |E|) / 2) * ((‖v‖ / ‖u‖) * (gradInner u.toFun u.toFun p + u.toFun p * u.toFun p) +
            (‖u‖ / ‖v‖) * (gradInner v.toFun v.toFun p + v.toFun p * v.toFun p))) :=
        (((slabTestFn_integrable_h1 u u).const_mul _).add
          ((slabTestFn_integrable_h1 v v).const_mul _)).const_mul _
      calc |slabForm E u.toFun v.toFun|
          ≤ ∫ p, |gradInner u.toFun v.toFun p - E * (u.toFun p * v.toFun p)| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ p, ((1 + |E|) / 2) * ((‖v‖ / ‖u‖) * (gradInner u.toFun u.toFun p + u.toFun p * u.toFun p) +
              (‖u‖ / ‖v‖) * (gradInner v.toFun v.toFun p + v.toFun p * v.toFun p)) :=
            integral_mono hInt.norm hRHS_int hAMGM
        _ = ((1 + |E|) / 2) * ((‖v‖ / ‖u‖) * h1Inner u.toFun u.toFun +
              (‖u‖ / ‖v‖) * h1Inner v.toFun v.toFun) := by
            rw [integral_const_mul,
              integral_add ((slabTestFn_integrable_h1 u u).const_mul _)
                ((slabTestFn_integrable_h1 v v).const_mul _),
              integral_const_mul, integral_const_mul]; rfl
        _ = ((1 + |E|) / 2) * ((‖v‖ / ‖u‖) * ‖u‖ ^ 2 + (‖u‖ / ‖v‖) * ‖v‖ ^ 2) := by
            rw [slabTestFn_norm_sq u, slabTestFn_norm_sq v]
        _ = (1 + |E|) * ‖u‖ * ‖v‖ := by field_simp; ring

/-- The continuous bilinear form `Q` on `SlabTestFn k U`. -/
def slabFormCLM (k : ℕ) (U : Set (SlabPoint k)) (E : ℝ) :
    SlabTestFn k U →L[ℝ] SlabTestFn k U →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun (u : SlabTestFn k U) =>
        { toFun := fun (v : SlabTestFn k U) => slabForm E u.toFun v.toFun
          map_add' := fun v w => by
            simp only [slabForm]
            rw [← integral_add (slabTestFn_integrable_slabForm E u v)
              (slabTestFn_integrable_slabForm E u w)]
            congr 1; ext p
            simp only [gradInner]
            rw [pdT_add_test]
            have hsum : ∑ i : Fin k, pdY i u.toFun p * pdY i (v + w).toFun p =
                (∑ i : Fin k, pdY i u.toFun p * pdY i v.toFun p) +
                ∑ i : Fin k, pdY i u.toFun p * pdY i w.toFun p := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun i _ => by rw [pdY_add_test, mul_add]
            rw [hsum]
            change pdT u.toFun p * (pdT v.toFun p + pdT w.toFun p) + _ -
              E * (u.toFun p * (v.toFun p + w.toFun p)) = _
            ring
          map_smul' := fun c v => by
            simp only [slabForm, RingHom.id_apply, smul_eq_mul]
            rw [← integral_const_mul]
            congr 1; ext p
            simp only [gradInner]
            rw [pdT_smul_test]
            have hsum : ∑ i : Fin k, pdY i u.toFun p * pdY i (c • v).toFun p =
                c * ∑ i : Fin k, pdY i u.toFun p * pdY i v.toFun p := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ => by rw [pdY_smul_test]; ring
            rw [hsum]
            change pdT u.toFun p * (c * pdT v.toFun p) + _ -
              E * (u.toFun p * (c * v.toFun p)) = _
            ring }
      map_add' := fun u v => by
        ext w; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, slabForm]
        rw [← integral_add (slabTestFn_integrable_slabForm E u w)
          (slabTestFn_integrable_slabForm E v w)]
        congr 1; ext p
        simp only [gradInner]
        rw [pdT_add_test]
        have hsum : ∑ i : Fin k, pdY i (u + v).toFun p * pdY i w.toFun p =
            (∑ i : Fin k, pdY i u.toFun p * pdY i w.toFun p) +
            ∑ i : Fin k, pdY i v.toFun p * pdY i w.toFun p := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by rw [pdY_add_test, add_mul]
        rw [hsum]
        change (pdT u.toFun p + pdT v.toFun p) * pdT w.toFun p + _ -
          E * ((u.toFun p + v.toFun p) * w.toFun p) = _
        ring
      map_smul' := fun c u => by
        ext w; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
          smul_eq_mul, slabForm]
        rw [← integral_const_mul]
        congr 1; ext p
        simp only [gradInner]
        rw [pdT_smul_test]
        have hsum : ∑ i : Fin k, pdY i (c • u).toFun p * pdY i w.toFun p =
            c * ∑ i : Fin k, pdY i u.toFun p * pdY i w.toFun p := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by rw [pdY_smul_test]; ring
        rw [hsum]
        change c * pdT u.toFun p * pdT w.toFun p + _ -
          E * (c * u.toFun p * w.toFun p) = _
        ring }
    (1 + |E|)
    (fun u v => by
      change |slabForm E u.toFun v.toFun| ≤ (1 + |E|) * ‖u‖ * ‖v‖
      exact abs_slabForm_le E u v)

/-- Helper: extend a bounded linear map from a normed space to its completion. -/
def extendToCompletion {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : E →L[ℝ] F) : UniformSpace.Completion E →L[ℝ] F :=
  LinearMap.mkContinuous
    { toFun := UniformSpace.Completion.extension f
      map_add' := fun x y => by
        induction x, y using UniformSpace.Completion.induction_on₂ with
        | hp =>
          exact isClosed_eq
            ((UniformSpace.Completion.continuous_extension (f := f)).comp continuous_add)
            (((UniformSpace.Completion.continuous_extension (f := f)).comp continuous_fst).add
              ((UniformSpace.Completion.continuous_extension (f := f)).comp continuous_snd))
        | ih a b =>
          rw [← UniformSpace.Completion.coe_add,
            UniformSpace.Completion.extension_coe f.uniformContinuous,
            UniformSpace.Completion.extension_coe f.uniformContinuous,
            UniformSpace.Completion.extension_coe f.uniformContinuous,
            map_add]
      map_smul' := fun c x => by
        induction x using UniformSpace.Completion.induction_on with
        | hp =>
          exact isClosed_eq
            ((UniformSpace.Completion.continuous_extension (f := f)).comp (continuous_const_smul c))
            ((continuous_const_smul c).comp (UniformSpace.Completion.continuous_extension (f := f)))
        | ih a =>
          rw [← UniformSpace.Completion.coe_smul,
            UniformSpace.Completion.extension_coe f.uniformContinuous,
            UniformSpace.Completion.extension_coe f.uniformContinuous,
            map_smul]; rfl }
    ‖f‖
    (fun x => by
      induction x using UniformSpace.Completion.induction_on with
      | hp =>
        exact isClosed_le
          (continuous_norm.comp (UniformSpace.Completion.continuous_extension (f := f)))
          (continuous_const.mul continuous_norm)
      | ih a =>
        change ‖UniformSpace.Completion.extension f (a : UniformSpace.Completion E)‖ ≤ _
        rw [UniformSpace.Completion.extension_coe f.uniformContinuous,
          UniformSpace.Completion.norm_coe]
        exact f.le_opNorm a)

/-- Extension of the continuous bilinear energy form `Q` to `H¹₀(G)`. -/
def energyForm (k : ℕ) (E l : ℝ) (O : Set (SlabPoint k)) :
    H10Space k l O →L[ℝ] H10Space k l O →L[ℝ] ℝ :=
  let step1 : SlabTestFn k (slabInterior l O) →L[ℝ] (H10Space k l O →L[ℝ] ℝ) :=
    LinearMap.mkContinuous
      { toFun := fun u => extendToCompletion (slabFormCLM k (slabInterior l O) E u)
        map_add' := fun u v => by
          ext x
          induction x using UniformSpace.Completion.induction_on with
          | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
          | ih w =>
            change UniformSpace.Completion.extension (slabFormCLM k (slabInterior l O) E (u + v))
              (w : H10Space k l O) =
              UniformSpace.Completion.extension (slabFormCLM k (slabInterior l O) E u)
                (w : H10Space k l O) +
              UniformSpace.Completion.extension (slabFormCLM k (slabInterior l O) E v)
                (w : H10Space k l O)
            rw [UniformSpace.Completion.extension_coe (slabFormCLM k (slabInterior l O) E (u + v)).uniformContinuous,
              UniformSpace.Completion.extension_coe (slabFormCLM k (slabInterior l O) E u).uniformContinuous,
              UniformSpace.Completion.extension_coe (slabFormCLM k (slabInterior l O) E v).uniformContinuous]
            simp
        map_smul' := fun c u => by
          ext x
          induction x using UniformSpace.Completion.induction_on with
          | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
          | ih w =>
            change UniformSpace.Completion.extension (slabFormCLM k (slabInterior l O) E (c • u))
              (w : H10Space k l O) =
              c * UniformSpace.Completion.extension (slabFormCLM k (slabInterior l O) E u)
                (w : H10Space k l O)
            rw [UniformSpace.Completion.extension_coe (slabFormCLM k (slabInterior l O) E (c • u)).uniformContinuous,
              UniformSpace.Completion.extension_coe (slabFormCLM k (slabInterior l O) E u).uniformContinuous]
            simp }
      (1 + |E|)
      (fun u => by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
        have h1 : ‖extendToCompletion (slabFormCLM k (slabInterior l O) E u) x‖ ≤
            ‖slabFormCLM k (slabInterior l O) E u‖ * ‖x‖ :=
          (extendToCompletion (slabFormCLM k (slabInterior l O) E u)).le_opNorm x |>.trans
            (mul_le_mul_of_nonneg_right
              (LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _) (norm_nonneg x))
        have h2 : ‖slabFormCLM k (slabInterior l O) E u‖ ≤ (1 + |E|) * ‖u‖ := by
          refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun t => ?_
          simpa [slabFormCLM, Real.norm_eq_abs] using abs_slabForm_le E u t
        exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg x)))
  extendToCompletion (F := H10Space k l O →L[ℝ] ℝ) step1

/-! ## 4. `L²(S)` end spaces, smooth liftings, and the transmission operator `T` -/

/-- Ambient horizontal Hilbert space `L²(ℝ^k; ℝ)`. -/
abbrev L2Plane (k : ℕ) : Type := Lp ℝ 2 (volume : Measure (Euc k))

/-- The closed subspace of `L²(ℝ^k)` consisting of functions vanishing a.e. outside `S`,
modeling `L²(S)` canonically inside `L²(ℝ^k)` via lateral zero extension. -/
def L2SectionSubmodule (k : ℕ) (S : Set (Euc k)) : Submodule ℝ (L2Plane k) where
  carrier := {f : L2Plane k | ∀ᵐ y ∂volume, y ∉ S → f y = 0}
  zero_mem' := by
    show ∀ᵐ y ∂volume, y ∉ S → (0 : L2Plane k) y = 0
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure (Euc k))] with y hy _
    exact hy
  add_mem' := fun {f g} hf hg => by
    show ∀ᵐ y ∂volume, y ∉ S → (f + g : L2Plane k) y = 0
    filter_upwards [Lp.coeFn_add f g, hf, hg] with y hadd hf' hg' hy
    rw [hadd, Pi.add_apply, hf' hy, hg' hy, add_zero]
  smul_mem' := fun c {f} hf => by
    show ∀ᵐ y ∂volume, y ∉ S → (c • f : L2Plane k) y = 0
    filter_upwards [Lp.coeFn_smul c f, hf] with y hsmul hf' hy
    rw [hsmul, Pi.smul_apply, hf' hy, smul_zero]

lemma isClosed_L2SectionSubmodule (k : ℕ) (S : Set (Euc k)) :
    IsClosed (L2SectionSubmodule k S : Set (L2Plane k)) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u f hu hlim
  have hsub := MeasureTheory.TendstoInMeasure.exists_seq_tendsto_ae
    (MeasureTheory.tendstoInMeasure_of_tendsto_Lp hlim)
  rcases hsub with ⟨φ, _, hφ_ae⟩
  have hu_all : ∀ᵐ y ∂volume, ∀ n, y ∉ S → (u (φ n) : Euc k → ℝ) y = 0 :=
    ae_all_iff.mpr fun n => (hu (φ n) : ∀ᵐ y ∂volume, y ∉ S → (u (φ n) : Euc k → ℝ) y = 0)
  show ∀ᵐ y ∂volume, y ∉ S → (f : Euc k → ℝ) y = 0
  filter_upwards [hφ_ae, hu_all] with y hy hun hyS
  exact tendsto_nhds_unique hy (by simp [hun _ hyS])

/-- The Hilbert space `L²(S)` (real-valued, canonically embedded in `L²(ℝ^k)` by zero extension). -/
abbrev L2Section (k : ℕ) (S : Set (Euc k)) : Type := L2SectionSubmodule k S

instance completeSpace_L2Section (k : ℕ) (S : Set (Euc k)) : CompleteSpace (L2Section k S) :=
  (isClosed_L2SectionSubmodule k S).completeSpace_coe

/-- Isometric lateral zero-extension map `P_S : L²(S) →L[ℝ] L²(ℝ^k)`. -/
def zeroExtL2 (k : ℕ) (S : Set (Euc k)) : L2Section k S →L[ℝ] L2Plane k :=
  (L2SectionSubmodule k S).subtypeL

/-- Canonical embedding of a smooth compactly supported test function `f ∈ C_c^∞(S)` into `L²(S)`. -/
def toL2Section {k : ℕ} {S : Set (Euc k)} (f : TestFnPlane k S) : L2Section k S :=
  ⟨MemLp.toLp f.toFun (f.contDiff.continuous.memLp_of_hasCompactSupport f.hasCompactSupport), by
    show ∀ᵐ y ∂volume, y ∉ S →
      (MemLp.toLp f.toFun (f.contDiff.continuous.memLp_of_hasCompactSupport f.hasCompactSupport) :
        Euc k → ℝ) y = 0
    filter_upwards [MemLp.coeFn_toLp
      (f.contDiff.continuous.memLp_of_hasCompactSupport f.hasCompactSupport)] with y hy hyS
    rw [hy]
    by_contra hne
    exact hyS (f.tsupport_subset (subset_tsupport f.toFun hne))⟩

/-- `η ∈ C_c^∞(O)` is a smooth lifting of `f` supported near the plane `t = t₀`
(within vertical distance `< l / 3` of `t₀`, vanishing at the opposite plane `l - t₀`). -/
def IsEndLifting (k : ℕ) (l : ℝ) (O : Set (SlabPoint k))
    (t₀ : ℝ) (f : Euc k → ℝ) (η : SlabPoint k → ℝ) : Prop :=
  ContDiff ℝ (∞ : WithTop ℕ∞) η ∧ HasCompactSupport η ∧ tsupport η ⊆ O ∧
  (∀ y : Euc k, η (t₀, y) = f y) ∧
  (∀ y : Euc k, η (l - t₀, y) = 0) ∧
  (∀ p ∈ tsupport η, |p.1 - t₀| < l / 3)

/-- `u ∈ H¹₀(G)` is the weak Dirichlet correction for a smooth lifting `η`:
`Q(v, u) = -Q(v, η)` for all `v ∈ C_c^∞(G)`. -/
def IsDirichletCorrection (k : ℕ) (E l : ℝ) (O : Set (SlabPoint k))
    (η : SlabPoint k → ℝ) (u : H10Space k l O) : Prop :=
  ∀ v : SlabTestFn k (slabInterior l O),
    energyForm k E l O (toH10 v) u = -(slabForm E v.toFun η)

/-- Characterization of the transmission operator `T : L²(S_0) →L[ℝ] L²(S_l)` via Green's identity
`⟨g, T f⟩ = -Q(w_l(g), w_0(f)) = Q(u_l(g), u_0(f))` for all smooth compactly supported end data. -/
def IsTransmissionOperator (k : ℕ) (E l : ℝ) (O : Set (SlabPoint k))
    (T : L2Section k (sectionAt O 0) →L[ℝ] L2Section k (sectionAt O l)) : Prop :=
  ∀ (f : TestFnPlane k (sectionAt O 0)) (g : TestFnPlane k (sectionAt O l))
    (η₀ ηₗ : SlabPoint k → ℝ) (u₀ uₗ : H10Space k l O),
    IsEndLifting k l O 0 f.toFun η₀ →
    IsEndLifting k l O l g.toFun ηₗ →
    IsDirichletCorrection k E l O η₀ u₀ →
    IsDirichletCorrection k E l O ηₗ uₗ →
    ⟪toL2Section g, T (toL2Section f)⟫ = energyForm k E l O uₗ u₀

/-- The transmission operator `T : L²(S_0) →L[ℝ] L²(S_l)` of the open slab `O` at energy `E`.
Theorem 1 proves `∃! T, IsTransmissionOperator k E l O T` whenever `IsBoundedOpenSlab k l O`,
`0 < l`, and `E < π² / l²`. -/
def transmissionOp (k : ℕ) (E l : ℝ) (O : Set (SlabPoint k)) :
    L2Section k (sectionAt O 0) →L[ℝ] L2Section k (sectionAt O l) :=
  if h : ∃ T, IsTransmissionOperator k E l O T then Classical.choose h else 0

/-- Isometric inclusion `L²(S₁) →L[ℝ] L²(S₂)` for `S₁ ⊆ S₂`. -/
def inclusionL2 {k : ℕ} {S₁ S₂ : Set (Euc k)} (h : S₁ ⊆ S₂) :
    L2Section k S₁ →L[ℝ] L2Section k S₂ :=
  LinearMap.mkContinuous
    (Submodule.inclusion (fun f (hf : ∀ᵐ y ∂volume, y ∉ S₁ → (f : Euc k → ℝ) y = 0) => by
      show ∀ᵐ y ∂volume, y ∉ S₂ → (f : Euc k → ℝ) y = 0
      filter_upwards [hf] with y hy hyS2
      exact hy (fun hyS1 => hyS2 (h hyS1))))
    1
    (fun x => by
      rw [one_mul]
      exact le_rfl)

/-- Restriction of the transmission operator of an enlarged slab `O'` (`O ⊆ O'`)
to the original openings `S_0, S_l` of `O`. -/
def restrictedTransmissionOp (k : ℕ) (E l : ℝ) (O O' : Set (SlabPoint k)) (hOO' : O ⊆ O') :
    L2Section k (sectionAt O 0) →L[ℝ] L2Section k (sectionAt O l) :=
  let inc0 : L2Section k (sectionAt O 0) →L[ℝ] L2Section k (sectionAt O' 0) :=
    inclusionL2 (show sectionAt O 0 ⊆ sectionAt O' 0 from fun _ hy => hOO' hy)
  let incl : L2Section k (sectionAt O l) →L[ℝ] L2Section k (sectionAt O' l) :=
    inclusionL2 (show sectionAt O l ⊆ sectionAt O' l from fun _ hy => hOO' hy)
  incl.adjoint.comp ((transmissionOp k E l O').comp inc0)

/-- Characterization of the full-slab transmission operator `C : L²(ℝ^k) →L[ℝ] L²(ℝ^k)`
acting by convolution with `K_l`. -/
def IsFullSlabConv (k : ℕ) (E l : ℝ) (C : L2Plane k →L[ℝ] L2Plane k) : Prop :=
  ∀ f g : TestFnPlane k Set.univ,
    ⟪MemLp.toLp g.toFun (g.contDiff.continuous.memLp_of_hasCompactSupport g.hasCompactSupport),
      C (MemLp.toLp f.toFun (f.contDiff.continuous.memLp_of_hasCompactSupport f.hasCompactSupport))⟫ =
    ∫ y : Euc k, g.toFun y * (∫ y' : Euc k, freeKernel k E l (y - y') * f.toFun y')

/-- Full-slab transmission operator `C = K_l * ·` on `L²(ℝ^k)`. -/
def fullSlabOp (k : ℕ) (E l : ℝ) : L2Plane k →L[ℝ] L2Plane k :=
  if h : ∃ C, IsFullSlabConv k E l C then Classical.choose h else 0

/-- Restricted full-slab transmission operator `U = P_l^* C P_0 : L²(S_0) →L[ℝ] L²(S_l)`. -/
def fullSlabRestrictionOp (k : ℕ) (E l : ℝ) (O : Set (SlabPoint k)) :
    L2Section k (sectionAt O 0) →L[ℝ] L2Section k (sectionAt O l) :=
  (zeroExtL2 k (sectionAt O l)).adjoint.comp ((fullSlabOp k E l).comp (zeroExtL2 k (sectionAt O 0)))

/-! ## 5. Singular values, products `𝒫_n`, Schatten power sums `𝒮_q`, and log-convexity -/

/-- The `0`-indexed `n`-th singular value `s_{n+1}(T)` of a bounded linear operator `T`
between real Hilbert spaces, defined via approximation numbers:
`inf {‖T - F‖ : rank(F) ≤ n}`.
For compact operators this agrees with the decreasing sequence of singular values counted with
multiplicity and padded by zeros (`s_1(T) = singularValue T 0 = ‖T‖`). -/
def singularValue {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] (T : H₁ →L[ℝ] H₂) (n : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ F : H₁ →L[ℝ] H₂,
    FiniteDimensional ℝ (LinearMap.range F.toLinearMap) ∧
    Module.finrank ℝ (LinearMap.range F.toLinearMap) ≤ n ∧
    ‖T - F‖ ≤ r}

/-- Product of the `n` largest singular values `𝒫_n(T) = ∏_{j=1}^n s_j(T)` (`n ≥ 1`). -/
def singProd {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] (T : H₁ →L[ℝ] H₂) (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.range n, singularValue T j

/-- Schatten `q`-power sum `𝒮_q(T) = ∑_{j=1}^∞ s_j(T)^q` for `q > 0`. -/
def schattenSum {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] (T : H₁ →L[ℝ] H₂) (q : ℝ) : ℝ :=
  ∑' j : ℕ, (singularValue T j) ^ q

/-- Extended-real logarithmic product `∑_{j=1}^N log σ_j ∈ [-∞, ∞)` with `log 0 = -∞`. -/
def logSingProd {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] (T : H₁ →L[ℝ] H₂) (N : ℕ) : EReal :=
  ∑ j ∈ Finset.range N,
    if singularValue T j = 0 then (⊥ : EReal) else (Real.log (singularValue T j) : EReal)

/-- Quasi-Schatten `p`-gauge `‖V‖_{𝔖^p} = 𝒮_p(V)^{1/p}` for `p > 0` (including `0 < p < 1`). -/
def schattenQuasiNorm {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] (T : H₁ →L[ℝ] H₂) (p : ℝ) : ℝ :=
  (schattenSum T p) ^ (1 / p)

/-- Multiplicative-interpolation log-convexity of a nonnegative function `f` on an interval `I`:
`f((1 - θ) E₀ + θ E₁) ≤ f(E₀)^{1 - θ} f(E₁)^θ` for all `E₀, E₁ ∈ I` and `0 < θ < 1`. -/
def IsLogConvexOn (I : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ E₀ ∈ I, ∀ E₁ ∈ I, ∀ θ : ℝ, 0 < θ → θ < 1 →
    f ((1 - θ) * E₀ + θ * E₁) ≤ (f E₀) ^ (1 - θ) * (f E₁) ^ θ

/-! ## 6. Finite-matrix objects for Theorems 7.1, 8.1 and Lemma 7.2 -/

/-- The `n × n` real matrix `M_{ij}(p) = p^{2(i-j)² - (i-j)}` of Lemma 7.2 (`lem:badmatrix`). -/
def badMatrix (n : ℕ) (p : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => p ^ ((2 * ((i : ℤ) - (j : ℤ)) ^ 2 - ((i : ℤ) - (j : ℤ))) : ℤ)

/-- Schatten `q`-power sum `F(X) = tr (Xᵀ X)^{q/2} = ∑_j s_j(X)^q` of a real `m × n` matrix. -/
def matrixSchattenSum {m n : ℕ} (q : ℝ) (X : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  schattenSum (Matrix.toEuclideanLin X).toContinuousLinearMap q

/-- Matrix unit `e_i e_jᵀ` with `1` at `(i, j)` and `0` elsewhere. -/
def matrixUnit {m n : ℕ} (i : Fin m) (j : Fin n) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun a b => if a = i ∧ b = j then 1 else 0

/-- An open rectangular box `∏_i (a_i, b_i)` in `ℝ^k`. -/
def openBox {k : ℕ} (a b : Fin k → ℝ) : Set (Euc k) :=
  {y : Euc k | ∀ i : Fin k, a i < y i ∧ y i < b i}

/-- An open slab formed by taking `(0, l) × B` and removing finitely many closed subsets
of flat horizontal screens `{t = t_r} × (B \ U_r)`, extended by collars on the openings `S_0, S_l`. -/
def screenSlab {k : ℕ} (l : ℝ) (B S₀ Sₗ : Set (Euc k))
    (screens : List (ℝ × Set (Euc k))) : Set (SlabPoint k) :=
  ((Set.Ioo (-1) 0 ×ˢ S₀) ∪ (Set.Ioo l (l + 1) ×ˢ Sₗ) ∪
    ({(0 : ℝ)} ×ˢ S₀) ∪ ({l} ×ˢ Sₗ) ∪
    (Set.Ioo 0 l ×ˢ B)) \
    ⋃ s ∈ screens, ({s.1} ×ˢ (Set.univ \ s.2))

end SlabTransmission
end

section StatementDefs
open MeasureTheory Set Filter Topology Real
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace SlabTransmission.Statements

/-!
# Statement predicates for version 2

The prefixes `Theorem_1_`, `Theorem_2_` and `Theorem_3_` refer to Theorems 1.1, 1.2 and 1.3
in version 2 (DOI 10.5281/zenodo.25686319, TeX SHA-256 `9c3c921a2ceea173940ef0528620269df57ae2fe9c83f7fbf190ddf9e93107fa`).
-/

/-- **Lemma 2.1 (`lem:kernel`)**: For any bounded open slab `O ⊂ ℝ × ℝ^k` (`k ≥ 1`, `l > 0`)
and real energy `E < π² / l²`, there is a unique transmission operator
`T : L²(S_0) →L[ℝ] L²(S_l)` satisfying the weak lifting characterization; `T` is represented by
a measurable kernel `K` satisfying `0 ≤ K(y, y') ≤ K_l(y - y')`; and interchanging the ends
(`reflectSlab l O`) yields the adjoint `T^*`. -/
def Lemma_2_1_Prop : Prop :=
  ∀ {k : ℕ} (_hk : 1 ≤ k) {l E : ℝ} (_hl : 0 < l) (_hE : E < Real.pi ^ 2 / l ^ 2)
    {O : Set (SlabPoint k)} (_hO : IsBoundedOpenSlab k l O),
    (∃! T, IsTransmissionOperator k E l O T) ∧
    (∃ K : Euc k → Euc k → ℝ,
      Measurable (Function.uncurry K) ∧
      (∀ y y', 0 ≤ K y y' ∧ K y y' ≤ freeKernel k E l (y - y')) ∧
      ∀ (f : TestFnPlane k (sectionAt O 0)) (g : TestFnPlane k (sectionAt O l)),
        ⟪toL2Section g, transmissionOp k E l O (toL2Section f)⟫ =
          ∫ y : Euc k, g.toFun y * (∫ y' : Euc k, K y y' * f.toFun y')) ∧
    (∀ (f : TestFnPlane k (sectionAt O 0)) (g : TestFnPlane k (sectionAt O l)),
      ⟪toL2Section g, transmissionOp k E l O (toL2Section f)⟫ =
        ⟪toL2Section (⟨f.toFun, f.contDiff, f.hasCompactSupport, by
            intro y hy; simpa [sectionAt, reflectSlab] using f.tsupport_subset hy⟩ :
            TestFnPlane k (sectionAt (reflectSlab l O) l)),
          transmissionOp k E l (reflectSlab l O)
            (toL2Section (⟨g.toFun, g.contDiff, g.hasCompactSupport, by
              intro y hy; simpa [sectionAt, reflectSlab] using g.tsupport_subset hy⟩ :
              TestFnPlane k (sectionAt (reflectSlab l O) 0)))⟫)

/-- **Theorem 1 (`th:sum`), compactness and essential-supremum Schatten bound (`eq:sum`)**:
`T` extends to a compact operator from `L²(S_0)` to `L²(S_l)`, and for every `q > 0`,
`s_j(T)^q` is summable and `∑_{j=1}^∞ σ_j^q ≤ (A_* / (2π)^k) ∫_{ℝ^k} g_l(|ξ|)^q dξ`. -/
def Theorem_1_Sum_Prop : Prop :=
  ∀ {k : ℕ} (_hk : 1 ≤ k) {l E : ℝ} (_hl : 0 < l) (_hE : E < Real.pi ^ 2 / l ^ 2)
    {O : Set (SlabPoint k)} (_hO : IsBoundedOpenSlab k l O),
    (∃! T, IsTransmissionOperator k E l O T) ∧
    IsCompactOperator (transmissionOp k E l O) ∧
    ∀ {q : ℝ} (_hq : 0 < q),
      Summable (fun j : ℕ => (singularValue (transmissionOp k E l O) j) ^ q) ∧
      schattenSum (transmissionOp k E l O) q ≤ essSupArea l O * freeSchattenConst k E l q

/-- **Theorem 1 (`th:sum`), integer end-area bound (`eq:ends`)**:
for every positive integer `q ≥ 1`,
`∑_{j=1}^∞ σ_j^q ≤ (√(A(0) A(l)) / (2π)^k) ∫_{ℝ^k} g_l(|ξ|)^q dξ`. -/
def Theorem_1_Ends_Prop : Prop :=
  ∀ {k : ℕ} (_hk : 1 ≤ k) {l E : ℝ} (_hl : 0 < l) (_hE : E < Real.pi ^ 2 / l ^ 2)
    {O : Set (SlabPoint k)} (_hO : IsBoundedOpenSlab k l O)
    {q : ℕ} (_hq : 1 ≤ q),
      schattenSum (transmissionOp k E l O) (q : ℝ) ≤
        Real.sqrt (sectionArea O 0 * sectionArea O l) * freeSchattenConst k E l (q : ℝ)

/-- **Theorem 1 (`th:sum`), sharpness and failure for `0 < q < 1`**:
both constants in `eq:sum` and `eq:ends` are sharp for every `k ≥ 1`, `l > 0`, `E < π²/l²`
in the stated ranges; and for every `0 < q < 1`, `eq:ends` fails even with an arbitrary fixed
constant multiplying its right-hand side. -/
def Theorem_1_Sharp_And_SmallPower_Prop : Prop :=
  (∀ {k : ℕ} (_hk : 1 ≤ k) {l E q ε : ℝ} (_hl : 0 < l) (_hE : E < Real.pi ^ 2 / l ^ 2)
      (_hq : 0 < q) (_hε : 0 < ε),
    ∃ O : Set (SlabPoint k), IsBoundedOpenSlab k l O ∧
      0 < essSupArea l O ∧
      essSupArea l O = Real.sqrt (sectionArea O 0 * sectionArea O l) ∧
      (1 - ε) * essSupArea l O * freeSchattenConst k E l q <
        schattenSum (transmissionOp k E l O) q) ∧
  (∀ {k : ℕ} (_hk : 1 ≤ k) {l E q C : ℝ} (_hl : 0 < l) (_hE : E < Real.pi ^ 2 / l ^ 2)
      (_hq0 : 0 < q) (_hq1 : q < 1),
    ∃ O : Set (SlabPoint k), IsBoundedOpenSlab k l O ∧
      sectionArea O 0 = 1 ∧ sectionArea O l = 1 ∧
      C * Real.sqrt (sectionArea O 0 * sectionArea O l) * freeSchattenConst k E l q <
        schattenSum (transmissionOp k E l O) q)

/-- **Theorem 2 (`th:product`)**: For every positive integer `N`,
`∑_{j=1}^N log σ_j ≤ ∫_0^N log P(s) ds ≤ ∫_0^N log g_l((s / (L_k A_*))^{1/k}) ds`;
moreover `∑_{j=1}^∞ σ_j^q ≤ ∫_0^∞ P(s)^q ds` for every `q > 0`;
and both assertions hold with the reversed area profile (`reflectSlab l O`). -/
def Theorem_2_Product_Prop : Prop :=
  ∀ {k : ℕ} (_hk : 1 ≤ k) {l E : ℝ} (_hl : 0 < l) (_hE : E < Real.pi ^ 2 / l ^ 2)
    {O : Set (SlabPoint k)} (_hO : IsBoundedOpenSlab k l O),
    (∀ N : ℕ, 1 ≤ N →
      logSingProd (transmissionOp k E l O) N ≤ intLogProfileP k E l O N ∧
      intLogProfileP k E l O N ≤ intLogConstProfile k E l (essSupArea l O) N) ∧
    (∀ q : ℝ, 0 < q →
      ENNReal.ofReal (schattenSum (transmissionOp k E l O) q) ≤
        ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal ((profileP k E l O s) ^ q)) ∧
    (∀ N : ℕ, 1 ≤ N →
      logSingProd (transmissionOp k E l O) N ≤ intLogProfileP k E l (reflectSlab l O) N ∧
      intLogProfileP k E l (reflectSlab l O) N ≤
        intLogConstProfile k E l (essSupArea l (reflectSlab l O)) N) ∧
    (∀ q : ℝ, 0 < q →
      ENNReal.ofReal (schattenSum (transmissionOp k E l O) q) ≤
        ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal ((profileP k E l (reflectSlab l O) s) ^ q))

/-- **Theorem 6.1 (`th:ordered`)**: In the plane (`k = 1`), for any enlargement `O ⊆ O'`
between the same cutting planes, every `𝒫_n` (`n ≥ 1`) and `𝒮_q` (`q > 0`) satisfies
`𝒫_n(T) ≤ 𝒫_n(T') ≤ 𝒫_n(U)` and `𝒮_q(T) ≤ 𝒮_q(T') ≤ 𝒮_q(U)`, is nondecreasing and
log-convex in `E < π² / l²`, and satisfies the sharp end-area estimate `eq:ends` for every
real `q ≥ 1`. -/
def Theorem_6_1_Ordered_Prop : Prop :=
  ∀ {l E : ℝ} (_hl : 0 < l) (_hE : E < Real.pi ^ 2 / l ^ 2)
    {O O' : Set (SlabPoint 1)} (_hO : IsBoundedOpenSlab 1 l O)
    (_hO' : IsBoundedOpenSlab 1 l O') (hOO' : O ⊆ O'),
    (∀ n : ℕ, 1 ≤ n →
      singProd (transmissionOp 1 E l O) n ≤
        singProd (restrictedTransmissionOp 1 E l O O' hOO') n ∧
      singProd (restrictedTransmissionOp 1 E l O O' hOO') n ≤
        singProd (fullSlabRestrictionOp 1 E l O) n) ∧
    (∀ q : ℝ, 0 < q →
      schattenSum (transmissionOp 1 E l O) q ≤
        schattenSum (restrictedTransmissionOp 1 E l O O' hOO') q ∧
      schattenSum (restrictedTransmissionOp 1 E l O O' hOO') q ≤
        schattenSum (fullSlabRestrictionOp 1 E l O) q) ∧
    (∀ n : ℕ, 1 ≤ n →
      MonotoneOn (fun E' => singProd (transmissionOp 1 E' l O) n) (Set.Iio (Real.pi ^ 2 / l ^ 2)) ∧
      IsLogConvexOn (Set.Iio (Real.pi ^ 2 / l ^ 2)) (fun E' => singProd (transmissionOp 1 E' l O) n)) ∧
    (∀ q : ℝ, 0 < q →
      MonotoneOn (fun E' => schattenSum (transmissionOp 1 E' l O) q) (Set.Iio (Real.pi ^ 2 / l ^ 2)) ∧
      IsLogConvexOn (Set.Iio (Real.pi ^ 2 / l ^ 2)) (fun E' => schattenSum (transmissionOp 1 E' l O) q)) ∧
    (∀ q : ℝ, 1 ≤ q →
      schattenSum (transmissionOp 1 E l O) q ≤
        Real.sqrt (sectionArea O 0 * sectionArea O l) * freeSchattenConst 1 E l q)

/-- **Theorem 7.1 (`th:wall`)**: For `k ≥ 2`, `l > 0`, `E < π² / l²`, and `q > 0` outside the
positive even integers, there exist rectangular boxes `Q_- ⊂ Q_+` differing in a single face
and nonempty openings `S_0, S_l ⊂ Q_-` (finite unions of open balls) such that
`𝒮_q(T_-) > max {𝒮_q(T_+), 𝒮_q(U)}`. -/
def Theorem_7_1_Wall_Prop : Prop :=
  ∀ {k : ℕ} (_hk : 2 ≤ k) {l E q : ℝ} (_hl : 0 < l) (_hE : E < Real.pi ^ 2 / l ^ 2)
    (_hq : 0 < q) (_hne : ∀ m : ℕ, 1 ≤ m → q ≠ 2 * (m : ℝ)),
    ∃ (aMinus aPlus b : Fin k → ℝ) (m₀ mₗ : ℕ)
      (c₀ : Fin m₀ → Euc k) (r₀ : Fin m₀ → ℝ)
      (cₗ : Fin mₗ → Euc k) (rₗ : Fin mₗ → ℝ),
      1 ≤ m₀ ∧ 1 ≤ mₗ ∧
      (∀ i, 0 < r₀ i) ∧ (∀ j, 0 < rₗ j) ∧
      aPlus ⟨0, Nat.lt_of_lt_of_le Nat.two_pos _hk⟩ < aMinus ⟨0, Nat.lt_of_lt_of_le Nat.two_pos _hk⟩ ∧
      (∀ i : Fin k, i.1 ≠ 0 → aMinus i = aPlus i) ∧
      (∀ i : Fin k, aMinus i < b i) ∧
      let S₀ : Set (Euc k) := ⋃ i : Fin m₀, Metric.ball (c₀ i) (r₀ i)
      let Sₗ : Set (Euc k) := ⋃ j : Fin mₗ, Metric.ball (cₗ j) (rₗ j)
      S₀ ⊆ openBox aMinus b ∧ Sₗ ⊆ openBox aMinus b ∧
      let OMinus := screenSlab l (openBox aMinus b) S₀ Sₗ []
      let OPlus := screenSlab l (openBox aPlus b) S₀ Sₗ []
      max (schattenSum (transmissionOp k E l OPlus) q)
          (schattenSum (fullSlabRestrictionOp k E l OMinus) q) <
        schattenSum (transmissionOp k E l OMinus) q

/-- **Theorem 3 (`th:class`)**: Complete classification of domain-inclusion monotonicity,
energy monotonicity, and energy log-convexity across all dimensions `k ≥ 1`. -/
def Theorem_3_Class_Prop : Prop :=
  -- (1) Planar case (k = 1): all 𝒫_n and 𝒮_q monotone & log-convex + sharp end-area bound q ≥ 1
  Theorem_6_1_Ordered_Prop ∧
  -- (2) Higher dimensions (k ≥ 2), positive side: 𝒫_1 and 𝒮_{2m} (m ≥ 1) monotone & log-convex
  (∀ {k : ℕ} (_hk : 2 ≤ k) {l E : ℝ} (_hl : 0 < l) (_hE : E < Real.pi ^ 2 / l ^ 2)
      {O O' : Set (SlabPoint k)} (_hO : IsBoundedOpenSlab k l O)
      (_hO' : IsBoundedOpenSlab k l O') (hOO' : O ⊆ O'),
    singProd (transmissionOp k E l O) 1 ≤
      singProd (restrictedTransmissionOp k E l O O' hOO') 1 ∧
    (∀ m : ℕ, 1 ≤ m →
      schattenSum (transmissionOp k E l O) (2 * (m : ℝ)) ≤
        schattenSum (restrictedTransmissionOp k E l O O' hOO') (2 * (m : ℝ))) ∧
    MonotoneOn (fun E' => singProd (transmissionOp k E' l O) 1) (Set.Iio (Real.pi ^ 2 / l ^ 2)) ∧
    IsLogConvexOn (Set.Iio (Real.pi ^ 2 / l ^ 2)) (fun E' => singProd (transmissionOp k E' l O) 1) ∧
    (∀ m : ℕ, 1 ≤ m →
      MonotoneOn (fun E' => schattenSum (transmissionOp k E' l O) (2 * (m : ℝ)))
        (Set.Iio (Real.pi ^ 2 / l ^ 2)) ∧
      IsLogConvexOn (Set.Iio (Real.pi ^ 2 / l ^ 2))
        (fun E' => schattenSum (transmissionOp k E' l O) (2 * (m : ℝ))))) ∧
  -- (3) Higher dimensions (k ≥ 2), inclusion reversals by arbitrarily large factor for prescribed openings
  (∀ {k : ℕ} (_hk : 2 ≤ k) {l E : ℝ} (_hl : 0 < l) (_hE : E < Real.pi ^ 2 / l ^ 2)
      {S₀ Sₗ : Set (Euc k)} (_hS₀o : IsOpen S₀) (_hS₀b : Bornology.IsBounded S₀) (_hS₀ne : S₀.Nonempty)
      (_hSₗo : IsOpen Sₗ) (_hSₗb : Bornology.IsBounded Sₗ) (_hSₗne : Sₗ.Nonempty)
      {M : ℝ} (_hM : 0 < M),
    (∀ n : ℕ, 2 ≤ n →
      ∃ O O' : Set (SlabPoint k), IsBoundedOpenSlab k l O ∧ IsBoundedOpenSlab k l O' ∧
        O ⊆ O' ∧ sectionAt O 0 = S₀ ∧ sectionAt O l = Sₗ ∧
        sectionAt O' 0 = S₀ ∧ sectionAt O' l = Sₗ ∧
        0 < singProd (transmissionOp k E l O') n ∧
        M * singProd (transmissionOp k E l O') n < singProd (transmissionOp k E l O) n) ∧
    (∀ q : ℝ, 0 < q → (∀ m : ℕ, 1 ≤ m → q ≠ 2 * (m : ℝ)) →
      ∃ O O' : Set (SlabPoint k), IsBoundedOpenSlab k l O ∧ IsBoundedOpenSlab k l O' ∧
        O ⊆ O' ∧ sectionAt O 0 = S₀ ∧ sectionAt O l = Sₗ ∧
        sectionAt O' 0 = S₀ ∧ sectionAt O' l = Sₗ ∧
        0 < schattenSum (transmissionOp k E l O') q ∧
        M * schattenSum (transmissionOp k E l O') q < schattenSum (transmissionOp k E l O) q)) ∧
  -- (4) Higher dimensions (k ≥ 2), local strict energy & log-convexity reversals on every open interval
  (∀ {k : ℕ} (_hk : 2 ≤ k) {l E₀ E₁ : ℝ} (_hl : 0 < l) (_h01 : E₀ < E₁)
      (_h1 : E₁ ≤ Real.pi ^ 2 / l ^ 2),
    (∀ n : ℕ, 2 ≤ n →
      ∃ O : Set (SlabPoint k), IsBoundedOpenSlab k l O ∧
        ¬ MonotoneOn (fun E' => singProd (transmissionOp k E' l O) n) (Set.Ioo E₀ E₁) ∧
        ¬ IsLogConvexOn (Set.Ioo E₀ E₁) (fun E' => singProd (transmissionOp k E' l O) n)) ∧
    (∀ q : ℝ, 0 < q → (∀ m : ℕ, 1 ≤ m → q ≠ 2 * (m : ℝ)) →
      ∃ O : Set (SlabPoint k), IsBoundedOpenSlab k l O ∧
        ¬ MonotoneOn (fun E' => schattenSum (transmissionOp k E' l O) q) (Set.Ioo E₀ E₁) ∧
        ¬ IsLogConvexOn (Set.Ioo E₀ E₁) (fun E' => schattenSum (transmissionOp k E' l O) q)))

end SlabTransmission.Statements
end
end StatementDefs
