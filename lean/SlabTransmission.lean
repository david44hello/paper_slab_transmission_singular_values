-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import SlabTransmission.Defs.Core
public import SlabTransmission.Defs.Statements
public import SlabTransmission.Examples.UnitSquare
public import SlabTransmission.Proofs.EndOperators
public import SlabTransmission.Proofs.BadMatrix
public import SlabTransmission.Proofs.Sharpness
public import SlabTransmission.Proofs.MiddleFactor
public import SlabTransmission.Proofs.VolumeBound
public import SlabTransmission.Proofs.PlanarOrderedBase
public import SlabTransmission.Proofs.PlanarOrdered
public import SlabTransmission.Proofs.SideWall
public import SlabTransmission.Proofs.ScreensAndEnergy
public import SlabTransmission.Proofs.ReversalMatrices
public import SlabTransmission.Proofs.WindowCapacity
public import SlabTransmission.Proofs.LongChamber

@[expose] public section

open MeasureTheory Set Filter Topology Real
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace SlabTransmission

theorem lemma_2_1 : SlabTransmission.Statements.Lemma_2_1_Prop :=
  SlabTransmission.EndOperators.lemma_2_1

theorem existsUnique_isFullSlabConv {k : ℕ} (hk : 1 ≤ k) {E l : ℝ} (hl : 0 < l)
    (hE : E < Real.pi ^ 2 / l ^ 2) :
    ∃! C, IsFullSlabConv k E l C :=
  SlabTransmission.EndOperators.existsUnique_isFullSlabConv hk hl hE

theorem theorem_1_sum : SlabTransmission.Statements.Theorem_1_Sum_Prop :=
  SlabTransmission.VolumeBound.theorem_1_sum

theorem theorem_1_ends : SlabTransmission.Statements.Theorem_1_Ends_Prop :=
  SlabTransmission.MiddleFactor.theorem_1_ends

theorem theorem_1_sharp_and_smallPower :
    SlabTransmission.Statements.Theorem_1_Sharp_And_SmallPower_Prop :=
  SlabTransmission.Sharpness.theorem_1_sharp_and_smallPower

theorem theorem_2_product : SlabTransmission.Statements.Theorem_2_Product_Prop :=
  SlabTransmission.VolumeBound.theorem_2_product

theorem theorem_6_1_ordered : SlabTransmission.Statements.Theorem_6_1_Ordered_Prop :=
  SlabTransmission.PlanarOrdered.theorem_6_1_ordered

theorem lemma_7_2_badmatrix {q : ℝ} (hq : 0 < q) (hne : ∀ m : ℕ, 1 ≤ m → q ≠ 2 * (m : ℝ)) :
    let d : ℕ := Nat.floor (q / 2) + 1
    let n : ℕ := d + 1
    ∀ᶠ (p : ℝ) in 𝓝[>] 0,
      (badMatrix n p).det ≠ 0 ∧
      ∃ D < 0, HasDerivAt
        (fun t : ℝ => matrixSchattenSum q (badMatrix n p + t • matrixUnit ⟨0, Nat.succ_pos d⟩ ⟨d, Nat.lt_succ_self d⟩))
        D 0 := by
  simpa using SlabTransmission.BadMatrix.lemma_badmatrix hq hne

theorem theorem_7_1_wall : SlabTransmission.Statements.Theorem_7_1_Wall_Prop :=
  SlabTransmission.SideWall.theorem_7_1_wall

theorem theorem_3_part2 :
    ∀ {k : ℕ} (_hk : 2 ≤ k) {l E : ℝ} (_hl : 0 < l) (_hE : E < Real.pi ^ 2 / l ^ 2)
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
          (fun E' => schattenSum (transmissionOp k E' l O) (2 * (m : ℝ)))) :=
  SlabTransmission.ScreensAndEnergy.theorem_3_part2

end SlabTransmission
end
