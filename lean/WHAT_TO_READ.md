# Reading the proof

[Version 2](https://doi.org/10.5281/zenodo.25686319) · Dave Goel

Begin with [the ten statements](RegistryChallenge.lean) and [the core definitions and statement predicates](SlabTransmission/Defs/Core.lean). All project declaration names below are in the `SlabTransmission` namespace. Read the ten declarations at the end of the challenge together with the predicates they reference. These give the exact hypotheses. Library comments summarize the statements and may omit hypotheses.

## Core definitions and non-vacuity

[Core](SlabTransmission/Defs/Core.lean) defines bounded open slabs `IsBoundedOpenSlab`, horizontal sections `sectionAt` and areas `sectionArea`, essential supremum `essSupArea`, free-slab symbols `gFunc`, `dFunc`, `hFunc`, the area-profile function `profileP`, the Sobolev space `H10Space` as the `H¹`-completion of `SlabTestFn`, the continuous bilinear energy form `energyForm`, the `L²(S)` end spaces `L2Section`, smooth liftings `IsEndLifting`, weak Dirichlet corrections `IsDirichletCorrection`, the transmission operator `transmissionOp` defined by `Classical.choose` on `IsTransmissionOperator`, and the statement predicates in `SlabTransmission.Statements` (re-exported by [Statements](SlabTransmission/Defs/Statements.lean)).

Non-vacuity of both `Classical.choose` definitions is proved unconditionally: `lemma_2_1` (and `theorem_1_sum`) proves `∃! T, IsTransmissionOperator k E l O T`, and `existsUnique_isFullSlabConv` proves `∃! C, IsFullSlabConv k E l C` so `fullSlabOp` and `fullSlabRestrictionOp` never fall into their `else 0` branches under the stated hypotheses.

## Foundational PDE and spectral modules

[SobolevSlab](SlabTransmission/Proofs/SobolevSlab.lean) proves the vertical Poincaré inequality and coercivity of `energyForm` for all `E < π² / l²`. [SobolevTrace](SlabTransmission/Proofs/SobolevTrace.lean) constructs the bounded trace operator on horizontal slices and proves Green's identity. [LiftingAndSymmetry](SlabTransmission/Proofs/LiftingAndSymmetry.lean) constructs smooth end liftings and vertical reflection symmetry. [EndPositivity](SlabTransmission/Proofs/EndPositivity.lean) and [EndComparison](SlabTransmission/Proofs/EndComparison.lean) prove nonnegativity and domain monotonicity of the end-to-end pairing via smooth positive-part cutoffs. [FreeSlab](SlabTransmission/Proofs/FreeSlab.lean) establishes the free-slab Fourier multiplier `gFunc`, kernel `freeKernel`, and Schatten constant `freeSchattenConst`. [BoxEigenbasis](SlabTransmission/Proofs/BoxEigenbasis.lean), [BoxPairing](SlabTransmission/Proofs/BoxPairing.lean), and [BoxFreeLimit](SlabTransmission/Proofs/BoxFreeLimit.lean) construct the rectangular-box Dirichlet eigenbasis and its infinite-box limit. [EndOperators](SlabTransmission/Proofs/EndOperators.lean) proves `lemma_2_1` and `existsUnique_isFullSlabConv`.

[SingularValuesBasic](SlabTransmission/Proofs/SingularValuesBasic.lean), [SingularValues](SlabTransmission/Proofs/SingularValues.lean), and [SingularValuesFinDim](SlabTransmission/Proofs/SingularValuesFinDim.lean) develop approximation-number singular values, exterior-power products `singProd`, Schatten power sums `schattenSum`, and finite-rank / matrix approximations. [Rearrangement](SlabTransmission/Proofs/Rearrangement.lean) supplies the symmetric decreasing rearrangement and Hardy-Littlewood-type inequalities used in the volume bound.

## Main theorems proved

Theorem numbers follow version 2 of the paper; in the Lean declarations and internal comments, `theorem_1_*`, `theorem_2_*`, and `theorem_3_*` correspond to printed Theorems 1.1, 1.2, and 1.3.

- **Theorem 1.1 (essential-supremum bound) and Theorem 1.2 (area-profile product bound):** [VolumeBound](SlabTransmission/Proofs/VolumeBound.lean) proves `theorem_2_product` and `theorem_1_sum`, including compactness and universal summability of `σ_j^q` for every `q > 0`.
- **Theorem 1.1 (integer end-area bound):** [MiddleFactor](SlabTransmission/Proofs/MiddleFactor.lean) proves `theorem_1_ends` for every integer `q ≥ 1` via middle-slice factorization and trace bounds.
- **Theorem 1.1 (sharpness and failure for `0 < q < 1`):** [Sharpness](SlabTransmission/Proofs/Sharpness.lean) proves `theorem_1_sharp_and_smallPower` using large boxes for sharpness and thin high-contrast neck geometries for `0 < q < 1`.
- **Theorem 6.1 (Theorem 1.3, part 1: planar ordered monotonicity, energy log-convexity, and real `q ≥ 1` end-area bound):** [LatticeLGV](SlabTransmission/Proofs/LatticeLGV.lean), [PlanarOrderedBase](SlabTransmission/Proofs/PlanarOrderedBase.lean), and [PlanarOrdered](SlabTransmission/Proofs/PlanarOrdered.lean) prove `theorem_6_1_ordered` via P1 finite-element discretization, total nonnegativity (Lindström-Gessel-Viennot), and continuum passage.
- **Lemma 7.2 and Theorem 7.1 (single-wall reversal):** [EulerTail](SlabTransmission/Proofs/EulerTail.lean) proves the sharp radial asymptotic of `freeKernel`, [BadMatrix](SlabTransmission/Proofs/BadMatrix.lean) proves `lemma_7_2_badmatrix`, and [SideWall](SlabTransmission/Proofs/SideWall.lean) proves `theorem_7_1_wall` via method of images on rectangular boxes differing in one face.
- **Theorem 1.3, part (2) (higher-dimensional positive side):** [ScreensAndEnergy](SlabTransmission/Proofs/ScreensAndEnergy.lean) proves `theorem_3_part2` (`𝒫_1` and `𝒮_{2m}` domain monotonicity and energy monotonicity and log-convexity for `k ≥ 2`), together with the two-layer chamber-slab factorization engine (`chamber_endPairing_eq_midInner`).

## Omitted claims and supporting infrastructure

Theorem 1.3, parts (3)–(4) (arbitrarily large prescribed-opening inclusion reversals and local strict energy reversals on every open interval) and Theorem 8.1 (universal ordered matrix approximation in one box with flat screens) are omitted from the compared theorems in this freeze. Four verified zero-`sorry` building-block modules toward Theorem 1.3, parts (3)–(4) are included in the library: the chamber factorization in [ScreensAndEnergy](SlabTransmission/Proofs/ScreensAndEnergy.lean), [ReversalMatrices](SlabTransmission/Proofs/ReversalMatrices.lean) (all four finite-matrix reversal constructions), [WindowCapacity](SlabTransmission/Proofs/WindowCapacity.lean) (sharp small-window capacity asymptotic `(C)` via regularized Hardy inequality and dyadic-annulus cutoffs), and [LongChamber](SlabTransmission/Proofs/LongChamber.lean) (`boxKernel` energy continuity and long-chamber exponential energy ratio).

## Verification

Lean and Mathlib v4.37.1 are pinned by `lean-toolchain` and `lake-manifest.json`. [PrintAxioms](PrintAxioms.lean) checks types and axioms for all ten compared theorems. `bash scripts/check.sh` verifies that only Lean's three standard axioms are used and runs `lake --no-cache comparator --config=comparator.json`.
