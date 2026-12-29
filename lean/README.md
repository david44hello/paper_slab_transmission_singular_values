<!-- LIVE-LINKS-START -->
**Checked by Lean 4, nanoda, and Comparator.**

All ten compared statements are proved using only Lean's three standard axioms, with no external results assumed.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | the proofs check inside Lean's kernel | passed |
| nanoda | an independent type checker re-checked the exported proofs | passed |
| Comparator | the ten proved theorems match their stated Lean declarations in `RegistryChallenge.lean` | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_slab_transmission_singular_values/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 2 of the paper.

**Scope note:** This freeze is a partial formalization: it proves Lemma 2.1, full-slab operator uniqueness, Theorem 1.1 (all parts), Theorem 1.2, Theorem 6.1 (Theorem 1.3, part 1), Lemma 7.2, Theorem 7.1, and Theorem 1.3, part (2). Theorem 1.3, parts (3)–(4) (arbitrarily large prescribed-opening inclusion reversals and local energy reversals) and Theorem 8.1 (universal flat-screen matrix approximation) are omitted from the compared statements; four verified zero-`sorry` building-block modules toward Theorem 1.3, parts (3)–(4) (`ReversalMatrices.lean`, `WindowCapacity.lean`, `LongChamber.lean`, and the chamber factorization in `ScreensAndEnergy.lean`) are included in the library. In the Lean declarations and internal comments, `theorem_1_*`, `theorem_2_*`, and `theorem_3_*` correspond to printed Theorems 1.1, 1.2, and 1.3 of version 2 of the paper.

# Cross-section areas and transmission through bounded open slabs

For any horizontal dimension `k ≥ 1`, slab height `l > 0`, energy `E < π² / l²`, and bounded open slab `O ⊂ ℝ × ℝ^k` between the cutting planes `t = 0` and `t = l`, the transmission operator `T : L²(S_0) →L[ℝ] L²(S_l)` is uniquely determined by the weak Dirichlet lifting identity and extends to a compact operator with nonnegative kernel bounded by the free-slab kernel `K_l(y - y')`. None of the ten compared theorems assumes any external theorem or computer check.

| Result | Scope |
| --- | --- |
| Lemma 2.1 & full-slab operator | For `k ≥ 1`, `l > 0`, `E < π² / l²`, and bounded open slab `O`: unique `T`, measurable kernel `0 ≤ K(y, y') ≤ K_l(y - y')`, adjoint identity via `reflectSlab l O`, and unique full-slab convolution operator `C = K_l * ·`. |
| Theorem 1.1 | Compactness of `T`, summability of `σ_j^q` and sharp essential-supremum bound `∑ σ_j^q ≤ A_* (2π)^{-k} ∫ g_l(‖ξ‖)^q dξ` for all `q > 0`; sharp end-area bound `∑ σ_j^q ≤ √(A(0) A(l)) (2π)^{-k} ∫ g_l(‖ξ‖)^q dξ` for all integers `q ≥ 1`; sharpness of both constants for every `k, l, E`; failure of the end-area bound for all `0 < q < 1` with any fixed constant `C`. |
| Theorem 1.2 | For every `N ≥ 1`, `∑_{j=1}^N log σ_j ≤ ∫_0^N log P(s) ds ≤ ∫_0^N log g_l((s/(L_k A_*))^{1/k}) ds`; for every `q > 0`, `∑ σ_j^q ≤ ∫_0^∞ P(s)^q ds`; and both reversed-profile bounds via `reflectSlab l O`. |
| Theorem 6.1 (Theorem 1.3, part 1) | In the plane (`k = 1`), for `O ⊆ O'`, every `𝒫_n` (`n ≥ 1`) and `𝒮_q` (`q > 0`) is nondecreasing under enlargement (`T ≤ T' ≤ U`) and nondecreasing and log-convex in `E < π² / l²`, and the sharp end-area bound holds for every real `q ≥ 1`. |
| Lemma 7.2 & Theorem 7.1 | For `k ≥ 2`, `l > 0`, `E < π² / l²`, and every `q > 0` outside `2ℕ_{≥1}`, negative directional derivative of `matrixSchattenSum q` at `badMatrix n p` and rectangular boxes `Q_- ⊂ Q_+` differing in a single face with finite unions of open balls `S_0, S_l ⊂ Q_-` such that `𝒮_q(T_-) > max{𝒮_q(T_+), 𝒮_q(U)}`. |
| Theorem 1.3, part (2) | For `k ≥ 2`, `l > 0`, `E < π² / l²`, and `O ⊆ O'`: `𝒫_1` and `𝒮_{2m}` (`m ≥ 1`) are nondecreasing under domain enlargement and nondecreasing and log-convex in `E < π² / l²`. |

See the [proof guide](WHAT_TO_READ.md) and [CLAIM_MAP.tsv](CLAIM_MAP.tsv) for module-by-module details and explicit scope notes.

## Reading and checking

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_slab_transmission_singular_values).

[RegistryChallenge.lean](RegistryChallenge.lean) gives the definitions and ten comparison statements. Its ten proof placeholders belong to the specification only. [RegistrySolution.lean](RegistrySolution.lean) imports the proofs. [CLAIM_MAP.tsv](CLAIM_MAP.tsv) maps paper claims to Lean declarations.

With Lean and Mathlib v4.37.1, run these commands from this folder.

```sh
lake build
lake env lean PrintAxioms.lean
bash scripts/check.sh
```

The last command checks the selected declarations for unexpected axioms and runs `lake comparator`. A successful comparison prints `Your solution is okay!`.

Copyright (C) Dave Goel 2026–now. All rights reserved.
