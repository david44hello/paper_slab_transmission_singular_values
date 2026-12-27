# Cross-Section Areas Set Sharp Transmission Limits Through Bounded Open Slabs Below the Free-Slab Cutoff

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-27)  
**Permanent record:** https://mathpreprints.org/RFNLP.JBNHF  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25686319  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25684024

## Abstract

We study the transmission operator mapping Dirichlet data on one opening of a bounded open slab to inward normal derivatives on the opposite opening, with zero Dirichlet data elsewhere, at real energies strictly below the first vertical Dirichlet eigenvalue of the free slab. We bound the products of the leading singular values in terms of the intervening horizontal cross-sectional areas, yielding sharp Schatten-power bounds for every positive order using the essential supremum of the intervening area, with constants given by the free slab. For every positive integer order—and, in the plane, for every real order at least one—we also prove a sharp bound depending only on the geometric mean of the two end areas; for orders below one no finite bound in terms of the two end areas alone can hold, while noninteger orders above one in higher dimensions admit a Hölder-interpolated upper bound. We further classify monotonicity of the leading singular products and Schatten power sums under domain enlargement between fixed cutting planes, as well as monotonicity and log-convexity in energy. In the plane, every leading singular product and every positive power sum is nondecreasing under enlargement and nondecreasing and log-convex in energy. In higher dimensions, precisely the largest singular value and the positive even integer power sums enjoy universal monotonicity under inclusion or energy, or universal log-convexity in energy. At every other positive power order, moving a single side wall outward can decrease the singular sum; with any prescribed nonempty end openings, widening passages on one interior screen can decrease any other product or power sum by an arbitrarily large factor, while local strict reversals occur in energy on every open subinterval below the cutoff. After a common rescaling in higher dimensions, transmission operators in one box approximate any finite family of nonnegative matrices, preserving entrywise order by domain inclusion. No regularity, connectedness, or convexity of the lateral boundary is assumed.

## Contents

- `paper/slab_transmission_singular_values_v2.pdf`: the paper (v2, 19 pages).
- `paper/slab_transmission_singular_values_v2.tex`: its LaTeX source.
- `lean/`: placeholder folder (will hold the Lean proof of this paper when available).
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_slab_transmission_singular_values/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_slab_transmission_singular_values/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 11:00:49 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981830** (`2026-12-27 12:07:45 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_slab_transmission_singular_values/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_slab_transmission_singular_values/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 12:55:37 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981838** (`2026-12-27 13:13:31 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
