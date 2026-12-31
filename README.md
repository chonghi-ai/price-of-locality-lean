# The price of strict locality for free-fermion thermal states

*An exact no-go theorem and a sharp range–gap law*

**Tsung-Hsi Tsai**  
Institute of Statistical Science, Academia Sinica, Taipei 11529, Taiwan

Lean 4 source companion · `lt06-v9`

This package contains the cumulative LT06 project for selected results of the paper. The proofs were developed against manuscript v7. [THEOREMS.tsv](THEOREMS.tsv) maps their original names and locations to the corresponding results in the publication manuscript based on v9. The suffix `_v7` is part of a Lean name. The tag identifies a source snapshot, independent of any preprint platform version.

## Finding a result

Start with [PriceOfLocality.lean](PriceOfLocality.lean), which imports [PriceOfLocality.LT06](PriceOfLocality/LT06.lean). The names below omit the prefix `PriceOfLocality.`.

| Paper | Lean declaration | What to look for |
|---|---|---|
| Theorem 2.1 | [`Joint.sharp_range_gap_v7`](PriceOfLocality/J6Joint.lean#L36) | Joint range–gap asymptotics at half filling |
| Theorem 2.3 | [`Joint.interior_limit_v7`](PriceOfLocality/J6Joint.lean#L78) and [`Dim.dimension_limit`](PriceOfLocality/D6Limit.lean#L55) | Interior filling and the higher-dimensional rate problem |
| Theorem 3.4 | [`Chain.infinite_chain_no_go`](PriceOfLocality/C6NoGo.lean#L47) | Two-point stationarity on the infinite chain forces scalar jumps |
| Theorem 3.8 | [`RingCAR.finite_ring_no_go`](PriceOfLocality/ERing.lean#L42) | The periodic hopping ring with `N ≥ 4m + 2` |

The table of declarations covers 29 numbered items, with 107 associations to 106 distinct declarations. Theorem 2.3 and item 7.2 share an entry. Page columns give the start of the paper item. File paths are relative to the project root and line numbers are one-based in this snapshot. Some rows identify supporting lemmas or examples. Read the indicated type and definitions for the exact hypotheses.

## Scope and limitations

- The approximation problem uses translation-invariant, gauge-covariant quasi-free dynamics with separate linear gain and loss. The error is uniform over the momentum circle. The relative gap uses the even sector and the largest total mode rate. The asymptotic statements concern optimization over rate symbols with fixed tolerance `0 < δ < 1/2`, `β/m → ∞` and `m ≥ A log(β/m)` for fixed `A > 2 c_δ`, where `c_δ` denotes the coefficient in the paper. Fixed chemical potentials lie inside the band. The higher-dimensional dynamical interpretation is on paper. No claim of physical attainment at arbitrary filling or a general mixing-time estimate is made.
- The exact obstructions allow nonlinear local jumps. On the infinite chain the tests use local even observables, without constructing an infinite-volume semigroup. For finite positive inverse temperature and nonconstant finite-range dispersion, the translation sum uses finitely many strictly local jump types. On the periodic hopping ring the dispersion is `2 cos κ` and each jump may use its own arc of `m + 1` sites.
- In Lemma 3.2 the pointwise Fourier statement takes a continuous representative as given. Lemma 3.7 counts distinct zeros, sufficient for Theorem 3.8. For Lemma 4.2 the marginal bounds use differentiation of Wick expectations along a segment of covariance matrices. The passage from arbitrary wave packets to CAR operators is supplied on paper.
- The lower bound uses direct separation for positive roots. The double-root witness for 5.4 satisfies the hypotheses with zero positive part. The strictly positive thermal example belongs to 5.5. The final project supplies [positive separation](PriceOfLocality/S6Separation.lean#L20), the [theta product](PriceOfLocality/T6Product.lean#L48) and the [nome relation](PriceOfLocality/T6Nome.lean#L39). Earlier conditional statements retain the hypotheses in their types.
- The general identity (5.9), the expansion (2.8), the full-state estimate (4.3), Remark 6.1 and the numerical experiments in Section 8 are outside the formalization. The package excludes numerical data and experiment scripts.

## Checking the files and building

The source set comprises 291 project modules, the root module and three toolchain and build files. The packaged versions correspond to Linux x86_64, Lean 4.28.0 and Mathlib commit `8f9d9cff6bd728b17a24e163c9402775d9e6a365`. The Lake manifest pins nine Git dependencies. Use the supplied manifest unchanged.

1. If using the release ZIP, compare it with its separate SHA-256 file before extracting it. The archive opens directly into the project root, so extract into a new directory.
2. From that directory, check the other 298 files against [SHA256SUMS](SHA256SUMS) with `sha256sum -c SHA256SUMS` on Linux or `shasum -a 256 -c SHA256SUMS` on macOS.
3. With Git and elan available, use the repository's `lean-toolchain` and run the commands below in the project root. A first build requires access to the toolchain and upstream dependencies. Avoid `lake update` to preserve the recorded revisions.

```sh
lean --version
lake build PriceOfLocality
```

**Verification history.** The project was checked incrementally with cached dependencies and previously compiled modules. The instructions above are for readers. A clean build from this compact source archive has not been tested. The archive omits compiled objects, upstream packages, caches and historical build logs.

## AI use and responsibility

The author selected the research direction and oversaw decisions on scope and revision. ChatGPT (OpenAI, including Codex) and Claude (Anthropic) led the research and writing. ChatGPT produced the Lean formalization and compared its statements with the manuscript. Claude also contributed to the literature comparison, numerical work and an earlier manuscript review. Complete model version information is unavailable. The author has not independently verified the mathematical arguments or their Lean formalization and takes responsibility for the paper.

## License

Copyright (c) 2026 Academia Sinica. The [MIT License](LICENSE) applies to the original project software, configuration and accompanying documentation in this package. The paper, numerical materials and third-party works are outside this grant. Lean, Mathlib and other dependencies retain their respective licenses.
