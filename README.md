# Pseudodifferential Operators on Generalized Barron Spaces and Applications to Elliptic PDEs

**Jianfeng Lu and Mengxuan Yang**

[Read the manuscript (PDF)](paper/Barron_PDO.pdf) · [Find results in Lean](docs/COVERAGE.md)

This repository contains the manuscript and its Lean 4 formalization. The library develops the pseudodifferential calculus on Fourier–Radon spaces, proves elliptic estimates and their spectral Barron consequences, and formalizes the microlocal results in Appendix A.

## Build

Install Lean with [Elan](https://github.com/leanprover/elan), then run these commands from the repository root. The repository pins Lean 4.28.0 and its Mathlib dependencies.

```sh
lake exe cache get   # optional: download prebuilt Mathlib artifacts
lake build Barron --wfail
```

Use `import Barron` to load the library.

## Verification

The Lean sources and dependency pins match the locally checked snapshot. The strict build, kernel replay of all 298 project modules, and transitive axiom audit passed. The audit found only the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`. To replay the kernel check and inspect selected main declarations:

```sh
env LEAN_NUM_THREADS=1 lake env leanchecker -v Barron
lake env lean verification/MainAxioms.lean
```

The [coverage table](docs/COVERAGE.md) maps the numbered manuscript statements to their Lean declarations and notes source conventions.

## Citation and license

Cite Jianfeng Lu and Mengxuan Yang, *Pseudodifferential Operators on Generalized Barron Spaces and Applications to Elliptic PDEs*. The [PDF checksum](paper/SHA256SUMS) identifies the exact manuscript version in this repository.

The Lean software is licensed under [Apache License 2.0](LICENSE). The manuscript PDF is provided separately and is not covered by the software license.
