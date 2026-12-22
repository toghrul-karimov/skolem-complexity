# On the Complexity of the Skolem Problem

This repository contains the Lean formalisation of the paper *On the Complexity of the Skolem Problem* by Piotr Bacik, Toghrul Karimov, Rupak Majumdar, Joël Ouaknine, and James Worrell.

[Audit.lean](Audit.lean) lists the main results. The project uses [Lean 4.34.1](lean-toolchain).

To build and verify the proofs on Linux or macOS, install [Elan](https://github.com/leanprover/elan), Python 3.9+, Git, curl, zstd, and a C toolchain. From the repository root, run

```sh
sh verify.sh
```
