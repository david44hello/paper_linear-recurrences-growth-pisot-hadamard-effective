# Galois descent of coefficients of nondegenerate power sums

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_linear-recurrences-growth-pisot-hadamard-effective).

Let L/K be a finite Galois extension, d a positive integer and S(n) a sum
of terms cᵢ aᵢⁿ with coefficients in L and nonzero bases in K. For i ≠ j,
assume aᵢ/aⱼ has infinite multiplicative order. If S(n)ᵈ belongs to K for
every natural n and **some nonzero S(n) itself belongs to K**, then all
the coefficients belong to K.

The comparison isolates the coefficient step in the proof of Theorem 1.2.
The general decision algorithm remains outside the proof.

See the [proof guide](WHAT_TO_READ.md) for the hypotheses and the other
library results.

## How to verify

Install Lean through elan, Python 3, ripgrep and GNU Coreutils. From this
directory run

```sh
bash scripts/check.sh
```

The command checks the frozen hashes, builds the library and prints
the axiom reports for the selected and supporting declarations. It exits
with a nonzero status if an expected report is missing or a dependency
is outside the allowed list.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License, Version 2.0.
