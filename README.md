# Erdős 944 · Finite witnesses and resistance to edge deletion

For each integer k ≥ 4 and r ≥ 1, some finite graph needs k colours. Deleting any one vertex lowers its chromatic number. Deleting at most r edges keeps it equal to k. The vertex set can be chosen to be the residues modulo a positive integer.

## Provenance

- Liam Kruer and Jensen Kohlmeyer give the [four-colour construction](https://hexagonmath.org/2611.00772).
- Ema Skottová and Raphael Steiner give the [construction for k ≥ 5](https://arxiv.org/abs/2508.08703).
- Mira Leung formalized the combined answer in [Lean](https://github.com/miraleung/formal-conjectures-proofs/tree/1c0bc1e398939d7f6bb512efbb0c844a60a33041/erdos-944). See also [Palomar](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-09-000057&version=1).
- [Formal Conjectures, problem 944](https://github.com/google-deepmind/formal-conjectures/blob/5f2098d5aa4410777edbbc2d49b5b8671eec7835/FormalConjectures/ErdosProblems/944.lean) and the [supporting predicates](https://github.com/google-deepmind/formal-conjectures/blob/5f2098d5aa4410777edbbc2d49b5b8671eec7835/FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Coloring/Vertex.lean) are comparison texts only. The imported definitions and proof all come from Leung.

## What the review adds

[Review944.lean](Review944.lean) checks the general statement in every universe and specializes it to r = 1. It also makes two features explicit.

1. In `deletion`, monotonicity of the chromatic number under deletion turns the prohibition on small critical edge sets into equality of chromatic numbers. The reverse implication uses the same cardinality convention. For finite witnesses the sets in question are finite.
2. In `four` and `higher`, the proofs use Leung's data and lemmas before the final transfer to a larger universe. They retain the actual vertex types `ZMod n`. The theorem `cyclic` checks n > 0 in both cases. Finally `finite_stability` states the finite version directly, with the two deletion conclusions. These consequences are implicit in the constructions.

## Reproduce

Use an empty working directory with the files in this repository, Git, Python 3.11 or later, and Lean 4.35.0-rc2 on PATH. The [workflow](.github/workflows/verify.yml) gives the Linux installation including the checksum. On a fresh checkout run

```sh
python3 -B -u verify.py
```

The optional flag `--sources-only` stops before downloading the library dependencies or running Lean. Each invocation uses a fresh `.work` directory. The full check requires the Mathlib cache and can take several minutes.

The script verifies the nine file hashes in [sources.sha256](sources.sha256) and compares five definitions and two declarations to the pinned catalogue after normalizing whitespace and explicit graph parameters. Seven deliberate source edits test those comparisons. It then builds the six upstream proof modules from source, followed by the review. Neither Challenge.lean nor the catalogue files are built or imported. The review checks 13 changed types and prints 17 axiom reports. The only allowed dependencies in those reports are propext, Classical.choice and Quot.sound. The script tests the report parser twice and runs `leanchecker --fresh -v Review944` on the entire import closure. A failed type check on a changed statement tests only the interface. The changed statement might still be true.

The source of the Lean proof and the catalogue text are licensed under Apache 2.0. The specialized proof terms in the review adapt the corresponding steps in Leung's files.

## Verification credit

Javi Lopez coordinated this check. OpenAI Codex (GPT-6) prepared the verification files and automated tests. The original authors retain full credit for the mathematical result and its formalization. This is a reproducibility check, with no claim to a first solution or to human peer review.
