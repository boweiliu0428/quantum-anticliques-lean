# Rank-two scalar compressions and correctable qubits

Lean sources for Bowei Liu's paper *Rank-two scalar compressions and the dimension threshold for a correctable qubit* (2026). [arXiv:2612.14414](https://arxiv.org/abs/2612.14414)

For any `m` Hermitian matrices on an `n`-dimensional complex space with `n ≥ m + 2`, the library constructs an existence proof for a common two-dimensional subspace on which each matrix has scalar compression. It also proves that every operator system of complex dimension below `n` has a quantum 2-anticlique, that the diagonal algebra attains the sharp bound, and that the lower quantum Turán number satisfies `T↓(n,1) = n`.

## Build the proof

From the repository root, with [Elan](https://github.com/leanprover/elan) installed, run

```sh
lake exe cache get
lake build Anticlique
lake env lean Anticlique/Check.lean
```

The toolchain file selects Lean 4.36.0. The manifest pins Mathlib to commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The final command prints the axioms of five principal theorems. Each reports `propext`, `Classical.choice`, and `Quot.sound`.

## Where to read the proof

| File | Contents |
| --- | --- |
| [Basic.lean](Anticlique/Basic.lean) | Two-by-two identities and the quaternionic directions |
| [Certificate.lean](Anticlique/Certificate.lean) | Algebraic certificate for a descending variation |
| [Expansion.lean](Anticlique/Expansion.lean) | Polynomial expansion along a perturbed frame |
| [Main.lean](Anticlique/Main.lean) | Existence of a common scalar compression |
| [Turan.lean](Anticlique/Turan.lean) | Projection form, operator systems, diagonal obstruction and Turán identity |
| [Check.lean](Anticlique/Check.lean) | The five theorem-level axiom reports |

## Exact checks for the paper

The physics application uses the Knill–Laflamme criterion. Two Kraus operators on five levels always admit an exactly correctable qubit. The four-level example in the paper shows that five is sharp. The optional Python checks verify that example's normalization and the rank of its four Kraus products. They also check the Pauli averaging identity and the second-derivative factor in a stationary example.

With Python and SymPy installed (tested with SymPy 1.12), run

```sh
python checks/exact.py
```
