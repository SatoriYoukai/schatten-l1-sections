# A formal counterexample to Naor's Conjecture 72

This project proves the negative answer using real matrices, the trace norm, and linear Banach–Mazur distance. The [library](Schatten.lean) is named `Schatten`. The two main statements are in [Main.lean](Schatten/Main.lean).

- `Schatten.explicit_section` constructs a real subspace of dimension $m=n^2/2$ for every positive integer $d$, where $n=2d\,2^d$. Its distance to $\ell_1^m$ is at most $n/(\sqrt2\,d^{1/4})$.
- `Schatten.counterexample` quantifies over every real $c>0$ and every natural threshold $N$. It supplies a matrix size $n>N$ and an $m$-dimensional subspace with $2m=n^2$ and distance strictly less than $cn$. Thus the pair $p=1$, $\delta=1/2$ violates the conjecture.

## Representation

[Basic](Schatten/Basic.lean) uses finite coordinate types. A word is a function from `Fin d` to `Bool`. A slot pairs a label with a word. A row or column index pairs one more bit with a slot. This is the paper's indexing with the two factors associated in a different order. A coefficient pairs a row index with a slot. The dimensions are computed in [Parameters](Schatten/Parameters.lean). A change of enumeration only permutes rows, columns and input coordinates.

The coefficient norm `ell` is the sum of absolute values. [Trace](Schatten/Trace.lean) defines `traceNorm` as the sum of the nonnegative square roots of the eigenvalues of the Gram matrix, indexed with multiplicity. [NormLaws](Schatten/NormLaws.lean) proves definiteness, subadditivity and absolute homogeneity.

[Distance](Schatten/Distance.lean) uses all real linear equivalences onto the submodule. It takes the supremum on each closed unit ball and the infimum of the products of the two operator norms. [Bounded](Schatten/Bounded.lean) verifies the least-upper-bound and greatest-lower-bound properties whenever one injective map satisfies two-sided estimates, as it does here.

## Proof guide

1. [Clifford](Schatten/Clifford.lean) realizes each signed flip by multiplying the signs of the preceding bits. Reindexing by two different flips proves that their images of a common vector are orthogonal. [Bessel](Schatten/Bessel.lean) converts orthogonality into a sum of squares bound.
2. [Embedding](Schatten/Embedding.lean) places $z_i$ and $R_{g(i)} z_i$ side by side in each row. Reading off the first block proves injectivity and gives the dimension of the image.
3. [Spectral](Schatten/Spectral.lean) constructs a balanced factorization $Y=AB^T$ by rotating the columns into a Gram eigenbasis and treating zero singular values separately. [Contraction](Schatten/Contraction.lean) proves the reverse inequality for arbitrary factors, which gives the upper bound in [Upper](Schatten/Upper.lean).
4. The formal proof pairs the two halves of the row directly. Write $B_0,B_1$ for the two row blocks of $B$ and $a_i^T$ for a row of $A$. [Row](Schatten/Row.lean) proves $\|z_i\|_2^2\le \|a_i\|_2^2 c_{g(i)}$ with $c_j=\|B_1^T R_j B_0\|_F$. [Mass](Schatten/Mass.lean) uses Bessel to bound $\sum_j c_j^2$ by $\|B_1\|_F^2\|B_0\|_F^2\le \|B\|_F^4/4$. This obtains the same constant as the full block involutions in the paper. [Group](Schatten/Group.lean), [LowerAux](Schatten/LowerAux.lean) and [Lower](Schatten/Lower.lean) sum over labels and rows.

## Reproduction

The [toolchain](lean-toolchain) selects Lean 4.33.1. The [Lake file](lakefile.toml) pins Mathlib to `0df444a360eaa60ab8c11dca51a86af692955474`. The [manifest](lake-manifest.json) pins transitive dependencies.

In this directory, with Elan, Git and GNU Coreutils installed, run

```sh
sha256sum -c SHA256SUMS
lake exe cache get
lake build Schatten
lake env lean Audit.lean
```

A new installation needs network access to obtain the toolchain and dependencies. [Audit.lean](Audit.lean) prints the main signatures and the axiom dependencies of the public theorems. The only expected axioms are `propext`, `Classical.choice` and `Quot.sound`.


## Verification record

Two clean builds checked the same frozen source files on Linux with Lean 4.33.1. The Lake build used a new project directory, verified each dependency revision, checked the 23 input hashes before and after compilation, and ran the audit separately. A second build compiled all 20 Lean files directly, including the audit, in dependency order with no cached project modules. Both builds completed without warnings and reported the same five signatures and 39 axiom lists. Both used preinstalled dependencies. A fresh network download of the dependency cache was not tested.

