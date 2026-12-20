# Optimal linear distortion of ℓ₁ in Schatten classes in every dimension

Siyuan Li

The [paper](main.pdf) and its [single-file LaTeX source](main.tex) give a negative answer to [Naor’s Conjecture 72](https://arxiv.org/pdf/2112.11523v5#page=40). For each fixed $1\le p<2$ and $0<\delta<1$, one can take $m=\lceil\delta n^2\rceil$ and find real $m$-dimensional subspaces of $S_p^n$ at Banach–Mazur distance of order $n^{3/2-1/p}$ from $\ell_1^m$. This is $o(n)$. The proposed lower bound holds at either endpoint $p=2$ or $\delta=1$.

## The optimal order

Theorem 1 treats every dimension. Let $D_p(m,n)$ be the infimum of these distances over all real $m$-dimensional subspaces of $S_p^n$. For $1\le p\le2$ and $1\le m\le n^2$, set

$$
M=\max\left\{m^{1-1/p},\frac{\sqrt m}{1+n^{1/p-1/2}\sqrt{1-m/n^2}}\right\}.
$$

Then $M/3\le D_p(m,n)\le101M$. For $m\le n$ the exact distance is $m^{1-1/p}$. For $p=2$ it is $\sqrt m$.

For instance, if $p=1$ and $n$ is even, a half-dimensional subspace can have distance of order $\sqrt n$. When the codimension is at most $n$, the distance to $\ell_1^m$ is at least a constant times $n$ for every $m$-dimensional subspace. The projection of a random rank-one matrix gives the lower bound near full dimension. For the upper bound we choose row spaces as kernels of independent Gaussian matrices and compare two Gaussian processes.

## An explicit counterexample and formal verification

Section 6 gives an independent deterministic construction. With $n=2d\,2^d$, each row lies in the graph of a signed bit flip on $n/2$ coordinates. For $p=1$ the resulting subspace has dimension $n^2/2$ and distance at most $n/(\sqrt2\,d^{1/4})$. This estimate alone disproves the conjecture.

The [Lean 4 project](lean/README.md) proves this explicit counterexample, including the dimension, the constant and the quantifiers ruling out every proposed positive lower bound. [Main.lean](lean/Schatten/Main.lean) contains the declarations `Schatten.explicit_section` and `Schatten.counterexample`. The [trace norm](lean/Schatten/Trace.lean) is the sum of the singular values, and the [distance](lean/Schatten/Distance.lean) uses linear equivalences and both closed unit balls. Theorem 1 and the application to the separation modulus are paper results only.

## Reproduction

Check the distributed bytes before recompiling. PDF metadata can change on a fresh build. The paper uses pdfLaTeX with `geometry`, `amsmath`, `amssymb`, `amsthm`, `mathtools`, `hyperref` and optionally `microtype`.

```sh
sha256sum -c SHA256SUMS
pdflatex -no-shell-escape -halt-on-error main.tex
pdflatex -no-shell-escape -halt-on-error main.tex
```

With Elan, Git and the pinned dependencies, run

```sh
cd lean
sha256sum -c SHA256SUMS
lake exe cache get
lake build Schatten
lake env lean Audit.lean
```

The [audit](lean/Audit.lean) prints five signatures and the axiom dependencies of 39 public theorems. The only expected axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Disclosure

Siyuan Li set the research goals and acceptance criteria. OpenAI Codex with GPT models developed the proofs, drafted the manuscript, wrote the Lean code and conducted internal AI reviews. No independent human peer review is claimed.

