# Simplex integrals in Lean 4

This project formalizes Lemma 1, Lemmas 5–8, and Theorem 2. The [linear program in equation (7)](Lemma5.lean) defines $\varphi_n$. Set $\psi_n(x)=\sum_i x_i-\varphi_n(x)$.

For the standard simplex $\Delta_n$, [Theorem 2](Theorem2.lean) gives the following expansion as $n\to\infty$ for some $C\in[-C_0,1]$ with $C_0=2\log(9/2)+4\sqrt{2}$.

$$
\frac{(n+1)!}{n}\int_{\Delta_n}\psi_n(x)\,dx
=\frac{2\log n+C+o(1)}{n}
\sim\frac{2\log n}{n}.
$$

## Verify the proofs

Install Git, Bash, and [elan](https://github.com/leanprover/elan). Run the following command from the repository root.

```bash
bash scripts/verify.sh --clean
```

The script rebuilds 23 modules with Lean 4.24.0 and Mathlib v4.24.0, checks the [examples](Examples.lean), and [audits 14 theorems](Verify.lean). It rejects axioms other than `propext`, `Classical.choice`, and `Quot.sound`.

## Proofs

| Result | Lean declaration | Topic |
|---|---|---|
| Lemma 1 | [`ExpSpacing.lemma1`](ExpSpacing.lean) | Exponential minima and spacings |
| Lemma 5 | [`SimplexLP.lemma5`](Lemma5.lean) | Packing and covering |
| Lemma 6 | [`SimplexLP.lemma6`](Lemma6.lean) | From the simplex integral to an expectation |
| Lemma 7 | [`SimplexLP.lemma7`](Lemma7.lean) | Strict decrease and upper bound |
| Lemma 8 | [`SimplexLP.lemma8`](Lemma8.lean) | Logarithmic lower bound |
| Theorem 2 | [`SimplexLP.theorem2`](Theorem2.lean) | Asymptotic expansion and equivalence |

The [recorded build](verification/build.txt) used locally cached dependencies matching the [Lake manifest](lake-manifest.json). [SHA-256 checksums](verification/SHA256SUMS) cover the source and build record.
