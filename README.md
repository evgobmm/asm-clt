# Global and one-point fluctuations of uniform alternating sign matrices

**Alexey Bufetov and Evgeny Obukhov**

We prove global and one-point central limit theorems for the height function of a uniformly random alternating sign matrix, equivalently the six-vertex model at the ice point with domain-wall boundary conditions.

Let $C_N(i/N,j/N)$ be the sum of the entries in the upper-left $i\times j$ rectangle of a uniformly random $N\times N$ alternating sign matrix. Interpolate bilinearly on each grid cell of $S=[0,1]^2$ and write $H_N=C_N-\mathbb E C_N$.

Let $c$ be the [limit shape](https://arxiv.org/abs/2612.02173) of $C_N/N$, $D$ its [liquid region](Challenge.lean#L31-L35) and $\tau$ the [surface tension](Challenge.lean#L85-L95) (negative entropy per cell). Set

$$
A_z = D^2\tau(\nabla c(z)),\qquad z\in D.
$$

## Theorem 1.1 · Global fluctuations

For $f\in C_c(D)$ put $X_N(f)=\int_D f(z)H_N(z)\,dz$. Define

$$
V(f)=\sup_{w\in C_c^\infty(D)}
\left\{
2\int_D f(z)w(z)\,dz -
\int_D \nabla w(z)^{\mathsf T} A_z\nabla w(z)\,dz
\right\}.
$$

Then $V$ is a finite nonnegative quadratic form. Write $Q(f,g)=(V(f+g)-V(f-g))/4$. For any $d\ge 1$ and $f_1,\ldots,f_d,f,g\in C_c(D)$,

$$
(X_N(f_i))_{i=1}^d \Longrightarrow \mathcal N_d\bigl(0,(Q(f_i,f_j))_{i,j=1}^d\bigr),
\qquad
\mathbb E[X_N(f)X_N(g)]\longrightarrow Q(f,g).
$$

[Statement](Challenge.lean#L115-L158) · [Proof](Solution.lean#L18-L30)

An earlier Lean proof of Theorem 1.1 was published on [Zenodo](https://doi.org/10.5281/zenodo.25250888) on 15 December 2026.

## Theorem 1.2 · One-point fluctuations

Let $z_N\in S$ converge to $z\in D$. Set $\sigma^2(z)=(2\pi\sqrt{\det A_z})^{-1}$. Then

$$
\frac{H_N(z_N)}{\sqrt{\log N}}\Longrightarrow \mathcal N(0,\sigma^2(z)),
\qquad
\frac{\operatorname{Var} C_N(z_N)}{\log N}\longrightarrow \sigma^2(z).
$$

[Statement](Challenge.lean#L160-L174) · [Proof](Solution.lean#L32-L42)

## Building the proofs

The project uses Lean 4.35.0 and Mathlib v4.35.0. With [elan](https://github.com/leanprover/elan) installed, run

```sh
lake exe cache get
lake build
```

## Checking the proofs

Comparator checks [Solution.lean](Solution.lean) against [Challenge.lean](Challenge.lean). On Linux with [bubblewrap](https://github.com/containers/bubblewrap) and user namespaces enabled, use a fresh checkout and run

```sh
lake exe cache get
lake comparator --config comparator.json
```

[Sources and authorship](formalization.yaml) · [Apache License 2.0](LICENSE)
