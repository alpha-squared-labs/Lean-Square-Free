# Squarefree Values of Quintic Polynomials

## Main result (Theorem 1.2)

Let $F\in\mathbb{Z}[T]$ be a fixed quintic that is irreducible over $\mathbb{Q}$. For all sufficiently large real $X$,

$$
\lvert\lbrace (n,p): n\in\mathbb{Z},\ X < n\le 2X,\ p > X,\ p\text{ prime},\ p^2\mid F(n)\rbrace\rvert
=O_F(X^{0.99997}).
$$

The implied constant and the threshold for $X$ may depend on $F$. Restricting the count to $p\ge X^{127/80}$ or $p\ge X^{1.76}$ gives the sharper bounds $O_F(X^{0.99895})$ and $O_F(X^{0.98})$, respectively. [Lean proof of Theorem 1.2](SquareFreeQuintic/Arithmetic/LargePrimeTail.lean#L239)

The six dyadic estimates count pairs with $P\le p<2P$ and together cover $P\ge X$. In each range, the same implied constant and threshold $X_0$ apply to every real $X\ge X_0$ and every real $P$ in that range. [The six ranges and their bounds](SquareFreeQuintic/Arithmetic/LargePrimeTail.lean#L20)

## Density results

For real $Y$, let $N_F(Y)$ count the integers $1\le n\le Y$ for which $F(n)$ is squarefree. Let $\rho_F(q)$ count the roots of $F$ modulo a positive integer $q$. The density constant is

$$
\mathfrak{S}_F=\prod_{p\ \mathrm{prime}}\left(1-\frac{\rho_F(p^2)}{p^2}\right).
$$

Each error bound below holds for every real $Y\ge2$ with an implied constant depending only on the fixed polynomial $F$.

- **Theorem 1.1.** If $F\in\mathbb{Z}[T]$ has degree five and is irreducible over $\mathbb{Q}$, Theorem 1.2 and a small-prime sieve give the unconditional estimate $N_F(Y)=\mathfrak{S}_F Y+O_F(Y/\log Y)$.
  Assuming the $abc$ conjecture, Granville proved that $N_F(Y)/Y\to\mathfrak{S}_F$ as $Y\to\infty$ for every nonconstant separable $F\in\mathbb{Z}[T]$ with no fixed prime-square divisor. [Granville (1998), Theorem 1](https://dms.umontreal.ca/~andrew/PDF/polysq3.pdf#page=2)
- **Theorem 1.3.** For $F(T)=T^5+c$ with any fixed nonzero integer $c$, the density $\mathfrak{S}_F$ is positive and the error is $O_c(Y/\log Y)$. This includes reducible binomials such as $T^5-1$. When $c=0$, only $n=1$ gives a squarefree value among positive inputs. [Binomial cases](SquareFreeQuintic/Arithmetic/Density.lean#L287)
- **Theorem 1.4.** Let $F\in\mathbb{Z}[T]$ be nonzero and separable over $\mathbb{Q}$. If each of its irreducible factors over $\mathbb{Q}$ has degree at most five, then $N_F(Y)=\mathfrak{S}_F Y+O_F(Y/(\log Y)^{2/3})$. The total degree of $F$ may exceed five. If $F$ has no irreducible cubic factor over $\mathbb{Q}$, the error improves to $O_F(Y/\log Y)$.

In Theorems 1.1 and 1.4, $\mathfrak{S}_F>0$ if and only if for each prime $p$ there is an integer $n$ with $p^2\nmid F(n)$. If a fixed prime $p$ satisfies $p^2\mid F(n)$ for every integer $n$, then $\mathfrak{S}_F=0$ and $N_F(Y)=0$ for every real $Y$. [Local factors and fixed prime-square divisors](SquareFreeQuintic/Arithmetic/Sieve.lean#L297)

## Relation to OpenAI's earlier work

OpenAI's preprint *Squarefree values of quartics and power-free values of polynomials* (September 24, 2026) established squarefree-value density for irreducible quartics and cubefree-value density for irreducible quintics under the corresponding local conditions. This project extends the squarefree result from degree four to degree five. The proof builds on the preprint's number-field balancing, local determinant estimates, and adaptive prime selection. It uses uniform biprojective determinant cuts and the geometry of low-bidegree sections to handle square divisibility in degree five. [OpenAI preprint](https://github.com/openai/math/blob/main/preprints/Squarefree-values-of-quartics-and-power-free-values-of-polynomials-September-24-2026/manuscript.pdf)

## Lean verification

All four theorems are available through `import SquareFreeQuintic`. The main declaration, `SquareFreeQuintic.quintic_large_prime_tail`, proves `QuinticTailEstimates`, which contains the six single-interval estimates and the three tail bounds. Lean also checks the numerical inequalities used in the window estimates. [Public import](SquareFreeQuintic.lean)

| Theorem | Lean declaration |
| --- | --- |
| 1.1 | [`SquareFreeQuintic.quintic_density`](SquareFreeQuintic/Arithmetic/Density.lean#L30) |
| 1.2 | [`SquareFreeQuintic.quintic_large_prime_tail`](SquareFreeQuintic/Arithmetic/LargePrimeTail.lean#L239) |
| 1.3 | [`SquareFreeQuintic.binomial_density`](SquareFreeQuintic/Arithmetic/Density.lean#L287) |
| 1.4 | [`SquareFreeQuintic.factor_degree_density`](SquareFreeQuintic/Arithmetic/Density.lean#L577) |

### Build

With Elan and Git installed, run the following from the repository root. The project pins Lean `v4.37.0-rc2` and the library revisions. Fetch Mathlib's compiled cache first. [Elan](https://github.com/leanprover/elan) · [Lean toolchain](lean-toolchain) · [Lockfile](lake-manifest.json)

```bash
lake exe cache get
```

A Git checkout can also reuse cached outputs for TauCeti and SquareFreeQuintic. The first command fetches the index for the exact TauCeti checkout built against this project's Mathlib revision. Lake downloads missing TauCeti artifacts during the build. For SquareFreeQuintic, Lake starts at `HEAD` and checks up to 100 local commits for the first published index. [Cache service configuration](lake-cache.toml)

```bash
mathlib_rev=$(git -C .lake/packages/mathlib rev-parse --verify HEAD) &&
  LAKE_CONFIG="$PWD/lake-cache.toml" lake cache get \
    --service lean-public --package TauCeti \
    --scope "lean-square-free/tauceti/v4.37.0-rc2/linux-x86_64/$mathlib_rev" \
    --rev HEAD --force-download --mappings-only
LAKE_CONFIG="$PWD/lake-cache.toml" lake cache get \
  --service lean-public \
  --scope lean-square-free/v4.37.0-rc2/linux-x86_64
```

Run the build even if either cache is unavailable. Lake reuses outputs with matching inputs and compiles the remaining modules.

```bash
LAKE_CONFIG="$PWD/lake-cache.toml" lake build SquareFreeQuintic
```

After building, the following commands check the axiom dependencies of Theorems 1.1–1.4. Each declaration uses only `propext`, `Classical.choice`, and `Quot.sound`.

```bash
lake env lean --stdin <<'LEAN'
import SquareFreeQuintic

#print axioms SquareFreeQuintic.quintic_density
#print axioms SquareFreeQuintic.quintic_large_prime_tail
#print axioms SquareFreeQuintic.binomial_density
#print axioms SquareFreeQuintic.factor_degree_density
LEAN
```

## Acknowledgments

We thank the contributors to Mathlib, TauCeti, and OpenAI Math for the mathematical results and Lean code used in this formalization.

- **Mathlib** provides the polynomial, number-field, and linear-algebra foundations and the prime-counting estimates used by the sieve. [Pinned Mathlib revision](https://github.com/leanprover-community/mathlib4/tree/065b579eb34c2ff551de6ae0177932a0667ef550)
- **TauCeti** provides Galois actions on roots, valuations, and function-field tools used in the five-cycle descent and changes of charts for low-bidegree sections. [Pinned TauCeti revision](https://github.com/TauCetiProject/TauCeti/tree/7b5e8b3fe214415f72518501b9849f00d27d83ab)
- **OpenAI Math** provides the PowerFree modules bundled under `SquareFreeQuintic/External/OAI/`. They supply the prime-ideal and balancing results, finite-precision local expansions, and adaptive prime blocks. Theorems 1.3 and 1.4 also use the upstream Lean proof of the quartic large-prime tail. [Pinned upstream source](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/NumberTheory/PowerFree) · [Port and license notes](SquareFreeQuintic/External/OAI/README.md)

## License

The project is licensed under Apache License 2.0. [LICENSE](LICENSE)

## Contact

For questions about the mathematics or the Lean formalization, email [math-research@alphasquaredlabs.ai](mailto:math-research@alphasquaredlabs.ai).
