# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Dimensions of the constructed integer-energy states of the Enciso–Finkel–González-López–Rodríguez spin chain (Conjecture 1)

## Original statement

    For every spin content of the nearest-neighbor chain in (5), let $p$ be the number of spin labels present. For $k\in\{1,2,3\}$, let $d_k(\nu)$ be the complex dimension of the span of the states $\varphi_k(v)$ constructed in (42b)–(42d) from inputs $v$ of that spin content. Is it always true that
    $$
    d_1(\nu)=p-1,\qquad d_2(\nu)=p-1,\qquad d_3(\nu)=\binom{p-1}{2}\,?
    $$

## Source or original work

    A. Enciso, F. Finkel, A. González-López and M. A. Rodríguez. A novel quasi-exactly solvable spin chain with nearest-neighbors interactions. arXiv:0704.3046v1, 23 April 2007. DOI 10.1016/j.nuclphysb.2007.07.001. §3.1, “Example”, p. 24, conjecture 1 after Table 4. Equation (52) is on p. 19. “The inequalities (52) are always equalities.”

## Definitions and assumptions

    Let $N\ge 5$ be the number of sites and $n=2M+1\ge 2$ the number of spin labels. Take the increasing real solution $\xi_1<\cdots<\xi_N$ of (6) with cyclic indices $\xi_0=\xi_N$ and $\xi_{N+1}=\xi_1$. The multiplicities $\nu$ sum to $N$ and the spin content fixes the multiplicity of each label in every basis word occurring in $v$.
    
    Write $\Lambda$ for the average over simultaneous permutations of coordinates and spins. The three maps are obtained by applying $\Lambda$ to $x_1v$, $(x_1^2+(N-1)x_1x_2)v$ and $(x_1x_2(x_1-x_2)+2x_1)v$, respectively, and evaluating at $x=\xi$. For the second map, $v$ is symmetric under exchange of the first two spins and lies in $\Sigma'$ from (35). Equivalently, the sum of the coefficients of the cyclic neighboring monomials in $\Lambda(x_1x_2v)$ is a totally symmetric spin state. For the third map, $v$ is antisymmetric under that exchange and $p\ge 3$. The third span is zero for $p<3$, with $\binom{p-1}{2}=0$ in those cases.
