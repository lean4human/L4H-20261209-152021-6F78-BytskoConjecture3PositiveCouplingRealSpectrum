# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Bytsko’s Conjecture 3 on real spectra of positively coupled quantum-group spin chains

## Original statement

    Take an open chain of $N$ sites, each carrying the spin-$S$ representation $V^S$ of $U_q(\mathfrak{sl}_2)$ with $q=e^{i\gamma}$. Fix a spin channel $s$. Let $C_{S,S}=(\pi_S\otimes\pi_S)\Delta(C)$ be the two-site Casimir in Bytsko’s normalization, using (17) and (56). The projector onto the spin-$s$ summand is given by (60), with $[t]_\gamma=\sin(\gamma t)/\sin\gamma$.
    
    $$P^{S,s}=\prod_{\substack{0\le \ell\le 2S\\\ell\ne s}}\frac{C_{S,S}-[\ell]_\gamma[\ell+1]_\gamma I}{[s-\ell]_\gamma[s+\ell+1]_\gamma}.$$
    
    Let $P^{S,s}_{j,j+1}$ act as this projector on the indicated pair and as the identity on the other sites. Under the assumptions below, does every complex eigenvalue of the Hamiltonian (22) $H=\sum_{j=1}^{N-1}a_j P^{S,s}_{j,j+1}$ lie in $\mathbb R$?

## Source or original work

    Andrei G. Bytsko, Non-Hermitian spin chains with inhomogeneous coupling. Conclusion, Conjecture 3, p. 12 of arXiv:0911.4476v3.

## Definitions and assumptions

    Let $2S$ be a positive integer, $s\in\{0,\ldots,2S\}$, and $N\ge 2$ be an integer. Take real $\gamma$ with $0<|\gamma|<\pi/(2S)$ on the domain of the trigonometric formula. For each integer $\ell\in\{0,\ldots,2S\}$ with $\ell\ne s$, require $[s-\ell]_\gamma[s+\ell+1]_\gamma\ne0$. Each $a_j$ is real and strictly positive. Formula (22) allows the couplings to be equal.
