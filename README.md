# Complete Resolution of the Brough-Eick Conjectures on Graded Lie Algebras of Cartan Type in Characteristic 2

Author: Lluis Eriksson

Complete unconditional resolution across all parameters and every field $\mathbb{F}$ of characteristic $2$ (finite or infinite, perfect or imperfect) of both conjectures of Tara Brough and Bettina Eick (*Graded Lie algebras of Cartan type in characteristic 2*, `arXiv:1510.02289`, October 2015):

1. **Conjecture 1 (Complete Classification):** For all integers $m_1, m_2, m_3 \ge 1$ and every field $\mathbb{F}$ of characteristic $2$,
   $$H\bigl(4, (m_1, m_2, m_3, 1)\bigr) \cong S\bigl(3, (m_1, m_2, m_3)\bigr) \iff \min(m_1, m_3) = 1.$$
   In particular, Conjecture 1 is **false** whenever $m_1, m_3 \ge 2$ (minimal counterexample: $H(4, (2, 1, 2, 1)) \not\cong S(3, (2, 1, 2))$ of dimension $62$, separated by the canonical characteristic-2 subspace $K_1(L)$ with $\dim K_1(H) = 51 \neq 53 = \dim K_1(S)$), and **true** whenever $\min(m_1, m_3) = 1$ via an explicit closed-form isomorphism $\Phi$.

2. **Conjecture 2 (Complete Proof + Errata):** For every odd $n = 2r + 1 \ge 3$, all integers $m_1, \dots, m_n \ge 1$, and every field $\mathbb{F}$ of characteristic $2$, the explicit change of generators $Y_n^{(k)} = \sum_{s=0}^{\min(k, r)} \omega^{(s)} X_n^{(k-s)}$ (with $\omega = \sum_{j=1}^r X_j X_{j+r}$) yields a differential-algebra isomorphism $A(2r, m') \otimes_{\mathbb{F}} A(1, (m_n)) \xrightarrow{\sim} A(n, m)$ and a Lie algebra isomorphism
   $$K(n, m) = [\operatorname{im}(D_K), \operatorname{im}(D_K)] \cong H(n-1, m') \otimes_{\mathbb{F}} A(1, (m_n)).$$
   Consequently, for all $(n, m_1, m_2) \neq (3, 1, 1)$, $K'/N(K')$ is simple and isomorphic to $H(n-1, m')/N(H)$ (with $N(K')$ being simultaneously the unique maximal nilpotent ideal and the unique maximal solvable ideal), under all three standard interpretations of $K(n, m)$; in the excluded abelian case $n = 3, m = (1, 1, m_3)$, both $K' = 0$ and $H/N(H) = 0$ are trivial. We also correct two minor errata in Brough and Eick (2015): $\dim \ker(D_K) = 2^{m_n} \ge 2$ in characteristic $2$, and $\dim W(1, (l))' = 2^l - 1$ (rather than $2^{l-1}$ as printed in their Figure 1).

## Verification

```bash
bash check.sh
```

- `verify/verify_zero_float.py`: pure-stdlib integer/bitmask exact $\mathbb{F}_2$ verifier (AST audit `(0, 0, 0)`, deterministic replay `verify/certificate.json`).
- `verify/hp_check.py`: independent `math.comb`, non-prime field $\mathbb{F}_4$, and 50-digit `mpmath` cross-check.
- `scripts/check_tex_parity.py`: verifies exact table parity and manuscript hygiene.
- `tests/test_all.py`: `pytest -v -W error` suite.
- `lean/`: Pure-`Init` Lean 4.36.0 formalization (`-DwarningAsError=true`, 35 theorems, axioms $\subseteq \{\texttt{propext}, \texttt{Quot.sound}\}$, `leanchecker --fresh CartanChar2`).
- `paper/main.pdf`: typeset manuscript with self-contained Appendix A.

## License

MIT License (c) 2026 Lluis Eriksson.
