# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Ptaszyński’s sharp skewness minimum for unidirectional unicyclic currents (Eq. 76)

## Original statement

    For every integer $N\ge 2$, let $k_i>0$ ($i=0,\ldots,N-1$) be the clockwise transition rates of a unidirectional $N$-state cycle. Define
    $$R_j(k)=\sum_{i=0}^{N-1}k_i^{-j},\qquad
    \mathcal S(k)=\frac{3R_2(k)^2}{R_1(k)^4}-\frac{2R_3(k)}{R_1(k)^3}.$$
    Prove the conjectured sharp minimum from Eq. (76),
    $$g(N)=\min_{k_i>0}\mathcal S(k)=-\frac{8-8N+N^2}{16(N-1)^2}.$$
    In particular, show that the lower bound holds for every positive rate vector and that the rate vector $(1/(N-1),1,\ldots,1)$ attains it. The common rate can be normalized to one because the expression is invariant under positive rescaling of all rates.
    Show also that $g(N)>-1/16$ for each finite $N\ge2$ and that $\lim_{N\to\infty}g(N)=-1/16$. Consequently the lower endpoint of Eq. (21) is the infimum over all finite unidirectional cycles.

## Source or original work

    Krzysztof Ptaszyński, Bounds on skewness and kurtosis of steady state currents, Phys. Rev. E 106, 024119 (2022), arXiv:2204.08421v4, DOI: 10.1103/PhysRevE.106.024119, §III E 1, Eq. (76), Fig. 4, p. 8, and Appendix, pp. 15–16. Eq. (21), p. 3, gives the state-independent interval.

## Definitions and assumptions

    All forward rates are strictly positive, all reverse rates are zero, and the number of states is an arbitrary natural number $N\ge2$. The skewness is the ratio of the third scaled current cumulant to the first, as in Eq. (3), with the winding-current cumulant formula obtained from Eqs. (A.1), (A.3), and (A.7)–(A.9). In the case $N=2$ the displayed attaining rates are both one. The assertion concerns the lower endpoint of $\mathcal S$ for unidirectional cycles.
