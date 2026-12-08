# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hanna’s residue-two conjecture for OEIS A397242

## Original statement

    Let $a(n)$ be the integer coefficients of the ordinary formal power series $A(x)=\sum_{n\ge0}a(n)x^n$ defined by
    $$A(x)=\exp\!\left(x+\sum_{m\ge2}\frac{m^2-1}{m^2}\,a(m)x^m\right).$$
    Prove that for every positive integer $n$, the following equivalence holds.
    $$a(n)\equiv 2\pmod 3\quad\Longleftrightarrow\quad n+2=3^i+3^j\text{ for some }0\le i<j.$$

## Source or original work

    OEIS A397242, third conjecture in COMMENTS (%C). Paul D. Hanna added it in revision #2 on June 19, 2026. It appears in revision #23, approved June 27, 2026. The defining equation is in NAME (%N).

## Definitions and assumptions

    The defining equation is read in $\mathbb Q[[x]]$ with $a(n)\in\mathbb Z$ and $a(0)=1$ as forced by the equation. The exponents $i,j$ are nonnegative integers.
