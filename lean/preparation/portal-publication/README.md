# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Jaffe’s conjectured fourfold lower bound for primitive Frobenius numbers

## Original statement

    Let $a$ and $b$ be coprime integers with $a,b\ge 2$. The classical Frobenius number $f(a,b)=ab-a-b$ is the largest integer that cannot be written as $ax+by$ with $x,y\in\mathbb{Z}_{\ge 0}$. Let $g(a,b)$ be the largest integer that cannot be written as $ax+by$ with $x,y\in\mathbb{Z}_{\ge 0}$ and $\gcd(x,y)=1$, taking $g(a,b)=+\infty$ if the set of missing integers has no greatest element.
    
    Does the inequality
    $$
    g(a,b)\ge 4f(a,b)
    $$
    hold for every such pair $a,b$?

## Source or original work

    Grace Natalie Jaffe, Denominators in the Farey Sequence, the Stern Sequence, and the Frobenius Problem with Relatively Prime Multipliers. First arXiv version, October 12, 2026. Section Seven, Conjecture Seven dot Two on page eighteen.

## Definitions and assumptions

    The generators satisfy $a,b\in\mathbb{Z}$, $a\ge 2$, $b\ge 2$, and $\gcd(a,b)=1$. Either ordering of the generators is allowed. Each coefficient may be zero, subject to the coprimality condition in the definition of $g(a,b)$.
