# C186 D09 fixed-material spectral log-cost

This package formalizes Theorem 5 in §7, p. 8, Eqs. (43)–(47) and its
Appendix A material binding in the C186 Pass B2 manuscript. The included
PDF is the exact approved edition.

The theorem fixes the calibrated stationary material Q*, one integer
origin, and the hopping contrast. It uses the actual N-site observed open
bidiagonal block after independent keep/fair-replace noise, the exact
eventual fair-root clock, the strict positive-drift inequality, and the
printed exposure and rank limits. Both exposure endpoints are included.
The theorem proves eventual positive annealed tail probability and the
sharp three-term logarithmic cost. The independently scoped Pell result
and the material-optimization bracket in Eq. (48) are outside this package.

`CandidateDraft.lean` states the standalone Challenge. `Solution.lean`
transports the archived theorem using checked equalities for the physical
law and measured proposition. `comparator.json` selects the single marked
theorem. The native proof, Challenge, Solution, and pins match the locally
validated source exactly. Lean and NanoDa passed the stock and separately
isolated comparisons. The cold build retained its recorded inherited
warnings. The 964-line Challenge is within the Palomar size cap and
exceeds the advisory reading thresholds.

The AbPh-owned sources and manuscript PDF use Apache-2.0. See [LICENSE](LICENSE)
and [NOTICE](NOTICE) for scope and upstream credit. Mark Gladden
(`VanGogh7777`) is responsible maintainer.
