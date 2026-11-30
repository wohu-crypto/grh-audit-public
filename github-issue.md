# Issue: an audit note on the architecture (not a bug report)

We have audited the *architecture* of this development, not its formal correctness, and we are posting the result here because this is where the chain is most readable.

**Summary.** The machine layer is valid — we cite the verification pages approvingly. The mathematical architecture, however, is an *explanatory circular proof*: the decisive premise is a statistic about the zeros, and the conclusion is about the zeros' position.

**Five checkable points (all file:line, against `72fead10`):**

1. The decisive premise is about zeros: `Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean:147` counts twists `d` whose `L(s, ξ·(d/·))` has a zero with `1/2+9η ≤ Re s ≤ 1`, `|Im s| ≤ y`.
2. The only route from the elements to the conclusion is `New/Main.lean:174 → New/Endgame/OneSidedCriterion.lean:28 → ZeroFreeTwist.lean:193 → :147 → :25`.
3. Of 18 load-bearing declarations, 4 depend on that count; of 43 declarations that directly mention zeros, none is in the decisive set; of 33 positivity candidates, none involves the order of a zero.
4. Four position-independent repairs fail structurally: λ-class positivity is proven only on `Re s > 1` (`New/Endgame/PrimeError.lean:41`); no Weil/explicit-formula/pair-correlation statement occurs in the tree (grep = 0); the three-lines lemma's own proof assumes the zero; the position-free prime-error bound `New/Main.lean:149` cannot replace the selector.
5. GRH is per-member: `ε = (min(Re ρ,1) − 1/2)/51`, `β = 1/2+8ε`, `N₀ = 18480q`, `a = 9240q−1`, and `log x ≥ 10¹²·18480·q/ε` (`New/Data/Magnitudes.lean:21`, `New/Data/AdmissibleData.lean:29`, `New/Data/DataExist.lean:51`). There is no family-uniform certificate.

**What we do not claim.** RH/GRH are not shown false; we do not claim a logical contradiction; if the build gate passes, `New/Main.lean:4` is a derivation from the axioms, and we say so.

**Five conditions that would change our verdict** (we would publish a revision): a build/axiom/statement failure; a gap in `ZeroFreeTwist.lean:25-140`; a position-independent derivation; a family-uniform certificate; a reading of the count as being about twists rather than zeros.

**Where to check.** The package (paper in PDF/LaTeX, machine audit, verbatim statements, four self-contained scripts, `MANIFEST.sha256`) is at `the package root`; the four scripts re-derive every count in under a second each. If a count disagrees with yours, we would like to know — the scripts are the argument.

We are not asking for a change to the code. We are asking for a sentence in the README acknowledging that the argument excludes off-line zeros by a statistic about zeros, so that readers can weigh what has been established.
