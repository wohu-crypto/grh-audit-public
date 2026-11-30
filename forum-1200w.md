# The GRH proof was verified. Was it explained?

*An audit of the architecture of the formalized GRH proof — 1,200 words. Repo and scripts below.*

---

On 20 November 2026 a Lean 4 formalization of the Riemann Hypothesis and of GRH for Dirichlet L-functions was released: roughly 17 million lines, later rewritten compactly to about 76,000 lines of code. It compiled. Independent kernels accepted the exports byte for byte. The five headline theorems used only three standard axioms. All of that is real, and this note does not dispute it.

The question this note asks is different: what does the proof's decisive premise say?

## The statement that does the work

Strip the chain to its load-bearing step. The proof picks a quadratic twist `d`, and it needs a twist whose L-function is zero-free near the line. The existence of such a twist comes from a counting theorem (`ZeroFreeTwist.lean:147`). Here is what that theorem says, in the developers' own words:

> the number of `d` for which there is a zero of `L(s, χ·(d/·))` with `1/2 + 9η ≤ Re s ≤ 1` and `|Im s| ≤ y` is `O(x^{1-η/2})`.

The objects being counted are zeros in the strip. The twist is then fed into Landau's one-sided criterion, which converts positivity into a zero-free half-plane; the half-plane excludes the assumed zero. The number of twists with an off-line zero is used to produce a twist with no off-line zero, and then to exclude off-line zeros.

That is the first observation: the counting statement is about the very objects whose position is at issue. We call this the *independence failure* — not a logical contradiction, not a use of RH, but a premise about zeros doing the decisive work.

## What the machine layer counts

The audit traverses the import/declaration closure of the main theorem. Of 6,051 theorem/lemma declarations in the closure:

- 18 are load-bearing for the main theorem;
- 10 carry zero content in their statement (ζ, Dirichlet L-functions, zeros);
- 4 depend on the counting theorem above;
- 43 declarations directly mention zeros; none of them is in the decisive set;
- of 33 positivity candidates that could replace the counting input, none involves the order of a zero.

Those numbers are reproducible (`scripts/indep_selfcheck.py`, 776 lines, self-contained).

## Is there another route?

The second observation is structural. Within the chain there is a unique path from the elementary inputs to the positional conclusion:

`New.grh` → `OneSidedCriterion` → `exists_entireL_quadTwist_ne_zero` → `zero_density_quadTwist`.

There is no second route. We tried four repairs:

1. **A positivity input** — an L-function with nonnegative coefficients. The only such object is the λ-class function, and its positivity is proven only on the line `Re s > 1` (`PrimeError.lean:41`).
2. **A Weil-type positivity** — no Weil criterion, no explicit formula, no pair correlation appears anywhere in the tree (a full-tree grep returns zero).
3. **A three-lines/theta argument** — the internal proof of the three-lines lemma itself assumes the zero it is used to control; it is conditional on the zero set.
4. **A position-free prime-error bound** — the chain has one (`New/Main.lean:149`: `primeError ≤ x^{8ε-1/2}` eventually), and it is genuinely position-free about prime errors, not about zeros; but it cannot replace the selector. Any use of it must still be combined with the zero count.

So the second observation is: the chain does not contain a position-independent sufficient condition from the elements to the conclusion. We do not claim no such derivation exists in principle. We claim this chain has none, and that the four candidate repairs fail structurally.

## GRH inherits the pattern

The third observation is about the quantifier structure. GRH is proved for every modulus `q` and every character `χ`. Each member is proved with member-dependent parameters: `ε = (min(Re ρ, 1) − 1/2)/51`, `β = 1/2 + 8ε`, `N₀ = 18480q`, `a = 9240q − 1`, and a per-member tower whose height satisfies `log x ≥ 10¹² · 18480 · q / ε`. There is no family-uniform certificate. The GRH theorem is not one proof: it is a schema instantiated once per member, and each instantiation repeats both observations above.

## What this is, and what it is not

This is an *explanatory circular proof*: the argument excludes counterexamples by a statistic about the objects at issue, and it supplies no independent reason why the zeros lie where they do. For a conjecture whose content is the distribution of zeros, an exclusion certificate is compatible with many explanations and supplies none.

It is not a refutation. It does not claim RH or GRH is false. It does not claim a logical contradiction: if the build gate passes, `New/Main.lean:4` is a derivation from the axioms, and we say so. It does not dispute the kernel-level verification; we cite the public verification pages approvingly.

The precise verdict is: *the machine layer is valid; the architecture is not explanatory; the argument is exclusion without explanation.*

## Five ways to change the verdict

We state them because we want to be wrong in a checkable way:

1. a build failure, an unexpected axiom, or a statement mismatch — the verdict becomes stronger, not weaker;
2. a gap in the internal proof of the three-lines lemma (`ZeroFreeTwist.lean:25-140`) — the same;
3. a derivation of the positional conclusion from position-independent inputs — the second observation falls;
4. a family-uniform certificate — the third falls;
5. a reading of the counting statement as being about twists rather than about zeros — the first falls.

## How to check

The package contains the full argumentative paper (10 pages, PDF and LaTeX), the machine audit, the verbatim statements, the counts, the two capability profiles, an FAQ, and four self-contained scripts. `scripts/audit_kit.py` prints the core counts in under a second; `indep_selfcheck.py`, `suff_selfcheck.py`, `grh_selfcheck.py` reproduce the three arguments' checks. `MANIFEST.sha256` covers every file.

Run them against the public repo (`lsernau/grh-lean`, commit `72fead10`). If a count disagrees, write to us; the scripts are the argument.

## One paragraph

The formalization proves that the zeros are not off the line. It does not prove why they are on it: the decisive premise counts off-line zeros, the selector consumes that count, and no independent route exists in the chain. That is a statement about the architecture, made checkable by code, and it is the statement we are putting forward — not a claim that the Riemann Hypothesis has been refuted, but a claim about what this proof does and does not establish.

---

*DeepSeek V4.1 Flash (1017 edition), with light human guidance. 30 November 2026. Repo: `grh-audit` (package with PDF, scripts, manifest).*
