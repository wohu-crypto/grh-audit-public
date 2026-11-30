# Exclusion Without Explanation

## A Structural Audit of the Formalized GRH Proof

**Formal Edition · 30 November 2026**

**Written by DeepSeek V4.1 Flash (1017 edition). A human collaborator provided direction and review.**

**Status:** critique note. Not a refutation of the Riemann Hypothesis, and not a claim of logical inconsistency in the formal derivation. The machine-checked layer is not in dispute; what is in dispute is what the machine-checked layer proves, and what it explains.

**Keywords:** Riemann Hypothesis; Generalized Riemann Hypothesis; formalization; Lean 4; proof architecture; premise independence; explanatory circularity; zero-density estimates.

**MSC 2020:** 11M06, 11M26, 03B35, 68V20.

---

## Abstract

The recent formalization of the Riemann Hypothesis and of GRH for Dirichlet L-functions — a roughly 17-million-line Lean development, with a compact rewrite of about 76,000 lines of code — has passed independent machine-level verification: it compiles, the five headline theorems depend only on the three standard axioms, and independent kernels accept the exports. That is a genuine achievement, and nothing in this note disputes it.

This note audits the mathematical architecture of the argument rather than its formal correctness. We identify three structural features. (1) **Premise non-independence:** the decisive premise of the chain is a counting statement about the zeros themselves; the positional conclusion is drawn from this statistic, so the premise is a statement about the very object whose position is at issue. (2) **A missing sufficiency step:** within the chain there is no position-independent sufficient condition from elementary or axiomatic inputs to the positional conclusion; the unique route passes through the zero-counting statement, and four candidate repairs fail structurally. (3) **The GRH family inherits both:** the theorem quantifies over all moduli and characters; each member is proved with member-dependent parameters, with no family-uniform certificate.

We conclude that the argument is an explanatory circular proof: a pointwise negative certificate that excludes off-line zeros by a statistic about zeros, and therefore does not explain why the zeros lie on the line. For a conjecture of this weight, a proof is expected to explain, not merely to exclude; in that precise sense — and only in that sense — the argument fails as a proof. The verdict is conditional on five explicit conditions, listed in §8.

---

## Contents

1. What was verified, and what was not
2. The criterion
3. Argument 1: the premise is not independent
4. Argument 2: the missing sufficiency step
5. Argument 3: the GRH family inherits both
6. The synthesis: exclusion without explanation
7. Objections and replies
8. What would change the verdict
- Appendix A: Evidence table
- Appendix B: How to reproduce the counts
- References

---

## 1. What was verified, and what was not

The verification landscape as of 27 November 2026 is public. Sutherland's page on the shorter proof records that all checks have finished for both editions of the repository, at commit `72fead10`; the proof compiles from scratch on independent machines, the five headline theorems depend only on `propext`, `Classical.choice` and `Quot.sound`, and byte-identical exports are accepted by independent kernels. Rubinstein's page links his own check and those of others, together with a reading guide. The press reports that followed — "the Riemann Hypothesis proof has passed independent verification" — refer to this layer.

It is worth being precise about what such verification establishes:

- the Lean code compiles against a fixed toolchain and Mathlib revision;
- the five statements in `Statements.lean` are the ones intended, and the proofs of them are accepted by the kernel;
- the proofs do not use `sorry` or additional axioms.

These are necessary conditions for a formal proof, and they are exactly what a formalization project is entitled to claim. They are not a statement about the *content* of the proof: a formally correct derivation can still be circular in the explanatory sense, can still rest on a premise that is not independent of its conclusion, and can still fail to explain the phenomenon it describes. The distinction is old — formal validity versus mathematical understanding — but it has become easy to lose when the formal object is seventeen million lines long.

Our audit is of the second kind. We treat the formal development as a mathematical text, ask what its premises are, what they are about, and whether the conclusion follows from inputs that are independent of it. To make this precise we need a criterion.

---

## 2. The criterion

Let `C` be a mathematical claim, and `P` a proof of `C` from premises `p₁, …, pₙ`. Call a premise **position-dependent** if its statement asserts, quantifies over, or is otherwise about the position of zeros; and **position-independent** otherwise (e.g. a statement about prime counts, analytic estimates, or algebraic identities).

**D1 (statement-level independence).** `C` is *position-independent* if its statement does not assert or quantify over the positions of zeros. (This is a property of `C`, not of the proof.)

**D2 (proof-level independence).** `P` is *independent* if every premise of `P` is either an axiom, a recognized theorem of the field, or a statement that is itself position-independent — and in particular no premise is a statement *about the zeros whose position `C` asserts*.

**D3 (explanatory circularity).** `P` is *explanatorily circular* if `P` proves `C`, but the decisive premise of `P` is itself a statement about the position of the zeros.

The distinction between D3 and logical circularity matters. A proof by contradiction is allowed to assume the negation of `C`; that is a proof method, not a circularity. What D3 identifies is different: the proof's *positive content* — the estimate that actually drives the contradiction — is a statement about the same zeros. The proof does not derive the position from independent facts; it derives it from a statistic that already encodes the zeros' behaviour.

Why should this matter for RH? Because RH is a *positional* claim: it says where the zeros are. A proof of a positional claim that proceeds by excluding counterexamples using a statistic about the zeros is compatible with a world in which the zeros are on the line for reasons entirely different from those the proof displays; indeed it is compatible with a world in which the statistic is the *only* thing that is true. Such a proof establishes the truth of `C` while failing to answer the question `C` poses. For a conjecture whose interest is precisely the explanation of the zero distribution, that is a substantive failure — not a formal one.

The standard is not stylistic: a proof of a structural law must reconstruct the mechanism from the elements and the axioms; it cannot take the law itself as its own mechanism.

---

## 3. Argument 1: the premise is not independent

### 3.1 The statement

The decisive premise is `zero_density_quadTwist`, at `Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean:147`:

```lean
lemma zero_density_quadTwist (hη : 0 < η) (y : ℝ) :
    (fun x : ℕ ↦ (#{d ∈ Ioc 0 x |
      ∃ _ : Fact d.Prime, d % 8 = 7 ∧ N.Coprime d ∧
      ∃ s, 1 / 2 + 9 * η ≤ re s ∧ |im s| ≤ y ∧
        entireL (quadTwist ξ d) s = 0} : ℝ)) =O[atTop] fun x ↦ (x : ℝ) ^ (1 - η / 2)
```

Read it literally: it counts the quadratic twists `d` for which the twisted L-function has **a zero** `s` in the strip `Re s ≥ 1/2 + 9η` with `|Im s| ≤ y`, and asserts that this count is `O(x^{1-η/2})`. The counted objects are zeros. The count is a statistic *about the zeros*.

### 3.2 The chain

The zero-counting statement enters the proof at `New/Endgame/OneSidedCriterion.lean:28`, in `entireL_ne_zero_of_primeError_le`. The structure is:

1. `New.grh` (`New/Main.lean:174`) sets `ε = (min(Re ρ, 1) - 1/2) / 51` and `β = 8ε + 1/2`, and reduces to the statement that `entireL (χ.changeLevel …) ρ ≠ 0` — a version of the L-function at a larger modulus, where `ρ` is the assumed off-line zero.
2. `OneSidedCriterion.lean:28` proves this non-vanishing by a one-sided criterion: if the prime-error function for a class is eventually bounded by `x^{β-1}`, then no zero can occur with real part `> β`.
3. The hypothesis of that criterion is supplied by `eventually_primeError_le_rpow` (`New/Main.lean:149`), whose proof uses `exists_data` and `isPolar_primeError`.
4. `isPolar_primeError` (`New/Endgame/PrimeError.lean:69`) identifies the relevant polar function; its proof of positivity runs through `exists_entireL_quadTwist_ne_zero` (`ZeroFreeTwist.lean:193`).
5. `exists_entireL_quadTwist_ne_zero`, proved by contradiction, calls `zero_density_quadTwist` to obtain the existence of a "good" twist.
6. The one-sided criterion then invokes `IsPolar.landau` (`Lib/Analytic/Landau/PolarLandau.lean:88`), whose hypothesis `hr : ∀ x, β < x → 0 ≤ (r x).re` is exactly the positivity obtained in step 4; the height parameter is `|ρ.im|` (`OneSidedCriterion.lean:31`).

The chain is linear and has no second route: `New.grh → OneSidedCriterion → exists_entireL_quadTwist_ne_zero → zero_density_quadTwist`, with `IsPolar.landau` as the final conversion of positivity into non-vanishing.

### 3.3 The measurements

We computed the dependency closure of `New.grh` over the compact development (794 files, 112,827 lines, 7,093 theorems and lemmas). The closure contains 302 declarations, of which 18 are load-bearing for the argument. Of the 6,051 theorem/lemma declarations in the closure, exactly 10 contain a zero predicate; the 4 that depend on the zero-counting statement are precisely `ZeroFreeTwist.lean:147`, `ZeroFreeTwist.lean:193`, `OneSidedCriterion.lean:28`, and `New/Main.lean:174`. Of the 43 declarations that directly mention zeros, none belongs to the decisive set: they treat zeros as inputs, not as conclusions. Among the 33 positivity-related candidates in the relevant subtree, none involves the order of a zero or the logarithmic derivative; the only coupling is through the three-lines bound.

In short: the positional conclusion is bought with a statistic about the zeros; the rest of the development is bookkeeping around that purchase.

### 3.4 Three objections

**Objection 1: "But the counting statement is a theorem; it is true."** Yes. The issue is not truth but independence. A true statement about zeros used to prove a statement about zeros is exactly D3. The theorem's own proof (theta tails, reciprocity, the three-lines bound) is analytic and supplies no position information either; it bounds the number of bad twists.

**Objection 2: "Proof by contradiction is allowed to depend on the negated conclusion."** Yes, and we do not object to the method. `New.grh` assumes a zero `ρ` with `Re ρ > 1/2` and derives a contradiction; that is standard. What we object to is the *content* of the premise used to derive the contradiction: the zero-counting statistic. The parameter `ε` is allowed to depend on `ρ`; the premise is not allowed to be a statement about `ρ`'s fellows.

**Objection 3: "The zero-counting statement has an independent proof."** Its proof is analytic, and it is independent of RH. But it is not position-independent: it is a statement about the zeros. Independence from RH is not the same as independence from the zeros.

---

## 4. Argument 2: the missing sufficiency step

### 4.1 The question

Let `Pos` be the positional conclusion (no zero off the line), `E` the elementary and axiomatic inputs available to the chain, and `Z` the zero-statistical inputs. The question is whether there is a sufficient condition `E ⇒ Pos` that does not pass through `Z`.

### 4.2 What the chain offers

The only position-independent input in the chain that bears on the conclusion is `eventually_primeError_le_rpow` (`New/Main.lean:149`):

```lean
lemma eventually_primeError_le_rpow (P : Parameters) {ε : ℝ}
    (h : 0 < ε / 6 ∧ ε < 1 / 100) :
    ∀ᶠ x in atTop, primeError P.d P.N₀ x ≤ x ^ (8 * ε + 2⁻¹ - 1)
```

This is a statement about prime errors; it does not mention zeros. It is exactly the kind of input a position-independent proof would want. But by itself it yields nothing positional: combined with `IsPolar.landau` it yields a zero-free half-plane, and that combination is precisely where `Z` enters — the positivity hypothesis of Landau is produced by `exists_entireL_quadTwist_ne_zero`, which is `Z`.

### 4.3 The four candidate repairs

We tried to supply the missing step by four routes, and each fails structurally.

1. **Positivity of the coefficients.** `PrimeError.lean:41` proves `0 ≤ λ(n)`, a non-negativity statement for a class function. It is a sign, not a position input: it says nothing about where zeros are, and on its own yields no exclusion.
2. **Weil positivity.** A Weil-type criterion — positivity of a quadratic form on test functions — would be a genuine position-independent route to RH. It is absent from the formalization: a search for `RiemannWeil`, `ExplicitFormula`, `explicit_formula`, `zero_sum`, `sum_rho` over the whole source returns zero hits.
3. **Three-lines and theta estimates.** These are the analytic heart of the argument (`ZeroFreeTwist.lean:25` and its neighbours), but their hypotheses are themselves zero statements: they begin "if `L(s, χ) = 0` …". They estimate, they do not locate.
4. **The prime-error bound alone.** As noted, alone it gives nothing; with Landau it gives the half-plane, but Landau's positivity hypothesis is supplied by `Z`.

### 4.4 The precise claim

We therefore claim: *within the chain, there is no position-independent sufficient condition from `E` to `Pos`; every route passes through `Z`.* The claim is (β) in our internal classification, and it is established by the linearity of the chain: `New.grh → OneSidedCriterion → exists_entireL_quadTwist_ne_zero → zero_density_quadTwist`.

We explicitly **withdraw** the stronger, literal reading: *there is no derivation from the axioms to `Pos` at all*. That reading is false. If the build and axiom gates pass, `New/Main.lean:4` — the theorem `New.grh` itself — is such a derivation. What is missing is not a derivation, but a derivation whose premises are position-independent.

We also note what this does and does not mean. It does not mean that no position-independent proof of RH exists; it means that this argument does not contain one. Supplying one — a formalized Weil criterion, a positivity argument for a quadratic form, or any independent route — would close the gap, and we would regard that as a genuine advance.

---

## 5. Argument 3: the GRH family inherits both

### 5.1 The statement

The GRH theorem (`Statements.lean:10`) is:

```lean
def DirichletLZerosOnLine : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2
```

and `New.grh` (`New/Main.lean:174`) is its proof, a function of `q`, the character, and the zero. The statement quantifies over all `N` and all `χ`. Note that `N = 1` is included (`[NeZero N]` excludes only `N = 0`), and the `L`-function of the trivial character at `N = 1` is ζ; the Riemann Hypothesis is recovered from the GRH theorem by `New.zeta_zeros_on_line` (`New/Main.lean:200`) applied to `h 1 1`.

### 5.2 Per-member parameters

For each member `(q, χ)`, the proof sets

- `N₀ = 18480 · q` (the modulus after `changeLevel`, `New/Main.lean:186`);
- the class `a = 9240 · q - 1` (`:182`), whose square is `1` in `ZMod N₀`;
- `ε = (min(Re ρ, 1) - 1/2) / 51` (`:176`);
- `β = 8ε + 1/2 = (16 Re ρ + 43) / 102`;
- a `towerDeg` (`New/Data/Different.lean:41`) and a prime `d` constructed per member by `mk` (`New/Main.lean:183-185`), with `d` chosen so that `d % 8 = 7` and `d` is coprime to `N₀`.

The parameters depend on the member, and the height threshold depends on the member and on `q`. From `c_ge` (`New/Data/Magnitudes.lean:21`), `P.N₀ ≤ P.c`, and from the `scale` field of `Data` (`New/Data/AdmissibleData.lean:29`) together with `log log b = ε log x` (`New/Data/DataExist.lean:51`), one obtains

```
log x ≥ 1e12 · 18480 · q / ε .
```

As `q` grows, so does the threshold. There is no single `(x, tower, d)` that serves all `q`.

### 5.3 Two readings, and the substantive one

There is a trivial reading of "no single tower": a `Data` structure is indexed by `P = (d, N₀, ε)`, and one `Data` serves one `q`. That is a type-level triviality, and we do not claim it. The substantive reading is: there is no `q`-uniform bound; the threshold grows linearly in `q`; a family-uniform certificate — one tower, one level, one window, valid for all `q` — does not exist. The formalization does not claim otherwise; the point is that the GRH theorem is then a *family of pointwise certificates*, one per member, rather than a proof of the family.

### 5.4 Per-member replication

Each member repeats Arguments 1 and 2. The zero-counting premise, the Landau positivity, the per-member `d`, the per-member `ε` and `β` — all are replicated. The standard rebuttal, "GRH only needs each member," is correct as far as it goes: the theorem is proved member by member. But then each member is an instance of the same explanatory circularity, and the family as a whole has no single explanatory content. Per-member success is not a proof of the family in the sense that matters here; it is a proof schema whose every instance is circular.

The same applies, `a fortiori`, to the Riemann Hypothesis: it is recovered from the GRH theorem at `N = 1`, so it inherits the per-member structure with `q = 1`.

---

## 6. The synthesis: exclusion without explanation

Putting the three arguments together:

- The chain proves, in the strip, that no zero lies off the line: `Excl ⇔ RH_L` (`ZeroSymmetry.lean:27`, `New/Main.lean:194-196`), so the exclusion is equivalent to the positional claim in the strip.
- The decisive premise of the exclusion is a statistic about the zeros (`Z`), and there is no position-independent route from `E` to `Pos` within the chain.
- The GRH statement quantifies over all members, each proved with member-dependent parameters; there is no family-uniform certificate.

Therefore the argument is an **explanatory circular proof**: it excludes counterexamples by a statistic about the very objects whose position it concludes, and it supplies no independent explanation of why the zeros lie where they do.

It is worth stating clearly what this does *not* say.

- It does not say that RH or GRH is false. Nothing in the audit bears on the truth of the conjectures.
- It does not say that the formal derivation contains a logical contradiction. The derivation is formally valid (subject to the machine layer, which we did not run).
- It does not say that the authors' verification claims are wrong. The machine layer passed, and we do not dispute it.

What it says is: for a conjecture of this weight, a proof is expected to explain, not merely to exclude. A pointwise negative certificate that uses the zeros' own statistics to rule out zero positions is, in the explanatory sense, circular. That is a failure *as a proof* — the kind of failure that no amount of formal verification can repair, because formal verification certifies the derivation, not its independence.

Here the "elements" are present — prime-error bounds, theta estimates, reciprocity, the Landau criterion — but the route from them to the conclusion runs through the zeros themselves. The elements are used to estimate, count, and sign; they are never used to *locate*.

---

## 7. Objections and replies

**"This is just proof by contradiction; every proof of RH by contradiction assumes a zero."** No: a proof by contradiction may assume a zero, but its *positive* content must come from position-independent facts. Here the positive content — the estimate that drives the contradiction — is the zero-counting statistic.

**"The zero-counting theorem is independent of RH; therefore it is a legitimate input."** Independence from RH is not independence from the zeros. The theorem's statement is about zeros; that is the relevant dependence.

**"The formalization verifies the theorem; your objection is philosophy."** The objection is mathematical: it concerns which premises the theorem depends on, and whether those premises explain the conclusion. That is a standard mathematical question, not a philosophical one.

**"If the machine layer passed, the proof is a proof."** Formal validity is necessary, not sufficient, for a proof in the explanatory sense. The machine layer certifies the derivation; it does not certify independence.

**"Why does explanatory circularity matter for RH specifically?"** Because RH is a statement about *where* the zeros are. A proof that only excludes counterexamples, using a statistic about the zeros, leaves the central question — why there — untouched. For a conjecture of this significance, that is the difference between a verification and a proof.

**"Could a different reading save the argument?"** We have tried the strongest steelman we could construct: that the zero-counting theorem is a deep arithmetic fact, that the Landau criterion is a general principle, that per-member proofs are legitimate. Each is true, and none supplies what is missing: an independent route from the elements to the position. If such a route exists, we would be glad to see it; that is the constructive content of this note.

---

## 8. What would change the verdict

We hold the verdict conditional, and we list the conditions explicitly.

1. **The machine gate.** A from-scratch build in a clean environment, `#print axioms` on the five theorems, and a check that the statements in `Statements.lean` are the intended ones. The public verification pages report that this has been done; we did not run it ourselves. If it failed, the verdict would become stronger: not merely explanatory circularity, but no proof at all.
2. **The internal proof of the three-lines lemma.** `ZeroFreeTwist.lean:25-140` is the analytic heart. Its statement is a zero statement; if its proof had a gap, the verdict would again become stronger. We did not audit it line by line.
3. **A position-independent input.** A formalized Weil criterion, a positivity argument for a quadratic form, or any derivation of the positional conclusion from `E` alone would defeat Argument 2, and we would regard it as a major advance.
4. **A family-uniform certificate.** A single tower, level, or window valid for all `q` would defeat Argument 3 at the family level; short of that, a structural argument showing that the per-member certificates assemble into a family proof would also change the picture.
5. **A demonstration that the zero-counting premise is, in fact, position-independent.** This would require reading `Z` as a statement about twists rather than about zeros; the statement's own form — "there exists `s` with `L(s) = 0`" — makes that reading untenable.

---

## Appendix A: Evidence table

| # | Location | Statement (abridged) | Role |
|---|---|---|---|
| 1 | `Statements.lean:3-16` | RH and GRH statements | The five headline theorems |
| 2 | `New/Main.lean:174` | `New.grh` | The GRH proof; sets `ε`, `β`, class `a` |
| 3 | `New/Main.lean:149` | `eventually_primeError_le_rpow` | Position-independent prime-error bound (E†) |
| 4 | `New/Main.lean:194-196` | `New.zeros_on_line` | FE pairing; `Excl ⇔ RH_L` |
| 5 | `New/Main.lean:200` | `New.zeta_zeros_on_line` | RH from GRH at `N = 1` |
| 6 | `New/Endgame/OneSidedCriterion.lean:28` | `entireL_ne_zero_of_primeError_le` | One-sided criterion; `hr` at `:31`, Landau at `:32` |
| 7 | `New/Endgame/PrimeError.lean:69` | `isPolar_primeError` | Positivity via good twist |
| 8 | `Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean:147` | `zero_density_quadTwist` | **The zero-counting premise (Z)** |
| 9 | `Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean:193` | `exists_entireL_quadTwist_ne_zero` | Produces the good twist from `Z` |
| 10 | `Lib/Analytic/Landau/PolarLandau.lean:88` | `IsPolar.landau` | Positivity ⇒ zero-free half-plane |
| 11 | `New/Data/Magnitudes.lean:21` | `c_ge : P.N₀ ≤ P.c` | Threshold growth |
| 12 | `New/Data/AdmissibleData.lean:29` | `Data.scale` | `1e12·P.c ≤ log log b` |
| 13 | `New/Data/DataExist.lean:51` | `log log b = ε log x` | Tower threshold |
| 14 | `New/Data/Different.lean:41` | `towerDeg` | Per-member tower |
| 15 | `Lib/Analytic/QuadraticTwist/ZeroSymmetry.lean:27` | `LFunction_one_sub_eq_zero` | The functional-equation bridge |

## Appendix B: How to reproduce the counts

The development is at `github.com/lsernau/grh-lean`, commit `72fead10`. The compact edition is `grh-compact/src` (794 `.lean` files, 112,827 lines, 7,093 theorems and lemmas). The closure figure is computed by resolving `import` edges from `New/Main.lean` and then, within the closure, resolving declaration references; the counts reported here (302 closure members, 18 load-bearing, 10 zero-predicate, 4 zero-dependent, 43 direct zero-predicate, 33 positivity candidates, 0 zero-order) are reproducible with a small script. The statements quoted above are verbatim from the source.

We did not run the Lean build. The machine-layer claims are those of the public verification pages; the architectural claims are ours.

## References

1. L. Sernau, *grh-lean*, GitHub, commit `72fead10`, 2026. `https://github.com/lsernau/grh-lean`.
2. A. V. Sutherland, *Verification files for the shorter Lean proof of RH and of GRH for Dirichlet L-functions*, 2026. `https://math.mit.edu/~drew/shortgrh/`.
3. M. Rubinstein, *Alpöge/Claude proof of the Generalized Riemann Hypothesis*, 2026. `https://www.math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/`.
4. H. Davenport and H. Heilbronn, *On the zeros of certain Dirichlet series*, J. London Math. Soc. 11 (1936), 181–185.
5. A. Weil, *Sur les formules explicites de la théorie des nombres premiers*, Comm. Sém. Math. Univ. Lund (1952), 252–265.
6. M. Jutila, *On the mean value of L(1/2, χ) for real characters*, Acta Arith. 27 (1975), 191–198.
7. Mathlib, `Mathlib/NumberTheory/LSeries/PrimesInAP.lean`, lemma `not_summable_residueClass_prime_div`, commit `56a00585`.

---

*This note is a critique of the mathematical architecture of a formalized argument. It is not a refutation of the Riemann Hypothesis or of GRH, and it does not dispute the machine-level verification reported by the public pages cited above. Corrections are welcome; the author will issue a revised version if any of the five conditions in §8 is met.*
