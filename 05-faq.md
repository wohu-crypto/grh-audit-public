# Questions and Objections

## The six standard replies, and the practical ones

This volume collects the objections we expect, with the responses. It is a companion to §7 of the paper, expanded.

---

## 1. "This is just proof by contradiction. Every proof of RH by contradiction assumes a zero."

A proof by contradiction may assume a zero; that is a proof method. What the audit objects to is not the method but the *content of the premise that drives the contradiction*. In this chain the driving premise is `zero_density_quadTwist`: a bound on the number of twists whose L-function has a zero in the strip. The proof assumes one zero and derives a contradiction from a statistic about *all* zeros of a family of twists. The statistic is about the same objects whose position is at issue.

A useful test: if the statistic were replaced by "there are no zeros off the line", the proof would be trivially circular. The actual statistic is weaker, but it is still about zeros. That is D3.

---

## 2. "The zero-counting theorem is independent of RH; therefore it is a legitimate input."

Independence from RH is not independence from the zeros. The theorem's statement is about zeros: it counts twists with an in-strip zero. A premise can be independent of the *conclusion* (it does not mention RH) and still be about the *object* (it mentions zeros). D1/D2 are about the object, not about the conjecture's name.

This is the distinction the audit turns on: the question is not "does the proof use RH?" (it does not) but "does the proof's decisive premise describe the zeros whose position it concludes?" (it does).

---

## 3. "The formalization verifies the theorem; your objection is philosophy."

The objection is mathematical. It concerns (i) which premises the theorem depends on, (ii) what those premises say, and (iii) whether the conclusion follows from inputs independent of it. Each is a standard mathematical question, answerable by reading the statements and counting. The audit answers them with file:line evidence and scripts.

The philosophical version of the question — "what is explanation?" — is not what the audit claims to settle. The audit's claim is narrower: the decisive premise is a zero statistic, and there is no position-independent route in the chain. That is a statement about the text.

---

## 4. "If the machine layer passed, the proof is a proof."

Formal validity is necessary, not sufficient, for a proof in the explanatory sense. The kernel certifies the derivation; it does not certify independence, and it does not certify that the premises explain the conclusion. A formally valid derivation of "all zeros are on the line" from "the zeros are distributed thus" is still a derivation from a statement about zeros.

This is not a fringe view: the distinction between verification and explanation is the reason mathematicians read proofs, not just check them.

---

## 5. "Why does explanatory circularity matter for RH specifically?"

Because RH is a positional claim: it says *where* the zeros are. A proof that only excludes counterexamples, using a statistic about the zeros, leaves the central question — why there — untouched. For a conjecture whose interest is the distribution of zeros, an exclusion certificate is compatible with many explanations and supplies none. The standard for a proof of RH is not "no counterexample can exist"; it is "here is why the zeros are on the line".

---

## 6. "Could a different reading save the argument?"

We tried the strongest steelman we could construct:

- **The counting theorem is deep arithmetic.** True, and irrelevant to independence: depth does not change what the statement is about.
- **Landau's criterion is a general principle.** True; it converts positivity into a zero-free region. The positivity it consumes is produced by the zero count.
- **Per-member proofs are legitimate.** True; the GRH theorem is proved member by member. But then each member repeats the same pattern, and the family has no single explanatory content.

None of these supplies the missing item: a position-independent route from the elements to the position. If such a route exists, we would be glad to see it; that is the constructive content of the audit.

---

## 7. Practical questions

**"Why not post this as a refutation?"** Because it is not one. The machine layer passed; the derivation is valid; RH and GRH are not shown false. A refutation claim would be false, and would discredit the audit. The precise claim — explanatory circularity, conditional verdict — is stronger because it is true.

**"Why the compact edition and not the 17M-line one?"** The compact edition is the readable, machine-verified rewrite (794 files, 112,827 lines); the 17M-line development is the original. The architecture is the same, and the compact edition is the one a human can audit. The counts in this package are from the compact edition; the statements are shared.

**"What about the 45-page and 265-page guides?"** They explain the proof's structure; they do not address the independence question. They are useful for reading the chain, and the audit used them.

**"What if the authors respond?"** We would welcome it. The five conditions in §8 of the paper are the agenda: a build/axiom check (which the public pages already report), an internal audit of the three-lines lemma, a position-independent input, a family-uniform certificate, or a reading of `Z` as a statement about twists. Any of the last three would change the verdict, and we would revise.

**"Is this a comparison with Claude?"** It is a comparison of two kinds of certified knowledge, on the same object (see `04-comparison.md`). The formalization certifies the derivation; the audit diagnoses the architecture. The comparison is fair because both are public and reproducible, and because both state what they claim.

---

## 8. One-paragraph summary for a forum

The formalized GRH proof passes the kernel layer: it compiles, uses only the three standard axioms, and its statements are the intended ones. The audit asks a different question: what does the derivation's decisive premise say? It says that the number of quadratic twists with an in-strip zero is small — a statistic about the zeros. The chain then uses this statistic, through a good-twist selector and Landau's criterion, to exclude off-line zeros. There is no position-independent route from the elementary inputs to the conclusion; four candidate repairs fail structurally; the GRH theorem replicates the pattern per member. The result is an explanatory circular proof: exclusion without explanation. This is not a refutation of RH, and not a claim of logical inconsistency; it is a claim about what the proof does and does not establish, and it is falsifiable in five stated ways.
