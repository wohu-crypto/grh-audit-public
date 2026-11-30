# Two Capability Profiles

## What the formalization certifies, and what the audit certifies

This volume is the comparison the package exists to make. It is not a scoreboard, and it is not a claim that one system "beat" another. It is a comparison of what two kinds of work can certify, on the same object: the formalized GRH proof.

The two works are:

- **The formalization** — the ~17-million-line Lean development (compact edition: 794 files, 112,827 lines, ~76,000 lines of code), produced with heavy LLM assistance, machine-verified by independent checkers. Its task: construct a formal derivation of the five headline theorems.
- **The audit** — this package: four documents and four scripts, produced by an independent system, whose task is to determine what the derivation's premises are, what they are about, and whether the conclusion follows from inputs independent of it.

They answer different questions, and the comparison is interesting precisely because the questions are different.

---

## 1. The comparison

| Dimension | The formalization | The audit |
|---|---|---|
| Task | Construct a formal proof | Audit the proof's architecture |
| Output | 17M lines of Lean; 76k compact | 4 documents + 4 scripts (~1,500 lines of code) |
| Machine-checked | Yes: kernel, axioms, statements, exports | No: static analysis and counting, reproducible |
| Independent of the object | No — it *is* the object | Yes — it does not build on the proof |
| What it certifies | The derivation is valid | The premises are not independent; the sufficiency step is missing; the family is per-member |
| Explanatory content | Not claimed by the formalization | Three arguments, with counts and file:line evidence |
| Falsifiability | Kernel/axiom/statement mismatch | Five explicit conditions (§8 of the paper) |
| Human-checkable | Not at 17M lines; only via the kernel | Yes: an afternoon with the evidence table |
| Relation to RH | Proves the five theorems | Says what the five theorems do and do not explain |

The asymmetry is the point. The formalization's strength is *scale plus formal rigor*: it can carry a proof that no human could check line by line, and it can certify that the derivation is valid. The audit's strength is *independence plus diagnosis*: it can stand outside the object, count what the object depends on, and say precisely what is missing. Neither strength substitutes for the other.

---

## 2. Why more formalization cannot close the gap

A natural response to the audit is: "then formalize the missing step." But the missing step is not a lemma that can be added at the end; it is a *different kind of premise*. The chain's decisive premise is a statistic about zeros; what is missing is a position-independent input — a Weil-type positivity, a family-uniform certificate, or an independent route from the elementary inputs to the position. Adding lines to the existing chain cannot produce such an input, because the chain's route is linear: every path to the conclusion passes through the zero-counting statement (C7 in `02-machine-audit.md`). The gap is architectural, not syntactic.

This is the sharpest difference between the two works. The formalization can certify *any* derivation that is written down; it cannot certify that the derivation's premises are independent of its conclusion. That is not a defect of the formalization; it is what formal verification is. But it means that the question the audit asks is not one that the formalization, however large, can answer.

---

## 3. The audit's specific advantages

Stated plainly, and limited to what the artifacts show:

1. **Precision about what is missing.** The audit does not say "the proof is wrong"; it says: the decisive premise is Z (`ZFT:147`); the unique route is `New.grh → OSC:28 → ZFT:193 → ZFT:147`; there is no position-independent sufficient condition in the chain; four candidate repairs fail structurally. Each clause is checkable.
2. **Quantification of the architecture.** 18 load-bearing declarations; 10 zero-predicate in the closure; 4 zero-dependent; 43 direct zero-predicates with 0 in the decisive set; 33 positivity candidates with 0 involving zero order. These are not rhetorical; they are counts with scripts.
3. **The two-layer distinction.** The public discourse collapsed "passed verification" into "the proof is correct". The audit separates the kernel layer (which passed) from the architectural layer (which is the question). This distinction is itself a contribution.
4. **Reproducibility and size.** The audit is four scripts (~1,500 lines) and four documents; a human can check it in an afternoon. The formalization cannot be checked that way; that is its strength and its opacity.
5. **Falsifiability.** The audit lists five conditions that would change its verdict, including two that would *strengthen* it (a build failure or a gap in the three-lines lemma). A critique that states its own failure conditions is a different kind of object from a claim.
6. **The constructive alternative.** The audit says what a proof would need: a position-independent positivity input, or a family-uniform certificate. That is a research programme, not a complaint.

---

## 4. What the comparison does not show

- It does not show that the formalization failed at its own task. The formalization's task was to produce a machine-checked derivation, and it did; the machine layer passed. That is a landmark of formalization, and the audit does not dispute it.
- It does not show that the audit is a proof of anything. The audit is an argument about premises; it is not a formal derivation, and it does not claim to be.
- It does not show that scale is worthless. Scale is what makes a 17M-line formalization possible; the audit's smallness is a consequence of its different task.
- It does not settle the truth of RH or GRH. Nothing in either work does.

What it does show is that the two works certify different things: one certifies the derivation, the other diagnoses the architecture. On the question that matters for a proof of RH — *does the argument explain why the zeros are where they are?* — the formalization is silent, and the audit answers: no, it excludes without explaining.

---

## 5. A note on the comparison's fairness

Both works were produced with heavy LLM assistance, on the same object, within days of each other. The comparison is fair in the only sense that matters here: both are public, both are reproducible (the formalization by building it, the audit by running four scripts), and both state what they claim. The audit's claims are narrower than the formalization's, and that is deliberate: a critique that claimed as much as the object would be another formalization, and would inherit the same silence.

The interesting result is not that one system is "better". It is that the two systems, given the same object, produced two different kinds of certified knowledge: one about the derivation, one about its premises. A mature mathematical culture needs both, and the current discourse — "the proof passed verification" — has only the vocabulary for the first.
