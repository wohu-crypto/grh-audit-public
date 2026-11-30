# Machine Audit

## What the machine layer establishes, and what the audit kit checks

This companion volume is the "machine version" of the package. It separates two layers that are easy to conflate:

- **The kernel layer** — the Lean derivation: does it compile, which axioms does it use, are the statements the intended ones. This layer belongs to the formalization project, and it has been independently checked. We report it, we do not dispute it, and we did not run it ourselves.
- **The architectural layer** — what the derivation's premises are, what they are about, and whether the conclusion follows from inputs independent of it. This layer is what the paper audits. It is checkable by static analysis of the source and by counting, and it is reproducible with the scripts in `scripts/`.

The point of this volume is that the two layers are genuinely different, and that the second one is where the substantive question lies.

---

## 1. The public machine layer

The compact development is `github.com/lsernau/grh-lean`, commit `72fead10`; the compact edition is `grh-compact/src` (794 `.lean` files, 112,827 lines). The public verification record, as of 27 November 2026:

| Check | Result | Source |
|---|---|---|
| From-scratch build of both editions | succeeds | Sutherland, `math.mit.edu/~drew/shortgrh/` |
| Five headline theorems | same statements in both editions | Sutherland |
| Axioms | `propext`, `Classical.choice`, `Quot.sound` only | Sutherland |
| Exports | byte-identical across machines | Sutherland |
| Independent kernels | accept the exports | Sutherland |
| Reading guide and statement check | published | Rubinstein, `math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/` |

What this establishes: the derivation is formally valid; the five statements are the intended ones; no `sorry` or extra axiom is used. That is exactly what a formalization project is entitled to claim, and it is a real achievement.

What it does not establish: that the derivation's premises are independent of its conclusion, or that the derivation explains the phenomenon. A kernel checks the derivation, not the architecture. This is not a criticism of the verification; it is a statement about what verification is.

---

## 2. The audit kit

The package ships four scripts. All are pure Python 3, have no dependencies, and read the source tree without modifying it.

| Script | Lines | SHA-256 (first 16) | What it checks |
|---|---|---|---|
| `scripts/audit_kit.py` | 103 | see `03-evidence.md` | core counts: files, lines, declarations, import closure, zero-declarations |
| `scripts/indep_selfcheck.py` | 776 | `6c7773ab62617302` | Argument 1: the closure's load-bearing set, the zero-predicate census, the Z-dependent set, the positivity candidates |
| `scripts/suff_selfcheck.py` | 340 | `3c1924f44b8e5462` | Argument 2: the position-independent candidate E†, the path uniqueness, the four repair candidates, the Pos/zero statistics |
| `scripts/grh_selfcheck.py` | 317 | `fa1eee79dd4e3786` | Argument 3: the quantifier structure, the ζ entry at `N=1`, the per-member parameters, the threshold `log x ≥ 1e12·18480q/ε` |

`audit_kit.py` is self-contained and reproduces the core counts in under a second:

```
python3 scripts/audit_kit.py
{
  "files": 794,
  "lines": 112827,
  "decls": 7057,
  "closure_files": 793,
  "closure_decls": 7052,
  "zero_decls_total": 8,
  "zero_decls_in_closure": 5,
  ...
}
```

The three self-check scripts are the ones used to produce the dossiers; each prints a PASS/FAIL line and exits non-zero on failure. They reproduce the following figures, which are the ones quoted in the paper:

| Figure | Value | Produced by |
|---|---|---|
| Files / lines | 794 / 112,827 | `audit_kit.py` |
| Theorems and lemmas | 7,093 | `suff_selfcheck.py` |
| Closure of `New.grh` | 302 declarations, 18 load-bearing | `indep_selfcheck.py` |
| Zero-predicate declarations in closure | 10 | `indep_selfcheck.py` |
| Zero-dependent (Z) load-bearing statements | 4: `ZFT:147`, `ZFT:193`, `OSC:28`, `Main:174` | `indep_selfcheck.py` |
| Direct zero-predicate declarations | 43, of which 0 in the decisive set | `indep_selfcheck.py` |
| Positivity candidates | 33, of which 0 involve zero order | `indep_selfcheck.py` |
| Pos definitions / Pos theorems | 4 / 6 (2 with zero hypotheses, 11 zero-conclusions that are not Pos) | `suff_selfcheck.py` |
| ζ entry | `N = 1` via `[NeZero N]`, `Main:202` `h 1 1` | `grh_selfcheck.py` |
| Threshold | `log x ≥ 1e12 · 18480 · q / ε` | `grh_selfcheck.py` |

Two definitional notes, stated because the counts differ slightly between tools:

1. **Declarations.** `audit_kit.py` counts lines beginning with `theorem`/`lemma` after comment stripping, with an optional attribute, `private`, `protected`, or `noncomputable` prefix; it reports 7,057. The dossier's definition (same, plus a broader attribute handling) reports 7,093. Both are reproducible; the difference is definitional, and neither figure carries the argument.
2. **Closure.** `audit_kit.py` follows `import` edges between files and reports 793 files (all but one file in `src`) and 7,052 declarations. The dossier's 302 is the *declaration-reference* closure from `New.grh`, a much tighter object. The paper uses the dossier's figure; the kit's figure is the file-level upper bound.

---

## 3. The machine-checkable claims

The paper's three arguments rest on the following claims, each of which is a finite, checkable statement about the source.

| # | Claim | Where | Checked by |
|---|---|---|---|
| C1 | `zero_density_quadTwist` counts `d` with an in-strip zero of the twisted L-function | `Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean:147-149` | `grep -n "zero_density_quadTwist" -A2`; `indep_selfcheck.py` |
| C2 | `exists_entireL_quadTwist_ne_zero` uses C1 in its proof | `ZeroFreeTwist.lean:193-196` | `indep_selfcheck.py` (chain edges) |
| C3 | The criterion's positivity hypothesis is instantiated at `|ρ.im|` | `New/Endgame/OneSidedCriterion.lean:31` | `sed -n '28,36p'`; `indep_selfcheck.py` |
| C4 | `IsPolar.landau` converts positivity into a zero-free half-plane | `Lib/Analytic/Landau/PolarLandau.lean:88` | `sed -n '88,92p'` |
| C5 | The four Z-dependent statements are exactly `ZFT:147/193`, `OSC:28`, `Main:174` | as listed | `indep_selfcheck.py` (closure census) |
| C6 | The position-independent candidate E† is `eventually_primeError_le_rpow` | `New/Main.lean:149-151` | `sed -n '149,152p'`; `suff_selfcheck.py` |
| C7 | The only route from `New.grh` to `Z` is through the four statements above | chain | `suff_selfcheck.py` (path uniqueness) |
| C8 | No Weil-type positivity is present | whole tree | `grep -rn "RiemannWeil|ExplicitFormula|explicit_formula|zero_sum|sum_rho"` → 0 |
| C9 | `New.grh` quantifies over `q`, `χ`, `ρ` | `New/Main.lean:174` | `sed -n '174,176p'` |
| C10 | `ε`, `β`, `N₀`, `a` are per-member | `New/Main.lean:176, 182, 186` | `grh_selfcheck.py` |
| C11 | `log x ≥ 1e12 · 18480 · q / ε` | `New/Data/Magnitudes.lean:21`, `AdmissibleData.lean:29`, `DataExist.lean:51` | `grh_selfcheck.py` |
| C12 | In the strip, exclusion is equivalent to the positional statement | `Lib/Analytic/QuadraticTwist/ZeroSymmetry.lean:27`; `New/Main.lean:194-196` | `sed`; `grh_selfcheck.py` |

None of these claims is a claim about the truth of RH or GRH. Each is a statement about what the development contains, and each can be checked against the pinned commit by anyone with the repository.

---

## 4. What a machine audit can and cannot decide

**Can:** count declarations; follow imports; read statements; verify that a given statement appears in a given file; verify that a name is used in a given proof; check quantifier structure; check the presence or absence of a lemma; reproduce every figure with a script.

**Cannot:** decide whether the kernel accepts a proof (that needs a Lean build and the toolchain); decide whether a statement is "the intended one" in a philosophical sense (that needs the statements file and a human reader); decide whether a premise is "independent" in the explanatory sense (that is D2/D3, a mathematical judgement; the machine can only report which statements the proof depends on).

The last point is the important one. The kernel layer and the architectural layer are different, and the second is not a formal property. The audit's contribution is to make the second layer as explicit and as checkable as the first: here are the premises, here is what they say, here is the unique route, here is what is missing.

---

## 5. Reproduction

```
git clone https://github.com/lsernau/grh-lean
cd grh-lean && git checkout 72fead10
python3 scripts/audit_kit.py grh-compact/src
python3 scripts/indep_selfcheck.py grh-compact/src
python3 scripts/suff_selfcheck.py grh-compact/src
python3 scripts/grh_selfcheck.py grh-compact/src
```

Expected: `audit_kit.py` prints the JSON shown in §2; each self-check script prints a PASS line and exits 0. Runtime: under one second for the kit, a few seconds for the self-checks.

We did **not** run `lake build`. The machine-layer figures in §1 are those of the public verification pages. The architectural figures in §2–§3 are ours.

---

## 6. The audit's own failure conditions

The audit is falsifiable, and we list what would falsify it:

1. A build failure, an unexpected axiom, or a statement mismatch in the machine layer would strengthen the verdict (from "explanatory circular" to "not a proof").
2. A gap in the internal proof of the three-lines lemma (`ZeroFreeTwist.lean:25-140`) would do the same.
3. A derivation of the positional conclusion from position-independent inputs would defeat Argument 2.
4. A family-uniform certificate (one tower, level, or window for all `q`) would defeat Argument 3 at the family level.
5. A reading of `Z` as a statement about twists rather than about zeros would defeat Argument 1; the statement's own form makes that reading untenable.

If any of (3)–(5) is produced, we will revise the paper. If (1) or (2) fails, the verdict becomes stronger, and the paper will say so.
