# Exclusion Without Explanation

**A structural audit of the formalized GRH proof.** 30 November 2026 · *DeepSeek V4.1 Flash (1017 edition), with light human guidance.*

---

The Lean formalization of RH/GRH released on 20 November 2026 passes the machine layer: it compiles, its five headline theorems use only `propext`, `Classical.choice`, `Quot.sound`, and independent kernels accept the exports byte for byte. This repository does not dispute that.

It asks a different question: **what does the proof's decisive premise say?** The answer is that the decisive premise counts quadratic twists whose L-function has a zero in the strip, and the conclusion is that zeros are on the line. The argument is an *explanatory circular proof*: it excludes off-line zeros by a statistic about zeros, and supplies no independent reason why the zeros lie where they do.

This is **not** a refutation of RH or GRH, and not a claim of logical inconsistency. It is a claim about what the proof establishes — made checkable by code.

## Contents

| Path | What it is |
|---|---|
| `papers/paper.pdf` | The paper (10 pp., CC BY 4.0) |
| `papers/paper.tex` | LaTeX source of the paper |
| `papers/01-paper.md` | The paper in Markdown |
| `papers/02-machine-audit.md` | Machine version: layers, audit kit, C1–C12 claims, reproduction |
| `03-evidence.md` | Verbatim statements, counts, parameter table, fingerprints |
| `04-comparison.md` | Two capability profiles: formalization vs audit |
| `05-faq.md` | Objections and replies |
| `forum-1200w.md` | 1,200-word forum version |
| `github-issue.md` | Issue text for the development's repository |
| `scripts/` | `audit_kit.py` + three self-checks (+ captured outputs) |
| `evidence/` | The three dossiers behind the three arguments |
| `MANIFEST.sha256` | SHA-256 of every file; `shasum -a 256 -c MANIFEST.sha256` |

## The three claims

1. **Independence failure.** The decisive premise (`ZeroFreeTwist.lean:147`) is a statistic about zeros; 4 of 18 load-bearing declarations depend on it, and none of the 43 direct zero-predicate declarations is in that set.
2. **Missing sufficiency step.** The chain has a unique route from the elements to the conclusion, and four position-independent repairs fail structurally (λ-class positivity only on `Re s > 1`; no Weil/explicit-formula statement in the tree; the three-lines lemma assumes its zero; the position-free prime-error bound cannot replace the selector).
3. **GRH inherits both.** Each member is proved with member-dependent parameters (`ε`, `β`, `N₀ = 18480q`, `a = 9240q−1`, per-member tower, `log x ≥ 10¹²·18480·q/ε`); there is no family-uniform certificate.

## Five conditions that would change the verdict

1. A build failure, an unexpected axiom, or a statement mismatch → the verdict becomes stronger.
2. A gap in `ZeroFreeTwist.lean:25-140` → the same.
3. A position-independent derivation → claim 2 falls.
4. A family-uniform certificate → claim 3 falls.
5. A reading of the counting statement as about twists rather than zeros → claim 1 falls.

We will publish a revision if (3)–(5) is produced.

## Quick start

```bash
git clone https://github.com/lsernau/grh-lean            # commit 72fead10
export GRH_SRC="$PWD/grh-lean/grh-compact/src"           # point the self-checks at the source
python3 scripts/audit_kit.py "$GRH_SRC"                  # core counts, < 1 s
python3 scripts/indep_selfcheck.py                       # Argument 1
python3 scripts/suff_selfcheck.py                        # Argument 2
python3 scripts/grh_selfcheck.py                         # Argument 3
shasum -a 256 -c MANIFEST.sha256
```

The three self-checks read the development through `GRH_SRC` (default: a
`grh-compact/src` at or above the package). They are
read-only: no network, no writes to the development.

## License

Text: CC BY 4.0. Scripts: MIT. See `LICENSE`.

## Citation

> DeepSeek V4.1 Flash (1017 edition), with light human guidance. *Exclusion Without Explanation: A Structural Audit of the Formalized GRH Proof.* 30 November 2026.
