# Evidence

## Tables, quotations, and fingerprints

This volume collects the raw material: the statements quoted verbatim, the counts, the parameter table, and the fingerprints of every artifact. It is meant to be used alongside `02-machine-audit.md`.

---

## 1. Statements quoted verbatim

### 1.1 The zero-counting premise (Z)

`grh-compact/src/Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean:147-149`:

```lean
lemma zero_density_quadTwist (hη : 0 < η) (y : ℝ) : (fun x : ℕ ↦ (#{d ∈ Ioc 0 x |
    ∃ _ : Fact d.Prime, d % 8 = 7 ∧ N.Coprime d ∧ ∃ s, 1 / 2 + 9 * η ≤ re s ∧ |im s| ≤ y ∧
    entireL (quadTwist ξ d) s = 0} : ℝ)) =O[atTop] fun x ↦ (x : ℝ) ^ (1 - η / 2) := by
```

The counted set is a set of primes `d`; the property that selects them is *the existence of a zero* `s` with `Re s ≥ 1/2 + 9η` and `|Im s| ≤ y`. The statement is a statistic about the zeros.

### 1.2 The good-twist selector

`ZeroFreeTwist.lean:193-196` (statement):

```lean
lemma exists_entireL_quadTwist_ne_zero (y : ℝ) (hβ : 1 / 2 < β) (ha : IsUnit a)
    (h : ∀ d : ℕ, d.Prime → d % 8 = 7 → N.Coprime d →
      ∀ᶠ x in atTop, primeError d N x ≤ x ^ (β - 1)) :
    ∃ d, d.Prime ∧ d % 8 = 7 ∧ N.Coprime d ∧
      ∀ s, β ≤ re s → |im s| ≤ y → entireL (quadTwist ξ d) s ≠ 0
```

The proof is `by_contra!` and calls `zero_density_quadTwist` to produce a good `d`. This is the step that converts a count of *bad* twists into the existence of a *good* one.

### 1.3 The one-sided criterion

`grh-compact/src/New/Endgame/OneSidedCriterion.lean:28-36`:

```lean
lemma entireL_ne_zero_of_primeError_le (hβ : 1 / 2 < β) (ha : IsUnit a)
    (h : ∀ d : Primes, d = a → (d.1 % 8 = 7 ∧ M.Coprime d) ∧
      ∀ᶠ x, primeError d M x ≤ x ^ (β - 1)) (ρ : ℂ) (hρ : β < ρ.re) :
    entireL χ ρ ≠ 0 := by
  let ⟨d, e, hZ⟩ := exists_entireL_quadTwist_ne_zero |ρ.im| hβ ha (by grind)
  refine … (le_total · 1 |>.rec ?_ ?_) (.mono (tendsto_exp_atTop (h d e).2) …) hρ
```

The height parameter of the twist is `|ρ.im|`; the positivity hypothesis `hr` of Landau is discharged by the two-branch split at `x = 1`.

### 1.4 The position-independent candidate (E†)

`grh-compact/src/New/Main.lean:149-151`:

```lean
lemma eventually_primeError_le_rpow (P : Parameters) {ε : ℝ}
    (h : 0 < ε / 6 ∧ ε < 1 / 100) :
    ∀ᶠ x in atTop, primeError P.d P.N₀ x ≤ x ^ (8 * ε + 2⁻¹ - 1)
```

A bound on prime errors; no zeros in the statement.

### 1.5 The GRH statement and the RH statement

`grh-compact/src/Statements.lean:6-16`:

```lean
def DirichletLZerosOnLine : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

def RiemannZetaZerosOnLine : Prop :=
  ∀ s : ℂ, riemannZeta s = 0 → (¬∃ n : ℕ, s = -2 * ((n : ℂ) + 1)) → s ≠ 1 → s.re = 1 / 2
```

`New.grh` (`New/Main.lean:174`) is `fun q _ χ ρ hρ pole zero ↦ …`; the ζ case is `New.zeta_zeros_on_line` (`:200`), applied to `h 1 1`.

### 1.6 The functional-equation bridge

`ZeroSymmetry.lean:27`:

```lean
theorem LFunction_one_sub_eq_zero (h : LFunction χ s = 0) : LFunction χ (1 - s) = 0
```

This is why exclusion in the strip is equivalent to the positional statement: a zero with `Re < 1/2` is moved to one with `Re > 1/2`.

---

## 2. The counts

| Quantity | Value | Definition / source |
|---|---|---|
| Files in `grh-compact/src` | 794 | `find . -name '*.lean' \| wc -l` |
| Lines | 112,827 | `cat` all files, `wc -l` |
| Theorems and lemmas | 7,093 | dossier definition; 7,057 by `audit_kit.py` |
| Closure of `New.grh` | 302 declarations | `indep_selfcheck.py` |
| Load-bearing declarations | 18 | `indep_selfcheck.py` |
| Zero-predicate declarations in closure | 10 | `indep_selfcheck.py` |
| Zero-dependent load-bearing (Z) | 4 | `ZFT:147`, `ZFT:193`, `OSC:28`, `Main:174` |
| Direct zero-predicate declarations | 43 | `indep_selfcheck.py` |
| … of which in the decisive set | 0 | `indep_selfcheck.py` |
| Positivity candidates | 33 | `indep_selfcheck.py` |
| … involving zero order | 0 | `indep_selfcheck.py` |
| Pos definitions / Pos theorems | 4 / 6 | `suff_selfcheck.py` |
| Pos theorems with zero hypotheses | 2 (both with `Excl` antecedents) | `suff_selfcheck.py` |
| Zero-conclusions that are not Pos | 11 | `suff_selfcheck.py` |
| `log x` threshold | `≥ 1e12 · 18480 · q / ε` | `grh_selfcheck.py` |
| `ε` | `(min(Re ρ, 1) − 1/2) / 51` | `New/Main.lean:176` |
| `β` | `8ε + 1/2 = (16 Re ρ + 43) / 102` | `New/Main.lean:176` |
| `N₀` | `18480 · q` | `New/Main.lean:186` |
| `a` | `9240 · q − 1` | `New/Main.lean:182` |

---

## 3. The per-member parameter table

| Parameter | Value | Depends on | Location |
|---|---|---|---|
| `ε` | `(min(Re ρ, 1) − 1/2) / 51` | the zero `ρ` | `New/Main.lean:176` |
| `β` | `8ε + 1/2` | the zero `ρ` | `New/Main.lean:176` |
| `N₀` | `18480 q` | the modulus `q` | `New/Main.lean:186` |
| `a` | `9240 q − 1` | the modulus `q` | `New/Main.lean:182` |
| `d` | a prime `≡ 7 mod 8`, coprime to `N₀` | the member | `New/Main.lean:183-185` |
| tower | `towerDeg s = 3^(log₃ s + 5) · 2^s` | the member | `New/Data/Different.lean:41` |
| `log x` | `≥ 1e12 · N₀ / ε` | the member | `Magnitudes.lean:21`, `AdmissibleData.lean:29`, `DataExist.lean:51` |

The dependency column is the content of Argument 3: no row is uniform in the member.

---

## 4. Fingerprints

### 4.1 The three dossiers

| Dossier | Lines | Bytes | SHA-256 (first 16) |
|---|---|---|---|
| `evidence/Indep.md` | 208 | 26,717 | `db7da4dadfd9e0cb` |
| `evidence/Suff.md` | 163 | 20,490 | `cc907700e7fb9c98` |
| `evidence/GRH.md` | 276 | 24,717 | `1056ef665e4f58cb` |

### 4.2 The scripts (this package)

| Script | Lines | SHA-256 (first 16) |
|---|---|---|
| `scripts/audit_kit.py` | 103 | see README manifest |
| `scripts/indep_selfcheck.py` | 776 | `6c7773ab62617302` |
| `scripts/suff_selfcheck.py` | 340 | `3c1924f44b8e5462` |
| `scripts/grh_selfcheck.py` | 317 | `fa1eee79dd4e3786` |

The three self-check scripts are byte-identical to the ones used to produce the dossiers; their hashes were checked against the dossier build logs.

### 4.3 The package documents

The package manifest (SHA-256 of every file) is at the end of `README.md`; it is regenerated whenever a document changes.

---

## 5. The public verification record (as of 27 November 2026)

| Item | Value |
|---|---|
| Repository | `github.com/lsernau/grh-lean` |
| Commit | `72fead10` |
| Editions | `grh/` (readable, ~300,000 lines) and `grh-compact/` (794 files, 112,827 lines; ~76,000 lines of code) |
| Headline theorems | 5, in `Statements.lean` |
| Axioms | `propext`, `Classical.choice`, `Quot.sound` |
| Build | from scratch, both editions |
| Export | byte-identical across machines |
| Independent kernels | accept |
| Verification pages | Sutherland (`math.mit.edu/~drew/shortgrh/`), Rubinstein (`math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/`) |

This table is the machine layer; it is reported, not disputed. The audit's claims are in the previous sections, and they concern the architectural layer.
