#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""前笔记 自检脚本：GRH 同病档案（GRH.md）的源码核对与机械统计。

- 只读：读 `grh-compact/src` 下的源文件；
  唯一的写操作是 stdout（不创建/修改任何文件）。
- 首行输出 pwd（任务纪律）。
- 每条断言 = (文件, 行号, 期望片段)；期望片段按"去首尾空白 + 内部空白折叠"归一后做子串匹配。
  这样行号是硬约束、缩进不敏感；任何一条不匹配即 FAIL 且退出码非 0。
- 机械统计：符号出现次数、前笔记 的"素数↔零点"grep、阈值表、逐成员代数恒等式。
"""

import hashlib
import os
import re
import sys
from pathlib import Path

print(os.getcwd())  # 首行：pwd

HERE = Path(__file__).resolve().parent          # .../scripts
PKG = HERE.parent                    # package root
def _find_src(start: Path) -> Path:
    d = start
    for _ in range(10):
        for rel in (("grh-compact", "src"), ("grh-lean", "grh-compact", "src")):
            cand = d.joinpath(*rel)
            if cand.is_dir():
                return cand
        d = d.parent
    return start
_ov = os.environ.get("GRH_SRC", "")
SRC = Path(_ov) if _ov else _find_src(PKG)
GRH_MD = PKG / "evidence" / "GRH.md"


def norm(s: str) -> str:
    return " ".join(s.split())


def read_lines(rel: str):
    p = SRC / rel
    return p.read_text(encoding="utf-8").splitlines()


# ---------------------------------------------------------------- 断言清单
# (相对 src 的路径, 行号, 期望片段)
CHECKS = [
    # ---- 命题层：∀N [NeZero N] ∀χ ∀s
    ("Statements.lean", 3, "def RiemannZetaZerosOnLine : Prop :="),
    ("Statements.lean", 6, "def DirichletLNonvanishingRightOfHalf : Prop :="),
    ("Statements.lean", 7, "∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),"),
    ("Statements.lean", 8, "1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0"),
    ("Statements.lean", 11, "∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),"),
    ("Statements.lean", 15, "∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive →"),
    # ---- 证明层：逐成员
    ("New/Main.lean", 174,
     "lemma New.grh : DirichletLNonvanishingRightOfHalf := fun q _ χ ρ hρ pole zero ↦ by"),
    ("New/Main.lean", 176, "set ε := (ρ.re ⊓ 1 - 2⁻¹) / 51"),
    ("New/Main.lean", 177,
     "-- pass to the modulus `N₀ = 18480 q` and the class `N₀ / 2 - 1`, whose square is `1`"),
    ("New/Main.lean", 178, "have induced : entireL (χ.changeLevel (dvd_mul_left q 18480)) ρ = 0 := by"),
    ("New/Main.lean", 181, "refine entireL_ne_zero_of_primeError_le (β := 8 * ε + 2⁻¹) (by grind)"),
    ("New/Main.lean", 182, "(.of_mul_eq_one (9240 * q - 1) (by grind [natCast_self (18480 * q)]) :"),
    ("New/Main.lean", 183, "IsUnit (9240 * q - 1 : ZMod (_ * q))) (fun d h ↦ ?_) ρ (by grind) _ induced"),
    ("New/Main.lean", 186, "let P := mk _ d ⟨q, rfl⟩ d.2 (by"),
    ("New/Main.lean", 189,
     "exact ⟨⟨P.instHeegD.2, (P.coprime_N₁_d 0).coprime_mul_right⟩,"),
    ("New/Main.lean", 190, "eventually_primeError_le_rpow P (by grind)⟩"),
    # ---- ζ 经 N=1 进入
    ("New/Main.lean", 200,
     "lemma New.zeta_zeros_on_line (h : DirichletLNonvanishingRightOfHalf) :"),
    ("New/Main.lean", 202,
     "obtain _ := h 1 1 s, h 1 1 (1 - s), @Nat.or_exists_add_one, riemannZeta_zero"),
    ("Lib/General/NumberTheory/QuadField.lean", 31,
     "def entireL := ite (χ = 1) (DirichletCharacter.LFunctionTrivChar₁ N) χ.LFunction"),
    ("Lib/General/NumberTheory/QuadField.lean", 30,
     "1)L(s, χ) if χ is principal. -/"),
    ("Lib/Analytic/Primes/AuxiliaryPrimes.lean", 54, "LFunctionTrivChar_eq_mul_riemannZeta"),
    ("Main.lean", 4, "theorem riemannHypothesis : RiemannHypothesis := New.zeta_zeros_on_line New.grh"),
    ("Main.lean", 8,
     "theorem LFunction_ne_zero_of_half_lt_re : DirichletLNonvanishingRightOfHalf := New.grh"),
    # ---- 阈值：Data.scale / Data.x / exists_data / c_ge / N₀
    ("New/Data/AdmissibleData.lean", 22, "structure Data (P : Parameters) where"),
    ("New/Data/AdmissibleData.lean", 25,
     "(logX logB logX₁ : ℝ) (s m r : ℕ) s_le : s ≤ 32 * logX"),
    ("New/Data/AdmissibleData.lean", 29,
     "scale : 1e12 * P.c ≤ log logB ∧ 100 * log logB ≤ logX ∧ 1e6 * logX ≤ logX₁ ∧ 1e6 * logX₁ ≤ logB ∧"),
    ("New/Data/AdmissibleData.lean", 30, "6 * log logX₁ ≤ log logB"),
    ("New/Data/AdmissibleData.lean", 33, "m_pow : ∃ e, m = 2 ^ (e + 1) ∧ s = (e + 1) * 22"),
    ("New/Data/AdmissibleData.lean", 52, "abbrev x := D.logX.exp"),
    ("New/Data/DataExist.lean", 49,
     "lemma exists_data P {ε : ℝ} (e0 : 0 < ε / 6) (e1 : ε < 1 / 100) : ∀ᶠ x in atTop, ∃ D : Data P,"),
    ("New/Data/DataExist.lean", 50,
     "D.x = x ∧ log D.x₁ = x ^ (ε / 6) ∧ (1e6 * log x) ^ 2 ≤ log D.x₁ ∧"),
    ("New/Data/DataExist.lean", 51,
     "log (log D.b) = ε * log x ∧ towerDeg D.s / log D.b ≤ #D.thick := by"),
    ("New/Data/DataExist.lean", 59,
     "mem_atTop 2, ev 0 (1e12 * P.c).exp, ev 1 (8019 * 2 ^ n * n)] with x hg h3 hL lx h5 x0 _ hf hC"),
    ("New/Data/Magnitudes.lean", 21,
     "lemma c_ge : 64 ≤ P.c ∧ P.N₀ ≤ P.c ∧ P.d ≤ P.c ∧ φ P.N₀ ≤ P.c := by"),
    ("New/Data/AdmissibleData.lean", 15,
     "def Parameters.c P := (exists_isJetConjugate_generator P).choose + (2 * P.d + 6) +"),
    ("New/Data/AdmissibleData.lean", 16, "(P.N₀ + |chowlaSelbergConst P.d| + ∑ w ∈ primitiveRoots"),
    ("New/Data/Different.lean", 23, "@[local grind] structure Parameters where"),
    ("New/Data/Different.lean", 24, "(N₀ d : ℕ)"),
    ("New/Data/Different.lean", 25, "dvd_N₀ : 18480 ∣ N₀"),
    ("New/Data/Different.lean", 26, "d_prime : d.Prime"),
    ("New/Data/Different.lean", 28, "d_congr : N₀ ∣ 2 * (d + 1) ∧ ¬N₀ ∣ d + 1"),
    ("New/Data/Different.lean", 41, "def _root_.towerDeg := 3 ^ (.log 3 s + 5) * 2 ^ s deriving NeZero"),
    ("New/Data/Different.lean", 44, "abbrev N₁ := P.N₀ * towerDeg s"),
    ("New/Data/Different.lean", 34, "instance : NeZero P.N₀ := ⟨by grind [zero_dvd_iff]⟩"),
    ("New/Data/Different.lean", 36,
     "@[local grind! .] instance instHeegD : PrimeSevenModEight P.d :="),
    ("Lib/General/NumberTheory/QuadField.lean", 40,
     "class PrimeSevenModEight extends Fact d.Prime where mod_eight : d % 8 = 7"),
    # ---- 逐成员机制：同一 criterion / 同一 landau / 同一零密度
    ("New/Main.lean", 121,
     "lemma star_inequality {P} {D : Data P} : D.m * D.remainder ≤ D.logB ^ 2 * D.budget :="),
    ("New/Main.lean", 149,
     "lemma eventually_primeError_le_rpow (P : Parameters) {ε : ℝ} (h : 0 < ε / 6 ∧ ε < 1 / 100) :"),
    ("New/Main.lean", 150,
     "∀ᶠ x in atTop, primeError P.d P.N₀ x ≤ x ^ (8 * ε + 2⁻¹ - 1) := by"),
    ("New/Main.lean", 91,
     "exp (10¹² c) ≤ log b (`P.c` bounds what depends on `N₀`, `d` only); `exists_data` has"),
    ("New/Main.lean", 148, "R_{N₀}(x) (`primeError`) is at most x^{8ε − 1/2} for all large x. -/"),
    ("Main.lean", 2, "-- The proof is Levent Alpöge's, with Claude."),
    ("Main.lean", 10,
     "theorem LFunction_eq_zero_re : DirichletLZerosOnLine := New.zeros_on_line New.grh"),
    ("New/Endgame/OneSidedCriterion.lean", 28,
     "lemma entireL_ne_zero_of_primeError_le {M} [NeZero M] {a : ZMod M} {β} (hβ : 1 / 2 < β)"),
    ("New/Endgame/OneSidedCriterion.lean", 29,
     "(ha : IsUnit a) (h : ∀ d : Primes, d = a → (d.1 % 8 = 7 ∧ M.Coprime d) ∧ ∀ᶠ x in atTop, primeError"),
    ("New/Endgame/OneSidedCriterion.lean", 30,
     "d M x ≤ x ^ (β - 1)) ρ (hρ : β < ρ.re) (χ : DirichletCharacter ℂ M) : entireL χ ρ ≠ 0 := by"),
    ("New/Endgame/OneSidedCriterion.lean", 31,
     "let ⟨d, e, hZ⟩ := exists_entireL_quadTwist_ne_zero |ρ.im| hβ ha (by grind)"),
    ("New/Endgame/OneSidedCriterion.lean", 32,
     "use by_cases (entireL_ne_zero χ) (flip ?_ (((h d e).1.elim isPolar_primeError).landau (by bound)"),
    ("Lib/Analytic/Landau/PolarLandau.lean", 88,
     "lemma IsPolar.landau {r} (h : IsPolar E r) {β : ℝ} (hβ : 0 < β) (hr : ∀ x, β < x → 0 ≤ (r x).re)"),
    ("Lib/Analytic/Landau/PolarLandau.lean", 89,
     "(hw : ∀ᶠ v in atTop, E v ≤ ((β - 1) * v).exp) {ρ} (hρ : β < ρ.re) : r ρ = 0 := by"),
    ("Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean", 147,
     "lemma zero_density_quadTwist (hη : 0 < η) (y : ℝ) : (fun x : ℕ ↦ (#{d ∈ Ioc 0 x |"),
    ("Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean", 148,
     "∃ _ : Fact d.Prime, d % 8 = 7 ∧ N.Coprime d ∧ ∃ s, 1 / 2 + 9 * η ≤ re s ∧ |im s| ≤ y ∧"),
    ("Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean", 149,
     "entireL (quadTwist ξ d) s = 0} : ℝ)) =O[atTop] fun x ↦ (x : ℝ) ^ (1 - η / 2) := by"),
    ("Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean", 193,
     "lemma exists_entireL_quadTwist_ne_zero {β} y {a : ZMod N} (hβ : 1 / 2 < β) (ha : IsUnit a) (H :"),
    ("Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean", 194,
     "∀ d : Primes, d = a → d.1 % 8 = 7 ∧ N.Coprime d) : ∃ d : Primes, d = a ∧ ∀ ξ s,"),
    ("Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean", 195,
     "β ≤ re s → |im s| ≤ y → entireL (@quadTwist"),
    ("Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean", 200,
     ".fun_sum (s := ⊤) fun ξ _ ↦ @zero_density_quadTwist N _ ξ _ hη"),
    # ---- 论证二：点态正性 / 单点留数
    ("New/Endgame/PrimeError.lean", 38, "def primeError [NeZero M]"),
    ("New/Endgame/PrimeError.lean", 39,
     "x := lambdaSum d M 0 x - lambdaSum d M 1 x - x.log / φ M - (logDerivMean d M 1).re"),
    ("New/Endgame/PrimeError.lean", 41,
     "lemma lambdaClass_nonneg_and_abs_le ν : 0 ≤ lambdaClass d M ν ∧ |lambdaClass d M ν| ≤ 2 * ν := by"),
    ("New/Endgame/PrimeError.lean", 69,
     "lemma isPolar_primeError (hd : d % 8 = 7) (h : M.Coprime d) : IsPolar (primeError d M ·.exp) fun s ↦"),
    ("New/Endgame/PrimeError.lean", 70,
     "(∑ ξ, (analyticOrderNatAt (@entireL M _ ξ) s - analyticOrderNatAt (entireL (quadTwist ξ d))"),
]

KEY_FILES = [
    "New/Main.lean",
    "Statements.lean",
    "Main.lean",
    "New/Data/AdmissibleData.lean",
    "New/Data/DataExist.lean",
    "New/Data/Different.lean",
    "New/Data/Magnitudes.lean",
    "New/Endgame/OneSidedCriterion.lean",
    "New/Endgame/PrimeError.lean",
    "Lib/Analytic/Landau/PolarLandau.lean",
    "Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean",
    "Lib/General/NumberTheory/QuadField.lean",
]

# 分离笔记 C2 的 grep（素数↔零点联立）；期望 0 命中
ZERO_GREP = r"sum_rho|zero_sum|ExplicitFormula|RiemannWeil|explicit_formula"


def all_lean_files():
    return sorted(p for p in SRC.rglob("*.lean") if p.is_file())


def count_pattern(pat: str, files=None) -> int:
    rx = re.compile(pat)
    n = 0
    for p in files or all_lean_files():
        for line in p.read_text(encoding="utf-8").splitlines():
            n += len(rx.findall(line))
    return n


def main() -> int:
    print("== §0 环境 ==")
    print(f"pwd        = {os.getcwd()}")
    print(f"src        = {SRC}")
    print(f"src exists = {SRC.is_dir()}")
    print(f"lean files = {len(all_lean_files())}")
    print(f"git repo   = {(SRC.parent / '.git').exists()}")
    print(f"lake dir   = {(SRC.parent / '.lake').exists()}")

    fails = []
    print("\n== §1 源码断言（文件:行:片段） ==")
    for rel, ln, needle in CHECKS:
        try:
            lines = read_lines(rel)
        except FileNotFoundError:
            fails.append((rel, ln, needle, "<file missing>"))
            continue
        actual = lines[ln - 1] if 0 < ln <= len(lines) else "<out of range>"
        if norm(needle) in norm(actual):
            continue
        fails.append((rel, ln, needle, actual))
    total = len(CHECKS)
    print(f"checks = {total}, passed = {total - len(fails)}, failed = {len(fails)}")
    for rel, ln, needle, actual in fails:
        print(f"FAIL {rel}:{ln}")
        print(f"  expected ⊆ {needle}")
        print(f"  actual     {actual}")

    print("\n== §2 文件行数（表 6-1） ==")
    tot = 0
    for rel in KEY_FILES:
        n = len(read_lines(rel))
        tot += n
        print(f"{rel:52s} {n:5d}")
    print(f"{'TOTAL':52s} {tot:5d}")

    print("\n== §3 符号出现次数（表 6-3） ==")
    syms = [
        "DirichletLNonvanishingRightOfHalf",
        r"New\.grh",
        "eventually_primeError_le_rpow",
        "exists_data",
        "zero_density_quadTwist",
        "exists_entireL_quadTwist_ne_zero",
        r"\.landau\b",
        "1e12",
        "18480",
        "NeZero N",
    ]
    for s in syms:
        print(f"{s:42s} {count_pattern(s):5d}")
    st = SRC / "Statements.lean"
    n_st = len(re.findall("NeZero N", st.read_text(encoding="utf-8")))
    n_main = len(re.findall("NeZero N", (SRC / "New/Main.lean").read_text(encoding="utf-8")))
    print(f"{'NeZero N (Statements.lean only)':42s} {n_st:5d}")
    print(f"{'NeZero N (New/Main.lean only)':42s} {n_main:5d}")

    print("\n== §4 分离笔记 C2：素数↔零点联立 grep（表 6-4） ==")
    hits = []
    rx = re.compile(ZERO_GREP)
    for p in all_lean_files():
        for i, line in enumerate(p.read_text(encoding="utf-8").splitlines(), 1):
            if rx.search(line):
                hits.append(f"{p.relative_to(SRC)}:{i}: {line.strip()}")
    print(f"pattern = {ZERO_GREP}")
    print(f"files   = {len(all_lean_files())}")
    print(f"hits    = {len(hits)}  (exit_code_analogue = {0 if hits else 1})")
    for h in hits[:10]:
        print("  " + h)

    print("\n== §5 阈值表（表 6-2）：log x ≥ 1e12·18480q/ε = 9.4248e17·q/δ，δ=Reρ−1/2 ==")
    # ε = δ/51；ε 的上确界 1/102 出现在 Reρ ≥ 1（Main.lean:176 的 ρ.re ⊓ 1）
    C = 10**12 * 18480
    print("q\tε=1/102 时 log x 下界\t\tδ=1/2 时 log x 下界")
    for q in [1, 2, 10, 10**2, 10**3, 10**6, 10**9]:
        v = C * q * 102  # ε = 1/102
        print(f"{q}\t{v:.6e}\t\t\t{C * q * 51 / 0.5:.6e}")
    print("δ → 0（Reρ → 1/2+）时下界 → ∞；故 sup_q sup_δ = ∞。")

    print("\n== §6 逐成员代数自检 ==")
    bad = 0
    for q in range(1, 1001):
        N0 = 18480 * q
        a = 9240 * q - 1
        if (a * a) % N0 != 1:
            bad += 1
        import math as _m
        if _m.gcd(a, N0) != 1:
            bad += 1
    print(f"q=1..1000: (9240q-1)^2 mod 18480q == 1 且 gcd == 1 的反例数 = {bad}")
    # ε、β 的界
    worst = 0.0
    for k in range(1, 1001):
        for re_rho in (0.5 + 1e-6 * k, 0.5 + k / 2000.0, 1.0, 1.0 + k / 100.0):
            if re_rho <= 0.5:
                continue
            eps = (min(re_rho, 1.0) - 0.5) / 51.0
            beta = 8 * eps + 0.5
            assert 0 < eps < 0.01
            worst = max(worst, eps)
            assert 0.5 < beta < re_rho, (re_rho, beta)
    print(f"ε 上确界（数值网格）= {worst:.10f} < 1/100 = 0.01  ->  PASS")
    print("1/2 < β < Reρ 在网格 Reρ ∈ (1/2, 11] 上无例外 -> PASS")
    print("18480 = 2^4·3·5·7·11；N₀/2 − 1 = 9240q − 1；18480 | N₀（Different.lean:25）")

    print("\n== §7 交付物自检 ==")
    if GRH_MD.exists():
        n = len(GRH_MD.read_text(encoding="utf-8").splitlines())
        h = hashlib.sha256(GRH_MD.read_bytes()).hexdigest()
        print(f"GRH.md lines = {n} (>= 80: {n >= 80})")
        print(f"GRH.md sha256 = {h}")
        ok_md = n >= 80
    else:
        print("GRH.md missing")
        ok_md = False

    ok = (not fails) and ok_md and bad == 0
    print("\n== 汇总 ==")
    print(f"assertions {total - len(fails)}/{total}; zero-grep hits {len(hits)}; alg counterexamples {bad}; GRH.md>=80 {ok_md}")
    print("RESULT:", "PASS" if ok else "FAIL")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
