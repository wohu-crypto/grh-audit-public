#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""suff_selfcheck.py —— 论证二档案《Suff.md》自检（任务 前笔记）

用法：
    python3 scripts/suff_selfcheck.py

它做四件事，全部只读源码与档案：
  A. 逐条核对档案中承重断言的 (file, line, 内容) 锚点；
  B. 机械统计 New.grh 的 import 闭包、Pos 型定义/定理数、零陈述定理数；
  C. 核对档案内的 STATS 块与本次计算是否一致（防止"造数"）；
  D. 核对档案结构（≥80 行、§1–§7 齐备、每条 src/...lean:NN 引用落在非空行）。

退出码 0 = 全部通过；1 = 有任何不符（逐条打印）。
首行输出为 pwd（纪律要求）；不联网、不写仓库。
"""
import os
import re
import sys

print(os.getcwd())  # 纪律：首行打印 pwd

HERE = os.path.dirname(os.path.abspath(__file__))
PKG = os.path.dirname(HERE)
def _find_src(start):
    d = start
    for _ in range(10):
        for rel in (("grh-compact", "src"), ("grh-lean", "grh-compact", "src")):
            cand = os.path.join(d, *rel)
            if os.path.isdir(cand):
                return cand
        d = os.path.dirname(d)
    return start
_ov = os.environ.get("GRH_SRC", "")
SRC = _ov if _ov else _find_src(PKG)
REPO = os.path.dirname(SRC)
DOC = os.path.join(PKG, "evidence", "Suff.md")

FAILS = []


def fail(msg):
    FAILS.append(msg)


def read_lines(path):
    with open(path, encoding="utf-8") as f:
        return f.read().splitlines()


def norm(s):
    return re.sub(r"\s+", " ", s).strip()


# ---------------------------------------------------------------- A. 锚点
# (相对 src 的路径, 行号, 该行必须包含的子串)
ANCHORS = [
    # 命题层：Pos / Excl / RH
    ("Statements.lean", 3, "RiemannZetaZerosOnLine : Prop"),
    ("Statements.lean", 4, "s.re = 1 / 2"),
    ("Statements.lean", 6, "DirichletLNonvanishingRightOfHalf : Prop"),
    ("Statements.lean", 10, "DirichletLZerosOnLine : Prop"),
    ("Statements.lean", 14, "PrimitiveDirichletLZerosOnLine : Prop"),
    ("Main.lean", 4, "riemannHypothesis : RiemannHypothesis := New.zeta_zeros_on_line New.grh"),
    ("Main.lean", 6, "riemannZeta_eq_zero_re : RiemannZetaZerosOnLine"),
    ("Main.lean", 8, "LFunction_ne_zero_of_half_lt_re : DirichletLNonvanishingRightOfHalf := New.grh"),
    ("Main.lean", 12, "LFunction_eq_zero_re_of_isPrimitive"),
    ("Main.lean", 10, "LFunction_eq_zero_re : DirichletLZerosOnLine := New.zeros_on_line New.grh"),
    # 主链
    ("New/Main.lean", 121, "lemma star_inequality"),
    ("New/Main.lean", 149, "lemma eventually_primeError_le_rpow"),
    ("New/Main.lean", 174, "lemma New.grh : DirichletLNonvanishingRightOfHalf"),
    ("New/Main.lean", 181, "entireL_ne_zero_of_primeError_le"),
    ("New/Main.lean", 190, "eventually_primeError_le_rpow P"),
    ("New/Main.lean", 194, "lemma New.zeros_on_line"),
    ("New/Main.lean", 195, "LFunction_one_sub_eq_zero"),
    ("New/Main.lean", 200, "lemma New.zeta_zeros_on_line"),
    # 单侧判据：排除
    ("New/Endgame/OneSidedCriterion.lean", 28, "lemma entireL_ne_zero_of_primeError_le"),
    ("New/Endgame/OneSidedCriterion.lean", 29, "d.1 % 8 = 7"),
    ("New/Endgame/OneSidedCriterion.lean", 30, "entireL χ ρ ≠ 0"),
    ("New/Endgame/OneSidedCriterion.lean", 31, "exists_entireL_quadTwist_ne_zero |"),
    ("New/Endgame/OneSidedCriterion.lean", 32, ".landau"),
    ("New/Endgame/OneSidedCriterion.lean", 73, "exists_window_sub_mul_le"),
    # 元素侧：lambda 类与 primeError
    ("New/Endgame/PrimeError.lean", 38, "def primeError"),
    ("New/Endgame/PrimeError.lean", 41, "lambdaClass_nonneg_and_abs_le"),
    ("New/Endgame/PrimeError.lean", 52, "re_logDerivMean_one"),
    ("New/Endgame/PrimeError.lean", 60, "primeError_eq_sum"),
    ("New/Endgame/PrimeError.lean", 69, "isPolar_primeError"),
    # 体积/簿记侧
    ("New/Endgame/ShortAndEnough.lean", 48, "heightPerRow_le"),
    ("New/Endgame/ShortAndEnough.lean", 86, "remainder_eq"),
    ("New/Endgame/ShortAndEnough.lean", 138, "short_forms"),
    ("New/Endgame/ShortAndEnough.lean", 173, "enough_forms"),
    ("New/Endgame/LongForms.lean", 63, "integral_forms_long"),
    ("New/Endgame/LongForms.lean", 78, "exists_family_covolumeSq_le"),
    ("New/Data/DataExist.lean", 49, "exists_data"),
    ("New/Data/AdmissibleData.lean", 29, "1e12 * P.c ≤ log logB"),
    # Landau 引理与零点统计
    ("Lib/Analytic/Landau/PolarLandau.lean", 34, "def IsPolar"),
    ("Lib/Analytic/Landau/PolarLandau.lean", 88, "lemma IsPolar.landau"),
    ("Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean", 25,
     "lemma three_lines_bound_of_LFunction_eq_zero"),
    ("Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean", 28, "χ.LFunction s = 0"),
    ("Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean", 73, "norm_sum_jacobiSym_le"),
    ("Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean", 131, "sum_thetaTailIntegral_le"),
    ("Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean", 147, "lemma zero_density_quadTwist"),
    ("Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean", 193,
     "lemma exists_entireL_quadTwist_ne_zero"),
    ("Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean", 200, "zero_density_quadTwist N"),
    ("Lib/General/NumberTheory/QuadField.lean", 26, "def quadTwist"),
    # 二次型/显式公式的缺席（原文出现处需人工判读，此处锚定可见的 "Weil" 用法）
    ("New/Seesaw/SeesawTheorem.lean", 135, "lemma seesaw"),
]

for rel, lineno, needle in ANCHORS:
    path = os.path.join(SRC, *rel.split("/"))
    if not os.path.exists(path):
        fail(f"[锚点] 文件不存在 {rel}")
        continue
    lines = read_lines(path)
    if not (1 <= lineno <= len(lines)):
        fail(f"[锚点] 行号越界 {rel}:{lineno}（文件共 {len(lines)} 行）")
        continue
    got = norm(lines[lineno - 1])
    if norm(needle) not in got:
        fail(f"[锚点] 不符 {rel}:{lineno}\n    期望含: {needle}\n    实际行: {got[:200]}")

# ---------------------------------------------------------------- B. 闭包与统计
IMPORT_RE = re.compile(r"^(?:public\s+)?import\s+([A-Za-z0-9_.]+)")


def mod_path(mod):
    return os.path.join(SRC, *mod.split(".")) + ".lean"


def imports_of(path):
    out = []
    for ln in read_lines(path):
        m = IMPORT_RE.match(ln)
        if m:
            out.append(m.group(1))
    return out


def closure(start_mods):
    seen, stack, external = set(), list(start_mods), set()
    while stack:
        mod = stack.pop()
        if mod in seen:
            continue
        p = mod_path(mod)
        if not os.path.exists(p):
            external.add(mod)
            continue
        seen.add(mod)
        stack.extend(imports_of(p))
    return sorted(seen), sorted(external)


closure_mods, closure_external = closure(["Main"])
closure_files = [mod_path(m) for m in closure_mods]

DECL_RE = re.compile(
    r"^(?:@\[[^\]]*\]\s*)?"
    r"(?:private\s+|protected\s+|noncomputable\s+|partial\s+|unsafe\s+)*"
    r"(theorem|lemma|def|abbrev)\s+([^\s:({\[]+)"
)
STRUCT_RE = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+)*(structure|class|instance)\s+([^\s:({\[]+)")


def statement_of(lines, i):
    """声明行去掉关键字/名字后，取到 := 或行尾 by 之前的类型文本（最多 16 行）。"""
    m = DECL_RE.match(lines[i]) or STRUCT_RE.match(lines[i])
    if not m:
        return ""
    pieces = []
    for j in range(i, min(i + 16, len(lines))):
        ln = lines[i][m.end():] if j == i else lines[j]
        cut = len(ln)
        k = ln.find(":=")
        if k != -1:
            cut = min(cut, k)
        mm = re.search(r"\bby\s*$", ln)
        if mm:
            cut = min(cut, mm.start())
        pieces.append(ln[:cut])
        if cut < len(ln):
            break
    return norm(" ".join(pieces))


POS_MARK = "= 1 / 2"
ZERO_NAMES = ("entireL", "LFunction", "riemannZeta", "analyticOrderNatAt")
ZERO_SHAPE = ("= 0", "≠ 0", "#{", "analyticOrderNatAt")

decls = []          # (rel, lineno, kind, name, stmt)
for path in closure_files:
    rel = os.path.relpath(path, SRC)
    lines = read_lines(path)
    for i, ln in enumerate(lines):
        m = DECL_RE.match(ln) or STRUCT_RE.match(ln)
        if m:
            kind, name = m.group(1), m.group(2)
            decls.append((rel, i + 1, kind, name, statement_of(lines, i)))

theorems = [d for d in decls if d[2] in ("theorem", "lemma")]
defs = [d for d in decls if d[2] in ("def", "abbrev")]

def collect_def_body(lines, i):
    """从定义行起收集正文：直到空行、新声明或注释块。"""
    out = [lines[i]]
    for j in range(i + 1, len(lines)):
        ln = lines[j]
        if (not ln.strip()) or DECL_RE.match(ln) or STRUCT_RE.match(ln) or ln.lstrip().startswith("/-"):
            break
        out.append(ln)
    return norm(" ".join(out))


def split_binders_concl(stmt):
    """在括号深度 0 上取最后一个 ':'：左为前件（绑定变量），右为结论。"""
    depth, last = 0, None
    for idx, ch in enumerate(stmt):
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth -= 1
        elif ch == ":" and depth == 0 and idx + 1 < len(stmt) and stmt[idx + 1] != "=":
            last = idx
    if last is None:
        return "", stmt
    return stmt[:last], stmt[last + 1:]


# 名字 -> 定义正文（一层展开用）
def_text = {}
for rel, lineno, kind, name, _ in defs:
    def_text[name] = collect_def_body(read_lines(os.path.join(SRC, *rel.split("/"))), lineno - 1)


def expand_one(text):
    out = text
    for ident in set(re.findall(r"[A-Za-z_][A-Za-z0-9_']*", text)):
        if ident in def_text:
            out += " " + def_text[ident]
    return out


def mentions_zero(text):
    return any(n in text for n in ZERO_NAMES) or any(s in text for s in ZERO_SHAPE)


pos_def_names = {n for n, b in def_text.items()
                 if POS_MARK in b and ("LFunction" in b or "riemannZeta" in b)}
pos_def_names.add("RiemannHypothesis")  # Mathlib 的 RH 谓词（src/Main.lean:4 以之陈述）

pos_theorems, pos_with_zero_hyp = [], []
zero_concl, zero_concl_not_pos = [], []
for rel, lineno, kind, name, stmt in theorems:
    binders, concl = split_binders_concl(stmt)
    concl_x = expand_one(concl)
    if any(n in concl_x for n in pos_def_names):
        pos_theorems.append((rel, lineno, name))
        if mentions_zero(expand_one(binders)):
            pos_with_zero_hyp.append((rel, lineno, name))
    elif any(n in concl_x for n in ZERO_NAMES) and any(sh in concl_x for sh in ZERO_SHAPE):
        zero_concl_not_pos.append((rel, lineno, name))

stats = {
    "closure_files": len(closure_files),
    "closure_lines": sum(len(read_lines(p)) for p in closure_files),
    "theorem_lemma": len(theorems),
    "pos_defs": len(pos_def_names),
    "pos_theorems": len(pos_theorems),
    "pos_with_zero_hyp": len(pos_with_zero_hyp),
    "zero_concl_nonpos": len(zero_concl_not_pos),
}

print()
print("== 闭包（src/Main.lean 出发，仅统计 src 内可解析模块）==")
print(f"  模块数 {len(closure_mods)}，外部/Mathlib 导入 {len(closure_external)} 个")
print(f"  闭包文件数 {stats['closure_files']}，总行数 {stats['closure_lines']}")
print(f"  theorem/lemma 数 {stats['theorem_lemma']}；def/abbrev 数 {len(defs)}")
print(f"  Pos 型定义（{len(pos_def_names)}）：{sorted(pos_def_names)}")
print(f"  Pos 结论定理 {len(pos_theorems)} 条：")
for rel, lineno, name in pos_theorems:
    print(f"    - src/{rel}:{lineno}  {name}")
print(f"  其中前件（一层展开）含零点陈述者 {len(pos_with_zero_hyp)} 条：")
for rel, lineno, name in pos_with_zero_hyp:
    print(f"    - src/{rel}:{lineno}  {name}")
print(f"  结论是零点陈述（含 entireL/LFunction/riemannZeta/阶）且非 Pos 的 theorem/lemma "
      f"{len(zero_concl_not_pos)} 条：")
for rel, lineno, name in zero_concl_not_pos:
    print(f"    - src/{rel}:{lineno}  {name}")
print()
print("== STATS " + " ".join(f"{k}={v}" for k, v in stats.items()))

# ---------------------------------------------------------------- D. 档案结构
if not os.path.exists(DOC):
    print("\n[提示] Suff.md 尚未生成：仅打印统计，跳过档案核对。")
else:
    doc_lines = read_lines(DOC)
    if len(doc_lines) < 80:
        fail(f"[档案] 行数 {len(doc_lines)} < 80")
    heads = [ln for ln in doc_lines if re.match(r"^## §[1-7]\b", ln)]
    if len(heads) != 7:
        fail(f"[档案] §1–§7 标题数 {len(heads)} != 7")
    text = "\n".join(doc_lines)

    # C. STATS 块核对
    m = re.search(r"<!--\s*STATS(.*?)-->", text, re.S)
    if not m:
        fail("[档案] 缺少 <!-- STATS ... --> 块")
    else:
        pairs = dict(re.findall(r"(\w+)\s*=\s*(\d+)", m.group(1)))
        for k, v in stats.items():
            if k not in pairs:
                fail(f"[STATS] 档案缺 {k}")
            elif int(pairs[k]) != v:
                fail(f"[STATS] {k}: 档案 {pairs[k]} != 实测 {v}")
        extra = set(pairs) - set(stats)
        if extra:
            fail(f"[STATS] 档案含未定义键 {sorted(extra)}")

    # D. 每条 src/...lean:NN 引用必须落在非空行
    cites = set(re.findall(r"(src/[A-Za-z0-9_/]+\.lean):(\d+)", text))
    for rel, lineno in sorted(cites):
        p = os.path.join(REPO, *rel.split("/"))
        if not os.path.exists(p):
            fail(f"[引用] 文件不存在 {rel}")
            continue
        ls = read_lines(p)
        n = int(lineno)
        if not (1 <= n <= len(ls)):
            fail(f"[引用] 行号越界 {rel}:{n}")
        elif not ls[n - 1].strip():
            fail(f"[引用] 空行 {rel}:{n}")
    print(f"\n== 档案: {len(doc_lines)} 行，§1–§7 标题 {len(heads)} 个，"
          f"src 引用 {len(cites)} 处（均已查存在性/非空）")

print()
print(f"== 锚点 {len(ANCHORS)} 条，失败 {len([f for f in FAILS if f.startswith('[锚点]')])} 条")
if FAILS:
    print("\n!! 自检失败：")
    for f in FAILS:
        print("  - " + f)
    sys.exit(1)
print("== 自检通过：锚点、统计、结构一致。")
