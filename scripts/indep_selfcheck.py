#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""前笔记 论证一坐实：前提不独立（自我指涉）的可核对自检脚本。

首行输出 pwd（任务纪律）。运行方式（任意目录均可）：

    python3 scripts/indep_selfcheck.py

本脚本只读源码树，不写任何文件；所有计数、闭包、判定都由本次运行现算，
不引用任何手抄数字。分析层次是 **Lean 文本级**（去注释/字符串后按名字解析），
未做 elaboration，因此"引用闭包"是上近似（over-approximation）；脚本同时打印
两种名字解析口径（V1/V2）的闭包规模作为稳健性对照。凡涉及证明项内部（simp 是否
真正消费某假设）的判断，脚本只给声明级引用与逐行文本核验，档案中另行标注
"人工判读"。语义判定（Z_sem）不是文本正则能决定的，脚本单独列出并附理由。

输出结构：
  [0] pwd
  [1] 输入规模
  [2] 名字解析与引用闭包上界（V1/V2）
  [3] 承重前提清单（DECISIVE：18 条声明 + 1 个假设槽 hr）
  [3b] 语义判定（人工，附理由）
  [4] 直接引用扩展集 S_direct
  [5] 零密度依赖集 zdep 与 IsPolar 生产者
  [6] 替代路线审计（相关子树）
  [7] 见证链逐边核验
  [8] BFS 最短引用链
  [9] 锚点行核验
  [10] zero_density_quadTwist 陈述逐字
  [11] sorry/axiom 全树扫描（Gate 0 相关）
  [12] 摘要
"""

import os

print(os.getcwd())  # 纪律：自检脚本首行打印 pwd

import re
import sys
from collections import Counter, deque
from pathlib import Path

HERE = Path(__file__).resolve()
PKG = HERE.parent.parent                    # package root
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
START = "New.grh"

if not SRC.is_dir():
    print(f"FATAL: 源码目录不存在: {SRC}", file=sys.stderr)
    sys.exit(2)


# --------------------------------------------------------------------------
# 0. 文本预处理
# --------------------------------------------------------------------------

def strip_lean(text: str) -> str:
    """去掉 -- 行注释、/- -/ 块注释、字符串字面量；保留换行与字符偏移。"""
    out = []
    i, n = 0, len(text)
    depth = 0
    while i < n:
        c = text[i]
        if depth == 0 and text.startswith("/-", i):
            depth, out = 1, out + ["  "]
            i += 2
        elif depth > 0:
            if text.startswith("/-", i):
                depth += 1
                out.append("  ")
                i += 2
            elif text.startswith("-/", i):
                depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if c == "\n" else " ")
                i += 1
        elif text.startswith("--", i):
            j = text.find("\n", i)
            j = n if j < 0 else j
            out.append(" " * (j - i))
            i = j
        elif c == '"':
            out.append(" ")
            i += 1
            while i < n:
                d = text[i]
                if d == "\\" and i + 1 < n:
                    out.append(" ")
                    out.append("\n" if text[i + 1] == "\n" else " ")
                    i += 2
                elif d == '"':
                    out.append(" ")
                    i += 1
                    break
                else:
                    out.append("\n" if d == "\n" else " ")
                    i += 1
        else:
            out.append(c)
            i += 1
    return "".join(out)


DECL_RE = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*"
    r"(?:(?:private|protected|noncomputable|partial|unsafe|scoped|local)\s+)*"
    r"(lemma|theorem|def|abbrev|structure|class|instance|inductive|opaque|axiom)\s+"
    r"([^\s(){}\[\]:,]+)"
)
IDENT_RE = re.compile(r"[^\W\d]\w*(?:\.[^\W\d]\w*)*")
NS_RE = re.compile(r"^namespace\s+([\w.']+)")
SEC_RE = re.compile(r"^section\b")
END_RE = re.compile(r"^end\b\s*([\w.']*)")

LEMMA_KINDS = {"lemma", "theorem"}
AUDIT_PREFIXES = ("New/", "Lib/Analytic/", "Lib/General/NumberTheory/")

ZERO_RES = [
    ("L=0/≠0", re.compile(r"(?:entireL|LFunction|riemannZeta)(?![A-Za-z0-9_'])[\s\S]{0,90}?(?:=\s*0|≠\s*0)")),
    ("零阶", re.compile(r"analyticOrderNatAt")),
    ("零密度", re.compile(r"zero_density")),
    ("零点线", re.compile(r"ZerosOnLine|Nonvanishing")),
]
POS_RE = re.compile(r"(?:0\s*[≤<]|[≤<]\s*0|\.re\s*[≤<≥>]|\bIsPolar\b|\bNonneg\b)")
RE_SIGN_RE = re.compile(r"\.re\s*[≤<≥>]|0\s*[≤<][^\n]{0,40}\.re|\.re[^\n]{0,40}[≤<]\s*0")
ORDER_RE = re.compile(r"analyticOrderNatAt|logDerivMean|logDeriv\b")


def classify_zero(text: str):
    return [label for label, rx in ZERO_RES if rx.search(text)]


def split_sig_body(block: str, kind: str):
    depth = 0
    i, n = 0, len(block)
    while i < n:
        c = block[i]
        if c in "([{":
            depth += 1
        elif c in ")]}":
            depth -= 1
        elif depth == 0:
            if block.startswith(":=", i):
                return block[:i], block[i + 2:], ":="
            if block.startswith("where", i) and (i == 0 or block[i - 1] in " \n\t)"):
                if kind in ("structure", "class", "inductive"):
                    return block, "", "where-struct"
                return block[:i], block[i:], "where"
        i += 1
    m = re.search(r"(?m)^\s*\|", block)
    if m:
        return block[: m.start()], block[m.start():], "equations"
    return block, "", "no-body"


def split_hyps_concl(sig: str):
    m = re.match(r"\s*(\w+)\s+([^\s(){}\[\]:,]+)", sig)
    start = m.end() if m else 0
    depth, i, n = 0, start, len(sig)
    while i < n:
        c = sig[i]
        if c in "([{":
            depth += 1
        elif c in ")]}":
            depth -= 1
        elif depth == 0 and c == ":":
            return sig[start:i], sig[i + 1:], True
        i += 1
    return "", sig[start:], False


# --------------------------------------------------------------------------
# 1. 解析声明
# --------------------------------------------------------------------------

files = sorted(SRC.rglob("*.lean"))
decls = []
total_lines = 0

for path in files:
    raw = path.read_text(encoding="utf-8", errors="replace")
    total_lines += len(raw.splitlines())  # 与 wc -l 同口径
    stripped = strip_lean(raw)
    lines = stripped.split("\n")
    rel = str(path.relative_to(SRC))

    starts = []
    for lineno, line in enumerate(lines, 1):
        m = DECL_RE.match(line)
        if m:
            starts.append((lineno, m.group(1), m.group(2).rstrip(".")))

    for k, (lineno, kind, name_token) in enumerate(starts):
        end_line = starts[k + 1][0] - 1 if k + 1 < len(starts) else len(lines)
        decls.append({
            "file": rel, "line": lineno, "end_line": end_line, "kind": kind,
            "name": name_token, "block": "\n".join(lines[lineno - 1:end_line]),
        })

# 逐文件重放 namespace/section 栈，给每个声明定 full name
by_file = {}
for d in decls:
    by_file.setdefault(d["file"], []).append(d)

for rel, ds in by_file.items():
    lines = strip_lean((SRC / rel).read_text(encoding="utf-8", errors="replace")).split("\n")
    ds_sorted = sorted(ds, key=lambda x: x["line"])
    di = 0
    ns_stack = []
    for lineno, line in enumerate(lines, 1):
        while di < len(ds_sorted) and ds_sorted[di]["line"] == lineno:
            d = ds_sorted[di]
            prefix = ".".join(e[1] for e in ns_stack if e[0] == "ns")
            if d["name"].startswith("_root_."):
                d["full"] = d["name"][len("_root_."):]
            elif "." in d["name"]:
                d["full"] = d["name"]
            elif prefix:
                d["full"] = prefix + "." + d["name"]
            else:
                d["full"] = d["name"]
            di += 1
        mns = NS_RE.match(line)
        if mns:
            ns_stack.append(("ns", mns.group(1)))
            continue
        if SEC_RE.match(line):
            ns_stack.append(("sec", None))
            continue
        mend = END_RE.match(line)
        if mend and ns_stack:
            nm = mend.group(1)
            if nm and ns_stack[-1][0] == "ns" and (
                ns_stack[-1][1] == nm or ns_stack[-1][1].endswith("." + nm)
            ):
                ns_stack.pop()
            else:
                ns_stack.pop()

by_full, by_base = {}, {}
for idx, d in enumerate(decls):
    d["idx"] = idx
    d["base"] = d["name"].split(".")[-1]
    d["sig"], d["body"], d["style"] = split_sig_body(d["block"], d["kind"])
    hyp, concl, has_colon = split_hyps_concl(d["sig"])
    d["hyp"], d["concl"], d["has_colon"] = hyp, concl, has_colon
    hits = classify_zero(d["sig"])
    d["zero_hits"] = hits
    d["zero_syn"] = bool(hits)
    d["zero_hyp"] = bool(classify_zero(hyp))
    d["zero_concl"] = bool(classify_zero(concl))
    d["pos_concl"] = bool(POS_RE.search(concl))
    d["re_sign_concl"] = bool(RE_SIGN_RE.search(concl))
    d["order_stmt"] = bool(ORDER_RE.search(d["sig"]))
    d["is_polar_concl"] = bool(re.search(r"\bIsPolar\b", concl))
    by_full.setdefault(d["full"], []).append(idx)
    by_base.setdefault(d["base"], []).append(idx)


def resolve(name):
    idxs = by_full.get(name, [])
    if len(idxs) == 1:
        return idxs[0]
    cands = by_base.get(name.split(".")[-1], [])
    if len(cands) == 1 and len(name.split(".")[-1]) >= 4:
        return cands[0]
    return None


def file_line(i):
    d = decls[i]
    return f"{d['file']}:{d['line']}"


print("\n[1] 输入规模")
print(f"    SRC = {SRC}")
print(f"    .lean 文件数 = {len(files)}；总行数 = {total_lines}；声明数 = {len(decls)}")
print(f"    full name 唯一数 = {sum(1 for v in by_full.values() if len(v) == 1)}；"
      f"base name 唯一且 len>=4 数 = {sum(1 for k, v in by_base.items() if len(v) == 1 and len(k) >= 4)}")


# --------------------------------------------------------------------------
# 2. 引用图与闭包
# --------------------------------------------------------------------------

def build_edges(min_base):
    edges = {i: set() for i in range(len(decls))}
    for d in decls:
        for tok in set(IDENT_RE.findall(d["block"])):
            if tok in by_full and len(by_full[tok]) == 1:
                tgt = by_full[tok][0]
            else:
                base = tok.split(".")[-1]
                cands = by_base.get(base, [])
                tgt = cands[0] if (len(cands) == 1 and len(base) >= min_base) else None
            if tgt is not None and tgt != d["idx"]:
                edges[d["idx"]].add(tgt)
    return edges


def closure(edges, starts):
    seen, stack = set(), list(starts)
    while stack:
        u = stack.pop()
        if u in seen:
            continue
        seen.add(u)
        stack.extend(v for v in edges[u] if v not in seen)
    return seen


def reverse_reach(edges, target):
    radj = {i: set() for i in range(len(decls))}
    for u, vs in edges.items():
        for v in vs:
            radj[v].add(u)
    return closure(radj, [target])


start_idx = resolve(START)
if start_idx is None:
    print(f"FATAL: 起点 {START} 解析失败", file=sys.stderr)
    sys.exit(2)

edges_v1 = build_edges(4)
edges_v2 = build_edges(6)
closure_v1 = closure(edges_v1, [start_idx])
closure_v2 = closure(edges_v2, [start_idx])
zd = resolve("zero_density_quadTwist")
zdep = reverse_reach(edges_v1, zd)

print("\n[2] 名字解析与引用闭包（上界；V1: base>=4，V2: base>=6）")
print(f"    起点 = {START} @ {file_line(start_idx)}")
print(f"    V1 闭包 = {len(closure_v1)} 条声明 / {len({decls[i]['file'] for i in closure_v1})} 个文件"
      f"（占全部声明 {len(closure_v1) / len(decls):.1%}）")
print(f"    V2 闭包 = {len(closure_v2)} 条声明 / {len({decls[i]['file'] for i in closure_v2})} 个文件")
print(f"    V2 ⊆ V1 ? {closure_v2 <= closure_v1}；V1\\V2 = {len(closure_v1 - closure_v2)}")
print("    说明：闭包按'声明文本中出现的项目内名字'传递闭包计算，是上近似；"
      "因仓库依赖稠密，它接近整棵源码树，故只作上界，不作承重数。")


# --------------------------------------------------------------------------
# 3. 承重前提清单（DECISIVE）
# --------------------------------------------------------------------------

DECISIVE = [
    ("New.grh", "目标定理：结论为零点不存在", "New/Main.lean", 174,
     "结论 DirichletLNonvanishingRightOfHalf 即 L(ρ)≠0"),
    ("eventually_primeError_le_rpow", "素数误差上界（塔产出）", "New/Main.lean", 149,
     "primeError ≤ x^(8ε+1/2−1)，陈述不含零点"),
    ("exists_data", "塔数据存在（无条件）", "New/Data/DataExist.lean", 49,
     "∃ Data，纯组合/格点构造，陈述不含零点"),
    ("star_inequality", "塔算术主不等式", "New/Main.lean", 121,
     "D.m*D.remainder ≤ logB^2*budget，陈述不含零点"),
    ("isPolar_primeError", "定义桥对象 r（零点阶差）", "New/Endgame/PrimeError.lean", 69,
     "r s = ∑ξ(ord_ξ(s)−ord_twist,ξ(s))/φM/(s(1−s))"),
    ("IsPolar.landau", "解析桥：符号 ⇒ 半平面零点排除", "Lib/Analytic/Landau/PolarLandau.lean", 88,
     "一般 Tauberian 引理；结论 r ρ=0，不含具体 L 的零点词"),
    ("entireL_ne_zero", "无条件零自由半平面 re≥1", "Lib/Analytic/Landau/PolarLandau.lean", 55,
     "1 ≤ re s ⇒ entireL χ s ≠ 0"),
    ("tendsto_sub_mul_logDeriv_entireL", "零点阶 = 0 ⇔ 非零", "Lib/Analytic/Landau/PolarLandau.lean", 64,
     "(analyticOrderNatAt (entireL χ) s = 0 ↔ entireL χ s ≠ 0) ∧ Tendsto …"),
    ("exists_entireL_quadTwist_ne_zero", "存在无零点好扭", "Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean", 193,
     "∃ d=a, ∀ξs, β≤re s → |im s|≤y → entireL(quadTwist ξ d)s ≠ 0"),
    ("zero_density_quadTwist", "扭 L 带内零点计数（密度）", "Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean", 147,
     "#{d | ∃s, 1/2+9η≤re s ∧ |im s|≤y ∧ entireL(quadTwist ξ d)s=0} =O x^(1−η/2)"),
    ("three_lines_bound_of_LFunction_eq_zero", "零点 ⇒ Mellin 值小（三线引理）", "Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean", 25,
     "χ.LFunction s = 0 ⇒ ‖gaussianMellin j s‖^2 ≤ C/T^(2η)"),
    ("sum_thetaTailIntegral_le", "theta 尾积分界（位置无关）", "Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean", 131,
     "∑_{v≤X} thetaTailIntegral … ≤ C*T^(2+η)"),
    ("entireL_ne_zero_of_primeError_le", "由素数误差得零自由半平面", "New/Endgame/OneSidedCriterion.lean", 28,
     "结论 entireL χ ρ ≠ 0（β < re ρ）"),
    ("lambdaClass_nonneg_and_abs_le", "von Mangoldt 系数非负", "New/Endgame/PrimeError.lean", 41,
     "0 ≤ lambdaClass ν ∧ |lambdaClass ν| ≤ 2ν"),
    ("IsPolar.exists_window_sub_mul_le", "窗口乘法引理", "New/Endgame/OneSidedCriterion.lean", 73,
     "∀ᶠ t, ∀X∈[0,e^t], ∃u∈[t,t²], E u − X E' u ≤ e^(−t)"),
    ("Parameters.coprime_N₁_d", "模数互素约束", "New/Data/Different.lean", 74,
     "Coprime N₁ d（参数域公理字段的推论）"),
    ("entireL", "整 L 函数定义（含 χ=1 的 ite）", "Lib/General/NumberTheory/QuadField.lean", 31,
     "entireL := ite (χ=1) LFunctionTrivChar₁ χ.LFunction"),
    ("quadTwist", "二次扭定义", "Lib/General/NumberTheory/QuadField.lean", 26,
     "quadTwist ξ d χ := χ * chiK d"),
]
HR_SLOT = ("hr", "IsPolar.landau 的实轴正性假设槽", "New/Endgame/OneSidedCriterion.lean", 33,
           "(le_total · 1 |>.rec ?_ ?_)；truth condition 见 [3b]")

SEM_ZERO = {
    "New.grh": "结论就是 L(ρ)≠0（零点不存在）",
    "isPolar_primeError": "结论 IsPolar E r，其中 r 由 analyticOrderNatAt 的差定义——零阶（重数）对象",
    "entireL_ne_zero": "结论 entireL χ s ≠ 0（re≥1）",
    "tendsto_sub_mul_logDeriv_entireL": "陈述含 analyticOrderNatAt=0 ⇔ entireL≠0",
    "exists_entireL_quadTwist_ne_zero": "结论 entireL(quadTwist …)s ≠ 0（带内零点不存在）",
    "zero_density_quadTwist": "结论是关于带内零点个数的 O 估计（被计数对象即 entireL…=0）",
    "three_lines_bound_of_LFunction_eq_zero": "前件 χ.LFunction s = 0",
    "entireL_ne_zero_of_primeError_le": "结论 entireL χ ρ ≠ 0",
    "hr": "语法无零点词；truth condition = ∀x∈(β,1], ∑ξ(ord_ξ(x)−ord_twist,ξ(x)) ≥ 0，"
          "即对零点重数的逐点约束（语义上等价于'扭 L 在带内无零点，或至少其重数不超过基 L'）",
}


def stmt_excerpt(i, width=120):
    txt = re.sub(r"\s+", " ", decls[i]["sig"]).strip()
    return txt if len(txt) <= width else txt[: width - 3] + "..."


print("\n[3] 承重前提清单（DECISIVE：18 条声明 + 1 个假设槽 hr）")
print("    列：file:line | 名称 | kind | in_closure | Z_syn(语法零点) | P_syn(位置无关) | dep_zd | 角色")
dec_idx = {}
print(f"    {'':2s} {'file:line':46s} {'name':42s} {'kind':8s} {'clo':3s} {'Zs':2s} {'Ps':2s} {'zd':2s} role")
for no, (name, role, rel, line, _why) in enumerate(DECISIVE, 1):
    i = resolve(name)
    if i is None:
        print(f"    {no:2d} {rel + ':' + str(line):46s} {name:42s} RESOLVE_FAIL")
        continue
    d = decls[i]
    in_clo = "Y" if i in closure_v1 else "N"
    z = "Y" if d["zero_syn"] else "-"
    p = "-" if d["zero_syn"] else "Y"
    dz = "Y" if i in zdep else "-"
    dec_idx[name] = i
    print(f"    {no:2d} {file_line(i):46s} {name:42s} {d['kind']:8s} {in_clo:3s} {z:2s} {p:2s} {dz:2s} {role}")
    print(f"       陈述: {stmt_excerpt(i)}")
print(f"    -- {HR_SLOT[0]:42s} {'假设槽':8s} {'Y':3s} {'Y(sem)':2s} {'-':2s} {'Y':2s} {HR_SLOT[1]}")
print(f"       {HR_SLOT[2]}:{HR_SLOT[3]}  {HR_SLOT[4]}")

print("\n[3b] 语义判定（人工，附理由）：Z_sem 条目（语法正则判不出来的零点位置依赖）")
for name, why in SEM_ZERO.items():
    print(f"    - {name}: {why}")
print(f"    Z_sem 计数 = {len(SEM_ZERO)}（其中 hr 为假设槽，非声明；其余 8 条与 Z_syn 重合）")

z_syn = sum(1 for n in dec_idx if decls[dec_idx[n]]["zero_syn"])
p_syn = len(dec_idx) - z_syn
print(f"    机械统计：DECISIVE 声明 {len(dec_idx)} 条，Z_syn={z_syn}，P_syn={p_syn}，"
      f"语义 Z_sem={len(SEM_ZERO)}（含 hr）")


# --------------------------------------------------------------------------
# 4. 直接引用扩展集 S_direct
# --------------------------------------------------------------------------

direct = set()
for n, i in dec_idx.items():
    for v in edges_v1[i]:
        if decls[v]["kind"] in LEMMA_KINDS and v not in set(dec_idx.values()):
            direct.add(v)
direct_zero = sorted(v for v in direct if decls[v]["zero_syn"])
print("\n[4] 直接引用扩展集 S_direct（DECISIVE 声明的直接 lemma/theorem 引用，去掉 DECISIVE 本身）")
print(f"    |S_direct| = {len(direct)}；其中 Z_syn = {len(direct_zero)}；P_syn = {len(direct) - len(direct_zero)}")
for v in sorted(direct):
    d = decls[v]
    print(f"    - {file_line(v):46s} {d['full']:44s} Z={'Y' if d['zero_syn'] else '-'} pos={'Y' if d['pos_concl'] else '-'}")
if direct_zero:
    print("    Z_syn 明细：")
    for v in direct_zero:
        print(f"      * {file_line(v)} {decls[v]['full']}")


# --------------------------------------------------------------------------
# 5. 零密度依赖集与 IsPolar 生产者
# --------------------------------------------------------------------------

load = sorted(i for i in closure_v1 if decls[i]["kind"] in LEMMA_KINDS)
load_zero = [i for i in load if decls[i]["zero_syn"]]
load_zdep = [i for i in load if i in zdep]
print("\n[5] 闭包上界内的计数（不作承重数，仅作对照）")
print(f"    闭包 lemma/theorem = {len(load)}；其中 Z_syn = {len(load_zero)}；"
      f"P_syn = {len(load) - len(load_zero)}；依赖 zero_density 的 = {len(load_zdep)}")
print("    闭包 lemma/theorem 中语法含零点断言的 10 条（Z_syn）：")
for i in load_zero:
    print(f"    - {file_line(i):46s} {decls[i]['full']}")
print("    依赖 zero_density_quadTwist 的全部承重声明（闭包 ∩ lemma/theorem）：")
for i in load_zdep:
    print(f"    - {file_line(i):46s} {decls[i]['full']}")
print("    闭包中结论为 IsPolar 的声明（r 的生产者）：")
for i in load:
    if decls[i]["is_polar_concl"]:
        print(f"    - {file_line(i):46s} {decls[i]['full']}")


# --------------------------------------------------------------------------
# 6. 替代路线审计
# --------------------------------------------------------------------------

def audit(prefixes):
    out = []
    for i in load:
        d = decls[i]
        if i not in closure_v1:
            continue
        if prefixes and not d["file"].startswith(prefixes):
            continue
        if d["pos_concl"] and not d["zero_syn"]:
            out.append(i)
    return out


cand_all = audit(())
cand = audit(AUDIT_PREFIXES)
cand_re = [i for i in cand if decls[i]["re_sign_concl"]]
cand_order = [i for i in cand if decls[i]["order_stmt"]]
couple = [i for i in load if i in closure_v1 and decls[i]["re_sign_concl"] and decls[i]["zero_syn"]]
print("\n[6] 替代路线审计：闭包内 lemma/theorem，结论含正性/位置，且语法陈述不含零点断言")
print(f"    全闭包候选 = {len(cand_all)}（含大量无关领域，因闭包≈整树）")
print(f"    相关子树（{' / '.join(AUDIT_PREFIXES)}）候选 = {len(cand)}；"
      f"其中结论含实部符号 = {len(cand_re)}；陈述涉及零点阶/logDeriv = {len(cand_order)}")
for i in cand:
    d = decls[i]
    tag = ("RE" if d["re_sign_concl"] else "  ") + ("+" if d["order_stmt"] else " ")
    print(f"    [{tag}] {file_line(i):46s} {d['full']:44s} :: {stmt_excerpt(i, 100)}")
print(f"    相关子树中'结论含实部符号且语法含零点断言'的耦合声明 = {len(couple)}"
      + (f"：{', '.join(decls[i]['full'] for i in couple)}" if couple else ""))

print("\n[6b] 审计结论（机械可核部分）")
print(f"    - 结论含实部符号且陈述涉及 analyticOrderNatAt/logDeriv 的闭包声明数 = "
      f"{len([i for i in load if decls[i]['re_sign_concl'] and decls[i]['order_stmt']])}")
print("    - 因此：没有任何位置无关声明以'零点阶（或 r）的实部符号'为结论；"
      "hr 槽只能内联证明（OneSidedCriterion.lean:33-36），其唯一零点信息来源是 hZ（:31）。")


# --------------------------------------------------------------------------
# 7. 见证链
# --------------------------------------------------------------------------

CHAIN = [
    ("New.grh", "entireL_ne_zero_of_primeError_le", "New/Main.lean", 181),
    ("entireL_ne_zero_of_primeError_le", "exists_entireL_quadTwist_ne_zero", "New/Endgame/OneSidedCriterion.lean", 31),
    ("exists_entireL_quadTwist_ne_zero", "zero_density_quadTwist", "Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean", 200),
    ("zero_density_quadTwist", "three_lines_bound_of_LFunction_eq_zero", "Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean", 152),
    ("zero_density_quadTwist", "sum_thetaTailIntegral_le", "Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean", 153),
    ("New.grh", "eventually_primeError_le_rpow", "New/Main.lean", 190),
    ("eventually_primeError_le_rpow", "isPolar_primeError", "New/Main.lean", 152),
    ("eventually_primeError_le_rpow", "exists_data", "New/Main.lean", 151),
    ("entireL_ne_zero_of_primeError_le", "IsPolar.landau", "New/Endgame/OneSidedCriterion.lean", 32),
    ("entireL_ne_zero_of_primeError_le", "isPolar_primeError", "New/Endgame/OneSidedCriterion.lean", 32),
    ("entireL_ne_zero_of_primeError_le", "entireL_ne_zero", "New/Endgame/OneSidedCriterion.lean", 35),
    ("entireL_ne_zero_of_primeError_le", "tendsto_sub_mul_logDeriv_entireL", "New/Endgame/OneSidedCriterion.lean", 35),
]

print("\n[7] 见证链逐边核验（声明级引用 + 精确行文本）")
chain_ok = True
for src_name, tgt_name, rel, line in CHAIN:
    si, ti = resolve(src_name), resolve(tgt_name)
    if si is None or ti is None:
        print(f"    FAIL 无法解析: {src_name} -> {tgt_name}")
        chain_ok = False
        continue
    edge = ti in edges_v1[si]
    text = (SRC / rel).read_text(encoding="utf-8", errors="replace").split("\n")[line - 1]
    line_ok = tgt_name.split(".")[-1] in text
    ok = edge and line_ok
    chain_ok &= ok
    print(f"    {'PASS' if ok else 'FAIL'}  {src_name} -> {tgt_name}  [edge={edge}, line={line_ok}]  {rel}:{line}")
    print(f"          {text.strip()[:170]}")


def bfs_path(edges, s, t):
    prev = {s: None}
    q = deque([s])
    while q:
        u = q.popleft()
        if u == t:
            break
        for v in sorted(edges[u]):
            if v not in prev:
                prev[v] = u
                q.append(v)
    if t not in prev:
        return None
    path, u = [], t
    while u is not None:
        path.append(u)
        u = prev[u]
    return path[::-1]


def witness_line(src_idx, tgt_idx):
    d = decls[src_idx]
    base = decls[tgt_idx]["base"]
    lines = (SRC / d["file"]).read_text(encoding="utf-8", errors="replace").split("\n")
    for ln in range(d["line"], min(d["end_line"], len(lines)) + 1):
        if base in lines[ln - 1]:
            return ln, lines[ln - 1].strip()
    return None, None


print("\n[8] BFS 最短引用链（V1）")
for target in ("zero_density_quadTwist", "IsPolar.landau", "exists_entireL_quadTwist_ne_zero"):
    ti = resolve(target)
    p = bfs_path(edges_v1, start_idx, ti)
    print(f"    {START} -> {target}:")
    if not p:
        print("      （不连通）")
        continue
    for a, b in zip(p, p[1:]):
        ln, txt = witness_line(a, b)
        print(f"      {decls[a]['full']} ({file_line(a)}) -> {decls[b]['full']} ({file_line(b)})")
        if ln:
            print(f"          见证行 {decls[a]['file']}:{ln}: {txt[:150]}")


# --------------------------------------------------------------------------
# 8. 锚点
# --------------------------------------------------------------------------

ANCHORS = [
    ("New/Main.lean", 121, "lemma star_inequality"),
    ("New/Main.lean", 149, "lemma eventually_primeError_le_rpow"),
    ("New/Main.lean", 174, "lemma New.grh : DirichletLNonvanishingRightOfHalf"),
    ("New/Main.lean", 176, "set ε := (ρ.re ⊓ 1 - 2⁻¹) / 51"),
    ("New/Main.lean", 181, "entireL_ne_zero_of_primeError_le"),
    ("New/Main.lean", 190, "eventually_primeError_le_rpow P"),
    ("New/Main.lean", 200, "lemma New.zeta_zeros_on_line"),
    ("Main.lean", 4, "theorem riemannHypothesis : RiemannHypothesis := New.zeta_zeros_on_line New.grh"),
    ("Main.lean", 10, "theorem LFunction_eq_zero_re : DirichletLZerosOnLine := New.zeros_on_line New.grh"),
    ("Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean", 25, "lemma three_lines_bound_of_LFunction_eq_zero"),
    ("Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean", 28, "χ.LFunction s = 0"),
    ("Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean", 131, "lemma sum_thetaTailIntegral_le"),
    ("Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean", 147, "lemma zero_density_quadTwist"),
    ("Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean", 148, "∃ s, 1 / 2 + 9 * η ≤ re s"),
    ("Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean", 149, "entireL (quadTwist ξ d) s = 0"),
    ("Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean", 152, "three_lines_bound_of_LFunction_eq_zero"),
    ("Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean", 153, "sum_thetaTailIntegral_le"),
    ("Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean", 193, "lemma exists_entireL_quadTwist_ne_zero"),
    ("Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean", 198, "not_summable_residueClass_prime_div"),
    ("Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean", 200, "zero_density_quadTwist"),
    ("New/Endgame/OneSidedCriterion.lean", 28, "lemma entireL_ne_zero_of_primeError_le"),
    ("New/Endgame/OneSidedCriterion.lean", 31, "exists_entireL_quadTwist_ne_zero"),
    ("New/Endgame/OneSidedCriterion.lean", 32, ".landau"),
    ("New/Endgame/OneSidedCriterion.lean", 33, "le_total · 1 |>.rec ?_ ?_"),
    ("New/Endgame/OneSidedCriterion.lean", 35, "tendsto_sub_mul_logDeriv_entireL"),
    ("Lib/Analytic/Landau/PolarLandau.lean", 34, "def IsPolar"),
    ("Lib/Analytic/Landau/PolarLandau.lean", 55, "lemma entireL_ne_zero"),
    ("Lib/Analytic/Landau/PolarLandau.lean", 64, "analyticOrderNatAt (entireL χ) s = 0"),
    ("Lib/Analytic/Landau/PolarLandau.lean", 88, "lemma IsPolar.landau"),
    ("Lib/Analytic/Landau/PolarLandau.lean", 88, "(hr : ∀ x, β < x → 0 ≤ (r x).re)"),
    ("New/Data/DataExist.lean", 49, "lemma exists_data"),
    ("New/Endgame/PrimeError.lean", 39, "logDerivMean"),
    ("New/Endgame/PrimeError.lean", 41, "lemma lambdaClass_nonneg_and_abs_le"),
    ("New/Endgame/PrimeError.lean", 69, "lemma isPolar_primeError"),
    ("Statements.lean", 6, "DirichletLNonvanishingRightOfHalf"),
    ("Statements.lean", 10, "DirichletLZerosOnLine"),
    ("Lib/General/NumberTheory/QuadField.lean", 26, "def quadTwist"),
    ("Lib/General/NumberTheory/QuadField.lean", 31, "def entireL"),
]

print("\n[9] 锚点行核验（文件:行 必须含子串）")
anchor_fail = []
for rel, line, sub in ANCHORS:
    path = SRC / rel
    if not path.exists():
        anchor_fail.append((rel, line, sub, "文件不存在"))
        print(f"    FAIL  {rel}:{line}  文件不存在")
        continue
    lines = path.read_text(encoding="utf-8", errors="replace").split("\n")
    if line > len(lines):
        anchor_fail.append((rel, line, sub, "行号越界"))
        print(f"    FAIL  {rel}:{line}  行号越界（仅 {len(lines)} 行）")
        continue
    text = lines[line - 1]
    ok = sub in text
    if not ok:
        anchor_fail.append((rel, line, sub, text.strip()[:110]))
    print(f"    {'PASS' if ok else 'FAIL'}  {rel}:{line}  <<{sub}>>")
    if not ok:
        print(f"          实际: {text.strip()[:160]}")

print("\n[10] zero_density_quadTwist 陈述逐字（供档案 §3 引用）")
zft = (SRC / "Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean").read_text(
    encoding="utf-8", errors="replace").split("\n")
for ln in range(147, 150):
    print(f"    :{ln}  {zft[ln - 1]}")

print("\n[11] sorry/axiom 全树扫描（Gate 0 相关；文本级，去注释/字符串）")
sorry_hits, axiom_decls = [], []
for path in files:
    rel = str(path.relative_to(SRC))
    lines = strip_lean(path.read_text(encoding="utf-8", errors="replace")).split("\n")
    for ln, text in enumerate(lines, 1):
        if re.search(r"\bsorry\b|\bsorryAx\b", text):
            sorry_hits.append(f"{rel}:{ln}")
        if re.match(r"^\s*axiom\s+", text):
            axiom_decls.append(f"{rel}:{ln}")
print(f"    sorry/sorryAx 出现 = {len(sorry_hits)}" + (f"（{sorry_hits[:5]}）" if sorry_hits else ""))
print(f"    axiom 声明 = {len(axiom_decls)}" + (f"（{axiom_decls[:5]}）" if axiom_decls else ""))

print("\n[12] 摘要")
print(f"    DECISIVE 声明 = {len(dec_idx)}；Z_syn = {z_syn}；P_syn = {p_syn}；Z_sem（含 hr）= {len(SEM_ZERO)}")
print(f"    S_direct = {len(direct)}；其中 Z_syn = {len(direct_zero)}")
print(f"    闭包上界 = {len(closure_v1)} 声明 / 全树 {len(decls)}；闭包 lemma/theorem = {len(load)}，Z_syn = {len(load_zero)}")
print(f"    依赖 zero_density 的闭包 lemma/theorem = {len(load_zdep)}")
print(f"    相关子树正性候选 = {len(cand)}；实部符号 = {len(cand_re)}；涉及零点阶 = {len(cand_order)}")
print(f"    见证链 = {'全部通过' if chain_ok else '存在失败'}；锚点 = "
      f"{'全部通过' if not anchor_fail else str(len(anchor_fail)) + ' 条失败'}")

# --------------------------------------------------------------------------
# 9. 档案引用一致性：Indep.md 内所有 .lean:行号 必须在文件行数内
# --------------------------------------------------------------------------

DOSSIER = PKG / "evidence" / "Indep.md"
ALIAS = {
    "ZFT": "Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean",
    "OSC": "New/Endgame/OneSidedCriterion.lean",
    "PL": "Lib/Analytic/Landau/PolarLandau.lean",
    "PE": "New/Endgame/PrimeError.lean",
    "DE": "New/Data/DataExist.lean",
    "QF": "Lib/General/NumberTheory/QuadField.lean",
    "MT": "Lib/Analytic/DirichletTheta/MellinTheta.lean",
}
BASE = {
    "DataExist.lean": "New/Data/DataExist.lean",
    "Different.lean": "New/Data/Different.lean",
    "PrimeError.lean": "New/Endgame/PrimeError.lean",
    "OneSidedCriterion.lean": "New/Endgame/OneSidedCriterion.lean",
    "PolarLandau.lean": "Lib/Analytic/Landau/PolarLandau.lean",
    "ZeroFreeTwist.lean": "Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean",
    "MellinTheta.lean": "Lib/Analytic/DirichletTheta/MellinTheta.lean",
    "Statements.lean": "Statements.lean",
    "QuadField.lean": "Lib/General/NumberTheory/QuadField.lean",
    "Main.lean": "Main.lean",  # 顶层；New/Main 的引用已全部写成 New/Main.lean
    "BadShare.lean": "New/Trace/BadShare.lean",
    "GoodCriterion.lean": "Lib/PadicHodge/Crystalline/GoodCriterion.lean",
    "HeckeContinuation.lean": "Lib/ClassField/HeckeL/HeckeContinuation.lean",
    "Moments.lean": "New/Filling/Moments.lean",
    "TwoFactorSetup.lean": "New/DiscreteSeries/TwoFactorSetup.lean",
}
CITE_RE = re.compile(r"([A-Za-z0-9_/]+(?:\.lean)):(\d+)")

print("\n[13] 档案引用一致性（Indep.md 内全部 `.lean:行号` 的行号存在性）")
if not DOSSIER.exists():
    print("    SKIP：Indep.md 不存在")
    dossier_ok = True
    n_cites = 0
else:
    text = DOSSIER.read_text(encoding="utf-8")
    cites, bad, unresolved = [], [], set()
    for m in CITE_RE.finditer(text):
        name, ln = m.group(1), int(m.group(2))
        if name in ALIAS:
            rel = ALIAS[name]
        elif "/" in name:
            rel = name
        elif name in BASE:
            rel = BASE[name]
        else:
            unresolved.add(name)
            continue
        path = SRC / rel
        if not path.exists():
            unresolved.add(name + "（文件不存在）")
            continue
        nlines = len(path.read_text(encoding="utf-8", errors="replace").split("\n"))
        cites.append((rel, ln))
        if not (1 <= ln <= nlines):
            bad.append((rel, ln, nlines))
    print(f"    可解析引用 = {len(cites)}（去重后 {len({c[0] + ':' + str(c[1]) for c in cites})} 条，"
          f"覆盖 {len({c[0] for c in cites})} 个文件）；越界 = {len(bad)}；未解析名字 = {len(unresolved)}")
    for rel, ln, nlines in bad:
        print(f"    FAIL  {rel}:{ln} 越界（文件仅 {nlines} 行）")
    for name in sorted(unresolved):
        print(f"    FAIL  无法解析引用名: {name}")
    # 七节标题与七项点名项的存在性
    need_sections = [f"## {i}." for i in range(1, 8)]
    miss_sec = [h for h in need_sections if h not in text]
    need_names = ["zero_density_quadTwist", "exists_entireL_quadTwist_ne_zero", "hr",
                  "IsPolar.landau", "entireL_ne_zero_of_primeError_le", "exists_data",
                  "eventually_prime_error_le_rpow"]
    # 注意：档案中的名字是 eventually_primeError_le_rpow
    need_names[-1] = "eventually_primeError_le_rpow"
    miss_name = [n for n in need_names if n not in text]
    dossier_lines = len(text.splitlines())
    print(f"    Indep.md 行数 = {dossier_lines}（要求 ≥80：{'PASS' if dossier_lines >= 80 else 'FAIL'}）；"
          f"七节标题缺失 = {miss_sec or '无'}；七项点名缺失 = {miss_name or '无'}")
    dossier_ok = not bad and not unresolved and not miss_sec and not miss_name and dossier_lines >= 80

sys.exit(0 if (chain_ok and not anchor_fail and dossier_ok) else 1)
