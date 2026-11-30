# Suff —— 论证二可核对档案：缺 E（位置无关元素）＋A（公理）⇒ Pos（零点在 1/2）的充分条件

对象：`grh-compact`（lakefile 引用 commit 72fead1；目录无 `.git`，commit 号不可就地核验，见 §7.3）。
任务：论证二（attempt 2）　角色：suff　日期：2026-11-30。
自检：`python3 scripts/suff_selfcheck.py`（首行打印 pwd；核对 48 条锚点、闭包统计、档案 STATS 块、全部 `src/…lean:NN` 引用）。
承接：the criterion note（循环判据）、the premise note（前提不独立）。本档案把 the premise note §0.2 的"缺充分条件"精确化为三种读法，逐读法给出"已坐实/未坐实"。

## §1 形式化：E、A、Pos 与"须形如 E∧A⇒Pos"的精确形式

1.1 命题。
- Pos(L) := ∀ ρ : ℂ, L ρ = 0 → 0 < Re ρ → Re ρ < 1 → Re ρ = 1/2（即"零点在临界线上"；ζ 版形状见 `src/Statements.lean:3`，一般 L 版见 `src/Statements.lean:10`）。
- Excl(L) := ∀ ρ : ℂ, 1/2 < Re ρ → L ρ ≠ 0（"临界线右侧无零点"；`src/Statements.lean:6` 的形状）。
- RH := Pos(ζ)，GRH := ∀ N χ, Pos(L(·, χ))。

1.2 结构事实（Pos 的最后一步不是位置论证，而是函数方程对称性）。
- `New.zeros_on_line`（`src/New/Main.lean:194`）由 Excl 得 Pos，其证明只调用 `LFunction_one_sub_eq_zero`（`src/New/Main.lean:195`；定义在 `src/Lib/General/NumberTheory/ZeroSymmetry.lean:27`）与 gamma 因子非零：若 ρ 是带内零点，则 1−ρ 也是零点；若 Re ρ ≠ 1/2，则 ρ 与 1−ρ 中必有一个实部 > 1/2，与 Excl 矛盾。
- 推论：链内全部"位置内容"都在 Excl；Pos 只是 Excl 在 ζ(s)=ζ(1−s) 型反射下的改写。这条事实决定了 §6 统计的正确解读，也是 §3.4/§5 的关键。

1.3 E（位置无关元素）的操作性定义。E 的陈述中不出现：零点存在/不存在（`L ρ = 0`、`L ρ ≠ 0`）、零点计数（`#{… | ∃ s, L s = 0}`）、零点阶（`analyticOrderNatAt`）、零点实部的位置断言。允许出现：系数/算术侧对象（λ 类、primeError、Data、素数窗口）、函数方程、Euler 积、凸性/三线、Pólya–Vinogradov、Landau 引理、体积/高度估计。

1.4 A（公理/公认输入）必须分两类，混同是 the premise note §0.1 争点的来源。
- A₀（位置无关）：Mathlib 公理 {propext, Classical.choice, Quot.sound}（`comparator.json` 的 permitted_axioms）＋ FE＋Euler 积＋凸性＋Pólya–Vinogradov（`src/Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean:73`）＋ Landau 引理（`src/Lib/Analytic/Landau/PolarLandau.lean:88`）＋素数分布（`src/New/Data/DataExist.lean:49` 的构造与 `src/New/Data/AdmissibleData.lean:29` 的 scale 约束）。
- A_Z（零点统计，陈述含零点位置）：三线界（`src/Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean:25`）、零密度（`:147`）、扭零点规避（`:193`）。

1.5 "须形如 E∧A⇒Pos"的精确形式。
- 原始诉求：∃ E, PositionFree(E) ∧ (A₀ ∧ E ⊢ Pos)。
- 逻辑校正（本档案核心）：若 A₀ 已能推出 Pos，则对任意 E（含 E = True）都有 A₀ ∧ E ⊢ Pos。故"不存在 E"不能是字面逻辑命题，否则与"链内推导存在"矛盾。只有三种非平凡读法：
  - (α) 绝对逻辑读法：A₀ 固定为 Mathlib＋公理，问 A₀ ⊢ Pos？——链若成立则答"是"（条件于 Gate 0/U1，§7.3）。
  - (β) 单元素相对读法：A₀ 固定为链外背景，问是否存在**单一**位置无关陈述 E，使 A₀+E ⊢ Pos 而 A₀ ⊬ Pos。
  - (γ) 结构/解释读法：是否存在 E，使"元素迫使位置"成为可理解的机制（正性/二次型/显式公式），而非"反例被统计地排除"。
- 本档案坐实 (β)(γ) 的缺失（§2–§4），并**否定** (α) 的"缺失"（§5）。
- (β) 的"否"只由**唯一证明路径经过 A_Z** 给出——这是出现关系/语法事实，不含对数学真值的断言（所以可核对）。

## §2 全链搜索：`New.grh` 闭包的审计

2.1 闭包规模（脚本实测，见 §6）。从 `src/Main.lean:4` 的 `riemannHypothesis` 出发：import 闭包 794 个文件、112,827 行（与 README 及 the premise note 所述对象规模一致）；theorem/lemma 7,093 条；def/abbrev 2,905 条；外部导入仅为 Mathlib。

2.2 承重定理表（"结论类型"按 §1.3 判据判定）。

| 声明 | 文件:行 | 结论类型 | 结论内容（要点） |
| --- | --- | --- | --- |
| `riemannHypothesis` | `src/Main.lean:4` | Pos | `RiemannHypothesis` ＝ Pos(ζ) |
| `riemannZeta_eq_zero_re` | `src/Main.lean:6` | Pos | Pos(ζ) |
| `LFunction_ne_zero_of_half_lt_re` | `src/Main.lean:8` | 排除 | `DirichletLNonvanishingRightOfHalf` |
| `LFunction_eq_zero_re` | `src/Main.lean:10` | Pos | Pos(L) |
| `LFunction_eq_zero_re_of_isPrimitive` | `src/Main.lean:12` | Pos | 本原 χ 的 Pos |
| `New.grh` | `src/New/Main.lean:174` | 排除 | ∀ N χ, Re > 1/2 ⇒ L ≠ 0 |
| `New.zeros_on_line` | `src/New/Main.lean:194` | Pos | Excl ⇒ Pos（FE 反射） |
| `New.zeta_zeros_on_line` | `src/New/Main.lean:200` | Pos | Excl ⇒ Pos(ζ) |
| `entireL_ne_zero_of_primeError_le` | `src/New/Endgame/OneSidedCriterion.lean:28` | 排除 | Re > β ⇒ entireL ≠ 0 |
| `IsPolar.landau` | `src/Lib/Analytic/Landau/PolarLandau.lean:88` | 排除（留数） | 单侧界＋留数非负 ⇒ 半平面无极点 |
| `exists_entireL_quadTwist_ne_zero` | `src/Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean:193` | 零点陈述（规避） | ∃ d，扭 L 在盒 β ≤ Re, |Im| ≤ y 内无零点 |
| `zero_density_quadTwist` | `src/Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean:147` | 零点陈述（计数） | 坏 d 的计数 ＝ O(x^{1−η/2}) |
| `three_lines_bound_of_LFunction_eq_zero` | `src/Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean:25` | 估计（以零点为条件） | L(s,χ)=0 ⇒ ‖G(s)‖² ≤ C/T^{2η} |
| `eventually_primeError_le_rpow` | `src/New/Main.lean:149` | 估计（元素侧，位置无关） | primeError ≤ x^{8ε−1/2} |
| `star_inequality` | `src/New/Main.lean:121` | 估计（素数↔体积） | m·rem ≤ log b²·budget |
| `lambdaClass_nonneg_and_abs_le` | `src/New/Endgame/PrimeError.lean:41` | 点态正性 | 0 ≤ λ ≤ 2ν |
| `primeError_eq_sum` | `src/New/Endgame/PrimeError.lean:60` | 记账（算术↔R） | R = Σλ·(…) − log z/φ − Re logDerivMean(1) |
| `isPolar_primeError` | `src/New/Endgame/PrimeError.lean:69` | 记账（极点↔零点阶） | 留数 ＝ 阶差/φ/(s(1−s)) |
| `heightPerRow_le` / `remainder_eq` | `src/New/Endgame/ShortAndEnough.lean:48` / `:86` | 估计 / 记账 | 行高与 R 的分解 |
| `short_forms` / `enough_forms` | `src/New/Endgame/ShortAndEnough.lean:138` / `:173` | 结构存在（有限性） | 短向量 / 够用向量 |
| `integral_forms_long` | `src/New/Endgame/LongForms.lean:63` | 估计（体积） | rowDim·(mainHeight−3logB·budget) ≤ V+2δ |
| `exists_data` | `src/New/Data/DataExist.lean:49` | 构造 | ∀ᶠx ∃ D |
| `seesaw` | `src/New/Seesaw/SeesawTheorem.lean:135` | 结构恒等 | ∃ c ∀ ϑ ∃ Ψ, IsGoodDatum |

2.3 唯一路径（出现次数，grep 实测；脚本不复核此项，但每条均可在源码检索）。
- `entireL_ne_zero_of_primeError_le` 仅 3 次：声明 `src/New/Endgame/OneSidedCriterion.lean:28`；注释 `src/New/Main.lean:73`；使用 `src/New/Main.lean:181`。
- `exists_entireL_quadTwist_ne_zero` 仅 2 次：声明 `src/Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean:193`；使用 `src/New/Endgame/OneSidedCriterion.lean:31`。
- `zero_density_quadTwist` 仅 2 次：声明 `src/Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean:147`；使用 `:200`（在 `:193` 的证明内）。
- `three_lines_bound_of_LFunction_eq_zero` 仅 2 次：声明 `src/Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean:25`；使用 `:152`。
- 结论：Pos 的每条路径都是 `New.grh`（`src/New/Main.lean:174`）→ `OneSidedCriterion:28`（在 `:31` 取 Z，在 `:32` 用 Landau）→ Z（`:193`）→ 计数（`:147`）→ 三线（`:25`）。链是**线性**的，不存在第二条不经过 A_Z 的路线；`New.zeros_on_line:194` 只是 Excl 的 FE 改写（`:195`），不增加位置内容。

## §3 替对方补出：四条候选 E 与失败点

3.1 E₁ ＝ `lambdaClass ≥ 0`（`src/New/Endgame/PrimeError.lean:41`）。
- 陈述：∀ ν, 0 ≤ λ(ν) ≤ 2ν（位置无关：只有 λ 类与 ν）。
- 尝试推导 Pos：点态正性 ⇒ `primeError_eq_sum`（`src/New/Endgame/PrimeError.lean:60`）中 Σλ·(…) 的单调性 ⇒ R 的单侧性 ⇒ Landau 的留数非负 `hr`。
- 失败点：`hr` 的自变量是 r(x) ＝ Σ_ξ(ord_ξ(x) − ord_{T_dξ}(x))/(φM)/(x(1−x))（`isPolar_primeError`，`src/New/Endgame/PrimeError.lean:69`），而 `IsPolar.landau`（`src/Lib/Analytic/Landau/PolarLandau.lean:88`）要求 ∀ x > β, 0 ≤ Re r(x)。λ ≥ 0 只给出 s = 1 处主极点的符号信息（`src/New/Endgame/PrimeError.lean:52` 把它算成 −1 − Chowla–Selberg 常数），不给出任何 x > β 处的留数符号。
- 性质：结构性失败，非技术性。点态符号是 ± 信息，位置是等号信息；Landau 的输出永远是半平面排除，不可能把零点钉在一条线上。

3.2 E₂ ＝ Weil 二次型正性（链内无，须引外部文献【引】）。
- 【引】A. Weil, *Sur les courbes algébriques et les variétés qui s'en déduisent*（1948，函数域上的正性 ⇒ RH）；A. Weil, "Sur les 'formules explicites' de la théorie des nombres premiers"（1952，显式公式的二次型正性）；E. Bombieri, "Remarks on Weil's quadratic functional in the theory of prime numbers"（2000）。
- 链内核查：`grep -rn "ExplicitFormula\|RiemannWeil\|zero_sum\|sum_rho" src` 命中 0 行；`grep -rn "Weil" src` 命中 1,387 行，抽查为 Siegel–Weil/Weil 表示/Weil 配对，无 Weil 显式公式或二次型判据。故 E₂ 在链内**不存在**，只能引外部。
- 尝试推导 Pos：若补 E₂ ＝"存在检验函数空间上的正定二次型 Q，Q(f) ≥ 0，且显式公式把 Σ_ρ f̂(ρ) 表为 Q(f) ＋边界项"，则对合适支撑的 f 可得 Re ρ = 1/2。
- 失败点：E₂ 不在链内 ⇒ 无法从链内推出 Pos；且其强度与 RH 同阶（对 ζ 而言正性判据 ⇔ RH），不是"额外免费公理"，而是把结论换成正性形式。
- 性质：形状正确（非估计、能区分零点配置），但缺席。

3.3 E₃ ＝ 显式公式/theta 三线界（`src/Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean:25`）。
- 陈述：∃ C ∀ η T q χ s, … → χ.LFunction s = 0 → 1/2+9η ≤ Re s ≤ 1 → ‖gaussianMellin j s‖² ≤ C/T^{2η}。注意：**以"有一个零点"为前提**，结论是该点处 Gaussian–Mellin 的上界。
- 尝试推导 Pos：取 T ≈ |Im ρ|，用 Pólya–Vinogradov（`:73`）与 theta 尾和（`:131`）对 d 求和 ⇒ `zero_density_quadTwist`（`:147`，坏 d 计数 ＝ O(x^{1−η/2})）⇒ 与 `not_summable_residueClass_prime_div` 一起得 Z（`:193`：存在好 d，其扭 L 在盒内无零点）。
- 失败点：从"计数少"只能得"存在一个好 d"，不能得"给定点 ρ 不是零点"；要跨到最后一步必须显式使用目标零点 ρ（`src/New/Endgame/OneSidedCriterion.lean:31` 把 `|ρ.im|` 喂给 Z），即把待证对象作为参数。这不是技术困难（η → 0、常数、盒子），而是**估计型输入不给位置**：三线界对任何零点配置都为真（其陈述是条件句），无法区分"零点在线上/不在线上"。
- 性质：结构性。估计的真理集合对零点移动不变；不变的东西不能推出位置。

3.4 E₄ ＝ E† ＝ `eventually_primeError_le_rpow`（`src/New/Main.lean:149`）——正面对照，也是本档案最强的一次"替对方补出"。
- 陈述：∀ P ∀ ε ∈ (0, 1/100), ∀ᶠ x, primeError P.d P.N₀ x ≤ x^{8ε−1/2}。位置无关（只有 primeError/Data/ε），且对 ρ 一致（ε 是自由参数，不依赖 ρ）。
- 尝试推导 Pos：E† 提供 `OneSidedCriterion:28` 所需之 h（`src/New/Endgame/OneSidedCriterion.lean:29`–`:30` 的 `∀ᶠ x` 界），取 β ＝ 8ε+1/2；对每个 ρ 取 ε ＝ (min(Re ρ,1) − 1/2)/51（`src/New/Main.lean:176`，实际调用在 `:181`），因 8/51 < 1 得 β < Re ρ。**但**这一步仍要 Z（`:193`）提供 d 与"扭 L 在盒内无零点"。
- 失败点：E† 单独不足以推出 Pos，必须 E† ∧ Z。Z 的陈述含零点位置（§1.3 判据不通过）。所以 E† 是位置无关的**元素**，但它不是充分条件；把 Z 加进来才充分，而 Z 不属于 E。
- 性质：这说明缺的不是元素侧估计，而是"把元素侧估计接到位置上的那一环"——而那一环恰是零点统计。E† 是 (α)/(β) 的边界反例候选，§5 处理。

## §4 最小充分条件的形状：判据与逐条对照

4.1 判据（三条，缺一不可）。
- (C1) 单一元素侧陈述：E 是 A₀ 之外的一条陈述，且陈述位置无关（§1.3）。
- (C2) 能区分零点配置：E 的证明必须使用至少一条零点定位信息；等价地，E 的证明不能只经 A₀ 的元素侧定理（否则 E 对零点移动不变，不能推出位置）。
- (C3) 给出定号证书：E 必须在零点处产生确定的符号/等号（正性、二次型、迹公式），而不是 ± 估计。原因：位置是"等号"信息，估计只给"区域"信息；Landau 型引理把单侧估计换成半平面排除，永远差最后一条线。

4.2 逐条对照。

| 输入 | C1 | C2 | C3 | 判定 |
| --- | --- | --- | --- | --- |
| `lambdaClass ≥ 0`（`src/New/Endgame/PrimeError.lean:41`） | 通过 | 否（点态符号，无需零点） | 否（只给 s=1 处符号） | 不够 |
| E†（`src/New/Main.lean:149`） | 通过 | 否（证明只经 Data/体积/素数窗口） | 否 | 不够 |
| 三线界（`src/Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean:25`） | 否（条件以零点为前提） | 是 | 否（上界，非定号） | 不够 |
| 零密度（`src/Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean:147`） | 否（计数零点） | 是 | 否 | 不够 |
| Z（`src/Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean:193`） | 否（"无零点"陈述） | 是 | 是（非存在＝硬信息） | 唯一能收口，但不是 E |
| Weil 正性（链外【引】） | 若作为公理则通过 | 是 | 是 | 形状正确，缺席 |

4.3 结论（形状）。
- 链内唯一满足 C2+C3 的输入是 Z，而 Z 不满足 C1；唯一满足 C1 的两个输入（λ ≥ 0、E†）不满足 C2/C3。**没有任何单一输入同时满足 C1–C3**——这就是"缺 E ⇒ Pos"的精确形状。
- 因此最小充分条件不是"再多一个估计"，而是"一条位置无关、却能给出定号证书的结构性陈述"；Weil 正性/显式公式是已知唯一候选族（【引】），链内不存在。

## §5 反方回应："反证法本身就是充分性"

5.1 反方论证（先承认其正确的一半）。若 A₀ 的每条都是位置无关的公认输入，且 A₀ ∧ ¬Pos ⊢ ⊥，则 A₀ ⊢ Pos：这是标准充分性，逻辑上没有"缺"。链的形状正是如此（`src/New/Main.lean:174` 的排除；`src/New/Main.lean:194` 的 FE 反射）。

5.2 回应（两层，不混同）。
- 逻辑层：反方**正确**。若 Gate 0 与 U1 通过，则 `src/Main.lean:4` 是 Mathlib 公理到 Pos 的推导，字面意义的"缺 E∧A⇒Pos"不成立；本档案据此把 (α) 判为**未坐实**（§1.5、§7.2）。
- 结构层：反方的"充分性"没有回答"元素为何迫使位置"。链的矛盾项是 Z（`src/Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean:193`）——一条关于"扭 L 在盒内无零点"的**零点定位陈述**；Z 又由 `:147` 的零点计数得出。于是证明的实际内容是"反例被统计地排除"，而不是"位置被元素迫使"。这不是逻辑缺口，是解释性缺口；独立证明所要求的正是后者。
- 精确表述：链给出 E† ∧ Z ⊢ Pos（E† 位置无关、Z 含零点位置），而非 E ∧ A₀ ⊢ Pos（E、A₀ 均位置无关）。把 Z 并入 A₀ 后 (α) 成立，但此时 A₀ 已含零点统计，"前提不独立"（the premise note §0.1）成立。

5.3 措辞纪律。不能说"反证法不构成充分条件"；只能说"反证法的关键前提是零点统计，故不构成位置无关的充分条件"。本档案采用后者。

## §6 机械统计（脚本实测）

命令：`python3 scripts/suff_selfcheck.py`（输出首行为 pwd）。测量结果：
- 闭包：794 文件 / 112,827 行；theorem/lemma 7,093 条；def/abbrev 2,905 条；外部导入 1（Mathlib）。
- Pos 型定义 4 条：`RiemannZetaZerosOnLine`（`src/Statements.lean:3`）、`DirichletLZerosOnLine`（`:10`）、`PrimitiveDirichletLZerosOnLine`（`:14`）、`RiemannHypothesis`（Mathlib 名字，`src/Main.lean:4` 以之陈述）。
- Pos 结论定理 6 条：`src/Main.lean:4`、`:6`、`:10`、`:12`；`src/New/Main.lean:194`、`:200`。
- 其中前件（经一层名字展开）含零点陈述者 **2** 条：`src/New/Main.lean:194`、`:200`，前件都是 Excl（`L ≠ 0` 型）。
- 结论是零点陈述（含 entireL/LFunction/riemannZeta/阶）且非 Pos 的 theorem/lemma **11** 条（脚本逐条列出，含 `:25`、`:147`、`:193`、`:28` 等）。
- 解读：6 条 Pos 定理中 4 条无前件（由 Excl 定理直接特例化），2 条的前件是"零点不存在"而非元素侧陈述；链内**没有任何** Pos 定理的前件是位置无关的元素侧陈述。这是 §1.5 (β) 的语法证据。

<!-- STATS closure_files=794 closure_lines=112827 theorem_lemma=7093 pos_defs=4 pos_theorems=6 pos_with_zero_hyp=2 zero_concl_nonpos=11 -->

## §7 边界与已坐实/未坐实清单

7.1 已坐实。
- S1（语法/机械）：链内 Pos 的唯一证明路径经过 A_Z（§2.3 的出现次数；可 grep 复核；不排除链外另证，本档案只审计该闭包）。
- S2：链内唯一同时满足 C2/C3 的输入 Z 的陈述含零点位置；其上游是零点计数（`src/Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean:147`）；故"前提不独立"成立（复核 the premise note §0.1）。
- S3：链内无二次型正性/显式公式（`ExplicitFormula` 等 0 命中；`Weil` 1,387 行命中无判据），故形状正确的 E 缺席（§3.2、§4.2）。
- S4：Pos 的最后一步是 FE 反射（`src/New/Main.lean:194`–`:196`），不增加位置内容；位置内容全在 Excl。

7.2 未坐实（必须写明）。
- N1（字面逻辑读法 α）："链内不存在 E∧A⇒Pos"**未坐实**。若 Gate 0/U1 通过，链本身就是 A₀ ⊢ Pos，该字面命题为假；E†（`src/New/Main.lean:149`）是位置无关的反例候选（§3.4）。
- N2（强度）：Weil 正性与 RH 同阶，不是"免费公理"；本档案不主张补上它即可证 RH，只主张它是"形状正确"的候选。
- N3（核验范围）：不做数值/常数核验，不重证任何估计；三线引理的内部证明未逐行审计（U1）。

7.3 边界。
- 只在"commit 72fead1 源码文本 ＋ 链内出现关系"意义下坐实；不写"证明被推翻"（Gate 0/U1 未失败）。
- Gate 0：仓库无 `.lake`、未 build；`grep -rn "sorry" src` ＝ 0、无 `axiom` 声明仅为文本事实；`comparator.json` 的 permitted_axioms ＝ {propext, Classical.choice, Quot.sound}；`scripts/PrintAxioms.lean` 存在但未运行。故"链内推导存在"是**条件于 Gate 0** 的判断。
- U1：`src/Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean:25` 起至 `:140` 的三线/零点统计内部证明未逐行审计（前笔记已标）。若 U1 失败，S1–S4 仍成立（出现关系是文本事实），但 (α) 的真值改为"未定"。
- 引用勘误（本档案不沿用错误行号）：(i) 任务文本/the premise note 的 `PrimeError.lean:39` 实为 `:41`（`:39` 在 `def primeError` 体内）；(ii) the premise note §2 的 `QuadraticTwist.lean:808-830` 在仓库中**不存在**（`Lib/Analytic/QuadraticTwist/` 只有 `ZeroFreeTwist.lean` 一个文件）；二次扭定义在 `src/Lib/General/NumberTheory/QuadField.lean:26`，Jacobi 和估计在 `src/Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean:73`；(iii) `ZeroFreeTwist.lean` 的路径是 `src/Lib/Analytic/QuadraticTwist/`，不在 `New/Endgame/`。
- commit 72fead1 无法就地核验（无 `.git`）；本档案的"链内"指该目录树文本。
