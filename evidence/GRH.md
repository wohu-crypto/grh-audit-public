# 论证三坐实：GRH 同病（逐成员复制＋无 q-一致单塔）

- 任务：论证三坐实。对象：`grh-compact/src`（下称 `src/`），只读，未改任何被读文件。
- 状态标签：【定】源码/脚本可核对；【引】承前卡（高度-阈值/前笔记/前笔记/the summary note）；【审】读法而未机器核验；【G】缺口；【译】术语。
- 核对方式：本文每条断言给 `文件:行`；同目录 `grh_selfcheck.py` 逐条回读源码做子串断言（行号为硬约束），并输出 §6 全部统计。脚本首行打印 pwd。
- **本卡不主张 GRH 被推翻，也不主张链内逻辑矛盾**（见 §7.1）；结论只到"逐成员解释性循环"。

## §0 结论（可核对清单）

- **C1【定】`New.grh` 是逐成员的**：`fun q _ χ ρ hρ pole zero ↦ by`（`New/Main.lean:174`）。`∀q∀χ` 只在命题（`Statements.lean:6-8`），证明按成员开链；无族层参数、无族层结论。
- **C2【定】ζ 不是额外输入，而是 `N=1` 那个成员**：`h 1 1 s`、`h 1 1 (1 - s)`（`New/Main.lean:202`）；`[NeZero N]` 在 `Statements.lean:7`（ζ-成员勘正：`NeZero N ⟺ N ≥ 1`，`N=1` 合法）。故"RH 为极值退化"在源码层是字面事实（`Main.lean:4`）。
- **C3【定】每成员参数**：(N₀, a, ε, β, d, 塔, 阈值)，见 §2 表 2-1。ε 逐 ρ、d 逐窗口、塔逐 d；`P.c` 同时含 `N₀` 与 `d` 项（`AdmissibleData.lean:15-17`）。
- **C4【定】无 q-一致单塔（两种读法都排除）**：**(i) 同一个项**——`structure Data (P : Parameters)`（`AdmissibleData.lean:22`）以 P 为索引，`P.N₀` 由 `⟨q, rfl⟩`（`New/Main.lean:186`）定为 `18480q`，故同一 `D` 至多服务一个 q；**(ii) 随 q 变的族但要求 q-一致的界**——高度-阈值定理 2.1，本卡重导（§3）：`log x ≥ 1e12·18480q/ε`，q 无界 ⟹ 不存在与 q 无关的 `log x` 界。
- **C5【定】缺陷复制不是"相似"而是同一实例**：每成员重跑同一 `zero_density_quadTwist`（`ZeroFreeTwist.lean:147`；全链唯一使用点 `:200`）与同一 `.landau`（`PolarLandau.lean:88`；唯一调用点 `OneSidedCriterion.lean:32`）。
- **C6【定】族层无一致证书**：素数↔体积有（`Main.lean:121`），素数↔零点无（§6 表 6-4：794 文件 0 命中）；零点侧只有单点留数（`PrimeError.lean:69-71`）与单向排除（`PolarLandau.lean:88`）。
- **C7【审】判定**：若 Gate 0（`lake build`＋`#print axioms`）与 U1（三线引理内部）通过，则它是**合法但解释性循环的逐点排除证明**；本卡不越此线。

## §1 `New.grh` 的量词结构

### 1.1 命题层：`∀ N [NeZero N] ∀ χ ∀ s`（逐字）

`Statements.lean:6-8`：

```lean
def DirichletLNonvanishingRightOfHalf : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0
```

- `[NeZero N]` 是 `N ≥ 1` 的类型类包装（`Statements.lean:7`；ζ-成员勘正），故 `N=1` 是合法成员，不是被排除的边界。
- 同一文件另有 `DirichletLZerosOnLine`（`:10-13`）与 `PrimitiveDirichletLZerosOnLine`（`:14-16`），三处 `[NeZero N]` 分别在 `:7`、`:11`、`:15`（脚本 §1 三条断言）。

### 1.2 证明层：逐成员开链（逐字）

`New/Main.lean:174`：

```lean
lemma New.grh : DirichletLNonvanishingRightOfHalf := fun q _ χ ρ hρ pole zero ↦ by
```

七个绑定：`q`（模）、`_`（`[NeZero q]` 实例）、`χ : DirichletCharacter ℂ q`、`ρ : ℂ`、`hρ : 1/2 < ρ.re`、`pole : χ ≠ 1 ∨ ρ ≠ 1`、`zero : LFunction χ ρ = 0`。**没有**"对所有 q 同时"的对象，也**没有**族层结论——目标是 `False`：`zero` 经 `:178` 转成 `induced : entireL (χ.changeLevel (dvd_mul_left q 18480)) ρ = 0`，再与 `:181-190` 得到的 `entireL χ′ ρ ≠ 0`（χ′ 为提升后的特征）相撞。

### 1.3 ζ 经 `N = 1` 进入（三重锚点）

- 命题：`∀ (N : ℕ) [NeZero N]`（`Statements.lean:7`）；ζ 情形取 `N=1`。
- 消费：`New.zeta_zeros_on_line`（`New/Main.lean:200-204`）只用 `h 1 1`：
  `obtain _ := h 1 1 s, h 1 1 (1 - s), @Nat.or_exists_add_one, riemannZeta_zero`（`:202`）。
- 语义：`entireL` 在主特征处取 `LFunctionTrivChar₁`：
  `def entireL := ite (χ = 1) (DirichletCharacter.LFunctionTrivChar₁ N) χ.LFunction`（`QuadField.lean:31`；注释 `:29-30` 说明"主特征时等于 (s−1)L(s,χ) 的连续延拓"）；平凡特征 L 与 ζ 的关系在 `AuxiliaryPrimes.lean:54` 以 `LFunctionTrivChar_eq_mul_riemannZeta` 使用。
- 结论：`theorem riemannHypothesis : RiemannHypothesis := New.zeta_zeros_on_line New.grh`（`Main.lean:4`）——RH 就是把 `New.grh` 用在 `N=1`。
- 【审】`RiemannHypothesis` 在 `src` 内无定义（全文仅 `Main.lean:4` 一处），来自 import；本卡未核其确切定义。

## §2 逐成员复制：输入与参数

### 2.1 表 2-1　每个 (q, χ, ρ) 成员的完整参数

| 参数 | 值 | 源码锚点 | 依赖 |
|---|---|---|---|
| N₀（模） | `18480 q` | `New/Main.lean:177-178`（注释＋`changeLevel (dvd_mul_left q 18480)`）、`:186`（`⟨q, rfl⟩`）、`Different.lean:25`（`dvd_N₀ : 18480 ∣ N₀`） | q |
| a（类） | `9240 q − 1` = `N₀/2 − 1` | `New/Main.lean:177`（注释）、`:182`（`9240 * q - 1`） | q |
| χ′ | `χ.changeLevel (dvd_mul_left q 18480)` | `New/Main.lean:178` | q, χ |
| ε | `(ρ.re ⊓ 1 - 2⁻¹) / 51` | `New/Main.lean:176` | ρ |
| β | `8 * ε + 2⁻¹` | `New/Main.lean:181` | ε |
| d（扭） | 素数，`d ≡ a (mod N₀)`，`d % 8 = 7`，`N₀.Coprime d` | `Different.lean:23-28`（`Parameters`）、`:36`（`instHeegD`）、`QuadField.lean:40`（`mod_eight : d % 8 = 7`）、`OneSidedCriterion.lean:29`、`Main.lean:189` | q |
| 塔 s | `s = (e+1)*22`，`s ≤ 32 logX` | `AdmissibleData.lean:25`、`:33`（`m_pow`） | x |
| towerDeg | `3 ^ (.log 3 s + 5) * 2 ^ s` | `Different.lean:41` | s |
| N₁ | `P.N₀ * towerDeg s` | `Different.lean:44` | N₀, s |
| 阈值 | `log x ≥ 1e12·P.c/ε` | `AdmissibleData.lean:29`（`scale`）＋`DataExist.lean:51`＋`Magnitudes.lean:21`（`P.N₀ ≤ P.c`） | q, ε |

- `P.c` 本身含 `d`：`Parameters.c := … + (2 * P.d + 6) + (P.N₀ + |chowlaSelbergConst P.d| + …)`（`AdmissibleData.lean:15-17`）。故 `18480q` 只是阈值下界里的 q 因子；真阈值随 d 再增。
- ε 的显式值：`β = 8ε + 1/2 = (16·Reρ + 43)/102`（Reρ ≤ 1 时），`β < Reρ ⟺ Reρ > 1/2`；`Reρ ≥ 1` 时 `ρ.re ⊓ 1 = 1`，`ε = 1/102`。这两点正是 `:175` 注释"`51` gives `ε < 1/100` and `8 ε + 1/2 < re ρ`"与 `:181`/`:183` 两处 `by grind` 的内容（脚本 §6 数值网格复核）。

### 2.2 同一机制被每成员复用（机制计数）

- **零密度**：`zero_density_quadTwist`（`ZeroFreeTwist.lean:147-149`）在全仓出现 2 次 = 定义 + 唯一使用 `:200`（脚本表 6-3）。
- **好扭选择**：`exists_entireL_quadTwist_ne_zero`（`ZeroFreeTwist.lean:193-196`）出现 2 次 = 定义 + 唯一调用 `OneSidedCriterion.lean:31`。
- **Landau**：`IsPolar.landau`（`PolarLandau.lean:88-89`）出现 2 次 = 定义 + 唯一调用 `OneSidedCriterion.lean:32`。
- **塔存在性**：`exists_data`（`DataExist.lean:49-51`）出现 5 次 = 1 定义 + 1 调用（`Main.lean:151`）+ 3 处文档（`Main.lean:70,91,98`）。
- **单边界**：`eventually_primeError_le_rpow`（`Main.lean:149-150`）出现 5 次 = 1 定义 + 1 调用（`Main.lean:190`）+ 3 处文档（`Main.lean:75,92,184`）。

### 2.3 三层嵌套复制（q → ρ → d），内层还是无穷族

1. 外层：`fun q _ χ ρ hρ pole zero ↦`（`Main.lean:174`）——每个 (q,χ,ρ) 一次。
2. 中层：`ε` 由 `ρ.re` 定（`:176`），β 由 ε 定（`:181`）——同一 q、不同 ρ 就是不同 ε/β/窗口。
3. 内层：criterion 的前提是 `h : ∀ d : Primes, d = a → … ∧ ∀ᶠ x, primeError d M x ≤ x^(β-1)`（`OneSidedCriterion.lean:29`），由 `(fun d h ↦ ?_)`（`Main.lean:183`）逐 d 消去；**每个 d** 在 `:186` 重建一个 `P`（`N₀=18480q`，`d`）并在 `:190` 再申请一次 `eventually_primeError_le_rpow`。
4. 故"成员"不止 (q,χ,ρ)：证明对 **每个算术级数 `a mod N₀` 中的每个素数 d**（无穷多）都构造一套 `P` 与一个 `∀ᶠ x` 的塔。机制上，`∀ d` 的无穷族里只有一个 d 会被 `:31` 选中用于结论；但**前提要求全部 d 都成立**，证明也就全部构造。

## §3 无 q-一致单塔：从源码重导（高度-阈值定理 2.1）

### 3.1 数值路线：五步链条（每步一锚点）

1. `scale`：`1e12 * P.c ≤ log logB ∧ 100 * log logB ≤ logX ∧ …`（`AdmissibleData.lean:29-30`）。
2. 尺度约定：`logX = log x`（字段注释 `AdmissibleData.lean:23-24`），且 `abbrev x := D.logX.exp`（`:52`）——故 `D.logX = log D.x`。
3. 塔的构造：`exists_data P`（`DataExist.lean:49-51`）给出 `∀ᶠ x, ∃ D : Data P, D.x = x ∧ … ∧ log (log D.b) = ε * log x ∧ …`。注意 `log log b = ε log x` 的出处是 **`DataExist.lean:51`**（高度-阈值 E-740-1 已勘正），不是 `AdmissibleData.lean:29`。
4. 常数下界：`c_ge : 64 ≤ P.c ∧ P.N₀ ≤ P.c ∧ P.d ≤ P.c ∧ φ P.N₀ ≤ P.c`（`Magnitudes.lean:21`）——取第二合取项 `P.N₀ ≤ P.c`。
5. 模数：`P.N₀ = 18480 q`。`dvd_N₀ : 18480 ∣ N₀`（`Different.lean:25`）＋`let P := mk _ d ⟨q, rfl⟩ d.2`（`Main.lean:186`）——`⟨q, rfl⟩` 的类型是 `18480 ∣ 18480 * q`，故 `N₀` 就是 `18480 * q`；`Main.lean:177-178` 的注释也明写 `N₀ = 18480 q`、类 `N₀ / 2 - 1`（＝`:182` 的 `9240*q − 1`）。

合成：`1e12 · 18480 q = 1e12 · N₀ ≤ 1e12 · P.c ≤ log log b = ε · log x`，故

> **`log x ≥ 1e12 · 18480 q / ε`**（对每个成员、每个 d 都成立；下界与 d 无关，真阈值更大）。

### 3.2 不存在性：q ↦ 阈值无界（"q-一致"意义下的不可能）

把"单一塔"分成两种读法，两种都被排除。

**读法 (i)：同一个项 `(x, D, d)`。** 一个项 `D` 的类型是 `Data P`（`AdmissibleData.lean:22`），而 `P.N₀` 由 `⟨q, rfl⟩`（`New/Main.lean:186`）定为 `18480q`；同一 `D` 只有一个 `N₀`，故 `18480q = 18480q′ ⟹ q = q′`：**同一项至多服务一个 q**。这一读法下不可能性是**类型/算术的**，不需要任何估计；但它只排除"字面上的同一个塔"，说服力有限，故必须补读法 (ii)。

**读法 (ii)：随 q 变的构造族 `q ↦ (x(q), P_q)`，但要求 q-一致的界。** 链对每个 q 给出 `log x ≥ 1e12·18480q/ε`（§3.1）。若存在与 q 无关的常数 `C` 使该构造对一切 q 都在 `log x ≥ C` 内运行，则须 `C ≥ sup_q 1e12·18480q/ε = ∞`（q 无界、ε > 0 由 `New/Main.lean:181` 的 `by grind` 给出），矛盾。故**没有 q-一致的 `log x` 界**：对每个固定的 `log x`，取 `q > ε·log x/(1e12·18480)` 即越界。∎

- 这正是 高度-阈值定理的实质：不是"构造失败"，而是用显式下界证明的**不存在性**（高度-阈值审 2.2 登记为"不存在（已证）"，不是缺口）。本卡把"单塔"的两种读法分开，避免一词歧义：**(i) 平凡地不可能，(ii) 用阈值不可能**。
- 等价读法：`sup_q 1e12·18480q/ε = ∞`；再令 `δ = Reρ − 1/2 → 0`（`ε = δ/51`）又得一层无界。
- 注（高度-阈值注 1.2，本卡复核）：`100·log logB ≤ logX`（`AdmissibleData.lean:29`）与 `log log b = ε log x`（`DataExist.lean:51`）合得 `100ε ≤ 1`，即 `ε ≤ 1/100`——这**就是** `exists_data` 的前提 `e1 : ε < 1/100`（`DataExist.lean:49`）的来源，不是外加假设。
- 【审】`DataExist.lean:59` 的 `ev 0 (1e12 * P.c).exp` 把同一 floor 直接写进 `filter_upwards`；按 Mathlib `tendsto_exp_mul_div_rpow_atTop` 的形状读作 `x ≥ 6·1e12·P.c/ε`。此读法未逐字核，但方向与 `scale` 路线一致（更强 6 倍），不影响结论。

### 3.3 区分：q-一致 vs 高度一致

- 读法 (ii) 只否定"q-一致的界"，**不**否定"每个 q 有自己的一套 `(x, D, d)`"：后者是 高度-阈值定理 1.1（固定 q、固定窗，逐点存在），本卡不反对。
- 【译】"无 q-一致单塔"（本卡）与"无界高度无单塔"（高度-阈值 §3 的 G-A″-5）是两件事：后者等价于固定扭在 `Re s ≥ β` 半平面零自由（`ZeroFreeTwist.lean:193-196` 去掉 `|im s| ≤ y`），仍是缺口，本卡**不**主张；前者是算术/阈值事实。
- 【定】型事实只用于说明"同一个项"的读法：`structure Data (P : Parameters)`（`AdmissibleData.lean:22`）以 `P` 为索引，`exists_data P : ∀ᶠ x, ∃ D : Data P, …`（`DataExist.lean:49`）；故"塔"天然是 P（因而是 q）索引族。

## §4 缺陷复制：每个成员重复论证一与论证二

### 4.1 论证一（前提不独立／自我指涉）在每成员上复制

- 计数对象就是零点集：`zero_density_quadTwist` 的坏 d 集合定义为
  `#{d ∈ Ioc 0 x | ∃ _ : Fact d.Prime, d % 8 = 7 ∧ N.Coprime d ∧ ∃ s, 1 / 2 + 9 * η ≤ re s ∧ |im s| ≤ y ∧ entireL (quadTwist ξ d) s = 0}`（`ZeroFreeTwist.lean:147-149`）。
- 结论是同一区域的零自由：`∃ d, d = a ∧ ∀ ξ s, β ≤ re s → |im s| ≤ y → entireL (quadTwist N ξ d) s ≠ 0`（`ZeroFreeTwist.lean:193-196`）。
- 用"存在带内零点的 d 的计数上界"推出"存在无带内零点的 d"——前提与结论同指那个零点集，**不独立**。
- 每成员在 `(N = N₀ = 18480q, ξ = χ′, y = |ρ.im|, β = 8ε+1/2)` 上重实例化一次（`OneSidedCriterion.lean:31` 传 `|ρ.im|`），且不引用任何成员外的独立输入。故论证一在**每个** (q,χ,ρ) 上原样重复。

### 4.2 论证二（缺 `E ∧ A ⇒ Pos`）在每成员上复制

- 链内正性只有点态一条：`lambdaClass_nonneg_and_abs_le : 0 ≤ lambdaClass d M ν ∧ |lambdaClass d M ν| ≤ 2 * ν`（`PrimeError.lean:41`，**点态** λ≥0）。
- 区域侧的正性前提是 `hr : ∀ x, β < x → 0 ≤ (r x).re`（`PolarLandau.lean:88`）。它在 `OneSidedCriterion.lean:32` 由 `le_total · 1 |>.rec ?_ ?_` 分 `x ≤ 1 / x ≥ 1` 两案、再用 `simp +contextual` 从 `primeError` 的定义逐点算出——**由 x 的符号算出，不是引一条独立正性公理**。
- 零点只以单点留数进入：`isPolar_primeError` 的残数 `(∑ ξ, (ord_s L̃(ξ) − ord_s L̃(ξ(·/d)))) / (φ(M) s(1−s))`（`PrimeError.lean:69-71`）。
- 于是链内没有"元素＋公理 ⇒ 位置"的定理：既无族层的 `E ∧ A ⇒ Pos`，每个成员内部也没有。每成员重复同一缺口。

### 4.3 族层无一致证书（承 分离笔记 C2，本卡复核）

- 素数↔体积**有**：`star_inequality : D.m * D.remainder ≤ D.logB ^ 2 * D.budget`（`Main.lean:121`），输入是 `integral_forms_long` / `heightPerRow_le` 等（`Main.lean:134`、`:145`）。
- 素数↔零点**无**：`grep -rnE 'sum_rho|zero_sum|ExplicitFormula|RiemannWeil|explicit_formula' src` 在 **794** 个 `.lean` 文件上 **0 命中**（脚本表 6-4，退出码类比 1）。
- 零点侧全部入口：单点留数（`PrimeError.lean:69-71`）与单向排除（`PolarLandau.lean:88`）。没有显式公式/Weil 求和/零点计数与素数和的联立。
- 故"E ∧ A ⇒ Pos"在族层与逐成员层**都缺**；这解释了为什么"逐成员复制"不是文风问题而是结构问题。

## §5 反方最强论证与回应

- **反驳 A（最强）："GRH 本来就是 `∀q∀χ` 的全称命题，逐成员充分，不需要一致塔。"**
  回应：**接受其逻辑点**。命题层确实不需要一致塔——`∀q∀χ` 已经逐成员说尽，没有额外"族层内容"。论证三的主张**不是**"证 GRH 需要一致塔"，而是"该证明的每个成员都是同一个循环论证的实例"。接受 A 后，精确主张降为两条：
  （i）D3 复制：论证一在每个成员上原样出现（§4.1）——**已坐实**；
  （ii）无一致塔只是**额外发现**：该证明连"升级为族层论证"都做不到（§3），但它**不**构成对 GRH 命题的反驳。
  故 A 削弱的是"缺塔"这一条的证据力，不削弱"逐成员循环"这一条。
- **反驳 B："GRH 有独立的族层论证（显式公式／Weil 显式公式／函数方程）。"**
  回应：本档案审计的是**这条链**。链内 0 命中（§4.3）；`star_inequality`（`Main.lean:121`）是素数↔体积，不是素数↔零点；零点只以留数（`PrimeError.lean:69-71`）进入。若主张链外另有族层论证，那是另一份证明，不在本档案范围（§7.3）。
- **反驳 C："ε、d 逐成员不同只是技术选择，统一取小 ε、大 x 即可。"**
  回应：`ε → 0` 使阈值 `1e12·18480q/ε → ∞`；且 `Data` 以 `P` 为索引（§3.3），统一 `ε` 消不掉 q 因子。固定 q 时可统一（高度-阈值注 E-3 正是"单调性需固定 q"），跨 q 不可。
- **反驳 D："`New.grh` 是 Lean 定理，机器已核验，故不是循环。"**
  回应：机器核验（若通过）只保证"mathlib 一致 ⟹ 陈述为真"，不改变证明的**依赖结构**；而 Gate 0 本卡未验证（无 `.lake`，§7.2）。"被核验"与"前提独立"是两个维度。

## §6 机械统计（脚本 `grh_selfcheck.py` 输出，2026-11-30 实跑）

调用：`python3 scripts/grh_selfcheck.py`（首行打印 pwd = `.`）。

### 表 6-1　文件行数（12 个关键文件，共 1762 行）

| 文件 | 行数 | 文件 | 行数 |
|---|---|---|---|
| `New/Main.lean` | 204 | `New/Data/Different.lean` | 366 |
| `Statements.lean` | 16 | `New/Data/Magnitudes.lean` | 213 |
| `Main.lean` | 13 | `New/Endgame/OneSidedCriterion.lean` | 99 |
| `New/Data/AdmissibleData.lean` | 151 | `New/Endgame/PrimeError.lean` | 111 |
| `New/Data/DataExist.lean` | 108 | `Lib/Analytic/Landau/PolarLandau.lean` | 136 |
| `Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean` | 206 | `Lib/General/NumberTheory/QuadField.lean` | 139 |

### 表 6-2　阈值表（`log x ≥ 1e12·18480q/ε = 9.4248e17·q/δ`，`δ = Reρ − 1/2`）

| q | ε=1/102 时 log x 下界 | δ=1/2（即 ε=1/102）时下界 |
|---|---|---|
| 1 | 1.884960e+18 | 1.884960e+18 |
| 2 | 3.769920e+18 | 3.769920e+18 |
| 10 | 1.884960e+19 | 1.884960e+19 |
| 10² | 1.884960e+20 | 1.884960e+20 |
| 10³ | 1.884960e+21 | 1.884960e+21 |
| 10⁶ | 1.884960e+24 | 1.884960e+24 |
| 10⁹ | 1.884960e+27 | 1.884960e+27 |

`δ → 0`（Reρ → 1/2⁺）时下界 → ∞；故 `sup_q sup_δ = ∞`，与 §3.2 一致。

### 表 6-3　符号出现次数（全仓 794 个 `.lean`）

| 符号 | 次数 | 读法 |
|---|---|---|
| `DirichletLNonvanishingRightOfHalf` | 5 | 1 定义（`Statements.lean:6`）+ 1 证（`New/Main.lean:174`）+ 2 用（`:194`、`:200`）+ 1 再导出（`Main.lean:8`） |
| `New.grh` | 4 | `New/Main.lean:174`；`Main.lean:4,8,10` |
| `eventually_primeError_le_rpow` | 5 | 1 定义 + 1 调用 + 3 文档 |
| `exists_data` | 5 | 1 定义 + 1 调用 + 3 文档 |
| `zero_density_quadTwist` | 2 | 1 定义 + 1 使用（唯一） |
| `exists_entireL_quadTwist_ne_zero` | 2 | 1 定义 + 1 调用（唯一） |
| `.landau` | 2 | 1 定义 + 1 调用（唯一） |
| `1e12` | 3 | `AdmissibleData.lean:29`；`DataExist.lean:57,59` |
| `18480` | 5 | `New/Main.lean:177,178,182`；`Different.lean:21,25` |
| `NeZero N` | 64 | 全仓；其中 `Statements.lean` 仅 3（`:7,11,15`） |

### 表 6-4　分离笔记 C2 复核：素数↔零点联立

| 项 | 值 |
|---|---|
| 正则 | `sum_rho|zero_sum|ExplicitFormula|RiemannWeil|explicit_formula` |
| 扫描 | 794 个 `.lean`（`src/` 递归） |
| 命中 | **0**（退出码类比 1） |
| 结论 | 链内无素数↔零点联立；唯一族层不等式是素数↔体积（`Main.lean:121`） |

### 表 6-5　逐成员代数自检

| 检查 | 结果 |
|---|---|
| `(9240q−1)² mod 18480q = 1`，`q = 1..1000` | 反例 0 |
| `gcd(9240q−1, 18480q) = 1`，`q = 1..1000` | 反例 0 |
| `0 < ε < 1/100`（网格 `Reρ ∈ (1/2, 11]`） | 无例外，ε 上确界 0.0098039216 = 1/102 |
| `1/2 < β < Reρ`（同网格） | 无例外 |
| `18480 = 2⁴·3·5·7·11`；`N₀/2 − 1 = 9240q − 1` | 恒等 |

### 表 6-6　脚本汇总

- 源码断言 **72/72 通过**（脚本 §1；每条 = 文件:行:片段，行号硬约束）。
- `RESULT: PASS`（脚本末行；退出码 0）。

## §7 边界

### 7.1 不主张的事

- **不写"GRH 被推翻"**：本卡没有给出 GRH 的反例，也没有给出链内矛盾。若 Gate 0/U1 通过，该链仍是"合法但解释性循环的逐点排除证明"（the summary note §6.3 的原判）。
- **不写"链内逻辑矛盾"**：N1/N2 已消解为簿记（the summary note §6.2），本卡未复活。
- **不写"一致塔是 GRH 的必要条件"**：§5 反驳 A 已接受"命题层不需要塔"；无塔只是"该证明不能升级为族层论证"。

### 7.2 Gate 0 与 U1

- **Gate 0（`lake build`＋`#print axioms`）：未验证。** 本副本**无 `.lake`**（脚本 §0：`lake dir = False`），需先取/建 mathlib（`lakefile.toml`：`mathlib` rev `56a005855ea17e0b0958f73ec801ae140b0a1679`）；`lean`/`lake` 在 PATH（`<elan>/bin`）。`comparator.json` 列 `permitted_axioms = [propext, Quot.sound, Classical.choice]`、`enable_nanoda = true`；`Challenge.lean` 以 `sorry` 占位五定理（`Challenge.lean:7-20`）。本卡**不**下"通过/不通过"结论。
- **U1（三线引理内部）：未审**（不在 前笔记 范围；属 区域/两矛盾线）。
- 【审】链内 10 个关键文件 `grep 'sorry\|axiom\|admit\|native_decide'` 0 命中；全仓 `^\s*axiom ` 0 命中。这**不**等于 Gate 0 通过（构建与公理打印是另一回事）。

### 7.3 版本与引用

- **commit 72fead1：不可 git 校验**——`grh-lean` 无 `.git`（脚本 §0：`git repo = False`）。本卡按 前笔记/前笔记 的既述引用该 commit，并已在脚本中对**当前副本**逐行核实；若副本与 72fead1 有差异，以本卡脚本的 72 条断言为准。
- 二手结论（高度-阈值定理 2.1、`NeZero` 勘正、grep 0）均标【引】并已在本卡重跑/重导；未重跑的部分标【审】。

### 7.4 判定

> **论证三成立到如下程度：GRH 的这条链在命题层是 `∀q∀χ` 的逐成员全称，在证明层对每个成员原样复制同一零密度＋同一 Landau（论证一）与同一点态正性缺口（论证二），并且不存在 q-一致的塔（读法 (i) 类型排除、读法 (ii) 阈值排除）。结论只到"逐成员解释性循环"。**

## 附　证据表

| 论点 | 证据（文件:行） |
|---|---|
| `∀q∀χ` 命题 | `Statements.lean:6-8` |
| 证明逐成员开链 | `New/Main.lean:174` |
| ζ 经 `N=1` 进入 | `New/Main.lean:202`；`Statements.lean:7`；`QuadField.lean:31` |
| RH = N=1 退化 | `Main.lean:4`；`New/Main.lean:200-204` |
| N₀ = 18480q | `New/Main.lean:177-178,186`；`Different.lean:25` |
| a = 9240q−1 | `New/Main.lean:182` |
| ε、β 逐 ρ | `New/Main.lean:176,181` |
| 塔逐 d | `New/Main.lean:183,186,190` |
| 同一零密度 | `ZeroFreeTwist.lean:147-149`（唯一使用 `:200`） |
| 同一 Landau | `PolarLandau.lean:88-89`（唯一调用 `OneSidedCriterion.lean:32`） |
| 阈值 `log x ≥ 1e12·18480q/ε` | `AdmissibleData.lean:29`＋`DataExist.lean:51`＋`Magnitudes.lean:21` |
| 读法 (i)：同一项至多服务一个 q | `AdmissibleData.lean:22`＋`DataExist.lean:49`＋`New/Main.lean:186` |
| 论证一（计数对象＝零点） | `ZeroFreeTwist.lean:148` vs `:193-196` |
| 论证二（仅点态正性） | `PrimeError.lean:41`；`PolarLandau.lean:88`；`OneSidedCriterion.lean:32` |
| 素数↔体积有 | `Main.lean:121` |
| 素数↔零点无 | 表 6-4（794 文件 0 命中） |
| Gate 0 未验证 | 无 `.lake`；`comparator.json`；`Challenge.lean` |

## 命令与指纹

- 读：`sed -n '174,204p' New/Main.lean`；`sed -n '1,16p' Statements.lean`；`sed -n '22,52p' New/Data/AdmissibleData.lean`；`sed -n '47,60p' New/Data/DataExist.lean`；`sed -n '23,44p' New/Data/Different.lean`；`sed -n '21p' New/Data/Magnitudes.lean`；`sed -n '28,36p' New/Endgame/OneSidedCriterion.lean`；`sed -n '38,41p;69,71p' New/Endgame/PrimeError.lean`；`sed -n '88,89p' Lib/Analytic/Landau/PolarLandau.lean`；`sed -n '147,149p;193,201p' Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean`；`sed -n '31p' Lib/General/NumberTheory/QuadField.lean`。
- 统计：`python3 scripts/grh_selfcheck.py`。
- 不主张 RH/GRH；未改任何被读文件。
