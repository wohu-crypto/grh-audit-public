# Argument one：论证一坐实——紧凑版 GRH 证明的前提不独立（自我指涉）

- 任务：论证一坐实；执行：indep；日期：2026-11-30。
- 对象：`grh-lean`，声明 commit `72fead1`（仓库内无 `.git`，本地不可复核；出处见仓库 `repo.json`，指向 `github lsernau/grh-lean`）。源码根 `grh-compact/src`：794 个 `.lean`，112827 行（与 `find . -name '*.lean' | xargs wc -l` 同口径），10380 个声明。
- 证据：`scripts/indep_selfcheck.py`（自检脚本，首行打印 pwd）与 `scripts/indep_selfcheck.out`（本次运行，exit 0）。本文全部数字出自该次运行；全部行号由脚本 [7] 见证链（12/12 PASS）与 [9] 锚点（38/38 PASS）核验。
- 路径约定：下文 `file:line` 一律相对 `grh-compact/src/`。
- 分析口径（限制前置）：Lean **文本级**（去注释/字符串后按声明名解析），未做 elaboration、未 `lake build`、未 `#print axioms`；"引用闭包"是上近似，脚本同时给 V1（base≥4）与 V2（base≥6）两口径。凡需读证明项语义的，标"人工判读"。

## 1. 判据的精确陈述

**D1（位置无关）**：命题 P 的陈述不把"零点在某区域存在/不存在"作为被断定对象或子句量化的对象；等价地，P 可以在完全不知道任何零点位置的情况下陈述与检验。形式判据：P 的语法中不出现 `L(s)=0`、`零点存在`、`analyticOrderNatAt`、`零点计数` 作为结论或前件（允许出现"L 函数"本身与"非零"以外的解析性质）。

**D2（独立证明）**：`P ⊢ C` 中 P 的每条成员都是公理或公认输入，且 P 的决定性成员位置无关（至少不把 C 或其否定作为成员）。D2 是"证明 C 时不把 C 的内容当前提"。

**D3（自我指涉/前提不独立）**：`P ⊢ C` 成立，但 P 的**决定性成员本身是关于零点位置的统计/存在命题**（满足 D1 的反面）。此时 P 与 C 同域，P 不能充当独立前提。

**D4（循环论证）**：P 依赖 C 或 ¬C（显式或等价改写）。D3 不蕴含 D4：零点统计可以不由 GRH 推出，却仍然是零点命题。

**一句话关系**：D1 管"前提的陈述是否关于零点位置"，D2 管"前提能否独立于结论成立"，D3 恰是"D2 所需的位置无关性在决定性前提上失败"的情形；本档案只坐实 D3，并明确 D4 不成立。

**判定程序（可核对的三步）**：
1. 取 `New.grh`（`New/Main.lean:174`）闭包内的承重声明，逐条看陈述（§2）；
2. 标出结论或前件以 `entireL/LFunction/riemannZeta = 0`、零点存在、`analyticOrderNatAt` 为对象的条目（机械 Z_syn＋人工 Z_sem，§2/§3b）；
3. 检查"把结论从前提推出"的关键一步是否必须经过这些条目（§3 见证链；§5 替代路线审计）。
若 2、3 皆为"是"，则 D3 成立；只有当还能证明 P 依赖 C 或 ¬C 时，D4 才成立（本档案不主张）。

## 2. 承重前提清单

**选取方法与诚实声明**：下表 18 条声明＋1 个假设槽是**人工判读的脊柱**：从 `New.grh`（`New/Main.lean:174`）的证明项出发，沿 `New/Main.lean:181/190/151-152` 的关键实参递归，并补入任务书点名的七项与两个定义。它不是机械最小割；脚本 [3] 逐条核验其 `in_closure = Y`（18/18 全部为 Y），[7]/[8] 核验引用边与见证行，[2]/[5] 给出机械闭包作为上界。列含义：`Zs`=语法含零点断言，`Ps`=语法位置无关，`zd`=依赖 `zero_density_quadTwist`。

| # | file:line | 声明 | kind | clo | Zs | Ps | zd | 角色 |
|---|---|---|---|---|---|---|---|---|
| 1 | `New/Main.lean:174` | `New.grh` | lemma | Y | Y | - | Y | 目标定理：结论 `DirichletLNonvanishingRightOfHalf`（`Statements.lean:6`）即 L(ρ)≠0 |
| 2 | `New/Main.lean:149` | `eventually_primeError_le_rpow` | lemma | Y | - | Y | - | 素数误差上界 `primeError ≤ x^(8ε+1/2−1)`，陈述不含零点 |
| 3 | `New/Data/DataExist.lean:49` | `exists_data` | lemma | Y | - | Y | - | 塔数据无条件存在（Behrend/类群鸽笼），不含零点 |
| 4 | `New/Main.lean:121` | `star_inequality` | lemma | Y | - | Y | - | `D.m * D.remainder ≤ D.logB^2 * D.budget` |
| 5 | `New/Endgame/PrimeError.lean:69` | `isPolar_primeError` | lemma | Y | Y | - | - | 结论 `IsPolar (primeError …) (fun s ↦ ∑ξ(ord_ξ(s)−ord_twist,ξ(s))/…)`，r 是零阶差 |
| 6 | `Lib/Analytic/Landau/PolarLandau.lean:88` | `IsPolar.landau` | lemma | Y | - | Y | - | 一般 Tauberian 引理：符号 ⇒ 半平面无零点（其 `hr` 槽见下） |
| 7 | `Lib/Analytic/Landau/PolarLandau.lean:55` | `entireL_ne_zero` | lemma | Y | Y | - | - | 无条件零自由半平面 `1 ≤ re s ⇒ entireL χ s ≠ 0` |
| 8 | `Lib/Analytic/Landau/PolarLandau.lean:64` | `tendsto_sub_mul_logDeriv_entireL` | lemma | Y | Y | - | - | `(analyticOrderNatAt (entireL χ) s = 0 ↔ entireL χ s ≠ 0) ∧ Tendsto …` |
| 9 | `Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean:193` | `exists_entireL_quadTwist_ne_zero` | lemma | Y | Y | - | Y | `∃ d=a, ∀ξs, β≤re s → |im s|≤y → entireL(quadTwist ξ d)s ≠ 0` |
| 10 | `Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean:147` | `zero_density_quadTwist` | lemma | Y | Y | - | Y | 带内零点计数 `=O x^(1−η/2)`（逐字见 §3.1） |
| 11 | `Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean:25` | `three_lines_bound_of_LFunction_eq_zero` | lemma | Y | Y | - | - | 前件 `χ.LFunction s = 0`，结论 `‖gaussianMellin j s‖^2 ≤ C/T^(2η)` |
| 12 | `Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean:131` | `sum_thetaTailIntegral_le` | lemma | Y | - | Y | - | theta 尾积分界 `∑ … ≤ C*T^(2+η)` |
| 13 | `New/Endgame/OneSidedCriterion.lean:28` | `entireL_ne_zero_of_primeError_le` | lemma | Y | Y | - | Y | 结论 `entireL χ ρ ≠ 0`（给定 `β < ρ.re`） |
| 14 | `New/Endgame/PrimeError.lean:41` | `lambdaClass_nonneg_and_abs_le` | lemma | Y | - | Y | - | `0 ≤ lambdaClass ν ∧ |lambdaClass ν| ≤ 2ν` |
| 15 | `New/Endgame/OneSidedCriterion.lean:73` | `IsPolar.exists_window_sub_mul_le` | lemma | Y | - | Y | - | 窗口乘法引理 |
| 16 | `New/Data/Different.lean:74` | `Parameters.coprime_N₁_d` | lemma | Y | - | Y | - | `(P.N₁ s).Coprime P.d` |
| 17 | `Lib/General/NumberTheory/QuadField.lean:31` | `entireL` | def | Y | - | Y | - | `ite (χ = 1) LFunctionTrivChar₁ χ.LFunction` |
| 18 | `Lib/General/NumberTheory/QuadField.lean:26` | `quadTwist` | def | Y | - | Y | - | `χ.changeLevel … * (chiK d).ringHomComp …` |
| — | `New/Endgame/OneSidedCriterion.lean:33` | **`hr`（假设槽，非声明）** | slot | Y | Y(sem) | - | Y | `(le_total · 1 \|>.rec ?_ ?_)`；truth condition 是零阶约束（§3.3） |

**机械汇总（脚本 [3]/[3b]/[12]）**：DECISIVE 声明 18 条，`Z_syn = 8`，`P_syn = 10`；加上 `hr` 槽后语义判定 `Z_sem = 9`（8 条 Z_syn 与语义重合，`hr` 是唯一的"语法位置无关、语义为零点约束"的条目）。七项点名项全部覆盖：`zero_density_quadTwist`（ZFT:147）、`exists_entireL_quadTwist_ne_zero`（ZFT:193）、`hr`（OSC:33）、`IsPolar.landau`（PL:88）、`entireL_ne_zero_of_primeError_le`（OSC:28）、`exists_data`（DE:49）、`eventually_primeError_le_rpow`（Main:149）。

**三点必须说清的判定**：
- `IsPolar.landau`（`PolarLandau.lean:88`）本身**位置无关**（一般 Tauberian 引理，陈述不含任何具体 L 的零点词）。但它在 `OneSidedCriterion.lean:32` 的实例化以 `hr` 为第三个实参（`:33` 的 `le_total · 1 |>.rec ?_ ?_`），而 `hr` 的 truth condition 是零阶差非负（§3.3）。所以"landau 位置无关"不能推出"整条链位置无关"；landau 只是把正性翻译成无零点的桥。
- `entireL_ne_zero`（`PolarLandau.lean:55`）是**无条件**的零自由半平面（re≥1），陈述位置相关（断言零点不存在），但不依赖 GRH，且只覆盖 `re s ≥ 1`，不能触及 `1/2 < re s < 1`。它不构成循环，也不是替代路线（§5）。
- `exists_data`（`DataExist.lean:49`）、`star_inequality`（`New/Main.lean:121`）、`lambdaClass_nonneg_and_abs_le`（`PrimeError.lean:41`）、`coprime_N₁_d`（`Different.lean:74`）、`exists_window_sub_mul_le`（`OneSidedCriterion.lean:73`）的陈述均不含零点位置，是真正的"塔/算术"侧位置无关输入。

## 3. 自指链的证明

### 3.1 被计数的对象就是"带内零点"

`zero_density_quadTwist` 陈述逐字（`ZeroFreeTwist.lean:147-149`，脚本 [10] 原样输出）：

```
lemma zero_density_quadTwist (hη : 0 < η) (y : ℝ) : (fun x : ℕ ↦ (#{d ∈ Ioc 0 x |
    ∃ _ : Fact d.Prime, d % 8 = 7 ∧ N.Coprime d ∧ ∃ s, 1 / 2 + 9 * η ≤ re s ∧ |im s| ≤ y ∧
    entireL (quadTwist ξ d) s = 0} : ℝ)) =O[atTop] fun x ↦ (x : ℝ) ^ (1 - η / 2) := by
```

被计数的集合逐字就是"满足 `∃ s, 1/2+9η ≤ re s ∧ |im s| ≤ y ∧ entireL (quadTwist ξ d) s = 0` 的 `d`"：即"该扭的 L 在带内存在零点"的素数 `d` 的个数。这就是 D1 的反面：结论是关于零点存在/位置的定量统计。

### 3.2 好扭由该计数选出

`exists_entireL_quadTwist_ne_zero`（`ZeroFreeTwist.lean:193-196`）：

```
lemma exists_entireL_quadTwist_ne_zero {β} y {a : ZMod N} (hβ : 1 / 2 < β) (ha : IsUnit a) (H :
  ∀ d : Primes, d = a → d.1 % 8 = 7 ∧ N.Coprime d) : ∃ d : Primes, d = a ∧ ∀ ξ s,
  β ≤ re s → |im s| ≤ y → entireL (@quadTwist
  N ξ d _) s ≠ 0 := (exists_pos_mul_lt (lt_min one_pos (sub_pos.2 hβ)) 9).elim fun η ⟨hη, h⟩ ↦ by
  by_contra!
  refine not_summable_residueClass_prime_div ha ((LSeriesSummable_logMul_of_lt_re (s := 1)
    ((LSeriesSummable_of_sum_norm_bigO (s := 1 - η / 2 / 2) (f := fun n ↦ ite (n.Prime ∧ n = a) 1 0)
    (.trans (.of_norm_le fun x ↦ ?_) (.fun_sum (s := ⊤) fun ξ _ ↦ @zero_density_quadTwist N _ ξ _ hη
    y)) (by grind) (by simpa)).abscissaOfAbsConv_le.trans_lt (mod_cast by simpa))
```

结构（`:196-201`，人工判读）：若结论不成立（`by_contra!`，`:197`），则凡 `d ≡ a` 的素数都在带内有零点；于是把 `zero_density_quadTwist`（`:200`，参数 η 由 `:196` 的 `exists_pos_mul_lt` 按 `β` 选出）给出的 `O(x^(1−η/2))` 计数上界，喂给 `LSeriesSummable_of_sum_norm_bigO`，得到 `∑_{d≡a} 1/d^s` 收敛（`:198-201`），与外部输入 `not_summable_residueClass_prime_div ha` 矛盾。即：**"存在一个在带内没有任何零点的扭"这一存在性，是由"带内零点的总数上界"反证得到的**。η 由 β 派生（`:196`）是参数图依赖，不是本档案的指控点（the synthesis noted Synth.md:129 记为 N2 簿记）。

### 3.3 它把"无零点"变成实轴正性（`hr`）

`hr` 不是声明，而是 `IsPolar.landau` 的假设槽（`PolarLandau.lean:88`：`(hr : ∀ x, β < x → 0 ≤ (r x).re)`）。它在 `OneSidedCriterion.lean:33` 的实例化是 `(le_total · 1 |>.rec ?_ ?_)`，两个分支（人工判读 `:33-36`）：

- `x ≥ 1` 分支：`entireL_ne_zero`（`PolarLandau.lean:55`）给出两侧 L 的零点阶均为 0，差为 0；
- `x ≤ 1` 分支：`hZ`（`OneSidedCriterion.lean:31`，来自 `exists_entireL_quadTwist_ne_zero |ρ.im| hβ ha …`）给出**扭 L** 在 `β ≤ re s ≤ 1`、`|im s| ≤ |ρ.im|` 的盒内阶为 0；基 L 的阶作为自然数非负，故差非负（`r` 的定义见 `PrimeError.lean:69-71`：两侧阶先取 `(· : ℂ)` 再作差）；
- `:34-36` 的 `simp +contextual [le_of_lt, div_re, (tendsto_sub_mul_logDeriv_entireL _).1.2, *, normSq, entireL_ne_zero, (hβ.trans hρ).trans', ← cast_sum, tendsto_sub_mul_logDeriv_entireL, ne_of_apply_ne re, ne_of_gt]` 收口；simp 集里同时出现 `entireL_ne_zero` 与 `(tendsto_sub_mul_logDeriv_entireL _).1.2`（`PolarLandau.lean:64` 的"阶=0 ⇔ 非零"），人工判读为把非零性/阶信息归约后作差——**simp 每步实际消费哪条假设，文本级无法判定**，本节只主张这两条引理在证明体内、且 `hr` 的两支分别由 `hZ` 与 `entireL_ne_zero` 供料。

所以 `hr` 的 truth condition 逐字是：对 `x ∈ (β, 1]`，`∑_ξ (ord_ξ(x) − ord_twist,ξ(x)) ≥ 0`（`r` 的定义见 `PrimeError.lean:69-71`）——一个**关于零点重数的逐点约束**。语法上 `hr` 不出现"零点"二字，语义上它是零点位置约束：它成立的方式是"扭 L 在带内没有零点"。

### 3.4 Landau 把正性变成零自由半平面，结论回代

`IsPolar.landau`（`PolarLandau.lean:88-89`）：

```
lemma IsPolar.landau {r} (h : IsPolar E r) {β : ℝ} (hβ : 0 < β) (hr : ∀ x, β < x → 0 ≤ (r x).re)
    (hw : ∀ᶠ v in atTop, E v ≤ ((β - 1) * v).exp) {ρ} (hρ : β < ρ.re) : r ρ = 0 := by
```

`entireL_ne_zero_of_primeError_le`（`OneSidedCriterion.lean:28-36`）把它用于 `r = 零点阶差`（`isPolar_primeError`，`PrimeError.lean:69`），得到 `r ρ = 0`，再经 `:34-36` 的 `simp` 集（其中 `entireL_ne_zero` 与 `(tendsto_sub_mul_logDeriv_entireL _).1.2` 负责"阶=0 ⇔ 非零"）导出 `entireL χ ρ ≠ 0`，与 `hρ` 下 `ρ` 的零点身份矛盾。于是 `New.grh`（`New/Main.lean:174-190`）对任意 `ρ`（`re ρ > 1/2`）得到 `entireL χ ρ ≠ 0`：`New/Main.lean:181` 调用 `entireL_ne_zero_of_primeError_le`，`β = 8ε+1/2`、`ε = (min(re ρ,1)−1/2)/51`（`New/Main.lean:176`），`New/Main.lean:189-190` 逐 `d` 用 `eventually_primeError_le_rpow P` 供出 `primeError ≤ x^(β−1)`。

### 3.5 蕴含图（实线＝声明级引用，均经脚本 [7]/[8] 见证行核验）

```
New.grh (Main:174)                                    [结论: entireL χ ρ ≠ 0]
 ├─ entireL_ne_zero_of_primeError_le (OSC:28)         [结论: entireL χ ρ ≠ 0]
 │   ├─ IsPolar.landau (PL:88)  ← hr 槽 (OSC:33)      [hr: 0 ≤ Re r(x)]
 │   │        └─ r = 零点阶差 (PE:69-71)  ← hZ 提供“扭 L 带内无零点”
 │   ├─ hZ := exists_entireL_quadTwist_ne_zero (ZFT:193)     [∃d: 带内 entireL(quadTwist) ≠ 0]
 │   │        └─ 反证 (ZFT:197) + zero_density_quadTwist (ZFT:147, 用于 :200)
 │   │                ├─ three_lines_bound_of_LFunction_eq_zero (ZFT:25)  [前件 χ.LFunction s = 0]
 │   │                └─ sum_thetaTailIntegral_le (ZFT:131) + 二次互反 (ZFT:174-179)
 │   ├─ entireL_ne_zero (PL:55)                        [re ≥ 1]
 │   └─ tendsto_sub_mul_logDeriv_entireL (PL:64)       [阶 = 0 ⇔ 非零]
 └─ eventually_primeError_le_rpow (Main:149)           [primeError ≤ x^(β−1)]
     ├─ exists_data (DE:49)                            [无零点陈述]
     ├─ isPolar_primeError (PE:69)                     [r = 零阶差]
     └─ IsPolar.exists_window_sub_mul_le (OSC:73)      [无零点陈述]
```

### 3.6 自指的精确落点

"自我指涉"不是 `New.grh` 调用自己。精确链条是：`hr` 的证明（`OSC:33`）用 `hZ`（`OSC:31`）→ `hZ` 的存在性证明用 `zero_density`（`ZFT:200`）→ `zero_density` 的陈述以"`entireL (quadTwist ξ d) s = 0` 的 `d` 的个数"为被计数对象（`ZFT:148-149`）。因此：**排除 `ρ` 这一点的合法性，来自"带内零点总数的上界"这一关于零点的定量事实**；好扭的"好"逐字就是"带内一个零点都没有"（`ZFT:195`），而它由计数（`ZFT:147`）选出。这就是 D3：决定性前提是零点位置统计，且该统计本身是以零点为对象的计数定理。

## 4. 反方最强论证与回应

### (a) "计数定理也是定理，不是假设"

同意，且本档案从未把它记为假设：§2 的 `kind` 列写的是 `lemma`，§6 的机械表把它计入"定理"。D3 与"假设/定理"之分无关，只与**陈述的论域**有关。`zero_density_quadTwist`（`ZFT:147-149`）的陈述是"带内存在零点的 `d` 的个数 =O x^(1−η/2)"，被计数对象逐字是零点（§3.1）。用 D2（可证性）回答 D1（陈述论域）是维度错位。检验该反驳的强形式：若"是定理"就足以充当独立前提，则任何关于零点的定理都可用来证 GRH 而不失独立性，D1 永远不会被触发——这正说明 (a) 混淆了问题。结论：(a) 不成立，D3 不受影响。

### (b) "反证法允许逐点参数依赖被反驳点"

同意这一步合法：`New/Main.lean:174-190` 是 ∀-引入，对任意 `q, χ, ρ` 令 `ε=(min(re ρ,1)−1/2)/51`（`New/Main.lean:176`），ρ 是任意点，ε 依赖它不构成循环（the criterion note 已核；N1/N2 簿记见 §7）。**D3 不指控参数依赖**。指控的是另一步：把 ρ 排除所需的"带内无零点"（`hZ`，`OSC:31`）是由"零点总数上界"（`zero_density`，`ZFT:200`）证明的。逐点参数化解释"为何塔可逐 `d` 构造、ε 可逐点取"，不解释"为何无零点可由计数得到"。两个维度必须分开：反证法的合法性（`¬C ⇒ ⊥`）与前提的陈述论域（D1）；前者成立不消除后者。补充：`exists_entireL_quadTwist_ne_zero` 的 `y = |ρ.im|` 依赖 ρ，但定理对每个固定 `y` 都成立（`ZFT:193` 的 `y` 是任意实数），所以不是"用 ρ 证 ρ"；真正的自指在"计数 ⇒ 无零点"这一步。

### (c) "零密度自身有独立证明（函数方程＋theta＋互反）"

分三层回应：

1. **事实层**：源码确实给出了一条不依赖 RH/GRH 的证明：`ZFT:152-153` 取 `three_lines_bound_of_LFunction_eq_zero`、`sum_thetaTailIntegral_le` 与 `exists_pos_le_norm_gaussianMellin`（`MellinTheta.lean:105`），`ZFT:174-179` 用二次互反（`quadratic_reciprocity'`，Mathlib 外部）。因此 **D4 不成立**：`zero_density` 不是由 GRH 推出的，链内没有逻辑循环。
2. **判据层**：这里的"独立"只意味着"不依赖 RH/GRH"，不等于 D1/D2 所需的位置无关性。`zero_density` 的陈述（`ZFT:147-149`）以零点为计数对象；其证明的关键输入 `three_lines_bound_of_LFunction_eq_zero`（`ZFT:25-27`）前件逐字是 `χ.LFunction s = 0`（`ZFT:28`）——即该证明正是靠"若 `s` 是零点则 Mellin 值小"来数零点的。theta 尾界（`ZFT:131`）与互反（`ZFT:174-179`）确实位置无关，但它们只提供权重/几何侧，不提供"零点个数"这一结论。
3. **逻辑层**：D3 不要求前提不可证；它只要求决定性前提的陈述是零点位置统计。一个关于零点的命题当然可以有证明（甚至可以有位置无关的证明），但这不改变它作为 GRH 证明前提时与结论同域。若要求"由位置无关前提推出零点位置"，那正是 GRH 证明本身要做的事；把 `zero_density` 当作已给的独立前提，等于把待证的零点信息从后门带入。**结论**：(c) 支持"D4 不成立"的边界，不支持对 D3 的反驳。

## 5. 替代路线检查

**方法与脚本**：脚本 [6] 遍历闭包内 lemma/theorem，取 `pos_concl`（结论含 `0 ≤`/`0 <`/`.re ≤` 符号/`IsPolar`/`Nonneg`）且语法不含零点断言者；再按相关子树（`New/`、`Lib/Analytic/`、`Lib/General/NumberTheory/`）过滤；并单列"结论含实部符号"与"陈述涉及 `analyticOrderNatAt`/`logDeriv`"两类。这不是 grep 抽查，而是对 10380 条声明做的结构化筛选；脚本 [6] 打印全部候选的 `file:line` 与陈述首行。

**结果（脚本 [6]/[6b]/[12]）**：
- 全闭包候选 84 条；相关子树 33 条。其中结论含实部符号 6 条：`MellinTheta.lean:33`、`:99`、`TwoFactorSetup.lean:59`、`:88`、`Moments.lean:40`、`BadShare.lean:92`——全部是迹/积分/Hilbert–Schmidt 型 `re` 不等式（前两条是 Mellin 变换的 `0 < z.re` 定义域），无一是 L 函数零点的排斥。
- 严格化到 `Lib/Analytic/`：仅 3 条（`MellinTheta.lean:33`、`:99`、`:168`），全是 Mellin/theta 的界或可微性；严格化到 `New/Endgame/`：仅 1 条 `lambdaClass_nonneg_and_abs_le`（`PrimeError.lean:41`，von Mangoldt 系数非负，算术正性）。
- 关键机械事实：闭包内"结论含实部符号 **且** 陈述涉及 `analyticOrderNatAt`/`logDeriv`"的声明数 = **0**；相关子树内"实部符号 ∧ 语法零点"的耦合声明 = **1**，即 `three_lines_bound_of_LFunction_eq_zero`（`ZFT:25`），而它的方向是"零点 ⇒ Mellin 小"（上界），不是"非零点/正性"。
- 候选清单中没有任何一条的结论提及 `r` 或 `IsPolar`：脚本 [5] 显示唯一的 `IsPolar` 结论声明是 `isPolar_primeError`（`PE:69`），而它属 Z_syn。

**结论**：闭包内不存在位置无关的、以 `r`（零阶差）实部符号为结论的声明。因此 `hr` 槽（`OSC:33`）无法由某个位置无关引理代填，只能内联证明，而其唯一零点信息来源是 `hZ`（`OSC:31`）。这坐实了 the premise note/976 的"缺失充分条件"（E＋A ⇒ Pos 缺口）：位置无关侧能给出 `primeError` 上界与 landau 的条件式，但给不出符号。

**局限（诚实标注）**：文本级审计；名字解析有假边（`S_direct` 中 `IsHeckeOfType.ne_one`（`HeckeContinuation.lean:49`）、`PolyKillsAt.of_dvd`（`GoodCriterion.lean:45`）由方法名 `ne_one`/`of_dvd` 碰撞产生）。假边只会扩大闭包/候选集，不会缩小，故"找不到"的结论在假边存在时仍成立（保守方向）。6 条 RE 候选与 3 条 `Lib/Analytic` 候选的陈述已人工复核。

## 6. 机械统计表

| 层 | 声明数 | 含零点断言/零点存在（Z_syn） | 位置无关（P_syn） | 说明 |
|---|---|---|---|---|
| 承重脊柱（§2） | 18 | 8 | 10 | 另有 `hr` 槽 1 个（语义 Z_sem，非声明） |
| 直接扩展 `S_direct` | 43 | 0 | 43 | 脊柱的一阶支撑；零点内容集中于脊柱 |
| 闭包上界（V1） | 8925（其中 lemma/theorem 6051） | 10 | 6041 | 闭包≈86.0% 全树，不具判别力，只作上界 |
| 依赖 `zero_density` 的闭包 lemma/theorem | 4（含其自身） | — | — | `ZFT:147`、`ZFT:193`、`OSC:28`、`Main:174` |

- 承重 8 条 Z_syn（`file:line`）：`New/Main.lean:174`、`New/Endgame/PrimeError.lean:69`、`Lib/Analytic/Landau/PolarLandau.lean:55`、`:64`、`Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean:25`、`:147`、`:193`、`New/Endgame/OneSidedCriterion.lean:28`。
- 语义 Z_sem = 9（上述 8 条＋`hr`）；逐条理由见脚本 [3b]。全闭包 Z_syn 的 10 条另含 `Lib/Cyclotomic/Voronoi/StickelbergerInteger.lean:43 LFunction_neg_nat_eq_zero_iff`、`Lib/General/NumberTheory/ZeroSymmetry.lean:27 LFunction_one_sub_eq_zero`（函数方程零对称，不在脊柱上，方向一致）。
- 反向依赖（脚本 [5]）：依赖 `zero_density_quadTwist` 的闭包 lemma/theorem 恰为 4 条，即零密度的唯一入口链是 `Main:174 → OSC:28 → ZFT:193 → ZFT:147`；脚本 [7] 的 12 条见证边全部 PASS，[8] 给出 `New.grh → zero_density` 的最短链 3 边。
- 全树 `sorry`/`sorryAx` = 0、`axiom` 声明 = 0（脚本 [11]，文本级去注释/字符串）；这是 Gate 0 的必要非充分证据（未 build）。
- 规模一致性：V1 闭包 8925 声明/762 文件；V2（base≥6）8803/753，V2⊆V1，V1\V2=122。文件 794、总行 112827、声明 10380。
- 锚点 38/38 PASS（含顶层组合 `Main.lean:4`、`Main.lean:10`）、见证链 12/12 PASS；档案内 73 处 `.lean:行号` 引用去重 39 条、覆盖 18 个文件，行号越界 0（脚本 [13]）；脚本 exit 0。

## 7. 边界

- **只坐实 D3**：决定性前提集合含 8 条零点位置陈述（Z_syn）＋`hr` 槽（语义 Z_sem），且 `hr` 的唯一零点信息来源是 `hZ`→`zero_density`（§3）。因此"紧凑版 GRH 证明的决定性前提是关于零点位置的统计"成立。
- **不主张 D4**：`zero_density`/`hZ` 不是由 GRH 推出的——`ZFT` 内不出现 `New.grh`（本次 `grep -n 'New\.grh' ZeroFreeTwist.lean` 无命中）；`New.grh`（`New/Main.lean:174-190`）的证明体也不引用 `DirichletLZerosOnLine`（`Statements.lean:10`）或 `RiemannZetaZerosOnLine`（`Statements.lean:3`）。下游组合是 `Main.lean:4`（`theorem riemannHypothesis : RiemannHypothesis := New.zeta_zeros_on_line New.grh`）与 `Main.lean:10`（`theorem LFunction_eq_zero_re : DirichletLZerosOnLine := New.zeros_on_line New.grh`）：GRH 在 `New.grh` 处已完成，RH 只是 ζ 桥（N5）的后接，链不回头依赖 RH。所以是"同域前提/解释性循环"，不是"逻辑矛盾"。
- **N1/N2**：按 `the internal synthesis note:122,134`，五项中 N1（`q'=lcm(M,d) ≤ T²` 与三线引理 `q ≤ T²` 的匹配，Synth.md:128）、N2（ε–η 耦合，Synth.md:129）已由源码核为簿记；本档案不复活它们，也不依赖 N3（`changeLevel`/Gamma，待 `#check`）、N4（聚合层）、N5（ζ 桥）的判定。
- **Gate 0/U1**：本档案未运行 `lake build`、未 `#print axioms`，只做文本级 `sorry`/`axiom` 扫描（0/0，脚本 [11]）；U1（`three_lines_bound_of_LFunction_eq_zero` 内部，`ZFT:25-31`）未逐行审计。因此本档案**不主张** Gate 0/U1 通过；同时也没有发现其失败（无反例、无 sorry/axiom）。按 the summary note §6，Gate 0/U1 未失败，故不能写"证明被推翻"。
- **不写**"证明被推翻"、不写"GRH 假"、不写"存在具体逻辑矛盾"；本档案的结论强度是：该证明若通过 Gate 0/U1，则是一个"合法但前提不独立（自我指涉）的逐点排除"，而非独立证明（在“元素＋公理 ⇒ 结论”的意义上）。
- **未覆盖**：`New.zeta_zeros_on_line`（`New/Main.lean:200`）到 `RiemannZetaZerosOnLine` 的 ζ 桥（N5/G-F2）不在本卡；U1 内部；`#check` 级 Mathlib 名字（N3）。这些都在结论侧或位置无关侧，不改变 §2/§3 的判定。

## 复现

```bash
cd .
python3 scripts/indep_selfcheck.py > scripts/indep_selfcheck.out
```

同次运行附两条文本核验（用于 §7 的反向非依赖）：

```bash
cd grh-compact/src
sed -n '174,191p' New/Main.lean | grep -n 'ZerosOnLine\|riemannZeta'   # 无输出
grep -n 'New\.grh' Lib/Analytic/QuadraticTwist/ZeroFreeTwist.lean        # 无输出
```

exit 0。输出结构：[0] pwd；[1] 规模；[2] V1/V2 闭包；[3] 承重表；[3b] 语义判定；[4] `S_direct`；[5] 闭包计数/`zdep`/`IsPolar` 生产者；[6]/[6b] 替代路线审计；[7] 见证边；[8] BFS 链；[9] 锚点；[10] `zero_density` 逐字；[11] sorry/axiom；[12] 摘要；[13] 档案引用一致性（`Indep.md` 内全部 `.lean:行号` 的行号存在性、七节标题与七项点名项的存在性、行数 ≥80）。脚本退出码 0 当且仅当见证链、锚点、档案引用三项全部通过。
