/-
Copyright (c) 2026 Bojin Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bojin Zheng, Jingwen Zheng
-/
import QC.Decision
import QC.PCharacterization

/-!
# QC：统一时间界的 P 类（`QC.PTime`）

## 动机：旧定义 `InP_CBTM` 的时间界只作用在**全零输入族**上

`QC.Decision.InP_CBTM` 是本工程此前使用的框架内 P 类定义：

```
InP_CBTM L := ∃ M F,
  (∀ n, CBTMPoly.IsP_CBTM M (start (List.replicate n false)) n) ∧ DecidesLang M F L
```

它的时间界只对**全零输入** `start (List.replicate n false)` 要求。而由
`Decision.encode_replicate_false` / `Decision.start_replicate_false`，全零输入族编码出的带
是**同一条**带 `CBTMPoly.zeroTape`，初始格局是**同一个**格局 `CBTMPoly.haltCfg`
（与 `n` 无关！）。于是旧定义的时间界实际上只约束了**一个**初始格局上的运行时间；
对一切非全零输入，旧定义只要求 `DecidesLang`（停机 + 接受/拒绝正确），**没有任何
多项式时间约束**。这是刻意保留的弱条件（见 `QC/Decision.lean` 的"未做的部分"与
`inP_CBTM_iff_weakTime`）。

## 本模块：推荐的 P 定义 `InPUniform`

本模块把时间界改为对**所有输入统一**：存在**单个**多项式 `p`，使机器从**每个**输入格局
`start w` 出发都在 `p w.length` 步内停机。

* `UniformTime M p`：`∀ w, TimeBoundedFrom M (start w) (p w.length)`；
* `IsPOn M w`：机器 `M` 在输入 `w` 上是多项式时间且确定性的（以 `w.length` 为输入长度）；
* `InPUniform L`：存在机器、接受谓词与统一多项式 `p`，使 `p` 是多项式、`M` 对每个输入
  `w` 都在 `p w.length` 步内停机、逐字是 P 的（`IsPOn`）、且判定 `L`。

**`InPUniform` 是本框架内推荐的 P 定义**（原因见上文与第 3 级的诚实标注）。

### 与 κ 刻画（`PCharacterization.isP_CBTM_iff`）的关系

`QC.PCharacterization` 的 `PChar.isP_CBTM_iff` 机检了框架内的 P 单一刻画：

```
IsP_CBTM M c₀ n ↔ PolyTimeOnInput M c₀ n ∧ KappaLeFrom M c₀ 0
```

即"多项式时间 ∧ 相对 κ⃗ = 0"。本模块把它逐字地搬到输入格局上：

* `isPOn_iff_polyTimeAndKappaLeFrom_zero`：`IsPOn M w` 当且仅当
  `PolyTimeOnInput M (start w) w.length ∧ KappaLeFrom M (start w) 0`，
  故 `InPUniform` 的逐字内容就是"统一多项式时间 ∧ 相对 κ⃗ = 0"的语言类版本；
* 其中"确定性 / 相对 κ⃗ = 0"那一半在**输入格局上自动成立**
  （`kappaLeFrom_zero_start`，来自 `Decision.deterministicFrom_start`：输入带全零虚部，
  投影约束把它沿整条运行保持）；
* 因此 `InPUniform` 的实质内容只有"统一多项式时间界 + 判定行为"：
  `inPUniform_iff_uniformBounded` 机检了定义中逐字的 `IsPOn` 约束是多余的，
  可以完全替换成"存在统一的 `p` 使机器在所有输入上 `p w.length` 步内停机"。

## 分级内容

**第 1 级（统一时间界）**：`UniformTime`、`IsPOn`、`InPUniform`；
`inPUniform_iff`（定义展开）、`uniformTime_mono`（时间界对逐点更大的界单调）、
`isPOn_iff`、`isPOn_polyTime`、`isPOn_deterministic`、`isPOn_of_uniformTime`。

**第 2 级（与旧定义的关系）**
* `inPUniform_to_inP`：`InPUniform L → Decision.InP_CBTM L`（关键：全零输入
  `List.replicate n false` 的长度是 `n`，用 `List.length_replicate`）；
* `inPUniform_to_inP_CBTMUniform`：`InPUniform L → Decision.InP_CBTMUniform L`；
* 反向需要显式的"统一多项式界"假设（见下文诚实标注 2）：
  `UniformBounded`、`inPUniform_iff_uniformBounded`、
  `inPUniform_iff_inP_CBTMUniform_and_uniformBounded`、
  `inP_CBTMUniform_iff_inPUniform_of_uniformBounded`（在额外假设下两者等价）。

**第 3 级（严格性 / 弱点，诚实标注）**
* `haltsFrom_of_timeBounded`、`haltsFrom_of_uniformTime`、`inPUniform_uniformHalting`：
  统一时间界本身就蕴含**全输入停机**（旧定义必须把停机作为 `DecidesLang` 单独要求）；
* `inP_CBTM_iff_weakTime`：旧定义的时间界只在全零输入族上（定义级机检）；
* `inPUniform_uniformOnAllInputs`：统一时间界对**一切**输入生效（定义级机检）；
* `inP_t_not_inPUniform`：两者差异的**逻辑形式**；
* `weak_time_insufficient`：**条件形式**——若一台判定 `L` 的机器在非全零输入上没有统一
  多项式界，则旧定义 `InP_CBTM L` 成立而这台机器不满足任何统一时间界。具体反例机器
  **未构造**（见"未做的部分"）。

**第 4 级（封闭性，小结果）**：`InPUniform_univ`、`InPUniform_empty`、
`InPUniform_nonempty`、`InPUniform_congr`、`InPUniform_congr_iff`。

## 诚实标注（重要）

1. **未构造具体反例机器**。第 3 级的 `weak_time_insufficient` 是**条件形式**：在显式假设
   `hbad`（该机器对每个多项式都在某个输入上超时）下证明旧定义允许"无统一时间界"的机器。
   构造一台具体机器（在非全零输入上超多项式时间、但在全零输入上多项式时间，同时判定
   某个语言）需要"指数增长快于一切多项式"的算术以及带级运行分析，本文件未做。
2. **`InP_CBTMUniform` 与 `InPUniform` 不是无条件等价的**：`InP_CBTMUniform` 对每个输入字
   给出**可能不同**的多项式（`IsP_CBTM M (start w) (inputLen w)` 内部是对该 `w` 的 `∃ p`），
   要升级为统一作用于一切输入的**单个** `p` 需要额外假设（本文件给成显式条件
   `UniformBounded`）。故只给出条件等价 `inP_CBTMUniform_iff_inPUniform_of_uniformBounded`。
3. **与经典 P 的关系**同 `QC/Decision.lean` 的诚实标注：CBTM 的 `next` 是任意关系，
   没有模拟/编译定理，故本语言类只是框架内的类比，不能直接传递为经典 P 的结论。
4. 本文件不使用 `sorry`/`admit`/自造 axiom/`native_decide`；文件末有 `#print axioms` 审计。

## 未做的部分

1. 上文的具体反例机器。注意即使构造了它，也只能得到**机器层**的分离
   （"旧定义允许没有统一时间界的机器"）；**语言层**的 `InP_CBTM L ∧ ¬ InPUniform L`
   还需要"`L` 不能被任何有统一多项式界的机器判定"这类下界，超出本文件范围。
2. 把 `InP_CBTMUniform` 的"逐字多项式"升级为"统一多项式"的一般化约（需要扩展 CBTM 的
   接口，例如"带计时器的机器"或"通用机器"）。
-/

set_option autoImplicit false

namespace QC
namespace PTime

/-! ## 第 1 级：统一时间界 -/

/-- `UniformTime M p`：机器 `M` 从**每个**输入格局 `start w` 出发的每条 run 长度都
不超过 `p w.length`（`p` 是统一的界，对所有输入生效）。

与旧定义 `Decision.InP_CBTM` 的时间要求的区别：那里的界只对全零输入
`start (List.replicate n false)`（编码出唯一格局 `CBTMPoly.haltCfg`）要求，本定义的界对
**一切**输入字 `w` 生效。 -/
def UniformTime (M : QC.Machine) (p : Nat → Nat) : Prop :=
  ∀ w : Decision.Word, CBTMPoly.TimeBoundedFrom M (Decision.start w) (p w.length)

/-- `IsPOn M w`：机器 `M` 在输入 `w` 上是多项式时间（以 `w.length` 为输入长度）且确定性的。

这是 `CBTMPoly.IsP_CBTM M (start w) w.length` 的定义展开（见 `isPOn_iff`）。 -/
def IsPOn (M : QC.Machine) (w : Decision.Word) : Prop :=
  CBTMPoly.PolyTimeOnInput M (Decision.start w) w.length ∧
    CBTMPoly.DeterministicFrom M (Decision.start w)

/-- `InPUniform L`：**统一定义**的语言类 P。

存在机器 `M`、接受谓词 `F` 与**统一**多项式 `p`，使 `p` 是多项式、`M` 从每个输入格局
`start w` 出发在 `p w.length` 步内停机（`UniformTime`）、`M` 逐字是多项式时间确定性的
（`IsPOn`）、且 `M` 与 `F` 判定 `L`（`DecidesLang`，对一切输入要求停机与正确分类）。 -/
def InPUniform (L : Decision.Word → Prop) : Prop :=
  ∃ (M : QC.Machine) (F : QC.Config → Prop) (p : Nat → Nat),
    CBTMPoly.IsPolynomial p ∧ UniformTime M p ∧
      (∀ w : Decision.Word, IsPOn M w) ∧ Decision.DecidesLang M F L

/-- **`InPUniform` 的定义展开**：与定义逐字相同。 -/
theorem inPUniform_iff (L : Decision.Word → Prop) :
    InPUniform L ↔
      ∃ (M : QC.Machine) (F : QC.Config → Prop) (p : Nat → Nat),
        CBTMPoly.IsPolynomial p ∧ UniformTime M p ∧
          (∀ w : Decision.Word, IsPOn M w) ∧ Decision.DecidesLang M F L :=
  Iff.rfl

/-- **统一时间界对更大的界单调**：`p ≤ q` 逐点成立时，`p` 的统一时间界也是 `q` 的。 -/
theorem uniformTime_mono {M : QC.Machine} {p q : Nat → Nat} (h : UniformTime M p)
    (hpq : ∀ n : Nat, p n ≤ q n) : UniformTime M q :=
  fun w => CBTMPoly.timeBoundedFrom_mono (h w) (hpq w.length)

/-- `IsPOn` 的定义展开：`IsPOn M w` 当且仅当机器 `M` 从 `start w` 出发是多项式时间的。 -/
theorem isPOn_iff {M : QC.Machine} {w : Decision.Word} :
    IsPOn M w ↔ CBTMPoly.PolyTimeOnInput M (Decision.start w) w.length :=
  ⟨fun h => h.1, fun h => ⟨h, Decision.deterministicFrom_start M w⟩⟩

/-- `IsPOn` 蕴含多项式时间界。 -/
theorem isPOn_polyTime {M : QC.Machine} {w : Decision.Word} (h : IsPOn M w) :
    CBTMPoly.PolyTimeOnInput M (Decision.start w) w.length :=
  h.1

/-- `IsPOn` 蕴含确定性。 -/
theorem isPOn_deterministic {M : QC.Machine} {w : Decision.Word} (h : IsPOn M w) :
    CBTMPoly.DeterministicFrom M (Decision.start w) :=
  h.2

/-- 统一多项式时间界给出逐字的 `IsPOn`。 -/
theorem isPOn_of_uniformTime {M : QC.Machine} {p : Nat → Nat}
    (hp : CBTMPoly.IsPolynomial p) (hU : UniformTime M p) (w : Decision.Word) :
    IsPOn M w :=
  ⟨⟨p, hp, hU w⟩, Decision.deterministicFrom_start M w⟩

/-! ## 与 κ 刻画（`PChar.isP_CBTM_iff`）的对接 -/

/-- **输入格局上的相对 κ = 0 自动成立**：任何 CBTM 从任何输入格局 `start w` 出发都满足
相对 κ⃗ = 0（因为输入带全零虚部，投影约束把它沿整条运行保持，见
`Decision.deterministicFrom_start` 与 `PChar.deterministicFrom_iff_kappaLeFrom_zero`）。 -/
theorem kappaLeFrom_zero_start (M : QC.Machine) (w : Decision.Word) :
    KappaRelative.KappaLeFrom M (Decision.start w) 0 :=
  (PChar.deterministicFrom_iff_kappaLeFrom_zero M (Decision.start w)).mp
    (Decision.deterministicFrom_start M w)

/-- **`IsPOn` 的 κ 刻画**（`PChar.isP_CBTM_iff` 的输入格局版本）：`IsPOn M w` 当且仅当
"多项式时间界 ∧ 相对 κ⃗ = 0"。 -/
theorem isPOn_iff_polyTimeAndKappaLeFrom_zero (M : QC.Machine) (w : Decision.Word) :
    IsPOn M w ↔
      CBTMPoly.PolyTimeOnInput M (Decision.start w) w.length ∧
        KappaRelative.KappaLeFrom M (Decision.start w) 0 :=
  PChar.isP_CBTM_iff M (Decision.start w) w.length

/-! ## 第 2 级：与旧定义的关系 -/

/-- `UniformBounded L`：存在一台机器用**单个**多项式 `p` 在所有输入上多项式时间地判定 `L`。

这正是 `InPUniform` 去掉定义中冗余 `IsPOn` 约束后的内容
（见 `inPUniform_iff_uniformBounded`）。 -/
def UniformBounded (L : Decision.Word → Prop) : Prop :=
  ∃ (M : QC.Machine) (F : QC.Config → Prop) (p : Nat → Nat),
    CBTMPoly.IsPolynomial p ∧ UniformTime M p ∧ Decision.DecidesLang M F L

/-- **`InPUniform` 的定义可化简**：定义中逐字的 `IsPOn` 约束是多余的——它由统一多项式
界 `p` 与"确定性在输入格局上自动成立"推出。故 `InPUniform L` 等价于
"存在统一多项式 `p` 与判定 `L` 的机器 `M`，使 `M` 在**每个**输入上 `p w.length` 步内停机"。 -/
theorem inPUniform_iff_uniformBounded (L : Decision.Word → Prop) :
    InPUniform L ↔ UniformBounded L := by
  constructor
  · rintro ⟨M, F, p, hp, hU, _hP, hdec⟩
    exact ⟨M, F, p, hp, hU, hdec⟩
  · rintro ⟨M, F, p, hp, hU, hdec⟩
    exact ⟨M, F, p, hp, hU, fun w => isPOn_of_uniformTime hp hU w, hdec⟩

/-- `InPUniform` 蕴含 `UniformBounded`。 -/
theorem uniformBounded_of_inPUniform {L : Decision.Word → Prop} (h : InPUniform L) :
    UniformBounded L :=
  (inPUniform_iff_uniformBounded L).mp h

/-- `UniformBounded` 蕴含 `InPUniform`。 -/
theorem inPUniform_of_uniformBounded {L : Decision.Word → Prop} (h : UniformBounded L) :
    InPUniform L :=
  (inPUniform_iff_uniformBounded L).mpr h

/-- **统一时间界蕴含旧弱定义**：`InPUniform L → Decision.InP_CBTM L`。

关键一步是全零输入的长度：`(List.replicate n false).length = n`（`List.length_replicate`），
于是统一界 `p` 在全零输入上给出的正是旧定义要求的界。 -/
theorem inPUniform_to_inP {L : Decision.Word → Prop} (h : InPUniform L) :
    Decision.InP_CBTM L := by
  obtain ⟨M, F, p, _hp, _hU, hP, hdec⟩ := h
  refine ⟨M, F, ?_, hdec⟩
  intro n
  have hw : CBTMPoly.PolyTimeOnInput M (Decision.start (List.replicate n false))
        (List.replicate n false).length ∧
      CBTMPoly.DeterministicFrom M (Decision.start (List.replicate n false)) :=
    hP (List.replicate n false)
  rw [List.length_replicate] at hw
  exact hw

/-- **统一时间界蕴含 `InP_CBTMUniform`**：`InPUniform L → Decision.InP_CBTMUniform L`。

`InP_CBTMUniform` 对每个输入字 `w` 只要求 `IsP_CBTM M (start w) (inputLen w)`；统一界 `p`
直接给出更强的结论。这里 `inputLen w` 就是 `w.length`（定义展开）。 -/
theorem inPUniform_to_inP_CBTMUniform {L : Decision.Word → Prop} (h : InPUniform L) :
    Decision.InP_CBTMUniform L := by
  obtain ⟨M, F, p, hp, hU, hP, hdec⟩ := h
  refine ⟨M, F, ?_, hdec⟩
  intro w
  show CBTMPoly.PolyTimeOnInput M (Decision.start w) (Decision.inputLen w) ∧
    CBTMPoly.DeterministicFrom M (Decision.start w)
  simpa [IsPOn, Decision.inputLen] using hP w

/-- `UniformBounded` 蕴含 `InP_CBTMUniform`（经 `InPUniform` 转手）。 -/
theorem inP_CBTMUniform_of_uniformBounded {L : Decision.Word → Prop}
    (h : UniformBounded L) : Decision.InP_CBTMUniform L :=
  inPUniform_to_inP_CBTMUniform (inPUniform_of_uniformBounded h)

/-- **`InP_CBTMUniform` 与 `InPUniform` 的精确分解**：`InPUniform L` 等价于
"`InP_CBTMUniform L` ∧ 存在统一多项式界（`UniformBounded L`）"。

这正是两者之间的**全部**差距：`InP_CBTMUniform` 只给逐字的多项式（每个 `w` 一个），
要升级到统一界需要额外的 `UniformBounded`。 -/
theorem inPUniform_iff_inP_CBTMUniform_and_uniformBounded (L : Decision.Word → Prop) :
    InPUniform L ↔ Decision.InP_CBTMUniform L ∧ UniformBounded L := by
  constructor
  · intro h
    exact ⟨inPUniform_to_inP_CBTMUniform h, uniformBounded_of_inPUniform h⟩
  · rintro ⟨_hweak, hu⟩
    exact inPUniform_of_uniformBounded hu

/-- **条件等价**（显式假设版）：若已有统一多项式界（`UniformBounded L`），则
`InP_CBTMUniform L ↔ InPUniform L`。

没有 `UniformBounded` 假设时反向不成立：`InP_CBTMUniform` 对每个输入字给出的多项式可以
不同，见 `inPUniform_iff_inP_CBTMUniform_and_uniformBounded` 与文件头诚实标注 2。 -/
theorem inP_CBTMUniform_iff_inPUniform_of_uniformBounded {L : Decision.Word → Prop}
    (hu : UniformBounded L) : Decision.InP_CBTMUniform L ↔ InPUniform L :=
  ⟨fun _ => inPUniform_of_uniformBounded hu, inPUniform_to_inP_CBTMUniform⟩

/-! ## 第 3 级：严格性 / 弱点（诚实标注）

### 统一时间界蕴含全输入停机

旧定义 `InP_CBTM` 把"在一切输入上停机"作为 `DecidesLang` 的一部分**单独**要求；
统一时间界 `UniformTime` 则是"一切输入上步数有界"，它本身已经蕴含停机（下面的
`haltsFrom_of_timeBounded` / `haltsFrom_of_uniformTime`）。这说明 `InPUniform` 的时间要求
确实是**统一**的：不只是"每个输入各自停机"，而是"存在一个统一的步数上界、且由它推出停机"。 -/

/-- **时间界沿一步递减**：若从 `c` 出发 `T+1` 步内停机，则从 `c` 的任一后继 `c'` 出发
`T` 步内停机。（`CBTMPoly.timeBoundedFrom_succ` 保持同一个界，这里给出递减版本，
供停机存在性的归纳使用。） -/
theorem timeBoundedFrom_succ_le {M : QC.Machine} {c c' : QC.Config} {T : Nat}
    (h : CBTMPoly.TimeBoundedFrom M c (T + 1)) (hs : M.next c c') :
    CBTMPoly.TimeBoundedFrom M c' T := by
  intro d m hd
  have hrun : CBTMPoly.RunSteps M c (m + 1) d := CBTMPoly.RunSteps.step hs hd
  have hle : m + 1 ≤ T + 1 := h d (m + 1) hrun
  omega

/-- **时间界蕴含停机**：若从 `c` 出发的每条 run 长度都 ≤ `T`，则从 `c` 可达某个停机格局。

对 `T` 归纳：`T = 0` 时由 `timeBoundedFrom_zero_iff_no_next`，`c` 本身没有后继；`T = k+1` 时
要么 `c` 已停机，要么取一个后继 `c'`，由 `timeBoundedFrom_succ_le` 它满足 `k` 的时间界，
再用归纳假设。 -/
theorem haltsFrom_of_timeBounded (M : QC.Machine) :
    ∀ (T : Nat) (c : QC.Config),
      CBTMPoly.TimeBoundedFrom M c T → Decision.HaltsFrom M c := by
  intro T
  induction T with
  | zero =>
      intro c h
      exact ⟨c, Reach.refl c, (CBTMPoly.timeBoundedFrom_zero_iff_no_next M c).mp h⟩
  | succ k ih =>
      intro c h
      by_cases hex : ∃ c' : QC.Config, M.next c c'
      · obtain ⟨c', hc'⟩ := hex
        obtain ⟨d, hr, hh⟩ := ih c' (timeBoundedFrom_succ_le (T := k) h hc')
        exact ⟨d, Reach.trans (Reach.tail (Reach.refl c) hc') hr, hh⟩
      · exact ⟨c, Reach.refl c, fun c' hc' => hex ⟨c', hc'⟩⟩

/-- **统一时间界蕴含全输入停机**：若 `M` 对每个输入 `w` 都有 `p w.length` 的时间界，
则 `M` 从每个输入格局 `start w` 出发都停机。 -/
theorem haltsFrom_of_uniformTime {M : QC.Machine} {p : Nat → Nat}
    (hU : UniformTime M p) (w : Decision.Word) :
    Decision.HaltsFrom M (Decision.start w) :=
  haltsFrom_of_timeBounded M (p w.length) (Decision.start w) (hU w)

/-- **`InPUniform` 蕴含统一停机**：`InPUniform L` 的见证机器不仅判定 `L`，而且由统一
时间界本身就推出它在**一切**输入上停机（不需要把停机作为额外假设）。 -/
theorem inPUniform_uniformHalting {L : Decision.Word → Prop} (h : InPUniform L) :
    ∃ (M : QC.Machine) (F : QC.Config → Prop) (p : Nat → Nat),
      CBTMPoly.IsPolynomial p ∧ UniformTime M p ∧
        (∀ w : Decision.Word, Decision.HaltsFrom M (Decision.start w)) ∧
          Decision.DecidesLang M F L := by
  obtain ⟨M, F, p, hp, hU, _hP, hdec⟩ := h
  exact ⟨M, F, p, hp, hU, fun w => haltsFrom_of_uniformTime hU w, hdec⟩

/-- **旧定义的时间界只在全零输入族上**（定义级机检）：`Decision.InP_CBTM L` 等价于
"存在机器 `M`、接受谓词 `F`，`M` 只在**全零输入族**
`start (List.replicate n false)` 上有（逐长度的）多项式时间界，且 `M` 判定 `L`"。

注意全零输入族在编码后是**同一个**初始格局 `CBTMPoly.haltCfg`
（`Decision.start_replicate_false`），故旧定义的时间要求实际上只约束一个格局；
对一切非全零输入，旧定义只有 `DecidesLang`（停机 + 接受/拒绝）约束。 -/
theorem inP_CBTM_iff_weakTime (L : Decision.Word → Prop) :
    Decision.InP_CBTM L ↔
      ∃ (M : QC.Machine) (F : QC.Config → Prop),
        (∀ n : Nat, CBTMPoly.PolyTimeOnInput M
          (Decision.start (List.replicate n false)) n) ∧
          Decision.DecidesLang M F L :=
  Decision.InP_CBTM_iff_polyTime L

/-- **统一时间界对一切输入生效**（定义级机检）：`InPUniform L` 给出一个机器、一个统一
多项式 `p` 与接受谓词，使机器对**每个**输入字 `w` 都有 `p w.length` 的时间界。 -/
theorem inPUniform_uniformOnAllInputs {L : Decision.Word → Prop} (h : InPUniform L) :
    ∃ (M : QC.Machine) (F : QC.Config → Prop) (p : Nat → Nat),
      CBTMPoly.IsPolynomial p ∧ UniformTime M p ∧
        (∀ w : Decision.Word, CBTMPoly.PolyTimeOnInput M (Decision.start w) w.length) ∧
          Decision.DecidesLang M F L := by
  obtain ⟨M, F, p, hp, hU, hP, hdec⟩ := h
  exact ⟨M, F, p, hp, hU, fun w => (hP w).1, hdec⟩

/-- **`inP_t_not_inPUniform`（逻辑形式）**：`InPUniform` 的定义要求"存在**统一**多项式
时间界的判定机器"；若这样的机器不存在（对一切机器、接受谓词与多项式 `p`，只要 `p` 是
多项式且 `M` 对所有输入有 `p w.length` 的时间界，就不能判定 `L`），则 `L` 不在 `InPUniform`
中。这条把 `InPUniform` 与旧定义 `InP_CBTM`（只要求 `DecidesLang` + 全零族时间界，
见 `inP_CBTM_iff_weakTime`）的差异在定义层面隔开。 -/
theorem inP_t_not_inPUniform {L : Decision.Word → Prop}
    (h : ∀ (M : QC.Machine) (F : QC.Config → Prop) (p : Nat → Nat),
      CBTMPoly.IsPolynomial p → UniformTime M p → ¬ Decision.DecidesLang M F L) :
    ¬ InPUniform L := by
  rintro ⟨M, F, p, hp, hU, _hP, hdec⟩
  exact h M F p hp hU hdec

/-- **弱时间界不足**（条件形式，诚实标注）：旧定义 `InP_CBTM` 的时间界只约束全零输入族，
不约束非零输入。设一台机器 `M`（配接受谓词 `F`）：

* `hdec`：`M` 判定 `L`（`DecidesLang`，即对**一切**输入停机并正确分类）；
* `hweak`：`M` 在全零输入族上是多项式时间的（旧定义对时间界的**唯一**要求）；
* `hbad`：对**每个**多项式 `p`，`M` 都在某个输入 `w` 上超出 `p w.length` 步
  （即 `M` 没有统一多项式界）；

则旧定义 `Decision.InP_CBTM L` 成立，而这台机器 `M` **不满足任何统一时间界**——
旧定义允许的判定机器可以没有统一时间界，这正是需要 `InPUniform` 的原因。

**诚实标注**：本定理是条件形式，具体反例机器未构造（见文件头"未做的部分"）；
另外结论只否定**这台机器**的统一时间界，而不是 `¬ InPUniform L`——语言层的否定还需要
"`L` 不能被任何有统一多项式界的机器判定"，即 `inP_t_not_inPUniform` 的假设。 -/
theorem weak_time_insufficient
    {L : Decision.Word → Prop} {M : QC.Machine} {F : QC.Config → Prop}
    (hdec : Decision.DecidesLang M F L)
    (hweak : ∀ n : Nat, CBTMPoly.PolyTimeOnInput M
      (Decision.start (List.replicate n false)) n)
    (hbad : ∀ p : Nat → Nat, CBTMPoly.IsPolynomial p →
      ∃ w : Decision.Word,
        ¬ CBTMPoly.TimeBoundedFrom M (Decision.start w) (p w.length)) :
    Decision.InP_CBTM L ∧ ¬ ∃ p : Nat → Nat, CBTMPoly.IsPolynomial p ∧ UniformTime M p := by
  refine ⟨⟨M, F, ?_, hdec⟩, ?_⟩
  · intro n
    exact ⟨hweak n, Decision.deterministicFrom_start M (List.replicate n false)⟩
  · rintro ⟨p, hp, hU⟩
    obtain ⟨w, hw⟩ := hbad p hp
    exact hw (hU w)

/-! ## 第 4 级：封闭性（小结果） -/

/-- **恒真语言属于 `InPUniform`**：机器 `haltMachine`（读到实符号立即停机）、接受谓词
`fun _ => True`、常数多项式 `0`。 -/
theorem InPUniform_univ : InPUniform (fun _ : Decision.Word => True) := by
  refine ⟨CBTMPoly.haltMachine, fun _ : QC.Config => True, fun _ : Nat => 0,
    CBTMPoly.isPolynomial_const 0, ?_, ?_, ?_⟩
  · intro w
    exact CBTMPoly.haltMachine_timeBounded_of_read_false (Decision.start_read_im_false w)
  · intro w
    exact ⟨Decision.polyTime_haltMachine_start w w.length,
      Decision.deterministicFrom_start CBTMPoly.haltMachine w⟩
  · constructor
    · intro w _
      exact ⟨Decision.start w, Reach.refl (Decision.start w),
        Decision.haltMachine_halted_of_read_false (Decision.start_read_im_false w), trivial⟩
    · intro w ht
      exact absurd trivial ht

/-- **空语言属于 `InPUniform`**：机器 `haltMachine`、接受谓词 `fun _ => False`、
常数多项式 `0`。 -/
theorem InPUniform_empty : InPUniform (fun _ : Decision.Word => False) := by
  refine ⟨CBTMPoly.haltMachine, fun _ : QC.Config => False, fun _ : Nat => 0,
    CBTMPoly.isPolynomial_const 0, ?_, ?_, ?_⟩
  · intro w
    exact CBTMPoly.haltMachine_timeBounded_of_read_false (Decision.start_read_im_false w)
  · intro w
    exact ⟨Decision.polyTime_haltMachine_start w w.length,
      Decision.deterministicFrom_start CBTMPoly.haltMachine w⟩
  · constructor
    · intro w hf
      exact hf.elim
    · intro w _
      exact ⟨Decision.start w, Reach.refl (Decision.start w),
        Decision.haltMachine_halted_of_read_false (Decision.start_read_im_false w), fun h => h⟩

/-- **非空性**：`InPUniform` 不是空类（恒真语言在其中）。 -/
theorem InPUniform_nonempty : ∃ L : Decision.Word → Prop, InPUniform L :=
  ⟨fun _ : Decision.Word => True, InPUniform_univ⟩

/-- **语言等价替换**：逐点等价的语言属于同一个 `InPUniform` 类（同一台机器、同一个
接受谓词与统一多项式界）。 -/
theorem InPUniform_congr {L L' : Decision.Word → Prop}
    (h : ∀ w : Decision.Word, L w ↔ L' w) (hL : InPUniform L) : InPUniform L' := by
  obtain ⟨M, F, p, hp, hU, hP, hacc, hrej⟩ := hL
  refine ⟨M, F, p, hp, hU, hP, ?_, ?_⟩
  · intro w hw
    exact hacc w ((h w).mpr hw)
  · intro w hw
    exact hrej w (fun hLw => hw ((h w).mp hLw))

/-- 语言等价时 `InPUniform` 等价。 -/
theorem InPUniform_congr_iff {L L' : Decision.Word → Prop}
    (h : ∀ w : Decision.Word, L w ↔ L' w) : InPUniform L ↔ InPUniform L' :=
  ⟨InPUniform_congr h, InPUniform_congr (fun w => (h w).symm)⟩

/-- **补语言封闭性（可判定版）**：同一台机器、同一个统一多项式界，只把接受谓词换成
`F ↦ ¬F`。 -/
theorem InPUniform_compl {L : Decision.Word → Prop} [DecidablePred L] (h : InPUniform L) :
    InPUniform (fun w : Decision.Word => ¬ L w) := by
  obtain ⟨M, F, p, hp, hU, hP, hacc, hrej⟩ := h
  refine ⟨M, fun c => ¬ F c, p, hp, hU, hP, ?_, ?_⟩
  · intro w hw
    exact hrej w hw
  · intro w hw
    have hLw : L w := by
      by_cases hh : L w
      · exact hh
      · exact absurd hh hw
    obtain ⟨c', hr, hh, hF⟩ := hacc w hLw
    exact ⟨c', hr, hh, fun hnF => hnF hF⟩

/-! ## 公理审计 -/

#print axioms inPUniform_iff
#print axioms uniformTime_mono
#print axioms isPOn_iff
#print axioms isPOn_polyTime
#print axioms isPOn_deterministic
#print axioms isPOn_of_uniformTime
#print axioms kappaLeFrom_zero_start
#print axioms isPOn_iff_polyTimeAndKappaLeFrom_zero
#print axioms inPUniform_iff_uniformBounded
#print axioms uniformBounded_of_inPUniform
#print axioms inPUniform_of_uniformBounded
#print axioms inPUniform_to_inP
#print axioms inPUniform_to_inP_CBTMUniform
#print axioms inP_CBTMUniform_of_uniformBounded
#print axioms inPUniform_iff_inP_CBTMUniform_and_uniformBounded
#print axioms inP_CBTMUniform_iff_inPUniform_of_uniformBounded
#print axioms timeBoundedFrom_succ_le
#print axioms haltsFrom_of_timeBounded
#print axioms haltsFrom_of_uniformTime
#print axioms inPUniform_uniformHalting
#print axioms inP_CBTM_iff_weakTime
#print axioms inPUniform_uniformOnAllInputs
#print axioms inP_t_not_inPUniform
#print axioms weak_time_insufficient
#print axioms InPUniform_univ
#print axioms InPUniform_empty
#print axioms InPUniform_nonempty
#print axioms InPUniform_congr
#print axioms InPUniform_congr_iff
#print axioms InPUniform_compl

end PTime
end QC
