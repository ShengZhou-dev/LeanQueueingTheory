# LeanQueueingTheory

[English](#english) · [中文](#中文)

## English

Queueing theory in Lean 4 and Mathlib, from Lindley’s recursion and Little’s law to queueing networks and stationary tail probabilities.

The library accompanies *Foundations of Communication Network Theory* (《通信网理论基础》) by Zhisheng Niu and Sheng Zhou. Look up a textbook theorem number to find its Lean declaration, the assumptions used in the proof, and any corrections to the printed statement. Version **0.1.0** uses Lean **v4.33.1** and Mathlib **v4.33.1**. The code and project-authored documentation are licensed under Apache-2.0. [Release notes](https://github.com/ShengZhou-dev/LeanQueueingTheory/releases/tag/v0.1.0) · [License](LICENSE)

### Build and run the examples

Install Git, Python 3, and Elan, the Lean toolchain manager. The first build needs internet access to download the pinned toolchain, dependencies, and Mathlib cache. [Elan installation](https://github.com/leanprover/elan)

```sh
git clone https://github.com/ShengZhou-dev/LeanQueueingTheory.git
cd LeanQueueingTheory
lake exe cache get
lake build
lake env lean LeanQueueingTheory/Examples/Basic.lean
```

The last command checks several examples. One is a stationary M/M/1 queue with arrival rate 4 and service rate 5. Lean verifies that the system is empty with probability $1/5$ and that the mean number of customers in the system is $4$. Open the example in a Lean editor to follow each theorem to its proof. [Worked examples](LeanQueueingTheory/Examples/Basic.lean)

To try a proof of your own, save the following as `Example.lean` in the repository root and run `lake env lean Example.lean`. Lindley’s recursion gives a simple result here. If the system starts empty and each service finishes within the gap before the next arrival, every customer has zero waiting time.

```lean
import LeanQueueingTheory.Queue.Lindley

open LeanQueueingTheory.Lindley

example (service gap : ℕ → ℝ) (h : ∀ n, service n ≤ gap n) (n : ℕ) :
    waiting 0 service gap n = 0 :=
  waiting_eq_zero_of_service_le_gap h n
```

### Use the library in another Lean project

Set your project’s `lean-toolchain` to `leanprover/lean4:v4.33.1` and add the following dependency to its `lakefile.toml`.

```toml
[[require]]
name = "LeanQueueingTheory"
git = "https://github.com/ShengZhou-dev/LeanQueueingTheory.git"
rev = "v0.1.0"
```

To use a local checkout in a sibling directory, replace the `git` and `rev` lines with `path = "../LeanQueueingTheory"`. Adjust the path to match your directory layout. For a Git dependency, `rev` also accepts a full commit hash.

Run `lake update LeanQueueingTheory` and then `lake build` from your project root. Commit the resulting `lake-manifest.json` to pin the resolved dependencies. Use `import LeanQueueingTheory` for the full library or import a single module as in the Lindley example above.

### Find a result by textbook entry or topic

| Topic | Where to look |
| --- | --- |
| Chapters, theorem numbers, printed pages, and corrections to textbook statements | [Textbook index](docs/textbook-coverage.json) · [Numbered index and report in Chinese](docs/textbook-integration.pdf) |
| Long-run Little’s law on sample paths and the expectation identity for stationary marked arrivals | [Sample paths](LeanQueueingTheory/ContinuousTime/LittleBoundary.lean) · [Stationary arrivals](LeanQueueingTheory/ContinuousTime/StationaryLittle.lean) |
| Poisson arrivals see time averages (PASTA) and Poisson departures from a stationary M/M/s queue (Burke’s theorem) | [Conditional-window PASTA](LeanQueueingTheory/ContinuousTime/PASTA.lean) · [Burke’s theorem](LeanQueueingTheory/ContinuousTime/Burke.lean) |
| Jackson and BCMP networks, matrix-analytic methods, priorities, vacations, and network calculus | [Modules and scope of results](docs/library-guide.md) |
| GI/GI/1 tail exponents for stationary waiting time and for the number of customers present at a calendar time | [Waiting time](LeanQueueingTheory/Queue/GIGITail.lean) · [Number in system](LeanQueueingTheory/Queue/CalendarPopulation.lean) |
| Traffic source models and classroom examples | [Chapter 2 modules](LeanQueueingTheory/Textbook/Chapter02.lean) · [Checked examples](LeanQueueingTheory/Examples/Chapter02.lean) |

The index covers 152 entries across eight chapters. Of these, 149 are proved under the listed hypotheses. For the other three, the index records counterexamples to the printed statements and the corresponding revised results. Of the 62 numbered theorems, 61 are proved within their stated scope. For Theorem 8.12, the library supplies a single-packet counterexample and proves a delay bound under a stronger service assumption. All files needed to build and verify the library are in the repository or its pinned dependencies. [Bibliography](docs/references.json)

### Verify all proofs

From the repository root, run the same proof checks as GitHub Actions.

```sh
python3 scripts/check.py
```

The script builds every project Lean source file and example with warnings treated as errors, checks for proof placeholders, audits axiom dependencies, and resolves each theorem link in the textbook index. On success it exits with status 0 and prints the audit totals. The permitted foundational axioms are `propext`, `Classical.choice`, and `Quot.sound`. For 0.1.0, the audit covered 547 source files, 9,251 declarations (including generated declarations), and 1,275 textbook theorem links. [Validation record](docs/textbook-validation.json) · [CI workflow](.github/workflows/lean.yml)

Maintainers can run `python3 scripts/check_public_files.py` in a Git checkout to review tracked and untracked, non-ignored files. The public distribution includes four project-authored PDF reports. Book files, extracts, and private author notes are kept locally. [Contributing guide](CONTRIBUTING.md)

## 中文

本库用 Lean 4 和 Mathlib 形式化排队论，涵盖 Lindley 递推、Little 定律、排队网络及平稳尾概率。

本库配合牛志升、周盛《通信网理论基础》使用。可从教材定理号查到 Lean 声明、证明所用假设及修订说明。当前版本为 **0.1.0**，Lean 和 Mathlib 均固定为 **v4.33.1**。代码和项目自编文档采用 Apache-2.0 许可证。[发布说明](https://github.com/ShengZhou-dev/LeanQueueingTheory/releases/tag/v0.1.0) · [许可证](LICENSE)

### 在本仓库运行

安装 Git、Python 3 和 Lean 工具链管理器 Elan，然后克隆仓库并运行示例。首次运行需要联网获取固定版本的工具链、依赖和 Mathlib 缓存。[Elan 安装说明](https://github.com/leanprover/elan)

```sh
git clone https://github.com/ShengZhou-dev/LeanQueueingTheory.git
cd LeanQueueingTheory
lake exe cache get
lake build
lake env lean LeanQueueingTheory/Examples/Basic.lean
```

最后一条命令检查一组完整例子，其中包括到达率为 4、服务率为 5 的平稳 M/M/1 队列。Lean 验证其空系统概率为 $1/5$，平均系统人数为 $4$。编辑器中可打开 [Basic.lean](LeanQueueingTheory/Examples/Basic.lean)，跳转到所调用的定理。

要写自己的证明，可将下面的代码保存为仓库根目录下的 `Example.lean`，执行 `lake env lean Example.lean`。这个例子只导入 Lindley 模块。如果系统起初为空，且每位顾客的服务时长不超过下一到达间隔，则每位顾客的等待时间均为零。

```lean
import LeanQueueingTheory.Queue.Lindley

open LeanQueueingTheory.Lindley

example (service gap : ℕ → ℝ) (h : ∀ n, service n ≤ gap n) (n : ℕ) :
    waiting 0 service gap n = 0 :=
  waiting_eq_zero_of_service_le_gap h n
```

### 从另一个 Lean 项目引用

将使用方项目的 `lean-toolchain` 对齐到 `leanprover/lean4:v4.33.1`，在使用方的 `lakefile.toml` 添加以下依赖。

```toml
[[require]]
name = "LeanQueueingTheory"
git = "https://github.com/ShengZhou-dev/LeanQueueingTheory.git"
rev = "v0.1.0"
```

如果两个项目位于同一父目录，可将 `git` 和 `rev` 两行替换为 `path = "../LeanQueueingTheory"`，从本地引用。其他目录布局按实际情况修改路径。从 Git 引用时，`rev` 也可以填写完整提交哈希。

在使用方根目录运行 `lake update LeanQueueingTheory`，再运行 `lake build`。提交使用方生成的 `lake-manifest.json` 即可锁定依赖。在 Lean 文件中写 `import LeanQueueingTheory` 可导入全库，也可以采用上面的单模块导入。

### 按教材或主题查找

| 要找的结果 | 入口 |
| --- | --- |
| 按章节、定理号、印刷页码定位；查看原命题及修订假设 | [教材覆盖清单](docs/textbook-coverage.json) · [带编号索引的中文报告](docs/textbook-integration.pdf) |
| 样本路径的长期 Little 定律；平稳标记到达的期望恒等式 | [样本路径](LeanQueueingTheory/ContinuousTime/LittleBoundary.lean) · [平稳版本](LeanQueueingTheory/ContinuousTime/StationaryLittle.lean) |
| 泊松到达看到时间平均（PASTA），以及平稳 M/M/s 队列的泊松退去过程（Burke 定理） | [条件窗 PASTA](LeanQueueingTheory/ContinuousTime/PASTA.lean) · [Burke](LeanQueueingTheory/ContinuousTime/Burke.lean) |
| Jackson、BCMP、矩阵解析、优先权、休假及网络演算 | [模块与证明范围](docs/library-guide.md) |
| GI/GI/1 平稳等待时间、日历时刻在场人数的尾指数 | [等待时间](LeanQueueingTheory/Queue/GIGITail.lean) · [在场人数](LeanQueueingTheory/Queue/CalendarPopulation.lean) |
| 业务源建模与课堂练习示例 | [第 2 章入口](LeanQueueingTheory/Textbook/Chapter02.lean) · [已验证例子](LeanQueueingTheory/Examples/Chapter02.lean) |

索引覆盖 8 章、152 个条目。149 项在所列假设下已有完整证明，3 项给出原文反例及相应的修订结果。62 条编号定理中，61 条已证，定理 8.12 有单包延时反例及加强服务条件下的延时界。教材、英文参考书与扫描页由读者自行取得；构建和验证只读取仓库中的代码与索引。[参考书目](docs/references.json)

### 验证全部证明

在仓库根目录运行与 GitHub Actions 相同的证明检查。

```sh
python3 scripts/check.py
```

脚本会构建全部 Lean 源文件和示例，将警告视为错误，检查证明占位符与额外公理，再核对教材索引中的每条链接是否指向实际导入的 Lean 定理。核验成功时退出码为 0，末尾会显示公理审计、教材链接数和源文件数。项目命名空间允许的基础公理为 `propext`、`Classical.choice` 和 `Quot.sound`。0.1.0 的本地核验覆盖 547 个源文件、9,251 个声明（含自动生成声明）及 1,275 个教材定理链接。[核验记录](docs/textbook-validation.json) · [CI 工作流](.github/workflows/lean.yml)

维护者可在 Git 工作区执行 `python3 scripts/check_public_files.py`，检查已跟踪及准备加入的文件。公开 PDF 限于项目自行编写的四份报告，书籍原件、提取稿与作者私用文档均留在本地。[贡献指南](CONTRIBUTING.md)
