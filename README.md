# LeanQueueingTheory

Queueing theory in Lean 4 and Mathlib, from Lindley’s recursion and Little’s law to queueing networks and stationary tail probabilities.

本库配合牛志升、周盛《通信网理论基础》使用。可从教材定理号查到 Lean 声明、证明所用假设及修订说明。当前版本为 **0.1.0**，Lean 和 Mathlib 均固定为 **v4.33.1**。代码和项目自编文档采用 [Apache-2.0](LICENSE)。

## 在本仓库运行

安装 Git、Python 3 和 [Elan](https://github.com/leanprover/elan)，从 GitHub 的 **Code** 菜单复制仓库地址并克隆。在含有 `lean-toolchain` 的仓库根目录执行以下命令。首次运行需要联网获取固定版本的工具链、依赖和 Mathlib 缓存。

```sh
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

## 从另一个 Lean 项目引用

将使用方项目的 `lean-toolchain` 对齐到 `leanprover/lean4:v4.33.1`。如果两个项目位于同一父目录，且本库的目录名是 `LeanQueueingTheory`，在使用方的 `lakefile.toml` 添加以下依赖。其他布局按实际情况修改 `path`。

```toml
[[require]]
name = "LeanQueueingTheory"
path = "../LeanQueueingTheory"
```

从 GitHub 引用时，将上面的 `path` 行替换为下面两行，把占位符换成仓库的 HTTPS 克隆地址和希望使用的完整提交哈希。可在本库运行 `git rev-parse HEAD` 获取当前提交。

```toml
git = "<HTTPS clone URL>"
rev = "<full commit hash>"
```

在使用方根目录运行 `lake update LeanQueueingTheory`，再运行 `lake build`。提交使用方生成的 `lake-manifest.json` 即可锁定依赖。在 Lean 文件中写 `import LeanQueueingTheory` 可导入全库，也可以采用上面的单模块导入。

## 按教材或主题查找

| 要找的结果 | 入口 |
| --- | --- |
| 按章节、定理号、印刷页码定位；查看原命题及修订假设 | [教材覆盖清单](docs/textbook-coverage.json) · [带编号索引的中文报告](docs/textbook-integration.pdf) |
| 样本路径的长期 Little 定律；平稳标记到达的期望恒等式 | [样本路径](LeanQueueingTheory/ContinuousTime/LittleBoundary.lean) · [平稳版本](LeanQueueingTheory/ContinuousTime/StationaryLittle.lean) |
| 泊松到达看到时间平均（PASTA）；平稳退去过程（Burke） | [条件窗 PASTA](LeanQueueingTheory/ContinuousTime/PASTA.lean) · [Burke](LeanQueueingTheory/ContinuousTime/Burke.lean) |
| Jackson、BCMP、矩阵解析、优先权、休假及网络演算 | [模块与证明范围](docs/library-guide.md) |
| GI/GI/1 平稳等待时间、日历时刻在场人数的尾指数 | [等待时间](LeanQueueingTheory/Queue/GIGITail.lean) · [在场人数](LeanQueueingTheory/Queue/CalendarPopulation.lean) |
| 业务源建模与课堂练习示例 | [第 2 章入口](LeanQueueingTheory/Textbook/Chapter02.lean) · [已验证例子](LeanQueueingTheory/Examples/Chapter02.lean) |

索引覆盖 8 章、152 个条目。149 项在所列假设下已有完整证明，3 项给出原文反例及相应的修订结果。62 条编号定理中，61 条已证，定理 8.12 有单包延时反例及加强服务条件下的延时界。教材、英文参考书与扫描页由读者自行取得；构建和验证只读取仓库中的代码与索引。[参考书目](docs/references.json)

## 验证全部证明

在仓库根目录运行与 GitHub Actions 相同的证明检查。

```sh
python3 scripts/check.py
```

脚本会构建全部 Lean 源文件和示例，将警告视为错误，检查证明占位符与额外公理，再核对教材索引中的每条链接是否指向实际导入的 Lean 定理。核验成功时退出码为 0，末尾会显示公理审计、教材链接数和源文件数。项目命名空间允许的基础公理为 `propext`、`Classical.choice` 和 `Quot.sound`。0.1.0 的本地核验覆盖 547 个源文件、9,251 个声明（含自动生成声明）及 1,275 个教材定理链接。[核验记录](docs/textbook-validation.json) · [CI 工作流](.github/workflows/lean.yml)

维护者可在 Git 工作区执行 `python3 scripts/check_public_files.py`，检查已跟踪及准备加入的文件。公开 PDF 限于项目自行编写的四份报告，书籍原件、提取稿与作者私用文档均留在本地。[贡献指南](CONTRIBUTING.md)
