# AGENTS.md — Mathematics 仓库治理规范

**适用范围：** 本文件适用于 `ShakeCrane/Mathematics` 仓库的所有 Agent、协作者和自动化流程。
**生效日期：** 2026-12-23（升级锁定论文模板、署名块、文件夹职责与端到端出稿流水线）
**规范目标：** 建设可审计、可复现、具真实学术价值且全闭环 Lean 4 验证的数学研究成果库，让用户可直接从远端下载 PDF 并上传 arXiv。

---

## 0. 总原则与指令优先级

1. **数学真实性高于交付速度、篇数、页数和形式化数量。** 不得为了赶投稿、凑论文或制造进展而降低标准。
2. **最新明确的用户决定优先。** 发生冲突时，依次遵循：用户最新明确指令 → 本文件 → 仓库 `README.md`、`docs/` 和对应论文目录中的说明。
3. **不得假定自己是唯一工作的 Agent。** 开始前必须检查 Git 分支、工作区、worktree 和未提交改动；不得覆盖其他 Agent 的工作。
4. **仓库边界清晰：**
   - 主线原创数学预印本仓库：`/mnt/data1t/Research/Docs/Mathematics`（`origin/main`）。
   - Goldbach.tech 衍生论文分支工作区：`/mnt/data1t/Research/Docs/Mathematics-Goldbach`（跟踪 `origin/goldbach-proof-society`，社区署名 `Goldbach-proof-society`）。
   - 不得把本仓库与 `/mnt/data1t/Research/Runs/Goldbach/` 运行目录混用；不得在 Goldbach 运行目录中建立本仓库的替代副本。
5. **不以“看起来完成”作为验收。** 每个 PASS、定理、形式化状态、文献判断、投稿状态都必须有可追溯证据。

## 1. 仓库身份、位置与工具

- 规范仓库：`https://github.com/ShakeCrane/Mathematics`
- 服务器统一工作目录：`/mnt/data1t/Research/Docs/Mathematics`
- 远端名称：`origin`，主线默认发布分支：`main`
- PDF 编译工具：`/home/shakecrane/.local/bin/tectonic`
- 仓库结构、署名、排版与 arXiv 打包规范与姊妹仓库 `ShakeCrane/Medicine`（`/mnt/data1t/Research/Docs/Medicine`）保持统一。

## 2. Agent 开工前的强制检查

每次开始新任务或接管任务，必须：

1. 阅读本文件和根目录 `README.md`。
2. 阅读 `docs/MANUSCRIPTS.md`、`docs/REPRODUCIBILITY.md`、`lean/README.md`。
3. 阅读目标论文目录的 `README.md`、`build/source/main.tex`、`support/verification.md`、实验脚本和 prior-art 材料（存在时）。
4. 阅读 `lean/lean-toolchain`、`lean/lakefile.lean`、`lean/lake-manifest.json` 及 `lean/formalization.yaml`，了解现有 Lean/Mathlib 环境和形式化覆盖范围。
5. 检查 `git status --short --branch`、当前分支、远端、最近提交、相关分支和 `git worktree list`。
6. 确认目标文件没有其他 Agent 的未提交修改；若存在，先隔离自己的工作，不得覆盖、清理或擅自提交他人的内容。

如果材料缺失，明确记录缺失项；不得根据文件名、摘要或旧对话猜测文件内容。

## 3. 仓库结构与文件夹权限（可写 / 禁写）

### 3.1 必须保持的顶层结构

| 路径 | 职责 | Agent 是否可写 |
| :--- | :--- | :--- |
| `AGENTS.md` | 本治理规范 | 仅用户要求修订治理规则时可改 |
| `README.md` | 项目简介与入口索引 | 新增/更名论文时同步更新 |
| `CITATION.cff` | 仓库引用元数据 | 新增/发版论文时同步更新 |
| `LICENSE` / `LICENSE-APACHE` / `LICENSE-CC-BY-4.0` | 仓库双许可文件（含 `goldbach-proof-society` 例外说明） | 禁改（除非用户明确授权） |
| `docs/` | `MANUSCRIPTS.md`、`PUBLICATIONS.md`、`PUBLICATIONS.bib`、`publications.json`、`PUBLICATION_VERSIONING.md`、`REPRODUCIBILITY.md` | 新增/更新论文时同步维护 |
| `preprints/<Title-Month-DD-YYYY>/` | 权威论文源码、PDF、引用与复现支持材料 | **可写**（按 3.2 严格结构） |
| `lean/` | 共享 Lean 4 工程、全套闭环形式化源码与 `formalization.yaml` | **可写**（按第 8 节接入主工程） |
| `submission/<Title>/` | 无日期后缀的 arXiv 投稿包 | **可写**（按 3.3 严格结构） |
| `tools/` | `verify.py`、`verify_publications.py`、`SHA256SUMS` | 仅更新校验和或按需扩展验证器 |

不得为了个人习惯重排、重命名或迁移既有顶层目录；除非用户明确批准，不得扩张根目录。

### 3.2 单篇论文目录规范（`preprints/<Title-Month-DD-YYYY>/`）

命名格式：`Title-Case-With-Hyphens-Month-DD-YYYY`（例：`Explicit-Symbol-Size-Bounds-for-Kleene-Style-Frege-Proofs-in-Lean-4-December-21-2026`）。内部固定包含：

- `README.md`：标题、作者、版本、状态、主结果、文件索引、Lean 入口和验证边界；
- `build/source/main.tex`：**唯一权威 LaTeX 源码**；
- `article.pdf`：由当前 `main.tex` 经 `tectonic` 重新编译并完成页面检查的 PDF；
- `citation.bib`：该论文对应版本的 BibTeX 条目；
- `support/`：
  - `experiment.py` 与 `experiment.log`（实际运行生成）；
  - `lean.log`（真实 `lake build` / `#print axioms` 输出）；
  - `verification.md`（核验步骤、prior-art 对比、覆盖范围与已知限制）。

### 3.3 投稿包目录规范（`submission/<Title>/`）

命名格式：与论文标题一致，**不带日期后缀**（例：`submission/Explicit-Symbol-Size-Bounds-for-Kleene-Style-Frege-Proofs-in-Lean-4/`）。固定包含 4 个文件：

- `article.pdf`（与 `preprints/<...>/article.pdf` 字节一致）；
- `source.tar.gz`（干净可编译的 arXiv LaTeX 源码包，不含临时缓存与系统路径）；
- `submission-guide.md`（建议分类、摘要、AI 贡献披露、许可说明、上传检查项）；
- `SHA256SUMS`（对本投稿包内文件的 SHA-256 校验清单）。

### 3.4 公开仓库卫生红线（严禁提交）

以下内容属于过程性材料，**不得提交到公开仓库**：

- 给 Gemini、ChatGPT 或其他 Agent 的提示词（`prompt.md`、`gemini-review.md` 等）；
- 内部任务分配、聊天记录、临时计划、催办信息；
- 未经整理的思维草稿、一次性调试输出、无复现价值的日志；
- 个人机器路径、临时目录、账号信息、访问令牌和私密任务编号；
- 与论文无关的文件、重复 PDF、重复源码和构建缓存。

## 4. 多 Agent 协作与 Git 安全

1. **先检查，再修改。** 不得在不了解当前状态时直接执行 `git switch`、`git checkout`、`git reset` 或清理命令。
2. 发现其他 Agent 的未提交文件、暂存内容或活跃分支时，必须保留原状。不得使用 `git stash`、`git clean`、`git reset --hard` 等方式处理不属于自己的工作。
3. 并行任务优先使用独立分支和独立 Git worktree。共享工作区有未提交改动时，不得在同一工作区切换分支或覆盖文件。
4. 只暂存本任务明确修改的路径；提交前检查 `git diff --cached`，不得使用未经审查的 `git add -A`。
5. 不得重写共享历史，不得 force push，不得擅自删除他人分支、标签或提交。
6. 采用 **Conventional Commits**（`type(scope): summary`），如 `feat(frege): ...`、`fix(paper): ...`、`chore(mathematics): ...`、`docs(governance): ...`。
7. 一个提交只表达一个清晰、可审查的变更主题；不得把未验证的内容写成 `verified`、`complete` 或 `accepted`。
8. 推送前确认远端目标分支没有新增提交，只允许 fast-forward；推送后核对远端分支 SHA 与本地提交 SHA。
9. 正式版本标签只用于明确的成果版本/发布节点。

## 5. 研究选题与论文准入标准

1. 论文必须源于**真正有独立价值的数学结果**，不得将已有论文换符号、换参数或缩窄假设后包装成新成果。
2. 不要求每份研究材料都成为论文；无法形成完整、独立可读结果时应保留为研究笔记。
3. 从多个 Agent/任务汇总材料时，必须重新建立完整的数学逻辑链：定义、假设、引理依赖、主定理、证明与结论边界。
4. 每篇候选论文必须明确：研究问题与精确假设、与最接近先行工作的实质差异、新增定理/方法、证明依赖链、未解决缺口与可复现验证方式。
5. 禁止“必然有影响力”“首次解决”等缺乏充分证据的宣传性表述。

## 6. 文献、原创性与引用规范

1. 进行实质性 prior-art 检索，尽可能覆盖公开论文库、期刊页面、Crossref、zbMATH Open、Google Scholar、Semantic Scholar、arXiv 等来源。
2. 对关键先行文献建立可审查比较：研究对象、定理内容、方法、重合部分、本文新增贡献。
3. 每条参考文献必须核实作者、题名、年份、期刊/卷期/页码或预印本编号、DOI/URL；不得虚构引用或把二手转述当作原文结论。
4. 区分“检索中未发现”与“证明不存在先行工作”；无法覆盖付费库时披露检索边界。

## 7. 数学正确性与研究诚信

1. 对每个主定理逐项审查定义、量词、假设、边界情形、常数、符号、求和范围、唯一性、极限交换和误差项。
2. 数值实验只能支持有限观察或精确枚举，不能替代一般性证明或渐近误差阶。
3. 明确区分：猜想、数值证据、有限精确计算、纸面证明、Lean 形式化验证、文献原创性审查、预印本平台筛查、正式同行评审与期刊接收。
4. 不得声称解决了二元 Goldbach 猜想（除非给出并证明对应完整定理）；发现错误时先修复数学内容，不得用改写措辞掩盖缺口。

## 8. Lean 4 形式化：每篇正式论文的强制闭环要求

**Lean 4 全套可跑通、可闭环验证的证明是本仓库的硬性门槛，不是装饰或可选项。**

### 8.1 覆盖目标

每篇正式论文都必须在共享 `lean/` 工程下配有与论文一一对应的 Lean 4 模块，目标覆盖：

1. 论文中的关键定义；
2. 主定理所需的核心代数/组合/分析引理；
3. 关键计数恒等式与误差估计；
4. 主定理的完整依赖链；
5. 与论文主定理实质等价的 Lean 定理声明及其完整证明。

**最终投稿版本必须是主定理全链条闭环形式化（`TOP_LINE_COMPLETE`）。** 不能只形式化辅助引理就宣称论文已完成形式化。

### 8.2 真实性与禁止事项

- 禁止 `sorry`、`admit`、`sorryAx`。
- 禁止自定义 `axiom`、未证明假设或占位常量替代核心证明。
- 禁止用 `opaque`、未展开定义或隐藏依赖绕过主定理证明。
- 禁止为了 Lean 通过而弱化论文定理、删去关键误差项或缩小原问题范围。
- 仅允许使用 Mathlib 已证明定理及 Lean 标准公理 `{propext, Classical.choice, Quot.sound}`；必须在 `support/lean.log` 中记录核心声明的 `#print axioms` 结果。

### 8.3 工程要求

1. 复用仓库现有 `lean/lean-toolchain`、Mathlib 与 Lake 依赖；未经明确理由不得执行 `lake update` 或升级锁定依赖。
2. 新增模块必须纳入 `lean/` 主工程构建（`lake build` 零错误），不得只放一个未被主工程引用的孤立文件。
3. 同步更新 `lean/formalization.yaml` 与 `lean/README.md`，双向索引论文目录与 Lean 文件、覆盖范围与未形式化缺口。
4. 运行 `python tools/verify.py --lean`，并将真实构建与公理检查日志写入 `support/lean.log`。

### 8.4 状态标注

- `NOT_STARTED` / `IN_PROGRESS` / `AUXILIARY_ONLY` / `TOP_LINE_PARTIAL` / `TOP_LINE_COMPLETE`

只有真实满足条件时才能升级状态；`top_line_formalized` 仅在全部主定理完成闭环形式化且通过构建核验后才可设为 `true`。

## 9. 实验与完整性校验

1. 实验脚本尽量使用标准库；精确整除、同余、区间与证书优先使用整数/有理数运算。
2. `support/experiment.log` 必须由 `support/experiment.py` 实际运行生成，记录参数、命令、环境与输出。
3. 每次变更后重算并验证 `tools/SHA256SUMS`，并按需执行：
   - `python tools/verify.py`
   - `python tools/verify.py --git`
   - `python tools/verify.py --experiments`
   - `python tools/verify.py --lean`
   - `python tools/verify_publications.py`（涉及 `docs/publications.json` 时）
4. `git diff --check` 必须通过。

## 10. 论文格式、作者署名与排版规范（硬性锁定）

所有新论文必须严格沿用本仓库最新 `amsart` 模板（与 `Medicine` 仓库完全统一）：

```latex
\documentclass[11pt,a4paper]{amsart}
\usepackage[margin=28mm,footskip=14mm]{geometry}
\usepackage{amsmath,amssymb,amsthm,mathtools,booktabs}
\usepackage{xcolor,tikz}
\definecolor{ink}{HTML}{184866}
\definecolor{ochre}{HTML}{A54A20}
\usepackage[colorlinks=true,linkcolor=ink,citecolor=ink,urlcolor=ink]{hyperref}
\hypersetup{pdftitle={<Paper Title>},pdfauthor={Shaoxun Fang and AI Assistant}}
\pagestyle{plain}
\raggedbottom
\setlength{\emergencystretch}{1.5em}
\begin{document}
\begin{center}
{\fontsize{20}{24}\selectfont <Paper Title>\par}
\vspace{12pt}
{\fontsize{15}{18}\selectfont Shaoxun Fang and AI Assistant\par}
\vspace{3pt}
{\fontsize{13}{16}\selectfont Westlake University\par}
\vspace{2pt}
{\fontsize{11}{14}\selectfont \href{mailto:fangshaoxun@westlake.edu.cn}{\color{black}fangshaoxun@westlake.edu.cn}\par}
\vspace{9pt}
{\small <DD Month YYYY>\par}
\end{center}
```

硬性规则：

1. **主线仓库（`origin/main`）作者行固定为**：`Shaoxun Fang and AI Assistant`（小写 `and`），第二行 `Westlake University`，第三行 `fangshaoxun@westlake.edu.cn`。未经用户明确指示，**不得擅自替换、增删或重排作者、单位或邮箱**。
2. `hypersetup` 中 `pdfauthor` 与正文作者行一致，`pdftitle` 与正文标题一致。
3. 社区分支 `goldbach-proof-society`（`Mathematics-Goldbach`）沿用其分支自身的社区署名与 `NOTICE`，不得与 `origin/main` 混写。
4. PDF 统一通过 `/home/shakecrane/.local/bin/tectonic` 重新编译，编译后必须检查页数、引用、交叉引用、公式编号、字体与页面视觉溢出。
5. 若目标平台/期刊对 AI 署名有特殊政策，先向用户说明并制作 venue-specific 副本，不得擅自修改仓库主稿署名。

## 11. 许可证、保密与外部投稿边界

1. `main` 分支已启用双许可文件（`LICENSE`、`LICENSE-APACHE`、`LICENSE-CC-BY-4.0`），对社区衍生分支 `goldbach-proof-society` 另有明确例外说明；未经用户明确批准，不得擅自更改或替换许可条款。
2. 严禁提交密钥、令牌、个人账号、私有路径、第三方机密或未经公开授权的受限任务材料；涉及 Goldbach.tech 等外部任务时，先核实公开权限与合规性。
3. Agent **不得**擅自代表用户在 arXiv 或其他外部平台点击最终提交、确认版权/许可、撤回或替换公开预印本；这些操作必须由用户亲自确认或执行。

## 12. 端到端自动化出稿流水线

当用户指示“根据某批进展写论文并推送”时，写论文 Agent 必须按以下闭环执行，让用户只需到远端下载 PDF 并上传 arXiv：

1. **检查与核对**：读取本文件、`README.md`、`docs/`、`lean/formalization.yaml` 及源研究材料；检查 `git status` 与 worktree。
2. **Lean 4 闭环验证**：在 `lean/` 下补齐并纳入主工程构建，执行 `lake build` 与 `python tools/verify.py --lean`，保存真实日志到 `support/lean.log`（零 `sorry`、仅标准三公理）。
3. **实验与撰稿**：生成 `support/experiment.py` 与真实 `support/experiment.log`、`support/verification.md`；按第 10 节锁定模板编写 `preprints/<Title-Month-DD-YYYY>/build/source/main.tex`、`citation.bib` 与 `README.md`。
4. **编译 PDF 与质检**：用 `/home/shakecrane/.local/bin/tectonic` 编译生成 `article.pdf`，核查公式、引用、图表与版面无溢出。
5. **打包投稿件**：创建/更新 `submission/<Title>/`，放入 `article.pdf`、`source.tar.gz`、`submission-guide.md` 与 `SHA256SUMS`。
6. **同步索引与校验**：更新 `docs/MANUSCRIPTS.md`、`README.md`、`CITATION.cff`、`lean/formalization.yaml`、`tools/SHA256SUMS`（更名时必须同步更新全部路径与校验和），并运行 `tools/verify.py` 相关检查。
7. **提交与推送**：执行 `git diff --check`、精确暂存、Conventional Commit 提交并 fast-forward 推送至 `origin/main`；向用户汇报远端 commit SHA、`article.pdf` 与 `submission/<Title>/` 路径、Lean 验证范围与剩余缺口。

**最终原则：每篇论文形成 Paper + Lean 4 Closed-Loop Proof + Reproducible Experiments + Prior-Art Evidence + arXiv Submission Bundle 的完整成果链。宁可明确保留缺口，也不虚报完成；宁可少发一篇，也不发布缺乏学术地基的论文。**
