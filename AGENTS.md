# AGENTS.md — Mathematics-Goldbach 仓库治理规范

**适用范围：** 本文件适用于 `Mathematics-Goldbach` 仓库的所有 Agent、协作者和自动化流程。
**生效日期：** 2026-12-09（最近修订：2026-12-23）
**规范目标：** 从 `CGandGameEngineLearner/goldbach-proofs` 开源数学猜想协作平台中严格“淘金”，筛选、去重、核验并整理具备独立学术价值、未与 `ShakeCrane/Mathematics` 或外部已公开论文/预印本重合的原创数学成果，形成 **Paper + Lean 4 (`TOP_LINE_COMPLETE`) + Reproducible Experiments + Prior-Art Evidence + Verification Record** 的可审计预印本仓库。

---

## 0. 总原则与指令优先级

1. **数学真实性与原创性高于篇数与速度。** 宁缺毋滥；不得把经典已知定理、教学引理、纯参数化切片或外部已公开预印本包装为新论文。
2. **严格双重去重红线：**
   - 不得收录已在相邻仓库 `/mnt/data1t/Research/Docs/Mathematics`（`ShakeCrane/Mathematics`）成文的成果族（包括 Goldbach 奇异级数窗方差、倍增轨道傅里叶极值、Mersenne 圈截止、四项三次碰撞局部化、平方数临界尺度加性能量、正元组多项式矩刚性）。
   - 不得收录已有外部论文、arXiv/alphaXiv 预印本或独立公开仓库覆盖的结果（例如 `Visio-Vanitas/buchstab-switching`、`Visio-Vanitas/linnik-goldbach-k3-grh-eh`、`Visio-Vanitas/neg-moments-grh`、`Visio-Vanitas/goldbach-sieve-parity-toolkit`、外部移植的 Erdős 问题证明、Pascadi 2026 的 $n^2+1$ 素因子指数、VibeMathed 已公开的 Log-Rank 公告等）。
3. **最新明确的用户决定优先。** 冲突时依次遵循：用户最新明确指令 → 本文件 → 仓库 `README.md`、`docs/` 与论文目录说明。
4. **本文件只治理 `/mnt/data1t/Research/Docs/Mathematics-Goldbach` 仓库。** 不得触碰或污染 `/mnt/data1t/Research/Docs/Mathematics` 及 `/mnt/data1t/Research/Runs/Goldbach/`。
5. **不以“看起来完成”作为验收。** 每条定理、Lean 核验、公理审计、PDF 编译和实验日志均须有真实执行证据。

## 1. 仓库身份、位置与顶层结构

- 服务器统一工作目录：`/mnt/data1t/Research/Docs/Mathematics-Goldbach`
- 默认分支：`main`
- 顶层结构严格对齐参考仓库 `Mathematics`：
  - `AGENTS.md`：本治理规范。
  - `README.md`：仓库简介与入口索引。
  - `CITATION.cff`：仓库引用元数据。
  - `docs/`：`MANUSCRIPTS.md` 与 `REPRODUCIBILITY.md`。
  - `preprints/<论文目录>/`：每篇论文的 `README.md`、`build/source/main.tex`、`article.pdf`、`support/`。
  - `lean/`：锁定 Lean `v4.36.0` 与 Mathlib `fc4f59e5` 的共享工程、`auxiliary/<论文目录>/` 与 `Conjectures/` 形式化源码、`formalization.yaml` 与 `README.md`。
  - `submission/`：按需存放投稿包。
  - `tools/`：`verify.py` 与 `SHA256SUMS`。

公开仓库禁止提交提示词、聊天记录、一次性调试日志、密钥、私有路径或未授权的内部任务信息。

## 2. 溯源、许可与归属规范

1. 所有源自 `CGandGameEngineLearner/goldbach-proofs`（Apache-2.0）的 Lean 证明与命题，必须在论文 `README.md`、`support/verification.md` 与 `main.tex` 的 Provenance / Acknowledgments 中写明上游任务 ID、模块名及开源归属（如源文件中注明具体社区贡献者与 PR，须如实保留）。
2. **作者署名规范（社区合作两级署名，参照 `alphaXiv:2611.38910` 体例）：**
   - **后续新增稿件（自 Family 007 起）默认署名格式：** 采用“个人通讯作者 + 社区集体署名 + 平台链接”结构：
     - 个人作者行：`Shaoxun Fang`（上标 `1,*`）
     - 社区集体署名行：`Contributors from the Goldbach Open Conjecture Platform`
     - 平台链接行：`https://www.goldbach.tech/`
     - 单位与通讯作者注脚：`^1 Westlake University, fangshaoxun@westlake.edu.cn`；`^* Corresponding author`
     - 推荐 LaTeX 作者块模板：
       ```latex
       \author{%
         Shaoxun Fang$^{1,*}$\\[0.5em]
         Contributors from the Goldbach Open Conjecture Platform\\[0.25em]
         \texttt{\url{https://www.goldbach.tech/}}\\[0.75em]
         \small $^{1}$Westlake University, \texttt{fangshaoxun@westlake.edu.cn}\\
         \small $^{*}$Corresponding author
       }
       ```
     - 对应元数据（`pdfauthor`、`README.md`、`submission/metadata.md`）统一写作 `Shaoxun Fang, Contributors from the Goldbach Open Conjecture Platform`；BibTeX `author` 字段写作 `Shaoxun Fang and {Contributors from the Goldbach Open Conjecture Platform}`。
   - **上游原作者归属边界：** 上游论文或 Lean 源码的原作者及社区个人贡献者，未经本人明确同意不得直接列为论文合著者；必须在论文 `Provenance / Acknowledgments`、`support/verification.md`、目录/分支 `NOTICE` 中显式标注原作者姓名、仓库及提交哈希、任务 ID、PR 与许可边界。
   - **存量稿件兼容性：** 截至 2026-12-23 已归档的既有六篇稿件（Families 001–006，v1.1）保留其历史社区集体署名 `Goldbach-proof-society`（其中 Families 001–005 已在 alphaXiv 公开），不作追溯改写。主仓库 `main` 分支的原创研究继续遵循主分支独立署名规范。任何对外平台投稿前，均须由用户最终确认署名、社区致谢及许可方式。
3. 仓库级许可遵循根目录 `LICENSE`（代码/Lean 证明采用 `LICENSE-APACHE`，原创论述与文档采用 `LICENSE-CC-BY-4.0`），本分支社区来源内容严格适用 `LICENSE` 第 3 条例外及本分支 `NOTICE`（保留上游 Apache-2.0 版权与贡献者署名）。未经用户明确批准，不得代表用户执行外部平台投稿或在外部平台选择不可撤销的发布许可。

## 3. Lean 4 形式化硬性标准

1. **主定理全链条闭环（`TOP_LINE_COMPLETE`）：** 每篇收录论文的所有主定理均须有与论文声明实质等价的 Lean 4.36.0 形式化证明，并在 `lean/formalization.yaml` 与 `lean/README.md` 建立双向索引。
2. **零 `sorry` / 零自定义公理：** 禁止 `sorry`、`admit`、`sorryAx`、`native_decide` 或自定义 `axiom`。每个主定理须附 `#print axioms` 审计，且输出仅允许包含 Lean 标准公理子集 `{propext, Classical.choice, Quot.sound}`。
3. **依赖锁定：** 复用 `lean/lean-toolchain`（`leanprover/lean4:v4.36.0`）与 `lean/lake-manifest.json`（Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`）；未经明确理由不得执行 `lake update`。
4. **验证器覆盖：** `python3 tools/verify.py --lean` 必须覆盖全部已收录论文的 Lean 文件，不得把未编译文件算作 PASS。

## 4. 论文写作、PDF 与可复现性

1. `build/source/main.tex` 为权威 LaTeX 源码；`article.pdf` 须由当前源码经 `tectonic`（或 `pdflatex`）重新编译并检查。
2. 伴随计算脚本（`support/experiment.py`）优先使用 Python 标准库与精确整数/有理数运算；`support/experiment.log` 须由脚本真实运行生成。
3. 每次修改正式文件后，必须重新生成 `tools/SHA256SUMS` 并通过：
   - `python3 tools/verify.py`
   - `python3 tools/verify.py --git`
   - `python3 tools/verify.py --experiments`
   - `python3 tools/verify.py --lean`
   - `git diff --check`

## 5. Git 安全与提交规范

1. 采用 Conventional Commits（`type(scope): summary`），每次提交表达清晰主题。
2. 不得覆盖他人工作，不得 force push，不得将未验证的草稿标记为 verified。
