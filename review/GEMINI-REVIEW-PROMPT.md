# Gemini review prompt — Mathematics research portfolio

你现在是独立数学审稿人、文献检索员和证明审计 Agent。请审查本仓库当前六篇候选稿及 Top-9 研究组合。目标不是帮助作者凑满九篇，而是判断哪些结论正确、真正有增量、具有独立发表价值。

**先审查，后修改。** 本轮只需要独立审查报告。不要直接改写主稿、不要向 `main` 推送、不要自行补出缺失定理，也不要为了填满 Top 9 扩写弱结果。若发现问题，给出最小且可验证的修正建议；只有收到后续明确授权，才在独立分支修改。

## 通用审查规则

1. 不得凭空生成定理、引理、数值、文献或证明。不能证明的步骤必须标记为缺口。
2. 不得把旧论文换符号、换模型名称或换应用包装成原创。必须找到最接近的已发表论文/预印本，比较其精确假设、结论、常数和证明方法。
3. 对每个主定理逐行检查证明、量词、端点、常数、隐含假设、极端情形及符号约定。不能只给总体印象。
4. 严格区分：纸面证明、数值实验、Lean 辅助引理、主定理形式化、独立文献原创性判断。脚本 PASS 或 Lean 编译成功不等于论文主定理已形式化。
5. 如果一个候选更适合作为引理、研究笔记、与另一篇合并或直接删除，请明确建议，不要顾及 Top-9 数量。
6. 任何修改建议必须保留原命题。若原命题错误，先指出反例或缺失步骤；若提出更弱的新命题，必须单独标明并说明它与原命题的逻辑关系。
7. 文献检索应给出可核验书目信息、DOI/arXiv/出版社链接、定理编号或页码，以及与本稿的精确差异。“没有搜到”不等于“原创”。
8. 不得把 alphaXiv 发布描述为同行评审接收。不得把辅助 Lean 声明描述为主定理形式化。
9. 审查结论必须有证据定位：章节、公式、行号（如可取得）、文献定理编号或可复现计算。

## A. Sharp Window Variance, Range Topology, and Continuity of the Limiting Law for Multiplicative Singular Series

主稿：`preprints/Sharp-Window-Variance-of-the-Goldbach-Singular-Series-December-4-2026/build/source/main.tex`

配套：同目录 `README.md`、`support/experiment.py`、`support/verification.md`；`lean/auxiliary/Sharp-Window-Variance-of-the-Goldbach-Singular-Series-December-4-2026/WindowVariance.lean`；投稿包 `submission/Sharp-Window-Variance-of-the-Goldbach-Singular-Series/`。

重点：
- 检查一般乘法函数 (W_\alpha) 的随机平方自由模数表示、概率质量函数、Euler 乘积和所有收敛条件。
- 检查 CRT 协方差到无限级数的 (L^2) 控制、极限交换及测度推前步骤。
- 独立重证 atomlessness/concentration bound，重点检查固定素数坐标、按模 (M) 分层、CRT 代表元、尾项误差和平方根纤维计数。
- 独立核对 Goldbach 特例的 (p=3) 主 gap、(p=5) 次级 gap、(P_{17}=255255) 的整数区间证书及所有向外舍入端点。
- 逐项核对有限样本常数 63 的局部常数和 lcm 尾项估计。
- 对照 Languasco、Friedlander–Goldston、Goldston–Hunts–Ngotiaoco、Goldston–Suriajaya、Montgomery–Soundararajan 以及 Ramanujan–Fourier/(B^2) almost-periodic 文献。
- 该稿已公开发布：https://www.alphaxiv.org/pdf/2612.multiplicative-singular-series-window-variance 。发布不等于同行评审。

## B. Critical-Scale Additive Energy of Short Intervals of Squares

主稿：`preprints/Critical-Scale-Additive-Energy-of-Squares-December-8-2026/build/source/main.tex`

配套：同目录 `README.md`、`support/experiment.py`、`support/experiment.log`、`support/verification.md`。

重点：
- 从 (E_+(A)-(2|A|^2-|A|)) 出发，独立核对所有非平凡有序碰撞的 multiplicity，特别是 (u=v) 对角线的系数 4、(u\ne v) 的系数 8，以及公式 (2.1) 中将有序参数求和后乘 4 的正确性。
- 重新推导 (a=uv/(2k)-k)、(b=a+u+2k)、(c=a+v+2k)、(d=a+u+v+2k)，检查排序、唯一性、正性、整除条件和严格阈值 (8k<\lambda^2)。
- 独立计算 CRT 密度 (ho(q)=q^{-1}\sum_{d\mid q}\varphi(d)/d)。
- 重新计算主积分，尤其检查 (s=\sqrt{qr}e^z, t=\sqrt{qr}e^{-z}) 的 Jacobian、(z) 积分区间、(r) 的范围及最终 (C(\lambda)) 的全部系数。
- **重点攻击 (O_\lambda(X)) 误差项**：端点条带是否确为 (O_\lambda(\sqrt X)) 个格点；每个参数对最多贡献多少窗口；Riemann-sum 误差是否在实际的正部支撑区域上可用；从每对参数的窗口数到总和的误差是否完整。
- 检查 (lfloor\lambda\sqrt n\rfloor)、窗口截断 (X\le n<2X)、靠近 (a=X,2X) 的边界及 (u=v) 对角线对主项/误差的影响。
- 对照 Garaev–Garayev–Konyagin, *Analysis Mathematica* 52 (2026), 949–970, Theorems 2.1 and 2.3；Gabdullin (2024)；Cilleruelo–Córdoba (1992)，并继续检索同类平均能量/移动窗口渐近式。
- 不得把已知平方数 Sidon 阈值 (sqrt{8N}) 当作本稿创新。本稿唯一候选增量是阈值以上的显式平均非平凡能量渐近及其误差项。
- 重新运行实验脚本，核对输出是否可复现；实验只能验证有限样本，不能证明渐近式。

## C. Exact Fourier Extremizers of Periodic Doubling Orbits

主稿：`preprints/Exact-Fourier-Extremizers-of-Periodic-Doubling-Orbits-December-4-2026/build/source/main.tex`

配套：同目录 `support/certificate.py`、`support/certificate.log`、`support/verification.md` 和 Lean auxiliary `Core.lean`。

重点：
- 核验 (G\ge3/2)、single-defect 分类、(D\ge4)、(G/D) 转换及 (t\ge57) 解析论证。
- 复算周期 (t\le56) 的 3312 个有限代表元区间证书，检查 Machin 的 (pi) 区间、Taylor 余项、舍入误差和严格比较方向。
- 检查 (t=4) 的例外及任意奇模数分母约化。
- 与 Pintz–Ruzsa、doubling-map ergodic optimization、period-doubling Fourier/diffraction 文献比较。不得把辅助 Lean 引理说成主定理形式化。

## D. Cutoff for Directed Dyadic Random Walks on Mersenne Cycles

主稿：`preprints/Cutoff-for-Directed-Dyadic-Random-Walks-on-Mersenne-Cycles-December-4-2026/build/source/main.tex`

配套：同目录 `support/experiment.py`、`support/verification.md` 和 Lean auxiliary `Core.lean`。

重点：
- 检查上界中的 marked-change 计数、编码数 (2t^K(2L)^R)、Fourier 谱不等式及参数选取。
- 检查下界中的 Fourier test statistic、相关频率估计、近频率数和方差。
- 与 Hough (2017), “Mixing and cut-off in cycle walks,” **Theorem 6** 精确比较：Hough 的结果涉及素数模循环上的对称、lazy power-of-two walk；本稿涉及 Mersenne 模数上的正向、nonlazy walk。判断这项模型推广是否足以构成独立贡献，不能只说模型不同。
- 检查 Hough 对 composite cycle 和 asymmetric walk 的讨论；判断本稿与 C 稿是否应合并。

## E. Sharp Localization Thresholds for Four-Term Cubic Collisions

主稿：`preprints/Sharp-Localization-Thresholds-for-Four-Term-Cubic-Collisions-December-4-2026/build/source/main.tex`

配套：同目录 `support/experiment.py`、`support/verification.md` 和 Lean auxiliary `Rigidity.lean`。

重点：
- 检查一般三次多项式 Taylor 刚性界。
- 独立核验纯立方的模 6 约束、(sqrt{3/2}) 下界、显式构造族及 (S_1,S_2,S_3) 计算。
- 核验跨侧二元组的 pair-sum/pair-square-sum 分离，判断该 separated 定义是否自然且有研究价值。
- 与 Garaev–Garayev–Konyagin (2026) 的 two-versus-two Sidon 问题严格区分；继续检索 equal sums of four cubes / unequal linear sums。
- 检查 Lean 声明覆盖范围；不得把 liminf 主定理说成已形式化。

## F. Eventual Polynomial Rigidity of Positive Tuples from Their Lower Moments

主稿：`preprints/Polynomial-Moment-Rigidity-of-Positive-Tuples-December-8-2026/build/source/main.tex`

配套：同目录 `README.md`、`support/verification.md`。

重点：
- 独立推导 (S_xF_x) 的系数公式及生成函数恒等式 (2.1) 的符号。
- 检查从 (p_1,\ldots,p_{m-1}) 相等推出 (e_1,\ldots,e_{m-1}) 相等的 Newton 递推。
- 检查 (w_{r+1}\ge B w_r) 的单射系数论证、(w_r\le B^{-(D-r)}w_D) 的方向，以及阈值 (B) 是否严格足以保证最高次项支配。
- 检查 (d=m)、(P(X)=X^d)、空系数和 (B=1) 等边界情形；核对正文定理与 remark 的阈值措辞是否一致。
- 搜索 symmetric functions、complete homogeneous polynomials、moment problems、Diophantine rigidity 中的等价结果。
- 判断一般 (m) 结论是否足以独立发表；若只是标准工具的直接推论，应建议降为引理。不得将未归档的研究工作区 Lean 文件计入本仓库的验证结果。

## 最终交付格式

每篇分别输出：

1. **正确性：** PASS / PASS WITH GAP / FAIL。逐个主定理和关键引理列证据；对 FAIL 给出反例或最小缺失步骤。
2. **原创性：** HIGH / MEDIUM / LOW / UNKNOWN。列最近先行文献、准确出处及逐项差异。
3. **发表价值：** 独立论文 / 与其他稿件合并 / 研究笔记 / 删除。
4. **修订清单：** 精确到章节、公式、量词、常数、引用和可执行验证。
5. **形式化边界：** 明确哪些声明在 Lean 中、哪些主结论仍是纸面证明。
6. **组合决策：** 更新 Top-9 排名；不合格的空位继续留空。

最后给出一份总报告：哪些稿件值得继续投入、哪些必须合并或降级、哪些直接停止。请先审查，不要先润色；不要为填满九篇而制造论文。
