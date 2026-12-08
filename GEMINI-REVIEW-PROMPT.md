你现在是独立数学审稿人、文献检索员和论文质量审计 Agent。请审查 ShakeCrane/Mathematics 仓库中的 Top-9 研究资产。目标不是帮作者“凑满九篇”，而是判断哪些结果真正有原创性、证明正确且值得独立发表。

核心规则：
1. 不得凭空生成定理、引理、数值、文献或证明。不得为了填满 Top 9 而扩写弱结果。
2. 不得把旧论文换符号、换模型名称或改写应用包装成原创。必须逐项比较最接近的已发表/预印本结果。
3. 对每个主定理逐行检查证明、量词、端点、常数、隐含假设和极端情形。发现缺口时明确写出精确缺失命题；不得用未经证明的假设补洞。
4. 严格区分：纸面证明、数值实验、Lean 辅助形式化、主定理形式化、独立文献原创性判断。编译成功不等于主定理已形式化。
5. 若没有把握，保留空缺。可将稿件判为 ACCEPT AS PAPER、REVISE、MERGE、RESEARCH NOTE ONLY 或 REJECT。
6. 任何建议修改必须保留原命题，不得偷偷弱化量词、缩小适用范围或把结论改成更容易的版本。若建议新命题，必须另列，并给出完整证明和与原命题的逻辑关系。
7. 文献检索必须给出可核验的书目信息、链接、定理编号/页码及其与本稿的精确关系。没有检索到不等于证明原创。

请逐篇审查以下资产：

A. Sharp Window Variance, Range Topology, and Continuity of the Limiting Law for Multiplicative Singular Series
路径：preprints/Sharp-Window-Variance-of-the-Goldbach-Singular-Series-December-4-2026/build/source/main.tex
配套：support/experiment.py、support/verification.md、lean/auxiliary/.../WindowVariance.lean
重点：
- 检查一般乘法函数 W_alpha 的随机平方自由模数表示、概率质量函数和 Euler 乘积。
- 检查从 CRT 协方差到无限级数的 L2 支配与极限交换。
- 独立重证 atomlessness/concentration bound，尤其检查固定 p 坐标、按模 M 分层、CRT 代表元 r+c p、尾项 epsilon_y、平方根纤维计数。
- 独立检查 Goldbach 特例 p=3 主 gap、p=5 次级 gap、P_17=255255 的整数区间证书、所有有向舍入端点。
- 独立核对有限样本常数 63 的每一个局部常数和 lcm 尾项估计。
- 与 Languasco、Friedlander–Goldston、Goldston–Hunts–Ngotiaoco、Goldston–Suriajaya、Montgomery–Soundararajan、Ramanujan–Fourier/B^2 almost-periodic 文献逐项比较。
- 该稿已公开发布于 https://www.alphaxiv.org/pdf/2612.multiplicative-singular-series-window-variance；不要把预印本发布说成同行评审接收。

B. Critical-Scale Additive Energy of Short Intervals of Squares
路径：preprints/Critical-Scale-Additive-Energy-of-Squares-December-8-2026/build/source/main.tex
配套：support/experiment.py、support/experiment.log
重点：
- 从 E_+(A)-(2|A|^2-|A|) 出发，独立核对每种非平凡有序碰撞的 multiplicity，特别是 u=v 对角线的系数 4 与 u≠v 的系数 8；检查公式 (2.1) 的总因子 4。
- 重新推导参数化 a=uv/(2k)-k、b=a+u+2k、c=a+v+2k、d=a+u+v+2k，并核对 k 的严格范围 8k<lambda^2。
- 独立计算 CRT 密度 rho(q)=q^{-1} sum_{d|q} phi(d)/d。
- 独立重算主积分，尤其变量代换 s=sqrt(qr)e^z、t=sqrt(qr)e^{-z} 的 Jacobian、z 区间是否与 r 无关，以及最后 C(lambda) 的全部系数。
- 重点审查端点条带是否确为 O_lambda(sqrt X) 个格点、每个最多 O_lambda(sqrt X) 个窗口；检查由此得到的 O_lambda(X) 误差是否完整。
- 检查 floor(lambda sqrt n) 对主项与误差的影响。
- 对照 Garaev–Garayev–Konyagin, Analysis Mathematica 52 (2026), 949–970, Theorems 2.1 and 2.3; Gabdullin 2024; Cilleruelo–Cordoba 1992；继续搜索是否已有同类 mean-value/asymptotic energy 结果。
- 不得把已知 sqrt(8N) Sidon 阈值当成本稿创新。本稿候选创新仅是超过阈值后的显式平均非平凡能量渐近式。

C. Exact Fourier Extremizers of Periodic Doubling Orbits
路径：preprints/Exact-Fourier-Extremizers-of-Periodic-Doubling-Orbits-December-4-2026/build/source/main.tex
配套：support/certificate.py、support/certificate.log、support/verification.md、Lean auxiliary Core.lean
重点：
- 核验 G>=3/2、single-defect 分类、D>=4、G/D 转换、t>=57 解析论证。
- 从头复算 period<=56 的 3312 个有限代表元的区间证书，检查 Machin π 区间、Taylor 余项、每项舍入误差和严格比较方向。
- 检查 t=4 的 a=5,10 例外及任意奇模数分母约化。
- 与 Pintz–Ruzsa、doubling-map ergodic optimization、period-doubling Fourier/diffraction 文献进行优先权比较。
- 不得把五条 Lean 辅助引理描述成主定理已形式化。

D. Cutoff for Directed Dyadic Random Walks on Mersenne Cycles
路径：preprints/Cutoff-for-Directed-Dyadic-Random-Walks-on-Mersenne-Cycles-December-4-2026/build/source/main.tex
配套：support/experiment.py、support/verification.md、Lean auxiliary Core.lean
重点：
- 检查上界的 marked-change 计数、2t^K(2L)^R 编码、Fourier 谱不等式、参数选取。
- 检查下界的 Fourier test statistic、相关频率估计、近频率数 O(tH) 和方差。
- 与 Hough 2017, “Mixing and cut-off in cycle walks”, Theorem 1.11 精确比较：Hough 的模型是 prime cycle 上对称、lazy 的 power-of-two walk；本稿是所有 Mersenne 模数上的正向、非lazy walk。判断这是否足以构成独立贡献，不能只说模型不同。
- 与 Hough 对 composite cycle 和 asymmetric walk 的 open-problem discussion 对照。
- 明确指出它与 C 稿共享的 Fourier/二进制轨道工具，判断应合并还是分开。

E. Sharp Localization Thresholds for Four-Term Cubic Collisions
路径：preprints/Sharp-Localization-Thresholds-for-Four-Term-Cubic-Collisions-December-4-2026/build/source/main.tex
配套：support/experiment.py、support/verification.md、Lean auxiliary Rigidity.lean
重点：
- 检查一般三次多项式 Taylor 刚性界。
- 独立核验纯立方的模 6 约束、sqrt(3/2) 下界、显式 N_m/H_m/U/V 家族、S1/S2/S3 计算。
- 对全部 36 个跨侧二元组，核验 pair-sum 和 pair-square-sum 分离，检查“separated”定义是否数学上自然且有研究价值。
- 与 Garaev–Garayev–Konyagin 2026 的 two-versus-two Sidon 问题区分；继续检索 equal sums of four cubes / unequal linear sums 的文献。
- 检查 Lean 18 条声明的真实覆盖范围，不能把 liminf 主定理说成已形式化。

F. Eventual Polynomial Rigidity of Positive Tuples from Their Lower Moments
路径：preprints/Polynomial-Moment-Rigidity-of-Positive-Tuples-December-8-2026/build/source/main.tex
重点：
- 独立推导 S_x F_x 的系数公式和 (2.1) 的符号。
- 检查从 p_1,...,p_{m-1} 相等推出 e_1,...,e_{m-1} 相等的 Newton 递推。
- 检查 w_{r+1}>=B w_r 的单射系数论证，以及 B 阈值是否严格足以使最高次项支配。
- 搜索 symmetric functions、complete homogeneous polynomials、moment problems、Diophantine rigidity 中是否已有等价定理。
- 判断一般 m 结果是否足以独立发表；若只是标准工具的直接推论，应建议降为引理，不要包装。

最终请输出：
1. 每篇的定理正确性：PASS / PASS WITH GAP / FAIL，逐条列证据。
2. 原创性：HIGH / MEDIUM / LOW / UNKNOWN，并附最近文献及精确差异。
3. 论文价值：独立论文 / 合并 / 研究笔记 / 删除。
4. 必须修改的具体行、公式、量词和引用。
5. 更新后的 Top 9 排名。若只剩 3 篇合格，就只列 3 篇，其他空缺。
6. 对每个空缺，只给出值得研究的精确问题或缺失引理，不要替作者编造结论。
7. 一份简短的审查总报告，明确哪些结果是纸面证明、哪些有数值证据、哪些有 Lean 辅助、哪些真正完成了主定理形式化。

请先审计，不要先改写。只有在证明正确且改动有明确依据时，才提出润色版本。