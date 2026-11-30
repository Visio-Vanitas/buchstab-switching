# 独立复现报告 / Independent Reproduction Report

## 基本信息 / Metadata

| 项目 / Field | 结果 / Result |
| :--- | :--- |
| 报告状态 / Status | 标准复现已完成；额外外部检查未完成 / Standard reproduction complete; additional external checks incomplete |
| 复现日期 / Date | 2026-11-30 |
| 验证提交 / Tested commit | `ea6997f5cf977e0df64c56f74587603fff5afe68` |
| 验证对象 / Target | `k2/`，`Challenge` 和 `BuchstabSwitchingK2` |
| 本地补丁 / Patches during verification | 无 / None |
| 操作系统 / OS | Ubuntu 22.04 LTS，x86-64 |
| 计算资源 / Compute | Intel Xeon Platinum 8255C @ 2.50 GHz；76 个逻辑处理器；251 GiB 系统内存总量 / 76 logical CPUs; 251 GiB total system memory |
| 软件 / Software | Lean `v4.36.0` (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`)；Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`；Python 3.10.12 |
| 参与方式 / Assistance | 使用 Codex 辅助执行和整理 / Executed and documented with Codex assistance |

## 验证范围 / Scope

**中文：** 本报告记录一次标准复现和若干额外检查，不声称无条件证明了全体偶数的 1+2 命题。源码中的 `chen_above_4e18_pure_grh` 显式假设 `DirichletLNonvanishingRightOfHalf`；`all_even_one_plus_two_pure_grh` 还显式假设 `External.SmallEvenPremise`，即 `4 ≤ N < 4 × 10^18` 范围内的双素数表示前提。目标量词为偶数自然数 `N ≥ 4`。独立规格文件 `Challenge.lean` 中的仅假设 GRH 的全范围声明含 `sorry`，不是已完成的证明；本报告不将它计为已证明定理。标准公理清单不会消除定理类型中的显式参数。

**English:** This report records a standard reproduction and additional checks. It does not claim an unconditional proof of the all-even 1+2 statement. The source theorem `chen_above_4e18_pure_grh` explicitly assumes `DirichletLNonvanishingRightOfHalf`. The theorem `all_even_one_plus_two_pure_grh` also explicitly assumes `External.SmallEvenPremise`, the two-prime representation premise for `4 ≤ N < 4 × 10^18`. The target quantifies over even natural numbers `N ≥ 4`. The GRH-only all-range declaration in the separate specification file `Challenge.lean` contains `sorry` and is not counted here as a completed proof. A standard axiom list does not remove explicit theorem parameters.

## 标准复现结果 / Standard reproduction

| 检查 / Check | 结果 / Result | 耗时 / Wall time |
| :--- | :--- | :--- |
| MD5、SHA-256 锁定文件 / Locked files | 各 7/7 匹配 / 7/7 matched for each algorithm | 未单独计时 / Not separately timed |
| `lake exe cache get` | 9,117/9,117 项下载并解压 / 9,117/9,117 downloaded and decompressed | 未单独计时 / Not separately timed |
| `lake build Challenge BuchstabSwitchingK2` | 成功：21,731 项任务 / PASS: 21,731 jobs | 约 1 小时 50 分；以首次及最终构建产物时间戳估算，期间从 32 路切换至 64 路并重启构建，非精确计时 / Approximately 1 h 50 min between first and final build artifact timestamps, including a restart from 32 to 64 workers; not an exact timer |
| `lake env lean AxiomsCheckK2.lean` | 退出码 0；完整输出核对见下文 / Exit 0; full output audit below | 6.138 s（重复执行、热缓存 / repeat run, warm cache） |
| `python3 scripts/quick_verify.py` | 退出码 0；4/4 PASS / Exit 0; 4/4 PASS | 18.222 s（重复执行、热缓存 / repeat run, warm cache） |
| `lake env leanchecker -v BuchstabSwitchingK2.AllEvenOnePlusTwo` | 退出码 0，输出 `replaying BuchstabSwitchingK2.AllEvenOnePlusTwo` / Exit 0, with replay message | 未单独计时 / Not separately timed |

**中文：** 上述 `leanchecker` 命令导入依赖环境并重放目标模块声明；它不等同于从空环境重新检查全部依赖。构建日志对独立挑战规格的 `sorry` 给出了预期警告。快速检查报告扫描 6,959 个 Lean 文件，但该文本扫描不能替代内核检查。

**English:** The `leanchecker` command above imports the dependency environment and replays declarations of the target module; it is not a fresh replay of all dependencies. The build produced the expected `sorry` warning for the separate challenge specification. The quick audit reported scanning 6,959 Lean files; that text scan is not a substitute for kernel checking.

## 公理输出核对 / Axiom output audit

**中文：** 对公理审计日志进行跨行解析，并按审计文件的 `#print axioms` 声明顺序核对：268 条输出全部对应，没有发现未识别条目。241 条恰含 `propext`、`Classical.choice`、`Quot.sound`；20 条仅含 `propext`；3 条含 `propext` 和 `Quot.sound`；3 条不依赖公理。唯一含 `sorryAx` 的是独立挑战规格声明 `all_even_one_plus_two`。两项顶层定理及其对齐版本均只列出三项标准公理。部分列表跨行，因而不能仅凭简单逐行正则判断。

**English:** The axiom audit output was parsed across line breaks and compared in order against the audit file's `#print axioms` declarations: all 268 outputs matched, with no unrecognized entries. Of these, 241 contained exactly `propext`, `Classical.choice`, and `Quot.sound`; 20 contained only `propext`; three contained `propext` and `Quot.sound`; and three had no axioms. The only declaration containing `sorryAx` was the separate challenge specification `all_even_one_plus_two`. Both top-level theorems and their alignment versions listed only the three standard axioms. Some lists span lines, so a simple line-by-line pattern is insufficient.

## 导出与额外检查 / Export and additional checks

| 检查 / Check | 结果 / Result | 耗时 / Wall time |
| :--- | :--- | :--- |
| `leanexport`：`all_even_one_plus_two_pure_grh` | 退出码 0；5,665,725,784 字节；MD5 和 SHA-256 均与仓库记录吻合 / Exit 0; 5,665,725,784 bytes; both hashes match the repository record | 464.687 s |

导出摘要 / Export digests:

```text
MD5     d51f7116fb5fd57d542112ae83042d3c
SHA-256 f7395d97ce50e35cc258bde2fd26be27fd5e9f1b28c65f2a3464d70417fb54af
```

**中文：** 其他外部检查未完成，不计为通过。仓库的 comparator 针对其他带前提的归约定理；本报告未将其作为上述顶层定理的外部验证。

**English:** Other external checks were not completed and are not counted as passes. The repository comparator targets other premise-dependent reduction theorems; it is not presented here as an external check of the top-level theorem.

## 限制 / Limitations

**中文：** 标准复现通过的范围是所检出的 Lean 源码在所列工具链和依赖下的构建、陈述及所记录的内核检查。额外的完整依赖回放及外部检查未完成；有限区间前提和 GRH 未在本次复现中独立证明。此报告不声称已逐条人工复核全部数学论证，也不包含机器地址、主机名、登录凭据或本地路径。提交 PR 时，GitHub 会显示提交账户。

**English:** The standard reproduction covers the checked-out Lean sources, their statements, and the recorded kernel checks using the listed toolchain and dependencies. The additional fresh replay and external checks were not completed; neither the finite-interval premise nor GRH was independently proved in this run. This report does not claim a line-by-line human review of all mathematical arguments. It omits machine addresses, hostnames, credentials, and local paths. GitHub will display the submitting account if a PR is opened.
