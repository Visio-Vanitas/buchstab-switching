# 独立复现报告 / Independent Reproduction Report

## 基本信息 / Metadata

| 项目 / Field | 内容 / Value |
| :--- | :--- |
| **复现者 / Verifier (GitHub Handle)** | `@SomeoneKong` |
| **复现日期 / Date (`YYYY-MM-DD`)** | `2026-11-30` |
| **验证提交 / Commit SHA** | `ea6997f5cf977e0df64c56f74587603fff5afe68` |
| **本地补丁 / Local Patches** | None for sections 1–5 (unmodified tree). Section 8 adds four new files and modifies no existing file. |
| **操作系统与架构 / OS & Arch** | `Ubuntu 26.04.1 LTS x86_64` (kernel `7.0.0-31-generic`) |
| **CPU 与内存 / CPU & RAM** | `AMD EPYC 9T24, 32 vCPU / 123 GiB RAM` (cloud instance) |
| **Lean 工具链版本 / Lean Toolchain** | `leanprover/lean4:v4.36.0` |
| **Mathlib 锁定提交 / Mathlib Pin** | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| **验证目标 / Target Package** | `k2/` (`BuchstabSwitchingK2`, pure-GRH `1 + 2`, v2) |

---

## 1. 工具链版本与校验锁核验 / Toolchain Versions & Checksum Locks

```text
$ git rev-parse HEAD
ea6997f5cf977e0df64c56f74587603fff5afe68

$ lake env lean --version; lake --version; python3 --version
Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)
Lake version 5.0.0-src+611c117 (Lean version 4.36.0)
Python 3.14.4

$ md5sum -c verification/v2/CHECKSUMS.md5
Challenge.lean: OK
AxiomsCheckK2.lean: OK
BuchstabSwitchingK2/AllEvenOnePlusTwo.lean: OK
lean-toolchain: OK
lake-manifest.json: OK
lakefile.toml: OK
../paper/k2/main.pdf: OK

$ sha256sum -c verification/v2/CHECKSUMS.sha256
Challenge.lean: OK
AxiomsCheckK2.lean: OK
BuchstabSwitchingK2/AllEvenOnePlusTwo.lean: OK
lean-toolchain: OK
lake-manifest.json: OK
lakefile.toml: OK
../paper/k2/main.pdf: OK
```

---

## 2. 执行的命令 / Commands Executed

```bash
cd k2
lake exe cache get
LEAN_NUM_THREADS=14 MALLOC_ARENA_MAX=1 lake build Challenge BuchstabSwitchingK2   # see section 7 for why
lake env lean AxiomsCheckK2.lean
python3 scripts/quick_verify.py
LEAN_NUM_THREADS=12 lake env leanchecker -v BuchstabSwitchingK2.AllEvenOnePlusTwo
```

---

## 3. `lake build` 结果与耗时 / `lake build` Result & Wall Time

- **退出码 / Exit code:** `0`
- **构建耗时 / Wall time:** about `2 h 30 min` of effective build time in three runs (see section 7): `62 min` at default parallelism (reached job `18577/21731`), an interrupted second run, and a final run of `76 min 41 s` (`4601 s`) at 14 parallel jobs.
- **缓存状态 / Cache status:** Mathlib via `lake exe cache get`; `k2/` built from scratch (no `k2` build products before the first run).
- **峰值内存 / Peak RAM:** largest single `lean` process `15.9 GiB`; with 32 parallel jobs on the coarse-chunk certificates the machine total reached the 118 GiB limit of the build unit (see section 7); with 14 jobs the total stayed near `37 GiB`.
- **并行度 / Parallelism:** default (32) for the first two runs; `LEAN_NUM_THREADS=14` for the final run.

```text
Build completed successfully (21731 jobs).
```

`k2/.lake/build/lib` contains `6,757` `.olean` files after the additional build of section 8 (3 of them from the new files).

---

## 4. `AxiomsCheckK2.lean` 与 `#print axioms` 输出 / Axiom & Definitional Alignment Output

Exit code `0`, `8 s`. The output has `265` lines of the form `… depends on axioms: …`; `264` of them list only `propext`, `Classical.choice`, `Quot.sound` (or a subset), and exactly `1` contains `sorryAx`, namely the stand-alone challenge signature `all_even_one_plus_two`.

```text
$ lake env lean AxiomsCheckK2.lean
'chen_above_4e18_pure_grh'' depends on axioms: [propext, Classical.choice, Quot.sound]
'all_even_one_plus_two_pure_grh'' depends on axioms: [propext, Classical.choice, Quot.sound]
'all_even_one_plus_two_of_cited_premises'' depends on axioms: [propext, Classical.choice, Quot.sound]
'all_even_one_plus_two_of_small_tail'' depends on axioms: [propext, Classical.choice, Quot.sound]
'BuchstabSwitchingK2.chen_above_4e18_pure_grh' depends on axioms: [propext, Classical.choice, Quot.sound]
'BuchstabSwitchingK2.all_even_one_plus_two_pure_grh' depends on axioms: [propext, Classical.choice, Quot.sound]
'BuchstabSwitchingK2.all_even_one_plus_two_of_cited_premises' depends on axioms: [propext, Classical.choice, Quot.sound]
'BuchstabSwitchingK2.all_even_one_plus_two_of_small_tail' depends on axioms: [propext, Classical.choice, Quot.sound]
'all_even_one_plus_two' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
```

---

## 5. `scripts/quick_verify.py` 与 `leanchecker` 输出 / Integrity Audit & Module Replay

```text
$ python3 scripts/quick_verify.py        # exit 0, 15 s
[2/4] NAMING & PURE-GRH ISOLATION HYGIENE: PASS (0 forbidden terms, 0 B1/B2/plateau symbols)
[3/4] PURE-GRH CERTIFICATE CONSISTENCY: PASS (Bochner-Sqfree premise-free quad 10^287 net=+0.001138, Bochner premise-free quad 10^301 net=+0.004041, PolySpline premise-free quad 10^478 net=+0.004049, Parzen quad 10^316 net=+0.001251, Sharp 10^1668)
[4/4] LEAN 4 KERNEL HYGIENE
  PASS 6959 Lean files contain zero sorry/admit/axiom/native_decide

QUICK VERIFICATION SUMMARY: ALL 4 CHECKS PASSED.

$ lake env leanchecker -v BuchstabSwitchingK2.AllEvenOnePlusTwo        # exit 0, 11 s
replaying BuchstabSwitchingK2.AllEvenOnePlusTwo
```

---

## 6. 可选：完整导出与独立外部内核检验器输出 / Optional External Export Checkers

- **导出文件 MD5 / Export MD5:** `N/A`
- **导出文件 SHA-256 / Export SHA-256:** `N/A`
- **工具 / Checker(s) used:** `N/A` (not run)
- **结果与耗时 / Result & wall time:** `N/A`

---

## 7. 限制与备注 / Limitations & Notes

**构建过程 / Build history.** 构建分三次完成，源码和产物始终是同一份；后两次只是续编。 The build finished in three runs on the same checkout; the later runs resumed from the products of the earlier ones.

1. `09:20–10:22 (UTC+8)`：默认并行度，到 `18577/21731` 时云实例被回收（抢占式实例），磁盘保留。 Default parallelism; the preemptible instance was reclaimed at job `18577/21731`, disk kept.
2. `10:55–11:27`：重新开机后续编。到 `19849/21731` 时 32 个 `lean` 进程同时编译 `FiniteSlabs/Certs/CoarseChunk03P*`、`CoarseChunk04P*` 一类文件，每个进程 4–6 GiB，合计顶到构建单元的 118 GiB 上限，机器陷入换页，二十多分钟没有新模块完成。手动停止。 After restart, 32 concurrent `lean` processes on the coarse-chunk certificate files (4–6 GiB each) hit the 118 GiB limit of the build unit and the machine started thrashing; stopped by hand.
3. `11:29–12:46`：以 `LEAN_NUM_THREADS=14 MALLOC_ARENA_MAX=1` 续编剩余约 1,880 个作业，`4601 s` 完成，内存稳定在约 37 GiB。 Resumed with `LEAN_NUM_THREADS=14 MALLOC_ARENA_MAX=1`; the remaining ~1,880 jobs took `4601 s` with total memory near 37 GiB.

**给其他复现者的建议 / Suggestion for other verifiers.** 这一版 Lake（`5.0.0`，随 Lean `v4.36.0`）不接受 `lake build -j <N>`；限制并行作业数可用环境变量 `LEAN_NUM_THREADS=<N>`。在 Linux 上再加 `MALLOC_ARENA_MAX=1` 可以明显降低大证书文件的常驻内存，不影响构建结果。按每个并行作业 6 GiB 预留内存比较稳妥。 This Lake does not accept `lake build -j <N>`; `LEAN_NUM_THREADS=<N>` limits the number of parallel jobs. On Linux, `MALLOC_ARENA_MAX=1` lowers the resident memory of the large certificate files without changing the result. Budgeting about 6 GiB per parallel job is safe.

**与维护者记录的差异 / Differences from the maintainer record.** `quick_verify.py` 在本次检出上报告 `6959` 个 Lean 文件（README 记为 `6,960`）；`AxiomsCheckK2.lean` 的输出共 `265` 行公理清单（`stats.json` 记为 247 组，口径可能不同）。两者都不影响结论。 `quick_verify.py` reports `6959` Lean files on this checkout (README: `6,960`); the `AxiomsCheckK2.lean` output has `265` axiom lines (`stats.json` says 247 groups, presumably counted differently). Neither affects the conclusion.

---

## 8. 新增文件的构建 / Build of the files added in this PR

在上述未改动的构建完成之后，加入本 PR 的四个 Lean 文件（不修改任何已有文件）： After the unmodified build above, the four Lean files of this PR were added (no existing file modified):

```text
$ lake build BuchstabSwitchingK2.AllEvenOnePlusFour        # exit 0, 198 s, largest process 19.6 GiB
✔ [21718/21723] Built BuchstabSwitchingK2.FiniteG4.FiniteWheelUnitBase (3.3s)
✔ [21720/21723] Built BuchstabSwitchingK2.FiniteG4.FiniteRoughFourFourteen (174s)
✔ [21722/21723] Built BuchstabSwitchingK2.AllEvenOnePlusFour (3.5s)
Build completed successfully (21723 jobs).

$ lake env lean AxiomsCheckOnePlusFour.lean        # exit 0, 4 s
'GoldbachWeightedWheel.integerBounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'BuchstabSwitchingK2.finite_one_plus_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'BuchstabSwitchingK2.all_even_one_plus_four_pure_grh' depends on axioms: [propext, Classical.choice, Quot.sound]

$ lake env leanchecker -v BuchstabSwitchingK2.AllEvenOnePlusFour        # exit 0, 10 s
replaying BuchstabSwitchingK2.AllEvenOnePlusFour
```

`FiniteRoughFourFourteen.lean` 单独编译约 3 分钟（8 线程时约 8 分钟），峰值内存约 20 GiB（未设 `MALLOC_ARENA_MAX` 时）。 `FiniteRoughFourFourteen.lean` alone compiles in about 3 minutes (about 8 minutes with 8 threads), peak memory about 20 GiB without `MALLOC_ARENA_MAX`.

---

## 9. 静态审计摘要 / Static audit summary

除构建外，我们对提交 `ea6997f5` 的 `k2/` 源码做了一次不依赖构建的静态检查，结论如下。 Independently of the build, the `k2/` sources at `ea6997f5` were inspected statically:

- **命题 / Statement.** `AllEvenPrimePlusAlmostPrime`、`Ω`、`Nat.Prime`、`Even` 均为 Mathlib 原定义，未被局部记号或同名定义遮蔽；结论允许 `m = 1`。 The statement uses the Mathlib definitions of `Ω` (`ArithmeticFunction.cardFactors`), `Nat.Prime` and `Even`, with no local notation or shadowing; `m = 1` is allowed.
- **GRH 假设 / GRH hypothesis.** `DirichletLNonvanishingRightOfHalf` 与通常的临界线形式等价，仓库内有双向归约（`CitedPremisesK2.lean`）；非本原特征的 Euler 因子、主特征在 `s = 1` 处的取值约定都不引入矛盾。 It is equivalent to the usual critical-line form, with both directions proved in `CitedPremisesK2.lean`; neither the Euler factors of imprimitive characters nor the value convention at `s = 1` makes the hypothesis inconsistent.
- **可信基 / Trusted base.** `k2/` 的 Lean 源码中没有实际使用的 `axiom`、`native_decide`、`Lean.ofReduceBool`、`implemented_by`、`extern`、`unsafe`、`opaque`、`debug.skipKernelTC`、`run_cmd`、`#eval` 或向环境添加声明的元程序；五处 `sorry` 都在 `Challenge.lean` 和 `comparator/ChallengeK2Reduction.lean`，不在 `AllEvenOnePlusTwo` 的导入闭包内；唯一的自定义 elaborator `shardProof%` 只返回已存在定理的常量。 No actual use of `axiom`, `native_decide`, `Lean.ofReduceBool`, `implemented_by`, `extern`, `unsafe`, `opaque`, `debug.skipKernelTC`, `run_cmd`, `#eval`, or environment-modifying metaprograms; the five `sorry` are in `Challenge.lean` and `comparator/ChallengeK2Reduction.lean`, outside the import closure of `AllEvenOnePlusTwo`; the only custom elaborator, `shardProof%`, returns constants of existing theorems.
- **外部前提 / External premise.** 全体偶数定理除 GRH 外只保留 `SmallEvenPremise`（`[4, 4·10^18)` 上的两素数和），与 README 的说明一致。 Besides GRH, the all-even theorem keeps only `SmallEvenPremise` (binary Goldbach on `[4, 4·10^18)`), as the README states.
- **两处小建议 / Two small suggestions.** `Challenge.lean` 第 55–56 行的注释仍指向旧的 `all_even_one_plus_two_of_premises`，可改为 v2 的两个入口；`SmallEvenPremise` 要求的是两素数和，比 `1 + 2` 所需更强，可以另设一个 `1 + 2` 版的有限前提，便于分段用不同方法支付。 The comment at `Challenge.lean:55–56` still points to the old `all_even_one_plus_two_of_premises`; and since `SmallEvenPremise` asks for binary Goldbach, which is stronger than `1 + 2` needs, a `1 + 2` version of the finite premise would let sub-ranges be discharged by different means.

本节是源码层面的检查，没有逐条复算证书或重推解析估计。 This section is a source-level inspection; the certificates were not recomputed one by one and the analytic estimates were not re-derived.
