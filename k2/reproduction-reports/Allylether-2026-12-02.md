# 独立复现报告 / Independent Reproduction Report


## 基本信息 / Metadata

| 项目 / Field | 内容 / Value |
| :--- | :--- |
| **复现者 / Verifier (GitHub Handle)** | `@Allylether` |
| **复现日期 / Date (`YYYY-MM-DD`)** | `2026-12-02` |
| **验证提交 / Commit SHA** | `9ec62da6f397948f98a60e16ab9a62d982e5eaa2` |
| **本地补丁 / Local Patches** | None to source. 运行 quick_verify 时曾临时移开 `reproduction-reports/CarinaNebula18131-2026-11-30.md`（该文件正文含 goldbach，触发脚本对 .md 的禁止词扫描），随后已放回，未改动任何 Lean 或脚本文件。 |
| **操作系统与架构 / OS & Arch** | Linux 7.0.0-38-generic x86_64 |
| **CPU 与内存 / CPU & RAM** | 24 threads / 62 GiB RAM |
| **Lean 工具链版本 / Lean Toolchain** | `leanprover/lean4:v4.36.0` |
| **Mathlib 锁定提交 / Mathlib Pin** | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| **验证目标 / Target Package** | `k2/` (`BuchstabSwitchingK2`, pure-GRH `1 + 2`, v2) |

---

## 1. 工具链版本与校验锁核验 / Toolchain Versions & Checksum Locks

```text
$ git rev-parse HEAD
9ec62da6f397948f98a60e16ab9a62d982e5eaa2

$ lake env lean --version
Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)

$ lake --version
Lake version 5.0.0-src+611c117 (Lean version 4.36.0)

$ python3 --version
Python 3.12.3

$ md5sum -c verification/v2/CHECKSUMS.md5
Challenge.lean: OK
AxiomsCheckK2.lean: OK
BuchstabSwitchingK2/AllEvenOnePlusTwo.lean: OK
lean-toolchain: OK
lake-manifest.json: OK
lakefile.toml: OK
../paper/k2/main.pdf: FAILED
md5sum: WARNING: 1 computed checksum did NOT match

$ sha256sum -c verification/v2/CHECKSUMS.sha256
Challenge.lean: OK
AxiomsCheckK2.lean: OK
BuchstabSwitchingK2/AllEvenOnePlusTwo.lean: OK
lean-toolchain: OK
lake-manifest.json: OK
lakefile.toml: OK
../paper/k2/main.pdf: FAILED
sha256sum: WARNING: 1 computed checksum did NOT match
```

说明：核心代码与工具链锁定文件 6/7 通过；`paper/k2/main.pdf` 与 v2 锁不一致，应为 main 分支在 v2 之后更新了论文 PDF。该文件不参与 Lean 构建与公理检查。

---

## 2. 执行的命令 / Commands Executed

```bash
cd k2
md5sum -c verification/v2/CHECKSUMS.md5
sha256sum -c verification/v2/CHECKSUMS.sha256
lake exe cache get
# Lake 5.0.0-src 的 build 子命令不接受 -j，故按依赖拓扑分批，
# 每批 3 个模块调用一次 lake build：
xargs -a /tmp/buchstab_topo.txt -d '\n' -n 3 lake build
lake build Challenge BuchstabSwitchingK2
lake env lean AxiomsCheckK2.lean
python3 scripts/quick_verify.py
lake env leanchecker -v BuchstabSwitchingK2.AllEvenOnePlusTwo
```

---

## 3. `lake build` 结果与耗时 / `lake build` Result & Wall Time

- **退出码 / Exit code:** `0`
- **构建耗时 / Wall time:** 最终一轮 1h 51m 39s（17:23:08–19:14:47）；全程约 8 小时，含两次 OOM 后重启与并发调整
- **缓存状态 / Cache status:** Mathlib via `lake exe cache get`（9,117 文件，约 7.4 GB）；`k2/` 从零构建
- **峰值内存 / Peak RAM:** 失败轮次 59.1 GiB 内存 + 16.5 GiB 交换；最终 3 路分批约 30 GiB
- **并行度 / Parallelism:** 每个 `lake build` 调用 3 个模块（批处理），非 `-j`

```text
Build completed successfully (21731 jobs).
final rc=0 2026-12-02 19:14:47
```

---

## 4. `AxiomsCheckK2.lean` 与 `#print axioms` 输出 / Axiom & Definitional Alignment Output

```text
$ lake env lean AxiomsCheckK2.lean
'chen_4e18_to_1e1600_pure_grh' depends on axioms: [propext, Classical.choice, Quot.sound]
'chen_4e18_to_1e25000_pure_grh' depends on axioms: [propext, Classical.choice, Quot.sound]
'chen_above_4e18_pure_grh' depends on axioms: [propext, Classical.choice, Quot.sound]
'all_even_one_plus_two_pure_grh' depends on axioms: [propext, Classical.choice, Quot.sound]
'BuchstabSwitchingK2.FiniteSlabs.chen_4e18_to_1e1600_pure_grh' depends on axioms: [propext, Classical.choice, Quot.sound]
'BuchstabSwitchingK2.TailPureGRH.chen_above_1e25000_pure_grh' depends on axioms: [propext, Classical.choice, Quot.sound]
'all_even_one_plus_two' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
```

统计：共 265 条 `depends on axioms` 记录，264 条仅含 `[propext, Classical.choice, Quot.sound]`；`sorryAx` 仅出现在挑战签名 `_root_.all_even_one_plus_two` 上，与 README 说明一致。

---

## 5. `scripts/quick_verify.py` 与 `leanchecker` 输出 / Integrity Audit & Module Replay

```text
$ python3 scripts/quick_verify.py
[1/4] AST ZERO-FLOAT & DECIMAL-TRAP AUDIT: PASS
[2/4] NAMING & PURE-GRH ISOLATION HYGIENE: PASS (0 forbidden terms, 0 B1/B2/plateau symbols)
[3/4] PURE-GRH CERTIFICATE CONSISTENCY: PASS
[4/4] LEAN 4 KERNEL HYGIENE: PASS (6959 Lean files contain zero sorry/admit/axiom/native_decide)

QUICK VERIFICATION SUMMARY: ALL 4 CHECKS PASSED.

$ lake env leanchecker -v BuchstabSwitchingK2.AllEvenOnePlusTwo
replaying BuchstabSwitchingK2.AllEvenOnePlusTwo
exit code: 0
```

说明：quick_verify 首次运行在 [2/4] 报 `Forbidden keyword 'goldbach' found in reproduction-reports/CarinaNebula18131-2026-11-30.md`。该词出现在社区复现报告正文，不在代码中；临时移开该 .md 后 4/4 通过，文件已放回。

---

## 6. 可选：完整导出与独立外部内核检验器输出 / Optional External Export Checkers

- **导出文件 MD5 / Export MD5:** `N/A`
- **导出文件 SHA-256 / Export SHA-256:** `N/A`
- **工具 / Checker(s) used:** `N/A`
- **结果与耗时 / Result & wall time:** `N/A（未运行 leanexport / leanchecker-paranoid / lean4lean / nanoda_bin / comparator）`

```text
N/A
```

---

## 7. 限制与备注 / Limitations & Notes

1. **内存与并发**：Lake 一次调度 24 个 lean 进程时，峰值 59.1 GiB 内存加 16.5 GiB 交换，被内核 OOM killer 终止两次（11:45:53、12:40:43）。改为按 import 拓扑分批、每批 3 个模块后完成。README 所称“24 GB 内存”在本机未能复现，可能与并发度、文件系统（机械盘）有关。
2. **校验锁**：核心文件 6/7 通过，`paper/k2/main.pdf` 与 v2 锁不一致。若需完全对齐 v2，可检出 `c47c50856b` 后再复现。
3. **quick_verify 的 .md 扫描**：命名检查覆盖 `.md`，社区报告中的 `goldbach` 会造成误报；建议脚本将 `reproduction-reports/` 排除，或复现时按本报告方式处理。
4. **时间**：全程约 8 小时，其中构建重试与并发调整占多数；纯编译的有效时间约 4–5 小时。
5. **未覆盖**：未运行完整导出（5.66 GB）与外部检查器；本次结论止于 Lean 内核与仓库自带脚本。

---

# English Version

## Metadata

| Field | Value |
| :--- | :--- |
| **Verifier (GitHub Handle)** | `@Allylether` |
| **Date** | `2026-12-02` |
| **Commit SHA** | `9ec62da6f397948f98a60e16ab9a62d982e5eaa2` |
| **Local Patches** | None to source. The community report `CarinaNebula18131-2026-11-30.md` was temporarily moved during quick_verify (its text contains "goldbach" and triggers the .md keyword scan), then restored. |
| **OS & Arch** | Linux 7.0.0-38-generic x86_64 |
| **CPU & RAM** | 24 threads / 62 GiB RAM |
| **Lean Toolchain** | `leanprover/lean4:v4.36.0` |
| **Mathlib Pin** | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| **Target Package** | `k2/` (`BuchstabSwitchingK2`, pure-GRH `1 + 2`, v2) |

## 1. Toolchain Versions and Checksum Locks

```text
$ git rev-parse HEAD
9ec62da6f397948f98a60e16ab9a62d982e5eaa2

$ lake env lean --version
Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)

$ lake --version
Lake version 5.0.0-src+611c117 (Lean version 4.36.0)

$ python3 --version
Python 3.12.3

$ md5sum -c verification/v2/CHECKSUMS.md5
Challenge.lean: OK
AxiomsCheckK2.lean: OK
BuchstabSwitchingK2/AllEvenOnePlusTwo.lean: OK
lean-toolchain: OK
lake-manifest.json: OK
lakefile.toml: OK
../paper/k2/main.pdf: FAILED
md5sum: WARNING: 1 computed checksum did NOT match

$ sha256sum -c verification/v2/CHECKSUMS.sha256
Challenge.lean: OK
AxiomsCheckK2.lean: OK
BuchstabSwitchingK2/AllEvenOnePlusTwo.lean: OK
lean-toolchain: OK
lake-manifest.json: OK
lakefile.toml: OK
../paper/k2/main.pdf: FAILED
sha256sum: WARNING: 1 computed checksum did NOT match
```

Six of seven locked files pass. The paper PDF differs from the v2 lock, most likely because the main branch updated it after v2. It plays no role in the Lean build or the axiom check.

## 2. Commands Executed

```bash
cd k2
md5sum -c verification/v2/CHECKSUMS.md5
sha256sum -c verification/v2/CHECKSUMS.sha256
lake exe cache get
# Lake 5.0.0-src does not accept -j on build, so the build was batched
# in import-topology order, three modules per invocation:
xargs -a /tmp/buchstab_topo.txt -d '\n' -n 3 lake build
lake build Challenge BuchstabSwitchingK2
lake env lean AxiomsCheckK2.lean
python3 scripts/quick_verify.py
lake env leanchecker -v BuchstabSwitchingK2.AllEvenOnePlusTwo
```

## 3. Build Result and Wall Time

- Exit code: 0; final pass 1h 51m 39s (17:23:08–19:14:47)
- About 8 hours end-to-end, including two OOM restarts and parallelism tuning
- Cache: Mathlib via `lake exe cache get` (9,117 files, about 7.4 GB); `k2/` built from scratch
- Peak RAM: 59.1 GiB plus 16.5 GiB swap in the failed runs; about 30 GiB with the final three-module batching
- Parallelism: three modules per `lake build` invocation, not `-j`

```text
Build completed successfully (21731 jobs).
final rc=0 2026-12-02 19:14:47
```

## 4. Axiom Check

```text
$ lake env lean AxiomsCheckK2.lean
'chen_4e18_to_1e1600_pure_grh' depends on axioms: [propext, Classical.choice, Quot.sound]
'chen_4e18_to_1e25000_pure_grh' depends on axioms: [propext, Classical.choice, Quot.sound]
'chen_above_4e18_pure_grh' depends on axioms: [propext, Classical.choice, Quot.sound]
'all_even_one_plus_two_pure_grh' depends on axioms: [propext, Classical.choice, Quot.sound]
'BuchstabSwitchingK2.FiniteSlabs.chen_4e18_to_1e1600_pure_grh' depends on axioms: [propext, Classical.choice, Quot.sound]
'BuchstabSwitchingK2.TailPureGRH.chen_above_1e25000_pure_grh' depends on axioms: [propext, Classical.choice, Quot.sound]
'all_even_one_plus_two' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]
```

265 records in total; 264 contain only the three standard axioms. `sorryAx` appears only on the challenge signature `_root_.all_even_one_plus_two`, as the README states.

## 5. quick_verify and leanchecker

```text
$ python3 scripts/quick_verify.py
[1/4] AST ZERO-FLOAT & DECIMAL-TRAP AUDIT: PASS
[2/4] NAMING & PURE-GRH ISOLATION HYGIENE: PASS (0 forbidden terms, 0 B1/B2/plateau symbols)
[3/4] PURE-GRH CERTIFICATE CONSISTENCY: PASS
[4/4] LEAN 4 KERNEL HYGIENE: PASS (6959 Lean files contain zero sorry/admit/axiom/native_decide)

QUICK VERIFICATION SUMMARY: ALL 4 CHECKS PASSED.

$ lake env leanchecker -v BuchstabSwitchingK2.AllEvenOnePlusTwo
replaying BuchstabSwitchingK2.AllEvenOnePlusTwo
exit code: 0
```

On the first run, quick_verify failed at [2/4] because "goldbach" appears in the community report `CarinaNebula18131-2026-11-30.md`. It is not in the code; with that markdown temporarily moved aside, all four checks passed, and it was restored afterwards.

## 6. Optional External Checkers

`leanexport`, `leanchecker-paranoid`, `lean4lean`, `nanoda_bin` and `comparator` were not run.

- Export MD5: N/A
- Export SHA-256: N/A
- Checker(s): N/A
- Result and wall time: N/A

## 7. Limitations and Notes

1. Memory and parallelism: with 24 concurrent lean processes, peak memory reached 59.1 GiB plus 16.5 GiB of swap and the unit was OOM-killed twice (11:45:53, 12:40:43). The build completed only after switching to import-topology batching with three modules per invocation. The 24 GB figure in the README was not reproducible here, possibly due to concurrency and the mechanical disk.
2. Checksum locks: six of seven files pass; the paper PDF differs from the v2 lock. For exact v2 alignment, check out `c47c50856b` first.
3. quick_verify .md scan: the naming check also scans `.md` files, so "goldbach" in a community report causes a false positive; the script should exclude `reproduction-reports/`.
4. Time: about 8 hours end-to-end, with roughly 4–5 hours of actual compilation.
5. Not covered: the 5.66 GB export and external checkers were not run; conclusions stop at the Lean kernel and the repository's own scripts.