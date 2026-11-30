# Windows 局部复现报告 / Partial Windows Reproduction Report

本报告记录源码完整性检查、有限验证及前提定义模块的局部复现。完整的
`BuchstabSwitchingK2.AllEvenOnePlusTwo` 证明链未在本次运行中重建或重放，
因此本报告不构成顶层定理的完整独立验收。

## 基本信息 / Metadata

| Field | Value |
| :--- | :--- |
| Verifier | `@AaronZhu-dev` |
| Date | `2026-11-30` |
| Verified commit | `ea6997f5cf977e0df64c56f74587603fff5afe68` |
| Proof source changes | None; tracked source matches the commit |
| OS / architecture | Windows 11 build 26200 / x86-64 |
| CPU | Intel Core Ultra 5 225H, 14 logical processors |
| Physical RAM | 31.50 GiB reported by `GlobalMemoryStatusEx`; 11.79 GiB available at the initial observation |
| Lean | `v4.36.0`, `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` |
| Lake | `5.0.0-src+611c117` |
| Python | `3.12.10` |
| Mathlib pin | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| Cache | Existing official Mathlib/dependency cache; fresh project build artifacts |

所有 9 个 manifest 包的 Git HEAD 均与锁定 rev 一致。通过 Windows junction
复用已有 `.lake/packages`；没有执行 `lake update`。本次构建使用了 Mathlib
预编译对象，没有重新核验全部 Mathlib 源码。

## 结果范围 / Results and Scope

| Check | Result | Wall time |
| :--- | :--- | ---: |
| Seven MD5 locks and seven SHA-256 locks | PASS after restoring LF checkout bytes | 0.063 s |
| `scripts/quick_verify.py` | All four checks PASS; 6,959 Lean files scanned by the script | 14.188 s |
| `Core.MultiplicativeOmega:olean` | Source build PASS | 17.718 s |
| `Challenge:olean` and `External.CitedPremisesK2:olean` | Source build PASS; local import closure of the latter is 30 modules | 312.172 s |
| Scoped definition/axiom audit below | PASS | 23.891 s |
| `leanchecker -v BuchstabSwitchingK2.External.CitedPremisesK2` | PASS, exit 0 | 47.0 s |
| `lake build Challenge BuchstabSwitchingK2` | Full library build not run | — |
| Full `AxiomsCheckK2.lean` | Not run | — |
| Top-level `AllEvenOnePlusTwo` module replay | Not run | — |
| Full theorem export and external export checkers | Not run | — |

`Challenge.lean` 构建时按设计出现一条 `declaration uses sorry` 警告；它是独立的
挑战签名。下面的检查只使用其定义，没有使用该占位定理。已检查的实际定理
公理清单没有 `sorryAx`，只出现标准 Lean 公理；六处 `Iff.rfl` 对齐检查全部通过。
这里的 module replay 结论仅针对所列模块，不代表整个顶层依赖闭包已独立重放。

## Windows 复现细节 / Reproduction Findings

### 1. LF 与校验锁

初次 Windows checkout 将六个受锁定文本文件转成 CRLF，导致它们的 MD5 和
SHA-256 不匹配；PDF 两项校验一直通过。将工作区文本恢复为提交中的 LF 字节后，
全部 14 项校验通过，`git diff` 无证明源码改动。未修改校验锁。

建议在首次 checkout 前使用仓库局部的 `core.autocrlf=false`，再按字节核验。
已有 CRLF 工作区应先保存本地修改，然后恢复 Git 中的原始文本字节。
本次使用 Python 标准库执行以下校验（从 `k2/` 运行）：

```python
import hashlib
from pathlib import Path
import sys

ok = True
for algorithm in ('md5', 'sha256'):
    lock = Path('verification/v2') / ('CHECKSUMS.' + algorithm)
    count = 0
    for line in lock.read_text(encoding='utf-8').splitlines():
        if not line.strip() or line.startswith('#'):
            continue
        expected, name = line.split(None, 1)
        name = name.lstrip('* ')
        actual = hashlib.new(algorithm, Path(name).read_bytes()).hexdigest()
        matched = actual == expected
        ok = ok and matched
        count += 1
        print(algorithm, name, 'PASS' if matched else 'FAIL')
    print(algorithm, count, 'entries checked')
sys.exit(0 if ok else 1)
```

```text
md5 Challenge.lean PASS
md5 AxiomsCheckK2.lean PASS
md5 BuchstabSwitchingK2/AllEvenOnePlusTwo.lean PASS
md5 lean-toolchain PASS
md5 lake-manifest.json PASS
md5 lakefile.toml PASS
md5 ../paper/k2/main.pdf PASS
md5 7 entries checked
sha256 Challenge.lean PASS
sha256 AxiomsCheckK2.lean PASS
sha256 BuchstabSwitchingK2/AllEvenOnePlusTwo.lean PASS
sha256 lean-toolchain PASS
sha256 lake-manifest.json PASS
sha256 lakefile.toml PASS
sha256 ../paper/k2/main.pdf PASS
sha256 7 entries checked
```

### 2. 文档中的 Lake `-j` 参数

在锁定工具链的实际 `lake.exe` 上执行指南建议的：

```text
lake build -j 2 Challenge BuchstabSwitchingK2
```

立即退出 `1`，输出：

```text
error: unknown short option '-j'
```

这发生在证明编译开始之前，不是 Lean 证明错误。`lake build --help` 也未列出
这个选项。后续局部构建移除了 `-j`，设置 `$env:LEAN_NUM_THREADS='2'`，并直接
调用锁定工具链目录中的 `lake.exe`，绕开会尝试联网自更新的 elan shim。
构建期间观察到两个并发 Lean 进程；未测得严格的总进程峰值或峰值内存。

### 3. 实际构建命令及摘要

```powershell
$tcBin = Join-Path $env:USERPROFILE '.elan/toolchains/leanprover--lean4---v4.36.0/bin'
$env:PATH = "$tcBin;$env:PATH"
$env:LEAN_NUM_THREADS = '2'
& "$tcBin/lake.exe" env lean --version
& "$tcBin/lake.exe" build +BuchstabSwitchingK2.Core.MultiplicativeOmega:olean
& "$tcBin/lake.exe" build +Challenge:olean +BuchstabSwitchingK2.External.CitedPremisesK2:olean
python scripts/quick_verify.py
& "$tcBin/lake.exe" env leanchecker -v BuchstabSwitchingK2.External.CitedPremisesK2
```

```text
Lean (version 4.36.0, x86_64-w64-windows-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)
Lake version 5.0.0-src+611c117 (Lean version 4.36.0)

✔ [8187/8211] Built BuchstabSwitchingK2.Sieve.ChenSwitching (15s)
⚠ [8189/8211] Built BuchstabSwitchingK2.External.SmoothedBilinearDispersion (21s)
✔ [8190/8211] Built BuchstabSwitchingK2.Sieve.WeightedQuadraticSwitching (20s)
✔ [8191/8211] Built BuchstabSwitchingK2.External.LinearSieve.AsymptoticRayEnclosure (18s)
✔ [8193/8211] Built BuchstabSwitchingK2.External.MultiplicativeBounds.SlabSieveEnclosure (18s)
⚠ [8197/8211] Built BuchstabSwitchingK2.Sieve.WeightedSmoothedSwitching (18s)
✔ [8199/8211] Built BuchstabSwitchingK2.External.Bridge (18s)
✔ [8201/8211] Built BuchstabSwitchingK2.Sieve.KuhnRichertNonSwitching (19s)
ℹ [8203/8211] Built BuchstabSwitchingK2.Main (19s)
✔ [8205/8211] Built BuchstabSwitchingK2.Sieve.RealToRatBridge (18s)
✔ [8207/8211] Built BuchstabSwitchingK2.External.TranscendentSmoothBridgeK2 (19s)
⚠ [8209/8211] Built BuchstabSwitchingK2.External.KernelSieveAssemblyK2 (27s)
✔ [8211/8211] Built BuchstabSwitchingK2.External.CitedPremisesK2 (24s)
Build completed successfully (8211 jobs).

replaying BuchstabSwitchingK2.External.CitedPremisesK2
```

局部构建除预期的挑战签名警告外，还有弃用名称警告；退出码为 `0`。
计时包含 Lake 启动及缓存检查，不应等同于纯内核时间。

## 定义对齐与有限验证 / Scoped Audit

从 `k2/` 使用 `lake env lean --root=<audit-directory> <audit-directory>/ScopedAudit.lean`
执行下列独立文件，退出码 `0`。这重查了五个核心谓词及 upstream 缩写的
定义同一性，并列出已构建模块中有限验证及三个 GRH 归约定理的公理依赖。

```lean
import BuchstabSwitchingK2.External.CitedPremisesK2
import Challenge

theorem scoped_allEven_agrees (K : ℕ) :
    BuchstabSwitchingK2.AllEvenPrimePlusAlmostPrime K ↔
      _root_.AllEvenPrimePlusAlmostPrime K := Iff.rfl

theorem scoped_nonvanishing_agrees :
    BuchstabSwitchingK2.External.DirichletLNonvanishingRightOfHalf ↔
      _root_.DirichletLNonvanishingRightOfHalf := Iff.rfl

theorem scoped_upstream_agrees :
    BuchstabSwitchingK2.CitedPremises.UpstreamGRHPremise ↔
      _root_.DirichletLNonvanishingRightOfHalf := Iff.rfl

theorem scoped_all_characters_agrees :
    BuchstabSwitchingK2.CitedPremises.DirichletLZerosOnLine ↔
      _root_.DirichletLZerosOnLine := Iff.rfl

theorem scoped_primitive_characters_agrees :
    BuchstabSwitchingK2.CitedPremises.PrimitiveDirichletLZerosOnLine ↔
      _root_.PrimitiveDirichletLZerosOnLine := Iff.rfl

theorem scoped_zeta_agrees :
    BuchstabSwitchingK2.CitedPremises.RiemannZetaZerosOnLine ↔
      _root_.RiemannZetaZerosOnLine := Iff.rfl

#print axioms scoped_allEven_agrees
#print axioms scoped_nonvanishing_agrees
#print axioms scoped_upstream_agrees
#print axioms scoped_all_characters_agrees
#print axioms scoped_primitive_characters_agrees
#print axioms scoped_zeta_agrees
#check BuchstabSwitchingK2.CitedPremises.smallEven_below_200
#print axioms BuchstabSwitchingK2.CitedPremises.smallEven_below_200
#print axioms BuchstabSwitchingK2.CitedPremises.upstreamGRH_iff_dirichletLZerosOnLine
#print axioms BuchstabSwitchingK2.CitedPremises.upstreamGRH_iff_primitiveDirichletLZerosOnLine
#print axioms BuchstabSwitchingK2.CitedPremises.upstreamGRH_imp_riemannZetaZerosOnLine
```

```text
'scoped_allEven_agrees' depends on axioms: [propext, Classical.choice, Quot.sound]
'scoped_nonvanishing_agrees' depends on axioms: [propext, Classical.choice, Quot.sound]
'scoped_upstream_agrees' depends on axioms: [propext, Classical.choice, Quot.sound]
'scoped_all_characters_agrees' depends on axioms: [propext, Classical.choice, Quot.sound]
'scoped_primitive_characters_agrees' depends on axioms: [propext, Classical.choice, Quot.sound]
'scoped_zeta_agrees' depends on axioms: [propext, Classical.choice, Quot.sound]
BuchstabSwitchingK2.CitedPremises.smallEven_below_200 : BuchstabSwitchingK2.CitedPremises.SmallEvenRangePremise 4 200
'BuchstabSwitchingK2.CitedPremises.smallEven_below_200' depends on axioms: [propext, Classical.choice, Quot.sound]
'BuchstabSwitchingK2.CitedPremises.upstreamGRH_iff_dirichletLZerosOnLine' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'BuchstabSwitchingK2.CitedPremises.upstreamGRH_iff_primitiveDirichletLZerosOnLine' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'BuchstabSwitchingK2.CitedPremises.upstreamGRH_imp_riemannZetaZerosOnLine' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## 完整性脚本输出 / Integrity Audit Output

```text
[1/4] AST ZERO-FLOAT & DECIMAL-TRAP AUDIT
  PASS scripts\certify_pure_grh_1p2.py: ZERO_FLOAT_LEAKS=[]
  PASS scripts\quick_verify.py: ZERO_FLOAT_LEAKS=[]
  PASS scripts\sieve_core\__init__.py: ZERO_FLOAT_LEAKS=[]
  PASS scripts\sieve_core\constants.py: ZERO_FLOAT_LEAKS=[]
  PASS scripts\sieve_core\interval.py: ZERO_FLOAT_LEAKS=[]
  PASS Decimal Inexact/Rounded traps armed, Iv.sqrt outward check on [2, 200)
[2/4] NAMING & PURE-GRH ISOLATION HYGIENE: PASS (0 forbidden terms, 0 B1/B2/plateau symbols)
[3/4] PURE-GRH CERTIFICATE CONSISTENCY: PASS (Bochner-Sqfree premise-free quad 10^287 net=+0.001138, Bochner premise-free quad 10^301 net=+0.004041, PolySpline premise-free quad 10^478 net=+0.004049, Parzen quad 10^316 net=+0.001251, Sharp 10^1668)
[4/4] LEAN 4 KERNEL HYGIENE
  PASS 6959 Lean files contain zero sorry/admit/axiom/native_decide

QUICK VERIFICATION SUMMARY: ALL 4 CHECKS PASSED.
```

## 限制与数学前提 / Limitations and Mathematical Premises

`chen_above_4e18_pure_grh` 的类型以 Dirichlet GRH 为显式假设；
`all_even_one_plus_two_pure_grh` 还以 `External.SmallEvenPremise` 为显式假设。
本次核验的 `smallEven_below_200` 仅覆盖 `[4, 200)`，没有核验
`[200, 4 * 10^18)` 的完整有限计算，也没有证明 GRH。

本次静态读取主入口的本地依赖闭包为 6,748 个模块，源码约 591,654 行。
没有用维护者缓存运行的耗时推断本机冷构建耗时；未发生本机 OOM，亦未测得
完整重建需要的时间。本报告将全链编译、公理审计与顶层内核回放明确留为未完成。
