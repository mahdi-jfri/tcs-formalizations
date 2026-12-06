# Vendored sources

This directory contains the Apache-2.0 source snapshot of Complexitylib:

- **295 Complexitylib modules** from
  `add0aca8ee0d71e68969f2cb45cf91554a50f787`: QBF syntax, actual machine/time/space
  definitions, `P`, `FP`, `NP`, `PH`, `#P`, `GapP`, `IP`, `PSPACE`, oracle
  machines, affine hashing, witness and guessing machines, the Mathlib `TM0`
  interop, runtime closure proofs, and the complete imported proof of
  `IP_subset_PSPACE`. IPPSPACE imports 238 of these modules, Toda 193 and PCP
  116; 175 are shared by IPPSPACE and Toda, and 39 are used only by PCP.
  283 files are unchanged; the 12 files listed in [UPSTREAM.json](UPSTREAM.json)
  with `changes != "none"` carry small compatibility fixes for Lean `v4.36.0`,
  Mathlib `v4.36.0`, and CSLib `22b3963` (each records both its original
  `upstream_sha256` and its current `sha256`).
- **CSLib is no longer vendored here.** It is now required directly as the Lake
  dependency `cslib` at `22b39634cb3dc80d829683ad1f65c5680b722309`
  (`https://github.com/leanprover/cslib`).

Original copyright, author headers, and module names are preserved.
See [LICENSE](LICENSE) (Complexitylib), [UPSTREAM.json](UPSTREAM.json), the
[IPPSPACE upstream notes](../docs/ip-pspace/UPSTREAM.md), the
[Toda foundations audit](../docs/toda/FOUNDATIONS.md), and the
[PCP guide](../docs/pcp/README.md) for attribution, exact inventories,
retrieval provenance, and checksums. Run `python3 scripts/check-upstream.py`
from the repository root to verify every checksum, require `upstream_sha256`
and a change note on every modified file, and reject missing, duplicate, or
unrecorded Lean files.

The snapshot covers the dependencies of the final theorems, without claiming
compatibility of the entire upstream repository. No neighboring cache or
temporary checkout is needed by the build.

Do not add new proofs to `vendor/`. New proofs belong in `IPPSPACE/`, `Toda/`
or `PCP/`. Each component's axiom audit covers every declaration originating in
all imported Complexitylib and CSLib modules, including private and generated
declarations.
