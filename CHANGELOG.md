# Changelog

## 2026-12-30T01:26:00Z - Initial public release
- Added `YMZeroSlotOPE.lean` (424 lines, 19,244 bytes, SHA-256 `7353316aaecd800912491973218f58e8b5b4f3a8f9be64679e0d71b56fe3c398`), zero-import Lean `4.37.1` formalization of the finite-rank OPE jet obstruction for zero-field-only violations in `yang-mills-group/YM` `ChallengeSpec.lean` (`arXiv:2612.40437v1`).
- Added `check_ohta_analytic_rank.py` confirming 2D-jet rank `10 > 8` (`m=3`), `13 > 9` (`m=4`), and `14 > 10` (`m=5`) on `G_0(tau, s)`.
- Added `README.md`, `LICENSE` (MIT), `.github/FUNDING.yml`, and `SHA256SUMS.txt`.
- Verification: Lean `4.37.1 -DautoImplicit=false` exit code `0`, `0` errors, `0` warnings, `0` `sorry`/`native_decide`, strictly standard axioms (`[propext, Classical.choice, Quot.sound]` or subsets).
