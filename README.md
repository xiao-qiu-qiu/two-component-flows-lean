# Two Weak Components Suffice for Nonintegrality of Intersecting Submodular Flow Systems (Lean 4)

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blue.svg)](https://github.com/leanprover/lean4/releases/tag/v4.36.0)
[![Axioms](https://img.shields.io/badge/Axioms-propext%20%7C%20Classical.choice%20%7C%20Quot.sound-brightgreen.svg)](#verification-summary)
[![Pure Mathlib](https://img.shields.io/badge/Dependencies-Pure%20Mathlib-informational.svg)](#verification-summary)
[![License](https://img.shields.io/badge/License-Apache--2.0-lightgrey.svg)](LICENSE)

> [中文说明 (README_zh.md)](README_zh.md) · [English Paper PDF (2 pages)](paper/two_component_flows_paper.pdf) · [Verification Guide](verify/AGENT_VERIFY_GUIDE.md)

An unconditional, **pure-Mathlib Lean 4.36.0** formalization and one-page proof **refuting the two-weak-component extension asked in Section 6 of Abdi–Cornuéjols–Zambelli** (*Combinatorica* 44, 2024, p. 1086, `10.1007/s00493-024-00108-0`): on a 4-vertex, 2-arc digraph with two weak components, four signed cut inequalities pin both arc flows uniquely to $1/2$ (nonempty rational polytope with no integral solution, hence neither integral nor TDI), and this example simultaneously attains the strict minimum number of vertices (4) and arcs (2).

---

## Main Formalized Targets

- **5 verified native targets** (`TwoComponentFlows`, zero custom project constants): `acz_extension_false`, `counterexample`, `minimum_size`, `sharp_minimum`, `signed_cut`.

---

## Offline Kernel Replay (Zero Mathlib / Lake Needed)

Download the binary-free cross-platform kernel bundle `TwoComponentFlows-4.36.0-kernel.zip` (6.76 MB) from **GitHub Release (`v1.0.0`)**, unzip it, and run with official **Lean 4.36.0** (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) and Python 3.10+:

```bash
python -I -B verify/replay.py --bin /path/to/lean-4.36.0/bin
```

Expected verified output (exit code `0`):
- `SHA-256 4906a2865608aef239384adb019a72f043963ee48f9c5182ae2526ae770bc15e` (`two-component-flows.jsonl`, 42,656,976 bytes, 6,141 theorem entries)
- Axioms strictly `{Classical.choice, Quot.sound, propext}`
- `Lean default kernel accepts the solution` · `leanchecker exit 0`

---

## Verification Summary & AI Contribution Statement

- **Proof corpus**: 7 pure-Mathlib Lean 4.36.0 modules, zero `sorry`, zero custom axioms.
- **AI Contribution Statement**: This work was conducted through human–AI collaboration. The mathematical proofs and Lean 4 formalization were developed **primarily by AI systems** (GPT-6.3-Astra via Dots and Codex) purely over Mathlib. **Gemini 4 Neon** (via Antigravity) assisted with independent auditing, binary-free cross-platform verification-kit packaging, manuscript editing, bilingual documentation, and repository setup. The human author directed problem selection, workflow orchestration, independent verification, and academic integrity review, and assumes responsibility for the published results.
