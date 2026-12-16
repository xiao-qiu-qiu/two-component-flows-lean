# Independent Verification Guide — Two Weak Components Suffice for Nonintegrality of Intersecting Submodular Flow Systems (Lean 4)

## Fast-Track Offline Kernel Replay (Zero Mathlib / Lake Needed)

1. Install official **Lean 4.36.0** (`commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) and **Python 3.10+**.
2. Download and unzip `TwoComponentFlows-4.36.0-kernel.zip` (6.76 MB, SHA-256 `1c4bf7279cb0678831594603837eecd2748dfafae5de7cb0c043f7f444d95e78`).
3. Run from the extracted root directory:

```bash
python -I -B verify/replay.py --bin /path/to/lean-4.36.0/bin
```

### Expected Output (Exit Code `0`)
- `SHA-256 4906a2865608aef239384adb019a72f043963ee48f9c5182ae2526ae770bc15e` (`two-component-flows.jsonl`, 42,656,976 bytes, 6,141 theorem entries)
- **5 verified native targets** (`TwoComponentFlows`, zero custom project constants): `acz_extension_false`, `counterexample`, `minimum_size`, `sharp_minimum`, `signed_cut`.
- `Axioms Classical.choice, Quot.sound, propext` · `Lean default kernel accepts the solution` · `leanchecker exit 0`
