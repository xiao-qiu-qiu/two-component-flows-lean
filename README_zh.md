# 四顶点两弧否定两弱连通分量次模流系统的整性与 TDI 推广（Lean 4）

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blue.svg)](https://github.com/leanprover/lean4/releases/tag/v4.36.0)
[![Axioms](https://img.shields.io/badge/Axioms-propext%20%7C%20Classical.choice%20%7C%20Quot.sound-brightgreen.svg)](#核验摘要与-ai-贡献声明)
[![Pure Mathlib](https://img.shields.io/badge/Dependencies-Pure%20Mathlib-informational.svg)](#核验摘要与-ai-贡献声明)
[![License](https://img.shields.io/badge/License-Apache--2.0-lightgrey.svg)](LICENSE)

> [English README](README.md) · [英文论文 PDF (2 页)](paper/two_component_flows_paper.pdf) · [独立核验指南](verify/AGENT_VERIFY_GUIDE.md)

本项目使用 **Lean 4.36.0 + 纯 Mathlib** 无条件形式化并**用 4 顶点 2 弧显式反例直接否定 Abdi–Cornuéjols–Zambelli (*Combinatorica* 44, 2024, §6) 的两弱连通分量次模流推广**：四条有符号割不等式将两条弧流量唯一钉在 $1/2$（有理可行但无整数解，既非整也非 TDI），且在所有“非空无整数解”反例中同时达到最小顶点数 4 与最小弧数 2。

---

## 核心形式化入口

- **5 条顶层原生定理**（`TwoComponentFlows`，零项目自定义常量）：`acz_extension_false`、`counterexample`、`minimum_size`、`sharp_minimum`、`signed_cut`。

---

## 零依赖离线内核复验（无需安装 Mathlib / Lake）

从 **GitHub Release (`v1.0.0`)** 下载无二进制跨平台内核包 `TwoComponentFlows-4.36.0-kernel.zip`（6.76 MB），解压后使用官方 **Lean 4.36.0** 与 Python 3.10+ 运行：

```bash
python -I -B verify/replay.py --bin /path/to/lean-4.36.0/bin
```

预期核验输出（退出码 `0`）：
- `SHA-256 4906a2865608aef239384adb019a72f043963ee48f9c5182ae2526ae770bc15e`（`two-component-flows.jsonl`，42,656,976 字节，6,141 条定理）
- 公理严格限定为 `{Classical.choice, Quot.sound, propext}`
- `Lean default kernel accepts the solution` · `leanchecker exit 0`

---

## 核验摘要与 AI 贡献声明

- **证明语料规模**：7 个纯 Mathlib Lean 4.36.0 模块，零 `sorry`、零自定义公理。
- **AI 贡献声明**：本研究通过人机协作完成。核心数学证明与纯 Mathlib 的 Lean 4 形式化工作**主要由 AI 系统完成**（GPT-6.3-Astra，经由 Dots 与 Codex）；**Gemini 4 Neon**（经由 Antigravity）协助完成独立审计、无二进制跨平台验算包封装、论文排版、双语说明与仓库整理。人类作者负责选题定向、工作流编排、独立复核及学术规范把关，并对公开发布的全部内容负责。
