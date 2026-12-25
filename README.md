# CH96a: Machine-Checked Sub-0.3387 Upper Bound on the Caccetta–Häggkvist Constant (`96a`)

A machine-checked Lean `v4.36.0` / Mathlib `v4.36.0` formalization proving the
exact rational upper bound

$$C_{96} \le \frac{16933}{50000} = 0.33866 < 0.3387 < 0.3390$$

for the Caccetta–Häggkvist directed triangle constant (`constants/96a.md` in
Terence Tao's `teorth/optimizationproblems` database), together with the
non-vacuity lower bound $\frac{1}{3} \le C_{96}$ via circulant oriented graphs.
This improves on the prior unstarred upper bound `0.3390` (`[dJdV2018]`) in
`constants/96a.md` (note that `constants/96a.md` also lists stronger unrefereed
starred Python-checked bounds down to `0.338396*` using `[CKLS2015]`).

## Main Theorems (`Challenge.lean` / `Solution.lean`)

- `CH96a.exists_directed_triangle`: Every nonempty finite simple oriented graph
  on `Fin n` (`0 < n`, `∀ u v, E u v → ¬ E v u`) with every out-degree at least
  `(16933 / 50000 : ℝ) * n` contains a directed 3-cycle `u → v → w → u`.
- `CH96a.C96_le`: `C96 ≤ 16933 / 50000`.
- `CH96a.C96_lt_3387`: `C96 < 3387 / 10000` (strictly below `0.3387` and the
  prior unstarred `0.3390` of `[dJdV2018]`).
- `CH96a.one_third_le_C96`: `1 / 3 ≤ C96`.

## Proof Architecture

1. **Elementary `[CSS2008]` & Extremal Regular Reduction (`CH96a/CSS2008.lean`, `CH96a/Extremal.lean`):**
   - Proves the Chudnovsky–Seymour–Sullivan theorem `β(D) ≤ γ(D)` for every
     finite `C₃`-free simple oriented graph `D` (where `β(D)`
     is the minimum number of arcs whose removal makes `D` acyclic and `γ(D)` is
     the number of non-adjacent vertex pairs in `D`) purely combinatorially in
     Lean `v4.36.0`.
   - Selects an induced subgraph maximizing `δ⁺(S)/|S|` and trims
     out-neighborhoods to obtain a finite `d`-out-regular `C₃`-free oriented
     graph on `m ≥ 1` vertices satisfying `50000 * d ≥ 16933 * m`; maximality
     also controls the minimum internal out-degree of every nonempty vertex
     subset after trimming (`∃ x ∈ Y, m · deg⁺_Y(x) ≤ d · |Y|`), supplying the
     sign of the extremal-induction family of certificate terms.
2. **Exact Finite With-Replacement Pullback (`CH96a/FinitePullback.lean`, `CH96a/MainCore.lean`):**
   - Evaluates the symmetrized order-6 certificate polynomial directly by
     averaging over all `m^6` ordered 6-tuples of vertices (no graph limits or
     Razborov flag homomorphisms required).
   - Shows that the exact sum over all `m^6` tuples is `≥ 0`
     (`CH96a/CertBridgeNonneg*.lean`) by combining 43 PSD Gram blocks (`Q = V Vᵀ`),
     CSS sink AM-GM cones, and extremal-induction inequalities powered by the
     induced-subgraph maximality property, while matching the exact per-6-graph evaluator
     (`CH96a/CertBridgeEval1..3.lean`).
3. **Kernel-Checked Exhaustive `F₆` Coverage & Certificate (`CH96a/Coverage/*`, `CH96a/PSD/*`, `CH96a/CertData/*`):**
   - Pure-`Nat` GMP kernel evaluation (`R8Tree`, `Kronecker`, `GraphCore`): zero
     `sorry` outside `Challenge.lean`, zero `native_decide`/`ofReduceBool`/`Float`,
     only standard axioms `[propext, Classical.choice, Quot.sound]`.
   - Certifies `exists_iso_F6` (every `C₃`-free 6-vertex oriented graph is
     isomorphic to one of the 6,583 basis graphs), all 43 factored PSD blocks
     (`16,458` nonzero entries in `V`), all 317 `F₅` tables, and strict negativity
     on all 6,583 `F₆` basis graphs.

## Build & Verification

```bash
lake --wfail build CH96a Solution
```

External pre-submission multi-kernel verification (`leanchecker --fresh`,
`nanoda_bin`, `con-ron --verified`, `lake comparator`, an external
`Fidelity.lean` equivalence/non-vacuity check, and 6 adversarial negative
controls) is conducted via a separate verification harness outside this Lean
repository.

## License & Attribution

Released under the MIT License (`LICENSE`). Adapts the CSS-based order-6
flag-algebra inequality family and `F₆` basis indexing (`CH96a/BasisF6.lean`)
from Chucheng Xiang (`[Xia2026b]`, `xccElephant/caccetta-haggkvist-f6`, commit
`9e7d378a9abc53816c71663adf40506f0a810d36`, MIT verification scripts and
CC-BY-4.0 certificate/basis data); see `THIRD_PARTY_NOTICES.md` and `ATTRIBUTION.md` for complete provenance
and modification details.

## AI-Assisted Research & Verification Disclosure

This work was conducted by **Anders Houlberg** (Research Lead, Ainders Math Lab, Copenhagen, Denmark) using Ainders Math Lab's AI-assisted mathematical research and formal-verification workflow, covering literature analysis, search-heuristic engineering, formalization, code synthesis, and independent multi-model adversarial review. Every mathematical claim and certificate in this repository is independently machine-checked by formal proof kernels and/or deterministic external verifiers, and the human author takes full responsibility for the release.
