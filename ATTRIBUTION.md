# Attribution and Upstream Provenance

This repository is released under the MIT License (`LICENSE`) and includes
adaptations of upstream materials under the MIT License and Creative Commons
Attribution 4.0 International License (CC-BY-4.0).

## 1. Upstream Source: Chucheng Xiang (`[Xia2026b]`)

- **Author:** Chucheng Xiang
- **Paper:** *Improved Out-Degree Density Thresholds for the Caccetta–Häggkvist
  Conjecture via Exact-Rational Order-6 Flag Algebra Certificates* (December 1, 2026;
  `doi:10.5281/zenodo.24792731`, `aiXiv:2612.01073`)
- **Repository:** `https://github.com/xccElephant/caccetta-haggkvist-f6`
- **Pinned commit:** `9e7d378a9abc53816c71663adf40506f0a810d36`
- **Upstream Licenses:**
  - Verification scripts (`verify_f6_exact.py`, `independent_audit/*.py`):
    MIT License (`Copyright (c) 2026 Chucheng Xiang`).
  - Paper, basis graph data (`f6_basis_graphs.json.gz`), and exact-rational
    certificates (`cert_f6_monotone_css_0.3387.json.gz`):
    Creative Commons Attribution 4.0 International License (`CC-BY-4.0`,
    `https://creativecommons.org/licenses/by/4.0/`), provided as-is without
    warranties of any kind.
- **No Endorsement:** Chucheng Xiang has not been contacted regarding this
  formalization and does not endorse this repository or its modifications.

### What Was Adapted vs. Newly Synthesized

- **Adapted from `[Xia2026b]`:**
  - The CSS-based order-6 flag-algebra inequality family (43 PSD flag blocks over
    types of size 0, 1, 2, 3, and 4; CSS sink-cone AM-GM inequalities; and
    order-5 shift multipliers).
  - The canonical indexing order of the 6,583 triangle-free simple oriented
    graphs on 6 vertices (`CH96a/BasisF6.lean`, adapted from CC-BY-4.0
    `f6_basis_graphs.json.gz`), whose completeness over all 6-vertex `C₃`-free
    oriented graphs is independently machine-checked inside the Lean kernel
    (`CH96a/Coverage/CovAll.lean`).

- **Newly Synthesized and Modified in This Work (Anders Houlberg, 2026):**
  1. **Compact factored exact-integer certificate (`16933/50000 = 0.33866`):**
     Re-factored all 43 PSD blocks into exact-integer Gram factors `Q = V Vᵀ`
     (37 of 43 blocks compressed to rank ≤ 10; the remaining 6 blocks have
     17–52 columns: `beta44` 17, `wsos_t3_3_fbeta_2to1` 17, `ne44` 20, `t4_28` 43,
     `t4_15` 48, and `t4_23` 52; totaling `16,458` nonzero entries in `V` across
     all 43 blocks, verified in the Lean kernel via Kronecker polynomial
     identities `checkKronChunk`), tightening the certified bound from `0.3387`
     to the exact rational `16933/50000 = 0.33866 < 0.3387 < 0.3390`.
  2. **Pure finite-combinatorial proof without graph limits:**
     Eliminated graph-limit / flag-algebra homomorphism machinery by proving
     the entire contradiction directly on finite graphs via exact uniform
     with-replacement pullback sampling (`CH96a/FinitePullback.lean`),
     elementary `[CSS2008]` (`CH96a/CSS2008.lean`), and finite extremal induced
     subgraph selection with out-neighborhood trimming (`CH96a/Extremal.lean`).
  3. **Clean Lean `v4.36.0` `module`-mode formalization:**
     All 120 Lean source files (`31,193` lines), pure-`Nat` GMP evaluation
     structures (`R8Tree`, `Kronecker`, `GraphCore`, `CertBridge*`), and
     kernel-checked exhaustive `F₆` coverage and evaluation proofs were
     authored directly in Lean `v4.36.0` with Mathlib `v4.36.0` (with
     `CH96a/BasisF6.lean` encoding the CC-BY-4.0 `F₆` basis graph ordering
     and `CH96a/CertData/*` + `CH96a/PSD/*` encoding the newly synthesized
     compact factored certificate within the adapted `[Xia2026b]` inequality
     family; see also `THIRD_PARTY_NOTICES.md`).

## 2. Foundational Mathematical Background

- M. Chudnovsky, P. Seymour, and B. Sullivan, *Cycles in dense digraphs*,
  Combinatorica 28 (2008), 1–18 (`[CSS2008]`, DOI `10.1007/s00493-008-2331-z`,
  `arXiv:math/0702147`, establishing `β(D) ≤ γ(D)` for every finite `C₃`-free simple oriented graph `D`).
- J. Hladký, D. Král', and S. Norin, *Counting flags in triangle-free
  digraphs*, Combinatorica 37 (2017), 49–76 (`[HKN2017]`, DOI
  `10.1007/s00493-015-2662-5`, `arXiv:0908.2791`).
- R. de Joannis de Verclos, *Applications des limites de structures
  combinatoires en géométrie et en théorie des graphes*, Ph.D. thesis,
  Université Grenoble Alpes, 2018 (`[dJdV2018]`, prior unstarred upper bound
  `0.3390`).
- Terence Tao, `teorth/optimizationproblems`, `constants/96a.md`
  (`https://github.com/teorth/optimizationproblems/blob/main/constants/96a.md`),
  which also records stronger unrefereed/starred Python-checked upper bounds
  down to `0.338396*` (`[Tir2026-96a-v2]`).
