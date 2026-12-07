# Girth-Dependent Lower Bounds on Degree-3 Vertices in 3-Core-Critical Graphs

Companion Lean 4 formalization, finite witnesses, and computational checks for *"Girth-Dependent Lower Bounds on Degree-3 Vertices in 3-Core-Critical Graphs"* by Aryan Doshi.

## Summary

A finite simple graph $G$ with $\delta(G) \ge 3$ is **3-core-critical** if no proper nonempty subgraph of $G$ has minimum degree at least 3. Writing $L = \{v \in V(G) : \deg(v) = 3\}$, $H = \{v \in V(G) : \deg(v) \ge 4\}$, $h = |H|$, and $\delta' = \sum_{v \in H}(\deg(v) - 4)$, every 3-core-critical graph on $n$ vertices with girth at least $g \ge 3$ satisfies:

$$(g + 1)|L| \ge (g - 1)(4h + \delta'), \qquad |L| \ge \frac{4(g - 1)}{5g - 3}\,n, \qquad h \le \frac{g + 1}{5g - 3}\,n.$$

For the Erdos-Gyarfas Conjecture restricted to triangle-free graphs ($g \ge 5$) and bipartite graphs ($g \ge 6$), any minimal counterexample in those classes would satisfy $|L| \ge \frac{8}{11}n$ and $|L| \ge \frac{20}{27}n$.

## Repository Layout

```text
3-core-critical-girth/
├── .github/workflows/verify.yml
├── ancillary/
│   ├── SHA256SUMS.txt
│   ├── verify_witnesses.py
│   ├── verify_witnesses_nx.py
│   ├── witness_g5_n264.g6
│   ├── witness_bip_g6_n432.g6
│   ├── witness_pg23_n78.g6
│   └── witness_gq33_n240.g6
├── lean4/
│   ├── lakefile.toml
│   ├── lean-toolchain
│   ├── lake-manifest.json
│   ├── AxiomCheck.lean
│   ├── C3Theorem1.lean
│   └── C3Theorem1/
│       ├── Stage1Criticality.lean
│       ├── Stage2Components.lean
│       ├── Stage3HubLemma.lean
│       ├── Stage4Theorem1.lean
│       ├── Stage5MinimalCounterexamples.lean
│       └── Stage6StatementAudit.lean
└── fuzz/
    ├── fuzz_audit.py
    └── fuzz_audit_results.json
```

## 1. Verify the Ancillary Witnesses

The primary verifier uses the Python standard library only and runs in under 1 second (it writes a local `witness_verification_report.json` summary that is ignored by git and not included in `SHA256SUMS.txt`):

```bash
cd ancillary
sha256sum -c SHA256SUMS.txt
python verify_witnesses.py
```

An independent cross-check verifier uses NetworkX (`from_graph6_bytes`, `k_core`, `girth`, `is_bipartite`, and `simple_cycles(..., length_bound=8)`):

```bash
cd ancillary
pip install "networkx>=3.3"
python verify_witnesses_nx.py
```

| File | Class | n | m | h | L-count | Girth | C4, C8 | Theorem 1 Slack | Verified Power-of-2 Cycles |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| `witness_g5_n264.g6` | 3-core-critical | 264 | 432 | 72 | 192 | 5 | 0, 0 | 0 | 16, 32, 64, 128 |
| `witness_bip_g6_n432.g6` | Bipartite 3-core-critical | 432 | 704 | 112 | 320 | 6 | 0, 0 | 0 | 16, 32, 64, 128, 256 |
| `witness_pg23_n78.g6` | Eulerian-triangle barrier (`PG(2,3)`) | 78 | 130 | 26 | 52 | 3 | 0, 0 | 0 | 16, 32 |
| `witness_gq33_n240.g6` | Eulerian-triangle barrier (`GQ(3,3)`) | 240 | 400 | 80 | 160 | 3 | 0, 0 | 0 | 16, 32, 64, 128 |

All four graphs contain longer power-of-2 cycles and are not Erdos-Gyarfas counterexamples.

## 2. Build and Audit the Lean 4 Formalization

Toolchain: `leanprover/lean4:v4.37.0-rc2` with Mathlib commit `0c200c9b54fe785fbaeea52be8f47c60245788bc` (pinned in `lean4/lake-manifest.json`).

```bash
cd lean4
lake exe cache get
lake build C3Theorem1
lake env lean AxiomCheck.lean
```

All declarations live in namespace `C3Theorem1`, compile with zero `sorry`s, and depend only on `[propext, Classical.choice, Quot.sound]`. Note that `IsMinimalEGCounterexample` encodes subgraph-minimality (no proper nonempty subgraph is a counterexample), which is implied by global `(|V|, |E|)`-minimality in the paper's Definition 1; the Lean corollaries therefore apply to every subgraph-minimal counterexample as well as every globally minimal one.

| Paper Result | Lean Declaration | Module |
| :--- | :--- | :--- |
| Lemma 1 | `minimal_is_three_core_critical`, `minimal_c4_free` | `Stage5MinimalCounterexamples.lean` |
| Theorem 1 | `theorem1_main`, `theorem1_linear_L`, `theorem1_linear_H` | `Stage4Theorem1.lean` |
| Corollary 1 | `girth_ge_five_of_trifree_c4free`, `corollary1_minimal_trifree` | `Stage5MinimalCounterexamples.lean` |
| Corollary 2 | `girth_ge_six_of_bipartite_c4free`, `corollary2_minimal_bipartite` | `Stage5MinimalCounterexamples.lean` |
| Non-vacuity (`g = 3` and `g >= 5`) | `K4_isThreeCoreCritical`, `G6_isThreeCoreCritical`, `connected_cubic_isThreeCoreCritical`, `petersen_isThreeCoreCritical`, `petersen_girth_ge_five` | `Stage6StatementAudit.lean` |
| Sharpness and hypothesis mutations | `theorem1_mutation_tight_at_g3`, `theorem1_mutation_needs_girth_hypothesis`, `K5_not_isThreeCoreCritical`, `theorem1_mutation_needs_criticality_hypothesis` | `Stage6StatementAudit.lean` |

Remarks 1, 2, and 3, and the witness constructions, are not formalized in Lean 4.

## 3. Peel-and-Retest Fuzzing Audit

`fuzz/fuzz_audit.py` generates and checks 3-core-critical graphs via iterative edge deletion and 3-core peeling, testing Theorem 1 and the edge bound $m \le 2n - g + 1$ across 4,382 graphs ($n = 13$ to $432$, 4,303 non-cubic, 2,027 with $\delta' > 0$, 0 violations). Random families stayed well above equality (minimum slack 16 to 30, and local-search runs stayed at slack $\ge 266$), while the 25 exact zero-slack hits came from the sharp witnesses and their perturbations. Saved output is in `fuzz/fuzz_audit_results.json`.

```bash
python fuzz/fuzz_audit.py
```

## Use of AI Tools

Large language model assistants were used during this project for exploratory proof search, drafting, literature retrieval, Python scripting, and Lean 4 tactic assistance. The results do not rest on trust in those tools: the main lemma, theorem, and corollaries are checked by the Lean 4 kernel (see `AxiomCheck.lean`), the witnesses are checked by two independent verifiers, and the author reviewed the proofs and the Lean theorem statements and takes responsibility for all content.

## License

MIT License. See [LICENSE](LICENSE).
