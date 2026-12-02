# Comparing the Lean statements

The challenge in `ProofHierarchies/Paper/Challenge.lean` states all 30 formalized declarations of `ProofHierarchies.Paper` (Theorem 2.1(a)–(b), Theorem 2.2(a)–(c) including `Flow_0` unsatisfiability and the Atserias–Dalmau width characterization, Lemma 3.1(a)–(b), Theorem 3.2(a)–(b) including active-pair gadget properties, and Theorem 4.1(a)–(b)). Each challenge theorem has an open proof (`sorry`), and the challenge module imports strictly `ProofHierarchies.Defs.*` and Mathlib (with zero proof modules). The solution in `lean/` supplies complete proofs depending strictly on Lean's three standard axioms (`propext`, `Quot.sound`, `Classical.choice`).

To run the comparison on Linux with Git, elan, and bubblewrap, start at the root of the checked-out repository:

```sh
set -eu
comparison_dir=$(mktemp -d)
git archive HEAD:lean | tar -xf - -C "$comparison_dir"
cp comparator/ProofHierarchies/Paper/Challenge.lean "$comparison_dir/ProofHierarchies/Paper/Challenge.lean"
cp comparator/comparator.json "$comparison_dir/comparator.json"
cd "$comparison_dir"
lake exe cache get
lake --no-cache comparator --config=comparator.json --paranoid
```

Lake compares all 30 declarations and checks the solution across all bundled kernels. A successful run ends with `Your solution is okay!`.

To verify with an external `nanoda 0.4.32` binary instead of the bundled `nanoda`, keep `enable_nanoda` omitted (or set `"enable_nanoda": false`) in a copy of `comparator.json`, add the `external_kernels` entry:

```json
"external_kernels": {
  "nanoda": ["<path-to-nanoda-0.4.32-binary>"]
}
```

and run `lake --no-cache comparator --config=<that-config.json>` inside `$comparison_dir`; a successful run likewise ends with `Your solution is okay!`.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see [LICENSE](../LICENSE).
