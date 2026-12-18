# NonfyraeSweeper

A single-header, zero-dependency **C++20 structural SAT sweeper and gate-level CNF preprocessor**.

`NonfyraeSweeper` reconstructs Boolean gates from CNF clauses, performs structural hashing over an equivalence-aware union-find graph, collapses XOR cones, and uses bounded sparse GF(2) Gaussian elimination to derive additional equivalences or detect contradictions.

> **Scope:** This is a structural preprocessor/equivalence sweeper, not a standalone CDCL SAT solver. A `true` result from `sweep()` means that this pass did not find a contradiction; it is **not** a proof that the input formula is satisfiable. Budget exhaustion also returns `true`; check `was_aborted_by_budget()` to distinguish it.

## Features

- Header-only C++20 implementation in `NonfyraeSweeper.h`.
- Extracts `AND2`, `NAND2`, `XOR2`, `XOR3`, `MAJ3`, and `MUX3` structures from CNF patterns.
- Canonicalizes structures and merges equivalent or complementary literals.
- Memoized XOR-cone sweeping with sorted symmetric differences.
- Bounded GF(2) elimination controlled by `max_gauss_vars` and `max_gauss_rows`.
- Deterministic 512-bit random simulation for proposing FRAIG candidate pairs. Candidates require downstream SAT/FRAIG verification.
- Configurable limits for time, supported variables, gate fanout, XOR-cone leaves, and Gaussian elimination.

## Quick start

Put `NonfyraeSweeper.h` and `test.cpp` in the same directory, then compile and run:

```sh
g++ -std=c++20 -O3 -Wall -Wextra test.cpp -o test && ./test
```

The included tests cover deep XOR equivalence, a commutative ripple-carry adder miter, an intentionally inconsistent sparse parity system, and equivalent mux structures.

## Basic API

```cpp
#include "NonfyraeSweeper.h"
#include <vector>

using namespace nonfyrae;

int main() {
    int num_vars = 2;
    std::vector<std::vector<Lit>> clauses = {
        {1}, {-1, 2}
    };

    AnyWidthGuardedSweeper sweeper(num_vars);
    if (!sweeper.build_from_cnf(clauses)) {
        // A contradiction was found while reading the clauses.
        return 1;
    }

    bool no_conflict_found = sweeper.sweep();
    if (!no_conflict_found && !sweeper.was_aborted_by_budget()) {
        // The preprocessor found a contradiction.
        return 1;
    }

    std::vector<std::vector<Lit>> equivalences;
    sweeper.export_equivalences(equivalences);
}
```

Literals are signed, one-based variable IDs (`1` and `-1` represent opposite polarities); `0` is reserved as undefined. The class uses additional internal literal IDs for constants. `export_equivalences` appends deduced unit and binary clauses to the supplied vector.

The boolean return values do not encode a complete SAT answer. `build_from_cnf()` returns `false` when it detects a contradiction during clause processing; `sweep()` returns `false` when it detects a contradiction, and returns `true` both when no contradiction is found and when a configured time budget aborts the pass. Check `was_aborted_by_budget()` after the call.

## Configuration

Pass a `SweeperConfig` to set resource limits:

```cpp
SweeperConfig config;
config.max_time_ms = 5000.0;
config.max_vars_supported = 2000000;
config.max_gate_fanout = 128;
config.max_gauss_vars = 2048;
config.max_gauss_rows = 2048;
config.max_xor_cone_leaves = 4096;
config.enable_fraig_sim = true;

AnyWidthGuardedSweeper sweeper(num_vars, config);
```

## Benchmark results

The following figures were supplied for the original test suite using `g++ -std=c++20 -O3 -Wall -Wextra`. Hardware details were not supplied, so timings are reference measurements and will vary. The parity test in this repository has since been adjusted to construct its final equation as a dependent combination of two existing equations with the opposite right-hand side. That makes its UNSAT result intentional rather than dependent on a random matrix being inconsistent; the revised case uses 2,063 variables, so the original parity-test timing is not directly comparable.

| Test | Variables | Build | Sweep | Expected result |
|---|---:|---:|---:|---|
| 5,000-deep XOR miter | 260,001 | 46.27 ms | 10.14 ms | UNSAT |
| 128-bit commutative ripple-carry adder miter | 1,659 | 1.41 ms | 0.37 ms | UNSAT |
| 256-variable, 257-equation sparse GF(2) system | 2,055 | 3.50 ms | 37.46 ms | UNSAT |
| MUX3 polarity/strashing equivalence | 11 | <0.1 ms | <0.1 ms | Equivalent |

These are measurements of those test cases, not a performance guarantee or a substitute for a complete SAT solver.

## Topics

`sat-solver` · `cpp20` · `cnf` · `boolean-satisfiability` · `formal-verification` · `logic-synthesis` · `aig` · `header-only`.


## License

This project is licensed under the [MIT License](LICENSE).

