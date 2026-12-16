# Recorded verification output

Outputs of the checks in `lean/` and `checks/`, recorded on 16 December 2026.

| File | Produced by | Environment |
|---|---|---|
| `lean-verification.txt` | `lean/verify.py` | Lean 4.36.0, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| `chain.log` | `checks/chain.py` | Python 3.13, SymPy 1.14.0 |
| `direct7.log` | `checks/direct7.py` | Python 3.13, SymPy 1.14.0 |
| `independent.log` | `checks/independent.cjs` | Node.js 24, no packages |

`checks/README.txt` and `checks/optional.txt` refer to these logs; in this
repository they are kept here and not beside the scripts.

A rerun should print the same lines. Expected final lines:

```
PASS: 2 modules, 18 axiom reports, 2 negative controls, 2 kernel replays.   (lean-verification.txt)
PASS 4 negative controls                                                    (chain.log)
PASS 2 negative controls                                                    (direct7.log)
PASS 2 negative controls                                                    (independent.log)
```

These are machine checks. They do not represent independent human review,
and the finite computations cover the stated values of n only. The scope of
the Lean check is described in the top-level `README.md` and in
`lean/README.md`.
