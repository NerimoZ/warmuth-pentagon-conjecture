# Verification guide

## Reproduce from a fresh clone

Use Python 3.10 or later and Lean 4.19.0 via elan. The Lake manifest pins Mathlib and its dependencies. Run from the repository root in an environment where Git, Python and Lake are on PATH. Installing the one Python dependency in a virtual environment is sufficient.

```sh
python -m pip install -r checks/requirements.txt
python -B checks/fetch_cache.py
lake env python -B verify.py
```

The cache command fetches the compiled dependencies for the imports of `PentagonCode.lean`. It may need network access and several gigabytes of free space. A full Git clone of ProofWidgets should include its release tags. For a shallow checkout that cannot find its release, run `git -C .lake/packages/proofwidgets fetch --tags` and retry.

Run just the formal audit with `lake env python -B verify.py --formal`. This does not require Z3. Run just the executable checks with `python -B verify.py --tests`. To compile the article separately use `tectonic paper/PentagonCode.tex`. PDF metadata can vary by build.

## What to inspect first

The reference is [Definition 5](https://arxiv.org/pdf/1811.12471#page=2), the cyclic class in Section 2, [Definition 8](https://arxiv.org/pdf/1811.12471#page=4) and [Conjecture 10](https://arxiv.org/pdf/1811.12471#page=5) of Pálvölgyi and Tardos. Read these alongside the definitions printed by [Statements.lean](checks/Statements.lean).

| Potential loophole | How the construction handles it |
|---|---|
| A different concept class | `Occurs` specifies the cyclic pattern 1001. `correct` checks its equivalence to the list of ten masks. |
| A hidden witness for the sample | `Sample` stores the observed domain, labels there and a proposition of realizability. The encoder must act on this partial function. |
| Free choices of block, order or mode | The sole argument to the fixed decoder is a finite **set** of pairs of block index and position. Both coordinates are part of the original domain. |
| Reconstruction tested only on retained points | `Scheme` quantifies over every point of the original sample domain. |
| Output required to lie in the class | Definition 5 permits any total binary function that extends the sample. |
| A bound only for small powers | `joined_bounds` is quantified over natural numbers. The limit statement in `joined_limit` uses real division and the filter at infinity. |
| A change of question | `strict_conjecture_false` negates existence of a limit strictly above two. Neither a general labeled theorem nor an exact value at every finite power is claimed. |

## Formal audit

The [Lean 4.19.0 transcript](checks/lean.txt) records a successful build with warnings treated as errors, 15 axiom reports and a kernel replay of 188 declarations, including 128 theorem declarations. The replay excluded 164 runtime constants and confirmed that no retained declaration referred to them. The transcript replaces the temporary directory name with `<fresh>`.

The driver compiles the proof from source into a fresh temporary directory, placing that directory first on the Lean search path. It then imports the result and checks independently written types for the upper bound, VC dimension, two-sided bounds, limit and negation. The replay utility reads the new object, imports its external dependencies and submits the logical declarations to Lean's kernel again. Runtime-only compiler output is excluded. It checks that no retained declaration refers to those excluded constants. The axiom allowlist is `propext`, `Classical.choice` and `Quot.sound`.

This reuses the same Lean kernel. It is not a second implementation of dependent type theory. Deciding whether the formal statement matches the mathematical question still requires reading the definitions. The executable encoder and its complexity are outside the Lean theorem.

## Computational cross-checks

[Recorded output](checks/tests.txt) uses a normalized Python executable name. These tests are separate from the formal proof.

* `pentagon.py` generates 176 realizable partial rows directly from the cyclic pattern. It tests 31,153 samples through two blocks, then 980,626 ordered count-profile checks through eight. The latter are representatives, not exhaustive samples.
* `checks/check_pentagon_three.py` uses sets and arcs, without importing the encoder. It enumerates the messages and marks all partial samples decoded consistently. At budget six it covers 5,168,526 of 5,451,776 three-block samples. At budget seven it covers all of them. The budget-six result is specific to this decoder.
* `checks/all_counts.py` checks local obligations on all rows, then asks Z3 for a violating nonnegative integer histogram of the 15 possible pairs of counts. The solver has no upper bound on the number of copies. It checks the aggregate costs and availability of sufficient options. The reasoning connecting those options to messages appears in [the proof](PROOF.md). The tighter control budget admits a gap in the sufficient options.
* `checks/stress.py` compares the two decoders on all 33,825 possible messages through three blocks, including messages the encoder never uses. It tests 9,417 seeded samples through 32,001 blocks and requires four invalid inputs to be rejected.

## Provenance

The formal proof and encoder originate in Iris checkpoint 028, commit `4671991104211a1301268b7e23a3268e5f28bacb` of the research workspace. The paper is a revised exposition of that draft. The independent set-based decoder, symbolic audit and stress suite are separate checks. [Replay.lean](checks/Replay.lean) adapts the [earlier replay utility](https://github.com/NerimoZ/generally-neighborly-embeddings/blob/272c16992fca333934304749463bfcb2d77e231c/Replay.lean) under its [MIT notice](checks/Replay-LICENSE.txt).
