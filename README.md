# A disproof of the Pálvölgyi–Tardos conjecture on powers of Warmuth’s pentagon

**nayun (nerimoz)** · Research preprint · 14 December 2026

[Zenodo · DOI 10.5281/zenodo.25175825](https://doi.org/10.5281/zenodo.25175825) · [Four-page paper](paper/PentagonCode.pdf) · [Read the proof here](PROOF.md) · [Lean 4 proof](PentagonCode.lean) · [Reproduce the checks](VERIFICATION.md) · [LaTeX](paper/PentagonCode.tex) · [Licenses](#licenses)

A single copy of Warmuth’s class requires three points for unlabeled compression. For a thousand independent copies, **2,001 points suffice and at least 2,000 are necessary**. The cost of the excess is at most one point across the entire collection.

## The result

Let $C_5$ consist of the ten binary functions on a five-cycle whose values at four consecutive positions are $1,0,0,1$. Write $C_5^{*m}$ for the independent join on $m$ disjoint copies. For every integer $m\ge 1$,

$$
2m=\mathrm{VC}(C_5^{*m})\le \mathrm{UCS}(C_5^{*m})\le 2m+1.
$$

Consequently,

$$
\lim_{m\to\infty}\frac{\mathrm{UCS}(C_5^{*m})}{m}=2.
$$

[Conjecture 10 of Pálvölgyi and Tardos](https://arxiv.org/pdf/1811.12471#page=5) predicts a limit strictly greater than two. Their paper proves the upper bound through five copies. The construction here works for every number of copies. It leaves open which endpoint is optimal at each finite $m$. The general labeled sample compression conjecture remains open.

## Why one extra point can suffice

The encoder sees a partial labeling. It sends a subset of the observed positions. The decoder sees only those positions and knows the fixed domain. It must agree on **every observed point**, including the ones that were discarded.

The key is a local rule whose cost falls as the number of positive observations grows. If a block has $p$ observed ones, the rule uses at most $4-p$ positions. It leaves some shapes unused. In particular, a four-point subset tells the decoder to switch rules, and the shape of a triple elsewhere determines how to read the four points. The proof pays for both signals within the same budget.

## Inspect the evidence

| Question | Where to check |
|---|---|
| Can the decoder see a label or a hidden flag? | [Formal interface](PentagonCode.lean#L584-L610) and [printed definitions](checks/Statements.lean) |
| What proves the bound for all $m$? | [The argument](PROOF.md) and [final theorems](PentagonCode.lean#L692-L725) |
| Did Lean accept the proof? | [Lean 4.19.0 build, axiom reports and kernel replay](checks/lean.txt) |
| Can I run the code? | [Encoder and decoder](pentagon.py) and [test record](checks/tests.txt) |
| Is the result sensitive to the implementation? | [Independent decoder](checks/check_pentagon_three.py) and [symbolic check](checks/all_counts.py) |

The independent decoder covers all **5,451,776** ordered realizable partial samples on three blocks at budget seven. A separate Z3 check rules out a violating histogram of block counts for every positive $m$ under the stated local rules. The general proof is given in the paper and Lean source.

## Source and attribution

D. Pálvölgyi and G. Tardos, *Unlabeled compression schemes exceeding the VC-dimension*, Discrete Applied Mathematics **276** (2020), 102–107. [Journal](https://doi.org/10.1016/j.dam.2019.09.022) · [Preprint](https://arxiv.org/abs/1811.12471). The numbering here follows the preprint.

AI assistance was substantial in the initial draft, mathematics, formalization, implementation and exposition. Independent expert review is welcome. Please identify the commit you review. No priority claim is made.

## Licenses

The article (PDF and LaTeX) and the original Markdown documentation are licensed under [CC BY 4.0](LICENSE-CC-BY-4.0.txt). Credit nayun (nerimoz), link to the license and indicate any changes.

The original Lean and Python code is licensed under the [MIT License](LICENSE-MIT.txt). Retain the copyright and permission notices when redistributing the code or substantial portions of it.
