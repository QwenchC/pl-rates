# Sharp rates under the global Polyak–Łojasiewicz inequality

**[Explore the website](https://qwenchc.github.io/pl-rates/?lang=en)** · [Research story](https://qwenchc.github.io/pl-rates/story.html?lang=en) · [中文网站](https://qwenchc.github.io/pl-rates/) · [Bilingual PDF](https://qwenchc.github.io/pl-rates/article.pdf)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25726065.svg)](https://zenodo.org/records/25726065)

**Cite the collection** [10.5281/zenodo.25726065](https://doi.org/10.5281/zenodo.25726065) · **Cite v1.0.1** [10.5281/zenodo.25726066](https://doi.org/10.5281/zenodo.25726066) · [Zenodo archive](https://zenodo.org/records/25726066)

**Qinqi Sun** · Six working papers · [中文导读](README.zh-CN.md) · [Research disclosure](DISCLOSURE.md)

[Read Paper I](papers/pdf/01-gradient-descent.pdf) · [Inspect the main theorem](verification/formal/Family/Global.lean#L73) · [Check the evidence](verification/REPRODUCE.md)

## The open question

How much of the initial objective gap can remain after $N$ gradient steps on a single smooth function satisfying the PL inequality everywhere?

This project began with the intermediate-step question in [Cortild and Ketels, §5, p. 7, arXiv:2612.26582v1](https://arxiv.org/pdf/2612.26582v1#page=7). Write $p=\mu/L$ and $h=\gamma L$. The missing range for ordinary gradient descent was $1<h<2-p$.

**Paper I solves that question.** It gives a matching upper bound and a single planar objective attaining the bound at every horizon. For example, with $p=1/2$ and $h=4/3$, quadratics predict a one-step ratio of $1/9$. The earlier explicit upper bound is $2/9$. The sharp ratio for the full global PL class lies strictly between $0.18256153979902109155$ and $0.18256153979902109156$.

## One problem, five extensions

Start with I. For the related large-step proximal question in the same preprint, go to IV. For the role of adaptivity and randomness, read III followed by VI.

| Paper | PDF | Main result | Sources |
|---|---|---|---|
| I | [Sharp rates for gradient descent](papers/pdf/01-gradient-descent.pdf) | Exact finite-horizon rates and a planar extremizer | [TeX](papers/source/01-gradient-descent/main.tex) · [Lean](verification/formal/Papers/Paper01.lean) |
| II | [Interpolation and performance estimation](papers/pdf/02-interpolation.pdf) | When finite observations extend to a global PL function | [TeX](papers/source/02-interpolation/main.tex) · [Lean](verification/formal/Papers/Paper02.lean) |
| III | [Two first-order queries](papers/pdf/03-two-queries.pdf) | Deterministic minimax value and a strict gain from one fair bit | [TeX](papers/source/03-two-queries/main.tex) · [Lean](verification/formal/Papers/Paper03.lean) |
| IV | [Proximal gradient](papers/pdf/04-proximal-gradient.pdf) | Sharp constant-step rates for a smooth term plus a convex regularizer | [TeX](papers/source/04-proximal-gradient/main.tex) · [Lean](verification/formal/Papers/Paper04.lean) |
| V | [Relative gradient errors](papers/pdf/05-relative-errors.pdf) | Reduction to exact gradients and sharp step selection | [TeX](papers/source/05-relative-errors/main.tex) · [Lean](verification/formal/Papers/Paper05.lean) |
| VI | [Fixed query budgets](papers/pdf/06-fixed-budgets.pdf) | Small-parameter asymptotics, randomization and noisy gradients | [TeX](papers/source/06-fixed-budgets/main.tex) · [Lean](verification/formal/Papers/Paper06.lean) |

[Full paper titles and disclosures](papers/README.md) · [Suggested citation](CITATION.cff)

## What was checked

The [Lean 4 development](verification/formal/Papers.lean) contains **4,210 local modules** and **22,584 named theorems and lemmas**. The [archived replay](verification/evidence/trial28/check.json) covers every local module. A [second pass](verification/evidence/fresh/trial28/result.json) checked the imported environment from an empty kernel environment.

Of the [74 numbered claims](verification/coverage/claims-dev4210.md), 73 are proved as stated. Paper III, Lemma 6 required a correction. The repository includes the [counterexample](verification/formal/Papers/ElderCorrection.lean), the [repair](verification/formal/Papers/ElderUnique.lean) and the [revision history](DISCLOSURE.md#corrections). The six linked PDFs incorporate the corrections.

Run the offline integrity and evidence check from the repository root with Python 3.11 or newer.

```sh
python -X utf8 -B verify.py
```

For a new compilation and kernel replay, follow the [reproduction guide](verification/REPRODUCE.md). To browse paper statements beside their Lean declarations, open [the offline index](verification/INDEX.html) locally after downloading the repository.

## Research status

Qinqi Sun initiated the project and chose optimization as the field. OpenAI Codex selected the specific question, developed the proposed results and proofs, and drafted the papers and verification code. [The six disclosures](DISCLOSURE.md) describe the division of work. Independent human review is pending. Feedback on the mathematical statements, literature and correspondence with Lean is welcome.

[Third-party sources and licenses](verification/third_party/README.md) · [File hashes](SHA256SUMS)

## Licensing

| Material | License |
|---|---|
| Papers, LaTeX, original figures, reports and disclosures | [CC BY 4.0](papers/LICENSE.md) · [Legal text](LICENSE-PAPERS) |
| Lean proofs, generated certificate modules and program code | [Apache License 2.0](LICENSE) |

Please credit **Qinqi Sun** for the papers. [NOTICE](NOTICE) explains the scope of each license and [third-party credits](verification/third_party/README.md) identify upstream contributions.
