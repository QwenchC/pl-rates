# Research process and disclosure

[Project overview](README.md) · [中文导读](README.zh-CN.md) · [Verification](verification/REPRODUCE.md)

## How the series began

Qinqi Sun initiated the project, chose optimization and requested the manuscripts. OpenAI Codex selected the problem, generated the proposed results and proofs, wrote and ran the verification code and drafted the text. The later Lean work extended the preliminary formalizations described in the individual manuscripts. Qinqi Sun is the name on all six papers. No institutional endorsement is implied.

The starting point was the question of an exact worst-case rate in the intermediate step range posed in [Cortild and Ketels, Section 5](https://arxiv.org/pdf/2612.26582v1#page=7). The question concerns ordinary gradient descent on a smooth objective satisfying the PL inequality globally. Paper I addresses it by deriving a single-step bound and constructing a single planar function that realizes the bound repeatedly. The reference is version-specific. No priority claim is made.

## How the questions changed

1. **From a sharp rate to interpolation.** What conditions on a collection of observations guarantee that they all come from one global PL objective? Paper II develops extension criteria and performance bounds.
2. **From a fixed method to a choice of method.** Paper III permits adaptive queries. To separate a fair coin from deterministic strategies, one objective must account for both possible queries.
3. **From a smooth objective to a composite one.** Paper IV treats the related large-step proximal gradient question under the global subgradient PL assumption.
4. **From exact to inexact information.** Paper V studies the loss induced by adversarial relative gradient errors.
5. **From two queries to fixed budgets.** Paper VI analyzes the small-parameter regime for fixed query budgets and studies how randomization interacts with errors. Its fixed-table comparisons have their own stated scope.

## Corrections

The PDFs in this repository incorporate four edits to five TeX files. The [original section files](verification/original-sections/) and [patches](verification/corrections/) preserve the comparison. The original title pages are excluded. See the [technical notes](verification/ERRATA.md) for the detailed formulas.

| Paper | What changed | Evidence |
|---|---|---|
| II | Coordinate row wording | [Patch](verification/corrections/II-rows.patch) |
| III | A missing perturbation term affects Lemma 6 and the two-branch update. The original general statement fails for part of the parameter range. The corrected statement and both principal conclusions are proved. | [Patch](verification/corrections/III-perturbation.patch) · [Counterexample](verification/formal/Papers/ElderCorrection.lean) |
| III | The zero-order moment formula in §6 required a subtraction from the angle term. | [Patch](verification/corrections/III-moment.patch) · [Proof](verification/formal/Papers/OasisNu.lean) |
| IV | Decimal rounding notation | [Patch](verification/corrections/IV-rounding.patch) |

## Scope of review

Independent human review of the mathematics, code and references is pending. Kernel replay checks formal declarations against their formal statements. The correspondence between those statements and the manuscripts still calls for human scrutiny. Historical computational checks and certificate generation are documented separately from the Lean proofs. The [claim map](verification/coverage/claims-dev4210.md) records qualifications for individual results.

## Manuscript disclosures

The following paragraphs reproduce the six manuscript disclosures. Their descriptions of formalization reflect the drafting stage. The [acceptance record](verification/ACCEPTANCE.md) documents the later verification.

### [01 Gradient Descent](papers/source/01-gradient-descent/disclosure.tex)

Qinqi Sun initiated the project, chose optimization as the field of study and requested this manuscript. OpenAI Codex selected the specific research problem and generated the proposed mathematical results and proofs. It derived the comparison arcs and the planar extremal construction and produced Lean formalizations of the main rate and equality results. It also wrote and ran verification code and drafted the manuscript. Independent human review of the mathematics, code and references is pending.

### [02 Interpolation](papers/source/02-interpolation/disclosure.tex)

Qinqi Sun initiated the project, chose optimization as the field of study and requested this manuscript. OpenAI Codex selected the specific research problem and generated the proposed mathematical results and proofs. It developed the interpolation criteria, counterexamples and semidefinite bounds and produced Lean formalizations of selected results. It also wrote and ran verification code and drafted the manuscript. Independent human review of the mathematics, code and references is pending.

### [03 Two Queries](papers/source/03-two-queries/disclosure.tex)

Qinqi Sun initiated the project, chose optimization as the field of study and requested this manuscript. OpenAI Codex selected the specific research problem and generated the proposed mathematical results and proofs. It constructed the proposed adversaries, developed the minimax arguments, and implemented the interval checks for the parameter range. It also wrote and ran verification code and drafted the manuscript. Independent human review of the mathematics, code and references is pending.

### [04 Proximal Gradient](papers/source/04-proximal-gradient/disclosure.tex)

Qinqi Sun initiated the project, chose optimization as the field of study and requested this manuscript. OpenAI Codex selected the specific research problem and generated the proposed mathematical results and proofs. It developed the contact construction and path inequalities, implemented the interval checks, and formalized selected outer-regime results in Lean. It also wrote and ran verification code and drafted the manuscript. Independent human review of the mathematics, code and references is pending.

### [05 Relative Errors](papers/source/05-relative-errors/disclosure.tex)

Qinqi Sun initiated the project, chose optimization as the field of study and requested this manuscript. OpenAI Codex selected the specific research problem and generated the proposed mathematical results and proofs. It developed the reduction to exact gradients, constructed extremal examples, and implemented the interval certificates for step selection. It also wrote and ran verification code and drafted the manuscript. Independent human review of the mathematics, code and references is pending.

### [06 Fixed Budgets](papers/source/06-fixed-budgets/disclosure.tex)

Qinqi Sun initiated the project, chose optimization as the field of study and requested this manuscript. OpenAI Codex selected the specific research problem and generated the proposed mathematical results and proofs. It developed the oracle constructions and asymptotic expansions, implemented the finite-parameter checks, and combined the analyses of fixed budgets, randomization and relative error. It also wrote and ran verification code and drafted the manuscript. Independent human review of the mathematics, code and references is pending.
