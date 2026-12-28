# Lean sources adapted for Paper II

These files are distributed with their original copyright and author notices under the [Apache License 2.0](LICENSE-mathlib). [sources.json](sources.json) records the URL and SHA-256 of each upstream source at the revision used. Every adapted file is marked in its header. The PL01-specific applications are in [LWHermite.lean](../formal/Papers/LWHermite.lean) and [RateTranscendental.lean](../formal/Papers/RateTranscendental.lean).

## Lindemann–Weierstrass

The source is [mathlib4 commit 5c8ad56960976888c5b34594e3854b60b45f7f8c](https://github.com/leanprover-community/mathlib4/commit/5c8ad56960976888c5b34594e3854b60b45f7f8c). Yuyang Zhao's proof and the required auxiliary results were adapted to the project's older mathlib. LWBasic and LWAlgebraicPart use the analytic approximation already present in the pinned dependency. LWEval, LWActions, LWQuotient and LWNormalize supply the symmetric-polynomial, group-action, quotient and localization results needed at this revision. The port uses the pinned fraction-ring, invariant-ring and pushout interfaces.

## Gelfond–Schneider

The GS modules come from [Michail Karatarakis's mathlib4 branch, commit 9710b82b966813f7664819bc5d25b82d209a05e7](https://github.com/mkaratarakis/mathlib4/tree/9710b82b966813f7664819bc5d25b82d209a05e7/Mathlib/NumberTheory/Transcendental/GelfondSchneider). The mathematical reference is M. Karatarakis and F. Wiedijk, [A formalization of the Gelfond-Schneider theorem](https://arxiv.org/abs/2603.24823). The port takes the modular argument through the main theorem, omits unrelated applications and replaces duplicated analytic-order lemmas with their counterparts from the pinned library. The number field constant appearing in the statement of Siegel's lemma is referred to with Lean's private-name opening command in GSMainAlgSetup. It is a defined real number. The proof does not assume its value or positivity.

## Integration

The copied sources are ordinary PL01 project modules under the Papers directory, checked by the same build, declaration inventory and kernel replay as other local sources. Module headers, imports, proof steps, deprecated syntax and unused arguments have been adjusted. The pinned mathlib checkout and its build cache are unchanged. The principal-power theorem is used only at angles strictly between 0 and π/2, with an explicit proof of the logarithm identity in that range.
