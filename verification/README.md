# Verification archive

[Overview](../README.md) · [Reproduction](REPRODUCE.md) · [Acceptance report](ACCEPTANCE.md) · [Corrections](ERRATA.md)

Start with [Papers.lean](formal/Papers.lean) for the six entry points. To follow a particular result, find its manuscript label in the [claim map](coverage/claims-dev4210.md) or open [INDEX.html](INDEX.html) locally. The index shows original statements and links to corrected papers. For Paper III, look up `tq:slacklem` to see the distinction between the original claim and the repair.

| Directory | Contents |
|---|---|
| [formal](formal/) | The entire local Lean project, including generated certificate modules and pinned toolchain |
| [coverage](coverage/) | Original statement excerpts, source positions, Lean types and dependency maps |
| [original-sections](original-sections/) | Section files before corrections, for exact label and file comparisons |
| [corrections](corrections/) | Four manuscript patches and historical typesetting checks |
| [evidence](evidence/) | Development inventories, independent build records, entry checks and kernel logs |
| [numerics](numerics/) | Selected auxiliary inputs for Papers IV and VI |
| [third_party](third_party/README.md) | Upstream files, adaptations, provenance and applicable licenses |
| [tools](tools/) | Checking, comparison and replay tools |

## Provenance

The public tree uses the accepted **dev4210 / trial28** Lean sources. The source delivery archive was `PL01-six-lean-trial28.zip` with SHA-256 `77b0f6a8c5d51b463ee32591ec3ec2525f35f64e014c5e30de742b5cd1dfe228`. That digest identifies the historical delivery archive. [SHA256SUMS](../SHA256SUMS) covers this public edition.

Historical manuscript and PDF hashes refer to the drafts used during verification. [The public papers](../papers/pdf/) incorporate the corrections and use only the author's name. The six metadata files are the only TeX differences from the accepted corrected sources. The public verification entry point checks the section-level correspondence and archived Lean evidence. The index and documentation use repository-relative paths.

The verification tree includes all 4,210 local proof modules, including the certificate terms needed to check the bounds. It omits development caches, the exploratory research archive, earlier title pages and scripts for generating candidate certificates. Rechecking the Lean proofs requires no candidate generator. See [the kernel audit](evidence/scope-trial28.json) and [the independent replay](evidence/trial28/check.json) for scope.

## Licensing

The Lean proofs, generated certificates and program code are available under [Apache-2.0](../LICENSE). Reports and manuscript material are available under [CC BY 4.0](../LICENSE-PAPERS). See [NOTICE](../NOTICE) and [third-party attributions](third_party/README.md).
