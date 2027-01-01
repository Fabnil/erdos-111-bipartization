# Sources and modifications

* [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/tree/374e25f372e307c1ba4b994f8cceec6167619b39), copyright 2025–2026 The Formal Conjectures Authors, Apache 2.0. Definitions.lean and Erdos111/Comparison.lean reproduce the graph definitions. Solution.lean and Erdos111/Characterization.lean use the five statements from FormalConjectures/ErdosProblems/111.lean. The proof templates and metadata are omitted.
* [Plasma AI](https://github.com/plasma-ai/erdos-111/tree/830596615137e4e33c1d0ff592e97d1ec65730ef), Apache 2.0. The 19 modules inside Erdos111/Plasma are an attributed port of the lower bound library from their Erdos111 directory. The mathematical result and its Lean proof belong to Plasma AI. See their [authorship and AI disclosure](https://github.com/plasma-ai/erdos-111/blob/830596615137e4e33c1d0ff592e97d1ec65730ef/formalization.yaml) and [proof](https://github.com/plasma-ai/erdos-111/blob/830596615137e4e33c1d0ff592e97d1ec65730ef/blueprint/proof.md).

The port moves module paths and namespaces under Erdos111.Plasma and changes Lean 4.35.0-rc3 to 4.37.1. Beyond the attribution headers and relocation, the changes are the Sym2 induction case name in Basic, mk_lt_aleph0 in Closure, smul_apply in Probability/Limit and removal of a redundant simp lemma in Successor/Mixture. The upstream challenge file is excluded.

See [LICENSE](LICENSE) for the Apache 2.0 license. Mathlib and its dependencies are fetched by Lake under their own licenses.
