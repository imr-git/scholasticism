# Reproducing the foundations audit

[Findings](README.md) · [Interactive graph](explorer.html) · [Totals by author](summary.json) · [Source fingerprints](snapshot.tsv) · [Audit programs](../../scripts/foundations/)

## What was counted

The unit of the graph is an authored theorem, including named intermediate and private results. The libraries are Aquinas, Lombard, Suárez and the existing comparison of sacramental causality. Their [index](theorems.tsv) has 33,701 keys. Each row gives source paths and lines, registered loci when available, and three sets of depth and reachability counts. The corpus includes arguments for objections, replies, hypothetical positions and counterexamples. Taking every recorded premise as an axiom would erase those distinctions.

The source scan recognizes the declaration forms used in these editions. In Lean these are `theorem` and `private theorem` in the four project directories. In Isabelle these are named lemmas, theorems and corollaries in the project theories. Source locations must resolve to compiled declarations. Imported infrastructure is used by proofs but falls outside the named graph. The separate experiment `Scholasticism/thesis-01.lean` is outside the three libraries. The new results in `scripts/foundations/Consequences.*` are also kept outside the baseline counts.

One Aquinas module on sacred teaching and scriptural signs lay outside the normal build entry points at extraction. The audit explicitly imports it in Lean. For Isabelle, [extra.py](../../scripts/foundations/extra.py) qualifies its four imports in a temporary copy so the extra theory refers to the already built session. This leaves the original file intact and avoids counting fresh copies of imported theories.

### How to read a link

In [edges.tsv](edges.tsv), an edge goes **from a prerequisite to a result that uses it**. Each prover has its own evidence column.

* `direct` means the proof cites the other authored result. Lean records references in compiled proof bodies. Isabelle uses the project facts returned by `Thm_Deps.thm_deps`.
* `helper` means a path through intervening declarations reaches this result. Follow each path only to the first authored theorem. A direct link takes precedence when both kinds exist.
* An empty cell means this method found no corresponding use in that prover. A `1` in `registered` indicates an existing editorial link in the [theology](../theology/derivations.tsv) or [metaphysics](../suarez/connections.tsv) registers. All 5,902 distinct registered pairs occur directly in both provers.

The raw exports keep 51,123 [Lean constants](constants.jsonl.gz) with separate body and type references and 135,884 [Isabelle facts](facts.jsonl.gz) with project dependencies. A shared definition alone does not establish a theorem-use edge. References to declarations outside the project are filtered out. These graphs describe existing proof choices. An alternative proof might need a different set of results.

The shared graph contains the 6,425 direct pairs common to both provers. The Lean and Isabelle views include helpers and contain 6,648 and 6,656 pairs respectively. Their union has 6,788 pairs. Each prover's graph and the shared graph are checked for cycles separately. Depth is the longest path to the node, with length zero at a root. Prior and later counts use distinct ancestors and descendants. Check for a source path before interpreting a zero for an unmatched key.

### What is shared between the provers?

Matching uses the source registers, unambiguous theorem names and the explicit naming conventions in [graph.py](../../scripts/foundations/graph.py). In particular, the Suárez reductions have different name conventions and some locale interpretations create copies. The audit selects the original source facts, distinguishing the two locales in DM I.1. All 32,987 registered keys have both sources. Including additional declarations gives 33,442 matched keys, 33 Lean-only keys and 226 Isabelle-only keys. All unmatched keys are in Suárez.

[Comparison cases](comparison.tsv) list unmatched keys, the one paired declaration with multiple Isabelle facts, and 817 paired declarations whose outer input counts differ. Lean introduces all leading binders, including implication antecedents. Isabelle counts meta-level premises, allowing object-level implications to remain within the conclusion. Structure arguments and locale assumptions can also package different amounts of information. Neither equal counts nor equal names certify equivalence. The [full statements](statements.jsonl.gz) retain both readings for inspection. Isabelle entries give the conclusion followed by the premises of each fact.

### Proof trust

The Lean export checks transitive dependencies using `CollectAxioms`. There are 31,913 authored proofs with no recorded logical axiom, 564 with `propext` alone, 421 with `propext` and `Quot.sound`, and 577 with those two plus `Classical.choice`. No audited theorem requires a project axiom or an admitted proof. This check cannot detect theological content encoded in definitions, records or local hypotheses.

The Isabelle export checks transitive oracle dependencies with `Thm_Deps.all_oracles`. It found 902 [generated facts](oracles.tsv) involving `Pure.skip_proof` in narrowing or exhaustive enumeration machinery. No authored theorem in this audit depended on any oracle. The separate Isabelle consequences also check their own oracle dependencies.

## Testing a premise

Read a Lean statement as parameters, proof inputs and a residual goal. For a proposed deletion of H, keep the same parameters and every other input and ask whether the goal follows. The test concerns one statement in its own vocabulary. It does not decide whether an earlier chapter could prove H, whether a weaker H would suffice, or whether the premises can all hold together.

[inputs.tsv.gz](inputs.tsv.gz) lists each occurrence by theorem key and zero-based binder position, counting parameters too. The [statement records](statements.jsonl.gz) include all binders and their types. A `record` or `instance` calls for inspection of the context. A record can contain several independent laws. A bare parameter such as a type, relation or proposition variable carries no accompanying proof by itself.

[records.tsv](records.tsv) lists the constructor fields of all 57 Lean project structures in the imported environment. There are 199 data fields, two nested data records and 91 proof fields. A law is a field whose type is a proposition. A predicate supplied as data does not assert that it holds. The nested column points to any further structure to inspect, including bundles of laws. The field types use the names of preceding fields and structure parameters. This inventory describes what a structure provides. Each particular proof can use only part of it.

| Label | Evidence |
|---|---|
| `countermodel` | A finite interpretation makes every retained premise true, the deleted premise false and the goal false. The deletion would invalidate the inference. |
| `kernel deletion` | Lean accepted a closed proof of the stronger statement. All inputs marked removable for the same theorem were dropped together. |
| `open` | Search considered the theorem but neither procedure settled the input. |
| `outside fragment` | The theorem lay outside the finite search and no other check settled this input. |
| `inspect context` | This argument supplies structured data or an instance. It is excluded from the 99,495 proof inputs. |

**Finding counterexamples.** [finite.py](../../scripts/foundations/finite.py) encodes a bounded first-order fragment over free types, functions and predicates of arity at most four. It expands quantifiers, equality, propositional connectives and implications. It declines unsupported constants and statements beyond its expansion budget. Each object type gets the same size, first two and then three. Search uses a per-solver resource limit. Failure to find a model provides no proof of redundancy.

There are 29,382 tested statements. The saved [countermodels](countermodels.jsonl.gz) contain 91,201 witnesses. Each line is a theorem name and a list of triples giving the omitted binder index, domain size and symbol tables. Table names use `v` followed by the binder index. Arguments are ordered lexicographically with the last changing fastest. Entries use zero and one for truth values and zero-based object indices. Python checks every cell and evaluates the formulas independently of Z3. [Lean replay](../../scripts/foundations/replay.lean) separately instantiates the compiled theorem type using finite types, constructs a proof of the signed premises and negated conclusion and submits it to the kernel. The [earlier Suárez certificates](../suarez/finite-model-results.jsonl) give 1,324 further checks, of which four cover additional input positions. Counts take the union by position.

Both Python and the Lean kernel accepted every saved witness from the two searches. The successful Lean batches for this audit were matched back to the full archive in order. Deduplication leaves 91,205 distinct theorem and binder positions with evidence against deletion.

**Finding stronger theorems.** [The Lean exporter](../../scripts/foundations/export.lean) removes proof binders unused after applying the compiled proof to its arguments, retaining anything needed by later types. [The reproof pass](../../scripts/foundations/reduce.lean) separately attempts to drop the remaining candidates with bounded Aesop search in a fresh goal. It tries the whole set, then accumulates individually successful deletions. Both procedures require kernel acceptance of the joint result. The first identifies ten occurrences, the second 498, and six occur in both lists. The [502 deletions](deletions.tsv) are sufficient strengthenings. Search is incomplete. The 7,788 unresolved positions comprise 283 open and 7,505 outside the fragment.

**Independent Isabelle proofs.** For all 385 strengthened statements, [paired.py](../../scripts/foundations/paired.py) records the deleted positions among the proof inputs alone. [The Isabelle pass](../../scripts/foundations/paired.ML) removes the same ordinal positions in the paired fact, fixes the schematic parameters and uses `Goal.prove` with simplification, classical reasoning and Metis or blast. Three statements place some of the relevant inputs inside the object-level conclusion. The script handles those explicitly, preserving universal quantifiers. All 385 [shortened Isabelle statements](isabelle-reproofs.tsv) were proved with no oracle dependencies, covering 502 deletions. Positions in this file start at zero and exclude type and data parameters. Each proof concerns its own formal statement. The finite counterexample totals apply to Lean only.

## Additional deductions checked in both systems

The [Lean](../../scripts/foundations/Consequences.lean) and [Isabelle](../../scripts/foundations/Consequences.thy) files develop the following results outside the historical editions. The links lead to relevant starting points in the existing graph.

| Result | Inputs or earlier proofs used |
|---|---|
| `second_way_reduced` | [Second Way](explorer.html#second_way) with priority instantiated by causation and irreflexivity obtained from well-foundedness |
| `second_way_deletions` | Empty and universal relations on one object |
| `collection_from_order` | [First predecessor](explorer.html#series_has_first), actuality of producers and [the characterization of the collection laws](explorer.html#totality_laws_iff_source_reachability) |
| `unity_iff_unique_first` | The preceding construction, an actual item and [Suárez’s equivalence](explorer.html#common_ancestry_iff_unique_source) |
| `uniqueness_deletions` | Four two-topic interpretations, each defeating one deletion |
| `actual_principal` | [Reachability from a designated source](explorer.html#source_reaches_of_common), actuality of principal agents and restrictions on their power |
| `two_rites` | The preceding rule, [Lombard on ashes](explorer.html#ashes_do_not_confer_grace), [Aquinas on washing](explorer.html#baptism_is_an_instrument) and the explicit readings and causal premises in the theorem |

## Running the audit

From the repository root, use the pinned Lean toolchain, Isabelle2024 and Python 3. The audit used Lean 4.10.0-rc1 and Python 3.14.5. The integrity check on the saved artifacts needs only the Python standard library.

```sh
python3 scripts/foundations/check.py
```

To rebuild both compiled exports, run the following commands. Set the Isabelle executable path for the local installation if necessary.

```sh
mkdir -p output/audit-work docs/foundations
lake build
lake build Scholasticism.Aquinas.TheSourcesOfSacredTeachingAndTheUseOfScripturalSigns
lake env lean scripts/foundations/export.lean
lake env lean scripts/foundations/records.lean
isabelle="${ISABELLE:-isabelle}"
"$isabelle" build -b -d isabelle Suarez Scholastic_Theology
"$isabelle" process -d isabelle -l Suarez -f scripts/foundations/export.ML
python3 scripts/foundations/extra.py
"$isabelle" process -d isabelle -l Scholastic_Theology -T output/audit-work/Aquinas_TheSourcesOfSacredTeachingAndTheUseOfScripturalSigns -f scripts/foundations/export.ML
```

Replay the saved models, reprove reductions and regenerate the graph. The multi-process passes may take several minutes. The expensive kernel replay is independent of the Python checks.

```sh
python3 scripts/foundations/finite.py replay
python3 scripts/foundations/replay.py
python3 scripts/check_suarez_finite_models.py replay
lake env lean scripts/replay_suarez_finite_models.lean
python3 scripts/foundations/candidates.py
python3 scripts/foundations/prove.py
python3 scripts/foundations/graph.py
python3 scripts/foundations/paired.py
"$isabelle" process -d isabelle -l Suarez -T scripts/foundations/Paired
"$isabelle" process -d isabelle -l Scholastic_Theology -T scripts/foundations/Paired
python3 scripts/foundations/collect.py
python3 scripts/foundations/explorer.py
lake env lean scripts/foundations/Consequences.lean
"$isabelle" process -d isabelle -l Suarez -T scripts/foundations/Consequences
python3 scripts/foundations/check.py
```

To search again instead of using the saved witnesses, insert this optional step after exporting and before replay. It rewrites the countermodel archive. Exact witnesses may vary by solver version and search limits.

```sh
python3 -m venv output/audit-work/solver
output/audit-work/solver/bin/python -m pip install z3-solver==5.5.0.0
output/audit-work/solver/bin/python scripts/foundations/finite.py search
```
