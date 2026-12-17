# Reading the two theological libraries

[Project overview](../../README.md) · [Editions and source identifiers](../../SOURCES.md) · [Methods](../foundations/methods.md)

## From a source to a proof

1. Find a unit in the [Lombard](lombard-coverage.tsv) or [Aquinas](aquinas-coverage.tsv) index. For example, `L.I.11` means book I, distinction 11, and `ST.I.36.2` means part I, question 36, article 2.
2. The `edition` column points to the reading text. The `source` and `line` columns preserve coordinates in a separate local transcription for provenance. Use the edition URL and historical reference for lookup.
3. Select a name in the semicolon-separated `theorems` column. Search for that name in the [theorem index](../foundations/theorems.tsv). The columns `lfile`, `lline`, `ifile` and `iline` locate the two statements. Inspect how their assumptions are represented.
4. Follow `source_theorem` and `application_theorem` in the [registered dependencies](derivations.tsv). A proof may reuse an argument without endorsing the view expressed in its conclusion.

## Peter Lombard

The [parallel paragraph index](passages/lombard-coverage.tsv) covers 4,393 SCTA entries. It associates deductions with 4,113 entries, records textual readings for 278 and redirects two. Paragraph boundaries can differ between editions. The [prologue register](lombard-prologues-coverage.tsv) is separate from the count of 182 distinctions. There are 3,270 unique registered names, including the twelve entries restored at II.2.

The [reviewed units](fidelity/lombard-sessions.tsv) and [argument records](fidelity/lombard-arguments.tsv) describe the extent of detailed review. A passage can map to several theorems. A proof may also reappear under a related passage.

## Thomas Aquinas

The [passage index](passages/aquinas-coverage.tsv) maps 27,241 of 27,355 labeled passages to paired readings. The remaining 114 are textual transitions. Of [615 prologues](aquinas-prologues-coverage.tsv), 100 have paired readings and 515 receive textual treatment. There are 29,389 unique registered names. The [question register](fidelity/aquinas-sessions.tsv) and [detailed readings](fidelity/aquinas-arguments.tsv) identify the smaller set examined move by move. The other 2,908 articles have first-pass coverage.

The wider graph also includes twelve additional Aquinas results in [Lean](../../Scholasticism/Aquinas/TheSourcesOfSacredTeachingAndTheUseOfScripturalSigns.lean) and [Isabelle](../../isabelle/Theology/Aquinas_TheSourcesOfSacredTeachingAndTheUseOfScripturalSigns.thy). At I.1.7, the [Lean proof](../../Scholasticism/Aquinas/TheSourcesOfSacredTeachingAndTheUseOfScripturalSigns.lean#L42-L56) and [Isabelle proof](../../isabelle/Theology/Aquinas_TheSourcesOfSacredTeachingAndTheUseOfScripturalSigns.thy#L31-L44) use a result from Lombard I.1 about how something can be learned through a sign. This accounts for the additional cross-work use beyond the 828 registered pairs.

## Limits of checking

The supplied checks compare inventories with one another and inspect compiled declarations. The comparisons with complete primary texts and facsimiles were conducted in the separate editorial workspace. Readers can follow the references to evaluate textual choices. The graph records dependence of formal proofs. Its edges do not establish that Aquinas explicitly cited Lombard at the corresponding passage.
