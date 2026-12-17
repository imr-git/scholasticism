# Scholasticism

**A Machine-Checked Reconstruction of Peter Lombard, Thomas Aquinas, and Francisco Suárez**

Ivan M. Rodriguez · Version 1.0.0-rc.1 · Research software

**[Read the paper — Machine-Checked Scholasticism (PDF, 40 pages)](Machine-Checked-Scholasticism.pdf)**

How much of a scholastic argument follows deductively once its metaphysical principles and interpretive premises are made explicit?

This library provides a systematic, machine-checked formalization in **Lean 4** and **Isabelle/HOL** covering every distinction of Peter Lombard’s *Sentences*, every article of Thomas Aquinas’s *Summa theologiae* (including the posthumous Supplement and its appendices), and every section of Francisco Suárez’s *Disputationes metaphysicae*. Each reconstruction cites a source passage, states its assumptions, and supplies a proof in each system.

[Reading guide](docs/theology/README.md) · [Proof graph](docs/foundations/README.md) · [Verification](#verification) · [Citation](CITATION.cff) · [Release notes](CHANGELOG.md)

## Three Ways to Explore an Argument

### 1. Inspect Aquinas’s Second Way

If an observed effect has a cause and the causal order is well founded, the chain of causes leading to that effect includes an uncaused cause. Does this model require a separate axiom ruling out self-causation?

1. **Read the historical reconstruction** in [Lean](Scholasticism/Aquinas/Existence.lean#L58-L65) or [Isabelle](isabelle/Theology/Aquinas_Existence.thy#L59-L64).
2. **Compare the shortened proof** in [Lean](scripts/foundations/Consequences.lean#L10-L30) and [Isabelle](scripts/foundations/Consequences.thy#L7). In this formalization, well-foundedness already rules out anything causing itself. Counterexamples show why the two remaining assumptions matter.

### 2. Trace a Proof from Lombard to Aquinas

Follow [Lombard’s argument on the titles of the Holy Spirit](Scholasticism/Lombard/SpiritAndOriginArguments.lean#L182-L214) into [Aquinas’s treatment of procession](Scholasticism/Aquinas/OriginFromTheFatherAndTheArgumentForTheFilioque.lean#L25-L33). The counterexample shows why calling the Holy Spirit “Spirit of the Son” does not, by itself, establish that the Spirit proceeds from the Son.

### 3. Browse Offline with the Proof Explorer

Download the repository and open the [proof explorer](docs/foundations/explorer.html) in a browser. It works offline. Search for `second_way` to inspect premises, proof dependencies, and available countermodels.

## Corpus and Coverage

This first pass formalizes at least one inference in both proof systems for every unit listed below. A single passage can contain several arguments, and the review of individual steps is ongoing.

| Work | Coverage Unit | Lean 4 | Isabelle/HOL |
|---|---|---|---|
| Peter Lombard, *Sentences* | [182 distinctions in four books](docs/theology/lombard-coverage.tsv) | [Lombard](Scholasticism/Lombard.lean) | [Lombard Volume](isabelle/Theology/Lombard_Volume.thy) |
| Thomas Aquinas, *Summa theologiae* and associated texts | [3,125 article units](docs/theology/aquinas-coverage.tsv) | [Aquinas](Scholasticism/Aquinas.lean) | [Aquinas Volume](isabelle/Theology/Aquinas_Volume.thy) |
| Francisco Suárez, *Disputationes metaphysicae* | [328 sections of 54 disputations](docs/suarez/sections.tsv) | [Metaphysics](Scholasticism/Suarez/Metaphysics.lean) | [Metaphysics](isabelle/Metaphysics.thy) |

* The *Summa* count includes 2,669 articles across the four principal parts, 446 in the posthumous Supplement, and 10 in its two appendices.
* To explore **Suárez**, follow the [Suárez guide](docs/suarez/README.md) across the disputations, or start directly with [I.1](isabelle/DM_I_1.thy) and [II.4](isabelle/DM_II_4.thy).
* **Detailed argument review** covers 52 Lombard distinctions and the general prologue, plus 38 complete Aquinas questions (213 articles) and individual steps in four further articles. Other passages may contain additional arguments.

## How the Proofs Connect

Each link in the proof graph records where one proof uses a result from another. The counts below compare those links across Lean and Isabelle.

* The [theology register](docs/theology/derivations.tsv) records **5,848** such links.
* In **828** of those links, an Aquinas proof uses a Lombard result. The [full compiled graph](docs/foundations/edges.tsv) counts **829** because it includes one more use in a separately loaded Aquinas module.
* The two proof systems share **6,425 direct links**, including all 5,848 registered theology links and [54 registered Suárez links](docs/suarez/connections.tsv).

See the [methods guide](docs/foundations/methods.md) for how registered results, auxiliary lemmas, and automatically generated facts are distinguished, and consult the [comparison table](docs/foundations/comparison.tsv) for documented formal differences between the two provers.

## Interpretive Scope and Limitations

* **A verified proof** establishes that its conclusion follows from its stated hypotheses. Historical fidelity, the philosophical truth of those premises, and formal equivalence between the Lean and Isabelle encodings require separate evaluation.
* **A theorem** may formalize an objection, a conceptual distinction, a rejected reading, or a counterexample. Check the cited passage before attributing its conclusion to the author.
* **A link between proofs** records how the reconstruction uses a result. Claims of historical influence or doctrinal agreement require independent historical evidence.

## Verification

Run both commands from the repository root on a Unix-like system with **Python 3.11 or later** (tested on Python 3.14.5).

### Offline Integrity Checks

```sh
sh scripts/verify.sh --offline
```

The offline command checks the file manifest, source mappings, registered pairs, stored dependency graph, and proof evidence without rebuilding the proof libraries.

### Full Build and Proof Verification

* Install **Lean 4** via [elan](https://lean-lang.org/install/). The toolchain and Mathlib revisions are pinned in [lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json). The initial build requires network access to fetch dependencies or a populated local cache.
* Install **[Isabelle2024](https://isabelle.in.tum.de/website-Isabelle2024/)**. Ensure `isabelle` is on your `PATH`, or point the `ISABELLE` environment variable to the executable.

```sh
sh scripts/verify.sh
```

In addition to the offline checks, the full verification builds both libraries, loads the independent Aquinas module, verifies registered dependencies, and audits axioms and oracles.

### Extended Audits

* See [Reproducing the foundations audit](docs/foundations/methods.md) for the longer countermodel and reproof experiments.
* The [Suárez assumption audit](docs/suarez/assumption-audit.tsv) lists the assumptions used in that reconstruction.

## Sources, Citation, and Provenance

### Editions and Source Materials

Source indexes retain references to the specific editions used in this reconstruction. See [SOURCES.md](SOURCES.md) for edition details, redistribution scope, and exclusions. Transcriptions, page images, and textbook PDFs are stored separately and are not distributed in this repository.

### Citation and Licensing

> Rodriguez, Ivan M. (2026). *Scholasticism: A Machine-Checked Reconstruction of Peter Lombard, Thomas Aquinas, and Francisco Suárez* (Version 1.0.0-rc.1) [Research software].

[Machine-readable citation (CFF)](CITATION.cff) · [BibTeX](CITATION.bib) · [License](LICENSE.md)

### Use of AI Tools

OpenAI tools assisted with formalization, drafting, checking, and preparing the research materials. Gemini Neon helped rewrite this README. Source locations and explicit premises are documented throughout so readers can independently inspect and evaluate each reconstruction.
