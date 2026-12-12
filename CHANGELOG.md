# Release notes

## 1.0.0-rc.1 · First-pass research release candidate · 12 December 2026

This version brings together the historical proof libraries, source registers and the [comparative foundations audit](docs/foundations/README.md). It includes two proof systems, an offline dependency explorer, and verification commands for the recorded results.

### Verified scope

| Register | Units | Registered results |
|---|---:|---:|
| Lombard | 182 distinctions | 3,270 names, including prologue readings |
| Aquinas and associated texts | 3,125 article units | 29,389 names, including prologue readings |
| Suárez | 328 sections in 54 disputations | 328 principal section names |

The graph has 32,987 registered keys. Additional helpers and intermediate results are counted separately. A single result may occur at more than one passage. The counts concern the declared scope and give no measure of the historical importance of a proof.

### Corrections included

- Restored twelve Lombard II.2 theorem names in both source indexes and refreshed their graph references.
- Distinguished the 828 registered Lombard-to-Aquinas pairs from the 829 in the full compiled graph.
- Included a separate Isabelle check of all 328 Suárez catalogue rows. I.1 has two matching declarations and both are inspected.
- Removed unrelated starter material from the distribution. The Lean constant export omits the four generated or source definitions associated with the starter greeting.

### Research limits

Every listed distinction, article, and section has at least one inference checked in both systems. Additional arguments may remain within those passages. The Lean and Isabelle encodings have separate proof checks. A general translation theorem between them has not been established. Status differences, including auxiliary declarations found only in one system, are documented in the [methods](docs/foundations/methods.md).

The [premise analysis](docs/foundations/README.md) concerns individual occurrences of hypotheses. Of 99,495 occurrences in the Lean audit, the automated classification leaves 7,788 unresolved. Such a result concerns premise necessity. It does not indicate that the original inference failed to compile.

See [source and redistribution scope](SOURCES.md) for excluded materials. This version makes no claim to historical or publication priority.
