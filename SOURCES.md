# Source editions and redistribution

This package contains formal proofs, software, the author’s explanations and research indexes. It points to the primary texts through citations, edition identifiers, URLs, section headings and paragraph locations. Short expressions embedded in scholarly commentary retain their original attribution. The project licenses cover the original contributions identified in [LICENSE.md](LICENSE.md). They grant no additional rights to the material cited.

## Editions behind the registers

| Work | Source used for identification | Treatment in this package |
|---|---|---|
| Lombard, *Sentences*, I–II | [Vetera Novis, Latin text](https://veteranovis.org/works/peter-lombard-sententiae-books-i-ii), with the general prologue from SCTA | Section addresses and the project’s reconstructions. The transcription and apparatus are excluded. [Vetera Novis](https://veteranovis.org/about) identifies rights by text. See its [terms](https://veteranovis.org/terms). |
| Lombard, III–IV and parallel control for all four books | [Scholastic Commentaries and Texts Archive, *lombardsententia*](https://github.com/scta-texts/lombardsententia/tree/d1d2509e79c7ba381203eedeb1ddaf6fbba8e69c) | Links to the specific TEI files, identifiers and licensing metadata. Consult the individual TEI headers for editors and full terms. No TEI files or flattened transcriptions are bundled. |
| Aquinas, *Summa theologiae*, principal parts | Leonine text in [Corpus Thomisticum](https://www.corpusthomisticum.org/wintroen.html), digitized by Roberto Busa SJ and revised by Enrique Alarcón. [Example source page](https://www.corpusthomisticum.org/sth1001.html) | The 2,669 article addresses link to the edition. The electronic text and facsimiles are excluded. |
| Supplement and appendices | [Vic Mortelmans, *Summa* project](https://github.com/vicmortelmans/summa/tree/6852c4308a3fac165fe00e8a06e504e76ed07fef) | Source coordinates for 446 articles and ten appendix units. XML and extracted texts are excluded. The Supplement is a posthumous compilation drawing on the commentary on Lombard. |
| Suárez, *Disputationes metaphysicae* | [Vetera Novis](https://veteranovis.org/works/suarez-disputationes-metaphysicae) and the Castellote–Renemann edition where cited, for example [DM XXVII](https://homepage.ruhr-uni-bochum.de/michael.renemann/suarez/d27.pdf) | The [catalogue](docs/suarez/sections.tsv) gives descriptive section titles, numbers and source identifiers. The [guides](docs/suarez/README.md) give the project’s analysis and point to the reading texts. Third-party editions are excluded. |

The article and distinction indexes use labels such as `summa-i.txt` to identify working transcriptions. Their line numbers preserve provenance. The `edition` fields point to the underlying editions. Some digital readings were checked against print witnesses. The complete editorial archive, including biblical transcriptions, translations, scanned pages, apparatus, manuscript sources and textbook PDFs, is held separately.

## SCTA file-level review

A review of the 930 XML files in the project’s pinned SCTA archive identified the following Creative Commons links. The [file register](docs/theology/scta-rights.tsv) records the specific URL found in each file. The six unmatched cases are left unclassified.

| Recorded notice | Files |
|---|---:|
| [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) | 169 |
| [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/) | 424 |
| [CC BY-NC-SA 4.0](https://creativecommons.org/licenses/by-nc-sa/4.0/) | 328 |
| [CC BY-NC-ND 3.0](https://creativecommons.org/licenses/by-nc-nd/3.0/) | 3 |
| No matching Creative Commons link located | 6 |

Consult the notices on individual files before using the texts themselves. For example, the notices in [II.16.1](https://github.com/scta-texts/lombardsententia/blob/d1d2509e79c7ba381203eedeb1ddaf6fbba8e69c/pl-l2d16c1/pl-l2d16c1.xml) and [IV.1.2](https://github.com/scta-texts/lombardsententia/blob/d1d2509e79c7ba381203eedeb1ddaf6fbba8e69c/pl-l4d1c2/pl-l4d1c2.xml) differ. No project-wide licensing assumption was made for those texts.

## Software dependencies

Lean, Mathlib, their transitive dependencies, Isabelle and optional solver tools are obtained separately. Toolchain identifiers and repository metadata are provided for reproducibility. The [Lean license](https://github.com/leanprover/lean4/blob/v4.10.0-rc1/LICENSE), [Mathlib license at the pinned revision](https://github.com/leanprover-community/mathlib4/blob/bc4cc576940458773a9cbc0f266fdae82d276db9/LICENSE) and the COPYRIGHT notice in the [Isabelle2024 distribution](https://isabelle.in.tum.de/website-Isabelle2024/) govern their respective components. The source tree does not include downloaded dependency trees, tool binaries or compiled proof caches. The offline explorer embeds the project’s own graph data.
