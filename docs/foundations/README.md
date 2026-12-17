# Foundations of the scholastic system

[Open the interactive graph](explorer.html) · [Test four starting assumptions](explorer.html#sources) · [Theorem index](theorems.tsv) · [Dependencies](edges.tsv) · [Removable premises](deletions.tsv) · [Differences between provers](comparison.tsv) · [Methods and reproduction](methods.md)

## Where should a deductive textbook begin?

Start with **identity, predicates, relations and the distinction between being considered and actually existing**. Then define causal paths. A reader can learn what follows from the structure of a causal order before having to accept any claim about God. The [new Lean proofs](../../scripts/foundations/Consequences.lean) and [parallel Isabelle proofs](../../scripts/foundations/Consequences.thy) establish the first connections below. They are separate from the audited editions.

| Given | What follows | What is still open |
|---|---|---|
| A relation in which each nonempty set has a minimal member (well-foundedness) | No member precedes itself. Every member has a first predecessor, allowing a path of length zero. | Whether this relation represents causation and whether anything is actually caused. |
| In addition, an observed effect with an incoming edge | An uncaused cause that acts and lies upstream of that effect. | Whether all effects trace to the same source. |
| Well-founded production and the actuality of every producer | For each actual item there is an actual unproduced ancestor. One can construct the collection laws used by Suárez. | Whether distinct causal orders have a common ancestor. |
| At least one actual thing, well-founded production and the actuality of every producer | Common ancestry of every pair of actual things is **equivalent** to there being exactly one actual unproduced source. | The name, nature and attributes of that source. |
| An actual unproduced individual designated as God, and common ancestry | Every actual item is reached from that individual. Every other actual item has a producer. This route needs no well-foundedness premise. | Whether the first source acts directly on every item, and what it does in a particular act of grace. |

The first two rows use the existing [formalization of the Ways](../../Scholasticism/Aquinas/Existence.lean#L28). The third and fourth use [Suárez’s characterization of the collection laws](../../Scholasticism/Suarez/IntegratedCauses.lean#L136) and [uniqueness theorem](../../Scholasticism/Suarez/IntegratedCauses.lean#L252). The fifth uses [the common-source argument](../../Scholasticism/Suarez/IntegratedCauses.lean#L176). Treating the relation in one author as the relation in another is an explicit interpretive choice.

### A reduction in the Second Way

The existing theorem uses an observed effect, well-founded causation, a rule that every cause has explanatory priority, and a ban on self-priority. In the existing conclusion the separate priority relation never appears. Well-foundedness already excludes every causal self-loop. Instantiating priority by causation recovers the whole conclusion using **two inputs**. The result retains the existence of an active first cause in the observed series.

Each remaining input matters. On a one-element domain the empty relation is well founded and has no active cause. The universal relation has an observed effect and no uncaused cause. These examples test deletion of either input. They leave open weaker formulations of the order assumption. See [the reduction and its tests](../../scripts/foundations/Consequences.lean#L10).

The strength of the order assumption matters for the proposed textbook. Suárez’s library contains [a model with a first source and an infinite chain of intermediate producers](../../Scholasticism/Suarez/FirstSourceAndRegress.lean#L131). The argument establishing a source for each item can therefore be taught on weaker assumptions than the ones used in the formal Second Way.

### Exactly one actual first source

Let an ancestor be any topic connected to a thing by a finite chain of production, including a chain of length zero. Start with one actual thing. Well-foundedness supplies a first ancestor. Either it is the thing itself, or it produces something along the path and is therefore actual by the producer premise. Now take any two actual unproduced things. Their common ancestor can reach each only by a path of length zero. They must coincide.

This argument has four independent inputs for the stated conclusion. [Try removing them](explorer.html#sources). Each row gives an interpretation that keeps the other three and falsifies the conclusion. The [Lean proof](../../scripts/foundations/Consequences.lean#L109) and [Isabelle proof](../../scripts/foundations/Consequences.thy#L105) use just two topics, A and B.

| Omitted input | Actual topics | Production edges | What fails |
|---|---|---|---|
| Something is actual | None | None | There is no actual source. |
| Every producer is actual | B | A → B | The only unproduced topic lies outside actuality. |
| Production is well founded | B | B → B | The only actual thing has a producer. |
| Every pair of actual things shares an ancestor | A and B | None | There are two actual unproduced sources. |

The four inputs are jointly satisfiable. Take one actual topic with no edges. This also explains why the Second Way adds an observed effect when it seeks an **active** cause. The uniqueness proof does not use any property of the individual named `god` in the Suárez record. No argument here identifies the source with that individual.

### What the first-source argument contributes to the theology of grace

For this application the candidate source is designated as God and assumed actual and unproduced. Require common ancestry. A principal cause of grace must be actual and capable of producing grace by its own power. Assume that every produced agent lacks that power.

An actual principal cause other than the first source would have a producer. It would therefore both possess and lack the requisite power. This proves the principal-cause rule on actual agents while allowing a wider domain of merely possible topics. It does not prove that grace is ever given.

The [new comparison of two rites](../../scripts/foundations/Consequences.lean#L78) then uses two independent readings.

* [Lombard, IV.1](../../Scholasticism/Lombard/SacramentalSigns.lean#L11) supplies the ashes and the reading of Hebrews 9:13. With the premise that grace sanctifies, the absence of spiritual cleansing excludes grace in that case.
* [Aquinas, III.62.1](../../Scholasticism/Aquinas/BaptismalCausality.lean#L17) supplies the reading of Titus 3:5. The proof also needs a rule from acting through the washing to efficacy, a division of efficient causes, and the distinction of the washing from God. It establishes instrumental efficacy and excludes principal efficacy.

The two rites consequently differ. The deduction shows precisely where the metaphysics ends and the scriptural and interpretive inputs enter. The power limit on produced agents is a theological premise. It does not follow from a production graph.

### Which parts of an argument really matter?

In [Lombard III.20](../../Scholasticism/Lombard/CaptivityAndAgentsOfRedemptionArguments.lean#L42), the betrayal brings about the Passion. Does willing the Passion imply willing the betrayal? Of the seven proof inputs, four suffice. The Passion is positively willed, the fault is not authored by God, positive willing entails authorship, and the fault brings about the Passion. These imply that the two acts differ and refute the proposed general rule. The actuality of the fault, an additional rule about prevention, and the assertion of permission can be omitted together. Each of the other four has a deletion counterexample. This result concerns the particular conclusion. The dropped premises may matter for a fuller doctrine of permission.

For the earlier question about Eve, [the proof at II–II.163.4](../../Scholasticism/Aquinas/TheFirstFallTwoKindsOfGravityAndTheTwoObjectsOfDeceptionDisputed.lean#L95) requires two inputs. The Genesis reading ranks the penalties. A proportionality rule transfers that ranking to faults in the relevant respect. Both have deletion counterexamples. The inference runs from the ranking of penalties to a ranking of faults. Reversing that inference to explain the penalty would require separate support. It supplies no rule comparing the personal guilt of later women and men.

## An exact foundation for one part of the system

The strongest existing result on independence concerns the **world described by Suárez’s integrated metaphysics**. The [22 clauses](../../Scholasticism/Suarez/WorldBasisModels.lean#L12) characterize when a fixed interpretation of the world can be [expanded to the shared system](../../Scholasticism/Suarez/WorldExtension.lean#L94). For every clause there is a [three-topic interpretation](../../Scholasticism/Suarez/WorldBasisModels.lean#L169) satisfying the other 21 and falsifying that one. This gives an irredundant basis in this vocabulary. The number of formulas can always be changed by regrouping them.

| Clauses | Content |
|---|---|
| 1–2 | A topic in direct scope can exist. Every topic that can exist is in direct scope. |
| 3–4 | The designated source is a substance and lies outside the categories. |
| 5–6 | Some topic in scope is not a substance. Some aggregate lies outside the scope. |
| 7–10 | Actuality and producibility each imply capacity for existence. A producible topic is conceived as possible. A construct of reason lacks capacity for existence under its description. |
| 11–13 | The designated source is actual and unproducible. Every pair of actual topics has a common ancestor. |
| 14–16 | Production requires an actual producer, an actual product, and a producible product. |
| 17–18 | Proper causation and received dependence imply each other, reversing the order of the arguments. |
| 19–22 | Inherence requires an actual feature, an actual bearer, a nonsubstantial feature, and material support from its bearer. |

The [existing clause audit](../suarez/core-dependencies.tsv) separately covers 729 clauses in the textbook. Twelve follow in every core world, 31 more follow with specified prior premises, and 150 admit partial deductions. These are a different inventory from theorem inputs. The full set of section arguments has no established joint model. In particular, using all 22 clauses to prove that God exists would presuppose the desired conclusion in clause 11.

## What the three libraries currently establish

| Library | Lean theorems | Isabelle declarations | Lean proof inputs | Necessary for this inference | Removable | Unresolved |
|---|---:|---:|---:|---:|---:|---:|
| Aquinas | 29,401 | 29,401 | 83,268 | 76,605 | 366 | 6,297 |
| Lombard | 3,270 | 3,270 | 13,753 | 12,398 | 132 | 1,223 |
| Suárez | 803 | 996 | 2,461 | 2,189 | 4 | 268 |
| Existing comparison | 1 | 1 | 13 | 13 | 0 | 0 |
| **Total** | **33,475** | **33,668** | **99,495** | **91,205** | **502** | **7,788** |

Each proof input is one occurrence of an outer proposition in a Lean theorem. A conclusion of the form “if P then Q” also admits P as an input. A frequently repeated premise is counted at each occurrence. The 205 data-record arguments and one instance argument are listed separately. Some package additional laws. Finding the number of distinct first principles would require identifying equivalent propositions across these contexts.

For example, [source identification](explorer.html#source_identification) has zero separate proof inputs. Expand the fields of its `System` argument. They include common ancestry, the actuality of the designated source and its unproducibility. By contrast, the `World` argument carries predicates and relations without any such laws. The [structure inventory](records.tsv) makes these commitments visible.

Of 32,228 Lean theorems with at least one such input, 29,178 have a decision for every input. For 28,822 of those, every input is necessary when deleted alone. Of the 385 strengthened theorems, 356 are fully classified and 29 still have open inputs. The table excludes the new hand-proved consequences above. In particular the automated audit still lists the priority assumptions of the Second Way as unresolved.

**Isabelle independently proved all 385 [shortened statements](isabelle-reproofs.tsv)** after dropping the corresponding 502 premise positions. The finite counterexamples apply to the Lean formulations. Select a necessary input in the explorer to see how the other premises can hold while the conclusion fails.

### What the graph says about the textbook

* **6,425** direct named uses occur in both provers, including every one of the 5,902 registered links. Among them are 829 uses of Lombard in Aquinas. A proof can also cite a disputed position or an objection.
* In the existing corpus Suárez has no direct theorem-use link to the other two authors. The [new consequences](../../scripts/foundations/Consequences.thy) show two ways to connect the libraries while preserving the original editions.
* **27,257** Lean theorems cite no earlier project theorem even after looking through helpers. Of these, **26,255** still take explicit proof inputs. The longest shared direct chain has four edges. A root in this graph often represents an independent conditional argument.
* Local necessity and global derivability are compatible. For example, the [earlier comparison](../../Scholasticism/Theology/SacramentalCausality.lean#L11) needs all 13 of its inputs when considered in isolation. A suitable background theory can supply some of them.

**Recommended order of work.** Give the first chapters a common vocabulary for identity, predicates, actual existence, possibility, production, dependence and paths. Introduce well-foundedness and the weaker collection principle as alternative sufficient conditions. Keep existence, uniqueness and theological identification in separate results. For each later chapter, justify the translation of its local predicates into the shared vocabulary, then supply earlier results where possible. Retain exegetical, historical and revealed premises explicitly. A globally minimal basis must be relative to those translations and a specified set of target conclusions. No such minimum has yet been proved.
