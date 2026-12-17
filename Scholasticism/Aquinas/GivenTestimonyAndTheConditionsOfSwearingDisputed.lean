import Scholasticism.Aquinas.DispensationCommutationAndTheOfficeOfTheStewardDisputed
import Scholasticism.Aquinas.OathsAndTestimony

namespace Aquinas.GivenTestimonyAndTheConditionsOfSwearingDisputed

/-- II-II.89.1, arg. 1. The objection adduces a quotation of Scripture whose speaker uses divine testimony while taking no oath. It refutes the equivalence on that broad interpretation. -/
theorem quoting_scripture_tests_an_overbroad_definition_of_an_oath_as_any_use_of_divine_testimony
    {A : Type}
    (usesDivineTestimony swears : A → Prop)
    (quotation : A)
    (citation : usesDivineTestimony quotation)
    (noOath : ¬ swears quotation) :
    ¬ (∀ a, usesDivineTestimony a ↔ swears a) := fun h => noOath ((h quotation).1 citation)

/-- II-II.89.1, arg. 2. The objection invokes Matthew 5 and Augustine. If an oath renders something to God and merely calling a witness renders nothing, the two descriptions cannot coincide in that case. -/
theorem the_objection_from_rendering_an_oath_requires_calling_a_witness_to_exclude_every_form_of_rendering
    {A : Type}
    (rendersToGod merelyCallsAWitness : A → Prop)
    (oath : A)
    (matthew : rendersToGod oath)
    (proposedOpposition : ∀ a, merelyCallsAWitness a → ¬ rendersToGod a) :
    ¬ merelyCallsAWitness oath := fun h => proposedOpposition oath h matthew

/-- II-II.89.1, arg. 3. The objection distinguishes the roles of judge and witness when the Psalmist invokes judgment. One person can occupy both roles unless a further premise excludes the conjunction. -/
theorem distinct_offices_do_not_require_distinct_officeholders_at_every_invocation
    {P : Type}
    (judge witness : P → Prop)
    (invoked : P)
    (judgment : judge invoked)
    (manifestation : witness invoked) :
    ¬ (∀ p, judge p → ¬ witness p) := fun h => h invoked judgment manifestation

/-- II-II.89.1, s. c.. Augustine supplies the signification of the formula. An utterance of that formula can therefore invoke a witness without spelling out the word witness. -/
theorem augustines_interpretation_treats_an_oath_by_god_as_a_formula_calling_god_to_witness
    {S : Type}
    (formulaByGod callsGodWitness spellsWitness : S → Prop)
    (utterance : S)
    (words : formulaByGod utterance)
    (augustine : ∀ s, formulaByGod s → callsGodWitness s)
    (abbreviated : ¬ spellsWitness utterance) :
    ∃ s, callsGodWitness s ∧ ¬ spellsWitness s := ⟨utterance, augustine utterance words, abbreviated⟩

/-- II-II.89.1, ad 1. The reply distinguishes two speech acts with the same ultimate witness. The quotation uses testimony already given, while the oath calls on God to testify. -/
theorem an_authority_already_given_can_be_used_without_requesting_a_new_testimony
    {A : Type}
    (usesGivenTestimony requestsTestimony swears : A → Prop)
    (citation : A)
    (scripture : usesGivenTestimony citation)
    (given : ¬ requestsTestimony citation)
    (appeal : ∀ a, swears a → requestsTestimony a) :
    usesGivenTestimony citation ∧ ¬ swears citation := ⟨scripture, fun h => given (appeal citation h)⟩

/-- II-II.89.1, ad 2. Aquinas offers two readings of rendering. The promiser may fulfill the undertaking or the speaker may acknowledge divine knowledge and truth in the very act of invocation. -/
theorem rendering_an_oath_can_refer_to_performance_or_to_the_acknowledgment_in_invoking_god
    {A : Type}
    (performsUndertaking invokesInfallibleWitness acknowledgesTruth rendersToGod : A → Prop)
    (act : A)
    (readings : performsUndertaking act ∨ invokesInfallibleWitness act)
    (performance : ∀ a, performsUndertaking a → rendersToGod a)
    (recognition : ∀ a, invokesInfallibleWitness a → acknowledgesTruth a)
    (honor : ∀ a, acknowledgesTruth a → rendersToGod a) :
    rendersToGod act := readings.elim (performance act) (fun h => honor act (recognition act h))

/-- II-II.89.1, ad 3. The reply says that revealing what is hidden makes the invoked one a witness. On the account of divine judgment Aquinas describes, it can also disclose the truth of the assertion. -/
theorem manifesting_the_truth_by_judgment_explains_how_god_can_be_named_under_both_offices
    {A : Type}
    (exercisesJudgment makesTruthManifest givesWitness : A → Prop)
    (judgment : A)
    (judges : exercisesJudgment judgment)
    (discloses : makesTruthManifest judgment)
    (witnessing : ∀ a, makesTruthManifest a → givesWitness a) :
    ∃ a, exercisesJudgment a ∧ givesWitness a := ⟨judgment, judges, witnessing judgment discloses⟩

/-- II-II.89.2, arg. 1. The objector takes Matthew 5 and James 5 without qualification. Under that reading any proposed lawful oath would be both forbidden and lawful. -/
theorem an_unrestricted_reading_of_the_prohibition_in_matthew_and_james_excludes_every_lawful_oath
    {A : Type}
    (oath forbidden lawful : A → Prop)
    (blanketReading : ∀ a, oath a → forbidden a)
    (law : ∀ a, forbidden a → ¬ lawful a) :
    ¬ (∃ a, oath a ∧ lawful a) := fun ⟨a, sworn, licit⟩ => law a (blanketReading a sworn) licit

/-- II-II.89.2, arg. 2. The objector joins the bad tree of Matthew 7 to Matthew 5. The deduction assumes that everything occasioned by an evil is morally evil in itself. -/
theorem the_bad_tree_analogy_requires_the_bad_origin_to_be_attributable_to_the_very_act_being_judged
    {A : Type}
    (occasionedByEvil wrong lawful : A → Prop)
    (oath : A)
    (matthew : occasionedByEvil oath)
    (analogy : ∀ a, occasionedByEvil a → wrong a)
    (norm : ∀ a, wrong a → ¬ lawful a) :
    ¬ lawful oath := norm oath (analogy oath matthew)

/-- II-II.89.2, arg. 3. The objector invokes Deuteronomy 6. To reach the proposed prohibition the appeal must be subsumed under a request testing divine providence. -/
theorem the_objection_from_testing_god_equates_an_appeal_to_testimony_with_a_demand_for_a_sign
    {A : Type}
    (seeksTestimony demandsTest testsGod : A → Prop)
    (oath : A)
    (appeal : seeksTestimony oath)
    (identification : ∀ a, seeksTestimony a → demandsTest a)
    (deuteronomy : ∀ a, demandsTest a → testsGod a) :
    testsGod oath := deuteronomy oath (identification oath appeal)

/-- II-II.89.2, s. c.. The contrary takes swearing by the divine name in Deuteronomy 6 as an authorized case. A case under a positive precept defeats a universal prohibition. -/
theorem deuteronomys_positive_injunction_precludes_the_unqualified_prohibition_of_every_oath
    {A : Type}
    (oath positivelyEnjoined forbidden : A → Prop)
    (namedInvocation : A)
    (sworn : oath namedInvocation)
    (deuteronomy : positivelyEnjoined namedInvocation)
    (consistency : ∀ a, positivelyEnjoined a → ¬ forbidden a) :
    ¬ (∀ a, oath a → forbidden a) := fun h => consistency namedInvocation deuteronomy (h namedInvocation sworn)

/-- II-II.89.2, ad 1. Aquinas cites Augustine on Paul’s letters. If the apostolic examples are justified, the prohibition cannot cover every oath. Deliberate writing also illustrates his distinction about the danger of habitual speech. -/
theorem apostolic_written_oaths_test_the_reading_that_christs_words_prohibit_every_instance
    {A : Type}
    (writtenOath justifiedOath prohibited : A → Prop)
    (letter : A)
    (paul : writtenOath letter)
    (authorized : justifiedOath letter)
    (norm : ∀ a, justifiedOath a → ¬ prohibited a) :
    ¬ (∀ a, writtenOath a → prohibited a) := fun h => norm letter authorized (h letter paul)

/-- II-II.89.2, ad 2. Augustine locates the weakness giving occasion to the oath in the hearer. Its place in the explanation gives no universal implication from such an occasion to a wicked act by the speaker. -/
theorem a_hearers_weakness_can_occasion_an_oath_without_becoming_a_fault_of_its_speaker
    {A : Type}
    (occasionedByHearerWeakness speakerUsesWell speakerAtFault : A → Prop)
    (persuaded : A)
    (occasion : occasionedByHearerWeakness persuaded)
    (prudentUse : speakerUsesWell persuaded)
    (norm : ∀ a, speakerUsesWell a → ¬ speakerAtFault a) :
    ¬ (∀ a, occasionedByHearerWeakness a → speakerAtFault a) := fun h => norm persuaded prudentUse (h persuaded occasion)

/-- II-II.89.2, ad 3. In 1 Corinthians 4 Aquinas locates the manifestation of hidden things in the future. This allows an appeal to divine witness without making a present extraordinary sign a condition. -/
theorem an_oath_can_appeal_to_future_disclosure_without_demanding_a_sign_now
    {A : Type}
    (awaitsDisclosure requiresPresentSign : A → Prop)
    (oath : A)
    (future : awaitsDisclosure oath)
    (noPresentDemand : ¬ requiresPresentSign oath) :
    ¬ (∀ a, awaitsDisclosure a → requiresPresentSign a) := fun h => noPresentDemand (h oath future)

/-- II-II.89.3, arg. 1. The objector appeals to Cicero on truth as a part of justice and to judgment as an act of justice. A general classification entails redundancy here only if it makes the requirements coextensive. -/
theorem the_objection_of_redundancy_requires_the_terms_to_name_the_same_relevant_requirement
    {A : Type}
    (trueSpeech justUndertaking : A → Prop)
    (unjustPromise : A)
    (truth : trueSpeech unjustPromise)
    (wrong : ¬ justUndertaking unjustPromise) :
    ¬ (∀ a, trueSpeech a ↔ justUndertaking a) := fun h => wrong ((h unjustPromise).1 truth)

/-- II-II.89.3, arg. 2. To establish the alleged insufficiency a case must meet all the listed requirements and fail a further necessary one. The example explains what the objection has to supply. -/
theorem the_objection_from_devotion_and_faith_requires_some_swearer_who_meets_the_list_and_still_lacks_a_requisite
    {A : Type}
    (listedConditions hasFaith goodUse : A → Prop)
    (instanceOfOath : A)
    (three : listedConditions instanceOfOath)
    (missing : ¬ hasFaith instanceOfOath)
    (need : ∀ a, goodUse a → hasFaith a) :
    ¬ (∀ a, listedConditions a → goodUse a) := fun h => missing (need instanceOfOath (h instanceOfOath three))

/-- II-II.89.3, arg. 3. The objection invokes 1 Timothy 5 about prior judgment. The common rule extends to an oath by inclusion among human acts. Its application alone supplies no comparative ranking of risks. -/
theorem a_requirement_of_all_human_acts_also_applies_to_an_oath_but_its_frequency_does_not_decide_its_urgency
    {A : Type}
    (humanAct oath needsJudgment : A → Prop)
    (included : ∀ a, oath a → humanAct a)
    (general : ∀ a, humanAct a → needsJudgment a) :
    ∀ a, oath a → needsJudgment a := fun a h => general a (included a h)

/-- II-II.89.3, s. c. Jeremiah's three conditions give three different failure cases. -/
def fitsJeremiahsRule (truth discretion justice : Bool) : Bool :=
  truth && discretion && justice

theorem jeremiahs_three_conditions_have_distinct_failures_of_truth_judgment_and_justice :
    fitsJeremiahsRule true true true = true ∧
    fitsJeremiahsRule false true true = false ∧
    fitsJeremiahsRule true false true = false ∧
    fitsJeremiahsRule true true false = false := by decide

/-- II-II.89.3, ad 1. The reply takes judgment as discretion and truth as a condition of speech. Applying the earlier result shows how truth and justice can be tested separately. -/
theorem truth_as_a_condition_of_speech_need_not_make_a_promise_just_in_its_matter
    {A : Type}
    (truthful justContent goodUse : A → Prop)
    (oath : A)
    (truth : truthful oath)
    (injustice : ¬ justContent oath)
    (requirement : ∀ a, goodUse a → justContent a) :
    ¬ (∀ a, truthful a → goodUse a) := Aquinas.OathsAndTestimony.truth_of_an_oath_does_not_make_an_unjust_commitment_good truthful justContent goodUse oath truth injustice requirement

/-- II-II.89.3, ad 2. The reply includes faith and devotion under the speaker’s manner and discretion. Through this interpretation a rule invoking judgment can require both without adding another name to the list. -/
theorem devotion_and_faith_can_belong_to_the_sworn_acts_manner_through_discretion
    {A : Type}
    (properUse discretion faith devotion : A → Prop)
    (judgment : ∀ a, properUse a → discretion a)
    (includedFaith : ∀ a, discretion a → faith a)
    (includedDevotion : ∀ a, discretion a → devotion a) :
    ∀ a, properUse a → faith a ∧ devotion a := fun a h => ⟨includedFaith a (judgment a h), includedDevotion a (judgment a h)⟩

/-- II-II.89.3, ad 3. Aquinas combines the dignity of the witness and human liability to err. These jointly supply a reason for heightened attention even if a prior judgment is required of other acts as well. -/
theorem shared_rules_can_require_special_care_when_an_oath_joins_divine_witness_to_fallible_speech
    {A : Type}
    (invokesGod fallibleSpeech needsSpecialCare : A → Prop)
    (oath : A)
    (witness : invokesGod oath)
    (speech : fallibleSpeech oath)
    (reason : ∀ a, invokesGod a → fallibleSpeech a → needsSpecialCare a) :
    ∃ a, invokesGod a ∧ needsSpecialCare a := ⟨oath, witness, reason oath witness speech⟩

end Aquinas.GivenTestimonyAndTheConditionsOfSwearingDisputed
