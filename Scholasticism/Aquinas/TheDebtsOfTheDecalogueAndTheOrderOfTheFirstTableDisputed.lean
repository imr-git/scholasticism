import Scholasticism.Aquinas.FilialWorshipAndTwoCorrespondencesOfTheBeatitudesDisputed
import Scholasticism.Aquinas.DecalogueAndJustice
import Scholasticism.Aquinas.MoralDecalogue
import Scholasticism.Aquinas.Names

namespace Aquinas.TheDebtsOfTheDecalogueAndTheOrderOfTheFirstTableDisputed

/-- II-II.122.1, arg. 1. Aristotle’s statement about acquiring every virtue and the status of the Decalogue as first principles motivate the objection. To make the conclusion follow one must give each first precept the whole law’s scope. -/
theorem the_universal_scope_of_the_laws_educational_end_need_not_be_the_immediate_scope_of_every_first_precept
    {C : Type}
    (firstPrecept aimsAtAllVirtues immediatelyConcernsAll : C → Prop)
    (command : C)
    (initial : firstPrecept command)
    (systemAim : ∀ c, firstPrecept c → aimsAtAllVirtues c)
    (transfer : ∀ c, aimsAtAllVirtues c → immediatelyConcernsAll c) :
    immediatelyConcernsAll command := transfer command (systemAim command initial)

/-- II-II.122.1, arg. 2. The objection distinguishes moral and judicial precepts. Its inference depends on the claim that no precept about justice can be a moral principle. -/
theorem the_distinction_between_moral_and_judicial_precepts_would_exclude_justice_only_if_all_justice_precepts_were_judicial_determinations
    {C : Type}
    (judicial aboutJustice : C → Prop)
    (precept : C)
    (moralRatherThanJudicial : ¬ judicial precept)
    (exhausts : ∀ c, aboutJustice c → judicial c) :
    ¬ aboutJustice precept := fun h => moralRatherThanJudicial (exhausts precept h)

/-- II-II.122.1, arg. 3. The objector points to public responsibilities absent from the Ten Commandments. The conclusion requires the premise that first principles concerned with justice list all particular offices. -/
theorem the_omission_of_particular_public_offices_challenges_the_classification_only_if_the_decalogue_must_specify_every_civic_duty
    {C : Type}
    (particularCivicDuty named : C → Prop)
    (office : C)
    (civic : particularCivicDuty office)
    (unlisted : ¬ named office) :
    ¬ (∀ c, particularCivicDuty c → named c) := fun h => unlisted (h office civic)

/-- II-II.122.1, arg. 4. The objection classifies the tables by love of God and neighbor. Its inference concerns whether a command directed to charity can immediately prescribe what is due to another. -/
theorem the_two_tables_of_love_would_exclude_immediate_acts_of_justice_only_if_end_and_object_were_exclusive
    {C : Type}
    (aimsAtCharity immediatelyJust : C → Prop)
    (command : C)
    (tables : aimsAtCharity command)
    (exclusion : ∀ c, aimsAtCharity c → ¬ immediatelyJust c) :
    ¬ immediatelyJust command := exclusion command tables

/-- II-II.122.1, s. c.. The contrary asks the reader to go through the commands in turn. Its classification combines their order to another with the account of justice as governing this relation of debt. -/
theorem the_common_other_directed_character_of_the_ten_commands_supplies_the_contrarys_argument_for_justice
    {C : Type}
    (inDecalogue directsToAnother concernsJustice : C → Prop)
    (enumeration : ∀ c, inDecalogue c → directsToAnother c)
    (debt : ∀ c, directsToAnother c → concernsJustice c) :
    ∀ c, inDecalogue c → concernsJustice c := fun c h => debt c (enumeration c h)

/-- II-II.122.1, ad 1. Aquinas answers that the law leads people toward virtue in an order beginning with manifest obligation. The earlier moral theory of the Decalogue gives the structure of consequence from a principle through a command to a further duty. -/
theorem the_order_of_instruction_can_begin_with_a_manifest_debt_and_extend_to_a_further_moral_conclusion
    {P : Type}
    (entails : P → P → Prop)
    (selfEvident command furtherDuty : P)
    (firstStep : entails selfEvident command)
    (specification : entails command furtherDuty)
    (transitive : ∀ x y z, entails x y → entails y z → entails x z) :
    entails selfEvident furtherDuty := Aquinas.MoralDecalogue.the_decalogue_mediates_two_orders_of_inference entails selfEvident command furtherDuty firstStep specification transitive

/-- II-II.122.1, ad 2. The reply calls judicial and ceremonial commands determinations of moral precepts in relation to neighbor and God respectively. The earlier example of false judgment instantiates the first relation. -/
theorem a_judicial_determination_can_fall_under_a_moral_prohibition_while_remaining_more_specific
    {A : Type}
    (falseJudgment falseWitness prohibited : A → Prop)
    (verdict : A)
    (caseOfFalseJudgment : falseJudgment verdict)
    (judicialDetermination : ∀ a, falseJudgment a → falseWitness a)
    (command : ∀ a, falseWitness a → prohibited a) :
    prohibited verdict := Aquinas.MoralDecalogue.a_further_moral_precept_can_specify_false_witness falseJudgment falseWitness prohibited verdict caseOfFalseJudgment judicialDetermination command

/-- II-II.122.1, ad 3. Aquinas assigns arrangements varying with the persons involved to judicial determinations. Two offices can fall under the same general norm while calling for different particular actions. -/
theorem variable_civic_duties_leave_room_for_particular_determinations_beneath_a_common_moral_principle
    {P C A : Type}
    (principle : P → C)
    (assignedAct : P → A)
    (first second : P)
    (samePrinciple : principle first = principle second)
    (differentOffice : assignedAct first ≠ assignedAct second) :
    ¬ (∀ p q, principle p = principle q → assignedAct p = assignedAct q) := fun h => differentOffice (h first second samePrinciple)

/-- II-II.122.1, ad 4. The reply reads 1 Timothy 1 on charity as the end of the commandment. The earlier question on charity supplies the common end for two different commands, and a separate premise identifies their immediate acts. -/
theorem the_end_of_charity_can_order_precepts_whose_immediate_acts_are_acts_of_justice
    {C E : Type}
    (numbered immediateJustice : C → Prop)
    (isEndOf : E → C → Prop)
    (charity : E)
    (first second : C)
    (two : numbered first ∧ numbered second)
    (endRule : ∀ c, numbered c → isEndOf charity c)
    (acts : immediateJustice first ∧ immediateJustice second) :
    (isEndOf charity first ∧ isEndOf charity second) ∧ immediateJustice first ∧ immediateJustice second := ⟨Aquinas.ThePrinciplesAndConsequencesOfCharityDisputed.an_end_to_which_every_decalogue_precept_is_ordered_need_not_be_one_more_numbered_entry numbered isEndOf charity first second two endRule,acts⟩

/-- II-II.122.2, arg. 1. The objector compares honoring parents with the more stringent obligation to God in Hebrews 12. It infers a positive statement of the first commandment from this ordering. -/
theorem the_appeal_to_greater_divine_debt_does_not_determine_sentence_polarity_without_an_ordering_assumption
    {C : Type}
    (higherDebt : C → C → Prop)
    (affirmative : C → Prop)
    (divine parental : C)
    (hebrews : higherDebt divine parental)
    (honor : affirmative parental)
    (transfer : ∀ a b, higherDebt a b → affirmative b → affirmative a) :
    affirmative divine := transfer divine parental hebrews honor

/-- II-II.122.2, arg. 2. The objection counts distinct clauses concerning other gods, images and worship, then invokes the unity of religion. Its premise of a single act must be extended to a one-to-one rule for verbal clauses. -/
theorem three_prohibitions_would_require_three_distinct_virtues_only_if_one_virtue_entailed_one_clause
    {C V : Type}
    (servesVirtue : C → V)
    (first second : C)
    (sameVirtue : servesVirtue first = servesVirtue second)
    (uniqueClause : ∀ a b, servesVirtue a = servesVirtue b → a = b) :
    first = second := uniqueClause first second sameVirtue

/-- II-II.122.2, arg. 3. Augustine reads the first commandment against superstition. The objection identifies express mention of idolatry with a failure to reach every related instance. -/
theorem the_objection_from_superstitions_beyond_idolatry_requires_the_principal_prohibition_to_have_only_one_application
    {A : Type}
    (superstitious expresslyIdolatrous : A → Prop)
    (other : A)
    (superstition : superstitious other)
    (notExpressCase : ¬ expresslyIdolatrous other) :
    ¬ (∀ a, superstitious a → expresslyIdolatrous a) := fun h => notExpressCase (h other superstition)

/-- II-II.122.2, s. c.. The contrary appeals simply to the authority of Scripture. Taking the first commandment as given, the answer explains the negative form through the need to remove an impediment to true worship. The model derives the incompatibility of the opposed allegiances. -/
theorem the_scriptural_form_appealed_to_in_the_contrary_is_the_negative_exclusion_explained_in_the_answer
    {A : Type}
    (clingsToFalseGod readyForTrueWorship : A → Prop)
    (person : A)
    (allegiance : clingsToFalseGod person)
    (obstacle : ∀ a, clingsToFalseGod a → ¬ readyForTrueWorship a) :
    ¬ readyForTrueWorship person := obstacle person allegiance

/-- II-II.122.2, ad 1. Aquinas distinguishes natural priority from the order of becoming good. An impediment can have to be removed before the positive act is feasible, while the positive act provides the reason for its removal. -/
theorem the_priority_of_affirmation_in_nature_does_not_make_it_the_first_requirement_in_instruction
    {A : Type}
    (beforeInFormation beforeInAccount : A → A → Prop)
    (removal worship : A)
    (preparation : beforeInFormation removal worship)
    (explanation : beforeInAccount worship removal)
    (asymmetric : ∀ a b, beforeInAccount a b → ¬ beforeInAccount b a) :
    ¬ (∀ a b, beforeInFormation a b → beforeInAccount a b) := fun h => asymmetric worship removal explanation (h removal worship preparation)

/-- II-II.122.2, ad 2. The reply uses Varro’s account of Roman worship without images and also discusses worship employing images. The two cases defeat restricting all of the prohibited cult to its use of images. -/
theorem the_prohibition_of_false_worship_can_reach_worship_with_or_without_images
    {A : Type}
    (falseWorship employsImage : A → Prop)
    (earlyRoman imageCult : A)
    (varro : falseWorship earlyRoman ∧ ¬ employsImage earlyRoman)
    (otherCase : falseWorship imageCult ∧ employsImage imageCult) :
    (∃ a, falseWorship a ∧ employsImage a) ∧ ¬ (∀ a, falseWorship a → employsImage a) := ⟨⟨imageCult,otherCase⟩,fun h => varro.2 (h earlyRoman varro.1)⟩

/-- II-II.122.2, ad 3. The reply presupposes a theological account of superstition as involving an implicit or explicit allegiance contrary to the first commandment. Its general conclusion depends on that specific premise. -/
theorem aquinas_subsumes_other_forms_of_superstition_under_the_prohibition_by_a_stated_theological_premise
    {A : Type}
    (superstitious alienAllegiance prohibited : A → Prop)
    (theologicalPremise : ∀ a, superstitious a → alienAllegiance a)
    (command : ∀ a, alienAllegiance a → prohibited a) :
    ∀ a, superstitious a → prohibited a := fun a h => command a (theologicalPremise a h)

/-- II-II.122.3, arg. 1. The objection cites glosses on Exodus and Deuteronomy about faith and confession. Its argument from the priority of faith over worship requires transferring that comparison to the principal subjects of the commands. -/
theorem a_mystical_reading_about_faith_could_determine_the_order_of_the_second_precept_only_if_it_gave_the_principal_literal_sense
    {C S : Type}
    (subjectOf : C → S)
    (subjectPrior : S → S → Prop)
    (commandPrior : C → C → Prop)
    (second first : C)
    (reading : subjectPrior (subjectOf second) (subjectOf first))
    (transfer : ∀ a b, subjectPrior (subjectOf a) (subjectOf b) → commandPrior a b) :
    commandPrior second first := transfer second first reading

/-- II-II.122.3, arg. 2. The objector invokes Colossians 3 on deeds and speech in the divine name. Its argument requires taking all such uses as the immediate subject matter of the prohibition. -/
theorem the_breadth_of_all_acts_done_in_the_divine_name_does_not_establish_the_scope_of_the_prohibition_of_vain_invocation
    {A : Type}
    (inDivineName underProhibition : A → Prop)
    (praise : A)
    (colossians : inDivineName praise)
    (scope : ∀ a, inDivineName a → underProhibition a) :
    underProhibition praise := scope praise colossians

/-- II-II.122.3, arg. 3. Judgment and justice supply distinct tests even where the oath is true. -/
theorem the_objection_about_judgment_truth_and_justice_uses_three_distinct_requirements_of_an_oath :
    Aquinas.GivenTestimonyAndTheConditionsOfSwearingDisputed.fitsJeremiahsRule true false true = false ∧
    Aquinas.GivenTestimonyAndTheConditionsOfSwearingDisputed.fitsJeremiahsRule true true false = false :=
  Aquinas.WhatIsSwornAndWhatTheSpeakerBelievesDisputed.jeremiahs_three_distinct_failures_of_an_oath_do_not_all_involve_a_materially_false_statement

/-- II-II.122.3, arg. 4. The objection compares the gravity of blasphemy with perjury. It assumes that the Decalogue should explicitly name the gravest fault before a commoner one. -/
theorem ranking_precepts_by_the_gravity_of_the_fault_alone_would_favor_a_prohibition_of_blasphemy
    {A : Type}
    (graver priorityForNaming : A → A → Prop)
    (blasphemy perjury : A)
    (comparison : graver blasphemy perjury)
    (rankRule : ∀ a b, graver a b → priorityForNaming a b) :
    priorityForNaming blasphemy perjury := rankRule blasphemy perjury comparison

/-- II-II.122.3, arg. 5. The objection takes plurality of names as a reason to object to the singular in the command. The First Part supplies the relevant distinction between a common referent and different modes of conception. -/
theorem the_multiple_divine_names_challenge_the_singular_command_only_if_each_name_has_a_distinct_referent
    {G E : Type}
    (referent : G → E)
    (first second : G)
    (distinctNames : first ≠ second)
    (distinctReference : ∀ a b, referent a = referent b → a = b) :
    referent first ≠ referent second := fun h => distinctNames (distinctReference first second h)

/-- II-II.122.3, s. c.. The contrary invokes the authority of Scripture. The answer supplies an order of instruction based on accepting whom one worships as a condition for honoring that one in speech. The proof takes the scriptural order as the order being explained. -/
theorem scriptural_order_can_be_explained_by_what_the_second_commandment_presupposes_of_the_first
    {A : Type}
    (presupposes taughtBefore : A → A → Prop)
    (dueReverence rightRecipient : A)
    (dependence : presupposes dueReverence rightRecipient)
    (pedagogy : ∀ a b, presupposes a b → taughtBefore b a) :
    taughtBefore rightRecipient dueReverence := Aquinas.DecalogueAndJustice.accepting_the_one_worshipped_precedes_honoring_that_one_duly presupposes taughtBefore dueReverence rightRecipient dependence pedagogy

/-- II-II.122.3, ad 1. Aquinas distinguishes the glosses from the literal exposition he cites in Deuteronomy. A different interpretive level allows a reading concerning faith without identifying that reading with the literal object he assigns to the command. -/
theorem the_reply_retains_the_mystical_expositions_of_the_command_and_specifies_its_literal_reading_as_an_oath_about_what_is_not
    {R : Type}
    (literal mystical : R → Prop)
    (oathReading glossOnFaith : R)
    (literalOath : literal oathReading)
    (mysticalGloss : mystical glossOnFaith)
    (level : ¬ literal glossOnFaith) :
    mystical glossOnFaith ∧ oathReading ≠ glossOnFaith := ⟨mysticalGloss,fun h => level (h ▸ literalOath)⟩

/-- II-II.122.3, ad 2. The reply identifies calling God as witness as the ordinary immediate subject, and takes other disordered uses of the divine name to fall under the prohibition by extension. -/
theorem the_prohibition_has_an_immediate_application_to_oaths_and_a_wider_consequential_application_to_disordered_invocation
    {A : Type}
    (disorderedOath otherDisorderedUse prohibited : A → Prop)
    (immediate : ∀ a, disorderedOath a → prohibited a)
    (byExtension : ∀ a, otherDisorderedUse a → prohibited a) :
    ∀ a, disorderedOath a ∨ otherDisorderedUse a → prohibited a := fun a h => h.elim (immediate a) (byExtension a)

/-- II-II.122.3, ad 3. Aquinas explains in what sense an oath about what is not can be vain in itself. The previous theorem on perjury distinguishes that defect from thoughtlessness in the speaker who happens to speak truly. -/
theorem indiscretion_can_endanger_truth_without_making_a_particular_oath_materially_false
    {A : Type}
    (rash atRisk materiallyFalse : A → Prop)
    (oath : A)
    (careless : rash oath)
    (danger : ∀ a, rash a → atRisk a)
    (happensTrue : ¬ materiallyFalse oath) :
    atRisk oath ∧ ¬ materiallyFalse oath := Aquinas.WhatIsSwornAndWhatTheSpeakerBelievesDisputed.the_danger_of_swearing_indiscreetly_differs_from_uttering_a_falsehood_on_this_occasion rash atRisk materiallyFalse oath careless danger happensTrue

/-- II-II.122.3, ad 4. Aquinas compares the order of a science’s common teaching with that of the first moral precepts. An order of presentation guided by frequency can diverge from the ranking by gravity. -/
theorem instruction_in_common_occurrences_can_precede_instruction_in_a_rarer_more_serious_fault
    {A : Type}
    (commoner graver earlierInstruction : A → A → Prop)
    (perjury blasphemy : A)
    (frequency : commoner perjury blasphemy)
    (severity : graver blasphemy perjury)
    (pedagogy : ∀ a b, commoner a b → earlierInstruction a b) :
    earlierInstruction perjury blasphemy ∧ graver blasphemy perjury := ⟨pedagogy perjury blasphemy frequency,severity⟩

/-- II-II.122.3, ad 5. Aquinas explains the command’s singular by the one divine reality signified. The First Part’s result on divine naming provides the common referent while preserving the difference between the names’ conceptions. -/
theorem one_divine_referent_can_ground_reverence_under_multiple_nonsynonymous_names
    {E F G : Type}
    (god : E)
    (first second : G)
    (referent : G → E)
    (sense : G → F)
    (synonymous : G → G → Prop)
    (firstName : referent first = god)
    (secondName : referent second = god)
    (concepts : sense first ≠ sense second)
    (synonymy : ∀ a b, synonymous a b → sense a = sense b) :
    referent first = referent second ∧ ¬ synonymous first second := Aquinas.Prima.one_referent_diverse_conceptions E F G god first second referent sense synonymous firstName secondName concepts synonymy

end Aquinas.TheDebtsOfTheDecalogueAndTheOrderOfTheFirstTableDisputed
