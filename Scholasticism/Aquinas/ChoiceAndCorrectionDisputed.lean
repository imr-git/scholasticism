import Scholasticism.Aquinas.JurisdictionAndCareDisputed
import Scholasticism.Aquinas.FaithHeresy

namespace Aquinas.ChoiceAndCorrectionDisputed

/-- II-II.11.1, arg. 1. The objection reads Jerome’s etymology through election of an opinion and reasons from the appetite’s role in choosing. -/
theorem classifying_an_act_only_by_the_faculty_of_choice_would_displace_its_intellectual_object
    {A : Type}
    (chosenByAppetite solelyAppetitive intellectualRefusal : A → Prop)
    (selection : A)
    (elective : chosenByAppetite selection)
    (proposedClassification : ∀ a, chosenByAppetite a → solelyAppetitive a)
    (exclusive : ∀ a, solelyAppetitive a → ¬ intellectualRefusal a) :
    ¬ intellectualRefusal selection := exclusive selection (proposedClassification selection elective)

/-- II-II.11.1, arg. 2. The objection invokes Augustine’s account of a search for status or glory and assigns the act to the vice indicated by that end. -/
theorem a_temporal_reward_can_be_a_remote_motive_for_formulating_a_doctrinal_position
    {A : Type}
    (pursuesStatus motivatedByPride : A → Prop)
    (choice : A)
    (temporalMotive : pursuesStatus choice)
    (endRule : ∀ a, pursuesStatus a → motivatedByPride a) :
    ∃ a, pursuesStatus a ∧ motivatedByPride a := ⟨choice, temporalMotive, endRule choice temporalMotive⟩

/-- II-II.11.1, arg. 3. The objection reads Paul’s inclusion of sects among works of the flesh as incompatible with an intellectual act. -/
theorem taking_two_descriptions_as_exclusive_would_set_a_work_of_the_flesh_outside_intellectual_faults
    {A : Type}
    (workOfFlesh intellectualFault : A → Prop)
    (sectarianChoice : A)
    (galatians : workOfFlesh sectarianChoice)
    (proposedExclusion : ∀ a, workOfFlesh a → ¬ intellectualFault a) :
    ¬ intellectualFault sectarianChoice := proposedExclusion sectarianChoice galatians

/-- II-II.11.1, s. c.. The counterargument treats opposition between true and false propositions as bearing on the relation to faith. -/
theorem the_false_content_of_an_opinion_can_be_opposed_to_a_truth_professed
    {C : Type}
    (affirms contraryToRule conflictsWithProfession : C → Prop)
    (teaching : C)
    (position : affirms teaching)
    (falsehood : contraryToRule teaching)
    (faithRule : ∀ c, affirms c → contraryToRule c → conflictsWithProfession c) :
    conflictsWithProfession teaching := faithRule teaching position falsehood

/-- II-II.11.1, ad 1. Aquinas compares the will’s role in choosing a teaching with its role in moving an act of faith. -/
theorem choosing_which_claim_to_admit_can_move_the_intellect_that_judges_it
    {A P : Type}
    (moves elicits : P → A → Prop)
    (will intellect : P)
    (judgmentAct : A)
    (choice : moves will judgmentAct)
    (assent : elicits intellect judgmentAct)
    (powers : will ≠ intellect) :
    ∃ a, moves will a ∧ elicits intellect a ∧ will ≠ intellect := ⟨judgmentAct, choice, assent, powers⟩

/-- II-II.11.1, ad 2. Aquinas gives the action its species by its immediate end and an additional causal description from the more remote end pursued. -/
theorem an_immediate_object_and_a_remote_end_can_supply_different_descriptions_of_one_action
    {A E : Type}
    (immediate remote : A → E → Prop)
    (doctrinalChoice : A)
    (opinion glory : E)
    (selectedClaim : immediate doctrinalChoice opinion)
    (ulteriorEnd : remote doctrinalChoice glory)
    (distinctEnds : opinion ≠ glory) :
    ∃ a, ∃ x y, x ≠ y ∧ immediate a x ∧ remote a y := ⟨doctrinalChoice, opinion, glory, distinctEnds, selectedClaim, ulteriorEnd⟩

/-- II-II.11.1, ad 3. The reply interprets flesh in relation to the end sought or the imagination involved and distinguishes this cause from the proximate act. -/
theorem a_sensible_or_imaginative_cause_can_move_an_act_with_an_intellectual_object
    {A : Type}
    (sensibleMotive intellectualObject : A → Prop)
    (choice : A)
    (motive : sensibleMotive choice)
    (judgmentAct : intellectualObject choice) :
    ¬ (∀ a, sensibleMotive a → ¬ intellectualObject a) := fun h => h choice motive judgmentAct

/-- II-II.11.2, arg. 1. The objection cites Isidore’s examples of Jewish and Pharisaic sects to raise a question about the term’s specific object. -/
theorem historically_diverse_uses_of_the_word_sect_need_not_designate_a_dispute_about_christian_articles
    {A : Type}
    (calledSect disputesChristianArticle : A → Prop)
    (ancientCase : A)
    (historicalUsage : calledSect ancientCase)
    (differentContext : ¬ disputesChristianArticle ancientCase) :
    ¬ (∀ a, calledSect a → disputesChristianArticle a) := fun h => differentContext (h ancientCase historicalUsage)

/-- II-II.11.2, arg. 2. The objection observes that exegetical wording can be disputed and takes that fact to challenge a definition by believed things. -/
theorem the_objectors_examples_of_words_and_interpretations_require_an_account_of_their_relation_to_content
    {E : Type}
    (mentionsWords concernsInterpretation : E → Prop)
    (disputedReading : E)
    (linguistic : mentionsWords disputedReading)
    (exegetical : concernsInterpretation disputedReading) :
    ∃ e, mentionsWords e ∧ concernsInterpretation e := ⟨disputedReading, linguistic, exegetical⟩

/-- II-II.11.2, arg. 3. The objection cites Jerome and Augustine disagreeing over the continuing status of legal observances. -/
theorem a_disagreement_among_recognized_teachers_supplies_a_counterexample_to_treating_every_difference_as_heresy
    {D : Type}
    (concernsFaith classifiedAsHeresy : D → Prop)
    (scholarlyDispute : D)
    (matter : concernsFaith scholarlyDispute)
    (legitimateDisagreement : ¬ classifiedAsHeresy scholarlyDispute) :
    ¬ (∀ d, concernsFaith d → classifiedAsHeresy d) := fun h => legitimateDisagreement (h scholarlyDispute matter)

/-- II-II.11.2, s. c.. The opposing authority cites Augustine on persistent defense of harmful teaching and applies the condition that the doctrine bears on faith. -/
theorem augustines_diagnostic_requires_persistence_in_the_doctrine_at_issue_after_correction
    {P D : Type}
    (persistsIn : P → D → Prop)
    (harmfulTeaching concernsFaith : D → Prop)
    (person : P)
    (doctrine : D)
    (persistent : persistsIn person doctrine)
    (teaching : harmfulTeaching doctrine)
    (properMatter : ∀ d, harmfulTeaching d → concernsFaith d) :
    ∃ d, persistsIn person d ∧ concernsFaith d := ⟨doctrine, persistent, properMatter doctrine teaching⟩

/-- II-II.11.2, ad 1. Aquinas distinguishes Jewish and Christian contexts by the teaching to which the local use refers. -/
theorem the_relevant_profession_supplies_the_reference_for_a_dispute_within_a_community
    {C D : Type}
    (disputeIn concernsProfession : D → C → Prop)
    (episode : D)
    (community : C)
    (localQuestion : disputeIn episode community)
    (reference : ∀ d c, disputeIn d c → concernsProfession d c) :
    ∃ d, disputeIn d community ∧ concernsProfession d community := ⟨episode, localQuestion, reference episode community localQuestion⟩

/-- II-II.11.2, ad 2. The reply identifies the problem in an interpretation by its contradiction of what has been revealed. The previous conclusion about a necessary consequence applies. -/
theorem theological_consequences_of_a_wording_can_bear_on_the_truth_of_an_article
    (article consequence : Prop)
    (connection : article → consequence)
    (deniedByInterpretation : ¬ consequence) :
    ¬ article := Aquinas.FaithHeresy.a_consequence_can_bear_indirectly_on_an_article article consequence connection deniedByInterpretation

/-- II-II.11.2, ad 3. Aquinas cites Augustine on a person who holds a mistaken view in inherited circumstances, seeks truth and is ready to correct the mistake. -/
theorem an_erroneous_view_held_open_to_correction_can_fail_the_condition_of_obstinacy
    {P : Type}
    (mistaken readyToCorrect obstinate : P → Prop)
    (inquirer : P)
    (errorClaim : mistaken inquirer)
    (willingness : readyToCorrect inquirer)
    (persistence : ∀ p, readyToCorrect p → ¬ obstinate p) :
    ∃ p, mistaken p ∧ ¬ obstinate p := ⟨inquirer, errorClaim, persistence inquirer willingness⟩

/-- II-II.11.3, arg. 1. The objection reads Paul’s admonition in Second Timothy as an argument from the possibility of a return to truth. -/
theorem gentle_correction_requires_allowing_time_for_an_answer
    {A : Type}
    (underAdmonition hasInterval completedAtOnce : A → Prop)
    (firstNotice : A)
    (initial : underAdmonition firstNotice)
    (correction : ∀ a, underAdmonition a → hasInterval a)
    (opportunity : ∀ a, hasInterval a → ¬ completedAtOnce a) :
    ¬ completedAtOnce firstNotice := Aquinas.FaithHeresy.seeking_correction_presupposes_time_for_an_answer underAdmonition hasInterval completedAtOnce firstNotice initial correction opportunity

/-- II-II.11.3, arg. 2. The objection invokes First Corinthians 11 on revealing those who are approved and appeals to that good in the dispute about toleration. -/
theorem the_manifestation_of_constancy_is_a_possible_good_arising_from_a_doctrinal_trial
    {E : Type}
    (occasionsTest displaysConstancy : E → Prop)
    (disagreement : E)
    (occasion : occasionsTest disagreement)
    (paulineReading : ∀ e, occasionsTest e → displaysConstancy e) :
    ∃ e, occasionsTest e ∧ displaysConstancy e := ⟨disagreement, occasion, paulineReading disagreement occasion⟩

/-- II-II.11.3, arg. 3. The objection interprets the subjects of the parable and the command to leave them until harvest as a ground for toleration. -/
theorem reading_the_tares_as_dissenters_yields_the_objections_appeal_for_restraint
    {S : Type}
    (representedByTares leftUntilHarvest : S → Prop)
    (subjectOfReading : S)
    (patristicReading : representedByTares subjectOfReading)
    (parable : ∀ s, representedByTares s → leftUntilHarvest s) :
    leftUntilHarvest subjectOfReading := parable subjectOfReading patristicReading

/-- II-II.11.3, s. c.. In Titus 3 the authority cited describes first and second corrections prior to avoidance; the sequence supplies distinct occasions. -/
theorem the_admonition_in_titus_names_more_than_one_occasion_of_correction
    {T : Type}
    (correction : T → Prop)
    (before : T → T → Prop)
    (first second : T)
    (notices : correction first ∧ correction second)
    (textualOrder : before first second)
    (asymmetric : ∀ a, ¬ before a a) :
    ∃ a b, correction a ∧ correction b ∧ a ≠ b := ⟨first, second, notices.1, notices.2, fun h => asymmetric second (h ▸ textualOrder)⟩

/-- II-II.11.3, ad 1. Aquinas reads Second Timothy’s gentleness with the initial opportunities for correction in Titus; the possibility of responding requires time. -/
theorem the_initial_corrections_provide_a_real_interval_in_the_reading_of_titus
    {A : Type}
    (underAdmonition opportunityToRespond completedWithoutInterval : A → Prop)
    (firstNotice : A)
    (admonition : underAdmonition firstNotice)
    (mercy : ∀ s, underAdmonition s → opportunityToRespond s)
    (interval : ∀ s, opportunityToRespond s → ¬ completedWithoutInterval s) :
    ¬ completedWithoutInterval firstNotice := Aquinas.FaithHeresy.seeking_correction_presupposes_time_for_an_answer underAdmonition opportunityToRespond completedWithoutInterval firstNotice admonition mercy interval

/-- II-II.11.3, ad 2. The reply distinguishes the strengthening of readers and closer study of Scripture from the purpose attributed to the disputed teaching. -/
theorem a_benefit_arising_from_a_dispute_can_differ_from_what_the_disputant_intended
    {E : Type}
    (occasionedStudy intendedStudy : E → Prop)
    (controversy : E)
    (augustinianBenefit : occasionedStudy controversy)
    (unintended : ¬ intendedStudy controversy) :
    ¬ (∀ e, occasionedStudy e → intendedStudy e) := fun h => unintended (h controversy augustinianBenefit)

/-- II-II.11.3, ad 3. The reply explicitly distinguishes excommunication from eradication in the decree it cites. This reading establishes the distinction in ends and scope. -/
theorem spiritual_exclusion_and_physical_eradication_are_distinct_objects_of_the_historical_dispute
    {A : Type}
    (spiritualCensure physicalEradication : A → Prop)
    (exclusion : A)
    (ecclesialMeasure : spiritualCensure exclusion)
    (differentEffect : ¬ physicalEradication exclusion) :
    ¬ (∀ a, spiritualCensure a → physicalEradication a) := fun h => differentEffect (h exclusion ecclesialMeasure)

/-- II-II.11.4, arg. 1. The objection takes Jeremiah 3 as a model and assumes an ecclesial duty to imitate the divine reception it describes. -/
theorem the_call_to_return_in_jeremiah_supports_receiving_the_person_who_returns
    {P : Type}
    (returns receivedByGod oughtToBeReconciled : P → Prop)
    (penitent : P)
    (conversion : returns penitent)
    (jeremiah : ∀ p, returns p → receivedByGod p)
    (imitation : ∀ p, receivedByGod p → oughtToBeReconciled p) :
    oughtToBeReconciled penitent := imitation penitent (jeremiah penitent conversion)

/-- II-II.11.4, arg. 2. The objection reads Christ’s words to Peter in Matthew 18 as placing no numerical limit on forgiving the returning offender. -/
theorem the_injunction_of_repeated_forgiveness_covers_a_return_after_more_than_one_fault
    {P : Type}
    (returns forgiven hasReturnedBefore : P → Prop)
    (penitent : P)
    (present : returns penitent)
    (past : hasReturnedBefore penitent)
    (mattheanRule : ∀ p, returns p → forgiven p) :
    ∃ p, forgiven p ∧ hasReturnedBefore p := ⟨penitent, mattheanRule penitent present, past⟩

/-- II-II.11.4, arg. 3. The objection argues by analogy to a person entering the faith for the first time. -/
theorem a_shared_wish_to_return_supports_equal_reception_only_under_a_rule_insensitive_to_prior_history
    {P : Type}
    (seeksEntry oughtToReceive : P → Prop)
    (newcomer returning : P)
    (requests : seeksEntry newcomer ∧ seeksEntry returning)
    (commonRule : ∀ p, seeksEntry p → oughtToReceive p) :
    oughtToReceive newcomer ∧ oughtToReceive returning := ⟨commonRule newcomer requests.1, commonRule returning requests.2⟩

/-- II-II.11.4, s. c.. The medieval text cited concerns relapse after a formal abjuration. Its described class is narrower than the class of everyone seeking reception. -/
theorem the_decretal_cited_in_the_counterauthority_presupposes_an_earlier_abjuration
    {P : Type}
    (withinDecretalClass abjuredEarlier : P → Prop)
    (newcomer : P)
    (historicalScope : ∀ p, withinDecretalClass p → abjuredEarlier p)
    (firstArrival : ¬ abjuredEarlier newcomer) :
    ¬ withinDecretalClass newcomer := fun h => firstArrival (historicalScope newcomer h)

/-- II-II.11.4, ad 1. The reply distinguishes divine knowledge of penitents from human judgment and still leaves access to penance open. -/
theorem a_judge_lacking_immediate_access_to_the_heart_cannot_infer_sincerity_from_every_profession
    {P : Type}
    (professesReturn certainlyKnownSincere : P → Prop)
    (penitent : P)
    (externalProfession : professesReturn penitent)
    (humanLimit : ¬ certainlyKnownSincere penitent) :
    ¬ (∀ p, professesReturn p → certainlyKnownSincere p) := fun h => humanLimit (h penitent externalProfession)

/-- II-II.11.4, ad 2. The reply restricts the injunction to Peter in Matthew to forgiveness of an offense against Peter and distinguishes the right of third parties. -/
theorem authority_to_forgive_a_personal_offense_differs_from_authority_over_anothers_claim
    {O : Type}
    (ownOffense withinPersonalAuthority : O → Prop)
    (personal thirdParty : O)
    (ownCase : ownOffense personal)
    (ownRight : ∀ x, ownOffense x → withinPersonalAuthority x)
    (otherRight : ¬ withinPersonalAuthority thirdParty) :
    withinPersonalAuthority personal ∧ ¬ withinPersonalAuthority thirdParty := ⟨ownRight personal ownCase, otherRight⟩

/-- II-II.11.4, ad 3. The reply notes the absence of a prior breach by a newcomer and the presence of such a breach when someone has relapsed. -/
theorem a_first_return_and_a_return_after_relapse_differ_in_the_relevant_history
    {P : Type}
    (seeksReception previousReturnBroken : P → Prop)
    (newcomer relapsed : P)
    (requests : seeksReception newcomer ∧ seeksReception relapsed)
    (firstCase : ¬ previousReturnBroken newcomer)
    (secondCase : previousReturnBroken relapsed) :
    (∃ p, seeksReception p ∧ ¬ previousReturnBroken p) ∧ ∃ p, seeksReception p ∧ previousReturnBroken p := ⟨⟨newcomer, requests.1, firstCase⟩, relapsed, requests.2, secondCase⟩

end Aquinas.ChoiceAndCorrectionDisputed
