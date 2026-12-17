import Scholasticism.Aquinas.WarrantForAReportedSignAndTheMeaningOfWordsDisputed
import Scholasticism.Aquinas.TestingGod

namespace Aquinas.AppealInNeedAndTheGroundsForAskingASignDisputed

/-- II-II.97.1, arg. 1. The objector widens the comparison to tests by God, another person and an adversary. A test directed to something other than power is enough to defeat an exhaustive definition for the human case. -/
theorem not_every_test_of_a_person_is_a_test_of_that_persons_power
    {A : Type}
    (testsPerson triesPower : A → Prop)
    (inquiry : A)
    (instanceOfTest : testsPerson inquiry)
    (differentObject : ¬ triesPower inquiry) :
    ¬ (∀ a, testsPerson a → triesPower a) := fun h => differentObject (h inquiry instanceOfTest)

/-- II-II.97.1, arg. 2. The objection notes petitions of saints in the miracle narratives. A petition may expect an effect Aquinas attributes to divine power without being a gratuitous trial of that power. -/
theorem a_miracle_requested_for_a_good_reason_limits_a_definition_based_only_on_expecting_divine_power
    {A : Type}
    (expectsDivineEffect gratuitousTrial : A → Prop)
    (prayer : A)
    (petition : expectsDivineEffect prayer)
    (fittingReason : ¬ gratuitousTrial prayer) :
    ¬ (∀ a, expectsDivineEffect a → gratuitousTrial a) := fun h => fittingReason (h prayer petition)

/-- II-II.97.1, arg. 3. The objection cites Ambrose on apostolic preaching and the story of Agatha. An exemplary motive in a specified case gives no universal permission to abandon available ordinary means. -/
theorem examples_of_reliance_on_god_are_not_enough_to_make_every_omission_of_ordinary_aid_a_virtue
    {A : Type}
    (reliesOnGod permissibleOmission : A → Prop)
    (preacher gratuitousOmission : A)
    (apostolicCase : reliesOnGod preacher ∧ permissibleOmission preacher)
    (parallel : reliesOnGod gratuitousOmission)
    (noNeed : ¬ permissibleOmission gratuitousOmission) :
    permissibleOmission preacher ∧ ¬ (∀ a, reliesOnGod a → permissibleOmission a) := ⟨apostolicCase.2, fun h => noNeed (h gratuitousOmission parallel)⟩

/-- II-II.97.1, s. c.. The contrary cites Augustine on Christ acting to avoid danger. Accepting an ordinary means and trusting divine providence can coincide, against a supposition that the former invariably expresses unbelief. -/
theorem augustines_example_of_christs_use_of_available_means_is_compatible_with_trust_in_god
    {A : Type}
    (usesOrdinaryMeans trustsGod : A → Prop)
    (exampleOfChrist : A)
    (means : usesOrdinaryMeans exampleOfChrist)
    (trust : trustsGod exampleOfChrist) :
    ¬ (∀ a, usesOrdinaryMeans a → ¬ trustsGod a) := fun h => h exampleOfChrist means trust

/-- II-II.97.1, ad 1. The reply points to human experiments in whether another can, knows how to, or is willing to help or impede. A test directed to willingness can leave ability presupposed. -/
theorem the_object_of_a_practical_test_can_be_ability_knowledge_or_willingness_to_help
    {A : Type}
    (testsWillingness testsAbility : A → Prop)
    (proposal : A)
    (willQuestion : testsWillingness proposal)
    (capabilityKnown : ¬ testsAbility proposal) :
    ∃ a, testsWillingness a ∧ ¬ testsAbility a := ⟨proposal, willQuestion, capabilityKnown⟩

/-- II-II.97.1, ad 2. Aquinas cites necessity or genuine benefit as giving the petition an end beyond the experiment itself. The earlier result supplies the necessary-case inference. -/
theorem an_appeal_in_genuine_need_falls_outside_the_gratuitous_trial_named_in_the_objection
    {A : Type}
    (ordinaryMeansUnavailable hasGroundForReliance gratuitousTrial : A → Prop)
    (need : A)
    (helpless : ordinaryMeansUnavailable need)
    (ground : ∀ a, ordinaryMeansUnavailable a → hasGroundForReliance a)
    (gratuitous : ∀ a, gratuitousTrial a → ¬ hasGroundForReliance a) :
    ¬ gratuitousTrial need := Aquinas.TestingGod.reliance_in_genuine_need_differs_from_an_unnecessary_test ordinaryMeansUnavailable hasGroundForReliance gratuitousTrial need helpless ground gratuitous

/-- II-II.97.1, ad 3. The reply distinguishes leaving resources for the sake of an urgent office from abandoning them without benefit or need. It treats the named hagiographical example under its own reported conditions. -/
theorem the_purpose_of_apostolic_work_and_gratuitously_abandoning_means_set_different_conditions_for_reliance
    {A : Type}
    (leavesResource servesUrgentCalling gratuitouslyTests : A → Prop)
    (mission needlessAct : A)
    (first : leavesResource mission ∧ servesUrgentCalling mission)
    (second : leavesResource needlessAct ∧ gratuitouslyTests needlessAct)
    (reason : ∀ a, servesUrgentCalling a → ¬ gratuitouslyTests a) :
    (∃ a, leavesResource a ∧ ¬ gratuitouslyTests a) ∧ (∃ a, leavesResource a ∧ gratuitouslyTests a) := ⟨⟨mission, first.1, reason mission first.2⟩, ⟨needlessAct, second⟩⟩

/-- II-II.97.2, arg. 1. The objection joins the command regarding tithes to the premise that God does not command sin. It must read the benefit experienced after paying as the experimental purpose for which the payment is made. -/
theorem malachis_imperative_conflicts_with_a_universal_prohibition_only_if_both_uses_of_testing_have_the_same_object
    {A : Type}
    (commanded makesTrial sinful : A → Prop)
    (payment : A)
    (malachi : commanded payment)
    (broadReading : makesTrial payment)
    (norm : ∀ a, commanded a → ¬ sinful a) :
    ¬ (∀ a, makesTrial a → sinful a) := fun h => norm payment malachi (h payment broadReading)

/-- II-II.97.2, arg. 2. The objection cites the Psalm and Romans 12. An affective experience described as tasting or proving tests an interpretation that would prohibit every experience bearing that name. -/
theorem the_psalms_taste_and_pauls_proving_can_be_predicated_of_a_permitted_experience
    {A : Type}
    (calledProving permissible : A → Prop)
    (experience : A)
    (wording : calledProving experience)
    (scripturalInvitation : permissible experience) :
    ¬ (∀ a, calledProving a → ¬ permissible a) := fun h => h experience wording scripturalInvitation

/-- II-II.97.2, arg. 3. Isaiah 7 commands Ahaz to ask, while Abraham and Gideon also ask in other settings. At least the command in Isaiah excludes a universal forbidding of requests as such. -/
theorem the_command_to_ahaz_distinguishes_an_authorized_sign_request_from_a_general_prohibition
    {A : Type}
    (asksForSign commanded forbidden : A → Prop)
    (ahaz : A)
    (requested : asksForSign ahaz)
    (isaiah : commanded ahaz)
    (consistent : ∀ a, commanded a → ¬ forbidden a) :
    ¬ (∀ a, asksForSign a → forbidden a) := fun h => consistent ahaz isaiah (h ahaz requested)

/-- II-II.97.2, s. c.. The contrary cites Deuteronomy 6. Under the cited prohibition classification of the act as such a trial yields a normative conclusion. -/
theorem the_prohibition_in_deuteronomy_applies_when_the_act_is_a_trial_of_divine_power
    {A : Type}
    (testsGodInProhibitedSense permitted : A → Prop)
    (trial : A)
    (specified : testsGodInProhibitedSense trial)
    (deuteronomy : ∀ a, testsGodInProhibitedSense a → ¬ permitted a) :
    ¬ permitted trial := deuteronomy trial specified

/-- II-II.97.2, ad 1. Aquinas expressly refers to the earlier discussion of tithes. The earlier entitlement theorem supplies the claim independently of an experimental aim. In Malachi’s case the good that follows is distinguished from the motive for paying. -/
theorem malachis_tithe_can_discharge_an_existing_claim_before_any_subsequent_experience_of_benefit
    {G : Type}
    (dueTithe anotherHasClaim followedByBenefit paidToTest : G → Prop)
    (good : G)
    (priorDebt : dueTithe good)
    (title : ∀ g, dueTithe g → anotherHasClaim g)
    (consequence : followedByBenefit good)
    (intention : ¬ paidToTest good) :
    anotherHasClaim good ∧ followedByBenefit good ∧ ¬ paidToTest good := ⟨Aquinas.SustainingTheMinistryAndSpecifyingARateDisputed.the_authority_ascribed_to_augustine_treats_a_tithe_already_due_as_anothers_claim dueTithe anotherHasClaim good priorDebt title, consequence, intention⟩

/-- II-II.97.2, ad 2. The reply invokes Dionysius on Hierotheus learning by participation. A person may experience or delight in a goodness already held certain. -/
theorem affective_experience_of_goodness_need_not_express_speculative_doubt_about_divine_goodness
    {P : Type}
    (experiencesGoodness doubtsGoodness : P → Prop)
    (worshipper : P)
    (affection : experiencesGoodness worshipper)
    (confidence : ¬ doubtsGoodness worshipper) :
    ¬ (∀ p, experiencesGoodness p → doubtsGoodness p) := fun h => confidence (h worshipper affection)

/-- II-II.97.2, ad 3. Aquinas reads the promised sign in Isaiah as serving a wider audience. The earlier theorem about asking a manifestation for others permits the request without attributing personal doubt to the petitioner. -/
theorem a_commanded_sign_for_the_peoples_instruction_need_not_test_the_petitioners_own_faith
    {A : Type}
    (asksForManifestation seeksToResolveOwnDoubt personalTrial : A → Prop)
    (requestForSign : A)
    (publicPurpose : asksForManifestation requestForSign)
    (confidence : ¬ seeksToResolveOwnDoubt requestForSign)
    (test : ∀ a, personalTrial a → seeksToResolveOwnDoubt a) :
    ∃ a, asksForManifestation a ∧ ¬ personalTrial a := Aquinas.TestingGod.a_sign_asked_for_others_need_not_express_personal_doubt asksForManifestation seeksToResolveOwnDoubt personalTrial requestForSign publicPurpose confidence test

end Aquinas.AppealInNeedAndTheGroundsForAskingASignDisputed
