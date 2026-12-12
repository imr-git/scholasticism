import Scholasticism.Aquinas.FriendshipReputationAndTheMeaningOfAReportDisputed
import Scholasticism.Aquinas.JusticeAndDerision

namespace Aquinas.ShameConscienceAndTheMoralObjectOfRidiculeDisputed

/-- II-II.75.1, arg. 1. The objection moves through subsannatio, treating it first as equivalent to derision and then as belonging to insult. Identity of the first two and inclusion of the third are distinct premises. -/
theorem the_first_objection_identifies_derision_with_insult_by_way_of_a_third_term
    {A : Type}
    (derision scoffing insult : A → Prop)
    (speech : A)
    (caseOfDerision : derision speech)
    (firstReading : ∀ a, derision a → scoffing a)
    (secondReading : ∀ a, scoffing a → insult a) :
    insult speech := secondReading speech (firstReading speech caseOfDerision)

/-- II-II.75.1, arg. 2. The objector classifies speech about something shameful under the headings of public affront or private detraction. Its argument requires that this partition exhaust the relevant classification. -/
theorem the_objection_from_public_and_private_speech_requires_those_two_modes_to_exhaust_the_relevant_moral_differences
    {A : Type}
    (affront detraction separateKind : A → Prop)
    (remark : A)
    (alternatives : affront remark ∨ detraction remark)
    (firstLimit : ∀ a, affront a → ¬ separateKind a)
    (secondLimit : ∀ a, detraction a → ¬ separateKind a) :
    ¬ separateKind remark := alternatives.elim (firstLimit remark) (secondLimit remark)

/-- II-II.75.1, arg. 3. The objection says honor, reputation and friendship exhaust relevant harms. A case affecting inward peace without the three listed losses challenges that premise. -/
theorem the_objection_about_injury_omits_the_distinct_good_of_an_untroubled_conscience
    {A : Type}
    (disturbsConscience harmsListedExternalGoods : A → Prop)
    (remark : A)
    (internalLoss : disturbsConscience remark)
    (externalGoods : ¬ harmsListedExternalGoods remark) :
    ¬ (∀ a, disturbsConscience a → harmsListedExternalGoods a) := fun h => externalGoods (h remark internalLoss)

/-- II-II.75.1, s. c.. The contrary compares actions under the description of play with actions undertaken seriously. The argument depends on those modes in the cases considered. -/
theorem the_contrarys_distinction_of_jesting_and_serious_address_rules_out_identifying_the_named_cases
    {A : Type}
    (presentedInPlay : A → Prop)
    (ridicule seriousAffront : A)
    (play : presentedInPlay ridicule)
    (earnest : ¬ presentedInPlay seriousAffront) :
    ridicule ≠ seriousAffront := fun h => earnest (h ▸ play)

/-- II-II.75.1, ad 1. The reply distinguishes bodily gesture, laughter and words as modes of signifying, while preserving their possible common end of making someone ashamed. -/
theorem differences_in_the_sign_used_do_not_require_a_difference_in_the_intended_shame
    {A E : Type}
    (intendedEffect : A → E)
    (gesture word : A)
    (shame : E)
    (differentModes : gesture ≠ word)
    (first : intendedEffect gesture = shame)
    (second : intendedEffect word = shame) :
    gesture ≠ word ∧ intendedEffect gesture = intendedEffect word := ⟨differentModes, first.trans second.symm⟩

/-- II-II.75.1, ad 2. The reply cites 2 Corinthians 1 about the testimony of conscience. The earlier classificatory proof distinguishes the inward effect of mockery from its reputational analogue. -/
theorem the_persons_inward_shame_and_loss_of_standing_in_other_peoples_opinion_are_distinct_aims
    {A E : Type}
    (intendedEffect : A → E)
    (derision detraction : A)
    (shame reputationLoss : E)
    (ridicule : intendedEffect derision = shame)
    (slander : intendedEffect detraction = reputationLoss)
    (effects : shame ≠ reputationLoss) :
    derision ≠ detraction := Aquinas.JusticeAndDerision.an_intention_to_put_someone_to_shame_distinguishes_derision intendedEffect derision detraction shame reputationLoss ridicule slander effects

/-- II-II.75.1, ad 3. Aquinas cites Proverbs 15 comparing a secure mind to a continual feast. His argument adds the premise that deprivation of an acknowledged good counts as an injury. -/
theorem disturbing_the_peace_of_conscience_is_a_specific_injury_if_inward_quiet_is_a_good
    {A : Type}
    (deprivesOfInwardQuiet inflictsDistinctInjury : A → Prop)
    (humiliation : A)
    (shame : deprivesOfInwardQuiet humiliation)
    (goodOfConscience : ∀ a, deprivesOfInwardQuiet a → inflictsDistinctInjury a) :
    inflictsDistinctInjury humiliation := goodOfConscience humiliation shame

/-- II-II.75.2, arg. 1. The objection points to play among friends that is compatible with charity. It cannot show on its own that every form of ridicule is compatible with charity. -/
theorem a_friendly_joke_challenges_a_universal_judgment_about_every_playful_utterance
    {A : Type}
    (playful contraryToCharity : A → Prop)
    (friendlyJest : A)
    (speech : playful friendlyJest)
    (respect : ¬ contraryToCharity friendlyJest) :
    ¬ (∀ a, playful a → contraryToCharity a) := fun h => respect (h friendlyJest speech)

/-- II-II.75.2, arg. 2. The objection reads conduct figuratively described as mockery and supposes it has the same gravity as explicit contempt. An interpretive label need not supply an intention to mock. -/
theorem the_quotes_from_isidore_and_gregory_apply_mockery_by_interpretation_to_a_relapse_or_simulation
    {A : Type}
    (interpretedAsMocking intendsMockery : A → Prop)
    (relapse : A)
    (isidoreAsRead : interpretedAsMocking relapse)
    (noExplicitAim : ¬ intendsMockery relapse) :
    ¬ (∀ a, interpretedAsMocking a → intendsMockery a) := fun h => noExplicitAim (h relapse isidoreAsRead)

/-- II-II.75.2, arg. 3. The objection compares play with earnest speech and assumes the comparison controls the gravity of every instance. An example with grave contempt would defeat that universal step. -/
theorem the_objection_from_jesting_requires_lightness_of_manner_to_bound_every_instances_gravity
    {A : Type}
    (spokenInPlay graveContempt : A → Prop)
    (affront : A)
    (manner : spokenInPlay affront)
    (objectOfContempt : graveContempt affront) :
    ¬ (∀ a, spokenInPlay a → ¬ graveContempt a) := fun h => h affront manner objectOfContempt

/-- II-II.75.2, s. c.. The contrary links the proverb and psalm to divine judgment, then uses a theological premise associating the threatened judgment with mortal wrongdoing. -/
theorem the_reading_of_proverbs_three_and_the_psalm_requires_an_interpretation_of_divine_mockery_as_judgment
    {A : Type}
    (underFigurativeMockery subjectToEternalJudgment mortal : A → Prop)
    (caseInText : A)
    (proverbs : underFigurativeMockery caseInText)
    (psalmAsRead : ∀ a, underFigurativeMockery a → subjectToEternalJudgment a)
    (theology : ∀ a, subjectToEternalJudgment a → mortal a) :
    mortal caseInText := theology caseInText (psalmAsRead caseInText proverbs)

/-- II-II.75.2, ad 1. The reply distinguishes the person with whom the speaker plays from the person about whom they joke. A favorable relation to one participant does not establish the same relation to everyone concerned. -/
theorem charitable_play_with_one_person_can_coexist_with_contempt_for_a_different_person_being_mocked
    {P A : Type}
    (treatedCharitably : A → P → Prop)
    (playmate target : P)
    (joke : A)
    (companionship : treatedCharitably joke playmate)
    (contempt : ¬ treatedCharitably joke target) :
    playmate ≠ target ∧ ¬ (∀ p, treatedCharitably joke p) := ⟨fun h => contempt (h ▸ companionship), fun h => contempt (h target)⟩

/-- II-II.75.2, ad 2. Aquinas calls the comparison interpretive and imperfect. A descriptive likeness to the mocker does not entail willing an explicit affront. -/
theorem implicit_similarity_to_mockery_in_a_venial_relapse_does_not_itself_supply_an_explicit_contemptuous_intention
    {A : Type}
    (resemblesMockery explicitlyContempts : A → Prop)
    (recurrence : A)
    (analogy : resemblesMockery recurrence)
    (venialCase : ¬ explicitlyContempts recurrence) :
    resemblesMockery recurrence ∧ ¬ (∀ a, resemblesMockery a → explicitlyContempts a) := ⟨analogy, fun h => venialCase (h recurrence analogy)⟩

/-- II-II.75.2, ad 3. Aquinas distinguishes the relative lightness of play from contempt in a concrete act. The distinction between a small defect and disparagement supplies one side of that comparison. -/
theorem the_playful_manner_does_not_itself_settle_whether_a_person_has_been_treated_as_of_little_worth
    {A : Type}
    (defectSmall disregardsPerson : A → Prop)
    (caseInPoint : A)
    (minorMatter : defectSmall caseInPoint)
    (respect : ¬ disregardsPerson caseInPoint) :
    ¬ (∀ a, defectSmall a → disregardsPerson a) := Aquinas.JusticeAndDerision.making_light_of_a_person_differs_from_noticing_a_small_defect defectSmall disregardsPerson caseInPoint minorMatter respect

end Aquinas.ShameConscienceAndTheMoralObjectOfRidiculeDisputed
