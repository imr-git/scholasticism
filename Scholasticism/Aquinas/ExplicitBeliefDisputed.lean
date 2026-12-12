import Scholasticism.Aquinas.AssentAndInquiryDisputed

namespace Aquinas.ExplicitBeliefDisputed

/-- II-II.2.5, arg. 1. The objection appeals to the sequence in Romans 10 and the premise that obligation requires power. -/
theorem the_absence_of_a_preacher_can_block_the_route_from_hearing_to_explicit_belief
    {P : Type}
    (hears canExplicitlyBelieve obliged : P → Prop)
    (hearer : P)
    (withoutPreaching : ¬ hears hearer)
    (hearingRequired : ∀ p, canExplicitlyBelieve p → hears p)
    (powerRequired : ∀ p, obliged p → canExplicitlyBelieve p) :
    ¬ obliged hearer := fun h => withoutPreaching (hearingRequired hearer (powerRequired hearer h))

/-- II-II.2.5, arg. 2. The objection generalizes from Augustine’s treatment of turning the other cheek and applies the resulting analogy to readiness for faith. -/
theorem the_cheek_precept_supplies_the_objections_model_of_inward_preparedness
    {P : Type}
    (readyForCharitableResponse externallyTurnsCheek meetsCharitablePrecept : P → Prop)
    (person : P)
    (readiness : readyForCharitableResponse person)
    (situation : ¬ externallyTurnsCheek person)
    (readingOfPrecept : ∀ p, readyForCharitableResponse p → meetsCharitablePrecept p) :
    ∃ p, meetsCharitablePrecept p ∧ ¬ externallyTurnsCheek p := ⟨person, readingOfPrecept person readiness, situation⟩

/-- II-II.2.5, arg. 3. The objection invokes obedience of faith in Romans and carries the proposed adequacy of a ready will over to believing. -/
theorem a_readiness_only_account_of_obedience_would_make_readiness_sufficient_for_faith_by_analogy
    {P : Type}
    (ready obeys fulfillsFaith : P → Prop)
    (person : P)
    (willing : ready person)
    (sufficientForObedience : ∀ p, ready p → obeys p)
    (proposedAnalogy : ∀ p, obeys p → fulfillsFaith p) :
    fulfillsFaith person := proposedAnalogy person (sufficientForObedience person willing)

/-- II-II.2.5, s. c.. Hebrews 11 describes belief in divine existence and reward. The text thus supplies determinate objects for the act. -/
theorem hebrews_names_two_determinate_contents_of_belief_for_one_who_approaches_god
    {P : Type}
    (approaches believesExistence believesReward : P → Prop)
    (seeker : P)
    (approach : approaches seeker)
    (firstContent : ∀ p, approaches p → believesExistence p)
    (secondContent : ∀ p, approaches p → believesReward p) :
    believesExistence seeker ∧ believesReward seeker := ⟨firstContent seeker approach, secondContent seeker approach⟩

/-- II-II.2.5, ad 1. Aquinas distinguishes an inability without grace from ability given healing grace when assessing the obligation. -/
theorem power_with_the_help_of_grace_differs_from_unaided_power
    {P : Type}
    (obliged canWithGrace canUnaided : P → Prop)
    (person : P)
    (command : obliged person)
    (assistance : canWithGrace person)
    (incapacity : ¬ canUnaided person) :
    (∃ p, obliged p ∧ canWithGrace p) ∧ ¬ (∀ p, obliged p → canUnaided p) := ⟨⟨person, command, assistance⟩, fun h => incapacity (h person command)⟩

/-- II-II.2.5, ad 2. Aquinas distinguishes God and neighbor as proper objects of charity from circumstances governing a particular consequent deed. -/
theorem readiness_for_a_consequent_deed_can_coexist_with_a_determinate_principal_object
    {O : Type}
    (principalObject requiresDeterminateLove : O → Prop)
    (god neighbor : O)
    (objectsOfCharity : principalObject god ∧ principalObject neighbor)
    (directness : ∀ x, principalObject x → requiresDeterminateLove x) :
    requiresDeterminateLove god ∧ requiresDeterminateLove neighbor := ⟨directness god objectsOfCharity.1, directness neighbor objectsOfCharity.2⟩

/-- II-II.2.5, ad 3. The reply locates obedience in a will submitted to its commander and distinguishes its proper object from this or that particular command. -/
theorem submission_to_a_commander_is_distinct_from_the_contents_of_all_possible_commands
    {P C : Type}
    (submitted obedient : P → Prop)
    (hasEncountered : P → C → Prop)
    (person : P)
    (command : C)
    (willing : submitted person)
    (properObject : ∀ p, submitted p → obedient p)
    (notYetGiven : ¬ hasEncountered person command) :
    ∃ p, obedient p ∧ ¬ hasEncountered p command := ⟨person, properObject person willing, notYetGiven⟩

/-- II-II.2.6, arg. 1. The objection assumes that each explicit content is necessary to salvation for everyone and applies the rule of common obligation. -/
theorem uniform_necessity_of_all_explicit_contents_would_impose_uniform_obligations
    {P C : Type}
    (necessary obligatory : P → C → Prop)
    (first second : P)
    (claim : C)
    (universalNeed : ∀ p, necessary p claim)
    (necessityRule : ∀ p c, necessary p c → obligatory p c) :
    obligatory first claim ∧ obligatory second claim := ⟨necessityRule first claim (universalNeed first), necessityRule second claim (universalNeed second)⟩

/-- II-II.2.6, arg. 2. The objection infers the obligation of simple believers from occasional testing about detailed articles. -/
theorem the_rule_against_testing_unrequired_contents_would_make_examination_evidence_of_obligation
    {P C : Type}
    (examined explicitlyObliged : P → C → Prop)
    (learner : P)
    (detail : C)
    (examination : examined learner detail)
    (testRule : ∀ p c, examined p c → explicitlyObliged p c) :
    ∃ c, examined learner c ∧ explicitlyObliged learner c := ⟨detail, examination, testRule learner detail examination⟩

/-- II-II.2.6, arg. 3. The objection considers the danger if implicit faith transferred everything a superior teacher believed. -/
theorem indiscriminate_reliance_on_a_fallible_teacher_carries_the_teachers_error_to_the_learner
    {P C : Type}
    (accepts : P → C → Prop)
    (falseOf : C → Prop)
    (teacher learner : P)
    (errorClaim : C)
    (errorInTeacher : accepts teacher errorClaim ∧ falseOf errorClaim)
    (indiscriminateTrust : ∀ c, accepts teacher c → accepts learner c) :
    ∃ c, accepts learner c ∧ falseOf c := ⟨errorClaim, indiscriminateTrust errorClaim errorInTeacher.1, errorInTeacher.2⟩

/-- II-II.2.6, s. c.. Aquinas adopts Gregory’s interpretation of Job 1 in which one group teaches and the other relies on that instruction. -/
theorem gregorys_reading_of_the_oxen_and_asses_models_an_asymmetry_of_instruction
    {P : Type}
    (instructs reliesOn : P → P → Prop)
    (teacher learner : P)
    (gregorianImage : instructs teacher learner)
    (interpretation : ∀ p q, instructs p q → reliesOn q p) :
    ∃ p q, instructs p q ∧ reliesOn q p := ⟨teacher, learner, gregorianImage, interpretation teacher learner gregorianImage⟩

/-- II-II.2.6, ad 1. Aquinas assigns further explicit knowledge to the teaching office beyond the obligation of an ordinarily instructed believer. -/
theorem a_teachers_obligation_can_strictly_exceed_the_common_requirement
    {P C : Type}
    (explicitlyOwed : P → C → Prop)
    (teacher learner : P)
    (detail : C)
    (teachingOffice : explicitlyOwed teacher detail)
    (commonRequirement : ¬ explicitlyOwed learner detail) :
    ¬ (∀ p q c, explicitlyOwed p c → explicitlyOwed q c) := fun h => commonRequirement (h teacher learner detail teachingOffice)

/-- II-II.2.6, ad 2. Aquinas distinguishes examination on suspicion from imputable obstinacy. A simple learner can fail without obstinately adhering to error. -/
theorem an_examination_for_suspected_error_does_not_make_every_failure_culpable
    {P : Type}
    (testedOnSubtlety obstinate culpableOnThisGround : P → Prop)
    (learner : P)
    (suspected : testedOnSubtlety learner)
    (simpleMistake : ¬ obstinate learner)
    (imputability : ∀ p, culpableOnThisGround p → obstinate p) :
    ∃ p, testedOnSubtlety p ∧ ¬ culpableOnThisGround p := ⟨learner, suspected, fun h => simpleMistake (imputability learner h)⟩

/-- II-II.2.6, ad 3. Aquinas reads imitation of Paul as conditioned on Paul’s following Christ. A teacher’s error therefore does not of itself bind the learner. -/
theorem qualified_reliance_on_a_teacher_excludes_a_claim_departing_from_the_divine_rule
    {C : Type}
    (teacherAffirms agreesWithDivineTeaching owedByReliance : C → Prop)
    (errorClaim : C)
    (humanAssent : teacherAffirms errorClaim)
    (contrary : ¬ agreesWithDivineTeaching errorClaim)
    (conditionalRule : ∀ c, owedByReliance c → agreesWithDivineTeaching c) :
    ∃ c, teacherAffirms c ∧ ¬ owedByReliance c := ⟨errorClaim, humanAssent, fun h => contrary (conditionalRule errorClaim h)⟩

/-- II-II.2.7, arg. 1. The objection construes angelic questions in the Psalms and Isaiah as ignorance and presupposes knowledge in the mediating angels. -/
theorem ignorance_in_the_mediators_would_limit_what_humans_could_be_required_to_know
    {C : Type}
    (knownToAngels requiredExplicitly : C → Prop)
    (mystery : C)
    (angelicQuestion : ¬ knownToAngels mystery)
    (mediation : ∀ c, requiredExplicitly c → knownToAngels c) :
    ¬ requiredExplicitly mystery := fun h => angelicQuestion (mediation mystery h)

/-- II-II.2.7, arg. 2. The objection joins Christ’s testimony to John’s eminence with a disputed interpretation of John’s question about the one to come. -/
theorem reading_the_baptists_question_as_ignorance_supplies_a_proposed_exception_among_the_great
    {P : Type}
    (eminent explicitlyKnows : P → Prop)
    (john : P)
    (testimony : eminent john)
    (interpretedQuestion : ¬ explicitlyKnows john) :
    ¬ (∀ p, eminent p → explicitlyKnows p) := fun h => interpretedQuestion (h john testimony)

/-- II-II.2.7, arg. 3. The objection combines a report about saved Gentiles with its assumption that they had neither explicit nor implicit faith. -/
theorem a_saved_gentile_without_any_faith_in_christ_would_defeat_its_universal_necessity
    {P : Type}
    (saved explicitFaith implicitFaith : P → Prop)
    (gentile : P)
    (reported : saved gentile)
    (presumption : ¬ explicitFaith gentile ∧ ¬ implicitFaith gentile) :
    ¬ (∀ p, saved p → explicitFaith p ∨ implicitFaith p) := fun h => (h gentile reported).elim presumption.1 presumption.2

/-- II-II.2.7, s. c.. The cited Augustinian statement makes Christ’s mediation necessary for deliverance, whether the recipient is an infant or an adult. -/
theorem augustines_mediation_principle_applies_across_differences_of_age
    {P : Type}
    (delivered throughChrist : P → Prop)
    (infant adult : P)
    (release : delivered infant ∧ delivered adult)
    (singleMediator : ∀ p, delivered p → throughChrist p) :
    throughChrist infant ∧ throughChrist adult := ⟨singleMediator infant release.1, singleMediator adult release.2⟩

/-- II-II.2.7, ad 1. Aquinas credits angels with earlier knowledge of the mystery while allowing Christ to disclose some of its reasons more fully. -/
theorem learning_details_about_a_mystery_need_not_begin_from_total_ignorance
    {C : Type}
    (previouslyKnown laterKnown : C → Prop)
    (mystery furtherReason : C)
    (earlier : previouslyKnown mystery)
    (newlyDisclosed : laterKnown furtherReason ∧ ¬ previouslyKnown furtherReason) :
    (∃ c, previouslyKnown c) ∧ ∃ c, laterKnown c ∧ ¬ previouslyKnown c := ⟨⟨mystery, earlier⟩, furtherReason, newlyDisclosed⟩

/-- II-II.2.7, ad 2. Aquinas distinguishes John’s earlier confession from his question about what was to come and considers the disciples’ instructional need. -/
theorem asking_about_a_future_event_does_not_retract_testimony_about_a_past_event
    {C : Type}
    (previouslyAttested asksAbout : C → Prop)
    (incarnation futureEvent : C)
    (johannineWitness : previouslyAttested incarnation)
    (mattheanQuestion : asksAbout futureEvent)
    (distinctEvents : incarnation ≠ futureEvent) :
    ∃ p q, previouslyAttested p ∧ asksAbout q ∧ p ≠ q := ⟨incarnation, futureEvent, johannineWitness, mattheanQuestion, distinctEvents⟩

/-- II-II.2.7, ad 3. Aquinas gives Job’s testimony as one witness and allows implicit belief that God would deliver humanity in the way appropriate to divine providence. -/
theorem belief_in_divine_deliverance_can_include_implicit_faith_without_explicit_identification
    {P : Type}
    (trustsProvidentialDeliverance implicitFaith explicitlyNamesChrist : P → Prop)
    (gentile : P)
    (providentialTrust : trustsProvidentialDeliverance gentile)
    (inclusion : ∀ p, trustsProvidentialDeliverance p → implicitFaith p)
    (nameUnknown : ¬ explicitlyNamesChrist gentile) :
    ∃ p, implicitFaith p ∧ ¬ explicitlyNamesChrist p := ⟨gentile, inclusion gentile providentialTrust, nameUnknown⟩

end Aquinas.ExplicitBeliefDisputed
