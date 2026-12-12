import Scholasticism.Aquinas.CommonGoodwillAndTheDebtOfCourtesyDisputed
import Scholasticism.Aquinas.FlatteryAndPleasure
import Scholasticism.Aquinas.MoralGoodness

namespace Aquinas.PraiseCorrectionAndTheOccasionOfAnotherPersonsFaultDisputed

/-- II-II.115.1, arg. 1. The objection appeals to 1 Corinthians 10. If the text commends a case of pleasing others, it rules out judging the mere fact of pleasing to be vicious without further qualification. -/
theorem pauls_effort_to_please_others_supplies_a_counterexample_only_to_a_prohibition_of_all_pleasing
    {A : Type}
    (pleases vicious : A → Prop)
    (paulineAct : A)
    (accommodation : pleases paulineAct)
    (approved : ¬ vicious paulineAct) :
    ¬ (∀ a, pleases a → vicious a) := fun h => approved (h paulineAct accommodation)

/-- II-II.115.1, arg. 2. The objector compares censuring evil with praising good. The conclusion about praise follows on the assumption that the relevant conditions for an appropriate speech act are shared. -/
theorem the_objection_passes_from_blame_of_evil_to_praise_of_good_by_a_symmetry_of_fitting_speech
    {A : Type}
    (fitting : A → Prop)
    (blameOfEvil praiseOfGood : A)
    (first : fitting blameOfEvil)
    (proposedSymmetry : fitting blameOfEvil → fitting praiseOfGood) :
    fitting praiseOfGood := proposedSymmetry first

/-- II-II.115.1, arg. 3. Gregory explains how the effects of detraction can offset excessive praise. The objection further assumes that a contrary to a vice must be good. -/
theorem gregorys_comparison_with_detraction_implies_the_goodness_of_flattery_only_if_opposite_vices_are_impossible
    {A : Type}
    (contrary : A → A → Prop)
    (vicious good : A → Prop)
    (flattery detraction : A)
    (contrast : contrary flattery detraction)
    (wrong : vicious detraction)
    (assumption : ∀ a b, contrary a b → vicious b → good a) :
    good flattery := assumption flattery detraction contrast wrong

/-- II-II.115.1, s. c.. The contrary cites the Gloss on Ezekiel 13 for its interpretation of the prophet’s image. Applying the rebuke requires the act to fall under that interpretation. -/
theorem the_gloss_on_ezekiel_reads_the_prophetic_rebuke_as_including_soft_flattery
    {A : Type}
    (inGloss rebuked : A → Prop)
    (softFlattery : A)
    (reading : inGloss softFlattery)
    (prophecy : ∀ a, inGloss a → rebuked a) :
    rebuked softFlattery := prophecy softFlattery reading

/-- II-II.115.1, ad 1. Aquinas joins Paul’s aim of pleasing for spiritual benefit to qualifications from Sirach about premature judgments. The proof gives the case in which an otherwise apt subject of praise lacks the requisite evidence. -/
theorem fitting_praise_for_consolation_requires_due_circumstances_as_well_as_a_good_stated_purpose
    {A C : Type}
    (properObject entirelyGood : A → Prop)
    (required observed : A → C → Prop)
    (praise : A)
    (evidence : C)
    (fittingMatter : properObject praise)
    (caution : required praise evidence)
    (lacking : ¬ observed praise evidence)
    (fullness : ∀ a c, entirelyGood a → required a c → observed a c) :
    properObject praise ∧ ¬ entirelyGood praise := Aquinas.MoralGoodness.circumstance_can_spoil_an_objectively_fitting_act properObject entirelyGood required observed praise evidence fittingMatter caution lacking fullness

/-- II-II.115.1, ad 2. The reply states that even blaming evil can be vicious through its circumstances. The same distinction applies to praising good. A single countercase refutes the rule that subject matter suffices. -/
theorem a_fitting_subject_does_not_settle_the_appropriateness_of_either_praise_or_blame
    {A : Type}
    (appropriateSubject fittingOccasion entirelyGood : A → Prop)
    (blame : A)
    (evilGenuinelyPresent : appropriateSubject blame)
    (untimely : ¬ fittingOccasion blame)
    (requirement : ∀ a, entirelyGood a → fittingOccasion a) :
    ¬ (∀ a, appropriateSubject a → entirelyGood a) := fun h => untimely (requirement blame (h blame evilGenuinelyPresent))

/-- II-II.115.1, ad 3. Aquinas compares flattery with detraction. Their contents can point in opposite directions, yet the proper ends he assigns are another’s pleasure in one case and damage to reputation in the other. -/
theorem opposed_verbal_contents_can_share_moral_fault_and_have_different_ends
    {A E : Type}
    (fault : A → Prop)
    (purpose : A → E)
    (flattery detraction : A)
    (pleasing disrepute : E)
    (both : fault flattery ∧ fault detraction)
    (one : purpose flattery = pleasing)
    (other : purpose detraction = disrepute)
    (distinct : pleasing ≠ disrepute) :
    fault flattery ∧ fault detraction ∧ purpose flattery ≠ purpose detraction := ⟨both.1,both.2,fun h => distinct (one.symm.trans (h.trans other))⟩

/-- II-II.115.2, arg. 1. The objection cites the Psalms, Jerome and the Gloss concerning grave spiritual harm. The answer’s earlier inference applies the connection to praise that reinforces wrongdoing in the person praised. -/
theorem the_severe_testimonies_about_harm_to_the_recipient_turn_on_praise_that_confirms_a_fault
    {A : Type}
    (praisesWrong confirmsInWrong opposedToCharity : A → Prop)
    (praise : A)
    (wrong : praisesWrong praise)
    (reinforcement : ∀ a, praisesWrong a → confirmsInWrong a)
    (love : ∀ a, confirmsInWrong a → opposedToCharity a) :
    opposedToCharity praise := Aquinas.FlatteryAndPleasure.praise_of_a_wrong_can_harm_the_person_flattered praisesWrong confirmsInWrong opposedToCharity praise wrong reinforcement love

/-- II-II.115.2, arg. 2. The objection considers harm to speaker as well as hearer. Its universal inference requires all instances to produce the relevant spiritual harm and that harm to imply grave fault in the speaker. -/
theorem inferring_the_speakers_gravity_from_the_recipients_fault_requires_a_corresponding_attribution_of_responsibility
    {A : Type}
    (flatters leadsToGraveSin graveForSpeaker : A → Prop)
    (scope : ∀ a, flatters a → leadsToGraveSin a)
    (transfer : ∀ a, leadsToGraveSin a → graveForSpeaker a) :
    ∀ a, flatters a → graveForSpeaker a := fun a h => transfer a (scope a h)

/-- II-II.115.2, arg. 3. The objection cites a decree concerning flattery and betrayal by a cleric. The inference from its sanction is conditional on the conduct actually falling within the cited case. -/
theorem the_argument_from_deposition_depends_on_which_conduct_the_canonical_text_sanctions
    {A : Type}
    (withinDecree incursSanction grave : A → Prop)
    (conduct : A)
    (application : withinDecree conduct)
    (sanction : ∀ a, withinDecree a → incursSanction a)
    (inference : ∀ a, incursSanction a → grave a) :
    grave conduct := inference conduct (sanction conduct application)

/-- II-II.115.2, s. c.. The contrary adduces the enumeration attributed to Augustine concerning a person who flatters a superior freely or under necessity. The proof uses the cited classification of that case. -/
theorem augustines_enumeration_of_small_faults_supplies_a_case_outside_universal_gravity
    {A : Type}
    (flatters minorFault mortal : A → Prop)
    (exampleAct : A)
    (practice : flatters exampleAct)
    (citedList : minorFault exampleAct)
    (distinction : ∀ a, minorFault a → ¬ mortal a) :
    ¬ (∀ a, flatters a → mortal a) := fun h => distinction exampleAct citedList (h exampleAct practice)

/-- II-II.115.2, ad 1. Aquinas construes greater harm in terms of the worth of spiritual goods and distinguishes causal efficacy. The earlier scandal theorem applies to an occasion the recipient withstands. -/
theorem a_graver_good_at_risk_does_not_make_flattery_a_sufficient_cause_of_another_persons_sin
    {A : Type}
    (occasionsSin actualSin : A → Prop)
    (praise : A)
    (occasion : occasionsSin praise)
    (resistance : ¬ actualSin praise) :
    ¬ (∀ a, occasionsSin a → actualSin a) := Aquinas.CharityAndScandal.a_stumbling_block_provides_an_occasion_without_necessitating_a_fall occasionsSin actualSin praise occasion resistance

/-- II-II.115.2, ad 2. The speaker can be responsible for the chosen end while only providing an occasion to another. The hearer’s consent is a distinct condition for the hearer’s own fault. -/
theorem a_chosen_harmful_end_can_belong_to_the_speaker_without_the_recipient_having_consented
    {A : Type}
    (speakerIntendsHarm speakerCulpable hearerConsents hearerCulpable : A → Prop)
    (praise : A)
    (endChosen : speakerIntendsHarm praise)
    (personal : ∀ a, speakerIntendsHarm a → speakerCulpable a)
    (resists : ¬ hearerConsents praise)
    (ownConsent : ∀ a, hearerCulpable a → hearerConsents a) :
    speakerCulpable praise ∧ ¬ hearerCulpable praise := ⟨personal praise endChosen,fun h => resists (ownConsent praise h)⟩

/-- II-II.115.2, ad 3. In the reply Aquinas reads the decree as applying to flattery with a treacherous purpose. Under that interpretation, the sanction is unavailable from the generic description of pleasing alone. -/
theorem the_decree_about_treacherous_flattery_has_a_more_restricted_scope_than_all_attempts_to_please
    {A : Type}
    (withinDecree treacherous pleases : A → Prop)
    (act : A)
    (scope : ∀ a, withinDecree a → treacherous a)
    (nonTreacherous : ¬ treacherous act)
    (agreeable : pleases act) :
    pleases act ∧ ¬ withinDecree act := ⟨agreeable,fun h => nonTreacherous (scope act h)⟩

end Aquinas.PraiseCorrectionAndTheOccasionOfAnotherPersonsFaultDisputed
