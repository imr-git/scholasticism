import Scholasticism.Aquinas.ConsentParentalCareAndTheLimitsOfHumanMinistry
import Scholasticism.Aquinas.MoralJustification
import Scholasticism.Aquinas.OneEndDifferentMeasuresAndEvidenceOfGrace

namespace Aquinas.TheTerminologyOfJustificationAndTheConsentOfTheRecipient

/-- I-II.113.1, arg. 1. The opposition of a fault to a particular virtue is narrower than its opposition to general rectitude. The objection confines the term justice to the former comparison. -/
theorem a_fault_opposed_to_a_virtue_other_than_particular_justice_challenges_the_narrow_interpretation_of_the_term_justification
    {F : Type}
    (fault : F)
    (remitted opposesSpecialJustice changesToJustice : F → Prop)
    (specific : remitted fault ∧ ¬ opposesSpecialJustice fault)
    (narrow : ∀ f, changesToJustice f → opposesSpecialJustice f) :
    ¬ (∀ f, remitted f → changesToJustice f) := fun all => specific.2 (narrow fault (all fault specific.1))

/-- I-II.113.1, ad 1. First John 3:4 identifies sin with iniquity. Aquinas relates the predication to disorder in the mind’s submission to God. -/
theorem any_sin_can_oppose_general_interior_rectitude_even_when_its_special_opposite_is_another_virtue
    {F : Type}
    (fault : F)
    (sin disorder againstGeneralJustice : F → Prop)
    (caseOfSin : sin fault)
    (aversion : ∀ f, sin f → disorder f)
    (general : ∀ f, disorder f → againstGeneralJustice f) :
    disorder fault ∧ againstGeneralJustice fault := by
  have d := aversion fault caseOfSin
  exact ⟨d,general fault d⟩

/-- I-II.113.1, arg. 2. Acts 15:9 and Proverbs 10:12 attribute cleansing or covering of faults to faith and charity. The objection takes these specially named causes to determine the name of the whole change. -/
theorem a_name_taken_from_the_most_powerful_contributor_would_follow_the_purifying_faith_or_the_charity_that_covers_offenses
    {V : Type}
    (faith charity : V)
    (sourceOfRemission determinesName : V → Prop)
    (scripture : sourceOfRemission faith ∧ sourceOfRemission charity)
    (principle : ∀ v, sourceOfRemission v → determinesName v) :
    determinesName faith ∧ determinesName charity := ⟨principle faith scripture.1,principle charity scripture.2⟩

/-- I-II.113.1, ad 2. Faith orders the intellect, charity the affection. The general name signifies the whole right order of the person. -/
theorem rectitude_of_the_whole_order_contains_the_intellectual_and_affective_respects_named_by_faith_and_charity
    {S : Type}
    (state : S)
    (interiorJustice orderedIntellect orderedAffection : S → Prop)
    (whole : interiorJustice state)
    (includes : ∀ s, interiorJustice s → orderedIntellect s ∧ orderedAffection s) :
    interiorJustice state ∧ orderedIntellect state ∧ orderedAffection state := ⟨whole,includes state whole⟩

/-- I-II.113.1, arg. 3. Romans 8:30 distinguishes calling and justifying. The objection first assimilates remission to calling. -/
theorem identifying_the_prior_call_with_remission_would_make_remission_prior_to_justification
    {E : Type}
    (calling pardon justice : E)
    (prior : E → E → Prop)
    (paul : prior calling justice)
    (identification : pardon = calling)
    (irreflexive : ∀ x, ¬ prior x x) :
    prior pardon justice ∧ pardon ≠ justice := by
  have p := identification.symm ▸ paul
  exact ⟨p,fun e => irreflexive justice (e ▸ p)⟩

/-- I-II.113.1, ad 3. Calling refers to the inward divine movement. Its causal order explains why Paul can distinguish calling and justification without separating justification from remission. -/
theorem a_call_that_arouses_the_mind_to_leave_sin_can_cause_the_remission_it_precedes
    {E : Type}
    (calling pardon : E)
    (causes prior : E → E → Prop)
    (motion : causes calling pardon)
    (orderOfCause : ∀ a b, causes a b → prior a b)
    (strict : ∀ e, ¬ prior e e) :
    prior calling pardon ∧ calling ≠ pardon := by
  have p := orderOfCause calling pardon motion
  exact ⟨p,fun e => strict pardon (e ▸ p)⟩

/-- I-II.113.1, s. c.. Romans 8:30 says those called are justified; the gloss explicates this event by the remission of sins. The logical conclusion is about these persons. -/
theorem the_gloss_on_pauls_justified_reads_the_call_as_followed_by_remission_of_sins
    {P : Type}
    (called justified forgiven : P → Prop)
    (disciple : P)
    (calling : called disciple)
    (paulineOrder : ∀ p, called p → justified p)
    (gloss : ∀ p, justified p → forgiven p) :
    justified disciple ∧ forgiven disciple := by
  have j := paulineOrder disciple calling
  exact ⟨j,gloss disciple j⟩

/-- I-II.113.1, co.. Aquinas distinguishes simple reception by someone without prior guilt from a transition out of injustice. Naming a change by arrival does not identify its starting state. -/
theorem the_ungodlys_justification_and_adams_first_justice_share_a_terminus_but_have_different_origins
    {C S : Type}
    (conversion original : C)
    (injustice justice innocent : S)
    (source destination namedFor : C → S)
    (disorder : source conversion = injustice)
    (restoration : destination conversion = justice)
    (naming : ∀ c, namedFor c = destination c)
    (first : source original = innocent ∧ destination original = justice)
    (different : innocent ≠ injustice) :
    (namedFor conversion = justice ∧ namedFor original = justice) ∧ source original ≠ source conversion := by
  have c := Aquinas.MoralJustification.justification_takes_its_name_from_the_terminus_reached source destination namedFor conversion injustice justice disorder restoration naming
  exact ⟨⟨c.2,(naming original).trans first.2⟩,fun eq => different (first.1.symm.trans (eq.trans c.1))⟩

/-- I-II.113.2, arg. 1. The objection posits someone without original grace or guilt, then treats this as a possible endpoint of remission after personal guilt. -/
theorem the_possibility_of_a_neutral_initial_state_does_not_decide_what_restoration_after_an_offense_requires
    {S : Type}
    (neutral : S)
    (grace guilt attainedAfterOffense : S → Prop)
    (middle : ¬ guilt neutral ∧ ¬ grace neutral)
    (transfer : ∀ s, ¬ guilt s → ¬ grace s → attainedAfterOffense s) :
    ∃ s, attainedAfterOffense s ∧ ¬ grace s := ⟨neutral,transfer neutral middle.1 middle.2,middle.2⟩

/-- I-II.113.2, ad 1. Aquinas can concede a neutral situation before offense without granting an equally neutral remission. He argues from the circumstances of pardon and renewed benevolence. -/
theorem simple_absence_of_hostility_differs_from_the_special_goodwill_required_to_remit_an_actual_offense
    {P : Type}
    (neutral formerOffender : P)
    (hostile pardoned hasFavor : P → Prop)
    (initial : ¬ hostile neutral ∧ ¬ hasFavor neutral)
    (remission : pardoned formerOffender)
    (goodwill : ∀ p, pardoned p → hasFavor p) :
    (¬ hostile neutral ∧ ¬ hasFavor neutral) ∧ hasFavor formerOffender ∧ ¬ (∀ p, ¬ hostile p → pardoned p) := ⟨initial,goodwill formerOffender remission,fun all => initial.2 (goodwill neutral (all neutral initial.1))⟩

/-- I-II.113.2, arg. 2. Psalm 31:2 speaks about an offense not imputed. Its grammatical attribution to God does not supply the additional premise that nothing changes in the recipient. -/
theorem the_psalms_nonimputation_would_exclude_an_interior_gift_only_if_divine_judgment_were_wholly_extrinsic
    {P : Type}
    (disciple : P)
    (notImputed noInteriorChange receivesGrace : P → Prop)
    (psalm : notImputed disciple)
    (externalOnly : ∀ p, notImputed p → noInteriorChange p)
    (gift : ∀ p, noInteriorChange p → ¬ receivesGrace p) :
    ¬ receivesGrace disciple := gift disciple (externalOnly disciple psalm)

/-- I-II.113.2, ad 2. Aquinas applies the distinction between divine willing and a created effect already established in the account of grace. -/
theorem nonimputation_flows_from_a_divine_love_whose_restored_effect_is_present_in_the_person
    {P : Type}
    (disciple : P)
    (nonimputation fromLove restored : P → Prop)
    (pardon : nonimputation disciple)
    (source : ∀ p, nonimputation p → fromLove p)
    (giving : ∀ p, fromLove p → restored p) :
    fromLove disciple ∧ restored disciple := by
  have l := source disciple pardon
  exact ⟨l,giving disciple l⟩

/-- I-II.113.2, arg. 3. The argument from opposed vices moves from opposite present acts to a judgment about prior liability. -/
theorem a_prodigal_act_excludes_a_concurrent_miserly_act_but_only_an_extra_premise_converts_that_cessation_to_pardon
    {P : Type}
    (person : P)
    (nowProdigal nowMiserly forgivenMiserliness : P → Prop)
    (change : nowProdigal person)
    (contraries : ∀ p, nowProdigal p → ¬ nowMiserly p)
    (presumed : ∀ p, ¬ nowMiserly p → forgivenMiserliness p) :
    ¬ nowMiserly person ∧ forgivenMiserliness person := by
  have n := contraries person change
  exact ⟨n,presumed person n⟩

/-- I-II.113.2, ad 3. Augustine reads the second injunction in Sirach 21:1 as a reason to distinguish cessation from remission. Aquinas applies it to two contrary acts whose liabilities can remain jointly. -/
theorem present_prodigality_can_coexist_with_liability_for_earlier_miserliness_after_the_earlier_action_has_ceased
    {F : Type}
    (miserliness prodigality : F)
    (actedNow guilty earlierUnforgiven : F → Prop)
    (change : ¬ actedNow miserliness ∧ actedNow prodigality)
    (oldDebt : earlierUnforgiven miserliness)
    (remains : ∀ f, earlierUnforgiven f → guilty f)
    (newDebt : ∀ f, actedNow f → guilty f) :
    (guilty miserliness ∧ guilty prodigality) ∧ ¬ (∀ f, ¬ actedNow f → ¬ guilty f) := by
  have old := remains miserliness oldDebt
  exact ⟨⟨old,newDebt prodigality change.2⟩,fun all => all miserliness change.1 old⟩

/-- I-II.113.2, s. c.. Romans 3:24 gives the gift freely to those justified. Its application here presupposes the preceding identification of this remission with justification. -/
theorem pauls_description_of_free_justification_by_grace_adds_the_giving_of_grace_to_the_remission_claim
    {P : Type}
    (disciple : P)
    (forgiven justified hasGift : P → Prop)
    (remission : forgiven disciple)
    (identification : ∀ p, forgiven p → justified p)
    (paul : ∀ p, justified p → hasGift p) :
    justified disciple ∧ hasGift disciple := by
  have j := identification disciple remission
  exact ⟨j,paul disciple j⟩

/-- I-II.113.2, co.. The cessation and recovery of the effect of love in the creature leave divine love itself immutable. The earlier argument about reconciliation supplies the necessity of infusion. -/
theorem restored_favor_can_change_the_person_who_is_forgiven_while_the_eternal_divine_act_is_unchanged
    {P : Type}
    (disciple : P)
    (forgiven reconciled restoredGift infusion : P → Prop)
    (divineActChanges : Prop)
    (pardon : forgiven disciple)
    (friendship : ∀ p, forgiven p → reconciled p)
    (effect : ∀ p, reconciled p → restoredGift p)
    (gift : ∀ p, restoredGift p → infusion p)
    (immutable : ¬ divineActChanges) :
    (reconciled disciple ∧ infusion disciple) ∧ ¬ divineActChanges := by
  have g := Aquinas.MoralJustification.remission_of_guilt_requires_the_effect_of_renewed_favor forgiven reconciled restoredGift infusion disciple pardon friendship effect gift
  exact ⟨⟨friendship disciple pardon,g⟩,immutable⟩

/-- I-II.113.3, arg. 1. The objection adds to the case of infants the baptized friend of Augustine. His later acceptance and illness supply the concrete setting for the argument about a current act. -/
theorem augustines_friend_is_a_witness_against_a_universal_requirement_of_present_awareness_in_every_reception
    {P : Type}
    (friend : P)
    (effective aware reaffirms : P → Prop)
    (report : effective friend ∧ ¬ aware friend)
    (later : reaffirms friend) :
    (reaffirms friend ∧ ¬ aware friend) ∧ ¬ (∀ p, effective p → aware p) := ⟨⟨later,report.2⟩,Aquinas.ConsentParentalCareAndTheLimitsOfHumanMinistry.augustines_report_about_his_friend_supplies_a_counterexample_to_a_requirement_of_awareness_at_the_instant_of_reception friend effective aware report⟩

/-- I-II.113.3, ad 1. Aquinas distinguishes those who never exercised free choice from someone with a previous purpose temporarily incapacitated. He attributes earlier and later acceptance to Augustine’s friend. -/
theorem the_person_who_previously_exercised_choice_can_be_considered_under_an_earlier_purpose_without_imposing_that_requirement_on_an_infant
    {P : Type}
    (infant friend : P)
    (onceCapable nowCapable earlierPurpose regeneratedInBaptism laterAccepts : P → Prop)
    (infancy : ¬ onceCapable infant ∧ regeneratedInBaptism infant)
    (patient : onceCapable friend ∧ ¬ nowCapable friend ∧ regeneratedInBaptism friend)
    (rule : ∀ p, onceCapable p → ¬ nowCapable p → regeneratedInBaptism p → earlierPurpose p)
    (later : laterAccepts friend) :
    (earlierPurpose friend ∧ laterAccepts friend) ∧ ¬ (∀ p, regeneratedInBaptism p → onceCapable p) := ⟨⟨rule friend patient.1 patient.2.1 patient.2.2,later⟩,fun all => infancy.1 (all infant infancy.2)⟩

/-- I-II.113.3, arg. 2. The argument presupposes direct bestowal during natural sleep and assimilation of wisdom to justification. -/
theorem solomons_gift_in_a_dream_entails_justification_without_choice_only_by_transferring_the_conditions_of_wisdom_to_grace
    {P : Type}
    (solomon : P)
    (sleeping receivesWisdom receivesGrace : P → Prop)
    (dream : sleeping solomon ∧ receivesWisdom solomon)
    (transfer : ∀ p, sleeping p → receivesWisdom p → receivesGrace p) :
    ∃ p, sleeping p ∧ receivesGrace p := ⟨solomon,dream.1,transfer solomon dream.1 dream.2⟩

/-- I-II.113.3, ad 2. Aquinas offers two interpretations of Solomon’s dream. He further distinguishes illumination of intellect from justification ordered to willing the good. -/
theorem a_dream_announcing_an_earlier_desires_answer_and_a_prophetic_dream_with_choice_supply_two_different_readings_of_solomon
    {P : Type}
    (solomon : P)
    (announcedExistingDesire prophetic noNewGiftInNaturalSleep exercisesChoice : P → Prop)
    (alternatives : announcedExistingDesire solomon ∨ prophetic solomon)
    (declaration : ∀ p, announcedExistingDesire p → noNewGiftInNaturalSleep p)
    (vision : ∀ p, prophetic p → exercisesChoice p) :
    noNewGiftInNaturalSleep solomon ∨ exercisesChoice solomon := alternatives.elim (fun h => Or.inl (declaration solomon h)) (fun h => Or.inr (vision solomon h))

/-- I-II.113.3, arg. 3. The objection reasons from a continuing effect in a person without a new act of choice to initial infusion under the same condition. -/
theorem the_same_divine_cause_of_infusion_and_conservation_need_not_impose_identical_conditions_on_the_two_effects
    {E : Type}
    (first continued : E)
    (withoutNewChoice : E → Prop)
    (causeOf : E → E)
    (conservation : withoutNewChoice continued)
    (source : causeOf first = causeOf continued)
    (transfer : ∀ a b, causeOf a = causeOf b → withoutNewChoice b → withoutNewChoice a) :
    withoutNewChoice first := transfer first continued source conservation

/-- I-II.113.3, ad 3. Receiving a new form changes the capable recipient. Continuing divine influence preserves a form already received without the same new movement. -/
theorem the_modes_of_initial_change_and_subsequent_preservation_explain_why_a_new_act_of_choice_is_required_differently
    {E : Type}
    (infusion preservation : E)
    (change requiresChoice receivesInfluence : E → Prop)
    (newState : change infusion)
    (mode : ∀ e, change e → requiresChoice e)
    (continued : receivesInfluence preservation ∧ ¬ requiresChoice preservation) :
    requiresChoice infusion ∧ ¬ (∀ e, receivesInfluence e → requiresChoice e) := ⟨mode infusion newState,fun all => continued.2 (all preservation continued.1)⟩

/-- I-II.113.3, s. c.. The counterauthority interprets learning as involving consent. The answer qualifies the conclusion by the capacity of the recipient. -/
theorem in_john_six_a_capable_learner_comes_to_god_through_assent_to_the_one_who_teaches
    {P : Type}
    (learner : P)
    (learns consents comes : P → Prop)
    (hearing : learns learner)
    (instruction : ∀ p, learns p → consents p)
    (john : ∀ p, learns p → comes p) :
    consents learner ∧ comes learner := ⟨instruction learner hearing,john learner hearing⟩

/-- I-II.113.3, co.. The condition is actual capacity for this motion. The proof neither extends it to everyone at every time nor identifies voluntariness with independence of the first mover. -/
theorem divine_motion_conforms_to_the_recipients_nature_so_the_capable_person_freely_accepts_while_being_moved
    {P : Type}
    (disciple : P)
    (justified capable moved accepts : P → Prop)
    (justice : justified disciple)
    (useOfChoice : capable disciple)
    (mover : ∀ p, justified p → moved p)
    (mode : ∀ p, moved p → capable p → accepts p) :
    moved disciple ∧ accepts disciple := ⟨mover disciple justice,Aquinas.MoralJustification.a_capable_adult_is_moved_through_free_acceptance justified capable moved accepts disciple justice useOfChoice mover mode⟩

end Aquinas.TheTerminologyOfJustificationAndTheConsentOfTheRecipient
