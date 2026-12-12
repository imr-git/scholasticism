import Scholasticism.Aquinas.RecognitionAcknowledgmentAndTheLimitsOfReturnDisputed

namespace Aquinas.TheCulpabilityOfAnOmissionAndTheMercyOfTheGiverDisputed

/-- II-II.107.3, arg. 1. The objection moves from denying ingratitude in the fullest sense to denying any lighter fault under the name. A lapse that impedes one act of gratitude without amounting to full contempt limits the argument. -/
theorem excluding_venial_fault_from_perfect_ingratitude_need_not_exclude_an_imperfect_failure
    {A : Type}
    (impedesAct perfectIngratitude : A → Prop)
    (lapse : A)
    (omission : impedesAct lapse)
    (lightness : ¬ perfectIngratitude lapse) :
    ¬ (∀ a, impedesAct a → perfectIngratitude a) := fun h => lightness (h lapse omission)

/-- II-II.107.3, arg. 2. The objector derives the debt of gratitude from charity. To apply the premise on grave sin to every failure, each failure would need to be contrary to charity in the relevant sense. -/
theorem the_argument_that_all_ingratitude_is_grave_treats_every_failure_to_act_from_charity_as_direct_opposition_to_it
    {A : Type}
    (failsGratitude opposesCharity grave : A → Prop)
    (unrestricted : ∀ a, failsGratitude a → opposesCharity a)
    (gravity : ∀ a, opposesCharity a → grave a) :
    ∀ a, failsGratitude a → grave a := fun a h => gravity a (unrestricted a h)

/-- II-II.107.3, arg. 3. The objection explains the giver’s forgetting as a means of overlooking a recipient’s gravely culpable response. This purpose is a further reading of Seneca’s advice and is reconsidered in the reply. -/
theorem senecas_advice_to_a_giver_entails_grave_fault_in_a_recipient_only_on_the_objections_interpretation_of_its_purpose
    {A : Type}
    (giverDoesNotRecount recipientGravelyAtFault : A → Prop)
    (benefit : A)
    (advice : giverDoesNotRecount benefit)
    (explanation : ∀ a, giverDoesNotRecount a → recipientGravelyAtFault a) :
    recipientGravelyAtFault benefit := explanation benefit advice

/-- II-II.107.3, s. c.. Seneca’s case of a gift with an unknown giver underlies the contrary. Without identifying knowledge, the lack of a personal return does not by itself prove a culpable disposition. -/
theorem a_recipient_may_have_no_opportunity_to_identify_a_benefactor_while_receiving_real_aid
    {P : Type}
    (receivedBenefit knowsGiver personallyThanked : P → Prop)
    (recipient : P)
    (aid : receivedBenefit recipient)
    (anonymous : ¬ knowsGiver recipient)
    (recognition : ∀ p, personallyThanked p → knowsGiver p) :
    receivedBenefit recipient ∧ ¬ personallyThanked recipient := ⟨aid, fun h => anonymous (recognition recipient h)⟩

/-- II-II.107.3, ad 1. Aquinas distinguishes an interrupted act from ingratitude in its perfect sense. The omitted act supplies a limited respect in which the fault bears the name. -/
theorem a_venial_failure_can_omit_an_act_of_service_without_being_ingratitude_in_its_full_sense
    {A : Type}
    (omitsService perfectIngratitude : A → Prop)
    (venial : A)
    (omitted : omitsService venial)
    (imperfection : ¬ perfectIngratitude venial) :
    ∃ a, omitsService a ∧ ¬ perfectIngratitude a := ⟨venial, omitted, imperfection⟩

/-- II-II.107.3, ad 2. The reply distinguishes the habit of charity from this particular act of it. The omission in a venial case therefore need not satisfy the stronger description of direct opposition that destroys the habit. -/
theorem omission_of_an_act_of_charity_need_not_destroy_the_habit_of_charity
    {P : Type}
    (retainsCharity performsThisWork : P → Prop)
    (person : P)
    (habit : retainsCharity person)
    (omission : ¬ performsThisWork person) :
    ¬ (∀ p, (¬ performsThisWork p) → ¬ retainsCharity p) := fun h => h person omission habit

/-- II-II.107.3, ad 3. The reply cites Seneca’s own clarification. A person can remember the deed while refraining from boasting, so performance of the recommendation does not require literal loss of memory. -/
theorem senecas_call_to_forget_a_gift_is_explained_as_refraining_from_boasting_about_it
    {P : Type}
    (remembers boasts : P → Prop)
    (giver : P)
    (memory : remembers giver)
    (modesty : ¬ boasts giver) :
    ¬ (∀ p, (¬ boasts p) → ¬ remembers p) := fun h => h giver modesty memory

/-- II-II.107.3, ad 4. The reply to the contrary distinguishes failure to respond to a known benefit from a recipient who would gratefully respond if informed. Aquinas gives consideration for the recipient’s dignity as one possible reason for the gift. -/
theorem readiness_to_reciprocate_can_coexist_with_ignorance_of_the_benefactor
    {P : Type}
    (knowsBenefactor readyIfInformed : P → Prop)
    (recipient : P)
    (unidentified : ¬ knowsBenefactor recipient)
    (gratefulWill : readyIfInformed recipient) :
    ¬ (∀ p, readyIfInformed p → knowsBenefactor p) := fun h => unidentified (h recipient gratefulWill)

/-- II-II.107.4, arg. 1. The objector interprets the image in Wisdom 16 as predicting the cessation of benefits. The move from an image about hope to a duty of a particular benefactor requires its own premise. -/
theorem the_image_of_fading_hope_in_wisdom_yields_withdrawal_only_if_the_objectors_explanation_is_required
    {P : Type}
    (fadingHope mustWithholdFrom : P → Prop)
    (ungrateful : P)
    (wisdom : fadingHope ungrateful)
    (proposedReading : ∀ p, fadingHope p → mustWithholdFrom p) :
    mustWithholdFrom ungrateful := proposedReading ungrateful wisdom

/-- II-II.107.4, arg. 2. The objector treats an ungrateful reception as an occasion the giver provides. To infer fault in the benefactor one must establish that attribution, not merely observe the subsequent response. -/
theorem the_objection_from_occasion_of_sin_depends_on_attributing_the_recipients_response_to_the_giver
    {A : Type}
    (responseMisused suppliedOccasion culpableGift : A → Prop)
    (attribution : ∀ a, responseMisused a → suppliedOccasion a)
    (responsibility : ∀ a, suppliedOccasion a → culpableGift a) :
    ∀ a, responseMisused a → culpableGift a := fun a h => responsibility a (attribution a h)

/-- II-II.107.4, arg. 3. The objection cites Wisdom 11 on correspondence of penalty to fault. That someone could deserve to lose a gift reaches a duty on this benefactor to withhold only on an additional inference from desert to the giver’s duty. -/
theorem the_objection_about_proportionate_punishment_requires_a_further_judgment_that_the_giver_must_impose_it
    {P : Type}
    (deservesWithdrawal dutyToWithhold : P → Prop)
    (recipient : P)
    (desert : deservesWithdrawal recipient)
    (inference : ∀ p, deservesWithdrawal p → dutyToWithhold p) :
    dutyToWithhold recipient := inference recipient desert

/-- II-II.107.4, s. c.. The contrary cites Luke 6. It requires both the description of divine kindness and the norm of imitation to infer a human reason for continued beneficence. -/
theorem lukes_description_of_divine_kindness_to_the_ungrateful_supplies_the_contrarys_ground_of_imitation
    {P : Type}
    (receivesDivineKindness reasonForHumanKindness : P → Prop)
    (ungrateful : P)
    (luke : receivesDivineKindness ungrateful)
    (imitation : ∀ p, receivesDivineKindness p → reasonForHumanKindness p) :
    reasonForHumanKindness ungrateful := imitation ungrateful luke

/-- II-II.107.4, ad 1. The reply limits the statement in Wisdom to the recipient’s desert. A further benefaction judged appropriate for the giver is consistent with a judgment that the recipient did not deserve it. -/
theorem a_judgment_of_what_the_recipient_deserves_can_differ_from_what_the_giver_should_do
    {P : Type}
    (deservesBenefit giverShouldAid : P → Prop)
    (recipient : P)
    (desert : ¬ deservesBenefit recipient)
    (continuedKindness : giverShouldAid recipient) :
    ¬ (∀ p, giverShouldAid p → deservesBenefit p) := fun h => desert (h recipient continuedKindness)

/-- II-II.107.4, ad 2. Aquinas assigns the offered opportunity to the giver and the misuse to the recipient. A good intention directed to gratitude excludes the automatic imputation of a recipient’s contrary use. -/
theorem the_givers_offering_of_an_occasion_for_gratitude_and_the_recipients_occasion_for_ingratitude_are_distinct
    {A : Type}
    (offeredForGratitude misused giverResponsibleForMisuse : A → Prop)
    (gift : A)
    (purpose : offeredForGratitude gift)
    (response : misused gift)
    (boundary : ¬ giverResponsibleForMisuse gift) :
    offeredForGratitude gift ∧ ¬ (∀ a, misused a → giverResponsibleForMisuse a) := ⟨purpose, fun h => boundary (h gift response)⟩

/-- II-II.107.4, ad 3. The reply uses the analogy of a physician pursuing a cure. The answer’s earlier case of a grateful person who has not yet had an opportunity to return a gift gives a further reason against immediate punitive judgment on that evidence. -/
theorem a_benefactor_can_seek_amendment_before_passing_a_punitive_judgment_on_an_unreturned_gift
    {P : Type}
    (grateful opportunity hasReturned : P → Prop)
    (recipient : P)
    (disposition : grateful recipient)
    (obstacle : ¬ opportunity recipient)
    (occasion : ∀ p, hasReturned p → opportunity p) :
    ¬ (∀ p, (¬ hasReturned p) → ¬ grateful p) := by
  obtain ⟨p, gratitude, noReturn⟩ := Aquinas.IngratitudeAndReturn.the_absence_of_a_return_cannot_alone_establish_ingratitude grateful opportunity hasReturned recipient disposition obstacle occasion
  exact fun h => h p noReturn gratitude

end Aquinas.TheCulpabilityOfAnOmissionAndTheMercyOfTheGiverDisputed
