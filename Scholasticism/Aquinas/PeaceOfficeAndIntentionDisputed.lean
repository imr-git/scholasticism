import Scholasticism.Aquinas.ConsecrationJurisdictionAndCommunionDisputed
import Scholasticism.Aquinas.CharityAndPublicPeace

namespace Aquinas.PeaceOfficeAndIntentionDisputed

/-- II-II.40.1, arg. 1. The objection treats the verse in Matthew as an unrestricted statement that every instance receives a penalty, then infers fault from the penalty. -/
theorem the_objection_from_matthew_twenty_six_reads_the_warned_of_consequence_as_applying_to_every_instance
    {A : Type}
    (inQuestion penalized wrongful : A → Prop)
    (unrestrictedReading : ∀ a, inQuestion a → penalized a)
    (premise : ∀ a, penalized a → wrongful a) :
    ∀ a, inQuestion a → wrongful a := fun a h => premise a (unrestrictedReading a h)

/-- II-II.40.1, arg. 2. The objector takes the precepts in Matthew 5 and Romans 12 to apply to every outward action against opposition, then reasons from contradiction of the precept. -/
theorem the_objection_joins_the_sermon_on_the_mount_and_romans_under_a_universal_reading_of_nonresistance
    {A : Type}
    (outwardResistance contradictsPrecept wrongful : A → Prop)
    (nonresistance : ∀ a, outwardResistance a → contradictsPrecept a)
    (divineCommand : ∀ a, contradictsPrecept a → wrongful a) :
    ∀ a, outwardResistance a → wrongful a := fun a h => divineCommand a (nonresistance a h)

/-- II-II.40.1, arg. 3. The objection takes peace as virtuous and assumes an unrestricted opposition between conflict and the peace meant by the virtue. -/
theorem the_objection_from_peace_treats_every_public_conflict_as_contrary_to_the_act_of_a_virtue
    {A : Type}
    (publicConflict opposesVirtuousPeace wrongful : A → Prop)
    (opposition : ∀ a, publicConflict a → opposesVirtuousPeace a)
    (virtue : ∀ a, opposesVirtuousPeace a → wrongful a) :
    ∀ a, publicConflict a → wrongful a := fun a h => virtue a (opposition a h)

/-- II-II.40.1, arg. 4. The objection takes medieval restrictions on tournaments as evidence against the corresponding end. The inference needs a premise making every associated practice permissible when the end is. -/
theorem the_objection_about_tournaments_infers_the_status_of_an_end_from_the_prohibition_of_one_associated_practice
    {E A : Type}
    (permissibleEnd : E → Prop)
    (associated : A → E → Prop)
    (permissiblePractice : A → Prop)
    (endAtIssue : E)
    (tournament : A)
    (link : associated tournament endAtIssue)
    (prohibition : ¬ permissiblePractice tournament)
    (transfer : ∀ e a, permissibleEnd e → associated a e → permissiblePractice a) :
    ¬ permissibleEnd endAtIssue := fun h => prohibition (transfer endAtIssue tournament h link)

/-- II-II.40.1, s. c.. Augustine appeals to the Gospel answer about refraining from extortion and being content with one’s stipend. A universal requirement to leave the occupation would require that further counsel in the cited answer. -/
theorem augustines_reading_of_luke_distinguishes_the_admonition_against_extortion_from_a_requirement_to_abandon_ones_office
    {P : Type}
    (mustLeave toldToLeave warnedAgainstExtortion : P → Prop)
    (hearer : P)
    (luke : warnedAgainstExtortion hearer)
    (answer : ¬ toldToLeave hearer)
    (expectedCounsel : ∀ p, mustLeave p → toldToLeave p) :
    warnedAgainstExtortion hearer ∧ ¬ mustLeave hearer := ⟨luke, fun h => answer (expectedCounsel hearer h)⟩

/-- II-II.40.1, ad 1. The reply distinguishes an earthly death from spiritual loss and expressly qualifies the latter by repentance. The proof isolates why the two readings need not coincide. -/
theorem the_spiritual_reading_of_the_warning_in_matthew_need_not_predict_the_manner_of_a_persons_death
    {P : Type}
    (withinWarning diesAsDescribed unrepentant incursSpiritualLoss : P → Prop)
    (person : P)
    (fault : withinWarning person)
    (circumstance : ¬ diesAsDescribed person)
    (persistence : unrepentant person)
    (spiritualReading : ∀ p, withinWarning p → unrepentant p → incursSpiritualLoss p) :
    ∃ p, incursSpiritualLoss p ∧ ¬ diesAsDescribed p := ⟨person, spiritualReading person fault persistence, circumstance⟩

/-- II-II.40.1, ad 2. Aquinas reads Augustine on the Sermon on the Mount as imposing a standing readiness to forgo retaliation. A condition on disposition is distinguished from a universal description of outward acts. -/
theorem a_standing_disposition_of_nonretaliation_and_an_outward_case_are_distinct_objects_of_a_precept
    {P A : Type}
    (preparedToForgo : P → Prop)
    (forgoesIn : P → A → Prop)
    (person : P)
    (occasion : A)
    (readiness : preparedToForgo person)
    (distinctionOfCases : ¬ forgoesIn person occasion) :
    ¬ (∀ p, preparedToForgo p → ∀ a, forgoesIn p a) := fun h => distinctionOfCases (h person readiness occasion)

/-- II-II.40.1, ad 3. The reply cites Augustine to Boniface and compares ends. The intended good is peace. A means directed beyond itself cannot on that account be identical with the ultimate end. -/
theorem the_priority_of_peace_as_an_end_excludes_making_conflict_its_own_final_end
    {G : Type}
    (orderedTo : G → G → Prop)
    (conflict peace : G)
    (endOfPeace : orderedTo conflict peace)
    (properOrder : ∀ g, ¬ orderedTo g g) :
    conflict ≠ peace := fun eq => properOrder peace (eq ▸ endOfPeace)

/-- II-II.40.1, ad 4. Aquinas narrows the scope of the tournament prohibition by reference to harm and cites Jerome for a contrast. The proof concerns the restricted quantifier in that response. -/
theorem one_prohibited_practice_can_be_classified_by_its_harm_without_a_universal_judgment_about_every_practice
    {A : Type}
    (belongsToClass harmful fallsUnderProhibition : A → Prop)
    (comparison : A)
    (sameClass : belongsToClass comparison)
    (absence : ¬ harmful comparison)
    (scopeOfRule : ∀ a, fallsUnderProhibition a → harmful a) :
    ¬ (∀ a, belongsToClass a → fallsUnderProhibition a) := fun h => absence (scopeOfRule comparison (h comparison sameClass))

/-- II-II.40.2, arg. 1. Gregory’s shepherd is responsible for those under his care. The objection requires the added claim that this responsibility entails the personal act under discussion. -/
theorem the_objection_from_gregorys_shepherd_requires_identifying_an_office_of_care_with_one_specific_means
    {P : Type}
    (shepherd owesCare chargedWithSpecificAct : P → Prop)
    (prelate : P)
    (office : shepherd prelate)
    (gregory : ∀ p, shepherd p → owesCare p)
    (identification : ∀ p, owesCare p → chargedWithSpecificAct p) :
    chargedWithSpecificAct prelate := identification prelate (gregory prelate office)

/-- II-II.40.2, arg. 2. The objection cites an account in Leo’s correspondence as evidence of a bishop’s presence. The inference to a specific role requires a premise linking attendance to that role. -/
theorem leos_account_of_a_bishops_presence_does_not_alone_identify_the_function_performed_there
    {P : Type}
    (attended performedRole : P → Prop)
    (bishop : P)
    (letter : attended bishop)
    (proposedInference : ∀ p, attended p → performedRole p) :
    performedRole bishop := proposedInference bishop letter

/-- II-II.40.2, arg. 3. Romans 1 is invoked to connect assent and action. The objection requires the responsibilities of the counselor and the person acting to coincide. -/
theorem the_objection_from_romans_treats_counsel_and_personal_execution_as_equivalent_under_the_same_office
    {P A : Type}
    (mayCounsel mayPerform : P → A → Prop)
    (cleric : P)
    (matter : A)
    (historicalClaim : mayCounsel cleric matter)
    (transfer : ∀ p a, mayCounsel p a → mayPerform p a) :
    mayPerform cleric matter := transfer cleric matter historicalClaim

/-- II-II.40.2, arg. 4. The objection moves from an act’s merit in a particular case to its fittingness for clerics. This requires a rule independent of individual obligations. -/
theorem the_objection_from_merit_requires_a_meritorious_act_for_one_person_to_be_fitting_for_every_office
    {P A : Type}
    (meritorious fitting : P → A → Prop)
    (layperson cleric : P)
    (act : A)
    (merit : meritorious layperson act)
    (roleIndependent : ∀ p q a, meritorious p a → fitting q a) :
    fitting cleric act := roleIndependent layperson cleric act merit

/-- II-II.40.2, s. c.. The opposing argument reads the command addressed to Peter in Matthew 26 in a representative sense for bishops and clerics. -/
theorem the_command_to_peter_is_applied_to_the_ministry_he_represents_in_the_opposing_reading
    {P : Type}
    (inRepresentedOffice boundByRestraint : P → Prop)
    (bishop : P)
    (office : inRepresentedOffice bishop)
    (peterReading : ∀ p, inRepresentedOffice p → boundByRestraint p) :
    boundByRestraint bishop := peterReading bishop office

/-- II-II.40.2, ad 1. In the reply Aquinas reads Second Corinthians 10 in terms of prayer and salutary admonition, offering a mode of pastoral care consonant with office. -/
theorem a_shepherd_can_discharge_a_duty_of_care_by_spiritual_ministry
    {A : Type}
    (prayerOrCounsel servesFlock consonantWithOffice : A → Prop)
    (ministry : A)
    (exampleOfMinistry : prayerOrCounsel ministry)
    (care : ∀ a, prayerOrCounsel a → servesFlock a)
    (vocation : ∀ a, prayerOrCounsel a → consonantWithOffice a) :
    ∃ a, servesFlock a ∧ consonantWithOffice a := ⟨ministry, care ministry exampleOfMinistry, vocation ministry exampleOfMinistry⟩

/-- II-II.40.2, ad 2. The reply invokes priestly service and distinguishes presence for pastoral assistance from the activity outside the clerical office. -/
theorem spiritual_attendance_gives_a_counterexample_to_identifying_every_bystanders_office_with_the_same_activity
    {P : Type}
    (present suppliesPastoralCare performsExcludedAct : P → Prop)
    (cleric : P)
    (attendance : present cleric)
    (service : suppliesPastoralCare cleric)
    (distinctOffice : ¬ performsExcludedAct cleric) :
    suppliesPastoralCare cleric ∧ ¬ (∀ p, present p → performsExcludedAct p) := ⟨service, fun h => distinctOffice (h cleric attendance)⟩

/-- II-II.40.2, ad 3. The reply distinguishes oversight under the office assigned to an end from the holder’s own execution of each act. The prior role principle supplies a limit on the second. -/
theorem responsibility_for_an_end_does_not_require_personal_execution_of_each_related_act
    {P A : Type}
    (holdsOffice : P → Prop)
    (incompatible : A → Prop)
    (permitted oversees : P → A → Prop)
    (minister : P)
    (task : A)
    (office : holdsOffice minister)
    (conflict : incompatible task)
    (fidelity : ∀ p a, holdsOffice p → permitted p a → ¬ incompatible a)
    (oversight : oversees minister task) :
    oversees minister task ∧ ¬ permitted minister task := ⟨oversight, Aquinas.CharityAndPublicPeace.a_role_can_exclude_an_act_on_account_of_its_own_office holdsOffice incompatible permitted minister task office conflict fidelity⟩

/-- II-II.40.2, ad 4. Aquinas uses the analogy of a vow of virginity to explain why the goodness of a kind of act does not make its exercise fitting for every person. -/
theorem a_vow_can_change_what_is_permitted_for_its_bearer_even_when_an_act_is_honorable_in_another_state
    {P A : Type}
    (permitted : P → A → Prop)
    (boundByVow : P → Prop)
    (conflictsWithVow : A → Prop)
    (married vowed : P)
    (act : A)
    (permissible : permitted married act)
    (promise : boundByVow vowed)
    (conflict : conflictsWithVow act)
    (fidelity : ∀ p a, boundByVow p → conflictsWithVow a → ¬ permitted p a) :
    permitted married act ∧ ¬ permitted vowed act := ⟨permissible, fidelity vowed act promise conflict⟩

end Aquinas.PeaceOfficeAndIntentionDisputed
