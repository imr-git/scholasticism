import Scholasticism.Aquinas.PrudenceAsVirtueAndCommandDisputed

namespace Aquinas.PrudenceInTheHouseholdAndCityDisputed

/-- II-II.47.9, arg. 1. The objector takes Isidore’s inquietude as motion proper exclusively to appetite and transfers the exclusion to solicitude. -/
theorem taking_all_unrest_as_exclusively_appetitive_excludes_it_from_a_rational_habit
    {A : Type}
    (restless exclusivelyAppetitive prudential : A → Prop)
    (concern : A)
    (isidore : restless concern)
    (motion : ∀ a, restless a → exclusivelyAppetitive a)
    (rationalHabit : ∀ a, prudential a → ¬ exclusivelyAppetitive a) :
    ¬ prudential concern := fun h => rationalHabit concern h (motion concern isidore)

/-- II-II.47.9, arg. 2. Samuel says the lost animals have been found. The objector extends the removal of concern over a settled matter to prudent judgment generally. -/
theorem the_objection_from_samuels_reassurance_assumes_the_same_certainty_applies_in_every_practical_matter
    {C : Type}
    (settled prudentJudgment solicitude : C → Prop)
    (practicalCase : C)
    (approved : prudentJudgment practicalCase)
    (generalization : ∀ c, prudentJudgment c → settled c)
    (reassurance : ∀ c, settled c → ¬ solicitude c) :
    ¬ solicitude practicalCase := reassurance practicalCase (generalization practicalCase approved)

/-- II-II.47.9, arg. 3. The objection interprets Aristotelian composure as excluding solicitude and assumes a case where magnanimity and prudence coexist. -/
theorem the_objection_from_magnanimity_treats_composure_and_every_kind_of_concern_as_opposites
    {P : Type}
    (magnanimous prudent concerned : P → Prop)
    (person : P)
    (agreement : magnanimous person ∧ prudent person)
    (inactivityReading : ∀ p, magnanimous p → ¬ concerned p) :
    ¬ (∀ p, prudent p → concerned p) := fun h => inactivityReading person agreement.1 (h person agreement.2)

/-- II-II.47.9, s. c.. First Peter’s injunction to be prudent and watchful in prayer is interpreted as an association between prudent practice and vigilance. -/
theorem the_exhortation_to_vigilance_in_prayer_connects_an_exercise_of_prudence_with_solicitude
    {A : Type}
    (prudent vigilant solicitude : A → Prop)
    (prayer : A)
    (peter : prudent prayer ∧ vigilant prayer)
    (interpretation : ∀ a, vigilant a → solicitude a) :
    ∃ a, prudent a ∧ solicitude a := ⟨prayer, peter.1, interpretation prayer peter.2⟩

/-- II-II.47.9, ad 1. The reply distinguishes the source of movement from its ordering by command. One directed action can have both relations. -/
theorem motion_from_appetite_and_its_direction_by_reason_can_belong_to_one_act_of_solicitude
    {A : Type}
    (movedFromAppetite directedByReason solicitude : A → Prop)
    (act : A)
    (motive : movedFromAppetite act)
    (guidance : directedByReason act)
    (reading : ∀ a, movedFromAppetite a → directedByReason a → solicitude a) :
    movedFromAppetite act ∧ directedByReason act ∧ solicitude act := ⟨motive, guidance, reading act motive guidance⟩

/-- II-II.47.9, ad 2. Aquinas limits certainty to what a subject matter admits. Agreement with the evidence so far need not determine which of two contingent outcomes will occur. -/
theorem an_unsettled_contingency_can_leave_scope_for_solicitude_despite_the_evidence_available_to_practical_judgment
    {C E : Type}
    (evidence : C → E)
    (occurs : C → Prop)
    (first second : C)
    (sameEvidence : evidence first = evidence second)
    (contingency : occurs first ∧ ¬ occurs second) :
    ¬ (∀ x y, evidence x = evidence y → (occurs x ↔ occurs y)) := fun h => contingency.2 ((h first second sameEvidence).1 contingency.1)

/-- II-II.47.9, ad 3. Aquinas recalls the passions to explain excessive concern. In the stated case the fear prompts consultation and an exaggerated estimate undermines accurate judgment. -/
theorem the_earlier_account_of_fear_distinguishes_its_motive_to_seek_counsel_from_the_effect_of_exaggerating_the_danger
    {P : Type}
    (fears regardsAsGrave seeksAdvice exaggerates judgesAccurately : P → Prop)
    (person : P)
    (fear : fears person)
    (magnitude : ∀ x, fears x → regardsAsGrave x)
    (uncertainty : ∀ x, regardsAsGrave x → seeksAdvice x)
    (distortion : exaggerates person)
    (errorRule : ∀ x, exaggerates x → ¬ judgesAccurately x) :
    seeksAdvice person ∧ ¬ judgesAccurately person := Aquinas.MoralFearEffects.seeking_counsel_and_judging_well fears regardsAsGrave seeksAdvice exaggerates judgesAccurately person fear magnitude uncertainty distortion errorRule

/-- II-II.47.10, arg. 1. The objection moves from Aristotle’s attribution to justice to the exclusion of a distinct virtue. -/
theorem excluding_prudence_from_the_common_good_requires_treating_justices_relation_to_it_as_exclusive
    {H : Type}
    (relatesToCommonGood : H → Prop)
    (justice prudence : H)
    (exclusiveReading : ∀ h, relatesToCommonGood h → h = justice)
    (difference : prudence ≠ justice) :
    ¬ relatesToCommonGood prudence := fun h => difference (exclusiveReading prudence h)

/-- II-II.47.10, arg. 2. The objector adduces someone neglecting private affairs to pursue public goods and takes adequate attention to private affairs as necessary for prudence. -/
theorem a_case_of_neglecting_private_affairs_supports_the_objection_only_under_the_assumed_private_good_condition
    {P : Type}
    (seeksCommon attendsPrivate prudent : P → Prop)
    (person : P)
    (instanceGiven : seeksCommon person ∧ ¬ attendsPrivate person)
    (restriction : ∀ p, prudent p → attendsPrivate p) :
    ∃ p, seeksCommon p ∧ ¬ prudent p := ⟨person, instanceGiven.1, fun h => instanceGiven.2 (restriction person h)⟩

/-- II-II.47.10, arg. 3. The objector takes temperance as directed solely to private good and extends the restriction to another cardinal virtue. -/
theorem the_argument_from_temperance_needs_an_analogy_transferring_private_scope_across_the_cardinal_virtues
    {H : Type}
    (onlyPrivate cardinal : H → Prop)
    (temperance prudence : H)
    (appearance : onlyPrivate temperance)
    (division : cardinal temperance ∧ cardinal prudence)
    (analogy : ∀ x y, cardinal x → cardinal y → onlyPrivate x → onlyPrivate y) :
    onlyPrivate prudence := analogy temperance prudence division.1 division.2 appearance

/-- II-II.47.10, s. c.. Matthew 24 calls the steward prudent and places him over a household. The case contradicts exclusion of every form of household government from prudence. -/
theorem the_prudent_steward_of_matthew_provides_a_scriptural_case_involving_responsibility_for_a_household
    {P : Type}
    (prudent entrustedHousehold : P → Prop)
    (steward : P)
    (matthew : prudent steward ∧ entrustedHousehold steward) :
    ¬ (∀ p, prudent p → ¬ entrustedHousehold p) := fun h => h steward matthew.1 matthew.2

/-- II-II.47.10, ad 1. Aquinas pairs legal justice with political prudence as moral virtue with practical reason. An identical end does not collapse those formal roles. -/
theorem legal_justice_and_political_prudence_can_share_a_common_good_while_retaining_different_formal_roles
    {H E F : Type}
    (endOf : H → E)
    (formalRole : H → F)
    (politicalPrudence legalJustice : H)
    (commonEnd : endOf politicalPrudence = endOf legalJustice)
    (distinctRoles : formalRole politicalPrudence ≠ formalRole legalJustice) :
    endOf politicalPrudence = endOf legalJustice ∧ politicalPrudence ≠ legalJustice := Aquinas.PrudenceInAction.different_formal_objects_distinguish_prudence_from_another_intellectual_habit endOf formalRole politicalPrudence legalJustice commonEnd distinctRoles

/-- II-II.47.10, ad 2. Aquinas argues that private flourishing depends upon goods of household or city. This verifies the necessary-condition argument while leaving the further account of a part’s fitness to its whole open. -/
theorem a_personal_good_that_requires_a_common_good_cannot_be_secured_while_its_social_condition_is_absent
    {P C : Type}
    (belongs : P → C → Prop)
    (flourishes : P → Prop)
    (wellOrdered : C → Prop)
    (citizen : P)
    (city : C)
    (membership : belongs citizen city)
    (condition : ∀ p c, belongs p c → flourishes p → wellOrdered c)
    (deprivation : ¬ wellOrdered city) :
    ¬ flourishes citizen := fun h => deprivation (condition citizen city membership h)

/-- II-II.47.10, ad 3. Aquinas notes that law can command an act of temperance or fortitude. A legal precept ordered to a common good supplies the public relation in an instance. -/
theorem the_reach_of_common_law_supplies_a_counterexample_to_an_exclusively_private_scope_for_temperance
    {A : Type}
    (temperate legallyRequired commonGood : A → Prop)
    (act : A)
    (precept : temperate act ∧ legallyRequired act)
    (law : ∀ a, legallyRequired a → commonGood a) :
    ∃ a, temperate a ∧ commonGood a := ⟨act, precept.1, law act precept.2⟩

/-- II-II.47.11, arg. 1. A literal general identification yields the same species only if its terms refer to the unrestricted personal and political habits. -/
theorem the_first_objection_reads_the_ethics_as_a_general_identity_of_personal_and_political_prudence
    {H S : Type}
    (speciesOf : H → S)
    (political personal : H)
    (identityReading : political = personal) :
    speciesOf political = speciesOf personal := congrArg speciesOf identityReading

/-- II-II.47.11, arg. 2. The objection treats the virtue of the good person and the ruler as one in a way that excludes two differently ordered habits. -/
theorem the_identity_of_a_good_persons_and_a_good_rulers_virtue_yields_identity_of_special_habits_only_under_a_uniqueness_assumption
    {H : Type}
    (belongsToGoodRuler : H → Prop)
    (political personal : H)
    (jointAttribution : belongsToGoodRuler political ∧ belongsToGoodRuler personal)
    (uniqueness : ∀ x y, belongsToGoodRuler x → belongsToGoodRuler y → x = y) :
    political = personal := uniqueness political personal jointAttribution.1 jointAttribution.2

/-- II-II.47.11, arg. 3. The objector supplies the general rule that subordination of ends leaves species unchanged. -/
theorem the_ordering_of_private_to_common_good_implies_identity_of_habit_only_if_nested_ends_do_not_distinguish_habits
    {H E S : Type}
    (endOf : H → E)
    (speciesOf : H → S)
    (ordered : E → E → Prop)
    (personal civic : H)
    (orderOfGoods : ordered (endOf personal) (endOf civic))
    (restriction : ∀ x y, ordered (endOf x) (endOf y) → speciesOf x = speciesOf y) :
    speciesOf personal = speciesOf civic := restriction personal civic orderOfGoods

inductive PracticalDiscipline where
  | personal | economic | political
  deriving DecidableEq
inductive CommunityGood where
  | individual | household | city
  deriving DecidableEq

def properGood : PracticalDiscipline → CommunityGood
  | .personal => .individual
  | .economic => .household
  | .political => .city

def disciplineFor : CommunityGood → PracticalDiscipline
  | .individual => .personal
  | .household => .economic
  | .city => .political

/-- II-II.47.11, s. c. The three disciplines are distinguished by three ends. -/
theorem the_three_practical_disciplines_have_distinct_ends_for_person_household_and_city :
    (∀ d, disciplineFor (properGood d) = d) ∧ (∀ g, properGood (disciplineFor g) = g) := by
  constructor
  · intro d
    cases d <;> rfl
  · intro g
    cases g <;> rfl

/-- II-II.47.11, ad 1. Aquinas restricts Aristotle’s identification to the habit already ordered to the civic good and distinguishes the general and specific descriptions. -/
theorem the_political_habit_can_be_prudence_by_general_character_and_political_by_its_particular_end
    {H : Type}
    (rightReasonForAction orderedToCity political : H → Prop)
    (habit : H)
    (commonFeature : rightReasonForAction habit)
    (properEnd : orderedToCity habit)
    (classification : ∀ h, rightReasonForAction h → orderedToCity h → political h) :
    rightReasonForAction habit ∧ political habit := ⟨commonFeature, classification habit commonFeature properEnd⟩

/-- II-II.47.11, ad 2. The reply treats participation in both roles as consistent with different role-specific habits. -/
theorem one_person_can_be_capable_of_ruling_and_of_obeying_without_those_abilities_becoming_one_role
    {P H : Type}
    (possesses : P → H → Prop)
    (person : P)
    (governing obeying : H)
    (capacity : possesses person governing ∧ possesses person obeying)
    (distinction : governing ≠ obeying) :
    ∃ x y, x ≠ y ∧ possesses person x ∧ possesses person y := ⟨governing, obeying, distinction, capacity⟩

/-- II-II.47.11, ad 3. Aquinas treats the ends as ordered and still different. Habits with these distinct determinate ends therefore differ. -/
theorem the_subordination_of_one_end_to_another_is_compatible_with_their_distinguishing_two_habits
    {H E : Type}
    (endOf : H → E)
    (ordered : E → E → Prop)
    (personal civic : H)
    (priority : ordered (endOf personal) (endOf civic))
    (distinction : endOf personal ≠ endOf civic) :
    ordered (endOf personal) (endOf civic) ∧ personal ≠ civic := ⟨priority, fun h => distinction (congrArg endOf h)⟩

/-- II-II.47.12, arg. 1. The objection takes the distinction of governing and being governed as exclusive of any prudence in someone who is governed. -/
theorem the_objection_reads_the_politics_as_restricting_the_prudence_of_government_to_rulers_in_every_respect
    {P : Type}
    (ruler governed prudent : P → Prop)
    (subjectPerson : P)
    (station : governed subjectPerson)
    (exclusion : ∀ p, governed p → ¬ ruler p)
    (aristotleReading : ∀ p, prudent p → ruler p) :
    ¬ prudent subjectPerson := fun h => exclusion subjectPerson station (aristotleReading subjectPerson h)

/-- II-II.47.12, arg. 2. The supposed absence of deliberative capacity is an objector’s premise taken from Aristotle’s Politics. -/
theorem denying_all_deliberation_to_a_governed_person_would_exclude_prudence_given_its_relation_to_counsel
    {P : Type}
    (canDeliberate prudent : P → Prop)
    (subjectPerson : P)
    (historicalPremise : ¬ canDeliberate subjectPerson)
    (ethics : ∀ p, prudent p → canDeliberate p) :
    ¬ prudent subjectPerson := fun h => historicalPremise (ethics subjectPerson h)

/-- II-II.47.12, arg. 3. The objector restricts the range of command to jurisdiction over others and then denies such jurisdiction to a subject. -/
theorem the_objection_assumes_all_prudential_command_is_command_over_other_people
    {P : Type}
    (commandsOthers prudent : P → Prop)
    (subjectPerson : P)
    (jurisdiction : ¬ commandsOthers subjectPerson)
    (restriction : ∀ p, prudent p → commandsOthers p) :
    ¬ prudent subjectPerson := fun h => jurisdiction (restriction subjectPerson h)

/-- II-II.47.12, s. c.. The contrary distinguishes legislation and judgment of civic particulars. An instance involving a citizen supplies the relevant scope of political prudence. -/
theorem particular_civic_actions_can_be_exercised_by_people_who_do_not_legislate
    {P : Type}
    (governed judgesCivicParticular politicalExercise : P → Prop)
    (citizen : P)
    (caseGiven : governed citizen ∧ judgesCivicParticular citizen)
    (division : ∀ p, judgesCivicParticular p → politicalExercise p) :
    ∃ p, governed p ∧ politicalExercise p := ⟨citizen, caseGiven.1, division citizen caseGiven.2⟩

/-- II-II.47.12, ad 1. The reply distinguishes a subject as subject from the person who also acts under reason. The article’s own result supplies the counterexample to the unrestricted inference. -/
theorem the_absence_of_a_governing_role_from_the_description_of_a_subject_does_not_exhaust_the_subjects_personal_acts
    {P : Type}
    (governed exercisesJudgment : P → Prop)
    (citizen : P)
    (condition : governed citizen)
    (rationalAgency : exercisesJudgment citizen) :
    ¬ (∀ p, governed p → ¬ exercisesJudgment p) := Aquinas.PrudenceInAction.being_governed_does_not_remove_an_agents_own_practical_judgment governed exercisesJudgment citizen condition rationalAgency

/-- II-II.47.12, ad 2. The reply assigns deliberation to the person as rational while describing the direction received under a different relation. -/
theorem rational_deliberation_can_belong_to_a_person_who_receives_direction_from_another
    {P : Type}
    (receivesDirection rational canDeliberate : P → Prop)
    (person : P)
    (direction : receivesDirection person)
    (reason : rational person)
    (agency : ∀ p, rational p → canDeliberate p) :
    receivesDirection person ∧ canDeliberate person := ⟨direction, agency person reason⟩

/-- II-II.47.12, ad 3. Aquinas explains that practical reason can direct one’s own powers. A self-directed act of command refutes an exclusively interpersonal reading. -/
theorem self_command_supplies_a_case_outside_the_command_of_one_person_over_another
    {P : Type}
    (directs : P → P → Prop)
    (person : P)
    (selfDirection : directs person person) :
    ¬ (∀ x y, directs x y → x ≠ y) := fun h => h person person selfDirection rfl

end Aquinas.PrudenceInTheHouseholdAndCityDisputed
