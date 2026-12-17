import Scholasticism.Aquinas.PrudenceInReasonAndExperienceDisputed
import Scholasticism.Aquinas.IntellectualFaculty

namespace Aquinas.PrudenceAsVirtueAndCommandDisputed

/-- II-II.47.5, arg. 1. The objector reads Aristotle’s definition as universally about virtue and takes appearing in it to exclude particular standing. -/
theorem the_objection_from_the_definition_assumes_a_determinant_named_in_every_virtue_cannot_itself_be_a_special_virtue
    {H : Type}
    (occursInGeneralDefinition specialVirtue : H → Prop)
    (prudence : H)
    (appearance : occursInGeneralDefinition prudence)
    (restriction : ∀ h, specialVirtue h → ¬ occursInGeneralDefinition h) :
    ¬ specialVirtue prudence := fun h => restriction prudence h appearance

/-- II-II.47.5, arg. 2. The objection treats the universality of cooperation in choosing means as incompatible with being a special virtue. -/
theorem helping_with_the_means_in_every_virtue_excludes_a_special_virtue_only_if_universal_assistance_is_disqualifying
    {H : Type}
    (moral specialVirtue : H → Prop)
    (helps : H → H → Prop)
    (prudence : H)
    (universality : ∀ h, moral h → helps prudence h)
    (exclusion : ∀ h, specialVirtue h → ∃ v, moral v ∧ ¬ helps h v) :
    ¬ specialVirtue prudence := fun h => let ⟨v, hm, hn⟩ := exclusion prudence h; hn (universality v hm)

/-- II-II.47.5, arg. 3. The objector takes a special object to be some virtuous action outside the scope of the other virtues and denies a restriction of that kind to prudence. -/
theorem the_range_of_actions_covered_by_prudence_defeats_specialization_only_under_a_material_criterion
    {H A : Type}
    (virtuous : A → Prop)
    (considers : H → A → Prop)
    (specialVirtue : H → Prop)
    (prudence : H)
    (sharedMatter : ∀ a, virtuous a → considers prudence a)
    (criterion : ∀ h, specialVirtue h → ∃ a, virtuous a ∧ ¬ considers h a) :
    ¬ specialVirtue prudence := fun h => let ⟨a, hv, hn⟩ := criterion prudence h; hn (sharedMatter a hv)

/-- II-II.47.5, s. c.. The contrary cites Wisdom 8. Distinguishing the two named positions is enough to distinguish their corresponding terms under the proposed enumeration. -/
theorem wisdoms_enumeration_assigns_different_entries_to_prudence_and_justice
    {H N : Type}
    (position : H → N)
    (prudence justice : H)
    (first second : N)
    (wisdom : position prudence = first ∧ position justice = second)
    (differentEntries : first ≠ second) :
    prudence ≠ justice := fun h => differentEntries (wisdom.1.symm.trans ((congrArg position h).trans wisdom.2))

/-- II-II.47.5, ad 1. The reply restricts the definition to moral virtue. An intellectual habit outside that class witnesses the failure of the proposed universal scope. -/
theorem a_definition_restricted_to_moral_virtue_leaves_other_intellectual_virtues_outside_its_domain
    {H : Type}
    (virtue moral coveredByDefinition : H → Prop)
    (intellectualHabit : H)
    (intellectualCase : virtue intellectualHabit ∧ ¬ moral intellectualHabit)
    (domain : ∀ h, coveredByDefinition h → moral h) :
    ¬ (∀ h, virtue h → coveredByDefinition h) := fun h => intellectualCase.2 (domain intellectualHabit (h intellectualHabit intellectualCase.1))

/-- II-II.47.5, ad 2. Aquinas illustrates cooperation across a genus by the sun’s influence on bodies. Universal reach fails to imply universal identity in any genus with two distinct members. -/
theorem acting_in_every_species_does_not_by_itself_make_the_thing_that_helps_identical_with_every_species
    {H : Type}
    (helps : H → H → Prop)
    (influence first second : H)
    (universality : ∀ h, helps influence h)
    (distinction : first ≠ second) :
    helps influence first ∧ helps influence second ∧ ¬ (∀ h, influence = h) := ⟨universality first, universality second, fun h => distinction ((h first).symm.trans (h second))⟩

/-- II-II.47.5, ad 3. The reply gives two formal aspects for one material object. The article’s formal-object lemma distinguishes the habits once both descriptions are supplied. -/
theorem one_action_can_be_the_object_of_reason_as_true_and_of_appetite_as_good
    {H M F : Type}
    (matter : H → M)
    (aspect : H → F)
    (rationalHabit appetitiveHabit : H)
    (sameAction : matter rationalHabit = matter appetitiveHabit)
    (truthAndGood : aspect rationalHabit ≠ aspect appetitiveHabit) :
    matter rationalHabit = matter appetitiveHabit ∧ rationalHabit ≠ appetitiveHabit := Aquinas.PrudenceInAction.different_formal_objects_distinguish_prudence_from_another_intellectual_habit matter aspect rationalHabit appetitiveHabit sameAction truthAndGood

/-- II-II.47.6, arg. 1. The objection moves from reason’s relation to appetite to a claim about the habit of prudence and a moral virtue. -/
theorem the_objection_about_setting_the_end_transfers_a_relation_between_faculties_to_each_of_their_habits
    {H F : Type}
    (seat : H → F)
    (ordersFaculty : F → F → Prop)
    (fixesEnd : H → H → Prop)
    (prudence moralVirtue : H)
    (reason appetite : F)
    (placement : seat prudence = reason ∧ seat moralVirtue = appetite)
    (orderOfPowers : ordersFaculty reason appetite)
    (transfer : ∀ x y, ordersFaculty (seat x) (seat y) → fixesEnd x y) :
    fixesEnd prudence moralVirtue := transfer prudence moralVirtue (placement.1 ▸ placement.2 ▸ orderOfPowers)

/-- II-II.47.6, arg. 2. The objector assimilates the final relation to reason to a final relation to prudence itself. -/
theorem the_objection_identifies_the_rule_of_practical_reason_with_the_end_to_which_other_operations_are_ordered
    {G : Type}
    (orderedTo : G → G → Prop)
    (moralAction reason prudence : G)
    (orderOfParts : orderedTo moralAction reason)
    (identification : reason = prudence) :
    orderedTo moralAction prudence := identification ▸ orderOfParts

/-- II-II.47.6, arg. 3. Aquinas reports an argument from the authority of a higher art: the conclusion needs command over means to be sufficient as well as characteristic of authority over the end. -/
theorem inferring_jurisdiction_over_the_end_from_command_over_means_requires_a_converse
    {H : Type}
    (commandsMeans governsEnd : H → Prop)
    (prudence : H)
    (directs : commandsMeans prudence)
    (converseRule : ∀ h, commandsMeans h → governsEnd h) :
    governsEnd prudence := converseRule prudence directs

/-- II-II.47.6, s. c.. The contrary reading of Aristotle assigns right intention to moral virtue and right choice of means to prudence, leaving the end presupposed by this latter work. -/
theorem the_ethics_assigns_right_intention_of_the_end_and_direction_of_means_to_distinct_roles
    {H : Type}
    (intendsEnd arrangesMeans fixesEnd : H → Prop)
    (moralVirtue prudence : H)
    (ethics : intendsEnd moralVirtue ∧ arrangesMeans prudence)
    (priorEnd : ∀ h, arrangesMeans h → ¬ fixesEnd h) :
    intendsEnd moralVirtue ∧ ¬ fixesEnd prudence := ⟨ethics.1, priorEnd prudence ethics.2⟩

/-- II-II.47.6, ad 1. Aquinas refers explicitly to the First Part. Its proof identifies synderesis as a natural habit grasping first practical principles and distinguishes that habit from a faculty. -/
theorem the_first_part_identifies_the_habit_grasping_practical_first_principles_used_in_directing_prudence
    {E : Type}
    (synderesis firstPractical : E)
    (graspedBy : E → E)
    (naturalHabit power : E → Prop)
    (principles : graspedBy firstPractical = synderesis)
    (natural : naturalHabit (graspedBy firstPractical))
    (distinction : ∀ h, naturalHabit h → ¬ power h) :
    naturalHabit synderesis ∧ ¬ power synderesis := Aquinas.Prima.synderesis_is_the_habit_of_practical_first_principles E synderesis firstPractical graspedBy naturalHabit power principles natural distinction

/-- II-II.47.6, ad 2. The second reply refers to the preceding answer. Distinguishing the source of ends from the habit choosing means prevents the identification presupposed by the second objection. -/
theorem an_operation_can_take_its_end_from_natural_reason_while_the_particular_means_is_set_by_prudence
    {H A : Type}
    (fixesEnd choosesMeans : H → A → Prop)
    (naturalReason prudence : H)
    (action : A)
    (principle : fixesEnd naturalReason action)
    (distinctRole : ¬ fixesEnd prudence action)
    (application : choosesMeans prudence action) :
    choosesMeans prudence action ∧ naturalReason ≠ prudence := ⟨application, fun h => distinctRole (h ▸ principle)⟩

/-- II-II.47.6, ad 3. The reply compares synderesis directing prudence to understanding directing science. Following two ordered stages reveals an earlier source for the resulting direction. -/
theorem the_direction_of_moral_virtue_by_prudence_can_itself_be_directed_by_an_earlier_principle
    {H : Type}
    (directs : H → H → Prop)
    (firstPrinciples prudence moralVirtue : H)
    (principle : directs firstPrinciples prudence)
    (preparation : directs prudence moralVirtue) :
    ∃ h, directs firstPrinciples h ∧ directs h moralVirtue := ⟨prudence, principle, preparation⟩

/-- II-II.47.7, arg. 1. Treating determination of the concrete mean as the original fixing of the end transfers the previous exclusion to this different question. -/
theorem the_objection_from_the_mean_as_end_equivocates_between_fixing_the_aim_and_finding_its_instance
    {H : Type}
    (fixesEnd findsMean : H → Prop)
    (prudence : H)
    (previous : ¬ fixesEnd prudence)
    (identification : ∀ h, findsMean h → fixesEnd h) :
    ¬ findsMean prudence := fun h => previous (identification prudence h)

/-- II-II.47.7, arg. 2. The objector treats seeking the mean as essential to moral virtue and transfers this to the causal question concerning its instantiation. -/
theorem the_objection_from_essential_predication_denies_any_external_cause_of_a_trait_under_that_description
    {T : Type}
    (essential externallyCaused : T → Prop)
    (seekingTheMean : T)
    (definitionOfVirtue : essential seekingTheMean)
    (exclusion : ∀ t, essential t → ¬ externallyCaused t) :
    ¬ externallyCaused seekingTheMean := exclusion seekingTheMean definitionOfVirtue

/-- II-II.47.7, arg. 3. Cicero describes a habitual inclination after the manner of nature. The objector takes that description to exclude rational direction. -/
theorem the_objection_excludes_prudence_by_treating_natural_inclination_and_guidance_by_reason_as_incompatible
    {A : Type}
    (naturallyInclined guidedByReason : A → Prop)
    (moralAct : A)
    (cicero : naturallyInclined moralAct)
    (opposition : ∀ a, naturallyInclined a → ¬ guidedByReason a) :
    ¬ guidedByReason moralAct := opposition moralAct cicero

/-- II-II.47.7, s. c.. The opposing definition identifies reason as determining the mean. A reported determination of a given case supplies an instance. -/
theorem the_definition_of_moral_virtue_refers_the_determination_of_the_mean_to_what_the_prudent_person_judges
    {P C : Type}
    (prudent : P → Prop)
    (determinesMean : P → C → Prop)
    (judge : P)
    (situation : C)
    (definitionApplied : prudent judge ∧ determinesMean judge situation) :
    ∃ p, prudent p ∧ determinesMean p situation := ⟨judge, definitionApplied⟩

/-- II-II.47.7, ad 1. The reply refers to the body and applies its result about fitness in a particular set of circumstances. -/
theorem the_mean_can_be_a_prior_end_while_concrete_circumstances_distinguish_which_response_realizes_it
    {A C : Type}
    (fits reachesMean : A → C → Prop)
    (first second : A)
    (situation : C)
    (fitness : fits first situation)
    (defect : ¬ fits second situation)
    (criterion : ∀ a c, reachesMean a c ↔ fits a c) :
    reachesMean first situation ∧ ¬ reachesMean second situation := Aquinas.PrudenceInAction.the_mean_in_a_particular_action_can_be_found_by_reasoning_about_means fits reachesMean first second situation fitness defect criterion

/-- II-II.47.7, ad 2. Aquinas’s example of an agent producing a form in matter distinguishes causing an instance from establishing the essential rule which the instance satisfies. -/
theorem causing_an_instance_of_a_form_can_presuppose_what_belongs_to_that_form_essentially
    {C : Type}
    (instanceOfVirtue seeksMean produced : C → Prop)
    (episode : C)
    (instanceGiven : instanceOfVirtue episode ∧ produced episode)
    (essential : ∀ c, instanceOfVirtue c → seeksMean c) :
    ∃ c, produced c ∧ seeksMean c := ⟨episode, instanceGiven.2, essential episode instanceGiven.1⟩

/-- II-II.47.7, ad 3. If two circumstances require different responses, no fixed response answers both. -/
theorem one_invariant_response_cannot_realize_two_different_circumstantial_means
    {C A : Type} (fittingResponse : C → A) (first second : C)
    (variation : fittingResponse first ≠ fittingResponse second) :
    ¬ (∃ fixedResponse, ∀ c, fittingResponse c = fixedResponse) := by
  rintro ⟨fixedResponse, h⟩
  exact variation ((h first).trans (h second).symm)

/-- II-II.47.8, arg. 1. The objector treats Augustine’s description of foreseeing moral danger as naming the principal act and distinguishes this from command. -/
theorem inferring_that_command_is_secondary_from_augustines_warning_requires_the_reported_act_to_be_exclusive
    {A : Type}
    (principal : A → Prop)
    (caution command : A)
    (augustineReading : principal caution)
    (unique : ∀ x y, principal x → principal y → x = y)
    (difference : caution ≠ command) :
    ¬ principal command := fun h => difference (unique caution command augustineReading h)

/-- II-II.47.8, arg. 2. The description of a prudent person as a good counselor is taken by the objector as a claim of exclusive principal status. -/
theorem aristotles_description_of_good_counsel_excludes_command_only_if_it_names_the_unique_principal_act
    {A : Type}
    (principal : A → Prop)
    (counsel command : A)
    (reading : principal counsel)
    (exclusive : ∀ x, principal x → x = counsel)
    (distinct : command ≠ counsel) :
    principal counsel ∧ ¬ principal command := ⟨reading, fun h => distinct (exclusive command h)⟩

/-- II-II.47.8, arg. 3. The objection takes the will’s power to move as assigning command exclusively to the will and so excludes the act from a rational habit. -/
theorem treating_every_command_as_elicited_by_will_excludes_it_from_the_habit_seated_in_reason_under_the_proposed_division
    {A : Type}
    (exclusivelyVolitional elicitedByReason actOfPrudence : A → Prop)
    (command : A)
    (movement : exclusivelyVolitional command)
    (exclusion : ∀ a, exclusivelyVolitional a → ¬ elicitedByReason a)
    (rationalHabit : ∀ a, actOfPrudence a → elicitedByReason a) :
    ¬ actOfPrudence command := fun h => exclusion command movement (rationalHabit command h)

/-- II-II.47.8, s. c.. The opposing authority calls prudence directive. Its interpretation assigns the exercise of command to such a habit. -/
theorem aristotles_predication_of_a_directive_character_supports_ascribing_command_to_prudence
    {H : Type}
    (directive hasCommand : H → Prop)
    (prudence : H)
    (ethics : directive prudence)
    (reading : ∀ h, directive h → hasCommand h) :
    hasCommand prudence := reading prudence ethics

/-- II-II.47.8, ad 1. The reply treats moral caution as one application of direction. A directive of avoidance suffices against the restriction of all commands to pursuit. -/
theorem the_scope_of_command_can_include_avoidance_as_well_as_pursuit
    {A : Type}
    (commanded avoids pursues : A → Prop)
    (precaution : A)
    (direction : commanded precaution ∧ avoids precaution)
    (distinctObject : ∀ a, avoids a → ¬ pursues a) :
    ¬ (∀ a, commanded a → pursues a) := fun h => distinctObject precaution direction.2 (h precaution direction.1)

/-- II-II.47.8, ad 2. The reply uses the application of the results of counsel. The earlier theorem on intellectual virtues orders counsel and judgment to the crowning practical act. -/
theorem the_ordering_of_counsel_and_judgment_to_command_allows_the_good_counselor_to_have_a_further_directive_act
    {H A : Type}
    (perfectedAct : H → A)
    (ordered : A → A → Prop)
    (subordinate : H → H → Prop)
    (counsel verdict prudence : H)
    (deliberation : ordered (perfectedAct counsel) (perfectedAct prudence))
    (assessment : ordered (perfectedAct verdict) (perfectedAct prudence))
    (priority : ∀ x y, ordered (perfectedAct x) (perfectedAct y) → subordinate x y) :
    subordinate counsel prudence ∧ subordinate verdict prudence := Aquinas.MoralIntellectualVirtues.counsel_and_judgment_are_ordered_to_command perfectedAct ordered subordinate counsel verdict prudence deliberation assessment priority

/-- II-II.47.8, ad 3. Aquinas refers back to his discussion of command. The earlier theorem proves both the rational character of its ordering and the presupposition of will in its exercise. -/
theorem command_can_be_rational_in_its_ordering_while_presupposing_the_movement_of_will
    {A : Type}
    (command orders moves rational presupposesWill : A → Prop)
    (act : A)
    (intimation : ∀ x, command x → orders x ∧ moves x)
    (reason : ∀ x, orders x → rational x)
    (exercise : ∀ x, moves x → presupposesWill x)
    (given : command act) :
    rational act ∧ presupposesWill act := Aquinas.MoralCommand.command_as_rational_motion command orders moves rational presupposesWill act intimation reason exercise given

end Aquinas.PrudenceAsVirtueAndCommandDisputed
