import Scholasticism.Aquinas.TheLastPracticalJudgmentAndItsAuthority

namespace Aquinas.DelightInTheThoughtAndDelightInTheActThoughtOf

/-- I-II.74.8, arg. 1. The objector assigns consent to delight to lower reason and takes failure to consult the rule in its directive capacity to imply an inability to depart from it. -/
theorem an_inability_to_depart_from_the_eternal_rule_would_exclude_mortal_fault_only_if_lower_reason_had_no_relation_of_subjection_to_that_rule
    {P : Type}
    (lower : P)
    (consults departs capableMortal : P → Prop)
    (lowerOffice : ¬ consults lower)
    (presumption : ∀ p, departs p → consults p)
    (definitionOfMortal : ∀ p, capableMortal p → departs p) :
    ¬ capableMortal lower := fun h => lowerOffice (presumption _ (definitionOfMortal _ h))

/-- I-II.74.8, ad 1. Lower reason is itself subject to the higher measure even though the explicit regulation of other powers by eternal reasons belongs to a higher office. -/
theorem being_measured_by_an_eternal_rule_is_a_relation_distinct_from_using_that_rule_to_judge_another_power
    {P : Type}
    (lower : P)
    (measured regulates departs : P → Prop)
    (subject : measured lower ∧ ¬ regulates lower)
    (departure : departs lower) :
    (measured lower ∧ departs lower) ∧ ¬ (∀ p, departs p → regulates p) := ⟨⟨subject.1,departure⟩,fun all => subject.2 (all _ departure)⟩

/-- I-II.74.8, arg. 2. The objector calculates the weight of consent from the weight of what is enjoyed before consent. The answer asks whether consent changes the completeness of the choice. -/
theorem the_claim_that_a_delight_before_consent_is_venial_would_bound_the_deliberate_consents_gravity_only_if_consent_could_add_no_perfection_to_the_act
    {A : Type}
    (movement assent : A)
    (mortal : A → Prop)
    (beginning : ¬ mortal movement)
    (bounds : mortal assent → mortal movement) :
    ¬ mortal assent := fun h => beginning (bounds h)

/-- I-II.74.8, ad 2. The reply distinguishes a reflection that is venial by its object from a movement directed to grave matter which is venial before consent on account of its incompleteness. -/
theorem deliberation_can_remove_the_incompleteness_that_made_a_gravely_disordered_movement_merely_venial_before_assent
    {A G : Type}
    (first consent : A)
    (objectOf : A → G)
    (permittedToMature mortal : A → Prop)
    (same : objectOf first = objectOf consent)
    (incomplete : ¬ mortal first)
    (mature : permittedToMature consent)
    (specified : ∀ a, permittedToMature a → mortal a) :
    (objectOf first = objectOf consent ∧ mortal consent) ∧ ¬ (∀ x y, objectOf x = objectOf y → mortal y → mortal x) := by
  have m := specified _ mature
  exact ⟨⟨same,m⟩,fun all => incomplete (all _ _ same m)⟩

/-- I-II.74.8, arg. 3. The objection takes the operation of thought to be the object of the pleasure. This is precisely the case granted in the third reply; it leaves another possible object unexamined. -/
theorem pleasure_in_reflecting_can_take_its_moral_character_from_the_reflection_and_can_remain_innocent_where_the_deed_considered_would_be_wrong
    {A : Type}
    (study wrongDeed : A)
    (reflection permissible mortal : A → Prop)
    (educational : reflection study ∧ permissible study)
    (incompatible : ∀ a, permissible a → ¬ mortal a)
    (wrong : mortal wrongDeed) :
    (reflection study ∧ ¬ mortal study) ∧ study ≠ wrongDeed := by
  have n := incompatible _ educational.2
  exact ⟨⟨educational.1,n⟩,fun eq => n (eq ▸ wrong)⟩

/-- I-II.74.8, ad 3. This direct answer specifies the scope of the third objection. Two pleasant responses occurring while thinking can take different objects. -/
theorem the_argument_about_the_goodness_of_a_thought_reaches_the_pleasure_whose_object_is_thinking_rather_than_every_pleasure_occasioned_by_a_thought
    {A O : Type}
    (reflectionApproval deedApproval : A)
    (thinking deed : O)
    (objectOf : A → O)
    (occursWhileThinking : A → Prop)
    (both : occursWhileThinking reflectionApproval ∧ occursWhileThinking deedApproval)
    (objects : objectOf reflectionApproval = thinking ∧ objectOf deedApproval = deed)
    (distinction : thinking ≠ deed) :
    (objectOf reflectionApproval ≠ objectOf deedApproval) ∧ ¬ (∀ a, occursWhileThinking a → objectOf a = thinking) := ⟨fun e => distinction (objects.1.symm.trans (e.trans objects.2)),fun all => distinction ((all _ both.2).symm.trans objects.2)⟩

/-- I-II.74.8, arg. 4. The objection observes pleasure in permitted marriage as well as in the wrongful act. It distinguishes the generic pleasure from its moral ordering. -/
theorem bodily_pleasure_shared_by_a_marital_and_an_adulterous_act_is_insufficient_by_itself_to_specify_the_wrong
    {A : Type}
    (marriage adultery : A)
    (pleasurable disordered : A → Prop)
    (common : pleasurable marriage ∧ pleasurable adultery)
    (contrast : ¬ disordered marriage ∧ disordered adultery) :
    (pleasurable marriage ∧ pleasurable adultery) ∧ ¬ (∀ a, pleasurable a → disordered a) := ⟨common,fun all => contrast.1 (all _ common.1)⟩

/-- I-II.74.8, ad 4. Aquinas considers someone who accepts the deed itself as gratifying and refrains from planning execution under a prohibition. The absence of a plan need not remove the disorder of this choice. -/
theorem declining_to_execute_a_deed_because_it_is_forbidden_does_not_erase_the_agents_present_approval_of_the_deed_as_imagined
    {A : Type}
    (assent : A)
    (approvesWrong plans disordered : A → Prop)
    (attraction : approvesWrong assent)
    (prohibition : ¬ plans assent)
    (choice : ∀ a, approvesWrong a → disordered a) :
    (disordered assent ∧ ¬ plans assent) ∧ ¬ (∀ a, disordered a → plans a) := by
  have d := choice _ attraction
  exact ⟨⟨d,prohibition⟩,fun all => prohibition (all _ d)⟩

/-- I-II.74.8, arg. 5. The objection compares thinking of two wrongs and takes for granted that even the more serious case is free of mortal consent. The conclusion needs a transfer rule for the objects of pleasure. -/
theorem an_a_fortiori_comparison_from_a_more_serious_external_wrong_presupposes_that_the_same_kind_of_pleasure_is_compared_in_both_cases
    {A : Type}
    (thoughtsOfLesser thoughtsOfGreater : A)
    (mortalAssent : A → Prop)
    (accepted : ¬ mortalAssent thoughtsOfGreater)
    (comparison : mortalAssent thoughtsOfLesser → mortalAssent thoughtsOfGreater) :
    ¬ mortalAssent thoughtsOfLesser := fun h => accepted (comparison h)

/-- I-II.74.8, ad 5. The reply applies the distinction of objects to a grave wrong against life. It separates moral inquiry into what happened from deliberately embracing the wrongdoing. -/
theorem approval_of_an_unjust_losing_of_life_and_approval_of_reflecting_about_it_can_differ_while_the_deed_considered_is_the_same
    {A O : Type}
    (inquiry approval : A)
    (topic : A → O)
    (endorsesDeed mortal : A → Prop)
    (sameTopic : topic inquiry = topic approval)
    (difference : ¬ mortal inquiry ∧ endorsesDeed approval)
    (assent : ∀ a, endorsesDeed a → mortal a) :
    (topic inquiry = topic approval ∧ mortal approval) ∧ ¬ (∀ x y, topic x = topic y → mortal y → mortal x) := by
  have m := assent _ difference.2
  exact ⟨⟨sameTopic,m⟩,fun all => difference.1 (all _ _ sameTopic m)⟩

/-- I-II.74.8, arg. 6. The objection uses Augustine’s instruction to seek pardon for inner thoughts, combining it with the use of the Lord’s Prayer for daily faults. Exclusivity of the remedy would be required. -/
theorem daily_use_of_the_lords_prayer_for_venial_faults_does_not_identify_every_fault_for_which_the_prayer_is_prescribed_as_venial
    {A : Type}
    (assent : A)
    (pray venial : A → Prop)
    (petition : pray assent)
    (presumedExclusive : ∀ a, pray a → venial a) :
    venial assent := presumedExclusive _ petition

/-- I-II.74.8, ad 6. The scope of the Lord’s Prayer exceeds the daily venial instances in the objection. A shared remedy does not fix the species or gravity of all to which it is applied. -/
theorem the_same_petition_for_forgiveness_can_be_said_for_venial_and_for_mortal_fault
    {A : Type}
    (daily grave : A)
    (pray venial mortal : A → Prop)
    (prayers : pray daily ∧ pray grave)
    (different : venial daily ∧ mortal grave)
    (excludes : ∀ a, mortal a → ¬ venial a) :
    (pray daily ∧ pray grave) ∧ ¬ (∀ a, pray a → venial a) := ⟨prayers,fun all => excludes _ different.2 (all _ prayers.2)⟩

/-- I-II.74.8, s. c.. Augustine’s conditional about condemnation without the Mediator’s grace reaches a thought willed for the sake of its enjoyment without a plan for outward action. Lombard II.24 c.12 draws this distinction. -/
theorem augustines_condition_unless_forgiven_and_the_distinction_of_assent_from_execution_support_the_possibility_of_grave_interior_consent
    {A : Type}
    (indulgence : A)
    (willsSavor plans liableWithoutRemission grave : A → Prop)
    (retention : willsSavor indulgence)
    (noPlan : ¬ plans indulgence)
    (testimony : ∀ a, willsSavor a → liableWithoutRemission a)
    (gravity : ∀ a, liableWithoutRemission a → grave a) :
    (grave indulgence ∧ ¬ plans indulgence) ∧ ¬ (∀ a, grave a → plans a) := by
  have r := Lombard.prolonged_delight_can_be_grave_without_a_plan_for_external_execution indulgence willsSavor plans grave retention noPlan (fun a h => gravity _ (testimony _ h))
  exact ⟨⟨r.1,noPlan⟩,r.2⟩

/-- I-II.74.8, co.. Aquinas gives two objects of pleasure after an act of thinking. Teaching or disputation can make thinking useful. Deliberate conformity to the grave object itself is a different case. -/
theorem the_teacher_can_approve_understanding_a_wrong_deed_while_another_agent_approves_the_wrong_deed_itself_under_the_same_topic
    {A O : Type}
    (teacher indulging : A)
    (topic : A → O)
    (usefulReflection consentsToDeed conforms mortal : A → Prop)
    (same : topic teacher = topic indulging)
    (vocation : usefulReflection teacher)
    (innocent : ∀ a, usefulReflection a → ¬ mortal a)
    (assent : consentsToDeed indulging)
    (acts : ∀ a, consentsToDeed a → conforms a)
    (grave : ∀ a, conforms a → mortal a) :
    (¬ mortal teacher ∧ mortal indulging) ∧ ¬ (∀ x y, topic x = topic y → mortal y → mortal x) := by
  have m := Aquinas.MoralSinSubject.consent_to_delight_can_conform_the_will_to_its_object consentsToDeed conforms mortal indulging assent acts grave
  have n := innocent _ vocation
  exact ⟨⟨n,m⟩,fun all => n (all _ _ same m)⟩

end Aquinas.DelightInTheThoughtAndDelightInTheActThoughtOf
