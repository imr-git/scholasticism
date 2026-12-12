import Scholasticism.Aquinas.ResistingTheProposalAndTheAuthorityCollectedByAugustine

namespace Aquinas.ACommonOriginAndAParticularSuggestion

/-- I-II.80.4, arg. 1. The objection construes Dionysius on the activity of demons as supplying a proximate, individual cause of every human fault. -/
theorem the_dionysian_claim_about_the_causation_of_evils_reaches_direct_individual_suggestions_only_if_its_causal_quantifier_is_read_in_that_sense
    {A : Type}
    (fault arisesFromCommonOrigin individuallySuggested : A → Prop)
    (authority : ∀ a, fault a → arisesFromCommonOrigin a)
    (transfer : ∀ a, arisesFromCommonOrigin a → individuallySuggested a) :
    ∀ a, fault a → individuallySuggested a := fun a h => transfer a (authority a h)

/-- I-II.80.4, ad 1. The reply refers the Dionysian language to the first origin. The inherited disposition permits a different account of the proximate inducement. -/
theorem a_cause_of_the_common_proneness_can_be_related_to_every_fault_through_that_origin_without_giving_each_fault_its_own_suggestion
    {A : Type}
    (occasion : A)
    (fault commonOrigin particularSuggestion : A → Prop)
    (present : fault occasion ∧ ¬ particularSuggestion occasion)
    (remote : ∀ a, fault a → commonOrigin a) :
    (commonOrigin occasion ∧ ¬ particularSuggestion occasion) ∧ ¬ (∀ a, commonOrigin a → particularSuggestion a) := by
  have r := remote _ present.1
  exact ⟨⟨r,present.2⟩,fun all => present.2 (all _ r)⟩

/-- I-II.80.4, arg. 2. John 8:34 names the servant of sin. Second Peter 2:19 says a person is a slave of what overcomes them. The objection requires the converse identification of the cause of every instance of servitude. -/
theorem joining_john_on_servitude_to_sin_and_peter_on_conquest_establishes_a_direct_conquest_only_under_a_converse_rule_for_servitude
    {P : Type}
    (wrong servant overcome suggested : P → Prop)
    (john : ∀ p, wrong p → servant p)
    (converse : ∀ p, servant p → overcome p)
    (application : ∀ p, overcome p → suggested p) :
    ∀ p, wrong p → suggested p := fun p h => application p (converse p (john p h))

/-- I-II.80.4, ad 2. The reply adds a second way to acquire the status of a servant. It allows the person who acts on their own motion to submit. -/
theorem one_can_become_a_servant_through_voluntary_submission_without_first_being_overcome_by_an_external_proposal
    {P : Type}
    (person : P)
    (selfSubmits isServant conquered : P → Prop)
    (choice : selfSubmits person ∧ ¬ conquered person)
    (status : ∀ p, selfSubmits p → isServant p) :
    (isServant person ∧ ¬ conquered person) ∧ ¬ (∀ p, isServant p → conquered p) := by
  have s := status _ choice.1
  exact ⟨⟨s,choice.2⟩,fun all => choice.2 (all _ s)⟩

/-- I-II.80.4, arg. 3. The objection uses a proposed generalization of the angelic case to deny the possibility of a remediable human fault without a particular suggestion. -/
theorem gregorys_comparison_of_the_unaided_angelic_fall_with_human_fall_requires_an_extra_rule_to_make_every_unprompted_human_fault_irremediable
    {A : Type}
    (human : A)
    (prompted remediable : A → Prop)
    (hope : remediable human)
    (generalization : ∀ a, ¬ prompted a → ¬ remediable a) :
    prompted human := by
  by_contra n
  exact generalization _ n hope

/-- I-II.80.4, ad 3. The reply expressly gives two negatives in the angelic case. Its account of an individual later human act can satisfy one negative while failing the other. -/
theorem absence_of_a_new_suggestion_and_absence_of_a_disposition_left_by_an_earlier_suggestion_are_two_distinct_conditions
    {A : Type}
    (angel later : A)
    (prompted inheritedProneness : A → Prop)
    (angelic : ¬ prompted angel ∧ ¬ inheritedProneness angel)
    (human : ¬ prompted later ∧ inheritedProneness later) :
    (¬ prompted angel ∧ ¬ prompted later ∧ angel ≠ later) ∧ ¬ (∀ a, ¬ prompted a → ¬ inheritedProneness a) := ⟨⟨angelic.1,human.1,fun h => angelic.2 (h ▸ human.2)⟩,fun all => all _ human.1 human.2⟩

/-- I-II.80.4, s. c.. The passage on ecclesiastical doctrines distinguishes bad thoughts arising personally from those excited by a diabolic instigation. Its positive counterpart concerns the source of good thoughts. -/
theorem gennadiuss_case_of_a_wrong_thought_arising_from_ones_own_choice_excludes_universal_individual_demonic_instigation
    {A : Type}
    (thought : A)
    (bad personal suggested good divineAid : A → Prop)
    (gennadius : bad thought ∧ personal thought ∧ ¬ suggested thought)
    (positive : ∀ a, good a → divineAid a) :
    (∃ a, bad a ∧ personal a ∧ ¬ suggested a) ∧ (¬ (∀ a, bad a → suggested a) ∧ (∀ a, good a → divineAid a)) := ⟨⟨thought,gennadius⟩,fun all => gennadius.2.2 (all _ gennadius.1),positive⟩

/-- I-II.80.4, co.. Origen begins with hunger and thirst that would remain without the adversary. Aquinas distinguishes the universal historical occasion in the fall from a direct instance of urging. -/
theorem an_appetite_for_food_that_can_be_governed_or_exceed_its_measure_explains_how_a_particular_fault_can_arise_without_a_new_suggestion
    {A : Type}
    (measured excess : A)
    (hunger followsRule disordered prompted : A → Prop)
    (appetite : hunger measured ∧ hunger excess)
    (choices : followsRule measured ∧ ¬ followsRule excess)
    (measure : ∀ a, disordered a ↔ ¬ followsRule a)
    (unprompted : ¬ prompted excess) :
    (hunger measured ∧ ¬ disordered measured) ∧ (hunger excess ∧ disordered excess ∧ ¬ prompted excess) ∧ ¬ (∀ a, disordered a → prompted a) := by
  have r := Aquinas.InternalPowersExternalInducementsAndConsent.a_natural_appetite_for_food_can_be_common_to_a_measured_act_and_a_choice_that_fails_to_observe_its_due_rule measured excess hunger followsRule disordered appetite choices measure
  exact ⟨r.1,⟨r.2.1.1,r.2.1.2,unprompted⟩,fun all => unprompted (all _ r.2.1.2)⟩

end Aquinas.ACommonOriginAndAParticularSuggestion
