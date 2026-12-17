import Scholasticism.Aquinas.OpposedOriginsAndTheCommonActOfSpiration

namespace Aquinas.Prima

/-- ST I. 30.3, arg. 1 Is number a repetition of divine unity. -/
theorem repeating_the_unit_would_repeat_an_essential_predication_if_the_same_unit_were_used_in_both_senses
    (Kind : Type)
    (unitAt : Nat → Kind)
    (essence unity : Kind)
    (identification : unity = essence)
    (repeats : ∀ i, unitAt i = unity)
    : (∀ i, unitAt i = essence) ∧ (∀ i j, unitAt i = unitAt j) := ⟨fun i => (repeats i).trans identification,fun i j => (repeats i).trans (repeats j).symm⟩

/-- ST I. 30.3, arg. 2 What carries over from creatures. -/
theorem the_argument_from_eminence_needs_positive_quantitative_content_to_be_a_transferable_perfection
    (Kind : Type)
    (quantitativeContent : Kind)
    (creaturely transferable positivelyInGod : Kind → Prop)
    (instanceContent : creaturely quantitativeContent)
    (bridge : ∀ x, creaturely x → transferable x)
    (eminence : ∀ x, transferable x → positivelyInGod x)
    : transferable quantitativeContent ∧ positivelyInGod quantitativeContent := ⟨bridge _ instanceContent,eminence _ (bridge _ instanceContent)⟩

/-- ST I. 30.3, arg. 3 The circularity objection. -/
theorem making_each_of_one_and_many_prior_to_the_other_conflicts_with_any_strict_order_of_explanation
    (Kind : Type)
    (one many : Kind)
    (prior : Kind → Kind → Prop)
    (asymmetry : ∀ p q, prior p q → ¬ prior q p)
    : ¬ (prior one many ∧ prior many one) := fun h => asymmetry _ _ h.1 h.2

/-- ST I. 30.3, s. c. Hilary on the Genesis plural. -/
theorem hilarys_reading_of_the_creative_plural_excludes_solitude_and_an_alien_kind_of_collaborator
    (Person Kind : Type)
    (speaker partner : Person)
    (nature : Person → Kind)
    (invites image : Person → Person → Prop)
    (summons : invites speaker partner)
    (company : ∀ p q, invites p q → p ≠ q)
    (possessive : image speaker partner)
    (commonImage : ∀ p q, image p q → nature p = nature q)
    : (∃ p, invites speaker p ∧ speaker ≠ p ∧ nature speaker = nature p) ∧ ¬ (∀ p q, invites p q → p = q) := by
  have h := Lombard.the_plural_utterance_and_the_shared_image_exclude_both_a_solitary_speaker_and_an_alien_partner speaker partner nature invites image summons company possessive commonImage
  exact ⟨⟨partner,summons,h.1⟩,h.2.1⟩

/-- ST I. 30.3, s. c. Ambrose on one divine power. -/
theorem ambroses_unity_of_power_and_lombards_exclusion_of_multiple_gods_require_no_quantitative_measure
    (Kind : Type)
    (god : Kind)
    (divine quantitative : Kind → Prop)
    (bearer : divine god)
    (singular : ∀ p, divine p → p = god)
    (simplicity : ¬ quantitative god)
    : ¬ (∃ x y, divine x ∧ divine y ∧ x ≠ y) ∧ (∃ x, divine x ∧ ¬ quantitative x) := Lombard.singular_predication_of_deity_excludes_another_god_without_a_measure_of_size god divine quantitative bearer singular simplicity

/-- ST I. 30.3, co. Two principles of division. -/
theorem the_indivision_of_an_immaterial_subject_does_not_make_it_a_unit_of_discrete_quantity
    (Kind : Type)
    (immaterial : Kind)
    (one numerical quantitative : Kind → Prop)
    (being : one immaterial)
    (simplicity : ¬ quantitative immaterial)
    (category : ∀ p, numerical p → quantitative p)
    : ¬ numerical immaterial ∧ ¬ (∀ p, one p ↔ numerical p) := ⟨fun n => simplicity (category _ n),a_beginning_of_number_and_a_transcendental_condition_need_not_have_the_same_extension Kind immaterial one numerical quantitative ⟨being,simplicity⟩ category⟩

/-- ST I. 30.3, co. Exactly what Aquinas accepts from the Master. -/
theorem lombards_exclusion_of_an_additional_god_is_equivalent_to_uniqueness_once_the_bearer_is_given
    (Kind : Type)
    (god : Kind)
    (divine quantitative : Kind → Prop)
    (bearer : divine god)
    (simplicity : ¬ quantitative god)
    (exclusion : ¬ (∃ p q, divine p ∧ divine q ∧ p ≠ q))
    : (∀ p, divine p ↔ p = god) ∧ (∃ p, divine p ∧ ¬ quantitative p) := by
  have h := Lombard.one_god_preserves_the_bearer_and_excludes_a_second_without_adding_a_quantity god divine quantitative bearer simplicity
  exact ⟨fun p => ⟨h.1.mpr exclusion p,fun e => e ▸ bearer⟩,h.2⟩

/-- ST I. 30.3, co. What Aquinas says the numeral signifies. -/
theorem a_plural_transcendental_predication_signifies_distinct_real_bearers_with_indivision_in_each
    (Kind : Type)
    (father son : Kind)
    (personal divided : Kind → Prop)
    (first : personal father)
    (second : personal son)
    (distinction : father ≠ son)
    (simplicity : ∀ p, personal p → ¬ divided p)
    : (∃ p q, p ≠ q ∧ ¬ divided p ∧ ¬ divided q) ∧ (∃ p q, personal p ∧ personal q ∧ p ≠ q) := ⟨numerical_plurality_of_undivided_subjects Kind father son personal divided first second distinction simplicity,⟨father,son,first,second,distinction⟩⟩

/-- ST I. 30.3, ad 1 A term wider than either category. -/
theorem the_same_transcendental_condition_can_qualify_an_essence_or_a_personal_relation
    (Kind : Type)
    (essence relation : Kind)
    (being undivided : Kind → Prop)
    (existence : being essence ∧ being relation)
    (simplicity : ∀ p, being p → undivided p)
    : ((being essence ∧ undivided essence) ↔ being essence) ∧ ((being relation ∧ undivided relation) ↔ being relation) ∧ (undivided essence ∧ undivided relation) := by
  have h := adding_the_condition_of_indivision_can_change_a_description_without_adding_another_thing Kind being undivided simplicity
  exact ⟨h _,h _,simplicity _ existence.1,simplicity _ existence.2⟩

/-- ST I. 30.3, ad 2 The qualification on transfer from creatures. -/
theorem the_presence_of_a_quantitative_accident_in_one_created_plurality_does_not_make_it_necessary_for_every_plurality
    (Kind : Type)
    (aggregate persons : Kind)
    (many quantitative undividedMembers : Kind → Prop)
    (created : many aggregate ∧ quantitative aggregate)
    (divine : many persons ∧ undividedMembers persons ∧ ¬ quantitative persons)
    : (∃ x, many x ∧ quantitative x) ∧ (∃ x, many x ∧ undividedMembers x ∧ ¬ quantitative x) ∧ ¬ (∀ x, many x → quantitative x) := ⟨⟨aggregate,created⟩,⟨persons,divine⟩,fun r => divine.2.2 (r _ divine.1)⟩

/-- ST I. 30.3, ad 3 The order of the concepts. -/
theorem division_before_unity_and_the_indivision_of_each_before_multitude_break_the_proposed_circle
    (being division unity multitude : Nat)
    (first : being < division)
    (second : division < unity)
    (third : unity < multitude)
    : division < multitude ∧ ¬ (multitude < division) ∧ ¬ (unity < division) := by
  have h := division_can_precede_unity_while_the_apprehension_of_a_multitude_follows_unity being division unity multitude first second third
  exact ⟨h.2.1,Nat.not_lt.mpr (Nat.le_of_lt h.2.1),Nat.not_lt.mpr (Nat.le_of_lt second)⟩

/-- ST I. 30.3, ad 3 Why the authorities do not prove a purely negative sense. -/
theorem excluding_blackness_does_not_exhaust_the_meaning_of_white
    (Kind : Type)
    (red : Kind)
    (white black : Kind → Prop)
    (incompatible : ∀ x, white x → ¬ black x)
    (thirdColor : ¬ white red ∧ ¬ black red)
    : (∀ x, white x → ¬ black x) ∧ ¬ (∀ x, white x ↔ ¬ black x) := ⟨incompatible,fun r => thirdColor.1 ((r _).mpr thirdColor.2)⟩

end Aquinas.Prima
