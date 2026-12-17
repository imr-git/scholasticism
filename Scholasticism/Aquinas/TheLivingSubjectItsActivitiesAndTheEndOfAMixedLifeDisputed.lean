import Scholasticism.Aquinas.OrderingALife
import Scholasticism.Aquinas.ElishasBonesThePublicansPrayerAndWhatASignConfirmsDisputed

namespace Aquinas.TheLivingSubjectItsActivitiesAndTheEndOfAMixedLifeDisputed

inductive PrincipalEnd where | knowingTruth | directingWork deriving DecidableEq
def alternatingEnd : Bool → PrincipalEnd
 | false => .knowingTruth
 | true => .directingWork

/-- II-II.179.1, arg. 1. The objector locates the principle of life in the essence of the soul and the principle of contemplation or action in its powers. Aquinas relates those levels by taking the substantial form as the ground of characteristic operation. A power can supply the concrete means by which an activity expresses the form of the living subject. -/
theorem an_operation_can_reveal_a_living_subject_through_a_power_that_derives_from_the_subjects_form
    {S F P A : Type}
    (givesBeing : F → S → Prop)
    (groundsPower : F → P → Prop)
    (exercises : S → P → A → Prop)
    (characteristic : S → A → Prop)
    (soul : F)
    (living : S)
    (power : P)
    (actOfLife : A)
    (form : givesBeing soul living)
    (powerFromForm : groundsPower soul power)
    (activity : exercises living power actOfLife)
    (expression : ∀ f s p a, givesBeing f s → groundsPower f p → exercises s p a → characteristic s a) :
    ∃ p, groundsPower soul p ∧ exercises living p actOfLife ∧ characteristic living actOfLife := ⟨power,powerFromForm,activity,expression _ _ _ _ form powerFromForm activity⟩

/-- II-II.179.1, arg. 2. Aristotle treats vegetative life as prior to understanding. Aquinas restricts the proposed division to human living in its characteristic rational exercise. A living plant lacking reason shows exactly why the same division would fail if its scope were enlarged to everything alive. -/
theorem a_classification_of_rational_lives_does_not_divide_every_instance_of_living
    {S : Type}
    (alive rational active contemplative : S → Prop)
    (plant : S)
    (vegetative : alive plant ∧ ¬ rational plant)
    (practical : ∀ s, active s → rational s)
    (theoretical : ∀ s, contemplative s → rational s) :
    alive plant ∧ ¬ (∀ s, alive s → active s ∨ contemplative s) := ⟨vegetative.1,fun all => (all _ vegetative.1).elim (fun h => vegetative.2 (practical _ h)) (fun h => vegetative.2 (theoretical _ h))⟩

/-- II-II.179.1, arg. 3. Wisdom 8 describes resting with wisdom. Dionysius associates life with motion. Aquinas distinguishes external movement from motion in the sense of an achieved operation, including perceiving or understanding. A contemplative can accordingly be at rest with respect to the former as the latter continues. -/
theorem rest_from_external_movement_can_coexist_with_an_act_of_intellect
    {E : Type}
    (thinking outwardChange vitalAct : E → Prop)
    (contemplation : E)
    (wisdom : thinking contemplation ∧ ¬ outwardChange contemplation)
    (operation : ∀ e, thinking e → vitalAct e) :
    ∃ e, vitalAct e ∧ ¬ outwardChange e := ⟨contemplation,operation _ wisdom.1,wisdom.2⟩

/-- II-II.179.1, s. c.. Gregory distinguishes active and contemplative life in his preaching on Ezekiel. Aquinas determines the name by the activity to which a person most inclines and attends. This lets one person undertake an additional activity without a second principal classification being forced on that ground. -/
theorem gregorys_two_names_of_life_leave_room_for_the_activities_an_individual_also_pursues
    {P A : Type}
    (chiefly alsoDoes named : P → A → Prop)
    (person : P)
    (contemplation work : A)
    (interest : chiefly person contemplation)
    (other : alsoDoes person work)
    (ruleOfNaming : ∀ p a, chiefly p a → named p a) :
    named person contemplation ∧ alsoDoes person work := Aquinas.OrderingALife.a_dominant_end_can_name_a_life_amid_other_activities chiefly alsoDoes named person contemplation work interest other ruleOfNaming

/-- II-II.179.1, ad 1. Aquinas grants the substantial principle and connects the living thing’s mode of being with its operation through its proper power. The distinction between an ontological source and an operative power does not prohibit naming a life from the work manifested. -/
theorem the_form_which_gives_a_thing_life_can_also_ground_its_characteristic_work
    {S F P A : Type}
    (givesBeing : F → S → Prop)
    (groundsPower : F → P → Prop)
    (exercises : S → P → A → Prop)
    (characteristic : S → A → Prop)
    (soul : F)
    (living : S)
    (power : P)
    (actOfLife : A)
    (form : givesBeing soul living)
    (powerFromForm : groundsPower soul power)
    (activity : exercises living power actOfLife)
    (expression : ∀ f s p a, givesBeing f s → groundsPower f p → exercises s p a → characteristic s a) :
    ∃ p, groundsPower soul p ∧ exercises living p actOfLife ∧ characteristic living actOfLife := an_operation_can_reveal_a_living_subject_through_a_power_that_derives_from_the_subjects_form givesBeing groundsPower exercises characteristic soul living power actOfLife form powerFromForm activity expression

/-- II-II.179.1, ad 2. The reply constrains the domain to human life considered in what specifies it. The counterexample from plants bears on a classification of life without qualification and therefore clarifies the need for that domain restriction. -/
theorem vegetative_life_is_outside_the_restricted_division_by_the_human_intellects_ends
    {S : Type}
    (alive rational active contemplative : S → Prop)
    (plant : S)
    (vegetative : alive plant ∧ ¬ rational plant)
    (practical : ∀ s, active s → rational s)
    (theoretical : ∀ s, contemplative s → rational s) :
    alive plant ∧ ¬ (∀ s, alive s → active s ∨ contemplative s) := a_classification_of_rational_lives_does_not_divide_every_instance_of_living alive rational active contemplative plant vegetative practical theoretical

/-- II-II.179.1, ad 3. The reply appeals to Aristotle’s account of seeing and understanding as activities already achieved and to the motions of contemplating in Dionysius. This reading permits the rest praised in Wisdom to stand alongside a genuine intellectual act. -/
theorem intellectual_operation_gives_a_sense_to_motion_while_the_body_is_at_rest
    {E : Type}
    (thinking outwardChange vitalAct : E → Prop)
    (contemplation : E)
    (wisdom : thinking contemplation ∧ ¬ outwardChange contemplation)
    (operation : ∀ e, thinking e → vitalAct e) :
    ∃ e, vitalAct e ∧ ¬ outwardChange e := rest_from_external_movement_can_coexist_with_an_act_of_intellect thinking outwardChange vitalAct contemplation wisdom operation

/-- II-II.179.2, arg. 1. Aristotle lists the life of pleasure beside the political and contemplative lives. Aquinas excludes the pursuit of bodily pleasure as ultimate from his narrower division of properly rational ends, on the ground that it is shared with nonrational animals. The predicate about an ultimate end is essential here. -/
theorem the_life_aimed_solely_at_bodily_pleasure_can_fall_outside_the_division_of_characteristically_rational_ends
    {L : Type}
    (pursuesPleasure properRationalEnd countsActive countsContemplative : L → Prop)
    (pleasureLife : L)
    (appetite : pursuesPleasure pleasureLife ∧ ¬ properRationalEnd pleasureLife)
    (activity : ∀ x, countsActive x → properRationalEnd x)
    (study : ∀ x, countsContemplative x → properRationalEnd x) :
    pursuesPleasure pleasureLife ∧ ¬ countsActive pleasureLife ∧ ¬ countsContemplative pleasureLife := ⟨appetite.1,fun h => appetite.2 (activity _ h),fun h => appetite.2 (study _ h)⟩

/-- II-II.179.2, arg. 2. Augustine counts a life composed of action and contemplation as a third pattern. In the finite illustration the same life includes two occasions serving the two different ends. Each activity still has one of the two ends. Distinguishing the whole pattern from its component acts explains how both enumerations can stand. -/
theorem a_mixed_week_can_contain_both_kinds_of_operation_without_a_third_kind_of_rational_end
:
    (∃ t, alternatingEnd t = .knowingTruth) ∧ (∃ t, alternatingEnd t = .directingWork) ∧
    (∀ t, alternatingEnd t = .knowingTruth ∨ alternatingEnd t = .directingWork) := by
  refine ⟨⟨false,rfl⟩,⟨true,rfl⟩,?_⟩
  intro t
  cases t <;> decide

/-- II-II.179.2, arg. 3. The number of occupations is greater than two. Aquinas groups activities by the end which a person pursues in them. Two distinct kinds of work can serve the needs of present life, while an inquiry can be undertaken to know the truth. Counting professions therefore does not count principal ends. -/
theorem different_professions_can_serve_one_practical_end_while_another_work_is_ordered_to_knowing
    {A E : Type}
    (aim : A → E)
    (one another study : A)
    (distinct : one ≠ another)
    (publicEnd : aim one = aim another)
    (truthEnd : aim study ≠ aim one) :
    (∃ a b, a ≠ b ∧ aim a = aim b) ∧ aim study ≠ aim another := ⟨⟨one,another,distinct,publicEnd⟩,fun eq => truthEnd (eq.trans publicEnd.symm)⟩

/-- II-II.179.2, s. c.. Gregory reads Leah and Rachel and Martha and Mary as figures of two lives. Merely presenting two pairs does not show that every life falls within the division. Aquinas supplies the additional account of the intellect’s end in truth or outward action. With that premise the division follows for every life named from its end. -/
theorem the_pairs_leah_and_rachel_and_martha_and_mary_can_illustrate_two_ends_but_exhaustiveness_requires_a_further_premise
    {P E : Type}
    (endOf : P → E)
    (truth work : E → Prop)
    (contemplative active : P → Prop)
    (exhaustive : ∀ e, truth e ∨ work e)
    (first : ∀ p, truth (endOf p) → contemplative p)
    (second : ∀ p, work (endOf p) → active p) :
    ∀ p, contemplative p ∨ active p := Aquinas.OrderingALife.classifying_the_end_of_intellect_suffices_to_classify_its_principal_life endOf truth work contemplative active exhaustive first second

/-- II-II.179.2, ad 1. The reply concerns a way of life that places its end in bodily pleasure. Its exception requires that final orientation. It is compatible with pleasure attending the rational acts considered under the other two lives. -/
theorem excluding_pleasure_as_the_ultimate_end_does_not_exclude_the_pleasure_accompanying_human_acts
    {L : Type}
    (pursuesPleasure properRationalEnd countsActive countsContemplative : L → Prop)
    (pleasureLife : L)
    (appetite : pursuesPleasure pleasureLife ∧ ¬ properRationalEnd pleasureLife)
    (activity : ∀ x, countsActive x → properRationalEnd x)
    (study : ∀ x, countsContemplative x → properRationalEnd x) :
    pursuesPleasure pleasureLife ∧ ¬ countsActive pleasureLife ∧ ¬ countsContemplative pleasureLife := the_life_aimed_solely_at_bodily_pleasure_can_fall_outside_the_division_of_characteristically_rational_ends pursuesPleasure properRationalEnd countsActive countsContemplative pleasureLife appetite activity study

/-- II-II.179.2, ad 2. Aquinas compares a composite life to a mixture and holds that one or other component can predominate. An alternating pattern checks his first claim about containment. Identifying a predominant pursuit would require additional information about the person’s intention. -/
theorem both_constituents_of_augustines_composite_can_be_present_without_an_additional_end_for_either_act
:
    (∀ t, alternatingEnd t = .knowingTruth ∨ alternatingEnd t = .directingWork) :=
  a_mixed_week_can_contain_both_kinds_of_operation_without_a_third_kind_of_rational_end.2.2

/-- II-II.179.2, ad 3. The reply distinguishes service to present needs according to reason from indulging desire and from seeking truth itself. The formal consequence isolates why several professions can belong to the same practical class while inquiry ordered to truth differs in end. -/
theorem rational_care_for_present_needs_can_give_distinct_exterior_tasks_a_single_principal_end
    {A E : Type}
    (aim : A → E)
    (one another study : A)
    (distinct : one ≠ another)
    (publicEnd : aim one = aim another)
    (truthEnd : aim study ≠ aim one) :
    (∃ a b, a ≠ b ∧ aim a = aim b) ∧ aim study ≠ aim another := different_professions_can_serve_one_practical_end_while_another_work_is_ordered_to_knowing aim one another study distinct publicEnd truthEnd

end Aquinas.TheLivingSubjectItsActivitiesAndTheEndOfAMixedLifeDisputed
