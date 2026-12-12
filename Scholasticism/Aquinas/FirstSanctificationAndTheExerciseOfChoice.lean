import Scholasticism.Aquinas.MoralCounsel
import Scholasticism.Aquinas.TheSubjectOfConceptionAndTheModeOfItsCausation

namespace Aquinas.FirstSanctificationAndTheExerciseOfChoice

/-- III.34.1, arg. 1. The objection reads Paul’s ordering of the animal and the spiritual in 1 Corinthians 15 as a rule for every human life. Its application produces a time at which this human life exists without spiritual perfection. -/
theorem a_universal_delay_of_spiritual_life_would_leave_an_earlier_living_stage_without_sanctifying_grace
    {T : Type}
    (living spiritual : T → Prop)
    (initial : T)
    (life : living initial)
    (delay : ∀ t, living t → ∃ earlier, living earlier ∧ ¬ spiritual earlier) :
    ∃ t, living t ∧ ¬ spiritual t := delay _ life

/-- III.34.1, ad 1. Aquinas restricts the Pauline order to those who attain spiritual perfection by progress. An earlier human stage short of perfection is incompatible with the fullness belonging to every actual instant of the assumed life. -/
theorem perfect_spirituality_from_the_beginning_excludes_membership_in_the_class_that_progresses_from_an_earlier_unperfected_stage
    {T : Type}
    (human full : T → Prop)
    (gainsByProgress : Prop)
    (descent : ∀ t, human t → full t)
    (progress : gainsByProgress → ∃ t, human t ∧ ¬ full t) :
    ¬ gainsByProgress := by
  intro gains
  obtain ⟨t,h,absent⟩ := progress gains
  exact absent (descent _ h)

/-- III.34.1, arg. 2. The Corinthians’ former sins and subsequent washing are generalized into a requirement of prior personal sin. That generalization together with Christ’s sinlessness yields the proposed denial of sanctification. -/
theorem identifying_all_sanctification_with_cleansing_from_personal_sin_would_exclude_the_sinless
    {P : Type}
    (christ : P)
    (sanctified previouslySinned : P → Prop)
    (washing : ∀ p, sanctified p → previouslySinned p)
    (innocence : ¬ previouslySinned christ) :
    ¬ sanctified christ := fun holy => innocence (washing _ holy)

/-- III.34.1, ad 2. The human predicate is absent before the humanity exists. Aquinas distinguishes that negative opposition from a preceding privation in an existing human subject. At the first human instant both humanity and holiness may begin. -/
theorem a_subject_can_begin_to_be_human_and_holy_without_an_earlier_human_subject_deprived_of_holiness
    {T : Type}
    (human holyAsHuman : T → Prop)
    (earlier first : T)
    (before : ¬ human earlier)
    (subjectRequired : ∀ t, holyAsHuman t → human t)
    (born : human first)
    (grace : ∀ t, human t → holyAsHuman t) :
    (¬ holyAsHuman earlier ∧ holyAsHuman first) ∧ ¬ (∃ t, human t ∧ ¬ holyAsHuman t) := ⟨⟨fun h => before (subjectRequired _ h),grace _ born⟩,fun ⟨_,h,lack⟩ => lack (grace _ h)⟩

/-- III.34.1, arg. 3. The objector moves from the Word through whom things are created without himself being created to Christ through whom people are sanctified. It assumes that every universal mediator of an effect is exempt from receiving that effect. -/
theorem the_analogy_with_the_uncreated_word_requires_transferring_an_exemption_from_receiving_to_the_cause_of_sanctification
    {K : Type}
    (creation sanctification : K)
    (mediates receives : K → Prop)
    (creative : mediates creation ∧ ¬ receives creation)
    (instrument : mediates sanctification)
    (analogy : ∀ k, mediates k → ¬ receives k) :
    ¬ receives creation ∧ ¬ receives sanctification := ⟨creative.2,analogy _ instrument⟩

/-- III.34.1, ad 3. Aquinas contrasts the Word’s common divine power in creation with a moved human instrument in sanctification. An instrument receiving from its principal cause and acting on a disciple is a counterexample to the exemption proposed by the objector. -/
theorem instrumental_sanctification_allows_the_same_humanity_to_receive_and_communicate_holiness
    {P : Type}
    (humanity disciple : P)
    (empowered holy : P → Prop)
    (actsOn : P → P → Prop)
    (received : empowered humanity)
    (gift : ∀ p, empowered p → holy p)
    (transmission : actsOn humanity disciple) :
    (holy humanity ∧ actsOn humanity disciple) ∧ ¬ (∀ a b, actsOn a b → ¬ holy a) := ⟨⟨gift _ received,transmission⟩,fun rule => rule _ _ transmission (gift _ received)⟩

/-- III.34.1, s. c.. Luke 1:35 names the child holy, while John 10:36 names one whom the Father sanctifies and sends. Identifying the referent conjoins the testimonies without inferring a prior state of sin. -/
theorem luke_and_john_supply_a_case_of_one_born_holy_and_sent_by_the_father_who_sanctifies_him
    {P : Type}
    (child sentOne : P)
    (bornHoly sanctified sent : P → Prop)
    (luke : bornHoly child)
    (john : sanctified sentOne ∧ sent sentOne)
    (same : child = sentOne) :
    ∃ p, bornHoly p ∧ sanctified p ∧ sent p := by
  subst sentOne
  exact ⟨child,luke,john⟩

/-- III.34.1, co.. The respondeo draws expressly on the preceding question’s simultaneity. The assumption at that same instant supplies the premise for grace from union in John 1, without a separate temporal stage for acquiring grace. -/
theorem the_first_subject_of_animation_and_personal_assumption_is_already_the_recipient_of_grace_from_the_union
    {T : Type}
    (first : T)
    (flesh animated assumed fullGrace : T → Prop)
    (onset : flesh first)
    (humanSoul : ∀ t, flesh t → animated t)
    (union : ∀ t, flesh t → assumed t)
    (source : ∀ t, assumed t → fullGrace t) :
    (animated first ∧ assumed first) ∧ fullGrace first := by
  have state := Aquinas.TheFirstInstantThePriorIntervalAndTheRationalSoul.damascenes_three_simultaneous_descriptions_exclude_a_stage_of_animated_flesh_not_yet_belonging_to_the_word first flesh animated assumed onset humanSoul union
  have holy := Aquinas.Tertia.personal_union_at_conception_places_the_fullness_of_grace_there T first assumed fullGrace state.1.2.2 source
  exact ⟨state.1.2,holy⟩

/-- III.34.2, arg. 1. If every actual operation requires an earlier time with an existing subject, no such operation fits a first instant with no earlier existence. The inference identifies the temporal interpretation that the reply disputes. -/
theorem interpreting_priority_of_being_over_operation_as_an_earlier_time_would_exclude_operation_at_a_first_instant
    {T : Type}
    (first : T)
    (before : T → T → Prop)
    (existsAt acts : T → Prop)
    (onset : ¬ (∃ t, before t first ∧ existsAt t))
    (temporal : ∀ t, acts t → ∃ s, before s t ∧ existsAt s) :
    ¬ acts first := fun operation => onset (temporal _ operation)

/-- III.34.2, ad 1. Aquinas allows the act of an already perfected agent in its first instant unless impeded. The example of illumination separates the beginning of operation from a succession required for the completion of another effect such as heating. -/
theorem simultaneous_operation_preserves_dependence_on_being_without_a_strictly_earlier_existing_agent
    {T : Type}
    (first : T)
    (perfect blocked acts : T → Prop)
    (earlier : T → T → Prop)
    (existence : perfect first)
    (free : ¬ blocked first)
    (exercise : ∀ t, perfect t → ¬ blocked t → acts t)
    (initial : ¬ (∃ t, earlier t first ∧ perfect t)) :
    acts first ∧ ¬ (∀ t, acts t → ∃ s, earlier s t ∧ perfect s) := ⟨exercise _ existence free,fun all => initial (all _ (exercise _ existence free))⟩

/-- III.34.2, arg. 2. The objector uses the Aristotelian description of choice as appetite for what has been deliberated. The inference requires a distinct prior time for deliberation and applies that condition even to an agent already certain how to act. -/
theorem if_every_choice_needs_a_completed_earlier_deliberation_a_first_instant_cannot_contain_choice
    {T : Type}
    (first : T)
    (previous : T → T → Prop)
    (chooses inquires : T → Prop)
    (requirement : ∀ t, chooses t → ∃ s, previous s t ∧ inquires s)
    (onset : ¬ (∃ s, previous s first ∧ inquires s)) :
    ¬ chooses first := fun act => onset (requirement _ act)

/-- III.34.2, ad 2. I–II.14 explains why uncertain choices call for inquiry. III.34 adds that the purpose of the preceding deliberation is removing uncertainty and Christ already had certainty. The two instances make the restriction on antecedent inquiry explicit. -/
theorem the_inquiry_due_for_a_doubtful_choice_does_not_impose_deliberative_delay_on_an_already_certain_choice
    {G : Type}
    (doubtful clear : G)
    (chosen judged uncertain inquiry needsPriorSearch : G → Prop)
    (choice : ∀ g, chosen g → judged g)
    (reason : ∀ g, judged g → uncertain g → inquiry g)
    (doubt : uncertain doubtful)
    (firstAct : chosen doubtful)
    (truth : ¬ uncertain clear)
    (purpose : ∀ g, needsPriorSearch g → uncertain g) :
    inquiry doubtful ∧ ¬ needsPriorSearch clear := ⟨Aquinas.MoralCounsel.uncertainty_calls_for_inquiry chosen judged uncertain inquiry doubtful choice reason doubt firstAct,fun required => truth (purpose _ required)⟩

/-- III.34.2, arg. 3. The objection argues from the two faculties involved in choice through a universal requirement of actual sensation to the requisite organs. All three transitions are needed for the negative conclusion. -/
theorem a_chain_from_choice_to_sensation_and_suitable_organs_would_block_choice_if_suitable_organs_were_absent
    {T : Type}
    (first : T)
    (choice understands senses organs : T → Prop)
    (reason : ∀ t, choice t → understands t)
    (dependence : ∀ t, understands t → senses t)
    (organ : ∀ t, senses t → organs t)
    (absence : ¬ organs first) :
    ¬ choice first := fun act => absence (organ _ (dependence _ (reason _ act)))

/-- III.34.2, ad 3. Aquinas’s first answer invokes the mode of infused knowledge and so blocks a universal necessity of sensory exercise. He separately entertains the availability of touch in his historical account of animation. This deduction uses only the first answer. -/
theorem an_intellectual_act_from_an_infused_form_can_remain_available_under_the_assumption_that_sensation_is_absent
    {T : Type}
    (first : T)
    (infused intellect sensation : T → Prop)
    (gift : infused first)
    (act : ∀ t, infused t → intellect t) :
    intellect first ∧ (¬ sensation first → ¬ (∀ t, intellect t → sensation t)) := ⟨act _ gift,fun absent necessary => absent (necessary _ (act _ gift))⟩

/-- III.34.2, s. c.. Aquinas attributes the first premise to Augustine on the Trinity. The wording recurs in Gregory’s letter to Quiricus. The text adds the premise that a perfect human being possesses the use of free choice. -/
theorem perfect_humanity_at_the_coming_of_the_word_supplies_the_human_capacity_for_free_judgment_there
    {T : Type}
    (first : T)
    (came perfect usesChoice : T → Prop)
    (arrival : came first)
    (witness : ∀ t, came t → perfect t)
    (power : ∀ t, perfect t → usesChoice t) :
    perfect first ∧ usesChoice first := ⟨witness _ arrival,power _ (witness _ arrival)⟩

end Aquinas.FirstSanctificationAndTheExerciseOfChoice
