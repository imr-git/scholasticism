import Scholasticism.Aquinas.SupplementFinalityAndIntellectualRetention

namespace Aquinas.Supplement

/-- ST Suppl. 98.8, arg. 1 The implication from an intentional act. -/
theorem actual_hatred_requires_some_cognitive_presence_of_its_object
    (Person Kind : Type)
    (person : Person)
    (god : Kind)
    (hates considers : Person → Kind → Prop)
    (act : hates person god)
    (requirement : ∀ p k, hates p k → considers p k)
    : considers person god := requirement _ _ act

/-- ST Suppl. 98.8, arg. 2 The reference of conscience. -/
theorem remorse_about_an_act_as_contrary_to_a_command_gives_thought_a_reference_to_its_lawgiver
    (remorse recognizesCommand thinksOfGiver : Prop)
    (experience : remorse)
    (description : remorse → recognizesCommand)
    (relation : recognizesCommand → thinksOfGiver)
    : thinksOfGiver := relation (description experience)

/-- ST Suppl. 98.8, s. c. 1 The perfection of thinking about God. -/
theorem a_defective_cognitive_state_excludes_every_thought_of_god_only_if_all_such_thought_is_consummate
    (Person : Type)
    (person : Person)
    (thinksOfGod perfectAct : Person → Prop)
    (state : ¬ perfectAct person)
    (transfer : ∀ p, thinksOfGod p → perfectAct p)
    : ¬ thinksOfGod person := fun h => state (transfer _ h)

/-- ST Suppl. 98.8, co. The cause of goodness and an opposed effect. -/
theorem thinking_about_a_divine_effect_can_be_present_where_the_delight_of_direct_contemplation_is_absent
    (Person : Type)
    (person : Person)
    (considersEffect thinksOfGod delights direct : Person → Prop)
    (caseGiven : considersEffect person ∧ ¬ delights person)
    (reference : ∀ p, considersEffect p → thinksOfGod p)
    (properAct : ∀ p, direct p → delights p)
    : thinksOfGod person ∧ ¬ direct person := ⟨reference _ caseGiven.1,fun h => caseGiven.2 (properAct _ h)⟩

/-- ST Suppl. 98.8, ad 1 The limited object of hatred. -/
theorem the_punitive_and_prohibitive_descriptions_satisfy_the_intentional_requirement_without_vision_of_essence
    (Person : Type)
    (person : Person)
    (attends thinks sees : Person → Prop)
    (effect : attends person)
    (reference : ∀ p, attends p → thinks p)
    (deprivation : ¬ sees person)
    : thinks person ∧ ¬ sees person := thinking_about_divine_punishment_does_not_require_seeing_divine_essence _ _ _ _ _ effect reference deprivation

/-- ST Suppl. 98.8, ad 2 How remorse refers to a command. -/
theorem the_second_reply_recovers_the_lawgivers_reference_from_the_norm_opposed_by_the_deed
    (remorse thinksOfCommand directVision : Prop)
    (situation : remorse ∧ ¬ directVision)
    (rule : remorse → thinksOfCommand)
    : thinksOfCommand ∧ ¬ directVision := ⟨rule situation.1,situation.2⟩

/-- ST Suppl. 98.9, arg. 1 Gregory on what the departed know. -/
theorem an_inference_from_ignorance_of_earthly_events_to_ignorance_of_glory_needs_epistemic_access_to_decrease_with_distance
    (earthlyKnowledge gloryKnowledge : Prop)
    (earth : ¬ earthlyKnowledge)
    (order : gloryKnowledge → earthlyKnowledge)
    : ¬ gloryKnowledge := fun h => earth (order h)

/-- ST Suppl. 98.9, arg. 2 Paul’s vision. -/
theorem pauls_exceptional_experience_excludes_equal_participation_only_if_every_sight_of_glory_is_a_gift_of_the_same_kind
    (Person : Type)
    (person : Person)
    (aware paulineGift : Person → Prop)
    (excluded : ¬ paulineGift person)
    (identification : ∀ p, aware p → paulineGift p)
    : ¬ aware person := fun h => excluded (identification _ h)

/-- ST Suppl. 98.9, s. c. 1 Luke’s description of the rich man. -/
theorem the_rich_mans_sight_of_lazarus_supplies_one_instance_before_the_general_judgment
    (Kind : Type)
    (intermediate : Kind)
    (seesBlessed : Kind → Prop)
    (narrative : seesBlessed intermediate)
    : ¬ (∀ t, ¬ seesBlessed t) := fun all => all _ narrative

/-- ST Suppl. 98.9, co. Two times, two levels of awareness. -/
theorem the_change_from_sight_to_memory_preserves_former_knowledge_and_allows_later_visibility_to_be_asymmetric
    (Person Kind : Type)
    (blessed reproved : Person)
    (before after : Kind)
    (sees : Kind → Person → Person → Prop)
    (remembers : Person → Prop)
    (previous : sees before blessed reproved ∧ sees before reproved blessed)
    (later : sees after blessed reproved ∧ ¬ sees after reproved blessed)
    (memory : remembers reproved)
    : (before ≠ after ∧ ¬ (∀ p q, sees after p q → sees after q p)) ∧ remembers reproved := ⟨Lombard.the_later_visibility_relation_can_be_asymmetric_although_it_was_reciprocal_before_judgment blessed reproved before after sees previous later,memory⟩

/-- ST Suppl. 98.9, ad 1 The selection of what is shown. -/
theorem disclosure_selected_by_its_affective_relevance_need_not_track_distance_from_the_observer
    (Kind : Type)
    (earthly familiar : Kind)
    (onEarth relevant shown : Kind → Prop)
    (events : onEarth earthly ∧ onEarth familiar)
    (relevance : relevant earthly ∧ ¬ relevant familiar)
    (policy : ∀ k, shown k ↔ relevant k)
    : (∃ k, onEarth k ∧ shown k) ∧ (∃ k, onEarth k ∧ ¬ shown k) := ⟨⟨earthly,events.1,(policy _).mpr relevance.1⟩,⟨familiar,events.2,fun h => relevance.2 ((policy _).mp h)⟩⟩

/-- ST Suppl. 98.9, ad 2 The scope of the Pauline comparison. -/
theorem recognizing_anothers_attainment_differs_from_experiencing_it_and_hoping_for_its_completion
    (Person : Type)
    (observer paul : Person)
    (recognizes experiences hopes : Person → Prop)
    (observerCase : recognizes observer ∧ ¬ experiences observer)
    (paulCase : experiences paul ∧ hopes paul)
    : ¬ (∀ p, recognizes p → experiences p) ∧ (experiences paul ∧ hopes paul) := ⟨fun all => observerCase.2 (all _ observerCase.1),paulCase⟩

end Aquinas.Supplement
