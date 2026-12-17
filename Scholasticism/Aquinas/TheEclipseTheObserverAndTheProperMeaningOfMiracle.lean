import Scholasticism.Aquinas.TheOrderOfTheHouseAndTheOrderOfTheKingdom

namespace Aquinas.Prima

/-- ST I. 105.7, arg. 1 Creation, soul and justification. -/
theorem the_creation_of_a_soul_can_lack_a_natural_producer_without_displacing_a_natural_operation
    (Work : Type)
    (soul : Work)
    (hasNaturalProducer miracle : Work → Prop)
    (creation : ¬ hasNaturalProducer soul)
    (use : ¬ miracle soul)
    : (∃ e, ¬ hasNaturalProducer e ∧ ¬ miracle e) ∧ ¬ (∀ e, ¬ hasNaturalProducer e → miracle e) := by
  exact ⟨⟨soul,creation,use⟩,fun all => use (all _ creation)⟩

/-- ST I. 105.7, arg. 2 The difficulty in the proposed definition. -/
theorem requiring_a_difficult_unusual_effect_beyond_both_nature_and_hope_is_stronger_than_augustines_disjunctive_description_of_appearance
    (Work : Type)
    (caseOne : Work)
    (hard unusual aboveHope aboveCapacity : Work → Prop)
    (first : hard caseOne)
    (second : aboveCapacity caseOne)
    (familiar : ¬ unusual caseOne)
    : ((hard caseOne ∨ unusual caseOne) ∧ (aboveHope caseOne ∨ aboveCapacity caseOne)) ∧ ¬ (hard caseOne ∧ unusual caseOne ∧ aboveHope caseOne ∧ aboveCapacity caseOne) := by
  exact ⟨⟨Or.inl first,Or.inr second⟩,fun h => familiar h.2.1⟩

/-- ST I. 105.7, arg. 2 Three tests of the proposed restrictions. -/
theorem frequent_healing_the_natural_recovery_of_health_and_the_hope_of_resurrection_each_test_a_different_requirement
    (Event : Type)
    (healing fever rising : Event)
    (exceptional frequent kindNatural hoped : Event → Prop)
    (works : exceptional healing ∧ exceptional fever ∧ exceptional rising)
    (descriptions : frequent healing ∧ kindNatural fever ∧ hoped rising)
    : ¬ (∀ e, exceptional e → ¬ frequent e) ∧ ¬ (∀ e, exceptional e → ¬ kindNatural e) ∧ ¬ (∀ e, exceptional e → ¬ hoped e) := by
  exact ⟨fun all => all _ works.1 descriptions.1,fun all => all _ works.2.1 descriptions.2.1,fun all => all _ works.2.2 descriptions.2.2⟩

/-- ST I. 105.7, arg. 2 Which recipients illustrate a small work?. -/
theorem the_horses_and_the_sick_in_the_leonine_apparatus_select_the_smallness_example_under_different_descriptions
    (Recipient : Type)
    (patient horse : Recipient)
    (ailing equine : Recipient → Prop)
    (human : ailing patient ∧ ¬ equine patient)
    (animal : equine horse ∧ ailing horse)
    : (∃ r, ailing r ∧ equine r) ∧ (∃ r, ailing r ∧ ¬ equine r) ∧ ¬ (∀ r, ailing r ↔ equine r) := by
  exact ⟨⟨horse,animal.2,animal.1⟩,⟨patient,human⟩,fun all => human.2 ((all _).1 human.1)⟩

/-- ST I. 105.7, arg. 3 The apostles’ knowledge. -/
theorem an_unseen_act_of_knowing_appears_to_defeat_wonder_if_only_the_internal_act_itself_may_be_seen
    (Gift : Type)
    (knowledge : Gift)
    (received directlySeen marvelous : Gift → Prop)
    (given : received knowledge)
    (unseen : ¬ directlySeen knowledge)
    (demand : ∀ g, marvelous g → directlySeen g)
    : received knowledge ∧ ¬ marvelous knowledge := by
  exact ⟨given,fun m => unseen (demand _ m)⟩

/-- ST I. 105.7, s. c. Which sense of wonder does Augustine attest?. -/
theorem the_name_wonder_in_augustines_reply_to_faustus_depends_on_what_is_familiar_to_the_witness
    (Person Event : Type)
    (witness expert : Person)
    (act : Event)
    (usualTo wonders : Person → Event → Prop)
    (unexpected : ¬ usualTo witness act)
    (familiar : usualTo expert act)
    (use : ∀ p e, ¬ usualTo p e → wonders p e)
    : wonders witness act ∧ ¬ (∀ p, ¬ usualTo p act) := by
  exact ⟨use _ _ unexpected,fun all => all _ familiar⟩

/-- ST I. 105.7, co. The eclipse as a control case. -/
theorem wonder_at_an_eclipse_differs_between_two_observers_and_cannot_prove_that_its_cause_is_hidden_from_all
    (Person Event : Type)
    (observer astronomer : Person)
    (eclipse : Event)
    (sees knows wonders : Person → Event → Prop)
    (visible : sees observer eclipse)
    (hidden : ¬ knows observer eclipse)
    (learned : knows astronomer eclipse)
    (surprise : ∀ p e, sees p e → ¬ knows p e → wonders p e)
    (explanation : ∀ p e, knows p e → ¬ wonders p e)
    : (wonders observer eclipse ∧ ¬ wonders astronomer eclipse) ∧ ¬ (∀ e, (∃ p, wonders p e) → (∀ p, ¬ knows p e)) := by
  have h := the_same_eclipse_can_be_wonderful_to_one_observer Person Event observer astronomer eclipse sees knows wonders visible hidden learned surprise explanation
  exact ⟨h,fun all => all _ ⟨observer,h.1⟩ astronomer learned⟩

/-- ST I. 105.7, co. What supplies the stronger inference?. -/
theorem ignorance_of_a_secondary_cause_even_by_every_present_witness_does_not_establish_a_cause_hidden_by_its_nature
    (Person Event : Type)
    (eclipse : Event)
    (present : Person → Prop)
    (understands : Person → Event → Prop)
    (withinCreated : Event → Prop)
    (everyone : ∀ p, present p → ¬ understands p eclipse)
    (natural : withinCreated eclipse)
    : (∃ e, (∀ p, present p → ¬ understands p e) ∧ withinCreated e) ∧ ¬ (∀ e, (∀ p, present p → ¬ understands p e) → ¬ withinCreated e) := by
  exact ⟨⟨eclipse,everyone,natural⟩,fun all => all _ everyone natural⟩

/-- ST I. 105.7, ad 1 Belonging to an order and departing from it. -/
theorem a_work_which_does_not_belong_to_the_order_of_created_causes_in_the_first_place_cannot_interrupt_that_order
    (Work : Type)
    (creation justification : Work)
    (divine belongs displaces : Work → Prop)
    (proper : divine creation ∧ divine justification)
    (excluded : ¬ belongs creation ∧ ¬ belongs justification)
    (condition : ∀ e, displaces e → belongs e)
    : (divine creation ∧ ¬ displaces creation) ∧ (divine justification ∧ ¬ displaces justification) ∧ ¬ (∀ e, divine e → displaces e) := by
  have c := fun h => excluded.1 (condition _ h)
  have j := fun h => excluded.2 (condition _ h)
  exact ⟨⟨proper.1,c⟩,⟨proper.2,j⟩,fun all => c (all _ proper.1)⟩

/-- ST I. 105.7, ad 2 The four qualifications. -/
theorem frequency_dignity_the_natural_effect_kind_and_graced_expectation_do_not_fix_how_a_particular_work_is_produced
    (Event : Type)
    (healing rising : Event)
    (naturalKind naturalMode repeated small graceHope natureHope : Event → Prop)
    (healed : naturalKind healing ∧ ¬ naturalMode healing)
    (details : repeated healing ∧ small healing)
    (expectation : graceHope rising ∧ ¬ natureHope rising)
    : (∃ e, repeated e ∧ small e ∧ naturalKind e ∧ ¬ naturalMode e) ∧ ¬ (∀ e, graceHope e → natureHope e) := by
  exact ⟨⟨healing,details.1,details.2,healed⟩,fun all => expectation.2 (all _ expectation.1)⟩

/-- ST I. 105.7, ad 3 An unseen gift with public effects. -/
theorem the_apostles_internal_knowledge_can_be_manifest_through_a_sensible_effect_while_remaining_invisible_in_itself
    (Gift Effect : Type)
    (knowledge : Gift)
    (speech : Effect)
    (seenGift shown : Gift → Prop)
    (heard : Effect → Prop)
    (manifests : Effect → Gift → Prop)
    (interior : ¬ seenGift knowledge)
    (witness : heard speech ∧ manifests speech knowledge)
    (evidence : ∀ e g, heard e → manifests e g → shown g)
    : (shown knowledge ∧ ¬ seenGift knowledge) ∧ ¬ (∀ g, shown g → seenGift g) := by
  have s := evidence _ _ witness.1 witness.2
  exact ⟨⟨s,interior⟩,fun all => interior (all _ s)⟩

end Aquinas.Prima
