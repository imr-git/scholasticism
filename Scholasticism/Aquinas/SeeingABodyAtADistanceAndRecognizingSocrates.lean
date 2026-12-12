import Scholasticism.Aquinas.TheObjectOfScienceTheTasteOfHoneyAndTheWordFormedWithin

namespace Aquinas.Prima

/-- ST I. 85.3, arg. 1 A priority from implication. -/
theorem the_nonreciprocal_implication_from_human_to_animal_orders_predicates_without_settling_the_order_of_discovery
    (Being : Type)
    (horse : Being)
    (human animal : Being → Prop)
    (included : ∀ x, human x → animal x)
    (witness : animal horse ∧ ¬ human horse)
    : (∀ x, human x → animal x) ∧ ¬ (∀ x, animal x → human x) ∧ (∃ x, animal x ∧ ¬ human x) := by
  exact ⟨included,fun all => witness.2 (all _ witness.1),⟨horse,witness⟩⟩

/-- ST I. 85.3, arg. 2 Two measures of composition. -/
theorem calling_animal_simpler_as_a_definition_does_not_conflict_with_its_including_more_kinds
    (Being : Type)
    (person horse : Being)
    (animal rational : Being → Prop)
    (humanCase : animal person ∧ rational person)
    (other : animal horse ∧ ¬ rational horse)
    : (∃ x, animal x ∧ rational x) ∧ (∃ x, animal x ∧ ¬ (animal x ∧ rational x)) ∧ ¬ (∀ x, animal x → rational x) := by
  exact ⟨⟨person,humanCase⟩,⟨horse,other.1,fun h => other.2 h.2⟩,fun all => other.2 (all _ other.1)⟩

/-- ST I. 85.3, arg. 3 The terms of the definition. -/
theorem recognizing_a_person_before_knowing_the_definition_does_not_show_that_one_first_learned_every_defining_term_at_that_later_time
    (Stage : Type)
    (early late : Stage)
    (knowsAnimal recognizesHuman knowsRole : Stage → Prop)
    (initial : knowsAnimal early ∧ recognizesHuman early ∧ ¬ knowsRole early)
    (later : knowsRole late)
    : (knowsAnimal early ∧ ¬ knowsRole early) ∧ early ≠ late ∧ ¬ (∀ s, recognizesHuman s → knowsRole s) := by
  exact ⟨⟨initial.1,initial.2.2⟩,fun e => initial.2.2 (e.symm ▸ later),fun all => initial.2.2 (all _ initial.2.1)⟩

/-- ST I. 85.3, arg. 4 Two routes through causes. -/
theorem reasoning_from_a_known_effect_to_a_cause_does_not_reverse_every_relation_between_principle_and_knowledge
    (Example : Type)
    (ascent prediction : Example)
    (causeLearned effectLearned : Example → Nat)
    (effectFirst : effectLearned ascent < causeLearned ascent)
    (causeFirst : causeLearned prediction < effectLearned prediction)
    : ¬ (∀ x, effectLearned x ≤ causeLearned x) ∧ ascent ≠ prediction := by
  constructor
  · intro all
    have h := all prediction
    omega
  · intro e
    rw [e] at effectFirst
    omega

/-- ST I. 85.3, s. c. Aristotle’s example of the child. -/
theorem the_childs_first_general_name_for_men_does_not_single_out_its_own_father
    (Person : Type)
    (father stranger : Person)
    (calledFather isOwnFather : Person → Prop)
    (use : calledFather father ∧ calledFather stranger)
    (relationCase : isOwnFather father ∧ ¬ isOwnFather stranger)
    : (∃ x, calledFather x ∧ ¬ isOwnFather x) ∧ father ≠ stranger ∧ ¬ (∀ x, calledFather x → isOwnFather x) := by
  exact ⟨⟨stranger,use.2,relationCase.2⟩,fun e => relationCase.2 (e ▸ relationCase.1),fun all => relationCase.2 (all _ use.2)⟩

/-- ST I. 85.3, co. Two starting points. -/
theorem perceiving_this_individual_before_forming_a_universal_judgment_is_compatible_with_grasping_the_broader_genus_before_its_differences
    (Stage : Type)
    (particular generic specific : Stage)
    (atTime : Stage → Nat)
    (sensation : atTime particular < atTime generic)
    (distinction : atTime generic < atTime specific)
    : atTime particular < atTime specific ∧ ¬ (atTime specific ≤ atTime generic) ∧ particular ≠ specific := by
  refine ⟨by omega,by omega,?_⟩
  intro e
  rw [e] at sensation
  omega

/-- ST I. 85.3, co. Recognition with changing distance. -/
theorem a_distant_view_can_identify_body_then_animal_then_human_without_yet_identifying_socrates
    (Recognition : Type)
    (body animal human socrates : Recognition)
    (broader earlier : Recognition → Recognition → Prop)
    (classOne : broader body animal)
    (classTwo : broader animal human)
    (classThree : broader human socrates)
    (discovery : ∀ x y, broader x y → earlier x y)
    (orderLaw : ∀ x y z, earlier x y → earlier y z → earlier x z)
    : (earlier body human ∧ earlier human socrates) ∧ earlier body socrates := by
  have h := indistinct_grasp_of_a_kind_precedes_distinct_understanding Recognition body animal human broader earlier classOne classTwo discovery orderLaw
  have k := discovery _ _ classThree
  exact ⟨⟨h,k⟩,orderLaw _ _ _ h k⟩

/-- ST I. 85.3, co. An intermediate achievement. -/
theorem knowing_the_genus_before_discriminating_its_species_is_an_actual_grasp_which_remains_in_potentiality_to_a_difference
    (Individual : Type)
    (human lion stone : Individual)
    (animal rational : Individual → Prop)
    (species : animal human ∧ animal lion)
    (exclusion : ¬ animal stone)
    (difference : rational human ∧ ¬ rational lion)
    : (∃ x y, animal x ∧ animal y ∧ rational x ∧ ¬ rational y) ∧ ¬ (∀ x, animal x) ∧ ¬ (∀ x, animal x → rational x) := by
  exact ⟨⟨human,lion,species.1,species.2,difference⟩,fun all => exclusion (all _),fun all => difference.2 (all _ species.2)⟩

/-- ST I. 85.3, ad 1 Generation and perfection. -/
theorem the_order_toward_the_generated_species_and_the_earlier_appearance_of_generic_features_can_run_in_opposite_directions
    (Stage : Type)
    (general complete : Stage)
    (formation : Stage → Nat)
    (perfection : Stage → Nat)
    (before : formation general < formation complete)
    (higher : perfection general < perfection complete)
    : general ≠ complete ∧ ¬ (∀ x y, formation x < formation y → perfection y ≤ perfection x) := by
  refine ⟨?_,?_⟩
  · intro e
    rw [e] at before
    omega
  · intro all
    have h := all _ _ before
    omega

/-- ST I. 85.3, ad 2 Two orders of containment. -/
theorem animal_is_a_whole_in_its_range_of_subjects_and_a_part_in_the_account_of_rational_animal
    (Being : Type)
    (man horse : Being)
    (animal rational human : Being → Prop)
    (account : ∀ x, human x ↔ animal x ∧ rational x)
    (examples : human man ∧ animal horse ∧ ¬ rational horse)
    : (∀ x, human x → animal x) ∧ (∃ x, animal x ∧ ¬ human x) ∧ (animal man ∧ rational man) := by
  exact ⟨fun x h => ((account _).1 h).1,⟨horse,examples.2.1,fun h => examples.2.2 ((account _).1 h).2⟩,(account _).1 examples.1⟩

/-- ST I. 85.3, ad 3 The stones and the house. -/
theorem knowing_stones_on_their_own_and_knowing_them_as_parts_of_this_house_have_different_prerequisites
    (Stage : Type)
    (quarry houseBuilt : Stage)
    (knowsStone knowsHouse knowsStoneAsPart : Stage → Prop)
    (original : knowsStone quarry ∧ ¬ knowsHouse quarry)
    (finished : knowsStoneAsPart houseBuilt)
    (role : ∀ s, knowsStoneAsPart s → knowsStone s ∧ knowsHouse s)
    : (knowsStone quarry ∧ ¬ knowsStoneAsPart quarry) ∧ knowsHouse houseBuilt ∧ ¬ (∀ s, knowsStone s → knowsStoneAsPart s) := by
  have n := fun h => original.2 ((role _ h).2)
  exact ⟨⟨original.1,n⟩,(role _ finished).2,fun all => n (all _ original.1)⟩

/-- ST I. 85.3, ad 4 Knowledge and constitution. -/
theorem a_universal_mode_of_knowing_is_distinguished_from_the_formal_constitution_of_the_singular_it_helps_us_classify
    (Moment : Type)
    (prior after : Moment)
    (existsHuman classifiedHuman formalConstitution : Moment → Prop)
    (reality : existsHuman prior ∧ ¬ classifiedHuman prior)
    (discovery : classifiedHuman after)
    (natureRule : ∀ t, existsHuman t → formalConstitution t)
    : (existsHuman prior ∧ formalConstitution prior ∧ ¬ classifiedHuman prior) ∧ prior ≠ after ∧ ¬ (∀ t, existsHuman t → classifiedHuman t) := by
  exact ⟨⟨reality.1,natureRule _ reality.1,reality.2⟩,fun e => reality.2 (e.symm ▸ discovery),fun all => reality.2 (all _ reality.1)⟩

end Aquinas.Prima
