import Scholasticism.Aquinas.TheWidowsTwoCoinsAndThreeMeasuresOfMerit

namespace Aquinas.Prima

/-- ST I. 96.1, arg. 1 Two agents in the scene of naming. -/
theorem the_ministry_that_brings_the_animals_to_adam_and_the_act_by_which_adam_names_them_can_have_different_agents
    (Agent Act : Type)
    (angel adam : Agent)
    (gathering naming : Act)
    (performs : Agent → Act → Prop)
    (arrival : performs angel gathering ∧ ¬ performs adam gathering)
    (words : performs adam naming)
    : (angel ≠ adam ∧ gathering ≠ naming) ∧ (∃ x, performs adam x) ∧ ¬ (∀ x, performs angel x → performs adam x) := by
  exact ⟨⟨fun e => arrival.2 (e ▸ arrival.1),fun e => arrival.2 (e ▸ words)⟩,⟨naming,words⟩,fun all => arrival.2 (all _ arrival.1)⟩

/-- ST I. 96.1, arg. 2 The wolf and the sheep. -/
theorem the_wolf_and_the_sheep_supply_a_test_of_whether_joint_government_requires_mutual_peace
    (Animal : Type)
    (wolf sheep : Animal)
    (subject : Animal → Prop)
    (preys : Animal → Animal → Prop)
    (members : subject wolf ∧ subject sheep)
    (opposed : preys wolf sheep)
    : (∃ x y, subject x ∧ subject y ∧ preys x y) ∧ ¬ (∀ x y, subject x → subject y → ¬ preys x y) := by
  exact ⟨⟨wolf,sheep,members.1,members.2,opposed⟩,fun h => h _ _ members.1 members.2 opposed⟩

/-- ST I. 96.1, arg. 3 What the provision anticipates. -/
theorem a_foreseen_need_for_food_or_transport_after_the_fall_does_not_make_that_need_the_only_possible_use_beforehand
    (Period : Type)
    (early later : Period)
    (bodily learning uses : Period → Prop)
    (pristine : ¬ bodily early ∧ learning early)
    (provision : bodily later)
    (study : ∀ p, learning p → uses p)
    (aid : ∀ p, bodily p → uses p)
    : (uses early ∧ uses later) ∧ early ≠ later ∧ ¬ (∀ p, uses p → bodily p) := by
  have earlier := study _ pristine.2
  exact ⟨⟨earlier,aid _ provision⟩,fun e => pristine.1 (e ▸ provision),fun h => pristine.1 (h _ earlier)⟩

/-- ST I. 96.1, arg. 4 Following a perceived sign. -/
theorem a_rational_hearing_of_words_is_one_way_of_following_direction_while_an_animals_response_to_a_perceived_sign_is_another
    (Creature : Type)
    (beast : Creature)
    (takesCounsel receivesSign follows : Creature → Prop)
    (animal : ¬ takesCounsel beast ∧ receivesSign beast)
    (impulse : ∀ x, receivesSign x → follows x)
    : (follows beast ∧ ¬ takesCounsel beast) ∧ ¬ (∀ x, follows x → takesCounsel x) := by
  have f := impulse _ animal.2
  exact ⟨⟨f,animal.1⟩,fun h => animal.1 (h _ f)⟩

/-- ST I. 96.1, s. c. The grant in Genesis. -/
theorem the_classes_of_fish_birds_and_land_animals_receive_one_grant_under_the_scriptural_enumeration
    (Creature : Type)
    (fish bird land governed : Creature → Prop)
    (kinds : ∀ x, fish x ∨ bird x ∨ land x)
    (water : ∀ x, fish x → governed x)
    (air : ∀ x, bird x → governed x)
    (earth : ∀ x, land x → governed x)
    : ∀ x, governed x := by
  intro x
  obtain h | h | h := kinds x
  · exact water x h
  · exact air x h
  · exact earth x h

/-- ST I. 96.1, co. The order of nourishment. -/
theorem a_sequence_of_natural_uses_reaches_the_human_recipient_only_given_the_principle_ordering_less_perfect_works_to_more_perfect_ones
    (CreatureSort : Type)
    (earth plant animal human : CreatureSort)
    (serves orderedTitle : CreatureSort → CreatureSort → Prop)
    (food : serves earth plant ∧ serves plant animal ∧ serves animal human)
    (order : ∀ x y, serves x y → orderedTitle y x)
    : (orderedTitle plant earth ∧ orderedTitle animal plant ∧ orderedTitle human animal) ∧ (∃ x, orderedTitle human x) := by
  have title := order _ _ food.2.2
  exact ⟨⟨order _ _ food.1,order _ _ food.2.1,title⟩,⟨animal,title⟩⟩

/-- ST I. 96.1, co. Government through a superior creature. -/
theorem the_providential_order_places_animal_government_under_the_divine_image_only_with_the_mediating_rule_about_higher_creatures
    (Creature : Type)
    (human animal : Creature)
    (image subjectToGod : Creature → Prop)
    (above directs : Creature → Creature → Prop)
    (figure : image human)
    (order : ∀ x, image x → above x animal)
    (providence : subjectToGod human ∧ subjectToGod animal)
    (mediation : ∀ x y, subjectToGod x → subjectToGod y → above x y → directs x y)
    : directs human animal ∧ subjectToGod human ∧ subjectToGod animal := by
  exact ⟨mediation _ _ providence.1 providence.2 (order _ figure),providence⟩

/-- ST I. 96.1, co. Universal and particular practical judgment. -/
theorem the_difference_between_general_practical_reason_and_instinct_for_a_particular_act_supplies_a_third_ground_for_direction
    (Creature : Type)
    (human brute : Creature)
    (universal particular : Creature → Prop)
    (participates subject : Creature → Creature → Prop)
    (rational : universal human)
    (animal : particular brute)
    (share : ∀ x y, particular x → universal y → participates x y)
    (rank : ∀ x y, participates x y → subject x y)
    : subject brute human ∧ participates brute human := by
  have ruled := universal_prudence_governs_participated_particular_direction Creature human brute universal particular participates subject rational animal share rank
  exact ⟨ruled,share _ _ animal rational⟩

/-- ST I. 96.1, ad 1 The scope of the angel’s intervention. -/
theorem the_instantaneous_gathering_of_all_animals_exceeds_the_human_power_even_when_naming_them_is_within_it
    (Agent Act : Type)
    (angel adam : Agent)
    (instantAssembly naming : Act)
    (performs : Agent → Act → Prop)
    (speed : performs angel instantAssembly ∧ ¬ performs adam instantAssembly)
    (names : performs adam naming)
    : adam ≠ angel ∧ naming ≠ instantAssembly ∧ (∃ x, performs adam x) := by
  have h := the_ministry_that_brings_the_animals_to_adam_and_the_act_by_which_adam_names_them_can_have_different_agents Agent Act angel adam instantAssembly naming performs speed names
  exact ⟨Ne.symm h.1.1,Ne.symm h.1.2,h.2.1⟩

/-- ST I. 96.1, ad 2 Bede, the ordinary gloss and the falcon. -/
theorem whether_the_falcon_needs_flesh_distinguishes_the_glosss_universal_plant_diet_from_the_restricted_reading_ascribed_to_it
    (Animal : Type)
    (falcon grazer : Animal)
    (included livesOnPlants needsFlesh : Animal → Prop)
    (birds : included falcon ∧ included grazer)
    (original : needsFlesh falcon ∧ livesOnPlants grazer)
    (exclusive : ∀ x, needsFlesh x → ¬ livesOnPlants x)
    : (∃ x, included x ∧ livesOnPlants x) ∧ (∃ x, included x ∧ ¬ livesOnPlants x) ∧ ¬ (∀ x, included x → livesOnPlants x) := by
  have no := exclusive _ original.1
  exact ⟨⟨grazer,birds.2,original.2⟩,⟨falcon,birds.1,no⟩,fun h => no (h _ birds.1)⟩

/-- ST I. 96.1, ad 2 The domestic falcon. -/
theorem keeping_a_falcon_under_human_government_while_feeding_it_another_animal_separates_subjection_from_a_change_of_diet
    (Animal Occasion : Type)
    (falcon chicken : Animal)
    (meal reprieve : Occasion)
    (governed : Animal → Prop)
    (eats : Animal → Animal → Occasion → Prop)
    (order : governed falcon ∧ governed chicken)
    (diet : eats falcon chicken meal ∧ ¬ eats falcon chicken reprieve)
    : (∃ x y t, governed x ∧ governed y ∧ eats x y t) ∧ meal ≠ reprieve ∧ ¬ (∀ x y, governed x → governed y → (∀ t, ¬ eats x y t)) := by
  exact ⟨⟨falcon,chicken,meal,order.1,order.2,diet.1⟩,fun e => diet.2 (e ▸ diet.1),fun all => all _ _ order.1 order.2 meal diet.1⟩

/-- ST I. 96.1, ad 3 The first use of animals. -/
theorem the_naming_of_an_animal_can_exercise_dominion_by_experience_although_food_clothing_and_transport_are_unneeded
    (Use : Type)
    (food clothing transport learning : Use)
    (exercised bodily : Use → Prop)
    (absent : ¬ exercised food ∧ ¬ exercised clothing ∧ ¬ exercised transport)
    (cognitive : exercised learning ∧ ¬ bodily learning)
    : (learning ≠ food ∧ learning ≠ clothing ∧ learning ≠ transport) ∧ ¬ (∀ x, exercised x → bodily x) := by
  exact ⟨⟨fun e => absent.1 (e ▸ cognitive.1),fun e => absent.2.1 (e ▸ cognitive.1),fun e => absent.2.2 (e ▸ cognitive.1)⟩,fun h => cognitive.2 (h _ cognitive.1)⟩

/-- ST I. 96.1, ad 4 Following a leader. -/
theorem cranes_following_a_leader_and_bees_following_their_ruler_supply_examples_of_direction_through_estimation
    (Animal : Type)
    (crane bee : Animal)
    (follows reasons perceived : Animal → Prop)
    (cases : perceived crane ∧ perceived bee)
    (response : ∀ x, perceived x → follows x)
    (kinds : ¬ reasons crane ∧ ¬ reasons bee)
    : (follows crane ∧ follows bee) ∧ ¬ (∀ x, follows x → reasons x) := by
  have h := a_rational_hearing_of_words_is_one_way_of_following_direction_while_an_animals_response_to_a_perceived_sign_is_another Animal crane reasons perceived follows ⟨kinds.1,cases.1⟩ response
  exact ⟨⟨h.1.1,response _ cases.2⟩,h.2⟩

/-- ST I. 96.1, co. Cajetan on what could be lost. -/
theorem cajetans_distinction_preserves_natural_subjection_while_the_grace_of_unresisted_obedience_can_be_lost
    (Stage : Type)
    (first fallen : Stage)
    (subjection obedience natureSuffices gift : Stage → Prop)
    (stages : subjection first ∧ subjection fallen ∧ obedience first ∧ ¬ obedience fallen)
    (persistence : natureSuffices first → subjection fallen → obedience fallen)
    (explanation : ∀ t, obedience t → natureSuffices t ∨ gift t)
    : (subjection fallen ∧ ¬ obedience fallen) ∧ (¬ natureSuffices first ∧ gift first) ∧ first ≠ fallen := by
  have h := loss_of_original_subordination_while_the_natural_powers_remain_excludes_an_exclusively_natural_ground_for_that_order Stage first fallen subjection obedience natureSuffices gift stages persistence explanation
  exact ⟨⟨stages.2.1,stages.2.2.2⟩,h⟩

end Aquinas.Prima
