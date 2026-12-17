import Scholasticism.Aquinas.KeepingTheGardenAndTheAgentWhoCultivates

namespace Aquinas.Prima

/-- ST I. 102.4, arg. 1 Extending the angelic precedent. -/
theorem an_angels_creation_in_a_fitting_dwelling_does_not_universalize_the_relation_between_initial_and_fitting_location
    (Creature Site : Type)
    (angel human : Creature)
    (heaven garden : Site)
    (born residence : Creature → Site)
    (fitting : Creature → Site → Prop)
    (first : born angel = heaven ∧ residence angel = heaven)
    (apt : fitting human garden)
    (home : residence human = garden)
    (madeOutside : born human ≠ garden)
    : born angel = residence angel ∧ (fitting human garden ∧ born human ≠ residence human) ∧ ¬ (∀ p s, fitting p s → born p = s) := by
  exact ⟨first.1.trans first.2.symm,⟨apt,fun h => madeOutside (h.trans home)⟩,fun all => madeOutside (all _ _ apt)⟩

/-- ST I. 102.4, arg. 2 The aquatic and terrestrial examples. -/
theorem fish_and_land_animals_supply_two_matching_examples_of_generation_and_habitation_without_exhausting_all_cases
    (Living Site : Type)
    (fish walker human : Living)
    (waters earth : Site)
    (formed preserved : Living → Site)
    (aquatic : formed fish = waters ∧ preserved fish = waters)
    (land : formed walker = earth ∧ preserved walker = earth)
    (exceptional : formed human ≠ preserved human)
    : (formed fish = preserved fish ∧ formed walker = preserved walker) ∧ ¬ (∀ x, formed x = preserved x) := by
  exact ⟨⟨aquatic.1.trans aquatic.2.symm,land.1.trans land.2.symm⟩,fun all => exceptional (all _)⟩

/-- ST I. 102.4, arg. 3 Testing the objector’s appeal to rank. -/
theorem a_later_formation_in_the_garden_refutes_a_universal_rank_rule_if_a_person_of_the_higher_claimed_rank_was_formed_elsewhere
    (Person : Type)
    (adam eve : Person)
    (rank : Person → Nat)
    (formedIn : Person → Prop)
    (comparison : rank eve < rank adam)
    (sourceLocation : formedIn eve)
    (adamOutside : ¬ formedIn adam)
    : (formedIn eve ∧ ¬ formedIn adam) ∧ ¬ (∀ x y, rank x < rank y → formedIn x → formedIn y) := by
  exact ⟨⟨sourceLocation,adamOutside⟩,fun all => adamOutside (all _ _ comparison sourceLocation)⟩

/-- ST I. 102.4, s. c. Genesis on placement. -/
theorem the_narrated_act_of_taking_and_placing_supports_two_locations_when_it_is_read_as_an_actual_transfer
    (Site : Type)
    (origin departure garden : Site)
    (move : Site → Site → Prop)
    (fromOrigin : origin = departure)
    (action : move departure garden)
    (transfer : ∀ x y, move x y → x ≠ y)
    : origin ≠ garden ∧ move origin garden := by
  subst origin
  exact ⟨transfer _ _ action,action⟩

/-- ST I. 102.4, co. What the transfer manifests. -/
theorem the_same_person_can_receive_an_incorruptible_condition_and_a_dwelling_suited_to_it_without_either_belonging_to_the_place_of_formation
    (Person : Type)
    (adam : Person)
    (obeys endowed preserved dissoluble madeOutside laterPlaced given native : Person → Prop)
    (obedience : obeys adam)
    (gift : endowed adam)
    (body : dissoluble adam)
    (protection : ∀ p, obeys p → endowed p → preserved p)
    (formed : madeOutside adam)
    (move : laterPlaced adam)
    (bestowal : ∀ p, laterPlaced p → given p)
    (origin : ∀ p, madeOutside p → ¬ native p)
    : (preserved adam ∧ dissoluble adam) ∧ (given adam ∧ ¬ native adam) ∧ ¬ (∀ p, preserved p → ¬ dissoluble p) := by
  have p := the_single_reply_to_the_first_two_objections_leaves_intrinsic_mortality_in_place_under_an_extrinsic_preservation Person adam obeys endowed preserved dissoluble obedience gift body protection
  have l := placement_after_creation_signifies_a_bestowed_good Person adam madeOutside laterPlaced given native formed move bestowal origin
  exact ⟨⟨p.1.2,p.1.1⟩,l,p.2⟩

/-- ST I. 102.4, co. The two transitions in the counterfactual history. -/
theorem the_two_transfers_from_formation_to_the_garden_and_from_the_garden_to_heaven_have_different_conditions
    (Site : Type)
    (outside garden heaven : Site)
    (atFirst laterIfBlessed : Site → Prop)
    (inGarden : atFirst garden)
    (notFinal : ¬ atFirst heaven)
    (translated : laterIfBlessed heaven)
    (source : outside ≠ garden)
    : (atFirst garden ∧ laterIfBlessed heaven) ∧ (outside ≠ garden ∧ garden ≠ heaven) ∧ ¬ (∀ s, laterIfBlessed s → atFirst s) := by
  exact ⟨⟨inGarden,translated⟩,⟨source,fun e => notFinal (e ▸ inGarden)⟩,fun all => notFinal (all _ translated)⟩

/-- ST I. 102.4, ad 1 The angel and its natural office. -/
theorem the_natural_fitness_of_the_angels_first_home_does_not_supply_the_missing_natural_fitness_premise_for_the_human_garden
    (Being : Type)
    (angel human : Being)
    (natural suitable createdThere : Being → Prop)
    (angelic : natural angel)
    (fit : ∀ x, natural x → suitable x ∧ createdThere x)
    (humanGift : suitable human ∧ ¬ createdThere human)
    : (suitable angel ∧ createdThere angel) ∧ ¬ natural human ∧ ¬ (∀ x, suitable x → createdThere x) := by
  exact ⟨fit _ angelic,fun h => humanGift.2 (fit _ h).2,fun all => humanGift.2 (all _ humanGift.1)⟩

/-- ST I. 102.4, ad 2 Why the reply about animals follows. -/
theorem generation_in_the_element_a_creature_needs_by_nature_leaves_room_for_a_distinct_place_suited_to_a_bestowed_condition
    (Being : Type)
    (fish human : Being)
    (native suitable formedThere : Being → Prop)
    (element : native fish)
    (nature : ∀ x, native x → suitable x ∧ formedThere x)
    (bestowed : suitable human ∧ ¬ formedThere human)
    : (suitable fish ∧ formedThere fish) ∧ ¬ native human ∧ ¬ (∀ x, suitable x → formedThere x) := by
  exact the_natural_fitness_of_the_angels_first_home_does_not_supply_the_missing_natural_fitness_premise_for_the_human_garden Being fish human native suitable formedThere element nature bestowed

/-- ST I. 102.4, ad 3 The place of the bodily source. -/
theorem the_location_of_the_person_from_whom_a_body_is_formed_explains_later_formation_in_the_garden_without_an_ordering_of_personal_rank
    (Person Site : Type)
    (adam eve child : Person)
    (garden : Site)
    (sourcePlace formed : Person → Site)
    (derives : Person → Person → Prop)
    (rib : derives eve adam)
    (descent : derives child adam)
    (location : sourcePlace adam = garden)
    (formation : ∀ p q, derives p q → formed p = sourcePlace q)
    : (formed eve = garden ∧ formed child = garden) ∧ formed eve = formed child := by
  have e := (formation _ _ rib).trans location
  have c := (formation _ _ descent).trans location
  exact ⟨⟨e,c⟩,e.trans c.symm⟩

end Aquinas.Prima
