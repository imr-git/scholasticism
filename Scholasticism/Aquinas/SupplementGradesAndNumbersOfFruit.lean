import Scholasticism.Aquinas.SupplementCrownAndFruit

namespace Aquinas.Supplement

/-- ST Suppl. 96.3, arg. 1 The sun, moon and stars. -/
theorem a_gloss_covering_every_difference_in_brightness_has_a_wider_range_than_a_single_virtue_if_the_correspondence_is_exhaustive
    (Kind : Type)
    (other : Kind)
    (grade bearsFruit continence : Kind → Prop)
    (difference : grade other ∧ ¬ continence other)
    (comprehensive : ∀ k, grade k → bearsFruit k)
    : ∃ k, bearsFruit k ∧ ¬ continence k := ⟨other,comprehensive _ difference.1,difference.2⟩

/-- ST Suppl. 96.3, arg. 2 Fruit and fruition. -/
theorem the_etymological_appeal_to_fruition_would_make_fruit_common_if_the_two_words_had_one_extension
    (Kind : Type)
    (reachesEnd fruition fruit : Kind → Prop)
    (reward : ∀ k, reachesEnd k → fruition k)
    (sameExtent : ∀ k, fruition k → fruit k)
    : ∀ k, reachesEnd k → fruit k := fun k h => sameExtent _ (reward _ h)

/-- ST Suppl. 96.3, arg. 3 Wisdom 3.15 on good labors. -/
theorem measuring_fruit_by_difficulty_would_rank_fortitude_above_continence_on_the_objections_comparison
    (Kind : Type)
    (fortitude continence : Kind)
    (hardship fruit : Kind → Nat)
    (difficulty : hardship continence < hardship fortitude)
    (proportional : ∀ x y, hardship x < hardship y → fruit x < fruit y)
    : fruit continence < fruit fortitude := proportional _ _ difficulty

/-- ST Suppl. 96.3, arg. 4 Necessary and optional pleasures. -/
theorem the_necessity_of_food_would_rank_moderation_in_food_higher_if_necessity_determined_the_degree_of_restraint
    (Kind : Type)
    (food other : Kind)
    (necessity effort fruit : Kind → Nat)
    (need : necessity other < necessity food)
    (difficulty : ∀ x y, necessity x < necessity y → effort x < effort y)
    (measure : ∀ x y, effort x < effort y → fruit x < fruit y)
    : fruit other < fruit food := measure _ _ (difficulty _ _ need)

/-- ST Suppl. 96.3, arg. 5 The rest given by the end. -/
theorem defining_fruit_as_rest_in_the_final_end_would_favor_the_virtues_with_god_as_immediate_object
    (Kind : Type)
    (faith : Kind)
    (directEnd refresh fruit : Kind → Prop)
    (object : directEnd faith)
    (repose : ∀ k, directEnd k → refresh k)
    (reading : ∀ k, refresh k → fruit k)
    : fruit faith := reading _ (repose _ object)

/-- ST Suppl. 96.3, s. c. 1 The gloss on the good soil. -/
theorem the_three_cases_in_the_gloss_fall_within_the_general_class_of_continence
    (Kind : Type)
    (virgin widow married : Kind)
    (assigned continent : Kind → Prop)
    (list : ∀ k, assigned k → k = virgin ∨ k = widow ∨ k = married)
    (kinds : continent virgin ∧ continent widow ∧ continent married)
    : ∀ k, assigned k → continent k := fun k h => (list k h).elim (fun e => e ▸ kinds.1) (fun hw => hw.elim (fun e => e ▸ kinds.2.1) (fun e => e ▸ kinds.2.2))

/-- ST Suppl. 96.3, co. What the word produces in the agent. -/
theorem fruit_as_growth_in_spiritual_disposition_follows_the_authors_primary_ground_for_assigning_it_to_continence
    (Kind : Type)
    (continence : Kind)
    (frees cultivates fruitful : Kind → Prop)
    (virtue : frees continence)
    (seed : ∀ k, frees k → cultivates k)
    (harvest : ∀ k, cultivates k → fruitful k)
    : fruitful continence := harvest _ (seed _ virtue)

/-- ST Suppl. 96.3, ad 1 Fruit in the general sense. -/
theorem a_general_gloss_about_recompense_cannot_set_the_extension_of_the_narrow_reward
    (Kind : Type)
    (good : Kind)
    (general narrow : Kind → Prop)
    (exampleOfUse : general good ∧ ¬ narrow good)
    : ¬ (∀ k, general k → narrow k) := fun h => exampleOfUse.2 (h _ exampleOfUse.1)

/-- ST Suppl. 96.3, ad 2 Two distinct features of physical fruit. -/
theorem the_earlier_separation_of_general_and_technical_fruit_blocks_the_inference_from_fruition
    (Kind : Type)
    (sample : Kind)
    (broad narrow : Kind → Prop)
    (reward : broad sample)
    (technical : ¬ narrow sample)
    : ¬ (∀ k, broad k → narrow k) := a_broad_hundredfold_recompense_need_not_carry_the_narrow_technical_title_of_fruit _ _ _ _ reward technical

/-- ST Suppl. 96.3, ad 3 Labor as cultivation. -/
theorem the_yield_of_a_crop_depends_on_its_cultivation_and_need_not_be_ordered_by_fatigue
    (Kind : Type)
    (first second : Kind)
    (fatigue harvest : Kind → Nat)
    (greaterEffort : fatigue first < fatigue second)
    (yields : harvest second < harvest first)
    : ¬ (∀ x y, fatigue x < fatigue y → harvest x < harvest y) := fun h => (Nat.lt_asymm yields) (h _ _ greaterEffort)

/-- ST Suppl. 96.3, ad 4 Food and intensity. -/
theorem necessity_and_the_strength_of_a_pleasure_can_rank_two_activities_differently
    (Kind : Type)
    (food other : Kind)
    (necessity strength : Kind → Nat)
    (need : necessity other < necessity food)
    (vehemence : strength food < strength other)
    : ¬ (∀ x y, necessity x < necessity y → strength x < strength y) := fun h => (Nat.lt_asymm vehemence) (h _ _ need)

/-- ST Suppl. 96.3, ad 5 The scope of refreshment. -/
theorem the_seed_and_end_readings_do_not_transfer_every_predicate_of_refreshment_to_technical_fruit
    (Kind : Type)
    (fruition : Kind)
    (restsInEnd seedGrowth : Kind → Prop)
    (difference : restsInEnd fruition ∧ ¬ seedGrowth fruition)
    : ¬ (∀ k, restsInEnd k → seedGrowth k) := fun h => difference.2 (h _ difference.1)

/-- ST Suppl. 96.4, arg. 1 The twelve fruits in Galatians. -/
theorem twelve_and_three_cannot_both_be_the_cardinality_of_one_fixed_list
    (count : Nat)
    (pauline : count = 12)
    : count ≠ 3 := by omega

/-- ST Suppl. 96.4, arg. 2 Is every fruit a special reward?. -/
theorem a_classification_covering_every_saved_person_precludes_specialness_only_if_special_means_nonuniversal
    (Person : Type)
    (saved inThree hasFruit : Person → Prop)
    (division : ∀ p, saved p → inThree p)
    (goodness : ∀ p, inThree p → hasFruit p)
    : ¬ (∃ p, saved p ∧ ¬ hasFruit p) := fun ⟨p,h,no⟩ => no (goodness _ (division _ h))

/-- ST Suppl. 96.4, arg. 3 The numbers in the parable. -/
theorem thirty_sixty_and_one_hundred_form_neither_an_arithmetic_nor_a_geometric_progression

    : (60 - 30 : Nat) = 30 ∧ (100 - 60 : Nat) = 40 ∧ (60*60 : Nat) ≠ 30*100 ∧ (3*100 : Nat) = 5*60 := by decide

/-- ST Suppl. 96.4, arg. 4 Bede’s finger-counting images. -/
theorem a_mutable_convention_cannot_be_the_necessary_ground_of_a_permanent_signification_if_it_can_change_independently
    (Kind : Type)
    (first second : Kind)
    (gesture sense : Kind → Nat)
    (mutableSign : gesture first ≠ gesture second)
    (stable : sense first = sense second)
    : ¬ (∀ x y, sense x = sense y → gesture x = gesture y) := fun h => mutableSign (h _ _ stable)

/-- ST Suppl. 96.4, co. Numerical forms and their interpretation. -/
theorem the_three_assignments_have_the_stated_factorizations_and_six_equals_the_sum_of_its_proper_divisors

    : (30:Nat) = 3*10 ∧ (60:Nat) = 6*10 ∧ (100:Nat) = 10*10 ∧ (6:Nat) = 1+2+3 ∧ (∀ d : Nat, 0 < d → d < 6 → (d ∣ 6 ↔ d = 1 ∨ d = 2 ∨ d = 3)) := by
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  intro d pos h
  have casesD : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
  rcases casesD with h | h | h | h | h <;> subst d <;> decide

/-- ST Suppl. 96.4, ad 1 Paul and the parable. -/
theorem the_numerical_objection_fails_when_the_two_catalogues_count_different_kinds
    (Kind : Type)
    (spirit seed : Kind)
    (count : Kind → Nat)
    (galatians : count spirit = 12)
    (parable : count seed = 3)
    : spirit ≠ seed := fun h => by have eq := congrArg count h; omega

/-- ST Suppl. 96.4, ad 2 Two accounts of the recipients. -/
theorem common_accidental_rewards_and_last_moment_repentance_are_distinct_answers_to_the_distribution_objection
    (Person : Type)
    (penitent : Person)
    (saved practice fruit : Person → Prop)
    (conversion : saved penitent ∧ ¬ practice penitent)
    (title : ∀ p, fruit p → practice p)
    : saved penitent ∧ ¬ fruit penitent := ⟨conversion.1,fun h => conversion.2 (title _ h)⟩

/-- ST Suppl. 96.4, ad 3 A further arithmetic reading. -/
theorem the_second_increment_is_four_tens_while_the_first_step_doubles_without_a_common_ratio

    : (60:Nat) = 2*30 ∧ (100:Nat) = 60+4*10 ∧ (∀ n : Nat, n^3 ≠ 4) := by
  refine ⟨rfl,rfl,?_⟩
  intro n
  by_cases h : 2 ≤ n
  · have h8 : 8 ≤ n^3 := Nat.pow_le_pow_left h 3
    omega
  · have casesN : n = 0 ∨ n = 1 := by omega
    rcases casesN with rfl | rfl <;> decide

/-- ST Suppl. 96.4, ad 4 The hand and the convention. -/
theorem conventional_signs_can_preserve_an_order_of_natural_features
    (Kind : Type)
    (fingers : Kind → Nat)
    (convention : Nat → Nat)
    (preserves : ∀ x y, x < y → convention x < convention y)
    : ∀ a b, fingers a < fingers b → convention (fingers a) < convention (fingers b) := fun a b h => preserves _ _ h

end Aquinas.Supplement
