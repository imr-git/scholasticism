import Scholasticism.Aquinas.DifferentCapacitiesAndDifferentWaysOfAttainingAnEnd

namespace Aquinas.Prima

/-- ST I. 77.3, arg. 1 When something later can explain what came first. -/
theorem temporal_posteriority_and_externality_would_exclude_acts_and_objects_only_under_a_single_criterion_for_definition
    (Kind : Type)
    (act obj : Kind)
    (after external determines : Kind → Prop)
    (exercise : after act)
    (thing : external obj)
    (exclusion : ∀ x, determines x → ¬ after x ∧ ¬ external x)
    : ¬ determines act ∧ ¬ determines obj := by
  exact ⟨fun h => (exclusion _ h).1 exercise,fun h => (exclusion _ h).2 thing⟩

/-- ST I. 77.3, arg. 2 A single sense of contraries. -/
theorem white_and_black_sensed_by_one_power_rule_out_a_different_power_for_every_pair_of_contraries
    (Person Kind : Type)
    (sight taste : Person)
    (white black sweet bitter : Kind)
    (senses : Person → Kind → Prop)
    (opposed : Kind → Kind → Prop)
    (visual : senses sight white ∧ senses sight black)
    (gustatory : senses taste sweet ∧ senses taste bitter)
    (contraries : opposed white black ∧ opposed sweet bitter)
    : (∃ p x y, opposed x y ∧ senses p x ∧ senses p y) ∧ ¬ (∀ p x y, opposed x y → senses p x → ¬ senses p y) := by
  exact ⟨⟨taste,sweet,bitter,contraries.2,gustatory⟩,fun all => all _ _ _ contraries.1 visual.1 visual.2⟩

/-- ST I. 77.3, arg. 3 Something both known and desired. -/
theorem the_same_desired_and_known_thing_rules_out_unique_assignment_of_a_power_to_each_material_object
    (Person Kind : Type)
    (knower appetitive : Person)
    (thing : Kind)
    (reaches : Person → Kind → Prop)
    (knows : reaches knower thing)
    (desires : reaches appetitive thing)
    (different : knower ≠ appetitive)
    : (∃ x, reaches knower x ∧ reaches appetitive x) ∧ ¬ (∀ x p q, reaches p x → reaches q x → p = q) := by
  exact ⟨⟨thing,knows,desires⟩,fun all => different (all _ _ _ knows desires)⟩

/-- ST I. 77.3, arg. 4 Sight, hearing and the common sense. -/
theorem the_common_sense_refutes_a_rule_separating_colour_and_sound_at_every_level_of_sensation
    (Person Kind : Type)
    (sight hearing common : Person)
    (color sound : Kind)
    (reaches : Person → Kind → Prop)
    (specials : reaches sight color ∧ ¬ reaches sight sound ∧ reaches hearing sound)
    (commonSense : reaches common color ∧ reaches common sound)
    : (sight ≠ common ∧ sight ≠ hearing) ∧ ¬ (∀ p, reaches p color → ¬ reaches p sound) := by
  exact ⟨⟨fun e => specials.2.1 (e ▸ commonSense.2),fun e => specials.2.1 (e ▸ specials.2.2)⟩,fun all => all _ commonSense.1 commonSense.2⟩

/-- ST I. 77.3, s. c. Aristotle’s order of investigation. -/
theorem priority_of_objects_over_acts_and_of_acts_over_powers_gives_the_order_of_explanation_without_a_date_of_exercise
    (Kind : Type)
    (obj exercise faculty : Kind)
    (earlier : Kind → Kind → Prop)
    (objectFirst : earlier obj exercise)
    (actFirst : earlier exercise faculty)
    (transitive : ∀ x y z, earlier x y → earlier y z → earlier x z)
    (strict : ∀ x, ¬ earlier x x)
    : earlier obj faculty ∧ obj ≠ faculty ∧ exercise ≠ faculty := by
  have h := transitive _ _ _ objectFirst actFirst
  exact ⟨h,fun e => strict _ (e ▸ h),fun e => strict _ (e ▸ actFirst)⟩

/-- ST I. 77.3, co. An object as a principle of reception. -/
theorem the_passive_senses_of_color_and_sound_differ_by_the_proper_character_of_the_stimulus
    (Person Kind : Type)
    (sight hearing : Person)
    (color sound : Kind)
    (obj : Person → Kind)
    (available : Kind → Prop)
    (visual : obj sight = color)
    (auditory : obj hearing = sound)
    (different : color ≠ sound)
    (stimuli : available color ∧ available sound)
    : (sight ≠ hearing ∧ available (obj sight) ∧ available (obj hearing)) ∧ obj sight ≠ obj hearing := by
  have d := formal_objects_distinguish_sight_and_hearing Person Kind sight hearing color sound obj visual auditory different
  exact ⟨⟨d,visual ▸ stimuli.1,auditory ▸ stimuli.2⟩,fun eq => different (visual.symm.trans (eq.trans auditory))⟩

/-- ST I. 77.3, co. An object as a terminus. -/
theorem an_active_power_can_be_specified_by_the_end_of_growth_or_by_the_opposed_end_of_a_change
    (Person Kind : Type)
    (heating cooling : Person)
    (patient hot cold : Kind)
    (subject target : Person → Kind)
    (material : subject heating = patient ∧ subject cooling = patient)
    (termini : target heating = hot ∧ target cooling = cold)
    (different : hot ≠ cold)
    : (subject heating = subject cooling ∧ target heating ≠ target cooling) ∧ heating ≠ cooling := by
  have d := fun eq : target heating = target cooling => different (termini.1.symm.trans (eq.trans termini.2))
  exact ⟨⟨material.1.trans material.2.symm,d⟩,fun e => d (congrArg target e)⟩

/-- ST I. 77.3, co. What is incidental to being visible. -/
theorem different_sizes_and_acquired_skills_of_colored_subjects_need_not_specify_different_acts_of_sight
    (Person Kind : Type)
    (musician grammarian : Person)
    (visibleKind skill : Person → Kind)
    (sightOf : Person → Kind)
    (same : visibleKind musician = visibleKind grammarian)
    (different : skill musician ≠ skill grammarian)
    (criterion : ∀ x y, visibleKind x = visibleKind y → sightOf x = sightOf y)
    : (sightOf musician = sightOf grammarian ∧ skill musician ≠ skill grammarian) ∧ ¬ (∀ x y, skill x ≠ skill y → sightOf x ≠ sightOf y) := by
  have h := criterion _ _ same
  exact ⟨⟨h,different⟩,fun all => all _ _ different h⟩

/-- ST I. 77.3, ad 1 Two directions of priority. -/
theorem the_power_may_be_earlier_in_time_while_the_act_is_earlier_in_the_account_of_its_purpose
    (Kind : Type)
    (power act : Kind)
    (time explanation : Kind → Nat)
    (earlier : time power < time act)
    (definitionOrder : explanation act < explanation power)
    : (time power < time act ∧ explanation act < explanation power) ∧ ¬ (∀ x y, time x < time y → explanation x < explanation y) := by
  exact ⟨⟨earlier,definitionOrder⟩,fun all => Nat.lt_asymm definitionOrder (all _ _ earlier)⟩

/-- ST I. 77.3, ad 2 Color as the object common to contraries. -/
theorem white_and_black_have_one_formal_sensory_object_even_though_their_opposed_determinations_differ
    (Person Kind : Type)
    (white black : Person)
    (color : Kind)
    (aspect faculty : Person → Kind)
    (forms : aspect white = color ∧ aspect black = color)
    (opposition : white ≠ black)
    (proper : ∀ x y, aspect x = aspect y → faculty x = faculty y)
    : (white ≠ black ∧ faculty white = faculty black) ∧ ¬ (∀ x y, x ≠ y → faculty x ≠ faculty y) := by
  have h := proper _ _ (forms.1.trans forms.2.symm)
  exact ⟨⟨opposition,h⟩,fun all => all _ _ opposition h⟩

/-- ST I. 77.3, ad 3 One subject considered twice. -/
theorem knowing_a_thing_and_desiring_it_can_share_their_material_object_with_different_formal_aspects
    (Person Kind : Type)
    (knowledge desire : Person)
    (fruit : Kind)
    (material aspect : Person → Kind)
    (one : material knowledge = fruit ∧ material desire = fruit)
    (two : aspect knowledge ≠ aspect desire)
    : (material knowledge = material desire ∧ knowledge ≠ desire) ∧ ¬ (∀ x y, material x = material y → aspect x = aspect y) := by
  have h := one.1.trans one.2.symm
  exact ⟨⟨h,fun e => two (congrArg aspect e)⟩,fun all => two (all _ _ h)⟩

/-- ST I. 77.3, ad 4 Why a higher power can reach both objects. -/
theorem a_more_general_character_of_sensible_quality_can_take_color_and_sound_together_while_the_special_senses_distinguish_them
    (Person Kind : Type)
    (color sound : Person)
    (broader special : Person → Kind)
    (general : broader color = broader sound)
    (distinction : special color ≠ special sound)
    : (broader color = broader sound ∧ special color ≠ special sound) ∧ ¬ (∀ x y, broader x = broader y → special x = special y) := by
  exact ⟨⟨general,distinction⟩,fun all => distinction (all _ _ general)⟩

end Aquinas.Prima
