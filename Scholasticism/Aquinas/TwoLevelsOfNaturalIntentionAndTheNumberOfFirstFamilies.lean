import Scholasticism.Aquinas.TheNewbornsFeedingAndTheMeasureOfBodilyDevelopment

namespace Aquinas.Prima

/-- ST I. 99.2, arg. 1 The scope of the Aristotelian premise. -/
theorem an_outcome_outside_the_particular_agents_aim_does_not_thereby_fall_outside_what_is_intended_for_the_species
    (Outcome : Type)
    (female : Outcome)
    (particularAim needed priorProvision : Outcome → Prop)
    (individual : ¬ particularAim female)
    (speciesNeed : needed female)
    (institution : ∀ x, needed x → priorProvision x)
    : (priorProvision female ∧ ¬ particularAim female) ∧ ¬ (∀ x, priorProvision x → particularAim x) := by
  have h := what_is_unintended_by_a_particular_generator_can_still_be_required_for_the_continuance_of_the_species Outcome female particularAim needed priorProvision individual speciesNeed institution
  exact ⟨h.1,fun all => individual (all _ h.1.1)⟩

/-- ST I. 99.2, arg. 2 The concealed completeness premise. -/
theorem excluding_weakness_and_an_unsuitable_material_excludes_an_outcome_only_if_those_two_explanations_are_exhaustive
    (Case : Type)
    (birth : Case)
    (weak unready female : Case → Prop)
    (integrity : ¬ weak birth ∧ ¬ unready birth)
    (result : female birth)
    : ¬ (∀ b, female b → (weak b ∨ unready b)) ∧ ¬ (∀ b, ¬ weak b → ¬ unready b → ¬ female b) := by
  exact ⟨fun h => (h _ result).elim integrity.1 integrity.2,fun h => h _ integrity.1 integrity.2 result⟩

/-- ST I. 99.2, arg. 3 Could the first couple suffice?. -/
theorem the_sufficiency_of_one_permanent_pair_does_not_exclude_the_fitness_of_other_pairs
    (first descendants goal : Nat)
    (enough : goal ≤ first)
    (extra : 0 < descendants)
    : goal ≤ first + descendants ∧ first < first + descendants := by omega

/-- ST I. 99.2, s. c. From first formation to offspring. -/
theorem the_institution_named_by_genesis_yields_offspring_of_both_kinds_only_with_its_extension_to_natural_generation
    (Kind : Type)
    (male female : Kind)
    (formed born : Kind → Prop)
    (first : formed male ∧ formed female)
    (pattern : ∀ k, formed k → born k)
    (distinct : male ≠ female)
    : (born male ∧ born female) ∧ (∃ x y, born x ∧ born y ∧ x ≠ y) := by
  have m := pattern _ first.1
  have f := pattern _ first.2
  exact ⟨⟨m,f⟩,⟨male,female,m,f,distinct⟩⟩

/-- ST I. 99.2, co. Completeness in the whole community. -/
theorem the_completeness_of_human_nature_in_the_community_rules_out_an_exclusively_male_posterity
    (Kind : Type)
    (male female : Kind)
    (belongs born : Kind → Prop)
    (both : belongs male ∧ belongs female)
    (order : ∀ k, belongs k → born k)
    (distinct : female ≠ male)
    : (born male ∧ born female) ∧ ¬ (∀ k, born k → k = male) := by
  have h := the_ambit_of_generation_includes_both_sexes Kind male female belongs born both order
  exact ⟨h,fun all => distinct (all _ h.2)⟩

/-- ST I. 99.2, ad 1 Two senses of intended. -/
theorem the_two_predications_of_natural_intention_apply_different_standards_to_the_same_outcome
    (Respect Outcome : Type)
    (localAim speciesAim : Respect)
    (female : Outcome)
    (intended : Respect → Outcome → Prop)
    (particular : ¬ intended localAim female)
    (universal : intended speciesAim female)
    : localAim ≠ speciesAim ∧ ¬ (∀ r s x, intended r x ↔ intended s x) := by
  exact ⟨fun e => particular (e ▸ universal),fun all => particular ((all _ _ _).2 universal)⟩

/-- ST I. 99.2, ad 2 Aristotle’s comparison of winds. -/
theorem a_comparison_of_frequencies_between_two_winds_does_not_say_that_every_birth_under_either_wind_has_one_outcome
    (north south total : Nat)
    (comparison : south < north)
    (within : north < total)
    (some : 0 < south)
    : north < total ∧ 0 < south ∧ south < total ∧ ¬ (north = total ∧ south = 0) := by omega

/-- ST I. 99.2, ad 2 A second proposed alternative. -/
theorem the_hypothesis_of_bodily_obedience_supplies_a_distinct_possible_explanation_without_entailing_either_of_the_defects_in_the_objection
    (Case : Type)
    (possibleCase : Case)
    (bodilyObedience intended female weak unready : Case → Prop)
    (proposed : bodilyObedience possibleCase ∧ intended possibleCase)
    (hypothesis : ∀ c, bodilyObedience c → intended c → female c)
    (intact : ¬ weak possibleCase ∧ ¬ unready possibleCase)
    : (∃ c, female c ∧ ¬ weak c ∧ ¬ unready c) ∧ ¬ (∀ c, female c → (weak c ∨ unready c)) := by
  have f := hypothesis _ proposed.1 proposed.2
  have h := excluding_weakness_and_an_unsuitable_material_excludes_an_outcome_only_if_those_two_explanations_are_exhaustive Case possibleCase weak unready female intact f
  exact ⟨⟨possibleCase,f,intact⟩,h.1⟩

/-- ST I. 99.2, ad 3 From common participation to equal numbers. -/
theorem equal_numbers_follow_from_pairing_all_participants_once_while_the_mere_occurrence_of_both_groups_leaves_the_numbers_open
    (pairs men women : Nat)
    (leftCount : men = pairs)
    (rightCount : women = pairs)
    : men = women ∧ (∃ m w : Nat, 0 < m ∧ 0 < w ∧ m ≠ w) := by
  refine ⟨leftCount.trans rightCount.symm,1,2,?_,?_,?_⟩ <;> decide

end Aquinas.Prima
