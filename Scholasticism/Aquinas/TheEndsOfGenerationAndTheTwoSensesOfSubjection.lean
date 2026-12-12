import Scholasticism.Aquinas.ThePluralInvitationTheBreathAndTheFiveRepliesOnGenesis

namespace Aquinas.Prima

/-- ST I. 92.1, arg. 1 Two scopes of a supposed failure. -/
theorem what_is_unintended_by_a_particular_generator_can_still_be_required_for_the_continuance_of_the_species
    (Outcome : Type)
    (outcome : Outcome)
    (particularAim needed priorProvision : Outcome → Prop)
    (individual : ¬ particularAim outcome)
    (speciesNeed : needed outcome)
    (institution : ∀ x, needed x → priorProvision x)
    : (priorProvision outcome ∧ ¬ particularAim outcome) ∧ ¬ (∀ x, ¬ particularAim x → ¬ priorProvision x) := by
  have supplied := institution _ speciesNeed
  exact ⟨⟨supplied,individual⟩,fun every => every _ individual supplied⟩

/-- ST I. 92.1, arg. 2 Gregory and Augustine on different comparisons. -/
theorem the_rank_of_an_agent_relative_to_its_material_does_not_establish_a_difference_in_the_worth_of_two_persons
    (Person : Type)
    (first second : Person)
    (operational personal : Person → Nat)
    (roles : operational first < operational second)
    (equality : personal first = personal second)
    : ¬ (∀ x y, operational x < operational y → personal x < personal y) := by
  intro rule
  have strict := rule _ _ roles
  omega

/-- ST I. 92.1, arg. 3 An occasion anticipated in Genesis. -/
theorem foreseeing_one_misuse_of_a_created_good_does_not_make_every_course_in_which_it_is_available_a_misuse
    (Course : Type)
    (misuse faithful : Course)
    (available takenBadly : Course → Prop)
    (actual : available misuse ∧ takenBadly misuse)
    (other : available faithful ∧ ¬ takenBadly faithful)
    : misuse ≠ faithful ∧ ¬ (∀ c, available c → takenBadly c) := by
  exact ⟨fun eq => other.2 (eq ▸ actual.2),fun all => other.2 (all _ other.1)⟩

/-- ST I. 92.1, s. c. The promise in Genesis. -/
theorem providing_a_suitable_helper_excludes_a_condition_in_which_the_first_human_remains_alone
    (Person : Type)
    (adam : Person)
    (corresponding : Person → Person → Prop)
    (alone : Person → Prop)
    (gift : ∃ p, corresponding p adam)
    (solitude : ∀ x, alone x → (∀ p, ¬ corresponding p x))
    : ¬ alone adam ∧ (∃ p, corresponding p adam) := by
  obtain ⟨p,h⟩ := gift
  exact ⟨fun left => solitude _ left _ h,⟨p,h⟩⟩

/-- ST I. 92.1, co. The end of the help in Genesis. -/
theorem two_distinct_contributors_to_generation_can_share_that_task_while_each_still_has_an_operation_outside_it
    (Person Task : Type)
    (man woman : Person)
    (generation understanding : Task)
    (contributes : Person → Task → Prop)
    (shared : Task → Prop)
    (male : contributes man generation)
    (female : contributes woman generation)
    (distinct : man ≠ woman)
    (collaboration : ∀ t x y, contributes x t → contributes y t → x ≠ y → shared t)
    (intellectual : contributes woman understanding)
    (other : understanding ≠ generation)
    : shared generation ∧ (∃ t, contributes woman t ∧ t ≠ generation) ∧ ¬ (∀ t, contributes woman t → t = generation) := by
  have h := generation_as_a_shared_task_in_the_genesis_reading Person Task man woman generation contributes shared male female distinct collaboration
  exact ⟨h,⟨understanding,intellectual,other⟩,fun every => other (every _ intellectual)⟩

/-- ST I. 92.1, co. Three arrangements in the historical account. -/
theorem union_of_reproductive_powers_in_the_act_need_not_be_permanent_union_in_one_individual
    (Example Time : Type)
    (plant coupled externalSource : Example)
    (mating apart : Time)
    (joined : Example → Time → Prop)
    (always : ∀ t, joined plant t)
    (sometimes : joined coupled mating ∧ ¬ joined coupled apart)
    (outside : ∀ t, ¬ joined externalSource t)
    : (plant ≠ coupled ∧ coupled ≠ externalSource) ∧ mating ≠ apart ∧ ¬ (∀ x t, joined x t → (∀ s, joined x s)) := by
  exact ⟨⟨fun eq => sometimes.2 (eq ▸ always apart),fun eq => outside _ (eq ▸ sometimes.1)⟩,fun eq => sometimes.2 (eq ▸ sometimes.1),fun all => sometimes.2 (all _ _ sometimes.1 _)⟩

/-- ST I. 92.1, co. Cajetan tests the scope of the comparison. -/
theorem outperforming_a_spouse_on_a_household_task_does_not_determine_the_comparison_with_every_other_possible_helper
    (Person : Type)
    (wife husband other : Person)
    (ability : Person → Nat)
    (couple : ability husband < ability wife)
    (alternative : ability wife < ability other)
    : (ability husband < ability wife ∧ wife ≠ other) ∧ ¬ (∀ p, ability p ≤ ability wife) := by
  exact ⟨⟨couple,fun eq => (Nat.lt_irrefl _) (eq ▸ alternative)⟩,fun all => (Nat.not_le_of_lt alternative) (all _)⟩

/-- ST I. 92.1, ad 1 Particular and universal nature. -/
theorem the_end_of_the_species_and_the_goal_attributed_to_an_individual_generator_can_differ_under_a_single_divine_order
    (Outcome : Type)
    (male female : Outcome)
    (individualAim speciesAim divinelyIntended : Outcome → Prop)
    (own : individualAim male ∧ ¬ individualAim female)
    (reproduction : speciesAim male ∧ speciesAim female)
    (author : ∀ x, speciesAim x → divinelyIntended x)
    : (divinelyIntended male ∧ divinelyIntended female) ∧ male ≠ female ∧ ¬ (∀ x, divinelyIntended x → individualAim x) := by
  have f := author _ reproduction.2
  exact ⟨⟨author _ reproduction.1,f⟩,fun eq => own.2 (eq ▸ own.1),fun rule => own.2 (rule _ f)⟩

/-- ST I. 92.1, ad 2 Domestic government and the benefit of the subject. -/
theorem an_office_serving_the_subjects_good_does_not_meet_the_replies_criterion_for_servile_subjection
    (Office : Type)
    (civil : Office)
    (common guides servile privateOnly : Office → Prop)
    (community : guides civil)
    (benefit : common civil)
    (exclusive : ∀ x, common x → ¬ privateOnly x)
    (criterion : ∀ x, servile x → privateOnly x)
    : (guides civil ∧ ¬ servile civil) ∧ ¬ (∀ x, guides x → servile x) := by
  have h := government_for_a_common_good_need_not_be_servitude Office civil common guides servile privateOnly community benefit exclusive criterion
  exact ⟨h,fun all => h.2 (all _ h.1)⟩

/-- ST I. 92.1, ad 3 The cost of removing every occasion. -/
theorem removing_every_good_that_can_be_misused_can_also_remove_a_condition_needed_for_the_common_good
    (Good : Type)
    (gift : Good)
    (occasion needed retained : Good → Prop)
    (wholeIntact : Prop)
    (risk : occasion gift)
    (need : needed gift)
    (completeness : wholeIntact → (∀ g, needed g → retained g))
    : (∀ g, occasion g → ¬ retained g) → ¬ wholeIntact := by
  intro remove whole
  exact remove _ risk (completeness whole _ need)

end Aquinas.Prima
