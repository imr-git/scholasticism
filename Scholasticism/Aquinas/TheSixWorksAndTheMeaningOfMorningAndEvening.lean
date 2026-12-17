import Scholasticism.Aquinas.TheLimitsOfNaturalJudgmentAndThePossibilityOfError

namespace Aquinas.Prima

/-- ST I. 58.6, arg. 1 Which feature of twilight is transferred. -/
theorem transferring_twilight_to_angelic_knowledge_as_an_admixture_of_error_would_exclude_both_names
    (Kind : Type)
    (insight : Kind)
    (matutinal vespertine erroneous : Kind → Prop)
    (purity : ¬ erroneous insight)
    (transfer : ∀ x, matutinal x ∨ vespertine x → erroneous x)
    : ¬ matutinal insight ∧ ¬ vespertine insight := by
  exact ⟨fun h => purity (transfer _ (Or.inl h)),fun h => purity (transfer _ (Or.inr h))⟩

/-- ST I. 58.6, arg. 2 The other parts of a day. -/
theorem a_complete_reproduction_of_the_daily_cycle_would_require_noon_and_night_as_well_as_its_two_named_boundaries
    (Kind : Type)
    (morning evening noon night : Kind)
    (used : Kind → Prop)
    (betweenPhases : Kind → Kind → Kind → Prop)
    (endpoints : used morning ∧ used evening)
    (course : betweenPhases morning noon evening ∧ betweenPhases evening night morning)
    (exhaustive : ∀ x y z, used x → used z → betweenPhases x y z → used y)
    : used noon ∧ used night := by
  exact ⟨exhaustive _ _ _ endpoints.1 endpoints.2 course.1,exhaustive _ _ _ endpoints.2 endpoints.1 course.2⟩

/-- ST I. 58.6, arg. 3 Three modes of being. -/
theorem three_ways_a_thing_is_present_require_three_classes_of_knowledge_only_if_the_classification_distinguishes_all_three
    (Person Kind : Type)
    (inWord inNature inMind : Person)
    (grouping : Person → Kind)
    (modes : inWord ≠ inNature ∧ inWord ≠ inMind ∧ inNature ≠ inMind)
    (separates : ∀ x y, grouping x = grouping y → x = y)
    : grouping inWord ≠ grouping inNature ∧ grouping inWord ≠ grouping inMind ∧ grouping inNature ≠ grouping inMind := by
  exact ⟨fun e => modes.1 (separates _ _ e),fun e => modes.2.1 (separates _ _ e),fun e => modes.2.2 (separates _ _ e)⟩

/-- ST I. 58.6, s. c. Augustine on a line in the dust. -/
theorem a_pattern_grasped_in_the_art_and_the_work_known_in_its_realization_can_yield_unequal_knowledge_of_one_created_object
    (Person Kind : Type)
    (work : Person)
    (pattern realization : Kind)
    (known : Person → Kind → Prop)
    (clarity : Person → Kind → Nat)
    (knowledge : known work pattern ∧ known work realization)
    (comparison : clarity work realization < clarity work pattern)
    : pattern ≠ realization ∧ ¬ (∀ p q, known work p → known work q → clarity work p = clarity work q) := by
  refine ⟨?_,fun same => (Nat.ne_of_lt comparison) (same _ _ knowledge.2 knowledge.1)⟩
  intro e
  subst realization
  omega

/-- ST I. 58.6, co. The chronology within Genesis. -/
theorem the_first_three_creation_days_precede_the_fourth_day_luminaries_and_so_cannot_require_the_already_created_sun_as_their_timekeeper
    (solar : Nat → Prop)
    (sunOnFourth : ∀ n, solar n → 4 ≤ n)
    : ¬ solar 1 ∧ ¬ solar 2 ∧ ¬ solar 3 := by
  exact ⟨fun h => by have k := sunOnFourth 1 h; omega,fun h => by have k := sunOnFourth 2 h; omega,fun h => by have k := sunOnFourth 3 h; omega⟩

/-- ST I. 58.6, co. One day repeated six times. -/
theorem one_day_of_angelic_knowledge_can_be_counted_six_times_from_the_six_works_presented_to_it
    (Kind : Type)
    (day : Kind)
    (underlyingDay : Nat → Kind)
    (interpretation : ∀ n, 1 ≤ n → n ≤ 6 → underlyingDay n = day)
    : underlyingDay 1 = underlyingDay 6 ∧ ¬ (∀ i j, underlyingDay i = underlyingDay j → i = j) := by
  have a := interpretation 1 (by decide) (by decide)
  have b := interpretation 6 (by decide) (by decide)
  have e := a.trans b.symm
  exact ⟨e,fun unique => (by decide : (1:Nat) ≠ 6) (unique 1 6 e)⟩

/-- ST I. 58.6, co. Source and terminus. -/
theorem the_same_creature_can_be_known_at_its_origin_in_the_word_and_at_the_terminus_of_its_created_being
    (Person Kind : Type)
    (work : Person)
    (word nature : Kind)
    (originates terminates morning evening : Person → Kind → Prop)
    (origin : originates work word)
    (effect : terminates work nature)
    (firstRule : ∀ x f, originates x f → morning x f)
    (lastRule : ∀ x f, terminates x f → evening x f)
    (respects : word ≠ nature)
    : ∃ x f g, morning x f ∧ evening x g ∧ f ≠ g := by
  have k := morning_and_evening_knowledge_of_one_creature Person Kind work word nature originates terminates morning evening origin effect firstRule lastRule
  exact ⟨work,word,nature,k.1,k.2,respects⟩

/-- ST I. 58.6, ad 1 The two comparisons in Augustine. -/
theorem intermediate_clarity_can_be_light_relative_to_ignorance_and_dark_relative_to_vision
    (ignorance natural vision : Nat)
    (knowledge : ignorance < natural)
    (perfection : natural < vision)
    : ignorance < vision ∧ natural ≠ ignorance ∧ natural ≠ vision := by omega

/-- ST I. 58.6, ad 2 Evening, praise and the following morning. -/
theorem a_single_return_to_the_creator_can_close_one_work_and_begin_attention_to_the_next_without_an_intervening_night
    (closeAt openAt : Nat → Nat)
    (n : Nat)
    (boundary : closeAt n = openAt (n + 1))
    : ¬ (∃ k, closeAt n < k ∧ k < openAt (n + 1)) := by
  rintro ⟨k,a,b⟩
  omega

/-- ST I. 58.6, ad 2 Two meanings proposed for noon. -/
theorem noon_can_be_included_as_an_interior_point_without_becoming_a_third_boundary_or_can_name_the_unbounded_divine_object_in_a_different_comparison
    (start noon finish : Nat)
    (boundedDivine : Prop)
    (inside : start < noon ∧ noon < finish)
    (eternal : ¬ boundedDivine)
    : (noon ≠ start ∧ noon ≠ finish) ∧ ¬ boundedDivine := by
  exact ⟨⟨(Nat.ne_of_lt inside.1).symm,Nat.ne_of_lt inside.2⟩,eternal⟩

/-- ST I. 58.6, ad 3 Why a third class is unnecessary. -/
theorem the_angelic_mind_and_the_external_effect_can_have_distinct_modes_of_being_while_belonging_to_the_same_created_class
    (Person Kind : Type)
    (mind nature : Person)
    (evening : Kind)
    (created : Person → Prop)
    (grouping : Person → Kind)
    (modes : created mind ∧ created nature ∧ mind ≠ nature)
    (rule : ∀ x, created x → grouping x = evening)
    : grouping mind = grouping nature ∧ ¬ (∀ x y, grouping x = grouping y → x = y) := by
  have e := (rule _ modes.1).trans (rule _ modes.2.1).symm
  exact ⟨e,fun injective => modes.2.2 (injective _ _ e)⟩

end Aquinas.Prima
