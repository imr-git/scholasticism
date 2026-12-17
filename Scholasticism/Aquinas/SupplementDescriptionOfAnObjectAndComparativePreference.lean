import Scholasticism.Aquinas.SupplementObjectsReasonsAndRegret

namespace Aquinas.Supplement

/-- ST Suppl. 98.3, arg. 1 Augustine on being as a good. -/
theorem the_natural_good_of_existence_excludes_a_contrary_preference_only_under_a_single_unqualified_order
    (existence absence : Nat)
    (preference : Nat → Nat)
    (natural : absence < existence)
    (preserves : ∀ x y, x < y → preference x < preference y)
    : preference absence < preference existence := preserves _ _ natural

/-- ST Suppl. 98.3, arg. 2 Augustine’s argument from eligibility. -/
theorem a_preference_requires_an_eligible_object_under_some_description
    (asSuchEligible asSuchPreferred : Prop)
    (absenceOfObject : ¬ asSuchEligible)
    (order : asSuchPreferred → asSuchEligible)
    : ¬ asSuchPreferred := fun h => absenceOfObject (order h)

/-- ST Suppl. 98.3, arg. 3 The loss of being. -/
theorem an_ordering_by_total_privation_of_being_yields_an_avoidance_ranking_under_that_criterion
    (partialLoss total : Nat)
    (avoided : Nat → Nat)
    (loss : partialLoss < total)
    (rule : ∀ x y, x < y → avoided x < avoided y)
    : avoided partialLoss < avoided total := rule _ _ loss

/-- ST Suppl. 98.3, s. c. 1 Revelation’s unfulfilled desire. -/
theorem a_desire_that_the_apocalyptic_text_describes_as_unfulfilled_is_distinct_from_actual_attainment
    (Person : Type)
    (person : Person)
    (desires attains : Person → Prop)
    (text : desires person ∧ ¬ attains person)
    : ¬ (∀ p, desires p → attains p) := fun h => text.2 (h _ text.1)

/-- ST Suppl. 98.3, s. c. 2 Sirach’s lament. -/
theorem the_argument_from_sirach_to_the_final_state_requires_a_monotonicity_assumption_about_a_reported_preference
    (first last : Nat)
    (reported : Nat → Prop)
    (degree : first ≤ last)
    (lament : reported first)
    (transfer : ∀ x y, x ≤ y → reported x → reported y)
    : reported last := transfer _ _ degree lament

/-- ST Suppl. 98.3, co. The same proposal under two descriptions. -/
theorem pure_privation_and_the_cessation_of_a_specific_condition_give_two_different_descriptions_to_deliberation
    (Kind : Type)
    (bare cessation : Kind)
    (appearsGood preferred : Kind → Prop)
    (descriptions : ¬ appearsGood bare ∧ appearsGood cessation)
    (choice : preferred cessation)
    (condition : ∀ k, preferred k → appearsGood k)
    : bare ≠ cessation ∧ ¬ preferred bare ∧ preferred cessation := ⟨fun h => descriptions.1 (h ▸ descriptions.2),fun h => descriptions.1 (condition _ h),choice⟩

/-- ST Suppl. 98.3, ad 1 How the reply reads Augustine. -/
theorem a_general_natural_appetite_does_not_prescribe_every_deliberative_comparison_made_under_further_descriptions
    (naturalAppetite modifiedState preferredAsEnd : Prop)
    (nature : naturalAppetite)
    (caseGiven : modifiedState ∧ ¬ preferredAsEnd)
    : naturalAppetite ∧ ¬ (modifiedState → preferredAsEnd) := ⟨nature,fun h => caseGiven.2 (h caseGiven.1)⟩

/-- ST Suppl. 98.3, ad 2 The reply to the eligibility premise. -/
theorem rejecting_privation_as_an_end_does_not_remove_the_reported_conditional_description
    (Person : Type)
    (person : Person)
    (prefersEndOfMisery prefersPrivation asMeans : Person → Prop)
    (reported : prefersEndOfMisery person)
    (description : ∀ p, prefersEndOfMisery p → asMeans p)
    (nature : ¬ prefersPrivation person)
    : asMeans person ∧ ¬ prefersPrivation person := a_preference_for_nonbeing_can_be_conditional_on_escaping_an_evil _ _ _ _ _ reported description nature

/-- ST Suppl. 98.3, ad 3 What is absent in each appraisal. -/
theorem two_evaluations_ordered_by_distinct_objects_can_return_opposite_comparisons
    (Kind : Type)
    (one two : Kind)
    (beingAssessment miseryAssessment : Kind → Nat)
    (first : beingAssessment one < beingAssessment two)
    (second : miseryAssessment two < miseryAssessment one)
    : ¬ (∀ k, beingAssessment k = miseryAssessment k) := by
  intro eq
  rw [eq one,eq two] at first
  exact (Nat.lt_asymm second) first

/-- ST Suppl. 98.4, arg. 1 The prayer for five brothers. -/
theorem the_rich_mans_plea_is_a_counterexample_to_a_universal_unqualified_wish_for_every_relatives_condemnation
    (Person : Type)
    (brother : Person)
    (wishesCondemnation : Person → Prop)
    (luke : ¬ wishesCondemnation brother)
    : ¬ (∀ p, wishesCondemnation p) := fun all => luke (all _)

/-- ST Suppl. 98.4, arg. 2 Continuity of a disordered affection. -/
theorem retaining_the_same_attachment_would_preclude_wishing_harm_only_if_it_preserved_friendship_to_the_person
    (Person : Type)
    (friend : Person)
    (attached loves wishesHarm : Person → Prop)
    (history : attached friend)
    (continues : ∀ p, attached p → loves p)
    (concern : ∀ p, loves p → ¬ wishesHarm p)
    : ¬ wishesHarm friend := concern _ (continues _ history)

/-- ST Suppl. 98.4, arg. 3 The cost of an increased company. -/
theorem rejecting_an_increase_in_ones_own_penalty_excludes_a_social_outcome_only_if_that_cost_decides_the_choice
    (many alone : Nat)
    (preferred : Nat → Prop)
    (cost : alone < many)
    (governs : ∀ x y, x < y → ¬ preferred y)
    : ¬ preferred many := governs _ _ cost

/-- ST Suppl. 98.4, s. c. 1 The comfort of company. -/
theorem the_gloss_on_isaiah_treats_company_as_a_good_under_one_description_of_the_choice
    (company consoling desiredAspect : Prop)
    (companions : company)
    (gloss : company → consoling)
    (motive : consoling → desiredAspect)
    : desiredAspect := motive (gloss companions)

/-- ST Suppl. 98.4, s. c. 2 Envy and comparison. -/
theorem envy_can_make_anothers_happiness_an_object_of_distress_without_changing_its_goodness_for_that_person
    (Person : Type)
    (observer : Person)
    (sees regardsAsRival distressed : Person → Prop)
    (knowledge : sees observer)
    (envy : regardsAsRival observer)
    (comparison : ∀ p, sees p → regardsAsRival p → distressed p)
    : distressed observer := envy_explains_why_anothers_good_can_be_apprehended_as_afflicting _ _ _ _ _ knowledge envy comparison

/-- ST Suppl. 98.4, co. The proposed universality of envy. -/
theorem universally_envying_others_goods_implies_the_claimed_wish_only_with_an_additional_motive_of_removal
    (Person : Type)
    (blessed envied grieved wishesLoss : Person → Prop)
    (universal : ∀ p, blessed p → envied p)
    (perception : ∀ p, envied p → grieved p)
    (motive : ∀ p, grieved p → wishesLoss p)
    : ∀ p, blessed p → wishesLoss p := fun p h => motive _ (perception _ (universal _ h))

/-- ST Suppl. 98.4, ad 1 Conditional ranking in the parable. -/
theorem a_conditional_preference_for_ones_relatives_can_coexist_with_a_different_first_choice_over_all_outcomes
    (allShare kinSpared othersOnly : Nat)
    (firstChoice : kinSpared < allShare)
    (conditionalChoice : othersOnly < kinSpared)
    : othersOnly < allShare ∧ othersOnly < kinSpared := ⟨Nat.lt_trans conditionalChoice firstChoice,conditionalChoice⟩

/-- ST Suppl. 98.4, ad 2 Ground and object of an attachment. -/
theorem retaining_the_ground_of_a_previous_attachment_does_not_preserve_every_friendship_that_arose_from_it
    (Kind : Type)
    (motive friend : Kind)
    (valued : Kind → Prop)
    (later : valued motive ∧ ¬ valued friend)
    : motive ≠ friend ∧ ¬ (∀ k, valued k) := ⟨fun h => later.2 (h ▸ later.1),fun all => later.2 (all _)⟩

/-- ST Suppl. 98.4, ad 3 Comparing the two motives. -/
theorem two_opposing_motives_allow_a_more_costly_social_outcome_to_be_ranked_higher
    (companyWeight addedCost base : Nat)
    (stronger : addedCost < companyWeight)
    : base + addedCost < base + companyWeight := Nat.add_lt_add_left stronger _

/-- ST Suppl. 98.5, arg. 1 Dionysius and the cause of goodness. -/
theorem the_good_as_universally_desirable_excludes_hatred_only_under_the_same_description_that_makes_it_desirable
    (Kind : Type)
    (god : Kind)
    (goodAsSuch lovable hatedAsSuch : Kind → Prop)
    (cause : goodAsSuch god)
    (dionysius : ∀ k, goodAsSuch k → lovable k)
    (opposite : ∀ k, lovable k → ¬ hatedAsSuch k)
    : ¬ hatedAsSuch god := opposite _ (dionysius _ cause)

/-- ST Suppl. 98.5, arg. 2 The proper description of the object. -/
theorem identity_with_goodness_excludes_hatred_of_it_precisely_as_goodness
    (Kind : Type)
    (god goodness : Kind)
    (hatedAsSuch : Kind → Prop)
    (identity : god = goodness)
    (exclusion : ¬ hatedAsSuch goodness)
    : ¬ hatedAsSuch god := fun h => exclusion (identity ▸ h)

/-- ST Suppl. 98.5, s. c. 1 The psalm’s description of hatred. -/
theorem the_psalms_attribution_of_hatred_rejects_universal_denial_at_the_level_of_its_ordinary_predication
    (Person : Type)
    (speaker : Person)
    (hates : Person → Prop)
    (psalm : hates speaker)
    : ¬ (∀ p, ¬ hates p) := fun all => all _ psalm

/-- ST Suppl. 98.5, co. Apprehending God in himself or through an effect. -/
theorem opposition_to_a_divine_effect_can_leave_goodness_itself_outside_the_object_of_hatred
    (Kind : Type)
    (adverseEffect goodness : Kind)
    (hated : Kind → Prop)
    (casesGiven : hated adverseEffect ∧ ¬ hated goodness)
    : adverseEffect ≠ goodness ∧ ¬ (∀ k, hated k) := opposition_to_a_divine_command_is_not_identical_with_opposition_to_goodness_as_such _ _ _ _ casesGiven

/-- ST Suppl. 98.5, ad 1 The natural scope of the Dionysian saying. -/
theorem natural_attraction_to_a_good_object_can_be_accompanied_by_a_deliberative_defect
    (Kind : Type)
    (choice : Kind)
    (natural particular ordered goodWill : Kind → Prop)
    (inclination : natural choice)
    (objectCase : particular choice)
    (aversion : ¬ ordered choice)
    (rule : ∀ k, goodWill k → ordered k)
    : natural choice ∧ ¬ goodWill choice := by
  obtain ⟨n,_,w⟩ := natural_goodness_of_inclination_and_failure_of_deliberate_order_to_the_end_can_coexist _ _ _ _ _ _ inclination objectCase aversion rule
  exact ⟨n,w⟩

/-- ST Suppl. 98.5, ad 2 The suppressed premise about vision. -/
theorem the_second_objections_inference_applies_to_vision_of_essence_under_its_own_condition
    (Person : Type)
    (person : Person)
    (seesEssence resistsEffect : Person → Prop)
    (caseGiven : ¬ seesEssence person ∧ resistsEffect person)
    : ¬ (∀ p, resistsEffect p → seesEssence p) := fun all => caseGiven.1 (all _ caseGiven.2)

end Aquinas.Supplement
