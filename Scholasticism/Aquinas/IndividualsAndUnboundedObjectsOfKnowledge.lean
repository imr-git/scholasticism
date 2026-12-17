import Scholasticism.Aquinas.PossibilityPrivationAndTheirProperMeasure

namespace Aquinas.Prima

/-- ST I. 14.11, arg. 1 The contrast of sense and reason. -/
theorem divine_immateriality_excludes_singular_knowledge_only_if_the_human_limitation_increases_with_immateriality
    (Kind : Type)
    (human god : Kind)
    (moreImmaterial : Kind → Kind → Prop)
    (knowsSingulars : Kind → Prop)
    (comparison : moreImmaterial god human)
    (humanLimit : ¬ knowsSingulars human)
    (transfer : ∀ x y, moreImmaterial x y → ¬ knowsSingulars y → ¬ knowsSingulars x)
    : ¬ knowsSingulars god := transfer _ _ comparison humanLimit

/-- ST I. 14.11, arg. 2 Receiving a form with material conditions. -/
theorem the_sensible_mode_of_receiving_a_species_excludes_divine_knowledge_only_if_required_of_every_knower
    (Kind : Type)
    (god : Kind)
    (knowsIndividual materialReception : Kind → Prop)
    (generalization : ∀ x, knowsIndividual x → materialReception x)
    (immaterial : ¬ materialReception god)
    : ¬ knowsIndividual god := fun h => immaterial (generalization _ h)

/-- ST I. 14.11, arg. 3 The matter signaled by this individual. -/
theorem the_objection_from_prime_matter_requires_every_likeness_to_include_its_potential_mode
    (Kind : Type)
    (god : Kind)
    (knowsThisIndividual resemblesMatter sharesPotentialMode : Kind → Prop)
    (likeness : ∀ x, knowsThisIndividual x → resemblesMatter x)
    (transfer : ∀ x, resemblesMatter x → sharesPotentialMode x)
    (pure : ¬ sharesPotentialMode god)
    : ¬ knowsThisIndividual god := fun h => pure (transfer _ (likeness _ h))

/-- ST I. 14.11, s. c. Whose eyes see the way?. -/
theorem the_divine_gaze_in_aquinass_proverb_applies_to_each_particular_human_way
    (Person Kind : Type)
    (traveler : Person)
    (path : Kind)
    (wayOf : Kind → Person → Prop)
    (seenByGod : Kind → Prop)
    (concrete : wayOf path traveler)
    (quotedReading : ∀ r p, wayOf r p → seenByGod r)
    : ∃ r, wayOf r traveler ∧ seenByGod r := ⟨path,concrete,quotedReading _ _ concrete⟩

/-- ST I. 14.11, s. c. The two judgments in Proverbs. -/
theorem the_hebrew_proverb_distinguishes_self_assessment_from_the_lords_weighing_of_the_spirit
    (Person Kind : Type)
    (traveler : Person)
    (way spirit : Kind)
    (seesAsClean : Person → Kind → Prop)
    (weighs knows : Kind → Prop)
    (selfAssessment : seesAsClean traveler way)
    (divineWeighing : weighs spirit)
    (examination : ∀ x, weighs x → knows x)
    : seesAsClean traveler way ∧ knows spirit := ⟨selfAssessment,examination _ divineWeighing⟩

/-- ST I. 14.11, co. The consequence Aristotle draws for Empedocles. -/
theorem aristotles_objection_to_knowledge_by_like_exposes_the_absence_of_strife_in_the_empedoclean_god
    (Person Kind : Type)
    (divineSphere creature : Person)
    (strife : Kind)
    (hasElement knows : Person → Kind → Prop)
    (constitution : ¬ hasElement divineSphere strife)
    (likenessRule : ∀ x k, knows x k → hasElement x k)
    (creatureKnowledge : knows creature strife)
    : knows creature strife ∧ ¬ knows divineSphere strife := ⟨creatureKnowledge,fun h => constitution (likenessRule _ _ h)⟩

/-- ST I. 14.11, co. The eclipse and Sophroniscus’s son. -/
theorem shared_descriptions_do_not_by_themselves_identify_socrates_as_this_individual
    (Person Kind : Type)
    (first second : Person)
    (description : Person → Kind)
    (appliedTo previouslyIdentified : Person → Prop)
    (shared : description first = description second)
    (distinct : first ≠ second)
    (application : appliedTo first)
    (presupposition : ∀ x, appliedTo x → previouslyIdentified x)
    : ¬ (∀ x y, description x = description y → x = y) ∧ previouslyIdentified first := ⟨fun h => distinct (h _ _ shared),presupposition _ application⟩

/-- ST I. 14.11, co. What gives the first cause access to this individual. -/
theorem divine_causal_knowledge_reaches_both_the_common_form_and_this_individuals_matter
    (Person Kind : Type)
    (individual : Person)
    (singular : Person → Prop)
    (matter form : Person → Kind)
    (produces knows : Kind → Prop)
    (knowsIndividual : Person → Prop)
    (creation : ∀ x, singular x → produces (matter x) ∧ produces (form x))
    (knowledge : ∀ f, produces f → knows f)
    (individuation : ∀ x, knows (matter x) → knows (form x) → knowsIndividual x)
    (particular : singular individual)
    : knows (matter individual) ∧ knows (form individual) ∧ knowsIndividual individual := ⟨knowledge _ (creation _ particular).1,knowledge _ (creation _ particular).2,knowledge_of_singulars_through_individuating_principles Person Kind singular matter form produces knows knowsIndividual creation knowledge individuation individual particular⟩

/-- ST I. 14.11, ad 1 Abstraction and intrinsic immateriality. -/
theorem a_species_immaterial_in_itself_need_not_result_from_abstracting_away_individual_conditions
    (Kind : Type)
    (essence : Kind)
    (immaterial abstractedFromIndividual causesIndividualPrinciples : Kind → Prop)
    (nature : immaterial essence ∧ causesIndividualPrinciples essence)
    (intrinsicMode : ¬ abstractedFromIndividual essence)
    : causesIndividualPrinciples essence ∧ ¬ (∀ x, immaterial x → abstractedFromIndividual x) := ⟨nature.2,fun h => intrinsicMode (h _ nature.1)⟩

/-- ST I. 14.11, ad 2 Material conditions in the thing known. -/
theorem an_immaterial_mode_of_being_is_compatible_with_power_extending_to_material_things
    (Kind : Type)
    (form matter : Kind)
    (materiallyConditioned : Kind → Prop)
    (activeRange knownBy : Kind → Kind → Prop)
    (pure : ¬ materiallyConditioned form)
    (rangeRule : activeRange form matter)
    (knowledge : ∀ f x, activeRange f x → knownBy x f)
    : knownBy matter form ∧ ¬ materiallyConditioned form := ⟨knowledge _ _ rangeRule,pure⟩

/-- ST I. 14.11, ad 3 The respect in which matter bears a likeness. -/
theorem the_positive_being_of_matter_can_ground_a_likeness_even_where_potentiality_differs_from_pure_act
    (Kind : Type)
    (matter : Kind)
    (hasBeing likeInBeing likeAsPotency : Kind → Prop)
    (positive : hasBeing matter)
    (participation : ∀ x, hasBeing x → likeInBeing x)
    (potential : ¬ likeAsPotency matter)
    : likeInBeing matter ∧ ¬ likeAsPotency matter := ⟨participation _ positive,potential⟩

/-- ST I. 14.12, arg. 1 Why the next number stays outside. -/
theorem an_unbounded_series_exceeds_each_finite_stage_of_a_sequential_knower
    (stage : Nat)
    : ∃ n, stage < n ∧ ¬ n ≤ stage := ⟨stage+1,by omega,by omega⟩

/-- ST I. 14.12, arg. 2 An infinite series cannot be traversed. -/
theorem the_objection_rules_out_comprehension_by_requiring_a_completed_traversal
    (Kind : Type)
    (numbers : Kind)
    (comprehended completedTraversal : Kind → Prop)
    (successive : ∀ x, comprehended x → completedTraversal x)
    (infinity : ¬ completedTraversal numbers)
    : ¬ comprehended numbers := fun h => infinity (successive _ h)

/-- ST I. 14.12, arg. 3 Measuring the infinite. -/
theorem the_objection_infers_a_finite_numerical_measure_from_the_divine_measure_of_truth
    (Kind : Type)
    (numbers : Kind)
    (known measured numericallyBounded : Kind → Prop)
    (rule : ∀ x, known x → measured x)
    (quantitative : ∀ x, measured x → numericallyBounded x)
    (unlimited : ¬ numericallyBounded numbers)
    : ¬ known numbers := fun h => unlimited (quantitative _ (rule _ h))

/-- ST I. 14.12, s. c. Augustine on number without a last number. -/
theorem there_is_no_last_natural_number_even_when_each_number_is_within_the_range_of_knowledge
    (known : Nat → Prop)
    (reach : ∀ n, known n)
    : (¬ (∃ k : Nat, ∀ n, n ≤ k)) ∧ (∀ n, known n) := ⟨fun ⟨k,h⟩ => by have hk := h (k+1); omega,reach⟩

/-- ST I. 14.12, co. A known possible beyond every index. -/
theorem for_every_index_a_distinct_possible_remains_within_the_reach_of_simple_intelligence
    (Kind : Type)
    (itemAt : Nat → Kind)
    (possible known : Kind → Prop)
    (availability : ∀ n, possible (itemAt n))
    (knowledge : ∀ x, possible x → known x)
    (distinct : ∀ n m, n < m → itemAt n ≠ itemAt m)
    : ∀ n, (∃ m, n < m ∧ known (itemAt m) ∧ itemAt n ≠ itemAt m) := no_finite_bound_to_distinct_known_possibles Kind itemAt possible known availability knowledge distinct

/-- ST I. 14.12, co. An unbounded range of future actualities. -/
theorem endless_distinct_acts_of_an_abiding_rational_creature_give_unbounded_knowledge_by_vision
    (Person Kind : Type)
    (thought : Nat → Person)
    (timeOf : Nat → Kind)
    (actualAt : Person → Kind → Prop)
    (seen : Person → Prop)
    (enduring : ∀ n, actualAt (thought n) (timeOf n))
    (vision : ∀ x t, actualAt x t → seen x)
    (distinctActs : ∀ n m, n < m → thought n ≠ thought m)
    : ∀ n, (∃ m, n < m ∧ seen (thought m) ∧ thought n ≠ thought m) := fun n => ⟨n+1,by omega,vision _ _ (enduring _),distinctActs _ _ (by omega)⟩

/-- ST I. 14.12, ad 1 Enumeration and a single act of knowing. -/
theorem every_finite_list_of_indices_omits_a_larger_known_number
    (stages : List Nat)
    (known : Nat → Prop)
    (allKnown : ∀ n, known n)
    : ∃ n, (∀ d, d ∈ stages → d < n) ∧ known n := by
  induction stages with
  | nil => exact ⟨0,by simp,allKnown 0⟩
  | cons a xs ih =>
    obtain ⟨k,bound,_⟩ := ih
    refine ⟨Nat.max (a+1) k,?_,allKnown _⟩
    intro d atStage
    rcases List.mem_cons.mp atStage with eq | tail
    · subst d
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (bound _ tail) (Nat.le_max_right _ _)

/-- ST I. 14.12, ad 2 The two quantifier orders. -/
theorem adequacy_to_every_number_does_not_require_one_finite_bound_above_every_number

    : (∀ n : Nat, (∃ k, n ≤ k)) ∧ ¬ (∃ k : Nat, ∀ n, n ≤ k) := ⟨fun n => ⟨n,Nat.le_refl _⟩,fun ⟨k,h⟩ => by have hk := h (k+1); omega⟩

/-- ST I. 14.12, ad 3 Measure of number and measure by an exemplar. -/
theorem infinitely_many_instances_can_share_a_determinate_nature_without_a_bound_on_their_count
    (Kind : Type)
    (natureAt : Nat → Kind)
    (nature : Kind)
    (determinate : ∀ n, natureAt n = nature)
    : ∀ n, (∃ m, n < m ∧ natureAt m = natureAt n) := fun n => ⟨n+1,by omega,(determinate _).trans (determinate _).symm⟩

end Aquinas.Prima
