import Scholasticism.Aquinas.TwoSensesOfContinenceAndTheWordingOfAmbrosesObjectionDisputed

namespace Aquinas.TheSubjectOfChoiceAndTwoCausesOfDifficultyDisputed

theorem proportion_to_the_matter_of_a_virtue_does_not_make_the_bearer_of_a_passion_the_bearer_of_the_virtue_that_resists_it :
    ¬ (∀ a b : Aquinas.ContinenceAndWill.Deliberation,
      a.seesReasonToResist = b.seesReasonToResist → a.contraryAppetite = b.contraryAppetite →
      a.choosesResistance = b.choosesResistance) := by
  obtain ⟨a,b,ra,rb,da,db,different⟩ := Aquinas.ContinenceAndWill.reason_and_appetite_can_agree_between_cases_while_choice_differs
  exact fun claim => different (claim a b (ra.trans rb.symm) (da.trans db.symm))

/-- II-II.155.3, arg. 2. The objection quotes Andronicus on appetite choosing against reason. The causal contribution of an attraction and the capacity exercising the choice are distinct relations in Aquinas’s answer. -/
theorem andronicuss_attribution_to_the_appetite_names_a_mover_without_identifying_the_immediate_subject_of_choice
    {F A : Type}
    (moves exercises : F → A → Prop)
    (appetite will : F)
    (choice : A)
    (influence : moves appetite choice)
    (elicitation : exercises will choice)
    (difference : appetite ≠ will) :
    ∃ f g, moves f choice ∧ exercises g choice ∧ f ≠ g := ⟨appetite,will,influence,elicitation,difference⟩

/-- II-II.155.3, arg. 3. The objection excludes the will because passions do not inhere in it. A power may regulate something whose subject is another power. A witnessed instance blocks that elimination. -/
theorem the_inference_by_elimination_needs_to_exclude_regulation_of_a_passion_located_in_another_power
    {F P : Type}
    (bears regulates : F → P → Prop)
    (will : F)
    (passion : P)
    (resistance : regulates will passion)
    (differentSubject : ¬ bears will passion) :
    ¬ (∀ f p, regulates f p → bears f p) := fun h => differentSubject (h will passion resistance)

/-- II-II.155.3, s. c.. The contrary invokes Aristotle on the persistence of disordered desire. If a habit that completely orders appetite would remove that desire, it cannot be such a habit in the person Aquinas describes. -/
theorem a_continent_persons_remaining_contrary_desire_is_evidence_against_locating_the_virtue_in_an_already_ordered_appetite
    {P : Type}
    (retainsContraryDesire appetiteOrderedInThisRespect : P → Prop)
    (person : P)
    (aristotle : retainsContraryDesire person)
    (removal : ∀ p, appetiteOrderedInThisRespect p → ¬ retainsContraryDesire p) :
    ¬ appetiteOrderedInThisRespect person := fun h => removal person h aristotle

/-- II-II.155.3, ad 1. Aquinas contrasts continence with temperance. A right choice can hold while appetite remains disordered, so resistance alone does not establish that sensation and desire themselves have the full disposition of temperance. -/
theorem resisting_a_passion_and_ordering_it_at_its_source_are_two_relations_to_the_same_matter
    {A : Type}
    (choosesRight ordered fullyTemperate : A → Prop)
    (caseAtIssue : A)
    (choice : choosesRight caseAtIssue)
    (opposed : ¬ ordered caseAtIssue)
    (completeness : ∀ a, fullyTemperate a → ordered a) :
    ∃ a, choosesRight a ∧ ¬ fullyTemperate a := Aquinas.ContinenceAndWill.temperance_adds_an_ordering_of_appetite_to_the_good_choice choosesRight ordered fullyTemperate caseAtIssue choice opposed completeness

/-- II-II.155.3, ad 2. Aquinas assigns the choice to the will in both the continent and incontinent person. The cases can have a single power as subject even while different considerations move it. -/
theorem the_will_can_remain_the_subject_of_choice_as_the_moving_consideration_varies_between_reason_and_appetite
    {A F : Type}
    (subject mover : A → F)
    (resistance yielding : A)
    (will reason appetite : F)
    (subjects : subject resistance = will ∧ subject yielding = will)
    (movers : mover resistance = reason ∧ mover yielding = appetite)
    (distinct : reason ≠ appetite) :
    subject resistance = subject yielding ∧ mover resistance ≠ mover yielding := ⟨subjects.1.trans subjects.2.symm,fun h => distinct (movers.1.symm.trans (h.trans movers.2))⟩

/-- II-II.155.3, ad 3. The reply identifies the will’s capacity for resistance in the presence of a passion that inheres in a different power. This is compatible with the will being the proper subject of the resistant choice. -/
theorem the_ability_of_the_will_to_resist_a_passion_does_not_require_the_passion_to_inhere_in_the_will
    {F P : Type}
    (bears resists : F → P → Prop)
    (appetite will : F)
    (passion : P)
    (location : bears appetite passion)
    (resistance : resists will passion)
    (distinct : ¬ bears will passion) :
    bears appetite passion ∧ resists will passion ∧ ¬ (∀ f p, resists f p → bears f p) := ⟨location,resistance,fun h => distinct (h will passion resistance)⟩

/-- II-II.155.4, arg. 1. The objection interprets a superlative about the continent soul as universal. An assessment within a class leaves open priorities outside that class, as in q.152 on the ranking of states. -/
theorem sirachs_language_of_incomparable_worth_requires_a_comparison_class_before_it_can_rank_all_virtues
    {V : Type}
    (firstInClass firstAbsolutely : V → Prop)
    (continence : V)
    (restricted : firstInClass continence)
    (otherGround : ¬ firstAbsolutely continence) :
    ¬ (∀ v, firstInClass v → firstAbsolutely v) := Aquinas.VirginityAndPurpose.preeminence_in_a_genus_does_not_entail_preeminence_among_all_virtues firstInClass firstAbsolutely continence restricted otherGround

/-- II-II.155.4, arg. 2. The objector cites 2 Timothy 2 on competing according to the rules. A necessary condition for a reward supplies no comparative rule that greater difficulty always produces a greater reward. -/
theorem pauls_necessary_condition_for_the_crown_is_not_yet_a_monotone_rule_ranking_every_struggle
    {A : Type}
    (lawfulCompetitor crowned : A → Prop)
    (greaterDifficulty greaterReward : A → A → Prop)
    (first second : A)
    (paul : ∀ a, crowned a → lawfulCompetitor a)
    (one : crowned first)
    (difficult : greaterDifficulty first second)
    (countercase : ¬ greaterReward first second) :
    lawfulCompetitor first ∧ ¬ (∀ a b, greaterDifficulty a b → greaterReward a b) := ⟨paul first one,fun h => countercase (h first second difficult)⟩

/-- II-II.155.4, arg. 3. The objection gives the will precedence over sensitive appetite and transfers that precedence to their habits. A distinction between ranking the faculties and ranking their integration shows what further premise would be needed. -/
theorem the_rank_of_the_immediate_faculty_does_not_alone_measure_the_extent_of_rational_order_in_the_whole_person
    {H : Type}
    (hasHigherImmediateFaculty betterIntegration : H → H → Prop)
    (first second : H)
    (faculties : hasHigherImmediateFaculty first second)
    (broader : ¬ betterIntegration first second) :
    ¬ (∀ a b, hasHigherImmediateFaculty a b → betterIntegration a b) := fun h => broader (h first second faculties)

theorem cicero_and_andronicuss_allied_classification_places_continence_in_a_different_relation_from_a_proper_species : Aquinas.PartsOfTemperance.relation .continence = .allied ∧ Aquinas.PartsOfTemperance.relation .chastity = .species := by decide

/-- II-II.155.4, ad 1. Aquinas offers two readings. The first compares forms of chastity. The second contrasts the continent person with the weight of gold and silver. Neither comparison covers all virtues merely because it covers its own stated domain. -/
theorem the_two_readings_of_sirach_restrict_the_superlative_to_a_genus_or_to_material_wealth
    {A : Type}
    (inEitherDomain isVirtue : A → Prop)
    (otherVirtue : A)
    (virtue : isVirtue otherVirtue)
    (outside : ¬ inEitherDomain otherVirtue) :
    ¬ (∀ a, isVirtue a → inEitherDomain a) := fun h => outside (h otherVirtue virtue)

theorem the_significance_of_difficulty_can_reverse_when_its_cause_changes_from_external_pressure_to_formation_by_charity :
    ∃ rank : Bool → Bool → Nat,
      rank false true > rank false false ∧ rank true false > rank true true := by
  exact ⟨(fun formed harder => if formed = harder then 0 else 1), by decide⟩

/-- II-II.155.4, ad 3. Aquinas grades the extent of the rational good in the two cases. Full temperance includes an ordering of appetite that need not yet be present in a person who chooses rightly under struggle. -/
theorem the_rational_good_reaches_further_when_the_sensory_appetite_as_well_as_the_will_accords_with_it
    {A : Type}
    (goodChoice sensoryOrder temperance : A → Prop)
    (resistance : A)
    (choice : goodChoice resistance)
    (conflict : ¬ sensoryOrder resistance)
    (fullness : ∀ a, temperance a → sensoryOrder a) :
    ∃ a, goodChoice a ∧ ¬ temperance a := Aquinas.ContinenceAndWill.temperance_adds_an_ordering_of_appetite_to_the_good_choice goodChoice sensoryOrder temperance resistance choice conflict fullness

end Aquinas.TheSubjectOfChoiceAndTwoCausesOfDifficultyDisputed
