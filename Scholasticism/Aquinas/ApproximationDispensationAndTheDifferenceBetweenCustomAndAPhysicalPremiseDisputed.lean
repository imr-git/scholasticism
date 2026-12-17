import Scholasticism.Aquinas.ThePaschalCalendarGregorysTitheAndTheMeaningOfAnEcclesiasticalFastDisputed

namespace Aquinas.ApproximationDispensationAndTheDifferenceBetweenCustomAndAPhysicalPremiseDisputed

/-- II-II.147.7, arg. 1. The objection reads Leviticus 23 on evening observance against the greater perfection ascribed to the New Testament. The calendrical inference requires the additional premise that the better state must fix the same or a later hour. -/
theorem the_excellence_of_a_later_covenant_requires_a_later_hour_only_under_a_rule_rank_ordering_hours_by_excellence
    {C : Type}
    (higher : C → C → Prop)
    (hour : C → Nat)
    (newer older : C)
    (covenants : higher newer older)
    (bridge : ∀ c d, higher c d → hour d ≤ hour c) :
    hour older ≤ hour newer := bridge newer older covenants

theorem inability_to_locate_an_exact_instant_defeats_an_hour_rule_only_if_it_demands_such_precision : ∃ left right center tolerance : Nat, left ≠ right ∧ left ≤ center + tolerance ∧ center ≤ left + tolerance ∧ right ≤ center + tolerance ∧ center ≤ right + tolerance := ⟨8,10,9,1,by decide⟩

/-- II-II.147.7, arg. 3. The objector cites Ethics 2 on how one quantity differs in its bearing on different persons. An ordinary case and an exceptional case can share a general rule yet differ in whether its full literal application is intended. -/
theorem a_person_relative_mean_conflicts_with_a_common_rule_only_if_the_rule_admits_no_particular_exception
    {P : Type}
    (withinGeneralClass withinLiteralRule : P → Prop)
    (usual exceptional : P)
    (ordinary : withinGeneralClass usual ∧ withinLiteralRule usual)
    (exceptionCase : withinGeneralClass exceptional ∧ ¬ withinLiteralRule exceptional) :
    (∃ p, withinGeneralClass p ∧ withinLiteralRule p) ∧ (∃ p, withinGeneralClass p ∧ ¬ withinLiteralRule p) := ⟨⟨usual,ordinary⟩,⟨exceptional,exceptionCase⟩⟩

/-- II-II.147.7, s. c.. The contrary adduces the order of the Lenten liturgical offices at Chalon. Aquinas’s body connects a period of waiting with the remembered hour of Christ’s death. Given both premises there is a common time with the two descriptions. -/
theorem the_citation_of_chalon_and_the_typology_of_the_passion_give_two_grounds_for_the_historical_hour
    {T : Type}
    (laterThanCustom commemoratesPassion : T → Prop)
    (hour : T)
    (discipline : laterThanCustom hour)
    (memory : commemoratesPassion hour) :
    ∃ t, laterThanCustom t ∧ commemoratesPassion t := Aquinas.FastingAndItsEnds.a_liturgical_hour_can_have_both_disciplinary_and_commemorative_grounds laterThanCustom commemoratesPassion hour discipline memory

/-- II-II.147.7, ad 1. The reply reads Romans 13 figurally. In this interpretation the former state and night form one pair, the newer state and day another. They need not prescribe an identical hour. The proof represents the typological distinction as Aquinas’s reading. -/
theorem the_night_and_day_typology_of_romans_thirteen_can_distinguish_the_commemorative_roles_of_two_hours
    {C T : Type}
    (represents : T → C)
    (night day : T)
    (ancient renewed : C)
    (old : represents night = ancient)
    (newState : represents day = renewed)
    (difference : ancient ≠ renewed) :
    night ≠ day := fun h => difference (old.symm.trans ((congrArg represents h).trans newState))

theorem a_rule_accepting_approximate_observation_does_not_require_its_admissible_times_to_coincide : ∃ l r c tol : Nat, l ≠ r ∧ l ≤ c + tol ∧ c ≤ l + tol ∧ r ≤ c + tol ∧ c ≤ r + tol :=
  inability_to_locate_an_exact_instant_defeats_an_hour_rule_only_if_it_demands_such_precision

/-- II-II.147.7, ad 3. The reply concedes that age, illness or another serious burden may justify dispensation or an alteration. The earlier principle about evident impediments applies to the individual case under the stated relation between burden and intention. -/
theorem an_individually_serious_burden_can_fall_outside_the_intended_literal_application_of_a_common_hour
    {P : Type}
    (graveBurden intended obliged : P → Prop)
    (individual : P)
    (burden : graveBurden individual)
    (intention : ∀ p, graveBurden p → ¬ intended p)
    (literal : ∀ p, obliged p → intended p) :
    ¬ obliged individual := Aquinas.FastingAndItsEnds.an_evident_exception_to_a_common_fast_can_fall_outside_the_lawgivers_intention graveBurden intended obliged individual burden intention literal

/-- II-II.147.8, arg. 1. The objection invokes Proverbs 20 and Ephesians 5 on wine. To pass from an assumed stronger inducement and a historical allowance to the allowance of another food requires a rule carrying the entire comparison across the legal classification. -/
theorem the_objection_from_wine_requires_the_rank_of_a_single_ascribed_effect_to_fix_every_legal_comparison
    {G : Type}
    (stronger : G → G → Prop)
    (restricted : G → Prop)
    (wine meat : G)
    (comparison : stronger wine meat)
    (allowed : ¬ restricted wine)
    (premise : ∀ x y, stronger x y → restricted y → restricted x) :
    ¬ restricted meat := fun h => allowed (premise wine meat comparison h)

/-- II-II.147.8, arg. 2. The objection gives kinds of fish enjoyed as much as meat. An instance of equal preference cannot determine a population-wide ranking when another person ranks the two differently. -/
theorem one_persons_equal_delight_in_two_foods_does_not_identify_every_persons_preferences
    {P G : Type}
    (enjoyment : P → G → Nat)
    (fish meat : G)
    (first second : P)
    (equalInOne : enjoyment first fish = enjoyment first meat)
    (unequalInOther : enjoyment second fish ≠ enjoyment second meat) :
    (∃ p, enjoyment p fish = enjoyment p meat) ∧ ¬ (∀ p, enjoyment p fish = enjoyment p meat) := ⟨⟨first,equalInOne⟩,fun h => unequalInOther (h second)⟩

/-- II-II.147.8, arg. 3. The objection infers the same legal treatment of eggs and dairy in Lent from their use on other fasts. The conclusion needs sameness of custom across the different occasions. -/
theorem permissions_for_some_observances_transfer_to_lent_only_under_an_assumption_of_uniform_custom
    {R : Type}
    (permitted : R → Prop)
    (elsewhere lent : R)
    (custom : permitted elsewhere)
    (uniform : ∀ x y, permitted x → permitted y) :
    permitted lent := uniform elsewhere lent custom

/-- II-II.147.8, s. c.. The contrary cites common practice. The body adds an historical physiological judgment on what the custom singled out. The formal result is conditional on that classification and on the legal selection rule. -/
theorem the_report_of_custom_and_the_further_empirical_rationale_for_its_selection_have_distinct_roles
    {G : Type}
    (historicallyJudgedEspeciallyAttractive restricted : G → Prop)
    (food : G)
    (medicalPremiseOfText : historicallyJudgedEspeciallyAttractive food)
    (selection : ∀ g, historicallyJudgedEspeciallyAttractive g → restricted g) :
    ∃ g, historicallyJudgedEspeciallyAttractive g ∧ restricted g := Aquinas.FastingAndItsEnds.the_historical_food_selection_depends_on_a_further_empirical_comparison historicallyJudgedEspeciallyAttractive restricted food medicalPremiseOfText selection

/-- II-II.147.8, ad 1. The reply distinguishes the duration of what Aquinas calls changes of heat, spirit and humor. His account of their particular physical effects is medieval. A countermodel shows that intensity and duration as abstract measures can order the pair differently. -/
theorem an_assumed_longer_duration_and_a_greater_initial_effect_can_rank_two_objects_differently
    {G : Type}
    (initialEffect duration : G → Nat)
    (first second : G)
    (strongerFirst : initialEffect second < initialEffect first)
    (longerSecond : duration first < duration second) :
    ¬ (∀ x y, initialEffect y < initialEffect x → duration y ≤ duration x) := fun h => Nat.not_le_of_lt longerSecond (h first second strongerFirst)

theorem a_majority_comparison_can_hold_even_in_the_presence_of_a_person_with_the_reverse_preference : ∃ (prefersFirst : Nat → Bool), prefersFirst 0 = true ∧ prefersFirst 1 = true ∧ prefersFirst 2 = false :=
  ⟨fun n => decide (n < 2),by decide⟩

theorem a_general_restriction_a_lenten_extension_and_a_diversity_of_local_customs_are_distinct_legal_scopes : ∃ (restricted : Bool → Bool → Bool → Bool), (∀ season region, restricted season region true = true) ∧ (∀ region, restricted true region false = true) ∧ restricted false false false = false ∧ restricted false true false = true :=
  ⟨fun season region core => core || season || region,by intro season region; rfl,by intro region; rfl,rfl,rfl⟩

end Aquinas.ApproximationDispensationAndTheDifferenceBetweenCustomAndAPhysicalPremiseDisputed
