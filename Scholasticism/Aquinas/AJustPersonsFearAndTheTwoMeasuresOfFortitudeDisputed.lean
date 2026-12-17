import Scholasticism.Aquinas.TheOrderOfFearConsentAndChoiceUnderPressureDisputed

namespace Aquinas.AJustPersonsFearAndTheTwoMeasuresOfFortitudeDisputed

/-- II-II.126.1, arg. 1. The objector reads Proverbs 28 as praising a just person’s confidence. A praiseworthy instance refutes the claim that every use of fearlessness amounts to sin. It does not establish the converse universal. -/
theorem the_proverb_about_the_confidence_of_the_just_yields_a_particular_case_of_praiseworthy_fearlessness
    {A : Type}
    (calledFearless commendable sinful : A → Prop)
    (confidence : A)
    (proverbs : calledFearless confidence ∧ commendable confidence)
    (opposition : ∀ a, commendable a → ¬ sinful a) :
    ¬ (∀ a, calledFearless a → sinful a) := fun h => opposition confidence proverbs.2 (h confidence proverbs.1)

/-- II-II.126.1, arg. 2. The objector reads Matthew 10 and Isaiah 51 as forbidding fear of what mortals can inflict. Extending the warning from the greatest bodily loss to all lesser ones presupposes that any reason to fear the lesser implies a reason to fear the greater in the same respect. -/
theorem extending_the_warnings_of_matthew_and_isaiah_to_all_human_losses_requires_a_rule_of_comparison
    {G : Type}
    (appropriatelyFeared : G → Prop)
    (greater lesser : G)
    (scripturalReading : ¬ appropriatelyFeared greater)
    (comparison : appropriatelyFeared lesser → appropriatelyFeared greater) :
    ¬ appropriatelyFeared lesser := fun h => scripturalReading (comparison h)

/-- II-II.126.1, arg. 3. The objection joins the dependence of fear on love to Augustine’s account of love of God. To exclude every fear concerning temporal loss requires taking the relative contempt of temporal goods as complete absence of love for them. -/
theorem the_argument_from_love_assumes_that_the_heavenly_city_requires_complete_absence_of_love_for_temporal_goods
    {P : Type}
    (lovesTemporal fearsTemporalLoss : P → Prop)
    (citizen : P)
    (restriction : ¬ lovesTemporal citizen)
    (source : ∀ p, fearsTemporalLoss p → lovesTemporal p) :
    ¬ fearsTemporalLoss citizen := fun h => restriction (source citizen h)

/-- II-II.126.1, s. c.. The contrary cites Luke 18 on the unjust judge. Under Aquinas’s interpretation of disregard for what should command respect, the earlier account of deficient appreciation identifies a failure of due fear. -/
theorem lukes_unjust_judge_supplies_a_counterexample_to_reading_all_absence_of_fear_as_virtuous
    {A : Type}
    (disregardsGood lacksDueFear virtuousFearlessness : A → Prop)
    (attitude : A)
    (misvaluation : disregardsGood attitude)
    (relation : ∀ a, disregardsGood a → lacksDueFear a)
    (criterion : ∀ a, virtuousFearlessness a → ¬ lacksDueFear a) :
    ¬ virtuousFearlessness attitude := Aquinas.FearlessnessAndMeasure.absence_of_fear_can_reflect_a_defective_appreciation_of_a_good disregardsGood lacksDueFear virtuousFearlessness attitude misvaluation relation criterion

/-- II-II.126.1, ad 1. Aquinas distinguishes fear that withdraws a person from good from the fear mentioned in Sirach 1. The two passages can be read together given a just person who has appropriate fear but lacks the displacing kind. -/
theorem the_confidence_in_proverbs_and_the_fear_in_sirach_can_be_predicated_of_one_just_person
    {P : Type}
    (resistsDisplacingFear possessesDueFear : P → Prop)
    (justPerson : P)
    (proverbs : resistsDisplacingFear justPerson)
    (sirach : possessesDueFear justPerson) :
    ¬ (∀ p, resistsDisplacingFear p → ¬ possessesDueFear p) := fun h => h justPerson proverbs sirach

/-- II-II.126.1, ad 2. Aquinas reads Proverbs 14 as allowing prudent concern for harm that would obstruct good works for oneself or others. A person who recognizes this danger and maintains justice refutes the claim that all concern for bodily harm displaces justice. -/
theorem concern_for_the_continuance_of_virtuous_activity_can_coexist_with_adherence_to_justice
    {P : Type}
    (fearsInterruption abandonsJustice : P → Prop)
    (person : P)
    (care : fearsInterruption person)
    (steadfast : ¬ abandonsJustice person) :
    ¬ (∀ p, fearsInterruption p → abandonsJustice p) := fun h => steadfast (h person care)

/-- II-II.126.1, ad 3. Aquinas reads Sirach 34 by reference to God as the end. Temporal goods can aid love of God as instruments, although an attachment that hinders that love calls for a different judgment. A concrete pair of uses distinguishes these relations. -/
theorem the_same_temporal_good_can_assist_the_final_end_in_one_use_and_impede_it_in_another
    {U : Type}
    (assistsEnd hindersEnd : U → Prop)
    (rightUse attachment : U)
    (service : assistsEnd rightUse)
    (obstacle : hindersEnd attachment)
    (distinctRoles : ∀ u, hindersEnd u → ¬ assistsEnd u) :
    assistsEnd rightUse ∧ rightUse ≠ attachment := ⟨service,fun h => distinctRoles attachment obstacle (h ▸ service)⟩

/-- II-II.126.2, arg. 1. The objector treats outward endurance or initiative as sufficient evidence of fortitude once fear is absent. The inference requires a rule identifying the outward act with its virtuous performance. -/
theorem the_objection_judges_the_habit_by_the_outward_act_without_testing_its_rational_measure
    {A : Type}
    (performsExteriorAct fromFortitude : A → Prop)
    (response : A)
    (appearance : performsExteriorAct response)
    (exteriorCriterion : ∀ a, performsExteriorAct a → fromFortitude a) :
    fromFortitude response := exteriorCriterion response appearance

/-- II-II.126.2, arg. 2. The objection sorts insufficient love, pride and foolishness by the virtues they oppose. Its inference needs the further rule that opposition through a cause excludes every different opposition arising from a fault’s own species. -/
theorem opposition_to_humility_in_the_cause_excludes_opposition_to_fortitude_only_under_an_exclusivity_rule
    {V : Type}
    (opposesHumilityByCause opposesFortitudeInItself : V → Prop)
    (fearlessness : V)
    (cause : opposesHumilityByCause fearlessness)
    (exclusive : ∀ v, opposesHumilityByCause v → ¬ opposesFortitudeInItself v) :
    ¬ opposesFortitudeInItself fearlessness := exclusive fearlessness cause

/-- II-II.126.2, arg. 3. The objector has already counted excess of fear and excess of daring. The argument against another opposed vice requires treating the two passions as though governed on a single scale with at most two distinct extremes. -/
theorem the_objection_assumes_there_is_just_one_pair_of_extremes_for_both_fear_and_daring
    {V : Type}
    (opposed : V → Prop)
    (timidity rashness fearlessness : V)
    (twoOnly : ∀ v, opposed v → v = timidity ∨ v = rashness)
    (separate : fearlessness ≠ timidity ∧ fearlessness ≠ rashness) :
    ¬ opposed fearlessness := fun h => (twoOnly fearlessness h).elim separate.1 separate.2

/-- II-II.126.2, s. c.. The contrary cites Ethics III. The answer explains that fortitude places fear under a measure susceptible to error in either direction. An instance at either extreme therefore fails the condition for a courageous act. -/
theorem aristotles_deficient_fear_falls_outside_the_same_rational_measure_as_excessive_fear
    {A : Type}
    (tooLittle tooMuch appropriate courageous : A → Prop)
    (act : A)
    (extreme : tooLittle act ∨ tooMuch act)
    (defect : ∀ a, tooLittle a → ¬ appropriate a)
    (excess : ∀ a, tooMuch a → ¬ appropriate a)
    (virtue : ∀ a, courageous a → appropriate a) :
    ¬ courageous act := Aquinas.FearlessnessAndMeasure.insufficient_fear_and_excessive_fear_both_fall_outside_fortitude tooLittle tooMuch appropriate courageous act extreme defect excess virtue

/-- II-II.126.2, ad 1. Aquinas insists that action must accord with reason in its particular matter. The earlier result on the circumstance-relative mean shows why one fixed quantity of fear cannot meet two different warranted measures. -/
theorem different_circumstances_can_require_different_measures_even_when_outward_endurance_looks_the_same
    {C M : Type}
    (due : C → M)
    (first second : C)
    (differentCircumstances : due first ≠ due second) :
    ¬ (∃ m, due first = m ∧ due second = m) := Aquinas.MoralVirtueMean.the_person_relative_mean_can_vary due first second differentCircumstances

/-- II-II.126.2, ad 2. Aquinas distinguishes the vice’s specification, a deficiency in due fear, from causes such as pride. A case can have both relations without making the virtue setting the mean identical with the virtue opposed by the cause. -/
theorem a_direct_defect_in_a_virtues_matter_is_compatible_with_another_defect_in_its_causes
    {V : Type}
    (defectiveInMatter causedByPride directlyOpposesFortitude opposedToHumilityByCause : V → Prop)
    (vice : V)
    (matter : defectiveInMatter vice)
    (origin : causedByPride vice)
    (directGround : ∀ v, defectiveInMatter v → directlyOpposesFortitude v)
    (indirectGround : ∀ v, causedByPride v → opposedToHumilityByCause v) :
    directlyOpposesFortitude vice ∧ opposedToHumilityByCause vice := ⟨directGround vice matter,indirectGround vice origin⟩

/-- II-II.126.2, ad 3. Two pairs of levels distinguish deficient fear from excessive daring. -/
theorem a_defect_of_fear_and_an_excess_of_daring_are_different_departures_from_two_measures :
    (∃ fear daring : Nat, fear < 1 ∧ daring = 1) ∧
    (∃ fear daring : Nat, fear = 1 ∧ 1 < daring) :=
  ⟨⟨0, 1, by decide, rfl⟩, ⟨1, 2, rfl, by decide⟩⟩

end Aquinas.AJustPersonsFearAndTheTwoMeasuresOfFortitudeDisputed
