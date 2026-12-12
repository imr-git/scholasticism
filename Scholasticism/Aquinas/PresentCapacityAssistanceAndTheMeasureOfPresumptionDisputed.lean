import Scholasticism.Aquinas.ConfidenceSecurityAndTheExternalMeansOfGreatWorksDisputed

namespace Aquinas.PresentCapacityAssistanceAndTheMeasureOfPresumptionDisputed

/-- II-II.130.1, arg. 1. The objector applies the language of Philippians 3 to a definition of presumption as attempting what is above oneself. An inference to actual presumption requires equating progress toward a future capacity with immediate overreaching. -/
theorem pauls_striving_forward_would_count_as_presumption_only_if_aspiration_to_growth_exceeded_capacity_in_the_relevant_sense
    {A : Type}
    (seeksFurtherGrowth presumptuous : A → Prop)
    (striving : A)
    (philippians : seeksFurtherGrowth striving)
    (identification : ∀ a, seeksFurtherGrowth a → presumptuous a) :
    presumptuous striving := identification striving philippians

/-- II-II.130.1, arg. 2. The objection takes the divine as above the human, and Aristotle as urging the human person toward it. It therefore supplies a case of a commended object surpassing the agent. This does not by itself establish that the intended operation is beyond the agent’s capacity. -/
theorem aristotles_recommendation_to_seek_divine_things_does_not_by_itself_make_the_seeker_an_agent_of_divine_operations
    {A : Type}
    (objectAboveAgent commendable : A → Prop)
    (contemplation : A)
    (divineObject : objectAboveAgent contemplation)
    (aristotle : commendable contemplation) :
    ¬ (∀ a, objectAboveAgent a → ¬ commendable a) := fun h => h contemplation divineObject aristotle

/-- II-II.130.1, arg. 3. The objection notes Paul’s denial of sufficiency from oneself in 2 Corinthians 3. The inference would rule out even rightly thinking a good thought if every action beyond unaided power were illicit. -/
theorem the_argument_from_second_corinthians_requires_every_lack_of_unaided_sufficiency_to_exclude_a_licit_act
    {A : Type}
    (beyondUnaided licit : A → Prop)
    (goodThought : A)
    (paul : beyondUnaided goodThought)
    (blanket : ∀ a, beyondUnaided a → ¬ licit a) :
    ¬ licit goodThought := blanket goodThought paul

/-- II-II.130.1, s. c.. The contrary cites Sirach 37 and the gloss on the bad will. The answer gives an account of the disorder, taking an undertaking beyond the measure of the agent’s actual capacity. The argument states this normative premise explicitly. -/
theorem the_gloss_on_sirach_identifies_a_fault_in_claiming_an_undertaking_disproportioned_to_effective_capacity
    {A : Type}
    (exceedsCapacity fitsCapacity prudentUndertaking : A → Prop)
    (project : A)
    (excess : exceedsCapacity project)
    (limit : ∀ a, exceedsCapacity a → ¬ fitsCapacity a)
    (ruleOfMeasure : ∀ a, prudentUndertaking a → fitsCapacity a) :
    ¬ prudentUndertaking project := Aquinas.PresumptionAndCapacity.an_undertaking_outside_ones_power_fails_the_measure_of_capacity exceedsCapacity fitsCapacity prudentUndertaking project excess limit ruleOfMeasure

/-- II-II.130.1, ad 1. Aquinas invokes the distinction between active and passive potency to read Paul as aiming at continuing growth, without claiming immediate possession of perfected virtue. In the finite scale a future fitting task exceeds the present capacity but lies within the attainable later one. -/
theorem a_capacity_acquired_through_growth_can_exceed_the_capacity_one_can_exercise_now
    (now later task : Nat)
    (growth : now < task)
    (attainable : task ≤ later) :
    now < task ∧ ¬ later < task := ⟨growth,Nat.not_lt.mpr attainable⟩

/-- II-II.130.1, ad 2. Aquinas distinguishes intellectual and volitional union from performing divine operations. A humanly accessible act of contemplation directed to a divine object can fall outside the class of such operations. -/
theorem intellectual_union_with_a_divine_object_does_not_require_the_power_to_perform_what_is_proper_to_god
    {A : Type}
    (unitesByIntellect properDivineOperation : A → Prop)
    (contemplation : A)
    (participation : unitesByIntellect contemplation)
    (difference : ¬ properDivineOperation contemplation) :
    ¬ (∀ a, unitesByIntellect a → properDivineOperation a) := fun h => difference (h contemplation participation)

/-- II-II.130.1, ad 3. Aquinas applies Aristotle’s dictum about what one can do through others to a good act performed with divine assistance. The earlier argument on hope demonstrates the inference in the expressly qualified case where assistance is promised. It does not make every requested outcome promised. -/
theorem a_work_unattainable_by_unaided_power_can_be_a_fitting_object_when_fitting_help_is_available
    {G : Type}
    (withinHumanPower attainableWithDivineHelp promised fittingObject : G → Prop)
    (work : G)
    (limit : ¬ withinHumanPower work)
    (help : attainableWithDivineHelp work)
    (promise : promised work)
    (dueOrder : ∀ g, attainableWithDivineHelp g → promised g → fittingObject g) :
    ∃ g, fittingObject g ∧ ¬ withinHumanPower g := Aquinas.PresumptionAndRightExpectationDisputed.what_exceeds_human_power_can_still_be_a_fitting_object_of_the_hope_expressed_by_judith withinHumanPower attainableWithDivineHelp promised fittingObject work limit help promise dueOrder

/-- II-II.130.2, arg. 1. The objector refers to the earlier question on sins against the Holy Spirit and associates them with a different virtue. The exclusion follows only under an assumption that all presumption falls under that special description and that this opposition is exclusive. -/
theorem an_exclusive_connection_of_presumption_with_an_offense_against_the_spirit_would_exclude_the_wider_classification
    {A : Type}
    (presumptuous specialOffense opposedToMagnanimity : A → Prop)
    (act : A)
    (caseOfPresumption : presumptuous act)
    (universality : ∀ a, presumptuous a → specialOffense a)
    (exclusivity : ∀ a, specialOffense a → ¬ opposedToMagnanimity a) :
    ¬ opposedToMagnanimity act := exclusivity act (universality act caseOfPresumption)

/-- II-II.130.2, arg. 2. Smaller in absolute size can still be larger than the first agent's capacity. -/
theorem a_small_undertaking_can_exceed_one_agents_capacity_while_a_larger_one_fits_anothers :
    ∃ small large weak strong : Nat, small < large ∧ weak < small ∧ large ≤ strong :=
  Aquinas.PresumptionAndCapacity.a_smaller_undertaking_can_be_the_presumptuous_one

/-- II-II.130.2, arg. 3. The objection reads Aristotle’s account of reliance on fortune. A person setting a high value on an external possession may thereby lack the right estimate of virtue. The conclusion does not yet compare the undertaking with the person’s real capacity. -/
theorem judging_the_presumptuous_by_what_they_actually_value_may_reveal_a_deficiency_in_genuine_excellence
    {A : Type}
    (overratesFortune valuesExcellenceRightly : A → Prop)
    (judgmentCase : A)
    (appearance : overratesFortune judgmentCase)
    (mistakenGround : ∀ a, overratesFortune a → ¬ valuesExcellenceRightly a) :
    ¬ valuesExcellenceRightly judgmentCase := mistakenGround judgmentCase appearance

/-- II-II.130.2, s. c. An out-of-proportion claim need not be the greater of the two projects. -/
theorem aristotles_excess_is_relative_to_deserved_measure_even_when_the_external_object_is_not_the_largest :
    ∃ small large weak strong : Nat, weak < small ∧ small < large ∧ large ≤ strong := by
  obtain ⟨small,large,weak,strong,sizes,excess,fits⟩ :=
    Aquinas.PresumptionAndCapacity.a_smaller_undertaking_can_be_the_presumptuous_one
  exact ⟨small,large,weak,strong,excess,sizes,fits⟩

/-- II-II.130.2, ad 1. The reply limits the offense against the Spirit to disordered assurance that contemns divine justice. That religious description and the disproportion in the self-assessment can hold together. The earlier argument on presumptuous hope identifies why invoking divine power does not warrant every outcome. -/
theorem an_expectation_of_divine_mercy_can_be_disordered_by_what_is_expected_and_also_by_the_claim_made_for_oneself
    {G : Type}
    (claimed fittingToDivineOrder : G → Prop)
    (outcome : G)
    (claim : claimed outcome)
    (unsuitable : ¬ fittingToDivineOrder outcome) :
    ¬ (∀ g, claimed g → fittingToDivineOrder g) := Aquinas.PresumptionAndRightExpectationDisputed.a_claim_about_divine_aid_can_be_misplaced_even_when_the_divine_power_itself_is_not_limited claimed fittingToDivineOrder outcome claim unsuitable

/-- II-II.130.2, ad 2. Aquinas grants the hypothetical use of presumption for a slight disproportion. It would oppose proportion in the field of modest honors. The earlier article distinguishes that field from the specific matter of magnanimity. -/
theorem a_modest_honor_can_require_measure_even_though_the_habit_concerning_great_honors_has_different_matter
    {H : Type}
    (measured great belongsToMagnanimity : H → Prop)
    (modest : H)
    (order : measured modest)
    (ordinary : ¬ great modest)
    (properMatter : ∀ h, belongsToMagnanimity h → great h) :
    ∃ h, measured h ∧ ¬ belongsToMagnanimity h := Aquinas.MagnanimityAndHonor.moderation_about_an_ordinary_honor_falls_outside_the_specific_matter_of_magnanimity measured great belongsToMagnanimity modest order ordinary properMatter

/-- II-II.130.2, ad 3. The reply distinguishes errors about the degree of an actual capacity from errors about the kind of ground that would make one worthy. The formal example combines an inflated estimate of knowledge with the independent counterexample of wealth without virtue. Peter is Aquinas’s example of an undertaking genuinely great but then beyond the agent’s power. -/
theorem mistaking_the_quantity_of_a_real_gift_and_mistaking_fortune_for_moral_worth_are_different_errors_of_estimation
    {P : Type}
    (wealthy virtuous : P → Prop)
    (person : P)
    (actualKnowledge estimatedKnowledge : Nat)
    (overestimate : actualKnowledge < estimatedKnowledge)
    (fortune : wealthy person)
    (distinction : ¬ virtuous person) :
    actualKnowledge ≠ estimatedKnowledge ∧ ¬ (∀ p, wealthy p → virtuous p) := ⟨Nat.ne_of_lt overestimate,fun h => distinction (h person fortune)⟩

end Aquinas.PresentCapacityAssistanceAndTheMeasureOfPresumptionDisputed
