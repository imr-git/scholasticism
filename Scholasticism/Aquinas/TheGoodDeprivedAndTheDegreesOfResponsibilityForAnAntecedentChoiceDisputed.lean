import Scholasticism.Aquinas.TheImpairedStateAndTheAntecedentKnowledgeThatChangesAttributionDisputed

namespace Aquinas.TheGoodDeprivedAndTheDegreesOfResponsibilityForAnAntecedentChoiceDisputed

/-- II-II.150.3, arg. 1. Chrysostom and a canonical text describe consequences of intoxication. The earlier comparison of gluttony applies to the inference from the number of further faults to the rank of the immediate object. -/
theorem the_claim_that_a_fault_fosters_many_others_cannot_settle_its_gravity_by_object
    {A : Type}
    (occasionsFaults gravestByObject : A → Prop)
    (intoxication : A)
    (effects : occasionsFaults intoxication)
    (limit : ¬ gravestByObject intoxication) :
    ¬ (∀ a, occasionsFaults a → gravestByObject a) := Aquinas.GluttonyAndMeasure.generating_further_faults_and_being_gravest_by_object_are_distinct occasionsFaults gravestByObject intoxication effects limit

/-- II-II.150.3, arg. 2. The objector identifies the evil of sin with negating the good of reason and takes impaired use as the strongest such negation. A comparison of the value of goods still needs to be supplied. -/
theorem removal_of_the_use_of_reason_yields_maximal_gravity_only_if_that_removal_exhausts_the_primary_comparison_of_goods
    {A : Type}
    (removesRationalUse gravestByObject : A → Prop)
    (loss : A)
    (impairment : removesRationalUse loss)
    (standard : ∀ a, removesRationalUse a → gravestByObject a) :
    gravestByObject loss := standard loss impairment

/-- II-II.150.3, arg. 3. The objector cites Ambrose’s account of when servitude entered human affairs and seeks a measure of guilt from punishment. Occurring within a causal sequence is not enough to identify the source of the particular penal judgment. -/
theorem the_objection_about_servitude_requires_the_narrated_curse_to_be_a_direct_penalty_for_the_drinking
    {A : Type}
    (occasioned directlyPunished : A → A → Prop)
    (drinking curse : A)
    (association : occasioned drinking curse)
    (limit : ¬ directlyPunished drinking curse) :
    ¬ (∀ x y, occasioned x y → directlyPunished x y) := fun h => limit (h drinking curse association)

/-- II-II.150.3, s. c.. The contrary cites Gregory’s claim about spiritual faults. Aquinas’s body uses the goodness of what a fault deprives and the priority of divine good to supply the comparison. -/
theorem the_ordering_of_divine_good_above_created_goods_yields_a_counterexample_to_maximality_by_immediate_object
    {A : Type}
    (deprivesHigher graverByObject : A → A → Prop)
    (offenseAgainstGod drunkenness : A)
    (premise : deprivesHigher offenseAgainstGod drunkenness)
    (measure : ∀ a b, deprivesHigher a b → graverByObject a b) :
    graverByObject offenseAgainstGod drunkenness := Aquinas.IntoxicationAndResponsibility.the_good_deprived_supplies_the_principle_of_comparison deprivesHigher graverByObject offenseAgainstGod drunkenness premise measure

theorem the_frequency_of_a_fault_and_its_gravity_can_rank_two_cases_oppositely : ∃ (frequency gravity : Bool → Nat), frequency false < frequency true ∧ gravity true < gravity false :=
  ⟨fun x => if x then 5 else 1,fun x => if x then 1 else 4,by decide⟩

/-- II-II.150.3, ad 2. The reply distinguishes temporarily removing a power’s exercise from doing something directly contrary to virtue. The exercise of reasoning can have a bad object. The formal counterexample separates exercising reason from acting virtuously. -/
theorem the_use_of_reason_can_have_a_bad_object_while_the_good_of_virtue_is_good_by_its_description
    {A : Type}
    (exercisesReason disordered virtuous : A → Prop)
    (misuse : A)
    (reason : exercisesReason misuse)
    (object : disordered misuse)
    (exclusion : ∀ a, disordered a → ¬ virtuous a) :
    ¬ (∀ a, exercisesReason a → virtuous a) := fun h => exclusion misuse object (h misuse reason)

/-- II-II.150.3, ad 3. The reply makes the father’s impaired state an occasion for Ham’s response and connects the curse on his posterity to that response. Genesis 9:25 names Canaan in Noah’s speech. The proved relation concerns narrative mediation rather than a moral norm licensing servitude. -/
theorem the_curse_in_genesis_nine_is_treated_as_mediated_by_another_act_in_aquinass_reply
    {A : Type}
    (providesOccasion interpretedAsGround : A → A → Prop)
    (drinking mockery curse : A)
    (episode : providesOccasion drinking mockery)
    (gloss : interpretedAsGround mockery curse)
    (distinct : drinking ≠ mockery) :
    ∃ middle, providesOccasion drinking middle ∧ interpretedAsGround middle curse ∧ drinking ≠ middle := ⟨mockery,episode,gloss,distinct⟩

theorem two_counts_of_fault_need_not_imply_that_each_individual_fault_is_graver_than_it_would_otherwise_have_been : ∃ prior later comparator : Nat, 0 < prior ∧ later < comparator ∧ comparator < prior + later := ⟨4,2,3,by decide⟩

/-- II-II.150.4, arg. 2. The objection presupposes that sin cannot excuse sin. The reply distinguishes whether the earlier act was culpable and whether the later state prevented rational control. The prior result supplies contrasting cases for the first question at equal present impairment. -/
theorem classifying_an_antecedent_choice_as_faulty_is_compatible_with_reduced_control_in_a_later_act
    {A : Type}
    (impaired culpablePrior : A → Prop)
    (unforeseen chosen : A)
    (states : impaired unforeseen ∧ impaired chosen)
    (contrast : ¬ culpablePrior unforeseen ∧ culpablePrior chosen) :
    (∃ a, impaired a ∧ ¬ culpablePrior a) ∧ (∃ a, impaired a ∧ culpablePrior a) := Aquinas.IntoxicationAndResponsibility.present_impairment_does_not_alone_settle_responsibility_for_its_consequences impaired culpablePrior unforeseen chosen states contrast

/-- II-II.150.4, arg. 3. The objector cites Ethics 7 to assimilate intoxication to concupiscence. Both can distract judgment, but one case can leave a person competent to deliberate where another does not. A shared general description cannot decide that difference. -/
theorem the_analogy_with_desire_requires_the_same_degree_of_interference_with_reason_in_both_cases
    {A : Type}
    (hinders fullyDisables : A → Prop)
    (ordinaryDesire totalImpairment : A)
    (first : hinders ordinaryDesire ∧ ¬ fullyDisables ordinaryDesire)
    (second : hinders totalImpairment ∧ fullyDisables totalImpairment) :
    (∃ a, hinders a ∧ ¬ fullyDisables a) ∧ (∃ a, hinders a ∧ fullyDisables a) := ⟨⟨ordinaryDesire,first⟩,⟨totalImpairment,second⟩⟩

/-- II-II.150.4, s. c.. The contrary cites Augustine on Lot. Aquinas leaves the prior innocence in the narrative qualified. Assuming that innocence and total impairment, the I–II.77 rule identifies the later act as involuntary. It does not determine the historical antecedent. -/
theorem augustines_reading_of_lot_supplies_a_conditional_case_for_the_earlier_rule_about_unwilled_total_loss_of_deliberation
    {A : Type}
    (unwilled totalLoss whollyInvoluntary voluntary culpable : A → Prop)
    (act : A)
    (conditionalOrigin : unwilled act)
    (total : totalLoss act)
    (effect : ∀ a, unwilled a → totalLoss a → whollyInvoluntary a)
    (control : ∀ a, whollyInvoluntary a → ¬ voluntary a)
    (attribution : ∀ a, culpable a → voluntary a) :
    ¬ culpable act := Aquinas.MoralWeakness.unwilled_total_loss_of_reason_excuses unwilled totalLoss whollyInvoluntary voluntary culpable act conditionalOrigin total effect control attribution

theorem an_aggregate_penalty_can_exceed_the_comparator_even_where_the_degree_assigned_to_the_later_act_is_less : ∃ prior later comparator : Nat, 0 < prior ∧ later < comparator ∧ comparator < prior + later := two_counts_of_fault_need_not_imply_that_each_individual_fault_is_graver_than_it_would_otherwise_have_been

/-- II-II.150.4, ad 2. The reply assigns mitigation to the resulting defect insofar as it reduces voluntary control. Fault in a prior decision can therefore coexist with a measure of mitigation in respect of a later act. -/
theorem mitigation_in_respect_of_a_subsequent_impairment_need_not_be_mitigation_in_respect_of_the_prior_choice
    {A : Type}
    (culpableOrigin mitigatedByImpairment : A → Prop)
    (earlier later : A)
    (source : culpableOrigin earlier)
    (subsequent : mitigatedByImpairment later)
    (distinction : earlier ≠ later) :
    ∃ x y, x ≠ y ∧ culpableOrigin x ∧ mitigatedByImpairment y := ⟨earlier,later,distinction,source,subsequent⟩

/-- II-II.150.4, ad 3. Aquinas distinguishes ordinary desire which may diminish responsibility from a complete loss of reason, and weakness from malice. The earlier argument on passion distinguishes pressure antecedent to choice and a subsequent expression of a choice. -/
theorem weakness_of_choice_and_the_deliberate_expression_of_a_settled_choice_can_have_different_moral_significance
    {A : Type}
    (diminishesControl manifestsChoice mitigates showsIntensity : A → Prop)
    (prior consequent : A)
    (passion : diminishesControl prior)
    (expression : manifestsChoice consequent)
    (control : ∀ a, diminishesControl a → mitigates a)
    (will : ∀ a, manifestsChoice a → showsIntensity a) :
    mitigates prior ∧ showsIntensity consequent := Aquinas.MoralWeakness.the_order_of_passion_to_choice_changes_its_significance diminishesControl manifestsChoice mitigates showsIntensity prior consequent passion expression control will

end Aquinas.TheGoodDeprivedAndTheDegreesOfResponsibilityForAnAntecedentChoiceDisputed
