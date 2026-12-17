import Scholasticism.Aquinas.TheMeasureOfSatisfactionAndThePreservationOfFreedom

namespace Aquinas.ThoseForWhomOneOffersAndTheTwoEffectsInReception

/-- III.79.7, arg. 1. The objection generalizes baptism’s restriction of its own sacramental effect to the baptized. The reply distinguishes the additional role of sacrifice. -/
theorem transferring_the_recipient_restriction_from_baptism_would_work_only_if_a_shared_sacramental_genus_exhausted_the_meals_roles
    {P : Type}
    (absent : P)
    (receives benefits : P → Prop)
    (absence : ¬ receives absent)
    (uniformRule : ∀ p, benefits p → receives p) :
    ¬ benefits absent := fun h => absence (uniformRule _ h)

/-- III.79.7, ad 1. Aquinas distinguishes two relations. An outsider to the set of current communicants can still be a person for whom the offering is made. -/
theorem the_rule_for_receiving_a_sacrament_can_hold_while_an_offering_is_made_on_behalf_of_someone_else
    {P : Type}
    (celebrant absent : P)
    (receives offeredFor : P → Prop)
    (recipient : receives celebrant)
    (intention : offeredFor absent)
    (absence : ¬ receives absent) :
    (∃ p, receives p) ∧ (∃ p, offeredFor p ∧ ¬ receives p) := Aquinas.Tertia.the_recipient_of_a_sacrament_and_the_beneficiary_of_an_offering_can_differ P celebrant absent receives offeredFor recipient intention absence

/-- III.79.7, arg. 2. The objection moves from an offering for someone else to the bestowal of grace and glory without any personal relation. The disputed bridge is the sufficiency of that external relation. -/
theorem benefit_from_anothers_offering_would_disregard_ones_own_disposition_only_if_being_named_in_the_offering_were_sufficient_for_every_benefit
    {P : Type}
    (absent : P)
    (offeredFor participates attains : P → Prop)
    (offering : offeredFor absent)
    (noParticipation : ¬ participates absent)
    (sufficient : ∀ p, offeredFor p → attains p) :
    attains absent ∧ ¬ participates absent := ⟨sufficient _ offering,noParticipation⟩

/-- III.79.7, ad 2. Aquinas assigns the effect to persons joined through faith and charity and compares it with the Passion’s fruit. Augustine’s statement to Renatus supplies the qualification about membership. -/
theorem an_offering_for_another_can_have_a_personal_disposition_condition_without_requiring_the_persons_current_communion
    {P : Type}
    (absent : P)
    (offeredFor receives joined benefits : P → Prop)
    (intention : offeredFor absent)
    (noCommunion : ¬ receives absent)
    (faithAndCharity : joined absent)
    (application : ∀ p, offeredFor p → joined p → benefits p) :
    (benefits absent ∧ ¬ receives absent) ∧ ¬ (∀ p, benefits p → receives p) := by
  have effect := application _ intention faithAndCharity
  exact ⟨⟨effect,noCommunion⟩,fun h => noCommunion (h _ effect)⟩

/-- III.79.7, arg. 3. The objection uses multiplication of cause. Its application requires the number of hosts or eaters at a single Mass to measure the number of distinct offerings. -/
theorem inferring_a_greater_effect_from_a_greater_count_of_hosts_requires_counting_hosts_as_independent_causes_of_the_effect_in_other_people
    {R : Type}
    (fewer more : R)
    (moreHosts moreOfferings largerBenefit : R → R → Prop)
    (count : moreHosts more fewer)
    (causalUnits : ∀ x y, moreHosts x y → moreOfferings x y)
    (effects : ∀ x y, moreOfferings x y → largerBenefit x y) :
    largerBenefit more fewer := effects _ _ (causalUnits _ _ count)

/-- III.79.7, ad 3. Aquinas distinguishes one sacrifice in one Mass from repetition of the offering at several Masses. The Lombard IV.11 argument about differing portions establishes why a difference of host count alone cannot imply a greater Christ as the gift. -/
theorem different_amounts_received_at_one_celebration_cannot_by_themselves_measure_the_whole_christ_received
    {P B : Type}
    (first second : P)
    (amount : P → Nat)
    (gift : P → B)
    (christ : B)
    (quantities : amount first ≠ amount second)
    (one : gift first = christ)
    (another : gift second = christ) :
    gift first = gift second ∧ ¬ (∀ p q, gift p = gift q → amount p = amount q) := Lombard.unequal_quantities_of_the_species_can_be_received_while_the_whole_body_remains_one_for_both_recipients first second amount gift christ quantities one another

/-- III.79.7, s. c.. The counterauthority refers to the prayer for others in the liturgy. The inference requires an account of why such prayer would be vain if no one so named could benefit. -/
theorem intercession_for_other_people_supports_a_possible_benefit_under_the_premise_that_the_intercession_has_a_purpose
    {P : Type}
    (absent : P)
    (named mayBenefit : P → Prop)
    (prayer : named absent)
    (nonVain : ∀ p, named p → mayBenefit p) :
    ∃ p, named p ∧ mayBenefit p := ⟨absent,prayer,nonVain _ prayer⟩

/-- III.79.7, co.. The prayers for those taking the gift and for those for whom it is offered have distinct extensions. The reading of the chalice words established at III.78.3 already permits both. -/
theorem the_canons_petition_for_receivers_and_its_commemoration_of_others_have_distinct_scopes_even_within_one_offering
    {P : Type}
    (recipient absent : P)
    (receives offeredFor : P → Prop)
    (communion : receives recipient)
    (included : offeredFor recipient)
    (others : offeredFor absent ∧ ¬ receives absent) :
    (∃ p, receives p ∧ offeredFor p) ∧ ¬ (∀ p, offeredFor p → receives p) := Aquinas.TheChaliceTheCovenantAndItsWitnesses.persons_for_whom_the_rite_is_offered_can_include_a_person_other_than_those_now_receiving recipient absent receives offeredFor communion included others

/-- III.79.8, arg. 1. Augustine’s warning permits distinguishing daily from deadly faults. The objection further assumes that habitual spiritual eating suffices for the complete actual delight. -/
theorem permitting_communion_with_daily_faults_would_preclude_all_impediment_only_if_every_spiritual_eater_received_every_effect
    {P : Type}
    (communicant : P)
    (spiritualEater fullEffect : P → Prop)
    (admitted : spiritualEater communicant)
    (everyEffect : ∀ p, spiritualEater p → fullEffect p) :
    fullEffect communicant := everyEffect _ admitted

/-- III.79.8, ad 1. Aquinas distinguishes receiving with the habit of charity from exercising its full act at the moment. The former disposes the recipient to the habitual effect even if actual delight is impeded. -/
theorem an_habitual_mode_of_spiritual_eating_need_not_include_the_actual_act_of_undistracted_reception
    {P : Type}
    (person : P)
    (habitual actual habitualEffect : P → Prop)
    (state : habitual person ∧ ¬ actual person)
    (effect : ∀ p, habitual p → habitualEffect p) :
    habitualEffect person ∧ ¬ (∀ p, habitualEffect p → actual p) := ⟨effect _ state.1,fun h => state.2 (h _ (effect _ state.1))⟩

/-- III.79.8, arg. 2. The objection argues from the Spirit’s flight from falsity in Wisdom 1 and the absence of such falsity in venial fault. It needs the baptismal condition to exhaust impediments to every eucharistic effect. -/
theorem limiting_the_obstacles_to_baptism_cannot_by_itself_exclude_an_obstacle_to_an_additional_eucharistic_effect
    {F : Type}
    (venial : F)
    (feigned blocksEffect : F → Prop)
    (noFeigning : ¬ feigned venial)
    (exhaustion : ∀ f, blocksEffect f → feigned f) :
    ¬ blocksEffect venial := fun h => noFeigning (exhaustion _ h)

/-- III.79.8, ad 2. The reply relates baptism to the first perfection of a form or habit. Eating also has an act of delight. A condition that leaves the first effect intact can obstruct the second. -/
theorem generation_of_a_standing_habit_and_the_actual_delight_of_eating_give_different_conditions_of_completion
    {E : Type}
    (habit delight : E)
    (impeded : E → Prop)
    (habitPersists : ¬ impeded habit)
    (distraction : impeded delight) :
    habit ≠ delight ∧ ¬ (∀ e, ¬ impeded e) := ⟨fun h => habitPersists (h.symm ▸ distraction),fun h => h _ distraction⟩

/-- III.79.8, arg. 3. The objector says what the cause removes cannot be an obstacle to the effect. Without a time index this conflates the previous fault with an act continuing during the reception. -/
theorem removal_of_past_faults_would_exclude_an_obstacle_from_current_distraction_only_if_the_removal_predicate_had_the_same_temporal_scope
    {F : Type}
    (fault : F)
    (removed blocks : F → Prop)
    (remedy : removed fault)
    (principle : ∀ f, removed f → ¬ blocks f) :
    ¬ blocks fault := principle _ remedy

/-- III.79.8, ad 3. The reply restricts the objection to faults already past. Two temporal cases can satisfy the restricted rule and give different verdicts on distraction. -/
theorem a_rule_removing_obstacles_from_earlier_faults_does_not_extend_automatically_to_a_current_fault_at_the_moment_of_reception
    {F : Type}
    (pastCase currentCase : F)
    (past blocks : F → Prop)
    (earlier : past pastCase)
    (remedy : ∀ f, past f → ¬ blocks f)
    (distraction : blocks currentCase) :
    ¬ blocks pastCase ∧ ¬ past currentCase ∧ pastCase ≠ currentCase := by
  have clear := remedy _ earlier
  exact ⟨clear,fun h => remedy _ h distraction,fun h => clear (h.symm ▸ distraction)⟩

/-- III.79.8, s. c.. The counterauthority invokes the fire of desire kindled by the coal and adds Aquinas’s premise that venial distraction impedes the act. This argument concerns the actual effect of fervent charity. -/
theorem damascenes_coal_image_requires_active_desire_for_the_illumination_it_describes
    {P : Type}
    (person : P)
    (unimpededDesire fullIllumination : P → Prop)
    (distraction : ¬ unimpededDesire person)
    (activeCondition : ∀ p, fullIllumination p → unimpededDesire p) :
    ¬ fullIllumination person := fun h => distraction (activeCondition _ h)

/-- III.79.8, co.. Aquinas grants full reception after prior venial faults if the person now approaches devoutly. Current distraction can hinder delight while growth in habitual grace still occurs. -/
theorem a_past_fault_and_a_current_distraction_can_yield_different_results_for_delight_even_with_growth_in_habitual_charity
    {P : Type}
    (recollected distracted : P)
    (grows delights : P → Prop)
    (growth : grows recollected ∧ grows distracted)
    (act : delights recollected ∧ ¬ delights distracted) :
    (grows distracted ∧ ¬ delights distracted) ∧ recollected ≠ distracted ∧ ¬ (∀ p, grows p → delights p) := ⟨⟨growth.2,act.2⟩,fun h => act.2 (h ▸ act.1),fun h => act.2 (h _ growth.2)⟩

end Aquinas.ThoseForWhomOneOffersAndTheTwoEffectsInReception
