import Scholasticism.Aquinas.WhereTheDescentIsPredicatedAndWhenItEnds

namespace Aquinas.WhoReceivesTheEffectsOfTheDescent

/-- III.52.5, arg. 1. Augustine says he has not found what the descent conferred on the just in Abraham’s bosom. Moving from the report of his inquiry to a denial of benefit would require every benefit to have been identified. The formal objection states that missing premise. -/
theorem absence_of_an_identified_benefit_is_weaker_than_the_absence_of_every_benefit
    {B : Type}
    (release : B)
    (identified conferred : B → Prop)
    (inquiry : ¬ identified release)
    (completeness : ∀ b, conferred b → identified b) :
    ¬ conferred release := fun h => inquiry (completeness _ h)

/-- III.52.5, ad 1. Aquinas returns to the context of Augustine’s words and to Abraham’s joy in John 8. Joy in hope can coexist with delay of vision. The benefit of granting vision therefore need not presuppose release from a sensible penalty. -/
theorem hope_and_exemption_from_sensory_pain_can_precede_actual_possession_of_glory
    {T : Type}
    (before after : T)
    (hopes enjoysVision suffersPain : T → Prop)
    (hope : hopes before)
    (rest : ¬ suffersPain before)
    (delay : ¬ enjoysVision before)
    (gift : enjoysVision after) :
    (hopes before ∧ ¬ suffersPain before) ∧ (enjoysVision after ∧ before ≠ after) := ⟨⟨hope,rest⟩,gift,fun same => delay (same.symm ▸ gift)⟩

/-- III.52.5, arg. 2. The objection recognizes the earlier fathers’ justification. It treats every continuing barrier as depending on remaining personal fault, which would suffice for their immediate release. -/
theorem prior_justification_would_exclude_detention_if_only_personal_fault_could_explain_it
    {P : Type}
    (patriarch : P)
    (personalFault detained : P → Prop)
    (justification : ¬ personalFault patriarch)
    (condition : ∀ p, detained p → personalFault p) :
    ¬ detained patriarch := fun h => justification (condition _ h)

/-- III.52.5, ad 2. The reply revisits the comparison of personal and inherited conditions in III.49.5 ad 1. The earlier theorem permits present faith and personal remission while a common impediment still excludes entry. The present case can then distinguish that intervening state from final access. -/
theorem personal_purification_of_the_fathers_can_precede_removal_of_the_inherited_barrier
    {P : Type}
    (patriarch : P)
    (faithful merits personallyClear commonBar enters : P → Prop)
    (faith : faithful patriarch)
    (title : ∀ p, faithful p → merits p ∧ personallyClear p)
    (barrier : commonBar patriarch)
    (access : ∀ p, enters p → ¬ commonBar p) :
    (merits patriarch ∧ personallyClear patriarch) ∧ ¬ enters patriarch := Aquinas.PriorLoveOpenedAccessAndTheGloryOfTheBody.a_just_person_can_have_a_title_through_faith_while_a_common_barrier_still_prevents_entry patriarch faithful merits personallyClear commonBar enters faith title barrier access

/-- III.52.5, arg. 3. The objector identifies the Passion as removing sin and posits it as the only condition of captivity. The conclusion requires the identification of that removal with its application at once. -/
theorem a_prior_removal_of_the_sole_cause_of_detention_would_already_end_detention
    {P : Type}
    (person : P)
    (impeded detained : P → Prop)
    (passion : ¬ impeded person)
    (cause : ∀ p, detained p → impeded p) :
    ¬ detained person := fun h => passion (cause _ h)

/-- III.52.5, ad 3. The author joins the death immediately to the descent of the soul. Its fruit can be given then, even while the fathers remain in the presence of Christ until he leaves. The preceding distinction of times rules out dating the exit to their first enjoyment. -/
theorem immediate_illumination_at_descent_does_not_advance_the_time_of_local_departure
    {T : Type}
    (entry later : T)
    (enjoysGlory departed : T → Prop)
    (gift : enjoysGlory entry)
    (remains : ¬ departed entry)
    (exitTime : departed later) :
    (enjoysGlory entry ∧ ¬ departed entry) ∧ entry ≠ later := Aquinas.WhereTheDescentIsPredicatedAndWhenItEnds.the_immediate_grant_of_glory_can_precede_a_later_local_departure entry later enjoysGlory departed gift remains exitTime

/-- III.52.5, s. c.. The sermon attributed to Augustine supplies two qualifications, justice and detention under the original bond. Instantiation for one father gives release without extending the quantifier to all who were below. -/
theorem the_passion_sermons_generalization_is_restricted_to_the_just_detained_under_the_inherited_bond
    {P : Type}
    (father : P)
    (just inheritedBond released : P → Prop)
    (sermon : ∀ p, just p → inheritedBond p → released p)
    (state : just father ∧ inheritedBond father) :
    ∃ p, just p ∧ released p := ⟨father,state.1,sermon _ state.1 state.2⟩

/-- III.52.6, arg. 1. Isaiah 24:22 announces a later visitation. Given the objector’s identification of the persons concerned, the inference to release requires that visiting be equivalent in effect to liberating. -/
theorem the_isaiah_visitation_implies_release_only_if_every_visitation_has_that_effect
    {P : Type}
    (person : P)
    (visited released : P → Prop)
    (isaiah : visited person)
    (interpretation : ∀ p, visited p → released p) :
    released person := interpretation _ isaiah

/-- III.52.6, ad 1. Aquinas offers both exposure of unbelief at the descent and a future visitation in judgment. A recipient visited for judgment without release rules out a universal inference from the verb to release. -/
theorem visitation_can_have_different_consequences_for_differently_disposed_recipients
    {P : Type}
    (person : P)
    (visited judged released : P → Prop)
    (visitation : visited person)
    (judgment : judged person)
    (condition : ∀ p, judged p → ¬ released p) :
    (visited person ∧ ¬ released person) ∧ ¬ (∀ p, visited p → released p) := by
  have remains := condition _ judgment
  exact ⟨⟨visitation,remains⟩,fun all => remains (all _ visitation)⟩

/-- III.52.6, arg. 2. The objection reads the gloss on Zechariah’s waterless pit as excluding every kind of mercy. Together with the premise that only the condemned lack all refreshment this identifies the prisoners with the condemned. -/
theorem the_unqualified_absence_of_every_mercy_would_locate_the_prisoners_only_under_the_objectors_defining_rule
    {P : Type}
    (captives : P)
    (noRefreshment damned : P → Prop)
    (gloss : noRefreshment captives)
    (exclusivity : ∀ p, noRefreshment p → damned p) :
    damned captives := exclusivity _ gloss

/-- III.52.6, ad 2. Aquinas takes the lack specified in the gloss as a lack of perfected freedom. The fathers can receive other favors while awaiting it. That counterinstance precludes inference from one missing mercy to the absence of every favor. -/
theorem lack_of_the_full_refreshment_of_release_does_not_exclude_other_mercies
    {P : Type}
    (father : P)
    (otherFavor perfectFreedom : P → Prop)
    (hope : otherFavor father)
    (delay : ¬ perfectFreedom father) :
    ¬ (∀ p, ¬ perfectFreedom p → ¬ otherFavor p) := fun rule => rule _ delay hope

/-- III.52.6, arg. 3. The objector takes the same divine power in both conditions and examples of release among every class during life. Transferring the result to a class after death requires a further transfer rule for recipient conditions. -/
theorem a_transfer_of_benefits_between_life_and_death_requires_comparable_recipient_states
    {C : Type}
    (classOfPersons : C)
    (releasedInLife releasedAfterDeath : C → Prop)
    (earthly : ∀ c, releasedInLife c)
    (uniform : ∀ c, releasedInLife c → releasedAfterDeath c) :
    releasedAfterDeath classOfPersons := uniform _ (earthly _)

/-- III.52.6, ad 3. Thomas locates the relevant difference in the recipients. He assumes a capacity for conversion during life and a fixed state after death. The same power can therefore be affirmed across the comparison without those capacities being equal. -/
theorem an_unchanged_agent_can_meet_a_recipient_with_a_changed_capacity_for_conversion
    {T : Type}
    (life after : T)
    (powerActive canConvert : T → Prop)
    (samePower : ∀ t, powerActive t)
    (earthly : canConvert life)
    (fixedState : ¬ canConvert after) :
    ((powerActive life ∧ canConvert life) ∧ powerActive after) ∧ ¬ (∀ t, powerActive t → canConvert t) := ⟨⟨⟨samePower _,earthly⟩,samePower _⟩,fun all => fixedState (all _ (samePower _))⟩

/-- III.52.6, s. c.. The gloss on Hosea 13 interprets the bite as partial release, extracting the elect and leaving the reprobate. A conclusion concerning the region of the latter follows given the stated restriction of its occupants. -/
theorem the_qualification_in_the_gloss_on_hosea_distinguishes_those_brought_out_from_those_left
    {P : Type}
    (below reprobate released : P → Prop)
    (gloss : ∀ p, reprobate p → ¬ released p)
    (occupants : ∀ p, below p → reprobate p) :
    ∀ p, below p → ¬ released p := fun p h => gloss p (occupants p h)

/-- III.52.7, arg. 1. The objection compares the fathers and children who died with original sin alone. A shared barrier guarantees the same outcome only under the further premise that no other conditions of participation differ. -/
theorem a_shared_inherited_barrier_would_entail_the_same_outcome_if_it_exhausted_every_condition
    {P : Type}
    (father child : P)
    (sharesBar released : P → Prop)
    (fathers : sharesBar father ∧ released father)
    (children : sharesBar child)
    (uniform : ∀ a b, sharesBar a → sharesBar b → released a → released b) :
    released child := uniform _ _ fathers.1 children fathers.2

/-- III.52.7, ad 1. Thomas states that the fathers were cleansed by faith and gives a different account of the children described in the question. Under his stated conditions, sharing a natural impediment does not force identical eligibility. The historical attribution of the second premise is essential. -/
theorem the_fathers_and_children_are_assigned_different_capacities_in_the_articles_historical_premises
    {P : Type}
    (father child : P)
    (sharesBar purified capable : P → Prop)
    (common : sharesBar father ∧ sharesBar child)
    (faith : purified father)
    (eligibility : ∀ p, purified p → capable p)
    (historical : ¬ capable child) :
    (sharesBar father ∧ capable father) ∧ ¬ (∀ p, sharesBar p → capable p) := ⟨⟨common.1,eligibility _ faith⟩,fun all => historical (all _ common.2)⟩

/-- III.52.7, arg. 2. The objection moves from the abundance of grace in Romans 5 to a particular child’s inclusion. The logical addition is set inclusion. Numerical abundance alone would not identify this individual as a member of the second group. -/
theorem an_inclusive_reading_of_the_many_in_romans_would_extend_the_result_to_every_one_in_the_first_group
    {P : Type}
    (child : P)
    (inAdam sharesGrace : P → Prop)
    (inherited : inAdam child)
    (inclusion : ∀ p, inAdam p → sharesGrace p) :
    sharesGrace child := inclusion _ inherited

/-- III.52.7, ad 2. Aquinas reads plures absolutely, referring to many recipients, and distinguishes natural descent from spiritual regeneration. Two nonempty groups can lack inclusion. This reduced set model isolates the membership inference without assigning a numerical census or reproducing his verdict about any actual child. -/
theorem a_claim_about_many_in_each_group_does_not_identify_members_of_the_two_groups
    {P : Type}
    (one other : P)
    (inAdam regenerated : P → Prop)
    (first : inAdam one)
    (second : regenerated other)
    (difference : ¬ regenerated one) :
    ((∃ p, inAdam p) ∧ (∃ p, regenerated p)) ∧ ¬ (∀ p, inAdam p → regenerated p) := ⟨⟨⟨one,first⟩,⟨other,second⟩⟩,fun all => difference (all _ first)⟩

/-- III.52.7, arg. 3. The objection infers from the efficacy of baptism for a child to the efficacy of descent. Identifying the Passion as the source for both still requires a premise that the two modes have interchangeable conditions. -/
theorem a_common_source_for_two_applications_would_imply_identical_beneficiaries_only_with_a_transfer_rule
    {P M : Type}
    (child : P)
    (baptism descent : M)
    (sameSource : M → M → Prop)
    (benefits : M → P → Prop)
    (source : sameSource baptism descent)
    (rite : benefits baptism child)
    (transfer : ∀ a b p, sameSource a b → benefits a p → benefits b p) :
    benefits descent child := transfer _ _ _ source rite

/-- III.52.7, ad 3. Aquinas assigns baptism to life and descent to a state after death. His argument additionally assumes that the relevant transition is possible in the former and unavailable in the latter. Distinguishing conditions exposes what is needed beyond identity of the source. -/
theorem different_times_for_baptism_and_descent_do_not_share_the_same_premise_about_transition_to_grace
    {T : Type}
    (life after : T)
    (transition occurs : T → Prop)
    (living : transition life)
    (historical : ¬ transition after)
    (necessary : ∀ t, occurs t → transition t) :
    transition life ∧ ¬ occurs after := ⟨living,fun h => historical (necessary _ h)⟩

/-- III.52.7, s. c.. Thomas invokes Romans 3:25 on faith, then gives a separate premise about the absence of participation for a child in the class specified. Revealed testimony about faith does not itself establish the individual historical premise. -/
theorem romans_three_requires_an_additional_premise_about_the_childs_participation_for_the_medieval_conclusion
    {P : Type}
    (child : P)
    (participates receives : P → Prop)
    (romans : ∀ p, receives p → participates p)
    (historical : ¬ participates child) :
    ¬ receives child := fun h => historical (romans _ h)

/-- III.52.8, arg. 1. The objection uses the remaining class of sufferers after excluding the definitively condemned. Under a disjunction of purgation and final condemnation, a released sufferer must belong to the former class. The inference supplies an existential conclusion only. -/
theorem augustines_assertion_that_some_sufferers_benefited_does_not_settle_whether_all_were_released
    {P : Type}
    (person : P)
    (purged condemned released : P → Prop)
    (alternatives : purged person ∨ condemned person)
    (benefit : released person)
    (excluded : ∀ p, condemned p → ¬ released p) :
    ∃ p, purged p ∧ released p := ⟨person,alternatives.resolve_right (fun h => excluded _ h benefit),benefit⟩

/-- III.52.8, ad 1. Augustine expressly leaves all versus some unresolved. Aquinas suggests prior purification or a disposition acquired during life as conditions. A benefit in a qualified individual coexists logically with a different outcome in one still lacking the condition. -/
theorem a_benefit_conferred_on_some_of_those_undergoing_purification_does_not_establish_universal_release
    {P : Type}
    (one other : P)
    (ready released : P → Prop)
    (prepared : ready one)
    (gift : ∀ p, ready p → released p)
    (continues : ¬ ready other)
    (required : ∀ p, released p → ready p) :
    (∃ p, released p) ∧ ¬ (∀ p, released p) := ⟨⟨one,gift _ prepared⟩,fun all => continues (required _ (all _))⟩

/-- III.52.8, arg. 2. The objector compares Christ’s own presence with the sacraments. Inferring the same release from both requires treating the beneficiary conditions as included in the comparison of causal power. -/
theorem a_uniform_order_of_efficacy_would_transfer_the_eucharistic_benefit_to_the_descent
    {P : Type}
    (soul : P)
    (eucharisticBenefit releasedByDescent : P → Prop)
    (sacrament : eucharisticBenefit soul)
    (transfer : ∀ p, eucharisticBenefit p → releasedByDescent p) :
    releasedByDescent soul := transfer _ sacrament

/-- III.52.8, ad 2. Aquinas treats the Eucharist as a satisfactory sacrifice. He treats descent as applying the efficacy of the general satisfaction. Consequently an individual can lack the special conditions for reception while the source remains available. This invokes the distinction already proved for III.49.1 ad 4. -/
theorem the_general_satisfaction_and_its_special_application_do_not_make_the_descent_a_second_satisfaction
    {P : Type}
    (one other : P)
    (available applies released : P → Prop)
    (common : ∀ p, available p)
    (recipient : applies one)
    (absence : ¬ applies other)
    (effect : ∀ p, available p → applies p → released p)
    (condition : ∀ p, released p → applies p) :
    (released one ∧ available other) ∧ ¬ released other := Aquinas.FromTheCommonCauseToTheIndividualRecipient.one_common_origin_can_supply_each_sacramental_application_without_every_person_having_already_received_it one other available applies released common recipient absence effect condition

/-- III.52.8, arg. 3. John 7:23 concerns making a whole person well. The objection extends complete healing of personal defects to both common exclusion from glory and a particular liability. The extension requires putting them under the same completeness rule. -/
theorem the_healing_of_a_whole_person_transfers_to_both_penalties_only_with_a_uniform_scope_assumption
    {F : Type}
    (common personal : F)
    (affected remedied : F → Prop)
    (scope : affected common ∧ affected personal)
    (exampleOfCure : remedied common)
    (extension : ∀ a b, affected a → affected b → remedied a → remedied b) :
    remedied personal := extension _ _ scope.1 scope.2 exampleOfCure

/-- III.52.8, ad 3. Aquinas supplies two cases. The fathers earlier have personally remitted defects with the common impediment outstanding. Those still undergoing purification can have the common barrier removed and yet retain a particular liability. The two examples refute both directions of an unrestricted implication. -/
theorem the_common_and_the_personal_impediments_can_be_removed_in_opposite_orders_in_different_people
    {P : Type}
    (father soul : P)
    (personalClear commonClear : P → Prop)
    (earlier : personalClear father ∧ ¬ commonClear father)
    (later : commonClear soul ∧ ¬ personalClear soul) :
    ¬ (∀ p, personalClear p → commonClear p) ∧ ¬ (∀ p, commonClear p → personalClear p) := ⟨fun all => earlier.2 (all _ earlier.1),fun all => later.2 (all _ later.1)⟩

/-- III.52.8, s. c.. Gregory’s statement says people are spared going where the elect were released. Aquinas allows present entry into purgatory. The stated properties preclude an unrestricted identification of the two locations. -/
theorem gregorys_claim_about_the_place_no_longer_entered_excludes_identifying_it_without_qualification_with_purgatory
    {L : Type}
    (emptied purgatory : L)
    (stillEntered : L → Prop)
    (gregory : ¬ stillEntered emptied)
    (purgation : stillEntered purgatory) :
    emptied ≠ purgatory := fun same => gregory (same.symm ▸ purgation)

end Aquinas.WhoReceivesTheEffectsOfTheDescent
