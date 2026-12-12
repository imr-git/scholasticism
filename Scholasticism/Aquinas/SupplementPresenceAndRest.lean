import Scholasticism.Aquinas.SupplementPlaceAndRecompense

namespace Aquinas.Supplement

/-- ST Suppl. 69.3. Augustine on his mother’s absence (objection 1). -/
theorem the_inference_from_a_mothers_absence_needs_the_premise_that_she_would_exercise_every_available_opportunity
    (E : Type)
    (mother : E)
    (ordinaryIntervention appearsEachNight : E → Prop)
    (augustinesTest : ∀ s, ordinaryIntervention s → appearsEachNight s)
    (experience : ¬ appearsEachNight mother)
    : ¬ ordinaryIntervention mother := fun h => experience (augustinesTest mother h)

/-- ST Suppl. 69.3. Psalm 26 and Job 7 (objection 2). -/
theorem a_permanent_assignment_excludes_an_exit_that_would_terminate_the_assignment
    (E : Type)
    (soul : E)
    (assignedThroughout exitsDefinitively : E → Prop)
    (psalmAndJob : assignedThroughout soul)
    (meaning : ∀ s, exitsDefinitively s → ¬ assignedThroughout s)
    : ¬ exitsDefinitively soul := fun h => meaning soul h psalmAndJob

/-- ST Suppl. 69.3. Does absence diminish recompense? (objection 3). -/
theorem an_unchanged_recompense_excludes_temporal_absence_only_if_every_absence_diminishes_what_is_assigned
    (E : Type)
    (bishop : E)
    (temporarilyAway losesDignity : E → Prop)
    (chairExample : temporarilyAway bishop ∧ ¬ losesDignity bishop)
    : ¬ (∀ x, temporarilyAway x → losesDignity x) := fun h => chairExample.2 (h bishop chairExample.1)

/-- ST Suppl. 69.3. Jerome against Vigilantius (contrary argument 1). -/
theorem the_argument_against_vigilantius_rules_out_a_universal_incapacity_if_even_one_martyr_can_appear
    (E : Type)
    (martyr tomb : E)
    (canAttend : E → E → Prop)
    (isMartyr : E → Prop)
    (jerome : isMartyr martyr ∧ canAttend martyr tomb)
    : ¬ (∀ m t, isMartyr m → ¬ canAttend m t) := fun h => h martyr tomb jerome.1 jerome.2

/-- ST Suppl. 69.3. The comparison with the demons (contrary argument 2). -/
theorem universal_immobility_of_a_condemned_spirit_is_contradicted_by_the_demonic_case_assumed_in_the_comparison
    (E : Type)
    (demon : E)
    (condemned mobile : E → Prop)
    (comparison : condemned demon ∧ mobile demon)
    : ¬ (∀ s, condemned s → ¬ mobile s) := fun h => h demon comparison.1 comparison.2

/-- ST Suppl. 69.3. Gregory’s narrative cases (contrary argument 3). -/
theorem a_reported_apparition_excludes_the_absence_of_all_appearances_but_does_not_resolve_its_mechanism
    (E : Type)
    (dead living : E)
    (appeared : E → E → Prop)
    (gregorianReport : appeared dead living)
    : ¬ (∀ s p, ¬ appeared s p) := fun h => h dead living gregorianReport

/-- ST Suppl. 69.3. Final assignment, ordinary separation and exceptional presence (co.). -/
theorem a_temporary_appearance_by_special_permission_is_consistent_with_a_persistent_final_assignment
    (E : Type)
    (soul assignedSite elsewhere : E)
    (assigned appearsAt : E → E → Prop)
    (speciallyPermitted : E → Prop)
    (standing : assigned soul assignedSite)
    (permission : speciallyPermitted soul)
    (occasion : ∀ s, speciallyPermitted s → appearsAt s elsewhere)
    (elsewhereDistinct : assignedSite ≠ elsewhere)
    : ∃ p q, p ≠ q ∧ assigned soul p ∧ appearsAt soul q := ⟨assignedSite, elsewhere, elsewhereDistinct, standing, occasion soul permission⟩

/-- ST Suppl. 69.3. The scope of Augustine’s inference (reply 1). -/
theorem ability_to_appear_when_willed_does_not_guarantee_an_appearance_on_an_occasion_the_soul_does_not_will
    (E : Type)
    (occasion : E)
    (chooses appears : E → Prop)
    (conformity : ∀ t, appears t → chooses t)
    (noChoice : ¬ chooses occasion)
    : ¬ appears occasion := fun h => noChoice (conformity occasion h)

/-- ST Suppl. 69.3. Definitive and temporary departure in the biblical texts (reply 2). -/
theorem a_passage_about_definitive_departure_allows_the_distinct_possibility_of_temporary_departure
    (E : Type)
    (soul : E)
    (lostAssignment appearedForATime : E → Prop)
    (interpretation : ¬ lostAssignment soul ∧ appearedForATime soul)
    : ¬ (∀ s, appearedForATime s → lostAssignment s) := fun h => interpretation.1 (h soul interpretation.2)

/-- ST Suppl. 69.3. An episcopal chair and a continuing assignment (reply 3). -/
theorem a_bishops_assigned_chair_distinguishes_the_continuance_of_honor_from_occupying_its_place
    (E : Type)
    (bishop chair : E)
    (assigned sits : E → E → Prop)
    (retainsHonor : E → Prop)
    (office : assigned bishop chair ∧ ¬ sits bishop chair)
    (honor : ∀ p, assigned p chair → retainsHonor p)
    : retainsHonor bishop ∧ ¬ sits bishop chair := ⟨honor bishop office.1, office.2⟩

theorem reachability_of_each_place_at_some_time_does_not_entail_simultaneous_presence_at_every_place :
    (∀ place : Bool, ∃ time : Bool, time = place) ∧
    ¬ (∃ time : Bool, ∀ place : Bool, time = place) := by
  refine ⟨fun place => ⟨place, rfl⟩, ?_⟩
  rintro ⟨time, allPlaces⟩
  have impossible : false = true := (allPlaces false).symm.trans (allPlaces true)
  cases impossible

/-- ST Suppl. 69.3. Why human souls do not follow the rule for angels (reply 5). -/
theorem an_office_assigned_to_angels_cannot_be_transferred_to_all_human_souls_from_the_shared_predicate_of_spirituality
    (E : Type)
    (angel soul : E)
    (spiritual assignedOffice : E → Prop)
    (angelic : spiritual angel ∧ assignedOffice angel)
    (human : spiritual soul ∧ ¬ assignedOffice soul)
    : ¬ (∀ s, spiritual s → assignedOffice s) ∧ angel ≠ soul := ⟨fun h => human.2 (h soul human.1), fun e => human.2 (e ▸ angelic.2)⟩

/-- ST Suppl. 69.3. Appearance and personal presence (reply 6). -/
theorem the_dream_of_a_living_person_supplies_a_counterexample_to_inference_from_appearance_to_personal_presence
    (E : Type)
    (dreamer friend : E)
    (appearsTo presentTo : E → E → Prop)
    (dream : appearsTo friend dreamer ∧ ¬ presentTo friend dreamer)
    : ¬ (∀ x y, appearsTo x y → presentTo x y) := fun h => dream.2 (h friend dreamer dream.1)

/-- ST Suppl. 69.4. Augustine on the scriptural use of inferi (objection 1). -/
theorem opposite_evaluations_of_two_descriptions_distinguish_the_descriptions_without_settling_whether_they_coapply
    (E : Type)
    (bosom inferi : E)
    (favorableDescription : E → Prop)
    (augustine : favorableDescription bosom ∧ ¬ favorableDescription inferi)
    : bosom ≠ inferi := fun h => augustine.2 (h ▸ augustine.1)

/-- ST Suppl. 69.4. Nebridius in the Confessions (objection 2). -/
theorem the_state_attributed_to_nebridius_is_distinct_from_a_state_in_which_vision_of_god_is_absent
    (E : Type)
    (nebridius earlierState : E)
    (seesGod : E → Prop)
    (confessionsReading : seesGod nebridius)
    (formerLack : ¬ seesGod earlierState)
    : nebridius ≠ earlierState := fun h => formerLack (h ▸ confessionsReading)

/-- ST Suppl. 69.4. The end sought in the prayer for the dead (objection 3). -/
theorem the_liturgical_prayer_distinguishes_its_requested_end_from_an_end_for_which_the_church_does_not_pray
    (E : Type)
    (bosom inferi : E)
    (prayedFor : E → Prop)
    (liturgy : prayedFor bosom ∧ ¬ prayedFor inferi)
    : bosom ≠ inferi := fun h => liturgy.2 (h ▸ liturgy.1)

/-- ST Suppl. 69.4. Lazarus and the gloss on Job 30 (contrary argument 1). -/
theorem the_gloss_and_lazarus_agree_on_a_pre_christian_case_that_can_receive_both_designations
    (E : Type)
    (lazarus : E)
    (inBosom amongEarlierDead : E → Prop)
    (luke : inBosom lazarus)
    (jobGloss : amongEarlierDead lazarus)
    : ∃ s, inBosom s ∧ amongEarlierDead s := ⟨lazarus, luke, jobGloss⟩

/-- ST Suppl. 69.4. Jacob’s statement in Genesis 42:38 (contrary argument 2). -/
theorem the_argument_from_jacob_to_abraham_uses_a_shared_historical_condition
    (E : Type)
    (jacob abraham : E)
    (earlierFather assignedToInferi : E → Prop)
    (genesisReading : assignedToInferi jacob)
    (twoFathers : earlierFather jacob ∧ earlierFather abraham)
    (transferRule : ∀ x y, earlierFather x → earlierFather y → assignedToInferi x → assignedToInferi y)
    : assignedToInferi abraham := transferRule jacob abraham twoFathers.1 twoFathers.2 genesisReading

/-- ST Suppl. 69.4. A common referent under distinct descriptions (co.). -/
theorem overlap_before_christ_and_divergence_afterward_rule_out_essential_identity_of_the_two_descriptions
    (E : Type)
    (earlier later : E)
    (repose lacksFinalVision : E → Prop)
    (earlierState : repose earlier ∧ lacksFinalVision earlier)
    (laterState : repose later ∧ ¬ lacksFinalVision later)
    : (∃ x, repose x ∧ lacksFinalVision x) ∧ ¬ (∀ x, repose x ↔ lacksFinalVision x) := ⟨⟨earlier, earlierState⟩, fun h => laterState.2 ((h later).1 laterState.1)⟩

/-- ST Suppl. 69.4. Rest and privation as two aspects (reply 1). -/
theorem the_same_condition_can_be_favorable_under_one_aspect_and_defective_under_another
    (E : Type)
    (former : E)
    (rests lacksFulfillment : E → Prop)
    (twoAspects : rests former ∧ lacksFulfillment former)
    : ¬ (∀ x, rests x → ¬ lacksFulfillment x) := fun h => h former twoAspects.1 twoAspects.2

/-- ST Suppl. 69.4. The same name across two periods (reply 2). -/
theorem the_presence_of_divine_vision_separates_the_later_repose_from_the_earlier_exclusion
    (E : Type)
    (later former : E)
    (repose seesGod : E → Prop)
    (laterState : repose later ∧ seesGod later)
    (formerState : repose former ∧ ¬ seesGod former)
    : repose later ∧ repose former ∧ later ≠ former := ⟨laterState.1, formerState.1, fun h => formerState.2 (h ▸ laterState.2)⟩

end Aquinas.Supplement
