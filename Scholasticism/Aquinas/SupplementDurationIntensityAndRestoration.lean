import Scholasticism.Aquinas.SupplementTwoTimesAndModesOfAwareness

namespace Aquinas.Supplement

/-- ST Suppl. 99.1, arg. 1 What is measured in Deuteronomy. -/
theorem temporal_proportion_would_limit_the_penalty_if_the_deuteronomic_measure_were_its_duration
    (actSpan penaltySpan bound : Nat)
    (finiteAct : actSpan ≤ bound)
    (durationRule : penaltySpan ≤ actSpan)
    : penaltySpan ≤ bound := Nat.le_trans durationRule finiteAct

/-- ST Suppl. 99.1, arg. 2 An infinite quantity and comparative severity. -/
theorem two_different_degrees_of_fault_cannot_be_ranked_by_a_single_unchanging_measure_of_penalty
    (first second : Nat)
    (identical : first = second)
    (grades : first < second)
    : False := by omega

/-- ST Suppl. 99.1, arg. 3 The medical analogy in the Ethics. -/
theorem exclusively_corrective_justice_would_rule_out_a_penalty_that_corrects_no_recipient_or_observer
    (justice correctsSubject correctsOther : Prop)
    (medical : justice → correctsSubject ∨ correctsOther)
    (subjectFinal : ¬ correctsSubject)
    (observersFinal : ¬ correctsOther)
    : ¬ justice := fun h => (medical h).elim subjectFinal observersFinal

/-- ST Suppl. 99.1, arg. 4 The objection from purposelessness. -/
theorem a_will_directed_only_to_the_penalty_itself_or_to_a_good_end_cannot_choose_it_when_both_are_excluded
    (willed forItself useful : Prop)
    (grounds : willed → forItself ∨ useful)
    (noDelight : ¬ forItself)
    (noPurpose : ¬ useful)
    : ¬ willed := fun h => (grounds h).elim noDelight noPurpose

/-- ST Suppl. 99.1, arg. 5 Against nature and by accident. -/
theorem the_aristotelian_rule_excludes_permanence_if_accidentality_is_held_fixed_under_the_relevant_description
    (Kind : Type)
    (penalty : Kind)
    (incidental permanent : Kind → Prop)
    (classification : incidental penalty)
    (axiomInObjection : ∀ k, incidental k → ¬ permanent k)
    : ¬ permanent penalty := axiomInObjection _ classification

/-- ST Suppl. 99.1, arg. 6 The objection from the gift of existence. -/
theorem losing_every_received_gift_for_ingratitude_would_remove_the_subject_required_for_a_continuing_penalty
    (giftOfExistence losesExistence continuing : Prop)
    (benefit : giftOfExistence)
    (forfeits : giftOfExistence → losesExistence)
    (need : continuing → ¬ losesExistence)
    : ¬ continuing := fun h => need h (forfeits benefit)

/-- ST Suppl. 99.1, s. c. 1 Matthew’s sentence. -/
theorem matthews_predicate_reaches_endless_duration_under_the_stated_reading_of_eternal
    (Kind : Type)
    (penalty : Kind)
    (calledEternal endless : Kind → Prop)
    (matthew : calledEternal penalty)
    (force : ∀ k, calledEternal k → endless k)
    : endless penalty := force _ matthew

/-- ST Suppl. 99.1, s. c. 2 John on an abiding reward. -/
theorem finite_merit_with_unending_reward_defeats_the_rule_that_every_recompense_matches_the_duration_of_its_act
    (Kind : Type)
    (merit : Kind)
    (finiteAct finiteRecompense : Kind → Prop)
    (john : finiteAct merit ∧ ¬ finiteRecompense merit)
    : ¬ (∀ k, finiteAct k → finiteRecompense k) := fun all => john.2 (all _ john.1)

/-- ST Suppl. 99.1, s. c. 3 The offended party in the argument from dignity. -/
theorem the_argument_from_infinite_dignity_to_unbounded_duration_needs_a_choice_of_dimension
    (unboundedMeasure unboundedIntensity unboundedDuration : Prop)
    (dignity : unboundedMeasure)
    (division : unboundedMeasure → unboundedIntensity ∨ unboundedDuration)
    (finiteBearer : ¬ unboundedIntensity)
    : unboundedDuration := (division dignity).resolve_left finiteBearer

/-- ST Suppl. 99.1, co. Membership in a city and the two measures. -/
theorem the_duration_of_exclusion_from_a_community_depends_on_membership_conditions_distinct_from_the_gravity_of_the_act
    (Person : Type)
    (excluded corrected : Person)
    (bond finalExclusion : Person → Prop)
    (actSpan : Person → Nat)
    (equalSpans : actSpan excluded = actSpan corrected)
    (difference : ¬ bond excluded ∧ bond corrected)
    (enduring : ∀ p, finalExclusion p ↔ ¬ bond p)
    : actSpan excluded = actSpan corrected ∧ finalExclusion excluded ∧ ¬ finalExclusion corrected := ⟨equalSpans,(enduring _).mpr difference.1,fun h => (enduring _).mp h difference.2⟩

/-- ST Suppl. 99.1, co. The authorities’ alternative accounts of duration. -/
theorem willing_an_act_and_maintaining_its_end_under_a_condition_are_distinct_from_an_unconditional_intention_to_persist
    (Kind : Type)
    (impunity sanction : Kind)
    (wouldPersist : Kind → Prop)
    (counterfactual : wouldPersist impunity)
    (qualification : ¬ wouldPersist sanction)
    : ¬ (∀ k, wouldPersist k) ∧ impunity ≠ sanction := ⟨fun all => qualification (all _),fun h => qualification (h ▸ counterfactual)⟩

/-- ST Suppl. 99.1, co. The third and fourth additional reasons. -/
theorem the_last_argument_for_duration_runs_through_the_absence_of_new_grace_and_the_persistence_of_unremitted_fault
    (Kind : Type)
    (time : Kind)
    (acquiresGrace remitted ends : Kind → Prop)
    (afterDeath : ¬ acquiresGrace time)
    (remission : ∀ t, remitted t → acquiresGrace t)
    (cessation : ∀ t, ends t → remitted t)
    : ¬ remitted time ∧ ¬ ends time := ⟨fun h => afterDeath (remission _ h),fun h => afterDeath (remission _ (cessation _ h))⟩

/-- ST Suppl. 99.1, ad 1 The two replies to temporal proportionality. -/
theorem a_brief_action_may_result_in_a_status_with_a_longer_term
    (Kind : Type)
    (act : Kind)
    (faultDuration penaltyDuration : Kind → Nat)
    (civilCase : faultDuration act < penaltyDuration act)
    : ¬ (∀ k, faultDuration k = penaltyDuration k) := fun all => (Nat.ne_of_lt civilCase) (all act)

/-- ST Suppl. 99.1, ad 2 An equal term and unequal degrees. -/
theorem lombards_equal_duration_and_unequal_severity_resolve_the_objection_from_degrees_of_fault
    (Person Kind : Type)
    (first second : Person)
    (eternal : Kind)
    (duration : Person → Kind)
    (severity : Person → Nat)
    (one : duration first = eternal)
    (two : duration second = eternal)
    (grades : severity first < severity second)
    : duration first = duration second ∧ severity first ≠ severity second ∧ ¬ (∀ x y, duration x = duration y → severity x = severity y) := Lombard.equal_duration_of_punishment_does_not_fix_its_degree first second eternal duration severity one two grades

/-- ST Suppl. 99.1, ad 3 Correction at a different time. -/
theorem a_warning_can_affect_earlier_hearers_even_if_its_later_execution_does_not_correct_the_excluded_person
    (Kind : Type)
    (now future : Kind)
    (correctsHearer correctsRecipient : Kind → Prop)
    (warning : correctsHearer now)
    (finalState : ¬ correctsRecipient future)
    : (∃ t, correctsHearer t) ∧ ¬ correctsRecipient future := ⟨⟨now,warning⟩,finalState⟩

/-- ST Suppl. 99.1, ad 4 The two purposes of the reply. -/
theorem the_specified_objects_of_approval_and_gratitude_do_not_include_suffering_as_an_end
    (Kind : Type)
    (justice deliverance suffering : Kind)
    (associated rejoiced : Kind → Prop)
    (goods : rejoiced justice ∧ rejoiced deliverance)
    (sufferingCase : associated suffering ∧ ¬ rejoiced suffering)
    : (rejoiced justice ∧ rejoiced deliverance) ∧ ¬ (∀ k, associated k → rejoiced k) := justice_and_deliverance_can_be_objects_of_joy_at_an_event_without_its_suffering_being_an_object_of_joy _ _ _ _ _ _ goods sufferingCase

/-- ST Suppl. 99.1, ad 5 The subject under a further description. -/
theorem a_property_conditioned_on_an_abiding_fault_can_persist_at_every_stage_without_belonging_to_the_soul_as_such
    (Kind : Type)
    (faulty penal : Kind → Prop)
    (fixed : ∀ t, faulty t)
    (corresponding : ∀ t, faulty t → penal t)
    : ∀ t, penal t := fun t => corresponding _ (fixed _)

/-- ST Suppl. 99.1, ad 6 The continued subject of merit and demerit. -/
theorem disorder_in_an_existing_subject_does_not_imply_a_title_to_its_annihilation
    (Person : Type)
    (person : Person)
    (existsNow disordered meritsLossOfBeing : Person → Prop)
    (caseGiven : existsNow person ∧ disordered person ∧ ¬ meritsLossOfBeing person)
    : ¬ (∀ p, existsNow p → disordered p → meritsLossOfBeing p) := fun all => caseGiven.2.2 (all _ caseGiven.1 caseGiven.2.1)

/-- ST Suppl. 99.2, arg. 1 Wisdom on mercy toward all. -/
theorem universal_mercy_entails_eventual_release_for_every_creature_only_if_mercy_always_means_complete_remission
    (Kind : Type)
    (demon : Kind)
    (creature mercy released : Kind → Prop)
    (included : creature demon)
    (wisdom : ∀ k, creature k → mercy k)
    (totalRemission : ∀ k, mercy k → released k)
    : released demon := totalRemission _ (wisdom _ included)

/-- ST Suppl. 99.2, arg. 2 Romans 11 and the scope of all. -/
theorem pauls_all_in_romans_yields_the_demonic_instance_only_if_the_domain_includes_it
    (Kind : Type)
    (demon : Kind)
    (inDomain underSin receivesMercy : Kind → Prop)
    (extension : inDomain demon ∧ underSin demon)
    (reading : ∀ k, inDomain k → underSin k → receivesMercy k)
    : receivesMercy demon := reading _ extension.1 extension.2

/-- ST Suppl. 99.2, arg. 3 Anselm’s argument about the purpose of creation. -/
theorem a_natural_end_for_every_member_implies_its_actual_attainment_only_with_an_individual_distribution_rule
    (Kind : Type)
    (rational ordered reaches : Kind → Prop)
    (creation : ∀ k, rational k → ordered k)
    (universalFulfillment : ∀ k, ordered k → reaches k)
    : ∀ k, rational k → reaches k := fun k h => universalFulfillment _ (creation _ h)

/-- ST Suppl. 99.2, s. c. 1 Matthew’s identification of the recipients. -/
theorem matthews_prepared_fire_applies_to_the_devil_and_his_angels_on_the_enduring_reading
    (Kind : Type)
    (angel : Kind)
    (named continuing : Kind → Prop)
    (matthew : named angel)
    (force : ∀ k, named k → continuing k)
    : continuing angel := force _ matthew

/-- ST Suppl. 99.2, s. c. 2 The two angelic states. -/
theorem extending_a_cycle_to_the_fallen_excludes_stably_blessed_angels_only_under_a_parity_of_final_states
    (allReleased blessedFall : Prop)
    (parity : allReleased → blessedFall)
    (stable : ¬ blessedFall)
    : ¬ allReleased := fun h => stable (parity h)

/-- ST Suppl. 99.2, co. An attributed doctrine and the sources of its rejection. -/
theorem the_critique_of_the_cycle_depends_on_permanent_beatitude_and_a_separate_reading_of_revelation
    (Person : Type)
    (angel : Person)
    (blessed laterFalls : Person → Prop)
    (scripturalPermanence : Prop)
    (text : scripturalPermanence)
    (blessedCase : blessed angel)
    (stability : ∀ p, blessed p → ¬ laterFalls p)
    : scripturalPermanence ∧ ¬ (∀ p, blessed p → laterFalls p) := ⟨text,a_recurrent_cycle_of_final_states_conflicts_with_stable_beatitude _ _ _ _ blessedCase stability⟩

/-- ST Suppl. 99.2, ad 1 Mercy short of complete remission. -/
theorem a_penalty_below_desert_at_every_stage_need_not_ever_reach_zero
    (penalty : Nat → Nat)
    (desert : Nat)
    (continued : ∀ t, 0 < penalty t)
    (moderated : ∀ t, penalty t < desert)
    : (∀ t, penalty t < desert) ∧ ¬ (∃ t, penalty t = 0) := the_possible_mitigation_below_desert_in_this_reply_is_distinct_from_release penalty desert continued moderated

/-- ST Suppl. 99.2, ad 2 Distribution over kinds and over individuals. -/
theorem a_witness_in_each_of_two_groups_does_not_entail_that_every_member_receives_the_benefit
    (Person : Type)
    (one two omitted : Person)
    (jewish gentile receives : Person → Prop)
    (firstGroup : jewish one ∧ receives one)
    (secondGroup : gentile two ∧ receives two)
    (boundary : gentile omitted ∧ ¬ receives omitted)
    : (∃ p, jewish p ∧ receives p) ∧ (∃ p, gentile p ∧ receives p) ∧ ¬ (∀ p, gentile p → receives p) := ⟨⟨one,firstGroup⟩,⟨two,secondGroup⟩,fun all => boundary.2 (all _ boundary.1)⟩

/-- ST Suppl. 99.2, ad 3 A species and one of its members. -/
theorem attainment_within_each_rational_kind_is_consistent_with_failure_of_an_individual_to_attain
    (Kind : Type)
    (human angel other : Kind)
    (humanKind angelKind attains : Kind → Prop)
    (person : humanKind human ∧ attains human)
    (spirit : angelKind angel ∧ attains angel)
    (failure : humanKind other ∧ ¬ attains other)
    : (∃ k, humanKind k ∧ attains k) ∧ (∃ k, angelKind k ∧ attains k) ∧ ¬ (∀ k, humanKind k → attains k) := ⟨⟨human,person⟩,⟨angel,spirit⟩,fun all => failure.2 (all _ failure.1)⟩

end Aquinas.Supplement
