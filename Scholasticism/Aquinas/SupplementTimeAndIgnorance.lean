import Scholasticism.Aquinas.SupplementMediationAndSign

namespace Aquinas.Supplement

/-- ST Suppl. 77.1. The head’s priority and the timing of its members (objection 1). -/
theorem greater_affinity_would_transfer_timing_only_under_the_objections_rule_ordering_affinity_and_delay
    (head other : Nat)
    (affinity delay : Nat → Nat)
    (nearer : affinity other ≤ affinity head)
    (bridge : ∀ x y, affinity x ≤ affinity y → delay x ≤ delay y)
    (earlyHead : delay head = 0)
    : delay other = 0 := by
  have bound := bridge other head nearer
  omega

/-- ST Suppl. 77.1. The Virgin Mary and John in the second objection (objection 2). -/
theorem one_early_privilege_does_not_entail_a_monotone_order_of_resurrection_by_merit
    (E : Type)
    (privileged other : E)
    (highMerit early : E → Prop)
    (favoured : highMerit privileged ∧ early privileged)
    (ordinary : highMerit other ∧ ¬ early other)
    : (∃ x, highMerit x ∧ early x) ∧ ¬ (∀ x, highMerit x → early x) := ⟨⟨privileged,favoured⟩,fun h => ordinary.2 (h other ordinary.1)⟩

/-- ST Suppl. 77.1. The saints who rose in Matthew 27:52 (objection 3). -/
theorem chronological_privilege_in_the_old_dispensation_transfers_to_the_new_only_if_the_old_instance_was_privileged_for_its_own_sake
    (E : Type)
    (old new : E)
    (better : E → E → Prop)
    (priorRising : E → Prop)
    (ranking : better new old)
    (matthew : priorRising old)
    (generalization : ∀ x y, better x y → priorRising y → priorRising x)
    : priorRising new := generalization new old ranking matthew

/-- ST Suppl. 77.1. The literal chronological objection from Revelation 20 (objection 4). -/
theorem a_positive_interval_between_two_proposed_bodily_resurrections_would_exclude_their_simultaneity
    (first second : Nat)
    (thousand : second = first + 1000)
    : first < second ∧ first ≠ second := by omega

/-- ST Suppl. 77.1. The heavens wearing away in Job 14 (contrary argument 1). -/
theorem the_sleep_of_death_lasts_until_the_worlds_end_under_the_chosen_reading_of_jobs_until_clause
    (rise heavenlyEnd : Nat)
    (job : heavenlyEnd ≤ rise)
    : ¬ rise < heavenlyEnd := by omega

/-- ST Suppl. 77.1. Hebrews 11 and fullness shared in common (contrary argument 2). -/
theorem a_common_time_of_full_glory_and_the_coincidence_of_glory_with_rising_give_a_common_time_of_rising
    (E : Type)
    (rise glory : E → Nat)
    (commonTime : Nat)
    (hebrews : ∀ x, glory x = commonTime)
    (paul : ∀ x, rise x = glory x)
    : ∀ x y, rise x = rise y := fun x y => (paul x).trans ((hebrews x).trans ((hebrews y).symm.trans (paul y).symm))

/-- ST Suppl. 77.1. The finality of immortal rising (co.). -/
theorem if_immortal_rising_excludes_an_ongoing_celestial_order_then_no_time_before_its_assigned_end_can_be_the_common_resurrection
    (ending : Nat)
    (ordinaryOrder immortalRising : Nat → Prop)
    (cosmology : ∀ t, t < ending → ordinaryOrder t)
    (incompatibility : ∀ t, ordinaryOrder t → ¬ immortalRising t)
    : ∀ t, immortalRising t → ending ≤ t := by
  intro t rising
  exact Nat.le_of_not_gt (fun earlier => incompatibility t (cosmology t earlier) rising)

/-- ST Suppl. 77.1. Exemplar causality and priority (reply 1). -/
theorem an_exemplar_that_causes_other_restorations_can_precede_them_while_the_members_lack_that_causal_role
    (E : Type)
    (head member other : E)
    (causes : E → E → Prop)
    (timeOf : E → Nat)
    (exemplar : causes head other)
    (distinctRole : ¬ causes member other)
    (order : ∀ x y, causes x y → timeOf x < timeOf y)
    : timeOf head < timeOf other ∧ head ≠ member := ⟨order head other exemplar,fun h => distinctRole (h ▸ exemplar)⟩

/-- ST Suppl. 77.1. Grace as a privilege distinct from entitlement (reply 2). -/
theorem a_privilege_granted_to_one_member_does_not_establish_a_claim_by_conformity_for_every_member
    (E : Type)
    (earlyMember ordinary : E)
    (conforms prior : E → Prop)
    (special : conforms earlyMember ∧ prior earlyMember)
    (shared : conforms ordinary ∧ ¬ prior ordinary)
    : (∃ m, conforms m ∧ prior m) ∧ ¬ (∀ m, conforms m → prior m) := ⟨⟨earlyMember,special⟩,fun h => shared.2 (h ordinary shared.1)⟩

/-- ST Suppl. 77.1. Testimony, narrative anticipation and two kinds of restoration (reply 3). -/
theorem narration_in_advance_can_reverse_the_order_of_mention_without_reversing_the_order_of_immortal_rising
    (christ saints : Nat)
    (mentioned actual : Nat → Nat)
    (anticipation : mentioned saints < mentioned christ)
    (firstFruits : actual christ < actual saints)
    : ¬ (∀ x y, mentioned x < mentioned y → actual x < actual y) := by
  intro h
  have reversal := h saints christ anticipation
  omega

/-- ST Suppl. 77.1. The two resurrections and the thousand years (reply 4). -/
theorem the_square_and_cube_of_ten_are_distinct_facts_from_the_exegetical_use_of_the_thousand_as_a_totality
    (calendarSpan : Nat)
    (arithmetic : calendarSpan = 10 * 10 * 10)
    : calendarSpan = 1000 ∧ 10 * (10 : Nat) = 100 := by omega

/-- ST Suppl. 77.2. The missing measure in a proposed calculation (objection 1). -/
theorem a_known_beginning_determines_an_end_when_and_only_insofar_as_the_duration_is_also_fixed
    (start d1 d2 : Nat)
    (distinct : d1 ≠ d2)
    : start + d1 ≠ start + d2 := by omega

/-- ST Suppl. 77.2. Revelation, Daniel and Ezekiel (objection 2). -/
theorem a_numeral_and_a_day_for_year_rule_underdetermine_the_terminal_date_if_the_start_of_the_count_varies
    (firstStart otherStart : Nat)
    (different : firstStart ≠ otherStart)
    : firstStart + 1260 ≠ otherStart + 1260 := by omega

/-- ST Suppl. 77.2. Figures of the Old and New Testaments (objection 3). -/
theorem a_typological_correspondence_does_not_transfer_period_length_without_a_further_measure_preserving_condition
    (E : Type)
    (earlier later : E)
    (figures : E → E → Prop)
    (years : E → Nat)
    (typology : figures earlier later)
    (distinctLengths : years earlier ≠ years later)
    : ¬ (∀ x y, figures x y → years x = years y) := fun h => distinctLengths (h earlier later typology)

/-- ST Suppl. 77.2. The angels in Matthew 24:36 (contrary argument 1). -/
theorem superiority_of_angelic_knowledge_in_both_proposed_channels_excludes_human_knowledge_when_the_angels_lack_the_date
    (humanNatural humanRevealed angelKnows : Prop)
    (order : (humanNatural → angelKnows) ∧ (humanRevealed → angelKnows))
    (matthew : ¬ angelKnows)
    : ¬ (humanNatural ∨ humanRevealed) := fun h => h.elim (fun r => matthew (order.1 r)) (fun r => matthew (order.2 r))

/-- ST Suppl. 77.2. Acts 1:7 and the firstfruits of the Spirit (contrary argument 2). -/
theorem a_later_claim_to_knowledge_is_excluded_on_the_premise_that_the_apostles_had_at_least_as_much_access
    (E : Type)
    (apostles later : E)
    (knows : E → Prop)
    (priority : knows later → knows apostles)
    (acts : ¬ knows apostles)
    : ¬ knows later := fun h => acts (priority h)

def observedPhaseUntil (phase : Nat → Nat) (stop t : Nat) : Option Nat :=
  if t < stop then some (phase t) else none

/-- ST Suppl. 77.2. Why circular motion supplies no stopping date (co.). -/
theorem agreement_on_every_observation_before_today_does_not_determine_a_future_stop_in_a_periodic_process
    (today firstStop laterStop : Nat)
    (phase : Nat → Nat)
    (stillGoing : today < firstStop)
    (divergence : firstStop < laterStop)
    : (∀ t, t ≤ today → observedPhaseUntil phase firstStop t = observedPhaseUntil phase laterStop t) ∧ observedPhaseUntil phase firstStop firstStop ≠ observedPhaseUntil phase laterStop firstStop := by
  constructor
  · intro t ht
    have inFirst : t < firstStop := by omega
    have inSecond : t < laterStop := by omega
    simp [observedPhaseUntil, inFirst, inSecond]
  · simp [observedPhaseUntil, divergence]

/-- ST Suppl. 77.2. The difference between knowing a motion and its duration (reply 1). -/
theorem two_intervals_measured_from_the_same_origin_can_have_different_ends_when_the_measure_of_duration_is_undisclosed
    (start short long : Nat)
    (different : short < long)
    : start + short < start + long := by omega

/-- ST Suppl. 77.2. Two different intervals in Daniel (reply 2). -/
theorem a_duration_for_the_persecution_does_not_give_the_interval_from_today_to_its_onset
    (beginA beginB duration : Nat)
    (distinct : beginA < beginB)
    : beginA + duration < beginB + duration := by omega

/-- ST Suppl. 77.2. Persecutions, Egyptian plagues and Joachim (reply 3). -/
theorem some_successful_typological_conjectures_are_compatible_with_false_conjectures_by_the_same_procedure
    (E : Type)
    (hit miss : E)
    (conjectured accurate : E → Prop)
    (cases : (conjectured hit ∧ accurate hit) ∧ (conjectured miss ∧ ¬ accurate miss))
    : (∃ x, conjectured x ∧ accurate x) ∧ ¬ (∀ x, conjectured x → accurate x) := ⟨⟨hit,cases.1⟩,fun h => cases.2.2 (h miss cases.2.1)⟩

end Aquinas.Supplement
