import Scholasticism.Aquinas.TheFirstInstantOfCreationAndTheTimeOfAFreeDefect

namespace Aquinas.Prima

/-- ST I. 63.6, arg. 1 Does walking require a stretch of time?. -/
theorem the_walking_of_ezekiels_oracle_implies_an_elapsed_interval_only_if_the_spiritual_subject_performs_a_continuous_motion
    (Kind : Type)
    (walk : Kind)
    (spiritualReading continuous interiorTime : Kind → Prop)
    (oracle : spiritualReading walk)
    (literalMotion : ∀ k, spiritualReading k → continuous k)
    (length : ∀ k, continuous k → interiorTime k)
    : interiorTime walk := by
  exact length _ (literalMotion _ oracle)

/-- ST I. 63.6, arg. 2 How much time does Origen’s serpent require?. -/
theorem the_serpents_not_being_wicked_at_creation_excludes_a_fall_at_the_next_act_only_if_an_intervening_stage_is_required
    (Kind : Type)
    (origin fall : Kind)
    (earlier : Kind → Kind → Prop)
    (innocent : Kind → Prop)
    (first : innocent origin)
    (changed : ¬ innocent fall)
    (order : origin = fall ∨ earlier origin fall)
    (interval : ∀ x y, earlier x y → (∃ t, earlier x t ∧ earlier t y))
    : earlier origin fall ∧ (∃ t, earlier origin t ∧ earlier t fall) := by
  have ne : origin ≠ fall := fun h => changed (h ▸ first)
  have lt := order.resolve_left ne
  exact ⟨lt,interval _ _ lt⟩

/-- ST I. 63.6, arg. 3 Comparing the human and angelic cases. -/
theorem a_shared_capacity_for_sin_fixes_the_same_kind_of_delay_only_if_capacity_determines_the_timing_of_its_first_exercise
    (Person : Type)
    (angel human : Person)
    (canSin delay : Person → Prop)
    (agents : canSin human ∧ canSin angel)
    (history : delay human)
    (parity : ∀ p q, canSin p → canSin q → delay p → delay q)
    : delay human ∧ delay angel := by
  exact ⟨history,parity _ _ agents.1 agents.2 history⟩

/-- ST I. 63.6, arg. 4 The density premise. -/
theorem distinct_instants_have_an_intermediate_under_a_dense_temporal_order
    (Kind : Type)
    (creation fall : Kind)
    (earlier : Kind → Kind → Prop)
    (sequence : earlier creation fall)
    (dense : ∀ x y, earlier x y → (∃ z, earlier x z ∧ earlier z y))
    : ∃ z, earlier creation z ∧ earlier z fall := by
  exact dense _ _ sequence

/-- ST I. 63.6, s. c. Augustine on standing in the truth. -/
theorem having_been_in_the_truth_without_persevering_establishes_two_conditions_while_leaving_their_temporal_distance_undetermined
    (origin : Nat)
    (inTruth : Nat → Prop)
    (initial : inTruth origin)
    (departure : ¬ inTruth (origin + 1))
    : (∃ t, inTruth t) ∧ (∃ t, ¬ inTruth t) ∧ ¬ (∃ t, origin < t ∧ t < origin + 1) := by
  refine ⟨⟨origin,initial⟩,⟨origin + 1,departure⟩,?_⟩
  intro ⟨t,a,b⟩
  omega

/-- ST I. 63.6, co. The more probable opinion and its two premises. -/
theorem an_unimpeded_meritorious_first_act_would_confirm_the_angel_at_the_next_stage_so_an_actual_fall_requires_an_immediate_obstacle
    (Person : Type)
    (fallen : Person)
    (initialGrace firstFree merit nextGlory immediateObstacle : Person → Prop)
    (created : initialGrace fallen)
    (active : firstFree fallen)
    (worth : ∀ p, initialGrace p → firstFree p → merit p)
    (fruition : ∀ p, merit p → ¬ immediateObstacle p → nextGlory p)
    (unconfirmed : ¬ nextGlory fallen)
    : (initialGrace fallen ∧ merit fallen) ∧ immediateObstacle fallen := by
  have m := worth _ created active
  have h := the_early_fall_on_the_initial_grace_hypothesis Person fallen merit nextGlory immediateObstacle m fruition unconfirmed
  exact ⟨⟨created,m⟩,h⟩

/-- ST I. 63.6, co. What is left open by the other opinion. -/
theorem without_either_initial_grace_or_the_first_free_act_the_rule_awarding_immediate_glory_can_hold_in_a_model_with_a_later_fall
    (grace freeAct : Prop)
    (onset : Nat)
    (missing : ¬ grace ∨ ¬ freeAct)
    (later : onset = 2)
    : ((grace ∧ freeAct) → onset = 1) ∧ (∃ t, 0 < t ∧ t < onset) := by
  constructor
  · intro both
    exact False.elim (missing.elim (fun n => n both.1) (fun n => n both.2))
  · exact ⟨1,by omega,by omega⟩

/-- ST I. 63.6, ad 1 A bodily image for spiritual movement. -/
theorem a_bodily_walk_and_an_instantaneous_turn_of_will_can_share_a_scriptural_image_without_sharing_a_temporal_measure
    (Kind : Type)
    (bodily spiritual : Kind)
    (directed namedWalk extended : Kind → Prop)
    (direction : directed bodily ∧ directed spiritual)
    (figure : ∀ k, directed k → namedWalk k)
    (time : extended bodily ∧ ¬ extended spiritual)
    : (namedWalk bodily ∧ namedWalk spiritual) ∧ ¬ (∀ k, namedWalk k → extended k) := by
  have s := figure _ direction.2
  exact ⟨⟨figure _ direction.1,s⟩,fun all => time.2 (all _ s)⟩

/-- ST I. 63.6, ad 2 The first instant suffices for the qualification. -/
theorem the_first_innocent_stage_and_a_fault_at_its_successor_satisfy_origens_denial_that_the_serpent_was_created_an_enemy
    (origin : Nat)
    (enemy : Nat → Prop)
    (first : ¬ enemy origin)
    (second : enemy (origin + 1))
    : (∃ t, ¬ enemy t ∧ enemy (t + 1)) ∧ ¬ (∃ t, origin < t ∧ t < origin + 1) := by
  refine ⟨⟨origin,first,second⟩,?_⟩
  intro ⟨t,a,b⟩
  omega

/-- ST I. 63.6, ad 2 What the Master’s short delay measures. -/
theorem both_one_tick_and_two_ticks_can_measure_the_same_two_endpoints_without_introducing_a_second_intermediate_angelic_operation
    (Kind : Type)
    (creation fall : Kind)
    (good hostile : Kind → Prop)
    (innocent : good creation)
    (rebellion : hostile fall)
    (opposite : ∀ t, good t → ¬ hostile t)
    : creation ≠ fall ∧ (∃ c1 c2 : Kind → Nat, c1 creation = 0 ∧ c1 fall = 1 ∧ c2 creation = 0 ∧ c2 fall = 2) := by
  have one := Lombard.the_serpents_created_goodness_and_later_hostility_give_distinct_stages_without_fixing_the_measure_between_them creation fall good hostile 1 innocent rebellion opposite (by decide)
  have two := Lombard.the_serpents_created_goodness_and_later_hostility_give_distinct_stages_without_fixing_the_measure_between_them creation fall good hostile 2 innocent rebellion opposite (by decide)
  obtain ⟨c1,z1,t1,_⟩ := one.2.2
  obtain ⟨c2,z2,t2,_⟩ := two.2.2
  exact ⟨one.1,c1,c2,z1,t1,z2,t2⟩

/-- ST I. 63.6, ad 3 Why a human interval does not decide the angelic case. -/
theorem when_a_right_angelic_election_confirms_the_agent_a_fall_later_than_the_next_election_conflicts_with_its_earlier_uprightness
    (Person : Type)
    (angel human : Person)
    (uprightAtNext confirmed laterFalls : Person → Prop)
    (fixity : uprightAtNext angel → confirmed angel)
    (stability : ∀ p, confirmed p → ¬ laterFalls p)
    (history : laterFalls angel)
    (humanCase : uprightAtNext human ∧ laterFalls human)
    : ¬ uprightAtNext angel ∧ ¬ (∀ p, uprightAtNext p → confirmed p) := by
  exact ⟨fun good => stability _ (fixity good) history,fun general => stability _ (general _ humanCase.1) humanCase.2⟩

/-- ST I. 63.6, ad 4 Evening and morning as consecutive operations. -/
theorem the_two_sequences_share_an_evening_act_and_diverge_at_the_next_act_without_an_intermediate_operation
    (Person : Type)
    (faithful rebel : Person)
    (first : Nat)
    (knowsSelf praises dark : Person → Nat → Prop)
    (initial : knowsSelf faithful first ∧ knowsSelf rebel first)
    (split : praises faithful (first + 1) ∧ dark rebel (first + 1))
    (contrary : ∀ p t, praises p t → ¬ dark p t)
    : (knowsSelf faithful first ∧ knowsSelf rebel first) ∧ faithful ≠ rebel ∧ ¬ (∃ t, first < t ∧ t < first + 1) := by
  refine ⟨initial,fun e => contrary _ _ (e ▸ split.1) split.2,?_⟩
  intro ⟨t,x,y⟩
  omega

end Aquinas.Prima
