import Scholasticism.Lombard.MissionsAndGuardiansArguments
import Scholasticism.Aquinas.TheCommandThePlaceOfServiceAndTheEndOfAMission

namespace Aquinas.Prima

/-- ST I. 112.2, arg. 1 The scope of every in Hebrews. -/
theorem the_universal_scope_of_ministering_in_hebrews_entails_everyones_external_mission_only_with_a_premise_about_the_mode_of_service
    (Agent : Type)
    (chief : Agent)
    (spirit serves sentOut : Agent → Prop)
    (rank : spirit chief)
    (universal : ∀ x, spirit x → serves x)
    (remains : ¬ sentOut chief)
    : (serves chief ∧ ¬ sentOut chief) ∧ ¬ (∀ x, serves x → sentOut x) ∧ ¬ (∀ x, spirit x → sentOut x) := by
  have h := universal _ rank
  exact ⟨⟨h,remains⟩,(fun r => remains (r _ h)),fun r => remains (r _ rank)⟩

/-- ST I. 112.2, arg. 2 The seraph who flies to Isaiah. -/
theorem the_flight_of_one_named_seraph_establishes_a_high_angelic_mission_only_if_the_operational_name_fixes_the_rank
    (Agent : Type)
    (envoy : Agent)
    (calledBurning flies highest : Agent → Prop)
    (passage : calledBurning envoy ∧ flies envoy)
    (lowerReading : ¬ highest envoy)
    : ((∀ x, calledBurning x → highest x) → (∃ x, flies x ∧ highest x)) ∧ ¬ (∀ x, calledBurning x → highest x) := by
  exact ⟨(fun r => ⟨envoy,passage.2,r _ passage.1⟩),fun r => lowerReading (r _ passage.1)⟩

/-- ST I. 112.2, arg. 3 The proposed descent in rank. -/
theorem a_divine_mission_and_precedence_in_rank_do_not_entail_a_ministerial_assignment_to_each_lesser_agent
    (Agent : Type)
    (son high : Agent)
    (sentByOrigin requiredToServe : Agent → Prop)
    (exceeds : Agent → Agent → Prop)
    (divine : sentByOrigin son ∧ ¬ requiredToServe son)
    (rank : exceeds son high)
    : (exceeds son high ∧ sentByOrigin son) ∧ ¬ (∀ x, sentByOrigin x → requiredToServe x) := by
  exact ⟨⟨rank,divine.1⟩,fun r => divine.2 (r _ divine.1)⟩

/-- ST I. 112.2, arg. 4 The consequence of excluding every superior. -/
theorem if_every_agent_with_a_subordinate_were_excluded_only_the_lowest_could_execute_a_mission
    (Agent : Type)
    (last first second : Agent)
    (lower : Agent → Agent → Prop)
    (sentOut : Agent → Prop)
    (chain : ∀ x, x ≠ last → (∃ y, lower y x))
    (distinct : first ≠ second)
    (envoys : sentOut first ∧ sentOut second)
    : ¬ (∀ x y, lower y x → ¬ sentOut x) := by
  classical
  intro r
  have unique : ∀ x, sentOut x → x = last := by
    intro x hx
    by_contra ne
    obtain ⟨y,hy⟩ := chain _ ne
    exact r _ _ hy hx
  exact distinct ((unique _ envoys.1).trans (unique _ envoys.2).symm)

/-- ST I. 112.2, s. c. What Gregory expressly affirms. -/
theorem gregorys_certain_case_of_angel_sending_angel_does_not_identify_which_agent_personally_purified_isaiah
    (Agent : Type)
    (sender envoy : Agent)
    (commissions : Agent → Agent → Prop)
    (addresses : Agent → Prop)
    (command : commissions sender envoy)
    (apart : ∀ p, ¬ commissions p p)
    (task : addresses envoy)
    : (sender ≠ envoy ∧ (∃ p r, commissions p r ∧ addresses r)) ∧ (∃ high : Agent → Prop, ¬ high sender ∧ ¬ high envoy) := by
  have h := Lombard.the_command_in_zechariah_establishes_a_second_angelic_agent_without_identifying_the_order_of_isaiahs_messenger sender envoy commissions addresses command apart task
  exact ⟨h.1,h.2.2⟩

/-- ST I. 112.2, co. Exceptions to the ordinary course. -/
theorem the_two_grounds_for_passing_over_a_natural_cause_do_not_extend_to_an_unobservable_bypass_of_the_order_of_grace
    (Event : Type)
    (miracle bypass : Event)
    (possible actual groundAbove perceptible confirms : Event → Prop)
    (natural : actual miracle ∧ groundAbove miracle)
    (power : possible bypass)
    (highest : ¬ groundAbove bypass)
    (hidden : ¬ perceptible bypass)
    (sign : ∀ e, confirms e → perceptible e)
    (rationale : ∀ e, actual e → groundAbove e ∨ confirms e)
    : (actual miracle ∧ possible bypass ∧ ¬ actual bypass) ∧ ¬ (∀ e, possible e → actual e) := by
  have n : ¬ actual bypass := fun h => (rationale _ h).elim highest (fun c => hidden (sign _ c))
  exact ⟨⟨natural.1,power,n⟩,fun r => n (r _ power)⟩

/-- ST I. 112.2, co. Two orders in judging an extraordinary effect. -/
theorem rain_from_clouds_can_bypass_one_class_of_bodily_causes_without_leaving_the_whole_created_order
    (Event : Type)
    (rain restoration : Event)
    (usesUsual reachedByCreature signOfGrace : Event → Prop)
    (rainfall : ¬ usesUsual rain ∧ reachedByCreature rain)
    (healing : ¬ reachedByCreature restoration ∧ signOfGrace restoration)
    : (¬ usesUsual rain ∧ reachedByCreature rain) ∧ rain ≠ restoration ∧ ¬ (∀ e, ¬ usesUsual e → ¬ reachedByCreature e) := by
  exact ⟨rainfall,(fun eq => healing.1 (eq ▸ rainfall.2)),fun rule => rule _ rainfall.1 rainfall.2⟩

/-- ST I. 112.2, co. Gabriel and the greatest announcement. -/
theorem the_annunciation_provides_a_maximal_charge_whose_execution_does_not_require_a_messenger_of_the_highest_order
    (Agent Work : Type)
    (gabriel : Agent)
    (annunciation : Work)
    (performs : Agent → Work → Prop)
    (archangel highest : Agent → Prop)
    (maximal : Work → Prop)
    (mission : performs gabriel annunciation)
    (named : archangel gabriel)
    (ranks : ∀ x, archangel x → ¬ highest x)
    (dignity : maximal annunciation)
    : (∃ x, performs x annunciation ∧ ¬ highest x) ∧ ¬ (∀ x w, performs x w → maximal w → highest x) := by
  have h := the_highest_ministry_need_not_require_an_angel_of_the_highest_order Agent Work gabriel annunciation performs archangel highest mission named ranks
  exact ⟨h,fun r => ranks _ named (r _ _ mission dignity)⟩

/-- ST I. 112.2, ad 1 Those who pass on a command and those who carried the Law. -/
theorem the_relay_of_a_command_and_the_law_giving_messengers_explain_two_different_scopes_of_service_in_hebrews
    (Rank : Type)
    (high middle low : Rank)
    (transmits : Rank → Rank → Prop)
    (appears lower serves gaveLaw : Rank → Prop)
    (first : transmits high middle)
    (second : transmits middle low)
    (mission : appears low)
    (attendance : ¬ appears high)
    (lowMember : lower low)
    (scope : ∀ r, lower r → appears r)
    (service : ∀ r, appears r → serves r)
    (conveys : ∀ p r, transmits p r → serves p)
    (historical : ∀ r, gaveLaw r → lower r)
    (witness : gaveLaw low)
    : (serves high ∧ serves middle ∧ serves low) ∧ (∀ r, gaveLaw r → serves r) ∧ ¬ gaveLaw high ∧ gaveLaw low ∧ ¬ (∀ r, serves r → appears r) := by
  have h := Lombard.the_ministering_spirits_of_hebrews_can_be_counted_by_participation_in_the_command_or_by_members_of_the_outwardly_sent_orders high middle low transmits appears lower serves first second mission attendance lowMember scope service conveys
  exact ⟨h.1,(fun r g => h.2.1 _ (historical _ g)),(fun g => h.2.2.2.2.1 (historical _ g)),witness,h.2.2.2.1⟩

/-- ST I. 112.2, ad 2 Two readings of the burning coal. -/
theorem the_title_from_burning_and_the_attribution_of_purification_remain_distinct_from_the_rank_of_its_immediate_agent
    (Agent : Type)
    (subordinate chief : Agent)
    (burns highest named credited : Agent → Prop)
    (shares : Agent → Agent → Prop)
    (fire : burns subordinate)
    (superior : ¬ burns chief)
    (lower : ¬ highest subordinate)
    (rank : highest chief)
    (office : ∀ p, burns p → named p)
    (taught : shares chief subordinate)
    (explained : ∀ p r, shares p r → burns r → credited p)
    : (named subordinate ∧ ¬ highest subordinate) ∧ (credited chief ∧ ¬ burns chief) ∧ ¬ (∀ p, named p → highest p) ∧ ¬ (∀ p, credited p → burns p) := by
  have h := Lombard.in_the_two_readings_of_isaiahs_seraph_the_name_can_derive_from_the_work_or_the_work_can_be_credited_to_a_higher_cause subordinate chief burns highest named credited shares fire superior lower rank office taught explained
  exact ⟨h.1,h.2.1,h.2.2.2⟩

/-- ST I. 112.2, ad 3 An equivocation about being sent. -/
theorem a_mission_by_origin_can_preserve_equality_with_the_sender_while_ministerial_subordination_is_a_further_relation
    (Agent Kind : Type)
    (father son : Agent)
    (sent : Agent → Agent → Prop)
    (nature : Agent → Kind)
    (naturallySubordinate : Agent → Agent → Prop)
    (origin : sent father son)
    (one : nature father = nature son)
    (inequality : ∀ x y, naturallySubordinate x y → nature x ≠ nature y)
    : (sent father son ∧ ¬ naturallySubordinate father son) ∧ ¬ (∀ x y, sent x y → naturallySubordinate x y) := by
  have different := Lombard.a_mission_can_manifest_origin_without_inferior_nature father son sent nature origin one
  exact ⟨⟨origin,fun h => inequality _ _ h one⟩,fun r => different (fun x y s => inequality _ _ (r _ _ s))⟩

/-- ST I. 112.2, ad 4 Different offices for unequal executors. -/
theorem two_unequal_envoys_can_each_execute_a_charge_immediately_when_their_charges_are_graded
    (Agent Work : Type)
    (high low : Agent)
    (greater lesser : Work)
    (carries : Agent → Work → Prop)
    (rank : Agent → Nat)
    (grade : Work → Nat)
    (tasks : carries high greater ∧ carries low lesser)
    (degrees : grade lesser < grade greater)
    (fitsRank : ∀ x y w v, carries x w → carries y v → grade w < grade v → rank x < rank y)
    : (rank low < rank high ∧ low ≠ high) ∧ (∃ x y w v, x ≠ y ∧ carries x w ∧ carries y v) := by
  have lt := fitsRank _ _ _ _ tasks.2 tasks.1 degrees
  have d : low ≠ high := fun e => (Nat.ne_of_lt lt) (congrArg rank e)
  exact ⟨⟨lt,d⟩,⟨low,high,lesser,greater,d,tasks.2,tasks.1⟩⟩

end Aquinas.Prima
