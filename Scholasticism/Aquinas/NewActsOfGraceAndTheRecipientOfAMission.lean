import Scholasticism.Lombard.MissionsAndGuardiansArguments
import Scholasticism.Lombard.PassionAndRedemption
import Scholasticism.Aquinas.WisdomLoveAndTwoInseparableMissions

namespace Aquinas.Prima

/-- ST I. 43.6, arg. 1 The scope of the evangelist’s qualification. -/
theorem the_grace_of_the_ancient_fathers_is_a_counterexample_only_if_john_denies_every_prior_gift
    (Person : Type)
    (father : Person)
    (hasGrace received invisible : Person → Prop)
    (ancient : hasGrace father)
    (reading : ¬ received father)
    (consequence : ∀ p, invisible p → received p)
    : (hasGrace father ∧ ¬ invisible father) ∧ ¬ (∀ p, hasGrace p → invisible p) := by
  have excluded := fun h => reading (consequence _ h)
  exact ⟨⟨ancient,excluded⟩,fun universal => excluded (universal _ ancient)⟩

/-- ST I. 43.6, arg. 2 Progress through an interval. -/
theorem continuous_growth_would_require_missions_at_every_stage_under_the_objectors_rule
    (Kind : Type)
    (advancing freshMission : Kind → Prop)
    (point : Kind)
    (throughout : ∀ t, advancing t)
    (lapse : ¬ freshMission point)
    : ((∀ t, advancing t → freshMission t) → (∀ t, freshMission t)) ∧ ¬ (∀ t, advancing t → freshMission t) := ⟨fun rule t => rule t (throughout t),fun rule => lapse (rule _ (throughout _))⟩

/-- ST I. 43.6, arg. 3 The distance implied in sending. -/
theorem perfect_union_would_exclude_a_mission_only_under_the_proposed_distance_condition
    (Person : Type)
    (christ blessed : Person)
    (full united distant receives : Person → Prop)
    (state : (full christ ∧ united christ) ∧ (full blessed ∧ united blessed))
    (distance : ∀ p, receives p → distant p)
    (unionRule : ∀ p, united p → ¬ distant p)
    : (¬ receives christ ∧ ¬ receives blessed) ∧ ¬ (∀ p, full p → receives p) := by
  have no := fun p h m => unionRule p h (distance _ m)
  exact ⟨⟨no _ state.1.2,no _ state.2.2⟩,fun law => no _ state.1.2 (law _ state.1.1)⟩

/-- ST I. 43.6, arg. 4 What can be said to have grace. -/
theorem the_sacrament_defeats_an_unqualified_rule_about_everything_that_contains_grace
    (Kind : Type)
    (rite : Kind)
    (containsGrace receivesMission : Kind → Prop)
    (sacrament : containsGrace rite)
    (terminus : ¬ receivesMission rite)
    : (∃ x, containsGrace x ∧ ¬ receivesMission x) ∧ ¬ (∀ x, containsGrace x → receivesMission x) := ⟨⟨rite,sacrament,terminus⟩,fun rule => terminus (rule _ sacrament)⟩

/-- ST I. 43.6, s. c. A purpose and its converse. -/
theorem an_argument_from_sanctification_to_mission_requires_the_connection_in_the_direction_of_reception
    (Person : Type)
    (graced sanctified sentTo : Person → Prop)
    (grace : ∀ p, graced p → sanctified p)
    (mediation : ∀ p, sanctified p → sentTo p)
    : (∀ p, graced p → sentTo p) ∧ (∀ p, ¬ sentTo p → ¬ graced p) := ⟨fun p g => mediation p (grace p g),fun p n g => n (mediation p (grace p g))⟩

/-- ST I. 43.6, co. Indwelling and what is new in the recipient. -/
theorem a_graced_recipient_can_remain_an_abode_between_two_distinct_events_of_innovation
    (Kind : Type)
    (beginning interval newAct : Kind)
    (indwelling innovation mission : Kind → Prop)
    (abode : ∀ t, indwelling t)
    (stages : innovation beginning ∧ ¬ innovation interval ∧ innovation newAct)
    (criterion : ∀ t, mission t ↔ indwelling t ∧ innovation t)
    : (mission beginning ∧ ¬ mission interval ∧ mission newAct) ∧ ¬ (∀ t, indwelling t → mission t) := by
  have no := fun m => stages.2.1 ((criterion _).1 m).2
  exact ⟨⟨(criterion _).2 ⟨abode _,stages.1⟩,no,(criterion _).2 ⟨abode _,stages.2.2⟩⟩,fun law => no (law _ (abode _))⟩

/-- ST I. 43.6, ad 1 Fathers, prophets and Pentecost. -/
theorem pentecost_can_be_the_first_giving_under_its_visible_sign_while_the_fathers_already_received_invisibly
    (Kind : Type)
    (patriarchs pentecost : Kind)
    (given visibleSign : Kind → Prop)
    (earlier : given patriarchs ∧ ¬ visibleSign patriarchs)
    (later : given pentecost ∧ visibleSign pentecost)
    : (patriarchs ≠ pentecost ∧ given patriarchs ∧ given pentecost) ∧ ¬ (∀ t, given t → visibleSign t) := ⟨⟨fun e => earlier.2 (e.symm ▸ later.2),earlier.1,later.1⟩,fun rule => earlier.2 (rule _ earlier.1)⟩

/-- ST I. 43.6, ad 1 Two readings of the disciples’ earlier power. -/
theorem an_earlier_exorcism_counts_against_withholding_the_spirits_miraculous_gift_only_if_its_power_is_attributed_to_the_spirit
    (Kind : Type)
    (exorcism : Kind)
    (beforeEaster exercised fromSpirit : Kind → Prop)
    (event : beforeEaster exorcism ∧ exercised exorcism)
    (interpretation : ∀ e, beforeEaster e → exercised e → fromSpirit e)
    : (∃ e, beforeEaster e ∧ exercised e ∧ fromSpirit e) ∧ ¬ (∀ e, beforeEaster e → ¬ fromSpirit e) := by
  have gift := interpretation _ event.1 event.2
  exact ⟨⟨exorcism,event.1,event.2,gift⟩,fun late => late _ event.1 gift⟩

/-- ST I. 43.6, ad 2 A new use and an increase in intensity. -/
theorem a_new_act_distinguishes_two_readings_of_an_increase_in_sanctifying_grace
    (Kind : Type)
    (freshUse intensification : Kind)
    (growth newUse broad narrow : Kind → Prop)
    (cases : (growth freshUse ∧ newUse freshUse) ∧ (growth intensification ∧ ¬ newUse intensification))
    (allGrowth : ∀ t, broad t ↔ growth t)
    (special : ∀ t, narrow t ↔ growth t ∧ newUse t)
    : (broad freshUse ∧ narrow freshUse) ∧ (broad intensification ∧ ¬ narrow intensification) ∧ (∀ t, narrow t → broad t) := by
  exact ⟨⟨(allGrowth _).2 cases.1.1,(special _).2 cases.1⟩,⟨(allGrowth _).2 cases.2.1,fun h => cases.2.2 ((special _).1 h).2⟩,fun t h => (allGrowth _).2 ((special _).1 h).1⟩

/-- ST I. 43.6, ad 3 Revelation to the blessed. -/
theorem a_newly_revealed_mystery_extends_what_is_known_without_increasing_the_intensity_of_beatitude
    (Person Kind : Type)
    (beginning later : Person)
    (mystery : Kind)
    (knows : Person → Kind → Prop)
    (intensity : Person → Nat)
    (newly : ¬ knows beginning mystery ∧ knows later mystery)
    (retention : ∀ m, knows beginning m → knows later m)
    (fixedReward : intensity beginning = intensity later)
    : ((∀ m, knows beginning m → knows later m) ∧ ¬ (∀ m, knows later m → knows beginning m)) ∧ intensity beginning = intensity later := ⟨⟨retention,fun reverse => newly.1 (reverse _ newly.2)⟩,fixedReward⟩

/-- ST I. 43.6, ad 3 What a blessed angel can still learn. -/
theorem a_later_disclosure_to_a_blessed_angel_cannot_first_supply_what_was_necessary_to_its_existing_beatitude
    (Kind : Type)
    (mystery : Kind)
    (requisite earlier later lovedUnderNewAspect : Kind → Prop)
    (vision : ∀ x, requisite x → earlier x)
    (unrevealed : ¬ earlier mystery)
    (disclosed : later mystery)
    (love : ∀ x, later x → ¬ earlier x → lovedUnderNewAspect x)
    : (¬ requisite mystery ∧ lovedUnderNewAspect mystery) ∧ (∃ x, later x ∧ ¬ earlier x) := by
  have result := Lombard.knowing_all_blessedness_conferring_truths_does_not_exclude_learning_another_mystery mystery requisite earlier later vision unrevealed disclosed
  exact ⟨⟨result.1,love _ disclosed unrevealed⟩,result.2⟩

/-- ST I. 43.6, ad 3 The first instant of Christ’s conception. -/
theorem christs_later_manifestation_of_wisdom_does_not_supply_the_new_gift_required_for_a_further_invisible_mission
    (Kind : Type)
    (wisdom : Kind)
    (presentAtConception shownLater firstAcquiredLater : Kind → Prop)
    (laterMission : Prop)
    (fullness : ∀ g, presentAtConception g)
    (appearance : shownLater wisdom)
    (novelty : ∀ g, firstAcquiredLater g → ¬ presentAtConception g)
    (necessary : laterMission → (∃ g, firstAcquiredLater g))
    : (shownLater wisdom ∧ ¬ firstAcquiredLater wisdom) ∧ ¬ laterMission := by
  have shown := Lombard.later_manifestation_need_not_be_new_acquisition wisdom presentAtConception shownLater firstAcquiredLater (fullness _) appearance novelty
  exact ⟨shown,fun m => (necessary m).elim (fun g acquisition => novelty g acquisition (fullness g))⟩

/-- ST I. 43.6, ad 4 Where the working of the instrument ends. -/
theorem transmitting_grace_as_an_instrument_and_receiving_it_as_its_terminus_differ
    (Kind : Type)
    (rite soul : Kind)
    (actsThrough reaches receivesMission : Kind → Prop)
    (channel : actsThrough rite ∧ ¬ reaches rite)
    (recipient : reaches soul)
    (endRule : ∀ x, receivesMission x ↔ reaches x)
    : (actsThrough rite ∧ ¬ receivesMission rite ∧ receivesMission soul) ∧ rite ≠ soul := by
  exact ⟨⟨channel.1,fun m => channel.2 ((endRule _).1 m),(endRule _).2 recipient⟩,fun e => channel.2 (e.symm ▸ recipient)⟩

end Aquinas.Prima
