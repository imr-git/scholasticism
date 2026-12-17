import Scholasticism.Aquinas.TheCarpenterTheInstrumentAndTheOrderOfCauses

namespace Aquinas.Prima

/-- ST I. 105.6, arg. 1 Which sense of nature?. -/
theorem the_first_objection_requires_every_departure_from_custom_to_be_against_the_nature_established_by_the_creator
    (Event : Type)
    (graft : Event)
    (customary consistent : Event → Prop)
    (unusual : ¬ customary graft)
    (allowed : consistent graft)
    : (consistent graft ∧ ¬ customary graft) ∧ ¬ (∀ e, consistent e → customary e) := by
  exact ⟨⟨allowed,unusual⟩,fun all => unusual (all _ allowed)⟩

/-- ST I. 105.6, arg. 2 Do the orders of justice and nature coincide?. -/
theorem two_orders_established_by_the_same_source_need_not_have_identical_bounds_on_what_it_can_do
    (Order Event Agent : Type)
    (justice natural : Order)
    (source : Agent)
    (exception : Event)
    (founder : Order → Agent)
    (admits : Order → Event → Prop)
    (origins : founder justice = source ∧ founder natural = source)
    (lawful : admits justice exception)
    (exceptional : ¬ admits natural exception)
    : founder justice = founder natural ∧ justice ≠ natural ∧ ¬ (∀ o1 o2 e, founder o1 = founder o2 → admits o1 e → admits o2 e) := by
  have same := origins.1.trans origins.2.symm
  exact ⟨same,fun eq => exceptional (eq ▸ lawful),fun all => exceptional (all _ _ _ same lawful)⟩

/-- ST I. 105.6, arg. 3 What would count as a change of plan?. -/
theorem altering_a_settled_plan_would_follow_from_a_new_effect_only_if_the_plan_excluded_it
    (Plan Event : Type)
    (earlier later : Plan)
    (event : Event)
    (permits : Plan → Event → Prop)
    (excluded : ¬ permits earlier event)
    (included : permits later event)
    : earlier ≠ later ∧ (∃ e, permits later e ∧ ¬ permits earlier e) := by
  exact ⟨fun eq => excluded (eq ▸ included),⟨event,included,excluded⟩⟩

/-- ST I. 105.6, s. c. Augustine on what creatures usually do. -/
theorem one_divine_act_outside_the_usual_course_refutes_the_claim_that_all_such_acts_follow_it
    (Event : Type)
    (work : Event)
    (divinelyDone usual : Event → Prop)
    (witness : divinelyDone work ∧ ¬ usual work)
    : (∃ e, divinelyDone e ∧ ¬ usual e) ∧ ¬ (∀ e, divinelyDone e → usual e) := by
  exact ⟨⟨work,witness⟩,fun all => witness.2 (all _ witness.1)⟩

/-- ST I. 105.6, co. Household, city and kingdom. -/
theorem a_deed_outside_a_householders_order_can_belong_to_the_city_and_kingdom_without_overturning_either_inclusion
    (Act : Type)
    (civicAct : Act)
    (house city kingdom : Act → Prop)
    (domestic : ∀ a, house a → city a)
    (civic : ∀ a, city a → kingdom a)
    (office : city civicAct ∧ ¬ house civicAct)
    : (∀ a, house a → kingdom a) ∧ kingdom civicAct ∧ ¬ (∀ a, kingdom a → house a) := by
  have k := civic _ office.1
  exact ⟨fun x h => civic _ (domestic _ h),k,fun all => office.2 (all _ k)⟩

/-- ST I. 105.6, co. Two ways of exceeding subordinate causes. -/
theorem bypassing_a_usual_secondary_agent_and_producing_an_effect_beyond_every_such_agent_are_two_different_ways_to_exceed_the_instituted_order
    (Event : Type)
    (bypass extraordinary : Event)
    (usual direct firstOrder inReach : Event → Prop)
    (outside : ¬ usual bypass ∧ ¬ usual extraordinary)
    (agency : direct bypass ∧ direct extraordinary)
    (rule : ∀ e, direct e → firstOrder e)
    (ordinaryKind : inReach bypass)
    (higherKind : ¬ inReach extraordinary)
    : (firstOrder bypass ∧ ¬ usual bypass) ∧ (firstOrder extraordinary ∧ ¬ usual extraordinary) ∧ bypass ≠ extraordinary := by
  have one := an_effect_can_exceed_the_order_of_secondary_causes Event bypass usual direct firstOrder outside.1 agency.1 rule
  have two := an_effect_can_exceed_the_order_of_secondary_causes Event extraordinary usual direct firstOrder outside.2 agency.2 rule
  exact ⟨⟨one.2,one.1⟩,⟨two.2,two.1⟩,fun eq => higherKind (eq ▸ ordinaryKind)⟩

/-- ST I. 105.6, ad 1 The raised weight and the tide. -/
theorem departing_from_the_downward_inclination_does_not_make_the_giver_of_an_inclination_an_external_forcing_agent
    (Event : Type)
    (raised tide : Event)
    (departs givesInclination forced : Event → Prop)
    (up : departs raised ∧ departs tide)
    (origin : ¬ givesInclination raised ∧ givesInclination tide)
    (criterion : ∀ e, forced e ↔ departs e ∧ ¬ givesInclination e)
    : (forced raised ∧ ¬ forced tide) ∧ ¬ (∀ e, departs e → forced e) := by
  have r := (criterion raised).2 ⟨up.1,origin.1⟩
  have n := fun h => ((criterion tide).1 h).2 origin.2
  exact ⟨⟨r,n⟩,fun all => n (all _ up.2)⟩

/-- ST I. 105.6, ad 2 The measure of justice. -/
theorem a_first_cause_which_is_the_rule_of_justice_can_act_beyond_custom_without_acting_unjustly
    (Event : Type)
    (exception : Event)
    (divine just ordinary : Event → Prop)
    (maker : divine exception)
    (rule : ∀ e, divine e → just e)
    (unusual : ¬ ordinary exception)
    : (just exception ∧ ¬ ordinary exception) ∧ ¬ (∀ e, ¬ ordinary e → ¬ just e) := by
  have j := rule _ maker
  exact ⟨⟨j,unusual⟩,fun all => all _ unusual j⟩

/-- ST I. 105.6, ad 3 The reserved exception. -/
theorem a_plan_that_reserved_the_extraordinary_act_from_the_start_can_persist_when_that_act_occurs
    (Event : Type)
    (work : Event)
    (initial later usual actual : Event → Prop)
    (reservation : initial work)
    (fulfilled : actual work ∧ ¬ usual work)
    (agrees : ∀ e, initial e ↔ later e)
    : initial = later ∧ (later work ∧ actual work ∧ ¬ usual work) := by
  exact ⟨funext (fun e => propext (agrees e)),(agrees _).1 reservation,fulfilled⟩

end Aquinas.Prima
