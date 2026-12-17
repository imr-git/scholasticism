import Scholasticism.Aquinas.LocalMotionAndTheApplicationOfBodilyCauses

namespace Aquinas.Prima

/-- ST I. 110.4, arg. 1 The force of Gregory’s preposition. -/
theorem a_sign_frequently_worked_through_a_named_order_does_not_identify_its_ministers_as_the_principal_agents
    (Agent Event : Type)
    (minister god : Agent)
    (sign : Event)
    (through principal : Agent → Event → Prop)
    (report : through minister sign)
    (divine : principal god sign)
    (one : ∀ x e, principal x e → x = god)
    (distinction : minister ≠ god)
    : (through minister sign ∧ principal god sign ∧ ¬ principal minister sign) ∧ ¬ (∀ a e, through a e → principal a e) := by
  have no : ¬ principal minister sign := fun h => distinction (one _ _ h)
  exact ⟨⟨report,divine,no⟩,fun f => no (f _ _ report)⟩

/-- ST I. 110.4, arg. 2 Two sources behind the reported agreement. -/
theorem a_similar_visible_result_can_be_sought_by_private_pact_or_under_public_authority_without_equating_the_two_titles
    (Act Appearance Title : Type)
    (pact prayer misuse : Act)
    (seen : Act → Appearance)
    (warrant : Act → Title)
    (same : seen pact = seen prayer)
    (privatePublic : warrant pact ≠ warrant prayer)
    (badges : warrant misuse ≠ warrant prayer)
    : (pact ≠ prayer ∧ misuse ≠ prayer) ∧ ¬ (∀ a b, seen a = seen b → warrant a = warrant b) := by
  exact ⟨⟨fun e => privatePublic (congrArg warrant e),fun e => badges (congrArg warrant e)⟩,fun h => privatePublic (h _ _ same)⟩

/-- ST I. 110.4, arg. 3 The range of the claim about visible things. -/
theorem a_possible_visible_cure_does_not_specify_the_mode_in_which_a_lower_power_could_reach_it
    (Work : Type)
    (cure : Work)
    (naturalKind usualMode exceedsManner exceedsKind visiblyPossible : Work → Prop)
    (possible : naturalKind cure)
    (sudden : ¬ usualMode cure)
    (speed : ∀ x, naturalKind x → ¬ usualMode x → exceedsManner x)
    (distinction : ∀ x, exceedsKind x → ¬ naturalKind x)
    (visible : visiblyPossible cure)
    : (visiblyPossible cure ∧ exceedsManner cure ∧ ¬ exceedsKind cure) ∧ ¬ (∀ e, visiblyPossible e → usualMode e) := by
  have h := the_cure_from_fever_can_exceed_ordinary_nature_in_manner_without_becoming_an_effect_unavailable_in_kind Work cure naturalKind usualMode exceedsManner exceedsKind possible sudden speed distinction
  exact ⟨⟨visible,h.1⟩,fun f => sudden (f _ visible)⟩

/-- ST I. 110.4, arg. 4 The missing exhaustion premise. -/
theorem surpassing_a_bodily_agents_scope_implies_a_miracle_only_if_bodily_causes_exhaust_created_power
    (Event : Type)
    (motion : Event)
    (bodily spiritual createdOrder : Event → Prop)
    (limit : ¬ bodily motion)
    (reach : spiritual motion)
    (inclusion : ∀ e, spiritual e → createdOrder e)
    : (createdOrder motion ∧ ¬ bodily motion) ∧ ¬ (∀ e, createdOrder e → bodily e) := by
  have h := inclusion _ reach
  exact ⟨⟨h,limit⟩,fun f => limit (f _ h)⟩

/-- ST I. 110.4, s. c. Who alone works great wonders?. -/
theorem the_psalms_exclusive_ascription_of_great_wonders_to_god_rules_out_a_second_independent_worker_of_such_a_wonder
    (Agent Event : Type)
    (god angel : Agent)
    (work : Event)
    (great : Event → Prop)
    (independently : Agent → Event → Prop)
    (witness : great work ∧ independently god work)
    (only : ∀ e a, great e → independently a e → a = god)
    (created : angel ≠ god)
    : (independently god work ∧ ¬ independently angel work) ∧ (∀ a, independently a work → a = god) := by
  exact ⟨⟨witness.2,fun h => created (only _ _ witness.1 h)⟩,fun _ h => only _ _ witness.1 h⟩

/-- ST I. 110.4, co. Testing the criterion with a stone. -/
theorem throwing_a_stone_upward_exceeds_the_stones_own_tendency_without_leaving_the_order_of_created_nature
    (Agent Event : Type)
    (thrower : Agent)
    (upward : Event)
    (own : Agent → Event → Prop)
    (creature : Agent → Prop)
    (inCreatedOrder strict accordingToStone : Event → Prop)
    (finite : creature thrower)
    (thrown : own thrower upward)
    (naturalScope : ∀ x e, creature x → own x e → inCreatedOrder e)
    (proper : ∀ e, strict e → ¬ inCreatedOrder e)
    (contrary : ¬ accordingToStone upward)
    : (¬ accordingToStone upward ∧ inCreatedOrder upward ∧ ¬ strict upward) ∧ ¬ (∀ e, ¬ accordingToStone e → strict e) := by
  have n := what_a_creature_does_by_its_own_power_is_within_created_nature Agent Event thrower upward own creature inCreatedOrder strict finite thrown naturalScope proper
  exact ⟨⟨contrary,naturalScope _ _ finite thrown,n⟩,fun h => n (h _ contrary)⟩

/-- ST I. 110.4, co. Completing the exclusive conclusion. -/
theorem the_exclusion_of_each_creature_as_principal_cause_identifies_the_agent_on_the_creator_creature_division
    (Agent Event : Type)
    (god agent : Agent)
    (wonder : Event)
    (created : Agent → Prop)
    (own : Agent → Event → Prop)
    (inCreatedOrder : Event → Prop)
    (division : ∀ a, a ≠ god → created a)
    (work : own agent wonder)
    (scope : ∀ a e, created a → own a e → inCreatedOrder e)
    (miracle : ¬ inCreatedOrder wonder)
    : agent = god ∧ own god wonder := by
  classical
  have same : agent = god := Classical.byContradiction (fun other => miracle (scope _ _ (division _ other) work))
  exact ⟨same,same ▸ work⟩

/-- ST I. 110.4, ad 1 Attribution to a petitioner and to a minister. -/
theorem the_saint_whose_desire_is_answered_and_the_angel_gathering_dust_can_both_be_associated_with_a_work_of_which_god_is_principal
    (Agent : Type)
    (god angel saint : Agent)
    (gathers raises answered associated : Agent → Prop)
    (service : gathers angel)
    (restoration : raises god)
    (rule : ∀ a, raises a → a = god)
    (apart : angel ≠ god)
    (request : answered saint ∧ saint ≠ god)
    (prayerTitle : ∀ a, answered a → associated a)
    (materialTitle : ∀ a, gathers a → associated a)
    : (associated saint ∧ ¬ raises saint) ∧ (associated angel ∧ ¬ raises angel) ∧ raises god := by
  have h := gathering_the_dust_at_resurrection_and_restoring_life_assign_different_acts_to_the_respective_agents Agent angel god gathers raises service restoration rule apart
  exact ⟨⟨prayerTitle _ request.1,fun r => request.2 (rule _ r)⟩,⟨materialTitle _ h.1.1,h.1.2⟩,h.2.1⟩

/-- ST I. 110.4, ad 2 A marvel relative to its observers. -/
theorem an_effect_surprising_to_every_present_witness_can_belong_to_an_unknown_created_power
    (Person Event : Type)
    (wonder : Event)
    (present : Person → Prop)
    (understands : Person → Event → Prop)
    (inCreatedOrder surprising strict : Event → Prop)
    (unknown : ∀ p, present p → ¬ understands p wonder)
    (natural : inCreatedOrder wonder)
    (reaction : (∀ p, present p → ¬ understands p wonder) → surprising wonder)
    (proper : ∀ e, strict e → ¬ inCreatedOrder e)
    : (surprising wonder ∧ ¬ strict wonder) ∧ ¬ (∀ e, (∀ p, present p → ¬ understands p e) → ¬ inCreatedOrder e) := by
  have h := ignorance_of_a_secondary_cause_even_by_every_present_witness_does_not_establish_a_cause_hidden_by_its_nature Person Event wonder present understands inCreatedOrder unknown natural
  exact ⟨⟨reaction unknown,fun m => proper _ m natural⟩,h.2⟩

/-- ST I. 110.4, ad 2 The public badge and the two invocations. -/
theorem using_an_authorized_sign_can_obtain_a_response_without_establishing_the_users_justice_or_success_in_every_case
    (Use : Type)
    (badge sons : Use)
    (publicSign effective upright : Use → Prop)
    (offender : publicSign badge ∧ effective badge ∧ ¬ upright badge)
    (refusal : publicSign sons ∧ ¬ effective sons)
    : (¬ (∀ x, publicSign x → effective x → upright x)) ∧ (¬ (∀ x, publicSign x → effective x)) ∧ badge ≠ sons := by
  exact ⟨fun f => offender.2.2 (f _ offender.1 offender.2.1),fun f => refusal.2 (f _ refusal.1),fun e => refusal.2 (e ▸ offender.2.1)⟩

/-- ST I. 110.4, ad 3 A visible effect reached through bodily means. -/
theorem the_ministers_local_application_of_seeds_accounts_for_a_visible_change_within_the_created_order
    (Act Seed : Type)
    (parent farming angel : Act)
    (uses : Act → Seed → Prop)
    (helps creates moves naturalRoute : Act → Prop)
    (parentCase : ∃ s, uses parent s)
    (farmCase : ∃ s, uses farming s)
    (angelCase : ∃ s, uses angel s)
    (generation : ∀ x s, uses x s → helps x)
    (creation : ∀ x, creates x → (∀ s, ¬ uses x s))
    (application : ∀ s, uses angel s → moves angel)
    (bodily : ∀ x, helps x → moves x → naturalRoute x)
    : (moves angel ∧ helps angel ∧ naturalRoute angel) ∧ ¬ creates angel := by
  have h := bringing_existing_seeds_to_the_right_place_supplies_locomotion_without_making_the_minister_the_creator_of_the_seeds Act Seed parent farming angel uses helps creates moves parentCase farmCase angelCase generation creation application
  exact ⟨⟨h.1.1,h.1.2.1,bodily _ h.1.2.1 h.1.1⟩,h.1.2.2⟩

/-- ST I. 110.4, ad 4 Two orders and one counterexample. -/
theorem exceeding_the_scope_of_bodies_can_be_true_of_an_effect_which_fails_the_stricter_test_of_exceeding_all_creation
    (Event : Type)
    (caseGiven : Event)
    (bodily angelic createdOrder strict : Event → Prop)
    (outside : ¬ bodily caseGiven)
    (spirit : angelic caseGiven)
    (includesBody : ∀ e, bodily e → createdOrder e)
    (includesSpirit : ∀ e, angelic e → createdOrder e)
    (miracle : ∀ e, strict e → ¬ createdOrder e)
    : (∀ e, bodily e → createdOrder e) ∧ (∃ e, createdOrder e ∧ ¬ bodily e) ∧ ¬ (∀ e, ¬ bodily e → strict e) := by
  have inside := includesSpirit _ spirit
  exact ⟨includesBody,⟨caseGiven,inside,outside⟩,fun h => miracle _ (h _ outside) inside⟩

end Aquinas.Prima
