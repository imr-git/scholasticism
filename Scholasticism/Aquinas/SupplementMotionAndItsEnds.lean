import Scholasticism.Aquinas.SupplementExtentAndTouch

namespace Aquinas.Supplement

/-- ST Suppl. 84.1, arg. 1 The clouds and the angelic bearers. -/
theorem being_carried_would_exclude_agility_only_if_every_instance_of_carriage_indicated_dependence
    (Person : Type)
    (saint : Person)
    (carried dependent agile : Person → Prop)
    (gloss : carried saint)
    (necessity : ∀ x, carried x → dependent x)
    (sufficiency : ∀ x, agile x → ¬ dependent x)
    : ¬ agile saint := fun h => sufficiency _ h (necessity _ gloss)

/-- ST Suppl. 84.1, arg. 2 Natural direction and fatigue. -/
theorem motion_in_multiple_directions_would_require_labour_if_every_departure_from_one_natural_direction_were_laborious
    (Kind : Type)
    (move : Kind)
    (naturalDirection laborious agile : Kind → Prop)
    (departure : ¬ naturalDirection move)
    (opposition : ∀ m, ¬ naturalDirection m → laborious m)
    (ease : ∀ m, agile m → ¬ laborious m)
    : ¬ agile move := fun h => ease _ h (opposition _ departure)

/-- ST Suppl. 84.1, arg. 3 Sensation as a nobler animal operation. -/
theorem the_priority_of_sensation_would_exclude_a_gift_of_motion_only_under_the_objections_separate_gift_rule
    (namedSensoryGift namedMotorGift : Prop)
    (noDistinctName : ¬ namedSensoryGift)
    (priority : namedMotorGift → namedSensoryGift)
    : ¬ namedMotorGift := fun h => noDistinctName (priority h)

/-- ST Suppl. 84.1, arg. 4 How far does the instrument’s shape determine its operation?. -/
theorem unchanged_shape_and_size_entail_unchanged_speed_only_if_morphology_completely_determines_the_moving_disposition
    (Kind : Type)
    (earlier later : Kind)
    (shape size speed : Kind → Nat)
    (design : Nat → Nat → Nat)
    (form : shape earlier = shape later)
    (magnitude : size earlier = size later)
    (exhaustive : ∀ x, speed x = design (shape x) (size x))
    : speed earlier = speed later := by rw [exhaustive earlier,exhaustive later,form,magnitude]

/-- ST Suppl. 84.1, s. c. 1 Raised in power. -/
theorem reading_raised_in_power_as_lively_mobility_supports_agility_under_the_glosss_interpretation
    (Person : Type)
    (saint : Person)
    (raisedInPower livelyMobile ready : Person → Prop)
    (paul : raisedInPower saint)
    (gloss : ∀ x, raisedInPower x → livelyMobile x)
    (mobility : ∀ x, livelyMobile x → ready x)
    : livelyMobile saint ∧ ready saint := ⟨gloss _ paul,mobility _ (gloss _ paul)⟩

/-- ST Suppl. 84.1, s. c. 2 Spirituality and sluggish operation. -/
theorem excluding_sluggishness_gives_agility_if_the_two_exhaust_the_relevant_modes_of_obedience
    (Person : Type)
    (saint : Person)
    (spiritual sluggish agile : Person → Prop)
    (wording : spiritual saint)
    (spiritualRule : ∀ x, spiritual x → ¬ sluggish x)
    (contrast : agile saint ∨ sluggish saint)
    : agile saint := contrast.resolve_right (spiritualRule _ wording)

/-- ST Suppl. 84.1, co. The soul as form and as mover. -/
theorem the_souls_formal_role_and_its_capacity_to_move_the_body_explain_two_distinct_gifts
    (Kind : Type)
    (body : Kind)
    (instrument formed corporeal ready : Kind → Prop)
    (operates : instrument body)
    (order : ∀ k, instrument k → formed k)
    (nature : ∀ k, formed k → corporeal k)
    (gift : ∀ k, formed k → instrument k → ready k)
    : corporeal body ∧ ready body := by
  have h := spiritual_subjection_as_to_being_precedes_the_souls_use_of_the_body_as_mover Kind body instrument formed corporeal operates order nature
  exact ⟨h.2,gift _ h.1 operates⟩

/-- ST Suppl. 84.1, co. The rejected celestial explanation. -/
theorem the_fifth_element_proposal_for_agility_inherits_the_constituent_objection_already_applied_to_subtlety
    (celestial dominance naturalSource : Prop)
    (composition : ¬ celestial)
    (source : naturalSource → dominance)
    (condition : dominance → celestial)
    : ¬ naturalSource := the_earlier_exclusion_of_a_celestial_constituent_also_blocks_a_celestial_source_of_subtlety celestial dominance naturalSource composition source condition

/-- ST Suppl. 84.1, ad 1 Carriage as an expression of reverence. -/
theorem ceremonial_carriage_is_compatible_with_the_travellers_own_power_to_move
    (Person : Type)
    (saint : Person)
    (carried selfMoving needsBearer : Person → Prop)
    (honour : carried saint ∧ selfMoving saint)
    (independent : ∀ x, selfMoving x → ¬ needsBearer x)
    : ¬ (∀ x, carried x → needsBearer x) := fun h => independent _ honour.2 (h _ honour.1)

/-- ST Suppl. 84.1, ad 2 Perfect governance and effort. -/
theorem sufficient_power_and_a_fully_disposed_instrument_leave_no_unmet_demand_in_the_effort_model
    (demand power readiness : Nat)
    (adequate : demand ≤ power + readiness)
    : demand - (power + readiness) = 0 := by omega

/-- ST Suppl. 84.1, ad 3 The range of agility. -/
theorem readiness_for_all_operations_encompasses_sensation_as_well_as_local_movement
    (Kind : Type)
    (perception movement : Kind)
    (commanded served : Kind → Prop)
    (operations : commanded perception ∧ commanded movement)
    (generalGift : ∀ k, commanded k → served k)
    : served perception ∧ served movement := ⟨generalGift _ operations.1,generalGift _ operations.2⟩

/-- ST Suppl. 84.1, ad 4 The additional disposition. -/
theorem the_same_shape_and_size_can_accompany_a_new_disposition_for_action
    (Kind : Type)
    (old new : Kind)
    (shape size readiness : Kind → Nat)
    (same : shape old = shape new ∧ size old = size new)
    (change : readiness old ≠ readiness new)
    : ¬ (∀ a b, shape a = shape b → size a = size b → readiness a = readiness b) := fun h => change (h _ _ same.1 same.2)

/-- ST Suppl. 84.2, arg. 1 Motion as the act of what is imperfect. -/
theorem no_motion_follows_only_if_every_incompleteness_of_location_counts_as_a_defect_of_glory
    (Kind : Type)
    (body : Kind)
    (moves incomplete defect : Kind → Prop)
    (aristotle : ∀ k, moves k → incomplete k)
    (identity : ∀ k, incomplete k → defect k)
    (glory : ¬ defect body)
    : ¬ moves body := fun h => glory (identity _ (aristotle _ h))

/-- ST Suppl. 84.2, arg. 2 Augustine on the fulfilment of desire. -/
theorem absence_of_absolute_need_excludes_motion_only_if_every_intended_end_responds_to_such_a_need
    (Kind : Type)
    (event : Kind)
    (movement pursuesEnd absoluteNeed : Kind → Prop)
    (ends : ∀ e, movement e → pursuesEnd e)
    (necessity : ∀ e, pursuesEnd e → absoluteNeed e)
    (plenty : ¬ absoluteNeed event)
    : ¬ movement event := fun h => plenty (necessity _ (ends _ h))

/-- ST Suppl. 84.2, arg. 3 Participation in divine goodness without motion. -/
theorem a_ranking_of_participation_through_motion_does_not_by_itself_rank_every_other_use_of_motion
    (Kind : Type)
    (action : Kind)
    (moves forParticipation : Kind → Prop)
    (transfer : ∀ e, moves e → forParticipation e)
    (completeAlready : ¬ forParticipation action)
    : ¬ moves action := fun h => completeAlready (transfer _ h)

/-- ST Suppl. 84.2, arg. 4 A stable soul and its body. -/
theorem stability_of_the_soul_excludes_bodily_motion_only_under_an_unqualified_transfer_of_stability
    (fixedInGod stableInternally movesLocally : Prop)
    (adherence : fixedInGod)
    (overflow : fixedInGod → stableInternally)
    (transfer : stableInternally → ¬ movesLocally)
    : ¬ movesLocally := transfer (overflow adherence)

/-- ST Suppl. 84.2, arg. 5 Dignity, its appointed place and actual occupancy. -/
theorem a_fixed_entitlement_to_a_place_would_fix_actual_occupancy_only_if_the_two_always_coincided
    (Kind : Type)
    (person : Kind)
    (assigned occupied : Kind → Nat)
    (before after : Nat)
    (merit : assigned person = before)
    (continuous : occupied person = assigned person)
    (destination : after ≠ before)
    : occupied person ≠ after := fun h => destination (h.symm.trans (continuous.trans merit))

/-- ST Suppl. 84.2, s. c. 1 Isaiah’s runners and Wisdom’s sparks. -/
theorem the_images_of_running_and_flying_supply_motion_without_fatigue
    (Person : Type)
    (saint : Person)
    (runs moves fatigued : Person → Prop)
    (isaiah : runs saint ∧ ¬ fatigued saint)
    (motion : ∀ x, runs x → moves x)
    : ∃ x, moves x ∧ ¬ fatigued x := ⟨saint,motion _ isaiah.1,isaiah.2⟩

/-- ST Suppl. 84.2, co. Required ascent and probable later journeys. -/
theorem the_ascent_from_earth_to_heaven_requires_at_least_one_change_of_site
    (before after earth heaven : Nat)
    (site : Nat → Nat)
    (initialSite : site before = earth)
    (finalSite : site after = heaven)
    (distinctSites : earth ≠ heaven)
    : ¬ (∀ t, site t = site before) := fun h => distinctSites (initialSite.symm.trans ((h after).symm.trans finalSite))

/-- ST Suppl. 84.2, co. The final good at different places. -/
theorem a_change_of_site_preserves_beatitude_when_its_object_is_present_at_both_sites
    (a b : Nat)
    (godPresent beatified : Nat → Prop)
    (differentSites : a ≠ b)
    (omnipresent : ∀ p, godPresent p)
    (vision : ∀ p, godPresent p → beatified p)
    : beatified a ∧ beatified b ∧ a ≠ b := ⟨vision _ (omnipresent _),vision _ (omnipresent _),differentSites⟩

/-- ST Suppl. 84.2, ad 1 What changes in local movement. -/
theorem motion_can_change_site_while_preserving_the_same_subject_and_its_intrinsic_measure
    (person firstSite laterSite : Nat)
    (movement : firstSite ≠ laterSite)
    : subjectAtSite person firstSite ≠ subjectAtSite person laterSite ∧ siteOfOccurrence (subjectAtSite person firstSite) ≠ siteOfOccurrence (subjectAtSite person laterSite) := ⟨fun h => movement (congrArg Prod.snd h),movement⟩

/-- ST Suppl. 84.2, ad 2 Absolute and qualified need. -/
theorem a_motion_can_be_needed_to_display_a_power_without_being_needed_to_preserve_beatitude
    (moves displays blessedAtRest : Prop)
    (occasion : ¬ moves ∧ blessedAtRest)
    (manifestation : displays → moves)
    : blessedAtRest ∧ ¬ displays := ⟨occasion.2,fun h => occasion.1 (manifestation h)⟩

/-- ST Suppl. 84.2, ad 3 The comparison with the heavens revisited. -/
theorem motion_to_demonstrate_a_power_need_not_acquire_the_good_already_possessed
    (humanDisplay heavenlyGeneration heavenlyDisplay acquisition : Prop)
    (goodAlready : ¬ acquisition)
    (showsPower : humanDisplay)
    (cosmicEnd : heavenlyDisplay → heavenlyGeneration)
    (finalState : ¬ heavenlyGeneration)
    : (humanDisplay ∧ ¬ acquisition) ∧ ¬ heavenlyDisplay := ⟨⟨showsPower,goodAlready⟩,fun h => finalState (cosmicEnd h)⟩

/-- ST Suppl. 84.2, ad 4 Stability preserved during local motion. -/
theorem fixed_interior_perfection_can_be_carried_between_distinct_sites
    (person firstSite laterSite : Nat)
    (perfection : Nat → Prop)
    (movement : firstSite ≠ laterSite)
    (fixedGood : perfection person)
    : perfection person ∧ subjectAtSite person firstSite ≠ subjectAtSite person laterSite := ⟨fixedGood,(motion_can_change_site_while_preserving_the_same_subject_and_its_intrinsic_measure _ _ _ movement).1⟩

/-- ST Suppl. 84.2, ad 5 The appointed place as an accidental reward. -/
theorem retaining_title_to_a_place_can_ground_joy_even_during_absence
    (appointed actualSite : Nat)
    (due joy : Nat → Prop)
    (title : due appointed)
    (absent : actualSite ≠ appointed)
    (ground : ∀ p, due p → joy p)
    : joy appointed ∧ actualSite ≠ appointed := ⟨ground _ title,absent⟩

end Aquinas.Supplement
