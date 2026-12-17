import Scholasticism.Aquinas.SupplementMercyAndItsConditions

namespace Aquinas.Supplement

/-- ST App. 1.1, co. The practice of intercession. -/
theorem the_common_prayer_and_its_interpretation_require_a_releasable_case
    (Kind : Type)
    (dead : Kind)
    (burden relief blessed damned : Kind → Prop)
    (object : burden dead ∧ relief dead)
    (endOne : ∀ k, blessed k → ¬ burden k)
    (endTwo : ∀ k, damned k → ¬ relief k)
    : ¬ blessed dead ∧ ¬ damned dead := prayer_for_releasable_deceased_points_beyond_the_two_extreme_states Kind dead burden relief blessed damned object.1 object.2 endOne endTwo

/-- ST App. 1.2, co. Two sites of fault and one present place. -/
theorem two_distinct_sites_of_fault_defeat_a_universal_rule_locating_the_one_current_penalty_at_each_site
    (Kind : Type)
    (first second current : Kind)
    (offense : Kind → Prop)
    (one : offense first)
    (two : offense second)
    (distinct : first ≠ second)
    : ¬ (∀ k, offense k → current = k) := fun places => distinct ((places _ one).symm.trans (places _ two))

/-- ST App. 1.2, co. Rank and the reason for punishment. -/
theorem a_subjects_rank_and_the_respect_in_which_penalty_is_due_can_have_different_locations
    (Kind : Type)
    (status fault : Kind)
    (location : Kind → Nat)
    (different : location status ≠ location fault)
    : ¬ (∀ k, location k = location status) := fun all => different (all fault).symm

/-- ST App. 1.3, co. A counterexample to the whole-soul explanation. -/
theorem a_lower_postresurrection_measure_refutes_the_explanation_of_pain_by_wholeness_alone
    (before after : Nat)
    (wholeAlone : Prop)
    (comparison : wholeAlone → after < before)
    (noDecrease : before ≤ after)
    : ¬ wholeAlone := by intro h; have := comparison h; omega

/-- ST App. 1.4, co. Suffrages and knowledge of possible release. -/
theorem asking_for_help_against_a_penalty_defeats_the_ascription_of_complete_ignorance_of_release
    (Person : Type)
    (soul : Person)
    (asks recognizes : Person → Prop)
    (reported : asks soul)
    (practical : ∀ p, asks p → recognizes p)
    : ∃ p, recognizes p ∧ asks p := ⟨soul,practical _ reported,reported⟩

/-- ST App. 1.5, co. Job, Jacob and the scope of angelic ministry. -/
theorem an_angelic_action_during_the_earthly_contest_does_not_extend_that_office_to_posthumous_purification
    (Kind : Type)
    (earthly later : Kind)
    (angelActs : Kind → Prop)
    (jacob : angelActs earthly)
    (laterOffice : ¬ angelActs later)
    : earthly ≠ later ∧ ¬ (∀ k, angelActs k) := ⟨fun e => laterOffice (e ▸ jacob),fun all => laterOffice (all _)⟩

/-- ST App. 1.6, co. The sleeping geometer. -/
theorem sleep_can_suspend_an_act_while_preserving_its_root_and_the_unremitted_fault
    (Person : Type)
    (sleeper : Person)
    (acts roots repents remitted : Person → Prop)
    (sleep : ¬ acts sleeper ∧ roots sleeper)
    (geometry : ¬ repents sleeper)
    (requirement : ∀ p, remitted p → repents p)
    : (∃ p, ¬ acts p ∧ roots p) ∧ ¬ remitted sleeper := ⟨⟨sleeper,sleep⟩,fun h => geometry (requirement _ h)⟩

/-- ST App. 1.6, co. Voluntariness and enjoyment as an end. -/
theorem voluntarily_taking_pleasure_in_a_lesser_good_does_not_yet_make_it_the_ultimate_end
    (Kind : Type)
    (act : Kind)
    (pleased finalEnd mortal : Kind → Prop)
    (chosenCase : pleased act ∧ ¬ finalEnd act)
    (criterion : ∀ k, mortal k → finalEnd k)
    : ¬ mortal act ∧ ¬ (∀ k, pleased k → mortal k) := ⟨fun h => chosenCase.2 (criterion _ h),fun all => chosenCase.2 (criterion _ (all _ chosenCase.1))⟩

/-- ST App. 1.6, co. The proposed cause of expiation. -/
theorem the_accepted_account_limits_expiation_to_guilt_compatible_with_grace
    (Kind : Type)
    (venial mortal : Kind)
    (compatible expiable : Kind → Prop)
    (lesser : compatible venial)
    (grave : ¬ compatible mortal)
    (operation : ∀ k, expiable k ↔ compatible k)
    : expiable venial ∧ ¬ expiable mortal := ⟨(operation _).2 lesser,fun h => grave ((operation _).1 h)⟩

/-- ST App. 2.1, arg. 1 The meaning of supplicium in the objection. -/
theorem reading_every_supplicium_as_sensible_applies_the_cited_sentence_to_bodily_pain
    (Kind : Type)
    (childPenalty : Kind)
    (calledSupplicium lasts sensory : Kind → Prop)
    (citation : calledSupplicium childPenalty ∧ lasts childPenalty)
    (gloss : ∀ k, calledSupplicium k → sensory k)
    : sensory childPenalty ∧ lasts childPenalty := ⟨gloss _ citation.1,citation.2⟩

/-- ST App. 2.1, arg. 2 The objector’s ranking of fault. -/
theorem ranking_fault_by_loss_of_grace_would_transfer_the_venial_penalty_under_an_upward_closure_rule
    (Kind : Type)
    (venial inherited : Kind)
    (rank : Kind → Nat)
    (sensory : Kind → Prop)
    (worse : rank venial < rank inherited)
    (lesser : sensory venial)
    (transfer : ∀ x y, rank x < rank y → sensory x → sensory y)
    : sensory inherited := transfer _ _ worse lesser

/-- ST App. 2.1, arg. 3 The inference from the present life. -/
theorem a_monotone_rule_for_sensible_pain_across_death_would_propagate_its_earthly_instance
    (earthly later : Nat)
    (present : 0 < earthly)
    (transfer : earthly ≤ later)
    : 0 < later := Nat.lt_of_lt_of_le present transfer

/-- ST App. 2.1, arg. 4 The proposed analogy of turning toward an object. -/
theorem transferring_the_consequence_of_actual_turning_to_concupiscence_requires_a_common_ground
    (Kind : Type)
    (actual disposition : Kind)
    (sameGround sensory : Kind → Prop)
    (model : sameGround actual ∧ sameGround disposition)
    (effect : ∀ k, sameGround k → sensory k)
    : sensory actual ∧ sensory disposition := ⟨effect _ model.1,effect _ model.2⟩

/-- ST App. 2.1, arg. 5 The two branches of the objection about bodies. -/
theorem the_objectors_exhaustive_division_still_needs_an_active_cause_in_the_passible_branch
    (passible glorious originalJustice active suffers : Prop)
    (division : passible ∨ glorious ∨ originalJustice)
    (status : ¬ glorious ∧ ¬ originalJustice)
    (cause : active)
    (passion : passible → active → suffers)
    : passible ∧ suffers := by have p : passible := division.resolve_right (fun h => h.elim status.1 status.2); exact ⟨p,passion p cause⟩

/-- ST App. 2.1, s. c. 2 Pleasure and operation in the two authorities. -/
theorem revelations_measure_and_the_ethics_on_pleasure_exclude_a_sensible_penalty_without_personal_operation
    (Person : Type)
    (child : Person)
    (acts delights sensory : Person → Prop)
    (inactive : ¬ acts child)
    (aristotle : ∀ p, delights p → acts p)
    (apocalypse : ∀ p, sensory p → delights p)
    : ¬ delights child ∧ ¬ sensory child := ⟨fun h => inactive (aristotle _ h),fun h => inactive (aristotle _ (apocalypse _ h))⟩

/-- ST App. 2.2, arg. 1 The scope of Chrysostom’s comparison. -/
theorem the_comparison_taken_from_chrysostom_yields_grief_only_if_its_scope_includes_the_children
    (Person : Type)
    (child : Person)
    (lacks : Person → Prop)
    (fire grief : Person → Nat)
    (loss : lacks child)
    (transferred : ∀ p, lacks p → fire p < grief p)
    : 0 < grief child := Nat.lt_of_le_of_lt (Nat.zero_le _) (transferred _ loss)

/-- ST App. 2.2, arg. 2 The force assigned to wishing. -/
theorem treating_the_wish_for_vision_as_complete_supplies_the_middle_term_for_grief
    (right wishes absent grieves : Prop)
    (will : right)
    (aim : right → wishes)
    (loss : absent)
    (frustration : wishes → absent → grieves)
    : wishes ∧ grieves := ⟨aim will,frustration (aim will) loss⟩

/-- ST App. 2.2, arg. 2 The objection from inheritance and bodily integrity. -/
theorem innocent_loss_of_inheritance_is_a_counterexample_to_the_proposed_explanation_by_absence_of_fault
    (Person : Type)
    (heir : Person)
    (responsible grieves : Person → Prop)
    (chosenCase : ¬ responsible heir ∧ grieves heir)
    : ¬ (∀ p, ¬ responsible p → ¬ grieves p) := fun all => (all _ chosenCase.1) chosenCase.2

/-- ST App. 2.2, arg. 3 The objector’s symmetrical measure. -/
theorem a_quantitative_symmetry_between_christ_and_adam_would_transfer_a_positive_effect
    (benefit sorrow : Nat)
    (gift : 0 < benefit)
    (parity : sorrow = benefit)
    : 0 < sorrow := parity.symm ▸ gift

/-- ST App. 2.2, arg. 4 The object of natural love. -/
theorem natural_knowledge_and_love_yield_grief_only_under_the_assumption_of_entire_absence
    (knows loves absent grief : Prop)
    (knowledge : knows)
    (toLove : knows → loves)
    (separation : absent)
    (sorrow : loves → absent → grief)
    : loves ∧ grief := ⟨toLove knowledge,sorrow (toLove knowledge) separation⟩

/-- ST App. 2.2, co. The first proposed explanation of peace. -/
theorem the_first_opinion_requires_ignorance_of_a_good_within_the_reach_of_the_separated_reason
    (Kind : Type)
    (loss : Kind)
    (accessible knows : Kind → Prop)
    (withinReach : accessible loss)
    (capacity : ∀ k, accessible k → knows k)
    : knows loss ∧ ¬ (∀ k, accessible k → ¬ knows k) := ⟨capacity _ withinReach,fun all => (all _ withinReach) (capacity _ withinReach)⟩

/-- ST App. 2.2, co. The second proposed explanation of peace. -/
theorem the_second_opinions_mitigated_grief_conflicts_with_the_severity_it_assigns_to_an_irrecoverable_loss
    (grief mildBound : Nat)
    (feels : Prop)
    (mild : grief ≤ mildBound)
    (measure : feels → mildBound < grief)
    : ¬ feels := by intro h; have := measure h; omega

/-- ST App. 2.2, co. The shared measure for two kinds of pain. -/
theorem absence_of_personal_delight_removes_the_common_ground_of_external_and_internal_penal_pain
    (personalDelight outward inward : Prop)
    (inheritance : ¬ personalDelight)
    (measure : (outward ∨ inward) → personalDelight)
    : ¬ outward ∧ ¬ inward := ⟨fun h => inheritance (measure (Or.inl h)),fun h => inheritance (measure (Or.inr h))⟩

end Aquinas.Supplement
