import Scholasticism.Aquinas.SupplementThreatsMembershipAndPerseverance

namespace Aquinas.Supplement

/-- ST Suppl. 99.5, arg. 1 James and the beatitude of the merciful. -/
theorem a_promise_of_mercy_rules_out_everlasting_penalty_only_if_the_promised_mercy_always_entails_total_release
    (Person : Type)
    (gives receivesMercy released : Person → Prop)
    (promise : ∀ p, gives p → receivesMercy p)
    (total : ∀ p, receivesMercy p → released p)
    : ∀ p, gives p → released p := fun p h => total _ (promise _ h)

/-- ST Suppl. 99.5, arg. 2 The selection of acts in Matthew 25. -/
theorem a_judicial_discourse_naming_only_works_of_mercy_is_exhaustive_only_if_every_possible_ground_is_named
    (Kind : Type)
    (ground named mercy : Kind → Prop)
    (enumeration : ∀ k, ground k → named k)
    (domain : ∀ k, named k → mercy k)
    : ∀ k, ground k → mercy k := fun k h => domain _ (enumeration _ h)

/-- ST Suppl. 99.5, arg. 3 The Lord’s Prayer. -/
theorem the_prayers_parallel_between_forgiving_and_being_forgiven_needs_the_petitioners_own_condition
    (Person : Type)
    (person : Person)
    (forgives asks released : Person → Prop)
    (caseGiven : forgives person ∧ asks person)
    (promise : ∀ p, asks p → forgives p → released p)
    : released person := promise _ caseGiven.2 caseGiven.1

/-- ST Suppl. 99.5, arg. 4 A gloss attributed to Ambrose. -/
theorem the_glosss_promise_to_the_pious_applies_to_grave_fault_only_if_the_slip_in_its_wording_has_that_scope
    (Kind : Type)
    (caseAtHand : Kind)
    (graveSlip namedByGloss eventuallyReleased : Kind → Prop)
    (fault : graveSlip caseAtHand)
    (extension : ∀ k, graveSlip k → namedByGloss k)
    (gloss : ∀ k, namedByGloss k → eventuallyReleased k)
    : eventuallyReleased caseAtHand := gloss _ (extension _ fault)

/-- ST Suppl. 99.5, s. c. 1 The first contrary’s counterexample. -/
theorem an_outwardly_generous_person_who_still_falls_under_a_pauline_exclusion_refutes_the_unconditional_rule
    (Person : Type)
    (donor : Person)
    (gives excludedCondition admitted : Person → Prop)
    (exampleDonor : gives donor ∧ excludedCondition donor)
    (paul : ∀ p, excludedCondition p → ¬ admitted p)
    : ¬ (∀ p, gives p → admitted p) := fun all => paul _ exampleDonor.2 (all _ exampleDonor.1)

/-- ST Suppl. 99.5, s. c. 2 James on offending in one point. -/
theorem fulfilling_one_part_of_the_law_does_not_entail_fulfilling_all_its_requirements
    (Person : Type)
    (person : Person)
    (mercy other complete : Person → Prop)
    (acts : mercy person ∧ ¬ other person)
    (whole : ∀ p, complete p → other p)
    : mercy person ∧ ¬ complete person := ⟨acts.1,fun h => acts.2 (whole _ h)⟩

/-- ST Suppl. 99.5, co. The case of the unjust donor. -/
theorem a_donor_who_gives_part_of_unjust_gains_separates_the_outward_transfer_from_the_condition_ascribed_to_charity
    (Person : Type)
    (donor : Person)
    (gives hasCharity attains : Person → Prop)
    (gift : gives donor)
    (disposition : ¬ hasCharity donor)
    (condition : ∀ p, attains p → hasCharity p)
    : ¬ (∀ p, gives p → attains p) := external_works_of_mercy_need_not_suffice_without_charity _ _ _ _ _ gift disposition condition

/-- ST Suppl. 99.5, co. The motive of an outwardly similar act. -/
theorem the_earlier_account_of_almsgiving_identifies_the_further_relation_needed_between_mercy_and_charity
    (Kind : Type)
    (gift mercy charity : Kind)
    (movedBy arisesFrom : Kind → Kind → Prop)
    (relief : movedBy gift mercy)
    (source : arisesFrom mercy charity)
    (mediation : ∀ a v w, movedBy a v → arisesFrom v w → movedBy a w)
    : movedBy gift charity := Aquinas.CharityAndAlms.mercy_mediates_the_reference_of_almsgiving_to_charity movedBy arisesFrom gift mercy charity relief source mediation

/-- ST Suppl. 99.5, ad 1 The first reply’s two effects. -/
theorem partial_mitigation_can_be_received_without_the_complete_release_reserved_for_ordered_mercy
    (Person : Type)
    (donor : Person)
    (mitigation orderedMercy completeRelease : Person → Prop)
    (limited : mitigation donor ∧ ¬ orderedMercy donor)
    (condition : ∀ p, completeRelease p → orderedMercy p)
    : mitigation donor ∧ ¬ completeRelease donor := ⟨limited.1,fun h => limited.2 (condition _ h)⟩

/-- ST Suppl. 99.5, ad 2 Why the judgment scene selects these works. -/
theorem selection_of_works_that_obtained_forgiveness_does_not_identify_every_ground_of_judgment
    (Kind : Type)
    (other : Kind)
    (judicialGround namedInScene : Kind → Prop)
    (scope : judicialGround other ∧ ¬ namedInScene other)
    : ¬ (∀ k, judicialGround k → namedInScene k) := fun all => scope.2 (all _ scope.1)

/-- ST Suppl. 99.5, ad 3 Those who ask to have a debt forgiven. -/
theorem the_promise_to_penitent_petitioners_cannot_be_applied_from_forgiving_others_alone
    (Person : Type)
    (person : Person)
    (forgives penitent released : Person → Prop)
    (caseGiven : forgives person ∧ ¬ penitent person)
    (criterion : ∀ p, released p → penitent p)
    : forgives person ∧ ¬ released person := ⟨caseGiven.1,fun h => caseGiven.2 (criterion _ h)⟩

/-- ST Suppl. 99.5, ad 4 The scope of the final reply. -/
theorem the_venial_reading_of_the_gloss_leaves_grave_unremitted_fault_outside_its_promise
    (Kind : Type)
    (grave : Kind)
    (venial withinGloss : Kind → Prop)
    (distinction : ¬ venial grave)
    (restriction : ∀ k, withinGloss k → venial k)
    : ¬ withinGloss grave := fun h => distinction (restriction _ h)

end Aquinas.Supplement
