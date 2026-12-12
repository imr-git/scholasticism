import Scholasticism.Aquinas.SupplementExtentAndDegreesOfBeatitude

namespace Aquinas.Supplement

/-- ST Suppl. 94.1, arg. 1 Abraham does not know us. -/
theorem an_argument_from_greater_distance_requires_the_access_rule_to_be_monotone_in_that_distance
    (near far : Nat)
    (accessible : Nat → Prop)
    (distance : near < far)
    (inaccessible : ¬ accessible near)
    (monotone : ∀ x y, x < y → accessible y → accessible x)
    : ¬ accessible far := fun h => inaccessible (monotone _ _ distance h)

/-- ST Suppl. 94.1, arg. 2 Beauty of the object and perfection of the act. -/
theorem excluding_a_flaw_in_the_act_excludes_an_ugly_object_only_if_the_objects_fault_passes_to_the_act
    (Kind : Type)
    (misery : Kind)
    (ugly seen : Kind → Prop)
    (flawed : Prop)
    (object : ugly misery)
    (transfer : ∀ k, ugly k → seen k → flawed)
    (beatitude : ¬ flawed)
    : ¬ seen misery := fun h => beatitude (transfer _ object h)

/-- ST Suppl. 94.1, s. c. 1 Isaiah 66.24. -/
theorem isaiahs_narrative_gives_recognition_and_praise_on_the_glosss_reading_of_going_out
    (Person : Type)
    (elect : Person)
    (goesOut manifestKnowledge praises : Person → Prop)
    (prophet : goesOut elect)
    (gloss : ∀ p, goesOut p → manifestKnowledge p)
    (purpose : ∀ p, manifestKnowledge p → praises p)
    : manifestKnowledge elect ∧ praises elect := ⟨gloss _ prophet,purpose _ (gloss _ prophet)⟩

/-- ST Suppl. 94.1, co. The role of a contrasting case. -/
theorem comparison_with_an_opposed_condition_can_contribute_to_gratitude_when_it_clarifies_a_good_received
    (gratitude comparison apprehension : Prop)
    (gift : gratitude)
    (clarity : gratitude → comparison)
    (visibility : comparison → apprehension)
    : apprehension ∧ gratitude := ⟨visibility (clarity gift),gift⟩

/-- ST Suppl. 94.1, ad 1 The scope of the gloss about the dead. -/
theorem limits_of_natural_information_leave_open_knowledge_available_by_disclosure
    (Kind : Type)
    (fact : Kind)
    (natural revealed known : Kind → Prop)
    (limits : ¬ natural fact ∧ revealed fact)
    (disclosure : ∀ k, revealed k → known k)
    : known fact ∧ ¬ natural fact := ⟨disclosure _ limits.2,limits.1⟩

/-- ST Suppl. 94.1, ad 2 The representation of contraries. -/
theorem a_perfect_act_of_knowing_can_have_an_object_lacking_a_perfection_of_its_own
    (Person Kind : Type)
    (god : Person)
    (uglyObject : Kind)
    (ugly : Kind → Prop)
    (knows : Person → Kind → Prop)
    (perfect : Person → Prop)
    (divine : perfect god ∧ knows god uglyObject)
    (quality : ugly uglyObject)
    : ¬ (∀ p k, knows p k → ugly k → ¬ perfect p) := fun h => h _ _ divine.2 quality divine.1

/-- ST Suppl. 94.2, arg. 1 Charity as a principle of compassion. -/
theorem charity_yields_compassion_for_this_case_only_if_its_relation_to_compassion_is_unrestricted
    (Kind : Type)
    (finalCase : Kind)
    (compassion : Kind → Prop)
    (charity : Prop)
    (perfect : charity)
    (unrestricted : ∀ k, charity → compassion k)
    : compassion finalCase := unrestricted _ perfect

/-- ST Suppl. 94.2, arg. 2 God and the angels are called merciful. -/
theorem the_comparison_with_divine_mercy_requires_the_compared_recipient_and_condition_to_be_preserved
    (towardWayfarer saintTowardWayfarer saintTowardFinal : Prop)
    (divineMercy : towardWayfarer)
    (agents : towardWayfarer → saintTowardWayfarer)
    (subjects : saintTowardWayfarer → saintTowardFinal)
    : saintTowardFinal := subjects (agents divineMercy)

/-- ST Suppl. 94.2, s. c. 1 Compassion as a passion. -/
theorem compassion_as_sharing_anothers_misery_is_excluded_by_the_stipulated_immunity_from_misery
    (sharesMisery affectiveCompassion : Prop)
    (beatitude : ¬ sharesMisery)
    (passion : affectiveCompassion → sharesMisery)
    : ¬ affectiveCompassion := fun h => beatitude (passion h)

/-- ST Suppl. 94.2, co. Passion, election and a remediable state. -/
theorem the_eligibility_of_relief_distinguishes_compassion_for_a_wayfarer_from_the_final_case
    (Kind : Type)
    (living finalCase : Kind)
    (justicePermits chooses affective : Kind → Prop)
    (stages : justicePermits living ∧ ¬ justicePermits finalCase)
    (will : ∀ k, justicePermits k → chooses k)
    (conformity : ∀ k, chooses k → justicePermits k)
    (order : ∀ k, affective k → chooses k)
    : chooses living ∧ ¬ chooses finalCase ∧ ¬ affective finalCase := ⟨will _ stages.1,fun h => stages.2 (conformity _ h),fun h => stages.2 (conformity _ (order _ h))⟩

/-- ST Suppl. 94.2, ad 1 Why charity does not imply a contrary wish. -/
theorem a_conditional_willingness_to_relieve_can_be_preserved_without_an_actual_wish_to_reverse_a_final_judgment
    (Kind : Type)
    (finalCase : Kind)
    (justicePermits favors : Kind → Prop)
    (conditional : ∀ k, justicePermits k → favors k)
    (conformity : ∀ k, favors k → justicePermits k)
    (finality : ¬ justicePermits finalCase)
    : (justicePermits finalCase → favors finalCase) ∧ ¬ favors finalCase := Lombard.a_conditional_readiness_to_help_does_not_entail_an_actual_wish_against_justice _ _ _ conditional conformity finality

/-- ST Suppl. 94.2, ad 2 The qualification concerning mercy. -/
theorem the_possible_mitigation_below_desert_in_this_reply_is_distinct_from_release
    (penalty : Nat → Nat)
    (desert : Nat)
    (continues : ∀ t, 0 < penalty t)
    (mitigation : ∀ t, penalty t < desert)
    : (∀ t, penalty t < desert) ∧ ¬ (∃ t, penalty t = 0) := Lombard.punishment_less_than_desert_can_continue_without_final_release _ _ continues mitigation

/-- ST Suppl. 94.3, arg. 1 Delight and hatred. -/
theorem absence_of_hatred_excludes_delight_in_anothers_evil_under_that_description
    (hatred delightedInEvil : Prop)
    (charity : ¬ hatred)
    (classification : delightedInEvil → hatred)
    : ¬ delightedInEvil := fun h => charity (classification h)

/-- ST Suppl. 94.3, arg. 2 The comparison with God. -/
theorem conformity_of_affection_excludes_delight_in_punishment_under_the_same_description_that_is_denied_of_god
    (divinePleasure humanPleasure : Prop)
    (source : ¬ divinePleasure)
    (conformity : humanPleasure → divinePleasure)
    : ¬ humanPleasure := fun h => source (conformity h)

/-- ST Suppl. 94.3, arg. 3 The wayfarer and the blessed. -/
theorem a_censured_attitude_in_a_wayfarer_is_excluded_in_glory_if_the_same_attitude_is_in_view
    (Kind : Type)
    (pleasure : Kind)
    (culpable presentInGlory : Kind → Prop)
    (way : culpable pleasure)
    (exclusion : ∀ k, presentInGlory k → ¬ culpable k)
    : ¬ presentInGlory pleasure := fun h => exclusion _ h way

/-- ST Suppl. 94.3, s. c. 1 The just shall rejoice when they see. -/
theorem the_psalms_sequence_can_place_joy_at_the_occasion_of_judgment_without_identifying_anothers_pain_as_its_object
    (Person : Type)
    (just : Person)
    (witnesses rejoices : Person → Prop)
    (occasion : witnesses just)
    (psalm : ∀ p, witnesses p → rejoices p)
    : ∃ p, witnesses p ∧ rejoices p := ⟨just,occasion,psalm _ occasion⟩

/-- ST Suppl. 94.3, s. c. 2 Isaiah on fullness of vision. -/
theorem reading_the_satiety_of_vision_as_refreshment_supplies_the_connection_to_joy
    (Person : Type)
    (witness : Person)
    (fullVision refresh joy : Person → Prop)
    (isaiah : fullVision witness)
    (gloss : ∀ p, fullVision p → refresh p)
    (sign : ∀ p, refresh p → joy p)
    : joy witness := sign _ (gloss _ isaiah)

/-- ST Suppl. 94.3, co. Direct and incidental objects. -/
theorem justice_and_deliverance_can_be_objects_of_joy_at_an_event_without_its_suffering_being_an_object_of_joy
    (Kind : Type)
    (justice deliverance suffering : Kind)
    (attached rejoicedIn : Kind → Prop)
    (objects : rejoicedIn justice ∧ rejoicedIn deliverance)
    (circumstance : attached suffering ∧ ¬ rejoicedIn suffering)
    : (rejoicedIn justice ∧ rejoicedIn deliverance) ∧ ¬ (∀ k, attached k → rejoicedIn k) := ⟨objects,fun h => circumstance.2 (h _ circumstance.1)⟩

/-- ST Suppl. 94.3, ad 1 The example from James 1.2. -/
theorem joy_in_a_good_expected_from_ones_own_trial_is_distinct_from_joy_in_the_affliction_itself
    (Kind : Type)
    (trial fruit : Kind)
    (welcomes : Kind → Prop)
    (discomfort : ¬ welcomes trial)
    (hope : welcomes fruit)
    : fruit ≠ trial := fun h => discomfort (h ▸ hope)

/-- ST Suppl. 94.3, ad 2 Under the aspect of justice. -/
theorem divine_approval_of_an_ordered_judgment_does_not_transfer_to_suffering_as_such
    (Kind : Type)
    (order suffering : Kind)
    (approved : Kind → Prop)
    (justice : approved order)
    (sufferingAsSuch : ¬ approved suffering)
    : order ≠ suffering := fun h => sufferingAsSuch (h ▸ justice)

/-- ST Suppl. 94.3, ad 3 Shame, mercy and repentance. -/
theorem a_spontaneous_passion_can_be_a_sign_of_good_disposition_without_furnishing_the_rule_for_a_perfected_will
    (Kind : Type)
    (shame : Kind)
    (good priorJudgment perfected : Kind → Prop)
    (presentCase : good shame ∧ ¬ priorJudgment shame)
    (ordered : ∀ k, perfected k → priorJudgment k)
    : good shame ∧ ¬ perfected shame := ⟨presentCase.1,fun h => presentCase.2 (ordered _ h)⟩

end Aquinas.Supplement
