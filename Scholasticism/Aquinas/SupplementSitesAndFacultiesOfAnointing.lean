import Scholasticism.Aquinas.SupplementEligibilityForAnointing

namespace Aquinas.Supplement

/-- ST Suppl. 32.5. The soul present to the whole body (objection 1). -/
theorem the_presence_of_the_soul_throughout_the_body_requires_anointing_everywhere_only_under_a_spatial_transfer_rule
    (E : Type)
    (soulPresent requiresAnointing : E → Prop)
    (ubiquity : ∀ p, soulPresent p)
    (spatialRule : ∀ p, soulPresent p → requiresAnointing p)
    : ∀ p, requiresAnointing p := fun p => spatialRule p (ubiquity p)

/-- ST Suppl. 32.5. A malady affecting the whole body (objection 2). -/
theorem a_general_fever_demands_treatment_at_every_affected_site_only_if_each_site_requires_local_application
    (E : Type)
    (affected applyThere : E → Prop)
    (diffuseIllness : ∀ p, affected p)
    (localRule : ∀ p, affected p → applyThere p)
    : ∀ p, applyThere p := fun p => localRule p (diffuseIllness p)

/-- ST Suppl. 32.5. Comparison with immersion (objection 3). -/
theorem whole_body_immersion_supports_whole_body_anointing_only_if_material_extent_transfers_between_signs
    (E : Type)
    (wetInBaptism oiledInAnointing : E → Prop)
    (immersion : ∀ p, wetInBaptism p)
    (transfer : ∀ p, wetInBaptism p → oiledInAnointing p)
    : ∀ p, oiledInAnointing p := fun p => transfer p (immersion p)

/-- ST Suppl. 32.5. The received ritual’s specified sites (contrary argument 1). -/
theorem a_part_outside_the_prescribed_sites_refutes_whole_body_application_in_the_received_rite
    (E : Type)
    (otherPart : E)
    (rituallyAnointed prescribedSite : E → Prop)
    (restriction : ∀ p, rituallyAnointed p → prescribedSite p)
    (omitted : ¬ prescribedSite otherPart)
    : ¬ (∀ p, rituallyAnointed p) := fun h => omitted (restriction otherPart (h otherPart))

/-- ST Suppl. 32.5. Essence and localized powers (reply 1). -/
theorem presence_by_essence_and_localization_of_a_power_need_not_be_coextensive
    (E : Type)
    (otherPart : E)
    (soulByEssence organOfRelevantPower : E → Prop)
    (essence : ∀ p, soulByEssence p)
    (localization : ¬ organOfRelevantPower otherPart)
    : ¬ (∀ p, soulByEssence p → organOfRelevantPower p) := fun h => localization (h otherPart (essence otherPart))

/-- ST Suppl. 32.5. Origin and extent (reply 2). -/
theorem a_diseases_origin_and_its_affected_region_can_give_different_locations_for_treatment
    (E : Type)
    (origin other : E)
    (affected siteOfApplication : E → Prop)
    (bothAffected : affected origin ∧ affected other)
    (targeting : siteOfApplication origin ∧ ¬ siteOfApplication other)
    : siteOfApplication origin ∧ ¬ (∀ p, affected p → siteOfApplication p) := ⟨targeting.1, fun h => targeting.2 (h other bothAffected.2)⟩

/-- ST Suppl. 32.5. Cleansing by contact (reply 3). -/
theorem the_contact_rule_for_washing_does_not_carry_over_to_a_remedy_addressed_to_an_origin
    (E : Type)
    (otherPart : E)
    (washed cleanByWashing treatedByOil healedByRemedy : E → Prop)
    (washing : ∀ p, cleanByWashing p → washed p)
    (remoteBenefit : healedByRemedy otherPart ∧ ¬ treatedByOil otherPart)
    : (∀ p, cleanByWashing p → washed p) ∧ ¬ (∀ p, healedByRemedy p → treatedByOil p) := ⟨washing, fun h => remoteBenefit.2 (h otherPart remoteBenefit.1)⟩

/-- ST Suppl. 32.6. The heart in Matthew (objection 1). -/
theorem placing_every_immediate_root_in_the_heart_would_require_anointing_there_under_the_medical_analogy
    (E : Type)
    (heart : E)
    (immediateRoot shouldAnoint : E → Prop)
    (reading : immediateRoot heart)
    (rootRule : ∀ p, immediateRoot p → shouldAnoint p)
    : shouldAnoint heart := rootRule heart reading

/-- ST Suppl. 32.6. The mark at entry (objection 2). -/
theorem the_head_anointing_of_entrants_yields_a_parallel_for_departure_only_if_the_same_good_requires_the_same_sign
    (E : Type)
    (entrant departing : E)
    (needsPurity anointsHead : E → Prop)
    (commonEnd : needsPurity entrant ∧ needsPurity departing)
    (entrance : anointsHead entrant)
    (parallel : ∀ x y, needsPurity x → needsPurity y → anointsHead x → anointsHead y)
    : anointsHead departing := parallel entrant departing commonEnd.1 commonEnd.2 entrance

/-- ST Suppl. 32.6. Gregory’s reading of Job (objection 3). -/
theorem a_site_associated_with_strong_desire_enters_the_objection_through_a_greatest_intensity_rule
    (E : Type)
    (site : E)
    (strongDesire appropriateSite : E → Prop)
    (gregorianReading : strongDesire site)
    (intensityRule : ∀ p, strongDesire p → appropriateSite p)
    : appropriateSite site := intensityRule site gregorianReading

/-- ST Suppl. 32.6. Other bodily instruments (objection 4). -/
theorem the_use_of_a_member_in_a_wrong_act_extends_anointing_to_all_such_members_only_under_an_unqualified_rule
    (E : Type)
    (feet other : E)
    (instrumentOfAction receivesAnointing : E → Prop)
    (both : instrumentOfAction feet ∧ instrumentOfAction other)
    (feetExample : receivesAnointing feet)
    (transfer : ∀ p q, instrumentOfAction p → instrumentOfAction q → receivesAnointing p → receivesAnointing q)
    : receivesAnointing other := transfer feet other both.1 both.2 feetExample

inductive SiteOfAnointing where
  | eyes | ears | nostrils | mouth | hands | feet | loins
  deriving DecidableEq

inductive CustomOfAnointing where
  | sensesAlone | withFeet | withFeetAndLoins
  deriving DecidableEq

def sensorySite : SiteOfAnointing → Bool
  | .feet | .loins => false
  | _ => true

def observedSite (custom : CustomOfAnointing) (site : SiteOfAnointing) : Bool :=
  match site with
  | .feet => custom != .sensesAlone
  | .loins => custom == .withFeetAndLoins
  | _ => true

/-- ST Suppl. 32.6, main answer. The shared core of the three reported patterns. -/
theorem the_common_sites_are_exactly_the_five_sensory_organs_across_the_reported_customs
    (site : SiteOfAnointing) :
    (∀ custom, observedSite custom site = true) ↔ sensorySite site = true := by
  constructor
  · intro common
    have core := common .sensesAlone
    cases site <;> exact core
  · intro core custom
    cases site <;> cases custom <;> simp_all [sensorySite, observedSite]

/-- ST Suppl. 32.6. Remote and proximate roots (reply 1). -/
theorem a_remote_source_of_the_whole_body_does_not_replace_the_sensory_origin_of_an_image_in_thought
    (E : Type)
    (thought : E)
    (involvesImage hasSensoryOrigin : E → Prop)
    (imagination : involvesImage thought)
    (aristotelianAccount : ∀ x, involvesImage x → hasSensoryOrigin x)
    : hasSensoryOrigin thought := aristotelianAccount thought imagination

/-- ST Suppl. 32.6. Acquiring and cleansing purity (reply 2). -/
theorem a_site_of_possible_defilement_can_mark_purification_without_being_the_site_used_to_mark_initial_acquisition
    (E : Type)
    (site : E)
    (associatedWithDefilement markedAtDeparture markedAtEntry : E → Prop)
    (possibleDefilement : associatedWithDefilement site)
    (cleaning : ∀ p, associatedWithDefilement p → markedAtDeparture p)
    (entryElsewhere : ¬ markedAtEntry site)
    : markedAtDeparture site ∧ ¬ markedAtEntry site := ⟨cleaning site possibleDefilement, entryElsewhere⟩

/-- ST Suppl. 32.6. The place of appetite (reply 3). -/
theorem a_site_connected_with_appetite_can_be_customary_without_becoming_the_primary_cognitive_root
    (E : Type)
    (loins : E)
    (usedBySome appetitiveSite primaryCognitiveRoot : E → Prop)
    (custom : usedBySome loins)
    (association : appetitiveSite loins)
    (distinction : ∀ p, appetitiveSite p → ¬ primaryCognitiveRoot p)
    : usedBySome loins ∧ ¬ primaryCognitiveRoot loins := ⟨custom, distinction loins association⟩

/-- ST Suppl. 32.6. Limits to an instrumental analogy (reply 4). -/
theorem an_exception_for_ritual_decorum_defeats_a_rule_covering_every_bodily_instrument_of_action
    (E : Type)
    (excludedPart : E)
    (instrumentOfAction anointed : E → Prop)
    (functionOfPart : instrumentOfAction excludedPart)
    (decorum : ¬ anointed excludedPart)
    : ¬ (∀ p, instrumentOfAction p → anointed p) := fun h => decorum (h excludedPart functionOfPart)

/-- ST Suppl. 32.7. Absence of a designated member (objection 1). -/
theorem absence_of_a_member_prevents_the_rite_only_if_the_designated_site_is_absolutely_required
    (E F : Type)
    (person : E)
    (part : F)
    (hasPart : E → F → Prop)
    (eligible : E → Prop)
    (missing : ¬ hasPart person part)
    (proposedCondition : ∀ x, eligible x → hasPart x part)
    : ¬ eligible person := fun h => missing (proposedCondition person h)

/-- ST Suppl. 32.7. A person blind from birth (objection 2). -/
theorem lack_of_outward_fault_through_sight_excludes_the_sign_only_under_an_exclusively_outward_reading_of_the_words
    (E : Type)
    (person : E)
    (outwardVisualFault receivesEyeAnointing : E → Prop)
    (blindSinceBirth : ¬ outwardVisualFault person)
    (reading : ∀ x, receivesEyeAnointing x → outwardVisualFault x)
    : ¬ receivesEyeAnointing person := fun h => blindSinceBirth (reading person h)

/-- ST Suppl. 32.7. Keeping the constitutive observances (contrary argument 1). -/
theorem retaining_eligibility_under_physical_loss_keeps_the_required_parts_of_the_rite_in_scope
    (E F : Type)
    (person : E)
    (requiredSite : F → Prop)
    (eligible : E → Prop)
    (owesSite : E → F → Prop)
    (bodilyLossNoBar : eligible person)
    (appliesToAll : ∀ x p, eligible x → requiredSite p → owesSite x p)
    : ∀ p, requiredSite p → owesSite person p := fun p hp => appliesToAll person p bodilyLossNoBar hp

end Aquinas.Supplement
