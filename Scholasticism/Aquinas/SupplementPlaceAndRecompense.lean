import Scholasticism.Aquinas.SupplementStatusAndMaintenance

namespace Aquinas.Supplement

/-- ST Suppl. 69.1. Boethius and Augustine on location (objection 1). -/
theorem the_boethian_objection_excludes_bodily_location_of_a_separated_soul_given_the_absence_of_a_body
    (E : Type)
    (soul : E)
    (inCorporealManner accompaniesBody : E → Prop)
    (augustinianPremise : ∀ s, inCorporealManner s → accompaniesBody s)
    (separated : ¬ accompaniesBody soul)
    : ¬ inCorporealManner soul := fun h => separated (augustinianPremise soul h)

/-- ST Suppl. 69.1. The proposed criterion of preferential assignment (objection 2). -/
theorem complete_indifference_with_respect_to_the_only_allowed_criterion_rules_out_a_unique_better_fit
    (E : Type)
    (site alternative : E)
    (chosen : E → Prop)
    (betterFit : E → E → Prop)
    (selection : ∀ x y, chosen x → x ≠ y → betterFit x y)
    (distinct : site ≠ alternative)
    (indifference : ¬ betterFit site alternative)
    : ¬ chosen site := fun h => indifference (selection site alternative h distinct)

/-- ST Suppl. 69.1. Can position contribute to recompense? (objection 3). -/
theorem the_absence_of_both_reward_and_punishment_excludes_an_assignment_if_those_are_exhaustive
    (E : Type)
    (site : E)
    (assigned reward punishment : E → Prop)
    (exhaustive : ∀ p, assigned p → reward p ∨ punishment p)
    (inert : ¬ reward site ∧ ¬ punishment site)
    : ¬ assigned site := fun h => (exhaustive site h).elim inert.1 inert.2

/-- ST Suppl. 69.1. The empyrean and the angels (contrary argument 1). -/
theorem the_empyrean_example_refutes_the_blanket_claim_that_no_incorporeal_being_can_be_assigned_a_bodily_place
    (E : Type)
    (angel heaven : E)
    (incorporeal bodilyPlace : E → Prop)
    (assignedTo : E → E → Prop)
    (angelic : incorporeal angel)
    (bede : bodilyPlace heaven ∧ assignedTo angel heaven)
    : ¬ (∀ s p, incorporeal s → bodilyPlace p → ¬ assignedTo s p) := fun h => h angel heaven angelic bede.1 bede.2

/-- ST Suppl. 69.1. Gregory’s reported cases (contrary argument 2). -/
theorem two_reports_in_gregory_supply_distinct_assignment_witnesses_if_the_reports_are_accepted
    (E : Type)
    (paschasius theodoric baths gehenna : E)
    (assigned : E → E → Prop)
    (reports : assigned paschasius baths ∧ assigned theodoric gehenna)
    (distinctSites : baths ≠ gehenna)
    : ∃ p q, p ≠ q ∧ assigned paschasius p ∧ assigned theodoric q := ⟨baths, gehenna, distinctSites, reports.1, reports.2⟩

/-- ST Suppl. 69.1. Assignment by correspondence to a spiritual condition (co.). -/
theorem positive_and_impeded_participation_can_be_assigned_distinct_sites_without_making_the_souls_substantial_forms_of_those_sites
    (E : Type)
    (one other heaven contraryPlace : E)
    (participates impeded : E → Prop)
    (assigned formsBodyOf : E → E → Prop)
    (states : participates one ∧ impeded other)
    (fitOne : ∀ s, participates s → assigned s heaven)
    (fitOther : ∀ s, impeded s → assigned s contraryPlace)
    (noBody : ∀ s p, ¬ formsBodyOf s p)
    (distinct : heaven ≠ contraryPlace)
    : ∃ p q, p ≠ q ∧ assigned one p ∧ assigned other q ∧ ¬ formsBodyOf one p ∧ ¬ formsBodyOf other q := ⟨heaven, contraryPlace, distinct, fitOne one states.1, fitOther other states.2, noBody one heaven, noBody other contraryPlace⟩

/-- ST Suppl. 69.1. The limits of the analogy (reply 1). -/
theorem the_usual_mode_of_bodily_location_is_not_exhaustive_if_the_source_admits_spiritual_assignment
    (E : Type)
    (soul site : E)
    (bodilyMode spiritualMode : E → E → Prop)
    (assignment : spiritualMode soul site)
    (separation : ¬ bodilyMode soul site)
    : ¬ (∀ s p, spiritualMode s p → bodilyMode s p) := fun h => separation (h soul site assignment)

/-- ST Suppl. 69.1. The analogy of the sun (reply 2). -/
theorem proportional_correspondence_can_hold_across_orders_that_do_not_share_a_literal_quality
    (E : Type)
    (sourceOfLife sun : E)
    (proportion sameQuality : E → E → Prop)
    (analogy : proportion sourceOfLife sun)
    (noUnivocity : ¬ sameQuality sourceOfLife sun)
    : ¬ (∀ x y, proportion x y → sameQuality x y) := fun h => noUnivocity (h sourceOfLife sun analogy)

/-- ST Suppl. 69.1. Joy or sorrow through knowledge (reply 3). -/
theorem awareness_of_an_assigned_place_can_affect_the_soul_without_a_direct_bodily_action_by_that_place
    (E : Type)
    (soul place : E)
    (knowsAssignment directBodilyAction affectsByAwareness : E → E → Prop)
    (knowledge : knowsAssignment soul place)
    (cognitiveEffect : ∀ s p, knowsAssignment s p → affectsByAwareness s p)
    (separation : ¬ directBodilyAction place soul)
    : affectsByAwareness soul place ∧ ¬ directBodilyAction place soul := ⟨cognitiveEffect soul place knowledge, separation⟩

/-- ST Suppl. 69.2. What the gloss on Psalm 36 postpones (objection 1). -/
theorem the_psalm_gloss_would_exclude_immediate_heaven_only_if_it_denied_present_access_to_the_same_good
    (E : Type)
    (heaven doubleGlory : E)
    (deniedBeforeLast : E → Prop)
    (gloss : deniedBeforeLast doubleGlory)
    (access : ¬ deniedBeforeLast heaven)
    : heaven ≠ doubleGlory := fun h => access (h ▸ gloss)

/-- ST Suppl. 69.2. Augustine’s hidden receptacles (objection 2). -/
theorem a_difference_between_periods_can_be_explained_by_embodiment_with_the_same_assigned_place
    (E : Type)
    (before after : E)
    (site : E → Nat)
    (embodied : E → Prop)
    (periods : ¬ embodied before ∧ embodied after)
    (sameAssignment : site before = site after)
    : before ≠ after ∧ site before = site after := ⟨fun h => periods.1 (h ▸ periods.2), sameAssignment⟩

/-- ST Suppl. 69.2. The gloss on Hebrews 11:40 (objection 3). -/
theorem increased_collective_joy_supplies_a_reason_for_deferral_only_if_it_compensates_for_the_loss_from_waiting
    (gain loss : Nat)
    (replyEstimate : gain < loss)
    : ¬ loss ≤ gain := Nat.not_le_of_gt replyEstimate

/-- ST Suppl. 69.2. The sentence in Matthew 25 (objection 4). -/
theorem requiring_a_preceding_sentence_for_each_award_does_not_identify_that_award_with_the_added_good_at_final_judgment
    (E : Type)
    (soulGood bodilyGood : E)
    (priorToLast addedAtLast : E → Prop)
    (distinction : priorToLast soulGood ∧ addedAtLast bodilyGood)
    (temporalOrder : ∀ g, priorToLast g → ¬ addedAtLast g)
    : soulGood ≠ bodilyGood := fun h => temporalOrder soulGood distinction.1 (h ▸ distinction.2)

/-- ST Suppl. 69.2. The heavenly house in 2 Corinthians 5:1 (contrary argument 1). -/
theorem the_pauline_promise_applied_at_the_dissolution_of_the_earthly_dwelling_yields_a_heavenly_dwelling
    (E : Type)
    (subject : E)
    (dissolved reservedDwelling received : E → Prop)
    (paulineReading : ∀ x, dissolved x → reservedDwelling x → received x)
    (caseApplies : dissolved subject ∧ reservedDwelling subject)
    : received subject := paulineReading subject caseApplies.1 caseApplies.2

/-- ST Suppl. 69.2. Philippians 1:23 and Luke 16 (contrary argument 2). -/
theorem the_pauline_and_lukan_readings_supply_a_positive_and_a_negative_case_at_death
    (E : Type)
    (paul richMan christ heaven hell : E)
    (withPerson inPlace : E → E → Prop)
    (paulWithChrist : withPerson paul christ)
    (christInHeaven : inPlace christ heaven)
    (gregory : ∀ p, withPerson p christ → inPlace christ heaven → inPlace p heaven)
    (luke : inPlace richMan hell)
    : inPlace paul heaven ∧ inPlace richMan hell := ⟨gregory paul paulWithChrist christInHeaven, luke⟩

inductive ConditionAtSeparation where | readyForReward | needsPurification | liableToFinalPenalty
inductive InitialRecompense where | immediateReward | priorPurification | immediatePenalty
def firstRecompense : ConditionAtSeparation → InitialRecompense
  | .readyForReward => .immediateReward
  | .needsPurification => .priorPurification
  | .liableToFinalPenalty => .immediatePenalty
theorem an_outstanding_purification_explains_why_immediate_routing_can_delay_the_final_reward
    (c : ConditionAtSeparation) :
    (firstRecompense c = .priorPurification ↔ c = .needsPurification) ∧
    (firstRecompense c = .immediateReward ↔ c = .readyForReward) := by
  cases c <;> simp [firstRecompense]

/-- ST Suppl. 69.2. The gloss interprets itself (reply 1). -/
theorem postponement_of_the_double_robe_is_compatible_with_possession_of_the_first_robe_alone
    (E : Type)
    (soul : E)
    (spiritualGlory bodilyGlory : E → Prop)
    (interim : spiritualGlory soul ∧ ¬ bodilyGlory soul)
    : spiritualGlory soul ∧ ¬ (spiritualGlory soul ∧ bodilyGlory soul) := ⟨interim.1, fun h => interim.2 h.2⟩

/-- ST Suppl. 69.2. Two respects in which the periods differ (reply 2). -/
theorem continued_occupation_of_one_place_and_cessation_of_another_are_jointly_possible_across_the_resurrection
    (E : Type)
    (permanent temporary : E)
    (occupiedBefore occupiedAfter : E → Prop)
    (stable : occupiedBefore permanent ∧ occupiedAfter permanent)
    (transient : occupiedBefore temporary ∧ ¬ occupiedAfter temporary)
    : (∃ p, occupiedBefore p ∧ occupiedAfter p) ∧ (∃ p, occupiedBefore p ∧ ¬ occupiedAfter p) := ⟨⟨permanent, stable⟩, ⟨temporary, transient⟩⟩

/-- ST Suppl. 69.2. Acts 17:26 and the order of goods (reply 3). -/
theorem a_common_origin_of_bodies_does_not_supply_a_common_origin_of_individually_created_souls
    (E : Type)
    (bodyCase soulCase : E)
    (throughCommonGeneration : E → Prop)
    (origin : throughCommonGeneration bodyCase ∧ ¬ throughCommonGeneration soulCase)
    : bodyCase ≠ soulCase := fun h => origin.2 (h ▸ origin.1)

/-- ST Suppl. 69.2. Gregory on the added good at judgment (reply 4). -/
theorem an_addition_at_judgment_can_complete_the_recompense_of_a_person_who_already_possesses_a_spiritual_good
    (E : Type)
    (before last : E)
    (spiritual bodily : E → Prop)
    (earlier : spiritual before ∧ ¬ bodily before)
    (lastJudgment : spiritual last ∧ bodily last)
    : spiritual before ∧ ¬ (spiritual before ∧ bodily before) ∧ (spiritual last ∧ bodily last) := ⟨earlier.1, fun h => earlier.2 h.2, lastJudgment⟩

end Aquinas.Supplement
