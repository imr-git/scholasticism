import Scholasticism.Lombard.RemissionAndPowerOfTheKeysArguments
namespace Lombard

/-- IV.20.1–3. Sufficient inward contrition can meet the debt despite an outward work left unfinished. SCTA pl-l4d20c1-d1e182, pl-l4d20c2-d1e115, pl-l4d20c2-d1e118, pl-l4d20c2-d1e121, pl-l4d20c2-d1e128, pl-l4d20c3-d1e115, pl-l4d20c3-d1e118. -/
theorem incomplete_outward_penance_can_coexist_with_sufficient_inward_contrition {Person : Type}
    (dying : Person)
    (completeOutward sufficientInward furtherPenalty : Person → Prop)
    (unfinished : ¬ completeOutward dying)
    (conversion : sufficientInward dying)
    (justice : ∀ p, sufficientInward p → ¬ furtherPenalty p) :
    ¬ furtherPenalty dying ∧ ¬ completeOutward dying := by
  exact ⟨justice dying conversion, unfinished⟩

/-- IV.20.3. Accomplishing an inadequate assignment need not meet the full due measure. SCTA pl-l4d20c2-d1e128, pl-l4d20c3-d1e115, pl-l4d20c3-d1e121, pl-l4d20c3-d1e125, pl-l4d20c3-d1e140. -/
theorem an_assigned_satisfaction_can_be_completed_while_the_due_measure_is_still_unmet
    (performed assigned required : Nat)
    (obedient : performed = assigned)
    (undervalued : assigned < required) :
    performed = assigned ∧ ¬ required ≤ performed := by
  exact ⟨obedient, by omega⟩

/-- IV.20.4–7. Authorization in a case of ultimate necessity need not license an unconsulted reconciliation outside that case. SCTA pl-l4d20c6-d1e115, pl-l4d20c6-d1e118, pl-l4d20c6-d1e127, pl-l4d20c6-d1e134. -/
theorem an_emergency_exception_preserves_the_ordinary_requirement_of_episcopal_consultation {Case : Type}
    (urgent ordinary : Case)
    (emergency permitted : Case → Prop)
    (exception : emergency urgent)
    (concession : ∀ x, emergency x → permitted x)
    (regular : ¬ emergency ordinary)
    (ordinaryRule : ∀ x, ¬ emergency x → ¬ permitted x) :
    permitted urgent ∧ ¬ (∀ x, permitted x) := by
  exact ⟨concession urgent exception, fun all => ordinaryRule ordinary regular (all ordinary)⟩

/-- IV.21.5–6. Charity and an unrenounced venial fault can coexist at death, rebutting the inference from charity to complete absence of sin. SCTA pl-l4d21c5-d1e130, pl-l4d21c5-d1e133, pl-l4d21c6-d1e112, pl-l4d21c6-d1e121. -/
theorem the_presence_of_charity_at_death_does_not_exclude_an_unrenounced_venial_attachment {Person : Type}
    (departing : Person)
    (charity venialAttachment sinless : Person → Prop)
    (foundation : charity departing)
    (lingering : venialAttachment departing)
    (purity : ∀ p, sinless p → ¬ venialAttachment p) :
    charity departing ∧ ¬ (∀ p, charity p → sinless p) := by
  exact ⟨foundation, fun all => purity departing (all departing foundation) lingering⟩

/-- IV.21.4–5. The occasional venial fault of a perfect person need not be the attachment figured by combustible materials. SCTA pl-l4d21c4-d1e137, pl-l4d21c4-d1e149, pl-l4d21c5-d1e112, pl-l4d21c5-d1e130, pl-l4d21c5-d1e133. -/
theorem admitting_venial_faults_does_not_imply_building_with_combustible_materials {Person : Type}
    (mature : Person)
    (veniallySins attached buildsWood : Person → Prop)
    (fault : veniallySins mature)
    (detached : ¬ attached mature)
    (figure : ∀ p, buildsWood p → attached p) :
    ¬ (∀ p, veniallySins p → buildsWood p) := by
  intro all
  exact detached (figure mature (all mature fault))

/-- IV.21.7. A forgotten particular can be included by general confession without intentional concealment. SCTA pl-l4d21c7-d1e118, pl-l4d21c7-d1e121, pl-l4d21c7-d1e125, pl-l4d21c7-d1e140. -/
theorem forgetfulness_can_explain_omitting_a_fault_without_a_choice_to_conceal_it {Fault : Type}
    (forgotten : Fault)
    (remembered named hides : Fault → Prop)
    (forgot : ¬ remembered forgotten)
    (notParticular : ¬ named forgotten)
    (intention : ∀ x, hides x → remembered x) :
    ¬ named forgotten ∧ ¬ hides forgotten := by
  exact ⟨notParticular, fun conceal => forgot (intention forgotten conceal)⟩

/-- IV.21.8. A false accusation against oneself for the sake of humility fails the truth condition of confession. SCTA pl-l4d21c8-d1e115, pl-l4d21c8-d1e118. -/
theorem an_acknowledgment_of_a_known_false_offense_cannot_be_truthful_confession {Fault : Type}
    (invented : Fault)
    (committed alleged : Fault → Prop)
    (truthful : Prop)
    (innocence : ¬ committed invented)
    (accusation : alleged invented)
    (truthCondition : truthful → ∀ x, alleged x → committed x) :
    ¬ truthful := by
  intro sincere
  exact innocence (truthCondition sincere invented accusation)

/-- IV.20. An offering for the person overtaken by death. SCTA pl-l4d20c7-d1e115, pl-l4d20c7-d1e118. -/
theorem failure_to_find_a_priest_before_death_does_not_forbid_an_oblation_in_the_attested_case {Person : Type}
    (traveler : Person)
    (spokeToPriest earnestlySought eligibleForOblation : Person → Prop)
    (intent : earnestlySought traveler)
    (prevented : ¬ spokeToPriest traveler)
    (council : eligibleForOblation traveler) :
    (∃ p, earnestlySought p ∧ ¬ spokeToPriest p ∧ eligibleForOblation p) ∧ ¬ (∀ p, eligibleForOblation p → spokeToPriest p) := by
  exact ⟨⟨traveler, intent, prevented, council⟩, fun rule => prevented (rule traveler council)⟩

/-- IV.21. The canon on another priest’s penitent. SCTA pl-l4d21c8-d1e143, pl-l4d21c8-d1e149. -/
theorem the_ignorant_guides_exception_does_not_authorize_leaving_a_priest_from_contempt {Case : Type}
    (avoidIgnorance contempt : Case)
    (changesPriest licensed : Case → Prop)
    (first : changesPriest avoidIgnorance ∧ licensed avoidIgnorance)
    (second : changesPriest contempt ∧ ¬ licensed contempt) :
    ¬ (∀ c, changesPriest c → licensed c) ∧ ¬ (∀ c, changesPriest c → ¬ licensed c) := by
  exact ⟨fun all => second.2 (all contempt second.1), fun none => none avoidIgnorance first.1 first.2⟩

/-- IV.20. Leo’s refusal to despair and Augustine’s refusal to promise certainty concern different judgments. SCTA pl-l4d20c1-d1e118, pl-l4d20c1-d1e124, pl-l4d20c1-d1e134, pl-l4d20c1-d1e143, pl-l4d20c1-d1e161, pl-l4d20c1-d1e167, pl-l4d20c1-d1e182, pl-l4d20c5-d1e127. -/
theorem admitting_a_dying_penitent_and_guaranteeing_the_inward_quality_of_the_conversion_are_distinct_judgments {Person : Type}
    (candidate : Person)
    (requests canReceive heartKnown canCertifyFinalState : Person → Prop)
    (request : requests candidate)
    (offer : ∀ p, requests p → canReceive p)
    (hidden : ¬ heartKnown candidate)
    (knowledge : ∀ p, canCertifyFinalState p → heartKnown p) :
    canReceive candidate ∧ ¬ canCertifyFinalState candidate ∧ ¬ (∀ p, canReceive p → canCertifyFinalState p) := by
  have admitted := offer candidate request
  have uncertain : ¬ canCertifyFinalState candidate := fun h => hidden (knowledge candidate h)
  exact ⟨admitted, uncertain, fun guarantee => uncertain (guarantee candidate admitted)⟩

/-- IV.20. Lombard distinguishes fear of imminent death from a late return animated by charity. SCTA pl-l4d20c1-d1e124, pl-l4d20c1-d1e143, pl-l4d20c1-d1e161, pl-l4d20c1-d1e167, pl-l4d20c1-d1e182. -/
theorem the_departure_of_the_opportunity_to_sin_does_not_by_itself_show_a_freely_chosen_renunciation {Person : Type}
    (afraid changed : Person)
    (cannotAct lovesGod genuine : Person → Prop)
    (restraint : cannotAct afraid)
    (fearAlone : ¬ lovesGod afraid)
    (loveNeeded : ∀ p, genuine p → lovesGod p)
    (late : cannotAct changed)
    (conversion : genuine changed) :
    (cannotAct afraid ∧ ¬ genuine afraid) ∧ (cannotAct changed ∧ genuine changed) ∧ ¬ (∀ p, cannotAct p → genuine p) := by
  have lacks : ¬ genuine afraid := fun h => fearAlone (loveNeeded afraid h)
  exact ⟨⟨restraint, lacks⟩, ⟨late, conversion⟩, fun inference => lacks (inference afraid restraint)⟩

/-- IV.20. Mercy grants pardon while justice requires a sufficient measure of satisfaction. SCTA pl-l4d20c1-d1e173, pl-l4d20c1-d1e182, pl-l4d20c2-d1e121, pl-l4d20c2-d1e128. -/
theorem the_remission_of_eternal_penalty_can_coexist_with_a_remaining_temporal_penalty {Person : Type}
    (penitent : Person)
    (trulyTurns liableEternally debtUnmet temporalPurgation : Person → Prop)
    (conversion : trulyTurns penitent)
    (mercy : ∀ p, trulyTurns p → ¬ liableEternally p)
    (shortfall : debtUnmet penitent)
    (justice : ∀ p, trulyTurns p → debtUnmet p → temporalPurgation p) :
    ¬ liableEternally penitent ∧ temporalPurgation penitent ∧ ¬ (∀ p, ¬ liableEternally p → ¬ temporalPurgation p) := by
  have pardoned := mercy penitent conversion
  have remaining := justice penitent conversion shortfall
  exact ⟨pardoned, remaining, fun discharge => discharge penitent pardoned remaining⟩

/-- IV.20. Lombard uses the thief for the sufficiency of the late contrition in that case and expressly rejects a general license to persist. SCTA pl-l4d20c1-d1e182, pl-l4d20c3-d1e118, pl-l4d20c5-d1e127. -/
theorem the_good_thiefs_late_pardon_establishes_possibility_but_supplies_no_license_to_delay_conversion {Person : Type}
    (thief other : Person)
    (late pardoned mayDelay : Person → Prop)
    (lateThief : late thief)
    (mercy : pardoned thief)
    (otherCase : ¬ mayDelay other) :
    (∃ p, late p ∧ pardoned p) ∧ ¬ (∀ p, mayDelay p) ∧ ¬ (∀ p, late p → pardoned p → ∀ q, mayDelay q) := by
  exact ⟨⟨thief, lateThief, mercy⟩, fun all => otherCase (all other), fun general => otherCase (general thief lateThief mercy other)⟩

/-- IV.20. Lombard explains how an offense once mortal can be said to become venial in penance before everything is healed. SCTA pl-l4d20c2-d1e131. -/
theorem the_medical_analogy_distinguishes_a_change_from_fatal_to_survivable_illness_from_completed_healing {Stage : Type}
    (before treated : Stage)
    (fatal wouldSurvive stillIll : Stage → Prop)
    (earlier : fatal before)
    (care : wouldSurvive treated)
    (incompatible : ∀ s, wouldSurvive s → ¬ fatal s)
    (residual : stillIll treated) :
    (¬ fatal treated ∧ stillIll treated) ∧ before ≠ treated ∧ ¬ (∀ s, ¬ fatal s → ¬ stillIll s) := by
  have saved := incompatible treated care
  exact ⟨⟨saved, residual⟩, (fun same => saved (same ▸ earlier)), fun finished => finished treated saved residual⟩

/-- IV.20. The reason for setting public terms is compatible with the claim that duration does not measure hidden sorrow. SCTA pl-l4d20c3-d1e121, pl-l4d20c3-d1e125, pl-l4d20c3-d1e140, pl-l4d20c4-d1e127, pl-l4d20c4-d1e131. -/
theorem two_equal_terms_of_assigned_penance_do_not_disclose_equal_amounts_of_inward_contrition {Penitent : Type}
    (a b : Penitent)
    (term sorrow : Penitent → Nat)
    (sameTime : term a = term b)
    (differentHearts : sorrow a ≠ sorrow b) :
    ¬ (∃ measure : Nat → Nat, ∀ p, sorrow p = measure (term p)) := by
  intro possible
  obtain ⟨measure, calibrated⟩ := possible
  exact differentHearts ((calibrated a).trans ((congrArg measure sameTime).trans (calibrated b).symm))

/-- IV.20. The specific biblical witness illustrates the rule on sufficient interior contrition. SCTA pl-l4d20c2-d1e115, pl-l4d20c2-d1e118, pl-l4d20c3-d1e115, pl-l4d20c3-d1e118. -/
theorem the_thiefs_outward_incompletion_opposes_a_rule_requiring_every_departing_penitent_to_complete_the_prescribed_duration {Person : Type}
    (thief : Person)
    (outwardComplete inwardSufficient furtherPenalty : Person → Prop)
    (timing : ¬ outwardComplete thief)
    (conversion : inwardSufficient thief)
    (justice : ∀ p, inwardSufficient p → ¬ furtherPenalty p) :
    (¬ furtherPenalty thief ∧ ¬ outwardComplete thief) ∧ ¬ (∀ p, ¬ furtherPenalty p → outwardComplete p) := by
  have exampleCase := incomplete_outward_penance_can_coexist_with_sufficient_inward_contrition thief outwardComplete inwardSufficient furtherPenalty timing conversion justice
  exact ⟨exampleCase, fun duration => exampleCase.2 (duration thief exampleCase.1)⟩

/-- IV.20. Theodore distinguishes the state of immediate peril from survival, and Leo requires moderation according to circumstances. SCTA pl-l4d20c4-d1e118, pl-l4d20c4-d1e127, pl-l4d20c4-d1e131. -/
theorem notifying_a_dying_penitent_of_a_measure_and_imposing_it_after_recovery_are_different_acts {Stage : Type}
    (danger recovery : Stage)
    (informed measureNowImposed recovered mustObserve : Stage → Prop)
    (notice : informed danger)
    (restraint : ¬ measureNowImposed danger)
    (survival : recovered recovery)
    (assigned : measureNowImposed recovery)
    (rule : ∀ s, recovered s → measureNowImposed s → mustObserve s) :
    (informed danger ∧ ¬ measureNowImposed danger) ∧ mustObserve recovery ∧ danger ≠ recovery := by
  have obligation := rule recovery survival assigned
  exact ⟨⟨notice, restraint⟩, obligation, fun same => restraint (same ▸ assigned)⟩

/-- IV.20. Leo’s emergency provision preserves the role of an earlier request while modifying how it can be established. SCTA pl-l4d20c5-d1e115, pl-l4d20c5-d1e118, pl-l4d20c5-d1e127. -/
theorem credible_witnesses_to_an_earlier_request_can_supply_evidence_after_a_dying_person_loses_the_ability_to_speak {Person : Type}
    (dying : Person)
    (requested earlierWitness speaksNow assist : Person → Prop)
    (request : requested dying)
    (evidence : earlierWitness dying)
    (loss : ¬ speaksNow dying)
    (rule : ∀ p, requested p → earlierWitness p → assist p) :
    assist dying ∧ ¬ speaksNow dying ∧ ¬ (∀ p, assist p → speaksNow p) := by
  have help := rule dying request evidence
  exact ⟨help, loss, fun voice => loss (voice dying help)⟩

/-- IV.20. Lombard places a canon allowing action in ultimate necessity beside a text prescribing consultation in the bishop’s absence. SCTA pl-l4d20c6-d1e115, pl-l4d20c6-d1e118, pl-l4d20c6-d1e127, pl-l4d20c6-d1e134. -/
theorem the_exception_in_extremis_and_the_instruction_to_consult_an_absent_bishop_require_both_canons_to_be_kept_in_view {Case : Type}
    (ordinary extreme : Case)
    (bishopAbsent urgent consultPossible consultRequired separatelyAuthorized : Case → Prop)
    (first : bishopAbsent ordinary ∧ urgent ordinary ∧ consultPossible ordinary)
    (second : bishopAbsent extreme ∧ urgent extreme ∧ ¬ consultPossible extreme)
    (consult : ∀ c, bishopAbsent c → urgent c → consultPossible c → consultRequired c)
    (exception : ∀ c, bishopAbsent c → urgent c → ¬ consultPossible c → separatelyAuthorized c) :
    consultRequired ordinary ∧ separatelyAuthorized extreme ∧ ordinary ≠ extreme := by
  exact ⟨consult ordinary first.1 first.2.1 first.2.2, exception extreme second.1 second.2.1 second.2.2, fun same => second.2.2 (same ▸ first.2.2)⟩

/-- IV.20. The Carthaginian qualification distinguishes acts reserved unconditionally from those allowed by episcopal command. SCTA pl-l4d20c6-d1e137, pl-l4d20c6-d1e146, pl-l4d20c6-d1e152, pl-l4d20c6-d1e155. -/
theorem permission_for_delegated_consecration_of_virgins_does_not_extend_to_confection_of_chrism {Act : Type}
    (consecration chrism : Act)
    (delegable authorized permitted : Act → Prop)
    (mandate : authorized consecration)
    (delegation : delegable consecration)
    (permission : ∀ a, authorized a → delegable a → permitted a)
    (reserved : ¬ permitted chrism) :
    permitted consecration ∧ ¬ permitted chrism ∧ consecration ≠ chrism := by
  have allowed := permission consecration mandate delegation
  exact ⟨allowed, reserved, fun same => reserved (same ▸ allowed)⟩

/-- IV.20. The concluding canon gives a conjunction of conditions and directs both an oblation and ransom for captives. SCTA pl-l4d20c7-d1e115, pl-l4d20c7-d1e118. -/
theorem the_councils_rule_for_an_oblation_requires_prevention_and_testimony_in_addition_to_missing_confession {Person : Type}
    (traveler : Person)
    (soughtPriest overtaken goodWitness allowsOblation allowsRansom : Person → Prop)
    (journey : soughtPriest traveler)
    (death : overtaken traveler)
    (testimony : goodWitness traveler)
    (canon : ∀ p, soughtPriest p → overtaken p → goodWitness p → allowsOblation p ∧ allowsRansom p) :
    allowsOblation traveler ∧ allowsRansom traveler := by
  exact canon traveler journey death testimony

/-- IV.21. The exegesis from Matthew is an interpretation of the contrast of ages, not a consequence of two negations alone. SCTA pl-l4d21c1-d1e118. -/
theorem the_exclusion_of_one_offense_in_both_ages_does_not_alone_entail_a_future_pardon_of_some_other_offense {Offense : Type}
    (specified : Offense) :
    ¬ (∀ pardon : Offense → Bool → Prop, (¬ pardon specified false ∧ ¬ pardon specified true) → ∃ f, pardon f true) := by
  intro bare
  obtain ⟨_, impossible⟩ := bare (fun _ _ => False) ⟨id, id⟩
  exact impossible

/-- IV.21. Augustine qualifies his account and Lombard orders the three images by attachment. SCTA pl-l4d21c2-d1e112, pl-l4d21c2-d1e133, pl-l4d21c3-d1e112, pl-l4d21c3-d1e115, pl-l4d21c4-d1e112. -/
theorem the_ordering_of_wood_hay_and_stubble_marks_different_durations_of_purification_under_the_interpretation {Material : Type}
    (wood hay stubble : Material)
    (attachment duration : Material → Nat)
    (first : attachment stubble < attachment hay)
    (second : attachment hay < attachment wood)
    (rule : ∀ a b, attachment a < attachment b → duration a < duration b) :
    duration stubble < duration hay ∧ duration hay < duration wood ∧ duration stubble < duration wood := by
  have shorter := rule stubble hay first
  have longer := rule hay wood second
  exact ⟨shorter, longer, Nat.lt_trans shorter longer⟩

/-- IV.21. The converse example of one who gives alms while still seeking worldly approval corrects the objection’s scope. SCTA pl-l4d21c4-d1e137, pl-l4d21c4-d1e149, pl-l4d21c5-d1e112, pl-l4d21c5-d1e130. -/
theorem the_external_works_associated_with_precious_materials_do_not_suffice_without_the_determining_intention {Person : Type}
    (mixed : Person)
    (contemplates lovesNeighbor doesGood aimsOnlyAtGod buildsPrecious : Person → Prop)
    (acts : contemplates mixed ∧ lovesNeighbor mixed ∧ doesGood mixed)
    (worldly : ¬ aimsOnlyAtGod mixed)
    (character : ∀ p, buildsPrecious p → aimsOnlyAtGod p) :
    (contemplates mixed ∧ lovesNeighbor mixed ∧ doesGood mixed ∧ ¬ buildsPrecious mixed) ∧ ¬ (∀ p, contemplates p → lovesNeighbor p → doesGood p → buildsPrecious p) := by
  have excluded : ¬ buildsPrecious mixed := fun h => worldly (character mixed h)
  exact ⟨⟨acts.1, acts.2.1, acts.2.2, excluded⟩, fun sufficient => excluded (sufficient mixed acts.1 acts.2.1 acts.2.2)⟩

/-- IV.21. The lesser builder remains attached to created goods without preferring them to Christ. SCTA pl-l4d21c5-d1e112, pl-l4d21c5-d1e130, pl-l4d21c5-d1e133. -/
theorem preferring_worldly_goods_to_christ_would_destroy_the_foundation_assumed_by_the_wooden_building {Person : Type}
    (lesser inverted : Person)
    (worldlyAttachment prefersWorld foundation savedThroughFoundation : Person → Prop)
    (attached : worldlyAttachment lesser)
    (keeps : foundation lesser)
    (promise : ∀ p, foundation p → savedThroughFoundation p)
    (inversion : prefersWorld inverted)
    (conflict : ∀ p, prefersWorld p → ¬ foundation p) :
    (worldlyAttachment lesser ∧ foundation lesser ∧ savedThroughFoundation lesser) ∧ ¬ foundation inverted ∧ lesser ≠ inverted := by
  have lost := conflict inverted inversion
  exact ⟨⟨attached, keeps, promise lesser keeps⟩, lost, fun same => lost (same ▸ keeps)⟩

/-- IV.21. Lombard’s positive argument uses the person suddenly overtaken by death while still attached to passing things. SCTA pl-l4d21c1-d1e118, pl-l4d21c2-d1e133, pl-l4d21c5-d1e133, pl-l4d21c6-d1e112, pl-l4d21c6-d1e121, pl-l4d21c6-d1e124. -/
theorem a_saved_person_dying_with_an_unremoved_attachment_requires_some_removal_after_this_life_if_final_purity_is_required {Fault : Type}
    (attachment : Fault)
    (inThisLife afterward finallyRemoved : Fault → Prop)
    (untreated : ¬ inThisLife attachment)
    (salvationRequires : finallyRemoved attachment)
    (times : ∀ f, finallyRemoved f → inThisLife f ∨ afterward f) :
    afterward attachment ∧ (∃ f, ¬ inThisLife f ∧ afterward f) := by
  have later := (times attachment salvationRequires).resolve_left untreated
  exact ⟨later, ⟨attachment, untreated, later⟩⟩

/-- IV.21. Lombard replies to an alternative reading of Gregory that moves the future remission from the fault to the penalty. SCTA pl-l4d21c6-d1e112, pl-l4d21c6-d1e124. -/
theorem the_qualification_to_light_faults_is_unexplained_by_a_reading_about_outstanding_penalties_alone {Fault : Type}
    (grave : Fault)
    (light outstandingPenalty : Fault → Prop)
    (serious : ¬ light grave)
    (residue : outstandingPenalty grave) :
    (∃ f, outstandingPenalty f ∧ ¬ light f) ∧ ¬ (∀ f, outstandingPenalty f → light f) := by
  exact ⟨⟨grave, residue, serious⟩, fun only => serious (only grave residue)⟩

/-- IV.21. The text distinguishes deliberate concealment, failure of memory, and the prior divine knowledge of the offense. SCTA pl-l4d21c7-d1e118, pl-l4d21c7-d1e121, pl-l4d21c7-d1e125, pl-l4d21c7-d1e140. -/
theorem a_truthful_general_confession_can_include_a_forgotten_grave_fault_without_informing_god_of_a_new_fact {Fault : Type}
    (forgotten : Fault)
    (knownWhenDone knownBeforeSpeech includesGenerally remembers : Fault → Prop)
    (witness : knownWhenDone forgotten)
    (knowledge : ∀ f, knownWhenDone f → knownBeforeSpeech f)
    (scope : includesGenerally forgotten)
    (memory : ¬ remembers forgotten) :
    (knownBeforeSpeech forgotten ∧ includesGenerally forgotten ∧ ¬ remembers forgotten) ∧ ¬ (∀ f, includesGenerally f → ¬ knownBeforeSpeech f) := by
  have prior := telling_god_a_fault_already_known_cannot_be_what_first_informs_him_of_it forgotten knownWhenDone knownBeforeSpeech includesGenerally witness knowledge scope
  exact ⟨⟨prior.1, scope, memory⟩, prior.2⟩

/-- IV.21. The text distinguishes grave faults consciously remembered, repeated venial faults, and the general rule for ordinary daily ones. SCTA pl-l4d21c7-d1e118, pl-l4d21c7-d1e121. -/
theorem the_ordinary_sufficiency_of_general_confession_for_innumerable_venial_faults_does_not_abolish_every_case_of_specific_confession {Fault : Type}
    (remembered ordinary : Fault)
    (grave known venial recurrent individuallyRequired generalSuffices : Fault → Prop)
    (serious : grave remembered)
    (available : known remembered)
    (rule : ∀ f, grave f → known f → individuallyRequired f)
    (light : venial ordinary)
    (occasional : ¬ recurrent ordinary)
    (daily : ∀ f, venial f → ¬ recurrent f → generalSuffices f) :
    individuallyRequired remembered ∧ generalSuffices ordinary := by
  exact ⟨rule remembered serious available, daily ordinary light occasional⟩

/-- IV.21. The false accusation of oneself introduces the new fault of lying. SCTA pl-l4d21c8-d1e115, pl-l4d21c8-d1e118. -/
theorem an_invented_fault_does_not_become_a_truthful_confession_by_being_claimed_for_humility {Act : Type}
    (statement : Act)
    (assertsUncommitted truthful lie newFault : Act → Prop)
    (falseAttribution : assertsUncommitted statement)
    (truth : ∀ a, assertsUncommitted a → ¬ truthful a)
    (intentional : ∀ a, assertsUncommitted a → lie a)
    (wrong : ∀ a, lie a → newFault a) :
    ¬ truthful statement ∧ newFault statement ∧ ¬ (∀ a, assertsUncommitted a → ¬ newFault a) := by
  have added := wrong statement (intentional statement falseAttribution)
  exact ⟨truth statement falseAttribution, added, fun humility => humility statement falseAttribution added⟩

/-- IV.21. The rule attributed to Gregory rejects a proposed exception even on account of scandal. SCTA pl-l4d21c8-d1e131, pl-l4d21c8-d1e134. -/
theorem the_confessors_duty_against_disclosure_applies_both_to_a_relative_and_to_a_stranger {Recipient : Type}
    (kin stranger : Recipient)
    (discloses permittedToHear : Recipient → Prop)
    (liableToDeposition : Prop)
    (relative : ¬ permittedToHear kin)
    (outsider : ¬ permittedToHear stranger)
    (rule : ∀ r, discloses r → ¬ permittedToHear r → liableToDeposition) :
    (discloses kin → liableToDeposition) ∧ (discloses stranger → liableToDeposition) := by
  exact ⟨fun h => rule kin h relative, fun h => rule stranger h outsider⟩

/-- IV.21. Urban’s canon joins the consent rule to the stated exception for an ignorant guide. SCTA pl-l4d21c8-d1e143, pl-l4d21c8-d1e149. -/
theorem transfer_to_another_priest_with_consent_or_for_ignorance_does_not_authorize_transfer_from_contempt_alone {Case : Type}
    (permittedCase ignorantGuide contempt : Case)
    (consent previousIgnorance receivesLawfully : Case → Prop)
    (permission : consent permittedCase)
    (exception : previousIgnorance ignorantGuide)
    (noConsent : ¬ consent contempt)
    (noIgnorance : ¬ previousIgnorance contempt)
    (canon : ∀ c, receivesLawfully c ↔ consent c ∨ previousIgnorance c) :
    receivesLawfully permittedCase ∧ receivesLawfully ignorantGuide ∧ ¬ receivesLawfully contempt := by
  have barred : ¬ receivesLawfully contempt := fun h => ((canon contempt).1 h).elim noConsent noIgnorance
  exact ⟨(canon permittedCase).2 (Or.inl permission), (canon ignorantGuide).2 (Or.inr exception), barred⟩

/-- IV.21. City of God XXI.26 leaves open after death only, both before and after, or before so that no further trial follows. The Sentences explicitly adds from purgatorial fire to the temporal opening and suppresses the three alternatives in its quotation. Its conclusion that some faults are remitted after death does not require all subjects to undergo that trial. SCTA pl-l4d21c2-d1e112, pl-l4d21c2-d1e133. -/
theorem the_three_timings_augustine_permits_for_a_purifying_trial_leave_both_the_present_and_the_future_case_open {Reading : Type}
    (onlyHere both onlyAfter : Reading)
    (admitted now later : Reading → Prop)
    (options : admitted onlyHere ∧ admitted both ∧ admitted onlyAfter)
    (first : now onlyHere ∧ ¬ later onlyHere)
    (second : now both ∧ later both)
    (third : ¬ now onlyAfter ∧ later onlyAfter) :
    (onlyHere ≠ both ∧ both ≠ onlyAfter ∧ onlyHere ≠ onlyAfter) ∧ (∃ r, admitted r ∧ later r) ∧ ¬ (∀ r, admitted r → later r) ∧ ¬ (∀ r, admitted r → now r) ∧ ¬ (∀ r, admitted r → ¬ (now r ∧ later r)) := by
  exact ⟨⟨(fun same => first.2 (same ▸ second.2)),(fun same => third.1 (same ▸ second.1)),(fun same => first.2 (same ▸ third.2))⟩,⟨onlyAfter,options.2.2,third.2⟩,(fun all => first.2 (all onlyHere options.1)),(fun all => third.1 (all onlyAfter options.2.2)),fun all => all both options.2.1 second⟩

/-- IV.21. The separate Augustinian source on Psalm 37 warns against treating an assurance of salvation as a measure of the pain of the passage. The Magister edition’s marginal Psalm number is CXXII; the verbal source is Psalm 37.3 and the Master’s own gloss on the latter Psalm has the same comparison. SCTA pl-l4d21c2-d1e112, pl-l4d21c4-d1e112. -/
theorem lasting_security_of_the_builder_does_not_make_a_transitory_penalty_mild {Course : Type}
    (presentTrial laterTrial : Course)
    (saved transient earthly : Course → Prop)
    (severity : Course → Nat)
    (completion : saved laterTrial)
    (passes : transient laterTrial)
    (exampleEarthly : earthly presentTrial)
    (comparison : ∀ c, earthly c → severity c < severity laterTrial) :
    (saved laterTrial ∧ transient laterTrial ∧ severity presentTrial < severity laterTrial) ∧ presentTrial ≠ laterTrial ∧ ¬ (∀ c, saved c → transient c → severity c ≤ severity presentTrial) := by
  have greater := comparison presentTrial exampleEarthly
  exact ⟨⟨completion,passes,greater⟩,(fun same => (Nat.ne_of_lt greater) (congrArg severity same)),fun mild => (Nat.not_le_of_lt greater) (mild laterTrial completion passes)⟩

/-- IV.21. On 1 Corinthians 3:15 Lombard’s Pauline gloss explains loss as less glory or as the undergoing of some penalty. In both the foundation preserves the builder. These alternatives in interpretation are distinct from the additional statement about the removal of venial faults in the Sentences. SCTA pl-l4d21c2-d1e112, pl-l4d21c2-d1e133. -/
theorem the_burning_of_the_building_has_two_readings_in_the_masters_pauline_gloss_while_the_foundation_preserves_the_builder {Reading : Type}
    (lessGlory penal : Reading)
    (loses reducedGlory hasPenalty foundation saved : Reading → Prop)
    (accounts : loses lessGlory ∧ loses penal)
    (first : reducedGlory lessGlory)
    (second : hasPenalty penal)
    (endures : foundation lessGlory ∧ foundation penal)
    (preserves : ∀ r, foundation r → saved r) :
    (loses lessGlory ∧ reducedGlory lessGlory ∧ saved lessGlory) ∧ (loses penal ∧ hasPenalty penal ∧ saved penal) ∧ ¬ (∀ r, loses r → ¬ saved r) := by
  have secureOne := preserves lessGlory endures.1
  have secureTwo := preserves penal endures.2
  exact ⟨⟨accounts.1,first,secureOne⟩,⟨accounts.2,second,secureTwo⟩,fun loss => loss penal accounts.2 secureTwo⟩

/-- IV.21. Enchiridion 18.69 expressly restricts the suggested order of purification to some faithful persons. It excludes the Paulinely described grave offenders except where the crimes are forgiven through fitting penance. This condition is separate from the numerical order of the three images in the Sentences. SCTA pl-l4d21c3-d1e115, pl-l4d21c4-d1e112. -/
theorem the_difference_of_duration_proposed_for_some_faithful_persons_does_not_extend_their_outcome_to_an_unremitted_grave_offense {Material Person : Type}
    (wood hay stubble : Material)
    (attachment duration : Material → Nat)
    (unrepentant : Person)
    (grave remitted included : Person → Prop)
    (first : attachment stubble < attachment hay)
    (second : attachment hay < attachment wood)
    (orderRule : ∀ a b, attachment a < attachment b → duration a < duration b)
    (offense : grave unrepentant)
    (remains : ¬ remitted unrepentant)
    (restriction : ∀ p, included p → grave p → remitted p) :
    (duration stubble < duration hay ∧ duration hay < duration wood ∧ duration stubble < duration wood) ∧ ¬ included unrepentant ∧ ¬ (∀ p, grave p → included p) := by
  have times := the_ordering_of_wood_hay_and_stubble_marks_different_durations_of_purification_under_the_interpretation wood hay stubble attachment duration first second orderRule
  have outside : ¬ included unrepentant := fun has => remains (restriction unrepentant has offense)
  exact ⟨times,outside,fun universal => outside (universal unrepentant offense)⟩

/-- IV.20. Leo 167 q.7 is about one who recovered and neglected the penance previously accepted while sick. The person is corrigible and is to be admonished again. The following question reserves the judgment concerning one who died before receiving communion. SCTA pl-l4d20c1-d1e115, pl-l4d20c1-d1e118. -/
theorem the_living_person_who_neglected_a_promise_after_recovery_is_blamed_while_the_possibility_of_a_later_return_keeps_exhortation_open {Stage : Type}
    (illness recovery maturity : Stage)
    (precedes : Stage → Stage → Prop)
    (requested neglects fulfills alive : Stage → Prop)
    (despair : Prop)
    (earlier : precedes illness recovery ∧ precedes recovery maturity)
    (petition : requested illness)
    (failure : neglects recovery ∧ alive recovery)
    (later : fulfills maturity)
    (finality : despair → ∀ t, precedes recovery t → ¬ fulfills t) :
    (requested illness ∧ alive recovery ∧ neglects recovery ∧ ¬ despair) ∧ (∃ t, precedes recovery t ∧ fulfills t) ∧ ¬ (∀ t v, neglects t → precedes t v → ¬ fulfills v) := by
  have possibility : ∃ t, precedes recovery t ∧ fulfills t := ⟨maturity,earlier.2,later⟩
  have free : ¬ despair := fun abandoned => finality abandoned maturity earlier.2 later
  exact ⟨⟨petition,failure.2,failure.1,free⟩,possibility,fun finalFailure => finalFailure recovery maturity failure.1 earlier.2 later⟩

/-- IV.20. The Psalter uses late penance to give hope to a person who offers perfectly at the end. Richard reads the evening offering in the contrary argument as something begun promptly and kept through life, while allowing genuine late conversion in the thief. SCTA pl-l4d20c1-d1e143, pl-l4d20c1-d1e161, pl-l4d20c1-d1e182. -/
theorem an_evening_offering_can_be_perfect_at_the_end_whether_the_penitential_course_began_early_or_late {Person : Type}
    (thief steady : Person)
    (atEnd beganLate pardoned mayDelay : Person → Prop)
    (thiefAtEnd : atEnd thief ∧ beganLate thief ∧ pardoned thief)
    (perseverance : atEnd steady ∧ ¬ beganLate steady)
    (practical : ¬ mayDelay steady) :
    (∃ p, atEnd p ∧ beganLate p ∧ pardoned p) ∧ (∃ p, atEnd p ∧ ¬ beganLate p) ∧ ¬ (∀ p, atEnd p → beganLate p) ∧ ¬ (∀ p, beganLate p → pardoned p → ∀ q, mayDelay q) := by
  have thiefCase := the_good_thiefs_late_pardon_establishes_possibility_but_supplies_no_license_to_delay_conversion thief steady beganLate pardoned mayDelay thiefAtEnd.2.1 thiefAtEnd.2.2 practical
  exact ⟨⟨thief,thiefAtEnd⟩,⟨steady,perseverance⟩,(fun all => perseverance.2 (all steady perseverance.1)),thiefCase.2.2⟩

/-- IV.20. The anonymous On True and False Penance ch.18 joins deliverance from death to temporal purgation. Augustine’s own exposition of Psalm 37.3 likewise draws on 1 Corinthians 3.15 to counter the inference from being saved to slight suffering, citing both martyrs and wrongdoers. SCTA pl-l4d20c1-d1e173, pl-l4d20c1-d1e182. -/
theorem the_hope_of_eventual_salvation_does_not_make_a_finite_purgation_lighter_than_every_suffering_borne_in_this_life {Person Suffering : Type}
    (penitent : Person)
    (purging martyrdom criminalPenalty : Suffering)
    (trulyTurns liableEternally debtUnmet temporalPurgation : Person → Prop)
    (inThisLife : Suffering → Prop)
    (severity : Suffering → Nat)
    (conversion : trulyTurns penitent)
    (mercy : ∀ p, trulyTurns p → ¬ liableEternally p)
    (shortfall : debtUnmet penitent)
    (justice : ∀ p, trulyTurns p → debtUnmet p → temporalPurgation p)
    (examples : inThisLife martyrdom ∧ inThisLife criminalPenalty)
    (comparison : ∀ s, inThisLife s → severity s < severity purging) :
    (¬ liableEternally penitent ∧ temporalPurgation penitent) ∧ (severity martyrdom < severity purging ∧ severity criminalPenalty < severity purging) ∧ ¬ inThisLife purging := by
  have release := the_remission_of_eternal_penalty_can_coexist_with_a_remaining_temporal_penalty penitent trulyTurns liableEternally debtUnmet temporalPurgation conversion mercy shortfall justice
  exact ⟨⟨release.1,release.2.1⟩,⟨comparison martyrdom examples.1,comparison criminalPenalty examples.2⟩,fun earthly => Nat.lt_irrefl _ (comparison purging earthly)⟩

end Lombard
