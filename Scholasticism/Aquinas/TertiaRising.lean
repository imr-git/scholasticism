import Scholasticism.Aquinas.TertiaRedemption

namespace Aquinas.Tertia

/-- ST III.52.1. Reasons for the descent. -/
theorem bearing_the_common_condition_and_liberating_the_captives_are_distinct_ends_of_descent
    (E : Type)
    (descent : E)
    (sharesCondition liberatesCaptives manifestsPower : E → Prop)
    (solidarity : sharesCondition descent)
    (rescue : liberatesCaptives descent)
    (victory : ∀ x, liberatesCaptives x → manifestsPower x)
    : sharesCondition descent ∧ manifestsPower descent := ⟨solidarity, victory descent rescue⟩

/-- ST III.52.2. Two senses of presence in the underworld. -/
theorem presence_through_an_effect_does_not_locate_the_soul_in_every_recipient_region
    (E F : Type)
    (soul : E)
    (fathers other : F)
    (presentIn effectsIn : E → F → Prop)
    (location : presentIn soul fathers)
    (influence : effectsIn soul other)
    (distinction : ¬ presentIn soul other)
    : presentIn soul fathers ∧ ¬ (∀ r, effectsIn soul r → presentIn soul r) := ⟨location, fun h => distinction (h other influence)⟩

/-- ST III.52.3. The whole Christ and every constituent. -/
theorem the_whole_person_can_be_present_according_to_a_part_without_every_part_being_there
    (E F : Type)
    (christ soul body : E)
    (region : F)
    (partPresent personalPresence : E → F → Prop)
    (descent : partPresent soul region)
    (tomb : ¬ partPresent body region)
    (personalUnion : ∀ r, partPresent soul r → personalPresence christ r)
    : personalPresence christ region ∧ ¬ partPresent body region := ⟨personalUnion region descent, tomb⟩

/-- ST III.52.4. The duration of the descent. -/
theorem a_single_moment_of_reunion_terminates_the_two_separate_intervals
    (E : Type)
    (reunion : E)
    (soulLeavesUnderworld bodyLeavesTomb : E → Prop)
    (soul : soulLeavesUnderworld reunion)
    (body : bodyLeavesTomb reunion)
    : ∃ t, soulLeavesUnderworld t ∧ bodyLeavesTomb t := ⟨reunion, soul, body⟩

/-- ST III.52.5. Liberation of the fathers. -/
theorem removal_of_the_only_remaining_bar_opens_the_way_for_the_fathers
    (E : Type)
    (father : E)
    (personalFaultRemitted commonBarRemoved canEnter : E → Prop)
    (personal : personalFaultRemitted father)
    (passion : commonBarRemoved father)
    (access : ∀ x, personalFaultRemitted x → commonBarRemoved x → canEnter x)
    : canEnter father := access father personal passion

/-- ST III.52.6. Why the source excludes the definitively condemned. -/
theorem lack_of_union_through_formed_faith_excludes_the_specified_liberating_effect
    (E : Type)
    (soul : E)
    (unitedByFormedFaith releasedByDescent : E → Prop)
    (state : ¬ unitedByFormedFaith soul)
    (participation : ∀ x, releasedByDescent x → unitedByFormedFaith x)
    : ¬ releasedByDescent soul := fun h => state (participation soul h)

/-- ST III.52.7. Aquinas’s historical position concerning children. -/
theorem the_sources_proposed_absence_of_grace_restricts_the_fruit_of_liberation
    (E : Type)
    (child : E)
    (hasGrace obtainsEternalLife : E → Prop)
    (historicalPremise : ¬ hasGrace child)
    (requirement : ∀ x, obtainsEternalLife x → hasGrace x)
    : ¬ obtainsEternalLife child := fun h => historicalPremise (requirement child h)

/-- ST III.52.8. Purification and the lasting efficacy of the Passion. -/
theorem one_enduring_efficacy_gives_the_same_rule_for_comparable_purgatorial_cases
    (E : Type)
    (earlier later : E)
    (meetsCondition canBeReleased : E → Prop)
    (first : meetsCondition earlier)
    (second : meetsCondition later)
    (enduringRule : ∀ x, meetsCondition x → canBeReleased x)
    : canBeReleased earlier ∧ canBeReleased later := ⟨enduringRule earlier first, enduringRule later second⟩

/-- ST III.53.1. The ends served by the resurrection. -/
theorem resurrection_completes_a_work_that_death_alone_does_not_manifest
    (E : Type)
    (christ : E)
    (deathAttested rises certifiesHope : E → Prop)
    (death : deathAttested christ)
    (victory : rises christ)
    (exemplar : ∀ x, deathAttested x → rises x → certifiesHope x)
    : certifiesHope christ := exemplar christ death victory

/-- ST III.53.2. The third day. -/
theorem the_timing_must_allow_both_evidence_of_death_and_prompt_confirmation
    (E : Type)
    (thirdDay : E)
    (enoughToAttestDeath promptEnoughForFaith fittingTime : E → Prop)
    (evidence : enoughToAttestDeath thirdDay)
    (hope : promptEnoughForFaith thirdDay)
    (balance : ∀ x, enoughToAttestDeath x → promptEnoughForFaith x → fittingTime x)
    : fittingTime thirdDay := balance thirdDay evidence hope

/-- ST III.53.3. The first perfect resurrection. -/
theorem an_earlier_return_to_mortal_life_does_not_defeat_priority_in_immortal_resurrection
    (E : Type)
    (earlier christ : E)
    (returnsToLife diesAgain perfectRising : E → Prop)
    (earlierLife : returnsToLife earlier)
    (laterDeath : diesAgain earlier)
    (finality : ∀ x, perfectRising x → ¬ diesAgain x)
    (christRisen : perfectRising christ)
    : (returnsToLife earlier ∧ ¬ perfectRising earlier) ∧ perfectRising christ := ⟨⟨earlierLife, fun h => finality earlier h laterDeath⟩, christRisen⟩

/-- ST III.53.4. Christ rises by his own divine power. -/
theorem the_divine_power_of_the_same_person_reunites_the_created_soul_and_body
    (E : Type)
    (christ : E)
    (canReuniteAsGod canReuniteByCreatureAlone risesThroughDivinePower : E → Prop)
    (unity : canReuniteAsGod christ)
    (creatureLimit : ¬ canReuniteByCreatureAlone christ)
    (act : ∀ x, canReuniteAsGod x → risesThroughDivinePower x)
    : risesThroughDivinePower christ ∧ ¬ canReuniteByCreatureAlone christ := ⟨act christ unity, creatureLimit⟩

/-- ST III.54.1. The reality of the risen body. -/
theorem an_apparent_body_would_fail_the_identity_condition_of_true_resurrection
    (E : Type)
    (risen : E)
    (genuinelyEmbodied appearsOnly trueResurrection : E → Prop)
    (resurrection : trueResurrection risen)
    (identity : ∀ x, trueResurrection x → genuinelyEmbodied x)
    (phantom : ∀ x, appearsOnly x → ¬ genuinelyEmbodied x)
    : genuinelyEmbodied risen ∧ ¬ appearsOnly risen := ⟨identity risen resurrection, fun h => phantom risen h (identity risen resurrection)⟩

/-- ST III.54.2. Glory of the resumed body. -/
theorem the_unimpeded_glory_of_the_soul_reaches_the_resumed_body
    (E : Type)
    (christ : E)
    (soulGlorified overflowUnimpeded bodyGlorified : E → Prop)
    (soul : soulGlorified christ)
    (resurrection : overflowUnimpeded christ)
    (overflow : ∀ x, soulGlorified x → overflowUnimpeded x → bodyGlorified x)
    : bodyGlorified christ := overflow christ soul resurrection

/-- ST III.54.3. Integral human nature after resurrection. -/
theorem bodily_integrity_requires_the_members_belonging_to_true_human_nature
    (E : Type)
    (member : E)
    (belongsToIntegrity restored : E → Prop)
    (properPart : belongsToIntegrity member)
    (completion : ∀ p, belongsToIntegrity p → restored p)
    : restored member := completion member properPart

/-- ST III.54.4. The scars after healing. -/
theorem the_presence_of_scars_can_ground_testimony_without_present_injury
    (E : Type)
    (body : E)
    (retainsScars bearsWitness currentlyWounded : E → Prop)
    (marks : retainsScars body)
    (sign : ∀ x, retainsScars x → bearsWitness x)
    (healed : ¬ currentlyWounded body)
    : bearsWitness body ∧ ¬ currentlyWounded body := ⟨sign body marks, healed⟩

/-- ST III.55.1. The proper witnesses of the risen life. -/
theorem knowledge_from_chosen_witnesses_can_extend_beyond_their_own_number
    (E : Type)
    (witness laterBeliever : E)
    (sawRisen believesThroughTestimony : E → Prop)
    (sight : sawRisen witness)
    (transmission : believesThroughTestimony laterBeliever)
    (absent : ¬ sawRisen laterBeliever)
    : (∃ x, sawRisen x) ∧ (∃ y, believesThroughTestimony y ∧ ¬ sawRisen y) := ⟨⟨witness, sight⟩, ⟨laterBeliever, transmission, absent⟩⟩

/-- ST III.55.2. The event itself and its later announcement. -/
theorem an_angelic_announcement_can_precede_a_witness_sight_of_the_risen_body
    (E : Type)
    (hearer : E)
    (receivesAnnouncement seesTransition receivesEvidenceLater : E → Prop)
    (message : receivesAnnouncement hearer)
    (unobserved : ¬ seesTransition hearer)
    (pedagogy : ∀ x, receivesAnnouncement x → receivesEvidenceLater x)
    : receivesEvidenceLater hearer ∧ ¬ seesTransition hearer := ⟨pedagogy hearer message, unobserved⟩

/-- ST III.55.3. The frequency of appearances. -/
theorem periodic_appearances_can_attest_bodily_reality_without_suggesting_a_return_to_mortality
    (E : Type)
    (witness : E)
    (repeatedEncounters continuousResidence knowsBody : E → Prop)
    (visits : repeatedEncounters witness)
    (distinction : ¬ continuousResidence witness)
    (attestation : ∀ x, repeatedEncounters x → knowsBody x)
    : knowsBody witness ∧ ¬ continuousResidence witness := ⟨attestation witness visits, distinction⟩

/-- ST III.55.4. The form perceived on the road. -/
theorem an_appearance_under_an_unrecognized_form_can_address_a_doubting_recipient
    (E : Type)
    (disciple : E)
    (encounters failsToRecognize faithUnsettled : E → Prop)
    (meeting : encounters disciple)
    (doubt : faithUnsettled disciple)
    (pedagogy : ∀ x, encounters x → faithUnsettled x → failsToRecognize x)
    : encounters disciple ∧ failsToRecognize disciple := ⟨meeting, pedagogy disciple meeting doubt⟩

/-- ST III.55.5. Two senses of argument. -/
theorem sensible_evidence_and_deduction_from_natural_principles_are_distinct_kinds_of_proof
    (E : Type)
    (resurrection : E)
    (hasSensibleEvidence demonstrableByNaturalCauses : E → Prop)
    (witness : hasSensibleEvidence resurrection)
    (supernatural : ¬ demonstrableByNaturalCauses resurrection)
    : ¬ (∀ x, hasSensibleEvidence x → demonstrableByNaturalCauses x) := fun h => supernatural (h resurrection witness)

/-- ST III.55.6. What the appearances jointly show. -/
theorem complementary_signs_can_support_identity_and_a_glorified_condition
    (E : Type)
    (touch disappearance : E)
    (supportsIdentity supportsGlorification : E → Prop)
    (scars : supportsIdentity touch)
    (power : supportsGlorification disappearance)
    : (∃ x, supportsIdentity x) ∧ (∃ y, supportsGlorification y) := ⟨⟨touch, scars⟩, ⟨disappearance, power⟩⟩

/-- ST III.56.1. Christ’s resurrection and the resurrection of bodies. -/
theorem the_instrument_naturally_united_to_the_word_communicates_life_to_others
    (E : Type)
    (word christ other : E)
    (givesLifeTo actsThrough : E → E → Prop)
    (first : givesLifeTo word christ)
    (union : actsThrough word christ)
    (extensionRule : ∀ x y, givesLifeTo x y → actsThrough x y → givesLifeTo x other)
    : givesLifeTo word other := extensionRule word christ first union

/-- ST III.56.2. Spiritual resurrection and its exemplar. -/
theorem one_divine_source_can_quicken_body_and_soul_in_distinct_ways
    (E : Type)
    (body soul : E)
    (givesLifeByGrace givesLifeBySoul : E → Prop)
    (spiritual : givesLifeByGrace soul)
    (corporeal : givesLifeBySoul body)
    : (∃ x, givesLifeByGrace x) ∧ (∃ y, givesLifeBySoul y) := ⟨⟨soul, spiritual⟩, ⟨body, corporeal⟩⟩

end Aquinas.Tertia
