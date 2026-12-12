import Scholasticism.Aquinas.TertiaEucharisticAccidents

namespace Aquinas.Tertia

/-- ST III.80.1. Two senses of eating. -/
theorem reception_of_the_sign_can_be_distinguished_from_participation_in_its_fruit
    (E : Type)
    (recipient : E)
    (receivesSign unitedInCharity eatsFruitfully : E → Prop)
    (reception : receivesSign recipient)
    (obstacle : ¬ unitedInCharity recipient)
    (fruit : ∀ x, eatsFruitfully x → unitedInCharity x)
    : receivesSign recipient ∧ ¬ eatsFruitfully recipient := ⟨reception, fun h => obstacle (fruit recipient h)⟩

/-- ST III.80.2. Angelic participation. -/
theorem angelic_participation_in_christ_does_not_require_belief_under_sensible_signs
    (E : Type)
    (angel : E)
    (beholdsChrist feedsOnChrist needsSacramentalSigns : E → Prop)
    (vision : beholdsChrist angel)
    (food : ∀ x, beholdsChrist x → feedsOnChrist x)
    (immediacy : ∀ x, beholdsChrist x → ¬ needsSacramentalSigns x)
    : feedsOnChrist angel ∧ ¬ needsSacramentalSigns angel := ⟨food angel vision, immediacy angel vision⟩

/-- ST III.80.3. The object received by a sinner. -/
theorem lack_of_charity_does_not_change_the_object_sacramentally_received
    (E F : Type)
    (sinner : E)
    (sign : F)
    (takesSpecies eatsBody : E → F → Prop)
    (containsBody : F → Prop)
    (inCharity : E → Prop)
    (taking : takesSpecies sinner sign)
    (persistence : containsBody sign)
    (unionRule : ∀ x y, takesSpecies x y → containsBody y → eatsBody x y)
    (obstacle : ¬ inCharity sinner)
    : eatsBody sinner sign ∧ ¬ inCharity sinner := ⟨unionRule sinner sign taking persistence, obstacle⟩

/-- ST III.80.4. Truthfulness in the use of a sign. -/
theorem a_profession_of_union_and_the_absence_of_union_make_a_sacramental_sign_false_in_its_use
    (E : Type)
    (recipient : E)
    (receives professesUnion hasUnion : E → Prop)
    (act : receives recipient)
    (sign : ∀ x, receives x → professesUnion x)
    (fault : ¬ hasUnion recipient)
    : ∃ x, professesUnion x ∧ ¬ hasUnion x := ⟨recipient, sign recipient act, fault⟩

/-- ST III.80.5. Ordering kinds of offense. -/
theorem a_worthy_object_of_great_reverence_does_not_make_every_violation_the_greatest_possible
    (thisFault directHatred lesserFault : Nat)
    (objectOfReverence : lesserFault < thisFault)
    (directOpposition : thisFault < directHatred)
    : lesserFault < thisFault ∧ ¬ (∀ x, x ≤ thisFault) := ⟨objectOfReverence, fun h => Nat.not_le_of_gt directOpposition (h directHatred)⟩

/-- ST III.80.6. Concealed and public faults. -/
theorem private_knowledge_of_a_fault_can_warrant_admonition_without_warranting_public_refusal
    (E : Type)
    (caseOfFault : E)
    (knownPrivately publiclyEstablished admonitionPossible publicRefusalWarranted : E → Prop)
    (knowledge : knownPrivately caseOfFault)
    (concealed : ¬ publiclyEstablished caseOfFault)
    (counsel : ∀ x, knownPrivately x → admonitionPossible x)
    (publicRule : ∀ x, publicRefusalWarranted x → publiclyEstablished x)
    : admonitionPossible caseOfFault ∧ ¬ publicRefusalWarranted caseOfFault := ⟨counsel caseOfFault knowledge, fun h => concealed (publicRule caseOfFault h)⟩

/-- ST III.80.7. Involuntary bodily events and responsibility. -/
theorem an_involuntary_event_without_a_grave_cause_does_not_establish_a_necessary_obstacle
    (E : Type)
    (event : E)
    (nocturnalEvent graveFault necessaryObstacle : E → Prop)
    (involuntaryEvent : nocturnalEvent event)
    (innocentCause : ¬ graveFault event)
    (necessity : ∀ x, necessaryObstacle x → graveFault x)
    : nocturnalEvent event ∧ ¬ necessaryObstacle event := ⟨involuntaryEvent, fun h => innocentCause (necessity event h)⟩

/-- ST III.80.8. Fasting before reception. -/
theorem viaticum_supplies_an_exception_to_an_ordinary_fasting_requirement
    (E : Type)
    (dying : E)
    (alreadyAte needsViaticum canReceive : E → Prop)
    (food : alreadyAte dying)
    (danger : needsViaticum dying)
    (exceptionRule : ∀ x, needsViaticum x → canReceive x)
    : ¬ (∀ x, alreadyAte x → ¬ canReceive x) := fun h => h dying food (exceptionRule dying danger)

/-- ST III.80.9. Evidence of a prior disposition. -/
theorem prior_devotion_can_be_evidence_when_a_dying_recipient_cannot_currently_respond
    (E : Type)
    (person : E)
    (previouslyDevout currentlyResponsive inDangerOfDeath safeReception mayCommunicate : E → Prop)
    (testimony : previouslyDevout person)
    (nowSilent : ¬ currentlyResponsive person)
    (danger : inDangerOfDeath person)
    (safety : safeReception person)
    (rule : ∀ x, previouslyDevout x → inDangerOfDeath x → safeReception x → mayCommunicate x)
    : mayCommunicate person ∧ ¬ currentlyResponsive person := ⟨rule person testimony danger safety, nowSilent⟩

/-- ST III.80.10. Frequency of reception. -/
theorem the_daily_value_of_the_food_and_the_daily_readiness_of_the_recipient_are_distinct
    (E : Type)
    (today : E)
    (available remedial wellDisposed shouldReceiveToday : E → Prop)
    (availableToday : available today)
    (benefit : ∀ x, available x → remedial x)
    (unprepared : ¬ wellDisposed today)
    (fittingness : ∀ x, shouldReceiveToday x → wellDisposed x)
    : remedial today ∧ ¬ shouldReceiveToday today := ⟨benefit today availableToday, fun h => unprepared (fittingness today h)⟩

/-- ST III.80.11. Precept, desire and actual reception. -/
theorem a_liturgical_schedule_determines_occasions_for_fulfilling_a_general_precept
    (E : Type)
    (appointedDay : E)
    (appointed implementsPrecept : E → Prop)
    (statute : appointed appointedDay)
    (determination : ∀ d, appointed d → implementsPrecept d)
    : ∃ d, appointed d ∧ implementsPrecept d := ⟨appointedDay, statute, determination appointedDay statute⟩

/-- ST III.80.12. Reception under either species. -/
theorem wholeness_under_one_species_and_the_completeness_of_a_celebration_are_different_conditions
    (E : Type)
    (breadAlone : E)
    (wholeChristReceived bothSpeciesUsed fullRepresentation : E → Prop)
    (concomitance : wholeChristReceived breadAlone)
    (oneSpecies : ¬ bothSpeciesUsed breadAlone)
    (sign : ∀ x, fullRepresentation x → bothSpeciesUsed x)
    : wholeChristReceived breadAlone ∧ ¬ fullRepresentation breadAlone := ⟨concomitance, fun h => oneSpecies (sign breadAlone h)⟩

/-- ST III.81.1. The institutor as participant. -/
theorem christs_prior_example_extends_the_rule_of_doing_before_teaching_to_his_own_reception
    (E F : Type)
    (christ : E)
    (communion : F)
    (enjoins givesExample practices : E → F → Prop)
    (institution : enjoins christ communion)
    (exemplitude : ∀ x, enjoins christ x → givesExample christ x)
    (deed : ∀ x y, givesExample x y → practices x y)
    : practices christ communion := deed christ communion (exemplitude communion institution)

/-- ST III.81.2. Judas at the supper. -/
theorem concealed_treachery_does_not_supply_the_public_ground_for_excluding_judas
    (E : Type)
    (judas : E)
    (treachery publiclyKnown excludedForFault : E → Prop)
    (fault : treachery judas)
    (concealment : ¬ publiclyKnown judas)
    (exemplaryRule : ∀ x, excludedForFault x → publiclyKnown x)
    : treachery judas ∧ ¬ excludedForFault judas := ⟨fault, fun h => concealment (exemplaryRule judas h)⟩

/-- ST III.81.3. A passible body and the mode of its presence. -/
theorem external_contact_with_the_eucharistic_species_does_not_imply_contact_with_christs_own_dimensions
    (E : Type)
    (contactAtSupper : E)
    (reachesSpecies reachesProperDimensions immediatelyAffectsBody : E → Prop)
    (sensible : reachesSpecies contactAtSupper)
    (mediation : ¬ reachesProperDimensions contactAtSupper)
    (ordinaryContact : ∀ x, immediatelyAffectsBody x → reachesProperDimensions x)
    : reachesSpecies contactAtSupper ∧ ¬ immediatelyAffectsBody contactAtSupper := ⟨sensible, fun h => mediation (ordinaryContact contactAtSupper h)⟩

/-- ST III.81.4. A host reserved through the Passion. -/
theorem a_separated_soul_would_no_longer_be_present_by_concomitance_with_the_body
    (E F : Type)
    (bread : E)
    (body soul : F)
    (direct : E → F → Prop)
    (reallyJoined : F → F → Prop)
    (onlyDirectTerm : ∀ z, direct bread z → z = body)
    (death : ¬ reallyJoined body soul)
    : ¬ presentByConcomitance direct reallyJoined bread soul := by
  rintro ⟨z, hz, hj⟩
  exact death (onlyDirectTerm z hz ▸ hj)

end Aquinas.Tertia
