import Scholasticism.Aquinas.SupplementWordsAndPrayerInAnointing

namespace Aquinas.Supplement

/-- ST Suppl. 30.1. A necessary disposition and a sufficient cause (objection 1). -/
theorem the_need_for_penance_excludes_anointing_as_a_remissive_cause_only_if_the_two_are_mutually_exclusive
    (E : Type)
    (caseAtHand : E)
    (needsPenance forgivenThroughAnointing : E → Prop)
    (penitentialNeed : needsPenance caseAtHand)
    (exclusion : ∀ c, forgivenThroughAnointing c → ¬ needsPenance c)
    : ¬ forgivenThroughAnointing caseAtHand := fun h => exclusion caseAtHand h penitentialNeed

/-- ST Suppl. 30.1. The stain, liability and remnants (objection 2). -/
theorem the_three_denials_cover_all_remission_only_under_the_objectors_exhaustive_division
    (E : Type)
    (rite : E)
    (remits removesStain cancelsPenalty removesDisposition : E → Prop)
    (denials : ¬ removesStain rite ∧ ¬ cancelsPenalty rite ∧ ¬ removesDisposition rite)
    (exhaustive : ∀ x, remits x → removesStain x ∨ cancelsPenalty x ∨ removesDisposition x)
    : ¬ remits rite := fun h => (exhaustive rite h).elim denials.1 (fun v => v.elim denials.2.1 denials.2.2)

/-- ST Suppl. 30.1. Successive action and instantaneous remission (objection 3). -/
theorem the_duration_of_a_sequence_excludes_an_instantaneous_effect_only_under_an_equal_duration_rule
    (E F : Type)
    (rite : E)
    (remission : F)
    (takesTime : E → Prop)
    (extendedEffect : F → Prop)
    (produces : E → F → Prop)
    (stages : takesTime rite)
    (instant : ¬ extendedEffect remission)
    (equalDuration : ∀ r e, takesTime r → produces r e → extendedEffect e)
    : ¬ produces rite remission := fun h => instant (equalDuration rite remission stages h)

/-- ST Suppl. 30.1. The condition in James (contrary argument 1). -/
theorem the_conditional_in_james_provides_forgiveness_for_a_sick_recipient_with_sin
    (E : Type)
    (recipient : E)
    (inSin forgiven : E → Prop)
    (james : ∀ x, inSin x → forgiven x)
    (present : inSin recipient)
    : forgiven recipient := james recipient present

/-- ST Suppl. 30.1. The intermediate premise of grace (contrary argument 2). -/
theorem a_new_law_sacrament_is_ordered_to_forgiveness_through_the_grace_it_confers
    (E : Type)
    (anointing : E)
    (newLaw confersGrace worksForRemission : E → Prop)
    (riteOfNewLaw : newLaw anointing)
    (sacramentalGrace : ∀ x, newLaw x → confersGrace x)
    (remissionByGrace : ∀ x, confersGrace x → worksForRemission x)
    : worksForRemission anointing := remissionByGrace anointing (sacramentalGrace anointing riteOfNewLaw)

/-- Three independent features distinguished in Suppl. 30.1, especially ad 2. -/
structure SpiritualConditionAtAnointing where
  weakened : Bool
  presentGuilt : Bool
  acquiredHabit : Bool
  deriving DecidableEq

/-- The effect attributed to the rite under the article's unobstructed-recipient hypothesis. -/
def afterUnobstructedAnointing (s : SpiritualConditionAtAnointing) : SpiritualConditionAtAnointing :=
  { s with weakened := false, presentGuilt := false }

theorem overcoming_weakness_removes_existing_guilt_conditionally_and_keeps_acquired_habits_distinct
    (s : SpiritualConditionAtAnointing) :
    (afterUnobstructedAnointing s).weakened = false ∧
    (s.presentGuilt ≠ (afterUnobstructedAnointing s).presentGuilt ↔ s.presentGuilt = true) ∧
    (afterUnobstructedAnointing s).acquiredHabit = s.acquiredHabit ∧
    (∃ t, t.weakened = true ∧ t.presentGuilt = false ∧
      (afterUnobstructedAnointing t).weakened = false ∧ (afterUnobstructedAnointing t).acquiredHabit = true) := by
  refine ⟨rfl, ?_, rfl, ⟨⟨true, false, true⟩, rfl, rfl, rfl, rfl⟩⟩
  cases s with
  | mk w g h => cases g <;> simp [afterUnobstructedAnointing]

/-- ST Suppl. 30.1. Actual reception and the purpose of penance (reply 1). -/
theorem remission_obtained_through_another_sacrament_can_preserve_penitential_intention_without_actual_reception
    (E : Type)
    (person : E)
    (forgivenOtherwise actualPenance intendsPenance : E → Prop)
    (otherRite : forgivenOtherwise person)
    (noActualReception : ¬ actualPenance person)
    (principalRite : ∀ x, forgivenOtherwise x → intendsPenance x)
    : intendsPenance person ∧ ¬ actualPenance person := ⟨principalRite person otherRite, noActualReception⟩

/-- ST Suppl. 30.1. Three respects in which a fault is remitted (reply 2). -/
theorem an_unchanged_assigned_penance_and_acquired_disposition_are_compatible_with_a_reduced_burden
    (earlierBurden laterBurden assignedBefore assignedAfter : Nat)
    (previousHabit remainsHabit : Prop)
    (lighter : laterBurden < earlierBurden)
    (sameAssignment : assignedAfter = assignedBefore)
    (retained : previousHabit ∧ remainsHabit)
    : assignedAfter = assignedBefore ∧ laterBurden ≠ earlierBurden ∧ remainsHabit := ⟨sameAssignment, Nat.ne_of_lt lighter, retained.2⟩

/-- ST Suppl. 30.1. The completion of the sequence (reply 3). -/
theorem a_sequence_with_distinct_stages_can_have_one_final_stage_at_which_the_effect_occurs
    (first last : Nat)
    (graceAt : Nat → Prop)
    (successive : first < last)
    (onset : ∀ t, graceAt t ↔ t = last)
    : ¬ graceAt first ∧ graceAt last := ⟨fun h => (Nat.ne_of_lt successive) ((onset first).mp h), (onset last).mpr rfl⟩

/-- ST Suppl. 30.2. The object of a spiritual medicine (objection 1). -/
theorem a_spiritual_medicine_excludes_a_bodily_effect_only_if_every_effect_must_be_its_principal_target
    (E F : Type)
    (rite : E)
    (health : F)
    (spiritualMedicine : E → Prop)
    (spiritual : F → Prop)
    (produces : E → F → Prop)
    (kind : spiritualMedicine rite)
    (bodily : ¬ spiritual health)
    (exclusive : ∀ x e, spiritualMedicine x → produces x e → spiritual e)
    : ¬ produces rite health := fun h => bodily (exclusive rite health kind h)

/-- ST Suppl. 30.2. A devout recipient who remains sick (objection 2). -/
theorem the_unrecovered_devout_recipient_excludes_an_unconditional_health_effect
    (E : Type)
    (recipient : E)
    (devout restoredHealth : E → Prop)
    (devotion : devout recipient)
    (persistence : ¬ restoredHealth recipient)
    : ¬ (∀ x, devout x → restoredHealth x) := fun h => persistence (h recipient devotion)

/-- ST Suppl. 30.2. Two descriptions of efficacy (objection 3). -/
theorem attribution_to_prayer_excludes_attribution_to_the_sacrament_only_under_a_separation_premise
    (E : Type)
    (health : E)
    (attributedToPrayer attributedToRite : E → Prop)
    (james : attributedToPrayer health)
    (exclusivity : ∀ x, attributedToPrayer x → ¬ attributedToRite x)
    : ¬ attributedToRite health := exclusivity health james

/-- ST Suppl. 30.2. Apostolic anointing in Mark (contrary argument 1). -/
theorem the_healings_in_mark_support_a_later_capacity_if_the_churchs_effective_power_does_not_diminish
    (E F : Type)
    (beforePassion afterPassion : E)
    (bodilyHealing : F)
    (possibleThrough : E → F → Prop)
    (mark : possibleThrough beforePassion bodilyHealing)
    (comparison : ∀ e, possibleThrough beforePassion e → possibleThrough afterPassion e)
    : possibleThrough afterPassion bodilyHealing := comparison bodilyHealing mark

/-- ST Suppl. 30.2. Two external acts and what they signify (contrary argument 2). -/
theorem the_parallel_of_washing_and_healing_depends_on_both_outward_action_and_inward_signification
    (E F : Type)
    (baptism anointing : E)
    (cleansing healing : F)
    (outward inward : E → F → Prop)
    (first : outward baptism cleansing ∧ inward baptism cleansing)
    (second : outward anointing healing)
    (analogy : ∀ r e, outward r e → inward r e)
    : inward anointing healing ∧ inward baptism cleansing := ⟨analogy anointing healing second, first.2⟩

/-- ST Suppl. 30.2. The two directions of the conditional account. -/
theorem bodily_recovery_is_equivalent_to_advancing_the_spiritual_end_for_an_unobstructed_recipient
    (E : Type)
    (helped other : E)
    (clearRecipient furthersSpiritualHealing recovers : E → Prop)
    (onlyWhen : ∀ x, recovers x → furthersSpiritualHealing x)
    (whenever : ∀ x, clearRecipient x → furthersSpiritualHealing x → recovers x)
    (bothClear : clearRecipient helped ∧ clearRecipient other)
    (differentEnds : furthersSpiritualHealing helped ∧ ¬ furthersSpiritualHealing other)
    : (∀ x, clearRecipient x → (recovers x ↔ furthersSpiritualHealing x)) ∧ recovers helped ∧ ¬ recovers other := ⟨fun x h => ⟨onlyWhen x, whenever x h⟩, whenever helped bothClear.1 differentEnds.1, fun h => differentEnds.2 (onlyWhen other h)⟩

/-- ST Suppl. 30.2. What the first objection establishes (reply 1). -/
theorem establishing_a_spiritual_principal_end_leaves_open_the_existence_of_secondary_bodily_effects
    (E : Type)
    (health : E)
    (principalEffect spiritualEffect secondaryEffect : E → Prop)
    (bodily : ¬ spiritualEffect health)
    (primacy : ∀ e, principalEffect e → spiritualEffect e)
    (secondaryInCase : secondaryEffect health)
    : ¬ principalEffect health ∧ secondaryEffect health := ⟨fun h => bodily (primacy health h), secondaryInCase⟩

/-- ST Suppl. 30.2. The efficacy of a rite through its form (reply 3). -/
theorem an_efficacy_attributed_to_prayer_can_belong_to_the_rite_through_its_constitutive_form
    (E F : Type)
    (rite prayer : E)
    (healing : F)
    (isFormOf : E → E → Prop)
    (efficacyFor : E → F → Prop)
    (formOfRite : isFormOf prayer rite)
    (healingByPrayer : efficacyFor prayer healing)
    (formalEfficacy : ∀ x r e, isFormOf x r → efficacyFor x e → efficacyFor r e)
    : efficacyFor rite healing := formalEfficacy prayer rite healing formOfRite healingByPrayer

/-- ST Suppl. 30.3. What kind of distinction is at stake (objection 1). -/
theorem the_distinction_between_anointed_and_unanointed_yields_a_character_only_if_every_ritual_distinction_is_a_character
    (E : Type)
    (rite : E)
    (distinguishesRecipients imprintsCharacter : E → Prop)
    (difference : distinguishesRecipients rite)
    (conversion : ∀ x, distinguishesRecipients x → imprintsCharacter x)
    : imprintsCharacter rite := conversion rite difference

/-- ST Suppl. 30.3. The use of oil in other rites (objection 2). -/
theorem the_oil_in_orders_and_confirmation_creates_a_character_argument_only_with_an_invariance_assumption
    (E : Type)
    (confirmation anointing : E)
    (usesOil marksCharacter : E → Prop)
    (facts : usesOil confirmation ∧ usesOil anointing ∧ marksCharacter confirmation)
    (commonRule : ∀ x y, usesOil x → usesOil y → marksCharacter x → marksCharacter y)
    : marksCharacter anointing := commonRule confirmation anointing facts.1 facts.2.1 facts.2.2

/-- ST Suppl. 30.3. The intermediate sacramental reality (objection 3). -/
theorem character_would_occupy_the_intermediate_place_if_it_were_the_only_available_reality_and_sign
    (E : Type)
    (character : E)
    (middle : E → Prop)
    (scheme : ∃ x, middle x)
    (uniqueness : ∀ x, middle x → x = character)
    : middle character := by
  obtain ⟨x, hx⟩ := scheme
  exact uniqueness x hx ▸ hx

/-- ST Suppl. 30.3. The test of repetition (contrary argument 1). -/
theorem the_repeatability_of_anointing_excludes_character_under_the_rule_for_character_imprinting_rites
    (E : Type)
    (rite : E)
    (repeatable imprintsCharacter : E → Prop)
    (iteration : repeatable rite)
    (permanence : ∀ x, imprintsCharacter x → ¬ repeatable x)
    : ¬ imprintsCharacter rite := fun h => permanence rite h iteration

/-- ST Suppl. 30.3. The person’s departure (contrary argument 2). -/
theorem a_rite_for_departure_does_not_need_a_new_distinction_of_status_for_action_in_the_present_church
    (E : Type)
    (rite : E)
    (ordersToPresentFunctions confersCharacter : E → Prop)
    (departure : ¬ ordersToPresentFunctions rite)
    (marksStatus : ∀ x, confersCharacter x → ordersToPresentFunctions x)
    : ¬ confersCharacter rite := a_purely_remedial_rite_does_not_imprint_a_character E rite ordersToPresentFunctions confersCharacter departure marksStatus

/-- ST Suppl. 30.3. Ritual history and ecclesial status (reply 1). -/
theorem a_difference_of_ritual_history_need_not_be_a_difference_in_ecclesial_competence
    (E : Type)
    (first second : E)
    (anointed designatedForOffice : E → Prop)
    (history : anointed first ∧ ¬ anointed second)
    (sameOffice : designatedForOffice first ↔ designatedForOffice second)
    : ¬ (∀ x y, (designatedForOffice x ↔ designatedForOffice y) → (anointed x ↔ anointed y)) := fun h => history.2 ((h first second sameOffice).mp history.1)

/-- ST Suppl. 30.3. Consecration and medication (reply 2). -/
theorem two_anointings_can_differ_in_whether_they_designate_the_recipient_for_a_sacred_action
    (E : Type)
    (consecration medication : E)
    (usesOil deputes : E → Prop)
    (both : usesOil consecration ∧ usesOil medication)
    (purpose : deputes consecration ∧ ¬ deputes medication)
    : ¬ (∀ x y, usesOil x → usesOil y → (deputes x ↔ deputes y)) := fun h => purpose.2 ((h consecration medication both.1 both.2).mp purpose.1)

/-- ST Suppl. 30.3. An interior anointing (reply 3). -/
theorem interior_devotion_provides_a_distinct_candidate_for_reality_and_sign
    (E : Type)
    (devotion character : E)
    (realityAndSign : E → Prop)
    (spiritualAnointing : realityAndSign devotion)
    (distinction : devotion ≠ character)
    : ¬ (∀ x, realityAndSign x → x = character) := fun h => distinction (h devotion spiritualAnointing)

end Aquinas.Supplement
