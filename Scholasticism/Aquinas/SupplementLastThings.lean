import Scholasticism.Aquinas.SupplementRewards

namespace Aquinas.Supplement

/-- ST Suppl. 97.1. Variety of penalties. -/
theorem the_sources_account_of_justice_allows_multiple_kinds_of_affliction
    (E : Type)
    (fire cold : E)
    (penalty : E → Prop)
    (first : penalty fire)
    (second : penalty cold)
    (difference : fire ≠ cold)
    : ∃ x y, penalty x ∧ penalty y ∧ x ≠ y := ⟨fire, cold, first, second, difference⟩

/-- ST Suppl. 97.2. The undying worm. -/
theorem the_worm_image_can_have_a_referent_without_a_living_animal
    (E : Type)
    (remorse : E)
    (afflictsConscience livingAnimal fitsWormImage : E → Prop)
    (conscience : afflictsConscience remorse)
    (inward : ¬ livingAnimal remorse)
    (analogy : ∀ x, afflictsConscience x → fitsWormImage x)
    : fitsWormImage remorse ∧ ¬ livingAnimal remorse := ⟨analogy remorse conscience, inward⟩

/-- ST Suppl. 97.3. What remains of bodily weeping. -/
theorem bodily_weeping_can_be_predicated_in_one_respect_without_loss_of_fluid
    (E : Type)
    (response : E)
    (bodilyDistress shedsTears countsAsWeeping : E → Prop)
    (passion : bodilyDistress response)
    (incorruption : ¬ shedsTears response)
    (reading : ∀ x, bodilyDistress x → countsAsWeeping x)
    : countsAsWeeping response ∧ ¬ shedsTears response := ⟨reading response passion, incorruption⟩

/-- ST Suppl. 97.4. Light, darkness and what is seen. -/
theorem the_affective_effect_of_seeing_depends_on_the_object_seen
    (E : Type)
    (threat : E)
    (seen contraryToWill occasionsDistress : E → Prop)
    (perception : seen threat)
    (harm : contraryToWill threat)
    (consequence : ∀ x, seen x → contraryToWill x → occasionsDistress x)
    : occasionsDistress threat := consequence threat perception harm

/-- ST Suppl. 97.5. Corporeal fire after resurrection. -/
theorem a_literal_bodily_penalty_supplies_the_compilers_later_argument_for_corporeal_fire
    (E : Type)
    (fire : E)
    (directlyAfflictsBodies corporeal : E → Prop)
    (resurrection : directlyAfflictsBodies fire)
    (interaction : ∀ x, directlyAfflictsBodies x → corporeal x)
    : corporeal fire := interaction fire resurrection

/-- ST Suppl. 97.6. Accidents of fire and its species. -/
theorem different_conditions_of_fueling_do_not_by_themselves_distinguish_species
    (E F : Type)
    (ordinary finalFire : E)
    (kind : E → F)
    (requiresFuel : E → Prop)
    (sameNature : kind ordinary = kind finalFire)
    (fuel : requiresFuel ordinary)
    (givenAccount : ¬ requiresFuel finalFire)
    : ¬ (∀ x y, kind x = kind y → requiresFuel x → requiresFuel y) := fun h => givenAccount (h ordinary finalFire sameNature fuel)

/-- ST Suppl. 97.7. The question of location. -/
theorem a_spatial_interpretation_can_be_preferred_without_certain_knowledge
    (E : Type)
    (location : E)
    (preferredInterpretation certain : E → Prop)
    (fitting : preferredInterpretation location)
    (reservation : ¬ certain location)
    : ¬ (∀ x, preferredInterpretation x → certain x) := fun h => reservation (h location fitting)

/-- ST Suppl. 98.1. Natural inclination and deliberate willing. -/
theorem willing_a_particular_good_does_not_ensure_an_ordered_deliberate_will
    (E : Type)
    (choice : E)
    (aimsAtSomeGood orderedToFinalEnd morallyGood : E → Prop)
    (objectGood : aimsAtSomeGood choice)
    (disorder : ¬ orderedToFinalEnd choice)
    (measure : ∀ x, morallyGood x → orderedToFinalEnd x)
    : aimsAtSomeGood choice ∧ ¬ morallyGood choice := ⟨objectGood, fun h => disorder (measure choice h)⟩

/-- ST Suppl. 98.2. Regret for punishment and repentance for fault. -/
theorem regret_over_a_consequence_can_leave_approval_of_the_underlying_fault
    (E : Type)
    (person : E)
    (regretsPenalty repudiatesFault approvesFault : E → Prop)
    (pain : regretsPenalty person)
    (attachment : approvesFault person)
    (opposition : ∀ x, approvesFault x → ¬ repudiatesFault x)
    : regretsPenalty person ∧ ¬ repudiatesFault person := ⟨pain, opposition person attachment⟩

/-- ST Suppl. 98.3. The object of preferring nonbeing. -/
theorem a_preference_for_nonbeing_can_be_conditional_on_escaping_an_evil
    (E : Type)
    (person : E)
    (prefersEscape prefersNonbeingAsEnd canPreferMeans : E → Prop)
    (distress : prefersEscape person)
    (meansRule : ∀ x, prefersEscape x → canPreferMeans x)
    (nature : ¬ prefersNonbeingAsEnd person)
    : canPreferMeans person ∧ ¬ prefersNonbeingAsEnd person := ⟨meansRule person distress, nature⟩

/-- ST Suppl. 98.4. Envy concerning the blessed. -/
theorem envy_explains_why_anothers_good_can_be_apprehended_as_afflicting
    (E : Type)
    (envious : E)
    (seesOthersHappiness regardsItAsRival suffersFromComparison : E → Prop)
    (knowledge : seesOthersHappiness envious)
    (envy : regardsItAsRival envious)
    (comparison : ∀ x, seesOthersHappiness x → regardsItAsRival x → suffersFromComparison x)
    : suffersFromComparison envious := comparison envious knowledge envy

/-- ST Suppl. 98.5. Two ways of apprehending God. -/
theorem aversion_to_an_effect_does_not_entail_aversion_to_goodness_as_such
    (E : Type)
    (person : E)
    (hatesPunitiveEffect hatesGoodnessAsSuch : E → Prop)
    (punishment : hatesPunitiveEffect person)
    (naturalGood : ¬ hatesGoodnessAsSuch person)
    : ¬ (∀ x, hatesPunitiveEffect x → hatesGoodnessAsSuch x) := fun h => naturalGood (h person punishment)

/-- ST Suppl. 98.6. Willing after final retribution. -/
theorem merit_or_demerit_requires_a_further_award_still_to_be_received
    (E : Type)
    (finalState : E)
    (furtherAward meritsAnew incursNewDemerit : E → Prop)
    (complete : ¬ furtherAward finalState)
    (meritRule : ∀ x, meritsAnew x → furtherAward x)
    (demeritRule : ∀ x, incursNewDemerit x → furtherAward x)
    : ¬ meritsAnew finalState ∧ ¬ incursNewDemerit finalState := ⟨fun h => complete (meritRule finalState h), fun h => complete (demeritRule finalState h)⟩

/-- ST Suppl. 98.7. What remains of speculative knowledge. -/
theorem knowledge_of_a_truth_can_occasion_distress_through_a_remembered_loss
    (E : Type)
    (judgmentOfLoss : E)
    (recognized remembersLostPerfection causesSorrow : E → Prop)
    (truth : recognized judgmentOfLoss)
    (lack : remembersLostPerfection judgmentOfLoss)
    (comparison : ∀ x, recognized x → remembersLostPerfection x → causesSorrow x)
    : causesSorrow judgmentOfLoss := comparison judgmentOfLoss truth lack

/-- ST Suppl. 98.8. Thinking of God by an effect. -/
theorem thinking_about_divine_punishment_does_not_require_seeing_divine_essence
    (E : Type)
    (subject : E)
    (attendsToPunishment thinksOfGod seesEssence : E → Prop)
    (effect : attendsToPunishment subject)
    (reference : ∀ x, attendsToPunishment x → thinksOfGod x)
    (deprivation : ¬ seesEssence subject)
    : thinksOfGod subject ∧ ¬ seesEssence subject := ⟨reference subject effect, deprivation⟩

/-- ST Suppl. 98.9. Awareness of the glory of others. -/
theorem awareness_that_others_are_blessed_need_not_be_a_vision_of_their_beatitude
    (E : Type)
    (observer : E)
    (knowsBlessedness seesBeatificObject : E → Prop)
    (awareness : knowsBlessedness observer)
    (deprived : ¬ seesBeatificObject observer)
    : ¬ (∀ x, knowsBlessedness x → seesBeatificObject x) := fun h => deprived (h observer awareness)

/-- ST Suppl. 99.1. Duration and intensity in the argument for eternal punishment. -/
theorem duration_of_penalty_and_intensity_of_penalty_follow_distinct_measures
    (E : Type)
    (fault : E)
    (persistsAfterDeath remitted penaltyEnded : E → Prop)
    (persistence : persistsAfterDeath fault)
    (graceRequired : ∀ x, persistsAfterDeath x → ¬ remitted x)
    (justice : ∀ x, penaltyEnded x → remitted x)
    : ¬ penaltyEnded fault := fun h => graceRequired fault persistence (justice fault h)

/-- ST Suppl. 99.2. The critique of a universal cycle. -/
theorem a_recurrent_cycle_of_final_states_conflicts_with_stable_beatitude
    (E : Type)
    (blessed : E)
    (finallyBlessed losesBeatitude : E → Prop)
    (finality : finallyBlessed blessed)
    (permanence : ∀ x, finallyBlessed x → ¬ losesBeatitude x)
    : ¬ (∀ x, finallyBlessed x → losesBeatitude x) := fun cycle => permanence blessed finality (cycle blessed finality)

/-- ST Suppl. 99.3. A proposed difference between demons and human beings. -/
theorem the_analogy_with_the_angelic_fall_depends_on_a_shared_fixity_of_choice
    (E : Type)
    (person : E)
    (diesWithoutCharity fixedInAversion finallyReleased : E → Prop)
    (state : diesWithoutCharity person)
    (analogy : ∀ x, diesWithoutCharity x → fixedInAversion x)
    (incompatibility : ∀ x, fixedInAversion x → ¬ finallyReleased x)
    : ¬ finallyReleased person := incompatibility person (analogy person state)

/-- ST Suppl. 99.4. The proposal of immunity by faith alone. -/
theorem profession_of_faith_does_not_supply_a_missing_condition_of_charity
    (E : Type)
    (person : E)
    (professesFaith charity immunityFromFinalLoss : E → Prop)
    (belief : professesFaith person)
    (unremittedFault : ¬ charity person)
    (condition : ∀ x, immunityFromFinalLoss x → charity x)
    : professesFaith person ∧ ¬ immunityFromFinalLoss person := ⟨belief, fun h => unremittedFault (condition person h)⟩

/-- ST Suppl. 99.5. Works of mercy and the state of the agent. -/
theorem external_works_of_mercy_need_not_suffice_without_charity
    (E : Type)
    (donor : E)
    (givesAlms hasCharity attainsLife : E → Prop)
    (acts : givesAlms donor)
    (deficient : ¬ hasCharity donor)
    (theologicalCondition : ∀ x, attainsLife x → hasCharity x)
    : ¬ (∀ x, givesAlms x → attainsLife x) := fun h => deficient (theologicalCondition donor (h donor acts))

end Aquinas.Supplement
