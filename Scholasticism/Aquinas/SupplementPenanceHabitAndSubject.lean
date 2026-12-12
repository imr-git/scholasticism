import Scholasticism.Aquinas.SupplementReparationAndCost

namespace Aquinas.Supplement

/-- ST Suppl. 16.1. The absent matter of an act (objection 1). -/
theorem the_absence_of_committed_evil_excludes_lament_for_ones_own_commission
    (E F : Type)
    (innocent : E)
    (committed lamentsOwnCommission : E → F → Prop)
    (innocence : ∀ deed, ¬ committed innocent deed)
    (objectOfLament : ∀ x y, lamentsOwnCommission x y → committed x y)
    : ¬ (∃ deed, lamentsOwnCommission innocent deed) := fun ⟨deed, h⟩ => innocence deed (objectOfLament innocent deed h)

/-- ST Suppl. 16.1. What the name penance implies (objection 2). -/
theorem no_present_liability_excludes_penance_only_if_the_name_implies_present_punishment
    (E : Type)
    (innocent : E)
    (presentlyLiable hasPenance : E → Prop)
    (innocence : ¬ presentlyLiable innocent)
    (readingOfName : ∀ x, hasPenance x → presentlyLiable x)
    : ¬ hasPenance innocent := fun h => innocence (readingOfName innocent h)

/-- ST Suppl. 16.1. Justice without offenders (objection 3). -/
theorem universal_innocence_excludes_the_present_execution_of_vindicatory_justice
    (E : Type)
    (guilty subjectOfVindication : E → Prop)
    (universalInnocence : ∀ x, ¬ guilty x)
    (matter : ∀ x, subjectOfVindication x → guilty x)
    : ¬ (∃ x, subjectOfVindication x) := fun ⟨x, h⟩ => universalInnocence x (matter x h)

/-- ST Suppl. 16.1. The common infusion of the virtues (contrary argument 1). -/
theorem the_infusion_of_all_virtues_extends_to_penance_in_the_baptized_innocent
    (E F : Type)
    (child : E)
    (penance : F)
    (baptized : E → Prop)
    (virtue : F → Prop)
    (receivesHabit : E → F → Prop)
    (baptism : baptized child)
    (status : virtue penance)
    (commonInfusion : ∀ x v, baptized x → virtue v → receivesHabit x v)
    : receivesHabit child penance := commonInfusion child penance baptism status

/-- ST Suppl. 16.1. Capacity for healing (contrary argument 2). -/
theorem the_capacity_for_healing_does_not_presuppose_prior_illness_in_the_person_healable
    (E : Type)
    (person : E)
    (previouslyIll healable bearsHabit : E → Prop)
    (healthyHistory : ¬ previouslyIll person)
    (analogy : healable person)
    (habitualCapacity : ∀ x, healable x → bearsHabit x)
    : ¬ previouslyIll person ∧ bearsHabit person := ⟨healthyHistory, habitualCapacity person analogy⟩

/-- ST Suppl. 16.1. The first exercise of an infused habit (reply 1). -/
theorem a_habit_that_mortal_sin_destroys_can_be_exercised_for_a_later_fault_only_while_it_remains
    (E : Type)
    (laterFault : E)
    (mortal venial retainsInitialHabit exerciseInitialHabit : E → Prop)
    (division : mortal laterFault ∨ venial laterFault)
    (mortalLoss : ∀ x, mortal x → ¬ retainsInitialHabit x)
    (exercise : ∀ x, exerciseInitialHabit x → retainsInitialHabit x)
    : exerciseInitialHabit laterFault → venial laterFault := fun h => division.elim (fun hm => False.elim (mortalLoss laterFault hm (exercise laterFault h))) id

/-- ST Suppl. 16.1. Possible liability (reply 2). -/
theorem present_exemption_and_possible_future_liability_are_distinguished_by_the_time_of_the_offense
    (now laterTime : Nat)
    (incursLiability : Nat → Prop)
    (presentFreedom : ¬ incursLiability now)
    (futureCase : incursLiability laterTime)
    : now ≠ laterTime := fun h => presentFreedom (h ▸ futureCase)

/-- ST Suppl. 16.1. A judicial habit without present exercise (reply 3). -/
theorem a_community_without_actual_faults_can_retain_the_habit_appropriate_to_possible_faults
    (E : Type)
    (community : E)
    (possibleFault actualFault punitiveHabit exercisesJustice : E → Prop)
    (possible : possibleFault community)
    (innocent : ¬ actualFault community)
    (capacity : ∀ x, possibleFault x → punitiveHabit x)
    (execution : ∀ x, exercisesJustice x → actualFault x)
    : punitiveHabit community ∧ ¬ exercisesJustice community := an_innocent_subject_can_have_penitential_habit_without_an_act_of_penance E community possibleFault punitiveHabit actualFault exercisesJustice possible capacity innocent execution

/-- ST Suppl. 16.2. Remembering pain when well (objection 1). -/
theorem painless_recollection_rules_out_penance_under_the_present_definition_by_sorrow
    (E : Type)
    (blessed : E)
    (inPain presentlyPenitent : E → Prop)
    (gregory : ¬ inPain blessed)
    (presentSense : ∀ x, presentlyPenitent x → inPain x)
    : ¬ presentlyPenitent blessed := fun h => gregory (presentSense blessed h)

/-- ST Suppl. 16.2. Conformity and the history of a habit (objection 2). -/
theorem conformity_to_christ_would_exclude_penance_only_if_it_were_uniform_across_different_histories
    (E : Type)
    (christ blessed : E)
    (hasPenitentialHabit : E → Prop)
    (conformsTo : E → E → Prop)
    (likeness : conformsTo blessed christ)
    (christology : ¬ hasPenitentialHabit christ)
    (transfer : ∀ x y, conformsTo x y → hasPenitentialHabit x → hasPenitentialHabit y)
    : ¬ hasPenitentialHabit blessed := fun h => christology (transfer blessed christ likeness h)

/-- ST Suppl. 16.2. The alleged uselessness of the habit (objection 3). -/
theorem permanent_absence_of_every_exercise_would_make_the_habit_useless_under_the_objectors_principle
    (E : Type)
    (habit : E)
    (hasAnyAct servesAnEnd : E → Prop)
    (noExercise : ¬ hasAnyAct habit)
    (teleology : ∀ x, servesAnEnd x → hasAnyAct x)
    : ¬ servesAnEnd habit := fun h => noExercise (teleology habit h)

/-- ST Suppl. 16.2. Penance as a part of justice (contrary argument 1). -/
theorem penance_as_a_part_of_justice_persists_on_the_rule_for_its_parts
    (E : Type)
    (penance justice : E)
    (partOf : E → E → Prop)
    (remains : E → Prop)
    (affiliation : partOf penance justice)
    (immortalJustice : remains justice)
    (participation : ∀ x y, partOf x y → remains y → remains x)
    : remains penance := participation penance justice affiliation immortalJustice

/-- ST Suppl. 16.2. Abraham and the good he could have done (contrary argument 2). -/
theorem the_regret_attributed_to_abraham_transfers_to_faults_only_on_the_a_fortiori_reading
    (E : Type)
    (omittedOptional committedEvil : E)
    (regret : E → Prop)
    (greaterReason : E → E → Prop)
    (fathers : regret omittedOptional)
    (moralOrder : greaterReason committedEvil omittedOptional)
    (comparison : ∀ x y, greaterReason x y → regret y → regret x)
    : regret committedEvil := comparison committedEvil omittedOptional moralOrder fathers

/-- ST Suppl. 16.2. Christ’s impeccability (reply 2). -/
theorem impeccability_excludes_possible_penitential_matter_for_christ_in_a_way_not_shared_by_every_blessed_person
    (E : Type)
    (christ other : E)
    (couldHaveSinned : E → Prop)
    (impeccable : ¬ couldHaveSinned christ)
    (humanPast : couldHaveSinned other)
    : ¬ (∀ x, couldHaveSinned x ↔ couldHaveSinned christ) := fun h => impeccable ((h other).mp humanPast)

/-- ST Suppl. 16.2. An act proper to the attained end (reply 3). -/
theorem thanksgiving_gives_a_remaining_habit_an_act_without_restoring_earthly_sorrow
    (E : Type)
    (habit : E)
    (givesThanks earthlySorrow useless : E → Prop)
    (finalAct : givesThanks habit)
    (joy : ¬ earthlySorrow habit)
    (fulfillsEnd : ∀ x, givesThanks x → ¬ useless x)
    : ¬ useless habit ∧ ¬ earthlySorrow habit := ⟨fulfillsEnd habit finalAct, joy⟩

/-- ST Suppl. 16.2. Two orders of willing (reply 5). -/
theorem an_antecedent_wish_for_good_does_not_entail_consequent_dissent_from_divine_providence
    (E : Type)
    (event : E)
    (wouldWishOtherwiseAntecedently acceptsConsequently : E → Prop)
    (antecedent : wouldWishOtherwiseAntecedently event)
    (conformity : acceptsConsequently event)
    : ¬ (∀ x, wouldWishOtherwiseAntecedently x → ¬ acceptsConsequently x) := fun h => h event antecedent conformity

/-- ST Suppl. 16.3. Fear in the demons (objection 1). -/
theorem demonic_fear_yields_penitential_virtue_only_if_the_beginning_guarantees_the_completed_virtue
    (E : Type)
    (demon : E)
    (fears hasVirtue : E → Prop)
    (james : fears demon)
    (sufficiency : ∀ x, fears x → hasVirtue x)
    : hasVirtue demon := sufficiency demon james

/-- ST Suppl. 16.3. The regret of the wicked (objection 2). -/
theorem regret_experienced_as_punishment_does_not_by_itself_specify_a_virtuous_act
    (E : Type)
    (demon : E)
    (bad experiencesRegret : E → Prop)
    (wickedness : bad demon)
    (aristotelianClaim : ∀ x, bad x → experiencesRegret x)
    : experiencesRegret demon := aristotelianClaim demon wickedness

/-- ST Suppl. 16.3. The return of heated water (objection 3). -/
theorem a_natural_direction_of_motion_proves_return_from_fault_only_if_it_governs_free_choice
    (E : Type)
    (angel : E)
    (departedFromGood naturallyDirectedToGood canReturnByChoice : E → Prop)
    (fall : departedFromGood angel)
    (nature : naturallyDirectedToGood angel)
    (analogy : ∀ x, departedFromGood x → naturallyDirectedToGood x → canReturnByChoice x)
    : canReturnByChoice angel := analogy angel fall nature

/-- ST Suppl. 16.3. Angels and separated human souls (objection 4). -/
theorem an_analogy_between_separated_souls_and_angels_yields_identical_penitential_habits_only_if_prior_histories_are_irrelevant
    (E : Type)
    (soul angel : E)
    (alikePresently : E → E → Prop)
    (hasHabit : E → Prop)
    (damascene : alikePresently soul angel)
    (blessedSoul : hasHabit soul)
    (transfer : ∀ x y, alikePresently x y → hasHabit x → hasHabit y)
    : hasHabit angel := transfer soul angel damascene blessedSoul

/-- ST Suppl. 16.3. The impossibility of restoration (contrary argument 1). -/
theorem the_impossibility_of_restoring_a_fallen_angel_to_life_excludes_a_virtue_ordered_to_that_restoration
    (E : Type)
    (fallen : E)
    (canBeRestored canExercise bearsHabit : E → Prop)
    (finality : ¬ canBeRestored fallen)
    (remissivePower : ∀ x, canExercise x → canBeRestored x)
    (capacity : ∀ x, bearsHabit x → canExercise x)
    : ¬ bearsHabit fallen := irremissible_fault_provides_no_object_for_penitential_virtue E fallen canBeRestored canExercise bearsHabit finality remissivePower capacity

/-- ST Suppl. 16.3. The weakness of a body (contrary argument 2). -/
theorem incorporeality_excludes_penance_under_the_contrarys_bodily_condition
    (E : Type)
    (angel : E)
    (bodilyWeakness canRepent : E → Prop)
    (incorporeal : ¬ bodilyWeakness angel)
    (damasceneReading : ∀ x, canRepent x → bodilyWeakness x)
    : ¬ canRepent angel := fun h => incorporeal (damasceneReading angel h)

/-- ST Suppl. 16.3. A movement arising from fear (reply 1). -/
theorem a_movement_of_regret_and_a_penitential_virtue_can_be_separated_in_the_same_fallen_subject
    (E : Type)
    (demon : E)
    (fearful experiencesMovement bearsVirtue : E → Prop)
    (fear : fearful demon)
    (begins : ∀ x, fearful x → experiencesMovement x)
    (fixedWill : ¬ bearsVirtue demon)
    : experiencesMovement demon ∧ ¬ bearsVirtue demon := ⟨begins demon fear, fixedWill⟩

/-- ST Suppl. 16.3. Natural inclination and free choice (reply 3). -/
theorem an_inclination_of_nature_can_coexist_with_a_will_fixed_against_amendment
    (E : Type)
    (fallen : E)
    (naturallyDirectedToGood freelyCanAmend exercisesVirtue : E → Prop)
    (nature : naturallyDirectedToGood fallen)
    (obstinacy : ¬ freelyCanAmend fallen)
    (requiresChoice : ∀ x, exercisesVirtue x → freelyCanAmend x)
    : naturallyDirectedToGood fallen ∧ ¬ exercisesVirtue fallen := ⟨nature, fun h => obstinacy (requiresChoice fallen h)⟩

/-- ST Suppl. 16.3. A difference in the prior state (reply 4). -/
theorem present_similarity_does_not_erase_a_difference_concerning_remissible_past_fault
    (E : Type)
    (soul angel : E)
    (alikeNow : E → E → Prop)
    (hadPossibleRemissibleFault : E → Prop)
    (present : alikeNow soul angel)
    (humanHistory : hadPossibleRemissibleFault soul)
    (angelicHistory : ¬ hadPossibleRemissibleFault angel)
    : ¬ (∀ x y, alikeNow x y → (hadPossibleRemissibleFault x ↔ hadPossibleRemissibleFault y)) := fun h => angelicHistory ((h soul angel present).mp humanHistory)

end Aquinas.Supplement
