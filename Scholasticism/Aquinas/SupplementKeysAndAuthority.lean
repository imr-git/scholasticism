import Scholasticism.Aquinas.SupplementPenanceHabitAndSubject

namespace Aquinas.Supplement

/-- ST Suppl. 17.1. John’s vision of the open door (objection 1). -/
theorem an_open_door_would_make_keys_superfluous_if_opening_were_unqualified_for_every_entrant
    (E F : Type)
    (heaven : E)
    (entrant : F)
    (openInItself : E → Prop)
    (requiresKeyFor : E → F → Prop)
    (revelation : openInItself heaven)
    (proposedRule : ∀ d x, openInItself d → ¬ requiresKeyFor d x)
    : ¬ requiresKeyFor heaven entrant := proposedRule heaven entrant revelation

/-- ST Suppl. 17.1. The one who opens and none shuts (objection 2). -/
theorem exclusivity_would_rule_out_a_minister_only_if_every_opening_were_principal
    (E : Type)
    (christ minister : E)
    (opens principalOpener : E → Prop)
    (exclusive : ∀ x, principalOpener x → x = christ)
    (distinctSubjects : minister ≠ christ)
    (allPrincipal : ∀ x, opens x → principalOpener x)
    : ¬ opens minister := fun h => distinctSubjects (exclusive minister (allPrincipal minister h))

/-- ST Suppl. 17.1. The two gates (objection 3). -/
theorem absence_of_the_key_of_hell_entails_absence_of_the_key_of_heaven_only_under_the_proposed_implication
    (E : Type)
    (church : E)
    (hasKeyOfHell hasKeyOfHeaven : E → Prop)
    (negativeTitle : ¬ hasKeyOfHell church)
    (proposedConversion : ∀ x, hasKeyOfHeaven x → hasKeyOfHell x)
    : ¬ hasKeyOfHeaven church := fun h => negativeTitle (proposedConversion church h)

/-- ST Suppl. 17.1. The promise to Peter (contrary argument 1). -/
theorem peters_promised_keys_supply_a_scriptural_instance_of_a_human_recipient
    (E : Type)
    (peter : E)
    (human promisedKeys : E → Prop)
    (apostle : human peter)
    (matthew : promisedKeys peter)
    : ∃ x, human x ∧ promisedKeys x := ⟨peter, apostle, matthew⟩

/-- ST Suppl. 17.1. Stewards of the mysteries (contrary argument 2). -/
theorem stewardship_of_the_mysteries_entails_keys_for_those_mysteries_under_the_stewardship_principle
    (E F : Type)
    (minister : E)
    (mysteries : F)
    (dispenses shouldHaveKeyFor : E → F → Prop)
    (paul : dispenses minister mysteries)
    (stewardship : ∀ x y, dispenses x y → shouldHaveKeyFor x y)
    : shouldHaveKeyFor minister mysteries := stewardship minister mysteries paul

/-- ST Suppl. 17.1. The opened way and the particular entrant (reply 1). -/
theorem removing_the_common_barrier_is_consistent_with_an_obstacle_in_an_individual
    (E : Type)
    (entrant : E)
    (commonBarrier : Prop)
    (personalBarrier : E → Prop)
    (passion : ¬ commonBarrier)
    (remaining : personalBarrier entrant)
    : ¬ (¬ commonBarrier → ∀ x, ¬ personalBarrier x) := fun allOpen => allOpen passion entrant remaining

/-- ST Suppl. 17.1. What entry and closure mean in Revelation (reply 2). -/
theorem the_passion_effects_the_unrepeatable_change_in_the_common_condition
    (E : Type)
    (passion ministerialAct : E)
    (closesLimbus opensParadise : E → Prop)
    (christological : closesLimbus passion ∧ opensParadise passion)
    (limitedAct : ¬ closesLimbus ministerialAct)
    : passion ≠ ministerialAct ∧ opensParadise passion := ⟨fun h => limitedAct (h ▸ christological.1), christological.2⟩

/-- ST Suppl. 17.1. A remaining temporal debt (reply 3). -/
theorem remission_of_eternal_penalty_with_temporal_debt_is_a_counterexample_to_immediate_admission
    (E : Type)
    (penitent : E)
    (releasedFromEternalDebt owesTemporalDebt immediatelyEnters : E → Prop)
    (release : releasedFromEternalDebt penitent)
    (balance : owesTemporalDebt penitent)
    (impediment : ∀ x, owesTemporalDebt x → ¬ immediatelyEnters x)
    : ¬ (∀ x, releasedFromEternalDebt x → immediatelyEnters x) := fun h => impediment penitent balance (h penitent release)

/-- ST Suppl. 17.2. A character and its different relations (objection 1). -/
theorem different_relations_to_god_and_subjects_would_distinguish_powers_only_if_each_power_had_just_one_reference
    (E F : Type)
    (character keys : E)
    (god subjects : F)
    (referredTo : E → F → Prop)
    (characterDirection : referredTo character god)
    (judicialDirection : referredTo keys subjects)
    (differentTerms : god ≠ subjects)
    (uniqueness : ∀ x y z, referredTo x y → referredTo x z → y = z)
    : character ≠ keys := fun h => differentTerms (uniqueness keys god subjects (h ▸ characterDirection) judicialDirection)

/-- ST Suppl. 17.2. A newly ordained priest (objection 2). -/
theorem ordination_can_bring_the_keys_to_someone_who_does_not_yet_have_jurisdiction
    (E : Type)
    (ordinand : E)
    (hasKeys hasJurisdiction : E → Prop)
    (ordination : hasKeys ordinand)
    (noAssignment : ¬ hasJurisdiction ordinand)
    : ¬ (∀ x, hasKeys x → hasJurisdiction x) := fun h => noAssignment (h ordinand ordination)

/-- ST Suppl. 17.2. Admission and worthiness (objection 3). -/
theorem automatic_admission_of_every_worthy_person_would_remove_a_role_for_an_additional_admitting_act
    (E : Type)
    (candidate : E)
    (worthy alreadyAdmitted needsAdmission : E → Prop)
    (worth : worthy candidate)
    (automatic : ∀ x, worthy x → alreadyAdmitted x)
    (noFurtherAct : ∀ x, alreadyAdmitted x → ¬ needsAdmission x)
    : ¬ needsAdmission candidate := noFurtherAct candidate (automatic candidate worth)

/-- ST Suppl. 17.2. Intercession for the unworthy (objection 4). -/
theorem prayer_for_a_sinners_future_admission_would_conflict_with_present_exclusion_only_under_a_time_independent_rule
    (E : Type)
    (sinner : E)
    (intercedesFor nowExcluded : E → Prop)
    (prayer : intercedesFor sinner)
    (proposedImplication : ∀ x, intercedesFor x → ¬ nowExcluded x)
    : ¬ nowExcluded sinner := proposedImplication sinner prayer

/-- ST Suppl. 17.2. Principal agency and the ultimate end (objection 5). -/
theorem reserving_immediate_admission_to_the_principal_agent_is_compatible_with_a_ministers_action_on_other_terms
    (E : Type)
    (minister divineAgent : E)
    (actsImmediatelyOnEnd : E → Prop)
    (distinction : minister ≠ divineAgent)
    (principle : ∀ x, actsImmediatelyOnEnd x → x = divineAgent)
    : ¬ actsImmediatelyOnEnd minister := fun h => distinction (principle minister h)

/-- ST Suppl. 17.2. One power considered under several effects (reply 1). -/
theorem two_operations_with_different_effects_can_share_one_operative_power
    (E F : Type)
    (consecration absolution : E)
    (source : E → F)
    (priestlyPower : F)
    (first : source consecration = priestlyPower)
    (second : source absolution = priestlyPower)
    (distinctActs : consecration ≠ absolution)
    : source consecration = source absolution ∧ consecration ≠ absolution := ⟨first.trans second.symm, distinctActs⟩

/-- ST Suppl. 17.2. Possession and due matter (reply 2). -/
theorem a_priest_without_assigned_subjects_can_hold_the_keys_while_lacking_their_judicial_exercise
    (E F : Type)
    (minister : E)
    (keys : E → Prop)
    (subject exercisesOn : E → F → Prop)
    (ordination : keys minister)
    (noneAssigned : ∀ y, ¬ subject minister y)
    (dueMatter : ∀ x y, exercisesOn x y → subject x y)
    : keys minister ∧ ¬ (∃ y, exercisesOn minister y) := ⟨ordination, fun ⟨y, h⟩ => noneAssigned y (dueMatter minister y h)⟩

/-- ST Suppl. 17.2. Two senses of worthiness (reply 3). -/
theorem a_person_fit_for_a_gift_can_still_lack_the_entitlement_that_brings_immediate_admission
    (E : Type)
    (candidate : E)
    (fit entitled alreadyAdmitted : E → Prop)
    (disposition : fit candidate)
    (unopened : ¬ alreadyAdmitted candidate)
    (rightOfEntry : ∀ x, entitled x → alreadyAdmitted x)
    : fit candidate ∧ ¬ entitled candidate := ⟨disposition, fun h => unopened (rightOfEntry candidate h)⟩

/-- ST Suppl. 17.2. Prayer and the source of the impediment (reply 4). -/
theorem dependence_on_prior_divine_removal_explains_why_prayer_can_accompany_present_nonabsolution
    (E : Type)
    (candidate : E)
    (divineRemoval priestRemoves intercedes : E → Prop)
    (stillPresent : ¬ divineRemoval candidate)
    (priority : ∀ x, priestRemoves x → divineRemoval x)
    (prayer : intercedes candidate)
    : intercedes candidate ∧ ¬ priestRemoves candidate := ⟨prayer, fun h => stillPresent (priority candidate h)⟩

/-- ST Suppl. 17.2. The immediate term of the priest’s act (reply 5). -/
theorem the_sacrament_supplies_an_intermediate_term_between_the_priests_act_and_the_kingdom
    (E F G : Type)
    (priest : E)
    (sacrament : F)
    (kingdom : G)
    (administers : E → F → Prop)
    (leadsTo : F → G → Prop)
    (ministry : administers priest sacrament)
    (sacramentalEnd : leadsTo sacrament kingdom)
    : ∃ s, administers priest s ∧ leadsTo s kingdom := ⟨sacrament, ministry, sacramentalEnd⟩

/-- ST Suppl. 17.3. One lock (objection 1). -/
theorem a_single_lock_entails_a_single_key_only_if_all_relevant_keys_are_immediately_directed_to_it
    (E F : Type)
    (first second : E)
    (lock : F)
    (immediatelyOpens : E → F → Prop)
    (oneDirectOpener : ∀ x y l, immediatelyOpens x l → immediatelyOpens y l → x = y)
    (firstDirect : immediatelyOpens first lock)
    (secondDirect : immediatelyOpens second lock)
    : first = second := oneDirectOpener first second lock firstDirect secondDirect

/-- ST Suppl. 17.3. Knowledge apart from ordination (objection 2). -/
theorem the_learned_layperson_and_unlearned_ordinand_rule_out_identity_of_learning_and_ordination
    (E : Type)
    (scholar ordinand : E)
    (learned ordained : E → Prop)
    (layScholar : learned scholar ∧ ¬ ordained scholar)
    (unlearnedPriest : ordained ordinand ∧ ¬ learned ordinand)
    : ¬ (∀ x, learned x → ordained x) ∧ ¬ (∀ x, ordained x → learned x) := ⟨fun h => layScholar.2 (h scholar layScholar.1), fun h => unlearnedPriest.2 (h ordinand unlearnedPriest.1)⟩

/-- ST Suppl. 17.3. One power over the Eucharistic body (objection 3). -/
theorem a_single_source_entails_a_single_dependent_power_only_if_dependent_powers_are_determined_injectively_by_source
    (E F : Type)
    (discerning absolving : E)
    (source : E → F)
    (oneSource : source discerning = source absolving)
    (proposedUniqueness : ∀ x y, source x = source y → x = y)
    : discerning = absolving := proposedUniqueness discerning absolving oneSource

/-- ST Suppl. 17.3. Would willingness make a third key? (contrary argument 1). -/
theorem requiring_willingness_to_act_would_add_a_key_only_if_every_necessary_condition_were_an_authority
    (E : Type)
    (willingness : E)
    (requiredForAct isKey : E → Prop)
    (volition : requiredForAct willingness)
    (proposedRule : ∀ x, requiredForAct x → isKey x)
    : isKey willingness := proposedRule willingness volition

/-- ST Suppl. 17.3. A proposed image of the Trinity (contrary argument 2). -/
theorem three_persons_would_require_three_distinct_ministerial_keys_only_under_a_one_to_one_representation
    (E F : Type)
    (father son spirit : E)
    (assignedKey : E → F)
    (differentPersons : father ≠ son ∧ son ≠ spirit ∧ father ≠ spirit)
    (distinctImages : ∀ x y, assignedKey x = assignedKey y → x = y)
    : assignedKey father ≠ assignedKey son ∧ assignedKey son ≠ assignedKey spirit ∧ assignedKey father ≠ assignedKey spirit := ⟨fun h => differentPersons.1 (distinctImages father son h), fun h => differentPersons.2.1 (distinctImages son spirit h), fun h => differentPersons.2.2 (distinctImages father spirit h)⟩

/-- ST Suppl. 17.3. Discerning for whom to open (reply 1). -/
theorem the_prior_judgment_of_a_candidates_fitness_need_not_be_the_act_immediately_opening_the_lock
    (E : Type)
    (discerning absolving : E)
    (immediateOpening prerequisite : E → Prop)
    (effect : immediateOpening absolving)
    (discernment : prerequisite discerning ∧ ¬ immediateOpening discerning)
    : discerning ≠ absolving ∧ prerequisite discerning := ⟨fun h => discernment.2 (h ▸ effect), discernment.1⟩

/-- ST Suppl. 17.3. The knowledge of a judge and the authority to judge (reply 2). -/
theorem an_ignorant_judge_and_a_knowledgeable_nonjudge_separate_judicial_authority_from_technical_learning
    (E : Type)
    (judge scholar : E)
    (hasAuthority hasLearning : E → Prop)
    (judgeCase : hasAuthority judge ∧ ¬ hasLearning judge)
    (scholarCase : hasLearning scholar ∧ ¬ hasAuthority scholar)
    : ¬ (∀ x, hasAuthority x → hasLearning x) ∧ ¬ (∀ x, hasLearning x → hasAuthority x) := the_learned_layperson_and_unlearned_ordinand_rule_out_identity_of_learning_and_ordination E judge scholar hasAuthority hasLearning judgeCase scholarCase

/-- ST Suppl. 17.3. The acts by which a power is numbered (reply 3). -/
theorem one_authority_can_support_two_ordered_acts_alongside_a_separate_act_of_consecration
    (E F : Type)
    (discern release consecrate : E)
    (authority : E → F)
    (office : F)
    (priorTo : E → E → Prop)
    (first : authority discern = office)
    (second : authority release = office)
    (sequence : priorTo discern release)
    (anotherAct : consecrate ≠ discern ∧ consecrate ≠ release)
    : authority discern = authority release ∧ priorTo discern release ∧ consecrate ≠ discern ∧ consecrate ≠ release := ⟨first.trans second.symm, sequence, anotherAct⟩

/-- ST Suppl. 17.3. The will requires no grant of office (reply 4). -/
theorem freedom_to_will_without_an_office_excludes_identification_of_willing_with_possession_of_a_key
    (E : Type)
    (layperson : E)
    (canWill holdsKey : E → Prop)
    (freedom : canWill layperson)
    (noOffice : ¬ holdsKey layperson)
    : ¬ (∀ x, canWill x → holdsKey x) := fun h => noOffice (h layperson freedom)

/-- ST Suppl. 17.3. One remission by the Trinity (reply 5). -/
theorem a_common_act_of_remission_defeats_an_injective_assignment_of_remitting_acts_to_divine_persons
    (E F : Type)
    (father son : E)
    (actOfRemission : E → F)
    (distinctPersons : father ≠ son)
    (commonAct : actOfRemission father = actOfRemission son)
    : ¬ (∀ x y, actOfRemission x = actOfRemission y → x = y) := fun h => distinctPersons (h father son commonAct)

end Aquinas.Supplement
