import Scholasticism.Aquinas.AngelicGovernance

namespace Aquinas.Prima

/-- ST I.110.1. Bodily nature and spiritual direction. -/
theorem particular_bodily_powers_fall_under_a_more_universal_order
    (E : Type)
    (bodilyPower spiritualPower : E)
    (moreUniversal directs : E → E → Prop)
    (tiedToMatter : E → Prop)
    (singular : tiedToMatter bodilyPower)
    (breadth : ∀ x, tiedToMatter x → moreUniversal spiritualPower x)
    (rule : ∀ x y, moreUniversal x y → directs x y)
    : directs spiritualPower bodilyPower := rule spiritualPower bodilyPower (breadth bodilyPower singular)

/-- ST I.110.2. Generation and immediate impression of a form. -/
theorem an_angel_cannot_immediately_impress_a_substantial_bodily_form
    (E : Type)
    (angel god : E)
    (bodilyAgent directlyForms : E → Prop)
    (modes : ∀ x, directlyForms x → x = god ∨ bodilyAgent x)
    (created : angel ≠ god)
    (immaterial : ¬ bodilyAgent angel)
    : ¬ directlyForms angel := fun h => (modes angel h).elim created immaterial

/-- ST I.110.3. Immediate local motion. -/
theorem local_motion_changes_an_extrinsic_term_without_a_new_substantial_form
    (E : Type)
    (relocation : E)
    (changesPlace requiresIntrinsicForm admissibleToSpirit : E → Prop)
    (place : changesPlace relocation)
    (exterior : ∀ m, changesPlace m → ¬ requiresIntrinsicForm m)
    (scope : ∀ m, changesPlace m → ¬ requiresIntrinsicForm m → admissibleToSpirit m)
    : admissibleToSpirit relocation := scope relocation place (exterior relocation place)

/-- ST I.110.4. Miracle in its proper sense. -/
theorem what_a_creature_does_by_its_own_power_is_within_created_nature
    (E F : Type)
    (angel : E)
    (wonder : F)
    (performsByOwnPower : E → F → Prop)
    (creature : E → Prop)
    (withinCreatedOrder strictMiracle : F → Prop)
    (created : creature angel)
    (act : performsByOwnPower angel wonder)
    (naturalScope : ∀ x e, creature x → performsByOwnPower x e → withinCreatedOrder e)
    (proper : ∀ e, strictMiracle e → ¬ withinCreatedOrder e)
    : ¬ strictMiracle wonder := fun h => proper wonder h (naturalScope angel wonder created act)

/-- ST I.111.1. Angelic illumination of human beings. -/
theorem human_illumination_requires_a_mode_proportioned_to_human_reception
    (E F : Type)
    (human : E)
    (mystery : F)
    (strengthened : E → Prop)
    (offeredInSensibleLikeness receives : E → F → Prop)
    (strength : strengthened human)
    (presentation : offeredInSensibleLikeness human mystery)
    (humanMode : ∀ x f, strengthened x → offeredInSensibleLikeness x f → receives x f)
    : receives human mystery := humanMode human mystery strength presentation

/-- ST I.111.2. Influence through passion and free consent. -/
theorem a_stirred_passion_can_be_resisted_by_the_human_will
    (E : Type)
    (impulse : E)
    (stirred resists obeys : E → Prop)
    (passion : stirred impulse)
    (resistance : resists impulse)
    (choice : ∀ p, resists p → ¬ obeys p)
    : stirred impulse ∧ ¬ obeys impulse := ⟨passion, choice impulse resistance⟩

/-- ST I.111.3. Imagination and the bodily medium. -/
theorem the_angelic_account_of_imagination_works_through_bodily_movement
    (E F : Type)
    (angel : E)
    (image : F)
    (canMoveMedium canActivateImage : E → F → Prop)
    (dependsOnBodilyMotion : F → Prop)
    (organ : dependsOnBodilyMotion image)
    (power : canMoveMedium angel image)
    (mechanism : ∀ x f, dependsOnBodilyMotion f → canMoveMedium x f → canActivateImage x f)
    : canActivateImage angel image := mechanism angel image organ power

/-- ST I.111.4. Two routes to a change in sense. -/
theorem sense_can_be_affected_by_an_object_or_by_the_organs_condition
    (E : Type)
    (external internal : E)
    (presentsObject changesOrgan altersSense : E → Prop)
    (object : presentsObject external)
    (organ : changesOrgan internal)
    (outward : ∀ x, presentsObject x → altersSense x)
    (inward : ∀ x, changesOrgan x → altersSense x)
    : altersSense external ∧ altersSense internal := ⟨outward external object, inward internal organ⟩

/-- ST I.112.1. Mission and ministry. -/
theorem the_minister_acts_under_another_and_for_anothers_end
    (E F : Type)
    (angel god : E)
    (charge : F)
    (authorizedBy orderedTo : F → E → Prop)
    (performs : E → F → Prop)
    (ministry : F → Prop)
    (action : performs angel charge)
    (command : authorizedBy charge god)
    (purpose : orderedTo charge god)
    (service : ∀ x c, performs x c → authorizedBy c god → orderedTo c god → ministry c)
    : ministry charge := service angel charge action command purpose

/-- ST I.112.2. Gabriel and the order of external missions. -/
theorem the_highest_ministry_need_not_require_an_angel_of_the_highest_order
    (E F : Type)
    (gabriel : E)
    (annunciation : F)
    (performs : E → F → Prop)
    (archangel highestOrder : E → Prop)
    (mission : performs gabriel annunciation)
    (named : archangel gabriel)
    (distinction : ∀ x, archangel x → ¬ highestOrder x)
    : ∃ x, performs x annunciation ∧ ¬ highestOrder x := ⟨gabriel, mission, distinction gabriel named⟩

/-- ST I.112.3. Assistance in a broad and a restricted sense. -/
theorem the_messengers_continuing_vision_is_compatible_with_external_service
    (E : Type)
    (messenger : E)
    (sent seesGod directlyReceivesSecrets : E → Prop)
    (ofFirstHierarchy : E → Prop)
    (mission : sent messenger)
    (vision : ∀ x, sent x → seesGod x)
    (lower : ¬ ofFirstHierarchy messenger)
    (special : ∀ x, directlyReceivesSecrets x → ofFirstHierarchy x)
    : seesGod messenger ∧ ¬ directlyReceivesSecrets messenger := ⟨vision messenger mission, fun h => lower (special messenger h)⟩

/-- ST I.112.4. Which orders are sent outward. -/
theorem directing_execution_and_being_sent_to_execute_differ
    (E : Type)
    (dominion messenger : E)
    (givesOrders executes sentOut : E → Prop)
    (directs : givesOrders dominion)
    (commandAlone : ¬ executes dominion)
    (minister : executes messenger)
    (mission : ∀ x, sentOut x ↔ executes x)
    : givesOrders dominion ∧ ¬ sentOut dominion ∧ sentOut messenger := ⟨directs, fun h => commandAlone ((mission dominion).mp h), (mission messenger).mpr minister⟩

/-- ST I.113.1. The rationale for angelic guardianship. -/
theorem variable_practical_judgment_can_call_for_stable_guidance
    (E : Type)
    (pilgrim : E)
    (liableToErr needsDirection receivesGuard : E → Prop)
    (variability : liableToErr pilgrim)
    (governance : ∀ x, liableToErr x → needsDirection x)
    (appointment : ∀ x, needsDirection x → receivesGuard x)
    : receivesGuard pilgrim := appointment pilgrim (governance pilgrim variability)

/-- ST I.113.2. A personal guardian for each individual. -/
theorem distinct_personal_charges_require_distinct_guardians_on_the_proposed_assignment
    (E F : Type)
    (first second : E)
    (guardianOf : E → F)
    (personalCharge : F → E)
    (distinct : first ≠ second)
    (individual : ∀ x, personalCharge (guardianOf x) = x)
    : guardianOf first ≠ guardianOf second := fun h => distinct ((individual first).symm.trans ((congrArg personalCharge h).trans (individual second)))

/-- ST I.113.3. Particular and universal guardianship. -/
theorem guardianship_of_one_person_and_of_a_people_have_different_scope
    (E F : Type)
    (guardian prince : E)
    (individual community : F)
    (charge : E → F)
    (particular : charge guardian = individual)
    (common : charge prince = community)
    (scope : individual ≠ community)
    : guardian ≠ prince := fun h => scope (particular.symm.trans ((congrArg charge h).trans common))

/-- ST I.113.4. Guardianship for the wayfarer. -/
theorem the_guardians_office_is_ordered_to_the_wayfarers_journey
    (E : Type)
    (pilgrim arrived : E)
    (inDanger onWay hasWayfaringGuard : E → Prop)
    (journey : onWay pilgrim)
    (hazards : ∀ x, onWay x → inDanger x)
    (protection : ∀ x, onWay x → inDanger x → hasWayfaringGuard x)
    (destination : ¬ onWay arrived)
    (office : ∀ x, hasWayfaringGuard x → onWay x)
    : hasWayfaringGuard pilgrim ∧ ¬ hasWayfaringGuard arrived := ⟨protection pilgrim journey (hazards pilgrim journey), fun h => destination (office arrived h)⟩

/-- ST I.113.5. Birth and the appointment of a guardian. -/
theorem a_benefit_attached_to_rational_nature_begins_with_birth
    (E : Type)
    (newborn : E)
    (rational baptized guarded : E → Prop)
    (nature : rational newborn)
    (beforeBaptism : ¬ baptized newborn)
    (naturalBeneficiary : ∀ x, rational x → guarded x)
    : guarded newborn ∧ ¬ baptized newborn := ⟨naturalBeneficiary newborn nature, beforeBaptism⟩

/-- ST I.113.6. Particular permission and total abandonment. -/
theorem permitting_one_tribulation_is_compatible_with_continuing_guardianship
    (E F : Type)
    (person : E)
    (trial : F)
    (remainsUnderProvidence guarded : E → Prop)
    (permits blocks : E → F → Prop)
    (care : remainsUnderProvidence person)
    (execution : ∀ x, remainsUnderProvidence x → guarded x)
    (allowed : permits person trial)
    (distinction : ∀ x e, permits x e → ¬ blocks x e)
    : guarded person ∧ ¬ blocks person trial := ⟨execution person care, distinction person trial allowed⟩

/-- ST I.113.7. Guardians and sorrow. -/
theorem sorrow_would_require_an_event_contrary_to_the_guardians_settled_will
    (E : Type)
    (permitted : E)
    (contraryToFinalWill mourns underJustice : E → Prop)
    (permission : underJustice permitted)
    (alignment : ∀ e, underJustice e → ¬ contraryToFinalWill e)
    (grief : ∀ e, mourns e → contraryToFinalWill e)
    : ¬ mourns permitted := fun h => alignment permitted permission (grief permitted h)

/-- ST I.113.8. The conflict narrated in Daniel. -/
theorem opposed_petitions_can_share_the_same_ultimate_object_of_will
    (E F : Type)
    (first second : E)
    (ends petition : E → F)
    (divineJudgment : F)
    (oneWill : ends first = divineJudgment ∧ ends second = divineJudgment)
    (opposingMerits : petition first ≠ petition second)
    : ends first = ends second ∧ petition first ≠ petition second := ⟨oneWill.1.trans oneWill.2.symm, opposingMerits⟩

/-- ST I.114.1. The assault and its ordering. -/
theorem malice_in_the_assailant_differs_from_the_order_of_permission
    (E F : Type)
    (devil god : E)
    (trial : F)
    (intendsHarm ordersToGood : E → F → Prop)
    (malicious provident : E → F → Prop)
    (evilIntent : intendsHarm devil trial)
    (ordering : ordersToGood god trial)
    (moral : ∀ x e, intendsHarm x e → malicious x e)
    (providence : ∀ x e, ordersToGood x e → provident x e)
    : malicious devil trial ∧ provident god trial := ⟨moral devil trial evilIntent, providence god trial ordering⟩

/-- ST I.114.2. Different ends of testing. -/
theorem a_test_can_disclose_fidelity_to_others_without_new_divine_knowledge
    (E F : Type)
    (god witness : E)
    (fidelity : F)
    (alreadyKnows learns : E → F → Prop)
    (revealsTo : E → E → F → Prop)
    (foreknowledge : alreadyKnows god fidelity)
    (manifestation : revealsTo god witness fidelity)
    (disclosure : ∀ x y f, revealsTo x y f → learns y f)
    (novelty : ∀ x f, alreadyKnows x f → ¬ learns x f)
    : learns witness fidelity ∧ ¬ learns god fidelity := ⟨disclosure god witness fidelity manifestation, novelty god fidelity foreknowledge⟩

/-- ST I.114.3. Direct and indirect causality of sin. -/
theorem a_failure_of_free_restraint_can_occur_without_a_fresh_demonic_suggestion
    (E : Type)
    (episode : E)
    (urgedByDevil disorderedAppetite unrestrained sinful : E → Prop)
    (ordinary : disorderedAppetite episode)
    (freedom : unrestrained episode)
    (outcome : ∀ e, disorderedAppetite e → unrestrained e → sinful e)
    (noPrompt : ¬ urgedByDevil episode)
    : ∃ e, sinful e ∧ ¬ urgedByDevil e := ⟨episode, outcome episode ordinary freedom, noPrompt⟩

/-- ST I.114.4. Apparent miracles and genuine created effects. -/
theorem a_real_effect_of_a_demon_can_fall_short_of_miracle
    (E F : Type)
    (demon : E)
    (effect : F)
    (enacts : E → F → Prop)
    (withinCreatedOrder genuine miracle : F → Prop)
    (exampleAct : enacts demon effect)
    (natural : ∀ e, enacts demon e → withinCreatedOrder e)
    (realEffect : genuine effect)
    (proper : ∀ e, miracle e → ¬ withinCreatedOrder e)
    : genuine effect ∧ ¬ miracle effect := ⟨realEffect, fun h => proper effect h (natural effect exampleAct)⟩

/-- ST I.114.5. The interval after a defeated temptation. -/
theorem a_temporary_withdrawal_does_not_rule_out_a_later_return
    (E : Type)
    (pause returnTime : E)
    (tempts : E → Prop)
    (respite : ¬ tempts pause)
    (returnLater : tempts returnTime)
    : pause ≠ returnTime ∧ ¬ (∀ t, ¬ tempts t) := ⟨fun h => respite (h.symm ▸ returnLater), fun never => never returnTime returnLater⟩

end Aquinas.Prima
