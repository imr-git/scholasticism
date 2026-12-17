import Scholasticism.Aquinas.SupplementKindsOfKeys

namespace Aquinas.Supplement

/-- ST Suppl. 19.4. A saint’s likeness to Christ (objection 1). -/
theorem conformity_to_christs_passion_would_confer_use_of_the_keys_only_if_personal_likeness_constituted_the_instrument
    (E : Type)
    (saint : E)
    (resemblesPassion exercisesKeys : E → Prop)
    (patience : resemblesPassion saint)
    (proposedAppointment : ∀ x, resemblesPassion x → exercisesKeys x)
    : exercisesKeys saint := proposedAppointment saint patience

/-- ST Suppl. 19.4. The lesser blessed by the greater (objection 2). -/
theorem an_order_of_charity_would_govern_sacramental_blessing_only_if_the_greater_in_every_blessing_meant_the_better_in_virtue
    (E : Type)
    (saint other : E)
    (charity : E → Nat)
    (mayAbsolve : E → E → Prop)
    (moreCharity : charity other < charity saint)
    (identification : ∀ x y, charity y < charity x → mayAbsolve x y)
    : mayAbsolve saint other := identification saint other moreCharity

/-- ST Suppl. 19.4. Whose power, whose act (contrary argument 1). -/
theorem the_act_requires_the_power_and_the_sacramental_power_requires_the_priestly_office
    (E : Type)
    (saint : E)
    (exercisesKey hasSacramentalKey priest : E → Prop)
    (nonpriest : ¬ priest saint)
    (actRequiresPower : ∀ x, exercisesKey x → hasSacramentalKey x)
    (office : ∀ x, hasSacramentalKey x → priest x)
    : ¬ exercisesKey saint := fun h => nonpriest (office saint (actRequiresPower saint h))

/-- ST Suppl. 19.4. Likeness of form and an instrument’s proportion (reply 1). -/
theorem saintly_conformity_without_appointment_is_insufficient_for_the_sacramental_use
    (E : Type)
    (saint : E)
    (resemblesChrist appointed exercisesKey : E → Prop)
    (personalLikeness : resemblesChrist saint)
    (noOffice : ¬ appointed saint)
    (instrument : ∀ x, exercisesKey x → appointed x)
    : resemblesChrist saint ∧ ¬ exercisesKey saint := personal_grace_alone_does_not_appoint_an_instrumental_minister E saint resemblesChrist appointed exercisesKey personalLikeness noOffice instrument

/-- ST Suppl. 19.4. Two senses of blessing (reply 2). -/
theorem blessing_by_congruous_merit_and_instrumental_absolution_have_distinct_conditions
    (E : Type)
    (saint : E)
    (intercedesFruitfully isOrdained canApplySacramentalBlessing : E → Prop)
    (congruity : intercedesFruitfully saint)
    (lay : ¬ isOrdained saint)
    (sacramental : ∀ x, canApplySacramentalBlessing x → isOrdained x)
    : intercedesFruitfully saint ∧ ¬ canApplySacramentalBlessing saint := personal_grace_alone_does_not_appoint_an_instrumental_minister E saint intercedesFruitfully isOrdained canApplySacramentalBlessing congruity lay sacramental

/-- ST Suppl. 19.5. The Spirit in the commission of John 20 (objection 1). -/
theorem the_promise_of_the_spirit_would_exclude_a_sinful_minister_only_if_personal_grace_were_a_condition_of_efficacy
    (E : Type)
    (sinfulPriest : E)
    (hasPersonalGift exercisesEffectively : E → Prop)
    (privation : ¬ hasPersonalGift sinfulPriest)
    (disputedCondition : ∀ x, exercisesEffectively x → hasPersonalGift x)
    : ¬ exercisesEffectively sinfulPriest := fun h => privation (disputedCondition sinfulPriest h)

/-- ST Suppl. 19.5. Entrusting a treasury to an enemy (objection 2). -/
theorem the_human_treasury_rule_would_exclude_the_kings_enemy_if_it_applied_to_the_heavenly_king_in_the_same_way
    (E : Type)
    (priest : E)
    (foe entrusted : E → Prop)
    (estrangement : foe priest)
    (analogy : ∀ x, foe x → ¬ entrusted x)
    : ¬ entrusted priest := analogy priest estrangement

/-- ST Suppl. 19.5. Augustine’s members of the Dove (objection 3). -/
theorem identifying_the_keys_with_personal_intercession_would_restrict_them_to_the_members_of_the_dove
    (E : Type)
    (priest : E)
    (memberOfDove remitsByIntercession exercisesKeys : E → Prop)
    (excluded : ¬ memberOfDove priest)
    (communion : ∀ x, remitsByIntercession x → memberOfDove x)
    (identification : ∀ x, exercisesKeys x → remitsByIntercession x)
    : ¬ exercisesKeys priest := fun h => excluded (communion priest (identification priest h))

/-- ST Suppl. 19.5. The intercession of a displeasing envoy (objection 4). -/
theorem an_ineffective_private_intercession_would_disable_absolution_only_if_both_relied_on_the_same_private_merit
    (E : Type)
    (priest : E)
    (privatePrayerEffective absolutionEffective : E → Prop)
    (gregory : ¬ privatePrayerEffective priest)
    (sameness : ∀ x, absolutionEffective x → privatePrayerEffective x)
    : ¬ absolutionEffective priest := fun h => gregory (sameness priest h)

/-- ST Suppl. 19.5. The recipient’s assurance (contrary argument 1). -/
theorem making_assurance_depend_on_another_persons_hidden_state_would_exclude_assurance_under_the_known_condition
    (E : Type)
    (recipient : E)
    (knowsMinisterState knowsAbsolved : E → Prop)
    (hidden : ¬ knowsMinisterState recipient)
    (supposedDependence : ∀ x, knowsAbsolved x → knowsMinisterState x)
    : ¬ knowsAbsolved recipient := fun h => hidden (supposedDependence recipient h)

/-- ST Suppl. 19.5. The liberality of the giver (contrary argument 2). -/
theorem the_gift_of_a_principal_agent_can_reach_its_recipient_through_an_unworthy_minister
    (E F : Type)
    (giver minister : E)
    (gift : F)
    (givesThrough : E → E → F → Prop)
    (delivered : F → Prop)
    (unworthy : E → Prop)
    (liberality : givesThrough giver minister gift)
    (divineSecurity : ∀ x y g, givesThrough x y g → delivered g)
    (defect : unworthy minister)
    : unworthy minister ∧ delivered gift := ⟨defect, divineSecurity giver minister gift liberality⟩

/-- ST Suppl. 19.5. Fitness of the minister and effect in the recipient (reply 1). -/
theorem an_effective_ministerial_act_can_be_unfitting_for_the_person_exercising_it
    (E : Type)
    (priest : E)
    (effective hasPersonalGrace fitting : E → Prop)
    (receivedEffect : effective priest)
    (privation : ¬ hasPersonalGrace priest)
    (fittingness : ∀ x, fitting x → hasPersonalGrace x)
    : effective priest ∧ ¬ fitting priest := ⟨receivedEffect, fun h => privation (fittingness priest h)⟩

/-- ST Suppl. 19.5. What the heavenly King can lose (reply 2). -/
theorem absence_of_risk_of_fraud_undercuts_the_analogy_with_an_earthly_treasury
    (E : Type)
    (earthly heavenly : E)
    (canBeDefrauded : E → Prop)
    (humanRisk : canBeDefrauded earthly)
    (divineSecurity : ¬ canBeDefrauded heavenly)
    : earthly ≠ heavenly ∧ ¬ (canBeDefrauded earthly → canBeDefrauded heavenly) := ⟨fun h => divineSecurity (h ▸ humanRisk), fun h => divineSecurity (h humanRisk)⟩

/-- ST Suppl. 19.5. Two readings of the Dove (reply 3). -/
theorem sacramental_ministry_and_congruous_intercession_can_be_distinguished_in_one_minister
    (E : Type)
    (priest : E)
    (administersSacrament intercedesByOwnMerit memberInCharity : E → Prop)
    (augustinianConcession : administersSacrament priest)
    (privation : ¬ memberInCharity priest)
    (properIntercession : ∀ x, intercedesByOwnMerit x → memberInCharity x)
    : administersSacrament priest ∧ ¬ intercedesByOwnMerit priest := ⟨augustinianConcession, fun h => privation (properIntercession priest h)⟩

/-- ST Suppl. 19.5. Private and ministerial intercession (reply 4). -/
theorem a_prayer_offered_in_an_official_capacity_can_be_effective_where_personal_intercession_is_not
    (E F : Type)
    (priest : E)
    (privateCapacity office : F)
    (effectiveUnder : E → F → Prop)
    (privateLimit : ¬ effectiveUnder priest privateCapacity)
    (christMerit : effectiveUnder priest office)
    : privateCapacity ≠ office := fun h => privateLimit (h ▸ christMerit)

/-- ST Suppl. 19.6. A retained power of consecration (objection 1). -/
theorem continued_eucharistic_consecration_would_entail_continued_jurisdiction_only_if_their_exercise_shared_every_condition
    (E : Type)
    (minister : E)
    (canConsecrate canAbsolve : E → Prop)
    (retained : canConsecrate minister)
    (proposedAnalogy : ∀ x, canConsecrate x → canAbsolve x)
    : canAbsolve minister := proposedAnalogy minister retained

/-- ST Suppl. 19.6. Why the person is not reordained (objection 2). -/
theorem retaining_a_power_and_willing_to_act_would_suffice_only_if_no_objective_condition_were_missing
    (E : Type)
    (minister : E)
    (retainsOrder willsExercise canExercise : E → Prop)
    (character : retainsOrder minister)
    (willing : willsExercise minister)
    (unrestrictedRule : ∀ x, retainsOrder x → willsExercise x → canExercise x)
    : canExercise minister := unrestrictedRule minister character willing

/-- ST Suppl. 19.6. Guilt and a disciplinary penalty (objection 3). -/
theorem the_comparison_between_guilt_and_penalty_requires_a_single_mode_of_impediment
    (E : Type)
    (fault censure : E)
    (obstructs : E → Prop)
    (moreContraryToGrace : E → E → Prop)
    (comparison : moreContraryToGrace fault censure)
    (faultDoesNotBlock : ¬ obstructs fault)
    (monotonicity : ∀ x y, moreContraryToGrace x y → obstructs y → obstructs x)
    : ¬ obstructs censure := fun h => faultDoesNotBlock (monotonicity fault censure comparison h)

/-- ST Suppl. 19.6. The charity uniting the Church (contrary argument 1). -/
theorem separation_from_the_church_would_preclude_exercise_under_the_ecclesial_union_condition
    (E : Type)
    (minister : E)
    (ecclesiallyUnited canExercise : E → Prop)
    (separated : ¬ ecclesiallyUnited minister)
    (commonMinistry : ∀ x, canExercise x → ecclesiallyUnited x)
    : ¬ canExercise minister := fun h => separated (commonMinistry minister h)

/-- ST Suppl. 19.6. An act of seeking contrary to an ecclesial precept (contrary argument 2). -/
theorem a_request_that_is_itself_forbidden_cannot_as_such_be_the_act_by_which_the_requester_is_absolved
    (E : Type)
    (request : E)
    (sinsBy absolvedAsSuchBy : E → Prop)
    (forbidden : sinsBy request)
    (incompatibility : ∀ x, sinsBy x → ¬ absolvedAsSuchBy x)
    : ¬ absolvedAsSuchBy request := incompatibility request forbidden

/-- ST Suppl. 19.6. Different sacraments require different matter (reply 1). -/
theorem a_human_recipient_and_a_juridically_assigned_subject_have_different_conditions_of_eligibility
    (E F : Type)
    (minister : E)
    (recipient : F)
    (retainsOrder : E → Prop)
    (subject canAbsolve : E → F → Prop)
    (canBaptize : E → F → Prop)
    (orders : retainsOrder minister)
    (noJurisdiction : ¬ subject minister recipient)
    (matter : ∀ x y, canAbsolve x y → subject x y)
    (baptism : canBaptize minister recipient)
    : canBaptize minister recipient ∧ ¬ canAbsolve minister recipient := ⟨baptism, (loss_of_a_subject_can_prevent_exercise_while_the_power_remains E F minister recipient retainsOrder subject canAbsolve orders noJurisdiction matter).2⟩

/-- ST Suppl. 19.6. The tacit condition of a maxim (reply 2). -/
theorem retained_power_with_absent_matter_limits_the_maxim_about_free_exercise
    (E F : Type)
    (minister : E)
    (recipient : F)
    (retainsOrder : E → Prop)
    (hasMatter canExercise : E → F → Prop)
    (retention : retainsOrder minister)
    (absent : ¬ hasMatter minister recipient)
    (requisite : ∀ x y, canExercise x y → hasMatter x y)
    : retainsOrder minister ∧ ¬ canExercise minister recipient := loss_of_a_subject_can_prevent_exercise_while_the_power_remains E F minister recipient retainsOrder hasMatter canExercise retention absent requisite

/-- ST Suppl. 19.6. How a censure impedes the act (reply 3). -/
theorem a_censure_can_block_the_act_through_its_jurisdictional_effect_without_being_more_contrary_to_grace_than_fault
    (E : Type)
    (fault censure : E)
    (withdrawsSubject blocksOnJurisdictionalGround : E → Prop)
    (ordinaryFault : ¬ withdrawsSubject fault)
    (disciplinaryAct : withdrawsSubject censure)
    (mechanism : ∀ x, blocksOnJurisdictionalGround x ↔ withdrawsSubject x)
    : blocksOnJurisdictionalGround censure ∧ ¬ blocksOnJurisdictionalGround fault := ⟨(mechanism censure).mpr disciplinaryAct, fun h => ordinaryFault ((mechanism fault).mp h)⟩

end Aquinas.Supplement
