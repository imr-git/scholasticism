import Scholasticism.Aquinas.SupplementPrerequisitesForOrdination

namespace Aquinas.Supplement

/-- ST Suppl. 36.1. A minister whose act is valid (objection 1). -/
theorem a_bad_minister_can_dispense_a_valid_sacrament_without_showing_that_the_exercise_is_worthy
    (E : Type)
    (minister : E)
    (validlyDispenses goodLife : E → Prop)
    (badCase : validlyDispenses minister ∧ ¬ goodLife minister)
    : ¬ (∀ x, validlyDispenses x → goodLife x) := fun h => badCase.2 (h minister badCase.1)

/-- ST Suppl. 36.1. The woman who serves Christ (objection 2). -/
theorem the_permission_for_bodily_service_transfers_only_if_it_and_sacramental_ministry_have_the_same_qualification
    (E : Type)
    (person : E)
    (mayServeBodily mayServeSacramentally : E → Prop)
    (luke : mayServeBodily person)
    (parallel : ∀ x, mayServeBodily x → mayServeSacramentally x)
    : mayServeSacramentally person := parallel person luke

/-- ST Suppl. 36.1. A remedy offered to a sinner (objection 3). -/
theorem the_universal_availability_of_remedies_requires_orders_to_be_a_remedy_appropriate_to_this_case
    (E F : Type)
    (person : E)
    (orders : F)
    (mayHelp shouldOffer : F → E → Prop)
    (remedy : mayHelp orders person)
    (obligation : ∀ r x, mayHelp r x → shouldOffer r x)
    : shouldOffer orders person := obligation orders person remedy

/-- ST Suppl. 36.1. The gloss on the blemish of the priest (contrary argument 1). -/
theorem the_gloss_transfers_the_levitical_restriction_to_moral_vice_in_its_spiritual_reading
    (E : Type)
    (candidate : E)
    (vice symbolicBlemish mayServe : E → Prop)
    (presentVice : vice candidate)
    (gloss : ∀ x, vice x → symbolicBlemish x)
    (leviticalReading : ∀ x, symbolicBlemish x → ¬ mayServe x)
    : ¬ mayServe candidate := leviticalReading candidate (gloss candidate presentVice)

/-- ST Suppl. 36.1. Examples drawn from all grades (contrary argument 2). -/
theorem jeromes_precept_for_examples_in_word_and_life_reaches_the_lower_grades_as_well_as_the_higher
    (E : Type)
    (candidate : E)
    (lowerMinister servesOracles mustLeadByLife : E → Prop)
    (lowerOffice : lowerMinister candidate)
    (extent : ∀ x, lowerMinister x → servesOracles x)
    (jerome : ∀ x, servesOracles x → mustLeadByLife x)
    : mustLeadByLife candidate := jerome candidate (extent candidate lowerOffice)

/-- ST Suppl. 36.1. Validity and worthiness on both sides (reply 1). -/
theorem valid_reception_and_valid_dispensation_can_coexist_with_unworthiness_in_both_actions
    (E : Type)
    (cleric : E)
    (effectivelyReceives effectivelyDispenses worthyReception worthyDispensation : E → Prop)
    (validity : effectivelyReceives cleric ∧ effectivelyDispenses cleric)
    (fault : ¬ worthyReception cleric ∧ ¬ worthyDispensation cleric)
    : (effectivelyReceives cleric ∧ ¬ worthyReception cleric) ∧ (effectivelyDispenses cleric ∧ ¬ worthyDispensation cleric) := ⟨⟨validity.1,fault.1⟩, validity.2, fault.2⟩

/-- ST Suppl. 36.1. Private service and a mediating office (reply 2). -/
theorem permission_for_a_bodily_service_does_not_bestow_the_mediating_office_with_its_public_and_inward_requirements
    (E : Type)
    (candidate : E)
    (mayServeBodily goodConscience goodReputation fittingMinister : E → Prop)
    (bodily : mayServeBodily candidate)
    (conscienceAbsent : ¬ goodConscience candidate)
    (norm : ∀ x, fittingMinister x → goodConscience x ∧ goodReputation x)
    : mayServeBodily candidate ∧ ¬ fittingMinister candidate := ⟨bodily, fun h => conscienceAbsent (norm candidate h).1⟩

/-- ST Suppl. 36.1. Different sorts of medicine (reply 3). -/
theorem permission_for_reparative_sacraments_does_not_supply_the_prior_strength_required_for_a_perfective_sacrament
    (E : Type)
    (person : E)
    (canReceiveRemedy strengthened fittedForOrders : E → Prop)
    (remedy : canReceiveRemedy person)
    (weakness : ¬ strengthened person)
    (perfective : ∀ x, fittedForOrders x → strengthened x)
    : canReceiveRemedy person ∧ ¬ fittedForOrders person := ⟨remedy, fun h => weakness (perfective person h)⟩

/-- ST Suppl. 36.2. What is sought from the priest’s mouth (objection 1). -/
theorem malachis_reference_to_the_priests_law_yields_total_knowledge_only_if_the_duty_has_unrestricted_scope
    (E F : Type)
    (priest : E)
    (charge knows : E → F → Prop)
    (allQuestions : ∀ t, charge priest t)
    (malachi : ∀ x t, charge x t → knows x t)
    : ∀ t, knows priest t := fun t => malachi priest t (allQuestions t)

/-- ST Suppl. 36.2. What it means to give a reason (objection 2). -/
theorem readiness_to_answer_entails_comprehensive_scholarship_only_if_no_lesser_account_can_satisfy_the_charge
    (E : Type)
    (candidate : E)
    (mustAnswer needsComprehensiveStudy : E → Prop)
    (petrinePrecept : mustAnswer candidate)
    (strongReading : ∀ x, mustAnswer x → needsComprehensiveStudy x)
    : needsComprehensiveStudy candidate := strongReading candidate petrinePrecept

/-- ST Suppl. 36.2. Proclaiming what the prophets said (objection 3). -/
theorem reading_the_old_testament_requires_comprehensive_interpretation_only_if_every_public_reader_is_an_expositor
    (E F : Type)
    (reader : E)
    (scripture : F)
    (proclaims expounds : E → F → Prop)
    (office : proclaims reader scripture)
    (equation : ∀ x t, proclaims x t → expounds x t)
    : expounds reader scripture := equation reader scripture office

/-- ST Suppl. 36.2. Practice in religious communities (contrary argument 1). -/
theorem ordination_of_a_person_lacking_comprehensive_study_counters_a_universal_claim_about_actual_ordinations
    (E : Type)
    (priest : E)
    (ordained comprehensivelyEducated : E → Prop)
    (observed : ordained priest ∧ ¬ comprehensivelyEducated priest)
    : ¬ (∀ x, ordained x → comprehensivelyEducated x) := fun h => observed.2 (h priest observed.1)

/-- ST Suppl. 36.2. The simple monk in the Lives of the Fathers (contrary argument 2). -/
theorem the_report_of_a_holy_ordained_monk_supplies_a_counterexample_to_universal_erudition_even_among_the_holy
    (E : Type)
    (monk : E)
    (holy ordained learnedInAll : E → Prop)
    (fathersLives : holy monk ∧ ordained monk ∧ ¬ learnedInAll monk)
    : ¬ (∀ x, holy x → ordained x → learnedInAll x) := fun h => fathersLives.2.2 (h monk fathersLives.1 fathersLives.2.1)

/-- ST Suppl. 36.2. Three levels of assigned knowledge (reply 1). -/
theorem a_priest_without_pastoral_care_shows_that_the_primary_sacramental_act_does_not_entail_the_secondary_charge
    (E : Type)
    (religious : E)
    (offersEucharist hasCareOfSouls : E → Prop)
    (caseOfPriest : offersEucharist religious ∧ ¬ hasCareOfSouls religious)
    (dependency : ∀ x, hasCareOfSouls x → offersEucharist x)
    : (∀ x, hasCareOfSouls x → offersEucharist x) ∧ ¬ (∀ x, offersEucharist x → hasCareOfSouls x) := ⟨dependency, fun h => caseOfPriest.2 (h religious caseOfPriest.1)⟩

/-- ST Suppl. 36.2. Credible reasons for faith and hope (reply 2). -/
theorem giving_a_credible_account_of_unseen_objects_does_not_require_a_demonstration_of_those_objects
    (E : Type)
    (minister : E)
    (givesCredibleReasons demonstratesObject : E → Prop)
    (publicDefense : givesCredibleReasons minister)
    (unseen : ¬ demonstratesObject minister)
    : ¬ (∀ x, givesCredibleReasons x → demonstratesObject x) := fun h => unseen (h minister publicDefense)

/-- ST Suppl. 36.2. Accurate proclamation and exposition (reply 3). -/
theorem a_readers_duty_to_proclaim_does_not_make_him_responsible_for_a_higher_ministers_exposition
    (E F : Type)
    (reader : E)
    (textRead : F)
    (proclaims chargedToInterpret : E → F → Prop)
    (commission : proclaims reader textRead)
    (limit : ¬ chargedToInterpret reader textRead)
    : ¬ (∀ x t, proclaims x t → chargedToInterpret x t) := fun h => limit (h reader textRead commission)

/-- ST Suppl. 36.3. The saying that every holy person is a priest (objection 1). -/
theorem the_maxim_ascribed_to_chrysostom_would_confer_office_by_merit_only_if_its_word_priest_had_the_institutional_sense
    (E : Type)
    (person : E)
    (meritsHoliness holy priestInMaxim institutionalPriest : E → Prop)
    (life : meritsHoliness person)
    (merit : ∀ x, meritsHoliness x → holy x)
    (chrysostom : ∀ x, holy x → priestInMaxim x)
    (sameSense : ∀ x, priestInMaxim x → institutionalPriest x)
    : institutionalPriest person := sameSense person (chrysostom person (merit person life))

/-- ST Suppl. 36.3. Analogizing natural degrees (objection 2). -/
theorem natural_rank_by_participation_in_divine_goodness_transfers_to_office_only_if_ministerial_power_arises_from_personal_form
    (E : Type)
    (person : E)
    (nearerToGod higherEcclesialGrade : E → Prop)
    (merit : nearerToGod person)
    (naturalAnalogy : ∀ x, nearerToGod x → higherEcclesialGrade x)
    : higherEcclesialGrade person := naturalAnalogy person merit

/-- ST Suppl. 36.3. An enduring order and a losable good (contrary argument 1). -/
theorem loss_of_holiness_with_persistence_of_order_rules_out_their_identity_as_temporal_statuses
    (E : Type)
    (later : E)
    (holyAt holdsOrderAt : E → Prop)
    (lost : ¬ holyAt later)
    (enduring : holdsOrderAt later)
    : ¬ (∀ t, holdsOrderAt t ↔ holyAt t) := fun h => lost ((h later).mp enduring)

/-- ST Suppl. 36.3. Interpreting the name and designating its office (reply 1). -/
theorem the_etymological_sense_of_giving_sacred_help_can_apply_beyond_those_in_the_office_of_dispenser
    (E : Type)
    (holyLayperson : E)
    (givesSacredHelp dispensesSacraments : E → Prop)
    (interpretation : givesSacredHelp holyLayperson)
    (ordinaryDesignation : ¬ dispensesSacraments holyLayperson)
    : ¬ (∀ x, givesSacredHelp x → dispensesSacraments x) := fun h => ordinaryDesignation (h holyLayperson interpretation)

/-- ST Suppl. 36.3. Natural activity and sacramental instrumentality (reply 2). -/
theorem instrumental_ministry_does_not_entail_that_personal_holiness_is_the_efficient_source_of_the_gift
    (E : Type)
    (minister : E)
    (transmitsInstrumentally causesByOwnHoliness : E → Prop)
    (ministry : transmitsInstrumentally minister)
    (divineSource : ¬ causesByOwnHoliness minister)
    : ¬ (∀ x, transmitsInstrumentally x → causesByOwnHoliness x) := fun h => divineSource (h minister ministry)

end Aquinas.Supplement
