import Scholasticism.Aquinas.SupplementEffectsOfAnointing

namespace Aquinas.Supplement

/-- ST Suppl. 31.1. A layperson whose prayer is heard (objection 1). -/
theorem the_hearing_of_a_laypersons_prayer_yields_ministerial_authority_only_if_accepted_prayer_suffices
    (E : Type)
    (petitioner : E)
    (lay prayerAccepted mayAdminister : E → Prop)
    (caseOfPrayer : lay petitioner ∧ prayerAccepted petitioner)
    (sufficiency : ∀ x, prayerAccepted x → mayAdminister x)
    : ∃ x, lay x ∧ mayAdminister x := ⟨petitioner, caseOfPrayer.1, sufficiency petitioner caseOfPrayer.2⟩

/-- ST Suppl. 31.1. The Egyptian fathers and Genevieve (objection 2). -/
theorem the_reported_anointing_by_genevieve_has_sacramental_force_only_if_every_healing_anointing_is_sacramental
    (E : Type)
    (genevieve : E)
    (lay usesOilForHealing administersSacrament : E → Prop)
    (report : lay genevieve ∧ usesOilForHealing genevieve)
    (assimilation : ∀ x, usesOilForHealing x → administersSacrament x)
    : ∃ x, lay x ∧ administersSacrament x := ⟨genevieve, report.1, assimilation genevieve report.2⟩

/-- ST Suppl. 31.1. An effect attributed to the ministry (contrary argument 1). -/
theorem a_ministerial_power_to_remit_is_required_on_the_contrarys_account_of_the_effect
    (E : Type)
    (person : E)
    (lay remissionOffice administers : E → Prop)
    (layPerson : lay person)
    (officeLimit : ∀ x, lay x → ¬ remissionOffice x)
    (remissiveRite : ∀ x, administers x → remissionOffice x)
    : ¬ administers person := fun h => officeLimit person layPerson (remissiveRite person h)

/-- ST Suppl. 31.1. Public representation and private prayer (reply 1). -/
theorem a_heard_private_petition_does_not_itself_establish_public_authority_to_pray_in_the_churchs_person
    (E : Type)
    (petitioner : E)
    (heardPrivately speaksForChurch : E → Prop)
    (acceptedPrayer : heardPrivately petitioner)
    (privateCapacity : ¬ speaksForChurch petitioner)
    : ¬ (∀ x, heardPrivately x → speaksForChurch x) := fun h => privateCapacity (h petitioner acceptedPrayer)

/-- ST Suppl. 31.1. Charism and sacramental grace (reply 2). -/
theorem a_healing_attributed_to_charism_and_devotion_is_not_in_itself_evidence_of_a_sacramental_administration
    (E : Type)
    (reportedAct : E)
    (bodilyHealing sacramentalAct : E → Prop)
    (reportedHealing : bodilyHealing reportedAct)
    (explanation : ¬ sacramentalAct reportedAct)
    : ¬ (∀ x, bodilyHealing x → sacramentalAct x) := fun h => explanation (h reportedAct reportedHealing)

/-- ST Suppl. 31.2. The scope of the diaconal purgative office (objection 1). -/
theorem a_purgative_office_would_suffice_if_the_rite_were_wholly_within_the_purgative_order
    (E F : Type)
    (deacon : E)
    (rite : F)
    (purgativeOffice : E → Prop)
    (purelyPurgative : F → Prop)
    (canAdminister : E → F → Prop)
    (dionysianOffice : purgativeOffice deacon)
    (claimedFunction : purelyPurgative rite)
    (authority : ∀ x r, purgativeOffice x → purelyPurgative r → canAdminister x r)
    : canAdminister deacon rite := authority deacon rite dionysianOffice claimedFunction

/-- ST Suppl. 31.2. The appeal to Lawrence’s baptizing (objection 2). -/
theorem the_example_of_lawrence_transfers_from_baptism_only_if_permission_follows_dignity_across_rites
    (E F : Type)
    (lawrence : E)
    (baptism oilRite : F)
    (higher : F → F → Prop)
    (mayAdminister : E → F → Prop)
    (exampleOfBaptism : mayAdminister lawrence baptism)
    (priority : higher baptism oilRite)
    (transfer : ∀ x r s, mayAdminister x r → higher r s → mayAdminister x s)
    : mayAdminister lawrence oilRite := transfer lawrence baptism oilRite exampleOfBaptism priority

/-- ST Suppl. 31.2. Calling the presbyters (contrary argument 1). -/
theorem the_presbyters_summoned_in_james_provide_positive_evidence_for_a_priestly_ministry
    (E : Type)
    (minister : E)
    (summonedInJames presbyter : E → Prop)
    (instruction : summonedInJames minister)
    (identification : ∀ x, summonedInJames x → presbyter x)
    : ∃ x, summonedInJames x ∧ presbyter x := ⟨minister, instruction, identification minister instruction⟩

/-- ST Suppl. 31.2. Purification through illumination (reply 1). -/
theorem purgation_by_grace_requires_the_illuminative_ministry_on_the_articles_account
    (E : Type)
    (deacon : E)
    (administers illuminative purgativeOnly : E → Prop)
    (rank : purgativeOnly deacon)
    (distinction : ∀ x, purgativeOnly x → ¬ illuminative x)
    (graceAsLight : ∀ x, administers x → illuminative x)
    : ¬ administers deacon := the_dionysian_deacon_has_no_ordinary_illuminative_ministry E deacon administers illuminative purgativeOnly rank distinction graceAsLight

/-- ST Suppl. 31.2. The scope of an emergency exception (reply 2). -/
theorem emergency_baptism_and_anointing_can_differ_in_the_required_ordinary_office
    (E F : Type)
    (deacon : E)
    (baptism anointing : F)
    (mayInNecessity ordinary : E → F → Prop)
    (exceptionForBaptism : mayInNecessity deacon baptism)
    (noOrdinaryOffice : ¬ ordinary deacon anointing)
    (oilReservation : ∀ x, mayInNecessity x anointing → ordinary x anointing)
    : mayInNecessity deacon baptism ∧ ¬ mayInNecessity deacon anointing := ⟨exceptionForBaptism, fun h => noOrdinaryOffice (oilReservation deacon h)⟩

/-- ST Suppl. 31.3. The comparison with confirmation (objection 1). -/
theorem confirmation_and_anointing_share_an_action_without_thereby_sharing_an_exclusive_minister
    (E : Type)
    (confirmation anointing : E)
    (usesOil episcopalOnly : E → Prop)
    (commonMatter : usesOil confirmation ∧ usesOil anointing)
    (restriction : episcopalOnly confirmation)
    (transfer : ∀ x y, usesOil x → usesOil y → episcopalOnly x → episcopalOnly y)
    : episcopalOnly anointing := transfer confirmation anointing commonMatter.1 commonMatter.2 restriction

/-- ST Suppl. 31.3. The higher power and the end of preparation (objection 2). -/
theorem a_comparison_by_final_causality_transfers_powers_only_if_the_offices_follow_the_same_order
    (E : Type)
    (priest : E)
    (mayConsecrate mayUse : E → Prop)
    (limitedPreparation : ¬ mayConsecrate priest)
    (allegedHierarchy : ∀ x, mayUse x → mayConsecrate x)
    : ¬ mayUse priest := fun h => limitedPreparation (allegedHierarchy priest h)

/-- ST Suppl. 31.3. A bishop’s diocese and the sick person’s visit (contrary argument 1). -/
theorem a_patient_beyond_the_bishops_reach_requires_a_distinct_minister_if_all_patients_are_to_be_visited
    (E F : Type)
    (bishop : E)
    (patient : F)
    (reaches : E → F → Prop)
    (pastoralLimit : ¬ reaches bishop patient)
    (provision : ∀ p, ∃ x, reaches x p)
    : ∃ x, x ≠ bishop ∧ reaches x patient := by
  obtain ⟨x, hx⟩ := provision patient
  exact ⟨x, fun h => pastoralLimit (h ▸ hx), hx⟩

/-- ST Suppl. 31.3. A difference of ecclesial status (reply 1). -/
theorem a_rite_without_a_character_does_not_share_the_confirmation_case_that_marks_a_higher_status
    (E : Type)
    (confirmation anointing : E)
    (confersCharacter : E → Prop)
    (confirmationMark : confersCharacter confirmation)
    (noAnointingMark : ¬ confersCharacter anointing)
    : confirmation ≠ anointing := fun h => noAnointingMark (h ▸ confirmationMark)

/-- ST Suppl. 31.3. Two orders of priority (reply 2). -/
theorem priority_as_an_end_and_priority_as_an_efficient_source_can_run_in_opposite_directions
    (E : Type)
    (use preparation : E)
    (higherAsEnd higherAsAgent : E → E → Prop)
    (purpose : higherAsEnd use preparation)
    (activeSource : higherAsAgent preparation use)
    (asymmetry : ∀ x y, higherAsAgent x y → ¬ higherAsAgent y x)
    : higherAsEnd use preparation ∧ ¬ higherAsAgent use preparation := ⟨purpose, asymmetry preparation use activeSource⟩

end Aquinas.Supplement
