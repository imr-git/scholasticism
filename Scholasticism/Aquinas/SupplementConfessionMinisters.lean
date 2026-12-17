import Scholasticism.Aquinas.SupplementConfessionAsAct

namespace Aquinas.Supplement

/-- ST Suppl. 8.1. The words of James (objection 1). -/
theorem the_silence_of_one_exhortation_would_exclude_a_priestly_condition_only_if_it_stated_every_condition
    (E : Type)
    (priesthood : E)
    (mentionedInJames requiredInRite : E → Prop)
    (silence : ¬ mentionedInJames priesthood)
    (exhaustive : ∀ x, requiredInRite x → mentionedInJames x)
    : ¬ requiredInRite priesthood := fun h => silence (exhaustive priesthood h)

/-- ST Suppl. 8.1. A proposed parallel with baptism (objection 2). -/
theorem the_baptism_analogy_would_transfer_an_unrestricted_ministry_only_if_the_type_of_necessity_were_the_same
    (E : Type)
    (baptism penance : E)
    (necessary anyHumanMayMinister : E → Prop)
    (first : necessary baptism)
    (second : necessary penance)
    (baptismalRule : anyHumanMayMinister baptism)
    (parallel : ∀ x y, necessary x → necessary y → anyHumanMayMinister x → anyHumanMayMinister y)
    : anyHumanMayMinister penance := parallel baptism penance first second baptismalRule

/-- ST Suppl. 8.1. A prudent non-priest (objection 3). -/
theorem greater_prudence_would_suffice_for_ministry_if_assessing_a_penalty_exhausted_its_function
    (E : Type)
    (layCounselor : E)
    (canAssessBurden canAdminister : E → Prop)
    (competence : canAssessBurden layCounselor)
    (exclusiveTask : ∀ x, canAssessBurden x → canAdminister x)
    : canAdminister layCounselor := exclusiveTask layCounselor competence

/-- ST Suppl. 8.1. Knowing the flock (objection 4). -/
theorem the_possibility_of_nonpriestly_governance_would_settle_ministry_only_if_the_two_offices_coincided
    (E : Type)
    (governor : E)
    (priest overseesFlock mayHearSacramentally : E → Prop)
    (ruleOverFlock : overseesFlock governor)
    (notOrdained : ¬ priest governor)
    (identification : ∀ x, overseesFlock x → mayHearSacramentally x)
    : ∃ x, mayHearSacramentally x ∧ ¬ priest x := ⟨governor, identification governor ruleOverFlock, notOrdained⟩

/-- ST Suppl. 8.1. The end in absolution (contrary argument 1). -/
theorem the_one_who_hears_sacramentally_must_have_the_office_of_absolving_on_the_ordinary_account
    (E : Type)
    (hearer : E)
    (ordinarySacramentalHearer hasKeys priest : E → Prop)
    (hearing : ordinarySacramentalHearer hearer)
    (endOfConfession : ∀ x, ordinarySacramentalHearer x → hasKeys x)
    (office : ∀ x, hasKeys x → priest x)
    : priest hearer := office hearer (endOfConfession hearer hearing)

/-- ST Suppl. 8.1. Lazarus unbound (contrary argument 2). -/
theorem the_lazarus_figure_requires_a_correspondence_between_the_disciples_and_priestly_ministers
    (E : Type)
    (minister : E)
    (figuredByDisciples commissionedToLoose priest : E → Prop)
    (typology : ∀ x, commissionedToLoose x → figuredByDisciples x)
    (correspondence : ∀ x, figuredByDisciples x → priest x)
    (commission : commissionedToLoose minister)
    : priest minister := correspondence minister (typology minister commission)

/-- ST Suppl. 8.1. James read alongside John 20 (reply 1). -/
theorem an_exhortation_can_presuppose_an_earlier_grant_which_determines_its_addressee
    (E : Type)
    (hearer : E)
    (designatedByPriorInstitution receivesApostolicKeys eligibleUnderJames : E → Prop)
    (priorGrant : ∀ x, designatedByPriorInstitution x → receivesApostolicKeys x)
    (interpretation : ∀ x, eligibleUnderJames x → designatedByPriorInstitution x)
    (instanceOfExhortation : eligibleUnderJames hearer)
    : receivesApostolicKeys hearer := priorGrant hearer (interpretation hearer instanceOfExhortation)

/-- ST Suppl. 8.1. Two forms of necessity (reply 2). -/
theorem an_adult_can_have_a_relevant_intention_that_an_infant_cannot_form
    (E : Type)
    (adult infant : E)
    (intendsConfession capableOfReason : E → Prop)
    (adultPurpose : intendsConfession adult)
    (intentionNeedsReason : ∀ x, intendsConfession x → capableOfReason x)
    (infancy : ¬ capableOfReason infant)
    : intendsConfession adult ∧ ¬ intendsConfession infant := ⟨adultPurpose, fun h => infancy (intentionNeedsReason infant h)⟩

/-- ST Suppl. 8.1. The assessment and the imposition of a penalty (reply 3). -/
theorem assessing_magnitude_and_dispensing_sacramental_force_are_distinct_competences
    (E : Type)
    (layCounselor : E)
    (canAssessMagnitude dispensesSacramentalForce ordained : E → Prop)
    (prudence : canAssessMagnitude layCounselor)
    (layStatus : ¬ ordained layCounselor)
    (ministry : ∀ x, dispensesSacramentalForce x → ordained x)
    : canAssessMagnitude layCounselor ∧ ¬ dispensesSacramentalForce layCounselor := ⟨prudence, fun h => layStatus (ministry layCounselor h)⟩

/-- ST Suppl. 8.1. Two ends of knowing a member of the flock (reply 4). -/
theorem administrative_knowledge_of_the_flock_can_differ_from_knowledge_required_to_apply_sacramental_medicine
    (E : Type)
    (governor : E)
    (knowsForOrder administersRemedy priest : E → Prop)
    (government : knowsForOrder governor)
    (layOffice : ¬ priest governor)
    (medicine : ∀ x, administersRemedy x → priest x)
    : knowsForOrder governor ∧ ¬ administersRemedy governor := ⟨government, fun h => layOffice (medicine governor h)⟩

/-- ST Suppl. 8.2. The sacramental definition as an obstacle (objection 1). -/
theorem exclusive_priestly_administration_would_exclude_lay_hearing_if_every_hearing_were_complete_administration
    (E : Type)
    (layperson : E)
    (priest mayHear dispensesCompleteRite : E → Prop)
    (layStatus : ¬ priest layperson)
    (fullMinistry : ∀ x, dispensesCompleteRite x → priest x)
    (identification : ∀ x, mayHear x → dispensesCompleteRite x)
    : ¬ mayHear layperson := fun h => layStatus (fullMinistry layperson (identification layperson h))

/-- ST Suppl. 8.2. Jurisdiction in a contentious forum (objection 2). -/
theorem an_unqualified_judicial_rule_would_exclude_any_hearing_by_one_lacking_strict_jurisdiction
    (E : Type)
    (hearer : E)
    (hasStrictJudgment mayReceiveSubmission : E → Prop)
    (layStatus : ¬ hasStrictJudgment hearer)
    (ordinaryForum : ∀ x, mayReceiveSubmission x → hasStrictJudgment x)
    : ¬ mayReceiveSubmission hearer := fun h => layStatus (ordinaryForum hearer h)

/-- ST Suppl. 8.2. Does a later confession invalidate the earlier one? (objection 3). -/
theorem the_repetition_objection_requires_a_previous_licit_hearing_always_to_have_completed_the_sacrament
    (E : Type)
    (emergencyAct : E)
    (licitInNecessity mustLaterConfess : E → Prop)
    (laterDuty : mustLaterConfess emergencyAct)
    (baptismalAnalogy : ∀ x, licitInNecessity x → ¬ mustLaterConfess x)
    : ¬ licitInNecessity emergencyAct := fun h => baptismalAnalogy emergencyAct h laterDuty

/-- ST Suppl. 8.2. The determination in the Master’s text (contrary argument 1). -/
theorem lombards_stated_exception_covers_the_case_of_an_available_companion_and_an_unavailable_priest
    (E : Type)
    (encounter : E)
    (lacksPriest hasCompanion mayDisclose : E → Prop)
    (absence : lacksPriest encounter)
    (available : hasCompanion encounter)
    (mastersDetermination : ∀ x, lacksPriest x → hasCompanion x → mayDisclose x)
    : mayDisclose encounter := mastersDetermination encounter absence available

/-- ST Suppl. 8.2. The part on the side of the recipient (reply 1). -/
theorem the_penitents_constitutive_acts_can_be_present_while_the_ministers_completing_act_is_missing
    (E : Type)
    (emergency : E)
    (penitentHasDisclosed priestlyAbsolution completeSacrament : E → Prop)
    (selfAccusation : penitentHasDisclosed emergency)
    (absence : ¬ priestlyAbsolution emergency)
    (completion : ∀ x, completeSacrament x → priestlyAbsolution x)
    : penitentHasDisclosed emergency ∧ ¬ completeSacrament emergency := ⟨selfAccusation, fun h => absence (completion emergency h)⟩

/-- ST Suppl. 8.2. Qualified submission (reply 2). -/
theorem submission_in_view_of_a_priest_can_stand_alongside_the_absence_of_absolute_jurisdiction
    (E : Type)
    (hearer : E)
    (submittedToInNecessity hasAbsoluteJurisdiction : E → Prop)
    (penitentsIntention : submittedToInNecessity hearer)
    (layStatus : ¬ hasAbsoluteJurisdiction hearer)
    : ¬ (∀ x, submittedToInNecessity x → hasAbsoluteJurisdiction x) := fun h => layStatus (h hearer penitentsIntention)

/-- ST Suppl. 8.2. Why a later confession is due (reply 3). -/
theorem pardon_before_god_can_precede_ecclesial_reconciliation_when_priestly_absolution_is_still_due
    (E : Type)
    (person : E)
    (pardonedBeforeGod receivedAbsolution reconciledToChurch : E → Prop)
    (intention : pardonedBeforeGod person)
    (emergency : ¬ receivedAbsolution person)
    (ecclesialRequirement : ∀ x, reconciledToChurch x → receivedAbsolution x)
    : pardonedBeforeGod person ∧ ¬ reconciledToChurch person := ⟨intention, fun h => emergency (ecclesialRequirement person h)⟩

/-- ST Suppl. 8.3. The lack of strict necessity for venial sins (objection 1). -/
theorem the_objection_against_lay_hearing_assumes_only_a_strict_sacrament_can_address_a_venial_fault
    (E : Type)
    (disclosure : E)
    (neededForSalvation entrustedToLay : E → Prop)
    (venialOnly : ¬ neededForSalvation disclosure)
    (necessityException : ∀ x, entrustedToLay x → neededForSalvation x)
    : ¬ entrustedToLay disclosure := fun h => venialOnly (necessityException disclosure h)

/-- ST Suppl. 8.3. An analogy with anointing (objection 2). -/
theorem parallel_orientation_to_venial_faults_would_transfer_the_ministerial_restriction_only_under_a_further_rule
    (E : Type)
    (anointing disclosure : E)
    (addressesVenials layMayPerform : E → Prop)
    (firstUse : addressesVenials anointing)
    (secondUse : addressesVenials disclosure)
    (anointingMinister : ¬ layMayPerform anointing)
    (proposedTransfer : ∀ x y, addressesVenials x → addressesVenials y → ¬ layMayPerform x → ¬ layMayPerform y)
    : ¬ layMayPerform disclosure := proposedTransfer anointing disclosure firstUse secondUse anointingMinister

/-- ST Suppl. 8.3. Bede in the text of the Sentences (contrary argument 1). -/
theorem bedes_distinction_assigns_ordinary_lighter_faults_to_a_disclosure_before_peers
    (E : Type)
    (fault : E)
    (dailyLight mayDiscloseToPeer : E → Prop)
    (ordinaryFault : dailyLight fault)
    (bede : ∀ x, dailyLight x → mayDiscloseToPeer x)
    : mayDiscloseToPeer fault := bede fault ordinaryFault

/-- ST Suppl. 8.3. The lesser sign (reply 1). -/
theorem a_sacramental_aid_can_operate_without_full_reception_of_a_sacrament_in_the_venial_case
    (E : Type)
    (rite : E)
    (isSacramentalAid conveysFullSacrament canAssistRemission : E → Prop)
    (lesserSign : isSacramentalAid rite)
    (distinct : ¬ conveysFullSacrament rite)
    (efficacy : ∀ x, isSacramentalAid x → canAssistRemission x)
    : canAssistRemission rite ∧ ¬ conveysFullSacrament rite := ⟨efficacy rite lesserSign, distinct⟩

/-- ST Suppl. 8.3. What anointing directly addresses (reply 2). -/
theorem a_consequence_for_venial_sin_is_distinct_from_a_sacraments_direct_object
    (E : Type)
    (anointing : E)
    (alsoRemediesVenial directlyInstitutedForVenial : E → Prop)
    (consequence : alsoRemediesVenial anointing)
    (institution : ¬ directlyInstitutedForVenial anointing)
    : ¬ (∀ x, alsoRemediesVenial x → directlyInstitutedForVenial x) := fun h => institution (h anointing consequence)

end Aquinas.Supplement
