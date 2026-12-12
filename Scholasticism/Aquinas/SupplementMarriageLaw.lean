import Scholasticism.Aquinas.SupplementBond

namespace Aquinas.Supplement

/-- ST Suppl. 64.1. Priority of personal integrity. -/
theorem a_limited_marital_claim_presupposes_preservation_of_the_person
    (E : Type)
    (act : E)
    (endangersPerson preservesPerson dueUnderClaim : E → Prop)
    (danger : endangersPerson act)
    (priority : ∀ x, endangersPerson x → ¬ preservesPerson x)
    (limit : ∀ x, dueUnderClaim x → preservesPerson x)
    : ¬ dueUnderClaim act := fun h => priority act danger (limit act h)

/-- ST Suppl. 64.2. Express and interpreted requests. -/
theorem an_expressed_sign_can_convey_a_request_without_words
    (E : Type)
    (request : E)
    (clearSign verbal conveyed : E → Prop)
    (sign : clearSign request)
    (silence : ¬ verbal request)
    (reading : ∀ x, clearSign x → conveyed x)
    : conveyed request ∧ ¬ verbal request := ⟨reading request sign, silence⟩

/-- ST Suppl. 64.3. Ceremonial and purported moral grounds. -/
theorem two_grounds_for_a_rule_can_have_different_periods_of_application
    (E : Type)
    (caseOfLaw : E)
    (formerCeremony allegedNaturalGround bindingFromCeremony bindingFromOtherGround : E → Prop)
    (oldRite : formerCeremony caseOfLaw)
    (premise : allegedNaturalGround caseOfLaw)
    (expiry : ∀ x, formerCeremony x → ¬ bindingFromCeremony x)
    (framework : ∀ x, allegedNaturalGround x → bindingFromOtherGround x)
    : ¬ bindingFromCeremony caseOfLaw ∧ bindingFromOtherGround caseOfLaw := ⟨expiry caseOfLaw oldRite, framework caseOfLaw premise⟩

/-- ST Suppl. 64.4. Certainty and the competing medieval opinions. -/
theorem a_contingent_further_event_differs_from_a_present_danger_to_the_person
    (E : Type)
    (present possible : E)
    (harmCertain harmOnlyIfConception : E → Prop)
    (actual : harmCertain present)
    (hypothetical : harmOnlyIfConception possible)
    (uncertainty : ∀ x, harmOnlyIfConception x → ¬ harmCertain x)
    : harmCertain present ∧ ¬ harmCertain possible := ⟨actual, uncertainty possible hypothetical⟩

/-- ST Suppl. 64.5. Proportional equality. -/
theorem reciprocal_obligation_can_be_stated_for_different_assigned_roles
    (E F : Type)
    (husband wife : E)
    (role : E → F)
    (obligedInRole : E → F → Prop)
    (reciprocity : ∀ x, obligedInRole x (role x))
    (distinction : role husband ≠ role wife)
    : obligedInRole husband (role husband) ∧ obligedInRole wife (role wife) ∧ role husband ≠ role wife := ⟨reciprocity husband, reciprocity wife, distinction⟩

/-- ST Suppl. 64.6. A vow requiring another’s agreement. -/
theorem a_previous_mutual_claim_limits_the_scope_of_a_unilateral_vow
    (E : Type)
    (vow : E)
    (affectsAnother consentGiven validUnilateral : E → Prop)
    (prior : affectsAnother vow)
    (noWaiver : ¬ consentGiven vow)
    (availability : ∀ x, affectsAnother x → validUnilateral x → consentGiven x)
    : ¬ validUnilateral vow := fun h => noWaiver (availability vow prior h)

/-- ST Suppl. 64.7. Festal observance and attention. -/
theorem a_time_assigned_to_contemplation_supplies_a_distinct_prudential_reason
    (E : Type)
    (day : E)
    (assignedToPrayer requiresReadiness activityImpairsReadiness : E → Prop)
    (feast : assignedToPrayer day)
    (purpose : ∀ x, assignedToPrayer x → requiresReadiness x)
    (anthropology : activityImpairsReadiness day)
    : requiresReadiness day ∧ activityImpairsReadiness day := ⟨purpose day feast, anthropology⟩

/-- ST Suppl. 64.8. A circumstance and the species of a fault. -/
theorem an_accidental_circumstance_need_not_change_the_species_of_a_fault
    (E : Type)
    (festalTiming : E)
    (accidental changesSpecies makesMortalByItself : E → Prop)
    (classification : accidental festalTiming)
    (speciesRule : ∀ x, accidental x → ¬ changesSpecies x)
    (aggravation : ∀ x, makesMortalByItself x → changesSpecies x)
    : ¬ makesMortalByItself festalTiming := fun h => speciesRule festalTiming classification (aggravation festalTiming h)

/-- ST Suppl. 64.9. Time and manner of performance. -/
theorem a_time_independent_claim_can_remain_subject_to_a_manner_condition
    (E F : Type)
    (occasion : E)
    (manner : F)
    (inappropriate : F → Prop)
    (requiredNow : E → F → Prop)
    (publicAct : inappropriate manner)
    (decency : ∀ t m, requiredNow t m → ¬ inappropriate m)
    : ¬ requiredNow occasion manner := fun h => decency occasion manner h publicAct

/-- ST Suppl. 64.10. The calendar of wedding festivities. -/
theorem a_seasonal_restriction_on_solemnity_can_be_grounded_in_preparation
    (E : Type)
    (season : E)
    (preparatory solemnityDistracts reserveSolemnity : E → Prop)
    (communion : preparatory season)
    (festivity : solemnityDistracts season)
    (institution : ∀ x, preparatory x → solemnityDistracts x → reserveSolemnity x)
    : reserveSolemnity season := institution season communion festivity

/-- ST Suppl. 65.1. The ends of marriage and plural wives. -/
theorem an_arrangement_can_satisfy_one_end_and_frustrate_another
    (E : Type)
    (arrangement : E)
    (possibleOffspring perfectOneToOneSign fullyRealizesEnds : E → Prop)
    (generation : possibleOffspring arrangement)
    (sign : ¬ perfectOneToOneSign arrangement)
    (completion : ∀ x, fullyRealizesEnds x → perfectOneToOneSign x)
    : possibleOffspring arrangement ∧ ¬ fullyRealizesEnds arrangement := ⟨generation, fun h => sign (completion arrangement h)⟩

/-- ST Suppl. 65.2. A proposed dispensation for early patriarchs. -/
theorem a_dispensation_in_a_secondary_rule_presupposes_the_higher_end
    (E : Type)
    (circumstance : E)
    (exceptionalNeed servesPrimaryEnd mayDispenseSecondary : E → Prop)
    (need : exceptionalNeed circumstance)
    (priority : servesPrimaryEnd circumstance)
    (dispensation : ∀ x, exceptionalNeed x → servesPrimaryEnd x → mayDispenseSecondary x)
    : mayDispenseSecondary circumstance := dispensation circumstance need priority

/-- ST Suppl. 65.3. The need for continuing care. -/
theorem the_sources_educational_argument_requires_an_enduring_partnership
    (E : Type)
    (transientUnion : E)
    (enduringCare sufficientForEducation satisfiesNaturalOrder : E → Prop)
    (temporary : ¬ enduringCare transientUnion)
    (dependency : ∀ x, sufficientForEducation x → enduringCare x)
    (endRule : ∀ x, satisfiesNaturalOrder x → sufficientForEducation x)
    : ¬ satisfiesNaturalOrder transientUnion := fun h => temporary (dependency transientUnion (endRule transientUnion h))

/-- ST Suppl. 65.4. The source’s argument concerning fornication. -/
theorem a_grave_failure_of_the_parental_end_enters_the_sources_classification
    (E : Type)
    (act : E)
    (defeatsParentalDuty conflictsWithCharity graveByKind : E → Prop)
    (failure : defeatsParentalDuty act)
    (neighbor : ∀ x, defeatsParentalDuty x → conflictsWithCharity x)
    (gravity : ∀ x, conflictsWithCharity x → graveByKind x)
    : graveByKind act := gravity act (neighbor act failure)

/-- ST Suppl. 65.5. Reading the names used for patriarchal households. -/
theorem the_name_concubine_can_track_a_secondary_social_difference
    (E : Type)
    (woman : E)
    (bindingUnion fullSocialStanding calledConcubine : E → Prop)
    (patriarchalUnion : bindingUnion woman)
    (unequalStanding : ¬ fullSocialStanding woman)
    (naming : ∀ x, bindingUnion x → ¬ fullSocialStanding x → calledConcubine x)
    : bindingUnion woman ∧ calledConcubine woman := ⟨patriarchalUnion, naming woman patriarchalUnion unequalStanding⟩

/-- ST Suppl. 66.1. Ministerial signification and successive marriage. -/
theorem a_requirement_of_an_integral_sign_explains_a_rule_of_irregularity
    (E : Type)
    (cleric : E)
    (repeatedMarriage integralSign meetsSignRequirement : E → Prop)
    (history : repeatedMarriage cleric)
    (division : ∀ x, repeatedMarriage x → ¬ integralSign x)
    (symbol : ∀ x, meetsSignRequirement x → integralSign x)
    : ¬ meetsSignRequirement cleric := fun h => division cleric history (symbol cleric h)

/-- ST Suppl. 66.2. Principal and secondary cases. -/
theorem a_secondary_irregularity_can_depend_on_resemblance_to_a_sacrament
    (E : Type)
    (caseOfResemblance : E)
    (fullSacrament resemblesSign irregularByAnalogy : E → Prop)
    (incomplete : ¬ fullSacrament caseOfResemblance)
    (analogy : resemblesSign caseOfResemblance)
    (rule : ∀ x, resemblesSign x → irregularByAnalogy x)
    : irregularByAnalogy caseOfResemblance ∧ ¬ fullSacrament caseOfResemblance := ⟨rule caseOfResemblance analogy, incomplete⟩

/-- ST Suppl. 66.3. A sign with two endpoints. -/
theorem a_two_sided_sign_can_fail_at_either_endpoint
    (E : Type)
    (signCase : E)
    (unityOnFirst unityOnSecond completeSign : E → Prop)
    (condition : ∀ x, completeSign x → unityOnFirst x ∧ unityOnSecond x)
    (broken : ¬ unityOnFirst signCase ∨ ¬ unityOnSecond signCase)
    : ¬ completeSign signCase := fun h => broken.elim (fun n => n (condition signCase h).1) (fun n => n (condition signCase h).2)

/-- ST Suppl. 66.4. What baptism remits and what it preserves. -/
theorem removal_of_fault_need_not_remove_an_irregularity_grounded_in_marriage
    (E : Type)
    (baptized : E)
    (priorMarriage persists irregular faultRemitted : E → Prop)
    (marriage : priorMarriage baptized)
    (continuity : ∀ x, priorMarriage x → persists x)
    (consequence : ∀ x, persists x → irregular x)
    (remission : faultRemitted baptized)
    : faultRemitted baptized ∧ irregular baptized := ⟨remission, consequence baptized (continuity baptized marriage)⟩

/-- ST Suppl. 66.5. A dispensable rule governing order. -/
theorem a_dispensable_bar_can_coexist_with_the_character_conferred
    (E : Type)
    (ordinand : E)
    (ecclesialBar receivesCharacter dispensable : E → Prop)
    (bar : ecclesialBar ordinand)
    (ordination : receivesCharacter ordinand)
    (legislation : ∀ x, ecclesialBar x → dispensable x)
    : receivesCharacter ordinand ∧ dispensable ordinand := ⟨ordination, legislation ordinand bar⟩

/-- ST Suppl. 67.1. Education, inheritance and the duration of partnership. -/
theorem an_enduring_common_good_enters_the_argument_for_a_lasting_union
    (E : Type)
    (household : E)
    (enduringCommonGood continuingCooperation lastingPartnership : E → Prop)
    (children : enduringCommonGood household)
    (education : ∀ x, enduringCommonGood x → continuingCooperation x)
    (foundation : ∀ x, continuingCooperation x → lastingPartnership x)
    : lastingPartnership household := foundation household (education household children)

/-- ST Suppl. 67.2. Kinds of dispensation. -/
theorem secondary_precepts_admit_a_distinct_dispensation_argument
    (E : Type)
    (rule : E)
    (secondary extraordinaryGround canBeDispensed : E → Prop)
    (classification : secondary rule)
    (exceptional : extraordinaryGround rule)
    (principle : ∀ x, secondary x → extraordinaryGround x → canBeDispensed x)
    : canBeDispensed rule := principle rule classification exceptional

/-- ST Suppl. 67.3. Two readings of Mosaic permission. -/
theorem penal_toleration_and_moral_authorization_are_distinct_readings
    (E : Type)
    (tolerated dispensed : E)
    (noLegalPenalty morallyAuthorized : E → Prop)
    (first : noLegalPenalty tolerated)
    (guilt : ¬ morallyAuthorized tolerated)
    (second : morallyAuthorized dispensed)
    : (∃ x, noLegalPenalty x ∧ ¬ morallyAuthorized x) ∧ (∃ x, morallyAuthorized x) := ⟨⟨tolerated, first, guilt⟩, ⟨dispensed, second⟩⟩

/-- ST Suppl. 67.4. The two readings of the repudiated spouse. -/
theorem the_two_readings_of_repudiation_turn_on_continuance_of_the_first_bond
    (E : Type)
    (strict dispensed : E)
    (firstBond freed mayWedAnother : E → Prop)
    (continuance : firstBond strict)
    (release : freed dispensed)
    (exclusivity : ∀ x, firstBond x → ¬ mayWedAnother x)
    (dispensation : ∀ x, freed x → mayWedAnother x)
    : ¬ mayWedAnother strict ∧ mayWedAnother dispensed := ⟨exclusivity strict continuance, dispensation dispensed release⟩

/-- ST Suppl. 67.4. The first reply and the asymmetry it presupposes. -/
theorem polygyny_and_polyandry_have_different_permissions_in_the_first_opinion
    (E : Type)
    (husband wife : E)
    (mayHavePluralSpouses : E → Prop)
    (patriarchalPermission : mayHavePluralSpouses husband)
    (noCorrespondingPermission : ¬ mayHavePluralSpouses wife)
    : ¬ (∀ x y, mayHavePluralSpouses x → mayHavePluralSpouses y) := fun h => noCorrespondingPermission (h husband wife patriarchalPermission)

/-- ST Suppl. 67.4. The two senses of custom in the second reply. -/
theorem an_established_custom_need_not_be_upright_conduct
    (E : Type)
    (practice : E)
    (customary upright : E → Prop)
    (practiceObserved : customary practice)
    (moralAssessment : ¬ upright practice)
    : ¬ (∀ x, customary x → upright x) := fun h => moralAssessment (h practice practiceObserved)

/-- ST Suppl. 67.4. The third reply on Matthew 5. -/
theorem a_stricter_teaching_may_correct_an_earlier_misreading
    (E : Type)
    (practice : E)
    (thoughtPermitted previouslyLicit : E → Prop)
    (belief : thoughtPermitted practice)
    (mistake : ¬ previouslyLicit practice)
    : ¬ (∀ x, thoughtPermitted x → previouslyLicit x) := fun h => mistake (h practice belief)

/-- ST Suppl. 67.4. The fourth reply on the later prohibition. -/
theorem cessation_of_a_dispensation_changes_the_scope_of_a_later_prohibition
    (E : Type)
    (oldPeriod newPeriod : E)
    (dispensationActive blockedByNewRule : E → Prop)
    (earlier : dispensationActive oldPeriod)
    (later : blockedByNewRule newPeriod)
    (scope : ∀ x, blockedByNewRule x → ¬ dispensationActive x)
    : ¬ blockedByNewRule oldPeriod ∧ ¬ dispensationActive newPeriod := ⟨fun h => scope oldPeriod h earlier, scope newPeriod later⟩

/-- ST Suppl. 67.4. The fifth reply on Deuteronomy’s language. -/
theorem an_assessment_of_impurity_need_not_imply_moral_guilt
    (E : Type)
    (person : E)
    (classifiedImpure guilty : E → Prop)
    (classification : classifiedImpure person)
    (innocent : ¬ guilty person)
    : ¬ (∀ x, classifiedImpure x → guilty x) := fun h => innocent (h person classification)

/-- ST Suppl. 67.5. Permissions and commands in Deuteronomy. -/
theorem a_permitted_repudiation_can_have_mandatory_procedural_consequences
    (E : Type)
    (caseOfRepudiation : E)
    (permitted requiresDocument forbidsReturn : E → Prop)
    (tolerated : permitted caseOfRepudiation)
    (law : ∀ x, permitted x → requiresDocument x ∧ forbidsReturn x)
    : requiresDocument caseOfRepudiation ∧ forbidsReturn caseOfRepudiation := law caseOfRepudiation tolerated

/-- ST Suppl. 67.6. Remote and proximate grounds. -/
theorem the_remote_cause_of_hatred_differs_from_the_immediate_reason_for_permission
    (E : Type)
    (circumstance hatred danger : E)
    (contributes : E → E → Prop)
    (remote : contributes circumstance hatred)
    (near : contributes hatred danger)
    : ∃ intermediate, contributes circumstance intermediate ∧ contributes intermediate danger := ⟨hatred, remote, near⟩

/-- ST Suppl. 67.7. The function of the written certificate. -/
theorem preparation_of_a_document_can_introduce_an_opportunity_for_reconsideration
    (E : Type)
    (caseOfWriting : E)
    (needsScribe incursDelay opportunityForCounsel : E → Prop)
    (document : needsScribe caseOfWriting)
    (preparation : ∀ x, needsScribe x → incursDelay x)
    (interval : ∀ x, incursDelay x → opportunityForCounsel x)
    : opportunityForCounsel caseOfWriting := interval caseOfWriting (preparation caseOfWriting document)

/-- ST Suppl. 68.1. Two predicates in the medieval taxonomy of children. -/
theorem adoption_separates_legal_filiation_from_natural_generation
    (E : Type)
    (child : E)
    (legalFiliation biologicalFiliation : E → Prop)
    (adoption : legalFiliation child)
    (differentOrigin : ¬ biologicalFiliation child)
    : ¬ (∀ x, legalFiliation x → biologicalFiliation x) := fun h => differentOrigin (h child adoption)

/-- ST Suppl. 68.2. Inheritance and a duty of maintenance. -/
theorem limits_on_inheritance_do_not_cancel_the_parents_duty_of_support
    (E : Type)
    (child : E)
    (excludedFromInheritance parentsOweNecessaries : E → Prop)
    (exclusion : excludedFromInheritance child)
    (maintenance : parentsOweNecessaries child)
    : ¬ (∀ x, excludedFromInheritance x → ¬ parentsOweNecessaries x) := fun h => h child exclusion maintenance

/-- ST Suppl. 68.3. A subsequent legal recognition. -/
theorem a_later_legal_act_changes_status_without_changing_the_fact_of_birth
    (E : Type)
    (child : E)
    (bornInMarriage recognizedLegally validInstrument : E → Prop)
    (origin : ¬ bornInMarriage child)
    (instrument : validInstrument child)
    (rule : ∀ x, validInstrument x → recognizedLegally x)
    : recognizedLegally child ∧ ¬ bornInMarriage child := ⟨rule child instrument, origin⟩

end Aquinas.Supplement
