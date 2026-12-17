import Scholasticism.Aquinas.SupplementConfessionEmergency

namespace Aquinas.Supplement

/-- ST Suppl. 9.1. The spiritually dead and Sirach’s confession (objection 1). -/
theorem the_objector_extends_loss_of_spiritual_life_to_the_impossibility_of_all_confessional_speech
    (E : Type)
    (sinner : E)
    (charity spirituallyAlive canConfess : E → Prop)
    (withoutCharity : ¬ charity sinner)
    (spiritualLife : ∀ x, spirituallyAlive x → charity x)
    (broadVerse : ∀ x, canConfess x → spirituallyAlive x)
    : ¬ canConfess sinner := fun h => withoutCharity (spiritualLife sinner (broadVerse sinner h))

/-- ST Suppl. 9.1. A transfer from the other penitential parts (objection 2). -/
theorem necessity_of_charity_for_two_parts_does_not_transfer_to_a_third_without_a_common_condition
    (E : Type)
    (contrition confession : E)
    (partOfPenance requiresCharity : E → Prop)
    (first : partOfPenance contrition)
    (second : partOfPenance confession)
    (conditionOfFirst : requiresCharity contrition)
    (transfer : ∀ x y, partOfPenance x → partOfPenance y → requiresCharity x → requiresCharity y)
    : requiresCharity confession := transfer contrition confession first second conditionOfFirst

/-- ST Suppl. 9.1. The agreement of heart and speech (objection 3). -/
theorem ongoing_attachment_conflicts_with_an_avowal_of_repudiation_if_that_is_what_confession_asserts
    (E : Type)
    (penitent : E)
    (remainsAttached trulyRepudiates truthfullyAvowsRepudiation : E → Prop)
    (attachment : remainsAttached penitent)
    (incompatibility : ∀ x, remainsAttached x → ¬ trulyRepudiates x)
    (truth : ∀ x, truthfullyAvowsRepudiation x → trulyRepudiates x)
    : ¬ truthfullyAvowsRepudiation penitent := fun h => incompatibility penitent attachment (truth penitent h)

/-- ST Suppl. 9.1. Assurance of having confessed (contrary argument 1). -/
theorem making_certain_charity_necessary_for_knowing_that_one_confessed_would_make_that_knowledge_unavailable
    (E : Type)
    (person : E)
    (knowsHasCharity knowsHasConfessed : E → Prop)
    (uncertainty : ¬ knowsHasCharity person)
    (proposedDependence : ∀ x, knowsHasConfessed x → knowsHasCharity x)
    : ¬ knowsHasConfessed person := fun h => uncertainty (proposedDependence person h)

/-- ST Suppl. 9.1. The fruit of confession (reply 1). -/
theorem the_loss_of_confessional_fruit_is_distinct_from_the_nonoccurrence_of_the_external_act
    (E : Type)
    (penitent : E)
    (hasDisclosed hasCharity obtainsFruit : E → Prop)
    (disclosure : hasDisclosed penitent)
    (obstacle : ¬ hasCharity penitent)
    (fruit : ∀ x, obtainsFruit x → hasCharity x)
    : hasDisclosed penitent ∧ ¬ obtainsFruit penitent := ⟨disclosure, fun h => obstacle (fruit penitent h)⟩

/-- ST Suppl. 9.1. The person to whom an act is directed (reply 2). -/
theorem an_act_addressed_to_a_human_hearer_can_be_complete_as_disclosure_before_the_fruit_of_charity
    (E : Type)
    (act : E)
    (disclosedToPriest requiresPresentUnionForBareDisclosure hasPresentUnion : E → Prop)
    (speech : disclosedToPriest act)
    (absence : ¬ hasPresentUnion act)
    (proposedNecessity : ∀ x, requiresPresentUnionForBareDisclosure x → disclosedToPriest x → hasPresentUnion x)
    : ¬ requiresPresentUnionForBareDisclosure act := fun h => absence (proposedNecessity act h speech)

/-- ST Suppl. 9.1. Agreement in substance and disagreement in end (reply 3). -/
theorem truth_about_the_deed_does_not_entail_conformity_to_the_end_of_confession
    (E : Type)
    (avowal : E)
    (trueReport rightlyOrderedToEnd : E → Prop)
    (substance : trueReport avowal)
    (contraryAttachment : ¬ rightlyOrderedToEnd avowal)
    : ¬ (∀ x, trueReport x → rightlyOrderedToEnd x) := fun h => contraryAttachment (h avowal substance)

/-- ST Suppl. 9.2. The multiplication of shame (objection 1). -/
theorem more_numerous_occasions_of_shame_would_yield_more_fruit_only_under_a_sufficient_count_measure
    (E : Type)
    (divided whole : E)
    (numberOfShameEpisodes fruit : E → Nat)
    (moreEncounters : numberOfShameEpisodes whole < numberOfShameEpisodes divided)
    (countingRule : ∀ x y, numberOfShameEpisodes x < numberOfShameEpisodes y → fruit x < fruit y)
    : fruit whole < fruit divided := countingRule whole divided moreEncounters

/-- ST Suppl. 9.2. An additive assessment (objection 2). -/
theorem separate_penalties_would_suffice_if_all_interactions_between_faults_were_absent
    (firstTerm secondTerm interaction : Nat)
    (independent : interaction = 0)
    : firstTerm + secondTerm + interaction = firstTerm + secondTerm := by simp [independent]

/-- ST Suppl. 9.2. A forgotten fault after a complete earlier confession (objection 3). -/
theorem a_later_recollection_can_be_revealed_to_a_different_priest_without_an_original_deliberate_partition
    (E F : Type)
    (firstHearing laterHearing : E)
    (forgotten : F)
    (rememberedAt disclosedAt : F → E → Prop)
    (oblivion : ¬ rememberedAt forgotten firstHearing)
    (recall : rememberedAt forgotten laterHearing)
    (laterConfession : disclosedAt forgotten laterHearing)
    : firstHearing ≠ laterHearing ∧ disclosedAt forgotten laterHearing := ⟨fun h => oblivion (h ▸ recall), laterConfession⟩

/-- ST Suppl. 9.2. A priest without power over every fault (objection 4). -/
theorem a_reserved_fault_could_be_omitted_only_if_the_priests_immediate_power_of_absolution_set_the_scope_of_disclosure
    (E : Type)
    (reservedFault : E)
    (canAbsolveHere mustDiscloseHere : E → Prop)
    (reservation : ¬ canAbsolveHere reservedFault)
    (proposedScope : ∀ x, mustDiscloseHere x → canAbsolveHere x)
    : ¬ mustDiscloseHere reservedFault := fun h => reservation (proposedScope reservedFault h)

/-- ST Suppl. 9.2. Hypocrisy and a deliberate partition (contrary argument 1). -/
theorem deliberately_dividing_a_confession_can_impede_penance_when_done_to_conceal_the_whole
    (E : Type)
    (partition : E)
    (disguisesWhole hypocritical impedesPenance : E → Prop)
    (concealment : disguisesWhole partition)
    (augustine : ∀ x, disguisesWhole x → hypocritical x)
    (obstacle : ∀ x, hypocritical x → impedesPenance x)
    : impedesPenance partition := obstacle partition (augustine partition concealment)

/-- ST Suppl. 9.2. Integrity of the whole (contrary argument 2). -/
theorem integrity_of_penance_requires_integrity_in_a_constitutive_part_under_the_stated_part_rule
    (E : Type)
    (caseOfPenance : E)
    (wholePenanceIntegral confessionalPartIntegral : E → Prop)
    (requiredWhole : wholePenanceIntegral caseOfPenance)
    (partRule : ∀ x, wholePenanceIntegral x → confessionalPartIntegral x)
    : confessionalPartIntegral caseOfPenance := partRule caseOfPenance requiredWhole

/-- ST Suppl. 9.2. What several faults reveal together (reply 1). -/
theorem having_more_occasions_of_shame_does_not_imply_a_greater_shame_at_disclosing_the_whole
    (E : Type)
    (divided single : E)
    (numberOfOccasions weightOfShame : E → Nat)
    (moreHearers : numberOfOccasions single < numberOfOccasions divided)
    (combinedRevelation : weightOfShame divided < weightOfShame single)
    : ¬ (∀ x y, numberOfOccasions x < numberOfOccasions y → weightOfShame x ≤ weightOfShame y) := fun h => Nat.not_le_of_gt combinedRevelation (h single divided moreHearers)

/-- ST Suppl. 9.2. Disease interactions and the whole conscience (reply 2). -/
theorem a_treatment_for_one_fault_can_be_inappropriate_for_another_fault_in_the_same_person
    (E F : Type)
    (remedy : E)
    (first second : F)
    (helps promotesFault : E → F → Prop)
    (firstIndication : helps remedy first)
    (adverseInteraction : promotesFault remedy second)
    : ∃ x, helps x first ∧ promotesFault x second := ⟨remedy, firstIndication, adverseInteraction⟩

/-- ST Suppl. 9.2. What a new confessor needs to know (reply 3). -/
theorem explicit_disclosure_of_the_newly_recalled_fault_can_be_combined_with_general_context_for_the_earlier_confession
    (E : Type)
    (recalled earlier : E)
    (explicitlyReports reportsInGeneral : E → Prop)
    (newMatter : explicitlyReports recalled)
    (contextual : reportsInGeneral earlier)
    (distinct : recalled ≠ earlier)
    : ∃ x y, x ≠ y ∧ explicitlyReports x ∧ reportsInGeneral y := ⟨recalled, earlier, distinct, newMatter, contextual⟩

/-- ST Suppl. 9.2. Disclosure before referral (reply 4). -/
theorem a_reserved_case_can_be_disclosed_for_assessment_and_then_referred_for_absolution
    (E : Type)
    (fault : E)
    (disclosed locallyAbsolvable referred : E → Prop)
    (disclosure : disclosed fault)
    (reservation : ¬ locallyAbsolvable fault)
    (referral : ∀ x, disclosed x → ¬ locallyAbsolvable x → referred x)
    : disclosed fault ∧ referred fault := ⟨disclosure, referral fault disclosure reservation⟩

end Aquinas.Supplement
