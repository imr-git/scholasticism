import Scholasticism.Aquinas.SupplementScopeOfJurisdiction

import Scholasticism.Lombard.RemissionAndPowerOfTheKeysArguments

namespace Aquinas.Supplement

/-- ST Suppl. 21.1. Prayer for people outside the community (objection 1). -/
theorem prayer_offered_for_an_outsider_would_counter_a_definition_excluding_all_prayer_for_the_censured
    (E : Type)
    (outsider : E)
    (outside prayedFor : E → Prop)
    (exclusion : outside outsider)
    (intercession : prayedFor outsider)
    : ¬ (∀ x, outside x → ¬ prayedFor x) := fun h => h outsider exclusion intercession

/-- ST Suppl. 21.1. A fault and a penalty (objection 2). -/
theorem classification_of_censure_as_penalty_excludes_loss_of_prayer_only_if_every_loss_is_a_fault_of_the_same_kind
    (E : Type)
    (censure : E)
    (isFault cutsOffCommonSuffrages : E → Prop)
    (penalCharacter : ¬ isFault censure)
    (supposedNecessity : ∀ x, cutsOffCommonSuffrages x → isFault x)
    : ¬ cutsOffCommonSuffrages censure := fun h => penalCharacter (supposedNecessity censure h)

/-- ST Suppl. 21.1. Does the definition name the same thing twice? (objection 3). -/
theorem the_claim_that_every_spiritual_fruit_is_a_suffrage_requires_excluding_other_spiritual_sources
    (E : Type)
    (sacramentalFruit : E)
    (spiritualFruit fromSuffrage : E → Prop)
    (candidate : spiritualFruit sacramentalFruit)
    (distinctOrigin : ¬ fromSuffrage sacramentalFruit)
    : ¬ (∀ x, spiritualFruit x → fromSuffrage x) := fun h => distinctOrigin (h sacramentalFruit candidate)

/-- ST Suppl. 21.1. The lesser form of exclusion (objection 4). -/
theorem minor_censure_counters_a_definition_of_every_censure_by_loss_of_common_suffrages
    (E : Type)
    (minor : E)
    (censure losesSuffrages : E → Prop)
    (species : censure minor)
    (limit : ¬ losesSuffrages minor)
    : ¬ (∀ x, censure x → losesSuffrages x) := fun h => limit (h minor species)

/-- ST Suppl. 21.1. For the gift of a penitent spirit (reply 1). -/
theorem intending_a_persons_conversion_and_including_the_person_in_common_member_prayers_are_distinct
    (E : Type)
    (person : E)
    (targetOfConversionPrayer includedAsMember : E → Prop)
    (petition : targetOfConversionPrayer person)
    (exclusion : ¬ includedAsMember person)
    : ¬ (∀ x, targetOfConversionPrayer x → includedAsMember x) := fun h => exclusion (h person petition)

/-- ST Suppl. 21.1. Two sources of participation in another’s act (reply 2). -/
theorem an_unjustly_censured_person_can_retain_charity_while_outside_the_intention_of_public_suffrages
    (E : Type)
    (person : E)
    (unitedByCharity includedInSharedIntention : E → Prop)
    (interior : unitedByCharity person)
    (publicSentence : ¬ includedInSharedIntention person)
    : ¬ (∀ x, unitedByCharity x → includedInSharedIntention x) := fun h => publicSentence (h person interior)

/-- ST Suppl. 21.1. Three sources of spiritual fruit (reply 3). -/
theorem sacramental_reception_and_fellowship_can_bear_spiritual_fruit_as_well_as_common_suffrages
    (E F : Type)
    (sacrament fellowship suffrage : E)
    (spiritualFruit : F → Prop)
    (fruitOf : E → F)
    (differsInSource : E → E → Prop)
    (sacramental : spiritualFruit (fruitOf sacrament))
    (personal : spiritualFruit (fruitOf fellowship))
    (distinction : differsInSource sacrament suffrage ∧ differsInSource fellowship suffrage)
    : ∃ x y, spiritualFruit (fruitOf x) ∧ spiritualFruit (fruitOf y) ∧ differsInSource x suffrage ∧ differsInSource y suffrage := ⟨sacrament, fellowship, sacramental, personal, distinction⟩

/-- ST Suppl. 21.1. The limited scope of minor excommunication (reply 4). -/
theorem exclusion_from_sacramental_participation_without_loss_of_fellowship_is_only_partial_separation
    (E : Type)
    (subject : E)
    (sacramentalParticipation faithfulFellowship fullyCutOff : E → Prop)
    (minor : ¬ sacramentalParticipation subject)
    (common : faithfulFellowship subject)
    (full : ∀ x, fullyCutOff x → ¬ faithfulFellowship x)
    : ¬ sacramentalParticipation subject ∧ ¬ fullyCutOff subject := ⟨minor, fun h => full subject h common⟩

/-- ST Suppl. 21.2. Bless and do not curse (objection 1). -/
theorem the_pauline_prohibition_would_exclude_every_censure_only_if_each_fell_under_the_prohibited_kind_of_cursing
    (E : Type)
    (censure : E)
    (forbiddenCurse permissible : E → Prop)
    (classification : forbiddenCurse censure)
    (romans : ∀ x, forbiddenCurse x → ¬ permissible x)
    : ¬ permissible censure := romans censure classification

/-- ST Suppl. 21.2. Michael’s refusal in Jude (objection 2). -/
theorem michaels_restraint_transfers_to_a_human_case_only_if_the_relevant_prospects_for_correction_are_equal
    (E : Type)
    (devil human : E)
    (shouldReceiveCensure : E → Prop)
    (relevantlyLike : E → E → Prop)
    (jude : ¬ shouldReceiveCensure devil)
    (analogy : relevantlyLike devil human)
    (transfer : ∀ x y, relevantlyLike x y → shouldReceiveCensure y → shouldReceiveCensure x)
    : ¬ shouldReceiveCensure human := fun h => jude (transfer devil human analogy h)

/-- ST Suppl. 21.2. Delivering someone to the adversary (objection 3). -/
theorem a_ban_on_handing_over_anyone_who_can_recover_would_exclude_censure_of_the_living
    (E : Type)
    (offender : E)
    (recoveryPossible handedOver canCensure : E → Prop)
    (hope : recoveryPossible offender)
    (supposedRule : ∀ x, recoveryPossible x → ¬ handedOver x)
    (firstCorinthians : ∀ x, canCensure x → handedOver x)
    : ¬ canCensure offender := fun h => supposedRule offender hope (firstCorinthians offender h)

/-- ST Suppl. 21.2. Paul’s order in Corinth (contrary argument 1). -/
theorem a_particular_apostolic_command_is_incompatible_with_a_universal_prohibition_of_censure
    (E : Type)
    (corinthianCase : E)
    (apostolicallyCommanded permissible : E → Prop)
    (command : apostolicallyCommanded corinthianCase)
    (normativeBridge : ∀ x, apostolicallyCommanded x → permissible x)
    : ¬ (∀ x, ¬ permissible x) := fun universal => universal corinthianCase (normativeBridge corinthianCase command)

/-- ST Suppl. 21.2. Refusal to hear the Church (contrary argument 2). -/
theorem the_gospel_response_to_persistent_refusal_underwrites_treating_the_person_as_outside
    (E : Type)
    (person : E)
    (refusesChurch treatedAsOutsider : E → Prop)
    (refusal : refusesChurch person)
    (matthew : ∀ x, refusesChurch x → treatedAsOutsider x)
    : treatedAsOutsider person := matthew person refusal

/-- ST Suppl. 21.2. The intention of a corrective act (reply 1). -/
theorem a_corrective_harm_can_have_a_good_end_under_the_medical_analogy
    (E : Type)
    (incision : E)
    (presentlyPainful intendedForCure endsInHarm : E → Prop)
    (operation : presentlyPainful incision)
    (physician : intendedForCure incision)
    (orientation : ∀ x, intendedForCure x → ¬ endsInHarm x)
    : presentlyPainful incision ∧ ¬ endsInHarm incision := ⟨operation, orientation incision physician⟩

/-- ST Suppl. 21.2. Why the angelic example differs (reply 2). -/
theorem incorrigibility_withdraws_the_condition_for_imposing_a_remedy_capable_of_benefiting_the_subject
    (E : Type)
    (devil : E)
    (corrigible canBenefitFromCensure : E → Prop)
    (fixed : ¬ corrigible devil)
    (medicine : ∀ x, canBenefitFromCensure x → corrigible x)
    : ¬ canBenefitFromCensure devil := fun h => fixed (medicine devil h)

/-- ST Suppl. 21.2. Three losses and the possibility of return (reply 3). -/
theorem loss_of_special_protection_does_not_remove_universal_providence_or_make_reconciliation_impossible
    (E : Type)
    (censured : E)
    (speciallyProtected underProvidence canBeRestored : E → Prop)
    (withdrawal : ¬ speciallyProtected censured)
    (providence : underProvidence censured)
    (reversal : canBeRestored censured)
    : ¬ speciallyProtected censured ∧ underProvidence censured ∧ canBeRestored censured := ⟨withdrawal, providence, reversal⟩

/-- Supplement 21.2 ad 3. The compiler reproduces the Scriptum's express
    reading of Lombard IV.18.6 (SCTA pl-l4d18c6-d1e164), Scriptum IV.18
    q.2 a.1 qc.2 ad 3, CT 17882. The first inequality concerns the help of
    suffrages with the relevant end for this recipient. -/
theorem the_distinct_uses_of_suffrages_explain_the_masters_three_losses_while_providence_and_possible_return_remain {Condition : Type}
    (before excluded : Condition) (alreadyInGrace : Prop)
    (deserved lacksSuffrages specialProtection underProvidence recoverable : Condition → Prop)
    (aid growthAid acquisitionAid guarding adversaryScope : Condition → Nat)
    (justSentence : deserved excluded)
    (interruption : ∀ s, deserved s → lacksSuffrages s)
    (firstLoss : ∀ s, lacksSuffrages s → aid s < aid before)
    (secondLoss : ∀ s, lacksSuffrages s → guarding s < guarding before)
    (thirdLoss : ∀ s, lacksSuffrages s → adversaryScope before < adversaryScope s)
    (increase : alreadyInGrace → ∀ s, aid s = growthAid s)
    (receiving : ¬ alreadyInGrace → ∀ s, aid s = acquisitionAid s)
    (particular : ∀ s, lacksSuffrages s → ¬ specialProtection s)
    (universal : ∀ s, underProvidence s) (correction : recoverable excluded) :
    ((alreadyInGrace → growthAid excluded < growthAid before) ∧
     (¬ alreadyInGrace → acquisitionAid excluded < acquisitionAid before)) ∧
    (guarding excluded < guarding before ∧ adversaryScope before < adversaryScope excluded) ∧
    (¬ specialProtection excluded ∧ underProvidence excluded ∧ recoverable excluded) ∧
    ¬ (∀ s, lacksSuffrages s → ¬ underProvidence s) := by
  have reading := Lombard.the_masters_three_losses_under_a_deserved_exclusion_distinguish_reduced_help_from_increased_permission_to_assail before excluded deserved lacksSuffrages
    aid guarding adversaryScope justSentence interruption firstLoss secondLoss thirdLoss
  obtain ⟨absence,lessAid,lessGuard,greaterScope⟩ := reading.1
  have limits := loss_of_special_protection_does_not_remove_universal_providence_or_make_reconciliation_impossible Condition excluded specialProtection underProvidence recoverable
    (particular excluded absence) (universal excluded) correction
  have withGrace (h : alreadyInGrace) : growthAid excluded < growthAid before := by
    simpa only [increase h] using lessAid
  have withoutGrace (h : ¬ alreadyInGrace) : acquisitionAid excluded < acquisitionAid before := by
    simpa only [receiving h] using lessAid
  exact ⟨⟨withGrace,withoutGrace⟩,⟨lessGuard,greaterScope⟩,limits,
         fun all => all excluded absence limits.2.1⟩

end Aquinas.Supplement
