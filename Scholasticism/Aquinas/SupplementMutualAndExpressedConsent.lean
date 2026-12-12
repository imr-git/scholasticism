import Scholasticism.Aquinas.SupplementRelationAndDefinitionOfMarriage

namespace Aquinas.Supplement

/-- ST Suppl. 45.1. Divine institution and human will (objection 1). -/
theorem divine_institution_excludes_human_consent_only_if_it_excludes_the_operation_of_every_secondary_cause
    (E : Type)
    (marriage : E)
    (divinelyInstituted causedThroughHumanWill : E → Prop)
    (institution : divinelyInstituted marriage)
    (exclusive : ∀ x, divinelyInstituted x → ¬ causedThroughHumanWill x)
    : ¬ causedThroughHumanWill marriage := exclusive marriage institution

/-- ST Suppl. 45.1. Whether the union and its signifying consent are one thing (objection 2). -/
theorem identity_of_consent_with_marriage_would_exclude_its_efficient_causation_by_consent
    (E : Type)
    (consent marriage : E)
    (causes : E → E → Prop)
    (identification : consent = marriage)
    (irreflexive : ∀ x, ¬ causes x x)
    : ¬ causes consent marriage := fun h => irreflexive marriage (identification ▸ h)

/-- ST Suppl. 45.1. Two acts and one effect (objection 3). -/
theorem the_two_consents_would_conflict_with_unity_of_cause_if_one_effect_had_to_have_exactly_one_bearer_of_consent
    (E F : Type)
    (first second : E)
    (union : F)
    (consentsTo : E → F → Prop)
    (twoPersons : first ≠ second)
    (acts : consentsTo first union ∧ consentsTo second union)
    : ¬ (∀ x y, consentsTo x union → consentsTo y union → x = y) := fun h => twoPersons (h first second acts.1 acts.2)

/-- ST Suppl. 45.1. What the saying attributed to Chrysostom identifies as cause (contrary argument 1). -/
theorem the_will_account_allows_a_marriage_effected_without_prior_bodily_union
    (E : Type)
    (union : E)
    (mutualWill bodilyUnion marriage : E → Prop)
    (voluntary : mutualWill union)
    (asYet : ¬ bodilyUnion union)
    (patristicRule : ∀ x, mutualWill x → marriage x)
    : ∃ x, marriage x ∧ ¬ bodilyUnion x := ⟨union, patristicRule union voluntary, asYet⟩

/-- ST Suppl. 45.1. Consent of both persons (contrary argument 2). -/
theorem reciprocal_rights_over_matters_previously_within_each_persons_disposal_require_consent_on_both_sides
    (E : Type)
    (first second : E)
    (gainsRight consentOf : E → E → Prop)
    (reciprocity : gainsRight first second ∧ gainsRight second first)
    (libertyRule : ∀ x y, gainsRight x y → consentOf y x)
    : consentOf first second ∧ consentOf second first := ⟨libertyRule second first reciprocity.2, libertyRule first second reciprocity.1⟩

/-- ST Suppl. 45.1. Principal and instrumental causes (reply 1). -/
theorem an_instrumental_efficacy_derived_from_institution_is_compatible_with_divine_principal_causation
    (E : Type)
    (divinePower humanConsent : E)
    (principal instrument receivesEfficacy : E → Prop)
    (divine : principal divinePower)
    (institution : receivesEfficacy humanConsent)
    (instrumentRule : ∀ x, receivesEfficacy x → instrument x)
    : (∃ x, principal x) ∧ (∃ x, instrument x ∧ receivesEfficacy x) := ⟨⟨divinePower, divine⟩, ⟨humanConsent, instrumentRule humanConsent institution, institution⟩⟩

/-- ST Suppl. 45.1. Will and its resultant bond (reply 2). -/
theorem what_signifies_the_will_of_christ_can_cause_the_marital_union_without_being_identical_with_that_union
    (E : Type)
    (consent humanBond christsWill : E)
    (signifies causes : E → E → Prop)
    (signification : signifies consent christsWill)
    (efficient : causes consent humanBond)
    (irreflexive : ∀ x, ¬ causes x x)
    : signifies consent christsWill ∧ consent ≠ humanBond := ⟨signification, fun h => irreflexive humanBond (h ▸ efficient)⟩

theorem two_persons_can_each_consent_to_one_relationship_while_their_individual_acts_remain_distinct
    (E F : Type) (first second : E) (relationship : F) (consents : E → F → Prop)
    (different : first ≠ second) (both : consents first relationship ∧ consents second relationship) :
    (∃ target, consents first target ∧ consents second target) ∧
    (first, relationship) ≠ (second, relationship) ∧ (first, relationship).2 = (second, relationship).2 := by
  exact ⟨⟨relationship, both⟩,
    one_numerical_end_has_two_distinct_subject_borne_relations_when_the_two_bearers_differ E F first second relationship different⟩

/-- ST Suppl. 45.2. The comparison with a vow (objection 1). -/
theorem an_unexpressed_vow_supports_an_unexpressed_marriage_only_under_a_rule_shared_across_the_two_obligations
    (E : Type)
    (vow marriage : E)
    (bindsWithoutExpression : E → Prop)
    (interiorVow : bindsWithoutExpression vow)
    (analogy : bindsWithoutExpression vow → bindsWithoutExpression marriage)
    : bindsWithoutExpression marriage := analogy interiorVow

/-- ST Suppl. 45.2. Mutual consent without common speech (objection 2). -/
theorem a_genuine_agreement_by_people_without_common_spoken_words_rules_out_a_strictly_vocal_requirement
    (E : Type)
    (agreement : E)
    (marriage sharedSpeech : E → Prop)
    (caseWithoutSpeech : marriage agreement ∧ ¬ sharedSpeech agreement)
    : ¬ (∀ x, marriage x → sharedSpeech x) := fun h => caseWithoutSpeech.2 (h agreement caseWithoutSpeech.1)

/-- ST Suppl. 45.2. The historical case of parental words (objection 3). -/
theorem the_case_of_silence_excludes_a_requirement_of_personally_uttered_words_if_the_other_conditions_are_met
    (E : Type)
    (caseAtIssue : E)
    (valid personallySpoken : E → Prop)
    (historicalCase : valid caseAtIssue ∧ ¬ personallySpoken caseAtIssue)
    : ¬ (∀ x, valid x → personallySpoken x) := fun h => historicalCase.2 (h caseAtIssue historicalCase.1)

/-- ST Suppl. 45.2. The sensible sign in a sacrament (contrary argument 1). -/
theorem the_sacramental_requirement_of_a_sensible_sign_requires_some_perceptible_expression_of_consent
    (E F : Type)
    (marriage : E)
    (sacrament : E → Prop)
    (sensibleSignOf expressesConsent : F → E → Prop)
    (status : sacrament marriage)
    (signRequirement : ∀ x, sacrament x → ∃ s, sensibleSignOf s x)
    (nuptialSign : ∀ s, sensibleSignOf s marriage → expressesConsent s marriage)
    : ∃ s, expressesConsent s marriage := (signRequirement marriage status).elim (fun s hs => ⟨s, nuptialSign s hs⟩)

/-- ST Suppl. 45.2. The mutuality of a contract (contrary argument 2). -/
theorem a_bilateral_contract_requires_expression_on_both_sides_under_the_mutual_obligation_rule
    (E : Type)
    (first second : E)
    (contract tellsWillTo : E → E → Prop)
    (contractual : contract first second)
    (communication : ∀ x y, contract x y → tellsWillTo x y ∧ tellsWillTo y x)
    : tellsWillTo first second ∧ tellsWillTo second first := communication first second contractual

/-- ST Suppl. 45.2. An obligation before God and a mutual contract (reply 1). -/
theorem an_unexpressed_spiritual_vow_can_bind_while_mutual_sacramental_obligation_remains_subject_to_manifestation
    (E : Type)
    (vow marriage : E)
    (spirituallyBinds contractual requiresManifestation : E → Prop)
    (privateVow : spirituallyBinds vow ∧ ¬ requiresManifestation vow)
    (sacramentalContract : contractual marriage)
    (communicated : ∀ x, contractual x → requiresManifestation x)
    : (∃ x, spirituallyBinds x ∧ ¬ requiresManifestation x) ∧ requiresManifestation marriage := ⟨⟨vow, privateVow⟩, communicated marriage sacramentalContract⟩

/-- ST Suppl. 45.2. Gestures that count as words (reply 2). -/
theorem a_gesture_that_expresses_each_partys_will_satisfies_the_shared_sign_requirement_when_speech_is_unavailable
    (E F : Type)
    (first second : E)
    (firstGesture secondGesture : F)
    (conveys : F → E → E → Prop)
    (expressesTo : E → E → Prop)
    (gestures : conveys firstGesture first second ∧ conveys secondGesture second first)
    (meaning : ∀ s x y, conveys s x y → expressesTo x y)
    : expressesTo first second ∧ expressesTo second first := ⟨meaning firstGesture first second gestures.1, meaning secondGesture second first gestures.2⟩

/-- ST Suppl. 45.2. The presumption attributed to Hugh (reply 3). -/
theorem parental_words_supply_evidence_of_the_daughters_own_will_only_given_the_authors_contextual_presumption
    (E : Type)
    (bride : E)
    (freeAssentPresumed publicSignForAssent : E → Prop)
    (parentsSpeak noContradiction : Prop)
    (historicalCircumstances : parentsSpeak ∧ noContradiction)
    (hughsReading : parentsSpeak → noContradiction → freeAssentPresumed bride)
    (attribution : ∀ x, freeAssentPresumed x → publicSignForAssent x)
    : publicSignForAssent bride := attribution bride (hughsReading historicalCircumstances.1 historicalCircumstances.2)

/-- ST Suppl. 45.3. Present and future as corresponding times (objection 1). -/
theorem the_temporal_analogy_requires_a_future_utterance_at_fulfillment_that_the_original_promise_does_not_itself_supply
    (E : Type)
    (current laterTime : E)
    (bindingUtteranceAt marriageAt : E → Prop)
    (today : bindingUtteranceAt current)
    (shift : bindingUtteranceAt current → bindingUtteranceAt laterTime)
    (effect : ∀ t, bindingUtteranceAt t → marriageAt t)
    : marriageAt laterTime := effect laterTime (shift today)

/-- ST Suppl. 45.3. The civil-contract analogy (objection 2). -/
theorem equivalence_of_tenses_in_marriage_would_follow_if_the_civil_comparison_really_preserved_the_same_transfer
    (E : Type)
    (civil marriage : E)
    (samePowerInBothTenses : E → Prop)
    (civilClaim : samePowerInBothTenses civil)
    (transfer : samePowerInBothTenses civil → samePowerInBothTenses marriage)
    : samePowerInBothTenses marriage := transfer civilClaim

/-- ST Suppl. 45.3. A vow of religious profession (objection 3). -/
theorem future_words_in_religious_profession_support_the_objection_only_if_their_object_is_the_bond_itself
    (E : Type)
    (profession marriage : E)
    (futureWordsMakeBond : E → Prop)
    (interpretationOfVow : futureWordsMakeBond profession)
    (analogy : futureWordsMakeBond profession → futureWordsMakeBond marriage)
    : futureWordsMakeBond marriage := analogy interpretationOfVow

/-- ST Suppl. 45.3. Testing the first promise against a later marriage (contrary argument 1). -/
theorem recognition_of_a_later_present_marriage_excludes_an_earlier_surviving_marriage_in_the_same_case
    (E : Type)
    (first second : E)
    (recognizedAsWife : E → Prop)
    (distinct : first ≠ second)
    (laterPresentMarriage : recognizedAsWife second)
    (exclusivity : ∀ x y, recognizedAsWife x → recognizedAsWife y → x = y)
    : ¬ recognizedAsWife first := fun h => distinct (exclusivity first second h laterPresentMarriage)

/-- ST Suppl. 45.3. Promising and performing (contrary argument 2). -/
theorem a_future_promise_to_contract_is_an_instance_of_an_undertaking_whose_performance_remains_outstanding
    (E : Type)
    (promise : E)
    (undertaking performanceNow : E → Prop)
    (futureConsent : undertaking promise)
    (outstanding : ∀ x, undertaking x → ¬ performanceNow x)
    : ¬ performanceNow promise := outstanding promise futureConsent

/-- ST Suppl. 45.3. Two times in an utterance (reply 1). -/
theorem a_current_utterance_with_a_later_target_does_not_have_the_temporal_alignment_of_present_consent
    (E : Type)
    (presentWords futureWords : E)
    (utteredAt target : E → Nat)
    (now : utteredAt presentWords = target presentWords)
    (future : utteredAt futureWords < target futureWords)
    : utteredAt presentWords = target presentWords ∧ utteredAt futureWords ≠ target futureWords := ⟨now, Nat.ne_of_lt future⟩

/-- ST Suppl. 45.3. A future gift and a present transfer (reply 2). -/
theorem a_promise_of_a_gift_can_bind_the_promisor_without_currently_transferring_control_of_the_thing
    (E : Type)
    (futureGift presentGift : E)
    (commits transfersNow : E → Prop)
    (promise : commits futureGift ∧ ¬ transfersNow futureGift)
    (present : transfersNow presentGift)
    : (∃ x, commits x ∧ ¬ transfersNow x) ∧ (∃ x, transfersNow x) := ⟨⟨futureGift, promise⟩, ⟨presentGift, present⟩⟩

/-- ST Suppl. 45.3. The grammatical object of the vow (reply 3). -/
theorem a_future_undertaking_to_obey_can_belong_to_a_present_profession_while_a_future_promise_of_profession_leaves_the_status_unacquired
    (E : Type)
    (professed intending : E)
    (promisesFutureActs isMember : E → Prop)
    (obedience : promisesFutureActs professed ∧ isMember professed)
    (futureProfession : promisesFutureActs intending ∧ ¬ isMember intending)
    : ¬ (∀ x, promisesFutureActs x → isMember x) ∧ (∃ x, isMember x ∧ promisesFutureActs x) := ⟨fun h => futureProfession.2 (h intending futureProfession.1), ⟨professed, obedience.2, obedience.1⟩⟩

end Aquinas.Supplement
