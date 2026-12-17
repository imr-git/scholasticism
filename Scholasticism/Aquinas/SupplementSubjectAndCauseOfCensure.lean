import Scholasticism.Aquinas.SupplementTwoForums

namespace Aquinas.Supplement

/-- ST Suppl. 22.4. Paul and the hypothetical heavenly messenger (objection 1). -/
theorem a_conditional_anathema_does_not_by_itself_exhibit_an_actual_sentence_against_a_superior
    (E : Type)
    (angel : E)
    (preachesContrary underAnathema : E → Prop)
    (galatians : ∀ x, preachesContrary x → underAnathema x)
    (innocentCase : ¬ underAnathema angel)
    : ¬ preachesContrary angel := fun contrary => innocentCase (galatians angel contrary)

/-- ST Suppl. 22.4. The judge under his own general words (objection 2). -/
theorem a_general_sentence_on_a_fault_would_reach_the_judge_himself_if_its_quantifier_had_no_jurisdictional_restriction
    (E : Type)
    (judge : E)
    (committedFault underSentence : E → Prop)
    (fault : committedFault judge)
    (unrestricted : ∀ x, committedFault x → underSentence x)
    : underSentence judge := unrestricted judge fault

/-- ST Suppl. 22.4. Absolving a superior or an equal (objection 3). -/
theorem a_superiors_confession_entails_external_jurisdiction_only_if_the_forums_share_the_same_assignment
    (E : Type)
    (lower higher : E)
    (mayAbsolveInConscience mayCensure : E → E → Prop)
    (submission : mayAbsolveInConscience lower higher)
    (transfer : ∀ x y, mayAbsolveInConscience x y → mayCensure x y)
    : mayCensure lower higher := transfer lower higher submission

/-- ST Suppl. 22.4. The rank required in the external forum (contrary argument 1). -/
theorem an_external_judgment_requiring_strict_superiority_cannot_reach_self_equals_or_superiors
    (E : Type)
    (judge other : E)
    (rank : E → Nat)
    (mayCensure : E → E → Prop)
    (rankRule : ∀ x y, mayCensure x y → rank y < rank x)
    (noLesserRank : rank judge ≤ rank other)
    : ¬ mayCensure judge judge ∧ ¬ mayCensure judge other := ⟨fun h => Nat.lt_irrefl _ (rankRule judge judge h), fun h => Nat.not_lt_of_ge noLesserRank (rankRule judge other h)⟩

/-- ST Suppl. 22.4. The force of an impossible antecedent (reply 1). -/
theorem supposing_an_impossible_angelic_fault_cannot_establish_an_actual_censure
    (E : Type)
    (angel : E)
    (contraryGospel hypotheticallyInferior : E → Prop)
    (impossibility : ¬ contraryGospel angel)
    : contraryGospel angel → hypotheticallyInferior angel := fun h => False.elim (impossibility h)

/-- ST Suppl. 22.4. A general sentence and an equal (reply 2). -/
theorem an_equal_is_outside_a_general_sentence_restricted_to_jurisdiction_even_when_the_described_fault_is_present
    (E : Type)
    (judge peer : E)
    (rank : E → Nat)
    (fault : E → Prop)
    (reachedBy : E → E → Prop)
    (equalRank : rank peer = rank judge)
    (described : fault peer)
    (scope : ∀ x y, reachedBy x y → rank y < rank x)
    : fault peer ∧ ¬ reachedBy judge peer := ⟨described, fun h => (Nat.ne_of_lt (scope judge peer h)) equalRank⟩

/-- ST Suppl. 22.4. The forum of conscience and the external court (reply 3). -/
theorem delegated_penitential_competence_can_coexist_with_absence_of_external_jurisdiction_over_the_same_person
    (E : Type)
    (priest prelate : E)
    (delegatedToAbsolve mayCensure : E → E → Prop)
    (conscience : delegatedToAbsolve priest prelate)
    (externalForum : ¬ mayCensure priest prelate)
    : ¬ (∀ x y, delegatedToAbsolve x y → mayCensure x y) := fun h => externalForum (h priest prelate conscience)

/-- ST Suppl. 22.5. Agreement in corporate wrongdoing (objection 1). -/
theorem agreement_of_some_members_in_a_wrong_can_support_their_liability_without_establishing_universal_agreement
    (E : Type)
    (member agrees liable : E → Prop)
    (offender dissenter : E)
    (offendingMember : member offender ∧ agrees offender)
    (dissentingMember : member dissenter ∧ ¬ agrees dissenter)
    (rule : ∀ x, agrees x → liable x)
    : (∃ x, member x ∧ liable x) ∧ ¬ (∀ x, member x → agrees x) := ⟨⟨offender, offendingMember.1, rule offender offendingMember.2⟩, fun h => dissentingMember.2 (h dissenter dissentingMember.1)⟩

/-- ST Suppl. 22.5. A city under interdict (objection 2). -/
theorem a_shared_restriction_on_sacraments_does_not_equate_an_interdict_with_major_excommunication
    (E : Type)
    (interdict censure : E)
    (restrictsSacraments removesSuffrages : E → Prop)
    (shared : restrictsSacraments interdict ∧ restrictsSacraments censure)
    (differentEffect : ¬ removesSuffrages interdict ∧ removesSuffrages censure)
    : interdict ≠ censure ∧ restrictsSacraments interdict ∧ restrictsSacraments censure := ⟨fun h => differentEffect.1 (h ▸ differentEffect.2), shared⟩

/-- ST Suppl. 22.5. The multitude and the wheat among the weeds (contrary argument 1). -/
theorem a_rule_against_censuring_the_multitude_excludes_a_collective_sentence_without_excluding_individual_judgments
    (E : Type)
    (group individual : E)
    (isMultitude mayCensure : E → Prop)
    (collective : isMultitude group)
    (augustine : ∀ x, isMultitude x → ¬ mayCensure x)
    (separateJudgment : mayCensure individual)
    : ¬ mayCensure group ∧ mayCensure individual := ⟨augustine group collective, separateJudgment⟩

/-- ST Suppl. 22.5. Interdict and the measure of the penalty (reply 2). -/
theorem a_citywide_interdict_with_common_suffrages_retained_is_not_a_citywide_major_censure
    (E : Type)
    (city : E)
    (underInterdict retainsSuffrages underMajorCensure : E → Prop)
    (restriction : underInterdict city)
    (continuedParticipation : retainsSuffrages city)
    (majorEffect : ∀ x, underMajorCensure x → ¬ retainsSuffrages x)
    : underInterdict city ∧ ¬ underMajorCensure city := ⟨restriction, fun h => majorEffect city h continuedParticipation⟩

/-- ST Suppl. 22.6. Whom does Paul call outside? (objection 1). -/
theorem applying_pauls_outsider_rule_to_every_excluded_person_would_remove_jurisdiction_to_censure_again
    (E : Type)
    (censured : E)
    (outside mayBeJudged : E → Prop)
    (separation : outside censured)
    (readingOfPaul : ∀ x, outside x → ¬ mayBeJudged x)
    : ¬ mayBeJudged censured := readingOfPaul censured separation

/-- ST Suppl. 22.6. One privation, several grounds (objection 2). -/
theorem the_inability_to_lose_the_same_possession_twice_does_not_bound_the_number_of_grounds_for_loss
    (E : Type)
    (first second : E)
    (warrantsSeparation : E → Prop)
    (twoGrounds : first ≠ second)
    (initial : warrantsSeparation first)
    (additional : warrantsSeparation second)
    : ∃ x y, x ≠ y ∧ warrantsSeparation x ∧ warrantsSeparation y := ⟨first, second, twoGrounds, initial, additional⟩

/-- ST Suppl. 22.6. Repeating a remedy (contrary argument 1). -/
theorem a_renewed_medical_need_can_warrant_a_repeated_penalty_under_the_medicinal_rule
    (E : Type)
    (caseAtIssue : E)
    (renewedCause medicinalMeasure mayRepeat : E → Prop)
    (newOccasion : renewedCause caseAtIssue)
    (remedy : medicinalMeasure caseAtIssue)
    (practice : ∀ x, renewedCause x → medicinalMeasure x → mayRepeat x)
    : mayRepeat caseAtIssue := practice caseAtIssue newOccasion remedy

/-- ST Suppl. 22.6. An enduring baptismal relation (reply 1). -/
theorem the_baptismal_character_can_preserve_a_basis_of_jurisdiction_despite_loss_of_communion
    (E : Type)
    (censured : E)
    (baptized presentlyExcluded remainsSubject : E → Prop)
    (character : baptized censured)
    (separation : presentlyExcluded censured)
    (permanence : ∀ x, baptized x → remainsSubject x)
    : presentlyExcluded censured ∧ remainsSubject censured := ⟨separation, permanence censured character⟩

/-- ST Suppl. 22.6. The intensity of a privation on the side of its causes (reply 2). -/
theorem one_removed_ground_can_leave_another_independent_ground_of_the_same_privation
    (E : Type)
    (initial additional : E)
    (groundSurvives : E → Prop)
    (formerRemoved : ¬ groundSurvives initial)
    (laterRemains : groundSurvives additional)
    : initial ≠ additional ∧ ∃ x, groundSurvives x := ⟨fun h => formerRemoved (h ▸ laterRemains), additional, laterRemains⟩

end Aquinas.Supplement
