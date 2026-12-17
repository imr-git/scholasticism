import Scholasticism.Aquinas.SuspicionStandardsOfEvidenceAndFavorableInterpretationDisputed
import Scholasticism.Aquinas.MoralForceOfLaw

namespace Aquinas.WrittenLawEquityAndPublicJurisdictionDisputed

/-- II-II.60.5, arg. 1. The objection cites Isaiah 10, adds the obligation to avoid unjust judgments and draws the consequence for an unjust enactment. -/
theorem isaiahs_reference_to_unjust_decrees_challenges_an_unqualified_requirement_to_follow_all_written_rules
    {R : Type}
    (written unjust obligatory : R → Prop)
    (decree : R)
    (isaiah : written decree ∧ unjust decree)
    (duty : ∀ r, unjust r → ¬ obligatory r) :
    ¬ (∀ r, written r → obligatory r) := fun h => duty decree isaiah.2 (h decree isaiah.1)

/-- II-II.60.5, arg. 2. The objection uses the Ethics on the inability of a universal enactment to anticipate all singular events. -/
theorem a_general_written_rule_that_leaves_a_singular_case_undetermined_cannot_by_itself_determine_every_particular_judgment
    {C : Type}
    (determinedByText needsJudgment : C → Prop)
    (exceptional : C)
    (particular : needsJudgment exceptional)
    (omission : ¬ determinedByText exceptional) :
    ¬ (∀ c, needsJudgment c → determinedByText c) := fun h => omission (h exceptional particular)

/-- II-II.60.5, arg. 3. The objection supposes a case in which the legislator, if present, would judge differently from the ordinary literal result. -/
theorem divergence_between_a_literal_application_and_the_legislators_intended_result_tests_an_unqualified_literal_rule
    {C R : Type}
    (literal intended : C → R)
    (exceptionCase : C)
    (divergence : literal exceptionCase ≠ intended exceptionCase) :
    ¬ (∀ c, literal c = intended c) := fun h => divergence (h exceptionCase)

/-- II-II.60.5, s. c.. The contrary quotes De vera religione, distinguishing lawmakers’ assessment at enactment from a constituted judge’s office under the rule. -/
theorem augustine_distinguishes_the_decision_to_institute_a_temporal_law_from_a_judges_commission_to_apply_it
    {P R : Type}
    (applies mayRevise : P → R → Prop)
    (official : P)
    (settledLaw : R)
    (office : applies official settledLaw)
    (division : ¬ mayRevise official settledLaw) :
    ¬ (∀ p r, applies p r → mayRevise p r) := fun h => division (h official settledLaw office)

/-- II-II.60.5, ad 1. The reply explicitly returns to positive right and the limits of enactment. The proof imports the prior argument excluding justice through enactment alone. -/
theorem an_enacted_text_contrary_to_natural_justice_lacks_the_justice_required_for_its_application
    {R : Type}
    (enacted violatesNaturalJustice just : R → Prop)
    (rule : R)
    (enactment : enacted rule)
    (injustice : violatesNaturalJustice rule)
    (limit : ∀ r, just r → ¬ violatesNaturalJustice r) :
    enacted rule ∧ ¬ just rule := Aquinas.RightLawAndRelationsBetweenPersonsDisputed.public_enactment_cannot_by_itself_make_a_rule_just_if_its_content_conflicts_with_natural_justice enacted violatesNaturalJustice just rule enactment injustice limit

/-- II-II.60.5, ad 2. Aquinas applies equity to an exceptional case under a sound general law. The earlier account gives a sufficient condition in the narrower case where delay prevents consulting authority. -/
theorem equity_can_direct_an_exception_to_the_letter_in_an_urgent_case_where_the_common_purpose_would_be_frustrated
    {A : Type}
    (literalHarms urgent cannotConsult exemptLiteral : A → Prop)
    (emergency : A)
    (danger : literalHarms emergency)
    (haste : urgent emergency)
    (timeLimit : ∀ x, urgent x → cannotConsult x)
    (commonEnd : ∀ x, literalHarms x → cannotConsult x → exemptLiteral x) :
    exemptLiteral emergency := Aquinas.MoralForceOfLaw.urgent_exception_follows_the_purpose_of_the_common_rule literalHarms urgent cannotConsult exemptLiteral emergency danger haste timeLimit commonEnd

/-- II-II.60.5, ad 3. The reply refers to the equitable interpretation just given, now applying it to what the legislator would have determined. -/
theorem in_an_exceptional_case_a_ruling_according_to_the_legislators_intent_can_differ_from_the_letter
    {C R : Type}
    (literal equitable legislativeIntent : C → R)
    (exceptional : C)
    (equity : equitable exceptional = legislativeIntent exceptional)
    (limitation : literal exceptional ≠ legislativeIntent exceptional) :
    equitable exceptional ≠ literal exceptional := fun h => limitation (h.symm.trans equity)

/-- II-II.60.6, arg. 1. The objection assimilates determining justice to announcing a truth, whose acceptability does not depend on who speaks. -/
theorem independence_of_truth_from_the_speaker_does_not_itself_transfer_to_public_jurisdiction_without_an_analogy_premise
    {P : Type}
    (givesTrueFinding authorizedToBind : P → Prop)
    (privatePerson : P)
    (truth : givesTrueFinding privatePerson)
    (analogy : ∀ p, givesTrueFinding p → authorizedToBind p) :
    authorizedToBind privatePerson := analogy privatePerson truth

/-- II-II.60.6, arg. 2. The objection invokes the scriptural narratives and reads the narrated praise as an endorsement despite absent authority. The theorem specifies the premises required by that reading. -/
theorem the_challenge_from_moses_and_phinehas_depends_on_praise_of_the_act_and_on_excluding_any_commission
    {E : Type}
    (commended hasCommission : E → Prop)
    (narratedAct : E)
    (praiseReading : commended narratedAct)
    (authorityReading : ¬ hasCommission narratedAct) :
    ¬ (∀ e, commended e → hasCommission e) := fun h => authorityReading (h narratedAct praiseReading)

/-- II-II.60.6, arg. 3. The objection concludes usurpation from the distinction of spiritual and temporal powers only under a disjointness premise concerning this particular matter. -/
theorem the_historical_objection_about_prelates_requires_the_pertinent_temporal_matter_to_lie_outside_their_jurisdiction
    {C : Type}
    (temporal withinPrelatesCharge : C → Prop)
    (dispute : C)
    (matter : temporal dispute)
    (proposedSeparation : ∀ c, temporal c → ¬ withinPrelatesCharge c) :
    ¬ withinPrelatesCharge dispute := proposedSeparation dispute matter

/-- II-II.60.6, arg. 4. The objection gives the same force to the three judicial requirements. It transfers the absence of a label in a case of deficient learning to a case of deficient office. -/
theorem assimilating_defects_of_learning_and_jurisdiction_would_erase_the_distinction_on_which_usurpation_depends
    {C : Type}
    (calledUsurpation : C → Prop)
    (insufficientLearning noCommission : C)
    (comparison : calledUsurpation insufficientLearning ↔ calledUsurpation noCommission)
    (ordinaryUsage : ¬ calledUsurpation insufficientLearning) :
    ¬ calledUsurpation noCommission := fun h => ordinaryUsage (comparison.2 h)

/-- II-II.60.6, s. c.. The contrary appeals to Romans 14 for a limitation on the judge’s authority in relation to the person judged. -/
theorem pauls_question_about_anothers_servant_tests_the_jurisdiction_of_the_person_giving_the_ruling
    {P : Type}
    (entrustedTo bindsByJudgment : P → P → Prop)
    (official otherPerson : P)
    (outsideOffice : ¬ entrustedTo official otherPerson)
    (officeCondition : ∀ p q, bindsByJudgment p q → entrustedTo p q) :
    ¬ bindsByJudgment official otherPerson := fun h => outsideOffice (officeCondition official otherPerson h)

/-- II-II.60.6, ad 1. The reply distinguishes stating a truth, which demands no compulsory submission to the speaker, from issuing a judgment binding the other party. -/
theorem truth_in_the_content_of_a_statement_does_not_give_its_speaker_the_authority_to_bind_another_person
    {P : Type}
    (statesTruth canBind holdsOffice : P → Prop)
    (privatePerson : P)
    (assertion : statesTruth privatePerson)
    (standing : ¬ holdsOffice privatePerson)
    (authority : ∀ p, canBind p → holdsOffice p) :
    statesTruth privatePerson ∧ ¬ canBind privatePerson := ⟨assertion, fun h => standing (authority privatePerson h)⟩

/-- II-II.60.6, ad 2. Aquinas presents several readings of the Mosaic narrative. The theorem selects Augustine’s distinction between the moral assessment of the early deed and what it might signify about a later vocation. Other proposed readings are left distinct. -/
theorem augustines_reading_can_treat_an_early_deed_as_faulty_while_recognizing_a_disposition_relevant_to_a_later_vocation
    {E : Type}
    (faulty signifiesLaterVocation licit : E → Prop)
    (episode : E)
    (augustine : faulty episode ∧ signifiesLaterVocation episode)
    (moralDistinction : ∀ e, faulty e → ¬ licit e) :
    signifiesLaterVocation episode ∧ ¬ licit episode := ⟨augustine.2, fun h => moralDistinction episode augustine.1 h⟩

/-- II-II.60.6, ad 3. Aquinas specifies subordination or concession under his medieval account of spiritual and temporal offices. The proof treats the narrower case of a specific concession. -/
theorem a_delegated_temporal_matter_can_fall_within_an_office_without_giving_the_office_general_control_over_every_temporal_matter
    {C : Type}
    (temporal delegated withinCharge : C → Prop)
    (first second : C)
    (commission : temporal first ∧ delegated first)
    (limit : temporal second ∧ ¬ withinCharge second)
    (scope : ∀ c, delegated c → withinCharge c) :
    withinCharge first ∧ ¬ (∀ c, temporal c → withinCharge c) := ⟨scope first commission.2, fun h => limit.2 (h second limit.1)⟩

/-- II-II.60.6, ad 4. The case from article two has authority even though it fails another judicial condition. -/
theorem a_judgment_defective_in_reasoning_can_still_possess_the_authority_whose_absence_constitutes_usurpation :
    ∃ j : Aquinas.JusticeAndJudgment.Judgment, j.authority ∧ ¬ Aquinas.JusticeAndJudgment.Admissible j := by
  obtain ⟨j, _, office, defective⟩ := Aquinas.JusticeAndJudgment.right_disposition_and_authority_still_require_sound_reason
  exact ⟨j, office, defective⟩

end Aquinas.WrittenLawEquityAndPublicJurisdictionDisputed
