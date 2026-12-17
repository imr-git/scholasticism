import Scholasticism.Aquinas.ThePurposeOfRedressAndTheLimitsOfAuthorityDisputed
import Scholasticism.Aquinas.ForceConsentAndFear

namespace Aquinas.PersonalFaultCommunalConsequencesAndTheLimitsOfJudgmentDisputed

/-- II-II.108.3, arg. 1. The objector cites the refusal to uproot weeds in Matthew 13. Its general conclusion depends on extending the parable’s prohibition beyond the stated concern for the wheat. -/
theorem the_wheat_and_weeds_objection_treats_matthews_limit_as_extending_to_every_case
    {C : Type}
    (fallsUnderParable excluded : C → Prop)
    (unrestricted : ∀ c, fallsUnderParable c)
    (matthew : ∀ c, fallsUnderParable c → excluded c) :
    ∀ c, excluded c := fun c => matthew c (unrestricted c)

/-- II-II.108.3, arg. 2. The objection generalizes from grave sin as a theological category to uniform temporal consequences. The inference requires an identity of criteria for the two judgments. -/
theorem giving_all_grave_faults_one_temporal_judgment_requires_an_extra_premise_about_their_relevant_differences
    {A G : Type}
    (grave : A → Prop)
    (temporalAssessment : A → G)
    (first second : A)
    (one : grave first)
    (other : grave second)
    (uniformity : ∀ a b, grave a → grave b → temporalAssessment a = temporalAssessment b) :
    temporalAssessment first = temporalAssessment second := uniformity first second one other

/-- II-II.108.3, arg. 3. The objection fears that knowledge of a fault will encourage imitation. Public knowledge alone settles no question about the disposition of those to whom an event becomes known. -/
theorem the_publicity_of_a_wrong_proves_a_harmful_example_only_on_a_separate_premise_about_the_observers_response
    {A : Type}
    (publicKnowledge promptsImitation : A → Prop)
    (caseKnown : A)
    (publication : publicKnowledge caseKnown)
    (psychologicalPremise : ∀ a, publicKnowledge a → promptsImitation a) :
    promptsImitation caseKnown := psychologicalPremise caseKnown publication

/-- II-II.108.3, s. c.. The contrary cites the earlier treatment of provisions in divine law. The documentary claim concerns what those texts prescribe in their setting and does not settle whether a modern action is permissible. -/
theorem the_contrary_invokes_the_presence_of_temporal_judgments_in_the_older_legislative_texts
    {T : Type}
    (scripturalLegislation specifiesTemporalConsequence : T → Prop)
    (provision : T)
    (source : scripturalLegislation provision)
    (content : specifiesTemporalConsequence provision) :
    ∃ t, scripturalLegislation t ∧ specifiesTemporalConsequence t := ⟨provision, source, content⟩

/-- II-II.108.3, ad 1. Aquinas emphasizes the clause about danger to the wheat. His exegetical reading yields a limit in cases endangering the innocent. A judgment outside that condition would require independent moral premises. -/
theorem a_condition_of_risk_to_the_wheat_distinguishes_the_parables_scope_from_an_unconditional_statement
    {C : Type}
    (endangersInnocent constrainedByParable : C → Prop)
    (mixedCase : C)
    (risk : endangersInnocent mixedCase)
    (conditionalReading : ∀ c, endangersInnocent c → constrainedByParable c) :
    ∃ c, endangersInnocent c ∧ constrainedByParable c := ⟨mixedCase, risk, conditionalReading mixedCase risk⟩

/-- II-II.108.3, ad 2. Aquinas distinguishes eternal judgment from the ends he assigns to temporal judgments. The two classifications may therefore identify different things as relevant. -/
theorem a_common_theological_classification_of_fault_does_not_make_every_present_social_consequence_equal
    {A G : Type}
    (grave : A → Prop)
    (socialConsequence : A → G)
    (first second : A)
    (sharedGrade : grave first ∧ grave second)
    (differentConsequences : socialConsequence first ≠ socialConsequence second) :
    ¬ (∀ a b, grave a → grave b → socialConsequence a = socialConsequence b) := fun h => differentConsequences (h first second sharedGrade.1 sharedGrade.2)

/-- II-II.108.3, ad 3. The reply proposes a different response to public knowledge from the objector’s expectation of imitation. Aquinas’s ranking here is an empirical premise about observers. It is kept explicit in the inference. -/
theorem the_claim_about_public_example_depends_on_which_of_two_psychological_effects_dominates
    {C : Type}
    (publicCase promptsImitation contrastingEffect : C → Prop)
    (instanceCase : C)
    (known : publicCase instanceCase)
    (assumedResponse : contrastingEffect instanceCase)
    (incompatibleResponses : ∀ c, contrastingEffect c → ¬ promptsImitation c) :
    publicCase instanceCase ∧ ¬ promptsImitation instanceCase := ⟨known, incompatibleResponses instanceCase assumedResponse⟩

/-- II-II.108.4, arg. 1. The objection adduces biblical narratives of a whole people experiencing consequences connected with others’ actions. That connection by itself supplies no act of will of an innocent member. -/
theorem one_persons_will_does_not_follow_from_anothers_wrongdoing
    {P : Type}
    (sharesConsequence consented : P → Prop)
    (member : P)
    (consequence : sharesConsequence member)
    (noConsent : ¬ consented member) :
    ¬ (∀ p, sharesConsequence p → consented p) := fun h => noConsent (h member consequence)

/-- II-II.108.4, arg. 2. The objection gives examples from historical ecclesiastical administration to question an inference from loss to culpability. Their selected point is the separation between a consequence and what is in the person’s control. -/
theorem a_loss_of_an_office_can_happen_for_a_circumstance_outside_a_persons_choice
    {P : Type}
    (suffersLoss choseCondition : P → Prop)
    (officer : P)
    (loss : suffersLoss officer)
    (involuntary : ¬ choseCondition officer) :
    ¬ (∀ p, suffersLoss p → choseCondition p) := fun h => involuntary (h officer loss)

/-- II-II.108.4, arg. 3. The objector refers to children in biblical narratives. The observed occurrence and the ability of the child to consent are distinct premises. A conclusion about personal guilt cannot be inferred solely from a shared fate. -/
theorem the_narrated_fate_of_someone_lacking_knowledge_does_not_demonstrate_personal_consent
    {P : Type}
    (sharesOutcome ableToKnow consented : P → Prop)
    (child : P)
    (narrative : sharesOutcome child)
    (ignorance : ¬ ableToKnow child)
    (awareness : ∀ p, consented p → ableToKnow p) :
    sharesOutcome child ∧ ¬ consented child := ⟨narrative, fun h => ignorance (awareness child h)⟩

/-- II-II.108.4, arg. 4. The objection treats compulsion under fear as a straightforward instance of involuntariness. The earlier moral analysis distinguishes actual choice under pressure from refusal under a different situation. -/
theorem classifying_every_choice_under_fear_as_wholly_involuntary_assumes_that_fear_excludes_any_contribution_by_the_agent
    {A : Type}
    (underFear retainsChoice : A → Prop)
    (pressured : A)
    (fear : underFear pressured)
    (choice : retainsChoice pressured) :
    ¬ (∀ a, underFear a → ¬ retainsChoice a) := fun h => h pressured fear choice

/-- II-II.108.4, arg. 5. The objector cites Ambrose’s image of Peter affected by another’s wrong. The fact that Peter was disturbed gives no evidence that he willed Judas’s fault. -/
theorem ambroses_image_of_peter_in_the_boat_with_judas_distinguishes_a_shared_disturbance_from_shared_intent
    {P : Type}
    (affected intendedOtherFault : P → Prop)
    (peter : P)
    (boat : affected peter)
    (innocence : ¬ intendedOtherFault peter) :
    ¬ (∀ p, affected p → intendedOtherFault p) := fun h => innocence (h peter boat)

/-- II-II.108.4, s. c.. The contrary reasons in two stages. Augustine’s premise concerns sin’s dependence on will and must be joined to the premise that the judgment is strictly punitive. -/
theorem the_contrary_combines_the_link_from_strict_penalty_to_fault_with_augustines_link_from_fault_to_voluntariness
    {C : Type}
    (strictlyPunitive presupposesFault presupposesWill : C → Prop)
    (justice : ∀ c, strictlyPunitive c → presupposesFault c)
    (augustine : ∀ c, presupposesFault c → presupposesWill c) :
    ∀ c, strictlyPunitive c → presupposesWill c := fun c h => augustine c (justice c h)

/-- II-II.108.4, ad 1. Aquinas distinguishes spiritual guilt from shared temporal circumstances and discusses imitation as a separate relation. Under his requirement of personal fault, another person’s act alone cannot establish the spiritual judgment of the one affected. -/
theorem the_spiritual_fault_of_one_person_is_not_established_by_anothers_guilt
    {P : Type}
    (ownFault sharesTemporalConsequence spiritualJudgment : P → Prop)
    (member : P)
    (commonOutcome : sharesTemporalConsequence member)
    (noFault : ¬ ownFault member)
    (personal : ∀ p, spiritualJudgment p → ownFault p) :
    sharesTemporalConsequence member ∧ ¬ spiritualJudgment member := ⟨commonOutcome, fun h => noFault (personal member h)⟩

/-- II-II.108.4, ad 2. Aquinas limits what a human judge may infer from an interpretation of providence. The reply insists upon personal guilt in judging punitive harm and distinguishes loss of office or of a common good in the historical cases cited. -/
theorem hidden_reasons_ascribed_to_divine_providence_cannot_supply_the_evidence_needed_for_a_human_judgment
    {C : Type}
    (hiddenGround knownToHumanJudge usableAsEvidence : C → Prop)
    (caseAtIssue : C)
    (hidden : hiddenGround caseAtIssue)
    (epistemicLimit : ∀ c, hiddenGround c → ¬ knownToHumanJudge c)
    (evidenceNeeded : ∀ c, usableAsEvidence c → knownToHumanJudge c) :
    ¬ usableAsEvidence caseAtIssue := fun h => epistemicLimit caseAtIssue hidden (evidenceNeeded caseAtIssue h)

/-- II-II.108.4, ad 3. The reply includes historical assumptions about dependency and providential benefit. The narrow inference here distinguishes a shared temporal event from imputation of a child’s own spiritual fault. The account of a providential purpose remains a theological attribution. -/
theorem the_reply_construes_shared_temporal_loss_under_a_different_description_from_a_childs_own_spiritual_guilt
    {P : Type}
    (sharedLoss ownFault spiritualGuilt : P → Prop)
    (child : P)
    (temporal : sharedLoss child)
    (noOwnChoice : ¬ ownFault child)
    (imputation : ∀ p, spiritualGuilt p → ownFault p) :
    ¬ (∀ p, sharedLoss p → spiritualGuilt p) := fun h => noOwnChoice (imputation child (h child temporal))

/-- II-II.108.4, ad 4. Aquinas explicitly refers to his earlier treatment of circumstances under fear. Its storm example keeps the actual choice alongside the alternative under calm conditions, which excludes an unconditional preference. -/
theorem the_mixed_case_of_fear_preserves_actual_choice_without_implying_choice_independent_of_circumstances
    {A S : Type}
    (storm calm : S)
    (cargo : A)
    (chooses refuses : S → A → Prop)
    (actual : chooses storm cargo)
    (otherwise : refuses calm cargo)
    (opposition : ∀ s a, refuses s a → ¬ chooses s a) :
    chooses storm cargo ∧ storm ≠ calm ∧ ¬ (∀ s, chooses s cargo) := Aquinas.ForceConsentAndFear.a_mixed_choice_retains_the_actual_course_and_the_qualified_refusal storm calm cargo chooses refuses actual otherwise opposition

/-- II-II.108.4, ad 5. Aquinas answers Ambrose through the unity of the community. His earlier distinction between a hardship and a strictly punitive judgment helps explain why an apostle’s experience of a shared trial does not entail personal culpability. -/
theorem the_disturbance_of_the_other_apostles_can_be_shared_without_becoming_each_apostles_personal_fault
    {A : Type}
    (medicinal presupposesOwnFault punitiveInStrictSense : A → Prop)
    (trial : A)
    (communalMeaning : medicinal trial)
    (innocent : ¬ presupposesOwnFault trial)
    (strict : ∀ a, punitiveInStrictSense a → presupposesOwnFault a) :
    ∃ a, medicinal a ∧ ¬ punitiveInStrictSense a := Aquinas.RedressAndIntention.a_medicinal_hardship_does_not_alone_establish_personal_culpability medicinal presupposesOwnFault punitiveInStrictSense trial communalMeaning innocent strict

end Aquinas.PersonalFaultCommunalConsequencesAndTheLimitsOfJudgmentDisputed
